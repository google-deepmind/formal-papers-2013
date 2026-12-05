/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Mushtaq A. Bhat, "Energy of
   signed digraphs", arXiv:1309.6266v1, https://arxiv.org/abs/1309.6266. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_1309_6266.CycleBalance
public import Papers.arxiv_1309_6266.SchurKronecker

import Mathlib.Tactic.FinCases

/-!
# Non-Complete Extended `p`-Sum (NEPS) of Signed Digraphs

This module formalizes Section 4 of S. Pirzada and Mushtaq A. Bhat, *Energy of signed digraphs*
(`arXiv:1309.6266v1`), under standard Lean axioms: the non-complete extended `p`-sum (NEPS) of
signed digraphs, its Kronecker and Cartesian specializations, arc disjointness for distinct basis
tuples, the Kronecker-power adjacency matrix and eigenvalue formulas, preservation of cycle
balance under NEPS, the counterexample showing that the converse fails in general, and the
equivalence of cycle balance, factorwise cycle balance, and cospectrality with the underlying
unsigned sidigraph for Cartesian products. The two-factor Kronecker and Cartesian eigenvalue
formulas (`Theorem 4.5 (I)` and `(II)`) are proved in `Papers.«arxiv-1309.6266».SchurKronecker`
(`SignedDigraph.eigenvalues_kroneckerProd` and `SignedDigraph.eigenvalues_cartesianProd`).

## Main declarations

- **NEPS bases and construction**: `IsNEPSBasis`, `kroneckerBasis`, `cartesianBasis`,
  `isNEPSBasis_kroneckerBasis`, `isNEPSBasis_cartesianBasis`, `SignedDigraph.neps`,
  `SignedDigraph.neps_isLoopless`, `SignedDigraph.neps_adj_iff`,
  `SignedDigraph.neps_sign_eq_of_step`.
- **Two-factor Kronecker and Cartesian bridges**: `SignedDigraph.nepsKroneckerTwoIso`,
  `SignedDigraph.neps_kroneckerBasis_two_iso`, `SignedDigraph.nepsCartesianTwoIso`,
  `SignedDigraph.neps_cartesianBasis_two_iso`.
- **Arc disjointness and NEPS spectra**: `SignedDigraph.neps_singleton_arcs_disjoint`,
  `SignedDigraph.adjMatrix_neps`, `SignedDigraph.eigenvalues_neps`.
- **Cycle balance, counterexample, and Cartesian equivalences**:
  `SignedDigraph.isCycleBalanced_neps`, `SignedDigraph.allNegCycle`,
  `SignedDigraph.symmNegTwo`, `SignedDigraph.remark_4_7_converse_false`,
  `SignedDigraph.isCycleBalanced_neps_cartesianBasis_iff`,
  `SignedDigraph.isCycleBalanced_cartesianProd_iff`,
  `SignedDigraph.cartesianProd_cycleBalanced_tfae`,
  `SignedDigraph.cartesianProd_two_cycleBalanced_tfae`.

## Source correspondence

- Section 4 (`arXiv:1309.6266v1`):
  - Definition 4.2: `IsNEPSBasis`, `SignedDigraph.neps`, `SignedDigraph.neps_adj_iff`,
    `SignedDigraph.neps_sign_eq_of_step`.
  - Example 4.3: `kroneckerBasis`, `cartesianBasis`, `SignedDigraph.nepsKroneckerTwoIso`,
    `SignedDigraph.neps_kroneckerBasis_two_iso`, `SignedDigraph.nepsCartesianTwoIso`,
    `SignedDigraph.neps_cartesianBasis_two_iso`.
  - Lemma 4.4: `SignedDigraph.neps_singleton_arcs_disjoint`.
  - Theorem 4.5: `SignedDigraph.adjMatrix_neps` and `SignedDigraph.eigenvalues_neps` (with
    two-factor special cases `(I)` and `(II)` in `SignedDigraph.eigenvalues_kroneckerProd` and
    `SignedDigraph.eigenvalues_cartesianProd`).
  - Theorem 4.6: `SignedDigraph.isCycleBalanced_neps`.
  - Remark 4.7 `(I)` and `(II)`: `SignedDigraph.remark_4_7_converse_false` and
    `SignedDigraph.isCycleBalanced_neps_cartesianBasis_iff`.
  - Theorem 4.8: `SignedDigraph.cartesianProd_cycleBalanced_tfae` and
    `SignedDigraph.cartesianProd_two_cycleBalanced_tfae`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1309_6266

universe u v

/-! ### 1. NEPS Bases, Construction, and Two-Factor Bridges -/

section NEPSDefinition

/-- A finite set `B` of binary `m`-tuples is a valid NEPS basis if no tuple in `B` is identically
`false` and every coordinate `i : Fin m` has `β i = true` for at least one `β ∈ B`. -/
def IsNEPSBasis {m : ℕ} (B : Finset (Fin m → Bool)) : Prop :=
  (∀ β ∈ B, ∃ i, β i = true) ∧ (∀ i : Fin m, ∃ β ∈ B, β i = true)

@[simp, grind =] theorem isNEPSBasis_iff {m : ℕ} {B : Finset (Fin m → Bool)} :
    IsNEPSBasis B ↔ (∀ β ∈ B, ∃ i, β i = true) ∧ (∀ i : Fin m, ∃ β ∈ B, β i = true) := by
  rfl

/-- Singleton basis `{(true, ..., true)}` corresponding to the Kronecker product of `m` factors. -/
def kroneckerBasis (m : ℕ) : Finset (Fin m → Bool) := {fun _ ↦ true}

theorem kroneckerBasis_def (m : ℕ) : kroneckerBasis m = {fun _ ↦ true} := by rfl

@[simp, grind =] theorem mem_kroneckerBasis_iff {m : ℕ} {β : Fin m → Bool} :
    β ∈ kroneckerBasis m ↔ β = fun _ ↦ true := by
  simp [kroneckerBasis]

/-- Standard unit-vector basis `{e_0, ..., e_{m-1}}` corresponding to the Cartesian product of `m`
factors. -/
def cartesianBasis (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.image (fun i j : Fin m ↦ decide (j = i))

theorem cartesianBasis_def (m : ℕ) :
    cartesianBasis m = Finset.univ.image (fun i j : Fin m ↦ decide (j = i)) := by rfl

@[simp] theorem mem_cartesianBasis_iff {m : ℕ} {β : Fin m → Bool} :
    β ∈ cartesianBasis m ↔ ∃ i : Fin m, (fun j ↦ decide (j = i)) = β := by
  simp [cartesianBasis]

/-- For `0 < m`, the singleton all-`true` tuple forms a valid NEPS basis. -/
theorem isNEPSBasis_kroneckerBasis {m : ℕ} (hm : 0 < m) : IsNEPSBasis (kroneckerBasis m) := by
  rw [isNEPSBasis_iff]
  refine ⟨fun β hβ ↦ ⟨⟨0, hm⟩, ?_⟩, fun _ ↦ ⟨fun _ ↦ true, by simp, rfl⟩⟩
  rw [mem_kroneckerBasis_iff.mp hβ]

/-- For every `m : ℕ`, the Cartesian unit-vector basis `cartesianBasis m` is a valid NEPS basis. -/
theorem isNEPSBasis_cartesianBasis (m : ℕ) : IsNEPSBasis (cartesianBasis m) := by
  rw [isNEPSBasis_iff]
  refine ⟨fun β hβ ↦ ?_, fun i ↦ ?_⟩
  · rcases mem_cartesianBasis_iff.mp hβ with ⟨i, rfl⟩
    exact ⟨i, by simp⟩
  · exact ⟨fun j ↦ decide (j = i), mem_cartesianBasis_iff.mpr ⟨i, rfl⟩, by simp⟩

namespace SignedDigraph

private def nepsStepAdj {m : ℕ} {V : Fin m → Type*} (S : ∀ i : Fin m, SignedDigraph (V i))
    (β : Fin m → Bool) (u v : ∀ i : Fin m, V i) : Prop :=
  ∀ i : Fin m, (β i = true → (S i).digraph.Adj (u i) (v i)) ∧ (β i = false → u i = v i)

private theorem nepsStepAdj_unique {m : ℕ} {V : Fin m → Type*}
    (S : ∀ i : Fin m, SignedDigraph (V i)) (hLoopless : ∀ i, (S i).IsLoopless)
    {β₁ β₂ : Fin m → Bool} {u v : ∀ i : Fin m, V i}
    (h1 : nepsStepAdj S β₁ u v) (h2 : nepsStepAdj S β₂ u v) : β₁ = β₂ := by
  funext i
  cases hb1 : β₁ i <;> cases hb2 : β₂ i
  · rfl
  · exfalso
    have hadj := (h2 i).1 hb2
    have heq := (h1 i).2 hb1
    exact isLoopless_iff.mp (hLoopless i) (u i) (heq ▸ hadj)
  · exfalso
    have hadj := (h1 i).1 hb1
    have heq := (h2 i).2 hb2
    exact isLoopless_iff.mp (hLoopless i) (u i) (heq ▸ hadj)
  · rfl

/-- Non-complete extended `p`-sum `NEPS(S_0, ..., S_{m-1}; B)` of an `m`-tuple of signed digraphs
with basis `B : Finset (Fin m → Bool)`. On `∀ i : Fin m, V i`, there is an arc from `u` to `v` iff
some `β ∈ B` satisfies `(u i, v i) ∈ A(S i)` whenever `β i = true` and `u i = v i` whenever
`β i = false`, with arc sign equal to `∏_{i : β i = true} σ_i(u i, v i)`. -/
noncomputable def neps {m : ℕ} {V : Fin m → Type*}
    (S : ∀ i : Fin m, SignedDigraph (V i)) (B : Finset (Fin m → Bool)) :
    SignedDigraph (∀ i : Fin m, V i) where
  arcSign u v := by
    classical
    exact if h : ∃ β ∈ B, nepsStepAdj S β u v then
      let β := Classical.choose h
      let prodSign : ℤ := ∏ i : Fin m, if β i then (S i).sign (u i) (v i) else 1
      some (if prodSign = 1 then .pos else .neg)
    else none

/-- If every factor `S i` is loopless and every tuple in `B` has at least one `true` coordinate,
then `neps S B` is loopless. -/
theorem neps_isLoopless {m : ℕ} {V : Fin m → Type*}
    {S : ∀ i : Fin m, SignedDigraph (V i)} (hLoopless : ∀ i, (S i).IsLoopless)
    {B : Finset (Fin m → Bool)} (hB : ∀ β ∈ B, ∃ i, β i = true) :
    (neps S B).IsLoopless := by
  classical
  rw [isLoopless_iff]
  intro u hu
  rw [digraph_adj] at hu
  by_cases h : ∃ β ∈ B, nepsStepAdj S β u u
  · rcases h with ⟨β, hβB, hstep⟩
    obtain ⟨i, hi⟩ := hB β hβB
    exact isLoopless_iff.mp (hLoopless i) (u i) ((hstep i).1 hi)
  · simp [neps, h] at hu

/-- Characterization of adjacency in the underlying digraph of `neps S B`. -/
theorem neps_adj_iff {m : ℕ} {V : Fin m → Type*}
    (S : ∀ i : Fin m, SignedDigraph (V i)) (B : Finset (Fin m → Bool))
    (u v : ∀ i : Fin m, V i) :
    (neps S B).digraph.Adj u v ↔
      ∃ β ∈ B, ∀ i : Fin m,
        (β i = true → (S i).digraph.Adj (u i) (v i)) ∧ (β i = false → u i = v i) := by
  classical
  rw [digraph_adj]
  change ((neps S B).arcSign u v).isSome = true ↔ ∃ β ∈ B, nepsStepAdj S β u v
  by_cases h : ∃ β ∈ B, nepsStepAdj S β u v
  · simp [neps, h]
  · simp [neps, h]

/-- For loopless factors `S i`, if `β ∈ B` witnesses the step from `u` to `v`, then the integer
sign of `(u, v)` in `neps S B` is `∏ i, (if β i then (S i).sign (u i) (v i) else 1)`. -/
theorem neps_sign_eq_of_step {m : ℕ} {V : Fin m → Type*}
    {S : ∀ i : Fin m, SignedDigraph (V i)} (hLoopless : ∀ i, (S i).IsLoopless)
    {B : Finset (Fin m → Bool)} {β : Fin m → Bool} (hβB : β ∈ B)
    {u v : ∀ i : Fin m, V i}
    (hstep : ∀ i : Fin m,
      (β i = true → (S i).digraph.Adj (u i) (v i)) ∧ (β i = false → u i = v i)) :
    (neps S B).sign u v = ∏ i : Fin m, if β i then (S i).sign (u i) (v i) else 1 := by
  classical
  have h : ∃ β' ∈ B, nepsStepAdj S β' u v := ⟨β, hβB, hstep⟩
  have huniq : Classical.choose h = β :=
    nepsStepAdj_unique S hLoopless (Classical.choose_spec h).2 hstep
  have hpm : ∀ i : Fin m,
      (if β i then (S i).sign (u i) (v i) else 1) = 1 ∨
      (if β i then (S i).sign (u i) (v i) else 1) = -1 := by
    intro i
    cases hbi : β i
    · simp
    · simp only [↓reduceIte]
      exact (S i).sign_eq_one_or_neg_one ((hstep i).1 hbi)
  have hprod_pm : (∏ i : Fin m, if β i then (S i).sign (u i) (v i) else 1) = 1 ∨
      (∏ i : Fin m, if β i then (S i).sign (u i) (v i) else 1) = -1 := by
    have hsq : (∏ i : Fin m, if β i then (S i).sign (u i) (v i) else 1) ^ 2 = 1 := by
      rw [sq, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rcases hpm i with hi | hi <;> simp [hi]
    exact sq_eq_one_iff.mp hsq
  rw [sign_def]
  simp only [neps, h, ↓reduceDIte, huniq]
  rcases hprod_pm with h1 | h1 <;> simp [h1]

private def piFinTwoProdEquiv (V₁ V₂ : Type u) :
    (∀ i : Fin 2, if i = 0 then V₁ else V₂) ≃ V₁ × V₂ where
  toFun u := (u 0, u 1)
  invFun p := Fin.cases p.1 (fun _ ↦ p.2)
  left_inv u := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- Explicit signed digraph isomorphism between the two-factor NEPS with basis `kroneckerBasis 2`
and the binary Kronecker product `S₁.kroneckerProd S₂`. -/
noncomputable def nepsKroneckerTwoIso {V₁ V₂ : Type u}
    (S₁ : SignedDigraph V₁) (S₂ : SignedDigraph V₂) :
    (neps (V := fun i : Fin 2 ↦ if i = 0 then V₁ else V₂)
      (Fin.cases S₁ (fun _ ↦ S₂)) (kroneckerBasis 2)).Iso (S₁.kroneckerProd S₂) := by
  classical
  let S : ∀ i : Fin 2, SignedDigraph (if i = 0 then V₁ else V₂) :=
    Fin.cases S₁ (fun _ ↦ S₂)
  have hS0 : S 0 = S₁ := rfl
  have hS1 : S 1 = S₂ := rfl
  refine ⟨piFinTwoProdEquiv V₁ V₂, fun u v ↦ ?_⟩
  dsimp [piFinTwoProdEquiv]
  change mulArcSign (S₁.arcSign (u 0) (v 0)) (S₂.arcSign (u 1) (v 1)) =
    (neps S (kroneckerBasis 2)).arcSign u v
  by_cases h : ∃ β ∈ kroneckerBasis 2, nepsStepAdj S β u v
  · simp only [neps, h, ↓reduceDIte]
    have hchoose_mem : Classical.choose h ∈ kroneckerBasis 2 := (Classical.choose_spec h).1
    have hchoose_eq : Classical.choose h = fun _ ↦ true := mem_kroneckerBasis_iff.mp hchoose_mem
    have hstep := (Classical.choose_spec h).2
    rw [hchoose_eq] at hstep ⊢
    have h0 : (S₁.arcSign (u 0) (v 0)).isSome := by
      have ha0 := (hstep 0).1 rfl
      rwa [hS0, digraph_adj] at ha0
    have h1 : (S₂.arcSign (u 1) (v 1)).isSome := by
      have ha1 := (hstep 1).1 rfl
      rwa [hS1, digraph_adj] at ha1
    rw [Fin.prod_univ_two]
    simp only [↓reduceIte, hS0, hS1, sign_def]
    rcases hs0 : S₁.arcSign (u 0) (v 0) with _ | (_ | _) <;>
      rcases hs1 : S₂.arcSign (u 1) (v 1) with _ | (_ | _) <;>
      simp_all
  · simp only [neps, h, ↓reduceDIte]
    suffices ¬ ((S₁.arcSign (u 0) (v 0)).isSome ∧ (S₂.arcSign (u 1) (v 1)).isSome) by
      rcases hs0 : S₁.arcSign (u 0) (v 0) with _ | (_ | _) <;>
        rcases hs1 : S₂.arcSign (u 1) (v 1) with _ | (_ | _) <;>
        simp_all
    rintro ⟨h0, h1⟩
    apply h
    refine ⟨fun _ ↦ true, by simp, fun i ↦ ?_⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact ⟨fun _ ↦ by rwa [hS0, digraph_adj], fun hf ↦ Bool.noConfusion hf⟩
    · exact ⟨fun _ ↦ by rwa [hS1, digraph_adj], fun hf ↦ Bool.noConfusion hf⟩

/-- The two-factor NEPS with basis `kroneckerBasis 2` is isomorphic to `S₁.kroneckerProd S₂` via
evaluation at coordinates `0` and `1`. -/
theorem neps_kroneckerBasis_two_iso {V₁ V₂ : Type u}
    (S₁ : SignedDigraph V₁) (S₂ : SignedDigraph V₂) :
    ∃ φ : (neps (V := fun i : Fin 2 ↦ if i = 0 then V₁ else V₂)
        (Fin.cases S₁ (fun _ ↦ S₂)) (kroneckerBasis 2)).Iso (S₁.kroneckerProd S₂),
      ∀ u, φ.1 u = (u 0, u 1) :=
  ⟨nepsKroneckerTwoIso S₁ S₂, fun _ ↦ rfl⟩

/-- Explicit signed digraph isomorphism between the two-factor NEPS with basis `cartesianBasis 2`
and the binary Cartesian product `S₁.cartesianProd S₂` of loopless signed digraphs. -/
noncomputable def nepsCartesianTwoIso {V₁ V₂ : Type u} [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : SignedDigraph V₁} {S₂ : SignedDigraph V₂}
    (h₁ : S₁.IsLoopless) (h₂ : S₂.IsLoopless) :
    (neps (V := fun i : Fin 2 ↦ if i = 0 then V₁ else V₂)
      (Fin.cases S₁ (fun _ ↦ S₂)) (cartesianBasis 2)).Iso (S₁.cartesianProd S₂) := by
  classical
  let S : ∀ i : Fin 2, SignedDigraph (if i = 0 then V₁ else V₂) :=
    Fin.cases S₁ (fun _ ↦ S₂)
  have hS0 : S 0 = S₁ := rfl
  have hS1 : S 1 = S₂ := rfl
  have hL : ∀ i : Fin 2, (S i).IsLoopless := Fin.cases h₁ (fun _ ↦ h₂)
  refine ⟨piFinTwoProdEquiv V₁ V₂, fun u v ↦ ?_⟩
  dsimp [piFinTwoProdEquiv]
  suffices hsign :
      (S₁.cartesianProd S₂).sign (u 0, u 1) (v 0, v 1) =
        (neps S (cartesianBasis 2)).sign u v by
    rw [sign_def, sign_def] at hsign
    rcases ha : (S₁.cartesianProd S₂).arcSign (u 0, u 1) (v 0, v 1) with _ | (_ | _) <;>
      rcases hb : (neps S (cartesianBasis 2)).arcSign u v with _ | (_ | _) <;>
      simp_all
  have hcart_arc :
      (S₁.cartesianProd S₂).arcSign (u 0, u 1) (v 0, v 1) =
        if u 0 = v 0 ∧ u 1 = v 1 then
          match S₁.arcSign (u 0) (v 0), S₂.arcSign (u 1) (v 1) with
          | some s, none => some s
          | none, some s => some s
          | _, _ => none
        else if u 1 = v 1 then S₁.arcSign (u 0) (v 0)
        else if u 0 = v 0 then S₂.arcSign (u 1) (v 1)
        else none := rfl
  by_cases hu0 : u 0 = v 0 <;> by_cases hu1 : u 1 = v 1
  · have hn0 : ¬ (neps S (cartesianBasis 2)).digraph.Adj u v := by
      rw [neps_adj_iff]
      rintro ⟨β, hβ, hstep⟩
      rcases (isNEPSBasis_cartesianBasis 2).1 β hβ with ⟨i, hi⟩
      fin_cases i
      · exact isLoopless_iff.mp h₁ (u 0) (hu0 ▸ (hstep 0).1 hi)
      · exact isLoopless_iff.mp h₂ (u 1) (hu1 ▸ (hstep 1).1 hi)
    have hn1 : S₁.arcSign (v 0) (v 0) = none :=
      arcSignInt_eq_zero_iff.mp (sign_eq_zero_iff.mpr (isLoopless_iff.mp h₁ (v 0)))
    have hn2 : S₂.arcSign (v 1) (v 1) = none :=
      arcSignInt_eq_zero_iff.mp (sign_eq_zero_iff.mpr (isLoopless_iff.mp h₂ (v 1)))
    rw [sign_eq_zero_iff.mpr hn0, sign_def, hcart_arc]
    simp [hu0, hu1, hn1, hn2]
  · have hcart : (S₁.cartesianProd S₂).sign (u 0, u 1) (v 0, v 1) = S₂.sign (u 1) (v 1) := by
      rw [sign_def, sign_def, hcart_arc]; simp [hu0, hu1]
    rw [hcart]
    by_cases hadj2 : S₂.digraph.Adj (u 1) (v 1)
    · let e₁ : Fin 2 → Bool := fun j ↦ decide (j = 1)
      have he₁_mem : e₁ ∈ cartesianBasis 2 := mem_cartesianBasis_iff.mpr ⟨1, rfl⟩
      have hstep : ∀ i : Fin 2,
          (e₁ i = true → (S i).digraph.Adj (u i) (v i)) ∧ (e₁ i = false → u i = v i) := by
        intro i
        fin_cases i
        · exact ⟨fun ht ↦ by simp [e₁] at ht, fun _ ↦ hu0⟩
        · exact ⟨fun _ ↦ hadj2, fun hf ↦ by simp [e₁] at hf⟩
      rw [neps_sign_eq_of_step hL he₁_mem hstep, Fin.prod_univ_two]
      simp [e₁, hS1]
    · have hn : ¬ (neps S (cartesianBasis 2)).digraph.Adj u v := by
        rw [neps_adj_iff]
        rintro ⟨β, hβ, hstep⟩
        rcases mem_cartesianBasis_iff.mp hβ with ⟨i, rfl⟩
        fin_cases i
        · exact hu1 ((hstep 1).2 rfl)
        · exact hadj2 ((hstep 1).1 rfl)
      rw [sign_eq_zero_iff.mpr hadj2, sign_eq_zero_iff.mpr hn]
  · have hcart : (S₁.cartesianProd S₂).sign (u 0, u 1) (v 0, v 1) = S₁.sign (u 0) (v 0) := by
      rw [sign_def, sign_def, hcart_arc]; simp [hu0, hu1]
    rw [hcart]
    by_cases hadj1 : S₁.digraph.Adj (u 0) (v 0)
    · let e₀ : Fin 2 → Bool := fun j ↦ decide (j = 0)
      have he₀_mem : e₀ ∈ cartesianBasis 2 := mem_cartesianBasis_iff.mpr ⟨0, rfl⟩
      have hstep : ∀ i : Fin 2,
          (e₀ i = true → (S i).digraph.Adj (u i) (v i)) ∧ (e₀ i = false → u i = v i) := by
        intro i
        fin_cases i
        · exact ⟨fun _ ↦ hadj1, fun hf ↦ by simp [e₀] at hf⟩
        · exact ⟨fun ht ↦ by simp [e₀] at ht, fun _ ↦ hu1⟩
      rw [neps_sign_eq_of_step hL he₀_mem hstep, Fin.prod_univ_two]
      simp [e₀, hS0]
    · have hn : ¬ (neps S (cartesianBasis 2)).digraph.Adj u v := by
        rw [neps_adj_iff]
        rintro ⟨β, hβ, hstep⟩
        rcases mem_cartesianBasis_iff.mp hβ with ⟨i, rfl⟩
        fin_cases i
        · exact hadj1 ((hstep 0).1 rfl)
        · exact hu0 ((hstep 0).2 rfl)
      rw [sign_eq_zero_iff.mpr hadj1, sign_eq_zero_iff.mpr hn]
  · have hcart : (S₁.cartesianProd S₂).sign (u 0, u 1) (v 0, v 1) = 0 := by
      rw [sign_def, hcart_arc]; simp [hu0, hu1]
    have hn : ¬ (neps S (cartesianBasis 2)).digraph.Adj u v := by
      rw [neps_adj_iff]
      rintro ⟨β, hβ, hstep⟩
      rcases mem_cartesianBasis_iff.mp hβ with ⟨i, rfl⟩
      fin_cases i
      · exact hu1 ((hstep 1).2 rfl)
      · exact hu0 ((hstep 0).2 rfl)
    rw [hcart, sign_eq_zero_iff.mpr hn]

/-- For loopless `S₁` and `S₂`, the two-factor NEPS with basis `cartesianBasis 2` is isomorphic to
`S₁.cartesianProd S₂` via evaluation at coordinates `0` and `1`. -/
theorem neps_cartesianBasis_two_iso {V₁ V₂ : Type u} [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : SignedDigraph V₁} {S₂ : SignedDigraph V₂}
    (h₁ : S₁.IsLoopless) (h₂ : S₂.IsLoopless) :
    ∃ φ : (neps (V := fun i : Fin 2 ↦ if i = 0 then V₁ else V₂)
        (Fin.cases S₁ (fun _ ↦ S₂)) (cartesianBasis 2)).Iso (S₁.cartesianProd S₂),
      ∀ u, φ.1 u = (u 0, u 1) :=
  ⟨nepsCartesianTwoIso h₁ h₂, fun _ ↦ rfl⟩

/-- Distinct singleton basis tuples `β₁ ≠ β₂` yield disjoint arc sets in the NEPS of loopless
signed digraphs. -/
theorem neps_singleton_arcs_disjoint {m : ℕ} {V : Fin m → Type*}
    {S : ∀ i : Fin m, SignedDigraph (V i)} (hLoopless : ∀ i, (S i).IsLoopless)
    {β₁ β₂ : Fin m → Bool} (hne : β₁ ≠ β₂) :
    ∀ u v : ∀ i : Fin m, V i,
      ¬ ((neps S {β₁}).digraph.Adj u v ∧ (neps S {β₂}).digraph.Adj u v) := by
  intro u v ⟨h1, h2⟩
  rw [neps_adj_iff] at h1 h2
  rcases h1 with ⟨b1, hb1, hs1⟩
  rcases h2 with ⟨b2, hb2, hs2⟩
  rw [Finset.mem_singleton] at hb1 hb2
  subst hb1 hb2
  exact hne (nepsStepAdj_unique S hLoopless hs1 hs2)

end SignedDigraph

end NEPSDefinition

/-! ### 2. Adjacency Matrix and Eigenvalues of NEPS (Theorem 4.5) -/

section NEPSSpectra

namespace SignedDigraph

/-- The real adjacency matrix of `neps S B` for loopless finite factors `S i` equals the sum over
`β ∈ B` of the multi-factor Kronecker products `⊗_i A(S i)^{β_i}`. -/
theorem adjMatrix_neps {m : ℕ} {V : Fin m → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {S : ∀ i : Fin m, SignedDigraph (V i)} (hLoopless : ∀ i, (S i).IsLoopless)
    (B : Finset (Fin m → Bool)) :
    (neps S B).adjMatrix ℝ =
      ∑ β ∈ B, multiKronecker (fun i ↦ (S i).adjMatrix ℝ ^ (if β i then 1 else 0)) := by
  classical
  ext u v
  rw [adjMatrix_apply, Matrix.sum_apply]
  have hterm : ∀ β : Fin m → Bool,
      multiKronecker (fun i ↦ (S i).adjMatrix ℝ ^ (if β i then 1 else 0)) u v =
        if nepsStepAdj S β u v then
          ((∏ i : Fin m, if β i then (S i).sign (u i) (v i) else 1 : ℤ) : ℝ)
        else 0 := by
    intro β
    rw [multiKronecker_apply]
    by_cases hstep : nepsStepAdj S β u v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hstep h]
      push_cast
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases hbi : β i
      · simp [(hstep i).2 hbi]
      · simp [adjMatrix_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hstep]
      dsimp [nepsStepAdj] at hstep
      obtain ⟨i₀, hi₀⟩ := Classical.not_forall.mp hstep
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      cases hbi : β i₀
      · rw [hbi] at hi₀
        have hne : u i₀ ≠ v i₀ := fun heq ↦ hi₀ ⟨fun ht ↦ Bool.noConfusion ht, fun _ ↦ heq⟩
        simp [Matrix.one_apply_ne hne]
      · rw [hbi] at hi₀
        simp only [↓reduceIte, pow_one, adjMatrix_apply]
        have hnadj : ¬ (S i₀).digraph.Adj (u i₀) (v i₀) :=
          fun h ↦ hi₀ ⟨fun _ ↦ h, fun hf ↦ Bool.noConfusion hf⟩
        rw [sign_eq_zero_iff.mpr hnadj, Int.cast_zero]
  simp_rw [hterm]
  by_cases hex : ∃ β ∈ B, nepsStepAdj S β u v
  · rcases hex with ⟨β₀, hβ₀B, hstep₀⟩
    have heq_sgn := neps_sign_eq_of_step hLoopless hβ₀B hstep₀
    rw [heq_sgn, Finset.sum_eq_single β₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hstep₀ h]
    · intro β' _ hne
      exact ite_eq_right_iff.mpr fun hs ↦ absurd (nepsStepAdj_unique S hLoopless hs hstep₀) hne
    · intro hnot
      exact absurd hβ₀B hnot
  · have hnadj : ¬ (neps S B).digraph.Adj u v := by
      rw [neps_adj_iff]
      exact hex
    rw [sign_eq_zero_iff.mpr hnadj, Int.cast_zero]
    symm
    refine Finset.sum_eq_zero fun β hβB ↦ ?_
    exact ite_eq_right_iff.mpr fun hs ↦ absurd ⟨β, hβB, hs⟩ hex

/-- For loopless finite signed digraphs `S i`, there exists an indexing `z i : V i → ℂ` of the
eigenvalue multiset of each `S i` such that the eigenvalue multiset of `neps S B` consists of all
sums `∑ β ∈ B, ∏ i, z i (u i) ^ (if β i then 1 else 0)` over `u : ∀ i, V i`. -/
theorem eigenvalues_neps {m : ℕ} {V : Fin m → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {S : ∀ i : Fin m, SignedDigraph (V i)} (hLoopless : ∀ i, (S i).IsLoopless)
    (B : Finset (Fin m → Bool)) :
    ∃ z : ∀ i : Fin m, V i → ℂ,
      (∀ i, Finset.univ.val.map (z i) = (S i).eigenvalues) ∧
      (neps S B).eigenvalues =
        Finset.univ.val.map (fun u : ∀ i : Fin m, V i ↦
          ∑ β ∈ B, ∏ i : Fin m, z i (u i) ^ (if β i then 1 else 0)) := by
  obtain ⟨z, hz_eigs, hsum_eigs⟩ := eigenvalues_sum_multiKronecker_pow
    (fun i ↦ ((S i).adjMatrix ℝ).map (algebraMap ℝ ℂ)) B (fun β i ↦ if β i then 1 else 0)
  refine ⟨z, fun i ↦ ?_, ?_⟩
  · rw [hz_eigs i, eigenvalues_def, charpoly_def, ← Matrix.charpoly_map]
  · rw [eigenvalues_def, charpoly_def, ← Matrix.charpoly_map, adjMatrix_neps hLoopless B]
    have hmap : (∑ β ∈ B, multiKronecker
          (fun i ↦ (S i).adjMatrix ℝ ^ (if β i then 1 else 0))).map (algebraMap ℝ ℂ) =
        ∑ β ∈ B, multiKronecker
          (fun i ↦ ((S i).adjMatrix ℝ).map (algebraMap ℝ ℂ) ^ (if β i then 1 else 0)) := by
      ext u v
      simp only [Matrix.map_apply, Matrix.sum_apply, multiKronecker_apply, map_sum, map_prod]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      cases β i <;> simp [Matrix.one_apply]
    rw [hmap, hsum_eigs]

end SignedDigraph

end NEPSSpectra

/-! ### 3. Cycle Balance of NEPS and Cartesian Products (Theorem 4.6, Remark 4.7, Theorem 4.8) -/

section NEPSCycleBalance

namespace SignedDigraph

private def lazyStepSign {V : Type*} [DecidableEq V] (S : SignedDigraph V) (u v : V) : ℤ :=
  if u = v then 1 else S.sign u v

private def lazyWalkSign {V : Type*} [DecidableEq V]
    (S : SignedDigraph V) (w : List V) : ℤ :=
  ∏ i : Fin w.length,
    S.lazyStepSign w[i.1] (w[(i.1 + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))

private def IsLazyClosedWalk {V : Type*} (S : SignedDigraph V) (w : List V) : Prop :=
  w ≠ [] ∧ ∀ i (hi : i < w.length),
    let nxt := w[(i + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
    S.digraph.Adj w[i] nxt ∨ w[i] = nxt

private theorem lazyWalkSign_rotate {V : Type*} [DecidableEq V]
    (S : SignedDigraph V) (w : List V) (k : ℕ) :
    S.lazyWalkSign (w.rotate k) = S.lazyWalkSign w := by
  by_cases hw : w = []
  · subst hw; simp [lazyWalkSign]
  · have hlen : (w.rotate k).length = w.length := by simp
    have hpos : 0 < w.length := List.length_pos_iff.mpr hw
    let e : Fin (w.rotate k).length ≃ Fin w.length :=
      { toFun := fun i ↦ ⟨(i.1 + k) % w.length, Nat.mod_lt _ hpos⟩
        invFun := fun i ↦ ⟨(i.1 + (w.length - k % w.length)) % (w.rotate k).length,
          Nat.mod_lt _ (by rw [hlen]; exact hpos)⟩
        left_inv := fun i ↦ by
          have hi : i.1 < w.length := hlen ▸ i.2
          ext
          dsimp
          simp only [List.length_rotate]
          rw [Nat.add_mod i.1 k, Nat.mod_eq_of_lt hi, Nat.mod_add_mod, Nat.add_assoc,
            Nat.add_sub_cancel' (Nat.mod_lt _ hpos).le, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        right_inv := fun i ↦ by
          ext
          dsimp
          simp only [List.length_rotate]
          rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.add_assoc,
            Nat.sub_add_cancel (Nat.mod_lt _ hpos).le, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
    dsimp [lazyWalkSign]
    refine Fintype.prod_equiv e _ _ fun i ↦ ?_
    simp only [e, Equiv.coe_fn_mk]
    have hget1 : (w.rotate k)[i.1]'(i.2) = w[(i.1 + k) % w.length]'(Nat.mod_lt _ hpos) := by
      simp [List.getElem_rotate]
    have hget2 : (w.rotate k)[(i.1 + 1) % (w.rotate k).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt i.2)) =
        w[((i.1 + k) % w.length + 1) % w.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_rotate]
      congr 1
      simp only [List.length_rotate, Nat.mod_add_mod]
      congr 1
      omega
    rw [hget1, hget2]

private theorem isLazyClosedWalk_rotate {V : Type*} (S : SignedDigraph V) {w : List V}
    (hw : S.IsLazyClosedWalk w) (k : ℕ) : S.IsLazyClosedWalk (w.rotate k) := by
  refine ⟨by simp [hw.1], fun i hi ↦ ?_⟩
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw.1
  have hget1 : (w.rotate k)[i]'hi = w[(i + k) % w.length]'(Nat.mod_lt _ hpos) := by
    simp [List.getElem_rotate]
  have hget2 : (w.rotate k)[(i + 1) % (w.rotate k).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
      w[((i + k) % w.length + 1) % w.length]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]
    congr 1
    simp only [List.length_rotate, Nat.mod_add_mod]
    congr 1
    omega
  rw [hget1, hget2]
  exact hw.2 ((i + k) % w.length) (Nat.mod_lt _ hpos)

private theorem lazyWalkSign_tail_of_head_eq {V : Type*} [DecidableEq V]
    (S : SignedDigraph V) {w' : List V} (hw' : S.IsLazyClosedWalk w') (hw2 : 2 ≤ w'.length)
    (hw'01 : w'[0]'(by omega) = w'[1]'(by omega)) :
    S.IsLazyClosedWalk w'.tail ∧ S.lazyWalkSign w' = S.lazyWalkSign w'.tail := by
  have ht_len : w'.tail.length = w'.length - 1 := List.length_tail
  have ht_ne : w'.tail ≠ [] := by rw [← List.length_pos_iff]; omega
  have ht_get_nxt : ∀ j (hj : j < w'.tail.length),
      w'.tail[(j + 1) % w'.tail.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) =
        w'[(j + 1 + 1) % w'.length]'(Nat.mod_lt _ (by omega)) := by
    intro j hj
    by_cases hlast : j + 1 < w'.tail.length
    · have hm1 : (j + 1) % w'.tail.length = j + 1 := Nat.mod_eq_of_lt hlast
      have hm2 : (j + 1 + 1) % w'.length = j + 2 := Nat.mod_eq_of_lt (by omega)
      simp only [hm1, hm2, List.getElem_tail]
    · have hj_last : j + 1 = w'.tail.length := by omega
      have hm1 : (j + 1) % w'.tail.length = 0 := by rw [hj_last, Nat.mod_self]
      have hm2 : (j + 1 + 1) % w'.length = 0 := by
        have heq : j + 1 + 1 = w'.length := by omega
        rw [heq, Nat.mod_self]
      simp only [hm1, hm2, List.getElem_tail, Nat.zero_add]
      exact hw'01.symm
  refine ⟨⟨ht_ne, fun j hj ↦ ?_⟩, ?_⟩
  · have hj1 : j + 1 < w'.length := by omega
    have ht_j : w'.tail[j]'hj = w'[j + 1]'hj1 := List.getElem_tail hj
    rw [ht_j, ht_get_nxt j hj]
    exact hw'.2 (j + 1) hj1
  · dsimp [lazyWalkSign]
    have hinj : Function.Injective (fun k : Fin w'.tail.length ↦
        (⟨k.1 + 1, by omega⟩ : Fin w'.length)) := by
      intro a b hab; ext; simpa using congrArg Fin.val hab
    have hs0' : (Finset.univ : Finset (Fin w'.length)) =
        insert ⟨0, by omega⟩ (Finset.image (fun k : Fin w'.tail.length ↦
          (⟨k.1 + 1, by omega⟩ : Fin w'.length)) Finset.univ) := by
      ext ⟨kv, hkv⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Fin.mk.injEq,
        true_and, true_iff]
      rcases Nat.eq_zero_or_pos kv with rfl | hkpos
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨kv - 1, by omega⟩, by dsimp; omega⟩
    have hnot0' : (⟨0, by omega⟩ : Fin w'.length) ∉
        Finset.image (fun k : Fin w'.tail.length ↦ (⟨k.1 + 1, by omega⟩ : Fin w'.length))
          Finset.univ := by
      simp [Fin.ext_iff]
    rw [hs0', Finset.prod_insert hnot0', Finset.prod_image (fun a _ b _ h ↦ hinj h)]
    have h0_one : S.lazyStepSign w'[0]
        (w'[(0 + 1) % w'.length]'(Nat.mod_lt _ (by omega))) = 1 := by
      have hm : (0 + 1) % w'.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp [lazyStepSign, hm, hw'01]
    rw [h0_one, one_mul]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have ht_j : w'.tail[j.1]'j.2 = w'[j.1 + 1]'(by omega) := List.getElem_tail j.2
    rw [ht_j, ht_get_nxt j.1 j.2]

private theorem lazyWalkSign_split_take_drop {V : Type*} [DecidableEq V]
    (S : SignedDigraph V) {w' : List V} (hw' : S.IsLazyClosedWalk w') {k : ℕ}
    (hk_pos : 0 < k) (hk_lt : k < w'.length)
    (hw'0k : w'[0]'(by omega) = w'[k]'hk_lt) :
    S.IsLazyClosedWalk (w'.take k) ∧ S.IsLazyClosedWalk (w'.drop k) ∧
      S.lazyWalkSign w' = S.lazyWalkSign (w'.take k) * S.lazyWalkSign (w'.drop k) := by
  have hw1_len : (w'.take k).length = k := List.length_take_of_le hk_lt.le
  have hw2_len : (w'.drop k).length = w'.length - k := List.length_drop
  have hw1_nxt : ∀ j (hj : j < (w'.take k).length),
      (w'.take k)[(j + 1) % (w'.take k).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) =
        w'[(j + 1) % w'.length]'(Nat.mod_lt _ (by omega)) := by
    intro j hj
    by_cases hj1 : j + 1 < k
    · have hm1 : (j + 1) % (w'.take k).length = j + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (j + 1) % w'.length = j + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm1, hm2, List.getElem_take]
    · have hj1_eq : j + 1 = k := by omega
      have hm1 : (j + 1) % (w'.take k).length = 0 := by rw [hw1_len, hj1_eq, Nat.mod_self]
      have hm2 : (j + 1) % w'.length = k := by rw [hj1_eq]; exact Nat.mod_eq_of_lt hk_lt
      simp only [hm1, hm2, List.getElem_take]
      exact hw'0k
  have hw2_nxt : ∀ j (hj : j < (w'.drop k).length),
      (w'.drop k)[(j + 1) % (w'.drop k).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) =
        w'[(k + j + 1) % w'.length]'(Nat.mod_lt _ (by omega)) := by
    intro j hj
    by_cases hj1 : j + 1 < (w'.drop k).length
    · have hm1 : (j + 1) % (w'.drop k).length = j + 1 := Nat.mod_eq_of_lt hj1
      have hm2 : (k + j + 1) % w'.length = k + (j + 1) := Nat.mod_eq_of_lt (by omega)
      simp only [hm1, hm2, List.getElem_drop]
    · have hj1_eq : j + 1 = (w'.drop k).length := by omega
      have hm1 : (j + 1) % (w'.drop k).length = 0 := by rw [hj1_eq, Nat.mod_self]
      have hm2 : (k + j + 1) % w'.length = 0 := by
        have heq2 : k + j + 1 = w'.length := by omega
        rw [heq2, Nat.mod_self]
      simp only [hm1, hm2, List.getElem_drop, add_zero]
      exact hw'0k.symm
  refine ⟨⟨by rw [← List.length_pos_iff]; omega, fun j hj ↦ ?_⟩,
    ⟨by rw [← List.length_pos_iff]; omega, fun j hj ↦ ?_⟩, ?_⟩
  · have hj' : j < w'.length := by omega
    have hw1_j : (w'.take k)[j]'hj = w'[j]'hj' := List.getElem_take
    rw [hw1_j, hw1_nxt j hj]
    exact hw'.2 j hj'
  · have hj' : k + j < w'.length := by omega
    have hw2_j : (w'.drop k)[j]'hj = w'[k + j]'hj' := List.getElem_drop
    rw [hw2_j, hw2_nxt j hj]
    exact hw'.2 (k + j) hj'
  · dsimp [lazyWalkSign]
    let eSum : Fin (w'.take k).length ⊕ Fin (w'.drop k).length ≃ Fin w'.length :=
      { toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩)
        invFun := fun i ↦ if hi : i.1 < k then Sum.inl ⟨i.1, by omega⟩
          else Sum.inr ⟨i.1 - k, by omega⟩
        left_inv := fun x ↦ by
          rcases x with ⟨jv, hjv⟩ | ⟨jv, hjv⟩
          · dsimp; split_ifs with hi
            · rfl
            · omega
          · dsimp; split_ifs with hi
            · omega
            · congr 1; ext; dsimp; omega
        right_inv := fun ⟨iv, hiv⟩ ↦ by
          dsimp
          split_ifs with hi
          · rfl
          · ext; dsimp; omega }
    rw [← Equiv.prod_comp eSum, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    · have hw1_j : (w'.take k)[j.1]'j.2 = w'[j.1]'(by omega) := List.getElem_take
      have he1 : (eSum (Sum.inl j)).1 = j.1 := rfl
      simp_rw [he1, ← hw1_j, ← hw1_nxt j.1 j.2]
    · have hw2_j : (w'.drop k)[j.1]'j.2 = w'[k + j.1]'(by omega) := List.getElem_drop
      have he2 : (eSum (Sum.inr j)).1 = k + j.1 := rfl
      simp_rw [he2, ← hw2_j, ← hw2_nxt j.1 j.2]

private theorem lazyWalkSign_eq_one_of_isCycleBalanced {V : Type*} [DecidableEq V]
    {S : SignedDigraph V} (hBal : S.IsCycleBalanced) :
    ∀ n : ℕ, ∀ w : List V, w.length = n → S.IsLazyClosedWalk w → S.lazyWalkSign w = 1 := by
  intro n
  refine Nat.strongRecOn n fun n ih w hlen hw ↦ ?_
  subst hlen
  by_cases hle1 : w.length ≤ 1
  · have hlen1 : w.length = 1 := by
      have hpos : 0 < w.length := List.length_pos_iff.mpr hw.1
      omega
    dsimp [lazyWalkSign]
    have heq : (Finset.univ : Finset (Fin w.length)) = {⟨0, by omega⟩} := by
      ext ⟨iv, hiv⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]
      omega
    rw [heq, Finset.prod_singleton]
    simp [lazyStepSign, hlen1]
  · have hw2 : 2 ≤ w.length := by omega
    by_cases hstep_eq : ∃ i : Fin w.length,
        w[i.1] = w[(i.1 + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))
    · rcases hstep_eq with ⟨i₀, hi₀⟩
      let w' := w.rotate i₀.1
      have hw'_walk : S.IsLazyClosedWalk w' := isLazyClosedWalk_rotate S hw i₀.1
      have hw'_len : w'.length = w.length := by simp [w']
      have hw'01 : w'[0]'(by omega) = w'[1]'(by omega) := by
        have h1 : w'[0]'(by omega) = w[i₀.1] := by
          simp [w', List.getElem_rotate, Nat.mod_eq_of_lt i₀.2]
        have h2 : w'[1]'(by omega) =
            w[(i₀.1 + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.2)) := by
          simp [w', List.getElem_rotate, add_comm]
        rw [h1, h2, hi₀]
      obtain ⟨ht_walk, hsign_eq⟩ :=
        lazyWalkSign_tail_of_head_eq S hw'_walk (hw'_len ▸ hw2) hw'01
      rw [← lazyWalkSign_rotate S w i₀.1, hsign_eq]
      exact ih (w.length - 1) (by omega) w'.tail (by simp [hw'_len]) ht_walk
    · push Not at hstep_eq
      have hadj : ∀ i (hi : i < w.length),
          S.digraph.Adj w[i] (w[(i + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) :=
        fun i hi ↦ (hw.2 i hi).resolve_right (hstep_eq ⟨i, hi⟩)
      by_cases hnd : w.Nodup
      · have hcyc : S.IsDirectedCycle' w :=
          isDirectedCycle'_iff_forall.mpr ⟨hw.1, hnd, hadj⟩
        have hsign_eq : S.lazyWalkSign w = S.cycleSignList w := by
          rw [lazyWalkSign, cycleSignList_eq_prod_fin]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [lazyStepSign, hstep_eq i]
        rw [hsign_eq]
        have hBal' := hBal
        rw [isCycleBalanced_def] at hBal'
        exact hBal' w hcyc
      · rw [List.nodup_iff_injective_getElem] at hnd
        simp only [Function.Injective, not_forall] at hnd
        push Not at hnd
        rcases hnd with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, heq, hne⟩
        have hne_val : i₁ ≠ i₂ := fun h ↦ hne (Fin.ext h)
        have hlt : i₁ < i₂ ∨ i₂ < i₁ := Nat.lt_or_gt.mp hne_val
        obtain ⟨a, ha, b, hb, hab, heq_ab⟩ :
            ∃ (a : ℕ) (ha : a < w.length) (b : ℕ) (hb : b < w.length),
              a < b ∧ w[a]'ha = w[b]'hb := by
          rcases hlt with h12 | h21
          · exact ⟨i₁, hi₁, i₂, hi₂, h12, heq⟩
          · exact ⟨i₂, hi₂, i₁, hi₁, h21, heq.symm⟩
        let w' := w.rotate a
        have hw'_walk : S.IsLazyClosedWalk w' := isLazyClosedWalk_rotate S hw a
        have hw'_len : w'.length = w.length := by simp [w']
        let k := b - a
        have hk_pos : 0 < k := by omega
        have hk_lt : k < w'.length := by omega
        have hw'0k : w'[0]'(by omega) = w'[k]'hk_lt := by
          have h1 : w'[0]'(by omega) = w[a]'ha := by
            simp [w', List.getElem_rotate, Nat.mod_eq_of_lt ha]
          have h2 : w'[k]'hk_lt = w[b]'hb := by
            have hkb : (k + a) % w.length = b := by
              rw [Nat.sub_add_cancel hab.le, Nat.mod_eq_of_lt hb]
            simp [w', List.getElem_rotate, hkb]
          rw [h1, h2, heq_ab]
        obtain ⟨hw1_walk, hw2_walk, hprod_split⟩ :=
          lazyWalkSign_split_take_drop S hw'_walk hk_pos hk_lt hw'0k
        have hw1_len : (w'.take k).length = k := List.length_take_of_le hk_lt.le
        have hw2_len : (w'.drop k).length = w'.length - k := List.length_drop
        rw [← lazyWalkSign_rotate S w a, hprod_split,
          ih (w'.take k).length (by omega) (w'.take k) rfl hw1_walk,
          ih (w'.drop k).length (by omega) (w'.drop k) rfl hw2_walk, mul_one]

/-- If every factor `S i` is loopless and cycle balanced, then `neps S B` is cycle balanced for
any set of binary tuples `B`. -/
theorem isCycleBalanced_neps {m : ℕ} {V : Fin m → Type*}
    {S : ∀ i : Fin m, SignedDigraph (V i)} (hLoopless : ∀ i, (S i).IsLoopless)
    (B : Finset (Fin m → Bool)) (hBal : ∀ i, (S i).IsCycleBalanced) :
    (neps S B).IsCycleBalanced := by
  classical
  rw [isCycleBalanced_def]
  intro C hC
  rcases isDirectedCycle'_iff_forall.mp hC with ⟨hne, _, hadj⟩
  have hpos : 0 < C.length := List.length_pos_iff.mpr hne
  have hproj : ∀ i : Fin m, (S i).IsLazyClosedWalk (C.map fun u ↦ u i) := by
    intro i
    refine ⟨by simp [hne], fun k hk ↦ ?_⟩
    simp only [List.length_map] at hk
    have hadj_k := hadj k hk
    rw [neps_adj_iff] at hadj_k
    rcases hadj_k with ⟨β, _, hstep⟩
    have h1 : (C.map fun u ↦ u i)[k]'(by simp [hk]) = C[k] i := by simp
    have h2 : (C.map fun u ↦ u i)[(k + 1) % (C.map fun u ↦ u i).length]'(Nat.mod_lt _
        (by simp [hpos])) =
        (C[(k + 1) % C.length]'(Nat.mod_lt _ hpos)) i := by
      simp
    rw [h1, h2]
    cases hbi : β i
    · exact Or.inr ((hstep i).2 hbi)
    · exact Or.inl ((hstep i).1 hbi)
  have hwalk_one : ∀ i : Fin m, (S i).lazyWalkSign (C.map fun u ↦ u i) = 1 := fun i ↦
    lazyWalkSign_eq_one_of_isCycleBalanced (hBal i) _ (C.map fun u ↦ u i) rfl (hproj i)
  rw [cycleSignList_eq_prod_fin]
  have hstep_prod : ∀ k : Fin C.length,
      (neps S B).sign C[k.1] (C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) =
        ∏ i : Fin m,
          (S i).lazyStepSign (C[k.1] i)
            ((C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) i) := by
    intro k
    have hadj_k := hadj k.1 k.2
    rw [neps_adj_iff] at hadj_k
    rcases hadj_k with ⟨β, hβB, hstep⟩
    rw [neps_sign_eq_of_step hLoopless hβB hstep]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hbi : β i
    · simp [lazyStepSign, (hstep i).2 hbi]
    · have hne_uv : C[k.1] i ≠
          (C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) i := fun h ↦
        isLoopless_iff.mp (hLoopless i) _ (h ▸ (hstep i).1 hbi)
      simp [lazyStepSign, hne_uv]
  simp_rw [hstep_prod]
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hlen_map : (C.map fun u ↦ u i).length = C.length := List.length_map _
  rw [← Equiv.prod_comp (finCongr hlen_map), ← hwalk_one i]
  dsimp [lazyWalkSign]
  refine Finset.prod_congr rfl fun x _ ↦ by simp; rfl

/-- Every all-positive signed digraph is cycle balanced. -/
theorem IsAllPos.isCycleBalanced {V : Type*} {S : SignedDigraph V} (hpos : S.IsAllPos) :
    S.IsCycleBalanced := by
  rw [isCycleBalanced_def]
  intro C hC
  rcases isDirectedCycle'_iff_forall.mp hC with ⟨_, _, hadj⟩
  rw [cycleSignList_eq_prod_fin]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hk := hadj k.1 k.2
  rw [digraph_adj] at hk
  have hnotneg : S.arcSign C[k.1]
      (C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) ≠ some .neg :=
    hpos _ _
  rw [sign_def]
  rcases hs : S.arcSign C[k.1]
      (C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) with _ | (_ | _) <;>
    simp_all

/-- All-negative directed cycle `-C_n` on `Fin n` with every forward arc `(i, i + 1 mod n)`
carrying sign `.neg`. -/
def allNegCycle (n : ℕ) : SignedDigraph (Fin n) where
  arcSign i j := if (i.1 + 1) % n = j.1 then some .neg else none

@[simp, grind =] theorem allNegCycle_arcSign (n : ℕ) (i j : Fin n) :
    (allNegCycle n).arcSign i j = if (i.1 + 1) % n = j.1 then some .neg else none := by rfl

/-- `allNegCycle n` is the sign negation `(posCycle n).neg` of the positive cycle `C_n`. -/
theorem allNegCycle_eq_neg_posCycle (n : ℕ) : allNegCycle n = (posCycle n).neg := by
  ext i j
  by_cases h : (i.1 + 1) % n = j.1 <;> simp [h]

/-- For `1 < n`, `allNegCycle n` is loopless. -/
theorem allNegCycle_isLoopless {n : ℕ} (hn : 1 < n) : (allNegCycle n).IsLoopless := by
  rw [isLoopless_iff]
  intro v hv
  rw [digraph_adj, allNegCycle_arcSign] at hv
  split_ifs at hv with hm
  · rcases Nat.lt_or_ge (v.1 + 1) n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hm; omega
    · have h1 : v.1 + 1 = n := by omega
      rw [h1, Nat.mod_self] at hm
      omega
  · simp at hv

/-- The all-negative directed `3`-cycle `-C_3` is not cycle balanced. -/
theorem allNegCycle_three_not_isCycleBalanced : ¬ (allNegCycle 3).IsCycleBalanced := by
  intro hBal
  rw [isCycleBalanced_def] at hBal
  have hcyc : (allNegCycle 3).IsDirectedCycle' ([0, 1, 2] : List (Fin 3)) := by
    rw [isDirectedCycle'_iff_forall]
    refine ⟨by decide, by decide, fun i hi ↦ ?_⟩
    rcases i with _ | _ | _ | i
    · simp [digraph_adj]
    · simp [digraph_adj]
    · simp [digraph_adj]
    · simp at hi; omega
  have hs := hBal [0, 1, 2] hcyc
  have heval : (allNegCycle 3).cycleSignList [0, 1, 2] = -1 := by
    rw [cycleSignList_eq_prod_fin]
    decide
  omega

/-- Symmetric all-negative `2`-vertex sidigraph `-\overleftrightarrow{K_2}` on `Fin 2` with both
opposite arcs `(0, 1)` and `(1, 0)` negative. -/
def symmNegTwo : SignedDigraph (Fin 2) where
  arcSign i j := if i ≠ j then some .neg else none

@[simp, grind =] theorem symmNegTwo_arcSign (i j : Fin 2) :
    symmNegTwo.arcSign i j = if i ≠ j then some .neg else none := by rfl

/-- `symmNegTwo` coincides with `SignedSimpleGraph.completeTwo.toSymmSignedDigraph.neg`. -/
theorem symmNegTwo_eq_neg_completeTwo :
    symmNegTwo = SignedSimpleGraph.completeTwo.toSymmSignedDigraph.neg := by
  classical
  ext i j
  rw [symmNegTwo_arcSign, neg_arcSign, SignedSimpleGraph.toSymmSignedDigraph_arcSign]
  have hadj : SignedSimpleGraph.completeTwo.graph.Adj i j ↔ i ≠ j := SimpleGraph.top_adj i j
  have hsgn : SignedSimpleGraph.completeTwo.sign s(i, j) = .pos := rfl
  by_cases h : i = j <;> simp [h, hadj, hsgn]

/-- `symmNegTwo` is loopless. -/
theorem symmNegTwo_isLoopless : symmNegTwo.IsLoopless := by
  rw [isLoopless_iff]
  intro v hv
  rw [digraph_adj, symmNegTwo_arcSign] at hv
  simp at hv

/-- `symmNegTwo` is symmetric. -/
theorem symmNegTwo_isSymmetric : symmNegTwo.IsSymmetric := by
  intro i j
  simp [symmNegTwo_arcSign, ne_comm]

/-- Counterexample to the converse of `isCycleBalanced_neps`: for `-C_3` (`allNegCycle 3`) and
`-\overleftrightarrow{K_2}` (`symmNegTwo`) with basis `{(1, 1)}` (`kroneckerBasis 2`), the NEPS is
all-positive and therefore cycle balanced even though `-C_3` is not cycle balanced. -/
theorem remark_4_7_converse_false :
    let S : ∀ i : Fin 2, SignedDigraph (if i = 0 then Fin 3 else Fin 2) :=
      Fin.cases (allNegCycle 3) (fun _ ↦ symmNegTwo)
    (neps S (kroneckerBasis 2)).IsAllPos ∧
      (neps S (kroneckerBasis 2)).IsCycleBalanced ∧
      ¬ (allNegCycle 3).IsCycleBalanced := by
  intro S
  let φ := nepsKroneckerTwoIso (allNegCycle 3) symmNegTwo
  have hallPos : (neps S (kroneckerBasis 2)).IsAllPos := by
    intro u v
    rw [← φ.2 u v]
    change mulArcSign ((allNegCycle 3).arcSign (φ.1 u).1 (φ.1 v).1)
      (symmNegTwo.arcSign (φ.1 u).2 (φ.1 v).2) ≠ some .neg
    rw [allNegCycle_arcSign, symmNegTwo_arcSign]
    split_ifs <;> decide
  exact ⟨hallPos, hallPos.isCycleBalanced, allNegCycle_three_not_isCycleBalanced⟩

/-- For the Cartesian basis `cartesianBasis m`, assuming every factor vertex type `V i` is
nonempty and every factor `S i` is loopless, `neps S (cartesianBasis m)` is cycle balanced if and
only if every factor `S i` is cycle balanced. -/
theorem isCycleBalanced_neps_cartesianBasis_iff {m : ℕ} {V : Fin m → Type*}
    [∀ i, Nonempty (V i)] {S : ∀ i : Fin m, SignedDigraph (V i)}
    (hLoopless : ∀ i, (S i).IsLoopless) :
    (neps S (cartesianBasis m)).IsCycleBalanced ↔ ∀ i, (S i).IsCycleBalanced := by
  classical
  refine ⟨fun hBal i ↦ ?_, isCycleBalanced_neps hLoopless (cartesianBasis m)⟩
  rw [isCycleBalanced_def] at hBal ⊢
  intro C hC
  rcases isDirectedCycle'_iff_forall.mp hC with ⟨hne, hnd, hadj⟩
  have hpos : 0 < C.length := List.length_pos_iff.mpr hne
  let v₀ : ∀ j : Fin m, V j := fun j ↦ Classical.arbitrary (V j)
  let lift : V i → (∀ j : Fin m, V j) := fun x j ↦ if hji : j = i then hji ▸ x else v₀ j
  have hlift_inj : Function.Injective lift := by
    intro x y hxy
    have hxi := congrFun hxy i
    simpa [lift] using hxi
  let eᵢ : Fin m → Bool := fun j ↦ decide (j = i)
  have heᵢ_mem : eᵢ ∈ cartesianBasis m := mem_cartesianBasis_iff.mpr ⟨i, rfl⟩
  have hC_neps : (neps S (cartesianBasis m)).IsDirectedCycle' (C.map lift) := by
    rw [isDirectedCycle'_iff_forall]
    refine ⟨by simp [hne], hnd.map hlift_inj, fun k hk ↦ ?_⟩
    simp only [List.length_map] at hk
    have h1 : (C.map lift)[k]'(by simp [hk]) = lift C[k] := by simp
    have h2 : (C.map lift)[(k + 1) % (C.map lift).length]'(Nat.mod_lt _ (by simp [hpos])) =
        lift (C[(k + 1) % C.length]'(Nat.mod_lt _ hpos)) := by
      simp
    rw [h1, h2, neps_adj_iff]
    refine ⟨eᵢ, heᵢ_mem, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      exact ⟨fun _ ↦ by simpa [lift] using hadj k hk, fun hf ↦ by simp [eᵢ] at hf⟩
    · exact ⟨fun ht ↦ by simp [eᵢ, hji] at ht, fun _ ↦ by simp [lift, hji]⟩
  have hbal_lift := hBal (C.map lift) hC_neps
  rw [cycleSignList_eq_prod_fin] at hbal_lift ⊢
  have hlen_map : (C.map lift).length = C.length := by simp
  let eFin : Fin (C.map lift).length ≃ Fin C.length := finCongr hlen_map
  have hprod_eq : (∏ k : Fin (C.map lift).length,
        (neps S (cartesianBasis m)).sign ((C.map lift)[k.1])
          ((C.map lift)[(k.1 + 1) % (C.map lift).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt k.2)))) =
      ∏ k : Fin C.length,
        (S i).sign C[k.1] (C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) := by
    refine Fintype.prod_equiv eFin _ _ fun k ↦ ?_
    have h1 : (C.map lift)[k.1] = lift C[(eFin k).1] := by simp [eFin]
    have h2 : (C.map lift)[(k.1 + 1) % (C.map lift).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt k.2)) =
        lift (C[((eFin k).1 + 1) % C.length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt (eFin k).2))) := by
      simp [eFin]
    have hstep : ∀ j : Fin m,
        (eᵢ j = true → (S j).digraph.Adj (lift C[(eFin k).1] j)
          (lift (C[((eFin k).1 + 1) % C.length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt (eFin k).2))) j)) ∧
        (eᵢ j = false → lift C[(eFin k).1] j =
          lift (C[((eFin k).1 + 1) % C.length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt (eFin k).2))) j) := by
      intro j
      by_cases hji : j = i
      · subst hji
        exact ⟨fun _ ↦ by simpa [lift] using hadj (eFin k).1 (eFin k).2,
          fun hf ↦ by simp [eᵢ] at hf⟩
      · exact ⟨fun ht ↦ by simp [eᵢ, hji] at ht, fun _ ↦ by simp [lift, hji]⟩
    rw [h1, h2, neps_sign_eq_of_step hLoopless heᵢ_mem hstep, Finset.prod_eq_single i]
    · simp [eᵢ, lift]
    · intro j _ hji
      simp [eᵢ, hji]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  rwa [hprod_eq] at hbal_lift

/-- Symmetry of signed digraph isomorphisms. -/
def Iso.symm {V W : Type*} {S₁ : SignedDigraph V} {S₂ : SignedDigraph W}
    (φ : S₁.Iso S₂) : S₂.Iso S₁ :=
  ⟨φ.1.symm, fun u v ↦ by
    have h := φ.2 (φ.1.symm u) (φ.1.symm v)
    simpa using h.symm⟩

private theorem Iso.isCycleBalanced_imp {V W : Type*} {S₁ : SignedDigraph V}
    {S₂ : SignedDigraph W} (φ : S₁.Iso S₂) (h₂ : S₂.IsCycleBalanced) :
    S₁.IsCycleBalanced := by
  rw [isCycleBalanced_def] at h₂ ⊢
  intro C hC
  rcases isDirectedCycle'_iff_forall.mp hC with ⟨hne, hnd, hadj⟩
  have hpos : 0 < C.length := List.length_pos_iff.mpr hne
  have hC₂ : S₂.IsDirectedCycle' (C.map φ.1) := by
    rw [isDirectedCycle'_iff_forall]
    refine ⟨by simp [hne], hnd.map φ.1.injective, fun k hk ↦ ?_⟩
    simp only [List.length_map] at hk
    have hk_adj := hadj k hk
    rw [digraph_adj] at hk_adj ⊢
    have h1 : (C.map φ.1)[k]'(by simp [hk]) = φ.1 C[k] := by simp
    have h2 : (C.map φ.1)[(k + 1) % (C.map φ.1).length]'(Nat.mod_lt _ (by simp [hpos])) =
        φ.1 (C[(k + 1) % C.length]'(Nat.mod_lt _ hpos)) := by
      simp
    rw [h1, h2, φ.2]
    exact hk_adj
  have hbal₂ := h₂ (C.map φ.1) hC₂
  rw [cycleSignList_eq_prod_fin] at hbal₂ ⊢
  have hlen : (C.map φ.1).length = C.length := by simp
  let eFin : Fin (C.map φ.1).length ≃ Fin C.length := finCongr hlen
  have hprod : (∏ k : Fin (C.map φ.1).length,
        S₂.sign ((C.map φ.1)[k.1])
          ((C.map φ.1)[(k.1 + 1) % (C.map φ.1).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt k.2)))) =
      ∏ k : Fin C.length,
        S₁.sign C[k.1] (C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) := by
    refine Fintype.prod_equiv eFin _ _ fun k ↦ ?_
    have h1 : (C.map φ.1)[k.1] = φ.1 C[(eFin k).1] := by simp [eFin]
    have h2 : (C.map φ.1)[(k.1 + 1) % (C.map φ.1).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt k.2)) =
        φ.1 (C[((eFin k).1 + 1) % C.length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt (eFin k).2))) := by
      simp [eFin]
    rw [h1, h2, sign_def, sign_def, φ.2]
  rwa [hprod] at hbal₂

/-- Signed digraph isomorphisms preserve cycle balance. -/
theorem Iso.isCycleBalanced_iff {V W : Type*} {S₁ : SignedDigraph V} {S₂ : SignedDigraph W}
    (φ : S₁.Iso S₂) : S₁.IsCycleBalanced ↔ S₂.IsCycleBalanced :=
  ⟨φ.symm.isCycleBalanced_imp, φ.isCycleBalanced_imp⟩

/-- For nonempty loopless signed digraphs `S₁` and `S₂`, the binary Cartesian product
`S₁.cartesianProd S₂` is cycle balanced if and only if both `S₁` and `S₂` are cycle balanced. -/
theorem isCycleBalanced_cartesianProd_iff {V₁ : Type u} {V₂ : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    {S₁ : SignedDigraph V₁} {S₂ : SignedDigraph V₂}
    (h₁ : S₁.IsLoopless) (h₂ : S₂.IsLoopless) :
    (S₁.cartesianProd S₂).IsCycleBalanced ↔ S₁.IsCycleBalanced ∧ S₂.IsCycleBalanced := by
  let S₁' : SignedDigraph (ULift.{v, u} V₁) := ⟨fun u v ↦ S₁.arcSign u.down v.down⟩
  let S₂' : SignedDigraph (ULift.{u, v} V₂) := ⟨fun u v ↦ S₂.arcSign u.down v.down⟩
  have φ₁ : S₁.Iso S₁' := ⟨Equiv.ulift.symm, fun _ _ ↦ rfl⟩
  have φ₂ : S₂.Iso S₂' := ⟨Equiv.ulift.symm, fun _ _ ↦ rfl⟩
  have φP : (S₁.cartesianProd S₂).Iso (S₁'.cartesianProd S₂') :=
    ⟨Equiv.prodCongr Equiv.ulift.symm Equiv.ulift.symm, fun p q ↦ by
      change (if (ULift.up p.1 = ULift.up q.1 ∧ ULift.up p.2 = ULift.up q.2) then _ else _) =
        (if (p.1 = q.1 ∧ p.2 = q.2) then _ else _)
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [S₁', S₂', h1, h2]⟩
  have h₁' : S₁'.IsLoopless := by
    rw [isLoopless_iff]; intro v; exact isLoopless_iff.mp h₁ v.down
  have h₂' : S₂'.IsLoopless := by
    rw [isLoopless_iff]; intro v; exact isLoopless_iff.mp h₂ v.down
  have instNE : ∀ i : Fin 2,
      Nonempty (if i = 0 then ULift.{v, u} V₁ else ULift.{u, v} V₂) := by
    intro i; fin_cases i <;> dsimp <;> exact inferInstance
  have hL' : ∀ i : Fin 2,
      (Fin.cases (motive := fun i : Fin 2 ↦
        SignedDigraph (if i = 0 then ULift.{v, u} V₁ else ULift.{u, v} V₂))
        S₁' (fun _ ↦ S₂') i).IsLoopless :=
    Fin.cases h₁' (fun _ ↦ h₂')
  rw [φP.isCycleBalanced_iff, ← (nepsCartesianTwoIso h₁' h₂').isCycleBalanced_iff,
    @isCycleBalanced_neps_cartesianBasis_iff 2 _ instNE _ hL',
    φ₁.isCycleBalanced_iff, φ₂.isCycleBalanced_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨hb1, hb2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- For the `m`-factor Cartesian product `P = neps S (cartesianBasis m)` of nonempty loopless
finite signed digraphs, the following are equivalent:
1. `P` is cycle balanced;
2. every factor `S i` is cycle balanced;
3. `P` is cospectral with its underlying unsigned sidigraph `P.toUnsigned`. -/
theorem cartesianProd_cycleBalanced_tfae {m : ℕ} {V : Fin m → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    {S : ∀ i : Fin m, SignedDigraph (V i)} (hLoopless : ∀ i, (S i).IsLoopless) :
    [(neps S (cartesianBasis m)).IsCycleBalanced,
      ∀ i, (S i).IsCycleBalanced,
      (neps S (cartesianBasis m)).IsCospectral (neps S (cartesianBasis m)).toUnsigned].TFAE := by
  tfae_have 1 ↔ 2 := isCycleBalanced_neps_cartesianBasis_iff hLoopless
  tfae_have 1 ↔ 3 := (neps S (cartesianBasis m)).isCycleBalanced_iff_isCospectral_toUnsigned
  tfae_finish

/-- For the two-factor Cartesian product `S₁.cartesianProd S₂` of nonempty loopless finite signed
digraphs, the following are equivalent:
1. `S₁.cartesianProd S₂` is cycle balanced;
2. both `S₁` and `S₂` are cycle balanced;
3. `S₁.cartesianProd S₂` is cospectral with `(S₁.cartesianProd S₂).toUnsigned`. -/
theorem cartesianProd_two_cycleBalanced_tfae {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    {S₁ : SignedDigraph V₁} {S₂ : SignedDigraph V₂}
    (h₁ : S₁.IsLoopless) (h₂ : S₂.IsLoopless) :
    [(S₁.cartesianProd S₂).IsCycleBalanced,
      S₁.IsCycleBalanced ∧ S₂.IsCycleBalanced,
      (S₁.cartesianProd S₂).IsCospectral (S₁.cartesianProd S₂).toUnsigned].TFAE := by
  tfae_have 1 ↔ 2 := isCycleBalanced_cartesianProd_iff h₁ h₂
  tfae_have 1 ↔ 3 := (S₁.cartesianProd S₂).isCycleBalanced_iff_isCospectral_toUnsigned
  tfae_finish

end SignedDigraph

end NEPSCycleBalance

end Papers.arxiv_1309_6266
