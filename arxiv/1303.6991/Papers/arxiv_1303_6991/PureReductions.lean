module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "On the maximal reduction
   of games", arXiv:1303.6991 (v1), https://arxiv.org/abs/1303.6991v1. Original paper copyright (c)
   2013 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.IteratedDominance
public import PaperLib.Topology.Semicontinuity.TransferContinuity

import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Irrational

/-!
# Maximal Pure-Strategy Reductions for Discontinuous Games

Formalization of Section 3 ("Generalizations of Dufwenberg-Stegeman Lemma",
`main.tex`, lines 443–819, `arXiv:1303.6991v1`, `2013-03-27`) in Lean
with standard Lean axioms.

## Main declarations

`HasPropertyK`, `IsOwnTransferUpperContinuous`, `IsOwnTransferWeaklyUpperContinuous`,
`IsOwnUpperPseudocontinuous`, `IsOwnUpperSemicontinuous`, `HasPropertyM`, `IsConsistentReduction`,
`IsMaximalConsistentReduction`, `HasIntersectionProperty`, Section 3 examples, and Theorems 2–4
/ Corollaries 1–4 (including repaired forms).

## Source correspondence (`main.tex`, `arXiv:1303.6991v1`, §3)

- **Lemma 2** (447–452): `lemma2_dufwenberg_stegeman`.
- **Defs 12–13** (457–479): `HasPropertyK`, `IsOwnTransferUpperContinuous`,
  `IsOwnTransferWeaklyUpperContinuous`.
- **Lemma 3 & Cor 1** (481–552): `HasPropertyK.exists_maximal_strictDominatesRel`,
  `lemma3_propertyK`, `corollary1_propertyK`,
  `HasPropertyK.isGKZReduction_of_isIteratedPureReduction`.
- **Example 1** (509–544): `example1Payoff`, `example1_isOwnTransferWeaklyUpperContinuous`,
  `example1_not_upperSemicontinuous_zero`, `example1_hasPropertyK`, `example1_maximal_dominator`.
- **Cor 2, Def 14 & Ex 2** (557–594): `corollary2_repaired_upc`, `corollary2_repaired_propertyK`,
  `HasPropertyM`, `example2_dirichlet_transferWeaklyUsc`, `example2_dirichlet_hasPropertyM`,
  `example2_dirichlet_not_upperSemicontinuous`.
- **Lemma 4, Cor 3 & Thm 2** (598–651): `lemma4_repaired_upc`, `corollary3_repaired_upc`,
  `theorem2a_dufwenberg_stegeman`, `theorem2b_dufwenberg_stegeman`.
- **Defs 15–17 & Ex 3** (657–726): `IsConsistentReduction`, `IsMaximalConsistentReduction`,
  `HasIntersectionPropertyVar`, `HasIntersectionProperty`,
  `hasIntersectionPropertyVar_implies_rowConstantComparison`, `example3Payoff`,
  `example3_isTransferUpperContinuous`, `example3_not_upperSemicontinuous`,
  `example3_hasIntersectionProperty`.
- **Thms 3–4 & Cor 4** (728–818): `theorem3a_exact`, `theorem3a_repaired_propertyK`,
  `theorem3a_repaired_upc`, `theorem3b_intersectionProperty`, `theorem3b_repaired_continuous`,
  `corollary4_upperPseudocontinuous`, `corollary4_upperPseudocontinuous_existsUnique`,
  `theorem4a_intersectionProperty`, `theorem4a_repaired`, `theorem4b_intersectionProperty`,
  `theorem4b_repaired_continuous`.

## Formalization Notes

- **Typographical**: Lemma 3 / Cor 1 / Cor 2 (485, 551, 560) print `\succ_H z` / `\succ_G z`
  instead of `\succ_H x` / `\succ_G x` (cf. 501); Ex 1 (535) prints `U(3/2) = [3/2, 1]` for
  `[3/2, 2]` and `z_0 = 1` at `y = 1` (repaired by `3/2`); Ex 3 (708, 715) prints `[0, x] ∩ ℚ`
  for `[0, 1] ∩ ℚ`.
- **Substantive repairs**: Lemma 3 and Cor 1 hold on $T_2$ spaces from Property $K$ alone. Cor 2,
  Lemma 4, and Cor 3 fail under own-transfer (weak) upper continuity even with Property
  $\mathcal{M}$; repaired via own-upper-pseudocontinuity (and Property $K$ on $T_2$ for Cor 2).
  Thm 3(a) holds as stated without compactness or $T_2$. Thm 3(b), Cor 4, and Thm 4(b) fail
  under own-transfer upper continuity (even with Property $K$, $\mathcal{M}$, or
  own-upper-semicontinuity); repaired via the intersection property on compact games
  (`theorem3b_intersectionProperty`, `corollary4_upperPseudocontinuous_existsUnique`,
  `theorem4b_intersectionProperty`) or joint continuity (`theorem3b_repaired_continuous`,
  `theorem4b_repaired_continuous`). Thm 4(a) holds from the intersection property and compact
  own-transfer weak upper continuity (without $\mathcal{M}$), or compact
  own-upper-pseudocontinuity.
-/

@[expose] public section

namespace Papers.arxiv_1303_6991

open GameTheory Filter Set Topology

/-! ### 1. Continuity and domination properties of games and payoff functions -/

section GameContinuityAndDominationProperties

section GamePredicates
variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι] [∀ j, TopologicalSpace (X j)]

/-- Domination property K for `(G, H, u)`: each `y ∈ G i` has a weak dominator `z₀ ∈ G i`
relative to `H` whose upper weak-dominance set `{z ∈ G i | WeaklyDominatesRel H u i z z₀}`
is compact. -/
def HasPropertyK [Preorder β] (G H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) : Prop :=
  ∀ i, ∀ y ∈ G i, ∃ z₀ ∈ G i,
    WeaklyDominatesRel H u i z₀ y ∧ IsCompact {z ∈ G i | WeaklyDominatesRel H u i z z₀}
/-- Definitional equality for `HasPropertyK`. -/
theorem hasPropertyK_def [Preorder β] (G H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) :
    HasPropertyK G H u = (∀ i, ∀ y ∈ G i, ∃ z₀ ∈ G i,
      WeaklyDominatesRel H u i z₀ y ∧ IsCompact {z ∈ G i | WeaklyDominatesRel H u i z z₀}) := rfl
/-- Explicit quantifier characterization of `HasPropertyK`. -/
@[simp, grind =] theorem hasPropertyK_iff [Preorder β] {G H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} :
    HasPropertyK G H u ↔ ∀ i, ∀ y ∈ G i, ∃ z₀ ∈ G i,
      WeaklyDominatesRel H u i z₀ y ∧ IsCompact {z ∈ G i | WeaklyDominatesRel H u i z z₀} :=
  Iff.rfl

/-- Own-transfer upper continuity: every unilateral payoff section `z ↦ u i (update s i z)`
is transfer upper continuous on `G i` for all `s_{-i} ∈ G_{-i}`. -/
def IsOwnTransferUpperContinuous [Preorder β] (G : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) : Prop :=
  ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
    IsTransferUpperContinuousOn (fun z ↦ u i (Function.update s i z)) (G i)
/-- Definitional equality for `IsOwnTransferUpperContinuous`. -/
theorem isOwnTransferUpperContinuous_def [Preorder β] (G : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) : IsOwnTransferUpperContinuous G u =
      (∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
        IsTransferUpperContinuousOn (fun z ↦ u i (Function.update s i z)) (G i)) := rfl
/-- Characterization of `IsOwnTransferUpperContinuous`. -/
@[simp, grind =] theorem isOwnTransferUpperContinuous_iff [Preorder β] {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} : IsOwnTransferUpperContinuous G u ↔
      ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
        IsTransferUpperContinuousOn (fun z ↦ u i (Function.update s i z)) (G i) := Iff.rfl

/-- Own-transfer weak upper continuity: every unilateral payoff section is weakly transfer upper
continuous on `G i`. -/
def IsOwnTransferWeaklyUpperContinuous [Preorder β] (G : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) : Prop :=
  ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
    IsTransferWeaklyUpperContinuousOn (fun z ↦ u i (Function.update s i z)) (G i)
/-- Definitional equality for `IsOwnTransferWeaklyUpperContinuous`. -/
theorem isOwnTransferWeaklyUpperContinuous_def [Preorder β] (G : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) : IsOwnTransferWeaklyUpperContinuous G u =
      (∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
        IsTransferWeaklyUpperContinuousOn (fun z ↦ u i (Function.update s i z)) (G i)) := rfl
/-- Characterization of `IsOwnTransferWeaklyUpperContinuous`. -/
@[simp, grind =] theorem isOwnTransferWeaklyUpperContinuous_iff [Preorder β] {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} : IsOwnTransferWeaklyUpperContinuous G u ↔
      ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
        IsTransferWeaklyUpperContinuousOn (fun z ↦ u i (Function.update s i z)) (G i) := Iff.rfl
/-- Own-transfer upper continuity implies own-transfer weak upper continuity. -/
theorem IsOwnTransferUpperContinuous.isOwnTransferWeaklyUpperContinuous [Preorder β]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} (h : IsOwnTransferUpperContinuous G u) :
    IsOwnTransferWeaklyUpperContinuous G u :=
  fun i s hs ↦ (h i s hs).isTransferWeaklyUpperContinuousOn

/-- Own-upper-pseudocontinuity: every unilateral payoff section is upper pseudo-continuous
on `G i`. -/
def IsOwnUpperPseudocontinuous (G : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) : Prop :=
  ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
    IsUpperPseudocontinuousOn (fun z ↦ u i (Function.update s i z)) (G i)
/-- Definitional equality for `IsOwnUpperPseudocontinuous`. -/
theorem isOwnUpperPseudocontinuous_def (G : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) :
    IsOwnUpperPseudocontinuous G u = (∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
      IsUpperPseudocontinuousOn (fun z ↦ u i (Function.update s i z)) (G i)) := rfl
/-- Characterization of `IsOwnUpperPseudocontinuous`. -/
@[simp, grind =] theorem isOwnUpperPseudocontinuous_iff {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} : IsOwnUpperPseudocontinuous G u ↔
      ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
        IsUpperPseudocontinuousOn (fun z ↦ u i (Function.update s i z)) (G i) := Iff.rfl
/-- Own-upper-pseudocontinuity is hereditary on arbitrary subgames `S ⊆ G`. -/
theorem IsOwnUpperPseudocontinuous.mono {G S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (h : IsOwnUpperPseudocontinuous G u) (hsub : ∀ j, S j ⊆ G j) :
    IsOwnUpperPseudocontinuous S u := fun i s hs ↦ (h i s fun j hj ↦ hsub j (hs j hj)).mono (hsub i)
/-- Every own-upper-pseudocontinuous game is own-transfer upper continuous. -/
theorem IsOwnUpperPseudocontinuous.isOwnTransferUpperContinuous {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (h : IsOwnUpperPseudocontinuous G u) :
    IsOwnTransferUpperContinuous G u := fun i s hs ↦ (h i s hs).isTransferUpperContinuousOn

private lemma isClosed_weaklyDominatesRel_of_isUpperPseudocontinuousOn
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    (hupc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      IsUpperPseudocontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    {z : X i} (hz : z ∈ G i) : IsClosed {w : ↥(G i) | WeaklyDominatesRel H u i w.1 z} := by
  have hEq : {w : ↥(G i) | WeaklyDominatesRel H u i w.1 z} =
      ⋂ s : {s : ∀ j, X j // ∀ j, j ≠ i → s j ∈ H j},
        {w : ↥(G i) | (G i).domRestrict (fun v ↦ u i (Function.update s.1 i v)) ⟨z, hz⟩ ≤
          (G i).domRestrict (fun v ↦ u i (Function.update s.1 i v)) w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.domRestrict_apply,
      weaklyDominatesRel_iff, Subtype.forall]
  rw [hEq]
  exact isClosed_iInter fun s ↦ isUpperPseudocontinuous_iff_isClosed_le.mp
    (isUpperPseudocontinuous_domRestrict_iff.mpr (hupc s.1 s.2)) ⟨z, hz⟩

/-- Every compact own-upper-pseudocontinuous game satisfies Property K relative to `H ⊆ G`. -/
theorem IsOwnUpperPseudocontinuous.hasPropertyK {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ i, IsCompact (G i)) (hupc : IsOwnUpperPseudocontinuous G u)
    (hsub : ∀ j, H j ⊆ G j) : HasPropertyK G H u := fun i y hy ↦ by
  have : CompactSpace ↥(G i) := isCompact_iff_compactSpace.mp (hcomp i)
  have himg : Subtype.val '' {w : ↥(G i) | WeaklyDominatesRel H u i w.1 y} =
      {z ∈ G i | WeaklyDominatesRel H u i z y} :=
    Set.ext fun z ↦ ⟨fun ⟨⟨_, hw⟩, hd, rfl⟩ ↦ ⟨hw, hd⟩, fun ⟨hz, hd⟩ ↦ ⟨⟨z, hz⟩, hd, rfl⟩⟩
  exact ⟨y, hy, WeaklyDominatesRel.refl, himg ▸
    (isClosed_weaklyDominatesRel_of_isUpperPseudocontinuousOn
      (fun s hs ↦ hupc i s fun j hj ↦ hsub j (hs j hj)) hy).isCompact.image
      continuous_subtype_val⟩

/-- Own-upper-semicontinuity: every unilateral payoff section is upper semicontinuous on `G i`.
-/
def IsOwnUpperSemicontinuous (G : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) : Prop :=
  ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
    UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i)
/-- Definitional equality for `IsOwnUpperSemicontinuous`. -/
theorem isOwnUpperSemicontinuous_def (G : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) :
    IsOwnUpperSemicontinuous G u = (∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i)) := rfl
/-- Characterization of `IsOwnUpperSemicontinuous`. -/
@[simp, grind =] theorem isOwnUpperSemicontinuous_iff {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} : IsOwnUpperSemicontinuous G u ↔
      ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
        UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i) := Iff.rfl
/-- Every own-upper-semicontinuous game is own-upper-pseudocontinuous. -/
theorem IsOwnUpperSemicontinuous.isOwnUpperPseudocontinuous {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (h : IsOwnUpperSemicontinuous G u) :
    IsOwnUpperPseudocontinuous G u := fun i s hs ↦ (h i s hs).isUpperPseudocontinuousOn

end GamePredicates

section PropertyMPredicate
variable {α β : Type*} [TopologicalSpace α]

/-- Superlevel frontier majorant property (Property $\mathcal{M}$) on a subset `s`: whenever
`y, x ∈ s` satisfy `x ∈ closure {z ∈ s | u y ≤ u z}` and `¬ u y ≤ u x`, there exists `x' ∈ s`
with `u x < u x'`. -/
def HasPropertyM [Preorder β] (u : α → β) (s : Set α) : Prop :=
  ∀ y ∈ s, ∀ x ∈ s, x ∈ closure {z ∈ s | u y ≤ u z} → ¬ u y ≤ u x → ∃ x' ∈ s, u x < u x'
/-- Definitional equality for `HasPropertyM`. -/
theorem hasPropertyM_def [Preorder β] (u : α → β) (s : Set α) :
    HasPropertyM u s = (∀ y ∈ s, ∀ x ∈ s,
      x ∈ closure {z ∈ s | u y ≤ u z} → ¬ u y ≤ u x → ∃ x' ∈ s, u x < u x') := rfl
/-- Explicit characterization of `HasPropertyM`. -/
@[simp, grind =] theorem hasPropertyM_iff [Preorder β] {u : α → β} {s : Set α} :
    HasPropertyM u s ↔ ∀ y ∈ s, ∀ x ∈ s,
      x ∈ closure {z ∈ s | u y ≤ u z} → ¬ u y ≤ u x → ∃ x' ∈ s, u x < u x' := Iff.rfl
/-- Every map into a linear order automatically satisfies `HasPropertyM` on every subset. -/
theorem hasPropertyM_of_linearOrder {γ : Type*} [LinearOrder γ] (u : α → γ) (s : Set α) :
    HasPropertyM u s :=
  fun y hy _ _ _ hnyx ↦ ⟨y, hy, not_le.mp hnyx⟩

end PropertyMPredicate

end GameContinuityAndDominationProperties

/-! ### 2. Dufwenberg–Stegeman lemma, Property K maximal dominators, and piecewise witness -/

section DufwenbergStegemanAndPropertyK

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι]

private lemma iteratedPureReduction_stage_sub [Preorder β] {u : ι → (∀ j, X j) → β}
    {G : ∀ i, Set (X i)} {A : ℕ → ∀ i, Set (X i)} (hA0 : A 0 = G)
    (hAstep : ∀ t, IsPureReduction u (A t) (A (t + 1))) (t : ℕ) (i : ι) : A t i ⊆ G i := by
  induction t with
  | zero => rw [hA0]
  | succ t ih => exact ((hAstep t).subset i).trans ih

private lemma directed_weaklyDominatesRel_of_chain [Preorder β] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {α Y : Type*} (val : α → X i) (C : Set α)
    (hC : IsChain (fun a b ↦ a = b ∨ StrictDominatesRel H u i (val b) (val a)) C)
    {F : C → Set Y} (hF_mono : ∀ ⦃c₁ c₂ : C⦄,
      WeaklyDominatesRel H u i (val c₂.1) (val c₁.1) → F c₂ ⊆ F c₁) :
    Directed (· ⊇ ·) F := fun c₁ c₂ ↦ by
  by_cases h12 : c₁ = c₂
  · subst h12; exact ⟨c₁, Set.Subset.rfl, Set.Subset.rfl⟩
  · rcases hC c₁.2 c₂.2 (fun h ↦ h12 (Subtype.ext h)) with (heq | h) | (heq | h)
    · exact ⟨c₂, hF_mono (heq ▸ WeaklyDominatesRel.refl), Set.Subset.rfl⟩
    · exact ⟨c₂, hF_mono h.weaklyDominatesRel, Set.Subset.rfl⟩
    · exact ⟨c₁, Set.Subset.rfl, hF_mono (heq ▸ WeaklyDominatesRel.refl)⟩
    · exact ⟨c₁, Set.Subset.rfl, hF_mono h.weaklyDominatesRel⟩

private lemma exists_maximal_strictDominatesRel_of_chain_inter [Preorder β]
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι} {y x : X i} (P : X i → Prop)
    (hstep : ∀ m ∈ G i, ∃ z₁ ∈ G i, WeaklyDominatesRel H u i z₁ m ∧ P z₁)
    (hchain : ∀ C : Set {z : X i // z ∈ G i ∧ WeaklyDominatesRel H u i z y ∧ P z},
      C.Nonempty → IsChain (fun a b ↦ a = b ∨ StrictDominatesRel H u i b.1 a.1) C →
      ∃ m ∈ G i, ∀ c ∈ C, WeaklyDominatesRel H u i m c.1)
    (hy : y ∈ G i) (hdom : StrictDominatesRel H u i y x) :
    ∃ zStar ∈ G i, (∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) ∧
      StrictDominatesRel H u i zStar x := by
  let S := {z : X i // z ∈ G i ∧ WeaklyDominatesRel H u i z y ∧ P z}
  let r : S → S → Prop := fun a b ↦ a = b ∨ StrictDominatesRel H u i b.1 a.1
  have hr_trans : ∀ {a b c : S}, r a b → r b c → r a c := by
    rintro a b c (rfl | hba) (rfl | hcb)
    · exact Or.inl rfl
    · exact Or.inr hcb
    · exact Or.inr hba
    · exact Or.inr (hcb.trans hba)
  have hbounded : ∀ C : Set S, IsChain r C → ∃ ub : S, ∀ a ∈ C, r a ub := fun C hCchain ↦ by
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · obtain ⟨z₀, hz₀G, hz₀y, hPz₀⟩ := hstep y hy
      exact ⟨⟨z₀, hz₀G, hz₀y, hPz₀⟩, fun _ ha ↦ ha.elim⟩
    · by_cases hmax : ∃ m ∈ C, ∀ a ∈ C, r a m
      · obtain ⟨m, _, hm⟩ := hmax; exact ⟨m, hm⟩
      · push Not at hmax
        obtain ⟨m, hmG, hmc⟩ := hchain C hCne hCchain
        obtain ⟨z₁, hz₁G, hz₁m, hPz₁⟩ := hstep m hmG; obtain ⟨c₀, hc₀⟩ := hCne
        refine ⟨⟨z₁, hz₁G, (hz₁m.trans (hmc c₀ hc₀)).trans c₀.2.2.1, hPz₁⟩, fun c hc ↦ ?_⟩
        obtain ⟨a, haC, hnac⟩ := hmax c hc; have hca_ne : c ≠ a := fun h ↦ hnac (Or.inl h.symm)
        have hca : StrictDominatesRel H u i a.1 c.1 := by
          rcases hCchain hc haC hca_ne with (rfl | h) | h <;>
            first | exact (hca_ne rfl).elim | exact h | exact (hnac h).elim
        exact Or.inr ((hz₁m.trans (hmc a haC)).trans_strict hca)
  obtain ⟨zStar, hzStar⟩ := exists_maximal_of_chains_bounded hbounded hr_trans
  refine ⟨zStar.1, zStar.2.1, fun z hzG hzdom ↦ ?_, zStar.2.2.1.trans_strict hdom⟩
  obtain ⟨w₀, hw₀G, hw₀z, hPw₀⟩ := hstep z hzG
  have hw₀Star : StrictDominatesRel H u i w₀ zStar.1 := hw₀z.trans_strict hzdom
  rcases hzStar ⟨w₀, hw₀G, hw₀Star.weaklyDominatesRel.trans zStar.2.2.1, hPw₀⟩
      (Or.inr hw₀Star) with heq | hStarw
  · have hweq : w₀ = zStar.1 := congrArg Subtype.val heq
    rw [hweq] at hw₀Star; exact StrictDominatesRel.irrefl hw₀Star
  · exact hw₀Star.asymm hStarw

section GameLemmas
variable [∀ j, TopologicalSpace (X j)]

/-- **Dufwenberg–Stegeman Lemma**: for `G →* H` of a compact own-upper-semicontinuous game `G`,
if `y ∈ G i` strictly dominates `x` relative to `H`, then there exists `zStar ∈ H i` strictly
dominating `x` relative to `H` and undominated in `G i`. -/
theorem lemma2_dufwenberg_stegeman {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ i, IsCompact (G i)) (husc : IsOwnUpperSemicontinuous G u)
    (hiter : IsIteratedPureReduction u G H) {i : ι} {y x : X i}
    (hy : y ∈ G i) (hdom : StrictDominatesRel H u i y x) :
    ∃ zStar ∈ H i, (∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) ∧
      StrictDominatesRel H u i zStar x :=
  IsCompact.exists_mem_maximal_strictDominatesRel_of_upperSemicontinuousOn (hcomp i)
    (fun s hs ↦ husc i s fun j hj ↦ hiter.subset j (hs j hj)) hiter hy hdom

/-- **Zorn maximal dominator under Property K**: on a Hausdorff strategy space `X i`, if
`(G, H, u)` satisfies Property K and `y ∈ G i` strictly dominates `x` relative to `H`, then there
exists `zStar ∈ G i` strictly dominating `x` relative to `H` and undominated in `G i`. -/
theorem HasPropertyK.exists_maximal_strictDominatesRel [Preorder β] {G H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} (hK : HasPropertyK G H u) {i : ι} [T2Space (X i)] {y x : X i}
    (hy : y ∈ G i) (hdom : StrictDominatesRel H u i y x) :
    ∃ zStar ∈ G i, (∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) ∧
      StrictDominatesRel H u i zStar x :=
  exists_maximal_strictDominatesRel_of_chain_inter
    (fun z ↦ IsCompact {w ∈ G i | WeaklyDominatesRel H u i w z}) (hK i) (fun C hCne hCchain ↦ by
      let _ : Nonempty C := hCne.to_subtype
      let F : C → Set (X i) := fun c ↦ {w ∈ G i | WeaklyDominatesRel H u i w c.1.1}
      obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
        (directed_weaklyDominatesRel_of_chain Subtype.val C hCchain
          fun _ _ hw _ hx ↦ ⟨hx.1, hx.2.trans hw⟩)
        (fun c ↦ ⟨c.1.1, c.1.2.1, WeaklyDominatesRel.refl⟩) (fun c ↦ c.1.2.2.2)
        (fun c ↦ c.1.2.2.2.isClosed)
      obtain ⟨c₀, hc₀⟩ := hCne
      exact ⟨m, (Set.mem_iInter.mp hm ⟨c₀, hc₀⟩).1, fun c hc ↦ (Set.mem_iInter.mp hm ⟨c, hc⟩).2⟩)
    hy hdom

/-- **Property K maximal dominator lemma for iterated reductions**: on Hausdorff strategy
spaces, if `G →* H` and `(G, H, u)` has Property K, then any `y ∈ G i` strictly dominating `x`
relative to `H` yields an undominated dominator `zStar ∈ H i` of `x`. -/
theorem lemma3_propertyK [Preorder β] {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hK : HasPropertyK G H u) (hiter : IsIteratedPureReduction u G H) {i : ι} [T2Space (X i)]
    {y x : X i} (hy : y ∈ G i) (hdom : StrictDominatesRel H u i y x) :
    ∃ zStar ∈ H i, (∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) ∧
      StrictDominatesRel H u i zStar x :=
  let ⟨zStar, hzG, hmax, hzdom⟩ := hK.exists_maximal_strictDominatesRel hy hdom
  ⟨zStar, mem_of_isIteratedPureReduction_of_not_strictDominatesRel hiter hdom.1 hzG hmax,
    hmax, hzdom⟩

/-- **Property K maximal dominator corollary**: on Hausdorff strategy spaces, if `(G, G, u)`
has Property K and `y ∈ G i` strictly dominates `x` relative to `G`, then there exists an
undominated dominator `zStar ∈ G i` of `x`. -/
theorem corollary1_propertyK [Preorder β] {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hK : HasPropertyK G G u) {i : ι} [T2Space (X i)]
    {y x : X i} (hy : y ∈ G i) (hdom : StrictDominatesRel G u i y x) :
    ∃ zStar ∈ G i, (∀ z ∈ G i, ¬ StrictDominatesRel G u i z zStar) ∧
      StrictDominatesRel G u i zStar x :=
  lemma3_propertyK hK (IsIteratedPureReduction.refl u G) hy hdom

/-- **Gilboa–Kalai–Zemel reduction bridge under Property K**: on Hausdorff strategy spaces,
every nonempty iterated pure reduction `G →* H` satisfying `HasPropertyK G H u` is a
Gilboa–Kalai–Zemel reduction `G ⇒ H`. -/
theorem HasPropertyK.isGKZReduction_of_isIteratedPureReduction [Preorder β] [∀ j, T2Space (X j)]
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} (hK : HasPropertyK G H u)
    (hiter : IsIteratedPureReduction u G H) (hne : ∀ j, (H j).Nonempty) : IsGKZReduction u G H := by
  have hsub := hiter.subset; obtain ⟨A, hA0, hAstep, hAi⟩ := hiter
  refine ⟨hsub, fun i x hxG hxH ↦ ?_⟩
  have hex : ∃ t, x ∈ A t i ∧ x ∉ A (t + 1) i := by
    classical
    have hnex : ∃ t, x ∉ A t i := not_forall.mp fun hall ↦ hxH (hAi i ▸ Set.mem_iInter.mpr hall)
    let t₀ := Nat.find hnex; have ht₀_not : x ∉ A t₀ i := Nat.find_spec hnex
    cases h0 : t₀ with
    | zero => rw [h0, hA0] at ht₀_not; exact (ht₀_not hxG).elim
    | succ k => exact ⟨k, by_contra fun hk ↦ by have hle := Nat.find_min' hnex hk; omega,
        h0 ▸ ht₀_not⟩
  obtain ⟨t, hxAt, hxAt1⟩ := hex; obtain ⟨y, hyAt, hydom⟩ := (hAstep t).2 i x hxAt hxAt1
  obtain ⟨zStar, hzH, _, hzdom⟩ := lemma3_propertyK hK ⟨A, hA0, hAstep, hAi⟩
    (iteratedPureReduction_stage_sub hA0 hAstep t i hyAt)
    (hydom.mono (fun j _ ↦ hAi j ▸ Set.iInter_subset (fun s ↦ A s j) t) fun j _ ↦ hne j)
  exact ⟨zStar, hzH, hzdom⟩

end GameLemmas

/-- Strategy space profile `G₁ = G₂ = [0, 2]` for the piecewise discontinuous payoff example on
`[0, 2]`. -/
def example1G (_i : Fin 2) : Set ℝ := Set.Icc (0 : ℝ) 2

/-- Subgame profile `H₁ = H₂ = [0, 1]` for the piecewise discontinuous payoff example on `[0, 2]`.
-/
def example1H (_i : Fin 2) : Set ℝ := Set.Icc (0 : ℝ) 1

/-- Piecewise payoff function `1` at `0`, `2` on `(0, 1)`, and `x + 1` on `[1, 2]`. -/
noncomputable def example1Payoff (i : Fin 2) (s : Fin 2 → ℝ) : ℝ :=
  if s i = 0 then 1 else if s i < 1 then 2 else s i + 1
/-- Definitional equality for `example1Payoff`. -/
theorem example1Payoff_def (i : Fin 2) (s : Fin 2 → ℝ) :
    example1Payoff i s = if s i = 0 then 1 else if s i < 1 then 2 else s i + 1 := rfl
/-- Evaluation lemma for `example1Payoff`. -/
@[simp, grind =] theorem example1Payoff_apply {i : Fin 2} {s : Fin 2 → ℝ} :
    example1Payoff i s = if s i = 0 then 1 else if s i < 1 then 2 else s i + 1 := rfl

private lemma example1Payoff_zero (i : Fin 2) (s : Fin 2 → ℝ) :
    example1Payoff i (Function.update s i 0) = 1 := by
  simp only [example1Payoff_apply, Function.update_self, ↓reduceIte]
private lemma example1Payoff_of_pos_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (i : Fin 2) (s : Fin 2 → ℝ) : example1Payoff i (Function.update s i x) = 2 := by
  simp only [example1Payoff_apply, Function.update_self]; rw [ite_eq_right hx0.ne', ite_eq_left hx1]
private lemma example1Payoff_of_one_le {x : ℝ} (hx1 : 1 ≤ x) (i : Fin 2) (s : Fin 2 → ℝ) :
    example1Payoff i (Function.update s i x) = x + 1 := by
  simp only [example1Payoff_apply, Function.update_self]
  rw [ite_eq_right (by linarith), ite_eq_right hx1.not_gt]
private lemma example1Payoff_le_three {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 2)
    (i : Fin 2) (s : Fin 2 → ℝ) : example1Payoff i (Function.update s i z) ≤ 3 := by
  simp only [example1Payoff_apply, Function.update_self]; split_ifs <;> linarith [hz.2]
private lemma example1Payoff_one_le (z : ℝ) (i : Fin 2) (s : Fin 2 → ℝ) :
    1 ≤ example1Payoff i (Function.update s i z) := by
  simp only [example1Payoff_apply, Function.update_self]
  split_ifs with h0 h1
  · exact le_rfl
  · norm_num
  · linarith [not_lt.mp h1]

/-- Every unilateral payoff section in `example1Payoff` is weakly transfer upper continuous on
`[0, 2]`, attaining its global maximum `3` at `x' = 2`. -/
theorem example1_isOwnTransferWeaklyUpperContinuous :
    IsOwnTransferWeaklyUpperContinuous example1G example1Payoff := by
  intro i s _ x _ y _ _
  refine ⟨2, ⟨by norm_num, le_rfl⟩, Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_⟩
  dsimp only; rw [example1Payoff_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact (example1Payoff_le_three hz i s).trans (by norm_num)

/-- Each unilateral payoff section in `example1Payoff` fails upper semicontinuity at `0` on
`[0, 2]`. -/
theorem example1_not_upperSemicontinuous_zero (i : Fin 2) (s : Fin 2 → ℝ) :
    ¬ UpperSemicontinuousWithinAt
      (fun z ↦ example1Payoff i (Function.update s i z)) (example1G i) 0 := by
  intro h
  have hlt0 : example1Payoff i (Function.update s i 0) < 3 / 2 := by
    rw [example1Payoff_zero]; norm_num
  obtain ⟨U, hUo, h0U, hUs⟩ := mem_nhdsWithin.mp (h (3 / 2) hlt0)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  let z : ℝ := min (δ / 2) (1 / 2)
  have hz_pos : 0 < z := lt_min (half_pos hδ) (by norm_num)
  have hval : example1Payoff i (Function.update s i z) < 3 / 2 := hUs ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)),
    hz_pos.le, by linarith [min_le_right (δ / 2) (1 / 2)]⟩
  rw [example1Payoff_of_pos_of_lt_one hz_pos ((min_le_right _ _).trans_lt (by norm_num))] at hval
  linarith

/-- Each unilateral payoff section in `example1Payoff` is not upper semicontinuous on `[0, 2]`.
-/
theorem example1_not_upperSemicontinuousOn (i : Fin 2) (s : Fin 2 → ℝ) :
    ¬ UpperSemicontinuousOn (fun z ↦ example1Payoff i (Function.update s i z)) (example1G i) :=
  fun h ↦ example1_not_upperSemicontinuous_zero i s (h 0 ⟨le_rfl, by norm_num⟩)

private lemma example1_weaklyDominatesRel_iff {i : Fin 2} {z w : ℝ} :
    WeaklyDominatesRel example1H example1Payoff i z w ↔
      example1Payoff i (Function.update (fun _ ↦ 0) i w) ≤
        example1Payoff i (Function.update (fun _ ↦ 0) i z) := by
  rw [weaklyDominatesRel_iff]
  refine ⟨fun h ↦ h (fun _ ↦ 0) fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun h s _ ↦ ?_⟩
  simpa only [example1Payoff_apply, Function.update_self] using h

private lemma example1_upperSet_Icc {i : Fin 2} {a : ℝ} (ha1 : 1 < a) :
    {z ∈ example1G i | WeaklyDominatesRel example1H example1Payoff i z a} = Set.Icc a 2 := by
  ext z; simp only [Set.mem_ofPred_eq, example1G, Set.mem_Icc, example1_weaklyDominatesRel_iff]
  rw [example1Payoff_of_one_le ha1.le]
  refine ⟨fun ⟨⟨hz0, hz2⟩, hle⟩ ↦ ⟨by_contra fun hlt ↦ ?_, hz2⟩,
    fun ⟨haz, hz2⟩ ↦ ⟨⟨by linarith, hz2⟩, ?_⟩⟩
  · have hlt' : z < a := not_le.mp hlt
    by_cases hz_zero : z = 0
    · subst hz_zero; rw [example1Payoff_zero] at hle; linarith
    · by_cases hz1 : z < 1
      · rw [example1Payoff_of_pos_of_lt_one (lt_of_le_of_ne hz0 (Ne.symm hz_zero)) hz1] at hle
        linarith
      · rw [example1Payoff_of_one_le (not_lt.mp hz1)] at hle; linarith
  · rw [example1Payoff_of_one_le (ha1.le.trans haz)]; linarith

/-- `(example1G, example1H, example1Payoff)` satisfies Property K. Note that for `y ∈ (0, 1]`,
`z₀ = 3/2` has compact dominance superlevel `[3/2, 2]`. -/
theorem example1_hasPropertyK : HasPropertyK example1G example1H example1Payoff := by
  intro i y hy
  by_cases hy0 : y = 0
  · subst hy0; refine ⟨0, ⟨le_rfl, by norm_num⟩, WeaklyDominatesRel.refl, ?_⟩
    have hEq : {z ∈ example1G i | WeaklyDominatesRel example1H example1Payoff i z 0} =
        Set.Icc (0 : ℝ) 2 := Set.ext fun z ↦ by
      simp only [Set.mem_ofPred_eq, example1G, example1_weaklyDominatesRel_iff, example1Payoff_zero]
      exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, example1Payoff_one_le z i (fun _ ↦ 0)⟩⟩
    exact hEq ▸ isCompact_Icc
  · by_cases hy1 : y ≤ 1
    · refine ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_,
        (example1_upperSet_Icc (by norm_num : (1 : ℝ) < 3 / 2)) ▸ isCompact_Icc⟩
      rw [example1_weaklyDominatesRel_iff, example1Payoff_of_one_le (by norm_num : (1 : ℝ) ≤ 3 / 2)]
      by_cases hylt : y < 1
      · rw [example1Payoff_of_pos_of_lt_one (lt_of_le_of_ne hy.1 (Ne.symm hy0)) hylt]; norm_num
      · rw [le_antisymm hy1 (not_lt.mp hylt), example1Payoff_of_one_le le_rfl]; norm_num
    · exact ⟨y, hy, WeaklyDominatesRel.refl,
        (example1_upperSet_Icc (not_le.mp hy1)) ▸ isCompact_Icc⟩

/-- In `example1Payoff`, every `x` strictly dominated in `example1H` by some `y ∈ [0, 2]` is
strictly dominated by `zStar = 2 ∈ [0, 2]`, which is undominated on `[0, 2]`. -/
theorem example1_maximal_dominator {i : Fin 2} {y x : ℝ} (hy : y ∈ example1G i)
    (hdom : StrictDominatesRel example1H example1Payoff i y x) :
    ∃ zStar ∈ example1G i,
      (∀ z ∈ example1G i, ¬ StrictDominatesRel example1H example1Payoff i z zStar) ∧
      StrictDominatesRel example1H example1Payoff i zStar x := by
  refine ⟨2, ⟨by norm_num, le_rfl⟩, fun z hz hzdom ↦ ?_, hdom.1, fun s hs ↦ ?_⟩
  · have hlt := hzdom.lt_of_mem (s := fun _ ↦ 0) fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
    rw [example1Payoff_of_one_le (by norm_num : (1 : ℝ) ≤ 2)] at hlt
    linarith [example1Payoff_le_three hz i (fun _ ↦ 0)]
  · have hlt := hdom.lt_of_mem hs; have hy_le := example1Payoff_le_three hy i s
    rw [example1Payoff_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]; linarith

end DufwenbergStegemanAndPropertyK

/-! ### 3. Repaired maximal-dominator lemmas and the Dirichlet Property M witness -/

section RepairedCorollariesAndPropertyM

section RepairedGameLemmas
variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι] [∀ j, TopologicalSpace (X j)]

/-- **Repaired iterated maximal dominator lemma (own-upper-pseudocontinuous form)**: without
Hausdorff separation, for any `G →* H` of a compact own-upper-pseudocontinuous game `(G, u)`,
any `y ∈ G i` strictly dominating `x` relative to `H` yields an undominated dominator
`zStar ∈ H i` of `x`. -/
theorem lemma4_repaired_upc {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ i, IsCompact (G i)) (hupc : IsOwnUpperPseudocontinuous G u)
    (hiter : IsIteratedPureReduction u G H) {i : ι} {y x : X i}
    (hy : y ∈ G i) (hdom : StrictDominatesRel H u i y x) :
    ∃ zStar ∈ H i, (∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) ∧
      StrictDominatesRel H u i zStar x := by
  have : CompactSpace ↥(G i) := isCompact_iff_compactSpace.mp (hcomp i)
  have hupcH : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      IsUpperPseudocontinuousOn (fun z ↦ u i (Function.update s i z)) (G i) :=
    fun s hs ↦ hupc i s fun j hj ↦ hiter.subset j (hs j hj)
  obtain ⟨zStar, hzG, hmax, hzdom⟩ := exists_maximal_strictDominatesRel_of_chain_inter
    (G := G) (H := H) (u := u) (fun _ ↦ True)
    (fun m hm ↦ ⟨m, hm, WeaklyDominatesRel.refl, trivial⟩) (fun C hCne hCchain ↦ by
      let _ : Nonempty C := hCne.to_subtype
      let F : C → Set ↥(G i) := fun c ↦ {w : ↥(G i) | WeaklyDominatesRel H u i w.1 c.1.1}
      have hF_cl : ∀ c : C, IsClosed (F c) := fun c ↦
        isClosed_weaklyDominatesRel_of_isUpperPseudocontinuousOn hupcH c.1.2.1
      obtain ⟨⟨m, hmG⟩, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
        (directed_weaklyDominatesRel_of_chain Subtype.val C hCchain
          fun _ _ hw _ hx ↦ hx.trans hw) (fun c ↦ ⟨⟨c.1.1, c.1.2.1⟩, WeaklyDominatesRel.refl⟩)
        (fun c ↦ (hF_cl c).isCompact) hF_cl
      exact ⟨m, hmG, fun c hc ↦ Set.mem_iInter.mp hm ⟨c, hc⟩⟩) hy hdom
  exact ⟨zStar, mem_of_isIteratedPureReduction_of_not_strictDominatesRel hiter hdom.1 hzG hmax,
    hmax, hzdom⟩

/-- **Repaired dominance maximality corollary (own-upper-pseudocontinuous form)**: without
Hausdorff separation, in a compact own-upper-pseudocontinuous game `(G, u)`, any `y ∈ G i`
strictly dominating `x` yields an undominated dominator `zStar ∈ G i` of `x`. -/
theorem corollary2_repaired_upc {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ i, IsCompact (G i)) (hupc : IsOwnUpperPseudocontinuous G u)
    {i : ι} {y x : X i} (hy : y ∈ G i) (hdom : StrictDominatesRel G u i y x) :
    ∃ zStar ∈ G i, (∀ z ∈ G i, ¬ StrictDominatesRel G u i z zStar) ∧
      StrictDominatesRel G u i zStar x :=
  lemma4_repaired_upc hcomp hupc (IsIteratedPureReduction.refl u G) hy hdom

/-- **Repaired dominance maximality corollary (Property K form)**: on Hausdorff strategy
spaces, if `(G, G, u)` has Property K and `y ∈ G i` strictly dominates `x` relative to `G`,
then there exists an undominated dominator `zStar ∈ G i` of `x`. -/
theorem corollary2_repaired_propertyK [Preorder β] {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} (hK : HasPropertyK G G u) {i : ι} [T2Space (X i)] {y x : X i}
    (hy : y ∈ G i) (hdom : StrictDominatesRel G u i y x) :
    ∃ zStar ∈ G i, (∀ z ∈ G i, ¬ StrictDominatesRel G u i z zStar) ∧
      StrictDominatesRel G u i zStar x :=
  hK.exists_maximal_strictDominatesRel hy hdom

/-- **Repaired maximal dominator corollary (own-upper-pseudocontinuous form)**: in a compact
own-upper-pseudocontinuous game `(G, u)`, any `y ∈ G i` strictly dominating `x` relative to `G`
admits an undominated dominator `zStar ∈ G i` of `x`. -/
theorem corollary3_repaired_upc {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ i, IsCompact (G i)) (hupc : IsOwnUpperPseudocontinuous G u)
    {i : ι} {y x : X i} (hy : y ∈ G i) (hdom : StrictDominatesRel G u i y x) :
    ∃ zStar ∈ G i, (∀ z ∈ G i, ¬ StrictDominatesRel G u i z zStar) ∧
      StrictDominatesRel G u i zStar x :=
  lemma4_repaired_upc hcomp hupc (IsIteratedPureReduction.refl u G) hy hdom

end RepairedGameLemmas

/-- The Dirichlet indicator on `[0, 1]` is weakly transfer upper continuous. -/
theorem example2_dirichlet_transferWeaklyUsc :
    IsTransferWeaklyUpperContinuousOn dirichletIndicator (Set.Icc (0 : ℝ) 1) :=
  isTransferWeaklyUpperContinuousOn_dirichletIndicator
/-- The Dirichlet indicator on `[0, 1]` satisfies Property $\mathcal{M}$. -/
theorem example2_dirichlet_hasPropertyM :
    HasPropertyM dirichletIndicator (Set.Icc (0 : ℝ) 1) := by
  intro y _ x _ _ hnle
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [dirichletIndicator_zero]
  exact (not_le.mp hnle).trans_le (dirichletIndicator_le_one y)
/-- The Dirichlet indicator on `[0, 1]` fails upper semicontinuity. -/
theorem example2_dirichlet_not_upperSemicontinuous :
    ¬ UpperSemicontinuousOn dirichletIndicator (Set.Icc (0 : ℝ) 1) :=
  not_upperSemicontinuousOn_dirichletIndicator

end RepairedCorollariesAndPropertyM

/-! ### 4. Dufwenberg–Stegeman uniqueness and existence theorems -/

section DufwenbergStegemanTheorems

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι]

private lemma subset_of_isIteratedPureReduction_of_maximal [Preorder β]
    {u : ι → (∀ j, X j) → β} {G H₁ H₂ : ∀ i, Set (X i)}
    (h₁ : IsIteratedPureReduction u G H₁) (h₂ : IsMaximalPureReduction u G H₂)
    (hne₂ : ∀ j, (H₂ j).Nonempty)
    (hlemma : ∀ i, ∀ y ∈ G i, ∀ x : X i, StrictDominatesRel H₂ u i y x →
      ∃ zStar ∈ H₂ i, (∀ z ∈ G i, ¬ StrictDominatesRel H₂ u i z zStar) ∧
        StrictDominatesRel H₂ u i zStar x) : ∀ i, H₂ i ⊆ H₁ i := by
  obtain ⟨A, hA0, hAstep, hAi⟩ := h₁
  have hsub_t : ∀ t i, H₂ i ⊆ A t i := fun t ↦ by
    induction t with
    | zero => rw [hA0]; exact h₂.1.subset
    | succ t ih =>
      intro i x hx; by_contra hnx
      obtain ⟨y, hyAt, hdom⟩ := (hAstep t).2 i x (ih i hx) hnx
      obtain ⟨zStar, hzH₂, _, hzdom⟩ := hlemma i y
        (iteratedPureReduction_stage_sub hA0 hAstep t i hyAt) x
        (hdom.mono (fun j _ ↦ ih j) fun j _ ↦ hne₂ j)
      exact h₂.not_strictDominatesRel hzH₂ hx hzdom
  exact fun i _ hx ↦ hAi i ▸ Set.mem_iInter.mpr fun t ↦ hsub_t t i hx

section DufwenbergStegemanMain
variable [∀ j, TopologicalSpace (X j)]

private lemma continuousOn_update_slice {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
      ContinuousOn (fun z ↦ u i (Function.update s i z)) (G i) := fun i s hs ↦
  (hcont i).comp (continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hji]; exact continuous_const).continuousOn
    fun z hz j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using hz
      · simpa only [Function.update_of_ne hji] using hs j hji

/-- **Dufwenberg–Stegeman uniqueness theorem**: for a compact own-upper-semicontinuous game
`(G, u)`, any nonempty maximal `(→*)`-reduction `M` is the unique maximal `(→*)`-reduction
of `G` (and in particular every maximal `(→*)`-reduction is nonempty). -/
theorem theorem2a_dufwenberg_stegeman {G M H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ i, IsCompact (G i)) (husc : IsOwnUpperSemicontinuous G u)
    (hmaxM : IsMaximalPureReduction u G M) (hneM : ∀ i, (M i).Nonempty)
    (hmaxH : IsMaximalPureReduction u G H) : H = M :=
  hmaxH.eq_of_nonempty_of_upperSemicontinuousOn hmaxM
    (fun i ↦ let ⟨x, hx⟩ := hneM i; ⟨x, subset_of_isIteratedPureReduction_of_maximal hmaxH.1 hmaxM
      hneM (fun _ _ hy _ hdom ↦ lemma2_dufwenberg_stegeman hcomp husc hmaxM.1 hy hdom) i hx⟩)
    hneM hcomp husc

/-- **Dufwenberg–Stegeman existence and uniqueness theorem**: every compact jointly continuous
game `(G, u)` with nonempty strategy sets admits a unique maximal `(→*)`-reduction `M`;
moreover, `M` is nonempty, compact, and continuous. -/
theorem theorem2b_dufwenberg_stegeman {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hne : ∀ i, (G i).Nonempty) (hcomp : ∀ i, IsCompact (G i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∃ M : ∀ i, Set (X i), IsMaximalPureReduction u G M ∧
      (∀ H, IsMaximalPureReduction u G H → H = M) ∧
      (∀ i, (M i).Nonempty) ∧ (∀ i, IsCompact (M i)) ∧
      ∀ i, ContinuousOn (u i) (Set.pi Set.univ M) := by
  obtain ⟨M, hMprop, hMmax⟩ := exists_isMaximalPureReduction_of_continuousOn hcomp hne hcont
  refine ⟨M, hMmax, fun _ hHmax ↦ theorem2a_dufwenberg_stegeman hcomp
    (fun i s hs ↦ (continuousOn_update_slice hcont i s hs).upperSemicontinuousOn)
    hMmax (fun i ↦ (hMprop i).2) hHmax, fun i ↦ (hMprop i).2, fun i ↦ (hMprop i).1,
    fun i ↦ (hcont i).mono (Set.pi_mono fun j _ ↦ hMmax.1.subset j)⟩

end DufwenbergStegemanMain

end DufwenbergStegemanTheorems

/-! ### 5. Consistent reductions, the intersection property, and rational-indicator witness -/

section ConsistentReductionsAndIntersectionProperty

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι]

section PreorderConsistentAndIntersection
variable [Preorder β]

/-- Consistent iterated pure reduction `G →** H` preserving stage property `P` across all
iterates `A t`. -/
def IsConsistentReduction (P : (∀ i, Set (X i)) → Prop) (u : ι → (∀ j, X j) → β)
    (G H : ∀ i, Set (X i)) : Prop :=
  ∃ A : ℕ → ∀ i, Set (X i), A 0 = G ∧ (∀ t, P (A t)) ∧
    (∀ t, IsPureReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i
/-- Definitional equality for `IsConsistentReduction`. -/
theorem isConsistentReduction_def (P : (∀ i, Set (X i)) → Prop) (u : ι → (∀ j, X j) → β)
    (G H : ∀ i, Set (X i)) :
    IsConsistentReduction P u G H = (∃ A : ℕ → ∀ i, Set (X i), A 0 = G ∧
      (∀ t, P (A t)) ∧ (∀ t, IsPureReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i) := rfl
/-- Explicit sequence characterization of `IsConsistentReduction`. -/
@[simp, grind =] theorem isConsistentReduction_iff {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} :
    IsConsistentReduction P u G H ↔ ∃ A : ℕ → ∀ i, Set (X i), A 0 = G ∧
      (∀ t, P (A t)) ∧ (∀ t, IsPureReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i :=
  Iff.rfl
/-- Forgetting stage consistency turns `G →** H` into `G →* H`. -/
theorem IsConsistentReduction.isIteratedPureReduction {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} (h : IsConsistentReduction P u G H) :
    IsIteratedPureReduction u G H :=
  let ⟨A, hA0, _, hAstep, hAi⟩ := h; ⟨A, hA0, hAstep, hAi⟩
/-- Coordinatewise inclusion `H i ⊆ G i` from `IsConsistentReduction P u G H`. -/
theorem IsConsistentReduction.subset {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} (h : IsConsistentReduction P u G H)
    (i : ι) : H i ⊆ G i := h.isIteratedPureReduction.subset i
/-- Reflexivity of `IsConsistentReduction` whenever `P G` holds. -/
theorem IsConsistentReduction.refl {P : (∀ i, Set (X i)) → Prop}
    (u : ι → (∀ j, X j) → β) {G : ∀ i, Set (X i)} (hPG : P G) :
    IsConsistentReduction P u G G :=
  ⟨fun _ ↦ G, rfl, fun _ ↦ hPG, fun _ ↦ IsPureReduction.refl u G,
    fun i ↦ (Set.iInter_const (G i)).symm⟩
/-- Lifting a one-step pure reduction `G → H` to `G →** H` when `P G` and `P H` hold. -/
theorem IsConsistentReduction.of_isPureReduction {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} (hPG : P G) (hPH : P H)
    (h : IsPureReduction u G H) : IsConsistentReduction P u G H :=
  ⟨fun t ↦ if t = 0 then G else H, rfl, fun t ↦ by cases t <;> [exact hPG; exact hPH],
    fun t ↦ by cases t <;> [exact h; exact IsPureReduction.refl u H], fun i ↦
      Set.Subset.antisymm (Set.subset_iInter fun t ↦ by cases t <;> [exact h.subset i; rfl])
        (Set.iInter_subset (fun t : ℕ ↦ (if t = 0 then G else H) i) 1)⟩
/-- Monotonicity of consistent iterated pure reduction in the stage predicate `P`. -/
theorem IsConsistentReduction.mono {P Q : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} (hPQ : ∀ S, P S → Q S)
    (h : IsConsistentReduction P u G H) : IsConsistentReduction Q u G H :=
  let ⟨A, hA0, hAP, hAstep, hAi⟩ := h; ⟨A, hA0, fun t ↦ hPQ (A t) (hAP t), hAstep, hAi⟩

/-- A paring `H` is a **maximal consistent `(→**)`-reduction** of `G` with respect to `P`
if `G →** H` and `H → H'` holds only for `H' = H`. -/
def IsMaximalConsistentReduction (P : (∀ i, Set (X i)) → Prop) (u : ι → (∀ j, X j) → β)
    (G H : ∀ i, Set (X i)) : Prop :=
  IsConsistentReduction P u G H ∧ ∀ H', IsPureReduction u H H' → H' = H
/-- Definitional equality for `IsMaximalConsistentReduction`. -/
theorem isMaximalConsistentReduction_def (P : (∀ i, Set (X i)) → Prop) (u : ι → (∀ j, X j) → β)
    (G H : ∀ i, Set (X i)) : IsMaximalConsistentReduction P u G H =
      (IsConsistentReduction P u G H ∧ ∀ H', IsPureReduction u H H' → H' = H) := rfl
/-- Characterization of `IsMaximalConsistentReduction`. -/
@[grind =] theorem isMaximalConsistentReduction_iff {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} : IsMaximalConsistentReduction P u G H ↔
      IsConsistentReduction P u G H ∧ ∀ H', IsPureReduction u H H' → H' = H := Iff.rfl
/-- Every maximal consistent reduction is a maximal iterated pure reduction. -/
theorem IsMaximalConsistentReduction.isMaximalPureReduction {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    (h : IsMaximalConsistentReduction P u G H) : IsMaximalPureReduction u G H :=
  ⟨h.1.isIteratedPureReduction, h.2⟩
/-- No strategy in a maximal consistent reduction is strictly dominated inside `H`. -/
theorem IsMaximalConsistentReduction.not_strictDominatesRel {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    (h : IsMaximalConsistentReduction P u G H) {i : ι} {y x : X i}
    (hy : y ∈ H i) (hx : x ∈ H i) : ¬ StrictDominatesRel H u i y x :=
  h.isMaximalPureReduction.not_strictDominatesRel hy hx

end PreorderConsistentAndIntersection

omit [DecidableEq ι] in
/-- Type of opponent strategy profiles `s_{-i} ∈ ∏_{j ≠ i} X_j` for player `i`. -/
abbrev OppProfile (X : ι → Type*) (i : ι) : Type _ := (j : ι) → j ≠ i → X j
omit [DecidableEq ι] in
/-- Feasible opponent strategy product `G_{-i} = ∏_{j ≠ i} G_j`. -/
def oppSet (G : ∀ j, Set (X j)) (i : ι) : Set (OppProfile X i) :=
  {s' | ∀ j (hj : j ≠ i), s' j hj ∈ G j}
omit [DecidableEq ι] in
/-- Membership characterization for `oppSet`. -/
@[simp, grind =] theorem mem_oppSet_iff {G : ∀ j, Set (X j)} {i : ι} {s' : OppProfile X i} :
    s' ∈ oppSet G i ↔ ∀ j (hj : j ≠ i), s' j hj ∈ G j := Iff.rfl

/-- Combine an own strategy `x : X i` and an opponent profile `s' : OppProfile X i`. -/
def combineProfile (i : ι) (x : X i) (s' : OppProfile X i) : ∀ j, X j :=
  fun j ↦ if h : j = i then h ▸ x else s' j h
/-- Definitional equality for `combineProfile`. -/
theorem combineProfile_def (i : ι) (x : X i) (s' : OppProfile X i) :
    combineProfile i x s' = fun j ↦ if h : j = i then h ▸ x else s' j h := rfl
/-- Evaluating `combineProfile` at player `i` recovers `x`. -/
@[simp, grind =] theorem combineProfile_self (i : ι) (x : X i) (s' : OppProfile X i) :
    combineProfile i x s' i = x := by simp only [combineProfile_def, ↓reduceDIte]
/-- Evaluating `combineProfile` at `j ≠ i` recovers `s' j hj`. -/
@[simp, grind =] theorem combineProfile_of_ne {i j : ι} (hj : j ≠ i) (x : X i)
    (s' : OppProfile X i) : combineProfile i x s' j = s' j hj := by
  simp only [combineProfile_def, dite_eq_right hj]

omit [DecidableEq ι] in
/-- Project a full strategy profile `s` onto its opponent coordinates `s_{-i}`. -/
def projOpp (i : ι) (s : ∀ j, X j) : OppProfile X i := fun j _ ↦ s j
omit [DecidableEq ι] in
/-- Evaluation of `projOpp`. -/
@[simp, grind =] theorem projOpp_apply (i : ι) (s : ∀ j, X j) (j : ι) (hj : j ≠ i) :
    projOpp i s j hj = s j := rfl

/-- Updating player `i`'s strategy in `combineProfile i x s'` replaces `x` with `y`. -/
@[simp, grind =] theorem update_combineProfile (i : ι) (x y : X i) (s' : OppProfile X i) :
    Function.update (combineProfile i x s') i y = combineProfile i y s' := by
  ext j; by_cases hji : j = i
  · subst hji; simp only [Function.update_self, combineProfile_self]
  · simp only [Function.update_of_ne hji, combineProfile_of_ne hji]
/-- Projecting `combineProfile i x s'` onto opponent coordinates recovers `s'`. -/
@[simp, grind =] theorem projOpp_combineProfile (i : ι) (x : X i) (s' : OppProfile X i) :
    projOpp i (combineProfile i x s') = s' := by ext j hj; exact combineProfile_of_ne hj x s'
/-- Recombining `s i` with `projOpp i s` recovers `s`. -/
@[simp, grind =] theorem combineProfile_projOpp (i : ι) (s : ∀ j, X j) :
    combineProfile i (s i) (projOpp i s) = s := by
  ext j; by_cases hji : j = i
  · subst hji; exact combineProfile_self j (s j) (projOpp j s)
  · exact combineProfile_of_ne hji (s i) (projOpp i s)
/-- `combineProfile i x s'` lies in `Set.pi Set.univ G` iff `x ∈ G i` and `s' ∈ oppSet G i`. -/
@[grind =] theorem combineProfile_mem_pi_iff {G : ∀ j, Set (X j)} {i : ι} {x : X i}
    {s' : OppProfile X i} :
    combineProfile i x s' ∈ Set.pi Set.univ G ↔ x ∈ G i ∧ s' ∈ oppSet G i := by
  refine ⟨fun h ↦ ⟨by simpa only [combineProfile_self] using h i trivial, fun j hj ↦ ?_⟩,
    fun ⟨hx, hs'⟩ j _ ↦ ?_⟩
  · simpa only [combineProfile_of_ne hj] using h j trivial
  · by_cases hji : j = i
    · subst hji; simpa only [combineProfile_self] using hx
    · simpa only [combineProfile_of_ne hji] using hs' j hji

section IntersectionZones
variable [Preorder β]

/-- Comparison zone `Z(x) = {(s_i, s_{-i}) ∈ G | u_i(x, s_{-i}) ≤ u_i(s_i, s_{-i})}`. -/
def comparisonZone (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β) (i : ι) (x : X i) :
    Set (∀ j, X j) := {s ∈ Set.pi Set.univ G | u i (Function.update s i x) ≤ u i s}
/-- Definitional equality for `comparisonZone`. -/
theorem comparisonZone_def (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β) (i : ι) (x : X i) :
    comparisonZone G u i x = {s ∈ Set.pi Set.univ G | u i (Function.update s i x) ≤ u i s} := rfl
/-- Membership characterization for `comparisonZone`. -/
@[simp, grind =] theorem mem_comparisonZone_iff {G : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β}
    {i : ι} {x : X i} {s : ∀ j, X j} : s ∈ comparisonZone G u i x ↔
      s ∈ Set.pi Set.univ G ∧ u i (Function.update s i x) ≤ u i s := Iff.rfl
/-- Player-`i` projection `Z_i(x) = pr_i Z(x)`. -/
def comparisonZonePlayer (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β) (i : ι) (x : X i) :
    Set (X i) := (fun s ↦ s i) '' comparisonZone G u i x
/-- Opponent projection `Z_{-i}(x) = pr_{-i} Z(x)`. -/
def comparisonZoneOpp (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β) (i : ι) (x : X i) :
    Set (OppProfile X i) := projOpp i '' comparisonZone G u i x
/-- Opponent-indexed comparison slice
`F_i(x, s_{-i}) = {s_i ∈ G_i | u_i(x, s_{-i}) ≤ u_i(s_i, s_{-i})}`. -/
def comparisonSlice (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β) (i : ι) (x : X i)
    (s' : OppProfile X i) : Set (X i) :=
  {z ∈ G i | u i (combineProfile i x s') ≤ u i (combineProfile i z s')}
/-- Definitional equality for `comparisonSlice`. -/
theorem comparisonSlice_def (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β) (i : ι) (x : X i)
    (s' : OppProfile X i) : comparisonSlice G u i x s' =
      {z ∈ G i | u i (combineProfile i x s') ≤ u i (combineProfile i z s')} := rfl
/-- Membership characterization for `comparisonSlice`. -/
@[simp, grind =] theorem mem_comparisonSlice_iff {G : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β}
    {i : ι} {x z : X i} {s' : OppProfile X i} : z ∈ comparisonSlice G u i x s' ↔
      z ∈ G i ∧ u i (combineProfile i x s') ≤ u i (combineProfile i z s') := Iff.rfl

/-- `u_i` has the **intersection property with respect to player `i`** on `G` if there exists
`S_{-i} ⊆ G_{-i}` such that for every `x ∈ G i`, `Z_{-i}(x) = S_{-i}` and
`Z_i(x) = ⋂ s_{-i} ∈ S_{-i}, F_i(x, s_{-i})`. -/
def HasIntersectionPropertyVar (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β) (i : ι) : Prop :=
  ∃ Sopp ⊆ oppSet G i, ∀ x ∈ G i, comparisonZoneOpp G u i x = Sopp ∧
    comparisonZonePlayer G u i x = ⋂ s' ∈ Sopp, comparisonSlice G u i x s'
/-- Definitional equality for `HasIntersectionPropertyVar`. -/
theorem hasIntersectionPropertyVar_def (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β)
    (i : ι) : HasIntersectionPropertyVar G u i = (∃ Sopp ⊆ oppSet G i, ∀ x ∈ G i,
      comparisonZoneOpp G u i x = Sopp ∧
      comparisonZonePlayer G u i x = ⋂ s' ∈ Sopp, comparisonSlice G u i x s') := rfl
/-- Characterization of `HasIntersectionPropertyVar`. -/
@[grind =] theorem hasIntersectionPropertyVar_iff {G : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β}
    {i : ι} : HasIntersectionPropertyVar G u i ↔ ∃ Sopp ⊆ oppSet G i, ∀ x ∈ G i,
      comparisonZoneOpp G u i x = Sopp ∧
      comparisonZonePlayer G u i x = ⋂ s' ∈ Sopp, comparisonSlice G u i x s' := Iff.rfl
/-- A game `(G, u)` has the **intersection property** if `u_i` has it for every `i`. -/
def HasIntersectionProperty (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β) : Prop :=
  ∀ i, HasIntersectionPropertyVar G u i
/-- Definitional equality for `HasIntersectionProperty`. -/
theorem hasIntersectionProperty_def (G : ∀ j, Set (X j)) (u : ι → (∀ j, X j) → β) :
    HasIntersectionProperty G u = ∀ i, HasIntersectionPropertyVar G u i := rfl
/-- Characterization of `HasIntersectionProperty`. -/
@[simp, grind =] theorem hasIntersectionProperty_iff {G : ∀ j, Set (X j)}
    {u : ι → (∀ j, X j) → β} : HasIntersectionProperty G u ↔
      ∀ i, HasIntersectionPropertyVar G u i := Iff.rfl

/-- For every `x ∈ G i`, `comparisonZoneOpp G u i x` equals `oppSet G i`. -/
theorem comparisonZoneOpp_eq_oppSet {G : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β} {i : ι}
    {x : X i} (hx : x ∈ G i) : comparisonZoneOpp G u i x = oppSet G i := by
  refine Set.Subset.antisymm ?_ fun s' hs' ↦ ?_
  · rintro s' ⟨s, hs, rfl⟩ j _; exact hs.1 j trivial
  · exact ⟨combineProfile i x s', ⟨combineProfile_mem_pi_iff.mpr ⟨hx, hs'⟩, by
      simp only [update_combineProfile, le_rfl]⟩, projOpp_combineProfile i x s'⟩

/-- For every `x`, `comparisonZonePlayer G u i x` equals
`⋃ s' ∈ oppSet G i, comparisonSlice G u i x s'`. -/
theorem comparisonZonePlayer_eq_iUnion_comparisonSlice {G : ∀ j, Set (X j)}
    {u : ι → (∀ j, X j) → β} {i : ι} (x : X i) :
    comparisonZonePlayer G u i x = ⋃ s' ∈ oppSet G i, comparisonSlice G u i x s' := by
  ext z
  simp only [comparisonZonePlayer, Set.mem_image, mem_comparisonZone_iff, Set.mem_iUnion,
    mem_comparisonSlice_iff]
  constructor
  · rintro ⟨s, ⟨hsG, hle⟩, rfl⟩
    refine ⟨projOpp i s, fun j _ ↦ hsG j trivial, hsG i trivial, ?_⟩
    have hupd : Function.update s i x = combineProfile i x (projOpp i s) := by
      simpa only [combineProfile_projOpp] using update_combineProfile i (s i) x (projOpp i s)
    simpa only [combineProfile_projOpp, hupd] using hle
  · rintro ⟨s', hs', hzG, hle⟩
    exact ⟨combineProfile i z s', ⟨combineProfile_mem_pi_iff.mpr ⟨hzG, hs'⟩, by
      simpa only [update_combineProfile] using hle⟩, combineProfile_self i z s'⟩

/-- The intersection property with respect to player `i` forces all opponent-indexed comparison
slices `F_i(x, s_{-i})` to coincide across all `s_{-i} ∈ G_{-i}`. -/
theorem hasIntersectionPropertyVar_implies_rowConstantComparison {G : ∀ j, Set (X j)}
    {u : ι → (∀ j, X j) → β} {i : ι} (hint : HasIntersectionPropertyVar G u i) {x : X i}
    (hx : x ∈ G i) {s₁ s₂ : OppProfile X i} (hs₁ : s₁ ∈ oppSet G i) (hs₂ : s₂ ∈ oppSet G i) :
    comparisonSlice G u i x s₁ = comparisonSlice G u i x s₂ := by
  obtain ⟨Sopp, _, hS⟩ := hint; obtain ⟨hOpp, hPlay⟩ := hS x hx
  have hSopp : Sopp = oppSet G i := hOpp.symm.trans (comparisonZoneOpp_eq_oppSet hx)
  subst hSopp
  have hsub : ∀ a b : OppProfile X i, a ∈ oppSet G i → b ∈ oppSet G i →
      comparisonSlice G u i x a ⊆ comparisonSlice G u i x b := fun a b ha hb z hz ↦ by
    have hzU : z ∈ comparisonZonePlayer G u i x := by
      rw [comparisonZonePlayer_eq_iUnion_comparisonSlice]; exact Set.mem_biUnion ha hz
    rw [hPlay] at hzU; exact Set.mem_iInter₂.mp hzU b hb
  exact Set.Subset.antisymm (hsub s₁ s₂ hs₁ hs₂) (hsub s₂ s₁ hs₂ hs₁)

/-- Equivalent `Function.update` form of `hasIntersectionPropertyVar_implies_rowConstantComparison`.
-/
theorem hasIntersectionPropertyVar_comparison_update_eq {G : ∀ j, Set (X j)}
    {u : ι → (∀ j, X j) → β} {i : ι} (hint : HasIntersectionPropertyVar G u i) {x z : X i}
    (hx : x ∈ G i) (hz : z ∈ G i) {s₁ s₂ : ∀ j, X j} (hs₁ : ∀ j, j ≠ i → s₁ j ∈ G j)
    (hs₂ : ∀ j, j ≠ i → s₂ j ∈ G j) :
    u i (Function.update s₁ i x) ≤ u i (Function.update s₁ i z) ↔
      u i (Function.update s₂ i x) ≤ u i (Function.update s₂ i z) := by
  have hEq := hasIntersectionPropertyVar_implies_rowConstantComparison hint hx
    (s₁ := projOpp i s₁) (s₂ := projOpp i s₂) (fun j hj ↦ hs₁ j hj) (fun j hj ↦ hs₂ j hj)
  have hz₁ : z ∈ comparisonSlice G u i x (projOpp i s₁) ↔
      z ∈ comparisonSlice G u i x (projOpp i s₂) := by rw [hEq]
  have hupd : ∀ (s : ∀ j, X j) (w : X i),
      combineProfile i w (projOpp i s) = Function.update s i w := fun s w ↦ by
    simpa only [combineProfile_projOpp] using (update_combineProfile i (s i) w (projOpp i s)).symm
  simpa only [mem_comparisonSlice_iff, hz, true_and, hupd] using hz₁

end IntersectionZones

/-- Strategy spaces `[0, 1]` for the rational-indicator payoff example on `[0, 1] × [0, 1]`. -/
def example3G (_i : Fin 2) : Set ℝ := Set.Icc (0 : ℝ) 1

/-- Payoff profile for the rational-indicator payoff example on `[0, 1] × [0, 1]`:
player `0` receives `1 + x + y` for `x ∈ ℚ` and `x` for `x ∉ ℚ`, while player `1` receives `0`.
-/
noncomputable def example3Payoff (i : Fin 2) (s : Fin 2 → ℝ) : ℝ :=
  if i = 0 then s 0 + dirichletIndicator (s 0) * (1 + s 1) else 0
/-- Definitional equality for `example3Payoff`. -/
theorem example3Payoff_def (i : Fin 2) (s : Fin 2 → ℝ) :
    example3Payoff i s = if i = 0 then s 0 + dirichletIndicator (s 0) * (1 + s 1) else 0 := rfl
/-- Evaluation lemma for `example3Payoff`. -/
@[simp, grind =] theorem example3Payoff_apply {i : Fin 2} {s : Fin 2 → ℝ} :
    example3Payoff i s = if i = 0 then s 0 + dirichletIndicator (s 0) * (1 + s 1) else 0 := rfl

private lemma example3Payoff_zero_rat {x : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ))
    (s : Fin 2 → ℝ) : example3Payoff 0 (Function.update s 0 x) = 1 + x + s 1 := by
  simp only [example3Payoff_apply, ↓reduceIte, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), dirichletIndicator_of_mem_range hx]; ring

private lemma example3Payoff_zero_irr {x : ℝ} (hx : x ∉ Set.range ((↑) : ℚ → ℝ))
    (s : Fin 2 → ℝ) : example3Payoff 0 (Function.update s 0 x) = x := by
  simp only [example3Payoff_apply, ↓reduceIte, Function.update_self,
    dirichletIndicator_of_notMem_range hx, zero_mul, add_zero]

private lemma example3Payoff_zero_lt_one {z : ℝ} (hz1 : z < 1) {s : Fin 2 → ℝ}
    (hs1 : s 1 ∈ example3G 1) :
    example3Payoff 0 (Function.update s 0 z) < example3Payoff 0 (Function.update s 0 1) := by
  rw [example3Payoff_zero_rat ⟨1, Rat.cast_one⟩ s]
  by_cases hzq : z ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [example3Payoff_zero_rat hzq s]; linarith
  · rw [example3Payoff_zero_irr hzq s]; linarith [hs1.1]

/-- `example3Payoff` is own-transfer upper continuous on `[0, 1] × [0, 1]`. -/
theorem example3_isTransferUpperContinuous :
    IsOwnTransferUpperContinuous example3G example3Payoff := by
  intro i s hs
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
  · intro x hx y hy hlt
    have hs1 : s 1 ∈ example3G 1 := hs 1 (by decide)
    have hy_lt : y < 1 := by
      rcases lt_or_eq_of_le hy.2 with h | rfl
      · exact h
      · have hle : example3Payoff 0 (Function.update s 0 x) ≤
            example3Payoff 0 (Function.update s 0 1) :=
          (lt_or_eq_of_le hx.2).elim (fun h ↦ (example3Payoff_zero_lt_one h hs1).le) (· ▸ le_rfl)
        exact (hlt.not_ge hle).elim
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hy_lt)] with z hz_lt
    exact example3Payoff_zero_lt_one hz_lt hs1
  · have hconst : (fun z ↦ example3Payoff 1 (Function.update s 1 z)) = fun _ ↦ (0 : ℝ) := by
      ext z; simp only [example3Payoff_apply, one_ne_zero, ↓reduceIte]
    rw [hconst]; exact isTransferUpperContinuousOn_const

/-- Player `0`'s payoff in `example3Payoff` fails upper semicontinuity on `[0, 1]` for every
feasible `s₁ ∈ [0, 1]`. -/
theorem example3_not_upperSemicontinuous (s : Fin 2 → ℝ) (hs : ∀ j, j ≠ 0 → s j ∈ example3G j) :
    ¬ UpperSemicontinuousOn (fun z ↦ example3Payoff 0 (Function.update s 0 z)) (example3G 0) := by
  intro h
  obtain ⟨r, hirr, hr0, hr1⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  have hr_lt : example3Payoff 0 (Function.update s 0 r) < (r + 1) / 2 := by
    rw [example3Payoff_zero_irr hirr s]; linarith
  obtain ⟨U, hUo, hrU, hUs⟩ := mem_nhdsWithin.mp (h r ⟨hr0.le, hr1.le⟩ ((r + 1) / 2) hr_lt)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo r hrU
  obtain ⟨q, hql, hqu⟩ := exists_rat_btwn (lt_min (max_lt zero_lt_one (by linarith))
    (max_lt (by linarith) (by linarith)) : max 0 (r - δ) < min 1 (r + δ))
  simp only [max_lt_iff, lt_min_iff] at hql hqu
  have hqval : example3Payoff 0 (Function.update s 0 (q : ℝ)) < (r + 1) / 2 := hUs ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩),
    hql.1.le, hqu.1.le⟩
  rw [example3Payoff_zero_rat ⟨q, rfl⟩ s] at hqval
  linarith [hql.1, (hs 1 (by decide)).1]

private lemma comparisonZonePlayer_eq_iInter_of_const [Preorder β] {G : ∀ j, Set (X j)}
    {u : ι → (∀ j, X j) → β} {i : ι} {x : X i} {s₀ : OppProfile X i} (hs₀ : s₀ ∈ oppSet G i)
    (hconst : ∀ s₁ s₂, s₁ ∈ oppSet G i → s₂ ∈ oppSet G i →
      comparisonSlice G u i x s₁ = comparisonSlice G u i x s₂) :
    comparisonZonePlayer G u i x = ⋂ s' ∈ oppSet G i, comparisonSlice G u i x s' := by
  rw [comparisonZonePlayer_eq_iUnion_comparisonSlice]; ext z
  simp only [Set.mem_iUnion, Set.mem_iInter]
  exact ⟨fun ⟨s', hs', hzs'⟩ s'' hs'' ↦ by rw [hconst s'' s' hs'' hs']; exact hzs',
    fun h ↦ ⟨s₀, hs₀, h s₀ hs₀⟩⟩

/-- `example3Payoff` satisfies the intersection property on `[0, 1] × [0, 1]` (with
`F_1(x, s_2) = [x, 1] ∩ ℚ` for `x ∈ ℚ` and `([0, 1] ∩ ℚ) ∪ ([x, 1] ∩ (ℝ \ ℚ))` for `x ∉ ℚ`).
-/
theorem example3_hasIntersectionProperty : HasIntersectionProperty example3G example3Payoff := by
  intro i; refine ⟨oppSet example3G i, Set.Subset.rfl, fun x hx ↦
    ⟨comparisonZoneOpp_eq_oppSet hx, comparisonZonePlayer_eq_iInter_of_const (s₀ := fun _ _ ↦ 0)
      (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩⟩
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
  · have hchar : ∀ s' ∈ oppSet example3G 0, ∀ z,
        z ∈ comparisonSlice example3G example3Payoff 0 x s' ↔ z ∈ Set.Icc (0 : ℝ) 1 ∧
          ((x ∈ Set.range ((↑) : ℚ → ℝ) ∧ z ∈ Set.range ((↑) : ℚ → ℝ) ∧ x ≤ z) ∨
           (x ∉ Set.range ((↑) : ℚ → ℝ) ∧ (z ∈ Set.range ((↑) : ℚ → ℝ) ∨ x ≤ z))) := by
      intro s' hs' z; have hs'1 := (hs' 1 (by decide)).1
      simp only [mem_comparisonSlice_iff, example3G, example3Payoff_apply, ↓reduceIte,
        combineProfile_self, combineProfile_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      refine and_congr_right fun hz ↦ ?_
      by_cases hxq : x ∈ Set.range ((↑) : ℚ → ℝ) <;> by_cases hzq : z ∈ Set.range ((↑) : ℚ → ℝ) <;>
        simp only [hxq, hzq, dirichletIndicator_of_mem_range, dirichletIndicator_of_notMem_range,
          one_mul, zero_mul, add_zero, true_and, false_and, not_true_eq_false, not_false_eq_true,
          false_or, true_or, or_false]
      · constructor <;> intro h <;> linarith
      · refine ⟨fun h ↦ ?_, fun h ↦ h.elim⟩
        have hz1 := lt_of_le_of_ne hz.2 fun h1 ↦ hzq ⟨1, h1 ▸ Rat.cast_one⟩
        linarith [hs'1, hx.1]
      · exact ⟨fun _ ↦ trivial, fun _ ↦ by linarith [hs'1, hz.1, hx.2]⟩
    exact Set.ext fun z ↦ by rw [hchar s₁ hs₁ z, hchar s₂ hs₂ z]
  · ext z; simp only [mem_comparisonSlice_iff, example3Payoff_apply, one_ne_zero, ↓reduceIte,
      le_refl, and_true]

end ConsistentReductionsAndIntersectionProperty

/-! ### 6. Main uniqueness and existence theorems for discontinuous games -/

section RepairedMainTheorems

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι] [∀ j, TopologicalSpace (X j)]

/-- **Repaired uniqueness theorem (Property K form)**: on Hausdorff strategy spaces, if `≻_H`
satisfies Property K for every iterated pure reduction `G →* H`, then any nonempty maximal
`(→**)`-reduction `M₁` of `G` is the unique maximal `(→*)`-reduction of `G`. -/
theorem theorem3a_repaired_propertyK [Preorder β] [∀ j, T2Space (X j)]
    {P : (∀ i, Set (X i)) → Prop} {u : ι → (∀ j, X j) → β} {G M₁ M₂ : ∀ i, Set (X i)}
    (hK : ∀ H, IsIteratedPureReduction u G H → HasPropertyK G H u)
    (hmax₁ : IsMaximalConsistentReduction P u G M₁) (hne₁ : ∀ i, (M₁ i).Nonempty)
    (hmax₂ : IsMaximalPureReduction u G M₂) : M₂ = M₁ := by
  have hK₁ := hK M₁ hmax₁.1.isIteratedPureReduction
  have hK₂ := hK M₂ hmax₂.1
  have h12 : ∀ i, M₁ i ⊆ M₂ i :=
    subset_of_isIteratedPureReduction_of_maximal hmax₂.1 hmax₁.isMaximalPureReduction hne₁
      fun _ _ hy _ hdom ↦ lemma3_propertyK hK₁ hmax₁.1.isIteratedPureReduction hy hdom
  have hne₂ : ∀ i, (M₂ i).Nonempty := fun i ↦ let ⟨x, hx⟩ := hne₁ i; ⟨x, h12 i hx⟩
  have h21 : ∀ i, M₂ i ⊆ M₁ i :=
    subset_of_isIteratedPureReduction_of_maximal hmax₁.1.isIteratedPureReduction hmax₂ hne₂
      fun _ _ hy _ hdom ↦ lemma3_propertyK hK₂ hmax₂.1 hy hdom
  exact funext fun i ↦ Set.Subset.antisymm (h21 i) (h12 i)

/-- **Repaired uniqueness theorem (own-upper-pseudocontinuous form)**: without Hausdorff
separation or the intersection property, for any compact own-upper-pseudocontinuous game
`(G, u)`, any nonempty maximal `(→**)`-reduction `M₁` is the unique maximal `(→*)`-reduction
of `G`. -/
theorem theorem3a_repaired_upc {P : (∀ i, Set (X i)) → Prop} {u : ι → (∀ j, X j) → ℝ}
    {G M₁ M₂ : ∀ i, Set (X i)} (hcomp : ∀ i, IsCompact (G i))
    (hupc : IsOwnUpperPseudocontinuous G u)
    (hmax₁ : IsMaximalConsistentReduction P u G M₁) (hne₁ : ∀ i, (M₁ i).Nonempty)
    (hmax₂ : IsMaximalPureReduction u G M₂) : M₂ = M₁ := by
  have h12 : ∀ i, M₁ i ⊆ M₂ i :=
    subset_of_isIteratedPureReduction_of_maximal hmax₂.1 hmax₁.isMaximalPureReduction hne₁
      fun _ _ hy _ hdom ↦ lemma4_repaired_upc hcomp hupc hmax₁.1.isIteratedPureReduction hy hdom
  have hne₂ : ∀ i, (M₂ i).Nonempty := fun i ↦ let ⟨x, hx⟩ := hne₁ i; ⟨x, h12 i hx⟩
  have h21 : ∀ i, M₂ i ⊆ M₁ i :=
    subset_of_isIteratedPureReduction_of_maximal hmax₁.1.isIteratedPureReduction hmax₂ hne₂
      fun _ _ hy _ hdom ↦ lemma4_repaired_upc hcomp hupc hmax₂.1 hy hdom
  exact funext fun i ↦ Set.Subset.antisymm (h21 i) (h12 i)

/-- **Repaired existence and uniqueness theorem (jointly continuous form)**: for a nonempty
compact jointly continuous game `(G, u)`, the unique maximal `(→*)`-reduction `M` is a nonempty,
compact, jointly continuous (hence own-transfer upper continuous) maximal `(→**)`-reduction. -/
theorem theorem3b_repaired_continuous {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hne : ∀ i, (G i).Nonempty) (hcomp : ∀ i, IsCompact (G i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∃ M : ∀ i, Set (X i),
      IsMaximalConsistentReduction
        (fun S ↦ ∀ i, ContinuousOn (u i) (Set.pi Set.univ S)) u G M ∧
      (∀ H, IsMaximalPureReduction u G H → H = M) ∧
      (∀ i, (M i).Nonempty) ∧ (∀ i, IsCompact (M i)) ∧
      (∀ i, ContinuousOn (u i) (Set.pi Set.univ M)) ∧ IsOwnTransferUpperContinuous M u := by
  let M : ∀ i, Set (X i) := fun i ↦ ⋂ t, fastPureReductionSeq u G t i
  have hconsM : IsConsistentReduction
      (fun S ↦ ∀ i, ContinuousOn (u i) (Set.pi Set.univ S)) u G M :=
    ⟨fastPureReductionSeq u G, rfl,
      fun t i ↦ (hcont i).mono (Set.pi_mono fun j _ ↦ fastPureReductionSeq_subset u G t j),
      fun t ↦ (isFastPureReduction_fastPureReduction u (fastPureReductionSeq u G t)).1, fun _ ↦ rfl⟩
  have hcontM : ∀ i, ContinuousOn (u i) (Set.pi Set.univ M) :=
    fun i ↦ (hcont i).mono (Set.pi_mono fun j _ ↦ hconsM.subset j)
  have hmaxP := isMaximalPureReduction_iInter_fastPureReductionSeq_of_continuousOn hcomp hne hcont
  have hneM := nonempty_iInter_fastPureReductionSeq_of_continuousOn hcomp hne hcont
  exact ⟨M, ⟨hconsM, hmaxP.2⟩, fun _ hH ↦ theorem2a_dufwenberg_stegeman hcomp
    (fun i s hs ↦ (continuousOn_update_slice hcont i s hs).upperSemicontinuousOn) hmaxP hneM hH,
    hneM, isCompact_iInter_fastPureReductionSeq_of_continuousOn hcomp hne hcont, hcontM,
    fun i s hs ↦
      (continuousOn_update_slice hcontM i s hs).upperSemicontinuousOn.isTransferUpperContinuousOn⟩

/-- **Uniqueness corollary for upper pseudocontinuous games**: in any compact
own-upper-pseudocontinuous game `(G, u)`, any nonempty maximal `(→**)`-reduction `M₁` is the
unique maximal `(→*)`-reduction of `G`. -/
theorem corollary4_upperPseudocontinuous {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → ℝ} {G M₁ M₂ : ∀ i, Set (X i)} (hcomp : ∀ i, IsCompact (G i))
    (hupc : IsOwnUpperPseudocontinuous G u)
    (hmax₁ : IsMaximalConsistentReduction P u G M₁) (hne₁ : ∀ i, (M₁ i).Nonempty)
    (hmax₂ : IsMaximalPureReduction u G M₂) : M₂ = M₁ :=
  theorem3a_repaired_upc hcomp hupc hmax₁ hne₁ hmax₂

omit [∀ j, TopologicalSpace (X j)] in
private lemma eq_of_exists_row_max_of_hasIntersectionProperty {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → ℝ} {G M₁ M₂ : ∀ i, Set (X i)} (hint : HasIntersectionProperty G u)
    {s₀ zStar : ∀ j, X j} (hs₀ : ∀ j, s₀ j ∈ G j)
    (hzStar_spec : ∀ i, zStar i ∈ G i ∧ ∀ w ∈ G i, u i (Function.update s₀ i w) ≤
      u i (Function.update s₀ i (zStar i)))
    (hmax₁ : IsMaximalConsistentReduction P u G M₁) (hmax₂ : IsMaximalPureReduction u G M₂) :
    M₂ = M₁ := by
  have hzStar_mem : ∀ H, IsIteratedPureReduction u G H → ∀ i, zStar i ∈ H i := by
    rintro H ⟨A, hA0, hAstep, hAi⟩
    have hAt : ∀ t i, zStar i ∈ A t i := fun t ↦ by induction t with
      | zero => intro i; rw [hA0]; exact (hzStar_spec i).1
      | succ t ih =>
        intro i; by_contra hnt; obtain ⟨y, hyAt, hdom⟩ := (hAstep t).2 i (zStar i) (ih i) hnt
        have hle := (hasIntersectionPropertyVar_comparison_update_eq (hint i)
          (iteratedPureReduction_stage_sub hA0 hAstep t i hyAt) (hzStar_spec i).1 (fun j _ ↦ hs₀ j)
          (fun j _ ↦ iteratedPureReduction_stage_sub hA0 hAstep t j (ih j))).mp
          ((hzStar_spec i).2 y (iteratedPureReduction_stage_sub hA0 hAstep t i hyAt))
        have hlt := hdom.lt_of_mem (s := zStar) fun j _ ↦ ih j
        simp only [Function.update_eq_self] at hlt hle; exact hlt.not_ge hle
    exact fun i ↦ hAi i ▸ Set.mem_iInter.mpr fun t ↦ hAt t i
  have hchar : ∀ H, IsMaximalPureReduction u G H → ∀ i x, x ∈ H i ↔ x ∈ G i ∧
      u i (Function.update s₀ i (zStar i)) ≤ u i (Function.update s₀ i x) := fun H hHmax i x ↦ by
    refine ⟨fun hxH ↦ ⟨hHmax.1.subset i hxH, by_contra fun hnle ↦ ?_⟩, fun ⟨hxG, hxle⟩ ↦ ?_⟩
    · refine hHmax.not_strictDominatesRel (hzStar_mem H hHmax.1 i) hxH
        ⟨fun j _ ↦ ⟨zStar j, hzStar_mem H hHmax.1 j⟩, fun s hs ↦ by_contra fun hns ↦ hnle ?_⟩
      exact (hasIntersectionPropertyVar_comparison_update_eq (hint i) (hzStar_spec i).1
        (hHmax.1.subset i hxH) (fun j hj ↦ hHmax.1.subset j (hs j hj))
        fun j _ ↦ hs₀ j).mp (not_lt.mp hns)
    · obtain ⟨A, hA0, hAstep, hAi⟩ := hHmax.1
      have hAt : ∀ t, x ∈ A t i := fun t ↦ by induction t with
        | zero => rw [hA0]; exact hxG
        | succ t ih =>
          by_contra hnt; obtain ⟨y, hyAt, hdom⟩ := (hAstep t).2 i x ih hnt
          let s_t : ∀ j, X j := combineProfile i x (projOpp i zStar)
          have hs_t_At : ∀ j, j ≠ i → s_t j ∈ A t j := fun j hj ↦ by
            simp only [s_t, combineProfile_of_ne hj, projOpp_apply]
            exact Set.mem_iInter.mp (hAi j ▸ hzStar_mem H ⟨A, hA0, hAstep, hAi⟩ j) t
          have hle := (hasIntersectionPropertyVar_comparison_update_eq (hint i)
            (iteratedPureReduction_stage_sub hA0 hAstep t i hyAt) hxG (fun j _ ↦ hs₀ j)
            (fun j hj ↦ iteratedPureReduction_stage_sub hA0 hAstep t j (hs_t_At j hj))).mp
            (((hzStar_spec i).2 y (iteratedPureReduction_stage_sub hA0 hAstep t i hyAt)).trans hxle)
          exact (hdom.lt_of_mem hs_t_At).not_ge hle
      exact hAi i ▸ Set.mem_iInter.mpr hAt
  funext i; ext x; rw [hchar M₂ hmax₂ i x, hchar M₁ hmax₁.isMaximalPureReduction i x]

/-- **Uniqueness under weak transfer upper continuity, the intersection property, and Property K**:
for an own-transfer weakly upper continuous game `(G, u)` with the intersection property such that
`≻_H` has Property K for every `G → H`, any nonempty maximal `(→**)`-reduction `M₁` is the unique
maximal `(→*)`-reduction of `G` (without compactness of `G` or Hausdorff separation). -/
theorem theorem3a_exact {P : (∀ i, Set (X i)) → Prop} {u : ι → (∀ j, X j) → ℝ}
    {G M₁ M₂ : ∀ i, Set (X i)} (htwuc : IsOwnTransferWeaklyUpperContinuous G u)
    (hint : HasIntersectionProperty G u) (hK : ∀ H, IsPureReduction u G H → HasPropertyK G H u)
    (hmax₁ : IsMaximalConsistentReduction P u G M₁) (hne₁ : ∀ i, (M₁ i).Nonempty)
    (hmax₂ : IsMaximalPureReduction u G M₂) : M₂ = M₁ := by
  classical
  let s₀ : ∀ j, X j := fun j ↦ (hne₁ j).choose
  have hs₀ : ∀ j, s₀ j ∈ G j := fun j ↦ hmax₁.1.subset j (hne₁ j).choose_spec
  have hKG : HasPropertyK G G u := hK G (IsPureReduction.refl u G)
  have hzEx : ∀ i, ∃ z ∈ G i, ∀ w ∈ G i,
      u i (Function.update s₀ i w) ≤ u i (Function.update s₀ i z) := fun i ↦ by
    obtain ⟨z₀, hz₀G, _, hKcomp⟩ := hasPropertyK_iff.mp hKG i (s₀ i) (hs₀ i)
    let K : Set (X i) := {z ∈ G i | WeaklyDominatesRel G u i z z₀}
    have hKeq : K = {z ∈ G i | u i (Function.update s₀ i z₀) ≤ u i (Function.update s₀ i z)} :=
      Set.ext fun z ↦ and_congr_right fun hzG ↦
        ⟨fun h ↦ h s₀ fun j _ ↦ hs₀ j, fun h s hs ↦
          (hasIntersectionPropertyVar_comparison_update_eq (hint i) hz₀G hzG
            (fun j _ ↦ hs₀ j) hs).mp h⟩
    have htwucK : IsTransferWeaklyUpperContinuousOn (fun z ↦ u i (Function.update s₀ i z)) K := by
      intro x hxK y hyK hlt
      obtain ⟨x', hx'G, hev⟩ := htwuc i s₀ (fun j _ ↦ hs₀ j) x hxK.1 y hyK.1 hlt
      have hy_le : u i (Function.update s₀ i y) ≤ u i (Function.update s₀ i x') :=
        hev.self_of_nhdsWithin hyK.1
      have hx'K : x' ∈ K := hKeq ▸ ⟨hx'G, (hKeq ▸ hyK).2.trans hy_le⟩
      exact ⟨x', hx'K, hev.filter_mono (nhdsWithin_mono y fun _ (h : _ ∈ K) ↦ h.1)⟩
    obtain ⟨z, hzK, hzmax⟩ := htwucK.exists_isMaxOn hKcomp ⟨z₀, hz₀G, WeaklyDominatesRel.refl⟩
    refine ⟨z, hzK.1, fun w hwG ↦ ?_⟩
    by_cases hwK : w ∈ K
    · exact hzmax hwK
    · have hlt : u i (Function.update s₀ i w) < u i (Function.update s₀ i z₀) := by
        rw [hKeq] at hwK; exact lt_of_not_ge fun h ↦ hwK ⟨hwG, h⟩
      exact hlt.le.trans (hKeq ▸ hzK).2
  exact eq_of_exists_row_max_of_hasIntersectionProperty hint hs₀
    (fun i ↦ (hzEx i).choose_spec) hmax₁ hmax₂

/-- **Uniqueness under compact weak transfer upper continuity and the intersection property**: for
a compact own-transfer weakly upper continuous game `(G, u)` with the intersection property, any
nonempty maximal `(→**)`-reduction `M₁` is the unique maximal `(→*)`-reduction of `G`. -/
theorem theorem4a_intersectionProperty {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → ℝ} {G M₁ M₂ : ∀ i, Set (X i)} (hcomp : ∀ i, IsCompact (G i))
    (htwuc : IsOwnTransferWeaklyUpperContinuous G u) (hint : HasIntersectionProperty G u)
    (hmax₁ : IsMaximalConsistentReduction P u G M₁) (hne₁ : ∀ i, (M₁ i).Nonempty)
    (hmax₂ : IsMaximalPureReduction u G M₂) : M₂ = M₁ := by
  classical
  let s₀ : ∀ j, X j := fun j ↦ (hne₁ j).choose
  have hs₀ : ∀ j, s₀ j ∈ G j := fun j ↦ hmax₁.1.subset j (hne₁ j).choose_spec
  exact eq_of_exists_row_max_of_hasIntersectionProperty hint hs₀
    (fun i ↦ ((htwuc i s₀ fun j _ ↦ hs₀ j).exists_isMaxOn (hcomp i) ⟨s₀ i, hs₀ i⟩).choose_spec)
    hmax₁ hmax₂

/-- **Repaired existence and uniqueness theorem under compact transfer upper continuity and the
intersection property**: for a nonempty compact own-transfer upper continuous game `(G, u)` with
the intersection property, `G` admits a unique maximal `(→*)`-reduction `M`, which is nonempty,
compact, own-transfer upper continuous, and a maximal `(→**)`-reduction (without Hausdorff
separation). -/
theorem theorem3b_intersectionProperty {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hne : ∀ i, (G i).Nonempty) (hcomp : ∀ i, IsCompact (G i))
    (htuc : IsOwnTransferUpperContinuous G u) (hint : HasIntersectionProperty G u) :
    ∃ M : ∀ i, Set (X i),
      IsMaximalConsistentReduction (fun S ↦ IsOwnTransferUpperContinuous S u) u G M ∧
      (∀ H, IsMaximalPureReduction u G H → H = M) ∧
      (∀ i, (M i).Nonempty) ∧ (∀ i, IsCompact (M i)) ∧
      IsOwnTransferUpperContinuous M u := by
  classical
  let s₀ : ∀ j, X j := fun j ↦ (hne j).choose
  have hs₀ : ∀ j, s₀ j ∈ G j := fun j ↦ (hne j).choose_spec
  let M : ∀ i, Set (X i) := fun i ↦
    {z ∈ G i | ∀ x ∈ G i, u i (Function.update s₀ i x) ≤ u i (Function.update s₀ i z)}
  have hMsub : ∀ i, M i ⊆ G i := fun _ _ h ↦ h.1
  have hM_ne : ∀ i, (M i).Nonempty := fun i ↦
    (htuc i s₀ fun j _ ↦ hs₀ j).exists_isMaxOn (hcomp i) (hne i)
  have hM_comp : ∀ i, IsCompact (M i) := fun i ↦ by
    have : CompactSpace ↥(G i) := isCompact_iff_compactSpace.mp (hcomp i)
    let f : X i → ℝ := fun z ↦ u i (Function.update s₀ i z)
    let F : ↥(G i) → Set ↥(G i) :=
      fun x ↦ {y : ↥(G i) | (G i).domRestrict f x ≤ (G i).domRestrict f y}
    have hcl : IsClosed (⋂ x : ↥(G i), F x) := isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr
      fun y hy ↦ by
        simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hy
        obtain ⟨x, hx⟩ := hy
        have hlt : f y.1 < f x.1 := not_le.mp hx
        obtain ⟨x', hx', hev⟩ := htuc i s₀ (fun j _ ↦ hs₀ j) x.1 x.2 y.1 y.2 hlt
        have htend : Tendsto (Subtype.val : ↥(G i) → X i) (𝓝 y) (𝓝[G i] y.1) :=
          tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
            Eventually.of_forall fun w ↦ w.2⟩
        exact (htend.eventually hev).mono fun w hw hmem ↦
          hw.not_ge (Set.mem_iInter.mp hmem ⟨x', hx'⟩)
    have himg : Subtype.val '' (⋂ x : ↥(G i), F x) = M i := Set.ext fun z ↦
      ⟨fun ⟨⟨_, hzG⟩, hzF, rfl⟩ ↦ ⟨hzG, fun x hx ↦ Set.mem_iInter.mp hzF ⟨x, hx⟩⟩,
        fun ⟨hzG, hzM⟩ ↦ ⟨⟨z, hzG⟩, Set.mem_iInter.mpr fun x ↦ hzM x.1 x.2, rfl⟩⟩
    exact himg ▸ hcl.isCompact.image continuous_subtype_val
  have hM_tuc : IsOwnTransferUpperContinuous M u := fun i s hs x hx y hy hlt ↦ by
    have hle := (hasIntersectionPropertyVar_comparison_update_eq (hint i) hx.1 hy.1
      (fun j _ ↦ hs₀ j) fun j hj ↦ hMsub j (hs j hj)).mp (hy.2 x hx.1)
    exact (hlt.not_ge hle).elim
  have hredGM : IsPureReduction u G M := ⟨hMsub, fun i z hzG hnz ↦ by
    by_contra hno
    apply hnz; refine ⟨hzG, fun x hxG ↦ by_contra fun hnle ↦ hno ⟨x, hxG, fun j _ ↦ hne j, ?_⟩⟩
    exact fun s hs ↦ not_le.mp fun hle ↦ hnle ((hasIntersectionPropertyVar_comparison_update_eq
      (hint i) hxG hzG hs fun j _ ↦ hs₀ j).mp hle)⟩
  have hconsM : IsConsistentReduction (fun S ↦ IsOwnTransferUpperContinuous S u) u G M :=
    IsConsistentReduction.of_isPureReduction htuc hM_tuc hredGM
  have hmaxM : IsMaximalConsistentReduction (fun S ↦ IsOwnTransferUpperContinuous S u) u G M := by
    refine ⟨hconsM, fun H' hred ↦ funext fun i ↦ Set.Subset.antisymm (hred.subset i) ?_⟩
    intro x hxM; by_contra hnx
    obtain ⟨y, hyM, hdom⟩ := hred.2 i x hxM hnx
    let s : ∀ j, X j := fun j ↦ if hj : j = i then hj ▸ x else (hdom.1 j hj).choose
    have hs : ∀ j, j ≠ i → s j ∈ M j := fun j hj ↦ by
      simp only [s, hj, ↓reduceDIte]; exact (hdom.1 j hj).choose_spec
    have hlt := hdom.lt_of_mem hs
    have hle := (hasIntersectionPropertyVar_comparison_update_eq (hint i) hyM.1 hxM.1
      (fun j _ ↦ hs₀ j) fun j hj ↦ hMsub j (hs j hj)).mp (hxM.2 y hyM.1)
    exact hlt.not_ge hle
  refine ⟨M, hmaxM, fun _ hH ↦ theorem4a_intersectionProperty hcomp
    htuc.isOwnTransferWeaklyUpperContinuous hint hmaxM hM_ne hH, hM_ne, hM_comp, hM_tuc⟩

/-- **Existence and uniqueness corollary for compact upper pseudocontinuous games under the
intersection property**: every nonempty compact own-upper-pseudocontinuous game `(G, u)` with the
intersection property admits a unique `M` that is nonempty, compact, and a maximal consistent
`(→**)`-reduction with respect to `IsOwnUpperPseudocontinuous`. -/
theorem corollary4_upperPseudocontinuous_existsUnique {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (hne : ∀ i, (G i).Nonempty) (hcomp : ∀ i, IsCompact (G i))
    (hupc : IsOwnUpperPseudocontinuous G u) (hint : HasIntersectionProperty G u) :
    ∃! M : ∀ i, Set (X i), (∀ i, (M i).Nonempty) ∧ (∀ i, IsCompact (M i)) ∧
      IsMaximalConsistentReduction (fun S ↦ IsOwnUpperPseudocontinuous S u) u G M := by
  obtain ⟨M, hmaxM, huniq, hM_ne, hM_comp, _⟩ :=
    theorem3b_intersectionProperty hne hcomp hupc.isOwnTransferUpperContinuous hint
  obtain ⟨A, hA0, _, hAstep, hAi⟩ := hmaxM.1
  have hcons_upc : IsConsistentReduction (fun S ↦ IsOwnUpperPseudocontinuous S u) u G M :=
    ⟨A, hA0, fun t ↦ hupc.mono (iteratedPureReduction_stage_sub hA0 hAstep t), hAstep, hAi⟩
  exact ⟨M, ⟨hM_ne, hM_comp, hcons_upc, hmaxM.2⟩,
    fun M' ⟨_, _, hmaxM'⟩ ↦ huniq M' hmaxM'.isMaximalPureReduction⟩

/-- **Repaired uniqueness theorem (intersection-free own-upper-pseudocontinuous form)**:
without the intersection property or Hausdorff separation, in any compact
own-upper-pseudocontinuous game `(G, u)`, any nonempty maximal `(→**)`-reduction `M₁` is the
unique maximal `(→*)`-reduction of `G`. -/
theorem theorem4a_repaired {P : (∀ i, Set (X i)) → Prop} {u : ι → (∀ j, X j) → ℝ}
    {G M₁ M₂ : ∀ i, Set (X i)} (hcomp : ∀ i, IsCompact (G i))
    (hupc : IsOwnUpperPseudocontinuous G u)
    (hmax₁ : IsMaximalConsistentReduction P u G M₁) (hne₁ : ∀ i, (M₁ i).Nonempty)
    (hmax₂ : IsMaximalPureReduction u G M₂) : M₂ = M₁ :=
  theorem3a_repaired_upc hcomp hupc hmax₁ hne₁ hmax₂

/-- **Repaired existence and uniqueness theorem (intersection-property form)**:
for a nonempty compact own-transfer upper continuous game `(G, u)` with the intersection property,
`G` admits a unique maximal `(→*)`-reduction `M`, which is nonempty, compact, own-transfer upper
continuous, and a maximal `(→**)`-reduction. -/
theorem theorem4b_intersectionProperty {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hne : ∀ i, (G i).Nonempty) (hcomp : ∀ i, IsCompact (G i))
    (htuc : IsOwnTransferUpperContinuous G u) (hint : HasIntersectionProperty G u) :
    ∃ M : ∀ i, Set (X i),
      IsMaximalConsistentReduction (fun S ↦ IsOwnTransferUpperContinuous S u) u G M ∧
      (∀ H, IsMaximalPureReduction u G H → H = M) ∧
      (∀ i, (M i).Nonempty) ∧ (∀ i, IsCompact (M i)) ∧
      IsOwnTransferUpperContinuous M u :=
  theorem3b_intersectionProperty hne hcomp htuc hint

/-- **Repaired existence and uniqueness theorem (jointly continuous form)**: for any nonempty
compact jointly continuous game `(G, u)`, `G` admits a unique maximal `(→*)`-reduction `M`,
which is nonempty, compact, jointly continuous, and a maximal `(→**)`-reduction. -/
theorem theorem4b_repaired_continuous {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hne : ∀ i, (G i).Nonempty) (hcomp : ∀ i, IsCompact (G i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∃ M : ∀ i, Set (X i),
      IsMaximalConsistentReduction (fun S ↦ ∀ i, ContinuousOn (u i) (Set.pi Set.univ S)) u G M ∧
      (∀ H, IsMaximalPureReduction u G H → H = M) ∧
      (∀ i, (M i).Nonempty) ∧ (∀ i, IsCompact (M i)) ∧
      (∀ i, ContinuousOn (u i) (Set.pi Set.univ M)) ∧ IsOwnTransferUpperContinuous M u :=
  theorem3b_repaired_continuous hne hcomp hcont

end RepairedMainTheorems
end Papers.arxiv_1303_6991
end
