module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.BCKWReductions
public import Papers.arxiv_1309_6914.ZipperRedex

import Mathlib.Tactic.FinCases

/-!
# Reaction-Site Uniqueness for Church Conditionals

This module analyzes `UniqueBetaRedex` and `HasBetaRedex` across the drawn states and intermediate
steps of the Church conditional evaluations `IFTHENELSE TRUE A B` (`bckw_112.jpg`) and
`IFTHENELSE FALSE A B` (`bck_113.jpg`) from Section 4 (`concrete_machine.tex:727-755`) of
Marius Buliga, *Chemical concrete machine* (`arXiv:1309.6914v1`), under standard Lean axioms:

1. **Root abstraction characterization (`IsRootAbs`, `RootNotAbs`,
   `uniqueBetaRedex_appMol_of_rootAbs`, `uniqueBetaRedex_appMol_of_unique`)**:
   Compositional criteria preserving `UniqueBetaRedex` across nested `appMol` applications onto
   `β`-inert payloads.
2. **Conditional reaction-site uniqueness (`ifThenElse_apply_uniqueBetaRedex`,
   `ifThenElse_true_uniqueBetaRedex`, `ifThenElse_false_uniqueBetaRedex`,
   `true_apply_uniqueBetaRedex`, `false_apply_uniqueBetaRedex`, `k_partial_apply_uniqueBetaRedex`,
   `false_partial_apply_uniqueBetaRedex`, `tensor_comp_terminal_not_hasBetaRedex`)**:
   Proves that every drawn configuration of `bckw_112.jpg` and `bck_113.jpg` admits at most one
   `β⁺` reaction site for arbitrary `β`-inert payloads `A, B : Mol α 0 1` (including arbitrary
   `"other molecules"` `atomNode`).
3. **Intermediate two-redex step (`ifThenElse_true_step1_not_uniqueBetaRedex`)**:
   Shows that the first `β⁺` move inside the composite `3 β⁺` transition of `bckw_112.jpg`
   (`concrete_machine.tex:743`) produces an intermediate state with two simultaneous `β⁺` redexes.

## Main declarations

- `Papers.«arxiv-1309.6914».IsRootAbs`, `Papers.«arxiv-1309.6914».RootNotAbs`: root `.abs`
  boundary predicates for `0 → 1` molecules.
- `Papers.«arxiv-1309.6914».ifThenElse_apply_uniqueBetaRedex`,
  `Papers.«arxiv-1309.6914».ifThenElse_true_uniqueBetaRedex`,
  `Papers.«arxiv-1309.6914».ifThenElse_false_uniqueBetaRedex`: `UniqueBetaRedex` at Row 2 of
  `bckw_112.jpg` and `bck_113.jpg`.
- `Papers.«arxiv-1309.6914».true_apply_uniqueBetaRedex`,
  `Papers.«arxiv-1309.6914».false_apply_uniqueBetaRedex`,
  `Papers.«arxiv-1309.6914».k_partial_apply_uniqueBetaRedex`,
  `Papers.«arxiv-1309.6914».false_partial_apply_uniqueBetaRedex`,
  `Papers.«arxiv-1309.6914».tensor_comp_terminal_not_hasBetaRedex`: `UniqueBetaRedex` and
  `¬ HasBetaRedex` across Row 3, mid-`2 β⁺`, and Row 4 states.
- `Papers.«arxiv-1309.6914».ifThenElse_true_step1_not_uniqueBetaRedex`: two simultaneous `β⁺`
  redexes right after the first `β⁺` step inside `3 β⁺`.

## Source correspondence

- `concrete_machine.tex` (Section 4, lines 727–755,
  `bckw_1111.jpg`, `bckw_112.jpg`, `bck_113.jpg`): Church booleans and conditional reaction-site
  uniqueness (`arXiv:1309.6914v1`).

## Formalization notes

- **`concrete_machine.tex:743` (`bckw_112.jpg`)**: While every explicitly drawn diagram state in
  `bckw_112.jpg` and `bck_113.jpg` satisfies `UniqueBetaRedex` (or `¬ HasBetaRedex` at Row 4), the
  intermediate state right after the first single `β⁺` reaction inside `3 β⁺` contains two distinct
  simultaneous `β⁺` sites (`ifThenElse_true_step1_not_uniqueBetaRedex`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section ConditionalReactionUniqueness

/-- Node `u` of a `0 → 1` molecule `M` is an `.abs` node whose main output (`out 0`) directly
exits `M` at external port `.inl 0`. -/
@[expose] def IsRootAbs {α : Type u} (M : Mol α 0 1) (u : Fin M.numNodes) : Prop :=
  ∃ hu : M.node u = .abs, M.wire (.inr ⟨u, ⟨0, by simp [hu]⟩⟩) = .inl 0

/-- Definitional expansion of `IsRootAbs`. -/
lemma isRootAbs_def {α : Type u} (M : Mol α 0 1) (u : Fin M.numNodes) :
    IsRootAbs M u =
      ∃ hu : M.node u = .abs, M.wire (.inr ⟨u, ⟨0, by simp [hu]⟩⟩) = .inl 0 := rfl

/-- No `.abs` node of `M : Mol α 0 1` sends its main output (`out 0`) directly to external output
`.inl 0`. -/
@[expose] def RootNotAbs {α : Type u} (M : Mol α 0 1) : Prop :=
  ∀ u : Fin M.numNodes, ¬ IsRootAbs M u

/-- Characterization of `RootNotAbs`. -/
lemma rootNotAbs_iff {α : Type u} (M : Mol α 0 1) :
    RootNotAbs M ↔ ∀ u : Fin M.numNodes, ¬ IsRootAbs M u :=
  (Iff.rfl : RootNotAbs M ↔ ∀ u : Fin M.numNodes, ¬ IsRootAbs M u)

private lemma isRootAbs_unique {α : Type u} {M : Mol α 0 1} {u₁ u₂ : Fin M.numNodes}
    (h₁ : IsRootAbs M u₁) (h₂ : IsRootAbs M u₂) : u₁ = u₂ := by
  rcases h₁ with ⟨hu₁, hw₁⟩
  rcases h₂ with ⟨hu₂, hw₂⟩
  have he := M.wire.injective (hw₁.trans hw₂.symm)
  exact congrArg Sigma.fst (Sum.inr.inj he)

private lemma isBetaRedexAt_tensor_elim {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ : Mol α m₁ n₁} {M₂ : Mol α m₂ n₂} {u v : Fin (tensor M₁ M₂).numNodes}
    (h : IsBetaRedexAt (tensor M₁ M₂) u v) :
    (∃ u₁ v₁, u = finSumFinEquiv (.inl u₁) ∧ v = finSumFinEquiv (.inl v₁) ∧
      IsBetaRedexAt M₁ u₁ v₁) ∨
    (∃ u₂ v₂, u = finSumFinEquiv (.inr u₂) ∧ v = finSumFinEquiv (.inr v₂) ∧
      IsBetaRedexAt M₂ u₂ v₂) := by
  rcases h with ⟨hu, hv, hw⟩
  obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
  · have hu₁ : M₁.node u₁ = .abs := (tensorNode_inl M₁ M₂ u₁).symm.trans hu
    have h0' : 0 < ((tensor M₁ M₂).node (finSumFinEquiv (.inl u₁))).outArity := by
      rw [tensor_node, tensorNode_inl, hu₁]; exact Nat.zero_lt_two
    have hEq : (⟨finSumFinEquiv (.inl u₁), ⟨0, h0'⟩⟩ : NodeOutPort (tensor M₁ M₂).node) =
        tensorOutEquiv M₁ M₂ (.inl ⟨u₁, ⟨0, by simp [hu₁]⟩⟩) := sigma_fin_ext rfl rfl
    have hw' := (congrArg (fun x ↦ (tensor M₁ M₂).wire (.inr x)) hEq).symm.trans
      ((congrArg (tensor M₁ M₂).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans hw)
    rw [tensor_wire_inr_inl] at hw'
    cases hm : M₁.wire (.inr ⟨u₁, ⟨0, by simp [hu₁]⟩⟩) with
    | inl _ => rw [hm] at hw'; cases hw'
    | inr q₁ =>
      rw [hm] at hw'
      rcases (tensorIn_sum_eq.1 q₁ hw') with ⟨v₁, rfl, h1, h2⟩
      exact .inl ⟨u₁, v₁, rfl, rfl, hu₁, (tensorNode_inl M₁ M₂ v₁).symm.trans hv,
        hm.trans (congrArg Sum.inr (sigma_fin_ext h1 h2))⟩
  · have hu₂ : M₂.node u₂ = .abs := (tensorNode_inr M₁ M₂ u₂).symm.trans hu
    have h0' : 0 < ((tensor M₁ M₂).node (finSumFinEquiv (.inr u₂))).outArity := by
      rw [tensor_node, tensorNode_inr, hu₂]; exact Nat.zero_lt_two
    have hEq : (⟨finSumFinEquiv (.inr u₂), ⟨0, h0'⟩⟩ : NodeOutPort (tensor M₁ M₂).node) =
        tensorOutEquiv M₁ M₂ (.inr ⟨u₂, ⟨0, by simp [hu₂]⟩⟩) := sigma_fin_ext rfl rfl
    have hw' := (congrArg (fun x ↦ (tensor M₁ M₂).wire (.inr x)) hEq).symm.trans
      ((congrArg (tensor M₁ M₂).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans hw)
    rw [tensor_wire_inr_inr] at hw'
    cases hm : M₂.wire (.inr ⟨u₂, ⟨0, by simp [hu₂]⟩⟩) with
    | inl _ => rw [hm] at hw'; cases hw'
    | inr q₂ =>
      rw [hm] at hw'
      rcases (tensorIn_sum_eq.2 q₂ hw') with ⟨v₂, rfl, h1, h2⟩
      exact .inr ⟨u₂, v₂, rfl, rfl, hu₂, (tensorNode_inr M₁ M₂ v₂).symm.trans hv,
        hm.trans (congrArg Sum.inr (sigma_fin_ext h1 h2))⟩

private lemma not_hasBetaRedex_tensor {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ : Mol α m₁ n₁} {M₂ : Mol α m₂ n₂} (h₁ : ¬ HasBetaRedex M₁) (h₂ : ¬ HasBetaRedex M₂) :
    ¬ HasBetaRedex (tensor M₁ M₂) := by
  rintro ⟨u, v, hu, hv, hw⟩
  rcases isBetaRedexAt_tensor_elim ⟨hu, hv, hw⟩ with
    ⟨u₁, v₁, _, _, hu₁, hv₁, hw₁⟩ | ⟨u₂, v₂, _, _, hu₂, hv₂, hw₂⟩
  · exact h₁ ⟨u₁, v₁, hu₁, hv₁, hw₁⟩
  · exact h₂ ⟨u₂, v₂, hu₂, hv₂, hw₂⟩

private lemma not_hasBetaRedex_of_no_app {α : Type u} {m n : ℕ} {M : Mol α m n}
    (h : ∀ v : Fin M.numNodes, M.node v ≠ .app) : ¬ HasBetaRedex M := by
  rintro ⟨_, v, _, hv, _⟩
  exact h v hv

private lemma isBetaRedexAt_appMol_root {α : Type u} {X Y : Mol α 0 1}
    {uX : Fin X.numNodes} (hroot : IsRootAbs X uX) :
    IsBetaRedexAt (appMol X Y)
      (finSumFinEquiv (.inl (finSumFinEquiv (.inl uX))))
      (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩)) := by
  rcases hroot with ⟨huX, hwX⟩
  refine ⟨?_, tensorNode_inr (tensor X Y) appNode ⟨0, Nat.zero_lt_one⟩, ?_⟩
  · exact (tensorNode_inl (tensor X Y) appNode _).trans ((tensorNode_inl X Y uX).trans huX)
  · have hXY : (tensor X Y).wire (.inr (tensorOutEquiv X Y (.inl ⟨uX, ⟨0, by simp [huX]⟩⟩))) =
        .inl (0 : Fin 2) := by
      rw [tensor_wire_inr_inl, hwX]
      rfl
    have happ : (appNode (α := α)).wire (.inl (0 : Fin 2)) =
        .inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩ := rfl
    have hraw := comp_wire_raw (tensor X Y) appNode
      (.inr (tensorOutEquiv X Y (.inl ⟨uX, ⟨0, by simp [huX]⟩⟩)))
    rw [hXY, Sum.elim_inl, happ] at hraw
    exact (congrArg (appMol X Y).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
      (hraw.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)))

private lemma isBetaRedexAt_appMol_elim {α : Type u} {X Y : Mol α 0 1}
    {u v : Fin (appMol X Y).numNodes} (h : IsBetaRedexAt (appMol X Y) u v) :
    (∃ uX vX, u = finSumFinEquiv (.inl (finSumFinEquiv (.inl uX))) ∧
      v = finSumFinEquiv (.inl (finSumFinEquiv (.inl vX))) ∧ IsBetaRedexAt X uX vX) ∨
    (∃ uY vY, u = finSumFinEquiv (.inl (finSumFinEquiv (.inr uY))) ∧
      v = finSumFinEquiv (.inl (finSumFinEquiv (.inr vY))) ∧ IsBetaRedexAt Y uY vY) ∨
    (∃ uX, IsRootAbs X uX ∧ u = finSumFinEquiv (.inl (finSumFinEquiv (.inl uX))) ∧
      v = finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩)) := by
  rcases isBetaRedexAt_comp_elim h with
    ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, _, _, _, hu₂, _⟩ | ⟨u₁, v₂, hu₁, _, l, rfl, rfl, hw₁, hw₂⟩
  · rcases isBetaRedexAt_tensor_elim h1 with
      ⟨uX, vX, rfl, rfl, hX⟩ | ⟨uY, vY, rfl, rfl, hY⟩
    · exact .inl ⟨uX, vX, rfl, rfl, hX⟩
    · exact .inr (.inl ⟨uY, vY, rfl, rfl, hY⟩)
  · cases hu₂
  · obtain rfl := Fin.eq_zero v₂
    have hl : l = 0 := by
      fin_cases l
      · rfl
      · have hw' : (appNode (α := α)).wire (.inl 1) =
            .inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩ := rfl
        have hbad := congrArg (·.2.1) (Sum.inr.inj (hw'.symm.trans hw₂))
        simp at hbad
    subst hl
    obtain ⟨uX | uY, rfl⟩ := finSumFinEquiv.surjective u₁
    · have huX : X.node uX = .abs := (tensorNode_inl X Y uX).symm.trans hu₁
      have h0₁ : 0 < ((tensor X Y).node (finSumFinEquiv (.inl uX))).outArity := by
        rw [tensor_node, tensorNode_inl, huX]; exact Nat.zero_lt_two
      have hwX : X.wire (.inr ⟨uX, ⟨0, by simp [huX]⟩⟩) = .inl 0 := by
        have ht := (congrArg (fun x ↦ (tensor X Y).wire (.inr x))
          (sigma_fin_ext rfl rfl : (⟨finSumFinEquiv (.inl uX), ⟨0, h0₁⟩⟩ :
            NodeOutPort (tensor X Y).node) =
            tensorOutEquiv X Y (.inl ⟨uX, ⟨0, by simp [huX]⟩⟩))).symm.trans hw₁
        rw [tensor_wire_inr_inl] at ht
        cases hx : X.wire (.inr ⟨uX, ⟨0, by simp [huX]⟩⟩) with
        | inl o => obtain rfl := Fin.eq_zero o; rfl
        | inr _ => rw [hx] at ht; cases ht
      exact .inr (.inr ⟨uX, ⟨huX, hwX⟩, rfl, rfl⟩)
    · exfalso
      have huY : Y.node uY = .abs := (tensorNode_inr X Y uY).symm.trans hu₁
      have h0₁ : 0 < ((tensor X Y).node (finSumFinEquiv (.inr uY))).outArity := by
        rw [tensor_node, tensorNode_inr, huY]; exact Nat.zero_lt_two
      have ht := (congrArg (fun x ↦ (tensor X Y).wire (.inr x))
        (sigma_fin_ext rfl rfl : (⟨finSumFinEquiv (.inr uY), ⟨0, h0₁⟩⟩ :
          NodeOutPort (tensor X Y).node) =
          tensorOutEquiv X Y (.inr ⟨uY, ⟨0, by simp [huY]⟩⟩))).symm.trans hw₁
      rw [tensor_wire_inr_inr] at ht
      cases hy : Y.wire (.inr ⟨uY, ⟨0, by simp [huY]⟩⟩) with
      | inl o =>
        obtain rfl := Fin.eq_zero o
        rw [hy] at ht
        have hv1 : (finSumFinEquiv (m := 1) (n := 1) (.inr (0 : Fin 1))).val = 1 := rfl
        have hval := congrArg Fin.val (Sum.inl.inj ht)
        change (finSumFinEquiv (m := 1) (n := 1) (.inr (0 : Fin 1))).val = (0 : Fin 2).val at hval
        rw [hv1] at hval
        cases hval
      | inr _ => rw [hy] at ht; cases ht

private lemma appMol_rootNotAbs {α : Type u} (X Y : Mol α 0 1) : RootNotAbs (appMol X Y) := by
  intro u ⟨hu, hw⟩
  obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
  · have hu₁ : (tensor X Y).node u₁ = .abs := (tensorNode_inl (tensor X Y) appNode u₁).symm.trans hu
    have h0 : 0 < ((tensor X Y).node u₁).outArity := by rw [hu₁]; exact Nat.zero_lt_two
    have h0' : 0 < ((appMol X Y).node (finSumFinEquiv (.inl u₁))).outArity := by
      change 0 < (tensorNode (tensor X Y) appNode (finSumFinEquiv (.inl u₁))).outArity
      rw [tensorNode_inl, hu₁]; exact Nat.zero_lt_two
    have hraw := comp_wire_raw (tensor X Y) appNode (.inr ⟨u₁, ⟨0, h0⟩⟩)
    have heq := (congrArg (fun x ↦ (appMol X Y).wire (.inr x))
      (sigma_fin_ext rfl rfl : tensorOutEquiv (tensor X Y) appNode (.inl ⟨u₁, ⟨0, h0⟩⟩) =
        ⟨finSumFinEquiv (.inl u₁), ⟨0, h0'⟩⟩)).trans hw
    cases ht : (tensor X Y).wire (.inr ⟨u₁, ⟨0, h0⟩⟩) with
    | inr _ => rw [ht] at hraw; cases hraw.symm.trans heq
    | inl l =>
      rw [ht, Sum.elim_inl] at hraw
      fin_cases l <;> cases hraw.symm.trans heq
  · have hno : (appMol X Y).node (finSumFinEquiv (.inr u₂)) = .app :=
      tensorNode_inr (tensor X Y) appNode u₂
    cases hno.symm.trans hu

private lemma uniqueBetaRedex_appMol_of_rootAbs {α : Type u} {X Y : Mol α 0 1}
    (hX : ¬ HasBetaRedex X) (hY : ¬ HasBetaRedex Y) {u₀ : Fin X.numNodes}
    (hroot : IsRootAbs X u₀) : UniqueBetaRedex (appMol X Y) := by
  let f : Fin X.numNodes → Fin (appMol X Y).numNodes :=
    fun w ↦ finSumFinEquiv (.inl (finSumFinEquiv (.inl w)))
  refine ⟨(f u₀, finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩)), isBetaRedexAt_appMol_root hroot, ?_⟩
  rintro ⟨u, v⟩ huv
  rcases isBetaRedexAt_appMol_elim huv with
    ⟨uX, vX, _, _, huX, hvX, hwX⟩ | ⟨uY, vY, _, _, huY, hvY, hwY⟩ | ⟨uX, hrX, rfl, rfl⟩
  · exact absurd ⟨uX, vX, huX, hvX, hwX⟩ hX
  · exact absurd ⟨uY, vY, huY, hvY, hwY⟩ hY
  · exact Prod.ext (congrArg f (isRootAbs_unique hrX hroot)) rfl

private lemma uniqueBetaRedex_appMol_of_unique {α : Type u} {X Y : Mol α 0 1}
    (hX : UniqueBetaRedex X) (hY : ¬ HasBetaRedex Y) (hroot : RootNotAbs X) :
    UniqueBetaRedex (appMol X Y) := by
  rcases hX with ⟨⟨u₀, v₀⟩, huv₀, huniq⟩
  let f : Fin X.numNodes → Fin (appMol X Y).numNodes :=
    fun w ↦ finSumFinEquiv (.inl (finSumFinEquiv (.inl w)))
  refine ⟨(f u₀, f v₀), isBetaRedexAt_comp_inl _ _ (isBetaRedexAt_tensor_inl X Y huv₀), ?_⟩
  rintro ⟨u, v⟩ huv
  rcases isBetaRedexAt_appMol_elim huv with
    ⟨uX, vX, rfl, rfl, hX'⟩ | ⟨uY, vY, _, _, huY, hvY, hwY⟩ | ⟨uX, hrX, _⟩
  · have he := huniq (uX, vX) hX'
    exact Prod.ext (congrArg f (congrArg Prod.fst he)) (congrArg f (congrArg Prod.snd he))
  · exact absurd ⟨uY, vY, huY, hvY, hwY⟩ hY
  · exact absurd hrX (hroot uX)

private lemma uniqueBetaRedex_tensor_left {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ : Mol α m₁ n₁} {M₂ : Mol α m₂ n₂}
    (h₁ : UniqueBetaRedex M₁) (h₂ : ¬ HasBetaRedex M₂) : UniqueBetaRedex (tensor M₁ M₂) := by
  rcases h₁ with ⟨⟨u₀, v₀⟩, huv₀, huniq⟩
  refine ⟨(finSumFinEquiv (.inl u₀), finSumFinEquiv (.inl v₀)),
    isBetaRedexAt_tensor_inl M₁ M₂ huv₀, ?_⟩
  rintro ⟨u, v⟩ huv
  rcases isBetaRedexAt_tensor_elim huv with
    ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, v₂, _, _, hu₂, hv₂, hw₂⟩
  · have he := huniq (u₁, v₁) h1
    exact Prod.ext (congrArg (fun z ↦ finSumFinEquiv (.inl z)) (congrArg Prod.fst he))
      (congrArg (fun z ↦ finSumFinEquiv (.inl z)) (congrArg Prod.snd he))
  · exact absurd ⟨u₂, v₂, hu₂, hv₂, hw₂⟩ h₂

private lemma not_hasBetaRedex_ifThenElseMol {α : Type u} :
    ¬ HasBetaRedex (ifThenElseMol (α := α)) := by
  have w2 : (ifThenElseMol (α := α)).wire (.inr ⟨(2 : Fin 5), ⟨0, Nat.zero_lt_two⟩⟩) =
      .inr ⟨(3 : Fin 5), ⟨0, Nat.zero_lt_one⟩⟩ := rfl
  have w3 : (ifThenElseMol (α := α)).wire (.inr ⟨(3 : Fin 5), ⟨0, Nat.zero_lt_two⟩⟩) =
      .inr ⟨(4 : Fin 5), ⟨0, Nat.zero_lt_one⟩⟩ := rfl
  have w4 : (ifThenElseMol (α := α)).wire (.inr ⟨(4 : Fin 5), ⟨0, Nat.zero_lt_two⟩⟩) =
      .inl 0 := rfl
  have hmain : ∀ (u : Fin 5) (v : Fin (ifThenElseMol (α := α)).numNodes)
      (hu : (ifThenElseMol (α := α)).node u = .abs)
      (hv : (ifThenElseMol (α := α)).node v = .app),
      (ifThenElseMol (α := α)).wire (.inr ⟨u, ⟨0, by simp [hu]⟩⟩) ≠
        .inr ⟨v, ⟨0, by simp [hv]⟩⟩ := by
    intro u v hu hv hw
    fin_cases u
    · cases hu
    · cases hu
    · have he : v = (3 : Fin 5) := congrArg Sigma.fst (Sum.inr.inj (hw.symm.trans w2))
      have hvn : (ifThenElseMol (α := α)).node v = .abs :=
        (congrArg (ifThenElseMol (α := α)).node he).trans rfl
      cases hv.symm.trans hvn
    · have he : v = (4 : Fin 5) := congrArg Sigma.fst (Sum.inr.inj (hw.symm.trans w3))
      have hvn : (ifThenElseMol (α := α)).node v = .abs :=
        (congrArg (ifThenElseMol (α := α)).node he).trans rfl
      cases hv.symm.trans hvn
    · cases hw.symm.trans w4
  rintro ⟨u, v, hu, hv, hw⟩
  exact hmain (Fin.cast (rfl : (ifThenElseMol (α := α)).numNodes = 5) u) v hu hv hw

private lemma ifThenElseMol_isRootAbs {α : Type u} :
    IsRootAbs (ifThenElseMol (α := α)) (4 : Fin 5) :=
  ⟨rfl, rfl⟩

private lemma kMol_not_hasBetaRedex {α : Type u} : ¬ HasBetaRedex (kMol (α := α)) :=
  not_hasBetaRedex_of_no_app fun v ↦ by
    have hv := kMol_isInertCore.1 v
    rcases hv with h | h <;> rw [h] <;> rintro ⟨⟩

private lemma falseMol_not_hasBetaRedex {α : Type u} : ¬ HasBetaRedex (falseMol (α := α)) :=
  not_hasBetaRedex_of_no_app fun v ↦ by
    have hv := falseMol_isInertCore.1 v
    rcases hv with h | h <;> rw [h] <;> rintro ⟨⟩

private lemma trace_absNode_not_hasBetaRedex {α : Type u} :
    ¬ HasBetaRedex (trace 1 (absNode (α := α))) :=
  not_hasBetaRedex_of_no_app fun v ↦ by
    have hv := trace_absNode_isInertCore.1 v
    rcases hv with h | h <;> rw [h] <;> rintro ⟨⟩

private lemma absTerm_no_app {α : Type u} (v : Fin (absTerm (α := α)).numNodes) :
    (absTerm (α := α)).node v ≠ .app := by
  obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v
  · obtain rfl := Fin.eq_zero v₁; rintro ⟨⟩
  · obtain ⟨v₂₁ | v₂₂, rfl⟩ := finSumFinEquiv.surjective v₂
    · exact Fin.elim0 v₂₁
    · obtain rfl := Fin.eq_zero v₂₂; rintro ⟨⟩

/-- Every molecule `IFTHENELSE c A B` (`bckw_112.jpg`, `bck_113.jpg` Row 2) with `β`-inert `A, B`
and `β`-redex-free `c` (such as `trueMol` or `falseMol`) has a unique `β⁺` reaction site. -/
theorem ifThenElse_apply_uniqueBetaRedex {α : Type u} {c A B : Mol α 0 1}
    (hc : ¬ HasBetaRedex c) (hA : A.IsBetaInert) (hB : B.IsBetaInert) :
    UniqueBetaRedex (appMol (appMol (appMol ifThenElseMol c) A) B) := by
  have h1 : UniqueBetaRedex (appMol (ifThenElseMol (α := α)) c) :=
    uniqueBetaRedex_appMol_of_rootAbs not_hasBetaRedex_ifThenElseMol hc ifThenElseMol_isRootAbs
  have h2 : UniqueBetaRedex (appMol (appMol ifThenElseMol c) A) :=
    uniqueBetaRedex_appMol_of_unique h1 (not_hasBetaRedex_of_isBetaInert hA)
      (appMol_rootNotAbs _ _)
  exact uniqueBetaRedex_appMol_of_unique h2 (not_hasBetaRedex_of_isBetaInert hB)
    (appMol_rootNotAbs _ _)

/-- `IFTHENELSE TRUE A B` (`bckw_112.jpg` Row 2) has a unique `β⁺` reaction site for any
`β`-inert molecules `A, B` (including `"other molecules"`). -/
theorem ifThenElse_true_uniqueBetaRedex {α : Type u} {A B : Mol α 0 1}
    (hA : A.IsBetaInert) (hB : B.IsBetaInert) :
    UniqueBetaRedex (appMol (appMol (appMol ifThenElseMol trueMol) A) B) :=
  ifThenElse_apply_uniqueBetaRedex kMol_not_hasBetaRedex hA hB

/-- `IFTHENELSE FALSE A B` (`bck_113.jpg` Row 2) has a unique `β⁺` reaction site for any
`β`-inert molecules `A, B` (including `"other molecules"`). -/
theorem ifThenElse_false_uniqueBetaRedex {α : Type u} {A B : Mol α 0 1}
    (hA : A.IsBetaInert) (hB : B.IsBetaInert) :
    UniqueBetaRedex (appMol (appMol (appMol ifThenElseMol falseMol) A) B) :=
  ifThenElse_apply_uniqueBetaRedex falseMol_not_hasBetaRedex hA hB

/-- `TRUE A B` (`bckw_112.jpg` Row 3) has a unique `β⁺` reaction site for any `β`-inert
molecules `A, B`. -/
theorem true_apply_uniqueBetaRedex {α : Type u} {A B : Mol α 0 1}
    (hA : A.IsBetaInert) (hB : B.IsBetaInert) :
    UniqueBetaRedex (appMol (appMol trueMol A) B) := by
  have hroot : IsRootAbs (trueMol (α := α)) (2 : Fin 3) := ⟨rfl, rfl⟩
  have h1 : UniqueBetaRedex (appMol (trueMol (α := α)) A) :=
    uniqueBetaRedex_appMol_of_rootAbs kMol_not_hasBetaRedex
      (not_hasBetaRedex_of_isBetaInert hA) hroot
  exact uniqueBetaRedex_appMol_of_unique h1 (not_hasBetaRedex_of_isBetaInert hB)
    (appMol_rootNotAbs _ _)

/-- `FALSE A B` (`bck_113.jpg` Row 3) has a unique `β⁺` reaction site for any `β`-inert
molecules `A, B`. -/
theorem false_apply_uniqueBetaRedex {α : Type u} {A B : Mol α 0 1}
    (hA : A.IsBetaInert) (hB : B.IsBetaInert) :
    UniqueBetaRedex (appMol (appMol falseMol A) B) := by
  have hroot : IsRootAbs (falseMol (α := α)) (1 : Fin 3) := ⟨rfl, rfl⟩
  have h1 : UniqueBetaRedex (appMol (falseMol (α := α)) A) :=
    uniqueBetaRedex_appMol_of_rootAbs falseMol_not_hasBetaRedex
      (not_hasBetaRedex_of_isBetaInert hA) hroot
  exact uniqueBetaRedex_appMol_of_unique h1 (not_hasBetaRedex_of_isBetaInert hB)
    (appMol_rootNotAbs _ _)

/-- Mid-step state `appMol (comp A absTerm) B` inside the `2 β⁺` reduction of `TRUE A B`
(`bckw_112.jpg`) has a unique `β⁺` reaction site whenever `A, B` are `β`-inert. -/
theorem k_partial_apply_uniqueBetaRedex {α : Type u} {A B : Mol α 0 1}
    (hA : A.IsBetaInert) (hB : B.IsBetaInert) :
    UniqueBetaRedex (appMol (comp A absTerm) B) := by
  have hno : ¬ HasBetaRedex (comp A (absTerm (α := α))) :=
    not_hasBetaRedex_of_no_app fun v ↦ by
      obtain ⟨vA | vT, rfl⟩ := finSumFinEquiv.surjective v
      · change tensorNode A (absTerm (α := α)) (finSumFinEquiv (.inl vA)) ≠ .app
        rw [tensorNode_inl]
        exact (hA vA).2
      · change tensorNode A (absTerm (α := α)) (finSumFinEquiv (.inr vT)) ≠ .app
        rw [tensorNode_inr]
        exact absTerm_no_app vT
  have hw0 : (absTerm (α := α)).wire (.inr ⟨finSumFinEquiv (.inl (0 : Fin 1)),
      ⟨0, Nat.zero_lt_two⟩⟩) = .inl (0 : Fin 1) := by
    have hraw := comp_wire_raw (absNode (α := α)) (tensor idWire terminalNode)
      (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩)
    exact (congrArg (absTerm (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
      (hraw.trans rfl)
  have hroot : IsRootAbs (comp A (absTerm (α := α)))
      (finSumFinEquiv (.inr (finSumFinEquiv (.inl (0 : Fin 1))))) := by
    refine ⟨(tensorNode_inr A (absTerm (α := α)) _).trans
      (tensorNode_inl (absNode (α := α)) (tensor idWire terminalNode) (0 : Fin 1)), ?_⟩
    have hraw := comp_wire_inr_inr_eq A (absTerm (α := α))
      ⟨finSumFinEquiv (.inl (0 : Fin 1)), ⟨0, Nat.zero_lt_two⟩⟩ hw0
    exact (congrArg (comp A (absTerm (α := α))).wire
      (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans hraw
  exact uniqueBetaRedex_appMol_of_rootAbs hno (not_hasBetaRedex_of_isBetaInert hB) hroot

/-- Mid-step state `tensor (appMol (trace 1 absNode) B) (comp A terminalNode)` inside the `2 β⁺`
reduction of `FALSE A B` (`bck_113.jpg`) has a unique `β⁺` reaction site whenever `A, B` are
`β`-inert. -/
theorem false_partial_apply_uniqueBetaRedex {α : Type u} {A B : Mol α 0 1}
    (hA : A.IsBetaInert) (hB : B.IsBetaInert) :
    UniqueBetaRedex (tensor (appMol (trace 1 absNode) B) (comp A terminalNode)) := by
  have hroot : IsRootAbs (trace 1 (absNode (α := α))) ⟨0, Nat.zero_lt_one⟩ := ⟨rfl, rfl⟩
  have hL : UniqueBetaRedex (appMol (trace 1 (absNode (α := α))) B) :=
    uniqueBetaRedex_appMol_of_rootAbs trace_absNode_not_hasBetaRedex
      (not_hasBetaRedex_of_isBetaInert hB) hroot
  have hR : ¬ HasBetaRedex (comp A (terminalNode (α := α))) :=
    not_hasBetaRedex_of_isBetaInert
      (comp_isBetaInert hA (fun _ ↦ ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩))
  exact uniqueBetaRedex_tensor_left hL hR

/-- Normal-form conditional outcome `tensor X (comp Y terminalNode)` (`bckw_112.jpg`, `bck_113.jpg`
Row 4) has no `β⁺` reaction site whenever `X, Y` are `β`-inert. -/
theorem tensor_comp_terminal_not_hasBetaRedex {α : Type u} {X Y : Mol α 0 1}
    (hX : X.IsBetaInert) (hY : Y.IsBetaInert) :
    ¬ HasBetaRedex (tensor X (comp Y terminalNode)) :=
  not_hasBetaRedex_of_isBetaInert
    (tensor_isBetaInert hX (comp_isBetaInert hY (fun _ ↦ ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩)))

private lemma equiv_eq_refl {n : ℕ} (e : Fin n ≃ Fin n) (h : ∀ x, (e x).val = x.val) :
    e = Equiv.refl (Fin n) := Equiv.ext fun x ↦ Fin.ext (h x)

private lemma betaPlus_plugArg_step {α : Type u} (Arg : Mol α 0 1) :
    EnzymeStep Enzyme.betaPlus
      (comp absNode (tensor (comp (tensor idWire Arg) appNode) idWire)) (tensor idWire Arg) := by
  have hswap : MolIso (tensor (tensor (idWire (α := α)) Arg) idWire)
      (relabelMol (Equiv.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
        (@tensor α 2 2 0 1 (idMol 2) Arg)) := by
    have h1 := (molIso_relabel_symm (tensor_assoc (idWire (α := α)) Arg idWire).symm).symm
    have hc := (molIso_relabel_symm (tensor_comm Arg (idWire (α := α))).symm).symm
    have h2 := relabelMol_congr (finAddAssocEquiv 1 0 1).symm (finAddAssocEquiv 1 1 1).symm
      (tensor_congr (MolIso.refl (idWire (α := α))) hc)
    rw [tensor_relabel_right, relabelMol_relabelMol_eq] at h2
    let eI : Fin 2 ≃ Fin 2 :=
      (relabelRight 1 (finAddCommEquiv 0 1).symm).trans (finAddAssocEquiv 1 0 1).symm
    let eO : Fin 3 ≃ Fin 3 :=
      (relabelRight 1 (finAddCommEquiv 1 1).symm).trans (finAddAssocEquiv 1 1 1).symm
    have h3 := relabelMol_congr eI eO
      ((tensor_assoc (idWire (α := α)) idWire Arg).symm.trans
        (relabelMol_congr (finAddAssocEquiv 1 1 0) (finAddAssocEquiv 1 1 1)
          (tensor_congr (tensor_idMol 1 1) (MolIso.refl Arg))))
    rw [relabelMol_relabelMol_eq] at h3
    rw [equiv_eq_refl ((finAddAssocEquiv 1 1 0).trans eI) fun x ↦ by fin_cases x <;> rfl,
      show (finAddAssocEquiv 1 1 1).trans eO = relabelRight 1 (finAddCommEquiv 1 1) from
        Equiv.ext fun x ↦ by fin_cases x <;> rfl] at h3
    exact (h1.trans h2).trans h3
  have hpre := (comp_congr (MolIso.refl (absNode (α := α))) hswap).trans
    ((comp_relabel_right _ _ _).trans (relabelMol_congr _ _
      ((comp_congr (tensor_emptyMol_right absNode).symm (MolIso.refl _)).trans
        ((tensor_comp absNode (idMol 2) emptyMol Arg).symm.trans
          (tensor_congr (comp_id_right absNode) (comp_id_left Arg))))))
  have hmid := (relabelMol_congr (Equiv.refl (Fin 1)) (relabelRight 1 (finAddCommEquiv 1 1))
    ((tensor_comp (idWire (α := α)) absNode Arg idWire).symm.trans
      (tensor_congr (comp_id_left absNode) (comp_id_right Arg))).symm).trans
    (comp_relabel_right (tensor idWire Arg) (relabelRight 1 (finAddCommEquiv 1 1)) _).symm
  have hlhs : MolIso (comp absNode (tensor (comp (tensor idWire Arg) appNode) idWire))
      (comp (tensor idWire Arg) betaLHS) :=
    (comp_congr (MolIso.refl absNode) ((tensor_congr (MolIso.refl _)
      (comp_id_right idWire).symm).trans (tensor_comp _ appNode idWire idWire))).trans
      ((comp_assoc _ _ _).symm.trans ((comp_congr (hpre.trans hmid) (MolIso.refl _)).trans
        (comp_assoc _ _ _)))
  exact ((enzymeStep_root Enzyme.betaPlus).comp_right (tensor idWire Arg)).congr hlhs
    (comp_id_right (tensor idWire Arg))

private lemma beta_abs_trace_step {α : Type u} (k : ℕ) (M : Mol α (1 + k) (1 + k))
    (Arg : Mol α 0 1) :
    EnzymeStep Enzyme.betaPlus
      (appMol (trace (1 + k) (relabelMol (finCastEquiv (Nat.zero_add (1 + k)).symm)
        (finCastEquiv (Nat.add_assoc 1 1 k)) (comp M (tensor absNode (idMol k))))) Arg)
      (trace k (comp (tensor Arg (idMol k)) M)) := by
  let e₀ := finCastEquiv (Nat.zero_add (1 + k)).symm
  let e₁ := finCastEquiv (Nat.add_assoc 1 1 k)
  let B := comp (tensor (idWire (α := α)) Arg) appNode
  let M₀ := trace (1 + k) (relabelMol e₀ e₁ (comp M (tensor (absNode (α := α)) (idMol k))))
  have he₁ : finAddAssocEquiv 1 1 k = e₁ := Equiv.ext fun x ↦ Fin.ext (finAddAssocEquiv_val 1 1 k x)
  have happ : MolIso (appMol M₀ Arg) (trace (1 + k) (relabelMol e₀ e₁
      (comp M (tensor (comp absNode (tensor B idWire)) (idMol k))))) := by
    have h0 : MolIso (appMol M₀ Arg) (comp M₀ B) :=
      (comp_congr (tensor_congr (comp_id_right M₀).symm (comp_id_left Arg).symm)
        (MolIso.refl appNode)).trans ((comp_congr ((tensor_comp M₀ idWire emptyMol Arg).trans
          (comp_congr (tensor_emptyMol_right M₀) (MolIso.refl _))) (MolIso.refl appNode)).trans
          (comp_assoc M₀ (tensor idWire Arg) appNode))
    have h2 : MolIso (relabelMol e₁.symm (Equiv.refl (Fin (1 + (1 + k))))
          (tensor B (idMol (1 + k))))
        (relabelMol (Equiv.refl (Fin ((1 + 1) + k))) e₁ (tensor (tensor B idWire) (idMol k))) := by
      have ha := tensor_assoc B (idWire (α := α)) (idMol k); rw [he₁] at ha
      have hr := (relabelMol_congr e₁.symm (Equiv.refl _) ha).symm
      rw [relabelMol_relabelMol_eq, Equiv.self_trans_symm, Equiv.trans_refl] at hr
      exact (relabelMol_congr e₁.symm (Equiv.refl _)
        (tensor_congr (MolIso.refl B) (tensor_idMol 1 k).symm)).trans hr
    have h3 := (comp_congr (MolIso.refl (comp M (tensor absNode (idMol k)))) h2).trans
      ((comp_assoc _ _ _).trans ((comp_congr (MolIso.refl M) ((comp_relabel_right _ _ _).trans
        (relabelMol_congr _ _ ((tensor_comp absNode (tensor B idWire) (idMol k)
          (idMol k)).symm.trans (tensor_congr (MolIso.refl _) (comp_id_right _)))))).trans
        (comp_relabel_right M e₁ _)))
    refine h0.trans ((trace_comp_left _ B).trans (trace_congr (1 + k)
      ((comp_relabel_swap_mid e₀ e₁ _ _).trans ((relabelMol_congr _ _ h3).trans ?_))))
    rw [relabelMol_relabelMol_eq, Equiv.trans_refl, Equiv.refl_trans]; exact MolIso.refl _
  have hstep := (((betaPlus_plugArg_step Arg).tensor_left (idMol k)).comp_right M).relabel e₀ e₁
    |>.trace_wires (1 + k)
  let P := tensor Arg (idMol (α := α) k)
  let ek := finCastEquiv (Nat.zero_add k)
  let P₀ : Mol α k (1 + k) := relabelMol ek (Equiv.refl (Fin (1 + k))) P
  let M' : Mol α (0 + (1 + k)) (1 + k) := relabelMol e₀ (Equiv.refl (Fin (1 + k))) M
  have hek : (finAddAssocEquiv 1 0 k).trans (relabelRight 1 ek) = Equiv.refl (Fin (1 + k)) :=
    equiv_eq_refl _ fun x ↦ by
      simp only [Equiv.trans_apply, relabelRight_val]
      split_ifs with hx
      · exact finAddAssocEquiv_val 1 0 k x
      · have h1 := finAddAssocEquiv_val 1 0 k x
        simp only [ek, finCastEquiv_val]; omega
  have hten : MolIso (relabelMol (Equiv.refl (Fin (1 + k))) e₁
      (tensor (tensor (idWire (α := α)) Arg) (idMol k))) (tensor (idMol 1) P₀) := by
    have ha := tensor_assoc (idWire (α := α)) Arg (idMol k); rw [he₁] at ha
    have hr := relabelMol_congr (relabelRight 1 ek) (Equiv.refl (Fin (1 + (1 + k)))) ha
    rw [relabelMol_relabelMol_eq, Equiv.trans_refl, hek, ← relabelRight_refl 1 (1 + k),
      ← tensor_relabel_right] at hr
    exact hr
  have hcomp1 : MolIso (trace (1 + k) (relabelMol e₀ e₁
      (comp M (tensor (tensor idWire Arg) (idMol k)))))
      (trace (1 + k) (comp M' (tensor (idMol 1) P₀))) := by
    have hcm := comp_relabel_left e₀ M
      (relabelMol (Equiv.refl _) e₁ (tensor (tensor idWire Arg) (idMol k)))
    have hcr := relabelMol_congr e₀ (Equiv.refl _) (comp_relabel_right M e₁
      (tensor (tensor (idWire (α := α)) Arg) (idMol k)))
    rw [relabelMol_relabelMol_eq, Equiv.refl_trans, Equiv.trans_refl] at hcr
    exact trace_congr (1 + k) ((hcm.trans hcr).symm.trans (comp_congr (MolIso.refl M') hten))
  have hP0 : MolIso (tensor (idMol (α := α) 0) P₀) (relabelMol (Equiv.refl _) e₀ P) := by
    have h := tensor_emptyMol_left P₀
    dsimp only [P₀] at h ⊢
    rw [relabelMol_relabelMol_eq, equiv_eq_refl (ek.trans (finCastEquiv (Nat.zero_add k).symm))
      fun _ ↦ rfl, Equiv.refl_trans] at h
    exact h
  exact hstep.congr happ ((hcomp1.trans (trace_dinatural M' P₀)).trans
    (trace_congr k ((comp_congr hP0 (MolIso.refl M')).trans (comp_relabel_mid e₀ P M))))

private lemma traceRawWire_inl_inr {α : Type u} {m n : ℕ} (k : ℕ) (M : Mol α (m + k) (n + k))
    (p : NodeOutPort M.node) :
    traceRawWire k M (.inl (.inr p)) = tracePortEquiv n k (M.wire (.inr p)) := rfl

private lemma trace_wire_inr_of_inr {α : Type u} (m n k : ℕ) (M : Mol α (m + k) (n + k))
    {p : NodeOutPort M.node} {q : NodeInPort M.node} (h : M.wire (.inr p) = .inr q) :
    (trace k M).wire (.inr p) = .inr q :=
  trace_eq_inl M (x := .inr p) (y := .inr q) (by
    rw [traceRawWire_inl_inr k M p, h, tracePortEquiv_inr])

private lemma trace_wire_inr_of_inl_inl {α : Type u} (m n k : ℕ) (M : Mol α (m + k) (n + k))
    {p : NodeOutPort M.node} {o : Fin n}
    (h : M.wire (.inr p) = .inl (finSumFinEquiv (.inl o))) :
    (trace k M).wire (.inr p) = .inl o :=
  trace_eq_inl M (x := .inr p) (y := .inl o) (by
    rw [traceRawWire_inl_inr k M p, h, tracePortEquiv_inl_inl])

/-- First `β⁺` step inside `3 β⁺` of `IFTHENELSE TRUE A B` (`bckw_112.jpg`,
`concrete_machine.tex:743`) yields an intermediate molecule `S₁` containing **two** distinct
simultaneous `β⁺` redexes (showing that uniqueness of available `β⁺` sites holds at every drawn
diagram state of `bckw_112.jpg` but fails at the intermediate step right after the first `β⁺`). -/
theorem ifThenElse_true_step1_not_uniqueBetaRedex {α : Type u} (A B : Mol α 0 1) :
    ∃ S₁ : Mol α 0 1,
      EnzymeStep Enzyme.betaPlus
        (appMol (appMol (appMol ifThenElseMol trueMol) A) B) S₁ ∧
      ¬ UniqueBetaRedex S₁ := by
  let C0 : Mol α 3 2 := tensor (appNode (α := α)) idWire
  let C_ite : Mol α 3 1 := comp C0 appNode
  let R : Mol α 3 3 := comp C_ite abs2Ladder
  let L : Mol α 2 3 := tensor (trueMol (α := α)) (idMol 2)
  let T₁ : Mol α 0 1 := trace 2 (comp L R)
  refine ⟨appMol (appMol T₁ A) B, ?_, ?_⟩
  · let T₃ : Mol α 3 4 := tensor absNode (idMol 2)
    have hwrap : MolIso
        (trace (1 + 2) (relabelMol (finCastEquiv (Nat.zero_add (1 + 2)).symm)
          (finCastEquiv (Nat.add_assoc 1 1 2)) (comp R T₃)))
        ifThenElseMol := by
      rw [equiv_eq_refl (finCastEquiv (Nat.zero_add (1 + 2)).symm) fun z ↦ by fin_cases z <;> rfl,
        equiv_eq_refl (finCastEquiv (Nat.add_assoc 1 1 2)) fun z ↦ by fin_cases z <;> rfl,
        relabelMol_refl_eq]
      exact trace_congr 3 ((comp_assoc C_ite abs2Ladder T₃).trans
        (comp_congr (MolIso.refl C_ite) (comp_assoc absNode (tensor absNode idWire) T₃)))
    have hstep0 : EnzymeStep Enzyme.betaPlus (appMol ifThenElseMol trueMol) T₁ :=
      (beta_abs_trace_step 2 R trueMol).congr (appMol_congr hwrap.symm (.refl trueMol)) (.refl _)
    exact ((hstep0.tensor_left A).comp_left appNode |>.tensor_left B).comp_left appNode
  · let z0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    let uAbsK : Fin (trueMol (α := α)).numNodes := (2 : Fin 3)
    have huAbsK : (trueMol (α := α)).node uAbsK = .abs := rfl
    have hwAbsK : (trueMol (α := α)).wire (.inr ⟨uAbsK, ⟨0, Nat.zero_lt_two⟩⟩) =
        .inl (0 : Fin 1) := rfl
    let uL : Fin L.numNodes := finSumFinEquiv (.inl uAbsK)
    have huL : L.node uL = .abs := (tensorNode_inl trueMol (idMol 2) uAbsK).trans huAbsK
    have hwL : L.wire (.inr (tensorOutEquiv trueMol (idMol 2)
        (.inl ⟨uAbsK, ⟨0, Nat.zero_lt_two⟩⟩))) = .inl (0 : Fin 3) := by
      rw [tensor_wire_inr_inl, hwAbsK]; rfl
    let uApp0 : Fin C0.numNodes := finSumFinEquiv (.inl z0)
    have huApp0 : C0.node uApp0 = .app := tensorNode_inl (appNode (α := α)) idWire z0
    have hwC0 : C0.wire (.inl (0 : Fin 3)) =
        .inr (tensorInEquiv appNode idWire (.inl ⟨z0, ⟨0, Nat.zero_lt_two⟩⟩)) := by
      change C0.wire (.inl (finSumFinEquiv (m := 2) (n := 1) (.inl 0))) = _
      rw [tensor_wire_inl_inl]; rfl
    let uAppC : Fin C_ite.numNodes := finSumFinEquiv (.inl uApp0)
    have huAppC : C_ite.node uAppC = .app := (tensorNode_inl C0 appNode uApp0).trans huApp0
    have hwC_ite : C_ite.wire (.inl (0 : Fin 3)) =
        .inr (tensorInEquiv C0 appNode (.inl (tensorInEquiv appNode idWire
          (.inl ⟨z0, ⟨0, Nat.zero_lt_two⟩⟩)))) := by
      have hc := comp_wire_left C0 appNode (.inl (0 : Fin 3))
      rw [hwC0] at hc; exact hc
    let uAppR : Fin R.numNodes := finSumFinEquiv (.inl uAppC)
    have huAppR : R.node uAppR = .app := (tensorNode_inl C_ite abs2Ladder uAppC).trans huAppC
    have hwR : R.wire (.inl (0 : Fin 3)) =
        .inr (tensorInEquiv C_ite abs2Ladder (.inl (tensorInEquiv C0 appNode
          (.inl (tensorInEquiv appNode idWire (.inl ⟨z0, ⟨0, Nat.zero_lt_two⟩⟩)))))) := by
      have hc := comp_wire_left C_ite abs2Ladder (.inl (0 : Fin 3))
      rw [hwC_ite] at hc; exact hc
    let u₁ : Fin T₁.numNodes := finSumFinEquiv (.inl uL)
    let v₁ : Fin T₁.numNodes := finSumFinEquiv (.inr uAppR)
    have hu₁ : T₁.node u₁ = .abs := (tensorNode_inl L R uL).trans huL
    have hv₁ : T₁.node v₁ = .app := (tensorNode_inr L R uAppR).trans huAppR
    let pSrc₁ : NodeOutPort (comp L R).node :=
      tensorOutEquiv L R
        (.inl (tensorOutEquiv trueMol (idMol 2) (.inl ⟨uAbsK, ⟨0, Nat.zero_lt_two⟩⟩)))
    let qTgt₁ : NodeInPort (comp L R).node :=
      tensorInEquiv L R (.inr (tensorInEquiv C_ite abs2Ladder (.inl (tensorInEquiv C0 appNode
        (.inl (tensorInEquiv appNode idWire (.inl ⟨z0, ⟨0, Nat.zero_lt_two⟩⟩)))))))
    have hcompLR : (comp L R).wire (.inr pSrc₁) = .inr qTgt₁ := by
      have hc := comp_wire_left L R (.inr (tensorOutEquiv trueMol (idMol 2)
        (.inl ⟨uAbsK, ⟨0, Nat.zero_lt_two⟩⟩)))
      rw [hwL] at hc; dsimp only at hc; rw [hwR] at hc; exact hc
    have htr1_raw : (trace 2 (comp L R)).wire (.inr pSrc₁) = .inr qTgt₁ :=
      trace_wire_inr_of_inr 0 1 2 (comp L R) hcompLR
    have hp1 : (⟨u₁, ⟨0, by simp [hu₁]⟩⟩ : NodeOutPort T₁.node) = pSrc₁ :=
      sigma_fin_ext rfl rfl
    have hq1 : qTgt₁ = (⟨v₁, ⟨0, by simp [hv₁]⟩⟩ : NodeInPort T₁.node) :=
      sigma_fin_ext rfl rfl
    have htr1 : T₁.wire (.inr ⟨u₁, ⟨0, by simp [hu₁]⟩⟩) = .inr ⟨v₁, ⟨0, by simp [hv₁]⟩⟩ :=
      (congrArg T₁.wire (congrArg Sum.inr hp1)).trans
        (htr1_raw.trans (congrArg Sum.inr hq1))
    have hred₁ : IsBetaRedexAt T₁ u₁ v₁ := ⟨hu₁, hv₁, htr1⟩
    let uAbs2 : Fin (abs2Ladder (α := α)).numNodes :=
      finSumFinEquiv (.inr (finSumFinEquiv (.inl z0)))
    have huAbs2 : (abs2Ladder (α := α)).node uAbs2 = .abs :=
      (tensorNode_inr (absNode (α := α)) _ _).trans (tensorNode_inl (absNode (α := α)) idWire z0)
    have hwAbs2 : (abs2Ladder (α := α)).wire (.inr (tensorOutEquiv absNode (tensor absNode idWire)
        (.inr (tensorOutEquiv absNode idWire (.inl ⟨z0, ⟨0, Nat.zero_lt_two⟩⟩))))) =
        .inl (0 : Fin 3) := by
      have hwsub : (tensor (absNode (α := α)) idWire).wire
          (.inr (tensorOutEquiv absNode idWire (.inl ⟨z0, ⟨0, Nat.zero_lt_two⟩⟩))) =
          .inl (finSumFinEquiv (.inl (0 : Fin 2))) := by
        rw [tensor_wire_inr_inl]; rfl
      exact comp_wire_inr_inr_eq absNode (tensor absNode idWire) _ hwsub
    let u₂R : Fin R.numNodes := finSumFinEquiv (.inr uAbs2)
    have hu₂R : R.node u₂R = .abs := (tensorNode_inr C_ite abs2Ladder uAbs2).trans huAbs2
    have hwR₂ : R.wire (.inr (tensorOutEquiv C_ite abs2Ladder (.inr (tensorOutEquiv absNode
        (tensor absNode idWire) (.inr (tensorOutEquiv absNode idWire
          (.inl ⟨z0, ⟨0, Nat.zero_lt_two⟩⟩))))))) = .inl (0 : Fin 3) :=
      comp_wire_inr_inr_eq C_ite abs2Ladder _ hwAbs2
    let u₂ : Fin T₁.numNodes := finSumFinEquiv (.inr u₂R)
    have hu₂ : T₁.node u₂ = .abs := (tensorNode_inr L R u₂R).trans hu₂R
    let pSrc₂ : NodeOutPort (comp L R).node :=
      tensorOutEquiv L R (.inr (tensorOutEquiv C_ite abs2Ladder (.inr (tensorOutEquiv absNode
        (tensor absNode idWire) (.inr (tensorOutEquiv absNode idWire
          (.inl ⟨z0, ⟨0, Nat.zero_lt_two⟩⟩)))))))
    have hcomp₂ : (comp L R).wire (.inr pSrc₂) =
        .inl (finSumFinEquiv (m := 1) (n := 2) (.inl 0)) :=
      (comp_wire_inr_inr_eq L R _ hwR₂).trans rfl
    have htr2_raw : (trace 2 (comp L R)).wire (.inr pSrc₂) = .inl (0 : Fin 1) :=
      trace_wire_inr_of_inl_inl 0 1 2 (comp L R) hcomp₂
    have hp2 : (⟨u₂, ⟨0, by simp [hu₂]⟩⟩ : NodeOutPort T₁.node) = pSrc₂ :=
      sigma_fin_ext rfl rfl
    have htr2 : T₁.wire (.inr ⟨u₂, ⟨0, by simp [hu₂]⟩⟩) = .inl (0 : Fin 1) :=
      (congrArg T₁.wire (congrArg Sum.inr hp2)).trans htr2_raw
    have hroot : IsRootAbs T₁ u₂ := ⟨hu₂, htr2⟩
    let liftL : Fin T₁.numNodes → Fin (appMol (appMol T₁ A) B).numNodes := fun w ↦
      finSumFinEquiv (.inl (finSumFinEquiv (.inl
        (finSumFinEquiv (.inl (finSumFinEquiv (.inl w)))))))
    have hSite₁ : IsBetaRedexAt (appMol (appMol T₁ A) B) (liftL u₁) (liftL v₁) :=
      isBetaRedexAt_comp_inl _ _ (isBetaRedexAt_tensor_inl _ _
        (isBetaRedexAt_comp_inl _ _ (isBetaRedexAt_tensor_inl _ _ hred₁)))
    have hSite₂ : IsBetaRedexAt (appMol (appMol T₁ A) B) (liftL u₂)
        (finSumFinEquiv (.inl (finSumFinEquiv (.inl
          (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩)))))) :=
      isBetaRedexAt_comp_inl _ _ (isBetaRedexAt_tensor_inl _ _ (isBetaRedexAt_appMol_root hroot))
    rintro ⟨p, _, huniq⟩
    have h1 : (liftL u₁, liftL v₁) = p := huniq (liftL u₁, liftL v₁) hSite₁
    have h2 : (liftL u₂, finSumFinEquiv (.inl (finSumFinEquiv (.inl
        (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩)))))) = p :=
      huniq _ hSite₂
    have he : liftL v₁ = finSumFinEquiv (.inl (finSumFinEquiv (.inl
        (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩))))) :=
      congrArg Prod.snd (h1.trans h2.symm)
    have hsum1 := Sum.inl.inj (finSumFinEquiv.injective he)
    have hsum2 := Sum.inl.inj (finSumFinEquiv.injective hsum1)
    cases finSumFinEquiv.injective hsum2

end ConditionalReactionUniqueness

end

end Papers.arxiv_1309_6914
