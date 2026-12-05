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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preliminaries: Normal-Form Games, Reductions, and Transfer Upper Continuity

This module formalizes Section 2 ("Preliminaries") of Monica Patriche, *On the maximal reduction of
games* (`arXiv:1303.6991v1`, `2013-03-27`), in Lean with standard Lean axioms on top of the
reusable game-theoretic and semicontinuity infrastructure in `GameTheory` and `TransferContinuity`.

## Main declarations

- `PreferenceGame`, `IsUtilityRepresentation`, `NormalFormGame`, `IsNashEquilibrium`,
  `isNashEquilibrium_def2`: normal-form strategic games, utility representations, and pure Nash
  equilibria bridged to `GameTheory.IsNashEquilibriumOn`.
- `IsCompactGame`, `IsOwnUpperSemicontinuousGame`, `IsContinuousGame`: topological games.
- `Paring`, `IsNonemptyParing`, `strictDom`, `strictDom_trans`, `IsParingReduction`, `IsReduction`,
  `IsFastReduction`, `IsIteratedReduction`, `IsMaximalReduction`: parings, dominance, and
  reductions bridged to `GameTheory.*`.
- `upperSemicontinuousOn_iff_isClosed_superlevel`, `remark2_transferClosedValued_superlevel_iff`,
  `lemma1_iInter_closure_eq_iInter_iff`, `theorem1_tian_zhou_weierstrass`: upper semicontinuity,
  transfer closed-valuedness, and the Tian–Zhou generalized Weierstrass theorem.
- `IsUpperPseudocontinuousAtLimsup`, `IsUpperPseudocontinuousLimsup`,
  `isUpperPseudocontinuousLimsup_iff_isUpperPseudocontinuous`,
  `remark3_upperPseudocontinuous_strictly_subset_transferUpperContinuous`: Morgan–Scalzo `limsup`
  equivalence and strict inclusion in transfer upper continuity.
- Concrete witnesses: `prisonersDilemmaGame`, `morganScalzoGame`, `quadraticContinuousGame`.

## Source correspondence

Anchored to Section 2 (`\section{Preliminaries}`, lines 243–442) of
`main.tex` (`arXiv:1303.6991v1`, `2013-03-27`):

- **Subsection 2.1 (lines 258–355)**:
  - Def. 1 (lines 272–286): `PreferenceGame`, `IsUtilityRepresentation`, `NormalFormGame`,
    `NormalFormGame.toPreferenceGame`.
  - Def. 2 (lines 291–296): `IsNashEquilibrium`, `isNashEquilibrium_def2`.
  - Def. 3 (lines 298–312): `IsCompactGame`, `IsOwnUpperSemicontinuousGame`, `IsContinuousGame`
    under the standing Hausdorff assumption on strategy spaces.
  - Def. 4 (lines 313–319): `Paring`, `IsNonemptyParing`.
  - Def. 5 (lines 321–328): `strictDom`, `strictDom_iff_strictDominatesRel`.
  - Rem. 1 (lines 329–331): `strictDom_trans`.
  - Def. 6 (lines 339–354): `IsParingReduction`, `IsReduction`, `IsFastReduction`,
    `IsIteratedReduction`, `IsMaximalReduction`.
- **Subsection 2.2 (lines 356–442)**:
  - Def. 7 (lines 373–376): `upperSemicontinuous_iff_isClosed_superlevel`,
    `upperSemicontinuousOn_iff_isClosed_superlevel`.
  - Def. 8 (lines 378–384): `isTransferUpperContinuous_withBot_iff_exists_open`,
    `isTransferUpperContinuous_real_iff_exists_open`, and relative (`On`) variants.
  - Def. 9 (lines 386–390): `transferClosedValued_def9_iff`.
  - Rem. 2 (lines 392–397): `remark2_transferClosedValued_superlevel_iff` (and `_withBot`, `_real`).
  - Lem. 1 (lines 402–406): `lemma1_iInter_closure_eq_iInter_iff`.
  - Def. 10 (lines 411–417): `isTransferWeaklyUpperContinuous_withBot_iff_exists_open`,
    `isTransferWeaklyUpperContinuous_real_iff_exists_open`, and relative (`On`) variants.
  - Thm. 1 (lines 421–426): `theorem1_tian_zhou_weierstrass`,
    `theorem1_tian_zhou_weierstrass_real` (making explicit the routine tacit nonemptiness of `K`).
  - Def. 11 (lines 432–436): `IsUpperPseudocontinuousAtLimsup`, `IsUpperPseudocontinuousLimsup`,
    `isUpperPseudocontinuousLimsup_iff_isUpperPseudocontinuous`. Line 435 of
    `main.tex` contains a typographical `$f(z_0)$` for `$f(z)$` on
    the right-hand side (and omits "if for all $z \in X$") when quoting Morgan and Scalzo (2007).
  - Rem. 3 (lines 438–441): `remark3_isUpperPseudocontinuous_imp_isTransferUpperContinuous`,
    `remark3_exists_isTransferUpperContinuous_not_isUpperPseudocontinuous`,
    `remark3_upperPseudocontinuous_strictly_subset_transferUpperContinuous`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology

namespace Papers.arxiv_1303_6991

/-! ### 1. Normal-form games, preferences, Nash equilibria, and topological games -/

section GamesAndEquilibria

/-- An $n$-person strategic game in preference form over player index type `ι` and ambient
strategy spaces `X : ι → Type*`. -/
structure PreferenceGame (ι : Type*) (X : ι → Type*) where
  /-- Individual strategy set of player `i`. -/
  strategies : ∀ i, Set (X i)
  /-- Each player's strategy set is nonempty. -/
  nonempty : ∀ i, (strategies i).Nonempty
  /-- Preference relation on profiles (`pref i x y` means `x` is weakly preferred to `y`). -/
  pref : ι → (∀ j, X j) → (∀ j, X j) → Prop

/-- An $n$-person strategic game in utility normal form over player index type `ι` and ambient
strategy spaces `X : ι → Type*`. -/
structure NormalFormGame (ι : Type*) (X : ι → Type*) where
  /-- Individual strategy set of player `i`. -/
  strategies : ∀ i, Set (X i)
  /-- Each player's strategy set is nonempty. -/
  nonempty : ∀ i, (strategies i).Nonempty
  /-- Payoff (utility) function of player `i`. -/
  payoff : ι → (∀ j, X j) → ℝ

variable {ι : Type*} {X : ι → Type*}

/-- The set of feasible strategy profiles $\prod_{i \in I} G_i$ of a preference game. -/
def PreferenceGame.profiles (G : PreferenceGame ι X) : Set (∀ j, X j) :=
  Set.pi Set.univ G.strategies
/-- Definitional equality for `PreferenceGame.profiles`. -/
theorem PreferenceGame.profiles_def (G : PreferenceGame ι X) :
    G.profiles = Set.pi Set.univ G.strategies := rfl
/-- Membership characterization for `PreferenceGame.profiles`. -/
@[simp, grind =] theorem PreferenceGame.mem_profiles_iff {G : PreferenceGame ι X}
    {x : ∀ j, X j} : x ∈ G.profiles ↔ ∀ i, x i ∈ G.strategies i := by
  simp only [profiles_def, Set.mem_pi, Set.mem_univ, forall_true_left]
/-- The strategy profile space of a preference game is nonempty. -/
theorem PreferenceGame.profiles_nonempty (G : PreferenceGame ι X) : G.profiles.Nonempty :=
  ⟨fun i ↦ (G.nonempty i).choose, fun i _ ↦ (G.nonempty i).choose_spec⟩

/-- Utility representation: `G.pref i x y ↔ u i y ≤ u i x` on feasible profiles `G.profiles`. -/
def IsUtilityRepresentation (G : PreferenceGame ι X) (u : ι → (∀ j, X j) → ℝ) : Prop :=
  ∀ i, ∀ x ∈ G.profiles, ∀ y ∈ G.profiles, G.pref i x y ↔ u i y ≤ u i x
/-- Definitional equality for `IsUtilityRepresentation`. -/
theorem isUtilityRepresentation_def (G : PreferenceGame ι X) (u : ι → (∀ j, X j) → ℝ) :
    IsUtilityRepresentation G u =
      (∀ i, ∀ x ∈ G.profiles, ∀ y ∈ G.profiles, G.pref i x y ↔ u i y ≤ u i x) := rfl
/-- Logical characterization of `IsUtilityRepresentation`. -/
@[grind =] theorem isUtilityRepresentation_iff {G : PreferenceGame ι X} {u : ι → (∀ j, X j) → ℝ} :
    IsUtilityRepresentation G u ↔
      ∀ i, ∀ x ∈ G.profiles, ∀ y ∈ G.profiles, G.pref i x y ↔ u i y ≤ u i x := Iff.rfl

/-- The set of feasible strategy profiles $\prod_{i \in I} G_i$ of a normal-form game. -/
def NormalFormGame.profiles (G : NormalFormGame ι X) : Set (∀ j, X j) :=
  Set.pi Set.univ G.strategies
/-- Definitional equality for `NormalFormGame.profiles`. -/
theorem NormalFormGame.profiles_def (G : NormalFormGame ι X) :
    G.profiles = Set.pi Set.univ G.strategies := rfl
/-- Membership characterization for `NormalFormGame.profiles`. -/
@[simp, grind =] theorem NormalFormGame.mem_profiles_iff {G : NormalFormGame ι X}
    {x : ∀ j, X j} : x ∈ G.profiles ↔ ∀ i, x i ∈ G.strategies i := by
  simp only [profiles_def, Set.mem_pi, Set.mem_univ, forall_true_left]
/-- The strategy profile space of a normal-form game is nonempty. -/
theorem NormalFormGame.profiles_nonempty (G : NormalFormGame ι X) : G.profiles.Nonempty :=
  ⟨fun i ↦ (G.nonempty i).choose, fun i _ ↦ (G.nonempty i).choose_spec⟩

/-- Preference game induced by a normal-form game via `x r_i y ↔ u_i(y) ≤ u_i(x)`. -/
def NormalFormGame.toPreferenceGame (G : NormalFormGame ι X) : PreferenceGame ι X where
  strategies := G.strategies; nonempty := G.nonempty
  pref := fun i x y ↦ G.payoff i y ≤ G.payoff i x
/-- A normal-form game's payoff represents the preference relation of `G.toPreferenceGame`. -/
theorem NormalFormGame.isUtilityRepresentation_toPreferenceGame (G : NormalFormGame ι X) :
    IsUtilityRepresentation G.toPreferenceGame G.payoff := fun _ _ _ _ _ ↦ Iff.rfl
/-- Construct a normal-form game from a preference game and a representing utility profile. -/
def NormalFormGame.ofPreferenceGame (G : PreferenceGame ι X) (u : ι → (∀ j, X j) → ℝ) :
    NormalFormGame ι X where
  strategies := G.strategies; nonempty := G.nonempty; payoff := u

section NashEquilibrium
variable [DecidableEq ι]

/-- Pure Nash equilibrium for a normal-form game `G`. -/
def IsNashEquilibrium (G : NormalFormGame ι X) (x : ∀ j, X j) : Prop :=
  (∀ i, x i ∈ G.strategies i) ∧
    ∀ i, ∀ y ∈ G.strategies i, G.payoff i (Function.update x i y) ≤ G.payoff i x
/-- Definitional equality for `IsNashEquilibrium`. -/
theorem isNashEquilibrium_def (G : NormalFormGame ι X) (x : ∀ j, X j) :
    IsNashEquilibrium G x = ((∀ i, x i ∈ G.strategies i) ∧
      ∀ i, ∀ y ∈ G.strategies i, G.payoff i (Function.update x i y) ≤ G.payoff i x) := rfl
/-- Logical characterization of `IsNashEquilibrium`. -/
@[grind =] theorem isNashEquilibrium_iff {G : NormalFormGame ι X} {x : ∀ j, X j} :
    IsNashEquilibrium G x ↔ (∀ i, x i ∈ G.strategies i) ∧
      ∀ i, ∀ y ∈ G.strategies i, G.payoff i (Function.update x i y) ≤ G.payoff i x := Iff.rfl
/-- Equivalence between `IsNashEquilibrium` and `GameTheory.IsNashEquilibriumOn`. -/
theorem isNashEquilibrium_def2 (G : NormalFormGame ι X) (x : ∀ j, X j) :
    IsNashEquilibrium G x ↔ GameTheory.IsNashEquilibriumOn G.strategies G.payoff x := Iff.rfl
/-- Unilateral-profile characterization of `IsNashEquilibrium`. -/
theorem isNashEquilibrium_iff_forall_unilateral {G : NormalFormGame ι X} {x : ∀ j, X j} :
    IsNashEquilibrium G x ↔ (∀ i, x i ∈ G.strategies i) ∧
      ∀ i (y : ∀ j, X j), y i ∈ G.strategies i → (∀ j, j ≠ i → y j = x j) →
        G.payoff i y ≤ G.payoff i x :=
  GameTheory.isNashEquilibriumOn_iff_forall_unilateral
/-- Preference-relation characterization of Nash equilibrium under a utility representation. -/
theorem isNashEquilibrium_iff_pref {G : PreferenceGame ι X} {u : ι → (∀ j, X j) → ℝ}
    (hu : IsUtilityRepresentation G u) {x : ∀ j, X j} :
    ((∀ i, x i ∈ G.strategies i) ∧
        ∀ i, ∀ y ∈ G.strategies i, G.pref i x (Function.update x i y)) ↔
      GameTheory.IsNashEquilibriumOn G.strategies u x := by
  refine and_congr_right fun hx ↦ forall₂_congr fun i y ↦ imp_congr_right fun hy ↦ ?_
  refine hu i x (G.mem_profiles_iff.mpr hx) (Function.update x i y)
    (G.mem_profiles_iff.mpr fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j

end NashEquilibrium
end GamesAndEquilibria

section TopologicalGames

variable {ι : Type*} {X : ι → Type*} [∀ j, TopologicalSpace (X j)]

/-- A normal-form game is **compact** if each player's strategy set `G.strategies i` is compact.
Under the standing Hausdorff assumption on `X i`, each strategy space is compact Hausdorff. -/
def IsCompactGame (G : NormalFormGame ι X) : Prop := ∀ i, IsCompact (G.strategies i)
/-- Definitional equality for `IsCompactGame`. -/
theorem isCompactGame_def (G : NormalFormGame ι X) :
    IsCompactGame G = ∀ i, IsCompact (G.strategies i) := rfl
/-- Logical characterization of `IsCompactGame`. -/
@[grind =] theorem isCompactGame_iff {G : NormalFormGame ι X} :
    IsCompactGame G ↔ ∀ i, IsCompact (G.strategies i) := Iff.rfl
/-- In a compact game, `G.profiles` is compact in the product topology. -/
theorem IsCompactGame.isCompact_profiles {G : NormalFormGame ι X}
    (hG : IsCompactGame G) : IsCompact G.profiles :=
  isCompact_univ_pi hG
/-- Under Hausdorff separation on `X i`, every strategy set in a compact game is closed. -/
theorem IsCompactGame.isClosed_strategies [∀ j, T2Space (X j)] {G : NormalFormGame ι X}
    (hG : IsCompactGame G) (i : ι) : IsClosed (G.strategies i) :=
  (hG i).isClosed
/-- Under Hausdorff separation on `X i`, each strategy subspace `↥(G.strategies i)` is Hausdorff.
-/
theorem t2Space_strategies [∀ j, T2Space (X j)] (G : NormalFormGame ι X) (i : ι) :
    T2Space ↥(G.strategies i) := inferInstance

/-- A normal-form game is **own-uppersemicontinuous** if each slice `z ↦ u_i(z, s_{-i})` is upper
semicontinuous on `G.strategies i` for every opponent profile `s_{-i} ∈ G_{-i}`. -/
def IsOwnUpperSemicontinuousGame [DecidableEq ι] (G : NormalFormGame ι X) : Prop :=
  ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G.strategies j) →
    UpperSemicontinuousOn (fun z ↦ G.payoff i (Function.update s i z)) (G.strategies i)
/-- Definitional equality for `IsOwnUpperSemicontinuousGame`. -/
theorem isOwnUpperSemicontinuousGame_def [DecidableEq ι] (G : NormalFormGame ι X) :
    IsOwnUpperSemicontinuousGame G = (∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G.strategies j) →
      UpperSemicontinuousOn (fun z ↦ G.payoff i (Function.update s i z)) (G.strategies i)) :=
  rfl
/-- Logical characterization of `IsOwnUpperSemicontinuousGame`. -/
@[grind =] theorem isOwnUpperSemicontinuousGame_iff [DecidableEq ι] {G : NormalFormGame ι X} :
    IsOwnUpperSemicontinuousGame G ↔ ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G.strategies j) →
      UpperSemicontinuousOn (fun z ↦ G.payoff i (Function.update s i z)) (G.strategies i) :=
  Iff.rfl
/-- Equivalent formulation of `IsOwnUpperSemicontinuousGame` quantifying over `s ∈ G.profiles`. -/
theorem isOwnUpperSemicontinuousGame_iff_forall_mem_profiles [DecidableEq ι]
    {G : NormalFormGame ι X} : IsOwnUpperSemicontinuousGame G ↔ ∀ i, ∀ s ∈ G.profiles,
      UpperSemicontinuousOn (fun z ↦ G.payoff i (Function.update s i z)) (G.strategies i) := by
  refine forall_congr' fun i ↦ ⟨fun h s hs ↦ h s fun j _ ↦ hs j trivial, fun h s hs ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := G.nonempty i
  have hmem : Function.update s i x₀ ∈ G.profiles := fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hx₀
    · simpa only [Function.update_of_ne hji] using hs j hji
  simpa only [Function.update_idem] using h (Function.update s i x₀) hmem
/-- Equivalent subspace formulation of `IsOwnUpperSemicontinuousGame`. -/
theorem isOwnUpperSemicontinuousGame_iff_upperSemicontinuous_domRestrict [DecidableEq ι]
    {G : NormalFormGame ι X} :
    IsOwnUpperSemicontinuousGame G ↔
      ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G.strategies j) →
        UpperSemicontinuous ((G.strategies i).domRestrict
          fun z ↦ G.payoff i (Function.update s i z)) := by
  rw [isOwnUpperSemicontinuousGame_iff]
  simp only [upperSemicontinuousOn_iff_restrict]

/-- A normal-form game is **continuous** if each payoff `G.payoff i` is continuous on `G.profiles`.
-/
def IsContinuousGame (G : NormalFormGame ι X) : Prop :=
  ∀ i, ContinuousOn (G.payoff i) G.profiles
/-- Definitional equality for `IsContinuousGame`. -/
theorem isContinuousGame_def (G : NormalFormGame ι X) :
    IsContinuousGame G = ∀ i, ContinuousOn (G.payoff i) G.profiles := rfl
/-- Logical characterization of `IsContinuousGame`. -/
@[grind =] theorem isContinuousGame_iff {G : NormalFormGame ι X} :
    IsContinuousGame G ↔ ∀ i, ContinuousOn (G.payoff i) G.profiles := Iff.rfl
/-- Equivalent formulation of `IsContinuousGame` as continuity on `∀ j, ↥(G.strategies j)`. -/
theorem isContinuousGame_iff_continuous_subtype {G : NormalFormGame ι X} :
    IsContinuousGame G ↔
      ∀ i, Continuous (fun s : ∀ j, G.strategies j ↦ G.payoff i (fun j ↦ (s j).1)) := by
  let toPi : (∀ j, G.strategies j) → ↥G.profiles :=
    fun s ↦ ⟨fun j ↦ (s j).1, fun j _ ↦ (s j).2⟩
  let ofPi : ↥G.profiles → (∀ j, G.strategies j) := fun s j ↦ ⟨s.1 j, s.2 j trivial⟩
  have htoPi : Continuous toPi :=
    Continuous.subtype_mk (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)) _
  have hofPi : Continuous ofPi :=
    continuous_pi fun j ↦ Continuous.subtype_mk ((continuous_apply j).comp continuous_subtype_val) _
  refine forall_congr' fun i ↦ ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine ⟨fun h ↦ h.comp htoPi, fun h ↦ ?_⟩
  change Continuous ((fun s : ∀ j, G.strategies j ↦ G.payoff i (fun j ↦ (s j).1)) ∘ ofPi)
  exact h.comp hofPi
/-- Every continuous game is own-uppersemicontinuous. -/
theorem IsContinuousGame.isOwnUpperSemicontinuousGame [DecidableEq ι] {G : NormalFormGame ι X}
    (hG : IsContinuousGame G) : IsOwnUpperSemicontinuousGame G := by
  intro i s hs
  have hupd : Continuous (fun z : X i ↦ Function.update s i z) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hji]; exact continuous_const
  refine ((hG i).comp hupd.continuousOn fun z hz j _ ↦ ?_).upperSemicontinuousOn
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hz
  · simpa only [Function.update_of_ne hji] using hs j hji

end TopologicalGames

/-! ### 2. Parings, strict dominance, and game reductions -/

section ParingsAndReductions

/-- A **paring** of a normal-form game `G` is a family of subsets `H_i ⊆ G_i` with the restricted
payoffs `u'_i = u_i|_{\prod_j H_j}`. -/
@[ext]
structure Paring {ι : Type*} {X : ι → Type*} (G : NormalFormGame ι X) where
  /-- Strategy subset of player `i`. -/
  strategies : ∀ i, Set (X i)
  /-- Coordinatewise inclusion `H_i ⊆ G_i`. -/
  subset : ∀ i, strategies i ⊆ G.strategies i

variable {ι : Type*} {X : ι → Type*}

/-- A game `G` viewed as a paring of itself. -/
def Paring.self (G : NormalFormGame ι X) : Paring G where
  strategies := G.strategies; subset := fun _ ↦ Set.Subset.rfl
/-- The profile subset $\prod_{i \in I} H_i$ of a paring `H`. -/
def Paring.profiles {G : NormalFormGame ι X} (H : Paring G) : Set (∀ j, X j) :=
  Set.pi Set.univ H.strategies
/-- Definitional equality for `Paring.profiles`. -/
theorem Paring.profiles_def {G : NormalFormGame ι X} (H : Paring G) :
    H.profiles = Set.pi Set.univ H.strategies := rfl
/-- Membership characterization for `Paring.profiles`. -/
@[simp, grind =] theorem Paring.mem_profiles_iff {G : NormalFormGame ι X} {H : Paring G}
    {x : ∀ j, X j} : x ∈ H.profiles ↔ ∀ i, x i ∈ H.strategies i := by
  simp only [profiles_def, Set.mem_pi, Set.mem_univ, forall_true_left]
/-- Restricted payoff $u'_i = u_i|_{\prod_j H_j}$ of a paring `H`. -/
def Paring.restrictedPayoff {G : NormalFormGame ι X} (H : Paring G) (i : ι) (x : H.profiles) : ℝ :=
  G.payoff i x.1
/-- Definitional equality for `Paring.restrictedPayoff`. -/
theorem Paring.restrictedPayoff_def {G : NormalFormGame ι X} (H : Paring G) (i : ι)
    (x : H.profiles) : H.restrictedPayoff i x = G.payoff i x.1 := rfl

/-- A paring `H` of `G` is **nonempty** if `H_i` is nonempty for every player `i`. -/
def IsNonemptyParing {G : NormalFormGame ι X} (H : Paring G) : Prop :=
  ∀ i, (H.strategies i).Nonempty
/-- Definitional equality for `IsNonemptyParing`. -/
theorem isNonemptyParing_def {G : NormalFormGame ι X} (H : Paring G) :
    IsNonemptyParing H = ∀ i, (H.strategies i).Nonempty := rfl
/-- Logical characterization of `IsNonemptyParing`. -/
@[grind =] theorem isNonemptyParing_iff {G : NormalFormGame ι X} {H : Paring G} :
    IsNonemptyParing H ↔ ∀ i, (H.strategies i).Nonempty := Iff.rfl
/-- Every game viewed as a paring of itself is nonempty. -/
theorem isNonemptyParing_self (G : NormalFormGame ι X) : IsNonemptyParing (Paring.self G) :=
  G.nonempty
/-- View a nonempty paring `H` of `G` as a normal-form game. -/
def Paring.toNormalFormGame {G : NormalFormGame ι X} (H : Paring G) (hne : IsNonemptyParing H) :
    NormalFormGame ι X where
  strategies := H.strategies; nonempty := hne; payoff := G.payoff

section DominanceAndReductions

variable {ι : Type*} {X : ι → Type*}

/-- Nonemptiness of opponent strategy sets matches nonemptiness of $H_{-i} = \prod_{j \ne i} H_j$.
-/
theorem opp_pi_nonempty_iff (S : ∀ i, Set (X i)) (i : ι) (x₀ : X i) :
    (Set.pi {j | j ≠ i} S).Nonempty ↔ ∀ j, j ≠ i → (S j).Nonempty := by
  refine ⟨fun ⟨s, hs⟩ j hj ↦ ⟨s j, hs j hj⟩, fun h ↦ ?_⟩
  classical
  refine ⟨fun j ↦ if hj : j = i then hj ▸ x₀ else (h j hj).choose, fun j hj ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hj
  dsimp only
  rw [dite_eq_right hj]
  exact (h j hj).choose_spec

variable [DecidableEq ι]

/-- Given a paring `H` of `G`, `y ∈ G_i` **strictly dominates** `x ∈ G_i` relative to `H`
($y \succ_H x$) if $H_{-i} \neq \emptyset$ and $u_i(y, s_{-i}) > u_i(x, s_{-i})$ for every
$s_{-i} \in H_{-i}$. -/
def strictDom (G : NormalFormGame ι X) (H : Paring G) (i : ι) (y x : X i) : Prop :=
  y ∈ G.strategies i ∧ x ∈ G.strategies i ∧
    GameTheory.StrictDominatesRel H.strategies G.payoff i y x
/-- Definitional equality for `strictDom`. -/
theorem strictDom_def (G : NormalFormGame ι X) (H : Paring G) (i : ι) (y x : X i) :
    strictDom G H i y x = (y ∈ G.strategies i ∧ x ∈ G.strategies i ∧
      GameTheory.StrictDominatesRel H.strategies G.payoff i y x) := rfl
/-- Logical characterization of `strictDom`. -/
@[simp, grind =] theorem strictDom_iff {G : NormalFormGame ι X} {H : Paring G} {i : ι}
    {y x : X i} : strictDom G H i y x ↔ y ∈ G.strategies i ∧ x ∈ G.strategies i ∧
      GameTheory.StrictDominatesRel H.strategies G.payoff i y x := Iff.rfl
/-- Bridge from `strictDom` to `GameTheory.StrictDominatesRel` for strategies in `G.strategies i`.
-/
theorem strictDom_iff_strictDominatesRel {G : NormalFormGame ι X} {H : Paring G} {i : ι}
    {y x : X i} (hy : y ∈ G.strategies i) (hx : x ∈ G.strategies i) :
    strictDom G H i y x ↔ GameTheory.StrictDominatesRel H.strategies G.payoff i y x := by
  simp only [strictDom_iff, hy, hx, true_and]
/-- Characterization of `strictDom` via nonemptiness of $H_{-i}$ as a dependent product. -/
theorem strictDom_iff_opp_pi_nonempty {G : NormalFormGame ι X} {H : Paring G} {i : ι}
    {y x : X i} :
    strictDom G H i y x ↔ y ∈ G.strategies i ∧ x ∈ G.strategies i ∧
      (Set.pi {j | j ≠ i} H.strategies).Nonempty ∧
        ∀ s ∈ Set.pi {j | j ≠ i} H.strategies,
          G.payoff i (Function.update s i x) < G.payoff i (Function.update s i y) := by
  simp only [strictDom_iff, GameTheory.strictDominatesRel_iff, opp_pi_nonempty_iff _ i x,
    Set.mem_pi, Set.mem_ofPred_eq]
/-- `strictDom` is irreflexive. -/
theorem strictDom.irrefl {G : NormalFormGame ι X} {H : Paring G} {i : ι} {x : X i} :
    ¬ strictDom G H i x x :=
  fun h ↦ GameTheory.StrictDominatesRel.irrefl h.2.2
/-- `strictDom` is asymmetric. -/
theorem strictDom.asymm {G : NormalFormGame ι X} {H : Paring G} {i : ι} {y x : X i}
    (h : strictDom G H i y x) : ¬ strictDom G H i x y :=
  fun h' ↦ h.2.2.asymm h'.2.2
/-- Transitivity of the strict dominance relation $\succ_H$ on $G_i$. -/
theorem strictDom_trans {G : NormalFormGame ι X} {H : Paring G} {i : ι} {z y x : X i}
    (hzy : strictDom G H i z y) (hyx : strictDom G H i y x) : strictDom G H i z x :=
  ⟨hzy.1, hyx.2.1, hzy.2.2.trans hyx.2.2⟩

/-- One-step reduction $A \to B$ between two parings of `G`. -/
def IsParingReduction (G : NormalFormGame ι X) (A B : Paring G) : Prop :=
  (∀ i, B.strategies i ⊆ A.strategies i) ∧
    ∀ i, ∀ x ∈ A.strategies i, x ∉ B.strategies i →
      ∃ y ∈ A.strategies i, strictDom G A i y x
/-- Definitional equality for `IsParingReduction`. -/
theorem isParingReduction_def (G : NormalFormGame ι X) (A B : Paring G) :
    IsParingReduction G A B = ((∀ i, B.strategies i ⊆ A.strategies i) ∧
      ∀ i, ∀ x ∈ A.strategies i, x ∉ B.strategies i →
        ∃ y ∈ A.strategies i, strictDom G A i y x) := rfl
/-- Logical characterization of `IsParingReduction`. -/
@[simp, grind =] theorem isParingReduction_iff {G : NormalFormGame ι X} {A B : Paring G} :
    IsParingReduction G A B ↔ (∀ i, B.strategies i ⊆ A.strategies i) ∧
      ∀ i, ∀ x ∈ A.strategies i, x ∉ B.strategies i →
        ∃ y ∈ A.strategies i, strictDom G A i y x := Iff.rfl
/-- Bridge from `IsParingReduction` to `GameTheory.IsPureReduction`. -/
theorem isParingReduction_iff_isPureReduction {G : NormalFormGame ι X} {A B : Paring G} :
    IsParingReduction G A B ↔
      GameTheory.IsPureReduction G.payoff A.strategies B.strategies := by
  simp only [isParingReduction_iff, GameTheory.isPureReduction_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i x ↦
    imp_congr_right fun hx ↦ imp_congr_right fun _ ↦ exists_congr fun y ↦
      and_congr_right fun hy ↦ strictDom_iff_strictDominatesRel (A.subset i hy) (A.subset i hx)
/-- Reflexivity of `IsParingReduction`. -/
theorem IsParingReduction.refl (G : NormalFormGame ι X) (A : Paring G) :
    IsParingReduction G A A :=
  isParingReduction_iff_isPureReduction.mpr (GameTheory.IsPureReduction.refl G.payoff A.strategies)

/-- One-step reduction $G \to H$ from a game `G` to a paring `H`. -/
def IsReduction (G : NormalFormGame ι X) (H : Paring G) : Prop :=
  IsParingReduction G (Paring.self G) H
/-- Definitional equality for `IsReduction`. -/
theorem isReduction_def (G : NormalFormGame ι X) (H : Paring G) :
    IsReduction G H = IsParingReduction G (Paring.self G) H := rfl
/-- Logical characterization of `IsReduction`. -/
@[simp, grind =] theorem isReduction_iff {G : NormalFormGame ι X} {H : Paring G} :
    IsReduction G H ↔ ∀ i, ∀ x ∈ G.strategies i, x ∉ H.strategies i →
      ∃ y ∈ G.strategies i, strictDom G (Paring.self G) i y x := by
  simp only [isReduction_def, isParingReduction_iff, Paring.self, H.subset, implies_true, true_and]
/-- Bridge from `IsReduction` to `GameTheory.IsPureReduction`. -/
theorem isReduction_iff_isPureReduction {G : NormalFormGame ι X} {H : Paring G} :
    IsReduction G H ↔ GameTheory.IsPureReduction G.payoff G.strategies H.strategies :=
  isParingReduction_iff_isPureReduction

/-- Fast one-step reduction $G \to H$: `IsReduction G H` deleting every strategy strictly
dominated in `G`. -/
def IsFastReduction (G : NormalFormGame ι X) (H : Paring G) : Prop :=
  IsReduction G H ∧ ∀ i, ∀ y ∈ G.strategies i, ∀ x ∈ G.strategies i,
    strictDom G (Paring.self G) i y x → x ∉ H.strategies i
/-- Definitional equality for `IsFastReduction`. -/
theorem isFastReduction_def (G : NormalFormGame ι X) (H : Paring G) :
    IsFastReduction G H = (IsReduction G H ∧ ∀ i, ∀ y ∈ G.strategies i, ∀ x ∈ G.strategies i,
      strictDom G (Paring.self G) i y x → x ∉ H.strategies i) := rfl
/-- Logical characterization of `IsFastReduction`. -/
@[simp, grind =] theorem isFastReduction_iff {G : NormalFormGame ι X} {H : Paring G} :
    IsFastReduction G H ↔ IsReduction G H ∧ ∀ i, ∀ y ∈ G.strategies i, ∀ x ∈ G.strategies i,
      strictDom G (Paring.self G) i y x → x ∉ H.strategies i := Iff.rfl
/-- Bridge from `IsFastReduction` to `GameTheory.IsFastPureReduction`. -/
theorem isFastReduction_iff_isFastPureReduction {G : NormalFormGame ι X} {H : Paring G} :
    IsFastReduction G H ↔ GameTheory.IsFastPureReduction G.payoff G.strategies H.strategies := by
  rw [isFastReduction_iff, isReduction_iff_isPureReduction, GameTheory.isFastPureReduction_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i y ↦ imp_congr_right fun hy ↦
    forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
  rw [strictDom_iff_strictDominatesRel hy hx, Paring.self]

/-- Iterated reduction $G \to^* H$ from a game `G` to a paring `H`. -/
def IsIteratedReduction (G : NormalFormGame ι X) (H : Paring G) : Prop :=
  ∃ seq : ℕ → Paring G, seq 0 = Paring.self G ∧
    (∀ t, IsParingReduction G (seq t) (seq (t + 1))) ∧
    ∀ i, H.strategies i = ⋂ t, (seq t).strategies i
/-- Definitional equality for `IsIteratedReduction`. -/
theorem isIteratedReduction_def (G : NormalFormGame ι X) (H : Paring G) :
    IsIteratedReduction G H = (∃ seq : ℕ → Paring G, seq 0 = Paring.self G ∧
      (∀ t, IsParingReduction G (seq t) (seq (t + 1))) ∧
      ∀ i, H.strategies i = ⋂ t, (seq t).strategies i) := rfl
/-- Logical characterization of `IsIteratedReduction`. -/
@[grind =] theorem isIteratedReduction_iff {G : NormalFormGame ι X} {H : Paring G} :
    IsIteratedReduction G H ↔ ∃ seq : ℕ → Paring G, seq 0 = Paring.self G ∧
      (∀ t, IsParingReduction G (seq t) (seq (t + 1))) ∧
      ∀ i, H.strategies i = ⋂ t, (seq t).strategies i := Iff.rfl
/-- Bridge from `IsIteratedReduction` to `GameTheory.IsIteratedPureReduction`. -/
theorem isIteratedReduction_iff_isIteratedPureReduction {G : NormalFormGame ι X} {H : Paring G} :
    IsIteratedReduction G H ↔
      GameTheory.IsIteratedPureReduction G.payoff G.strategies H.strategies := by
  constructor
  · rintro ⟨seq, h0, hstep, hB⟩
    exact ⟨fun t ↦ (seq t).strategies, congrArg Paring.strategies h0,
      fun t ↦ isParingReduction_iff_isPureReduction.mp (hstep t), hB⟩
  · rintro ⟨seq, h0, hstep, hB⟩
    have hsub : ∀ t i, seq t i ⊆ G.strategies i := fun t ↦ by
      induction t with
      | zero => intro i; rw [h0]
      | succ t ih => intro i; exact ((hstep t).subset i).trans (ih i)
    exact ⟨fun t ↦ ⟨seq t, hsub t⟩, Paring.ext h0,
      fun t ↦ isParingReduction_iff_isPureReduction.mpr (hstep t), hB⟩
/-- A finite reduction chain yields an iterated reduction by stabilizing at the final stage. -/
theorem IsIteratedReduction.of_finite_seq {G : NormalFormGame ι X} {H : Paring G}
    (n : ℕ) (seq : Fin (n + 1) → Paring G) (h0 : seq 0 = Paring.self G)
    (hstep : ∀ k : Fin n, IsParingReduction G (seq k.castSucc) (seq k.succ))
    (hlast : H = seq ⟨n, Nat.lt_succ_self n⟩) : IsIteratedReduction G H := by
  let extSeq : ℕ → Paring G := fun t ↦ seq ⟨min t n, Nat.lt_succ_of_le (min_le_right t n)⟩
  have hstep_ext : ∀ t, IsParingReduction G (extSeq t) (extSeq (t + 1)) := fun t ↦ by
    by_cases ht : t < n
    · have hm0 : min t n = t := min_eq_left ht.le
      have hm1 : min (t + 1) n = t + 1 := min_eq_left ht
      simp only [extSeq, hm0, hm1]
      change IsParingReduction G (seq (Fin.castSucc ⟨t, ht⟩)) (seq (Fin.succ ⟨t, ht⟩))
      exact hstep ⟨t, ht⟩
    · have hm0 : min t n = n := min_eq_right (not_lt.mp ht)
      have hm1 : min (t + 1) n = n := min_eq_right (Nat.le_succ_of_le (not_lt.mp ht))
      simpa only [extSeq, hm0, hm1] using IsParingReduction.refl G (seq ⟨n, Nat.lt_succ_self n⟩)
  have hmono : ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → ∀ i,
      (extSeq t₂).strategies i ⊆ (extSeq t₁).strategies i := fun t₁ t₂ hle i ↦ by
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact ((hstep_ext m).1 i).trans ih
  refine ⟨extSeq, h0, hstep_ext, fun i ↦ Set.Subset.antisymm (Set.subset_iInter fun t ↦ ?_) ?_⟩
  · by_cases htn : t ≤ n
    · simpa only [extSeq, min_eq_right le_rfl, ← hlast] using hmono t n htn i
    · simp only [extSeq, min_eq_right (not_lt.mp (fun h ↦ htn h.le)), ← hlast, Set.Subset.rfl]
  · simpa only [extSeq, min_eq_right le_rfl, ← hlast] using
      Set.iInter_subset (fun t ↦ (extSeq t).strategies i) n

/-- Maximal iterated reduction $H$ of a game `G`. -/
def IsMaximalReduction (G : NormalFormGame ι X) (H : Paring G) : Prop :=
  IsIteratedReduction G H ∧ ∀ H' : Paring G, IsParingReduction G H H' → H' = H
/-- Definitional equality for `IsMaximalReduction`. -/
theorem isMaximalReduction_def (G : NormalFormGame ι X) (H : Paring G) :
    IsMaximalReduction G H =
      (IsIteratedReduction G H ∧ ∀ H' : Paring G, IsParingReduction G H H' → H' = H) := rfl
/-- Logical characterization of `IsMaximalReduction`. -/
@[grind =] theorem isMaximalReduction_iff {G : NormalFormGame ι X} {H : Paring G} :
    IsMaximalReduction G H ↔
      IsIteratedReduction G H ∧ ∀ H' : Paring G, IsParingReduction G H H' → H' = H := Iff.rfl
/-- Bridge from `IsMaximalReduction` to `GameTheory.IsMaximalPureReduction`. -/
theorem isMaximalReduction_iff_isMaximalPureReduction {G : NormalFormGame ι X} {H : Paring G} :
    IsMaximalReduction G H ↔
      GameTheory.IsMaximalPureReduction G.payoff G.strategies H.strategies := by
  rw [isMaximalReduction_iff, isIteratedReduction_iff_isIteratedPureReduction,
    GameTheory.isMaximalPureReduction_iff]
  refine and_congr_right fun _ ↦ ⟨fun h C hC ↦ ?_, fun h C hC ↦ Paring.ext ?_⟩
  · let C' : Paring G := ⟨C, fun i ↦ (hC.subset i).trans (H.subset i)⟩
    exact congrArg Paring.strategies (h C' (isParingReduction_iff_isPureReduction.mpr hC))
  · exact h C.strategies (isParingReduction_iff_isPureReduction.mp hC)

/-- Pure Nash equilibria of `G` remain equilibria on any one-step reduction `H`. -/
theorem IsReduction.isNashEquilibriumOn {G : NormalFormGame ι X} {H : Paring G}
    (hred : IsReduction G H) {x : ∀ j, X j} (hx : IsNashEquilibrium G x) :
    GameTheory.IsNashEquilibriumOn H.strategies G.payoff x :=
  (isReduction_iff_isPureReduction.mp hred).isNashEquilibriumOn
    ((isNashEquilibrium_def2 G x).mp hx)
/-- Pure Nash equilibria of `G` persist on any iterated reduction `H`. -/
theorem IsIteratedReduction.isNashEquilibriumOn {G : NormalFormGame ι X} {H : Paring G}
    (hiter : IsIteratedReduction G H) {x : ∀ j, X j} (hx : IsNashEquilibrium G x) :
    GameTheory.IsNashEquilibriumOn H.strategies G.payoff x :=
  (isIteratedReduction_iff_isIteratedPureReduction.mp hiter).isNashEquilibriumOn
    ((isNashEquilibrium_def2 G x).mp hx)

end DominanceAndReductions

end ParingsAndReductions

/-! ### 3. Transfer upper continuity and upper pseudocontinuity -/

section SemicontinuityAndTransfer

open PaperLib.Topology

variable {X Y : Type*} [TopologicalSpace X]

private lemma eventually_nhds_exists_open_iff {y : X} {P : X → Prop} :
    (∀ᶠ z in 𝓝 y, P z) ↔ ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, P z := by
  rw [eventually_nhds_iff]
  exact ⟨fun ⟨U, hP, hUo, hyU⟩ ↦ ⟨U, hUo, hyU, hP⟩, fun ⟨U, hUo, hyU, hP⟩ ↦ ⟨U, hP, hUo, hyU⟩⟩

private lemma eventually_nhdsWithin_exists_open_iff {y : X} {s : Set X} {P : X → Prop} :
    (∀ᶠ z in 𝓝[s] y, P z) ↔ ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U ∩ s, P z := by
  rw [eventually_nhdsWithin_iff, eventually_nhds_exists_open_iff]
  exact ⟨fun ⟨U, hUo, hyU, hP⟩ ↦ ⟨U, hUo, hyU, fun z ⟨hzU, hzs⟩ ↦ hP z hzU hzs⟩,
    fun ⟨U, hUo, hyU, hP⟩ ↦ ⟨U, hUo, hyU, fun z hzU hzs ↦ hP z ⟨hzU, hzs⟩⟩⟩

/-- Upper semicontinuity on `X` is equivalent to closedness of all superlevel sets `{x | r ≤ f x}`.
-/
theorem upperSemicontinuous_iff_isClosed_superlevel {f : X → ℝ} :
    UpperSemicontinuous f ↔ ∀ r : ℝ, IsClosed {x : X | r ≤ f x} :=
  upperSemicontinuous_iff_isClosed_preimage
/-- Upper semicontinuity on `s ⊆ X` is equivalent to closedness in `↥s` of every superlevel set
`{x : ↥s | r ≤ f x.1}`. -/
theorem upperSemicontinuousOn_iff_isClosed_superlevel {f : X → ℝ} {s : Set X} :
    UpperSemicontinuousOn f s ↔ ∀ r : ℝ, IsClosed {x : ↥s | r ≤ f x.1} := by
  rw [← upperSemicontinuousOn_iff_restrict, upperSemicontinuous_iff_isClosed_preimage]
  rfl
/-- Intersection-with-closed-set form of `UpperSemicontinuousOn` via
`upperSemicontinuousOn_iff_preimage_Ici`. -/
theorem upperSemicontinuousOn_iff_isClosed_preimage_inter {f : X → ℝ} {s : Set X} :
    UpperSemicontinuousOn f s ↔
      ∀ r : ℝ, ∃ C : Set X, IsClosed C ∧ s ∩ {x : X | r ≤ f x} = s ∩ C :=
  upperSemicontinuousOn_iff_preimage_Ici

/-- Open-neighborhood characterization of global transfer upper continuity for `WithBot ℝ`. -/
theorem isTransferUpperContinuous_withBot_iff_exists_open {f : X → WithBot ℝ} :
    IsTransferUpperContinuous f ↔
      ∀ x y : X, f y < f x → ∃ x' : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, f z < f x' := by
  simp only [isTransferUpperContinuous_iff, eventually_nhds_exists_open_iff]
/-- Open-neighborhood characterization of global transfer upper continuity for `ℝ`. -/
theorem isTransferUpperContinuous_real_iff_exists_open {f : X → ℝ} :
    IsTransferUpperContinuous f ↔
      ∀ x y : X, f y < f x → ∃ x' : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, f z < f x' := by
  simp only [isTransferUpperContinuous_iff, eventually_nhds_exists_open_iff]
/-- Open-neighborhood characterization of relative transfer upper continuity for `WithBot ℝ`. -/
theorem isTransferUpperContinuousOn_withBot_iff_exists_open {f : X → WithBot ℝ} {s : Set X} :
    IsTransferUpperContinuousOn f s ↔ ∀ x ∈ s, ∀ y ∈ s, f y < f x →
      ∃ x' ∈ s, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U ∩ s, f z < f x' := by
  simp only [isTransferUpperContinuousOn_iff, eventually_nhdsWithin_exists_open_iff]
/-- Open-neighborhood characterization of relative transfer upper continuity for `ℝ`. -/
theorem isTransferUpperContinuousOn_real_iff_exists_open {f : X → ℝ} {s : Set X} :
    IsTransferUpperContinuousOn f s ↔ ∀ x ∈ s, ∀ y ∈ s, f y < f x →
      ∃ x' ∈ s, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U ∩ s, f z < f x' := by
  simp only [isTransferUpperContinuousOn_iff, eventually_nhdsWithin_exists_open_iff]

omit [TopologicalSpace X] in
/-- Pointwise characterization of transfer closed-valued correspondences `F : X → Set Y`. -/
theorem transferClosedValued_def9_iff [TopologicalSpace Y] {F : X → Set Y} :
    TransferClosedValued F ↔ ∀ x : X, ∀ y : Y, y ∉ F x → ∃ x' : X, y ∉ closure (F x') :=
  transferClosedValued_iff_forall.trans forall_comm

/-- Superlevel characterization of transfer upper continuity into any linear order `β`. -/
theorem remark2_transferClosedValued_superlevel_iff {β : Type*} [LinearOrder β] {f : X → β} :
    TransferClosedValued (fun x ↦ {y : X | f x ≤ f y}) ↔ IsTransferUpperContinuous f :=
  transferClosedValued_superlevel_iff
/-- Superlevel characterization of transfer upper continuity for `WithBot ℝ`-valued maps. -/
theorem remark2_transferClosedValued_superlevel_iff_withBot {f : X → WithBot ℝ} :
    TransferClosedValued (fun x ↦ {y : X | f x ≤ f y}) ↔ IsTransferUpperContinuous f :=
  transferClosedValued_superlevel_iff
/-- Superlevel characterization of transfer upper continuity for real-valued maps. -/
theorem remark2_transferClosedValued_superlevel_iff_real {f : X → ℝ} :
    TransferClosedValued (fun x ↦ {y : X | f x ≤ f y}) ↔ IsTransferUpperContinuous f :=
  transferClosedValued_superlevel_iff
/-- Relative superlevel characterization on `s` into any linear order `β`. -/
theorem remark2_transferClosedValued_superlevelOn_iff {β : Type*} [LinearOrder β] {f : X → β}
    {s : Set X} : TransferClosedValued (fun x : s ↦ {y : s | s.domRestrict f x ≤
      s.domRestrict f y}) ↔ IsTransferUpperContinuousOn f s :=
  transferClosedValued_superlevel_domRestrict_iff

omit [TopologicalSpace X] in
/-- Closure-intersection characterization of transfer closed-valued correspondences:
`(⋂ x, closure (F x)) = ⋂ x, F x` holds if and only if `F` is transfer closed-valued. -/
theorem lemma1_iInter_closure_eq_iInter_iff [TopologicalSpace Y] {F : X → Set Y} :
    (⋂ x, closure (F x) = ⋂ x, F x) ↔ TransferClosedValued F :=
  transferClosedValued_iff.symm

/-- Open-neighborhood characterization of global weak transfer upper continuity for `WithBot ℝ`. -/
theorem isTransferWeaklyUpperContinuous_withBot_iff_exists_open {f : X → WithBot ℝ} :
    IsTransferWeaklyUpperContinuous f ↔
      ∀ x y : X, f y < f x → ∃ x' : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, f z ≤ f x' := by
  simp only [isTransferWeaklyUpperContinuous_iff, eventually_nhds_exists_open_iff]
/-- Open-neighborhood characterization of global weak transfer upper continuity for `ℝ`. -/
theorem isTransferWeaklyUpperContinuous_real_iff_exists_open {f : X → ℝ} :
    IsTransferWeaklyUpperContinuous f ↔
      ∀ x y : X, f y < f x → ∃ x' : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, f z ≤ f x' := by
  simp only [isTransferWeaklyUpperContinuous_iff, eventually_nhds_exists_open_iff]
/-- Open-neighborhood characterization of relative weak transfer upper continuity for `WithBot ℝ`.
-/
theorem isTransferWeaklyUpperContinuousOn_withBot_iff_exists_open {f : X → WithBot ℝ} {s : Set X} :
    IsTransferWeaklyUpperContinuousOn f s ↔ ∀ x ∈ s, ∀ y ∈ s, f y < f x →
      ∃ x' ∈ s, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U ∩ s, f z ≤ f x' := by
  simp only [isTransferWeaklyUpperContinuousOn_iff, eventually_nhdsWithin_exists_open_iff]
/-- Open-neighborhood characterization of relative weak transfer upper continuity for `ℝ`. -/
theorem isTransferWeaklyUpperContinuousOn_real_iff_exists_open {f : X → ℝ} {s : Set X} :
    IsTransferWeaklyUpperContinuousOn f s ↔ ∀ x ∈ s, ∀ y ∈ s, f y < f x →
      ∃ x' ∈ s, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U ∩ s, f z ≤ f x' := by
  simp only [isTransferWeaklyUpperContinuousOn_iff, eventually_nhdsWithin_exists_open_iff]

/-- **Tian–Zhou Generalized Weierstrass Theorem** for `(ℝ ∪ {-∞})`-valued maps (`WithBot ℝ`) on
a nonempty compact subset `K ⊆ X`. Nonemptiness of `K` is a routine tacit assumption of
Weierstrass maximum attainment. -/
theorem theorem1_tian_zhou_weierstrass {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (f : X → WithBot ℝ) : (∃ x ∈ K, IsMaxOn f K x) ↔ IsTransferWeaklyUpperContinuousOn f K :=
  hK.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn_withBot hKne
/-- **Tian–Zhou Generalized Weierstrass Theorem** for real-valued maps on a nonempty compact
subset `K ⊆ X`. Nonemptiness of `K` is a routine tacit assumption of Weierstrass attainment. -/
theorem theorem1_tian_zhou_weierstrass_real {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (f : X → ℝ) : (∃ x ∈ K, IsMaxOn f K x) ↔ IsTransferWeaklyUpperContinuousOn f K :=
  hK.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn_real hKne

end SemicontinuityAndTransfer

section UpperPseudocontinuityLimsup

variable {X : Type*} [TopologicalSpace X]

/-- Morgan–Scalzo `limsup` formulation of upper pseudocontinuity at `z₀`: for every `z : X`
with `f z₀ < f z`, the extended real upper limit `limsup_{y → z₀} f y` is strictly less than
`f z`. -/
def IsUpperPseudocontinuousAtLimsup (f : X → ℝ) (z₀ : X) : Prop :=
  ∀ z : X, f z₀ < f z → Filter.limsup (fun y ↦ (f y : EReal)) (𝓝 z₀) < (f z : EReal)
/-- Definitional equality for `IsUpperPseudocontinuousAtLimsup`. -/
theorem isUpperPseudocontinuousAtLimsup_def (f : X → ℝ) (z₀ : X) :
    IsUpperPseudocontinuousAtLimsup f z₀ =
      (∀ z : X, f z₀ < f z → Filter.limsup (fun y ↦ (f y : EReal)) (𝓝 z₀) < (f z : EReal)) := rfl
/-- Characterization of `IsUpperPseudocontinuousAtLimsup`. -/
@[simp low, grind =] theorem isUpperPseudocontinuousAtLimsup_iff {f : X → ℝ} {z₀ : X} :
    IsUpperPseudocontinuousAtLimsup f z₀ ↔
      ∀ z : X, f z₀ < f z → Filter.limsup (fun y ↦ (f y : EReal)) (𝓝 z₀) < (f z : EReal) := Iff.rfl

/-- Global Morgan–Scalzo `limsup` formulation of upper pseudocontinuity on `X`. -/
def IsUpperPseudocontinuousLimsup (f : X → ℝ) : Prop :=
  ∀ z₀ : X, IsUpperPseudocontinuousAtLimsup f z₀
/-- Definitional equality for `IsUpperPseudocontinuousLimsup`. -/
theorem isUpperPseudocontinuousLimsup_def (f : X → ℝ) :
    IsUpperPseudocontinuousLimsup f = ∀ z₀ : X, IsUpperPseudocontinuousAtLimsup f z₀ := rfl
/-- Characterization of `IsUpperPseudocontinuousLimsup`. -/
@[simp low, grind =] theorem isUpperPseudocontinuousLimsup_iff {f : X → ℝ} :
    IsUpperPseudocontinuousLimsup f ↔ ∀ z₀ : X, IsUpperPseudocontinuousAtLimsup f z₀ := Iff.rfl

/-- Equivalence between the Morgan–Scalzo `limsup` formulation at `z₀` and
`IsUpperPseudocontinuousAt`. -/
theorem isUpperPseudocontinuousAtLimsup_iff_isUpperPseudocontinuousAt {f : X → ℝ} {z₀ : X} :
    IsUpperPseudocontinuousAtLimsup f z₀ ↔ IsUpperPseudocontinuousAt f z₀ := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hlt := h z hz; rw [Filter.limsup_eq] at hlt
    have hex : ∃ a : EReal, (∀ᶠ y in 𝓝 z₀, (f y : EReal) ≤ a) ∧ a < (f z : EReal) := by
      by_contra hno; push Not at hno; exact hlt.not_ge (le_sInf fun a ha ↦ hno a ha)
    obtain ⟨a, ha, hab⟩ := hex
    exact ha.mono fun y hy ↦ EReal.coe_lt_coe_iff.mp (hy.trans_lt hab)
  · by_cases hmid : ∃ w : X, f z₀ < f w ∧ f w < f z
    · obtain ⟨w, hzw, hwz⟩ := hmid
      exact (Filter.limsup_le_of_le (by isBoundedDefault) ((h w hzw).mono fun y hy ↦
        EReal.coe_le_coe_iff.mpr hy.le)).trans_lt (EReal.coe_lt_coe_iff.mpr hwz)
    · have hev : ∀ᶠ y in 𝓝 z₀, (f y : EReal) ≤ (f z₀ : EReal) :=
        (h z hz).mono fun y hy ↦ EReal.coe_le_coe_iff.mpr (not_lt.mp fun hy0 ↦ hmid ⟨y, hy0, hy⟩)
      exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt
        (EReal.coe_lt_coe_iff.mpr hz)
/-- Equivalence between the global Morgan–Scalzo `limsup` formulation and `IsUpperPseudocontinuous`.
-/
theorem isUpperPseudocontinuousLimsup_iff_isUpperPseudocontinuous {f : X → ℝ} :
    IsUpperPseudocontinuousLimsup f ↔ IsUpperPseudocontinuous f := by
  rw [isUpperPseudocontinuous_iff_forall]
  exact forall_congr' fun _ ↦ isUpperPseudocontinuousAtLimsup_iff_isUpperPseudocontinuousAt

/-- Real-valued bounded-above `limsup` characterization of `IsUpperPseudocontinuousAtLimsup`. -/
theorem isUpperPseudocontinuousAtLimsup_iff_real_limsup {f : X → ℝ} {z₀ : X} :
    IsUpperPseudocontinuousAtLimsup f z₀ ↔ ∀ z : X, f z₀ < f z →
      (𝓝 z₀).IsBoundedUnder (· ≤ ·) f ∧ Filter.limsup f (𝓝 z₀) < f z := by
  rw [isUpperPseudocontinuousAtLimsup_iff_isUpperPseudocontinuousAt]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hcob : (𝓝 z₀).IsCoboundedUnder (· ≤ ·) f :=
      ⟨f z₀, fun a ha ↦ (eventually_nhds_iff.mp ha).elim fun U ⟨hU, _, hzU⟩ ↦ hU z₀ hzU⟩
    by_cases hmid : ∃ w : X, f z₀ < f w ∧ f w < f z
    · obtain ⟨w, hzw, hwz⟩ := hmid
      have hev : ∀ᶠ y in 𝓝 z₀, f y ≤ f w := (h w hzw).mono fun _ hy ↦ hy.le
      exact ⟨⟨f w, hev⟩, (Filter.limsup_le_of_le hcob hev).trans_lt hwz⟩
    · have hev : ∀ᶠ y in 𝓝 z₀, f y ≤ f z₀ :=
        (h z hz).mono fun y hy ↦ not_lt.mp fun hy0 ↦ hmid ⟨y, hy0, hy⟩
      exact ⟨⟨f z₀, hev⟩, (Filter.limsup_le_of_le hcob hev).trans_lt hz⟩
  · obtain ⟨hbdd, hlim⟩ := h z hz
    have hne : {a : ℝ | ∀ᶠ y in 𝓝 z₀, f y ≤ a}.Nonempty := hbdd
    rw [Filter.limsup_eq] at hlim
    obtain ⟨a, ha, haz⟩ := exists_lt_of_csInf_lt hne hlim
    exact ha.mono fun _ hy ↦ hy.trans_lt haz

/-- Every globally upper pseudocontinuous function is globally transfer upper continuous. -/
theorem remark3_isUpperPseudocontinuous_imp_isTransferUpperContinuous {f : X → ℝ}
    (hf : IsUpperPseudocontinuous f) : IsTransferUpperContinuous f :=
  hf.isTransferUpperContinuous
/-- Existence of a transfer upper continuous map `ℝ → ℝ` that is not upper pseudocontinuous. -/
theorem remark3_exists_isTransferUpperContinuous_not_isUpperPseudocontinuous :
    ∃ f : ℝ → ℝ, IsTransferUpperContinuous f ∧ ¬ IsUpperPseudocontinuous f :=
  exists_isTransferUpperContinuous_not_isUpperPseudocontinuous
/-- Strict inclusion of upper pseudocontinuous functions in transfer upper continuous functions on
`ℝ`. -/
theorem remark3_upperPseudocontinuous_strictly_subset_transferUpperContinuous :
    {f : ℝ → ℝ | IsUpperPseudocontinuous f} ⊂ {f : ℝ → ℝ | IsTransferUpperContinuous f} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ hf ↦ hf.isTransferUpperContinuous, fun hEq ↦ ?_⟩
  obtain ⟨f, hfT, hfU⟩ := exists_isTransferUpperContinuous_not_isUpperPseudocontinuous
  exact hfU (hEq ▸ hfT : f ∈ {g : ℝ → ℝ | IsUpperPseudocontinuous g})
/-- Strict inclusion under the `limsup` formulation of upper pseudocontinuity on `ℝ`. -/
theorem remark3_upperPseudocontinuousLimsup_strictly_subset_transferUpperContinuous :
    {f : ℝ → ℝ | IsUpperPseudocontinuousLimsup f} ⊂ {f : ℝ → ℝ | IsTransferUpperContinuous f} := by
  rw [show {f : ℝ → ℝ | IsUpperPseudocontinuousLimsup f} = {f : ℝ → ℝ | IsUpperPseudocontinuous f}
    by ext f; exact isUpperPseudocontinuousLimsup_iff_isUpperPseudocontinuous]
  exact remark3_upperPseudocontinuous_strictly_subset_transferUpperContinuous

end UpperPseudocontinuityLimsup

/-! ### 4. Concrete non-vacuity benchmarks -/

section ConcreteWitnesses

/-- Prisoner's Dilemma packaged as a `NormalFormGame` and its induced `PreferenceGame`. -/
def prisonersDilemmaGame : NormalFormGame (Fin 2) (fun _ ↦ Fin 2) where
  strategies := fun _ ↦ Set.univ; nonempty := fun _ ↦ ⟨0, trivial⟩
  payoff := GameTheory.prisonersDilemmaPayoff
/-- Mutual defection paring `{1} × {1}` of the Prisoner's Dilemma. -/
def prisonersDilemmaMaxParing : Paring prisonersDilemmaGame where
  strategies := fun _ ↦ {1}; subset := fun _ _ _ ↦ trivial
/-- The Prisoner's Dilemma satisfies preference representation, topological regularity, maximal
reduction to `{1} × {1}`, and Nash equilibrium at `(1, 1)`. -/
theorem prisonersDilemmaGame_properties :
    IsUtilityRepresentation prisonersDilemmaGame.toPreferenceGame
        GameTheory.prisonersDilemmaPayoff ∧
      IsCompactGame prisonersDilemmaGame ∧ IsContinuousGame prisonersDilemmaGame ∧
      IsOwnUpperSemicontinuousGame prisonersDilemmaGame ∧
      IsNonemptyParing prisonersDilemmaMaxParing ∧
      IsMaximalReduction prisonersDilemmaGame prisonersDilemmaMaxParing ∧
      IsNashEquilibrium prisonersDilemmaGame (fun _ ↦ 1) := by
  have hc : IsContinuousGame prisonersDilemmaGame :=
    fun _ ↦ continuous_of_discreteTopology.continuousOn
  exact ⟨prisonersDilemmaGame.isUtilityRepresentation_toPreferenceGame, fun _ ↦ isCompact_univ,
    hc, hc.isOwnUpperSemicontinuousGame, fun _ ↦ ⟨1, rfl⟩,
    isMaximalReduction_iff_isMaximalPureReduction.mpr
      GameTheory.isMaximalPureReduction_prisonersDilemma,
    (isNashEquilibrium_def2 prisonersDilemmaGame (fun _ ↦ 1)).mpr
      (GameTheory.isNashEquilibriumOn_univ_iff.mpr
        GameTheory.isNashEquilibrium_const_one_prisonersDilemma)⟩

/-- Discontinuous two-player compact game on `[0, 1] × [0, 1]` using `morganScalzoDomPayoff`. -/
noncomputable def morganScalzoGame : NormalFormGame (Fin 2) (fun _ ↦ ℝ) where
  strategies := fun _ ↦ Set.Icc 0 1; nonempty := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  payoff := GameTheory.morganScalzoDomPayoff
/-- Unique nonempty maximal paring `{1} × {1}` of the Morgan–Scalzo game. -/
def morganScalzoMaxParing : Paring morganScalzoGame where
  strategies := fun _ ↦ {1}
  subset := fun _ _ hx ↦ by rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨zero_le_one, le_rfl⟩
/-- The Morgan–Scalzo game is compact on Hausdorff spaces, fails own-uppersemicontinuity and joint
continuity, satisfies own-transfer upper continuity, and reduces maximally to `{1} × {1}`. -/
theorem morganScalzoGame_properties :
    IsCompactGame morganScalzoGame ∧ ¬ IsOwnUpperSemicontinuousGame morganScalzoGame ∧
      ¬ IsContinuousGame morganScalzoGame ∧
      (∀ i, ∀ s : Fin 2 → ℝ, (∀ j, j ≠ i → s j ∈ morganScalzoGame.strategies j) →
        IsTransferUpperContinuousOn (fun z ↦ morganScalzoGame.payoff i (Function.update s i z))
          (morganScalzoGame.strategies i)) ∧
      IsNonemptyParing morganScalzoMaxParing ∧
      IsMaximalReduction morganScalzoGame morganScalzoMaxParing ∧
      IsNashEquilibrium morganScalzoGame (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ isCompact_Icc,
    fun h ↦ GameTheory.not_upperSemicontinuousOn_morganScalzoDomPayoff_zero (fun _ ↦ 0)
      (h 0 (fun _ ↦ 0) fun _ _ ↦ ⟨le_rfl, zero_le_one⟩),
    fun h ↦ GameTheory.not_continuousOn_morganScalzoDomPayoff_zero (h 0),
    fun i s _ ↦ (GameTheory.isUpperPseudocontinuousOn_morganScalzoDomPayoff i
      s).isTransferUpperContinuousOn,
    fun _ ↦ ⟨1, rfl⟩, isMaximalReduction_iff_isMaximalPureReduction.mpr
      GameTheory.isMaximalPureReduction_morganScalzoDomPayoff,
    fun i ↦ ⟨zero_le_one, le_rfl⟩, fun i y hy ↦ ?_⟩
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
  · simp only [morganScalzoGame, GameTheory.morganScalzoDomPayoff_zero, Function.update_self,
      morganScalzoStep_of_pos zero_lt_one]
    by_cases hy0 : y ≤ 0
    · rw [morganScalzoStep_of_nonpos hy0]; norm_num
    · rw [morganScalzoStep_of_pos (not_le.mp hy0)]; linarith [hy.2]
  · simp only [morganScalzoGame, GameTheory.morganScalzoDomPayoff_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero]
    exact neg_nonpos.mpr (sq_nonneg _)

/-- Smooth continuous two-player compact game on `[0, 1] × [0, 1]` with equilibrium `(0, 0)`. -/
def quadraticContinuousGame : NormalFormGame (Fin 2) (fun _ ↦ ℝ) where
  strategies := fun _ ↦ Set.Icc 0 1; nonempty := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  payoff := fun i x ↦ -((x i) ^ 2)
/-- `quadraticContinuousGame` is a compact, continuous, own-uppersemicontinuous infinite-strategy
game on `[0, 1] × [0, 1]` with Nash equilibrium `(0, 0)`. -/
theorem quadraticContinuousGame_properties :
    IsCompactGame quadraticContinuousGame ∧ IsContinuousGame quadraticContinuousGame ∧
      IsOwnUpperSemicontinuousGame quadraticContinuousGame ∧
      IsNashEquilibrium quadraticContinuousGame (fun _ ↦ 0) := by
  have hc : IsContinuousGame quadraticContinuousGame :=
    fun i ↦ ((continuous_apply i).pow 2).neg.continuousOn
  refine ⟨fun _ ↦ isCompact_Icc, hc, hc.isOwnUpperSemicontinuousGame,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun i y _ ↦ ?_⟩
  simp only [quadraticContinuousGame, Function.update_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero]
  exact neg_nonpos.mpr (sq_nonneg _)

end ConcreteWitnesses

end Papers.arxiv_1303_6991

end
