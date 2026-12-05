module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "The core of the games
   with fractional linear utility functions", arXiv:1303.7041v1,
   https://arxiv.org/abs/1303.7041. Original paper copyright (c) 2013 Monica Patriche,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Bargaining
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cooperative Games: Balanced Collections, Bondareva–Shapley, and Set-Valued Payoffs

This module provides shared cooperative game infrastructure used across the formalization of
Monica Patriche, *"The core of the games with fractional linear utility functions"*
(`arXiv:1303.7041v1`, CC BY 3.0), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Balanced collections and TU balancedness**: `IsBalancedCollection`, double-counting bounds on
   total weights (`sum_weights_le_card_of_isBalancedCollection`,
   `sum_erase_univ_weights_le_of_isBalancedCollection`), `maxBalancedWeightSum N = Fintype.card N`,
   and `IsBalancedTUGame`.
2. **Bondareva–Shapley theorem**: `nonempty_inCore_iff_isBalancedTUGame`, linking
   `GameTheory.InCore V u` to `IsBalancedTUGame V` via LP strong duality.
3. **Set-valued cooperative games**: nonnegative downward Pareto hull `paretoDownwardNonneg` and
   its frontier characterization `isParetoOptimalOn_paretoDownwardNonneg_iff`, balancedness
   `IsBalancedSetGame`, superadditivity `IsSuperadditiveSetGame`, `imputationSet`, and
   `stableOutcomeSet`.

## Source correspondence (`main.tex`, `arXiv:1303.7041v1`)

- Section 1 (lines 200–201) & Section 2.1 (lines 236–240): `IsBalancedCollection`,
  `IsBalancedTUGame`, `nonempty_inCore_iff_isBalancedTUGame`.
- Section 2.2 (lines 336–390): `sum_weights_le_card_of_isBalancedCollection`,
  `sum_erase_univ_weights_le_of_isBalancedCollection`, `maxBalancedWeightSum_eq_card`.
- Section 3.1–3.2 (lines 574–605): `paretoDownwardNonneg`, `IsBalancedSetGame`,
  `IsSuperadditiveSetGame`, `imputationSet`, `stableOutcomeSet`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1303_7041

/-! ### 1. Balanced collections and balancing weight bounds -/

section BalancedCollections

/-- A finite collection `B` of nonempty coalitions with positive weights `γ` is balanced over `N`
if for every `i : N`, the weights of coalitions containing `i` sum to `1`. -/
def IsBalancedCollection {N : Type*} (B : Finset (Finset N))
    (γ : Finset N → ℝ) : Prop :=
  let _ := Classical.decEq N
  (∀ S ∈ B, S.Nonempty) ∧ (∀ S ∈ B, 0 < γ S) ∧ ∀ i : N, (∑ S ∈ B with i ∈ S, γ S) = 1

/-- Definitional equality for `IsBalancedCollection`. -/
theorem isBalancedCollection_def {N : Type*} (B : Finset (Finset N))
    (γ : Finset N → ℝ) :
    IsBalancedCollection B γ =
      let _ := Classical.decEq N
      ((∀ S ∈ B, S.Nonempty) ∧ (∀ S ∈ B, 0 < γ S) ∧
        ∀ i : N, (∑ S ∈ B with i ∈ S, γ S) = 1) := rfl

/-- Characterization of `IsBalancedCollection` with an explicit `[DecidableEq N]` instance. -/
@[simp, grind =]
theorem isBalancedCollection_iff {N : Type*} [DecidableEq N]
    {B : Finset (Finset N)} {γ : Finset N → ℝ} :
    IsBalancedCollection B γ ↔
      (∀ S ∈ B, S.Nonempty) ∧ (∀ S ∈ B, 0 < γ S) ∧
        ∀ i : N, (∑ S ∈ B with i ∈ S, γ S) = 1 := by
  simp only [IsBalancedCollection, Finset.sum_filter]; convert Iff.rfl

/-- Every coalition in a balanced collection is nonempty. -/
theorem IsBalancedCollection.nonempty {N : Type*} {B : Finset (Finset N)}
    {γ : Finset N → ℝ} (hB : IsBalancedCollection B γ) {S : Finset N} (hS : S ∈ B) :
    S.Nonempty := hB.1 S hS

/-- Every coalition in a balanced collection carries a strictly positive weight. -/
theorem IsBalancedCollection.pos {N : Type*} {B : Finset (Finset N)}
    {γ : Finset N → ℝ} (hB : IsBalancedCollection B γ) {S : Finset N} (hS : S ∈ B) :
    0 < γ S := hB.2.1 S hS

/-- Weights of coalitions in a balanced collection containing player `i` sum to `1`. -/
theorem IsBalancedCollection.sum_eq {N : Type*} [DecidableEq N]
    {B : Finset (Finset N)} {γ : Finset N → ℝ} (hB : IsBalancedCollection B γ) (i : N) :
    (∑ S ∈ B with i ∈ S, γ S) = 1 := (isBalancedCollection_iff.mp hB).2.2 i

/-- The singleton partition `{ {i} | i : N }` with unit weights is balanced. -/
theorem isBalancedCollection_singletons {N : Type*} [Fintype N] [DecidableEq N] :
    IsBalancedCollection (Finset.univ.image (fun i : N ↦ ({i} : Finset N))) (fun _ ↦ 1) := by
  rw [isBalancedCollection_iff]
  refine ⟨?_, fun _ _ ↦ zero_lt_one, fun i ↦ ?_⟩
  · intro S hS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS; exact ⟨j, Finset.mem_singleton_self j⟩
  · have hfilt : (Finset.univ.image (fun j : N ↦ ({j} : Finset N))).filter (fun S ↦ i ∈ S) =
        {{i}} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨j, hj⟩, hij⟩ ↦ by rw [← hj] at hij ⊢; simp [Finset.mem_singleton.mp hij],
        fun h ↦ ⟨⟨i, h.symm⟩, h ▸ Finset.mem_singleton_self i⟩⟩
    rw [hfilt, Finset.sum_singleton]

/-- On `[Nonempty N]`, `{Finset.univ}` with weight `1` is balanced. -/
theorem isBalancedCollection_singleton_univ {N : Type*} [Fintype N] [Nonempty N] :
    IsBalancedCollection ({Finset.univ} : Finset (Finset N)) (fun _ ↦ 1) := by
  classical
  rw [isBalancedCollection_iff]
  refine ⟨fun S hS ↦ (Finset.mem_singleton.mp hS) ▸ Finset.univ_nonempty,
    fun _ _ ↦ zero_lt_one, fun i ↦ ?_⟩
  have hfilt : ({Finset.univ} : Finset (Finset N)).filter (fun S ↦ i ∈ S) = {Finset.univ} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Finset.mem_univ i⟩⟩
  rw [hfilt, Finset.sum_singleton]

private lemma sum_weights_sub_le_of_isBalancedCollection {N : Type*} [Fintype N]
    {B B' : Finset (Finset N)} {γ : Finset N → ℝ} (hSub : B' ⊆ B)
    (hB : IsBalancedCollection B γ) (c : ℝ)
    (hc : ∀ i : N, (let _ := Classical.decEq N; ∑ S ∈ B' with i ∈ S, γ S) = c) :
    ∑ S ∈ B', γ S ≤ (Fintype.card N : ℝ) * c := by
  classical
  calc ∑ S ∈ B', γ S
      ≤ ∑ S ∈ B', (S.card : ℝ) * γ S := Finset.sum_le_sum fun S hS ↦ by
        have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast (hB.nonempty (hSub hS)).card_pos
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard (hB.pos (hSub hS)).le
    _ = ∑ S ∈ B', ∑ i : N, (if i ∈ S then γ S else 0) :=
        Finset.sum_congr rfl fun S _ ↦ by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i : N, ∑ S ∈ B' with i ∈ S, γ S := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    _ = (Fintype.card N : ℝ) * c := by simp [hc]

/-- Total weight of any balanced collection over `N` is at most `Fintype.card N`. -/
theorem sum_weights_le_card_of_isBalancedCollection {N : Type*} [Fintype N]
    {B : Finset (Finset N)} {γ : Finset N → ℝ} (hB : IsBalancedCollection B γ) :
    ∑ S ∈ B, γ S ≤ (Fintype.card N : ℝ) := by
  classical
  simpa only [mul_one] using
    sum_weights_sub_le_of_isBalancedCollection Finset.Subset.rfl hB 1 fun i ↦ hB.sum_eq i

/-- Total weight after removing `Finset.univ` from a balanced collection `B`. -/
theorem sum_erase_univ_weights_le_of_isBalancedCollection {N : Type*} [Fintype N]
    [DecidableEq (Finset N)] {B : Finset (Finset N)} {γ : Finset N → ℝ}
    (hB : IsBalancedCollection B γ) :
    ∑ S ∈ B.erase Finset.univ, γ S ≤
      (Fintype.card N : ℝ) * (1 - if Finset.univ ∈ B then γ Finset.univ else 0) := by
  classical
  by_cases hU : Finset.univ ∈ B
  · simp only [hU, ↓reduceIte]
    refine sum_weights_sub_le_of_isBalancedCollection (Finset.erase_subset _ _) hB
      (1 - γ Finset.univ) fun i ↦ ?_
    have hmem : Finset.univ ∈ B.filter (fun S ↦ i ∈ S) :=
      Finset.mem_filter.mpr ⟨hU, Finset.mem_univ i⟩
    have heq : (B.filter (fun S ↦ i ∈ S)).erase Finset.univ =
        (B.erase Finset.univ).filter (fun S ↦ i ∈ S) := by
      ext S; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    have hsplit := Finset.add_sum_erase (B.filter (fun S ↦ i ∈ S)) γ hmem
    rw [heq] at hsplit; linarith [hB.sum_eq i]
  · simp only [hU, ↓reduceIte, sub_zero, mul_one, Finset.erase_eq_of_notMem hU]
    exact sum_weights_le_card_of_isBalancedCollection hB

/-- Supremum `γ*` of total balancing weights over balanced collections on `N`. -/
noncomputable def maxBalancedWeightSum (N : Type*) : ℝ :=
  sSup {w : ℝ | ∃ B γ, IsBalancedCollection (N := N) B γ ∧ w = ∑ S ∈ B, γ S}

/-- Definitional equality for `maxBalancedWeightSum`. -/
theorem maxBalancedWeightSum_def (N : Type*) :
    maxBalancedWeightSum N =
      sSup {w : ℝ | ∃ B γ, IsBalancedCollection (N := N) B γ ∧ w = ∑ S ∈ B, γ S} := rfl

/-- Total balancing weights over a finite player type `N` are bounded above. -/
theorem bddAbove_balancedWeightSums (N : Type*) [Finite N] :
    BddAbove {w : ℝ | ∃ B γ, IsBalancedCollection (N := N) B γ ∧ w = ∑ S ∈ B, γ S} := by
  have := Fintype.ofFinite N
  exact ⟨Fintype.card N,
    fun _ ⟨_, _, hB, hw⟩ ↦ hw ▸ sum_weights_le_card_of_isBalancedCollection hB⟩

/-- For any finite player type `N`, `maxBalancedWeightSum N = Fintype.card N`. -/
theorem maxBalancedWeightSum_eq_card (N : Type*) [Fintype N] :
    maxBalancedWeightSum N = (Fintype.card N : ℝ) := by
  classical
  let B : Finset (Finset N) := Finset.univ.image (fun i : N ↦ ({i} : Finset N))
  have hmem : (Fintype.card N : ℝ) ∈
      {w : ℝ | ∃ B γ, IsBalancedCollection (N := N) B γ ∧ w = ∑ S ∈ B, γ S} :=
    ⟨B, fun _ ↦ 1, isBalancedCollection_singletons, by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ fun w ⟨B', γ', hB', hw⟩ ↦
      hw ▸ sum_weights_le_card_of_isBalancedCollection hB')
    (le_csSup (bddAbove_balancedWeightSums N) hmem)

/-- For any finite player type `N`,
`max (maxBalancedWeightSum N) (Fintype.card N) = Fintype.card N`. -/
theorem max_maxBalancedWeightSum_card_eq (N : Type*) [Fintype N] :
    max (maxBalancedWeightSum N) (Fintype.card N) = (Fintype.card N : ℝ) := by
  rw [maxBalancedWeightSum_eq_card, max_self]

end BalancedCollections

/-! ### 2. Balanced TU games and Bondareva–Shapley theorem -/

section BalancedTUGameAndBondarevaShapley

/-- Balancedness for a transferable-utility cooperative game `V : Finset N → ℝ`. -/
def IsBalancedTUGame {N : Type*} [Fintype N] (V : Finset N → ℝ) : Prop :=
  ∀ B γ, IsBalancedCollection B γ → ∑ S ∈ B, γ S * V S ≤ V Finset.univ

/-- Definitional equality for `IsBalancedTUGame`. -/
theorem isBalancedTUGame_def {N : Type*} [Fintype N] (V : Finset N → ℝ) :
    IsBalancedTUGame V =
      (∀ B γ, IsBalancedCollection B γ → ∑ S ∈ B, γ S * V S ≤ V Finset.univ) := rfl

/-- Characterization of `IsBalancedTUGame`. -/
@[simp, grind =]
theorem isBalancedTUGame_iff {N : Type*} [Fintype N] {V : Finset N → ℝ} :
    IsBalancedTUGame V ↔
      ∀ B γ, IsBalancedCollection B γ → ∑ S ∈ B, γ S * V S ≤ V Finset.univ := .rfl

/-- **Bondareva–Shapley theorem**: for any TU game `V` on `[Nonempty N]` with `V ∅ = 0`, the core
of `V` is nonempty if and only if `V` is balanced. -/
theorem nonempty_inCore_iff_isBalancedTUGame {N : Type*} [Fintype N] [Nonempty N]
    {V : Finset N → ℝ} (hV₀ : V ∅ = 0) :
    (∃ u : N → ℝ, GameTheory.InCore V u) ↔ IsBalancedTUGame V := by
  classical
  constructor
  · rintro ⟨u, hu⟩ B γ hB
    calc ∑ S ∈ B, γ S * V S
        ≤ ∑ S ∈ B, γ S * ∑ i ∈ S, u i :=
          Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hu.coalition_le S) (hB.pos hS).le
      _ = ∑ S ∈ B, ∑ i : N, (if i ∈ S then γ S * u i else 0) :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : N, (∑ S ∈ B with i ∈ S, γ S) * u i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
      _ = V Finset.univ := by simp only [hB.sum_eq, one_mul, hu.sum_univ]
  · intro hBal
    let Col := {S : Finset N // S.Nonempty}
    let M : Matrix N Col ℝ := Matrix.of fun i S ↦ if i ∈ S.1 then 1 else 0
    let b : N → ℝ := fun _ ↦ 1
    let c : Col → ℝ := fun S ↦ -V S.1
    let x₀ : Col → ℝ := fun S ↦ if S.1.card = 1 then 1 else 0
    have hfeas : ∃ x, LinearProgramming.IsPrimalFeasible M b x := by
      refine ⟨x₀, funext fun i ↦ ?_, fun S ↦ by dsimp [x₀]; split_ifs <;> norm_num⟩
      let si : Col := ⟨{i}, ⟨i, Finset.mem_singleton_self i⟩⟩
      have hsingle : (M *ᵥ x₀) i = M i si * x₀ si := by
        change (∑ S : Col, M i S * x₀ S) = M i si * x₀ si
        refine Finset.sum_eq_single si (fun S _ hSne ↦ ?_) (by simp)
        by_cases hcard : S.1.card = 1
        · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
          by_cases hij : i = j
          · exact False.elim (hSne (Subtype.ext (by simp [si, hj, hij])))
          · have hiS : i ∉ S.1 := by rw [hj, Finset.mem_singleton]; exact hij
            simp [M, hiS]
        · simp [x₀, hcard]
      rw [hsingle]; simp [M, x₀, si, b]
    have hbound : ∀ x, LinearProgramming.IsPrimalFeasible M b x → -V Finset.univ ≤ c ⬝ᵥ x := by
      intro x hx
      let P : Finset Col := Finset.univ.filter fun S ↦ 0 < x S
      let B : Finset (Finset N) := P.image Subtype.val
      let γ : Finset N → ℝ := fun S ↦ if hS : S.Nonempty then x ⟨S, hS⟩ else 0
      have hB : IsBalancedCollection B γ := by
        rw [isBalancedCollection_iff]
        refine ⟨?_, ?_, fun i ↦ ?_⟩
        · intro S hS; obtain ⟨S', _, rfl⟩ := Finset.mem_image.mp hS; exact S'.2
        · intro S hS; obtain ⟨S', hSP, rfl⟩ := Finset.mem_image.mp hS
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hSP
          simpa only [γ, S'.2, ↓reduceDIte] using hSP
        · have hfilt : B.filter (fun S ↦ i ∈ S) =
              (P.filter fun S : Col ↦ i ∈ S.1).image Subtype.val := by
            ext S; simp only [B, Finset.mem_filter, Finset.mem_image]
            exact ⟨fun ⟨⟨S', hS', hEq⟩, hi⟩ ↦ ⟨S', ⟨hS', hEq ▸ hi⟩, hEq⟩,
              fun ⟨S', ⟨hS', hi⟩, hEq⟩ ↦ ⟨⟨S', hS', hEq⟩, hEq ▸ hi⟩⟩
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
          calc ∑ S ∈ P.filter (fun S : Col ↦ i ∈ S.1), γ S.1
              = ∑ S ∈ P.filter (fun S : Col ↦ i ∈ S.1),
                  (if i ∈ S.1 then 1 else 0) * x S :=
                Finset.sum_congr rfl fun S hS ↦ by simp [γ, S.2, (Finset.mem_filter.mp hS).2]
            _ = ∑ S : Col, (if i ∈ S.1 then 1 else 0) * x S := by
                refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot ↦ ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hSnot
                by_cases hi : i ∈ S.1
                · have hx0 : x S = 0 :=
                    le_antisymm (not_lt.mp fun h ↦ hSnot ⟨h, hi⟩) (hx.nonneg S)
                  simp [hi, hx0]
                · simp [hi]
            _ = (M *ᵥ x) i := rfl
            _ = 1 := congrFun hx.mulVec_eq i
      have hBalB := hBal B γ hB
      have hsum_eq : ∑ S ∈ B, γ S * V S = -(c ⬝ᵥ x) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        calc ∑ S ∈ P, γ S.1 * V S.1
            = ∑ S ∈ P, x S * V S.1 := Finset.sum_congr rfl fun S _ ↦ by simp [γ, S.2]
          _ = ∑ S : Col, x S * V S.1 := by
              refine Finset.sum_subset (Finset.subset_univ P) fun S _ hSP ↦ ?_
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hSP
              rw [le_antisymm hSP (hx.nonneg S), zero_mul]
          _ = -(c ⬝ᵥ x) := by simp [c, dotProduct, mul_comm, Finset.sum_neg_distrib]
      linarith
    obtain ⟨y, hy, hδy⟩ :=
      LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hfeas hbound
    refine ⟨-y, le_antisymm ?_ ?_, fun S ↦ ?_⟩
    · have hby : b ⬝ᵥ y = ∑ i : N, y i := by simp [b, dotProduct]
      have hsum : ∑ i : N, (-y) i = -(∑ i : N, y i) := by simp [Finset.sum_neg_distrib]
      linarith
    · have hyU := hy.le ⟨Finset.univ, Finset.univ_nonempty⟩
      have hMy : (Mᵀ *ᵥ y) ⟨Finset.univ, Finset.univ_nonempty⟩ = ∑ i : N, y i := by
        simp [M, Matrix.mulVec, dotProduct]
      have hsum : ∑ i : N, (-y) i = -(∑ i : N, y i) := by simp [Finset.sum_neg_distrib]
      linarith [show -V Finset.univ = c ⟨Finset.univ, Finset.univ_nonempty⟩ from rfl]
    · by_cases hS : S.Nonempty
      · have hyS := hy.le ⟨S, hS⟩
        have hMy : (Mᵀ *ᵥ y) ⟨S, hS⟩ = ∑ i ∈ S, y i := by
          simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
            ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
        have hsum : ∑ i ∈ S, (-y) i = -(∑ i ∈ S, y i) := by simp [Finset.sum_neg_distrib]
        linarith [show -V S = c ⟨S, hS⟩ from rfl]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, hV₀, Finset.sum_empty]

end BalancedTUGameAndBondarevaShapley

/-! ### 3. Set-valued multiobjective cooperative game API -/

section SharedSetGameAPI

/-- Nonnegative downward hull `(Max X - ℝ₊^r) ∩ ℝ₊^r` of strong Pareto optima of `X`. -/
def paretoDownwardNonneg {r : Type*} (X : Set (r → ℝ)) : Set (r → ℝ) :=
  {v | 0 ≤ v ∧ ∃ z, GameTheory.IsParetoOptimalOn X z ∧ v ≤ z}

/-- Definitional equality for `paretoDownwardNonneg`. -/
theorem paretoDownwardNonneg_def {r : Type*} (X : Set (r → ℝ)) :
    paretoDownwardNonneg X = {v | 0 ≤ v ∧ ∃ z, GameTheory.IsParetoOptimalOn X z ∧ v ≤ z} :=
  rfl

/-- Membership characterization for `paretoDownwardNonneg`. -/
@[simp, grind =]
theorem mem_paretoDownwardNonneg_iff {r : Type*} {X : Set (r → ℝ)} {v : r → ℝ} :
    v ∈ paretoDownwardNonneg X ↔
      0 ≤ v ∧ ∃ z, GameTheory.IsParetoOptimalOn X z ∧ v ≤ z := .rfl

/-- Exact Pareto frontier of `paretoDownwardNonneg X`. -/
theorem isParetoOptimalOn_paretoDownwardNonneg_iff {r : Type*} {X : Set (r → ℝ)} {v : r → ℝ} :
    GameTheory.IsParetoOptimalOn (paretoDownwardNonneg X) v ↔
      0 ≤ v ∧ GameTheory.IsParetoOptimalOn X v := by
  refine ⟨fun hv ↦ ?_, fun ⟨hv0, hvX⟩ ↦ ⟨⟨hv0, v, hvX, le_rfl⟩, fun y hy hvy ↦ ?_⟩⟩
  · obtain ⟨hv0, z, hzPO, hvz⟩ := hv.mem
    exact ⟨hv0, (hv.eq_of_le ⟨hv0.trans hvz, z, hzPO, le_rfl⟩ fun i ↦ hvz i) ▸ hzPO⟩
  · obtain ⟨_, z, hzPO, hyz⟩ := hy
    have hzv : z = v := hvX.eq_of_le hzPO.mem fun i ↦ (hvy i).trans (hyz i)
    exact le_antisymm (hzv ▸ hyz) hvy

/-- Characterization of strictly dominated elements `V(S) \ Max V(S)` for
`paretoDownwardNonneg X`. -/
theorem mem_paretoDownwardNonneg_and_not_isParetoOptimalOn_iff {r : Type*} {X : Set (r → ℝ)}
    {v : r → ℝ} :
    (v ∈ paretoDownwardNonneg X ∧ ¬ GameTheory.IsParetoOptimalOn (paretoDownwardNonneg X) v) ↔
      0 ≤ v ∧ ∃ z, GameTheory.IsParetoOptimalOn X z ∧ v < z := by
  refine ⟨?_, fun ⟨hv0, z, hzPO, hvz⟩ ↦ ⟨⟨hv0, z, hzPO, hvz.le⟩, fun hPO ↦ ?_⟩⟩
  · rintro ⟨⟨hv0, z, hzPO, hvz⟩, hnotPO⟩
    exact ⟨hv0, z, hzPO, lt_of_le_of_ne hvz fun heq ↦
      hnotPO (isParetoOptimalOn_paretoDownwardNonneg_iff.mpr ⟨hv0, heq ▸ hzPO⟩)⟩
  · exact hvz.ne ((isParetoOptimalOn_paretoDownwardNonneg_iff.mp hPO).2.eq_of_le hzPO.mem
      fun i ↦ hvz.le i).symm

/-- Balancedness for a set-valued multiobjective cooperative game `V : Finset N → Set (r → ℝ)`. -/
def IsBalancedSetGame {N r : Type*} [Fintype N] (V : Finset N → Set (r → ℝ)) : Prop :=
  ∀ B γ, IsBalancedCollection B γ → ∀ v : Finset N → r → ℝ,
    (∀ S ∈ B, v S ∈ V S) → (∑ S ∈ B, γ S • v S) ∈ V Finset.univ

/-- Definitional equality for `IsBalancedSetGame`. -/
theorem isBalancedSetGame_def {N r : Type*} [Fintype N] (V : Finset N → Set (r → ℝ)) :
    IsBalancedSetGame V =
      (∀ B γ, IsBalancedCollection B γ → ∀ v : Finset N → r → ℝ,
        (∀ S ∈ B, v S ∈ V S) → (∑ S ∈ B, γ S • v S) ∈ V Finset.univ) := rfl

/-- Characterization of `IsBalancedSetGame`. -/
@[simp, grind =]
theorem isBalancedSetGame_iff {N r : Type*} [Fintype N] {V : Finset N → Set (r → ℝ)} :
    IsBalancedSetGame V ↔
      ∀ B γ, IsBalancedCollection B γ → ∀ v : Finset N → r → ℝ,
        (∀ S ∈ B, v S ∈ V S) → (∑ S ∈ B, γ S • v S) ∈ V Finset.univ := .rfl

/-- Superadditivity for a set-valued multiobjective cooperative game `V`. -/
def IsSuperadditiveSetGame {N r : Type*} [DecidableEq N]
    (V : Finset N → Set (r → ℝ)) : Prop :=
  ∀ S T : Finset N, S.Nonempty → T.Nonempty → Disjoint S T →
    ∀ x ∈ V S, ∀ y ∈ V T, x + y ∈ V (S ∪ T)

/-- Definitional equality for `IsSuperadditiveSetGame`. -/
theorem isSuperadditiveSetGame_def {N r : Type*} [DecidableEq N]
    (V : Finset N → Set (r → ℝ)) :
    IsSuperadditiveSetGame V =
      (∀ S T : Finset N, S.Nonempty → T.Nonempty → Disjoint S T →
        ∀ x ∈ V S, ∀ y ∈ V T, x + y ∈ V (S ∪ T)) := rfl

/-- Characterization of `IsSuperadditiveSetGame`. -/
@[simp, grind =]
theorem isSuperadditiveSetGame_iff {N r : Type*} [DecidableEq N]
    {V : Finset N → Set (r → ℝ)} :
    IsSuperadditiveSetGame V ↔
      ∀ S T : Finset N, S.Nonempty → T.Nonempty → Disjoint S T →
        ∀ x ∈ V S, ∀ y ∈ V T, x + y ∈ V (S ∪ T) := .rfl

/-- The imputation set `I(N, V)` of a set-valued multiobjective cooperative game. -/
def imputationSet {N r : Type*} [Fintype N] (V : Finset N → Set (r → ℝ)) :
    Set (N → r → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ GameTheory.IsParetoOptimalOn (V Finset.univ) (∑ i : N, x i) ∧
    ∀ i : N, ¬ (x i ∈ V {i} ∧ ¬ GameTheory.IsParetoOptimalOn (V {i}) (x i))}

/-- Definitional equality for `imputationSet`. -/
theorem imputationSet_def {N r : Type*} [Fintype N] (V : Finset N → Set (r → ℝ)) :
    imputationSet V =
      {x | (∀ i, 0 ≤ x i) ∧ GameTheory.IsParetoOptimalOn (V Finset.univ) (∑ i : N, x i) ∧
        ∀ i : N, ¬ (x i ∈ V {i} ∧ ¬ GameTheory.IsParetoOptimalOn (V {i}) (x i))} := rfl

/-- Membership characterization for `imputationSet`. -/
@[simp, grind =]
theorem mem_imputationSet_iff {N r : Type*} [Fintype N] {V : Finset N → Set (r → ℝ)}
    {x : N → r → ℝ} :
    x ∈ imputationSet V ↔
      (∀ i, 0 ≤ x i) ∧ GameTheory.IsParetoOptimalOn (V Finset.univ) (∑ i : N, x i) ∧
        ∀ i : N, ¬ (x i ∈ V {i} ∧ ¬ GameTheory.IsParetoOptimalOn (V {i}) (x i)) := .rfl

/-- The stable outcome set `SO(N, V)` of a set-valued multiobjective cooperative game. -/
def stableOutcomeSet {N r : Type*} (V : Finset N → Set (r → ℝ)) :
    Set (N → r → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ S : Finset N, S.Nonempty →
    ¬ ((∑ i ∈ S, x i) ∈ V S ∧ ¬ GameTheory.IsParetoOptimalOn (V S) (∑ i ∈ S, x i))}

/-- Definitional equality for `stableOutcomeSet`. -/
theorem stableOutcomeSet_def {N r : Type*} (V : Finset N → Set (r → ℝ)) :
    stableOutcomeSet V =
      {x | (∀ i, 0 ≤ x i) ∧ ∀ S : Finset N, S.Nonempty →
        ¬ ((∑ i ∈ S, x i) ∈ V S ∧ ¬ GameTheory.IsParetoOptimalOn (V S) (∑ i ∈ S, x i))} := rfl

/-- Membership characterization for `stableOutcomeSet`. -/
@[simp, grind =]
theorem mem_stableOutcomeSet_iff {N r : Type*} {V : Finset N → Set (r → ℝ)}
    {x : N → r → ℝ} :
    x ∈ stableOutcomeSet V ↔
      (∀ i, 0 ≤ x i) ∧ ∀ S : Finset N, S.Nonempty →
        ¬ ((∑ i ∈ S, x i) ∈ V S ∧ ¬ GameTheory.IsParetoOptimalOn (V S) (∑ i ∈ S, x i)) := .rfl

/-- A stable outcome whose grand-coalition sum is Pareto optimal on `V Finset.univ` is an
imputation. -/
theorem mem_imputationSet_of_mem_stableOutcomeSet_of_isParetoOptimalOn {N r : Type*} [Fintype N]
    {V : Finset N → Set (r → ℝ)} {x : N → r → ℝ} (hx : x ∈ stableOutcomeSet V)
    (hPO : GameTheory.IsParetoOptimalOn (V Finset.univ) (∑ i : N, x i)) :
    x ∈ imputationSet V :=
  ⟨hx.1, hPO, fun i ↦ by simpa only [Finset.sum_singleton] using hx.2 {i} ⟨i, by simp⟩⟩

end SharedSetGameAPI

end Papers.arxiv_1303_7041
