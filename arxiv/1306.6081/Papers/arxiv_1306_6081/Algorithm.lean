module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh,
   "An improvement of the Beck-Fiala theorem", arXiv:1306.6081v3 (2013-06-25),
   https://arxiv.org/abs/1306.6081. Original paper copyright (c) 2013 Boris Bukh,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   legalcode: https://creativecommons.org/licenses/by/3.0/legalcode), provided without
   warranties (Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_1306_6081.Constants
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bukh's Two-Coloring Algorithm: State, Invariants, and Nine Steps (`arXiv:1306.6081v3`)

This module formalizes Section 3 of Boris Bukh's paper *An improvement of the Beck-Fiala theorem*
(`arXiv:1306.6081v3`, 2013-06-25): the floating-coloring algorithm state, the notation `floatSize`,
`frozenSum`, `floatSum`, `thNeg`, `thPos`, `thMax` and identities `(1−)` / `(1+)`, the fourteen
invariants `1`–`14` (with signed branches `8+`/`8-`, `11+`/`11-`, `12-`/`12+`, `13-`/`13+`),
initialization, the nine ordered progress steps, and the kernel-direction existence lemma for
Step 8.

## Main declarations

- `Papers.«arxiv-1306.6081».Cohort`, `Papers.«arxiv-1306.6081».AlgoState`: cohort record and
  algorithm state for a finite set family `F : Finset (Finset X)`.
- `Papers.«arxiv-1306.6081».floatSize`, `Papers.«arxiv-1306.6081».frozenSum`,
  `Papers.«arxiv-1306.6081».floatSum`, `Papers.«arxiv-1306.6081».thNeg`,
  `Papers.«arxiv-1306.6081».thPos`, `Papers.«arxiv-1306.6081».thMax`: floating size, frozen sum,
  floating sum, negative/positive/total threat, with `(1−)` and `(1+)` identities.
- `Papers.«arxiv-1306.6081».AlgoState.Invariants`: full bundle of invariants `1`–`14`.
- `Papers.«arxiv-1306.6081».initAlgoState`: initial state (`χ = 0`, `B = ∅`, `G = F`,
  `cohorts = []`).
- `Papers.«arxiv-1306.6081».AlgoStep`: greedy step transition relation implementing Steps 1–9
  strictly in priority order.
- `Papers.«arxiv-1306.6081».exists_linearPerturb_step`: Step 8 existence proof via `LinearMap.ker`
  dimension counting.

## Source correspondence

From `bf2.tex`:
- Section 3, Data & Notation (lines 300–346, `\label{eq:Thn}`, `\label{eq:Thp}`).
- Section 3, Invariants (`1`–`14`, lines 397–474, `\label{i:frozen}` .. `\label{i:Dbound}`).
- Section 3, Initialization & Steps 1–9 (lines 476–559, `\label{s:genbenign}` ..
  `\label{s:newcohort}`).

## Formalization notes

See `README.md#formalization-notes` for inequality `(4e)` at $\Delta = 11$ and Lemma
`lem:other_chi_bound` (which omits the factor $(1 - \gamma)$ when $\Delta + 2 - 2^{D+1} < 0$),
motivating the `(1 - alphaConst / 2)` scaling on `rConst` in Invariants `12`–`13`.
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

section StateAndNotation

variable {X : Type*}

/-- Predicate asserting that `x` is frozen in `χ`, i.e. `χ x = 1 ∨ χ x = -1`. -/
def isFrozenAt (χ : X → ℝ) (x : X) : Prop := χ x = 1 ∨ χ x = -1

@[simp, grind =] lemma isFrozenAt_iff {χ : X → ℝ} {x : X} :
    isFrozenAt χ x ↔ χ x = 1 ∨ χ x = -1 := Iff.rfl

/-- Number of floating elements in $S$ under coloring $\chi$:
$\mathrm{Sz}(S) = |\{x \in S \mid \neg (\chi(x) = 1 \vee \chi(x) = -1)\}|$. -/
noncomputable def floatSize (χ : X → ℝ) (S : Finset X) : ℕ :=
  have := Classical.decPred fun x : X ↦ ¬ isFrozenAt χ x
  (S.filter fun x ↦ ¬ isFrozenAt χ x).card

lemma floatSize_def (χ : X → ℝ) (S : Finset X) [DecidablePred fun x ↦ ¬ isFrozenAt χ x] :
    floatSize χ S = (S.filter fun x ↦ ¬ isFrozenAt χ x).card := by
  dsimp [floatSize]; congr!

/-- Sum of frozen coordinates in $S$: $\mathrm{Fr}(S) = \sum_{x \in S \text{ frozen}} \chi(x)$. -/
noncomputable def frozenSum (χ : X → ℝ) (S : Finset X) : ℝ :=
  have := Classical.decPred fun x : X ↦ isFrozenAt χ x
  ∑ x ∈ S.filter fun x ↦ isFrozenAt χ x, χ x

lemma frozenSum_def (χ : X → ℝ) (S : Finset X) [DecidablePred fun x ↦ isFrozenAt χ x] :
    frozenSum χ S = ∑ x ∈ S.filter fun x ↦ isFrozenAt χ x, χ x := by
  dsimp [frozenSum]; congr!

/-- Sum of floating coordinates in $S$:
$\mathrm{Fl}(S) = \sum_{x \in S \text{ floating}} \chi(x)$. -/
noncomputable def floatSum (χ : X → ℝ) (S : Finset X) : ℝ :=
  have := Classical.decPred fun x ↦ ¬ isFrozenAt χ x
  ∑ x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, χ x

lemma floatSum_def (χ : X → ℝ) (S : Finset X) [DecidablePred fun x ↦ ¬ isFrozenAt χ x] :
    floatSum χ S = ∑ x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, χ x := by
  dsimp [floatSum]; congr!

/-- Threat of negative discrepancy $\mathrm{Th}_-(S) = \mathrm{Sz}(S) - \mathrm{Fr}(S)$. -/
noncomputable def thNeg (χ : X → ℝ) (S : Finset X) : ℝ :=
  (floatSize χ S : ℝ) - frozenSum χ S

/-- Threat of positive discrepancy $\mathrm{Th}_+(S) = \mathrm{Sz}(S) + \mathrm{Fr}(S)$. -/
noncomputable def thPos (χ : X → ℝ) (S : Finset X) : ℝ :=
  (floatSize χ S : ℝ) + frozenSum χ S

/-- Total threat of discrepancy $\mathrm{Th}(S) = \max(\mathrm{Th}_-(S), \mathrm{Th}_+(S))$. -/
noncomputable def thMax (χ : X → ℝ) (S : Finset X) : ℝ :=
  max (thNeg χ S) (thPos χ S)

lemma thNeg_def (χ : X → ℝ) (S : Finset X) :
    thNeg χ S = (floatSize χ S : ℝ) - frozenSum χ S := rfl

lemma thPos_def (χ : X → ℝ) (S : Finset X) :
    thPos χ S = (floatSize χ S : ℝ) + frozenSum χ S := rfl

lemma thMax_def (χ : X → ℝ) (S : Finset X) :
    thMax χ S = max (thNeg χ S) (thPos χ S) := rfl

lemma frozenSum_add_floatSum (χ : X → ℝ) (S : Finset X) :
    frozenSum χ S + floatSum χ S = colorSum χ S := by
  classical
  rw [frozenSum_def, floatSum_def, colorSum_def, Finset.sum_filter_add_sum_filter_not]

/-- Identity `(1−)`: $\mathrm{Th}_-(S) = \mathrm{Sz}(S) + \mathrm{Fl}(S) - \chi(S)$
(`\eqref{eq:Thn}`). -/
lemma thNeg_eq_floatSize_add_floatSum_sub (χ : X → ℝ) (S : Finset X) :
    thNeg χ S = (floatSize χ S : ℝ) + floatSum χ S - colorSum χ S := by
  have h := frozenSum_add_floatSum χ S
  rw [thNeg_def]
  linarith

/-- Identity `(1+)`: $\mathrm{Th}_+(S) = \mathrm{Sz}(S) - \mathrm{Fl}(S) + \chi(S)$
(`\eqref{eq:Thp}`). -/
lemma thPos_eq_floatSize_sub_floatSum_add (χ : X → ℝ) (S : Finset X) :
    thPos χ S = (floatSize χ S : ℝ) - floatSum χ S + colorSum χ S := by
  have h := frozenSum_add_floatSum χ S
  rw [thPos_def]
  linarith

/-- Sum of threats $\mathrm{Th}_+(S) + \mathrm{Th}_-(S) = 2 \mathrm{Sz}(S)$. -/
lemma thPos_add_thNeg (χ : X → ℝ) (S : Finset X) :
    thPos χ S + thNeg χ S = 2 * (floatSize χ S : ℝ) := by
  rw [thPos_def, thNeg_def]
  ring

/-- When $\chi(x) \in [-1, 1]$ for all $x \in S$, $|\mathrm{Fl}(S)| \le \mathrm{Sz}(S)$. -/
lemma abs_floatSum_le_floatSize {χ : X → ℝ} {S : Finset X} (hχ : ∀ x ∈ S, |χ x| ≤ 1) :
    |floatSum χ S| ≤ floatSize χ S := by
  classical
  rw [floatSum_def, floatSize_def]
  calc
    |∑ x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, χ x|
      ≤ ∑ x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, |χ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, (1 : ℝ) :=
      Finset.sum_le_sum fun x hx ↦ hχ x (Finset.mem_filter.mp hx).1
    _ = ((S.filter fun x ↦ ¬ isFrozenAt χ x).card : ℝ) := by simp

lemma floatSum_le_floatSize {χ : X → ℝ} {S : Finset X} (hχ : ∀ x ∈ S, |χ x| ≤ 1) :
    floatSum χ S ≤ floatSize χ S :=
  (le_abs_self _).trans (abs_floatSum_le_floatSize hχ)

lemma neg_floatSize_le_floatSum {χ : X → ℝ} {S : Finset X} (hχ : ∀ x ∈ S, |χ x| ≤ 1) :
    -(floatSize χ S : ℝ) ≤ floatSum χ S :=
  neg_le_of_abs_le (abs_floatSum_le_floatSize hχ)

lemma colorSum_le_thPos {χ : X → ℝ} {S : Finset X} (hχ : ∀ x ∈ S, |χ x| ≤ 1) :
    colorSum χ S ≤ thPos χ S := by
  rw [thPos_eq_floatSize_sub_floatSum_add]
  linarith [floatSum_le_floatSize hχ]

lemma neg_colorSum_le_thNeg {χ : X → ℝ} {S : Finset X} (hχ : ∀ x ∈ S, |χ x| ≤ 1) :
    -colorSum χ S ≤ thNeg χ S := by
  rw [thNeg_eq_floatSize_add_floatSum_sub]
  linarith [neg_floatSize_le_floatSum hχ]

lemma exists_int_eq_frozenSum (χ : X → ℝ) (S : Finset X) :
    ∃ z : ℤ, frozenSum χ S = (z : ℝ) := by
  classical
  rw [frozenSum_def]
  let f : X → ℤ := fun x ↦ if χ x = 1 then 1 else -1
  refine ⟨∑ x ∈ S.filter fun x ↦ isFrozenAt χ x, f x, ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases (Finset.mem_filter.mp hx).2 with h1 | hm1
  · simp [f, h1]
  · simp [f, hm1, (by norm_num : (-1 : ℝ) ≠ 1)]

lemma exists_int_eq_thPos (χ : X → ℝ) (S : Finset X) : ∃ z : ℤ, thPos χ S = (z : ℝ) := by
  obtain ⟨z, hz⟩ := exists_int_eq_frozenSum χ S
  exact ⟨(floatSize χ S : ℤ) + z, by rw [thPos_def, hz]; push_cast; rfl⟩

lemma exists_int_eq_thNeg (χ : X → ℝ) (S : Finset X) : ∃ z : ℤ, thNeg χ S = (z : ℝ) := by
  obtain ⟨z, hz⟩ := exists_int_eq_frozenSum χ S
  exact ⟨(floatSize χ S : ℤ) - z, by rw [thNeg_def, hz]; push_cast; rfl⟩

lemma int_le_of_le_add_alphaConst {x : ℝ} {B : ℤ} (hx : ∃ z : ℤ, x = (z : ℝ))
    (hle : x ≤ (B : ℝ) + alphaConst) : x ≤ (B : ℝ) := by
  obtain ⟨z, rfl⟩ := hx
  rw [alphaConst_def] at hle
  have hz : z ≤ B := by
    by_contra hgt
    have h1 : ((B + 1 : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : B + 1 ≤ z)
    push_cast at h1
    linarith
  exact_mod_cast hz

lemma abs_colorSum_le_thMax_of_frozen_agree {χ χ' : X → ℝ} {S : Finset X}
    (hfr : ∀ x ∈ S, isFrozenAt χ x → χ' x = χ x) (hχ' : ∀ x ∈ S, |χ' x| ≤ 1) :
    |colorSum χ' S| ≤ thMax χ S := by
  classical
  have hsplit : colorSum χ' S =
      (∑ x ∈ S.filter fun x ↦ isFrozenAt χ x, χ' x) +
        (∑ x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, χ' x) := by
    rw [colorSum_def, Finset.sum_filter_add_sum_filter_not]
  have hfr_eq : ∑ x ∈ S.filter fun x ↦ isFrozenAt χ x, χ' x = frozenSum χ S := by
    rw [frozenSum_def]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact hfr x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hfl_abs : |∑ x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, χ' x| ≤ floatSize χ S := by
    rw [floatSize_def]
    calc
      |∑ x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, χ' x|
        ≤ ∑ x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, |χ' x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ S.filter fun x ↦ ¬ isFrozenAt χ x, (1 : ℝ) :=
        Finset.sum_le_sum fun x hx ↦ hχ' x (Finset.mem_filter.mp hx).1
      _ = ((S.filter fun x ↦ ¬ isFrozenAt χ x).card : ℝ) := by simp
  rw [hsplit, hfr_eq, abs_le]
  obtain ⟨hl, hr⟩ := abs_le.mp hfl_abs
  rw [thMax_def, thNeg_def, thPos_def]
  constructor
  · exact neg_le.mp (le_trans (by linarith) (le_max_left _ _))
  · exact le_trans (by linarith) (le_max_right _ _)

/-- A cohort $\mathcal{C}_i$ in Bukh's algorithm (`Section 3`), with `matching` represented as a
`Finset (Sym2 (Finset X))` of unordered distinct pairs `{S, S'}` (`¬ e.IsDiag`). -/
@[ext] structure Cohort (X : Type*) where
  /-- Sets currently belonging to the cohort $\mathcal{C}_i$. -/
  sets : Finset (Finset X)
  /-- Common banner element $b_i \in X$. -/
  banner : X
  /-- Sign $\varepsilon_i \in \{+1, -1\}$ (`true` for `+1`, `false` for `-1`). -/
  sign : Bool
  /-- Level parameter $r_i \in \{0, \dots, \Delta - 1\}$. -/
  r : ℕ
  /-- Current matching $M_i$ of unordered pairs `{S, S'}` on `sets`. -/
  matching : Finset (Sym2 (Finset X))
  /-- Number of defeated opponents $D[S]$ for each $S$. -/
  defeats : Finset X → ℕ

/-- Signed value $\varepsilon_i \in \{+1, -1\}$ of a cohort sign bit. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp, grind =] lemma signVal_true : signVal true = 1 := rfl
@[simp, grind =] lemma signVal_false : signVal false = -1 := rfl

lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num

/-- Predicate asserting that `S` participates in some edge of `C.matching`. -/
def Cohort.isMatched (C : Cohort X) (S : Finset X) : Prop :=
  ∃ e ∈ C.matching, S ∈ e

lemma Cohort.isMatched_iff (C : Cohort X) (S : Finset X) :
    C.isMatched S ↔ ∃ e ∈ C.matching, S ∈ e := Iff.rfl

@[simp] lemma Cohort.not_isMatched_empty {C : Cohort X} (h : C.matching = ∅) (S : Finset X) :
    ¬ C.isMatched S := by
  simp [Cohort.isMatched, h]

/-- Threat $\mathrm{Th}_{\varepsilon_i}(S)$ selected by cohort sign (`thPos` if `+1`, `thNeg` if
`-1`). -/
noncomputable def thSigned (b : Bool) (χ : X → ℝ) (S : Finset X) : ℝ :=
  if b then thPos χ S else thNeg χ S

@[simp] lemma thSigned_true (χ : X → ℝ) (S : Finset X) : thSigned true χ S = thPos χ S := rfl
@[simp] lemma thSigned_false (χ : X → ℝ) (S : Finset X) : thSigned false χ S = thNeg χ S := rfl

/-- Full state of Bukh's two-coloring algorithm on ground set `X`. -/
@[ext] structure AlgoState (X : Type*) where
  /-- Current floating coloring $\chi : X \to [-1, 1]$. -/
  chi : X → ℝ
  /-- Benign sets $\mathcal{B} \subseteq \mathcal{F}$. -/
  benign : Finset (Finset X)
  /-- General pool $\mathcal{G} \subseteq \mathcal{F}$. -/
  general : Finset (Finset X)
  /-- Ordered list of active cohorts $\mathcal{C}_1, \dots, \mathcal{C}_m$. -/
  cohorts : List (Cohort X)

/-- Number of active cohorts $m$. -/
def AlgoState.numCohorts (st : AlgoState X) : ℕ := st.cohorts.length

/-- Structural partition and cohort well-formedness condition on `AlgoState` (incorporating
Invariant 5's matching condition, $\chi \in [-1, 1]^X$, partition $\mathcal{F} = \mathcal{B} \sqcup
\mathcal{G} \sqcup \bigsqcup_i \mathcal{C}_i$, and $r_i < \Delta$). -/
structure AlgoState.WellFormed [DecidableEq X] (st : AlgoState X) (F : Finset (Finset X))
    (delta : ℕ) : Prop where
  chi_bound : ∀ x : X, |st.chi x| ≤ 1
  benign_general_disj : Disjoint st.benign st.general
  benign_cohort_disj : ∀ C ∈ st.cohorts, Disjoint st.benign C.sets
  general_cohort_disj : ∀ C ∈ st.cohorts, Disjoint st.general C.sets
  cohorts_pairwise_disj : st.cohorts.Pairwise fun C₁ C₂ ↦ Disjoint C₁.sets C₂.sets
  cover : F = st.benign ∪ st.general ∪
    st.cohorts.foldr (fun C (acc : Finset (Finset X)) ↦ C.sets ∪ acc) ∅
  cohort_r_lt : ∀ C ∈ st.cohorts, C.r < delta
  matching_non_diag : ∀ C ∈ st.cohorts, ∀ e ∈ C.matching, ¬ e.IsDiag
  matching_mem_sets : ∀ C ∈ st.cohorts, ∀ e ∈ C.matching, ∀ S ∈ e, S ∈ C.sets
  matching_disjoint : ∀ C ∈ st.cohorts,
    (C.matching : Set (Sym2 (Finset X))).Pairwise fun e₁ e₂ ↦
      Disjoint (e₁ : Set (Finset X)) (e₂ : Set (Finset X))

lemma mem_foldr_sets_iff [DecidableEq X] {L : List (Cohort X)} {S : Finset X} :
    S ∈ L.foldr (fun C (acc : Finset (Finset X)) ↦ C.sets ∪ acc) ∅ ↔
      ∃ C ∈ L, S ∈ C.sets := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

lemma AlgoState.WellFormed.mem_benign_sub [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {delta : ℕ} (hwf : st.WellFormed F delta) : st.benign ⊆ F := by
  intro S hS; rw [hwf.cover]; simp [hS]

lemma AlgoState.WellFormed.mem_general_sub [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {delta : ℕ} (hwf : st.WellFormed F delta) : st.general ⊆ F := by
  intro S hS; rw [hwf.cover]; simp [hS]

lemma AlgoState.WellFormed.cohort_sets_sub [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {delta : ℕ} (hwf : st.WellFormed F delta) {C : Cohort X}
    (hC : C ∈ st.cohorts) : C.sets ⊆ F := by
  intro S hS
  rw [hwf.cover]
  have hmem : S ∈ st.cohorts.foldr (fun C (acc : Finset (Finset X)) ↦ C.sets ∪ acc) ∅ :=
    mem_foldr_sets_iff.mpr ⟨C, hC, hS⟩
  simp [hmem]

lemma AlgoState.WellFormed.card_eq [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {delta : ℕ} (hwf : st.WellFormed F delta) :
    F.card = st.benign.card + st.general.card +
      (st.cohorts.map (fun C ↦ C.sets.card)).sum := by
  have hfold_disj : ∀ (L : List (Cohort X)),
      L.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.sets C₂.sets) →
      (L.foldr (fun C (acc : Finset (Finset X)) ↦ C.sets ∪ acc) ∅).card =
        (L.map (fun C ↦ C.sets.card)).sum := by
    intro L hpw
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hpw' := List.pairwise_cons.mp hpw
      have hdisj : Disjoint hd.sets
          (tl.foldr (fun C (acc : Finset (Finset X)) ↦ C.sets ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro S hS hfold
        obtain ⟨C, hC, hSC⟩ := mem_foldr_sets_iff.mp hfold
        exact Finset.disjoint_left.mp (hpw'.1 C hC) hS hSC
      rw [Finset.card_union_of_disjoint hdisj, ih hpw'.2]
  have hbg : Disjoint (st.benign ∪ st.general)
      (st.cohorts.foldr (fun C (acc : Finset (Finset X)) ↦ C.sets ∪ acc) ∅) := by
    rw [Finset.disjoint_left]
    intro S hS hfold
    obtain ⟨C, hC, hSC⟩ := mem_foldr_sets_iff.mp hfold
    rcases Finset.mem_union.mp hS with hb | hg
    · exact Finset.disjoint_left.mp (hwf.benign_cohort_disj C hC) hb hSC
    · exact Finset.disjoint_left.mp (hwf.general_cohort_disj C hC) hg hSC
  rw [hwf.cover, Finset.card_union_of_disjoint hbg,
    Finset.card_union_of_disjoint hwf.benign_general_disj, hfold_disj _ hwf.cohorts_pairwise_disj]

/-- Every set in `F` lies in `B`, `G`, or a unique cohort `C ∈ st.cohorts`. -/
lemma AlgoState.WellFormed.mem_partition [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {delta : ℕ} (hwf : st.WellFormed F delta) {S : Finset X} (hS : S ∈ F) :
    S ∈ st.benign ∨ S ∈ st.general ∨ ∃ C ∈ st.cohorts, S ∈ C.sets := by
  rw [hwf.cover] at hS
  simp only [Finset.mem_union] at hS
  rcases hS with (hb | hg) | hc
  · exact Or.inl hb
  · exact Or.inr (Or.inl hg)
  · exact Or.inr (Or.inr (mem_foldr_sets_iff.mp hc))

/-- The fourteen invariants (`1`–`14`) for an algorithm state `st` with degree `d` and
threshold `delta = logStar d`. Note that Invariant 1 (monotonicity of frozen elements across
successive stages) is captured directly by `AlgoStep.frozen_mono` and `AlgoTrace`, while
Invariant 5 is bundled in `st.WellFormed`; all invariants `2`–`14` on a single state appear
here. -/
structure AlgoState.Invariants [DecidableEq X] (st : AlgoState X) (F : Finset (Finset X))
    (d delta W : ℕ) : Prop where
  wf : st.WellFormed F delta
  /-- Invariant 2: Every set $S \in \mathcal{B}$ satisfies $\mathrm{Th}(S) \le 2d - \Delta$. -/
  benign_bound : ∀ S ∈ st.benign, thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
  /-- Invariant 3: Every set $S \in \mathcal{F}$ with $\mathrm{Sz}(S) \le d$ satisfies
  $\mathrm{Th}(S) \le 2d$. -/
  danger_bound : ∀ S ∈ F, floatSize st.chi S ≤ d → thMax st.chi S ≤ 2 * (d : ℝ)
  /-- Invariant 4: Element $b_i$ is common to all the sets in $\mathcal{C}_i$. -/
  banner_mem : ∀ C ∈ st.cohorts, ∀ S ∈ C.sets, C.banner ∈ S
  /-- Invariant 6: If $\{S, S'\} \in M_i$, then $D[S] = D[S']$. -/
  eq_matching : ∀ C ∈ st.cohorts, ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, C.defeats S = C.defeats S'
  /-- Invariant 7: If $S \in \mathcal{C}_i$, then $\mathrm{Sz}(S) \le d + 1 - 2^{D[S]}$. -/
  small_size : ∀ C ∈ st.cohorts, ∀ S ∈ C.sets,
    floatSize st.chi S + 2 ^ (C.defeats S) ≤ d + 1
  /-- Invariant 8+: If $S \in \mathcal{C}_i$ and $\varepsilon_i = +1$, then
  $\mathrm{Th}_+(S) \le \Delta + 2 - 2^{D[S] + 1}$. -/
  other_threat_pos : ∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets,
    thPos st.chi S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)
  /-- Invariant 8-: If $S \in \mathcal{C}_i$ and $\varepsilon_i = -1$, then
  $\mathrm{Th}_-(S) \le \Delta + 2 - 2^{D[S] + 1}$. -/
  other_threat_neg : ∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets,
    thNeg st.chi S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)
  /-- Opposite-sign threat invariant from cohort creation (`bf2.tex`, lines 857–860): when `C`
  is created at Step 9 with `C.sign = true`, every `S ∈ C.sets` starts with
  $\mathrm{Th}_-(S) = 2d - r_i$ and floating banner $b_i$; once $b_i$ freezes, $\mathrm{Th}_-(S)$
  drops by at least $2$. -/
  coh_opp_threat_pos : ∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets,
    thNeg st.chi S ≤ 2 * (d : ℝ) - (C.r : ℝ) ∧
      (isFrozenAt st.chi C.banner → thNeg st.chi S ≤ 2 * (d : ℝ) - (C.r : ℝ) - 2)
  /-- Opposite-sign threat invariant for `-1` cohorts (`bf2.tex`, lines 857–860). -/
  coh_opp_threat_neg : ∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets,
    thPos st.chi S ≤ 2 * (d : ℝ) - (C.r : ℝ) ∧
      (isFrozenAt st.chi C.banner → thPos st.chi S ≤ 2 * (d : ℝ) - (C.r : ℝ) - 2)
  /-- Frozen-banner size invariant (`bf2.tex`, lines 857–860): sets start with $\mathrm{Sz}(S)
  \le d$ and floating banner $b_i \in S$, so freezing $b_i$ gives $\mathrm{Sz}(S) < d$. -/
  coh_frozen_banner_size : ∀ C ∈ st.cohorts, isFrozenAt st.chi C.banner → ∀ S ∈ C.sets,
    floatSize st.chi S < d
  /-- Invariant 9: For any $b \in X$, the number of benign sets containing $b$ is at least
  $\sum_{i : b_i = b} (W - |\mathcal{C}_i|)$. -/
  banner_cnt : ∀ b : X,
    have := Classical.decEq X
    ((st.cohorts.filter fun C ↦ decide (C.banner = b)).map
      fun C ↦ (W : ℤ) - (C.sets.card : ℤ)).sum ≤
      ((st.benign.filter fun S ↦ b ∈ S).card : ℤ)
  /-- Invariant 10: For each cohort $\mathcal{C}_i$, $\sum_{S \in \mathcal{C}_i} 2^{D[S]} \le W$. -/
  elim_sum : ∀ C ∈ st.cohorts, (∑ S ∈ C.sets, 2 ^ (C.defeats S)) ≤ W
  /-- Invariant 11+: If $S \in \mathcal{G}$ and $\mathrm{Th}_+(S) = 2d - r$ with $r < \Delta$
  ($r \in \mathbb{Z}$), then $\chi(S) \le 0$ if $\mathrm{Sz}(S) \ge d$, and
  $\chi(S) \le \mathrm{Tw}_r - \frac{1}{2}\alpha \mathrm{Th}_-(S)$ if $\mathrm{Sz}(S) \le d$
  (where Invariant 3 implies $0 \le r$). -/
  gen_chi_pos : ∀ S ∈ st.general,
    (2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S → d ≤ floatSize st.chi S →
      colorSum st.chi S ≤ 0) ∧
    (∀ r : ℕ, r < delta → thPos st.chi S = 2 * (d : ℝ) - (r : ℝ) →
      floatSize st.chi S ≤ d →
        colorSum st.chi S ≤ (tw delta r : ℝ) - (alphaConst / 2) * thNeg st.chi S)
  /-- Invariant 11-: If $S \in \mathcal{G}$ and $\mathrm{Th}_-(S) = 2d - r$ with $r < \Delta$,
  then $-\chi(S) \le 0$ if $\mathrm{Sz}(S) \ge d$, and
  $-\chi(S) \le \mathrm{Tw}_r - \frac{1}{2}\alpha \mathrm{Th}_+(S)$ if $\mathrm{Sz}(S) \le d$. -/
  gen_chi_neg : ∀ S ∈ st.general,
    (2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S → d ≤ floatSize st.chi S →
      -colorSum st.chi S ≤ 0) ∧
    (∀ r : ℕ, r < delta → thNeg st.chi S = 2 * (d : ℝ) - (r : ℝ) →
      floatSize st.chi S ≤ d →
        -colorSum st.chi S ≤ (tw delta r : ℝ) - (alphaConst / 2) * thPos st.chi S)
  /-- Invariant 12-: Unmatched cohort set $S \in \mathcal{C}_i$ with $\varepsilon_i = -1$ (using
  $(1 - \alpha/2) R_D$ so Step 6 preserves the invariant when $\Delta + 2 - 2^{D+1} < 0$). -/
  coh_chi_free_neg : ∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets, ¬ C.isMatched S →
    colorSum st.chi S +
      (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * (st.chi C.banner + 1 - alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * thNeg st.chi S -
          (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)
  /-- Invariant 12+: Unmatched cohort set $S \in \mathcal{C}_i$ with $\varepsilon_i = +1$. -/
  coh_chi_free_pos : ∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets, ¬ C.isMatched S →
    -colorSum st.chi S -
      (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * (st.chi C.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * thPos st.chi S -
          (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)
  /-- Invariant 13-: Matched edge $\{S, S'\} \in M_i$ with $\varepsilon_i = -1$. -/
  coh_chi_matched_neg : ∀ C ∈ st.cohorts, C.sign = false → ∀ e ∈ C.matching,
    ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
      colorSum st.chi S + colorSum st.chi S' +
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
          (st.chi C.banner + 1 - alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * (thNeg st.chi S + thNeg st.chi S') -
          2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)
  /-- Invariant 13+: Matched edge $\{S, S'\} \in M_i$ with $\varepsilon_i = +1$. -/
  coh_chi_matched_pos : ∀ C ∈ st.cohorts, C.sign = true → ∀ e ∈ C.matching,
    ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
      -colorSum st.chi S - colorSum st.chi S' -
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
          (st.chi C.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * (thPos st.chi S + thPos st.chi S') -
          2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)
  /-- Invariant 14: If $S \in \mathcal{C}_i$, then $D[S] \le 4\mathrm{Tw}_{r_i}$. -/
  d_bound : ∀ C ∈ st.cohorts, ∀ S ∈ C.sets, C.defeats S ≤ 4 * tw delta C.r

/-- Initial state of the algorithm: $\chi = 0$, $\mathcal{B} = \emptyset$,
$\mathcal{G} = \mathcal{F}$, empty cohort list. -/
def initAlgoState (F : Finset (Finset X)) : AlgoState X where
  chi := 0
  benign := ∅
  general := F
  cohorts := []

@[simp] lemma initAlgoState_chi (F : Finset (Finset X)) : (initAlgoState F).chi = 0 := rfl
@[simp] lemma initAlgoState_benign (F : Finset (Finset X)) :
    (initAlgoState F).benign = ∅ := rfl
@[simp] lemma initAlgoState_general (F : Finset (Finset X)) :
    (initAlgoState F).general = F := rfl
@[simp] lemma initAlgoState_cohorts (F : Finset (Finset X)) :
    (initAlgoState F).cohorts = [] := rfl

/-! ### Steps 1–9 Execution Conditions and Transition Relation -/

/-- Predicate that Step 1 can be executed: there is $S \in \mathcal{G}$ with
$\mathrm{Th}(S) \le 2d - \Delta$. -/
def CanStep1 (st : AlgoState X) (d delta : ℕ) : Prop :=
  ∃ S ∈ st.general, thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)

lemma canStep1_iff {st : AlgoState X} {d delta : ℕ} :
    CanStep1 st d delta ↔ ∃ S ∈ st.general, thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ) :=
  Iff.rfl

/-- Predicate that Step 2 can be executed: there is an empty cohort $\mathcal{C}_i = \emptyset$. -/
def CanStep2 (st : AlgoState X) : Prop :=
  ∃ C ∈ st.cohorts, C.sets = ∅

lemma canStep2_iff {st : AlgoState X} :
    CanStep2 st ↔ ∃ C ∈ st.cohorts, C.sets = ∅ := Iff.rfl

/-- Safe-rounding execution condition for Step 3 (`+` or `-` branch). -/
def CanStep3Pos (st : AlgoState X) (x : X) (d delta : ℕ) : Prop :=
  1 - alphaConst < st.chi x ∧ ¬ isFrozenAt st.chi x ∧
    ∀ S ∈ st.general, x ∈ S → ¬ (d + 1 ≤ floatSize st.chi S ∧
      2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S)

lemma canStep3Pos_iff {st : AlgoState X} {x : X} {d delta : ℕ} :
    CanStep3Pos st x d delta ↔
      1 - alphaConst < st.chi x ∧ ¬ isFrozenAt st.chi x ∧
        ∀ S ∈ st.general, x ∈ S → ¬ (d + 1 ≤ floatSize st.chi S ∧
          2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S) := Iff.rfl

/-- Safe-rounding execution condition for Step 3 (`-` branch). -/
def CanStep3Neg (st : AlgoState X) (x : X) (d delta : ℕ) : Prop :=
  1 - alphaConst < -st.chi x ∧ ¬ isFrozenAt st.chi x ∧
    ∀ S ∈ st.general, x ∈ S → ¬ (d + 1 ≤ floatSize st.chi S ∧
      2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S)

lemma canStep3Neg_iff {st : AlgoState X} {x : X} {d delta : ℕ} :
    CanStep3Neg st x d delta ↔
      1 - alphaConst < -st.chi x ∧ ¬ isFrozenAt st.chi x ∧
        ∀ S ∈ st.general, x ∈ S → ¬ (d + 1 ≤ floatSize st.chi S ∧
          2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S) := Iff.rfl

/-- Predicate that Step 3 can be executed (either `+` or `-` rounding branch). -/
def CanStep3 (st : AlgoState X) (d delta : ℕ) : Prop :=
  ∃ x : X, CanStep3Pos st x d delta ∨ CanStep3Neg st x d delta

lemma canStep3_iff {st : AlgoState X} {d delta : ℕ} :
    CanStep3 st d delta ↔ ∃ x : X, CanStep3Pos st x d delta ∨ CanStep3Neg st x d delta :=
  Iff.rfl

/-- Execution condition for Step 4: unmatched cohort set $S \in \mathcal{C}_i$ with
$\mathrm{Th}(S) \le 2d - \Delta$. -/
def CanStep4 (st : AlgoState X) (d delta : ℕ) : Prop :=
  ∃ C ∈ st.cohorts, ∃ S ∈ C.sets, ¬ C.isMatched S ∧ thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)

lemma canStep4_iff {st : AlgoState X} {d delta : ℕ} :
    CanStep4 st d delta ↔
      ∃ C ∈ st.cohorts, ∃ S ∈ C.sets, ¬ C.isMatched S ∧
        thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ) := Iff.rfl

/-- Execution condition for Step 5: some cohort $\mathcal{C}_i$ has frozen banner $b_i$. -/
def CanStep5 (st : AlgoState X) : Prop :=
  ∃ C ∈ st.cohorts, isFrozenAt st.chi C.banner

lemma canStep5_iff {st : AlgoState X} :
    CanStep5 st ↔ ∃ C ∈ st.cohorts, isFrozenAt st.chi C.banner := Iff.rfl

/-- Execution condition for Step 6 (`\eqref{eq:finishcond}`): an edge $\{S, S'\} \in M_i$ satisfies
$\mathrm{Sz}(S) + \mathrm{Sz}(S') + 2^{D + 1} - 2 \le d$. -/
def CanStep6 (st : AlgoState X) (d : ℕ) : Prop :=
  ∃ C ∈ st.cohorts, ∃ e ∈ C.matching, ∃ S ∈ e, ∃ S' ∈ e, S ≠ S' ∧
    floatSize st.chi S + floatSize st.chi S' + 2 ^ (C.defeats S + 1) - 2 ≤ d

lemma canStep6_iff {st : AlgoState X} {d : ℕ} :
    CanStep6 st d ↔
      ∃ C ∈ st.cohorts, ∃ e ∈ C.matching, ∃ S ∈ e, ∃ S' ∈ e, S ≠ S' ∧
        floatSize st.chi S + floatSize st.chi S' + 2 ^ (C.defeats S + 1) - 2 ≤ d := Iff.rfl

/-- Execution condition for Step 7: two distinct unmatched sets $S, S' \in \mathcal{C}_i$ have
$D[S] = D[S']$. -/
def CanStep7 (st : AlgoState X) : Prop :=
  ∃ C ∈ st.cohorts, ∃ S ∈ C.sets, ∃ S' ∈ C.sets, S ≠ S' ∧
    ¬ C.isMatched S ∧ ¬ C.isMatched S' ∧ C.defeats S = C.defeats S'

lemma canStep7_iff {st : AlgoState X} :
    CanStep7 st ↔
      ∃ C ∈ st.cohorts, ∃ S ∈ C.sets, ∃ S' ∈ C.sets, S ≠ S' ∧
        ¬ C.isMatched S ∧ ¬ C.isMatched S' ∧ C.defeats S = C.defeats S' := Iff.rfl

/-- Number of floating elements in `X` under `χ`. -/
noncomputable def numFloating [Fintype X] (χ : X → ℝ) : ℕ :=
  floatSize χ (Finset.univ : Finset X)

lemma numFloating_def [Fintype X] (χ : X → ℝ) :
    numFloating χ = floatSize χ (Finset.univ : Finset X) := rfl

/-- Number of linear equations $N = |\mathcal{G}| + \sum_i (|\mathcal{C}_i| - |M_i|)$. -/
def numLinearEqs (st : AlgoState X) : ℕ :=
  st.general.card + (st.cohorts.map fun C ↦ C.sets.card - C.matching.card).sum

lemma numLinearEqs_def (st : AlgoState X) :
    numLinearEqs st =
      st.general.card + (st.cohorts.map fun C ↦ C.sets.card - C.matching.card).sum := rfl

/-- Execution condition for Step 8: number of floating elements strictly exceeds `N`. -/
def CanStep8 [Fintype X] (st : AlgoState X) : Prop :=
  numLinearEqs st < numFloating st.chi

lemma canStep8_iff [Fintype X] {st : AlgoState X} :
    CanStep8 st ↔ numLinearEqs st < numFloating st.chi := Iff.rfl

/-- Predicate that a function `τ : X → ℝ` satisfies the affine equations $E$ of Step 8
relative to `st`. -/
def SatisfiesLinearEqs (st : AlgoState X) (delta : ℕ) (τ : X → ℝ) : Prop :=
  (∀ S ∈ st.general, colorSum τ S = colorSum st.chi S) ∧
  (∀ C ∈ st.cohorts, ∀ S ∈ C.sets, ¬ C.isMatched S →
    colorSum τ S + (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * τ C.banner =
      colorSum st.chi S +
        (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * st.chi C.banner) ∧
  (∀ C ∈ st.cohorts, ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
    colorSum τ S + colorSum τ S' +
      (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * τ C.banner =
      colorSum st.chi S + colorSum st.chi S' +
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * st.chi C.banner)

lemma satisfiesLinearEqs_iff {st : AlgoState X} {delta : ℕ} {τ : X → ℝ} :
    SatisfiesLinearEqs st delta τ ↔
      (∀ S ∈ st.general, colorSum τ S = colorSum st.chi S) ∧
      (∀ C ∈ st.cohorts, ∀ S ∈ C.sets, ¬ C.isMatched S →
        colorSum τ S + (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * τ C.banner =
          colorSum st.chi S +
            (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * st.chi C.banner) ∧
      (∀ C ∈ st.cohorts, ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
        colorSum τ S + colorSum τ S' +
          (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * τ C.banner =
          colorSum st.chi S + colorSum st.chi S' +
            (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * st.chi C.banner) :=
  Iff.rfl

/-- Greedy step transition `AlgoStep F d delta W st st'` implementing Steps 1–9 of Section 3
strictly in priority order (`Step k` runs only when `CanStep 1..k-1` do not hold). -/
inductive AlgoStep [Fintype X] [DecidableEq X]
    (F : Finset (Finset X)) (d delta W : ℕ) : AlgoState X → AlgoState X → Prop
  | step1 {st : AlgoState X} (S : Finset X) (hS : S ∈ st.general)
      (hth : thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)) :
      AlgoStep F d delta W st
        { st with benign := insert S st.benign, general := st.general.erase S }
  | step2 {st : AlgoState X} (h1 : ¬ CanStep1 st d delta)
      (pre post : List (Cohort X)) (C : Cohort X)
      (hL : st.cohorts = pre ++ C :: post) (hEmpty : C.sets = ∅) :
      AlgoStep F d delta W st { st with cohorts := pre ++ post }
  | step3_pos {st : AlgoState X} (h1 : ¬ CanStep1 st d delta) (h2 : ¬ CanStep2 st)
      (x : X) (hx : CanStep3Pos st x d delta) :
      AlgoStep F d delta W st
        { st with chi := Function.update st.chi x 1 }
  | step3_neg {st : AlgoState X} (h1 : ¬ CanStep1 st d delta) (h2 : ¬ CanStep2 st)
      (x : X) (hx : CanStep3Neg st x d delta) :
      AlgoStep F d delta W st
        { st with chi := Function.update st.chi x (-1) }
  | step4 {st : AlgoState X} (h1 : ¬ CanStep1 st d delta) (h2 : ¬ CanStep2 st)
      (h3 : ¬ CanStep3 st d delta)
      (pre post : List (Cohort X)) (C : Cohort X)
      (hL : st.cohorts = pre ++ C :: post)
      (S : Finset X) (hS : S ∈ C.sets) (hunm : ¬ C.isMatched S)
      (hth : thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)) :
      AlgoStep F d delta W st
        { st with
          benign := insert S st.benign
          cohorts := pre ++ { C with sets := C.sets.erase S } :: post }
  | step5 {st : AlgoState X} (h1 : ¬ CanStep1 st d delta) (h2 : ¬ CanStep2 st)
      (h3 : ¬ CanStep3 st d delta) (h4 : ¬ CanStep4 st d delta)
      (pre post : List (Cohort X)) (C : Cohort X)
      (hL : st.cohorts = pre ++ C :: post)
      (hfr : isFrozenAt st.chi C.banner) :
      AlgoStep F d delta W st
        { st with
          general := st.general ∪ C.sets
          cohorts := pre ++ post }
  | step6 {st : AlgoState X} (h1 : ¬ CanStep1 st d delta) (h2 : ¬ CanStep2 st)
      (h3 : ¬ CanStep3 st d delta) (h4 : ¬ CanStep4 st d delta)
      (h5 : ¬ CanStep5 st)
      (pre post : List (Cohort X)) (C : Cohort X)
      (hL : st.cohorts = pre ++ C :: post)
      (e : Sym2 (Finset X)) (he : e ∈ C.matching)
      (S S' : Finset X) (he_eq : e = s(S, S')) (hne : S ≠ S')
      (hsz : floatSize st.chi S' ≤ floatSize st.chi S)
      (hfin : floatSize st.chi S + floatSize st.chi S' + 2 ^ (C.defeats S + 1) - 2 ≤ d) :
      AlgoStep F d delta W st
        { st with
          benign := if thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
            then insert S (insert S' st.benign) else insert S' st.benign
          cohorts := pre ++ { C with
            sets := if thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
              then (C.sets.erase S').erase S else C.sets.erase S'
            matching := C.matching.erase e
            defeats := fun T ↦ if T = S then C.defeats S + 1 else C.defeats T } :: post }
  | step7 {st : AlgoState X} (h1 : ¬ CanStep1 st d delta) (h2 : ¬ CanStep2 st)
      (h3 : ¬ CanStep3 st d delta) (h4 : ¬ CanStep4 st d delta)
      (h5 : ¬ CanStep5 st) (h6 : ¬ CanStep6 st d)
      (pre post : List (Cohort X)) (C : Cohort X)
      (hL : st.cohorts = pre ++ C :: post)
      (S S' : Finset X) (hS : S ∈ C.sets) (hS' : S' ∈ C.sets) (hne : S ≠ S')
      (hunm : ¬ C.isMatched S) (hunm' : ¬ C.isMatched S') (heqD : C.defeats S = C.defeats S') :
      AlgoStep F d delta W st
        { st with
          cohorts := pre ++ { C with matching := insert s(S, S') C.matching } :: post }
  | step8 {st : AlgoState X} (h1 : ¬ CanStep1 st d delta) (h2 : ¬ CanStep2 st)
      (h3 : ¬ CanStep3 st d delta) (h4 : ¬ CanStep4 st d delta)
      (h5 : ¬ CanStep5 st) (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st)
      (h8 : CanStep8 st)
      (τ : X → ℝ) (hτ_bound : ∀ x : X, |τ x| ≤ 1)
      (hτ_frozen : ∀ x : X, isFrozenAt st.chi x → τ x = st.chi x)
      (hτ_eqs : SatisfiesLinearEqs st delta τ)
      (hτ_more : floatSize τ (Finset.univ : Finset X) < floatSize st.chi (Finset.univ : Finset X)) :
      AlgoStep F d delta W st { st with chi := τ }
  | step9 {st : AlgoState X} (h1 : ¬ CanStep1 st d delta) (h2 : ¬ CanStep2 st)
      (h3 : ¬ CanStep3 st d delta) (h4 : ¬ CanStep4 st d delta)
      (h5 : ¬ CanStep5 st) (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st)
      (h8 : ¬ CanStep8 st)
      (hne : F ≠ st.benign)
      (b : X) (D : Finset (Finset X)) (r : ℕ) (sign : Bool)
      (hr : r < delta)
      (hD_sub : D ⊆ st.general) (hD_card : D.card = W)
      (hb_float : ¬ isFrozenAt st.chi b)
      (hb_sign : if sign then 1 - alphaConst < st.chi b else 1 - alphaConst < -st.chi b)
      (hD_sets : ∀ S ∈ D, b ∈ S ∧ floatSize st.chi S ≤ d ∧
        (if sign then thNeg st.chi S else thPos st.chi S) = 2 * (d : ℝ) - (r : ℝ)) :
      AlgoStep F d delta W st
        { st with
          general := st.general \ D
          cohorts := st.cohorts ++ [{
            sets := D
            banner := b
            sign := sign
            r := r
            matching := ∅
            defeats := fun _ ↦ 0 }] }

/-! ### Existence of Linear Perturbation Direction in Step 8 -/

private noncomputable def floatBoundaryStep (u δ : ℝ) : ℝ :=
  have := Classical.propDecidable (0 < δ)
  have := Classical.propDecidable (δ < 0)
  if 0 < δ then (1 - u) / δ else if δ < 0 then (-1 - u) / δ else 0

private lemma floatBoundaryStep_pos {u δ : ℝ} (hu : |u| < 1) (hδ : δ ≠ 0) :
    0 < floatBoundaryStep u δ := by
  classical
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
  dsimp [floatBoundaryStep]
  split_ifs with hp hn
  · exact div_pos (by linarith) hp
  · exact div_pos_of_neg_of_neg (by linarith) hn
  · exact absurd (lt_trichotomy δ 0 |>.resolve_left hn |>.resolve_right hp) hδ

private lemma abs_add_mul_le_one_of_le_floatBoundaryStep {u δ t : ℝ} (hu : |u| ≤ 1)
    (ht0 : 0 ≤ t) (ht : t ≤ floatBoundaryStep u δ) : |u + t * δ| ≤ 1 := by
  classical
  dsimp [floatBoundaryStep] at ht
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  rw [abs_le]
  split_ifs at ht with hp hn
  · have hmul : t * δ ≤ 1 - u := (le_div_iff₀ hp).mp ht
    have hnonneg : 0 ≤ t * δ := mul_nonneg ht0 hp.le
    exact ⟨by linarith, by linarith⟩
  · have hpos : 0 < -δ := neg_pos.mpr hn
    have ht' : t ≤ (1 + u) / (-δ) := by convert ht using 1; ring
    have hmul : t * (-δ) ≤ 1 + u := (le_div_iff₀ hpos).mp ht'
    have hnonpos : t * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hn.le
    exact ⟨by linarith, by linarith⟩
  · have h0 : δ = 0 := by linarith
    subst h0
    simp only [mul_zero, add_zero]
    exact ⟨hu1, hu2⟩

private lemma isFrozenAt_add_floatBoundaryStep {u δ : ℝ} (hδ : δ ≠ 0) :
    isFrozenAt (fun _ : Unit ↦ u + floatBoundaryStep u δ * δ) () := by
  classical
  dsimp [floatBoundaryStep, isFrozenAt]
  split_ifs with hp hn
  · left; rw [div_mul_cancel₀ _ hp.ne']; ring
  · right; rw [div_mul_cancel₀ _ hn.ne]; ring
  · exact absurd (lt_trichotomy δ 0 |>.resolve_left hn |>.resolve_right hp) hδ

/-- Helper proving the `numLinearEqs st` dimension count and constructing the perturbed coloring `τ`
for Step 8 whenever `st.WellFormed F delta`, matched pairs have equal `defeats`
(`Invariants.eq_matching`), and `CanStep8 st`. -/
lemma exists_linearPerturb_step [Fintype X] [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {delta : ℕ}
    (hwf : st.WellFormed F delta)
    (heqD : ∀ C ∈ st.cohorts, ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, C.defeats S = C.defeats S')
    (h8 : CanStep8 st) :
    ∃ τ : X → ℝ,
      (∀ x : X, |τ x| ≤ 1) ∧
      (∀ x : X, isFrozenAt st.chi x → τ x = st.chi x) ∧
      SatisfiesLinearEqs st delta τ ∧
      floatSize τ (Finset.univ : Finset X) < floatSize st.chi (Finset.univ : Finset X) := by
  classical
  let flSet : Finset X := Finset.univ.filter fun x ↦ ¬ isFrozenAt st.chi x
  have hflSet_card : flSet.card = numFloating st.chi := by
    rw [numFloating, floatSize_def]
  let eqGeneral := { S // S ∈ st.general }
  let eqFree (C : Cohort X) := { S // S ∈ C.sets ∧ ¬ C.isMatched S }
  let eqMatched (C : Cohort X) := { e // e ∈ C.matching }
  let eqCohort := Σ C : Fin st.cohorts.length,
    eqFree (st.cohorts[C.1]) ⊕ eqMatched (st.cohorts[C.1])
  let ι := eqGeneral ⊕ eqCohort
  let rowVal (idx : ι) (v : X → ℝ) : ℝ :=
    match idx with
    | Sum.inl ⟨S, _⟩ => colorSum v S
    | Sum.inr ⟨i, Sum.inl ⟨S, _⟩⟩ =>
        let C := st.cohorts[i.1]
        colorSum v S + (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * v C.banner
    | Sum.inr ⟨i, Sum.inr ⟨e, _⟩⟩ =>
        let C := st.cohorts[i.1]
        (∑ S ∈ e.toFinset, colorSum v S) +
          (∑ S ∈ e.toFinset, (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * v C.banner)
  let extVec (d : flSet → ℝ) (x : X) : ℝ :=
    if hx : x ∈ flSet then d ⟨x, hx⟩ else 0
  let L : (flSet → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun d idx ↦ rowVal idx (extVec d)
      map_add' := fun d₁ d₂ ↦ by
        ext idx
        have hext : extVec (d₁ + d₂) = extVec d₁ + extVec d₂ := by
          ext x; by_cases hx : x ∈ flSet <;> simp [extVec, hx]
        rcases idx with ⟨S, _⟩ | ⟨i, ⟨S, _⟩ | ⟨e, _⟩⟩
        · simp [rowVal, hext, colorSum_add]
        · simp [rowVal, hext, colorSum_add]; ring
        · simp only [rowVal, hext, Pi.add_apply, colorSum_add, Finset.sum_add_distrib]
          have hsum2 : (∑ x ∈ e.toFinset,
              (2 : ℝ) ^ st.cohorts[i.1].defeats x * (betaConst delta st.cohorts[i.1].r : ℝ) *
                (extVec d₁ st.cohorts[i.1].banner + extVec d₂ st.cohorts[i.1].banner)) =
              (∑ x ∈ e.toFinset,
                (2 : ℝ) ^ st.cohorts[i.1].defeats x * (betaConst delta st.cohorts[i.1].r : ℝ) *
                  extVec d₁ st.cohorts[i.1].banner) +
              (∑ x ∈ e.toFinset,
                (2 : ℝ) ^ st.cohorts[i.1].defeats x * (betaConst delta st.cohorts[i.1].r : ℝ) *
                  extVec d₂ st.cohorts[i.1].banner) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
          rw [hsum2]
          ring
      map_smul' := fun c d ↦ by
        ext idx
        have hext : extVec (c • d) = c • extVec d := by
          ext x; by_cases hx : x ∈ flSet <;> simp [extVec, hx]
        rcases idx with ⟨S, _⟩ | ⟨i, ⟨S, _⟩ | ⟨e, _⟩⟩
        · simp [rowVal, hext, colorSum_smul]
        · simp [rowVal, hext, colorSum_smul]; ring
        · simp only [rowVal, hext, Pi.smul_apply, smul_eq_mul, colorSum_smul,
            ← Finset.mul_sum, RingHom.id_apply]
          rw [mul_add]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          ring }
  have hcard_cohort : ∀ C ∈ st.cohorts,
      Fintype.card (eqFree C ⊕ eqMatched C) = C.sets.card - C.matching.card := by
    intro C hC
    rw [Fintype.card_sum, Fintype.card_coe]
    let V := C.sets.filter fun S ↦ C.isMatched S
    have hV_sub : V ⊆ C.sets := Finset.filter_subset _ _
    have hcardV : V.card = 2 * C.matching.card := by
      have hbi : ∑ e ∈ C.matching, e.toFinset.card = V.card := by
        have hdisj : (C.matching : Set (Sym2 (Finset X))).PairwiseDisjoint Sym2.toFinset := by
          intro e₁ he₁ e₂ he₂ hne
          have hpw := hwf.matching_disjoint C hC he₁ he₂ hne
          change Disjoint e₁.toFinset e₂.toFinset
          rw [Finset.disjoint_left]
          intro S h1 h2
          rw [Sym2.mem_toFinset] at h1 h2
          exact Set.disjoint_left.mp hpw h1 h2
        rw [← Finset.card_biUnion hdisj]
        congr 1
        ext S
        rw [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨e, he, hSe⟩
          rw [Sym2.mem_toFinset] at hSe
          exact ⟨hwf.matching_mem_sets C hC e he S hSe, ⟨e, he, hSe⟩⟩
        · rintro ⟨_, e, he, hSe⟩
          exact ⟨e, he, Sym2.mem_toFinset.mpr hSe⟩
      have htwo : ∀ e ∈ C.matching, e.toFinset.card = 2 := fun e he ↦
        Sym2.card_toFinset_of_not_isDiag _ (hwf.matching_non_diag C hC e he)
      calc
        V.card = ∑ e ∈ C.matching, e.toFinset.card := hbi.symm
        _ = ∑ _e ∈ C.matching, 2 := Finset.sum_congr rfl htwo
        _ = 2 * C.matching.card := by simp [mul_comm]
    have hfree_card : Fintype.card (eqFree C) + V.card = C.sets.card := by
      have heq : Fintype.card (eqFree C) = (C.sets.filter fun S ↦ ¬ C.isMatched S).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext S
        simp
      rw [heq]
      have h := Finset.card_filter_add_card_filter_not (s := C.sets) (p := fun S ↦ ¬ C.isMatched S)
      simpa [V, not_not] using h
    omega
  have hcard_eqCohort : Fintype.card eqCohort =
      (st.cohorts.map fun C ↦ C.sets.card - C.matching.card).sum := by
    rw [Fintype.card_sigma]
    have hsum_fin : (∑ i : Fin st.cohorts.length,
        Fintype.card (eqFree st.cohorts[i.1] ⊕ eqMatched st.cohorts[i.1])) =
        ∑ i : Fin st.cohorts.length,
          (st.cohorts[i.1].sets.card - st.cohorts[i.1].matching.card) := by
      refine Finset.sum_congr rfl fun i _ ↦ hcard_cohort _ (List.getElem_mem i.2)
    rw [hsum_fin]
    have hgen : ∀ (L : List (Cohort X)) (f : Cohort X → ℕ),
        (∑ i : Fin L.length, f L[i.1]) = (L.map f).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons hd tl ih =>
        have hsucc : (∑ i : Fin (hd :: tl).length, f (hd :: tl)[i.1]) =
            f hd + ∑ i : Fin tl.length, f tl[i.1] :=
          Fin.sum_univ_succ (n := tl.length) (fun i : Fin (tl.length + 1) ↦ f (hd :: tl)[i.1])
        rw [hsucc, ih, List.map_cons, List.sum_cons]
    exact hgen st.cohorts fun C ↦ C.sets.card - C.matching.card
  have hcard_iota : Fintype.card ι = numLinearEqs st := by
    rw [Fintype.card_sum, Fintype.card_coe, hcard_eqCohort, numLinearEqs]
  have hfinrank : Module.finrank ℝ (ι → ℝ) < Module.finrank ℝ (flSet → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      hcard_iota, Fintype.card_coe, hflSet_card]
    exact h8
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfinrank
  obtain ⟨d, hd_ker, hd_ne⟩ := (Submodule.ne_bot_iff (LinearMap.ker L)).mp hker
  rw [LinearMap.mem_ker] at hd_ker
  let dExt : X → ℝ := extVec d
  have hexists_supp : ∃ x ∈ flSet, dExt x ≠ 0 := by
    by_contra! hall
    apply hd_ne
    ext ⟨x, hx⟩
    simpa [dExt, extVec, hx] using hall x hx
  let suppSet : Finset X := flSet.filter fun x ↦ dExt x ≠ 0
  have hsupp_ne : suppSet.Nonempty := by
    obtain ⟨x, hxfl, hdx⟩ := hexists_supp
    exact ⟨x, Finset.mem_filter.mpr ⟨hxfl, hdx⟩⟩
  let tStar : ℝ := suppSet.inf' hsupp_ne fun x ↦ floatBoundaryStep (st.chi x) (dExt x)
  have htStar_pos : 0 < tStar := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    obtain ⟨hxfl, hdx⟩ := Finset.mem_filter.mp hx
    have hnotfr : ¬ isFrozenAt st.chi x := (Finset.mem_filter.mp hxfl).2
    have hlt1 : |st.chi x| < 1 := by
      have hle := hwf.chi_bound x
      rw [lt_iff_le_and_ne]
      refine ⟨hle, fun heq ↦ hnotfr ?_⟩
      exact (abs_eq zero_le_one).mp heq
    exact floatBoundaryStep_pos hlt1 hdx
  let τ : X → ℝ := st.chi + fun x ↦ tStar * dExt x
  have hτ_bound : ∀ x : X, |τ x| ≤ 1 := by
    intro x
    by_cases hxS : x ∈ suppSet
    · have ht_le : tStar ≤ floatBoundaryStep (st.chi x) (dExt x) :=
        Finset.inf'_le (fun y ↦ floatBoundaryStep (st.chi y) (dExt y)) hxS
      exact abs_add_mul_le_one_of_le_floatBoundaryStep (hwf.chi_bound x) htStar_pos.le ht_le
    · have hdx : dExt x = 0 := by
        by_cases hxfl : x ∈ flSet
        · exact not_not.mp fun hne ↦ hxS (Finset.mem_filter.mpr ⟨hxfl, hne⟩)
        · exact dite_eq_right (fun h ↦ absurd h hxfl)
      simpa [τ, hdx] using hwf.chi_bound x
  have hτ_frozen : ∀ x : X, isFrozenAt st.chi x → τ x = st.chi x := by
    intro x hfr
    have hxfl : x ∉ flSet := fun hm ↦ (Finset.mem_filter.mp hm).2 hfr
    have hdx : dExt x = 0 := dite_eq_right (fun h ↦ absurd h hxfl)
    simp [τ, hdx]
  obtain ⟨xStar, hxStarS, hxStar_eq⟩ :=
    Finset.exists_mem_eq_inf' hsupp_ne fun x ↦ floatBoundaryStep (st.chi x) (dExt x)
  have hxStar_fl : xStar ∈ flSet := (Finset.mem_filter.mp hxStarS).1
  have hxStar_ne : dExt xStar ≠ 0 := (Finset.mem_filter.mp hxStarS).2
  have hxStar_fr : isFrozenAt τ xStar := by
    have hτx : τ xStar = st.chi xStar +
        floatBoundaryStep (st.chi xStar) (dExt xStar) * dExt xStar := by
      dsimp [τ, tStar]; rw [hxStar_eq]
    simpa [hτx] using isFrozenAt_add_floatBoundaryStep (u := st.chi xStar) hxStar_ne
  have hτ_more : floatSize τ (Finset.univ : Finset X) <
      floatSize st.chi (Finset.univ : Finset X) := by
    rw [floatSize_def, floatSize_def]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨xStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxStar_fl).2⟩,
        fun hmem ↦ (Finset.mem_filter.mp hmem).2 hxStar_fr⟩
    · intro x hx
      obtain ⟨_, hnotfr⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfr_old ↦ hnotfr ?_⟩
      rcases hfr_old with h1 | hm1
      · left; exact (hτ_frozen x (Or.inl h1)).trans h1
      · right; exact (hτ_frozen x (Or.inr hm1)).trans hm1
  have rowVal_eq : ∀ idx : ι, rowVal idx dExt = 0 := fun idx ↦ congr_fun hd_ker idx
  have hτ_linear : ∀ idx : ι, rowVal idx τ = rowVal idx st.chi := by
    intro idx
    have hlin : rowVal idx τ = rowVal idx st.chi + tStar * rowVal idx dExt := by
      have hsum : ∀ S : Finset X, colorSum τ S = colorSum st.chi S + tStar * colorSum dExt S := by
        intro S
        simp only [τ, colorSum_def, Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
      rcases idx with ⟨S, _⟩ | ⟨i, ⟨S, _⟩ | ⟨e, _⟩⟩
      · exact hsum S
      · simp only [rowVal, hsum S, τ, Pi.add_apply]; ring
      · simp only [rowVal, hsum, Finset.sum_add_distrib, ← Finset.mul_sum, τ, Pi.add_apply]
        have hsum2 : (∑ x ∈ e.toFinset,
            (2 : ℝ) ^ st.cohorts[i.1].defeats x * (betaConst delta st.cohorts[i.1].r : ℝ) *
              (st.chi st.cohorts[i.1].banner + tStar * dExt st.cohorts[i.1].banner)) =
            (∑ x ∈ e.toFinset,
              (2 : ℝ) ^ st.cohorts[i.1].defeats x * (betaConst delta st.cohorts[i.1].r : ℝ) *
                st.chi st.cohorts[i.1].banner) +
            tStar * (∑ x ∈ e.toFinset,
              (2 : ℝ) ^ st.cohorts[i.1].defeats x * (betaConst delta st.cohorts[i.1].r : ℝ) *
                dExt st.cohorts[i.1].banner) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum2]
        ring
    rw [hlin, rowVal_eq idx, mul_zero, add_zero]
  refine ⟨τ, hτ_bound, hτ_frozen, ?_, hτ_more⟩
  refine ⟨fun S hS ↦ hτ_linear (Sum.inl ⟨S, hS⟩), ?_, ?_⟩
  · intro C hC S hS hunm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
    exact hτ_linear (Sum.inr ⟨⟨i, hi⟩, Sum.inl ⟨S, hS, hunm⟩⟩)
  · intro C hC e he S hS S' hS' hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
    have hrow := hτ_linear (Sum.inr ⟨⟨i, hi⟩, Sum.inr ⟨e, he⟩⟩)
    dsimp only [rowVal] at hrow
    have htoFinset : e.toFinset = {S, S'} := by
      ext T
      have he_eq : e = s(S, S') := (Sym2.mem_and_mem_iff hne).mp ⟨hS, hS'⟩
      rw [he_eq]
      simp [Sym2.mem_toFinset]
    have hsum_pair : ∀ (v : X → ℝ),
        (∑ T ∈ e.toFinset, colorSum v T) +
          (∑ T ∈ e.toFinset, (2 : ℝ) ^ (st.cohorts[i].defeats T) *
            (betaConst delta st.cohorts[i].r : ℝ) * v st.cohorts[i].banner) =
        colorSum v S + colorSum v S' +
          (2 : ℝ) ^ (st.cohorts[i].defeats S + 1) *
            (betaConst delta st.cohorts[i].r : ℝ) * v st.cohorts[i].banner := by
      intro v
      rw [htoFinset, Finset.sum_pair hne, Finset.sum_pair hne]
      have hD : st.cohorts[i].defeats S' = st.cohorts[i].defeats S :=
        (heqD _ (List.getElem_mem hi) e he S hS S' hS').symm
      rw [hD, pow_succ']
      ring
    rw [hsum_pair τ, hsum_pair st.chi] at hrow
    exact hrow

end StateAndNotation

end Papers.arxiv_1306_6081
