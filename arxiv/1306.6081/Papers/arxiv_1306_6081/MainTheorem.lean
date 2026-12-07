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

public import Papers.arxiv_1306_6081.Invariants
public import Papers.arxiv_1306_6081.NewCohort

/-!
# Main Theorem: Beck–Fiala Improvement (`arXiv:1306.6081v3`)

This module combines invariant initialization (`Correctness.lean`), step preservation and
lexicographic termination (`Invariants.lean`), and the Section 5 new-cohort construction
(`NewCohort.lean`) to prove Boris Bukh's main theorem (`bf2.tex`, `\begin{maintheorem}`,
lines 184–189): for all sufficiently large degrees $d$ (explicitly $12 \le \log^* d$, equivalently
$T(11) < d$), every finite set system $\mathcal{F}$ of maximum degree at most $d$ has discrepancy
at most $2d - \log^* d$, and hence $f(d) \le 2d - \log^* d$.

## Main declarations

- `Papers.«arxiv-1306.6081».exists_terminal_algoState`: well-founded execution from
  `initAlgoState F` terminates at an invariant state with `F = st.benign`.
- `Papers.«arxiv-1306.6081».hasSetDiscrepancyAtMost_of_hasMaxDegreeLe`: every finite set family on a
  `[Finite X]` ground set with `HasMaxDegreeLe F d` and `12 ≤ logStar d` admits a `±1` coloring
  of discrepancy at most `2 * d - logStar d`.
- `Papers.«arxiv-1306.6081».setDiscrepancy_le_of_hasMaxDegreeLe`:
  `setDiscrepancy F ≤ 2 * d - logStar d` for `[Finite X]` and `12 ≤ logStar d`.
- `Papers.«arxiv-1306.6081».maxDiscAtDegree_le_two_mul_sub_logStar`:
  `maxDiscAtDegree d ≤ 2 * d - logStar d` whenever `12 ≤ logStar d` (`towerExp 11 < d`).
- `Papers.«arxiv-1306.6081».eventually_maxDiscAtDegree_le`: `∀ᶠ d in Filter.atTop, ...` version of
  `\begin{maintheorem}` with explicit threshold `towerExp 11 + 1 ≤ d`.
- `Papers.«arxiv-1306.6081».exists_intended_domain_witness_towerExp_succ`: concrete non-vacuous
  intended-domain witness at `d = towerExp 11 + 1` showing joint satisfiability of the main
  theorem's hypotheses and the terminal discrepancy bound.

## Source correspondence

From `bf2.tex`:
- Section 1, Main theorem (`\begin{maintheorem}`, lines 184–189):
  `hasSetDiscrepancyAtMost_of_hasMaxDegreeLe`, `setDiscrepancy_le_of_hasMaxDegreeLe`,
  `maxDiscAtDegree_le_two_mul_sub_logStar`, `maxDiscAtDegree_le_of_towerExp_lt`,
  `eventually_maxDiscAtDegree_le`.
- Section 4, termination and rounding conclusion (lines 915–941): `exists_terminal_algoState`.

## Formalization notes

See `README.md#formalization-notes` for why inequality `(4e)` fails at $\Delta = 11$
($d = T(10) + 1$) and why all bounds hold cleanly under the threshold $12 \le \log^* d$
(equivalently $T(11) < d$), together with the `(1 - \alpha/2) R_D` scaling in Invariants 12–13.
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

section MainResults

private lemma logStar_le_self_of_twelve_le {d : ℕ} (hd : 12 ≤ logStar d) :
    logStar d ≤ d :=
  (const_ineq_a (logStar d) (logStar d - 1)).trans (by have := sixteen_tw_lt_d hd; omega)

private lemma two_mul_sub_logStar_nonneg {d : ℕ} (hd : 12 ≤ logStar d) :
    (0 : ℝ) ≤ 2 * (d : ℝ) - (logStar d : ℝ) := by
  have hle : (logStar d : ℝ) ≤ (d : ℝ) := by exact_mod_cast logStar_le_self_of_twelve_le hd
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  linarith

/-- Well-founded termination of Bukh's algorithm: starting from `initAlgoState F`, iterated
`AlgoStep` transitions reach a terminal state `st` satisfying all invariants and `F = st.benign`. -/
theorem exists_terminal_algoState {X : Type*} [Finite X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d) (hdeg : HasMaxDegreeLe F d) :
    ∃ st : AlgoState X, st.Invariants F d (logStar d) (cohortSize d) ∧ F = st.benign := by
  cases nonempty_fintype X
  have hW : 1 ≤ cohortSize d := cohortSize_pos hd
  have hwf_rel : WellFounded (InvImage (· < ·) (algoPotential F)) :=
    InvImage.wf (algoPotential F) wellFounded_lt
  have hrec : ∀ st : AlgoState X,
      st.Invariants F d (logStar d) (cohortSize d) →
      ∃ term : AlgoState X, term.Invariants F d (logStar d) (cohortSize d) ∧ F = term.benign := by
    intro st
    induction st using hwf_rel.induction with
    | h st ih =>
      intro hinv
      by_cases hdone : F = st.benign
      · exact ⟨st, hinv, hdone⟩
      · obtain ⟨st', hstep⟩ := exists_algoStep_of_ne_benign hd hdeg hinv hdone
        have hinv' := algoStep_preserves_invariants hd hinv hstep
        have hlt : InvImage (· < ·) (algoPotential F) st' st :=
          algoPotential_lt_of_step hW hinv.wf hstep
        exact ih st' hlt hinv'
  exact hrec (initAlgoState F) (initAlgoState_invariants F)

/-- **Main set-family discrepancy bound (constructive `±1` coloring)**: for any finite ground type
`X` and finite family `F : Finset (Finset X)` of maximum degree at most `d` with `12 ≤ logStar d`,
there exists a two-coloring `χ : X → {-1, +1}` with discrepancy at most `2d - log* d`. -/
theorem hasSetDiscrepancyAtMost_of_hasMaxDegreeLe {X : Type*} [Finite X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d) (hdeg : HasMaxDegreeLe F d) :
    HasSetDiscrepancyAtMost (F : Set (Finset X)) (2 * (d : ℝ) - (logStar d : ℝ)) := by
  classical
  obtain ⟨st, hinv, hdone⟩ := exists_terminal_algoState hd hdeg
  exact hasSetDiscrepancyAtMost_of_benign_eq hinv hdone

/-- **Main set-family discrepancy bound (`setDiscrepancy`)**: for any `[Finite X]` and finite
family `F : Finset (Finset X)` with `HasMaxDegreeLe F d` and `12 ≤ logStar d`,
`setDiscrepancy (F : Set (Finset X)) ≤ 2 * d - logStar d`. -/
theorem setDiscrepancy_le_of_hasMaxDegreeLe {X : Type*} [Finite X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d) (hdeg : HasMaxDegreeLe F d) :
    setDiscrepancy (F : Set (Finset X)) ≤ 2 * (d : ℝ) - (logStar d : ℝ) :=
  setDiscrepancy_le_of_hasSetDiscrepancyAtMost (two_mul_sub_logStar_nonneg hd)
    (hasSetDiscrepancyAtMost_of_hasMaxDegreeLe hd hdeg)

/-- Equivalent tower-threshold characterization: `12 ≤ logStar d` holds iff `towerExp 11 < d`. -/
lemma twelve_le_logStar_iff_towerExp_lt {d : ℕ} :
    12 ≤ logStar d ↔ towerExp 11 < d := by
  by_cases hd0 : d = 0
  · subst hd0
    have hle := logStar_natCast_le_self 0
    have hpos := towerExp_pos 11
    constructor <;> intro h <;> omega
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hlt : 11 < logStar (d : ℝ) ↔ (towerExp 11 : ℝ) < (d : ℝ) := lt_logStar_iff hd_pos 11
    have hnat : 11 < logStar (d : ℝ) ↔ 12 ≤ logStar (d : ℝ) := by omega
    rw [← hnat, hlt]
    exact_mod_cast Iff.rfl

/-- **Main theorem (`bf2.tex`, Section 1 `\begin{maintheorem}`)**: for every degree `d` with
`12 ≤ logStar d`, `maxDiscAtDegree d ≤ 2 * d - log* d`. -/
theorem maxDiscAtDegree_le_two_mul_sub_logStar {d : ℕ} (hd : 12 ≤ logStar d) :
    maxDiscAtDegree d ≤ 2 * (d : ℝ) - (logStar d : ℝ) :=
  maxDiscAtDegree_le_of_forall fun _ _F hdeg ↦ setDiscrepancy_le_of_hasMaxDegreeLe hd hdeg

/-- **Main theorem (explicit tower form)**: for every `d` exceeding `T(11)` (`towerExp 11 < d`),
`maxDiscAtDegree d ≤ 2 * d - log* d`. -/
theorem maxDiscAtDegree_le_of_towerExp_lt {d : ℕ} (hd : towerExp 11 < d) :
    maxDiscAtDegree d ≤ 2 * (d : ℝ) - (logStar d : ℝ) :=
  maxDiscAtDegree_le_two_mul_sub_logStar (twelve_le_logStar_iff_towerExp_lt.mpr hd)

/-- **Main theorem (asymptotic filter form)**: `f(d) ≤ 2d - log* d` for all sufficiently large
`d`. -/
theorem eventually_maxDiscAtDegree_le :
    ∀ᶠ d : ℕ in Filter.atTop, maxDiscAtDegree d ≤ 2 * (d : ℝ) - (logStar d : ℝ) :=
  Filter.eventually_atTop.mpr ⟨towerExp 11 + 1, fun _ hd ↦
    maxDiscAtDegree_le_of_towerExp_lt (by omega)⟩

private lemma exists_intended_domain_witness_of_eq {d : ℕ} (hd_ge : 2 ≤ d)
    (hd : d = towerExp 11 + 1) :
    ∃ F : Finset (Finset (Fin (2 * d))),
      F.card = d ∧ Finset.univ ∈ F ∧
        vertexDegree F ⟨0, by omega⟩ = d ∧ HasMaxDegreeLe F d ∧
        HasSetDiscrepancyAtMost (F : Set (Finset (Fin (2 * d))))
          (2 * (d : ℝ) - (logStar d : ℝ)) ∧
        maxDiscAtDegree d ≤ 2 * (d : ℝ) - (logStar d : ℝ) := by
  classical
  let v0 : Fin (2 * d) := ⟨0, by omega⟩
  let pairSet : Fin (d - 1) → Finset (Fin (2 * d)) := fun i ↦ {v0, ⟨i.1 + 1, by omega⟩}
  let P : Finset (Finset (Fin (2 * d))) := Finset.univ.image pairSet
  let F : Finset (Finset (Fin (2 * d))) := insert Finset.univ P
  have hlog : logStar (d : ℝ) = 12 := by
    rw [hd, Nat.cast_add, Nat.cast_one]
    exact logStar_towerExp_add_one 11
  have hpair_inj : Function.Injective pairSet := by
    intro i j hij
    have hmem : (⟨i.1 + 1, by omega⟩ : Fin (2 * d)) ∈ pairSet j := by
      rw [← hij]; simp [pairSet]
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    rcases hmem with h0 | h1
    · change i.1 + 1 = 0 at h0; omega
    · exact Fin.ext (by omega)
  have huniv_not_P : (Finset.univ : Finset (Fin (2 * d))) ∉ P := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    have hcard := congrArg Finset.card hi
    have hle : (pairSet i).card ≤ 2 := Finset.card_le_two
    have huniv_card : (Finset.univ : Finset (Fin (2 * d))).card = 2 * d := by
      rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hF_card : F.card = d := by
    rw [Finset.card_insert_of_notMem huniv_not_P, Finset.card_image_of_injective _ hpair_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hv0_all : ∀ S ∈ F, v0 ∈ S := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hP
    · exact Finset.mem_univ _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      simp [pairSet]
  have hv0_deg : vertexDegree F v0 = d := by
    rw [vertexDegree_eq_card_filter]
    have hfil : (F.filter fun S ↦ v0 ∈ S) = F :=
      Finset.filter_eq_self.mpr fun S hS ↦ hv0_all S hS
    rw [hfil, hF_card]
  have hdeg : HasMaxDegreeLe F d := by
    intro x
    rw [vertexDegree_eq_card_filter]
    exact (Finset.card_filter_le F _).trans (by omega)
  have h12 : 12 ≤ logStar (d : ℝ) := by rw [hlog]
  exact ⟨F, hF_card, Finset.mem_insert_self _ _, hv0_deg, hdeg,
    hasSetDiscrepancyAtMost_of_hasMaxDegreeLe h12 hdeg,
    maxDiscAtDegree_le_two_mul_sub_logStar h12⟩

/-- Explicit intended-domain non-vacuity witness: at `d = towerExp 11 + 1`, `logStar d = 12`, and
the finite set family `F` on `Fin (2 * d)` consisting of `Finset.univ` (of size `2 * d`, strictly
exceeding the discrepancy bound `2 * d - 12`) together with `d - 1` overlapping pairs `{0, i + 1}`
achieves exact family size `F.card = d` and exact maximum vertex degree `vertexDegree F 0 = d`
(`HasMaxDegreeLe F d`), while the main theorem yields a `±1` coloring with discrepancy at most
`2 * d - logStar d` (`maxDiscAtDegree d ≤ 2 * d - logStar d`). -/
theorem exists_intended_domain_witness_towerExp_succ :
    ∃ (d : ℕ) (F : Finset (Finset (Fin (2 * d)))),
      d = towerExp 11 + 1 ∧ logStar (d : ℝ) = 12 ∧
        F.card = d ∧ Finset.univ ∈ F ∧ HasMaxDegreeLe F d ∧
        (∃ x : Fin (2 * d), vertexDegree F x = d) ∧
        HasSetDiscrepancyAtMost (F : Set (Finset (Fin (2 * d))))
          (2 * (d : ℝ) - (logStar d : ℝ)) ∧
        maxDiscAtDegree d ≤ 2 * (d : ℝ) - (logStar d : ℝ) := by
  have hd_ex : ∃ d : ℕ, d = towerExp 11 + 1 := ⟨towerExp 11 + 1, rfl⟩
  obtain ⟨d, hd⟩ := hd_ex
  have hd_ge : 2 ≤ d := by
    have hpos := towerExp_pos 11
    omega
  have hlog : logStar (d : ℝ) = 12 := by
    rw [hd, Nat.cast_add, Nat.cast_one]
    exact logStar_towerExp_add_one 11
  obtain ⟨F, hF_card, huniv, hv0, hdeg, hdisc, hmax⟩ :=
    exists_intended_domain_witness_of_eq hd_ge hd
  exact ⟨d, F, hd, hlog, hF_card, huniv, hdeg, ⟨⟨0, by omega⟩, hv0⟩, hdisc, hmax⟩

end MainResults

end Papers.arxiv_1306_6081
