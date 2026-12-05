module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.TraceWire

/-!
# Sequential Decomposition of Nested Wire Traces and Cycle Counts

This module proves that sequential wire tracing over `Fin k₂` followed by `Fin k₁` agrees both on
external port bijections (`traceEquiv_add`) and on closed `0`-node loop counts (`traceLoops_add`)
with a single combined trace over `Fin (k₁ + k₂)`, verified under standard Lean axioms. These
identities establish associativity of composition, trace, and context plugging on Chemical Concrete
Machine molecules (`arXiv:1309.6914v1`).

## Main declarations

- `Papers.«arxiv-1309.6914».assocTraceEquiv`, `Papers.«arxiv-1309.6914».combineTraceMap`:
  re-indexing equivalences between `((S ⊕ Fin k₁) ⊕ Fin k₂)` and `S ⊕ Fin (k₁ + k₂)`.
- `Papers.«arxiv-1309.6914».traceEquiv_add`: sequential `traceEquiv` equals combined `traceEquiv`.
- `Papers.«arxiv-1309.6914».traceLoops_add`: additivity of `traceLoops` across nested traces.

## Source correspondence

- `concrete_machine.tex` (Definition 2.1, Definition 2.2):
  coherence of sequential submolecule plugging and closed-loop accounting (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

/-- Rearrangement equivalence grouping `(S ⊕ Fin k₁) ⊕ Fin k₂` with `S ⊕ Fin (k₁ + k₂)`. -/
@[expose] def assocTraceEquiv {S : Type*} (k₁ k₂ : ℕ) :
    ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ (S ⊕ Fin (k₁ + k₂)) :=
  (Equiv.sumAssoc S (Fin k₁) (Fin k₂)).trans ((Equiv.refl S).sumCongr finSumFinEquiv)

/-- Bundled equivalence associating a sequential trace map over `Fin k₁` and `Fin k₂` with a
direct trace over `Fin (k₁ + k₂)`. -/
@[expose] def combineTraceMap {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂)) :
    (S ⊕ Fin (k₁ + k₂)) ≃ (T ⊕ Fin (k₁ + k₂)) :=
  (assocTraceEquiv k₁ k₂).symm.trans (w.trans (assocTraceEquiv k₁ k₂))

private lemma combineTraceMap_inl_inl {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {y : (S ⊕ Fin k₁) ⊕ Fin k₂} {t : T} (hw : w y = .inl (.inl t)) :
    combineTraceMap w (assocTraceEquiv k₁ k₂ y) = .inl t := by
  simp [combineTraceMap, hw, assocTraceEquiv]

private lemma combineTraceMap_inl_inr {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {y : (S ⊕ Fin k₁) ⊕ Fin k₂} {l₁ : Fin k₁} (hw : w y = .inl (.inr l₁)) :
    combineTraceMap w (assocTraceEquiv k₁ k₂ y) = .inr (finSumFinEquiv (.inl l₁)) := by
  simp [combineTraceMap, hw, assocTraceEquiv]

private lemma combineTraceMap_inr {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {y : (S ⊕ Fin k₁) ⊕ Fin k₂} {l₂ : Fin k₂} (hw : w y = .inr l₂) :
    combineTraceMap w (assocTraceEquiv k₁ k₂ y) = .inr (finSumFinEquiv (.inr l₂)) := by
  simp [combineTraceMap, hw, assocTraceEquiv]

private lemma tracePath_combine_of_inner_inl {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {t : T} {y : (S ⊕ Fin k₁) ⊕ Fin k₂} (hp : TracePath w y (.inl t)) :
    TracePath (combineTraceMap w) (assocTraceEquiv k₁ k₂ y) t := by
  have hgen : ∀ {y₀ : (S ⊕ Fin k₁) ⊕ Fin k₂} {z : T ⊕ Fin k₁},
      TracePath w y₀ z → z = .inl t →
      TracePath (combineTraceMap w) (assocTraceEquiv k₁ k₂ y₀) t := by
    intro y₀ z hpy hz
    induction hpy with
    | base hw =>
      subst hz
      exact TracePath.base (combineTraceMap_inl_inl w hw)
    | step hw _ ih =>
      exact TracePath.step (combineTraceMap_inr w hw) (ih hz)
  exact hgen hp rfl

private lemma tracePath_combine_of_inner_inr {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {l₁ : Fin k₁} {t : T}
    (hcont : TracePath (combineTraceMap w) (.inr (finSumFinEquiv (.inl l₁))) t)
    {y : (S ⊕ Fin k₁) ⊕ Fin k₂} (hp : TracePath w y (.inr l₁)) :
    TracePath (combineTraceMap w) (assocTraceEquiv k₁ k₂ y) t := by
  have hgen : ∀ {y₀ : (S ⊕ Fin k₁) ⊕ Fin k₂} {z : T ⊕ Fin k₁},
      TracePath w y₀ z → z = .inr l₁ →
      TracePath (combineTraceMap w) (assocTraceEquiv k₁ k₂ y₀) t := by
    intro y₀ z hpy hz
    induction hpy with
    | base hw =>
      subst hz
      exact TracePath.step (combineTraceMap_inl_inr w hw) hcont
    | step hw _ ih =>
      exact TracePath.step (combineTraceMap_inr w hw) (ih hz)
  exact hgen hp rfl

private lemma tracePath_combine_of_outer {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {x : S ⊕ Fin k₁} {t : T} (hp : TracePath (traceEquiv w) x t) :
    TracePath (combineTraceMap w) (assocTraceEquiv k₁ k₂ (.inl x)) t := by
  induction hp with
  | @base x t hw =>
    have hinner : TracePath w (.inl x) (.inl t) := (traceEquiv_apply_eq_iff w x (.inl t)).mp hw
    exact tracePath_combine_of_inner_inl w hinner
  | @step x l₁ t hw _ ih =>
    have hinner : TracePath w (.inl x) (.inr l₁) :=
      (traceEquiv_apply_eq_iff w x (.inr l₁)).mp hw
    have hih : TracePath (combineTraceMap w) (.inr (finSumFinEquiv (.inl l₁))) t := by
      simpa [assocTraceEquiv] using ih
    exact tracePath_combine_of_inner_inr w hih hinner

/-- For `w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂)`, tracing `Fin k₂` first and then
`Fin k₁` agrees pointwise on `S` with tracing `Fin (k₁ + k₂)` via `combineTraceMap w`. -/
theorem traceEquiv_add {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂)) (s : S) :
    traceEquiv (traceEquiv w) s = traceEquiv (combineTraceMap w) s := by
  rw [eq_comm, traceEquiv_apply_eq_iff]
  have hp : TracePath (traceEquiv w) (.inl s) (traceEquiv (traceEquiv w) s) :=
    tracePath_traceFun (traceEquiv w) s
  simpa [assocTraceEquiv] using tracePath_combine_of_outer w hp

private lemma finSum_inl_lt_inr {k₁ k₂ : ℕ} (l₁ : Fin k₁) (l₂ : Fin k₂) :
    finSumFinEquiv (.inl l₁ : Fin k₁ ⊕ Fin k₂) < finSumFinEquiv (.inr l₂) := by
  simp only [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.val_castAdd, Fin.val_natAdd]
  omega

private lemma finSum_inl_le_inl {k₁ k₂ : ℕ} {a b : Fin k₁} (h : a ≤ b) :
    finSumFinEquiv (.inl a : Fin k₁ ⊕ Fin k₂) ≤ finSumFinEquiv (.inl b) := by
  simp only [Fin.le_def, finSumFinEquiv_apply_left, Fin.val_castAdd]
  exact h

private lemma finSum_inr_le_inr {k₁ k₂ : ℕ} {a b : Fin k₂} (h : a ≤ b) :
    finSumFinEquiv (.inr a : Fin k₁ ⊕ Fin k₂) ≤ finSumFinEquiv (.inr b) := by
  simp only [Fin.le_def, finSumFinEquiv_apply_right, Fin.val_natAdd]
  have hv : a.1 ≤ b.1 := h
  omega

private lemma tracePath_outer_of_combine {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂)) :
    ∀ {x : S ⊕ Fin (k₁ + k₂)} {t : T}, TracePath (combineTraceMap w) x t →
      match (assocTraceEquiv k₁ k₂).symm x with
      | .inl x₁ => TracePath (traceEquiv w) x₁ t
      | .inr l₂ =>
        TracePath w (.inr l₂) (.inl t) ∨
        ∃ l₁ : Fin k₁, TracePath w (.inr l₂) (.inr l₁) ∧ TracePath (traceEquiv w) (.inr l₁) t := by
  intro x t hp
  induction hp with
  | @base x t hw =>
    have hw' : w ((assocTraceEquiv k₁ k₂).symm x) = .inl (.inl t) := by
      have := congrArg (assocTraceEquiv k₁ k₂).symm hw
      simpa [combineTraceMap, assocTraceEquiv] using this
    cases hx : (assocTraceEquiv k₁ k₂).symm x with
    | inl x₁ =>
      rw [hx] at hw'
      exact TracePath.base ((traceEquiv_apply_eq_iff w x₁ (.inl t)).mpr (TracePath.base hw'))
    | inr l₂ =>
      rw [hx] at hw'
      exact Or.inl (TracePath.base hw')
  | @step x l t hw _ ih =>
    rcases finSumFinEquiv.surjective l with ⟨l₁ | l₂', hl⟩
    · have hw' : w ((assocTraceEquiv k₁ k₂).symm x) = .inl (.inr l₁) := by
        have := congrArg (assocTraceEquiv k₁ k₂).symm hw
        rw [← hl] at this
        simpa [combineTraceMap, assocTraceEquiv] using this
      have hih : TracePath (traceEquiv w) (.inr l₁) t := by
        simpa [← hl, assocTraceEquiv] using ih
      cases hx : (assocTraceEquiv k₁ k₂).symm x with
      | inl x₁ =>
        rw [hx] at hw'
        exact TracePath.step ((traceEquiv_apply_eq_iff w x₁ (.inr l₁)).mpr (TracePath.base hw')) hih
      | inr l₂ =>
        rw [hx] at hw'
        exact Or.inr ⟨l₁, TracePath.base hw', hih⟩
    · have hw' : w ((assocTraceEquiv k₁ k₂).symm x) = .inr l₂' := by
        have := congrArg (assocTraceEquiv k₁ k₂).symm hw
        rw [← hl] at this
        simpa [combineTraceMap, assocTraceEquiv] using this
      have hih : TracePath w (.inr l₂') (.inl t) ∨
          ∃ l₁ : Fin k₁, TracePath w (.inr l₂') (.inr l₁) ∧
            TracePath (traceEquiv w) (.inr l₁) t := by
        simpa [← hl, assocTraceEquiv] using ih
      cases hx : (assocTraceEquiv k₁ k₂).symm x with
      | inl x₁ =>
        rw [hx] at hw'
        rcases hih with htl | ⟨l₁, h1, h2⟩
        · exact TracePath.base
            ((traceEquiv_apply_eq_iff w x₁ (.inl t)).mpr (TracePath.step hw' htl))
        · exact TracePath.step
            ((traceEquiv_apply_eq_iff w x₁ (.inr l₁)).mpr (TracePath.step hw' h1)) h2
      | inr l₂ =>
        rw [hx] at hw'
        rcases hih with htl | ⟨l₁, h1, h2⟩
        · exact Or.inl (TracePath.step hw' htl)
        · exact Or.inr ⟨l₁, TracePath.step hw' h1, h2⟩

private lemma inPureCycle_combine_inl_eq {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂)) (l₁ : Fin k₁) :
    inPureCycle (combineTraceMap w) (finSumFinEquiv (.inl l₁)) = inPureCycle (traceEquiv w) l₁ := by
  rw [Bool.eq_iff_iff, inPureCycle_iff_not_tracePath, inPureCycle_iff_not_tracePath]
  constructor
  · intro h t hp
    have hc := tracePath_combine_of_outer w hp
    exact h t (by simpa [assocTraceEquiv] using hc)
  · intro h t hp
    have ho := tracePath_outer_of_combine w hp
    exact h t (by simpa [assocTraceEquiv] using ho)

private lemma inner_path_to_combine_orbit {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {l₁ : Fin k₁} :
    ∀ {y : (S ⊕ Fin k₁) ⊕ Fin k₂}, TracePath w y (.inr l₁) →
      ∀ l_y : Fin (k₁ + k₂), assocTraceEquiv k₁ k₂ y = .inr l_y →
        inPureCycle (combineTraceMap w) l_y = true →
        ∃ m : ℕ, (pureNext (combineTraceMap w))^[m] l_y = finSumFinEquiv (.inl l₁) := by
  intro y hp
  have hgen : ∀ {y₀ : (S ⊕ Fin k₁) ⊕ Fin k₂} {z : T ⊕ Fin k₁},
      TracePath w y₀ z → z = .inr l₁ →
      ∀ l_y : Fin (k₁ + k₂), assocTraceEquiv k₁ k₂ y₀ = .inr l_y →
        inPureCycle (combineTraceMap w) l_y = true →
        ∃ m : ℕ, (pureNext (combineTraceMap w))^[m] l_y = finSumFinEquiv (.inl l₁) := by
    intro y₀ z hpy hz
    induction hpy with
    | base hw =>
      subst hz
      intro l_y hly hl_pure
      have hstep := (inPureCycle_step (combineTraceMap w) hl_pure).1
      have hc := combineTraceMap_inl_inr w hw
      rw [hly] at hc
      rw [hc] at hstep
      exact ⟨1, by simpa using Sum.inr.inj hstep.symm⟩
    | @step _ l₂' _ hw _ ih =>
      intro l_y hly hl_pure
      have hstep := (inPureCycle_step (combineTraceMap w) hl_pure).1
      have hc := combineTraceMap_inr w hw
      rw [hly] at hc
      rw [hc] at hstep
      have hpn : pureNext (combineTraceMap w) l_y = finSumFinEquiv (.inr l₂') :=
        Sum.inr.inj hstep.symm
      have hl₂_pure : inPureCycle (combineTraceMap w) (finSumFinEquiv (.inr l₂')) = true := by
        rw [← hpn]
        exact (inPureCycle_step (combineTraceMap w) hl_pure).2
      have hly' : assocTraceEquiv (S := S) k₁ k₂ (.inr l₂') =
          .inr (finSumFinEquiv (.inr l₂')) := rfl
      rcases ih hz (finSumFinEquiv (.inr l₂')) hly' hl₂_pure with ⟨m, hm⟩
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply, hpn, hm]
  exact hgen hp rfl

private lemma combine_orbit_inl_to_outer {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {l₁ : Fin k₁} (hl₁ : inPureCycle (traceEquiv w) l₁ = true) :
    ∀ r : ℕ,
      (∀ a : Fin k₁, (pureNext (combineTraceMap w))^[r] (finSumFinEquiv (.inl l₁)) =
          finSumFinEquiv (.inl a) →
        ∃ q : ℕ, (pureNext (traceEquiv w))^[q] l₁ = a) ∧
      (∀ b : Fin k₂, (pureNext (combineTraceMap w))^[r] (finSumFinEquiv (.inl l₁)) =
          finSumFinEquiv (.inr b) →
        ∃ (q : ℕ) (l_cur : Fin k₁), (pureNext (traceEquiv w))^[q] l₁ = l_cur ∧
          TracePath w (.inr b) (.inr (pureNext (traceEquiv w) l_cur))) := by
  intro r
  have hl₁_comb : inPureCycle (combineTraceMap w) (finSumFinEquiv (.inl l₁)) = true :=
    (inPureCycle_combine_inl_eq w l₁).trans hl₁
  induction r with
  | zero =>
    constructor
    · intro a ha
      exact ⟨0, by simpa using finSumFinEquiv.injective ha⟩
    · intro b hb
      cases finSumFinEquiv.injective hb
  | succ r' ih =>
    have hcur_pure : inPureCycle (combineTraceMap w)
        ((pureNext (combineTraceMap w))^[r'] (finSumFinEquiv (.inl l₁))) = true :=
      inPureCycle_iterate (combineTraceMap w) hl₁_comb r'
    have hstep := (inPureCycle_step (combineTraceMap w) hcur_pure).1
    rcases finSumFinEquiv.surjective
        ((pureNext (combineTraceMap w))^[r'] (finSumFinEquiv (.inl l₁))) with ⟨a | b, hab⟩
    · rcases ih.1 a hab.symm with ⟨q, hq⟩
      have ha_pure : inPureCycle (traceEquiv w) a = true :=
        hq ▸ inPureCycle_iterate (traceEquiv w) hl₁ q
      have hnext_a := (inPureCycle_step (traceEquiv w) ha_pure).1
      have hpath_a : TracePath w (.inl (.inr a)) (.inr (pureNext (traceEquiv w) a)) :=
        (traceEquiv_apply_eq_iff w (.inr a) (.inr (pureNext (traceEquiv w) a))).mp hnext_a
      rw [← hab] at hstep
      have hwa : combineTraceMap w (.inr (finSumFinEquiv (.inl a))) =
          assocTraceEquiv k₁ k₂ (w (.inl (.inr a))) := by
        simp [combineTraceMap, assocTraceEquiv]
      rw [hwa] at hstep
      cases hpa : w (.inl (.inr a)) with
      | inl z =>
        rw [hpa] at hstep
        cases z with
        | inl t => simp [assocTraceEquiv] at hstep
        | inr a' =>
          have hstep' : pureNext (combineTraceMap w)
              ((pureNext (combineTraceMap w))^[r'] (finSumFinEquiv (.inl l₁))) =
              finSumFinEquiv (.inl a') := by
            rw [← hab]
            have := Sum.inr.inj hstep
            simpa [assocTraceEquiv] using this.symm
          have ha' : a' = pureNext (traceEquiv w) a := by
            have := (traceEquiv_apply_eq_iff w (.inr a) (.inr a')).mpr (TracePath.base hpa)
            rw [this] at hnext_a
            exact Sum.inr.inj hnext_a
          constructor
          · intro a₀ ha₀
            rw [Function.iterate_succ_apply', hstep'] at ha₀
            obtain rfl := Sum.inl.inj (finSumFinEquiv.injective ha₀)
            exact ⟨q + 1, by rw [Function.iterate_succ_apply', hq, ← ha']⟩
          · intro b₀ hb₀
            rw [Function.iterate_succ_apply', hstep'] at hb₀
            cases finSumFinEquiv.injective hb₀
      | inr b' =>
        rw [hpa] at hstep
        have hstep' : pureNext (combineTraceMap w)
            ((pureNext (combineTraceMap w))^[r'] (finSumFinEquiv (.inl l₁))) =
            finSumFinEquiv (.inr b') := by
          rw [← hab]
          have := Sum.inr.inj hstep
          simpa [assocTraceEquiv] using this.symm
        have hpb' : TracePath w (.inr b') (.inr (pureNext (traceEquiv w) a)) := by
          cases hpath_a with
          | base hb1 => rw [hb1] at hpa; cases hpa
          | step hb1 hrest => rw [hb1] at hpa; obtain rfl := Sum.inr.inj hpa; exact hrest
        constructor
        · intro a₀ ha₀
          rw [Function.iterate_succ_apply', hstep'] at ha₀
          cases finSumFinEquiv.injective ha₀
        · intro b₀ hb₀
          rw [Function.iterate_succ_apply', hstep'] at hb₀
          obtain rfl := Sum.inr.inj (finSumFinEquiv.injective hb₀)
          exact ⟨q, a, hq, hpb'⟩
    · rcases ih.2 b hab.symm with ⟨q, l_cur, hq, hpath_b⟩
      rw [← hab] at hstep
      have hwb : combineTraceMap w (.inr (finSumFinEquiv (.inr b))) =
          assocTraceEquiv k₁ k₂ (w (.inr b)) := by
        simp [combineTraceMap, assocTraceEquiv]
      rw [hwb] at hstep
      cases hpath_b with
      | base hwb1 =>
        rw [hwb1] at hstep
        have hstep' : pureNext (combineTraceMap w)
            ((pureNext (combineTraceMap w))^[r'] (finSumFinEquiv (.inl l₁))) =
            finSumFinEquiv (.inl (pureNext (traceEquiv w) l_cur)) := by
          rw [← hab]
          have := Sum.inr.inj hstep
          simpa [assocTraceEquiv] using this.symm
        constructor
        · intro a₀ ha₀
          rw [Function.iterate_succ_apply', hstep'] at ha₀
          obtain rfl := Sum.inl.inj (finSumFinEquiv.injective ha₀)
          exact ⟨q + 1, by rw [Function.iterate_succ_apply', hq]⟩
        · intro b₀ hb₀
          rw [Function.iterate_succ_apply', hstep'] at hb₀
          cases finSumFinEquiv.injective hb₀
      | step hwb1 hrest =>
        rw [hwb1] at hstep
        rename_i b'
        have hstep' : pureNext (combineTraceMap w)
            ((pureNext (combineTraceMap w))^[r'] (finSumFinEquiv (.inl l₁))) =
            finSumFinEquiv (.inr b') := by
          rw [← hab]
          have := Sum.inr.inj hstep
          simpa [assocTraceEquiv] using this.symm
        constructor
        · intro a₀ ha₀
          rw [Function.iterate_succ_apply', hstep'] at ha₀
          cases finSumFinEquiv.injective ha₀
        · intro b₀ hb₀
          rw [Function.iterate_succ_apply', hstep'] at hb₀
          obtain rfl := Sum.inr.inj (finSumFinEquiv.injective hb₀)
          exact ⟨q, l_cur, hq, hrest⟩

private lemma cycleMin_combine_inl_eq {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {l₁ : Fin k₁} (hl₁ : inPureCycle (traceEquiv w) l₁ = true) :
    cycleMin (combineTraceMap w) (finSumFinEquiv (.inl l₁)) =
      finSumFinEquiv (.inl (cycleMin (traceEquiv w) l₁)) := by
  have hl₁_comb : inPureCycle (combineTraceMap w) (finSumFinEquiv (.inl l₁)) = true :=
    (inPureCycle_combine_inl_eq w l₁).trans hl₁
  rcases exists_iterate_eq_cycleMin (traceEquiv w) l₁ with ⟨q, _, hq⟩
  rcases exists_iterate_eq_cycleMin (combineTraceMap w) (finSumFinEquiv (.inl l₁)) with ⟨r, _, hr⟩
  have hreach_outer : ∃ m : ℕ,
      (pureNext (combineTraceMap w))^[m] (finSumFinEquiv (.inl l₁)) =
        finSumFinEquiv (.inl (cycleMin (traceEquiv w) l₁)) := by
    have hstep_m : ∀ n : ℕ, ∃ m : ℕ,
        (pureNext (combineTraceMap w))^[m] (finSumFinEquiv (.inl l₁)) =
          finSumFinEquiv (.inl ((pureNext (traceEquiv w))^[n] l₁)) := by
      intro n
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ n' ihn =>
        rcases ihn with ⟨m, hm⟩
        have hn_pure : inPureCycle (traceEquiv w) ((pureNext (traceEquiv w))^[n'] l₁) = true :=
          inPureCycle_iterate (traceEquiv w) hl₁ n'
        have hstep_o := (inPureCycle_step (traceEquiv w) hn_pure).1
        have hpath_o : TracePath w (.inl (.inr ((pureNext (traceEquiv w))^[n'] l₁)))
            (.inr ((pureNext (traceEquiv w))^[n' + 1] l₁)) := by
          rw [Function.iterate_succ_apply']
          exact (traceEquiv_apply_eq_iff w _ _).mp hstep_o
        have hcomb_n : inPureCycle (combineTraceMap w)
            (finSumFinEquiv (.inl ((pureNext (traceEquiv w))^[n'] l₁))) = true :=
          (inPureCycle_combine_inl_eq w _).trans hn_pure
        rcases inner_path_to_combine_orbit w hpath_o
            (finSumFinEquiv (.inl ((pureNext (traceEquiv w))^[n'] l₁))) rfl hcomb_n with
          ⟨d, hd⟩
        exact ⟨d + m, by rw [Function.iterate_add_apply, hm, hd]⟩
    rcases hstep_m q with ⟨m, hm⟩
    exact ⟨m, hm.trans (congrArg (fun x ↦ finSumFinEquiv (.inl x)) hq)⟩
  rcases hreach_outer with ⟨m, hm⟩
  have hle1 : cycleMin (combineTraceMap w) (finSumFinEquiv (.inl l₁)) ≤
      finSumFinEquiv (.inl (cycleMin (traceEquiv w) l₁)) := by
    rw [← hm]
    exact cycleMin_le_iterate (combineTraceMap w) hl₁_comb m
  apply le_antisymm hle1
  rcases finSumFinEquiv.surjective
      (cycleMin (combineTraceMap w) (finSumFinEquiv (.inl l₁))) with ⟨a | b, hab⟩
  · rw [← hr] at hab
    rcases (combine_orbit_inl_to_outer w hl₁ r).1 a hab.symm with ⟨q', hq'⟩
    have ha_le : cycleMin (traceEquiv w) l₁ ≤ a := by
      rw [← hq']
      exact cycleMin_le_iterate (traceEquiv w) hl₁ q'
    rw [← hr, ← hab]
    exact finSum_inl_le_inl ha_le
  · have hlt : cycleMin (combineTraceMap w) (finSumFinEquiv (.inl l₁)) <
        finSumFinEquiv (.inr b) := by
      calc
        cycleMin (combineTraceMap w) (finSumFinEquiv (.inl l₁))
            ≤ finSumFinEquiv (.inl (cycleMin (traceEquiv w) l₁)) := hle1
        _ < finSumFinEquiv (.inr b) := finSum_inl_lt_inr _ _
    rw [← hab] at hlt
    exact absurd hlt (lt_irrefl _)

private lemma combine_inr_of_inPureCycle {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {l₂ : Fin k₂} (hl₂ : inPureCycle w l₂ = true) :
    inPureCycle (combineTraceMap w) (finSumFinEquiv (.inr l₂)) = true ∧
    ∀ r : ℕ, (pureNext (combineTraceMap w))^[r] (finSumFinEquiv (.inr l₂)) =
      finSumFinEquiv (.inr ((pureNext w)^[r] l₂)) := by
  have hpure : inPureCycle (combineTraceMap w) (finSumFinEquiv (.inr l₂)) = true := by
    rw [inPureCycle_iff_not_tracePath]
    intro t hp
    have ho : TracePath w (.inr l₂) (.inl t) ∨
        ∃ l₁ : Fin k₁, TracePath w (.inr l₂) (.inr l₁) ∧ TracePath (traceEquiv w) (.inr l₁) t := by
      simpa [assocTraceEquiv] using tracePath_outer_of_combine w hp
    rcases ho with htl | ⟨l₁, h1, _⟩
    · exact (inPureCycle_iff_not_tracePath w l₂).mp hl₂ (.inl t) htl
    · exact (inPureCycle_iff_not_tracePath w l₂).mp hl₂ (.inr l₁) h1
  refine ⟨hpure, fun r ↦ ?_⟩
  induction r with
  | zero => rfl
  | succ r' ih =>
    have hcur_w : inPureCycle w ((pureNext w)^[r'] l₂) = true :=
      inPureCycle_iterate w hl₂ r'
    have hstep_w := (inPureCycle_step w hcur_w).1
    have hcur_c : inPureCycle (combineTraceMap w)
        (finSumFinEquiv (.inr ((pureNext w)^[r'] l₂))) = true := by
      rw [← ih]
      exact inPureCycle_iterate (combineTraceMap w) hpure r'
    have hstep_c := (inPureCycle_step (combineTraceMap w) hcur_c).1
    have hc := combineTraceMap_inr w hstep_w
    have hc' : combineTraceMap w (.inr (finSumFinEquiv (.inr ((pureNext w)^[r'] l₂)))) =
        .inr (finSumFinEquiv (.inr (pureNext w ((pureNext w)^[r'] l₂)))) := by
      simpa [assocTraceEquiv] using hc
    rw [hc'] at hstep_c
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact Sum.inr.inj hstep_c.symm

private lemma cycleMin_combine_inr_eq_of_pure {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {l₂ : Fin k₂} (hl₂ : inPureCycle w l₂ = true) :
    cycleMin (combineTraceMap w) (finSumFinEquiv (.inr l₂)) =
      finSumFinEquiv (.inr (cycleMin w l₂)) := by
  rcases combine_inr_of_inPureCycle w hl₂ with ⟨hpure, horb⟩
  rcases exists_iterate_eq_cycleMin w l₂ with ⟨r₁, _, hr₁⟩
  rcases exists_iterate_eq_cycleMin (combineTraceMap w) (finSumFinEquiv (.inr l₂)) with
    ⟨r₂, _, hr₂⟩
  apply le_antisymm
  · rw [← hr₁, ← horb r₁]
    exact cycleMin_le_iterate (combineTraceMap w) hpure r₁
  · rw [← hr₂, horb r₂]
    exact finSum_inr_le_inr (cycleMin_le_iterate w hl₂ r₂)

private lemma combine_inr_cycleMin_implies_inner {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂))
    {l₂ : Fin k₂}
    (hc : inPureCycle (combineTraceMap w) (finSumFinEquiv (.inr l₂)) = true)
    (hmin : finSumFinEquiv (.inr l₂) =
      cycleMin (combineTraceMap w) (finSumFinEquiv (.inr l₂))) :
    inPureCycle w l₂ = true ∧ l₂ = cycleMin w l₂ := by
  have hl₂ : inPureCycle w l₂ = true := by
    rw [inPureCycle_iff_not_tracePath]
    intro z hz
    rcases z with t | l₁
    · exact (inPureCycle_iff_not_tracePath (combineTraceMap w) _).mp hc t
        (by simpa [assocTraceEquiv] using tracePath_combine_of_inner_inl w hz)
    · rcases inner_path_to_combine_orbit w hz (finSumFinEquiv (.inr l₂)) rfl hc with ⟨m, hm⟩
      have hle := cycleMin_le_iterate (combineTraceMap w) hc m
      rw [hm, ← hmin] at hle
      exact absurd hle (not_le_of_gt (finSum_inl_lt_inr l₁ l₂))
  refine ⟨hl₂, ?_⟩
  rw [cycleMin_combine_inr_eq_of_pure w hl₂] at hmin
  exact Sum.inr.inj (finSumFinEquiv.injective hmin)

/-- Exact loop-count additivity for sequential traces over `Fin k₁` and `Fin k₂`. -/
theorem traceLoops_add {S T : Type*} {k₁ k₂ : ℕ}
    (w : ((S ⊕ Fin k₁) ⊕ Fin k₂) ≃ ((T ⊕ Fin k₁) ⊕ Fin k₂)) :
    traceLoops (combineTraceMap w) = traceLoops (traceEquiv w) + traceLoops w := by
  let Scomb := Finset.univ.filter
    (fun l : Fin (k₁ + k₂) ↦
      inPureCycle (combineTraceMap w) l && (l == cycleMin (combineTraceMap w) l))
  let p : Fin (k₁ + k₂) → Prop := fun l ↦ (finSumFinEquiv.symm l).isLeft = true
  let S1 := Scomb.filter p
  let S2 := Scomb.filter (fun l ↦ ¬ p l)
  have hsplit : Scomb.card = S1.card + S2.card :=
    (Finset.card_filter_add_card_filter_not (s := Scomb) p).symm
  have hdef : traceLoops (combineTraceMap w) = Scomb.card := traceLoops_def (combineTraceMap w)
  rw [hdef, hsplit]
  congr 1
  · rw [traceLoops_def]
    simp only [S1, Scomb, p, Finset.filter_filter]
    symm
    refine Finset.card_bij (fun l₁ _ ↦ finSumFinEquiv (.inl l₁)) ?_ ?_ ?_
    · intro l₁ hl₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
        at hl₁ ⊢
      refine ⟨⟨(inPureCycle_combine_inl_eq w l₁).trans hl₁.1, ?_⟩, ?_⟩
      · rw [cycleMin_combine_inl_eq w hl₁.1, ← hl₁.2]
      · simp
    · intro a₁ _ a₂ _ ha
      exact Sum.inl.inj (finSumFinEquiv.injective ha)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
        at hl
      rcases hl with ⟨⟨hc, hmin⟩, hisLeft⟩
      rcases hsurj : finSumFinEquiv.symm l with l₁ | l₂
      · have hl_eq : l = finSumFinEquiv (.inl l₁) := (Equiv.symm_apply_eq _).mp hsurj
        refine ⟨l₁, ?_, hl_eq.symm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
        rw [hl_eq] at hc hmin
        have hl₁ : inPureCycle (traceEquiv w) l₁ = true :=
          (inPureCycle_combine_inl_eq w l₁).symm.trans hc
        refine ⟨hl₁, ?_⟩
        rw [cycleMin_combine_inl_eq w hl₁] at hmin
        exact Sum.inl.inj (finSumFinEquiv.injective hmin)
      · simp [hsurj] at hisLeft
  · rw [traceLoops_def]
    simp only [S2, Scomb, p, Finset.filter_filter]
    symm
    refine Finset.card_bij (fun l₂ _ ↦ finSumFinEquiv (.inr l₂)) ?_ ?_ ?_
    · intro l₂ hl₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
        at hl₂ ⊢
      rcases combine_inr_of_inPureCycle w hl₂.1 with ⟨hc, _⟩
      refine ⟨⟨hc, ?_⟩, ?_⟩
      · rw [cycleMin_combine_inr_eq_of_pure w hl₂.1, ← hl₂.2]
      · simp
    · intro a₂ _ b₂ _ hb
      exact Sum.inr.inj (finSumFinEquiv.injective hb)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
        at hl
      rcases hl with ⟨⟨hc, hmin⟩, hnotLeft⟩
      rcases hsurj : finSumFinEquiv.symm l with l₁ | l₂
      · simp [hsurj] at hnotLeft
      · have hl_eq : l = finSumFinEquiv (.inr l₂) := (Equiv.symm_apply_eq _).mp hsurj
        rw [hl_eq] at hc hmin
        rcases combine_inr_cycleMin_implies_inner w hc hmin with ⟨hl₂, hmin₂⟩
        refine ⟨l₂, ?_, hl_eq.symm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
        exact ⟨hl₂, hmin₂⟩

end

end Papers.arxiv_1309_6914
