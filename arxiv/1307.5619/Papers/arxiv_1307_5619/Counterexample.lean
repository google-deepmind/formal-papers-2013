module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Abraham, Gal Amram, "On the Mailbox
   Problem", arXiv:1307.5619, https://arxiv.org/abs/1307.5619. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_5619.Correctness

/-!
# Figure `FIG` Counterexample and Non-Degenerate Concurrent Non-Vacuity Witnesses

Formalizes the counterexample of Figure `FIG` (`Section 2`, `main.tex:696–787`) showing that
replacing the long-`check` return condition `tp ≠ th ∧ fp = tp` with the weaker `tp ≠ th` breaks
linearizability on a concrete 33-step concurrent execution `D₁, C₁, D₂(1–2), R₁, C₂, R₂, D₂(3–6),
C₃`. Also shows that the exact same 33-step trace on the unmodified 6/4 algorithm returns `false`
for `C₃`, ending in a quiescent state and yielding concrete non-degenerate concurrent witnesses for
`MailboxRun ℕ` and `TarskianExecution`.

## Main definitions

* `buggyMailboxStep`, `buggyMailboxLTS`: modified transition system where long `check` tests only
  `tp ≠ th`.
* `figActions`: the 33-step action sequence of Figure `FIG`.
* `FigOp`, `figOpLt`, `figOpKind`, `figBuggyCheckVal`: the 7 high-level operations of Figure `FIG`
  with exact real-time interval order.
* `witnessRun`, `witnessTarskian`: concrete non-degenerate concurrent `MailboxRun ℕ` and
  `TarskianExecution` constructed from the 33-step trace on the unmodified 6/4 algorithm.

## Main results

* `fig_buggy_c3_positive`: on the buggy variant, `C₃` returns `true` (`pcH = .remDeq`).
* `fig_counterexample_not_linearizable`: no strict total order extending the real-time order of
  Figure `FIG` satisfies the core linear mailbox specification (Figure `FL`, item 3 fails at `C₃`).
* `fig_correct_c3_negative`: on the unmodified 6/4 algorithm, `C₃` returns `false`
  (`pcH = .checkReadFh`).
* `witnessRun_nondegenerate`: `witnessRun` simultaneously contains 2 `deliver`s, 2 `remove`s, a
  positive long `check`, a positive short `check`, a negative long `check`, and overlapping
  concurrent postman/homeowner operations.
-/

public section

namespace Papers.arxiv_1307_5619

/-! ### Generic deterministic trace builder for `Cslib.LTS.Execution` -/

/-- Execute a deterministic partial transition function along a finite list of actions, returning
`some (sEnd, stateList)` when every step succeeds. -/
@[expose]
def runDetTrace {S A : Type*} (step : S → A → Option S) :
    S → List A → Option (S × List S)
  | s, [] => some (s, [s])
  | s, a :: as =>
    match step s a with
    | none => none
    | some s' =>
      match runDetTrace step s' as with
      | none => none
      | some (sEnd, sl) => some (sEnd, s :: sl)

/-- Soundness of `runDetTrace`: any `some (sEnd, sl)` output yields a `Cslib.LTS.Execution`. -/
theorem execution_of_runDetTrace {S A : Type*} (step : S → A → Option S)
    {s sEnd : S} {μs : List A} {sl : List S}
    (h : runDetTrace step s μs = some (sEnd, sl)) :
    (Cslib.LTS.mk (fun x a y ↦ step x a = some y)).Execution s μs sEnd sl := by
  induction μs generalizing s sl with
  | nil =>
    simp only [runDetTrace, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .refl s
  | cons a as ih =>
    simp only [runDetTrace] at h
    cases hs : step s a with
    | none => simp only [hs] at h; cases h
    | some s' =>
      simp only [hs] at h
      cases hr : runDetTrace step s' as with
      | none => simp only [hr] at h; cases h
      | some p =>
        rcases p with ⟨e', sl'⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .stepL hs (ih hr)

/-! ### Figure `FIG` buggy algorithm (`tp ≠ th` without `fp = tp`) -/

/-- Buggy single-step transition function (`Section 2`, `main.tex:696–714`): identical to
`mailboxStep`, except that line 5 of long `check` (`hCheckReadFp`) omits the condition
`fp = tp` and tests only `tp ≠ th`. -/
@[expose]
def buggyMailboxStep {Letter : Type*} (s : MailboxState Letter) :
    MailboxAction Letter → Option (MailboxState Letter)
  | .hCheckReadFp =>
    if s.pcH = .checkReadFp then
      let res := decide (s.localTp ≠ s.localTh)
      some { s with
        localFp := s.regFp
        pcH := if res then .remDeq else .checkReadFh }
    else none
  | a => mailboxStep s a

/-- `Cslib.LTS` for the buggy variant where long `check` tests only `tp ≠ th`. -/
@[expose]
def buggyMailboxLTS (Letter : Type*) :
    Cslib.LTS (MailboxState Letter) (MailboxAction Letter) where
  Tr s a s' := buggyMailboxStep s a = some s'

/-- The exact 33-step concurrent action schedule of Figure `FIG` (`main.tex:699–714`):
`D₁ (0..5)`, `C₁ (6..9)`, `D₂(1–2) (10..11)`, `R₁ (12..17)`, `C₂ (18)`, `R₂ (19..24)`,
`D₂(3–6) (25..28)`, `C₃ (29..32)`. -/
@[expose]
def figActions : List (MailboxAction ℕ) :=
  [ -- D₁ (steps 0..5)
    .pEnq 0, .pWriteDn, .pReadTh, .pWriteTp, .pReadRn, .pWriteFp,
    -- C₁ (steps 6..9, long positive)
    .hCheckReadFh, .hCheckReadTh, .hCheckReadTp, .hCheckReadFp,
    -- D₂ lines 1–2 (steps 10..11)
    .pEnq 1, .pWriteDn,
    -- R₁ (steps 12..17, positive)
    .hRemDeq, .hRemWriteRn, .hRemReadTp, .hRemWriteTh, .hRemReadDn, .hRemWriteFh,
    -- C₂ (step 18, short positive)
    .hCheckReadFh,
    -- R₂ (steps 19..24, negative)
    .hRemDeq, .hRemWriteRn, .hRemReadTp, .hRemWriteTh, .hRemReadDn, .hRemWriteFh,
    -- D₂ lines 3–6 (steps 25..28, negative, writes F_P := 2)
    .pReadTh, .pWriteTp, .pReadRn, .pWriteFp,
    -- C₃ (steps 29..32: positive on buggy variant, negative on correct algorithm)
    .hCheckReadFh, .hCheckReadTh, .hCheckReadTp, .hCheckReadFp ]

/-- Helper to extract the state list and final state of `runDetTrace` when it succeeds. -/
@[expose]
def figBuggyTrace : Option (MailboxState ℕ × List (MailboxState ℕ)) :=
  runDetTrace buggyMailboxStep MailboxState.init figActions

/-- Final state of the 33-step Figure `FIG` trace on the buggy variant. -/
@[expose]
def figBuggyEnd : MailboxState ℕ :=
  (figBuggyTrace.get (by rfl)).1

/-- State list of the 33-step Figure `FIG` trace on the buggy variant. -/
@[expose]
def figBuggyStates : List (MailboxState ℕ) :=
  (figBuggyTrace.get (by rfl)).2

/-- The 33-step Figure `FIG` trace is a valid `Cslib.LTS.Execution` of `buggyMailboxLTS ℕ`. -/
theorem figBuggyExecution :
    (buggyMailboxLTS ℕ).Execution MailboxState.init figActions figBuggyEnd figBuggyStates := by
  have h : runDetTrace buggyMailboxStep MailboxState.init figActions =
      some (figBuggyEnd, figBuggyStates) := by rfl
  exact execution_of_runDetTrace buggyMailboxStep h

/-- On the buggy variant (`tp ≠ th` only), the final check `C₃` erroneously returns `true`
(`pcH = .remDeq`), even though `regTp = 0`, `regTh = 1`, `regFp = 2`, and `queue = []`. -/
theorem fig_buggy_c3_positive :
    figBuggyEnd.pcH = .remDeq ∧ figBuggyEnd.regTp = 0 ∧ figBuggyEnd.regTh = 1 ∧
    figBuggyEnd.regFp = fpEmpty ∧ figBuggyEnd.queue = [] := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-! ### High-level impossibility of linearizing Figure `FIG` -/

/-- The 7 high-level operations occurring in Figure `FIG` (`main.tex:699–787`). -/
inductive FigOp where
  /-- First delivery `D₁` (`[0, 5]`). -/ | D1
  /-- First check `C₁` (`[6, 9]`, positive). -/ | C1
  /-- Second delivery `D₂` (`[10, 28]`). -/ | D2
  /-- First removal `R₁` (`[12, 17]`). -/ | R1
  /-- Second check `C₂` (`[18, 18]`, short positive). -/ | C2
  /-- Second removal `R₂` (`[19, 24]`). -/ | R2
  /-- Third check `C₃` (`[29, 32]`, erroneously positive under buggy `check`). -/ | C3
  deriving DecidableEq, Repr

/-- Start step index of each operation in `figActions`. -/
@[expose]
def FigOp.start : FigOp → ℕ
  | .D1 => 0
  | .C1 => 6
  | .D2 => 10
  | .R1 => 12
  | .C2 => 18
  | .R2 => 19
  | .C3 => 29

/-- End step index of each operation in `figActions`. -/
@[expose]
def FigOp.endTime : FigOp → ℕ
  | .D1 => 5
  | .C1 => 9
  | .D2 => 28
  | .R1 => 17
  | .C2 => 18
  | .R2 => 24
  | .C3 => 32

/-- Real-time precedence `<` on Figure `FIG` operations (`End(X) < Begin(Y)`). -/
@[expose]
def figOpLt (x y : FigOp) : Prop :=
  x.endTime < y.start

/-- Operation kind for each Figure `FIG` operation. -/
@[expose]
def figOpKind : FigOp → OpKind
  | .D1 | .D2 => .deliver
  | .C1 | .C2 | .C3 => .check
  | .R1 | .R2 => .remove

/-- Return values of `check` operations in the buggy Figure `FIG` trace (`C₁, C₂, C₃` all `true`,
matching `figBuggyStates`). -/
@[expose]
def figBuggyCheckVal : FigOp → Bool
  | .C1 | .C2 | .C3 => true
  | _ => false

/-- The high-level `figBuggyCheckVal` agrees with the actual buggy LTS execution at `C₁, C₂, C₃`. -/
theorem figBuggyCheckVal_matches_trace :
    (figBuggyStates[FigOp.C1.endTime + 1]'(by decide)).pcH = .remDeq ∧
    (figBuggyStates[FigOp.C2.endTime + 1]'(by decide)).pcH = .remDeq ∧
    (figBuggyStates[FigOp.C3.endTime + 1]'(by decide)).pcH = .remDeq := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- **Figure `FIG` Impossibility Theorem** (`main.tex:696–787`): no strict total order `prec`
extending the real-time order `figOpLt` of the buggy execution satisfies the core linear mailbox
specification (Figure `FL`, item 3 fails at `C₃` since `2` removals precede `C₃` and at most `2`
deliveries exist in the entire run). -/
theorem fig_counterexample_not_linearizable :
    ¬ ∃ prec : FigOp → FigOp → Prop,
      (∀ x y : FigOp, figOpLt x y → prec x y) ∧
      SatisfiesCoreLinearMailbox figOpKind figBuggyCheckVal prec := by
  rintro ⟨prec, hext, hspec⟩
  have hC3 := (hspec.check_val_iff .C3 rfl).1 rfl
  have hR1 : prec .R1 .C3 := hext .R1 .C3 (by unfold figOpLt; decide)
  have hR2 : prec .R2 .C3 := hext .R2 .C3 (by unfold figOpLt; decide)
  have hrem_ge : 2 ≤ remNum prec figOpKind .C3 := by
    rw [remNum_eq_ncard]
    have hsub : ({FigOp.R1, FigOp.R2} : Set FigOp) ⊆
        {R : FigOp | figOpKind R = .remove ∧ prec R .C3} := by
      rintro x (rfl | rfl)
      · exact ⟨rfl, hR1⟩
      · exact ⟨rfl, hR2⟩
    have hfin : {R : FigOp | figOpKind R = .remove ∧ prec R .C3}.Finite :=
      (hspec.prec_pred_finite .C3).subset (fun _ h ↦ h.2)
    have hle := Set.ncard_le_ncard hsub hfin
    have hpair : ({FigOp.R1, FigOp.R2} : Set FigOp).ncard = 2 := by
      rw [Set.ncard_pair (by decide : FigOp.R1 ≠ FigOp.R2)]
    omega
  have hdel_le : delNum prec figOpKind .C3 ≤ 2 := by
    rw [delNum_eq_ncard]
    have hsub : {D : FigOp | figOpKind D = .deliver ∧ prec D .C3} ⊆
        ({FigOp.D1, FigOp.D2} : Set FigOp) := by
      intro x hx
      cases x with
      | D1 => exact Or.inl rfl
      | D2 => exact Or.inr rfl
      | C1 | C2 | C3 | R1 | R2 => simp [figOpKind] at hx
    have hfin : ({FigOp.D1, FigOp.D2} : Set FigOp).Finite :=
      (Set.finite_singleton _).insert _
    have hle := Set.ncard_le_ncard hsub hfin
    have hpair : ({FigOp.D1, FigOp.D2} : Set FigOp).ncard = 2 := by
      rw [Set.ncard_pair (by decide : FigOp.D1 ≠ FigOp.D2)]
    omega
  omega

/-! ### Correct 6/4 Algorithm on the Same 33-Step Trace & Non-Degenerate Concurrent Witness -/

/-- Result of running the unmodified 6/4 algorithm `mailboxStep` on `figActions`. -/
@[expose]
def figCorrectTrace : Option (MailboxState ℕ × List (MailboxState ℕ)) :=
  runDetTrace mailboxStep MailboxState.init figActions

/-- Final state of the 33-step trace on the unmodified 6/4 algorithm. -/
@[expose]
def figCorrectEnd : MailboxState ℕ :=
  (figCorrectTrace.get (by rfl)).1

/-- State list of the 33-step trace on the unmodified 6/4 algorithm. -/
@[expose]
def figCorrectStates : List (MailboxState ℕ) :=
  (figCorrectTrace.get (by rfl)).2

/-- The 33-step trace is a valid `Cslib.LTS.Execution` of the unmodified 6/4 algorithm
`mailboxLTS ℕ`. -/
theorem figCorrectExecution :
    (mailboxLTS ℕ).Execution MailboxState.init figActions figCorrectEnd figCorrectStates := by
  have h : runDetTrace mailboxStep MailboxState.init figActions =
      some (figCorrectEnd, figCorrectStates) := by rfl
  exact execution_of_runDetTrace mailboxStep h

/-- On the unmodified 6/4 algorithm, `C₃` observes `F_P = 2 ≠ colorToFp 0` and correctly returns
`false` (`pcH = .checkReadFh`), leaving the system in a quiescent state. -/
theorem fig_correct_c3_negative :
    figCorrectEnd.pcH = .checkReadFh ∧ figCorrectEnd.pcP = .enq ∧
    figCorrectEnd.regFp = fpEmpty ∧ figCorrectEnd.queue = [] := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- Quiescence of the final state `figCorrectEnd` of the 33-step trace on the 6/4 algorithm. -/
theorem figCorrectEnd_quiescent : figCorrectEnd.IsQuiescent :=
  ⟨by rfl, Or.inl (by rfl)⟩

/-- Concrete non-degenerate concurrent `MailboxRun ℕ` obtained from the 33-step trace
`D₁, C₁, D₂(1–2), R₁, C₂, R₂, D₂(3–6), C₃` on the unmodified 6/4 algorithm. -/
def witnessRun : MailboxRun ℕ :=
  MailboxRun.ofFiniteExecution figCorrectExecution figCorrectEnd_quiescent

/-- Concrete non-degenerate `TarskianExecution` instantiated from `witnessRun`. -/
noncomputable def witnessTarskian : TarskianExecution (MailboxRun.RunOp witnessRun) :=
  witnessRun.toTarskianExecution

/-- Length of `figActions` is `33`. -/
private theorem figActions_len : figActions.length = 33 := by rfl

/-- Length of `figCorrectStates` is `34`. -/
private theorem figCorrectStates_len : figCorrectStates.length = 34 := by rfl

/-- Helper: `witnessRun.states t = figCorrectStates[t]` for `t < 34`. -/
private theorem witnessRun_states {t : ℕ} (ht : t < 34) :
    witnessRun.states t = figCorrectStates[t]'(figCorrectStates_len ▸ ht) :=
  MailboxRun.ofFiniteExecution_states figCorrectExecution figCorrectEnd_quiescent
    (figCorrectStates_len ▸ ht)

/-- Helper: `witnessRun.actions t = figActions[t]` for `t < 33`. -/
private theorem witnessRun_actions {t : ℕ} (ht : t < 33) :
    witnessRun.actions t = figActions[t]'(figActions_len ▸ ht) :=
  MailboxRun.ofFiniteExecution_actions figCorrectExecution figCorrectEnd_quiescent
    (figActions_len ▸ ht)

/-- Helper: `witnessRun.active t` for every `t < 33`. -/
private theorem witnessRun_active {t : ℕ} (ht : t < 33) : witnessRun.active t := by
  rw [MailboxRun.active_iff, witnessRun, MailboxRun.ofFiniteExecution_len, figActions_len]
  exact_mod_cast ht

/-- Joint non-vacuity and non-degeneracy witness for `MailboxRun`, `TarskianExecution`, and
`SatisfiesLinearMailbox`: `witnessRun` simultaneously contains two `deliver` operations, two
`remove` operations, a positive long `check`, a positive short `check`, a negative long `check`,
and genuinely concurrent overlapping operations (`D₂` overlaps `R₁`, `C₂`, and `R₂`), and admits
a full Figure `FL` linearization. -/
theorem witnessRun_nondegenerate :
    ∃ D₁ C₁ D₂ R₁ C₂ R₂ C₃ : MailboxRun.RunOp witnessRun,
      D₁.kind = .deliver ∧ D₂.kind = .deliver ∧ D₁ ≠ D₂ ∧
      R₁.kind = .remove ∧ R₂.kind = .remove ∧ R₁ ≠ R₂ ∧
      C₁.kind = .check ∧ C₁.isLongCheck witnessRun ∧ witnessRun.checkVal C₁ = true ∧
      C₂.kind = .check ∧ C₂.isShortCheck witnessRun ∧ witnessRun.checkVal C₂ = true ∧
      C₃.kind = .check ∧ C₃.isLongCheck witnessRun ∧ witnessRun.checkVal C₃ = false ∧
      -- Genuine concurrency: `D₂` overlaps `R₁`, `C₂`, and `R₂`.
      (¬ witnessRun.opLt D₂ R₁ ∧ ¬ witnessRun.opLt R₁ D₂) ∧
      (¬ witnessRun.opLt D₂ C₂ ∧ ¬ witnessRun.opLt C₂ D₂) ∧
      (¬ witnessRun.opLt D₂ R₂ ∧ ¬ witnessRun.opLt R₂ D₂) ∧
      -- Queue non-emptiness and exact FIFO letters on `R₁` and `R₂`.
      witnessRun.opRemLetter R₁ = some 0 ∧
      witnessRun.opRemLetter R₂ = some 1 := by
  have hact_eq : ∀ (t : ℕ) (ht : t < 33) (a : MailboxAction ℕ),
      figActions[t]'(figActions_len ▸ ht) = a →
      witnessRun.actions t = a := fun t ht _ h ↦ (witnessRun_actions ht).trans h
  have hD1_act : witnessRun.actions 0 = .pEnq 0 := hact_eq 0 (by omega) _ rfl
  have hC1_act : witnessRun.actions 6 = .hCheckReadFh := hact_eq 6 (by omega) _ rfl
  have hD2_act : witnessRun.actions 10 = .pEnq 1 := hact_eq 10 (by omega) _ rfl
  have hR1_act : witnessRun.actions 12 = .hRemDeq := hact_eq 12 (by omega) _ rfl
  have hC2_act : witnessRun.actions 18 = .hCheckReadFh := hact_eq 18 (by omega) _ rfl
  have hR2_act : witnessRun.actions 19 = .hRemDeq := hact_eq 19 (by omega) _ rfl
  have hC3_act : witnessRun.actions 29 = .hCheckReadFh := hact_eq 29 (by omega) _ rfl
  let D₁ : MailboxRun.RunOp witnessRun :=
    ⟨0, ⟨witnessRun_active (by omega), Or.inl (witnessRun.isPEnq_of_eq hD1_act)⟩⟩
  let C₁ : MailboxRun.RunOp witnessRun :=
    ⟨6, ⟨witnessRun_active (by omega), Or.inr (Or.inl hC1_act)⟩⟩
  let D₂ : MailboxRun.RunOp witnessRun :=
    ⟨10, ⟨witnessRun_active (by omega), Or.inl (witnessRun.isPEnq_of_eq hD2_act)⟩⟩
  let R₁ : MailboxRun.RunOp witnessRun :=
    ⟨12, ⟨witnessRun_active (by omega), Or.inr (Or.inr hR1_act)⟩⟩
  let C₂ : MailboxRun.RunOp witnessRun :=
    ⟨18, ⟨witnessRun_active (by omega), Or.inr (Or.inl hC2_act)⟩⟩
  let R₂ : MailboxRun.RunOp witnessRun :=
    ⟨19, ⟨witnessRun_active (by omega), Or.inr (Or.inr hR2_act)⟩⟩
  let C₃ : MailboxRun.RunOp witnessRun :=
    ⟨29, ⟨witnessRun_active (by omega), Or.inr (Or.inl hC3_act)⟩⟩
  have hD1k : D₁.kind = .deliver :=
    (D₁.kind_deliver_iff witnessRun).2 (witnessRun.isPEnq_of_eq hD1_act)
  have hC1k : C₁.kind = .check := (C₁.kind_check_iff witnessRun).2 hC1_act
  have hD2k : D₂.kind = .deliver :=
    (D₂.kind_deliver_iff witnessRun).2 (witnessRun.isPEnq_of_eq hD2_act)
  have hR1k : R₁.kind = .remove := (R₁.kind_remove_iff witnessRun).2 hR1_act
  have hC2k : C₂.kind = .check := (C₂.kind_check_iff witnessRun).2 hC2_act
  have hR2k : R₂.kind = .remove := (R₂.kind_remove_iff witnessRun).2 hR2_act
  have hC3k : C₃.kind = .check := (C₃.kind_check_iff witnessRun).2 hC3_act
  have hC1_fh : (witnessRun.states C₁.start).regFh = false := by
    change (witnessRun.states 6).regFh = false; rw [witnessRun_states (by omega)]; rfl
  have hC2_fh : (witnessRun.states C₂.start).regFh = true := by
    change (witnessRun.states 18).regFh = true; rw [witnessRun_states (by omega)]; rfl
  have hC3_fh : (witnessRun.states C₃.start).regFh = false := by
    change (witnessRun.states 29).regFh = false; rw [witnessRun_states (by omega)]; rfl
  -- Concrete operation tuples giving exact step timestamps via tuple uniqueness.
  let tC1 : MailboxRun.LongCheckTuple witnessRun :=
    ⟨6, 7, 8, 9, witnessRun_active (by omega), by omega, by omega, by omega,
      hC1_act, hC1_fh, hact_eq 7 (by omega) _ rfl, hact_eq 8 (by omega) _ rfl,
      hact_eq 9 (by omega) _ rfl, fun k hk1 hk2 _ ↦ by omega⟩
  have huC1 := witnessRun.longCheckTuple_unique (C₁.longCheckTuple_r0 witnessRun hC1k hC1_fh)
    (C₂ := tC1)
  have hC1_end : C₁.endTime witnessRun = 9 := by
    rw [C₁.endTime_longCheck witnessRun hC1k hC1_fh]; exact huC1.2.2
  have hnot_post : ∀ t (ht : t < 33),
      (figActions[t]'(figActions_len ▸ ht)).isPostman = false →
      ¬ witnessRun.isPostmanStep t := fun t ht hf hp ↦ by
    rw [MailboxRun.isPostmanStep_iff, witnessRun_actions ht, hf] at hp; cases hp
  let tD2 : MailboxRun.DeliverTuple witnessRun :=
    ⟨10, 1, 11, 25, 26, 27, 28, witnessRun_active (by omega),
      by omega, by omega, by omega, by omega, by omega,
      hD2_act, hact_eq 11 (by omega) _ rfl, hact_eq 25 (by omega) _ rfl,
      hact_eq 26 (by omega) _ rfl, hact_eq 27 (by omega) _ rfl, hact_eq 28 (by omega) _ rfl,
      fun k hk1 hk2 hp ↦ by
        have hk_cases : k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
            k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
            k = 25 ∨ k = 26 ∨ k = 27 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hnot_post 12 (by omega) rfl hp).elim
        · exact (hnot_post 13 (by omega) rfl hp).elim
        · exact (hnot_post 14 (by omega) rfl hp).elim
        · exact (hnot_post 15 (by omega) rfl hp).elim
        · exact (hnot_post 16 (by omega) rfl hp).elim
        · exact (hnot_post 17 (by omega) rfl hp).elim
        · exact (hnot_post 18 (by omega) rfl hp).elim
        · exact (hnot_post 19 (by omega) rfl hp).elim
        · exact (hnot_post 20 (by omega) rfl hp).elim
        · exact (hnot_post 21 (by omega) rfl hp).elim
        · exact (hnot_post 22 (by omega) rfl hp).elim
        · exact (hnot_post 23 (by omega) rfl hp).elim
        · exact (hnot_post 24 (by omega) rfl hp).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))⟩
  have hD2_end : D₂.endTime witnessRun = 28 := by
    rw [D₂.endTime_deliver witnessRun hD2k]
    exact (witnessRun.deliverTuple_unique (D₂.deliverTuple_enq witnessRun hD2k)
      (D₂ := tD2)).2.2.2.2.1
  let tR1 : MailboxRun.RemoveTuple witnessRun :=
    ⟨12, 13, 14, 15, 16, 17, witnessRun_active (by omega),
      by omega, by omega, by omega, by omega, by omega,
      hR1_act, hact_eq 13 (by omega) _ rfl, hact_eq 14 (by omega) _ rfl,
      hact_eq 15 (by omega) _ rfl, hact_eq 16 (by omega) _ rfl, hact_eq 17 (by omega) _ rfl,
      fun k hk1 hk2 _ ↦ by omega⟩
  have hR1_end : R₁.endTime witnessRun = 17 := by
    rw [R₁.endTime_remove witnessRun hR1k]
    exact (witnessRun.removeTuple_unique (R₁.removeTuple_deq witnessRun hR1k) (R₂ := tR1)).2.2.2.2
  have hC2_end : C₂.endTime witnessRun = 18 :=
    C₂.endTime_shortCheck witnessRun hC2k hC2_fh
  let tR2 : MailboxRun.RemoveTuple witnessRun :=
    ⟨19, 20, 21, 22, 23, 24, witnessRun_active (by omega),
      by omega, by omega, by omega, by omega, by omega,
      hR2_act, hact_eq 20 (by omega) _ rfl, hact_eq 21 (by omega) _ rfl,
      hact_eq 22 (by omega) _ rfl, hact_eq 23 (by omega) _ rfl, hact_eq 24 (by omega) _ rfl,
      fun k hk1 hk2 _ ↦ by omega⟩
  have hR2_end : R₂.endTime witnessRun = 24 := by
    rw [R₂.endTime_remove witnessRun hR2k]
    exact (witnessRun.removeTuple_unique (R₂.removeTuple_deq witnessRun hR2k) (R₂ := tR2)).2.2.2.2
  let tC3 : MailboxRun.LongCheckTuple witnessRun :=
    ⟨29, 30, 31, 32, witnessRun_active (by omega), by omega, by omega, by omega,
      hC3_act, hC3_fh, hact_eq 30 (by omega) _ rfl, hact_eq 31 (by omega) _ rfl,
      hact_eq 32 (by omega) _ rfl, fun k hk1 hk2 _ ↦ by omega⟩
  have huC3 := witnessRun.longCheckTuple_unique (C₃.longCheckTuple_r0 witnessRun hC3k hC3_fh)
    (C₂ := tC3)
  refine ⟨D₁, C₁, D₂, R₁, C₂, R₂, C₃,
    hD1k, hD2k, fun h ↦ by
      have hst := congrArg MailboxRun.RunOp.start h; change 0 = 10 at hst; omega,
    hR1k, hR2k, fun h ↦ by
      have hst := congrArg MailboxRun.RunOp.start h; change 12 = 19 at hst; omega,
    hC1k, ⟨hC1k, hC1_fh⟩, ?_,
    hC2k, ⟨hC2k, hC2_fh⟩, witnessRun.checkVal_short hC2k hC2_fh,
    hC3k, ⟨hC3k, hC3_fh⟩, ?_,
    ⟨by rw [MailboxRun.opLt_iff, hD2_end]; change ¬ 28 < 12; omega,
     by rw [MailboxRun.opLt_iff, hR1_end]; change ¬ 17 < 10; omega⟩,
    ⟨by rw [MailboxRun.opLt_iff, hD2_end]; change ¬ 28 < 18; omega,
     by rw [MailboxRun.opLt_iff, hC2_end]; change ¬ 18 < 10; omega⟩,
    ⟨by rw [MailboxRun.opLt_iff, hD2_end]; change ¬ 28 < 19; omega,
     by rw [MailboxRun.opLt_iff, hR2_end]; change ¬ 24 < 10; omega⟩,
    ?_, ?_⟩
  · rw [witnessRun.checkVal_long_iff hC1k hC1_fh, huC1.1, huC1.2.1, huC1.2.2]
    change (witnessRun.states 8).regTp ≠ (witnessRun.states 7).regTh ∧
      (witnessRun.states 9).regFp = colorToFp (witnessRun.states 8).regTp
    rw [witnessRun_states (by omega), witnessRun_states (by omega), witnessRun_states (by omega)]
    exact ⟨fun h ↦ by have hv := congrArg Fin.val h; change 1 = 0 at hv; omega, by rfl⟩
  · refine Bool.eq_false_iff.2 (fun htrue ↦ ?_)
    have hcond := (witnessRun.checkVal_long_iff hC3k hC3_fh).1 htrue
    rw [huC3.1, huC3.2.1, huC3.2.2] at hcond
    have hfp : (witnessRun.states 32).regFp = colorToFp (witnessRun.states 31).regTp := hcond.2
    rw [witnessRun_states (by omega), witnessRun_states (by omega)] at hfp
    have hv := congrArg Fin.val hfp; change 2 = 0 at hv; omega
  · rw [witnessRun.opRemLetter_of_remove hR1k]
    change (witnessRun.states 12).queue.head? = some 0
    rw [witnessRun_states (by omega)]; rfl
  · rw [witnessRun.opRemLetter_of_remove hR2k]
    change (witnessRun.states 19).queue.head? = some 1
    rw [witnessRun_states (by omega)]; rfl

end Papers.arxiv_1307_5619
