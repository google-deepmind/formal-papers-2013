module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Abraham, Gal Amram, "On the Mailbox
   Problem", arXiv:1307.5619, https://arxiv.org/abs/1307.5619. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Execution
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-!
# The 6/4 Mailbox Algorithm as a Labelled Transition System

Formalizes the concrete 6/4 Mailbox Algorithm of Section 2 (Figure `table`, Figure `fig:alg84`,
`main.tex:456–620`) and its state/step/run semantics (Section 4, `main.tex:1246–1265`) using
`Cslib.LTS`, `Cslib.LTS.Execution`, and `Cslib.LTS.OmegaExecution`.

## Main definitions

* `PostmanFlag`, `HomeownerFlag`: bounded flag register value domains of sizes `6` and `4`.
* `flipColor`, `colorToFp`, `fpEmpty`: `{0, 1}` color negation `1 - t` and `{0, 1, 2}` embedding.
* `PostmanPC`, `HomeownerPC`, `MailboxState`, `MailboxAction`: concrete registers, FIFO queue,
  local variables, program counters, and atomic read/write/queue instructions.
* `mailboxStep`, `mailboxLTS`: deterministic transition function and `Cslib.LTS` instance.
* `MailboxRun`: unified finite (`len : ℕ`) and infinite (`len = ⊤`) runs in which every invoked
  operation completes within the run, with constructors `ofFiniteExecution` and `ofOmegaExecution`.

## Main results

* `card_postmanFlag`, `card_homeownerFlag`: exact flag sizes `6` and `4` (`10` total).
* `checkStep_access_restriction`: `check` steps neither modify shared state/persistent variables
  nor depend on unbounded registers (`D_num`, `R_num`, `Q`) or persistent local variables.
* `deliver_waitFree`, `check_waitFree`, `remove_waitFree`: bounded wait-freedom (`6`, `≤ 4`, `6`
  atomic steps respectively, regardless of the other process's steps).
* `extend_to_quiescent`: any reachable state extends in `≤ 10` steps to a quiescent state.
-/

public section

namespace Papers.arxiv_1307_5619

open Cslib

/-! ### Bounded flag domains and color operations (Figure `table`) -/

/-- The combined bounded flag register `(T_P, F_P)` of the postman (`{0, 1} × {0, 1, 2}`). -/
abbrev PostmanFlag : Type := Fin 2 × Fin 3

/-- The combined bounded flag register `(T_H, F_H)` of the homeowner (`{0, 1} × Bool`). -/
abbrev HomeownerFlag : Type := Fin 2 × Bool

/-- The postman flag carries exactly `6` values (`main.tex:461–462`). -/
theorem card_postmanFlag : Fintype.card PostmanFlag = 6 := by decide

/-- The homeowner flag carries exactly `4` values (`main.tex:462–463`). -/
theorem card_homeownerFlag : Fintype.card HomeownerFlag = 4 := by decide

/-- Color negation `1 - t` on `{0, 1}` (`Fin 2`). -/
@[expose]
def flipColor (c : Fin 2) : Fin 2 := ⟨1 - c.val, by omega⟩

@[simp]
theorem flipColor_zero : flipColor 0 = 1 := rfl

@[simp]
theorem flipColor_one : flipColor 1 = 0 := rfl

/-- `flipColor` is an involution: `1 - (1 - c) = c`. -/
@[simp]
theorem flipColor_flipColor (c : Fin 2) : flipColor (flipColor c) = c := by
  exact Fin.ext (by dsimp only [flipColor]; omega)

/-- `flipColor c` is always distinct from `c`. -/
theorem flipColor_ne (c : Fin 2) : flipColor c ≠ c := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [flipColor] at hv
  omega

/-- `flipColor` is injective. -/
theorem flipColor_injective : Function.Injective flipColor := by
  intro a b h
  have := congrArg flipColor h
  simpa using this

/-- Embedding of a color `c ∈ {0, 1}` into `F_P`'s domain `{0, 1, 2}` (`Fin 3`). -/
@[expose]
def colorToFp (c : Fin 2) : Fin 3 := ⟨c.val, by omega⟩

/-- The empty-mailbox marker `2 ∈ {0, 1, 2}` written to `F_P` (`main.tex:547`). -/
@[expose]
def fpEmpty : Fin 3 := ⟨2, by omega⟩

/-- `colorToFp c` is never equal to `fpEmpty = 2`. -/
theorem colorToFp_ne_fpEmpty (c : Fin 2) : colorToFp c ≠ fpEmpty := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [colorToFp, fpEmpty] at hv
  omega

/-- `colorToFp` is injective. -/
theorem colorToFp_injective : Function.Injective colorToFp := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [colorToFp] at hv
  exact Fin.ext hv

/-! ### Program counters, state, actions, and transition system (Figure `fig:alg84`) -/

/-- Program counter of the postman executing `deliver(letter)` lines 1–6 (`Figure fig:alg84`). -/
inductive PostmanPC where
  /-- Line 1: enqueue `letter` into `Q` (`enq`). -/
  | enq
  /-- Line 2: `dn := dn + 1; D_num := dn` (`w1`). -/
  | writeDn
  /-- Line 3: `t := T_H` (`r1`). -/
  | readTh
  /-- Line 4: `T_P := 1 - t` (`w2`). -/
  | writeTp
  /-- Line 5: `rn := R_num` (`r2`). -/
  | readRn
  /-- Line 6: `if rn < dn then F_P := 1 - t else F_P := 2` (`w3`). -/
  | writeFp
  deriving DecidableEq, Repr

/-- Program counter of the homeowner executing the loop Eq. `(FF)` of `check()` (lines 1–5) and
`remove()` (lines 1–6) (`Figure fig:alg84`). -/
inductive HomeownerPC where
  /-- `check` line 1: `fh := F_H; if fh return true` (`r0`). -/
  | checkReadFh
  /-- `check` line 2: `th := T_H` (`r1`). -/
  | checkReadTh
  /-- `check` line 3: `tp := T_P` (`r2`). -/
  | checkReadTp
  /-- `check` lines 4–5: `fp := F_P; return (tp ≠ th ∧ fp = tp)` (`r3`). -/
  | checkReadFp
  /-- `remove` line 1: dequeue one letter from `Q` (`deq`). -/
  | remDeq
  /-- `remove` line 2: `rn := rn + 1; R_num := rn` (`w1`). -/
  | remWriteRn
  /-- `remove` line 3: `t := T_P` (`r1`). -/
  | remReadTp
  /-- `remove` line 4: `T_H := t` (`w2`). -/
  | remWriteTh
  /-- `remove` line 5: `dn := D_num` (`r2`). -/
  | remReadDn
  /-- `remove` line 6: `F_H := (rn < dn)` (`w3`). -/
  | remWriteFh
  deriving DecidableEq, Repr

/-- Concrete state of the 6/4 Mailbox Algorithm (`Figure table`, `main.tex:469–520, 1248–1251`). -/
@[ext]
structure MailboxState (Letter : Type*) where
  /-- Shared postman register `D_num` (unbounded `ℕ`, initially `0`). -/
  regDn : ℕ
  /-- Shared postman flag component `T_P` (`{0, 1}`, initially `0`). -/
  regTp : Fin 2
  /-- Shared postman flag component `F_P` (`{0, 1, 2}`, initially `2`). -/
  regFp : Fin 3
  /-- Shared homeowner register `R_num` (unbounded `ℕ`, initially `0`). -/
  regRn : ℕ
  /-- Shared homeowner flag component `T_H` (`{0, 1}`, initially `0`). -/
  regTh : Fin 2
  /-- Shared homeowner flag component `F_H` (`Bool`, initially `false`). -/
  regFh : Bool
  /-- Shared FIFO mailbox queue `Q` (initially empty). -/
  queue : List Letter
  /-- Postman program counter (initially `.enq`). -/
  pcP : PostmanPC
  /-- Postman persistent local variable `dn` (initially `0`). -/
  localDnP : ℕ
  /-- Postman transient local variable `rn` (used inside `deliver`). -/
  localRnP : ℕ
  /-- Postman transient local variable `t` (used inside `deliver`). -/
  localTP : Fin 2
  /-- Homeowner program counter (initially `.checkReadFh`). -/
  pcH : HomeownerPC
  /-- Homeowner transient local variable `fh` (used inside `check`). -/
  localFh : Bool
  /-- Homeowner transient local variable `th` (used inside `check`). -/
  localTh : Fin 2
  /-- Homeowner transient local variable `tp` (used inside `check`). -/
  localTp : Fin 2
  /-- Homeowner transient local variable `fp` (used inside `check`). -/
  localFp : Fin 3
  /-- Homeowner persistent local variable `rn` (initially `0`, used only in `remove`). -/
  localRnH : ℕ
  /-- Homeowner transient local variable `dn` (used inside `remove`). -/
  localDnH : ℕ
  /-- Homeowner transient local variable `t` (used inside `remove`). -/
  localTH : Fin 2
  deriving DecidableEq

/-- Initial state of the 6/4 Mailbox Algorithm (`Figure table`, `main.tex:469–520`). -/
@[expose]
def MailboxState.init {Letter : Type*} : MailboxState Letter where
  regDn := 0
  regTp := 0
  regFp := fpEmpty
  regRn := 0
  regTh := 0
  regFh := false
  queue := []
  pcP := .enq
  localDnP := 0
  localRnP := 0
  localTP := 0
  pcH := .checkReadFh
  localFh := false
  localTh := 0
  localTp := 0
  localFp := fpEmpty
  localRnH := 0
  localDnH := 0
  localTH := 0

/-- Atomic instruction actions of the 6/4 Mailbox Algorithm (`Section 3`, `main.tex:822–841`). -/
inductive MailboxAction (Letter : Type*) where
  /-- Postman `deliver` line 1: enqueue `letter` into `Q` (`enq(D)`). -/
  | pEnq (letter : Letter)
  /-- Postman `deliver` line 2: `dn := dn + 1; D_num := dn` (`w1(D)`). -/
  | pWriteDn
  /-- Postman `deliver` line 3: `t := T_H` (`r1(D)`). -/
  | pReadTh
  /-- Postman `deliver` line 4: `T_P := 1 - t` (`w2(D)`). -/
  | pWriteTp
  /-- Postman `deliver` line 5: `rn := R_num` (`r2(D)`). -/
  | pReadRn
  /-- Postman `deliver` line 6: `if rn < dn then F_P := 1 - t else F_P := 2` (`w3(D)`). -/
  | pWriteFp
  /-- Homeowner `check` line 1: `fh := F_H; if fh return true` (`r0(C)`). -/
  | hCheckReadFh
  /-- Homeowner `check` line 2: `th := T_H` (`r1(C)`). -/
  | hCheckReadTh
  /-- Homeowner `check` line 3: `tp := T_P` (`r2(C)`). -/
  | hCheckReadTp
  /-- Homeowner `check` lines 4–5: `fp := F_P; return (tp ≠ th ∧ fp = tp)` (`r3(C)`). -/
  | hCheckReadFp
  /-- Homeowner `remove` line 1: dequeue one letter from `Q` (`deq(R)`). -/
  | hRemDeq
  /-- Homeowner `remove` line 2: `rn := rn + 1; R_num := rn` (`w1(R)`). -/
  | hRemWriteRn
  /-- Homeowner `remove` line 3: `t := T_P` (`r1(R)`). -/
  | hRemReadTp
  /-- Homeowner `remove` line 4: `T_H := t` (`w2(R)`). -/
  | hRemWriteTh
  /-- Homeowner `remove` line 5: `dn := D_num` (`r2(R)`). -/
  | hRemReadDn
  /-- Homeowner `remove` line 6: `F_H := (rn < dn)` (`w3(R)`). -/
  | hRemWriteFh
  deriving DecidableEq, Repr

/-- Whether an action belongs to the postman process. -/
@[expose]
def MailboxAction.isPostman {Letter : Type*} : MailboxAction Letter → Bool
  | .pEnq _ | .pWriteDn | .pReadTh | .pWriteTp | .pReadRn | .pWriteFp => true
  | _ => false

/-- Whether an action belongs to the homeowner process. -/
@[expose]
def MailboxAction.isHomeowner {Letter : Type*} (a : MailboxAction Letter) : Bool :=
  !a.isPostman

/-- Whether an action is part of the `check` procedure. -/
@[expose]
def MailboxAction.isCheckAction {Letter : Type*} : MailboxAction Letter → Bool
  | .hCheckReadFh | .hCheckReadTh | .hCheckReadTp | .hCheckReadFp => true
  | _ => false

/-- Deterministic single-step operational semantics of the 6/4 Mailbox Algorithm
(`Figure fig:alg84`, `main.tex:524–620`). Notice that `hRemDeq` is unconditionally enabled
(using `List.tail` on `queue`); safety subsequently proves `queue ≠ []` at every `hRemDeq`. -/
@[expose]
def mailboxStep {Letter : Type*} (s : MailboxState Letter) :
    MailboxAction Letter → Option (MailboxState Letter)
  | .pEnq letter =>
    if s.pcP = .enq then
      some { s with queue := s.queue ++ [letter], pcP := .writeDn }
    else none
  | .pWriteDn =>
    if s.pcP = .writeDn then
      let dn' := s.localDnP + 1
      some { s with localDnP := dn', regDn := dn', pcP := .readTh }
    else none
  | .pReadTh =>
    if s.pcP = .readTh then
      some { s with localTP := s.regTh, pcP := .writeTp }
    else none
  | .pWriteTp =>
    if s.pcP = .writeTp then
      some { s with regTp := flipColor s.localTP, pcP := .readRn }
    else none
  | .pReadRn =>
    if s.pcP = .readRn then
      some { s with localRnP := s.regRn, pcP := .writeFp }
    else none
  | .pWriteFp =>
    if s.pcP = .writeFp then
      let fp' := if s.localRnP < s.localDnP then colorToFp (flipColor s.localTP) else fpEmpty
      some { s with regFp := fp', pcP := .enq }
    else none
  | .hCheckReadFh =>
    if s.pcH = .checkReadFh then
      let fh' := s.regFh
      some { s with localFh := fh', pcH := if fh' then .remDeq else .checkReadTh }
    else none
  | .hCheckReadTh =>
    if s.pcH = .checkReadTh then
      some { s with localTh := s.regTh, pcH := .checkReadTp }
    else none
  | .hCheckReadTp =>
    if s.pcH = .checkReadTp then
      some { s with localTp := s.regTp, pcH := .checkReadFp }
    else none
  | .hCheckReadFp =>
    if s.pcH = .checkReadFp then
      let fp' := s.regFp
      let res := decide (s.localTp ≠ s.localTh ∧ fp' = colorToFp s.localTp)
      some { s with localFp := fp', pcH := if res then .remDeq else .checkReadFh }
    else none
  | .hRemDeq =>
    if s.pcH = .remDeq then
      some { s with queue := s.queue.tail, pcH := .remWriteRn }
    else none
  | .hRemWriteRn =>
    if s.pcH = .remWriteRn then
      let rn' := s.localRnH + 1
      some { s with localRnH := rn', regRn := rn', pcH := .remReadTp }
    else none
  | .hRemReadTp =>
    if s.pcH = .remReadTp then
      some { s with localTH := s.regTp, pcH := .remWriteTh }
    else none
  | .hRemWriteTh =>
    if s.pcH = .remWriteTh then
      some { s with regTh := s.localTH, pcH := .remReadDn }
    else none
  | .hRemReadDn =>
    if s.pcH = .remReadDn then
      some { s with localDnH := s.regDn, pcH := .remWriteFh }
    else none
  | .hRemWriteFh =>
    if s.pcH = .remWriteFh then
      some { s with regFh := decide (s.localRnH < s.localDnH), pcH := .checkReadFh }
    else none

/-- The 6/4 Mailbox Algorithm as a `Cslib.LTS`. -/
@[expose]
def mailboxLTS (Letter : Type*) : LTS (MailboxState Letter) (MailboxAction Letter) where
  Tr s μ s' := mailboxStep s μ = some s'

/-- Deterministic multi-step execution of a list of atomic actions. -/
@[expose]
def mailboxRunSteps {Letter : Type*} (s : MailboxState Letter) :
    List (MailboxAction Letter) → Option (MailboxState Letter)
  | [] => some s
  | a :: as => (mailboxStep s a).bind (fun s' ↦ mailboxRunSteps s' as)

/-- Every successful `mailboxRunSteps` trace yields a `Cslib.LTS.MTr` derivation. -/
theorem mtr_of_mailboxRunSteps {Letter : Type*} {s s' : MailboxState Letter}
    {μs : List (MailboxAction Letter)} (h : mailboxRunSteps s μs = some s') :
    (mailboxLTS Letter).MTr s μs s' := by
  induction μs generalizing s with
  | nil =>
    simp only [mailboxRunSteps, Option.some.injEq] at h
    subst h
    exact .refl
  | cons a as ih =>
    simp only [mailboxRunSteps, Option.bind_eq_some_iff] at h
    rcases h with ⟨s₁, h1, h2⟩
    exact .stepL h1 (ih h2)

/-! ### Semantic API for `MailboxState.init`, `MailboxAction`, and single `mailboxLTS` steps -/

/-- `MailboxState.init` initial field values. -/
theorem MailboxState.init_fields {Letter : Type*} :
    (MailboxState.init : MailboxState Letter).regDn = 0 ∧
    (MailboxState.init : MailboxState Letter).regTp = 0 ∧
    (MailboxState.init : MailboxState Letter).regFp = fpEmpty ∧
    (MailboxState.init : MailboxState Letter).regRn = 0 ∧
    (MailboxState.init : MailboxState Letter).regTh = 0 ∧
    (MailboxState.init : MailboxState Letter).regFh = false ∧
    (MailboxState.init : MailboxState Letter).queue = [] ∧
    (MailboxState.init : MailboxState Letter).pcP = .enq ∧
    (MailboxState.init : MailboxState Letter).localDnP = 0 ∧
    (MailboxState.init : MailboxState Letter).pcH = .checkReadFh ∧
    (MailboxState.init : MailboxState Letter).localRnH = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `isHomeowner` is the Boolean negation of `isPostman`. -/
theorem MailboxAction.isHomeowner_eq_not_isPostman {Letter : Type*} (a : MailboxAction Letter) :
    a.isHomeowner = !a.isPostman := rfl

/-- Postman actions have `isPostman = true`. -/
theorem MailboxAction.isPostman_pEnq {Letter : Type*} (ℓ : Letter) :
    (MailboxAction.pEnq ℓ).isPostman = true := rfl

/-- `pWriteDn` is a postman action. -/
theorem MailboxAction.isPostman_pWriteDn {Letter : Type*} :
    (MailboxAction.pWriteDn : MailboxAction Letter).isPostman = true := rfl

/-- `pReadTh` is a postman action. -/
theorem MailboxAction.isPostman_pReadTh {Letter : Type*} :
    (MailboxAction.pReadTh : MailboxAction Letter).isPostman = true := rfl

/-- `pWriteTp` is a postman action. -/
theorem MailboxAction.isPostman_pWriteTp {Letter : Type*} :
    (MailboxAction.pWriteTp : MailboxAction Letter).isPostman = true := rfl

/-- `pReadRn` is a postman action. -/
theorem MailboxAction.isPostman_pReadRn {Letter : Type*} :
    (MailboxAction.pReadRn : MailboxAction Letter).isPostman = true := rfl

/-- `pWriteFp` is a postman action. -/
theorem MailboxAction.isPostman_pWriteFp {Letter : Type*} :
    (MailboxAction.pWriteFp : MailboxAction Letter).isPostman = true := rfl

/-- `hCheckReadFh` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hCheckReadFh {Letter : Type*} :
    (MailboxAction.hCheckReadFh : MailboxAction Letter).isHomeowner = true := rfl

/-- `hCheckReadTh` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hCheckReadTh {Letter : Type*} :
    (MailboxAction.hCheckReadTh : MailboxAction Letter).isHomeowner = true := rfl

/-- `hCheckReadTp` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hCheckReadTp {Letter : Type*} :
    (MailboxAction.hCheckReadTp : MailboxAction Letter).isHomeowner = true := rfl

/-- `hCheckReadFp` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hCheckReadFp {Letter : Type*} :
    (MailboxAction.hCheckReadFp : MailboxAction Letter).isHomeowner = true := rfl

/-- `hRemDeq` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hRemDeq {Letter : Type*} :
    (MailboxAction.hRemDeq : MailboxAction Letter).isHomeowner = true := rfl

/-- `hRemWriteRn` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hRemWriteRn {Letter : Type*} :
    (MailboxAction.hRemWriteRn : MailboxAction Letter).isHomeowner = true := rfl

/-- `hRemReadTp` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hRemReadTp {Letter : Type*} :
    (MailboxAction.hRemReadTp : MailboxAction Letter).isHomeowner = true := rfl

/-- `hRemWriteTh` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hRemWriteTh {Letter : Type*} :
    (MailboxAction.hRemWriteTh : MailboxAction Letter).isHomeowner = true := rfl

/-- `hRemReadDn` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hRemReadDn {Letter : Type*} :
    (MailboxAction.hRemReadDn : MailboxAction Letter).isHomeowner = true := rfl

/-- `hRemWriteFh` is a homeowner action. -/
theorem MailboxAction.isHomeowner_hRemWriteFh {Letter : Type*} :
    (MailboxAction.hRemWriteFh : MailboxAction Letter).isHomeowner = true := rfl

/-- Exact single-step characterization for `pEnq`. -/
theorem mailboxTr_pEnq {Letter : Type*} {s s' : MailboxState Letter} {ℓ : Letter}
    (htr : (mailboxLTS Letter).Tr s (.pEnq ℓ) s') :
    s.pcP = .enq ∧ s' = { s with queue := s.queue ++ [ℓ], pcP := .writeDn } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `pWriteDn`. -/
theorem mailboxTr_pWriteDn {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .pWriteDn s') :
    s.pcP = .writeDn ∧
    s' = { s with localDnP := s.localDnP + 1, regDn := s.localDnP + 1, pcP := .readTh } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `pReadTh`. -/
theorem mailboxTr_pReadTh {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .pReadTh s') :
    s.pcP = .readTh ∧ s' = { s with localTP := s.regTh, pcP := .writeTp } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `pWriteTp`. -/
theorem mailboxTr_pWriteTp {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .pWriteTp s') :
    s.pcP = .writeTp ∧ s' = { s with regTp := flipColor s.localTP, pcP := .readRn } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `pReadRn`. -/
theorem mailboxTr_pReadRn {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .pReadRn s') :
    s.pcP = .readRn ∧ s' = { s with localRnP := s.regRn, pcP := .writeFp } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `pWriteFp`. -/
theorem mailboxTr_pWriteFp {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .pWriteFp s') :
    s.pcP = .writeFp ∧
    s' = { s with
      regFp := if s.localRnP < s.localDnP then colorToFp (flipColor s.localTP) else fpEmpty
      pcP := .enq } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hCheckReadFh`. -/
theorem mailboxTr_hCheckReadFh {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hCheckReadFh s') :
    s.pcH = .checkReadFh ∧
    s' = { s with
      localFh := s.regFh
      pcH := if s.regFh then .remDeq else .checkReadTh } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hCheckReadTh`. -/
theorem mailboxTr_hCheckReadTh {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hCheckReadTh s') :
    s.pcH = .checkReadTh ∧ s' = { s with localTh := s.regTh, pcH := .checkReadTp } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hCheckReadTp`. -/
theorem mailboxTr_hCheckReadTp {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hCheckReadTp s') :
    s.pcH = .checkReadTp ∧ s' = { s with localTp := s.regTp, pcH := .checkReadFp } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hCheckReadFp`. -/
theorem mailboxTr_hCheckReadFp {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hCheckReadFp s') :
    s.pcH = .checkReadFp ∧
    s' = { s with
      localFp := s.regFp
      pcH := if decide (s.localTp ≠ s.localTh ∧ s.regFp = colorToFp s.localTp)
        then .remDeq else .checkReadFh } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hRemDeq`. -/
theorem mailboxTr_hRemDeq {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hRemDeq s') :
    s.pcH = .remDeq ∧ s' = { s with queue := s.queue.tail, pcH := .remWriteRn } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hRemWriteRn`. -/
theorem mailboxTr_hRemWriteRn {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hRemWriteRn s') :
    s.pcH = .remWriteRn ∧
    s' = { s with localRnH := s.localRnH + 1, regRn := s.localRnH + 1, pcH := .remReadTp } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hRemReadTp`. -/
theorem mailboxTr_hRemReadTp {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hRemReadTp s') :
    s.pcH = .remReadTp ∧ s' = { s with localTH := s.regTp, pcH := .remWriteTh } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hRemWriteTh`. -/
theorem mailboxTr_hRemWriteTh {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hRemWriteTh s') :
    s.pcH = .remWriteTh ∧ s' = { s with regTh := s.localTH, pcH := .remReadDn } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hRemReadDn`. -/
theorem mailboxTr_hRemReadDn {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hRemReadDn s') :
    s.pcH = .remReadDn ∧ s' = { s with localDnH := s.regDn, pcH := .remWriteFh } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Exact single-step characterization for `hRemWriteFh`. -/
theorem mailboxTr_hRemWriteFh {Letter : Type*} {s s' : MailboxState Letter}
    (htr : (mailboxLTS Letter).Tr s .hRemWriteFh s') :
    s.pcH = .remWriteFh ∧
    s' = { s with regFh := decide (s.localRnH < s.localDnH), pcH := .checkReadFh } := by
  simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  exact ⟨htr.1, htr.2.symm⟩

/-- Non-postman transitions leave all postman state untouched. -/
theorem mailboxTr_postman_stutter {Letter : Type*} {s s' : MailboxState Letter}
    {a : MailboxAction Letter} (htr : (mailboxLTS Letter).Tr s a s') (hp : a.isPostman = false) :
    s'.pcP = s.pcP ∧ s'.localDnP = s.localDnP ∧ s'.localRnP = s.localRnP ∧
    s'.localTP = s.localTP := by
  cases a <;> simp only [MailboxAction.isPostman, Bool.true_eq_false] at hp <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
      Option.some.injEq] at htr <;>
    rcases htr with ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Non-homeowner transitions leave all homeowner state untouched. -/
theorem mailboxTr_homeowner_stutter {Letter : Type*} {s s' : MailboxState Letter}
    {a : MailboxAction Letter} (htr : (mailboxLTS Letter).Tr s a s')
    (hh : a.isHomeowner = false) :
    s'.pcH = s.pcH ∧ s'.localFh = s.localFh ∧ s'.localTh = s.localTh ∧
    s'.localTp = s.localTp ∧ s'.localFp = s.localFp ∧ s'.localRnH = s.localRnH ∧
    s'.localDnH = s.localDnH ∧ s'.localTH = s.localTH := by
  cases a <;> simp only [MailboxAction.isHomeowner, MailboxAction.isPostman, Bool.not_false,
      Bool.true_eq_false] at hh <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
      Option.some.injEq] at htr <;>
    rcases htr with ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A postman transition uniquely determines the action from `s.pcP`. -/
theorem mailboxTr_postman_action_of_pc {Letter : Type*} {s s' : MailboxState Letter}
    {a : MailboxAction Letter} (htr : (mailboxLTS Letter).Tr s a s') (hp : a.isPostman = true) :
    (s.pcP = .enq → ∃ ℓ, a = .pEnq ℓ) ∧
    (s.pcP = .writeDn → a = .pWriteDn) ∧
    (s.pcP = .readTh → a = .pReadTh) ∧
    (s.pcP = .writeTp → a = .pWriteTp) ∧
    (s.pcP = .readRn → a = .pReadRn) ∧
    (s.pcP = .writeFp → a = .pWriteFp) := by
  cases a <;> simp only [MailboxAction.isPostman, Bool.false_eq_true] at hp <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
      Option.some.injEq] at htr <;>
    rcases htr with ⟨hpc, _⟩ <;> rw [hpc] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> first | exact ⟨_, rfl⟩ | rfl | cases h

/-- A homeowner transition uniquely determines the action from `s.pcH`. -/
theorem mailboxTr_homeowner_action_of_pc {Letter : Type*} {s s' : MailboxState Letter}
    {a : MailboxAction Letter} (htr : (mailboxLTS Letter).Tr s a s') (hh : a.isHomeowner = true) :
    (s.pcH = .checkReadFh → a = .hCheckReadFh) ∧
    (s.pcH = .checkReadTh → a = .hCheckReadTh) ∧
    (s.pcH = .checkReadTp → a = .hCheckReadTp) ∧
    (s.pcH = .checkReadFp → a = .hCheckReadFp) ∧
    (s.pcH = .remDeq → a = .hRemDeq) ∧
    (s.pcH = .remWriteRn → a = .hRemWriteRn) ∧
    (s.pcH = .remReadTp → a = .hRemReadTp) ∧
    (s.pcH = .remWriteTh → a = .hRemWriteTh) ∧
    (s.pcH = .remReadDn → a = .hRemReadDn) ∧
    (s.pcH = .remWriteFh → a = .hRemWriteFh) := by
  cases a <;> simp only [MailboxAction.isHomeowner, MailboxAction.isPostman, Bool.not_true,
      Bool.false_eq_true] at hh <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
      Option.some.injEq] at htr <;>
    rcases htr with ⟨hpc, _⟩ <;> rw [hpc] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> first | rfl | cases h

/-- Single-step register preservation for `D_num`, `T_P`, `F_P`, `R_num`, `T_H`, `F_H`. -/
theorem mailboxTr_reg_pres {Letter : Type*} {s s' : MailboxState Letter}
    {a : MailboxAction Letter} (htr : (mailboxLTS Letter).Tr s a s') :
    (a ≠ .pWriteDn → s'.regDn = s.regDn ∧ s'.localDnP = s.localDnP) ∧
    (a ≠ .pWriteTp → s'.regTp = s.regTp) ∧
    (a ≠ .pWriteFp → s'.regFp = s.regFp) ∧
    (a ≠ .hRemWriteRn → s'.regRn = s.regRn ∧ s'.localRnH = s.localRnH) ∧
    (a ≠ .hRemWriteTh → s'.regTh = s.regTh) ∧
    (a ≠ .hRemWriteFh → s'.regFh = s.regFh) := by
  cases a <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
      Option.some.injEq] at htr <;>
    rcases htr with ⟨_, rfl⟩ <;>
    exact ⟨fun h ↦ by first | exact ⟨rfl, rfl⟩ | exact (h rfl).elim,
           fun h ↦ by first | rfl | exact (h rfl).elim,
           fun h ↦ by first | rfl | exact (h rfl).elim,
           fun h ↦ by first | exact ⟨rfl, rfl⟩ | exact (h rfl).elim,
           fun h ↦ by first | rfl | exact (h rfl).elim,
           fun h ↦ by first | rfl | exact (h rfl).elim⟩

/-- Single-step queue preservation for non-enqueue, non-dequeue actions. -/
theorem mailboxTr_queue_pres {Letter : Type*} {s s' : MailboxState Letter}
    {a : MailboxAction Letter} (htr : (mailboxLTS Letter).Tr s a s')
    (hno_enq : ∀ ℓ, a ≠ .pEnq ℓ) (hno_deq : a ≠ .hRemDeq) :
    s'.queue = s.queue := by
  cases a <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
      Option.some.injEq] at htr <;>
    rcases htr with ⟨_, rfl⟩
  · exact (hno_enq _ rfl).elim
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (hno_deq rfl).elim
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Single-step preservation of staying outside the `remove` body when `a ≠ .hRemDeq`. -/
theorem mailboxTr_pcH_not_in_remove {Letter : Type*} {s s' : MailboxState Letter}
    {a : MailboxAction Letter} (htr : (mailboxLTS Letter).Tr s a s')
    (hnd : a ≠ .hRemDeq)
    (hs : s.pcH = .checkReadFh ∨ s.pcH = .checkReadTh ∨ s.pcH = .checkReadTp ∨
      s.pcH = .checkReadFp ∨ s.pcH = .remDeq) :
    s'.pcH = .checkReadFh ∨ s'.pcH = .checkReadTh ∨ s'.pcH = .checkReadTp ∨
      s'.pcH = .checkReadFp ∨ s'.pcH = .remDeq := by
  cases a <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
      Option.some.injEq] at htr <;>
    rcases htr with ⟨hpc, rfl⟩
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · by_cases hfh : s.regFh = true
    · right; right; right; right; simp [hfh]
    · right; left; simp [Bool.eq_false_iff.2 hfh]
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · by_cases hd : decide (s.localTp ≠ s.localTh ∧ s.regFp = colorToFp s.localTp) = true
    · right; right; right; right; simp [hd]
    · left; simp [Bool.eq_false_iff.2 hd]
  · exact (hnd rfl).elim
  · rcases hs with h | h | h | h | h <;> rw [h] at hpc <;> cases hpc
  · rcases hs with h | h | h | h | h <;> rw [h] at hpc <;> cases hpc
  · rcases hs with h | h | h | h | h <;> rw [h] at hpc <;> cases hpc
  · rcases hs with h | h | h | h | h <;> rw [h] at hpc <;> cases hpc
  · rcases hs with h | h | h | h | h <;> rw [h] at hpc <;> cases hpc

/-- Single-step `pcP = .writeDn` transition invariant for non-`pEnq`, non-`pWriteDn` actions. -/
theorem mailboxTr_pcP_writeDn_pres {Letter : Type*} {s s' : MailboxState Letter}
    {a : MailboxAction Letter} (htr : (mailboxLTS Letter).Tr s a s')
    (h1 : ∀ ℓ, a ≠ .pEnq ℓ) (h2 : a ≠ .pWriteDn) :
    (s'.pcP = .writeDn) ↔ (s.pcP = .writeDn) := by
  cases a <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
      Option.some.injEq] at htr <;>
    rcases htr with ⟨hpc, rfl⟩
  · exact (h1 _ rfl).elim
  · exact (h2 rfl).elim
  · simp [hpc]
  · simp [hpc]
  · simp [hpc]
  · simp [hpc]
  all_goals exact Iff.rfl

/-- Single-step `pcH = .remWriteRn` transition invariant for non-`hRemDeq`, non-`hRemWriteRn`
actions. -/
theorem mailboxTr_pcH_remWriteRn_pres {Letter : Type*} {s s' : MailboxState Letter}
    {a : MailboxAction Letter} (htr : (mailboxLTS Letter).Tr s a s')
    (h1 : a ≠ .hRemDeq) (h2 : a ≠ .hRemWriteRn) :
    (s'.pcH = .remWriteRn) ↔ (s.pcH = .remWriteRn) := by
  cases a <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
      Option.some.injEq] at htr <;>
    rcases htr with ⟨hpc, rfl⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · simp only [hpc, reduceCtorEq, iff_false]; split <;> decide
  · simp [hpc]
  · simp [hpc]
  · simp only [hpc, reduceCtorEq, iff_false]; split <;> decide
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim
  · simp [hpc]
  · simp [hpc]
  · simp [hpc]
  · simp [hpc]

/-! ### Access restrictions and bounded wait-freedom (Section 1 items 1–4) -/

/-- Access restriction (`main.tex:341–346, 442–454`): every `check` step leaves all shared
registers, the queue, postman state, and homeowner `remove`-variables untouched. -/
theorem checkStep_preserves_shared_and_persistent {Letter : Type*}
    {s s' : MailboxState Letter} {a : MailboxAction Letter}
    (hchk : a.isCheckAction = true) (htr : (mailboxLTS Letter).Tr s a s') :
    s'.regDn = s.regDn ∧ s'.regTp = s.regTp ∧ s'.regFp = s.regFp ∧
    s'.regRn = s.regRn ∧ s'.regTh = s.regTh ∧ s'.regFh = s.regFh ∧
    s'.queue = s.queue ∧ s'.pcP = s.pcP ∧ s'.localDnP = s.localDnP ∧
    s'.localRnP = s.localRnP ∧ s'.localTP = s.localTP ∧
    s'.localRnH = s.localRnH ∧ s'.localDnH = s.localDnH ∧ s'.localTH = s.localTH := by
  cases a <;> simp only [MailboxAction.isCheckAction, Bool.false_eq_true] at hchk <;>
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at htr <;>
    rcases htr with ⟨_, rfl⟩ <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Access restriction (`main.tex:342–346`): if two states agree on the bounded flag registers
`(T_P, F_P, T_H, F_H)` and `pcH = .checkReadFh`, then a short `check` (1 step) or long `check`
(4 steps) produces the exact same `pcH` decision (`remDeq` vs `checkReadFh`), independent of
unbounded registers (`D_num, R_num, Q`) and prior local variables (`localFh, localTh, localTp,
localFp, localRnH, localDnH, localTH`). -/
theorem check_independent_of_unbounded_and_local {Letter : Type*}
    {s₁ s₂ : MailboxState Letter}
    (hpc₁ : s₁.pcH = .checkReadFh) (hpc₂ : s₂.pcH = .checkReadFh)
    (hfh : s₁.regFh = s₂.regFh) (hth : s₁.regTh = s₂.regTh)
    (htp : s₁.regTp = s₂.regTp) (hfp : s₁.regFp = s₂.regFp) :
    (s₁.regFh = true →
      ∃ t₁ t₂, (mailboxLTS Letter).Tr s₁ .hCheckReadFh t₁ ∧
        (mailboxLTS Letter).Tr s₂ .hCheckReadFh t₂ ∧ t₁.pcH = .remDeq ∧ t₂.pcH = .remDeq) ∧
    (s₁.regFh = false →
      ∃ t₁ t₂,
        (mailboxLTS Letter).MTr s₁ [.hCheckReadFh, .hCheckReadTh, .hCheckReadTp, .hCheckReadFp]
          t₁ ∧
        (mailboxLTS Letter).MTr s₂ [.hCheckReadFh, .hCheckReadTh, .hCheckReadTp, .hCheckReadFp]
          t₂ ∧
        t₁.pcH = t₂.pcH) := by
  constructor
  · intro htrue
    refine ⟨{ s₁ with localFh := true, pcH := .remDeq },
      { s₂ with localFh := true, pcH := .remDeq }, ?_, ?_, rfl, rfl⟩
    · simp [mailboxLTS, mailboxStep, hpc₁, htrue]
    · simp [mailboxLTS, mailboxStep, hpc₂, ← hfh, htrue]
  · intro hfalse
    have ⟨t₁, hr₁, hp₁⟩ : ∃ t₁, mailboxRunSteps s₁
        [.hCheckReadFh, .hCheckReadTh, .hCheckReadTp, .hCheckReadFp] = some t₁ ∧
        t₁.pcH = if decide (s₁.regTp ≠ s₁.regTh ∧ s₁.regFp = colorToFp s₁.regTp)
          then .remDeq else .checkReadFh := by
      simp [mailboxRunSteps, mailboxStep, hpc₁, hfalse]
    have ⟨t₂, hr₂, hp₂⟩ : ∃ t₂, mailboxRunSteps s₂
        [.hCheckReadFh, .hCheckReadTh, .hCheckReadTp, .hCheckReadFp] = some t₂ ∧
        t₂.pcH = if decide (s₂.regTp ≠ s₂.regTh ∧ s₂.regFp = colorToFp s₂.regTp)
          then .remDeq else .checkReadFh := by
      simp [mailboxRunSteps, mailboxStep, hpc₂, ← hfh, hfalse]
    refine ⟨t₁, t₂, mtr_of_mailboxRunSteps hr₁, mtr_of_mailboxRunSteps hr₂, ?_⟩
    rw [hp₁, hp₂, hth, htp, hfp]

/-- Bounded wait-freedom of `deliver` (`main.tex:347, 362–364`): from any state with `pcP = .enq`,
`deliver(letter)` completes unconditionally in exactly `6` atomic steps. -/
theorem deliver_waitFree {Letter : Type*} (s : MailboxState Letter) (hpc : s.pcP = .enq)
    (letter : Letter) :
    ∃ s',
      (mailboxLTS Letter).MTr s [.pEnq letter, .pWriteDn, .pReadTh, .pWriteTp, .pReadRn, .pWriteFp]
        s' ∧ s'.pcP = .enq := by
  have ⟨s', hrun, hp⟩ : ∃ s',
      mailboxRunSteps s [.pEnq letter, .pWriteDn, .pReadTh, .pWriteTp, .pReadRn, .pWriteFp] =
        some s' ∧ s'.pcP = .enq := by
    simp [mailboxRunSteps, mailboxStep, hpc]
  exact ⟨s', mtr_of_mailboxRunSteps hrun, hp⟩

/-- Bounded wait-freedom of `check` (`main.tex:347, 362–364`): from any state with
`pcH = .checkReadFh`, `check()` completes unconditionally in `1` step (short) or `4` steps
(long), so always `≤ 4` steps. -/
theorem check_waitFree {Letter : Type*} (s : MailboxState Letter) (hpc : s.pcH = .checkReadFh) :
    ∃ μs s', μs.length ≤ 4 ∧ (∀ a ∈ μs, a.isCheckAction = true) ∧
      (mailboxLTS Letter).MTr s μs s' ∧ (s'.pcH = .remDeq ∨ s'.pcH = .checkReadFh) := by
  by_cases hfh : s.regFh = true
  · refine ⟨[.hCheckReadFh], { s with localFh := true, pcH := .remDeq }, by simp,
      by simp [MailboxAction.isCheckAction], ?_, Or.inl rfl⟩
    exact LTS.MTr.single _ (by simp [mailboxLTS, mailboxStep, hpc, hfh])
  · have hfalse : s.regFh = false := Bool.eq_false_iff.2 hfh
    have ⟨s', hrun, hh⟩ : ∃ s',
        mailboxRunSteps s [.hCheckReadFh, .hCheckReadTh, .hCheckReadTp, .hCheckReadFp] = some s' ∧
        (s'.pcH = .remDeq ∨ s'.pcH = .checkReadFh) := by
      simp only [mailboxRunSteps, mailboxStep, hpc, hfalse, ↓reduceIte, Bool.false_eq_true,
        Option.bind_some, Option.some.injEq, exists_eq_left']
      by_cases hd : decide (s.regTp ≠ s.regTh ∧ s.regFp = colorToFp s.regTp) = true
      · left; simp [hd]
      · right; simp [Bool.eq_false_iff.2 hd]
    exact ⟨[.hCheckReadFh, .hCheckReadTh, .hCheckReadTp, .hCheckReadFp], s', by simp,
      by simp [MailboxAction.isCheckAction], mtr_of_mailboxRunSteps hrun, hh⟩

/-- Bounded wait-freedom of `remove` (`main.tex:347, 362–364`): from any state with
`pcH = .remDeq`, `remove()` completes unconditionally in exactly `6` atomic steps. -/
theorem remove_waitFree {Letter : Type*} (s : MailboxState Letter) (hpc : s.pcH = .remDeq) :
    ∃ s',
      (mailboxLTS Letter).MTr s
        [.hRemDeq, .hRemWriteRn, .hRemReadTp, .hRemWriteTh, .hRemReadDn, .hRemWriteFh] s' ∧
      s'.pcH = .checkReadFh := by
  have ⟨s', hrun, hh⟩ : ∃ s',
      mailboxRunSteps s
        [.hRemDeq, .hRemWriteRn, .hRemReadTp, .hRemWriteTh, .hRemReadDn, .hRemWriteFh] = some s' ∧
      s'.pcH = .checkReadFh := by
    simp [mailboxRunSteps, mailboxStep, hpc]
  exact ⟨s', mtr_of_mailboxRunSteps hrun, hh⟩

/-- A state is quiescent if neither process is in the middle of an operation. -/
@[expose]
def MailboxState.IsQuiescent {Letter : Type*} (s : MailboxState Letter) : Prop :=
  s.pcP = .enq ∧ (s.pcH = .checkReadFh ∨ s.pcH = .remDeq)

/-- Every state has an enabled next postman step finishing the current `deliver` in `≤ 5` steps
without modifying `pcH`. -/
theorem finish_postman_op {Letter : Type*} (s : MailboxState Letter) :
    ∃ μs s', μs.length ≤ 5 ∧ (mailboxLTS Letter).MTr s μs s' ∧
      s'.pcP = .enq ∧ s'.pcH = s.pcH := by
  cases hpc : s.pcP with
  | enq => exact ⟨[], s, by simp, .refl, hpc, rfl⟩
  | writeDn =>
    have ⟨s', hrun, hp, hh⟩ : ∃ s',
        mailboxRunSteps s [.pWriteDn, .pReadTh, .pWriteTp, .pReadRn, .pWriteFp] = some s' ∧
        s'.pcP = .enq ∧ s'.pcH = s.pcH := by simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hp, hh⟩
  | readTh =>
    have ⟨s', hrun, hp, hh⟩ : ∃ s',
        mailboxRunSteps s [.pReadTh, .pWriteTp, .pReadRn, .pWriteFp] = some s' ∧
        s'.pcP = .enq ∧ s'.pcH = s.pcH := by simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hp, hh⟩
  | writeTp =>
    have ⟨s', hrun, hp, hh⟩ : ∃ s',
        mailboxRunSteps s [.pWriteTp, .pReadRn, .pWriteFp] = some s' ∧
        s'.pcP = .enq ∧ s'.pcH = s.pcH := by simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hp, hh⟩
  | readRn =>
    have ⟨s', hrun, hp, hh⟩ : ∃ s',
        mailboxRunSteps s [.pReadRn, .pWriteFp] = some s' ∧
        s'.pcP = .enq ∧ s'.pcH = s.pcH := by simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hp, hh⟩
  | writeFp =>
    have ⟨s', hrun, hp, hh⟩ : ∃ s',
        mailboxRunSteps s [.pWriteFp] = some s' ∧
        s'.pcP = .enq ∧ s'.pcH = s.pcH := by simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hp, hh⟩

/-- Every state has a homeowner completion trace of length `≤ 5` reaching `.checkReadFh` or
`.remDeq` without modifying `pcP`. -/
theorem finish_homeowner_op {Letter : Type*} (s : MailboxState Letter) :
    ∃ μs s', μs.length ≤ 5 ∧ (mailboxLTS Letter).MTr s μs s' ∧
      (s'.pcH = .checkReadFh ∨ s'.pcH = .remDeq) ∧ s'.pcP = s.pcP := by
  cases hpc : s.pcH with
  | checkReadFh => exact ⟨[], s, by simp, .refl, Or.inl hpc, rfl⟩
  | remDeq => exact ⟨[], s, by simp, .refl, Or.inr hpc, rfl⟩
  | checkReadTh =>
    have ⟨s', hrun, hh, hp⟩ : ∃ s',
        mailboxRunSteps s [.hCheckReadTh, .hCheckReadTp, .hCheckReadFp] = some s' ∧
        (s'.pcH = .checkReadFh ∨ s'.pcH = .remDeq) ∧ s'.pcP = s.pcP := by
      simp only [mailboxRunSteps, mailboxStep, hpc, ↓reduceIte, Option.bind_some,
        Option.some.injEq, exists_eq_left']
      refine ⟨?_, trivial⟩
      by_cases hd : decide (s.regTp ≠ s.regTh ∧ s.regFp = colorToFp s.regTp) = true
      · right; simp [hd]
      · left; simp [Bool.eq_false_iff.2 hd]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hh, hp⟩
  | checkReadTp =>
    have ⟨s', hrun, hh, hp⟩ : ∃ s',
        mailboxRunSteps s [.hCheckReadTp, .hCheckReadFp] = some s' ∧
        (s'.pcH = .checkReadFh ∨ s'.pcH = .remDeq) ∧ s'.pcP = s.pcP := by
      simp only [mailboxRunSteps, mailboxStep, hpc, ↓reduceIte, Option.bind_some,
        Option.some.injEq, exists_eq_left']
      refine ⟨?_, trivial⟩
      by_cases hd : decide (s.regTp ≠ s.localTh ∧ s.regFp = colorToFp s.regTp) = true
      · right; simp [hd]
      · left; simp [Bool.eq_false_iff.2 hd]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hh, hp⟩
  | checkReadFp =>
    have ⟨s', hrun, hh, hp⟩ : ∃ s',
        mailboxRunSteps s [.hCheckReadFp] = some s' ∧
        (s'.pcH = .checkReadFh ∨ s'.pcH = .remDeq) ∧ s'.pcP = s.pcP := by
      simp only [mailboxRunSteps, mailboxStep, hpc, ↓reduceIte, Option.bind_some,
        Option.some.injEq, exists_eq_left']
      refine ⟨?_, trivial⟩
      by_cases hd : decide (s.localTp ≠ s.localTh ∧ s.regFp = colorToFp s.localTp) = true
      · right; simp [hd]
      · left; simp [Bool.eq_false_iff.2 hd]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hh, hp⟩
  | remWriteRn =>
    have ⟨s', hrun, hh, hp⟩ : ∃ s',
        mailboxRunSteps s
          [.hRemWriteRn, .hRemReadTp, .hRemWriteTh, .hRemReadDn, .hRemWriteFh] = some s' ∧
        (s'.pcH = .checkReadFh ∨ s'.pcH = .remDeq) ∧ s'.pcP = s.pcP := by
      simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hh, hp⟩
  | remReadTp =>
    have ⟨s', hrun, hh, hp⟩ : ∃ s',
        mailboxRunSteps s [.hRemReadTp, .hRemWriteTh, .hRemReadDn, .hRemWriteFh] = some s' ∧
        (s'.pcH = .checkReadFh ∨ s'.pcH = .remDeq) ∧ s'.pcP = s.pcP := by
      simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hh, hp⟩
  | remWriteTh =>
    have ⟨s', hrun, hh, hp⟩ : ∃ s',
        mailboxRunSteps s [.hRemWriteTh, .hRemReadDn, .hRemWriteFh] = some s' ∧
        (s'.pcH = .checkReadFh ∨ s'.pcH = .remDeq) ∧ s'.pcP = s.pcP := by
      simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hh, hp⟩
  | remReadDn =>
    have ⟨s', hrun, hh, hp⟩ : ∃ s',
        mailboxRunSteps s [.hRemReadDn, .hRemWriteFh] = some s' ∧
        (s'.pcH = .checkReadFh ∨ s'.pcH = .remDeq) ∧ s'.pcP = s.pcP := by
      simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hh, hp⟩
  | remWriteFh =>
    have ⟨s', hrun, hh, hp⟩ : ∃ s',
        mailboxRunSteps s [.hRemWriteFh] = some s' ∧
        (s'.pcH = .checkReadFh ∨ s'.pcH = .remDeq) ∧ s'.pcP = s.pcP := by
      simp [mailboxRunSteps, mailboxStep, hpc]
    exact ⟨_, s', by simp, mtr_of_mailboxRunSteps hrun, hh, hp⟩

/-- Any state extends in `≤ 10` steps to a quiescent state (completing any in-progress
operations). -/
theorem extend_to_quiescent {Letter : Type*} (s : MailboxState Letter) :
    ∃ μs s', μs.length ≤ 10 ∧ (mailboxLTS Letter).MTr s μs s' ∧ s'.IsQuiescent := by
  obtain ⟨μp, sp, hlp, hmp, hpP, _⟩ := finish_postman_op s
  obtain ⟨μh, sh, hlh, hmh, hpH, hpP'⟩ := finish_homeowner_op sp
  refine ⟨μp ++ μh, sh, by simp; omega, hmp.comp _ hmh, ?_, hpH⟩
  rw [hpP', hpP]

/-! ### Unified finite and infinite runs (`MailboxRun`) -/

/-- A valid finite (`len = n`) or infinite (`len = ⊤`) run of the 6/4 Mailbox Algorithm
(`Section 4`, `main.tex:1257–1258`) in which every started operation completes within the run. -/
structure MailboxRun (Letter : Type*) where
  /-- Number of steps in the run (`(n : ℕ∞)` for finite runs, `⊤` for infinite runs). -/
  len : ℕ∞
  /-- State `S_t` before step `t`. -/
  states : ℕ → MailboxState Letter
  /-- Atomic action `a_t` executed at step `t` (for `(t : ℕ∞) < len`). -/
  actions : ℕ → MailboxAction Letter
  /-- Initial state condition (`Figure table`). -/
  init : states 0 = MailboxState.init
  /-- Step validity for all active step indices `(t : ℕ∞) < len`. -/
  valid : ∀ t : ℕ, (t : ℕ∞) < len →
    (mailboxLTS Letter).Tr (states t) (actions t) (states (t + 1))
  /-- Every started `deliver` completes its `pWriteFp` step within the run. -/
  deliver_completes : ∀ t : ℕ, (t : ℕ∞) < len → (∃ ℓ, actions t = .pEnq ℓ) →
    ∃ t' : ℕ, t < t' ∧ (t' : ℕ∞) < len ∧ actions t' = .pWriteFp
  /-- Every started long `check` completes its `hCheckReadFp` step within the run. -/
  longCheck_completes : ∀ t : ℕ, (t : ℕ∞) < len →
    actions t = .hCheckReadFh → (states t).regFh = false →
    ∃ t' : ℕ, t < t' ∧ (t' : ℕ∞) < len ∧ actions t' = .hCheckReadFp
  /-- Every started `remove` completes its `hRemWriteFh` step within the run. -/
  remove_completes : ∀ t : ℕ, (t : ℕ∞) < len → actions t = .hRemDeq →
    ∃ t' : ℕ, t < t' ∧ (t' : ℕ∞) < len ∧ actions t' = .hRemWriteFh

namespace MailboxRun

/-- Helper: if a predicate on `pcP` changes from `false` to `true` between `a` and `b` (`a ≤ b`),
some intermediate step executes the unique entering action. -/
private theorem exists_step_of_pcP_enter {Letter : Type*}
    {states : ℕ → MailboxState Letter} {actions : ℕ → MailboxAction Letter}
    {n : ℕ} (hval : ∀ t < n, (mailboxLTS Letter).Tr (states t) (actions t) (states (t + 1)))
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (ha : (states a).pcP ≠ .enq) (hb : (states b).pcP = .enq) :
    ∃ t : ℕ, a ≤ t ∧ t < b ∧ actions t = .pWriteFp := by
  induction b generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact (ha hb).elim
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; exact (ha hb).elim
    · have hak' : a ≤ k := by omega
      by_cases hk : (states k).pcP = .enq
      · obtain ⟨t, ht1, ht2, hact⟩ := ih hak' (by omega) ha hk
        exact ⟨t, ht1, by omega, hact⟩
      · have hstep := hval k (by omega)
        refine ⟨k, hak', by omega, ?_⟩
        cases hact : actions k <;> rw [hact] at hstep <;>
          simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
            Option.some.injEq] at hstep <;>
          rcases hstep with ⟨hpc, hst⟩ <;>
          rw [← hst] at hb
        all_goals
          first
          | cases hb
          | exact (hk hb).elim

/-- Helper: leaving the interior of a long `check` (`checkReadTh`/`checkReadTp`/`checkReadFp`)
requires executing `hCheckReadFp`. -/
private theorem exists_step_of_longCheck_exit {Letter : Type*}
    {states : ℕ → MailboxState Letter} {actions : ℕ → MailboxAction Letter}
    {n : ℕ} (hval : ∀ t < n, (mailboxLTS Letter).Tr (states t) (actions t) (states (t + 1)))
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (ha : (states a).pcH = .checkReadTh ∨ (states a).pcH = .checkReadTp ∨
      (states a).pcH = .checkReadFp)
    (hb : (states b).pcH = .checkReadFh ∨ (states b).pcH = .remDeq) :
    ∃ t : ℕ, a ≤ t ∧ t < b ∧ actions t = .hCheckReadFp := by
  have hstay : ∀ m ≤ b, a ≤ m →
      ((states m).pcH = .checkReadTh ∨ (states m).pcH = .checkReadTp ∨
       (states m).pcH = .checkReadFp) ∨
      ∃ t : ℕ, a ≤ t ∧ t < m ∧ actions t = .hCheckReadFp := by
    intro m hm ham
    induction m with
    | zero =>
      have : a = 0 := by omega
      subst this; exact Or.inl ha
    | succ j ihj =>
      by_cases haj : a = j + 1
      · subst haj; exact Or.inl ha
      · rcases ihj (by omega) (by omega) with hmid | ⟨t, ht1, ht2, hact⟩
        · have hsj := hval j (by omega)
          cases hactj : actions j <;> rw [hactj] at hsj <;>
            simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
              Option.some.injEq] at hsj <;>
            rcases hsj with ⟨hpcj, hstj⟩ <;>
            rw [← hstj]
          · exact Or.inl hmid
          · exact Or.inl hmid
          · exact Or.inl hmid
          · exact Or.inl hmid
          · exact Or.inl hmid
          · exact Or.inl hmid
          · rcases hmid with h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inr ⟨j, by omega, by omega, hactj⟩
          · rcases hmid with h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · rcases hmid with h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · rcases hmid with h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · rcases hmid with h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · rcases hmid with h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · rcases hmid with h | h | h <;> rw [h] at hpcj <;> cases hpcj
        · exact Or.inr ⟨t, ht1, by omega, hact⟩
  rcases hstay b (le_refl b) hab with hmid | hex
  · rcases hmid with h | h | h <;> rcases hb with h' | h' <;> rw [h] at h' <;> cases h'
  · exact hex

/-- Helper: leaving the interior of `remove` (`remWriteRn`/`remReadTp`/`remWriteTh`/`remReadDn`/
`remWriteFh`) requires executing `hRemWriteFh`. -/
private theorem exists_step_of_rem_exit {Letter : Type*}
    {states : ℕ → MailboxState Letter} {actions : ℕ → MailboxAction Letter}
    {n : ℕ} (hval : ∀ t < n, (mailboxLTS Letter).Tr (states t) (actions t) (states (t + 1)))
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (ha : (states a).pcH = .remWriteRn ∨ (states a).pcH = .remReadTp ∨
      (states a).pcH = .remWriteTh ∨ (states a).pcH = .remReadDn ∨
      (states a).pcH = .remWriteFh)
    (hb : (states b).pcH = .checkReadFh ∨ (states b).pcH = .remDeq) :
    ∃ t : ℕ, a ≤ t ∧ t < b ∧ actions t = .hRemWriteFh := by
  have hstay : ∀ m ≤ b, a ≤ m →
      ((states m).pcH = .remWriteRn ∨ (states m).pcH = .remReadTp ∨
       (states m).pcH = .remWriteTh ∨ (states m).pcH = .remReadDn ∨
       (states m).pcH = .remWriteFh) ∨
      ∃ t : ℕ, a ≤ t ∧ t < m ∧ actions t = .hRemWriteFh := by
    intro m hm ham
    induction m with
    | zero =>
      have : a = 0 := by omega
      subst this; exact Or.inl ha
    | succ j ihj =>
      by_cases haj : a = j + 1
      · subst haj; exact Or.inl ha
      · rcases ihj (by omega) (by omega) with hmid | ⟨t, ht1, ht2, hact⟩
        · have hsj := hval j (by omega)
          cases hactj : actions j <;> rw [hactj] at hsj <;>
            simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some,
              Option.some.injEq] at hsj <;>
            rcases hsj with ⟨hpcj, hstj⟩ <;>
            rw [← hstj]
          · exact Or.inl hmid
          · exact Or.inl hmid
          · exact Or.inl hmid
          · exact Or.inl hmid
          · exact Or.inl hmid
          · exact Or.inl hmid
          · rcases hmid with h | h | h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · rcases hmid with h | h | h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · rcases hmid with h | h | h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · rcases hmid with h | h | h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · rcases hmid with h | h | h | h | h <;> rw [h] at hpcj <;> cases hpcj
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr ⟨j, by omega, by omega, hactj⟩
        · exact Or.inr ⟨t, ht1, by omega, hact⟩
  rcases hstay b (le_refl b) hab with hmid | hex
  · rcases hmid with h | h | h | h | h <;> rcases hb with h' | h' <;> rw [h] at h' <;> cases h'
  · exact hex

/-- Construct a `MailboxRun` from any quiescent finite `Cslib.LTS.Execution` starting at
`MailboxState.init`. -/
def ofFiniteExecution {Letter : Type*} {μs : List (MailboxAction Letter)}
    {sEnd : MailboxState Letter} {sl : List (MailboxState Letter)}
    (hex : (mailboxLTS Letter).Execution MailboxState.init μs sEnd sl)
    (hq : sEnd.IsQuiescent) : MailboxRun Letter := by
  let st : ℕ → MailboxState Letter := fun t ↦ if h : t < sl.length then sl[t] else sEnd
  let ac : ℕ → MailboxAction Letter := fun t ↦ if h : t < μs.length then μs[t] else .hCheckReadFh
  have hlen : sl.length = μs.length + 1 := by
    have h1 := hex.length'
    have h2 := hex.length_ss_pos
    omega
  have hst0 : st 0 = MailboxState.init := by
    dsimp only [st]
    rw [dite_eq_left (by omega)]
    simpa [List.head_eq_getElem_zero] using hex.head
  have hstEnd : st μs.length = sEnd := by
    dsimp only [st]
    rw [dite_eq_left (by omega)]
    have hlast := hex.getLast
    have hidx : sl.length - 1 = μs.length := by omega
    simpa [List.getLast_eq_getElem, hidx] using hlast
  have hval : ∀ t < μs.length, (mailboxLTS Letter).Tr (st t) (ac t) (st (t + 1)) := by
    intro t ht
    dsimp only [st, ac]
    rw [dite_eq_left (by omega), dite_eq_left ht, dite_eq_left (by omega)]
    exact hex.trans t ht
  refine
    { len := (μs.length : ℕ∞)
      states := st
      actions := ac
      init := hst0
      valid := fun t ht ↦ hval t (by exact_mod_cast ht)
      deliver_completes := ?_
      longCheck_completes := ?_
      remove_completes := ?_ }
  · rintro t ht ⟨ℓ, hact⟩
    have htn : t < μs.length := by exact_mod_cast ht
    have hstep := hval t htn
    rw [hact] at hstep
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at hstep
    have hpc1 : (st (t + 1)).pcP ≠ .enq := by
      rw [← hstep.2]
      intro h
      cases h
    have hpcEnd : (st μs.length).pcP = .enq := by rw [hstEnd]; exact hq.1
    obtain ⟨t', ht'1, ht'2, hfp⟩ := exists_step_of_pcP_enter hval (by omega) (le_refl _) hpc1 hpcEnd
    exact ⟨t', by omega, by exact_mod_cast ht'2, hfp⟩
  · intro t ht hact hfh
    have htn : t < μs.length := by exact_mod_cast ht
    have hstep := hval t htn
    rw [hact] at hstep
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at hstep
    have hpc1 : (st (t + 1)).pcH = .checkReadTh := by
      rw [← hstep.2]; simp [hfh]
    have hpcEnd : (st μs.length).pcH = .checkReadFh ∨ (st μs.length).pcH = .remDeq := by
      rw [hstEnd]; exact hq.2
    obtain ⟨t', ht'1, ht'2, hfp⟩ :=
      exists_step_of_longCheck_exit hval (by omega) (le_refl _) (Or.inl hpc1) hpcEnd
    exact ⟨t', by omega, by exact_mod_cast ht'2, hfp⟩
  · intro t ht hact
    have htn : t < μs.length := by exact_mod_cast ht
    have hstep := hval t htn
    rw [hact] at hstep
    simp only [mailboxLTS, mailboxStep, Option.ite_none_right_eq_some, Option.some.injEq] at hstep
    have hpc1 : (st (t + 1)).pcH = .remWriteRn := by
      rw [← hstep.2]
    have hpcEnd : (st μs.length).pcH = .checkReadFh ∨ (st μs.length).pcH = .remDeq := by
      rw [hstEnd]; exact hq.2
    obtain ⟨t', ht'1, ht'2, hwf⟩ :=
      exists_step_of_rem_exit hval (by omega) (le_refl _) (Or.inl hpc1) hpcEnd
    exact ⟨t', by omega, by exact_mod_cast ht'2, hwf⟩

/-- Length of `ofFiniteExecution` equals `μs.length`. -/
theorem ofFiniteExecution_len {Letter : Type*} {μs : List (MailboxAction Letter)}
    {sEnd : MailboxState Letter} {sl : List (MailboxState Letter)}
    (hex : (mailboxLTS Letter).Execution MailboxState.init μs sEnd sl) (hq : sEnd.IsQuiescent) :
    (ofFiniteExecution hex hq).len = (μs.length : ℕ∞) := by rfl

/-- States of `ofFiniteExecution` at valid indices equal `sl[t]`. -/
theorem ofFiniteExecution_states {Letter : Type*} {μs : List (MailboxAction Letter)}
    {sEnd : MailboxState Letter} {sl : List (MailboxState Letter)}
    (hex : (mailboxLTS Letter).Execution MailboxState.init μs sEnd sl) (hq : sEnd.IsQuiescent)
    {t : ℕ} (ht : t < sl.length) :
    (ofFiniteExecution hex hq).states t = sl[t] := by
  unfold ofFiniteExecution
  exact dite_eq_left ht

/-- Actions of `ofFiniteExecution` at valid indices equal `μs[t]`. -/
theorem ofFiniteExecution_actions {Letter : Type*} {μs : List (MailboxAction Letter)}
    {sEnd : MailboxState Letter} {sl : List (MailboxState Letter)}
    (hex : (mailboxLTS Letter).Execution MailboxState.init μs sEnd sl) (hq : sEnd.IsQuiescent)
    {t : ℕ} (ht : t < μs.length) :
    (ofFiniteExecution hex hq).actions t = μs[t] := by
  unfold ofFiniteExecution
  exact dite_eq_left ht

/-- Construct an infinite `MailboxRun` from any `Cslib.LTS.OmegaExecution` starting at
`MailboxState.init` in which every started operation eventually completes. -/
def ofOmegaExecution {Letter : Type*}
    {ss : ωSequence (MailboxState Letter)} {μs : ωSequence (MailboxAction Letter)}
    (hex : (mailboxLTS Letter).OmegaExecution ss μs)
    (hinit : ss 0 = MailboxState.init)
    (hdel : ∀ t : ℕ, (∃ ℓ, μs t = .pEnq ℓ) → ∃ t' : ℕ, t < t' ∧ μs t' = .pWriteFp)
    (hchk : ∀ t : ℕ, μs t = .hCheckReadFh → (ss t).regFh = false →
      ∃ t' : ℕ, t < t' ∧ μs t' = .hCheckReadFp)
    (hrem : ∀ t : ℕ, μs t = .hRemDeq → ∃ t' : ℕ, t < t' ∧ μs t' = .hRemWriteFh) :
    MailboxRun Letter where
  len := ⊤
  states := ss
  actions := μs
  init := hinit
  valid := fun t _ ↦ hex t
  deliver_completes := fun t _ h ↦ by
    obtain ⟨t', ht', hact⟩ := hdel t h
    exact ⟨t', ht', WithTop.coe_lt_top t', hact⟩
  longCheck_completes := fun t _ h1 h2 ↦ by
    obtain ⟨t', ht', hact⟩ := hchk t h1 h2
    exact ⟨t', ht', WithTop.coe_lt_top t', hact⟩
  remove_completes := fun t _ h ↦ by
    obtain ⟨t', ht', hact⟩ := hrem t h
    exact ⟨t', ht', WithTop.coe_lt_top t', hact⟩

end MailboxRun

end Papers.arxiv_1307_5619
