module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Abraham, Gal Amram, "On the Mailbox
   Problem", arXiv:1307.5619, https://arxiv.org/abs/1307.5619. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_5619.Algorithm
public import Mathlib.Order.WithBot
public import Mathlib.Data.Set.Card

/-!
# Serial Register Semantics and Single-Step Invariants for the 6/4 Mailbox Algorithm

Provides the step-level counting, serial-register last-write (`ω`), stutter invariance, and
single-step state-update API for concrete `MailboxRun`s (`Section 1`, `main.tex:438–440`;
`Section 3`, `main.tex:794–868`).

## Main definitions

* `countBefore`: number of steps `< t` satisfying a decidable predicate.
* `lastIdxBefore`: serial-register last-write function `ω` returning values in `WithBot ℕ`
  (`⊥` = initial write in `I_p` / `I_h`, `↑w` = step `w`).
* `ActionTag`, `MailboxAction.tag`: `Letter`-independent decidable constructor tags.

## Main results

* `serial_register_val`: generic serial-register value theorem `Val(r) = Val(ω(r))`.
* `MailboxRun.regDn_eq_countBefore`, `MailboxRun.regRn_eq_countBefore`: exact counter invariants
  for `D_num`/`dn` and `R_num`/`rn`.
* `MailboxRun.regDn_serial`, `regTp_serial`, `regFp_serial`, `regRn_serial`, `regTh_serial`,
  `regFh_serial`: serial-register read/write semantics for all six shared registers.
-/

public section

namespace Papers.arxiv_1307_5619

/-! ### Generic counting and serial-register last-write (`ω`) API -/

/-- Number of indices `k < t` satisfying predicate `P`. -/
@[expose]
def countBefore (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
  | 0 => 0
  | t + 1 => countBefore P t + if P t then 1 else 0

/-- Base case of `countBefore`. -/
theorem countBefore_zero (P : ℕ → Prop) [DecidablePred P] : countBefore P 0 = 0 := rfl

/-- Step equation of `countBefore`. -/
theorem countBefore_succ (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    countBefore P (t + 1) = countBefore P t + if P t then 1 else 0 := rfl

/-- `countBefore P t` equals the cardinality of `{k | k < t ∧ P k}`. -/
theorem countBefore_eq_ncard (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    countBefore P t = {k : ℕ | k < t ∧ P k}.ncard := by
  induction t with
  | zero =>
    simp [countBefore]
  | succ t ih =>
    simp only [countBefore, ih]
    have hfin : {k : ℕ | k < t ∧ P k}.Finite :=
      (Set.finite_lt_nat t).subset (fun _ h ↦ h.1)
    by_cases hPt : P t
    · rw [ite_eq_left hPt]
      have hset : {k : ℕ | k < t + 1 ∧ P k} = insert t {k : ℕ | k < t ∧ P k} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨hk, hPk⟩
          by_cases hEq : k = t
          · exact Or.inl hEq
          · exact Or.inr ⟨by omega, hPk⟩
        · rintro (rfl | ⟨hk, hPk⟩)
          · exact ⟨by omega, hPt⟩
          · exact ⟨by omega, hPk⟩
      have hnot : t ∉ {k : ℕ | k < t ∧ P k} := fun h ↦ lt_irrefl t h.1
      rw [hset, Set.ncard_insert_of_notMem hnot hfin]
    · rw [ite_eq_right hPt, add_zero]
      have hset : {k : ℕ | k < t ∧ P k} = {k : ℕ | k < t + 1 ∧ P k} := by
        ext k
        simp only [Set.mem_ofPred_eq, and_congr_left_iff]
        intro hPk
        constructor
        · exact fun hk ↦ Nat.lt_succ_of_lt hk
        · intro hk
          have hne : k ≠ t := fun hEq ↦ hPt (hEq ▸ hPk)
          omega
      rw [hset]

/-- Monotonicity of `countBefore`. -/
theorem countBefore_mono (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (hab : a ≤ b) :
    countBefore P a ≤ countBefore P b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_refl _
  | succ k ih =>
    by_cases hEq : a = k + 1
    · subst hEq; exact le_refl _
    · have := ih (by omega)
      simp only [countBefore]
      omega

/-- Strict monotonicity of `countBefore` when an index `w` with `a ≤ w < b` satisfies `P`. -/
theorem countBefore_lt_of_between (P : ℕ → Prop) [DecidablePred P] {a w b : ℕ}
    (haw : a ≤ w) (hwb : w < b) (hPw : P w) :
    countBefore P a < countBefore P b := by
  have h1 : countBefore P a ≤ countBefore P w := countBefore_mono P haw
  have h2 : countBefore P w + 1 = countBefore P (w + 1) := by simp [countBefore, hPw]
  have h3 : countBefore P (w + 1) ≤ countBefore P b := countBefore_mono P (by omega)
  omega

/-- Constantness of `countBefore` when no index in `[a, b)` satisfies `P`. -/
theorem countBefore_eq_of_none (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (hab : a ≤ b)
    (hnone : ∀ k, a ≤ k → k < b → ¬ P k) :
    countBefore P a = countBefore P b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hEq : a = k + 1
    · subst hEq; rfl
    · have hk : ¬ P k := hnone k (by omega) (by omega)
      simp only [countBefore, ite_eq_right hk, add_zero]
      exact ih (by omega) (fun j hj1 hj2 ↦ hnone j hj1 (by omega))

/-- The last index `w < t` satisfying `P`, or `⊥` if no index `< t` satisfies `P` (models the
serial-register last-write function `ω`, with `⊥` for the initial write). -/
@[expose]
def lastIdxBefore (P : ℕ → Prop) [DecidablePred P] : ℕ → WithBot ℕ
  | 0 => ⊥
  | k + 1 => if P k then (k : WithBot ℕ) else lastIdxBefore P k

/-- `lastIdxBefore P t = ⊥` iff no `w < t` satisfies `P`. -/
theorem lastIdxBefore_eq_bot_iff (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    lastIdxBefore P t = ⊥ ↔ ∀ w < t, ¬ P w := by
  induction t with
  | zero => simp [lastIdxBefore]
  | succ k ih =>
    simp only [lastIdxBefore]
    by_cases hPk : P k
    · rw [ite_eq_left hPk]
      constructor
      · intro h; cases h
      · intro hall; exact (hall k (by omega) hPk).elim
    · rw [ite_eq_right hPk, ih]
      constructor
      · intro hall w hw
        by_cases hEq : w = k
        · subst hEq; exact hPk
        · exact hall w (by omega)
      · intro hall w hw
        exact hall w (by omega)

/-- `lastIdxBefore P t = ↑w` iff `w < t`, `P w`, and no `w'` with `w < w' < t` satisfies `P`. -/
theorem lastIdxBefore_eq_coe_iff (P : ℕ → Prop) [DecidablePred P] (t w : ℕ) :
    lastIdxBefore P t = (w : WithBot ℕ) ↔ w < t ∧ P w ∧ ∀ w', w < w' → w' < t → ¬ P w' := by
  induction t with
  | zero =>
    simp [lastIdxBefore]
  | succ k ih =>
    simp only [lastIdxBefore]
    by_cases hPk : P k
    · rw [ite_eq_left hPk]
      constructor
      · intro h
        have hkw : k = w := WithBot.coe_injective h
        subst hkw
        exact ⟨by omega, hPk, fun w' h1 h2 ↦ by omega⟩
      · rintro ⟨hwt, _, hnone⟩
        have hEq : k = w := by
          by_contra hne
          exact hnone k (by omega) (by omega) hPk
        subst hEq
        rfl
    · rw [ite_eq_right hPk, ih]
      constructor
      · rintro ⟨hwk, hPw, hnone⟩
        refine ⟨by omega, hPw, fun w' h1 h2 ↦ ?_⟩
        by_cases hEq : w' = k
        · subst hEq; exact hPk
        · exact hnone w' h1 (by omega)
      · rintro ⟨hwt, hPw, hnone⟩
        have hne : w ≠ k := fun hEq ↦ hPk (hEq ▸ hPw)
        exact ⟨by omega, hPw, fun w' h1 h2 ↦ hnone w' h1 (by omega)⟩

/-- If `w < t` and `P w`, then `(w : WithBot ℕ) ≤ lastIdxBefore P t`. -/
theorem coe_le_lastIdxBefore (P : ℕ → Prop) [DecidablePred P] {w t : ℕ}
    (hwt : w < t) (hPw : P w) : (w : WithBot ℕ) ≤ lastIdxBefore P t := by
  cases h : lastIdxBefore P t with
  | bot =>
    exact ((lastIdxBefore_eq_bot_iff P t).1 h w hwt hPw).elim
  | coe v =>
    obtain ⟨_, _, hnone⟩ := (lastIdxBefore_eq_coe_iff P t v).1 h
    have hwv : w ≤ v := by
      by_contra hgt
      exact hnone w (by omega) hwt hPw
    exact WithBot.coe_le_coe.2 hwv

/-- Monotonicity of `lastIdxBefore` in `t`. -/
theorem lastIdxBefore_mono (P : ℕ → Prop) [DecidablePred P] {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    lastIdxBefore P t₁ ≤ lastIdxBefore P t₂ := by
  cases h1 : lastIdxBefore P t₁ with
  | bot => exact bot_le
  | coe w =>
    obtain ⟨hw1, hPw, _⟩ := (lastIdxBefore_eq_coe_iff P t₁ w).1 h1
    exact coe_le_lastIdxBefore P (by omega) hPw

/-- Generic serial-register theorem (`Val(r) = Val(ω(r))`): if a state field starts at `initVal`
and changes only at steps `k` satisfying `P k` (taking value `writeVal k`), then its value at any
step `t` is determined by `lastIdxBefore P t`. -/
theorem serial_register_val {α : Type*} (P : ℕ → Prop) [DecidablePred P]
    (val : ℕ → α) (initVal : α) (writeVal : ℕ → α) (t : ℕ)
    (hinit : val 0 = initVal)
    (hstep : ∀ k < t, (P k → val (k + 1) = writeVal k) ∧ (¬ P k → val (k + 1) = val k)) :
    (lastIdxBefore P t = ⊥ → val t = initVal) ∧
    (∀ w : ℕ, lastIdxBefore P t = (w : WithBot ℕ) → val t = writeVal w) := by
  induction t with
  | zero =>
    refine ⟨fun _ ↦ hinit, fun w hw ↦ ?_⟩
    simp [lastIdxBefore] at hw
  | succ k ih =>
    have ihk := ih (fun j hj ↦ hstep j (by omega))
    have hsk := hstep k (by omega)
    constructor
    · intro hbot
      have hnotk : ¬ P k := (lastIdxBefore_eq_bot_iff P (k + 1)).1 hbot k (by omega)
      have hbotk : lastIdxBefore P k = ⊥ := by
        simpa [lastIdxBefore, hnotk] using hbot
      rw [hsk.2 hnotk, ihk.1 hbotk]
    · intro w hw
      by_cases hPk : P k
      · have hkw : k = w := by
          simp only [lastIdxBefore, ite_eq_left hPk] at hw
          exact WithBot.coe_injective hw
        subst hkw
        exact hsk.1 hPk
      · have hwk : lastIdxBefore P k = (w : WithBot ℕ) := by
          simpa [lastIdxBefore, hPk] using hw
        rw [hsk.2 hPk, ihk.2 w hwk]

/-! ### Action tags (decidable without `[DecidableEq Letter]`) -/

/-- Decidable tag of a `MailboxAction` constructor (independent of `Letter`). -/
inductive ActionTag where
  /-- Tag for `pEnq`. -/ | pEnq
  /-- Tag for `pWriteDn`. -/ | pWriteDn
  /-- Tag for `pReadTh`. -/ | pReadTh
  /-- Tag for `pWriteTp`. -/ | pWriteTp
  /-- Tag for `pReadRn`. -/ | pReadRn
  /-- Tag for `pWriteFp`. -/ | pWriteFp
  /-- Tag for `hCheckReadFh`. -/ | hCheckReadFh
  /-- Tag for `hCheckReadTh`. -/ | hCheckReadTh
  /-- Tag for `hCheckReadTp`. -/ | hCheckReadTp
  /-- Tag for `hCheckReadFp`. -/ | hCheckReadFp
  /-- Tag for `hRemDeq`. -/ | hRemDeq
  /-- Tag for `hRemWriteRn`. -/ | hRemWriteRn
  /-- Tag for `hRemReadTp`. -/ | hRemReadTp
  /-- Tag for `hRemWriteTh`. -/ | hRemWriteTh
  /-- Tag for `hRemReadDn`. -/ | hRemReadDn
  /-- Tag for `hRemWriteFh`. -/ | hRemWriteFh
  deriving DecidableEq, Repr

/-- Constructor tag of a `MailboxAction`. -/
@[expose]
def MailboxAction.tag {Letter : Type*} : MailboxAction Letter → ActionTag
  | .pEnq _ => .pEnq
  | .pWriteDn => .pWriteDn
  | .pReadTh => .pReadTh
  | .pWriteTp => .pWriteTp
  | .pReadRn => .pReadRn
  | .pWriteFp => .pWriteFp
  | .hCheckReadFh => .hCheckReadFh
  | .hCheckReadTh => .hCheckReadTh
  | .hCheckReadTp => .hCheckReadTp
  | .hCheckReadFp => .hCheckReadFp
  | .hRemDeq => .hRemDeq
  | .hRemWriteRn => .hRemWriteRn
  | .hRemReadTp => .hRemReadTp
  | .hRemWriteTh => .hRemWriteTh
  | .hRemReadDn => .hRemReadDn
  | .hRemWriteFh => .hRemWriteFh

theorem MailboxAction.tag_eq_pWriteDn_iff {Letter : Type*} (a : MailboxAction Letter) :
    a.tag = .pWriteDn ↔ a = .pWriteDn := by cases a <;> simp [MailboxAction.tag]

theorem MailboxAction.tag_eq_pWriteTp_iff {Letter : Type*} (a : MailboxAction Letter) :
    a.tag = .pWriteTp ↔ a = .pWriteTp := by cases a <;> simp [MailboxAction.tag]

theorem MailboxAction.tag_eq_pWriteFp_iff {Letter : Type*} (a : MailboxAction Letter) :
    a.tag = .pWriteFp ↔ a = .pWriteFp := by cases a <;> simp [MailboxAction.tag]

theorem MailboxAction.tag_eq_hCheckReadFh_iff {Letter : Type*} (a : MailboxAction Letter) :
    a.tag = .hCheckReadFh ↔ a = .hCheckReadFh := by cases a <;> simp [MailboxAction.tag]

theorem MailboxAction.tag_eq_hRemDeq_iff {Letter : Type*} (a : MailboxAction Letter) :
    a.tag = .hRemDeq ↔ a = .hRemDeq := by cases a <;> simp [MailboxAction.tag]

theorem MailboxAction.tag_eq_hRemWriteRn_iff {Letter : Type*} (a : MailboxAction Letter) :
    a.tag = .hRemWriteRn ↔ a = .hRemWriteRn := by cases a <;> simp [MailboxAction.tag]

theorem MailboxAction.tag_eq_hRemWriteTh_iff {Letter : Type*} (a : MailboxAction Letter) :
    a.tag = .hRemWriteTh ↔ a = .hRemWriteTh := by cases a <;> simp [MailboxAction.tag]

theorem MailboxAction.tag_eq_hRemWriteFh_iff {Letter : Type*} (a : MailboxAction Letter) :
    a.tag = .hRemWriteFh ↔ a = .hRemWriteFh := by cases a <;> simp [MailboxAction.tag]

/-- `pEnq` has tag `.pEnq`. -/
theorem MailboxAction.tag_pEnq {Letter : Type*} (ℓ : Letter) :
    (MailboxAction.pEnq ℓ).tag = .pEnq := rfl

/-- `hCheckReadFh` does not have tag `.hRemDeq`. -/
theorem MailboxAction.tag_hCheckReadFh_ne_hRemDeq {Letter : Type*} :
    (MailboxAction.hCheckReadFh : MailboxAction Letter).tag ≠ .hRemDeq := by
  intro h; cases h

/-! ### Step predicates, stutter invariance, and single-step updates on `MailboxRun` -/

namespace MailboxRun

variable {Letter : Type*} (H : MailboxRun Letter)

/-- Predicate: step `t` is a postman `pEnq` (start of a `deliver`). -/
@[expose]
def isPEnq (t : ℕ) : Prop := (H.actions t).tag = .pEnq

instance (t : ℕ) : Decidable (H.isPEnq t) := by
  unfold isPEnq; infer_instance

theorem isPEnq_iff_exists {t : ℕ} : H.isPEnq t ↔ ∃ ℓ, H.actions t = .pEnq ℓ := by
  unfold isPEnq
  cases H.actions t <;> simp [MailboxAction.tag]

/-- Step `t` satisfies `isPEnq` whenever `H.actions t = .pEnq ℓ`. -/
theorem isPEnq_of_eq {t : ℕ} {ℓ : Letter} (hact : H.actions t = .pEnq ℓ) : H.isPEnq t :=
  H.isPEnq_iff_exists.2 ⟨ℓ, hact⟩

/-- Step `t` does not satisfy `isPEnq` when `H.actions t` is a non-`pEnq` action. -/
theorem not_isPEnq_of_eq {t : ℕ} {a : MailboxAction Letter} (hact : H.actions t = a)
    (hne : ∀ ℓ, a ≠ .pEnq ℓ) : ¬ H.isPEnq t := by
  intro hp
  obtain ⟨ℓ, hℓ⟩ := H.isPEnq_iff_exists.1 hp
  exact hne ℓ (hact.symm.trans hℓ)

/-- Predicate: step `t` is a postman step (`(H.actions t).isPostman = true`). -/
@[expose]
def isPostmanStep (t : ℕ) : Prop := (H.actions t).isPostman = true

instance (t : ℕ) : Decidable (H.isPostmanStep t) := by
  unfold isPostmanStep; infer_instance

/-- Characterization of `isPostmanStep`. -/
theorem isPostmanStep_iff {t : ℕ} : H.isPostmanStep t ↔ (H.actions t).isPostman = true := Iff.rfl

/-- Step `t` is a postman step when its action has `isPostman = true`. -/
theorem isPostmanStep_of_eq {t : ℕ} {a : MailboxAction Letter} (hact : H.actions t = a)
    (hp : a.isPostman = true) : H.isPostmanStep t := by
  unfold isPostmanStep; rw [hact]; exact hp

/-- Predicate: step `t` is a homeowner step (`(H.actions t).isHomeowner = true`). -/
@[expose]
def isHomeownerStep (t : ℕ) : Prop := (H.actions t).isHomeowner = true

instance (t : ℕ) : Decidable (H.isHomeownerStep t) := by
  unfold isHomeownerStep; infer_instance

/-- Characterization of `isHomeownerStep`. -/
theorem isHomeownerStep_iff {t : ℕ} : H.isHomeownerStep t ↔ (H.actions t).isHomeowner = true :=
  Iff.rfl

/-- Step `t` is a homeowner step when its action has `isHomeowner = true`. -/
theorem isHomeownerStep_of_eq {t : ℕ} {a : MailboxAction Letter} (hact : H.actions t = a)
    (hh : a.isHomeowner = true) : H.isHomeownerStep t := by
  unfold isHomeownerStep; rw [hact]; exact hh

/-- Active step bound `(t : ℕ∞) < H.len`. -/
@[expose]
def active (t : ℕ) : Prop := (t : ℕ∞) < H.len

/-- Characterization of `active`. -/
theorem active_iff {t : ℕ} : H.active t ↔ (t : ℕ∞) < H.len := Iff.rfl

theorem active_of_lt {a b : ℕ} (hab : a < b) (hb : H.active b) : H.active a :=
  lt_trans (Nat.cast_lt.2 hab) hb

theorem active_of_le {a b : ℕ} (hab : a ≤ b) (hb : H.active b) : H.active a :=
  lt_of_le_of_lt (Nat.cast_le.2 hab) hb

/-- Step-invariance of postman state under non-postman steps. -/
theorem postman_stutter {t : ℕ} (ht : H.active t) (hnot : ¬ H.isPostmanStep t) :
    (H.states (t + 1)).pcP = (H.states t).pcP ∧
    (H.states (t + 1)).localDnP = (H.states t).localDnP ∧
    (H.states (t + 1)).localRnP = (H.states t).localRnP ∧
    (H.states (t + 1)).localTP = (H.states t).localTP ∧
    (H.states (t + 1)).regDn = (H.states t).regDn ∧
    (H.states (t + 1)).regTp = (H.states t).regTp ∧
    (H.states (t + 1)).regFp = (H.states t).regFp := by
  have htr := H.valid t ht
  have hf : (H.actions t).isPostman = false := Bool.eq_false_iff.2 hnot
  have hst := mailboxTr_postman_stutter htr hf
  have hpr := mailboxTr_reg_pres htr
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2,
    (hpr.1 (fun h ↦ by rw [h, MailboxAction.isPostman_pWriteDn] at hf; cases hf)).1,
    hpr.2.1 (fun h ↦ by rw [h, MailboxAction.isPostman_pWriteTp] at hf; cases hf),
    hpr.2.2.1 (fun h ↦ by rw [h, MailboxAction.isPostman_pWriteFp] at hf; cases hf)⟩

/-- Step-invariance of homeowner state under non-homeowner (i.e. postman) steps. -/
theorem homeowner_stutter {t : ℕ} (ht : H.active t) (hnot : ¬ H.isHomeownerStep t) :
    (H.states (t + 1)).pcH = (H.states t).pcH ∧
    (H.states (t + 1)).localFh = (H.states t).localFh ∧
    (H.states (t + 1)).localTh = (H.states t).localTh ∧
    (H.states (t + 1)).localTp = (H.states t).localTp ∧
    (H.states (t + 1)).localFp = (H.states t).localFp ∧
    (H.states (t + 1)).localRnH = (H.states t).localRnH ∧
    (H.states (t + 1)).localDnH = (H.states t).localDnH ∧
    (H.states (t + 1)).localTH = (H.states t).localTH ∧
    (H.states (t + 1)).regRn = (H.states t).regRn ∧
    (H.states (t + 1)).regTh = (H.states t).regTh ∧
    (H.states (t + 1)).regFh = (H.states t).regFh := by
  have htr := H.valid t ht
  have hf : (H.actions t).isHomeowner = false := Bool.eq_false_iff.2 hnot
  have hst := mailboxTr_homeowner_stutter htr hf
  have hpr := mailboxTr_reg_pres htr
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1,
    hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2,
    (hpr.2.2.2.1 (fun h ↦ by rw [h, MailboxAction.isHomeowner_hRemWriteRn] at hf; cases hf)).1,
    hpr.2.2.2.2.1 (fun h ↦ by rw [h, MailboxAction.isHomeowner_hRemWriteTh] at hf; cases hf),
    hpr.2.2.2.2.2 (fun h ↦ by rw [h, MailboxAction.isHomeowner_hRemWriteFh] at hf; cases hf)⟩

/-- Multi-step stutter invariance of postman state when no postman step occurs in `[a, b)`. -/
theorem postman_stutter_range {a b : ℕ} (hab : a ≤ b) (hb : ∀ k, a ≤ k → k < b → H.active k)
    (hnone : ∀ k, a ≤ k → k < b → ¬ H.isPostmanStep k) :
    (H.states b).pcP = (H.states a).pcP ∧
    (H.states b).localDnP = (H.states a).localDnP ∧
    (H.states b).localRnP = (H.states a).localRnP ∧
    (H.states b).localTP = (H.states a).localTP ∧
    (H.states b).regDn = (H.states a).regDn ∧
    (H.states b).regTp = (H.states a).regTp ∧
    (H.states b).regFp = (H.states a).regFp := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    by_cases hEq : a = k + 1
    · subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have ihk := ih (by omega) (fun j h1 h2 ↦ hb j h1 (by omega))
        (fun j h1 h2 ↦ hnone j h1 (by omega))
      have hsk := H.postman_stutter (hb k (by omega) (by omega)) (hnone k (by omega) (by omega))
      exact ⟨hsk.1.trans ihk.1, hsk.2.1.trans ihk.2.1, hsk.2.2.1.trans ihk.2.2.1,
        hsk.2.2.2.1.trans ihk.2.2.2.1, hsk.2.2.2.2.1.trans ihk.2.2.2.2.1,
        hsk.2.2.2.2.2.1.trans ihk.2.2.2.2.2.1, hsk.2.2.2.2.2.2.trans ihk.2.2.2.2.2.2⟩

/-- Multi-step stutter invariance of homeowner state when no homeowner step occurs in `[a, b)`. -/
theorem homeowner_stutter_range {a b : ℕ} (hab : a ≤ b) (hb : ∀ k, a ≤ k → k < b → H.active k)
    (hnone : ∀ k, a ≤ k → k < b → ¬ H.isHomeownerStep k) :
    (H.states b).pcH = (H.states a).pcH ∧
    (H.states b).localFh = (H.states a).localFh ∧
    (H.states b).localTh = (H.states a).localTh ∧
    (H.states b).localTp = (H.states a).localTp ∧
    (H.states b).localFp = (H.states a).localFp ∧
    (H.states b).localRnH = (H.states a).localRnH ∧
    (H.states b).localDnH = (H.states a).localDnH ∧
    (H.states b).localTH = (H.states a).localTH ∧
    (H.states b).regRn = (H.states a).regRn ∧
    (H.states b).regTh = (H.states a).regTh ∧
    (H.states b).regFh = (H.states a).regFh := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    by_cases hEq : a = k + 1
    · subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have ihk := ih (by omega) (fun j h1 h2 ↦ hb j h1 (by omega))
        (fun j h1 h2 ↦ hnone j h1 (by omega))
      have hsk := H.homeowner_stutter (hb k (by omega) (by omega)) (hnone k (by omega) (by omega))
      exact ⟨hsk.1.trans ihk.1, hsk.2.1.trans ihk.2.1, hsk.2.2.1.trans ihk.2.2.1,
        hsk.2.2.2.1.trans ihk.2.2.2.1, hsk.2.2.2.2.1.trans ihk.2.2.2.2.1,
        hsk.2.2.2.2.2.1.trans ihk.2.2.2.2.2.1, hsk.2.2.2.2.2.2.1.trans ihk.2.2.2.2.2.2.1,
        hsk.2.2.2.2.2.2.2.1.trans ihk.2.2.2.2.2.2.2.1,
        hsk.2.2.2.2.2.2.2.2.1.trans ihk.2.2.2.2.2.2.2.2.1,
        hsk.2.2.2.2.2.2.2.2.2.1.trans ihk.2.2.2.2.2.2.2.2.2.1,
        hsk.2.2.2.2.2.2.2.2.2.2.trans ihk.2.2.2.2.2.2.2.2.2.2⟩

/-- Unique postman action enabled at each `PostmanPC`. -/
theorem postman_action_of_pc {t : ℕ} (ht : H.active t) (hp : H.isPostmanStep t) :
    ((H.states t).pcP = .enq → H.isPEnq t) ∧
    ((H.states t).pcP = .writeDn → H.actions t = .pWriteDn) ∧
    ((H.states t).pcP = .readTh → H.actions t = .pReadTh) ∧
    ((H.states t).pcP = .writeTp → H.actions t = .pWriteTp) ∧
    ((H.states t).pcP = .readRn → H.actions t = .pReadRn) ∧
    ((H.states t).pcP = .writeFp → H.actions t = .pWriteFp) := by
  have ha := mailboxTr_postman_action_of_pc (H.valid t ht) hp
  exact ⟨fun h ↦ H.isPEnq_iff_exists.2 (ha.1 h), ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1,
    ha.2.2.2.2.2⟩

/-- Unique homeowner action enabled at each `HomeownerPC`. -/
theorem homeowner_action_of_pc {t : ℕ} (ht : H.active t) (hh : H.isHomeownerStep t) :
    ((H.states t).pcH = .checkReadFh → H.actions t = .hCheckReadFh) ∧
    ((H.states t).pcH = .checkReadTh → H.actions t = .hCheckReadTh) ∧
    ((H.states t).pcH = .checkReadTp → H.actions t = .hCheckReadTp) ∧
    ((H.states t).pcH = .checkReadFp → H.actions t = .hCheckReadFp) ∧
    ((H.states t).pcH = .remDeq → H.actions t = .hRemDeq) ∧
    ((H.states t).pcH = .remWriteRn → H.actions t = .hRemWriteRn) ∧
    ((H.states t).pcH = .remReadTp → H.actions t = .hRemReadTp) ∧
    ((H.states t).pcH = .remWriteTh → H.actions t = .hRemWriteTh) ∧
    ((H.states t).pcH = .remReadDn → H.actions t = .hRemReadDn) ∧
    ((H.states t).pcH = .remWriteFh → H.actions t = .hRemWriteFh) :=
  mailboxTr_homeowner_action_of_pc (H.valid t ht) hh

/-- Exact state-update equations for `pEnq`. -/
theorem step_pEnq {t : ℕ} {ℓ : Letter} (ht : H.active t) (hact : H.actions t = .pEnq ℓ) :
    (H.states t).pcP = .enq ∧
    (H.states (t + 1)).pcP = .writeDn ∧
    (H.states (t + 1)).localDnP = (H.states t).localDnP ∧
    (H.states (t + 1)).queue = (H.states t).queue ++ [ℓ] := by
  rcases mailboxTr_pEnq (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl⟩

/-- Exact state-update equations for `pWriteDn`. -/
theorem step_pWriteDn {t : ℕ} (ht : H.active t) (hact : H.actions t = .pWriteDn) :
    (H.states t).pcP = .writeDn ∧
    (H.states (t + 1)).pcP = .readTh ∧
    (H.states (t + 1)).localDnP = (H.states t).localDnP + 1 ∧
    (H.states (t + 1)).regDn = (H.states t).localDnP + 1 := by
  rcases mailboxTr_pWriteDn (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl⟩

/-- Exact state-update equations for `pReadTh`. -/
theorem step_pReadTh {t : ℕ} (ht : H.active t) (hact : H.actions t = .pReadTh) :
    (H.states t).pcP = .readTh ∧
    (H.states (t + 1)).pcP = .writeTp ∧
    (H.states (t + 1)).localDnP = (H.states t).localDnP ∧
    (H.states (t + 1)).localTP = (H.states t).regTh := by
  rcases mailboxTr_pReadTh (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl⟩

/-- Exact state-update equations for `pWriteTp`. -/
theorem step_pWriteTp {t : ℕ} (ht : H.active t) (hact : H.actions t = .pWriteTp) :
    (H.states t).pcP = .writeTp ∧
    (H.states (t + 1)).pcP = .readRn ∧
    (H.states (t + 1)).localDnP = (H.states t).localDnP ∧
    (H.states (t + 1)).localTP = (H.states t).localTP ∧
    (H.states (t + 1)).regTp = flipColor (H.states t).localTP := by
  rcases mailboxTr_pWriteTp (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl, rfl⟩

/-- Exact state-update equations for `pReadRn`. -/
theorem step_pReadRn {t : ℕ} (ht : H.active t) (hact : H.actions t = .pReadRn) :
    (H.states t).pcP = .readRn ∧
    (H.states (t + 1)).pcP = .writeFp ∧
    (H.states (t + 1)).localDnP = (H.states t).localDnP ∧
    (H.states (t + 1)).localTP = (H.states t).localTP ∧
    (H.states (t + 1)).localRnP = (H.states t).regRn := by
  rcases mailboxTr_pReadRn (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl, rfl⟩

/-- Exact state-update equations for `pWriteFp`. -/
theorem step_pWriteFp {t : ℕ} (ht : H.active t) (hact : H.actions t = .pWriteFp) :
    (H.states t).pcP = .writeFp ∧
    (H.states (t + 1)).pcP = .enq ∧
    (H.states (t + 1)).regFp =
      if (H.states t).localRnP < (H.states t).localDnP
      then colorToFp (flipColor (H.states t).localTP) else fpEmpty := by
  rcases mailboxTr_pWriteFp (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl⟩

/-- Exact state-update equations for `hCheckReadFh`. -/
theorem step_hCheckReadFh {t : ℕ} (ht : H.active t) (hact : H.actions t = .hCheckReadFh) :
    (H.states t).pcH = .checkReadFh ∧
    (H.states (t + 1)).localFh = (H.states t).regFh ∧
    (H.states (t + 1)).pcH = if (H.states t).regFh then .remDeq else .checkReadTh := by
  rcases mailboxTr_hCheckReadFh (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl⟩

/-- Exact state-update equations for `hCheckReadTh`. -/
theorem step_hCheckReadTh {t : ℕ} (ht : H.active t) (hact : H.actions t = .hCheckReadTh) :
    (H.states t).pcH = .checkReadTh ∧
    (H.states (t + 1)).localTh = (H.states t).regTh ∧
    (H.states (t + 1)).pcH = .checkReadTp := by
  rcases mailboxTr_hCheckReadTh (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl⟩

/-- Exact state-update equations for `hCheckReadTp`. -/
theorem step_hCheckReadTp {t : ℕ} (ht : H.active t) (hact : H.actions t = .hCheckReadTp) :
    (H.states t).pcH = .checkReadTp ∧
    (H.states (t + 1)).localTh = (H.states t).localTh ∧
    (H.states (t + 1)).localTp = (H.states t).regTp ∧
    (H.states (t + 1)).pcH = .checkReadFp := by
  rcases mailboxTr_hCheckReadTp (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl⟩

/-- Exact state-update equations for `hCheckReadFp`. -/
theorem step_hCheckReadFp {t : ℕ} (ht : H.active t) (hact : H.actions t = .hCheckReadFp) :
    (H.states t).pcH = .checkReadFp ∧
    (H.states (t + 1)).localFp = (H.states t).regFp ∧
    (H.states (t + 1)).pcH =
      if decide ((H.states t).localTp ≠ (H.states t).localTh ∧
        (H.states t).regFp = colorToFp (H.states t).localTp)
      then .remDeq else .checkReadFh := by
  rcases mailboxTr_hCheckReadFp (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl⟩

/-- Exact state-update equations for `hRemDeq`. -/
theorem step_hRemDeq {t : ℕ} (ht : H.active t) (hact : H.actions t = .hRemDeq) :
    (H.states t).pcH = .remDeq ∧
    (H.states (t + 1)).pcH = .remWriteRn ∧
    (H.states (t + 1)).localRnH = (H.states t).localRnH ∧
    (H.states (t + 1)).queue = (H.states t).queue.tail := by
  rcases mailboxTr_hRemDeq (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl⟩

/-- Exact state-update equations for `hRemWriteRn`. -/
theorem step_hRemWriteRn {t : ℕ} (ht : H.active t) (hact : H.actions t = .hRemWriteRn) :
    (H.states t).pcH = .remWriteRn ∧
    (H.states (t + 1)).pcH = .remReadTp ∧
    (H.states (t + 1)).localRnH = (H.states t).localRnH + 1 ∧
    (H.states (t + 1)).regRn = (H.states t).localRnH + 1 := by
  rcases mailboxTr_hRemWriteRn (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl⟩

/-- Exact state-update equations for `hRemReadTp`. -/
theorem step_hRemReadTp {t : ℕ} (ht : H.active t) (hact : H.actions t = .hRemReadTp) :
    (H.states t).pcH = .remReadTp ∧
    (H.states (t + 1)).pcH = .remWriteTh ∧
    (H.states (t + 1)).localRnH = (H.states t).localRnH ∧
    (H.states (t + 1)).localTH = (H.states t).regTp := by
  rcases mailboxTr_hRemReadTp (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl⟩

/-- Exact state-update equations for `hRemWriteTh`. -/
theorem step_hRemWriteTh {t : ℕ} (ht : H.active t) (hact : H.actions t = .hRemWriteTh) :
    (H.states t).pcH = .remWriteTh ∧
    (H.states (t + 1)).pcH = .remReadDn ∧
    (H.states (t + 1)).localRnH = (H.states t).localRnH ∧
    (H.states (t + 1)).regTh = (H.states t).localTH := by
  rcases mailboxTr_hRemWriteTh (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl⟩

/-- Exact state-update equations for `hRemReadDn`. -/
theorem step_hRemReadDn {t : ℕ} (ht : H.active t) (hact : H.actions t = .hRemReadDn) :
    (H.states t).pcH = .remReadDn ∧
    (H.states (t + 1)).pcH = .remWriteFh ∧
    (H.states (t + 1)).localRnH = (H.states t).localRnH ∧
    (H.states (t + 1)).localDnH = (H.states t).regDn := by
  rcases mailboxTr_hRemReadDn (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl, rfl⟩

/-- Exact state-update equations for `hRemWriteFh`. -/
theorem step_hRemWriteFh {t : ℕ} (ht : H.active t) (hact : H.actions t = .hRemWriteFh) :
    (H.states t).pcH = .remWriteFh ∧
    (H.states (t + 1)).pcH = .checkReadFh ∧
    (H.states (t + 1)).regFh = decide ((H.states t).localRnH < (H.states t).localDnH) := by
  rcases mailboxTr_hRemWriteFh (hact ▸ H.valid t ht) with ⟨hpc, hst⟩
  rw [hst]; exact ⟨hpc, rfl, rfl⟩

/-! ### Global register counters and serial-register characterizations -/

/-- `localDnP` and `regDn` both always equal the number of `pWriteDn` steps before `t`. -/
theorem regDn_eq_countBefore (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.states t).localDnP = countBefore (fun k ↦ (H.actions k).tag = .pWriteDn) t ∧
    (H.states t).regDn = countBefore (fun k ↦ (H.actions k).tag = .pWriteDn) t := by
  induction t with
  | zero =>
    rw [H.init]
    exact ⟨MailboxState.init_fields.2.2.2.2.2.2.2.2.1, MailboxState.init_fields.1⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj ↦ ht j (by omega))
    simp only [countBefore]
    by_cases htag : (H.actions k).tag = .pWriteDn
    · have hact := (MailboxAction.tag_eq_pWriteDn_iff _).1 htag
      have hs := H.step_pWriteDn (ht k (by omega)) hact
      simp only [htag, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    · have hne : H.actions k ≠ .pWriteDn :=
        fun h ↦ htag ((MailboxAction.tag_eq_pWriteDn_iff _).2 h)
      have hpr := (mailboxTr_reg_pres (H.valid k (ht k (by omega)))).1 hne
      simp only [htag, ↓reduceIte, add_zero]
      exact ⟨hpr.2.trans ih1, hpr.1.trans ih2⟩

/-- `localRnH` and `regRn` both always equal the number of `hRemWriteRn` steps before `t`. -/
theorem regRn_eq_countBefore (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.states t).localRnH = countBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) t ∧
    (H.states t).regRn = countBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) t := by
  induction t with
  | zero =>
    rw [H.init]
    exact ⟨MailboxState.init_fields.2.2.2.2.2.2.2.2.2.2, MailboxState.init_fields.2.2.2.1⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj ↦ ht j (by omega))
    simp only [countBefore]
    by_cases htag : (H.actions k).tag = .hRemWriteRn
    · have hact := (MailboxAction.tag_eq_hRemWriteRn_iff _).1 htag
      have hs := H.step_hRemWriteRn (ht k (by omega)) hact
      simp only [htag, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    · have hne : H.actions k ≠ .hRemWriteRn :=
        fun h ↦ htag ((MailboxAction.tag_eq_hRemWriteRn_iff _).2 h)
      have hpr := (mailboxTr_reg_pres (H.valid k (ht k (by omega)))).2.2.2.1 hne
      simp only [htag, ↓reduceIte, add_zero]
      exact ⟨hpr.2.trans ih1, hpr.1.trans ih2⟩

/-- Helper: single-step preservation of any register under actions other than its unique writer. -/
private theorem reg_serial_of_writer {α : Type*} (tag : ActionTag)
    (proj : MailboxState Letter → α) (initVal : α) (t : ℕ)
    (hinit : proj MailboxState.init = initVal)
    (hpres : ∀ (s s' : MailboxState Letter) (a : MailboxAction Letter),
      (mailboxLTS Letter).Tr s a s' → a.tag ≠ tag → proj s' = proj s)
    (ht : ∀ k < t, H.active k) :
    (lastIdxBefore (fun k ↦ (H.actions k).tag = tag) t = ⊥ → proj (H.states t) = initVal) ∧
    (∀ w : ℕ, lastIdxBefore (fun k ↦ (H.actions k).tag = tag) t = ↑w →
      proj (H.states t) = proj (H.states (w + 1))) :=
  serial_register_val (fun k ↦ (H.actions k).tag = tag)
    (fun k ↦ proj (H.states k)) initVal (fun w ↦ proj (H.states (w + 1))) t
    (by rw [H.init]; exact hinit)
    (fun k hk ↦ ⟨fun _ ↦ rfl, fun hne ↦ hpres _ _ _ (H.valid k (ht k hk)) hne⟩)

/-- Serial-register characterization of `D_num` (`regDn`). -/
theorem regDn_serial (t : ℕ) (ht : ∀ k < t, H.active k) :
    (lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteDn) t = ⊥ → (H.states t).regDn = 0) ∧
    (∀ w : ℕ, lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteDn) t = ↑w →
      (H.states t).regDn = (H.states (w + 1)).regDn) :=
  H.reg_serial_of_writer .pWriteDn MailboxState.regDn 0 t rfl (fun _ _ a htr hne ↦
    ((mailboxTr_reg_pres htr).1 (fun h ↦ hne ((MailboxAction.tag_eq_pWriteDn_iff a).2 h))).1) ht

/-- Serial-register characterization of `T_P` (`regTp`). -/
theorem regTp_serial (t : ℕ) (ht : ∀ k < t, H.active k) :
    (lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteTp) t = ⊥ → (H.states t).regTp = 0) ∧
    (∀ w : ℕ, lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteTp) t = ↑w →
      (H.states t).regTp = (H.states (w + 1)).regTp) :=
  H.reg_serial_of_writer .pWriteTp MailboxState.regTp 0 t rfl (fun _ _ a htr hne ↦
    (mailboxTr_reg_pres htr).2.1 (fun h ↦ hne ((MailboxAction.tag_eq_pWriteTp_iff a).2 h))) ht

/-- Serial-register characterization of `F_P` (`regFp`). -/
theorem regFp_serial (t : ℕ) (ht : ∀ k < t, H.active k) :
    (lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteFp) t = ⊥ →
      (H.states t).regFp = fpEmpty) ∧
    (∀ w : ℕ, lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteFp) t = ↑w →
      (H.states t).regFp = (H.states (w + 1)).regFp) :=
  H.reg_serial_of_writer .pWriteFp MailboxState.regFp fpEmpty t rfl (fun _ _ a htr hne ↦
    (mailboxTr_reg_pres htr).2.2.1 (fun h ↦ hne ((MailboxAction.tag_eq_pWriteFp_iff a).2 h))) ht

/-- Serial-register characterization of `R_num` (`regRn`). -/
theorem regRn_serial (t : ℕ) (ht : ∀ k < t, H.active k) :
    (lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) t = ⊥ →
      (H.states t).regRn = 0) ∧
    (∀ w : ℕ, lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) t = ↑w →
      (H.states t).regRn = (H.states (w + 1)).regRn) :=
  H.reg_serial_of_writer .hRemWriteRn MailboxState.regRn 0 t rfl (fun _ _ a htr hne ↦
    ((mailboxTr_reg_pres htr).2.2.2.1
      (fun h ↦ hne ((MailboxAction.tag_eq_hRemWriteRn_iff a).2 h))).1) ht

/-- Serial-register characterization of `T_H` (`regTh`). -/
theorem regTh_serial (t : ℕ) (ht : ∀ k < t, H.active k) :
    (lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteTh) t = ⊥ →
      (H.states t).regTh = 0) ∧
    (∀ w : ℕ, lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteTh) t = ↑w →
      (H.states t).regTh = (H.states (w + 1)).regTh) :=
  H.reg_serial_of_writer .hRemWriteTh MailboxState.regTh 0 t rfl (fun _ _ a htr hne ↦
    (mailboxTr_reg_pres htr).2.2.2.2.1
      (fun h ↦ hne ((MailboxAction.tag_eq_hRemWriteTh_iff a).2 h))) ht

/-- Serial-register characterization of `F_H` (`regFh`). -/
theorem regFh_serial (t : ℕ) (ht : ∀ k < t, H.active k) :
    (lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteFh) t = ⊥ →
      (H.states t).regFh = false) ∧
    (∀ w : ℕ, lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteFh) t = ↑w →
      (H.states t).regFh = (H.states (w + 1)).regFh) :=
  H.reg_serial_of_writer .hRemWriteFh MailboxState.regFh false t rfl (fun _ _ a htr hne ↦
    (mailboxTr_reg_pres htr).2.2.2.2.2
      (fun h ↦ hne ((MailboxAction.tag_eq_hRemWriteFh_iff a).2 h))) ht

end MailboxRun

end Papers.arxiv_1307_5619
