module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Abraham, Gal Amram, "On the Mailbox
   Problem", arXiv:1307.5619, https://arxiv.org/abs/1307.5619. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_5619.RunStructure

/-!
# Extended Run Structure Functions (`I_p`, `I_h`, `α`, `pre_rem`, `ρ`, Numbers, and Colors)

Constructs the extended postman (`I_p` + `deliver`s) and extended homeowner (`I_h` + `remove`s)
operation domains, the serial-register owner maps `[ω(r)]` for all six shared registers, the
delivery and removal numbers `dn` / `rn`, operation colors and positivity predicates, and the key
functions `α`, `pre_rem` (Definition `HN1`), and `ρ` (Definition `HN2`) of Section 3
(`main.tex:844–965`).

## Main definitions

* `MailboxRun.ExtDeliver`, `MailboxRun.ExtRemove`: extended postman and homeowner removal domains.
* `MailboxRun.ownerOfWriteDn`, `ownerOfWriteTp`, `ownerOfWriteFp`, `ownerOfWriteRn`,
  `ownerOfWriteTh`, `ownerOfWriteFh`: serial-register owner maps `[ω(r)]`.
* `MailboxRun.opDn`, `MailboxRun.opRn`: delivery and removal numbers.
* `MailboxRun.alphaRemove`, `MailboxRun.alphaDeliver`: reader maps `α(R)` and `α(D)`.
* `MailboxRun.preRem`: Definition `HN1` (`pre_rem(C)`).
* `MailboxRun.rhoExt`, `MailboxRun.rho`: Definition `HN2` (`ρ(C)`).

## Main results

* `MailboxRun.regDn_at_w1_eq_opDn`, `MailboxRun.regRn_at_w1_eq_opRn`: register counter alignment.
* `MailboxRun.regDn_eq_owner_dn`, `regRn_eq_owner_rn`, `regTp_eq_owner_color`,
  `regTh_eq_owner_color`, `regFp_eq_owner`, `regFh_eq_true_iff_owner_isPos`: serial register values
  expressed directly in terms of owning operations.
* `MailboxRun.preRem_spec`, `MailboxRun.preRem_rn_eq_opRn`,
  `MailboxRun.ownerOfWriteTh_at_longCheck_r1`: characterization of `pre_rem(C)` and Eq. `(ERN)`.
-/

public section

namespace Papers.arxiv_1307_5619

namespace MailboxRun

variable {Letter : Type*} (H : MailboxRun Letter)

/-! ### Extended postman (`I_p` + `deliver`) and homeowner (`I_h` + `remove`) domains -/

/-- Extended postman operation domain (`Section 3`, `main.tex:844–866`): either the initial write
event `I_p` (`initP`) or a completed `deliver` operation `D`. -/
inductive ExtDeliver (H : MailboxRun Letter) where
  /-- Assumed initial postman event `I_p` initializing `D_num := 0, T_P := 0, F_P := 2`. -/
  | initP : ExtDeliver H
  /-- Completed `deliver` operation execution `D`. -/
  | ofDeliver (D : RunOp H) (hD : D.kind = .deliver) : ExtDeliver H

/-- Extended homeowner removal domain (`Section 3`, `main.tex:844–886`): either the initial write
event `I_h` (`initH`) or a completed `remove` operation `R`. -/
inductive ExtRemove (H : MailboxRun Letter) where
  /-- Assumed initial homeowner event `I_h` initializing `R_num := 0, T_H := 0, F_H := false`. -/
  | initH : ExtRemove H
  /-- Completed `remove` operation execution `R`. -/
  | ofRemove (R : RunOp H) (hR : R.kind = .remove) : ExtRemove H

/-- Start timestamp position in `WithBot ℕ` for `ExtDeliver` (`⊥` for `I_p`, `↑D.start` for `D`). -/
@[expose]
def ExtDeliver.pos : ExtDeliver H → WithBot ℕ
  | .initP => ⊥
  | .ofDeliver D _ => (D.start : WithBot ℕ)

/-- `w1` (`pWriteDn`) position in `WithBot ℕ` for `ExtDeliver`. -/
noncomputable def ExtDeliver.w1Pos : ExtDeliver H → WithBot ℕ
  | .initP => ⊥
  | .ofDeliver D hD => ((D.deliverTuple H hD).w1 : WithBot ℕ)

/-- `w2` (`pWriteTp`) position in `WithBot ℕ` for `ExtDeliver`. -/
noncomputable def ExtDeliver.w2Pos : ExtDeliver H → WithBot ℕ
  | .initP => ⊥
  | .ofDeliver D hD => ((D.deliverTuple H hD).w2 : WithBot ℕ)

/-- `w3` (`pWriteFp`) position in `WithBot ℕ` for `ExtDeliver`. -/
noncomputable def ExtDeliver.w3Pos : ExtDeliver H → WithBot ℕ
  | .initP => ⊥
  | .ofDeliver D hD => ((D.deliverTuple H hD).w3 : WithBot ℕ)

/-- Strict order on `ExtDeliver H` (`I_p < D`, and `D₁ < D₂` by real-time order). -/
@[expose]
def ExtDeliver.lt (e₁ e₂ : ExtDeliver H) : Prop :=
  e₁.pos H < e₂.pos H

/-- Non-strict order on `ExtDeliver H`. -/
@[expose]
def ExtDeliver.le (e₁ e₂ : ExtDeliver H) : Prop :=
  e₁.pos H ≤ e₂.pos H

/-- Start timestamp position in `WithBot ℕ` for `ExtRemove` (`⊥` for `I_h`, `↑R.start` for `R`). -/
@[expose]
def ExtRemove.pos : ExtRemove H → WithBot ℕ
  | .initH => ⊥
  | .ofRemove R _ => (R.start : WithBot ℕ)

/-- `w1` (`hRemWriteRn`) position in `WithBot ℕ` for `ExtRemove`. -/
noncomputable def ExtRemove.w1Pos : ExtRemove H → WithBot ℕ
  | .initH => ⊥
  | .ofRemove R hR => ((R.removeTuple H hR).w1 : WithBot ℕ)

/-- `w2` (`hRemWriteTh`) position in `WithBot ℕ` for `ExtRemove`. -/
noncomputable def ExtRemove.w2Pos : ExtRemove H → WithBot ℕ
  | .initH => ⊥
  | .ofRemove R hR => ((R.removeTuple H hR).w2 : WithBot ℕ)

/-- `w3` (`hRemWriteFh`) position in `WithBot ℕ` for `ExtRemove`. -/
noncomputable def ExtRemove.w3Pos : ExtRemove H → WithBot ℕ
  | .initH => ⊥
  | .ofRemove R hR => ((R.removeTuple H hR).w3 : WithBot ℕ)

/-- Strict order on `ExtRemove H` (`I_h < R`, and `R₁ < R₂` by real-time order). -/
@[expose]
def ExtRemove.lt (e₁ e₂ : ExtRemove H) : Prop :=
  e₁.pos H < e₂.pos H

/-- Non-strict order on `ExtRemove H`. -/
@[expose]
def ExtRemove.le (e₁ e₂ : ExtRemove H) : Prop :=
  e₁.pos H ≤ e₂.pos H

/-- `ExtDeliver.pos` is injective. -/
theorem ExtDeliver.pos_injective {e₁ e₂ : ExtDeliver H} (h : e₁.pos H = e₂.pos H) : e₁ = e₂ := by
  cases e₁ with
  | initP =>
    cases e₂ with
    | initP => rfl
    | ofDeliver D₂ hD₂ => simp [ExtDeliver.pos] at h
  | ofDeliver D₁ hD₁ =>
    cases e₂ with
    | initP => simp [ExtDeliver.pos] at h
    | ofDeliver D₂ hD₂ =>
      have hst : D₁.start = D₂.start := WithBot.coe_injective h
      have hEq : D₁ = D₂ := RunOp.ext hst
      subst hEq; rfl

/-- `ExtRemove.pos` is injective. -/
theorem ExtRemove.pos_injective {e₁ e₂ : ExtRemove H} (h : e₁.pos H = e₂.pos H) : e₁ = e₂ := by
  cases e₁ with
  | initH =>
    cases e₂ with
    | initH => rfl
    | ofRemove R₂ hR₂ => simp [ExtRemove.pos] at h
  | ofRemove R₁ hR₁ =>
    cases e₂ with
    | initH => simp [ExtRemove.pos] at h
    | ofRemove R₂ hR₂ =>
      have hst : R₁.start = R₂.start := WithBot.coe_injective h
      have hEq : R₁ = R₂ := RunOp.ext hst
      subst hEq; rfl

/-- Helper: ordering of two `DeliverTuple`s is uniform across all 6 step timestamps. -/
theorem deliverTuple_step_lt_iff {D₁ D₂ : DeliverTuple H} :
    (D₁.enq < D₂.enq ↔ D₁.w1 < D₂.w1) ∧
    (D₁.enq < D₂.enq ↔ D₁.w2 < D₂.w2) ∧
    (D₁.enq < D₂.enq ↔ D₁.w3 < D₂.w3) := by
  have ha1 := D₁.lt_enq_w1; have ha2 := D₁.lt_w1_r1; have ha3 := D₁.lt_r1_w2
  have ha4 := D₁.lt_w2_r2; have ha5 := D₁.lt_r2_w3
  have hb1 := D₂.lt_enq_w1; have hb2 := D₂.lt_w1_r1; have hb3 := D₂.lt_r1_w2
  have hb4 := D₂.lt_w2_r2; have hb5 := D₂.lt_r2_w3
  have hfwd : D₁.enq < D₂.enq → D₁.w3 < D₂.enq := H.deliverTuple_disjoint
  have hbwd : D₂.enq < D₁.enq → D₂.w3 < D₁.enq := H.deliverTuple_disjoint
  have heq : D₁.enq = D₂.enq → D₁.w1 = D₂.w1 ∧ D₁.w2 = D₂.w2 ∧ D₁.w3 = D₂.w3 := fun h ↦ by
    have hu := H.deliverTuple_unique h
    exact ⟨hu.1, hu.2.2.1, hu.2.2.2.2.1⟩
  refine ⟨⟨fun h ↦ by have := hfwd h; omega, fun h ↦ ?_⟩,
          ⟨fun h ↦ by have := hfwd h; omega, fun h ↦ ?_⟩,
          ⟨fun h ↦ by have := hfwd h; omega, fun h ↦ ?_⟩⟩
  · rcases lt_trichotomy D₁.enq D₂.enq with hlt | hEq | hgt
    · exact hlt
    · have := (heq hEq).1; omega
    · have := hbwd hgt; omega
  · rcases lt_trichotomy D₁.enq D₂.enq with hlt | hEq | hgt
    · exact hlt
    · have := (heq hEq).2.1; omega
    · have := hbwd hgt; omega
  · rcases lt_trichotomy D₁.enq D₂.enq with hlt | hEq | hgt
    · exact hlt
    · have := (heq hEq).2.2; omega
    · have := hbwd hgt; omega

/-- Helper: ordering of two `RemoveTuple`s is uniform across all 6 step timestamps. -/
theorem removeTuple_step_lt_iff {R₁ R₂ : RemoveTuple H} :
    (R₁.deq < R₂.deq ↔ R₁.w1 < R₂.w1) ∧
    (R₁.deq < R₂.deq ↔ R₁.w2 < R₂.w2) ∧
    (R₁.deq < R₂.deq ↔ R₁.w3 < R₂.w3) := by
  have ha1 := R₁.lt_deq_w1; have ha2 := R₁.lt_w1_r1; have ha3 := R₁.lt_r1_w2
  have ha4 := R₁.lt_w2_r2; have ha5 := R₁.lt_r2_w3
  have hb1 := R₂.lt_deq_w1; have hb2 := R₂.lt_w1_r1; have hb3 := R₂.lt_r1_w2
  have hb4 := R₂.lt_w2_r2; have hb5 := R₂.lt_r2_w3
  have hdisj : ∀ A B : RemoveTuple H, A.deq < B.deq → A.w3 < B.deq := by
    intro A B hlt
    have hA_lt : A.deq < A.w3 := by
      have := A.lt_deq_w1; have := A.lt_w1_r1; have := A.lt_r1_w2
      have := A.lt_w2_r2; have := A.lt_r2_w3; omega
    have hB_lt : B.deq < B.w3 := by
      have := B.lt_deq_w1; have := B.lt_w1_r1; have := B.lt_r1_w2
      have := B.lt_w2_r2; have := B.lt_r2_w3; omega
    have hAop : H.isOpStart A.deq := ⟨H.active_of_lt hA_lt A.w3_active, Or.inr (Or.inr A.act_deq)⟩
    have hBop : H.isOpStart B.deq := ⟨H.active_of_lt hB_lt B.w3_active, Or.inr (Or.inr B.act_deq)⟩
    let X : RunOp H := ⟨A.deq, hAop⟩
    let Y : RunOp H := ⟨B.deq, hBop⟩
    have hXR : X.kind = .remove := (X.kind_remove_iff H).2 A.act_deq
    have hYR : Y.kind = .remove := (Y.kind_remove_iff H).2 B.act_deq
    have hhd := H.homeowner_disjoint (X := X) (Y := Y) (by simp [hXR]) (by simp [hYR]) hlt
    rw [X.endTime_remove H hXR] at hhd
    have hu := H.removeTuple_unique (X.removeTuple_deq H hXR)
    change (X.removeTuple H hXR).w3 < B.deq at hhd
    omega
  have heq : R₁.deq = R₂.deq → R₁.w1 = R₂.w1 ∧ R₁.w2 = R₂.w2 ∧ R₁.w3 = R₂.w3 := fun h ↦ by
    have hu := H.removeTuple_unique h
    exact ⟨hu.1, hu.2.2.1, hu.2.2.2.2⟩
  refine ⟨⟨fun h ↦ by have := hdisj R₁ R₂ h; omega, fun h ↦ ?_⟩,
          ⟨fun h ↦ by have := hdisj R₁ R₂ h; omega, fun h ↦ ?_⟩,
          ⟨fun h ↦ by have := hdisj R₁ R₂ h; omega, fun h ↦ ?_⟩⟩
  · rcases lt_trichotomy R₁.deq R₂.deq with hlt | hEq | hgt
    · exact hlt
    · have := (heq hEq).1; omega
    · have := hdisj R₂ R₁ hgt; omega
  · rcases lt_trichotomy R₁.deq R₂.deq with hlt | hEq | hgt
    · exact hlt
    · have := (heq hEq).2.1; omega
    · have := hdisj R₂ R₁ hgt; omega
  · rcases lt_trichotomy R₁.deq R₂.deq with hlt | hEq | hgt
    · exact hlt
    · have := (heq hEq).2.2; omega
    · have := hdisj R₂ R₁ hgt; omega

/-- `ExtDeliver.lt` agrees with `<` on `w1Pos`, `w2Pos`, and `w3Pos`. -/
theorem ExtDeliver.lt_iff_wPos (e₁ e₂ : ExtDeliver H) :
    (e₁.lt H e₂ ↔ e₁.w1Pos H < e₂.w1Pos H) ∧
    (e₁.lt H e₂ ↔ e₁.w2Pos H < e₂.w2Pos H) ∧
    (e₁.lt H e₂ ↔ e₁.w3Pos H < e₂.w3Pos H) := by
  cases e₁ with
  | initP =>
    cases e₂ with
    | initP => simp [ExtDeliver.lt, ExtDeliver.pos, ExtDeliver.w1Pos, ExtDeliver.w2Pos,
        ExtDeliver.w3Pos]
    | ofDeliver D₂ hD₂ =>
      simp [ExtDeliver.lt, ExtDeliver.pos, ExtDeliver.w1Pos, ExtDeliver.w2Pos, ExtDeliver.w3Pos]
  | ofDeliver D₁ hD₁ =>
    cases e₂ with
    | initP =>
      simp [ExtDeliver.lt, ExtDeliver.pos, ExtDeliver.w1Pos, ExtDeliver.w2Pos, ExtDeliver.w3Pos]
    | ofDeliver D₂ hD₂ =>
      dsimp only [ExtDeliver.lt, ExtDeliver.pos, ExtDeliver.w1Pos, ExtDeliver.w2Pos,
        ExtDeliver.w3Pos]
      have h := H.deliverTuple_step_lt_iff (D₁ := D₁.deliverTuple H hD₁)
        (D₂ := D₂.deliverTuple H hD₂)
      rw [D₁.deliverTuple_enq H hD₁, D₂.deliverTuple_enq H hD₂] at h
      exact ⟨WithBot.coe_lt_coe.trans (h.1.trans WithBot.coe_lt_coe.symm),
             WithBot.coe_lt_coe.trans (h.2.1.trans WithBot.coe_lt_coe.symm),
             WithBot.coe_lt_coe.trans (h.2.2.trans WithBot.coe_lt_coe.symm)⟩

/-- `ExtDeliver.le` agrees with `≤` on `w1Pos`, `w2Pos`, and `w3Pos`. -/
theorem ExtDeliver.le_iff_wPos (e₁ e₂ : ExtDeliver H) :
    (e₁.le H e₂ ↔ e₁.w1Pos H ≤ e₂.w1Pos H) ∧
    (e₁.le H e₂ ↔ e₁.w2Pos H ≤ e₂.w2Pos H) ∧
    (e₁.le H e₂ ↔ e₁.w3Pos H ≤ e₂.w3Pos H) := by
  have hlt := e₂.lt_iff_wPos H e₁
  simp only [ExtDeliver.le, ExtDeliver.lt] at hlt ⊢
  exact ⟨by rw [← not_lt, ← not_lt, hlt.1],
         by rw [← not_lt, ← not_lt, hlt.2.1],
         by rw [← not_lt, ← not_lt, hlt.2.2]⟩

/-- `ExtRemove.lt` agrees with `<` on `w1Pos`, `w2Pos`, and `w3Pos`. -/
theorem ExtRemove.lt_iff_wPos (e₁ e₂ : ExtRemove H) :
    (e₁.lt H e₂ ↔ e₁.w1Pos H < e₂.w1Pos H) ∧
    (e₁.lt H e₂ ↔ e₁.w2Pos H < e₂.w2Pos H) ∧
    (e₁.lt H e₂ ↔ e₁.w3Pos H < e₂.w3Pos H) := by
  cases e₁ with
  | initH =>
    cases e₂ with
    | initH => simp [ExtRemove.lt, ExtRemove.pos, ExtRemove.w1Pos, ExtRemove.w2Pos,
        ExtRemove.w3Pos]
    | ofRemove R₂ hR₂ =>
      simp [ExtRemove.lt, ExtRemove.pos, ExtRemove.w1Pos, ExtRemove.w2Pos, ExtRemove.w3Pos]
  | ofRemove R₁ hR₁ =>
    cases e₂ with
    | initH =>
      simp [ExtRemove.lt, ExtRemove.pos, ExtRemove.w1Pos, ExtRemove.w2Pos, ExtRemove.w3Pos]
    | ofRemove R₂ hR₂ =>
      dsimp only [ExtRemove.lt, ExtRemove.pos, ExtRemove.w1Pos, ExtRemove.w2Pos, ExtRemove.w3Pos]
      have h := H.removeTuple_step_lt_iff (R₁ := R₁.removeTuple H hR₁)
        (R₂ := R₂.removeTuple H hR₂)
      rw [R₁.removeTuple_deq H hR₁, R₂.removeTuple_deq H hR₂] at h
      exact ⟨WithBot.coe_lt_coe.trans (h.1.trans WithBot.coe_lt_coe.symm),
             WithBot.coe_lt_coe.trans (h.2.1.trans WithBot.coe_lt_coe.symm),
             WithBot.coe_lt_coe.trans (h.2.2.trans WithBot.coe_lt_coe.symm)⟩

/-- `ExtRemove.le` agrees with `≤` on `w1Pos`, `w2Pos`, and `w3Pos`. -/
theorem ExtRemove.le_iff_wPos (e₁ e₂ : ExtRemove H) :
    (e₁.le H e₂ ↔ e₁.w1Pos H ≤ e₂.w1Pos H) ∧
    (e₁.le H e₂ ↔ e₁.w2Pos H ≤ e₂.w2Pos H) ∧
    (e₁.le H e₂ ↔ e₁.w3Pos H ≤ e₂.w3Pos H) := by
  have hlt := e₂.lt_iff_wPos H e₁
  simp only [ExtRemove.le, ExtRemove.lt] at hlt ⊢
  exact ⟨by rw [← not_lt, ← not_lt, hlt.1],
         by rw [← not_lt, ← not_lt, hlt.2.1],
         by rw [← not_lt, ← not_lt, hlt.2.2]⟩

/-! ### Owner maps `[ω(r)]` for all six shared registers -/

/-- Build a `RunOp H` of kind `.deliver` from a `DeliverTuple H`. -/
@[expose]
def DeliverTuple.toRunOp (D : DeliverTuple H) : RunOp H :=
  ⟨D.enq, ⟨H.active_of_lt (by
    have := D.lt_enq_w1; have := D.lt_w1_r1; have := D.lt_r1_w2
    have := D.lt_w2_r2; have := D.lt_r2_w3; omega) D.w3_active,
    Or.inl (H.isPEnq_of_eq D.act_enq)⟩⟩

/-- `DeliverTuple.toRunOp` always has kind `.deliver`. -/
theorem DeliverTuple.toRunOp_kind (D : DeliverTuple H) :
    (D.toRunOp H).kind = .deliver :=
  ((D.toRunOp H).kind_deliver_iff H).2 (H.isPEnq_of_eq D.act_enq)

/-- Build a `RunOp H` of kind `.remove` from a `RemoveTuple H`. -/
@[expose]
def RemoveTuple.toRunOp (R : RemoveTuple H) : RunOp H :=
  ⟨R.deq, ⟨H.active_of_lt (by
    have := R.lt_deq_w1; have := R.lt_w1_r1; have := R.lt_r1_w2
    have := R.lt_w2_r2; have := R.lt_r2_w3; omega) R.w3_active,
    Or.inr (Or.inr R.act_deq)⟩⟩

/-- `RemoveTuple.toRunOp` always has kind `.remove`. -/
theorem RemoveTuple.toRunOp_kind (R : RemoveTuple H) :
    (R.toRunOp H).kind = .remove :=
  ((R.toRunOp H).kind_remove_iff H).2 R.act_deq

/-- `[ω(r)]` for register `D_num` read at step `t`: last `deliver` writing `D_num` before `t`,
or `I_p` if none. -/
noncomputable def ownerOfWriteDn (t : ℕ) (ht : ∀ k < t, H.active k) : ExtDeliver H :=
  match h : lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteDn) t with
  | ⊥ => .initP
  | (w : ℕ) =>
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .pWriteDn) t w).1 h
    have hex := H.exists_deliverTuple_of_pWriteDn (ht w hw.1)
      ((MailboxAction.tag_eq_pWriteDn_iff _).1 hw.2.1)
    .ofDeliver (hex.choose.toRunOp H) (hex.choose.toRunOp_kind H)

/-- `w1Pos` of `ownerOfWriteDn` equals `lastIdxBefore (is pWriteDn) t`. -/
theorem ownerOfWriteDn_w1Pos (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.ownerOfWriteDn t ht).w1Pos H =
      lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteDn) t := by
  unfold ownerOfWriteDn
  split
  · rename_i heq; exact heq.symm
  · rename_i w heq
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .pWriteDn) t w).1 heq
    have hex := H.exists_deliverTuple_of_pWriteDn (ht w hw.1)
      ((MailboxAction.tag_eq_pWriteDn_iff _).1 hw.2.1)
    dsimp only [ExtDeliver.w1Pos]
    have hu := H.deliverTuple_unique
      ((hex.choose.toRunOp H).deliverTuple_enq H (hex.choose.toRunOp_kind H))
    rw [hu.1, hex.choose_spec]; exact heq.symm

/-- `[ω(r)]` for register `T_P` read at step `t`: last `deliver` writing `T_P` before `t`,
or `I_p` if none. -/
noncomputable def ownerOfWriteTp (t : ℕ) (ht : ∀ k < t, H.active k) : ExtDeliver H :=
  match h : lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteTp) t with
  | ⊥ => .initP
  | (w : ℕ) =>
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .pWriteTp) t w).1 h
    have hex := H.exists_deliverTuple_of_pWriteTp (ht w hw.1)
      ((MailboxAction.tag_eq_pWriteTp_iff _).1 hw.2.1)
    .ofDeliver (hex.choose.toRunOp H) (hex.choose.toRunOp_kind H)

/-- `w2Pos` of `ownerOfWriteTp` equals `lastIdxBefore (is pWriteTp) t`. -/
theorem ownerOfWriteTp_w2Pos (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.ownerOfWriteTp t ht).w2Pos H =
      lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteTp) t := by
  unfold ownerOfWriteTp
  split
  · rename_i heq; exact heq.symm
  · rename_i w heq
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .pWriteTp) t w).1 heq
    have hex := H.exists_deliverTuple_of_pWriteTp (ht w hw.1)
      ((MailboxAction.tag_eq_pWriteTp_iff _).1 hw.2.1)
    dsimp only [ExtDeliver.w2Pos]
    have hu := H.deliverTuple_unique
      ((hex.choose.toRunOp H).deliverTuple_enq H (hex.choose.toRunOp_kind H))
    rw [hu.2.2.1, hex.choose_spec]; exact heq.symm

/-- `[ω(r)]` for register `F_P` read at step `t`: last `deliver` writing `F_P` before `t`,
or `I_p` if none. -/
noncomputable def ownerOfWriteFp (t : ℕ) (ht : ∀ k < t, H.active k) : ExtDeliver H :=
  match h : lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteFp) t with
  | ⊥ => .initP
  | (w : ℕ) =>
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .pWriteFp) t w).1 h
    have hex := H.exists_deliverTuple_of_pWriteFp (ht w hw.1)
      ((MailboxAction.tag_eq_pWriteFp_iff _).1 hw.2.1)
    .ofDeliver (hex.choose.toRunOp H) (hex.choose.toRunOp_kind H)

/-- `w3Pos` of `ownerOfWriteFp` equals `lastIdxBefore (is pWriteFp) t`. -/
theorem ownerOfWriteFp_w3Pos (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.ownerOfWriteFp t ht).w3Pos H =
      lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteFp) t := by
  unfold ownerOfWriteFp
  split
  · rename_i heq; exact heq.symm
  · rename_i w heq
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .pWriteFp) t w).1 heq
    have hex := H.exists_deliverTuple_of_pWriteFp (ht w hw.1)
      ((MailboxAction.tag_eq_pWriteFp_iff _).1 hw.2.1)
    dsimp only [ExtDeliver.w3Pos]
    have hu := H.deliverTuple_unique
      ((hex.choose.toRunOp H).deliverTuple_enq H (hex.choose.toRunOp_kind H))
    rw [hu.2.2.2.2.1, hex.choose_spec]; exact heq.symm

/-- `[ω(r)]` for register `R_num` read at step `t`: last `remove` writing `R_num` before `t`,
or `I_h` if none. -/
noncomputable def ownerOfWriteRn (t : ℕ) (ht : ∀ k < t, H.active k) : ExtRemove H :=
  match h : lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) t with
  | ⊥ => .initH
  | (w : ℕ) =>
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .hRemWriteRn) t w).1 h
    have hex := H.exists_removeTuple_of_hRemWriteRn (ht w hw.1)
      ((MailboxAction.tag_eq_hRemWriteRn_iff _).1 hw.2.1)
    .ofRemove (hex.choose.toRunOp H) (hex.choose.toRunOp_kind H)

/-- `w1Pos` of `ownerOfWriteRn` equals `lastIdxBefore (is hRemWriteRn) t`. -/
theorem ownerOfWriteRn_w1Pos (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.ownerOfWriteRn t ht).w1Pos H =
      lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) t := by
  unfold ownerOfWriteRn
  split
  · rename_i heq; exact heq.symm
  · rename_i w heq
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .hRemWriteRn) t w).1 heq
    have hex := H.exists_removeTuple_of_hRemWriteRn (ht w hw.1)
      ((MailboxAction.tag_eq_hRemWriteRn_iff _).1 hw.2.1)
    dsimp only [ExtRemove.w1Pos]
    have hu := H.removeTuple_unique
      ((hex.choose.toRunOp H).removeTuple_deq H (hex.choose.toRunOp_kind H))
    rw [hu.1, hex.choose_spec]; exact heq.symm

/-- `[ω(r)]` for register `T_H` read at step `t`: last `remove` writing `T_H` before `t`,
or `I_h` if none. -/
noncomputable def ownerOfWriteTh (t : ℕ) (ht : ∀ k < t, H.active k) : ExtRemove H :=
  match h : lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteTh) t with
  | ⊥ => .initH
  | (w : ℕ) =>
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .hRemWriteTh) t w).1 h
    have hex := H.exists_removeTuple_of_hRemWriteTh (ht w hw.1)
      ((MailboxAction.tag_eq_hRemWriteTh_iff _).1 hw.2.1)
    .ofRemove (hex.choose.toRunOp H) (hex.choose.toRunOp_kind H)

/-- `w2Pos` of `ownerOfWriteTh` equals `lastIdxBefore (is hRemWriteTh) t`. -/
theorem ownerOfWriteTh_w2Pos (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.ownerOfWriteTh t ht).w2Pos H =
      lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteTh) t := by
  unfold ownerOfWriteTh
  split
  · rename_i heq; exact heq.symm
  · rename_i w heq
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .hRemWriteTh) t w).1 heq
    have hex := H.exists_removeTuple_of_hRemWriteTh (ht w hw.1)
      ((MailboxAction.tag_eq_hRemWriteTh_iff _).1 hw.2.1)
    dsimp only [ExtRemove.w2Pos]
    have hu := H.removeTuple_unique
      ((hex.choose.toRunOp H).removeTuple_deq H (hex.choose.toRunOp_kind H))
    rw [hu.2.2.1, hex.choose_spec]; exact heq.symm

/-- `[ω(r)]` for register `F_H` read at step `t`: last `remove` writing `F_H` before `t`,
or `I_h` if none. -/
noncomputable def ownerOfWriteFh (t : ℕ) (ht : ∀ k < t, H.active k) : ExtRemove H :=
  match h : lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteFh) t with
  | ⊥ => .initH
  | (w : ℕ) =>
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .hRemWriteFh) t w).1 h
    have hex := H.exists_removeTuple_of_hRemWriteFh (ht w hw.1)
      ((MailboxAction.tag_eq_hRemWriteFh_iff _).1 hw.2.1)
    .ofRemove (hex.choose.toRunOp H) (hex.choose.toRunOp_kind H)

/-- `w3Pos` of `ownerOfWriteFh` equals `lastIdxBefore (is hRemWriteFh) t`. -/
theorem ownerOfWriteFh_w3Pos (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.ownerOfWriteFh t ht).w3Pos H =
      lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteFh) t := by
  unfold ownerOfWriteFh
  split
  · rename_i heq; exact heq.symm
  · rename_i w heq
    have hw := (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .hRemWriteFh) t w).1 heq
    have hex := H.exists_removeTuple_of_hRemWriteFh (ht w hw.1)
      ((MailboxAction.tag_eq_hRemWriteFh_iff _).1 hw.2.1)
    dsimp only [ExtRemove.w3Pos]
    have hu := H.removeTuple_unique
      ((hex.choose.toRunOp H).removeTuple_deq H (hex.choose.toRunOp_kind H))
    rw [hu.2.2.2.2, hex.choose_spec]; exact heq.symm

/-! ### Delivery numbers (`dn`), removal numbers (`rn`), colors, and positivity -/

/-- Delivery number `dn(X)` for an operation `X` (`main.tex:943–944`): number of `deliver`
operations `≤ X` (equals `countBefore H.isPEnq (X.start + 1)`). -/
@[expose]
def opDn (X : RunOp H) : ℕ :=
  countBefore H.isPEnq (X.start + 1)

/-- Removal number `rn(X)` for a homeowner operation `X` (`main.tex:924–941`): number of `remove`
operations `≤ X` (equals `countBefore (fun k ↦ (H.actions k).tag = .hRemDeq) (X.start + 1)`). -/
@[expose]
def opRn (X : RunOp H) : ℕ :=
  countBefore (fun k ↦ (H.actions k).tag = .hRemDeq) (X.start + 1)

/-- Step-level balance between `pEnq` and `pWriteDn` steps. -/
private theorem countBefore_pEnq_eq_pWriteDn (t : ℕ) (ht : ∀ k < t, H.active k) :
    countBefore H.isPEnq t =
      countBefore (fun k ↦ (H.actions k).tag = .pWriteDn) t +
        if (H.states t).pcP = .writeDn then 1 else 0 := by
  induction t with
  | zero =>
    rcases MailboxState.init_fields (Letter := Letter) with ⟨_, _, _, _, _, _, _, hpcP, _, _, _⟩
    rw [H.init, hpcP, countBefore_zero, countBefore_zero]
    rfl
  | succ k ih =>
    have ihk := ih (fun j hj ↦ ht j (by omega))
    have hka := ht k (by omega)
    rw [countBefore_succ, countBefore_succ]
    by_cases hpe : H.isPEnq k
    · obtain ⟨ℓ, hact⟩ := H.isPEnq_iff_exists.1 hpe
      have hst := H.step_pEnq hka hact
      have hne : (H.actions k).tag ≠ .pWriteDn := fun h ↦ by
        have h' := (MailboxAction.tag_eq_pWriteDn_iff _).1 h; rw [hact] at h'; cases h'
      rw [ite_eq_left hpe, ite_eq_right hne, hst.2.1]
      rw [hst.1] at ihk
      simp only [reduceCtorEq, ↓reduceIte, add_zero] at ihk ⊢
      omega
    · by_cases hpw : (H.actions k).tag = .pWriteDn
      · have hact : H.actions k = .pWriteDn := (MailboxAction.tag_eq_pWriteDn_iff _).1 hpw
        have hst := H.step_pWriteDn hka hact
        rw [ite_eq_right hpe, ite_eq_left hpw, hst.2.1]
        rw [hst.1] at ihk
        simp only [reduceCtorEq, ↓reduceIte, add_zero] at ihk ⊢
        omega
      · have hpres := mailboxTr_pcP_writeDn_pres (H.valid k hka)
          (fun ℓ h ↦ hpe (H.isPEnq_of_eq h))
          (fun h ↦ hpw ((MailboxAction.tag_eq_pWriteDn_iff _).2 h))
        rw [ite_eq_right hpe, ite_eq_right hpw, add_zero, add_zero]
        by_cases hpc : (H.states k).pcP = .writeDn
        · rw [ite_eq_left (hpres.2 hpc)]; rw [ite_eq_left hpc] at ihk; exact ihk
        · rw [ite_eq_right (fun h ↦ hpc (hpres.1 h))]; rw [ite_eq_right hpc] at ihk; exact ihk

/-- Step-level balance between `hRemDeq` and `hRemWriteRn` steps. -/
private theorem countBefore_hRemDeq_eq_hRemWriteRn (t : ℕ) (ht : ∀ k < t, H.active k) :
    countBefore (fun k ↦ (H.actions k).tag = .hRemDeq) t =
      countBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) t +
        if (H.states t).pcH = .remWriteRn then 1 else 0 := by
  induction t with
  | zero =>
    rcases MailboxState.init_fields (Letter := Letter) with ⟨_, _, _, _, _, _, _, _, _, hpcH, _⟩
    rw [H.init, hpcH, countBefore_zero, countBefore_zero]
    rfl
  | succ k ih =>
    have ihk := ih (fun j hj ↦ ht j (by omega))
    have hka := ht k (by omega)
    rw [countBefore_succ, countBefore_succ]
    by_cases hdeq : (H.actions k).tag = .hRemDeq
    · have hact : H.actions k = .hRemDeq := (MailboxAction.tag_eq_hRemDeq_iff _).1 hdeq
      have hst := H.step_hRemDeq hka hact
      have hne : (H.actions k).tag ≠ .hRemWriteRn := fun h ↦ by
        have h' := (MailboxAction.tag_eq_hRemWriteRn_iff _).1 h; rw [hact] at h'; cases h'
      rw [ite_eq_left hdeq, ite_eq_right hne, hst.2.1]
      rw [hst.1] at ihk
      simp only [reduceCtorEq, ↓reduceIte, add_zero] at ihk ⊢
      omega
    · by_cases hrn : (H.actions k).tag = .hRemWriteRn
      · have hact : H.actions k = .hRemWriteRn := (MailboxAction.tag_eq_hRemWriteRn_iff _).1 hrn
        have hst := H.step_hRemWriteRn hka hact
        rw [ite_eq_right hdeq, ite_eq_left hrn, hst.2.1]
        rw [hst.1] at ihk
        simp only [reduceCtorEq, ↓reduceIte, add_zero] at ihk ⊢
        omega
      · have hpres := mailboxTr_pcH_remWriteRn_pres (H.valid k hka)
          (fun h ↦ hdeq ((MailboxAction.tag_eq_hRemDeq_iff _).2 h))
          (fun h ↦ hrn ((MailboxAction.tag_eq_hRemWriteRn_iff _).2 h))
        rw [ite_eq_right hdeq, ite_eq_right hrn, add_zero, add_zero]
        by_cases hpc : (H.states k).pcH = .remWriteRn
        · rw [ite_eq_left (hpres.2 hpc)]; rw [ite_eq_left hpc] at ihk; exact ihk
        · rw [ite_eq_right (fun h ↦ hpc (hpres.1 h))]; rw [ite_eq_right hpc] at ihk; exact ihk

/-- For any `deliver` `D`, the value written to `D_num` at `w1(D)` equals `H.opDn D`. -/
theorem regDn_at_w1_eq_opDn {D : RunOp H} (hD : D.kind = .deliver) :
    (H.states ((D.deliverTuple H hD).w1 + 1)).regDn = H.opDn D := by
  set dt := D.deliverTuple H hD
  have henq : dt.enq = D.start := D.deliverTuple_enq H hD
  have h1 := dt.lt_enq_w1; have h2 := dt.lt_w1_r1; have h3 := dt.lt_r1_w2
  have h4 := dt.lt_w2_r2; have h5 := dt.lt_r2_w3
  have hw1a : ∀ k < dt.w1 + 1, H.active k := fun k hk ↦ H.active_of_lt (by omega) dt.w3_active
  have hreg := (H.regDn_eq_countBefore (dt.w1 + 1) hw1a).2
  have hbal := H.countBefore_pEnq_eq_pWriteDn (dt.w1 + 1) hw1a
  have hpc : (H.states (dt.w1 + 1)).pcP = .readTh :=
    (H.step_pWriteDn (hw1a dt.w1 (by omega)) dt.act_w1).2.1
  rw [hpc] at hbal
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hbal
  rw [hreg, ← hbal, opDn]
  symm
  refine countBefore_eq_of_none H.isPEnq (by omega) (fun k hk1 hk2 hpe ↦ ?_)
  obtain ⟨ℓ, hactk⟩ := (H.isPEnq_iff_exists).1 hpe
  by_cases hEq : k = dt.w1
  · rw [hEq, dt.act_w1] at hactk; cases hactk
  · have hp : H.isPostmanStep k := H.isPostmanStep_of_eq hactk (MailboxAction.isPostman_pEnq ℓ)
    rcases dt.no_postman_between k (by omega) (by omega) hp with rfl | rfl | rfl | rfl
    · exact hEq rfl
    · rw [dt.act_r1] at hactk; cases hactk
    · rw [dt.act_w2] at hactk; cases hactk
    · rw [dt.act_r2] at hactk; cases hactk

/-- For any `remove` `R`, the value written to `R_num` at `w1(R)` equals `H.opRn R`. -/
theorem regRn_at_w1_eq_opRn {R : RunOp H} (hR : R.kind = .remove) :
    (H.states ((R.removeTuple H hR).w1 + 1)).regRn = H.opRn R := by
  set rt := R.removeTuple H hR
  have hdeq : rt.deq = R.start := R.removeTuple_deq H hR
  have h1 := rt.lt_deq_w1; have h2 := rt.lt_w1_r1; have h3 := rt.lt_r1_w2
  have h4 := rt.lt_w2_r2; have h5 := rt.lt_r2_w3
  have hw1a : ∀ k < rt.w1 + 1, H.active k := fun k hk ↦ H.active_of_lt (by omega) rt.w3_active
  have hreg := (H.regRn_eq_countBefore (rt.w1 + 1) hw1a).2
  have hbal := H.countBefore_hRemDeq_eq_hRemWriteRn (rt.w1 + 1) hw1a
  have hpc : (H.states (rt.w1 + 1)).pcH = .remReadTp :=
    (H.step_hRemWriteRn (hw1a rt.w1 (by omega)) rt.act_w1).2.1
  rw [hpc] at hbal
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hbal
  rw [hreg, ← hbal, opRn]
  symm
  refine countBefore_eq_of_none _ (by omega) (fun k hk1 hk2 htag ↦ ?_)
  have hactk : H.actions k = .hRemDeq := (MailboxAction.tag_eq_hRemDeq_iff _).1 htag
  by_cases hEq : k = rt.w1
  · rw [hEq, rt.act_w1] at hactk; cases hactk
  · have hh : H.isHomeownerStep k :=
      H.isHomeownerStep_of_eq hactk MailboxAction.isHomeowner_hRemDeq
    rcases rt.no_homeowner_between k (by omega) (by omega) hh with rfl | rfl | rfl | rfl
    · exact hEq rfl
    · rw [rt.act_r1] at hactk; cases hactk
    · rw [rt.act_w2] at hactk; cases hactk
    · rw [rt.act_r2] at hactk; cases hactk

/-- Delivery number on `ExtDeliver H`: `0` on `I_p`, `H.opDn D` on `D`. -/
@[expose]
def ExtDeliver.dn : ExtDeliver H → ℕ
  | .initP => 0
  | .ofDeliver D _ => H.opDn D

/-- Removal number on `ExtRemove H`: `0` on `I_h`, `H.opRn R` on `R`. -/
@[expose]
def ExtRemove.rn : ExtRemove H → ℕ
  | .initH => 0
  | .ofRemove R _ => H.opRn R

/-- Color of an extended postman event (`main.tex:947–949`): `0` on `I_p`, `T_P(D)` on `D`. -/
noncomputable def ExtDeliver.color : ExtDeliver H → Fin 2
  | .initP => 0
  | .ofDeliver D hD => (H.states ((D.deliverTuple H hD).w2 + 1)).regTp

/-- Color of an extended homeowner event (`main.tex:951–952`): `0` on `I_h`, `T_H(R)` on `R`. -/
noncomputable def ExtRemove.color : ExtRemove H → Fin 2
  | .initH => 0
  | .ofRemove R hR => (H.states ((R.removeTuple H hR).w2 + 1)).regTh

/-- Positivity of an extended postman event (`main.tex:876–877`): `False` on `I_p`,
`rn(D) < dn(D)` on `D`. -/
noncomputable def ExtDeliver.isPos : ExtDeliver H → Prop
  | .initP => False
  | .ofDeliver D hD =>
    (H.states (D.deliverTuple H hD).r2).regRn < (H.states ((D.deliverTuple H hD).w1 + 1)).regDn

/-- Positivity of an extended homeowner event (`main.tex:875–876, 888–889`): `False` on `I_h`,
`rn(R) < dn(R)` on `R`. -/
noncomputable def ExtRemove.isPos : ExtRemove H → Prop
  | .initH => False
  | .ofRemove R hR =>
    (H.states ((R.removeTuple H hR).w1 + 1)).regRn < (H.states (R.removeTuple H hR).r2).regDn

/-- `dn` is strictly monotone on `ExtDeliver H`. -/
theorem ExtDeliver.dn_lt_iff (e₁ e₂ : ExtDeliver H) :
    e₁.dn H < e₂.dn H ↔ e₁.lt H e₂ := by
  cases e₁ with
  | initP =>
    cases e₂ with
    | initP => simp [ExtDeliver.dn, ExtDeliver.lt, ExtDeliver.pos]
    | ofDeliver D₂ hD₂ =>
      dsimp only [ExtDeliver.dn, ExtDeliver.lt, ExtDeliver.pos, opDn]
      constructor
      · intro _; exact WithBot.bot_lt_coe D₂.start
      · intro _
        exact countBefore_lt_of_between H.isPEnq (w := D₂.start) (Nat.zero_le _) (by omega)
          ((D₂.kind_deliver_iff H).1 hD₂)
  | ofDeliver D₁ hD₁ =>
    cases e₂ with
    | initP =>
      dsimp only [ExtDeliver.dn, ExtDeliver.lt, ExtDeliver.pos]
      exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
    | ofDeliver D₂ hD₂ =>
      dsimp only [ExtDeliver.dn, ExtDeliver.lt, ExtDeliver.pos, opDn]
      refine Iff.trans ?_ (WithBot.coe_lt_coe (a := D₁.start) (b := D₂.start)).symm
      constructor
      · intro hlt
        by_contra hge
        have := countBefore_mono H.isPEnq (by omega : D₂.start + 1 ≤ D₁.start + 1)
        omega
      · intro hlt
        exact countBefore_lt_of_between H.isPEnq (w := D₂.start)
          (by omega : D₁.start + 1 ≤ D₂.start) (by omega) ((D₂.kind_deliver_iff H).1 hD₂)

/-- `dn` is monotone on `ExtDeliver H`. -/
theorem ExtDeliver.dn_mono {e₁ e₂ : ExtDeliver H} (h : e₁.le H e₂) :
    e₁.dn H ≤ e₂.dn H := by
  by_contra hgt
  have hlt := (e₂.dn_lt_iff H e₁).1 (by omega)
  exact not_lt_of_ge h hlt

/-- Serial-register reading of `D_num`: `(H.states t).regDn = (ownerOfWriteDn t ht).dn`. -/
theorem regDn_eq_owner_dn (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.states t).regDn = (H.ownerOfWriteDn t ht).dn H := by
  have hser := H.regDn_serial t ht
  have hw1 := H.ownerOfWriteDn_w1Pos t ht
  cases h : H.ownerOfWriteDn t ht with
  | initP =>
    rw [h] at hw1
    exact hser.1 hw1.symm
  | ofDeliver D hD =>
    rw [h] at hw1
    dsimp only [ExtDeliver.w1Pos] at hw1
    rw [hser.2 (D.deliverTuple H hD).w1 hw1.symm]
    exact H.regDn_at_w1_eq_opDn hD

/-- Serial-register reading of `R_num`: `(H.states t).regRn = (ownerOfWriteRn t ht).rn`. -/
theorem regRn_eq_owner_rn (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.states t).regRn = (H.ownerOfWriteRn t ht).rn H := by
  have hser := H.regRn_serial t ht
  have hw1 := H.ownerOfWriteRn_w1Pos t ht
  cases h : H.ownerOfWriteRn t ht with
  | initH =>
    rw [h] at hw1
    exact hser.1 hw1.symm
  | ofRemove R hR =>
    rw [h] at hw1
    dsimp only [ExtRemove.w1Pos] at hw1
    rw [hser.2 (R.removeTuple H hR).w1 hw1.symm]
    exact H.regRn_at_w1_eq_opRn hR

/-- Serial-register reading of `T_P`: `(H.states t).regTp = (ownerOfWriteTp t ht).color`. -/
theorem regTp_eq_owner_color (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.states t).regTp = (H.ownerOfWriteTp t ht).color H := by
  have hser := H.regTp_serial t ht
  have hw2 := H.ownerOfWriteTp_w2Pos t ht
  cases h : H.ownerOfWriteTp t ht with
  | initP =>
    rw [h] at hw2
    exact hser.1 hw2.symm
  | ofDeliver D hD =>
    rw [h] at hw2
    dsimp only [ExtDeliver.w2Pos] at hw2
    exact hser.2 (D.deliverTuple H hD).w2 hw2.symm

/-- Serial-register reading of `T_H`: `(H.states t).regTh = (ownerOfWriteTh t ht).color`. -/
theorem regTh_eq_owner_color (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.states t).regTh = (H.ownerOfWriteTh t ht).color H := by
  have hser := H.regTh_serial t ht
  have hw2 := H.ownerOfWriteTh_w2Pos t ht
  cases h : H.ownerOfWriteTh t ht with
  | initH =>
    rw [h] at hw2
    exact hser.1 hw2.symm
  | ofRemove R hR =>
    rw [h] at hw2
    dsimp only [ExtRemove.w2Pos] at hw2
    exact hser.2 (R.removeTuple H hR).w2 hw2.symm

/-- Serial-register reading of `F_P`: `(H.states t).regFp` is `colorToFp e.color` when `e.isPos`,
and `fpEmpty` when `¬ e.isPos`, where `e = ownerOfWriteFp t ht`. -/
theorem regFp_eq_owner (t : ℕ) (ht : ∀ k < t, H.active k) :
    ((H.ownerOfWriteFp t ht).isPos H →
      (H.states t).regFp = colorToFp ((H.ownerOfWriteFp t ht).color H)) ∧
    (¬ (H.ownerOfWriteFp t ht).isPos H →
      (H.states t).regFp = fpEmpty) := by
  have hser := H.regFp_serial t ht
  have hw3 := H.ownerOfWriteFp_w3Pos t ht
  cases h : H.ownerOfWriteFp t ht with
  | initP =>
    rw [h] at hw3
    exact ⟨fun hp ↦ hp.elim, fun _ ↦ hser.1 hw3.symm⟩
  | ofDeliver D hD =>
    rw [h] at hw3
    dsimp only [ExtDeliver.w3Pos] at hw3
    rw [hser.2 (D.deliverTuple H hD).w3 hw3.symm]
    have hv := H.deliverTuple_values (D.deliverTuple H hD)
    rw [hv.2.2.2.2.2.2]
    dsimp only [ExtDeliver.isPos, ExtDeliver.color]
    rw [hv.2.2.2.2.2.1]
    exact ⟨fun hp ↦ ite_eq_left hp, fun hnp ↦ ite_eq_right hnp⟩

/-- Serial-register reading of `F_H`: `(H.states t).regFh = true ↔ (ownerOfWriteFh t ht).isPos`. -/
theorem regFh_eq_true_iff_owner_isPos (t : ℕ) (ht : ∀ k < t, H.active k) :
    (H.states t).regFh = true ↔ (H.ownerOfWriteFh t ht).isPos H := by
  have hser := H.regFh_serial t ht
  have hw3 := H.ownerOfWriteFh_w3Pos t ht
  cases h : H.ownerOfWriteFh t ht with
  | initH =>
    rw [h] at hw3
    simp [ExtRemove.isPos, hser.1 hw3.symm]
  | ofRemove R hR =>
    rw [h] at hw3
    dsimp only [ExtRemove.w3Pos] at hw3
    rw [hser.2 (R.removeTuple H hR).w3 hw3.symm]
    have hv := H.removeTuple_values (R.removeTuple H hR)
    rw [hv.2.2.2.2]
    simp [ExtRemove.isPos]

/-! ### Functions `α`, `pre_rem` (`HN1`), and `ρ` (`HN2`) -/

/-- `α(R) = [ω(r2(R))]` for a `remove` operation `R` (`main.tex:862–866`). -/
noncomputable def alphaRemove (R : RunOp H) (hR : R.kind = .remove) : ExtDeliver H :=
  H.ownerOfWriteDn (R.removeTuple H hR).r2 (fun _ hk ↦
    H.active_of_lt (lt_trans hk (R.removeTuple H hR).lt_r2_w3) (R.removeTuple H hR).w3_active)

/-- `α(D) = [ω(r2(D))]` for a `deliver` operation `D` (`main.tex:1023`). -/
noncomputable def alphaDeliver (D : RunOp H) (hD : D.kind = .deliver) : ExtRemove H :=
  H.ownerOfWriteRn (D.deliverTuple H hD).r2 (fun _ hk ↦
    H.active_of_lt (lt_trans hk (D.deliverTuple H hD).lt_r2_w3) (D.deliverTuple H hD).w3_active)

/-- **Definition `HN1`** (`main.tex:880–886`): `pre_rem(C)` is the last `remove` operation `R < C`,
or `I_h` if none precedes `C`. Because `remove` and `check` operations never overlap, this equals
`ownerOfWriteFh C.start`. -/
noncomputable def preRem (C : RunOp H) (_hC : C.kind = .check) : ExtRemove H :=
  H.ownerOfWriteFh C.start (fun _ hk ↦ H.active_of_lt hk C.valid_start.1)

/-- Characterization of `preRem C` as the exact last `remove` `< C` (or `I_h` if none). -/
theorem preRem_spec {C : RunOp H} (hC : C.kind = .check) :
    (H.preRem C hC = .initH → ∀ R : RunOp H, R.kind = .remove → ¬ H.opLt R C) ∧
    (∀ R hR, H.preRem C hC = .ofRemove R hR →
      H.opLt R C ∧ ∀ R' : RunOp H, R'.kind = .remove → H.opLt R' C →
        R' = R ∨ H.opLt R' R) := by
  have hw3 := H.ownerOfWriteFh_w3Pos C.start (fun _ hk ↦ H.active_of_lt hk C.valid_start.1)
  change (H.preRem C hC).w3Pos H = _ at hw3
  constructor
  · intro hbot R hR hRC
    rw [hbot] at hw3
    dsimp only [ExtRemove.w3Pos] at hw3
    have hnone := (lastIdxBefore_eq_bot_iff (fun k ↦ (H.actions k).tag = .hRemWriteFh) C.start).1
      hw3.symm
    have hRw3 : (R.removeTuple H hR).w3 < C.start := by
      rw [opLt_iff, R.endTime_remove H hR] at hRC; exact hRC
    exact hnone (R.removeTuple H hR).w3 hRw3
      ((MailboxAction.tag_eq_hRemWriteFh_iff _).2 (R.removeTuple H hR).act_w3)
  · intro R hR hEq
    rw [hEq] at hw3
    dsimp only [ExtRemove.w3Pos] at hw3
    obtain ⟨hlt, _, hnone⟩ :=
      (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .hRemWriteFh) C.start
        (R.removeTuple H hR).w3).1 hw3.symm
    have hRC : H.opLt R C := by rw [opLt_iff, R.endTime_remove H hR]; exact hlt
    refine ⟨hRC, fun R' hR' hR'C ↦ ?_⟩
    by_cases hRR' : R' = R
    · exact Or.inl hRR'
    · right
      have hR'w3 : (R'.removeTuple H hR').w3 < C.start := by
        rw [opLt_iff, R'.endTime_remove H hR'] at hR'C; exact hR'C
      have hne_w3 : (R'.removeTuple H hR').w3 ≠ (R.removeTuple H hR).w3 := by
        intro heq
        have hlt1 := (ExtRemove.ofRemove R' hR').lt_iff_wPos H (.ofRemove R hR)
        have hlt2 := (ExtRemove.ofRemove R hR).lt_iff_wPos H (.ofRemove R' hR')
        rcases lt_trichotomy R'.start R.start with h1 | h2 | h3
        · have : (R'.removeTuple H hR').w3 < (R.removeTuple H hR).w3 := by
            have := hlt1.2.2.1 (WithBot.coe_lt_coe.2 h1)
            exact WithBot.coe_lt_coe.1 this
          omega
        · exact hRR' (RunOp.ext h2)
        · have : (R.removeTuple H hR).w3 < (R'.removeTuple H hR').w3 := by
            have := hlt2.2.2.1 (WithBot.coe_lt_coe.2 h3)
            exact WithBot.coe_lt_coe.1 this
          omega
      have hlt_w3 : (R'.removeTuple H hR').w3 < (R.removeTuple H hR).w3 := by
        by_contra hge
        exact hnone (R'.removeTuple H hR').w3 (by omega) hR'w3
          ((MailboxAction.tag_eq_hRemWriteFh_iff _).2 (R'.removeTuple H hR').act_w3)
      have hstart_lt : R'.start < R.start := by
        have h := (ExtRemove.ofRemove R' hR').lt_iff_wPos H (.ofRemove R hR)
        exact WithBot.coe_lt_coe.1 (h.2.2.2 (WithBot.coe_lt_coe.2 hlt_w3))
      exact (H.opLt_iff_start_lt_of_homeowner (by simp [hR']) (by simp [hR])).2 hstart_lt

/-- `C` is short iff `(preRem C).isPos` (`main.tex:887–890`). -/
theorem isShortCheck_iff_preRem_isPos {C : RunOp H} (hC : C.kind = .check) :
    (H.states C.start).regFh = true ↔ (H.preRem C hC).isPos H :=
  H.regFh_eq_true_iff_owner_isPos C.start (fun _ hk ↦ H.active_of_lt hk C.valid_start.1)

/-- Equation `(ERN)` (`main.tex:1053`): `(preRem C).rn = H.opRn C`. -/
theorem preRem_rn_eq_opRn {C : RunOp H} (hC : C.kind = .check) :
    (H.preRem C hC).rn H = H.opRn C := by
  have hspec := H.preRem_spec hC
  have hCact : H.actions C.start = .hCheckReadFh := (C.kind_check_iff H).1 hC
  have hCnot : (H.actions C.start).tag ≠ .hRemDeq := by
    rw [hCact]; exact MailboxAction.tag_hCheckReadFh_ne_hRemDeq
  cases hpr : H.preRem C hC with
  | initH =>
    dsimp only [ExtRemove.rn]
    unfold opRn
    symm
    rw [← countBefore_eq_of_none (fun k ↦ (H.actions k).tag = .hRemDeq) (Nat.zero_le (C.start + 1))]
    · rfl
    · intro k _ hk htag
      have hdeq : H.actions k = .hRemDeq := (MailboxAction.tag_eq_hRemDeq_iff _).1 htag
      have hklt : k < C.start := by
        by_cases hEq : k = C.start
        · subst hEq; exact (hCnot htag).elim
        · omega
      let R : RunOp H := ⟨k, ⟨H.active_of_lt hklt C.valid_start.1, Or.inr (Or.inr hdeq)⟩⟩
      have hR : R.kind = .remove := (R.kind_remove_iff H).2 hdeq
      have hRC : H.opLt R C :=
        (H.opLt_iff_start_lt_of_homeowner (by simp [hR]) (by simp [hC])).2 hklt
      exact hspec.1 hpr R hR hRC
  | ofRemove R hR =>
    obtain ⟨hRC, hlast⟩ := hspec.2 R hR hpr
    have hRC_st : R.start < C.start :=
      (H.opLt_iff_start_lt_of_homeowner (by simp [hR]) (by simp [hC])).1 hRC
    dsimp only [ExtRemove.rn]
    unfold opRn
    exact countBefore_eq_of_none (fun k ↦ (H.actions k).tag = .hRemDeq) (by omega)
      (fun k hk1 hk2 htag ↦ by
        have hdeq : H.actions k = .hRemDeq := (MailboxAction.tag_eq_hRemDeq_iff _).1 htag
        have hklt : k < C.start := by
          by_cases hEq : k = C.start
          · subst hEq; exact (hCnot htag).elim
          · omega
        let R' : RunOp H := ⟨k, ⟨H.active_of_lt hklt C.valid_start.1, Or.inr (Or.inr hdeq)⟩⟩
        have hR' : R'.kind = .remove := (R'.kind_remove_iff H).2 hdeq
        have hR'C : H.opLt R' C :=
          (H.opLt_iff_start_lt_of_homeowner (by simp [hR']) (by simp [hC])).2 hklt
        rcases hlast R' hR' hR'C with hEq | hlt
        · have : k = R.start := congrArg RunOp.start hEq; omega
        · have : k < R.start :=
            (H.opLt_iff_start_lt_of_homeowner (by simp [hR']) (by simp [hR])).1 hlt
          omega)

/-- Any `remove` starting strictly before `C.r3` (for a long `check` `C`) satisfies
`R ≤ preRem C`. -/
theorem remove_le_preRem_of_step_lt_r3 {C : RunOp H} (hC : C.kind = .check)
    (hlong : (H.states C.start).regFh = false) {R : RunOp H} (hR : R.kind = .remove)
    (hstep : R.start < (C.longCheckTuple H hC hlong).r3) :
    (ExtRemove.ofRemove R hR).le H (H.preRem C hC) := by
  set lc := C.longCheckTuple H hC hlong
  have hr0 : lc.r0 = C.start := C.longCheckTuple_r0 H hC hlong
  have hRltC : R.start < C.start := by
    by_contra hge
    by_cases hEq : R.start = C.start
    · have h1 := (R.kind_remove_iff H).1 hR
      have h2 := (C.kind_check_iff H).1 hC
      rw [hEq, h2] at h1; cases h1
    · have hh : H.isHomeownerStep R.start :=
        H.isHomeownerStep_of_eq ((R.kind_remove_iff H).1 hR) MailboxAction.isHomeowner_hRemDeq
      rcases lc.no_homeowner_between R.start (by omega) hstep hh with h1 | h2
      · have := (R.kind_remove_iff H).1 hR; rw [h1, lc.act_r1] at this; cases this
      · have := (R.kind_remove_iff H).1 hR; rw [h2, lc.act_r2] at this; cases this
  have hRC : H.opLt R C :=
    (H.opLt_iff_start_lt_of_homeowner (by simp [hR]) (by simp [hC])).2 hRltC
  have hspec := H.preRem_spec hC
  cases hpr : H.preRem C hC with
  | initH => exact (hspec.1 hpr R hR hRC).elim
  | ofRemove S hS =>
    rcases (hspec.2 S hS hpr).2 R hR hRC with rfl | hlt
    · exact le_refl _
    · have hst := (H.opLt_iff_start_lt_of_homeowner (by simp [hR]) (by simp [hS])).1 hlt
      exact WithBot.coe_le_coe.2 (le_of_lt hst)

/-- For any long `check` `C`, `ownerOfWriteTh C.r1 = preRem C`, so `th(C) = (preRem C).color`. -/
theorem ownerOfWriteTh_at_longCheck_r1 {C : RunOp H} (hC : C.kind = .check)
    (hlong : (H.states C.start).regFh = false) :
    H.ownerOfWriteTh (C.longCheckTuple H hC hlong).r1 (fun _ hk ↦
      H.active_of_lt (lt_trans hk (lt_trans (C.longCheckTuple H hC hlong).lt_r1_r2
        (C.longCheckTuple H hC hlong).lt_r2_r3)) (C.longCheckTuple H hC hlong).r3_active) =
      H.preRem C hC := by
  set lc := C.longCheckTuple H hC hlong
  have hr0 : lc.r0 = C.start := C.longCheckTuple_r0 H hC hlong
  have h01 := lc.lt_r0_r1; have h12 := lc.lt_r1_r2; have h23 := lc.lt_r2_r3
  have hr1a : ∀ k < lc.r1, H.active k := fun _ hk ↦ H.active_of_lt (by omega) lc.r3_active
  have hle₁ : (H.ownerOfWriteTh lc.r1 hr1a).le H (H.preRem C hC) := by
    cases h : H.ownerOfWriteTh lc.r1 hr1a with
    | initH => exact bot_le
    | ofRemove R hR =>
      have hw2 := H.ownerOfWriteTh_w2Pos lc.r1 hr1a
      rw [h] at hw2
      dsimp only [ExtRemove.w2Pos] at hw2
      have hlt := ((lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .hRemWriteTh) lc.r1
        (R.removeTuple H hR).w2).1 hw2.symm).1
      have hRdeq := R.removeTuple_deq H hR
      have := (R.removeTuple H hR).lt_deq_w1; have := (R.removeTuple H hR).lt_w1_r1
      have := (R.removeTuple H hR).lt_r1_w2
      exact H.remove_le_preRem_of_step_lt_r3 hC hlong hR (by change R.start < lc.r3; omega)
  have hle₂ : (H.preRem C hC).le H (H.ownerOfWriteTh lc.r1 hr1a) := by
    cases hpr : H.preRem C hC with
    | initH => exact bot_le
    | ofRemove S hS =>
      have hSC := ((H.preRem_spec hC).2 S hS hpr).1
      rw [opLt_iff, S.endTime_remove H hS] at hSC
      have := (S.removeTuple H hS).lt_w2_r2; have := (S.removeTuple H hS).lt_r2_w3
      have hlt_w2 : (S.removeTuple H hS).w2 < lc.r1 := by omega
      have hcoe := coe_le_lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteTh) hlt_w2
        ((MailboxAction.tag_eq_hRemWriteTh_iff _).2 (S.removeTuple H hS).act_w2)
      rw [← H.ownerOfWriteTh_w2Pos lc.r1 hr1a] at hcoe
      exact ((ExtRemove.ofRemove S hS).le_iff_wPos H (H.ownerOfWriteTh lc.r1 hr1a)).2.1.2 hcoe
  exact ExtRemove.pos_injective H (le_antisymm hle₁ hle₂)

/-- **Definition `HN2`** (`main.tex:894–899`): `ρ(C)` in `ExtDeliver H`. If `C` is short,
`ρ(C) = α(pre_rem(C))` (where `pre_rem(C)` is guaranteed to be a `remove`); if `C` is long,
`ρ(C) = [ω(r3(C))]`. -/
noncomputable def rhoExt (C : RunOp H) (hC : C.kind = .check) : ExtDeliver H :=
  if hlong : (H.states C.start).regFh = false then
    H.ownerOfWriteFp (C.longCheckTuple H hC hlong).r3
      (fun _ hk ↦ H.active_of_lt hk (C.longCheckTuple H hC hlong).r3_active)
  else
    match H.preRem C hC with
    | .ofRemove R hR => H.alphaRemove R hR
    | .initH => .initP

/-- `rhoExt` on a long `check` equals `ownerOfWriteFp C.r3`. -/
theorem rhoExt_long {C : RunOp H} (hC : C.kind = .check)
    (hlong : (H.states C.start).regFh = false) :
    H.rhoExt C hC = H.ownerOfWriteFp (C.longCheckTuple H hC hlong).r3
      (fun _ hk ↦ H.active_of_lt hk (C.longCheckTuple H hC hlong).r3_active) := by
  unfold rhoExt
  exact dite_eq_left hlong

/-- `rhoExt` on a short `check` equals `α(pre_rem(C))` with `pre_rem(C)` a `remove`. -/
theorem rhoExt_short {C : RunOp H} (hC : C.kind = .check)
    (hshort : (H.states C.start).regFh = true) :
    ∃ R hR, H.preRem C hC = .ofRemove R hR ∧ H.rhoExt C hC = H.alphaRemove R hR := by
  have hpos : (H.preRem C hC).isPos H := (H.isShortCheck_iff_preRem_isPos hC).1 hshort
  have hnotlong : (H.states C.start).regFh ≠ false := by rw [hshort]; decide
  cases hpr : H.preRem C hC with
  | initH => rw [hpr] at hpos; cases hpos
  | ofRemove R hR =>
    refine ⟨R, hR, rfl, ?_⟩
    unfold rhoExt
    rw [dite_eq_right hnotlong, hpr]

/-- `RunOp H`-valued `ρ` function for `TarskianExecution` (maps positive `check` `C` to the
`deliver` event `D` with `rhoExt C = .ofDeliver D _`). -/
noncomputable def rho (X : RunOp H) : RunOp H :=
  if hC : X.kind = .check then
    match H.rhoExt X hC with
    | .ofDeliver D _ => D
    | .initP => X
  else X

/-- Color `color(C) = tp(C)` of a long `check` operation `C` (`main.tex:954`). -/
noncomputable def longCheckColor {C : RunOp H} (hC : C.kind = .check)
    (hlong : (H.states C.start).regFh = false) : Fin 2 :=
  (H.states (C.longCheckTuple H hC hlong).r2).regTp

/-! ### Semantic API lemmas for `ExtDeliver`, `ExtRemove`, `α`, `ρ`, and `longCheckColor` -/

/-- `w1Pos` of a `deliver` `D` is `↑(D.deliverTuple).w1`. -/
theorem ExtDeliver.w1Pos_ofDeliver (D : RunOp H) (hD : D.kind = .deliver) :
    (ExtDeliver.ofDeliver D hD).w1Pos H = ((D.deliverTuple H hD).w1 : WithBot ℕ) := by rfl

/-- `w2Pos` of a `deliver` `D` is `↑(D.deliverTuple).w2`. -/
theorem ExtDeliver.w2Pos_ofDeliver (D : RunOp H) (hD : D.kind = .deliver) :
    (ExtDeliver.ofDeliver D hD).w2Pos H = ((D.deliverTuple H hD).w2 : WithBot ℕ) := by rfl

/-- `w3Pos` of a `deliver` `D` is `↑(D.deliverTuple).w3`. -/
theorem ExtDeliver.w3Pos_ofDeliver (D : RunOp H) (hD : D.kind = .deliver) :
    (ExtDeliver.ofDeliver D hD).w3Pos H = ((D.deliverTuple H hD).w3 : WithBot ℕ) := by rfl

/-- `w1Pos` of a `remove` `R` is `↑(R.removeTuple).w1`. -/
theorem ExtRemove.w1Pos_ofRemove (R : RunOp H) (hR : R.kind = .remove) :
    (ExtRemove.ofRemove R hR).w1Pos H = ((R.removeTuple H hR).w1 : WithBot ℕ) := by rfl

/-- `w2Pos` of a `remove` `R` is `↑(R.removeTuple).w2`. -/
theorem ExtRemove.w2Pos_ofRemove (R : RunOp H) (hR : R.kind = .remove) :
    (ExtRemove.ofRemove R hR).w2Pos H = ((R.removeTuple H hR).w2 : WithBot ℕ) := by rfl

/-- `color` of a `deliver` `D` is `flipColor ((H.states r1(D)).regTh)`. -/
theorem ExtDeliver.color_ofDeliver_eq_flip (D : RunOp H) (hD : D.kind = .deliver) :
    (ExtDeliver.ofDeliver D hD).color H =
      flipColor (H.states (D.deliverTuple H hD).r1).regTh := by
  exact (H.deliverTuple_values (D.deliverTuple H hD)).2.2.2.2.2.1

/-- `color` of `I_h` is `0`. -/
theorem ExtRemove.color_initH : (ExtRemove.initH : ExtRemove H).color H = 0 := by rfl

/-- `color` of a `remove` `R` is `(H.states r1(R)).regTp`. -/
theorem ExtRemove.color_ofRemove_eq_regTp (R : RunOp H) (hR : R.kind = .remove) :
    (ExtRemove.ofRemove R hR).color H = (H.states (R.removeTuple H hR).r1).regTp := by
  exact (H.removeTuple_values (R.removeTuple H hR)).2.2.1

/-- `I_p` is not positive. -/
theorem ExtDeliver.not_isPos_initP : ¬ (ExtDeliver.initP : ExtDeliver H).isPos H := by
  intro h; exact h

/-- A `deliver` `D` is positive iff `rn(α(D)) < dn(D)`. -/
theorem ExtDeliver.isPos_ofDeliver_iff (D : RunOp H) (hD : D.kind = .deliver) :
    (ExtDeliver.ofDeliver D hD).isPos H ↔ (H.alphaDeliver D hD).rn H < H.opDn D := by
  dsimp only [ExtDeliver.isPos, alphaDeliver]
  rw [H.regRn_eq_owner_rn, H.regDn_at_w1_eq_opDn hD]

/-- A `remove` `R` is positive iff `rn(R) < dn(α(R))`. -/
theorem ExtRemove.isPos_ofRemove_iff (R : RunOp H) (hR : R.kind = .remove) :
    (ExtRemove.ofRemove R hR).isPos H ↔ H.opRn R < (H.alphaRemove R hR).dn H := by
  dsimp only [ExtRemove.isPos, alphaRemove]
  rw [H.regRn_at_w1_eq_opRn hR, H.regDn_eq_owner_dn]

/-- `w1Pos` of `α(R)` equals `lastIdxBefore (is pWriteDn) r2(R)`. -/
theorem alphaRemove_w1Pos (R : RunOp H) (hR : R.kind = .remove) :
    (H.alphaRemove R hR).w1Pos H =
      lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteDn) (R.removeTuple H hR).r2 :=
  H.ownerOfWriteDn_w1Pos _ _

/-- `w1Pos` of `α(D)` equals `lastIdxBefore (is hRemWriteRn) r2(D)`. -/
theorem alphaDeliver_w1Pos (D : RunOp H) (hD : D.kind = .deliver) :
    (H.alphaDeliver D hD).w1Pos H =
      lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) (D.deliverTuple H hD).r2 :=
  H.ownerOfWriteRn_w1Pos _ _

/-- `longCheckColor` equals `(H.states r2(C)).regTp`. -/
theorem longCheckColor_eq {C : RunOp H} (hC : C.kind = .check)
    (hlong : (H.states C.start).regFh = false) :
    H.longCheckColor hC hlong = (H.states (C.longCheckTuple H hC hlong).r2).regTp := by rfl

/-- When `rhoExt C hC = .ofDeliver D hD`, `H.rho C = D`. -/
theorem rho_eq_of_rhoExt {C D : RunOp H} (hC : C.kind = .check) (hD : D.kind = .deliver)
    (hrho : H.rhoExt C hC = .ofDeliver D hD) : H.rho C = D := by
  unfold rho
  rw [dite_eq_left hC, hrho]

/-- Characterization of `opDn`. -/
theorem opDn_eq (X : RunOp H) : H.opDn X = countBefore H.isPEnq (X.start + 1) := rfl

/-- Characterization of `opRn`. -/
theorem opRn_eq (X : RunOp H) :
    H.opRn X = countBefore (fun k ↦ (H.actions k).tag = .hRemDeq) (X.start + 1) := rfl

/-- No real `deliver` precedes or equals `I_p`. -/
theorem ExtDeliver.not_ofDeliver_le_initP (D : RunOp H) (hD : D.kind = .deliver) :
    ¬ (ExtDeliver.ofDeliver D hD).le H .initP := by
  simp [ExtDeliver.le, ExtDeliver.pos]

/-- Delivery number of `I_p` is `0`. -/
theorem ExtDeliver.dn_initP : (ExtDeliver.initP : ExtDeliver H).dn H = 0 := rfl

/-- Delivery number of a real `deliver` `D` is `H.opDn D`. -/
theorem ExtDeliver.dn_ofDeliver (D : RunOp H) (hD : D.kind = .deliver) :
    (ExtDeliver.ofDeliver D hD).dn H = H.opDn D := rfl

/-- Order on real `deliver` operations in `ExtDeliver` agrees with start times. -/
theorem ExtDeliver.lt_ofDeliver_iff (D₁ D₂ : RunOp H) (h1 : D₁.kind = .deliver)
    (h2 : D₂.kind = .deliver) :
    (ExtDeliver.ofDeliver D₁ h1).lt H (.ofDeliver D₂ h2) ↔ D₁.start < D₂.start := by
  simp [ExtDeliver.lt, ExtDeliver.pos]

/-- No real `remove` precedes or equals `I_h`. -/
theorem ExtRemove.not_ofRemove_le_initH (R : RunOp H) (hR : R.kind = .remove) :
    ¬ (ExtRemove.ofRemove R hR).le H .initH := by
  simp [ExtRemove.le, ExtRemove.pos]

/-- Nothing is strictly less than `I_h` in `ExtRemove`. -/
theorem ExtRemove.not_lt_initH (e : ExtRemove H) : ¬ e.lt H .initH := by
  simp [ExtRemove.lt, ExtRemove.pos]

/-- Removal number of `I_h` is `0`. -/
theorem ExtRemove.rn_initH : (ExtRemove.initH : ExtRemove H).rn H = 0 := rfl

/-- Removal number of a real `remove` `R` is `H.opRn R`. -/
theorem ExtRemove.rn_ofRemove (R : RunOp H) (hR : R.kind = .remove) :
    (ExtRemove.ofRemove R hR).rn H = H.opRn R := rfl

end MailboxRun

end Papers.arxiv_1307_5619
