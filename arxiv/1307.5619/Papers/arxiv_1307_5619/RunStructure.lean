module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Abraham, Gal Amram, "On the Mailbox
   Problem", arXiv:1307.5619, https://arxiv.org/abs/1307.5619. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_5619.Registers
public import Papers.arxiv_1307_5619.Specification

import Mathlib.Data.Nat.Find

/-!
# Extended Run Structure: High-Level Operations, Protocol Eq. `(FF)`, and FIFO Queue

Constructs the high-level operation executions (`DeliverTuple`, `LongCheckTuple`, `RemoveTuple`,
`RunOp H`) of the extended run structure `H̄` (`Section 3`, `main.tex:802–899`; `Section 4`,
`main.tex:1260–1272`) from any `MailboxRun Letter`, establishes serial-process non-overlap,
unique action ownership `[a]`, homeowner protocol Eq. `(FF)` (`PL` 6), and the FIFO queue
correspondence lemma (`main.tex:663, 838, 1225–1232`).
-/

public section

namespace Papers.arxiv_1307_5619

namespace MailboxRun

variable {Letter : Type*} (H : MailboxRun Letter)

/-- First index `≥ a` satisfying `P`, given an upper witness `b ≥ a` with `P b`. -/
private theorem exists_first_ge (P : ℕ → Prop) {a b : ℕ}
    (hab : a ≤ b) (hPb : P b) :
    ∃ t : ℕ, a ≤ t ∧ t ≤ b ∧ P t ∧ ∀ k, a ≤ k → k < t → ¬ P k := by
  classical
  have hex : ∃ n : ℕ, a ≤ n ∧ P n := ⟨b, hab, hPb⟩
  let t := Nat.find hex
  have ht := Nat.find_spec hex
  have hle : t ≤ b := Nat.find_min' hex ⟨hab, hPb⟩
  refine ⟨t, ht.1, hle, ht.2, fun k hk1 hk2 hPk ↦ ?_⟩
  exact Nat.find_min hex hk2 ⟨hk1, hPk⟩

/-! ### Completed operation tuples (`DeliverTuple`, `LongCheckTuple`, `RemoveTuple`) -/

/-- Exact 6-step action trace of a completed `deliver` operation execution (`main.tex:826`). -/
structure DeliverTuple where
  /-- Step index of `enq(D)` (line 1). -/
  enq : ℕ
  /-- Letter parameter passed to `deliver(letter)`. -/
  letter : Letter
  /-- Step index of `w1(D)` (`D_num := dn`, line 2). -/
  w1 : ℕ
  /-- Step index of `r1(D)` (`t := T_H`, line 3). -/
  r1 : ℕ
  /-- Step index of `w2(D)` (`T_P := 1 - t`, line 4). -/
  w2 : ℕ
  /-- Step index of `r2(D)` (`rn := R_num`, line 5). -/
  r2 : ℕ
  /-- Step index of `w3(D)` (`F_P := ...`, line 6). -/
  w3 : ℕ
  /-- Activity of the final step `w3`. -/
  w3_active : H.active w3
  /-- Strict step order `enq < w1`. -/
  lt_enq_w1 : enq < w1
  /-- Strict step order `w1 < r1`. -/
  lt_w1_r1 : w1 < r1
  /-- Strict step order `r1 < w2`. -/
  lt_r1_w2 : r1 < w2
  /-- Strict step order `w2 < r2`. -/
  lt_w2_r2 : w2 < r2
  /-- Strict step order `r2 < w3`. -/
  lt_r2_w3 : r2 < w3
  /-- Action at `enq`. -/
  act_enq : H.actions enq = .pEnq letter
  /-- Action at `w1`. -/
  act_w1 : H.actions w1 = .pWriteDn
  /-- Action at `r1`. -/
  act_r1 : H.actions r1 = .pReadTh
  /-- Action at `w2`. -/
  act_w2 : H.actions w2 = .pWriteTp
  /-- Action at `r2`. -/
  act_r2 : H.actions r2 = .pReadRn
  /-- Action at `w3`. -/
  act_w3 : H.actions w3 = .pWriteFp
  /-- No other postman actions occur in `(enq, w3)` besides `{w1, r1, w2, r2}`. -/
  no_postman_between : ∀ k, enq < k → k < w3 → H.isPostmanStep k →
    k = w1 ∨ k = r1 ∨ k = w2 ∨ k = r2

/-- Extract the unique completed `DeliverTuple` starting at `t`. -/
theorem exists_deliverTuple {t : ℕ} {ℓ : Letter} (ht : H.active t) (hact : H.actions t = .pEnq ℓ) :
    ∃ D : DeliverTuple H, D.enq = t ∧ D.letter = ℓ := by
  obtain ⟨tEnd, htEnd_gt, htEnd_act, hactEnd⟩ := H.deliver_completes t ht ⟨ℓ, hact⟩
  have hstep0 := H.step_pEnq ht hact
  have hpEnd : H.isPostmanStep tEnd :=
    H.isPostmanStep_of_eq hactEnd MailboxAction.isPostman_pWriteFp
  have hnext : ∀ (a : ℕ), a ≤ tEnd →
      ∃ k, a ≤ k ∧ k ≤ tEnd ∧ H.isPostmanStep k ∧
        (∀ j, a ≤ j → j < k → ¬ H.isPostmanStep j) ∧
        (H.states k).pcP = (H.states a).pcP := by
    intro a ha
    obtain ⟨k, hk1, hk2, hpk, hnone⟩ := exists_first_ge H.isPostmanStep ha hpEnd
    have hst := H.postman_stutter_range hk1 (fun j _ hj2 ↦ H.active_of_lt (by omega) htEnd_act)
      hnone
    exact ⟨k, hk1, hk2, hpk, hnone, hst.1⟩
  obtain ⟨w1, hw1_ge, hw1_le, hw1_p, hw1_none, hw1_pc⟩ := hnext (t + 1) (by omega)
  have hw1_act : H.actions w1 = .pWriteDn :=
    (H.postman_action_of_pc (H.active_of_le hw1_le htEnd_act) hw1_p).2.1 (hw1_pc.trans hstep0.2.1)
  have hw1_ne_end : w1 < tEnd := by
    by_contra hge
    have : w1 = tEnd := by omega
    subst this; rw [hw1_act] at hactEnd; cases hactEnd
  have hstep1 := H.step_pWriteDn (H.active_of_le hw1_le htEnd_act) hw1_act
  obtain ⟨r1, hr1_ge, hr1_le, hr1_p, hr1_none, hr1_pc⟩ := hnext (w1 + 1) (by omega)
  have hr1_act : H.actions r1 = .pReadTh :=
    (H.postman_action_of_pc (H.active_of_le hr1_le htEnd_act) hr1_p).2.2.1
      (hr1_pc.trans hstep1.2.1)
  have hr1_ne_end : r1 < tEnd := by
    by_contra hge
    have : r1 = tEnd := by omega
    subst this; rw [hr1_act] at hactEnd; cases hactEnd
  have hstep2 := H.step_pReadTh (H.active_of_le hr1_le htEnd_act) hr1_act
  obtain ⟨w2, hw2_ge, hw2_le, hw2_p, hw2_none, hw2_pc⟩ := hnext (r1 + 1) (by omega)
  have hw2_act : H.actions w2 = .pWriteTp :=
    (H.postman_action_of_pc (H.active_of_le hw2_le htEnd_act) hw2_p).2.2.2.1
      (hw2_pc.trans hstep2.2.1)
  have hw2_ne_end : w2 < tEnd := by
    by_contra hge
    have : w2 = tEnd := by omega
    subst this; rw [hw2_act] at hactEnd; cases hactEnd
  have hstep3 := H.step_pWriteTp (H.active_of_le hw2_le htEnd_act) hw2_act
  obtain ⟨r2, hr2_ge, hr2_le, hr2_p, hr2_none, hr2_pc⟩ := hnext (w2 + 1) (by omega)
  have hr2_act : H.actions r2 = .pReadRn :=
    (H.postman_action_of_pc (H.active_of_le hr2_le htEnd_act) hr2_p).2.2.2.2.1
      (hr2_pc.trans hstep3.2.1)
  have hr2_ne_end : r2 < tEnd := by
    by_contra hge
    have : r2 = tEnd := by omega
    subst this; rw [hr2_act] at hactEnd; cases hactEnd
  have hstep4 := H.step_pReadRn (H.active_of_le hr2_le htEnd_act) hr2_act
  obtain ⟨w3, hw3_ge, hw3_le, hw3_p, hw3_none, hw3_pc⟩ := hnext (r2 + 1) (by omega)
  have hw3_act : H.actions w3 = .pWriteFp :=
    (H.postman_action_of_pc (H.active_of_le hw3_le htEnd_act) hw3_p).2.2.2.2.2
      (hw3_pc.trans hstep4.2.1)
  refine ⟨⟨t, ℓ, w1, r1, w2, r2, w3, H.active_of_le hw3_le htEnd_act,
    by omega, by omega, by omega, by omega, by omega,
    hact, hw1_act, hr1_act, hw2_act, hr2_act, hw3_act, ?_⟩, rfl, rfl⟩
  intro k hk1 hk2 hpk
  by_cases h1 : k < w1
  · exact (hw1_none k (by omega) h1 hpk).elim
  · by_cases h1' : k = w1
    · exact Or.inl h1'
    · by_cases h2 : k < r1
      · exact (hr1_none k (by omega) h2 hpk).elim
      · by_cases h2' : k = r1
        · exact Or.inr (Or.inl h2')
        · by_cases h3 : k < w2
          · exact (hw2_none k (by omega) h3 hpk).elim
          · by_cases h3' : k = w2
            · exact Or.inr (Or.inr (Or.inl h3'))
            · by_cases h4 : k < r2
              · exact (hr2_none k (by omega) h4 hpk).elim
              · by_cases h4' : k = r2
                · exact Or.inr (Or.inr (Or.inr h4'))
                · exact (hw3_none k (by omega) hk2 hpk).elim

/-- Exact local/register value equations for a completed `DeliverTuple`. -/
theorem deliverTuple_values (D : DeliverTuple H) :
    (H.states (D.w1 + 1)).regDn = countBefore (fun k ↦ (H.actions k).tag = .pWriteDn) D.w1 + 1 ∧
    (H.states D.w3).localDnP = (H.states (D.w1 + 1)).regDn ∧
    (H.states D.w2).localTP = (H.states D.r1).regTh ∧
    (H.states D.w3).localTP = (H.states D.r1).regTh ∧
    (H.states D.w3).localRnP = (H.states D.r2).regRn ∧
    (H.states (D.w2 + 1)).regTp = flipColor (H.states D.r1).regTh ∧
    (H.states (D.w3 + 1)).regFp =
      if (H.states D.r2).regRn < (H.states (D.w1 + 1)).regDn
      then colorToFp (flipColor (H.states D.r1).regTh) else fpEmpty := by
  have h01 := D.lt_enq_w1; have h12 := D.lt_w1_r1; have h23 := D.lt_r1_w2
  have h34 := D.lt_w2_r2; have h45 := D.lt_r2_w3
  have hw1a := H.active_of_lt (by omega : D.w1 < D.w3) D.w3_active
  have hr1a := H.active_of_lt (by omega : D.r1 < D.w3) D.w3_active
  have hw2a := H.active_of_lt (by omega : D.w2 < D.w3) D.w3_active
  have hr2a := H.active_of_lt (by omega : D.r2 < D.w3) D.w3_active
  have hs1 := H.step_pWriteDn hw1a D.act_w1
  have hs2 := H.step_pReadTh hr1a D.act_r1
  have hs3 := H.step_pWriteTp hw2a D.act_w2
  have hs4 := H.step_pReadRn hr2a D.act_r2
  have hs5 := H.step_pWriteFp D.w3_active D.act_w3
  have hst12 := H.postman_stutter_range (by omega : D.w1 + 1 ≤ D.r1)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) D.w3_active)
    (fun j hj1 hj2 hjp ↦ by
      rcases D.no_postman_between j (by omega) (by omega) hjp with rfl | rfl | rfl | rfl <;> omega)
  have hst23 := H.postman_stutter_range (by omega : D.r1 + 1 ≤ D.w2)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) D.w3_active)
    (fun j hj1 hj2 hjp ↦ by
      rcases D.no_postman_between j (by omega) (by omega) hjp with rfl | rfl | rfl | rfl <;> omega)
  have hst34 := H.postman_stutter_range (by omega : D.w2 + 1 ≤ D.r2)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) D.w3_active)
    (fun j hj1 hj2 hjp ↦ by
      rcases D.no_postman_between j (by omega) (by omega) hjp with rfl | rfl | rfl | rfl <;> omega)
  have hst45 := H.postman_stutter_range (by omega : D.r2 + 1 ≤ D.w3)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) D.w3_active)
    (fun j hj1 hj2 hjp ↦ by
      rcases D.no_postman_between j (by omega) (by omega) hjp with rfl | rfl | rfl | rfl <;> omega)
  have hcnt := H.regDn_eq_countBefore D.w1 (fun j hj ↦ H.active_of_lt (by omega) D.w3_active)
  have hdn_w3 : (H.states D.w3).localDnP = (H.states (D.w1 + 1)).regDn := by
    rw [hst45.2.1, hs4.2.2.1, hst34.2.1, hs3.2.2.1, hst23.2.1, hs2.2.2.1, hst12.2.1, hs1.2.2.1,
      hs1.2.2.2]
  have ht_w2 : (H.states D.w2).localTP = (H.states D.r1).regTh := by
    rw [hst23.2.2.2.1, hs2.2.2.2]
  have ht_w3 : (H.states D.w3).localTP = (H.states D.r1).regTh := by
    rw [hst45.2.2.2.1, hs4.2.2.2.1, hst34.2.2.2.1, hs3.2.2.2.1, ht_w2]
  have hrn_w3 : (H.states D.w3).localRnP = (H.states D.r2).regRn := by
    rw [hst45.2.2.1, hs4.2.2.2.2]
  refine ⟨by rw [hs1.2.2.2, hcnt.1], hdn_w3, ht_w2, ht_w3, hrn_w3, ?_, ?_⟩
  · rw [hs3.2.2.2.2, ht_w2]
  · rw [hs5.2.2, hrn_w3, hdn_w3, ht_w3]

/-- Exact action trace of a completed long `check` operation (`main.tex:830–833`). -/
structure LongCheckTuple where
  /-- Step index of `r0(C)` (`fh := F_H`, reading `false`). -/
  r0 : ℕ
  /-- Step index of `r1(C)` (`th := T_H`). -/
  r1 : ℕ
  /-- Step index of `r2(C)` (`tp := T_P`). -/
  r2 : ℕ
  /-- Step index of `r3(C)` (`fp := F_P; return ...`). -/
  r3 : ℕ
  /-- Activity of `r3`. -/
  r3_active : H.active r3
  /-- Strict step order `r0 < r1`. -/
  lt_r0_r1 : r0 < r1
  /-- Strict step order `r1 < r2`. -/
  lt_r1_r2 : r1 < r2
  /-- Strict step order `r2 < r3`. -/
  lt_r2_r3 : r2 < r3
  /-- Action at `r0`. -/
  act_r0 : H.actions r0 = .hCheckReadFh
  /-- Long check guard: `F_H = false` at `r0`. -/
  regFh_false : (H.states r0).regFh = false
  /-- Action at `r1`. -/
  act_r1 : H.actions r1 = .hCheckReadTh
  /-- Action at `r2`. -/
  act_r2 : H.actions r2 = .hCheckReadTp
  /-- Action at `r3`. -/
  act_r3 : H.actions r3 = .hCheckReadFp
  /-- No other homeowner actions occur in `(r0, r3)` besides `{r1, r2}`. -/
  no_homeowner_between : ∀ k, r0 < k → k < r3 → H.isHomeownerStep k → k = r1 ∨ k = r2

/-- Extract the unique completed `LongCheckTuple` starting at `t` when `regFh = false`. -/
theorem exists_longCheckTuple {t : ℕ} (ht : H.active t) (hact : H.actions t = .hCheckReadFh)
    (hfh : (H.states t).regFh = false) :
    ∃ C : LongCheckTuple H, C.r0 = t := by
  obtain ⟨tEnd, htEnd_gt, htEnd_act, hactEnd⟩ := H.longCheck_completes t ht hact hfh
  have hstep0 := H.step_hCheckReadFh ht hact
  have hpc1 : (H.states (t + 1)).pcH = .checkReadTh := by rw [hstep0.2.2, hfh]; rfl
  have hhEnd : H.isHomeownerStep tEnd :=
    H.isHomeownerStep_of_eq hactEnd MailboxAction.isHomeowner_hCheckReadFp
  have hnext : ∀ (a : ℕ), a ≤ tEnd →
      ∃ k, a ≤ k ∧ k ≤ tEnd ∧ H.isHomeownerStep k ∧
        (∀ j, a ≤ j → j < k → ¬ H.isHomeownerStep j) ∧
        (H.states k).pcH = (H.states a).pcH := by
    intro a ha
    obtain ⟨k, hk1, hk2, hhk, hnone⟩ := exists_first_ge H.isHomeownerStep ha hhEnd
    have hst := H.homeowner_stutter_range hk1 (fun j _ hj2 ↦ H.active_of_lt (by omega) htEnd_act)
      hnone
    exact ⟨k, hk1, hk2, hhk, hnone, hst.1⟩
  obtain ⟨r1, hr1_ge, hr1_le, hr1_h, hr1_none, hr1_pc⟩ := hnext (t + 1) (by omega)
  have hr1_act : H.actions r1 = .hCheckReadTh :=
    (H.homeowner_action_of_pc (H.active_of_le hr1_le htEnd_act) hr1_h).2.1 (hr1_pc.trans hpc1)
  have hr1_ne_end : r1 < tEnd := by
    by_contra hge
    have : r1 = tEnd := by omega
    subst this; rw [hr1_act] at hactEnd; cases hactEnd
  have hstep1 := H.step_hCheckReadTh (H.active_of_le hr1_le htEnd_act) hr1_act
  obtain ⟨r2, hr2_ge, hr2_le, hr2_h, hr2_none, hr2_pc⟩ := hnext (r1 + 1) (by omega)
  have hr2_act : H.actions r2 = .hCheckReadTp :=
    (H.homeowner_action_of_pc (H.active_of_le hr2_le htEnd_act) hr2_h).2.2.1
      (hr2_pc.trans hstep1.2.2)
  have hr2_ne_end : r2 < tEnd := by
    by_contra hge
    have : r2 = tEnd := by omega
    subst this; rw [hr2_act] at hactEnd; cases hactEnd
  have hstep2 := H.step_hCheckReadTp (H.active_of_le hr2_le htEnd_act) hr2_act
  obtain ⟨r3, hr3_ge, hr3_le, hr3_h, hr3_none, hr3_pc⟩ := hnext (r2 + 1) (by omega)
  have hr3_act : H.actions r3 = .hCheckReadFp :=
    (H.homeowner_action_of_pc (H.active_of_le hr3_le htEnd_act) hr3_h).2.2.2.1
      (hr3_pc.trans hstep2.2.2.2)
  refine ⟨⟨t, r1, r2, r3, H.active_of_le hr3_le htEnd_act,
    by omega, by omega, by omega, hact, hfh, hr1_act, hr2_act, hr3_act, ?_⟩, rfl⟩
  intro k hk1 hk2 hhk
  by_cases h1 : k < r1
  · exact (hr1_none k (by omega) h1 hhk).elim
  · by_cases h1' : k = r1
    · exact Or.inl h1'
    · by_cases h2 : k < r2
      · exact (hr2_none k (by omega) h2 hhk).elim
      · by_cases h2' : k = r2
        · exact Or.inr h2'
        · exact (hr3_none k (by omega) hk2 hhk).elim

/-- Exact local/register value equations for a completed `LongCheckTuple`. -/
theorem longCheckTuple_values (C : LongCheckTuple H) :
    (H.states C.r3).localTh = (H.states C.r1).regTh ∧
    (H.states C.r3).localTp = (H.states C.r2).regTp ∧
    (H.states (C.r3 + 1)).pcH =
      if decide ((H.states C.r2).regTp ≠ (H.states C.r1).regTh ∧
        (H.states C.r3).regFp = colorToFp (H.states C.r2).regTp)
      then .remDeq else .checkReadFh := by
  have h01 := C.lt_r0_r1; have h12 := C.lt_r1_r2; have h23 := C.lt_r2_r3
  have hr1a := H.active_of_lt (by omega : C.r1 < C.r3) C.r3_active
  have hr2a := H.active_of_lt (by omega : C.r2 < C.r3) C.r3_active
  have hs1 := H.step_hCheckReadTh hr1a C.act_r1
  have hs2 := H.step_hCheckReadTp hr2a C.act_r2
  have hs3 := H.step_hCheckReadFp C.r3_active C.act_r3
  have hst12 := H.homeowner_stutter_range (by omega : C.r1 + 1 ≤ C.r2)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) C.r3_active)
    (fun j hj1 hj2 hjh ↦ by
      rcases C.no_homeowner_between j (by omega) (by omega) hjh with rfl | rfl <;> omega)
  have hst23 := H.homeowner_stutter_range (by omega : C.r2 + 1 ≤ C.r3)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) C.r3_active)
    (fun j hj1 hj2 hjh ↦ by
      rcases C.no_homeowner_between j (by omega) (by omega) hjh with rfl | rfl <;> omega)
  have hth : (H.states C.r3).localTh = (H.states C.r1).regTh := by
    rw [hst23.2.2.1, hs2.2.1, hst12.2.2.1, hs1.2.1]
  have htp : (H.states C.r3).localTp = (H.states C.r2).regTp := by
    rw [hst23.2.2.2.1, hs2.2.2.1]
  refine ⟨hth, htp, ?_⟩
  rw [hs3.2.2, hth, htp]

/-- Exact 6-step action trace of a completed `remove` operation (`main.tex:837–840`). -/
structure RemoveTuple where
  /-- Step index of `deq(R)` (line 1). -/
  deq : ℕ
  /-- Step index of `w1(R)` (`R_num := rn`, line 2). -/
  w1 : ℕ
  /-- Step index of `r1(R)` (`t := T_P`, line 3). -/
  r1 : ℕ
  /-- Step index of `w2(R)` (`T_H := t`, line 4). -/
  w2 : ℕ
  /-- Step index of `r2(R)` (`dn := D_num`, line 5). -/
  r2 : ℕ
  /-- Step index of `w3(R)` (`F_H := (rn < dn)`, line 6). -/
  w3 : ℕ
  /-- Activity of `w3`. -/
  w3_active : H.active w3
  /-- Strict step order `deq < w1`. -/
  lt_deq_w1 : deq < w1
  /-- Strict step order `w1 < r1`. -/
  lt_w1_r1 : w1 < r1
  /-- Strict step order `r1 < w2`. -/
  lt_r1_w2 : r1 < w2
  /-- Strict step order `w2 < r2`. -/
  lt_w2_r2 : w2 < r2
  /-- Strict step order `r2 < w3`. -/
  lt_r2_w3 : r2 < w3
  /-- Action at `deq`. -/
  act_deq : H.actions deq = .hRemDeq
  /-- Action at `w1`. -/
  act_w1 : H.actions w1 = .hRemWriteRn
  /-- Action at `r1`. -/
  act_r1 : H.actions r1 = .hRemReadTp
  /-- Action at `w2`. -/
  act_w2 : H.actions w2 = .hRemWriteTh
  /-- Action at `r2`. -/
  act_r2 : H.actions r2 = .hRemReadDn
  /-- Action at `w3`. -/
  act_w3 : H.actions w3 = .hRemWriteFh
  /-- No other homeowner actions occur in `(deq, w3)` besides `{w1, r1, w2, r2}`. -/
  no_homeowner_between : ∀ k, deq < k → k < w3 → H.isHomeownerStep k →
    k = w1 ∨ k = r1 ∨ k = w2 ∨ k = r2

/-- Extract the unique completed `RemoveTuple` starting at `t`. -/
theorem exists_removeTuple {t : ℕ} (ht : H.active t) (hact : H.actions t = .hRemDeq) :
    ∃ R : RemoveTuple H, R.deq = t := by
  obtain ⟨tEnd, htEnd_gt, htEnd_act, hactEnd⟩ := H.remove_completes t ht hact
  have hstep0 := H.step_hRemDeq ht hact
  have hhEnd : H.isHomeownerStep tEnd :=
    H.isHomeownerStep_of_eq hactEnd MailboxAction.isHomeowner_hRemWriteFh
  have hnext : ∀ (a : ℕ), a ≤ tEnd →
      ∃ k, a ≤ k ∧ k ≤ tEnd ∧ H.isHomeownerStep k ∧
        (∀ j, a ≤ j → j < k → ¬ H.isHomeownerStep j) ∧
        (H.states k).pcH = (H.states a).pcH := by
    intro a ha
    obtain ⟨k, hk1, hk2, hhk, hnone⟩ := exists_first_ge H.isHomeownerStep ha hhEnd
    have hst := H.homeowner_stutter_range hk1 (fun j _ hj2 ↦ H.active_of_lt (by omega) htEnd_act)
      hnone
    exact ⟨k, hk1, hk2, hhk, hnone, hst.1⟩
  obtain ⟨w1, hw1_ge, hw1_le, hw1_h, hw1_none, hw1_pc⟩ := hnext (t + 1) (by omega)
  have hw1_act : H.actions w1 = .hRemWriteRn :=
    (H.homeowner_action_of_pc (H.active_of_le hw1_le htEnd_act) hw1_h).2.2.2.2.2.1
      (hw1_pc.trans hstep0.2.1)
  have hw1_ne_end : w1 < tEnd := by
    by_contra hge
    have : w1 = tEnd := by omega
    subst this; rw [hw1_act] at hactEnd; cases hactEnd
  have hstep1 := H.step_hRemWriteRn (H.active_of_le hw1_le htEnd_act) hw1_act
  obtain ⟨r1, hr1_ge, hr1_le, hr1_h, hr1_none, hr1_pc⟩ := hnext (w1 + 1) (by omega)
  have hr1_act : H.actions r1 = .hRemReadTp :=
    (H.homeowner_action_of_pc (H.active_of_le hr1_le htEnd_act) hr1_h).2.2.2.2.2.2.1
      (hr1_pc.trans hstep1.2.1)
  have hr1_ne_end : r1 < tEnd := by
    by_contra hge
    have : r1 = tEnd := by omega
    subst this; rw [hr1_act] at hactEnd; cases hactEnd
  have hstep2 := H.step_hRemReadTp (H.active_of_le hr1_le htEnd_act) hr1_act
  obtain ⟨w2, hw2_ge, hw2_le, hw2_h, hw2_none, hw2_pc⟩ := hnext (r1 + 1) (by omega)
  have hw2_act : H.actions w2 = .hRemWriteTh :=
    (H.homeowner_action_of_pc (H.active_of_le hw2_le htEnd_act) hw2_h).2.2.2.2.2.2.2.1
      (hw2_pc.trans hstep2.2.1)
  have hw2_ne_end : w2 < tEnd := by
    by_contra hge
    have : w2 = tEnd := by omega
    subst this; rw [hw2_act] at hactEnd; cases hactEnd
  have hstep3 := H.step_hRemWriteTh (H.active_of_le hw2_le htEnd_act) hw2_act
  obtain ⟨r2, hr2_ge, hr2_le, hr2_h, hr2_none, hr2_pc⟩ := hnext (w2 + 1) (by omega)
  have hr2_act : H.actions r2 = .hRemReadDn :=
    (H.homeowner_action_of_pc (H.active_of_le hr2_le htEnd_act) hr2_h).2.2.2.2.2.2.2.2.1
      (hr2_pc.trans hstep3.2.1)
  have hr2_ne_end : r2 < tEnd := by
    by_contra hge
    have : r2 = tEnd := by omega
    subst this; rw [hr2_act] at hactEnd; cases hactEnd
  have hstep4 := H.step_hRemReadDn (H.active_of_le hr2_le htEnd_act) hr2_act
  obtain ⟨w3, hw3_ge, hw3_le, hw3_h, hw3_none, hw3_pc⟩ := hnext (r2 + 1) (by omega)
  have hw3_act : H.actions w3 = .hRemWriteFh :=
    (H.homeowner_action_of_pc (H.active_of_le hw3_le htEnd_act) hw3_h).2.2.2.2.2.2.2.2.2
      (hw3_pc.trans hstep4.2.1)
  refine ⟨⟨t, w1, r1, w2, r2, w3, H.active_of_le hw3_le htEnd_act,
    by omega, by omega, by omega, by omega, by omega,
    hact, hw1_act, hr1_act, hw2_act, hr2_act, hw3_act, ?_⟩, rfl⟩
  intro k hk1 hk2 hhk
  by_cases h1 : k < w1
  · exact (hw1_none k (by omega) h1 hhk).elim
  · by_cases h1' : k = w1
    · exact Or.inl h1'
    · by_cases h2 : k < r1
      · exact (hr1_none k (by omega) h2 hhk).elim
      · by_cases h2' : k = r1
        · exact Or.inr (Or.inl h2')
        · by_cases h3 : k < w2
          · exact (hw2_none k (by omega) h3 hhk).elim
          · by_cases h3' : k = w2
            · exact Or.inr (Or.inr (Or.inl h3'))
            · by_cases h4 : k < r2
              · exact (hr2_none k (by omega) h4 hhk).elim
              · by_cases h4' : k = r2
                · exact Or.inr (Or.inr (Or.inr h4'))
                · exact (hw3_none k (by omega) hk2 hhk).elim

/-- Exact local/register value equations for a completed `RemoveTuple`. -/
theorem removeTuple_values (R : RemoveTuple H) :
    (H.states (R.w1 + 1)).regRn = countBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) R.w1 + 1 ∧
    (H.states R.w3).localRnH = (H.states (R.w1 + 1)).regRn ∧
    (H.states (R.w2 + 1)).regTh = (H.states R.r1).regTp ∧
    (H.states R.w3).localDnH = (H.states R.r2).regDn ∧
    (H.states (R.w3 + 1)).regFh =
      decide ((H.states (R.w1 + 1)).regRn < (H.states R.r2).regDn) := by
  have h01 := R.lt_deq_w1; have h12 := R.lt_w1_r1; have h23 := R.lt_r1_w2
  have h34 := R.lt_w2_r2; have h45 := R.lt_r2_w3
  have hw1a := H.active_of_lt (by omega : R.w1 < R.w3) R.w3_active
  have hr1a := H.active_of_lt (by omega : R.r1 < R.w3) R.w3_active
  have hw2a := H.active_of_lt (by omega : R.w2 < R.w3) R.w3_active
  have hr2a := H.active_of_lt (by omega : R.r2 < R.w3) R.w3_active
  have hs1 := H.step_hRemWriteRn hw1a R.act_w1
  have hs2 := H.step_hRemReadTp hr1a R.act_r1
  have hs3 := H.step_hRemWriteTh hw2a R.act_w2
  have hs4 := H.step_hRemReadDn hr2a R.act_r2
  have hs5 := H.step_hRemWriteFh R.w3_active R.act_w3
  have hst12 := H.homeowner_stutter_range (by omega : R.w1 + 1 ≤ R.r1)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) R.w3_active)
    (fun j hj1 hj2 hjh ↦ by
      rcases R.no_homeowner_between j (by omega) (by omega) hjh with rfl | rfl | rfl | rfl <;>
        omega)
  have hst23 := H.homeowner_stutter_range (by omega : R.r1 + 1 ≤ R.w2)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) R.w3_active)
    (fun j hj1 hj2 hjh ↦ by
      rcases R.no_homeowner_between j (by omega) (by omega) hjh with rfl | rfl | rfl | rfl <;>
        omega)
  have hst34 := H.homeowner_stutter_range (by omega : R.w2 + 1 ≤ R.r2)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) R.w3_active)
    (fun j hj1 hj2 hjh ↦ by
      rcases R.no_homeowner_between j (by omega) (by omega) hjh with rfl | rfl | rfl | rfl <;>
        omega)
  have hst45 := H.homeowner_stutter_range (by omega : R.r2 + 1 ≤ R.w3)
    (fun j _ hj2 ↦ H.active_of_lt (by omega) R.w3_active)
    (fun j hj1 hj2 hjh ↦ by
      rcases R.no_homeowner_between j (by omega) (by omega) hjh with rfl | rfl | rfl | rfl <;>
        omega)
  have hcnt := H.regRn_eq_countBefore R.w1 (fun j hj ↦ H.active_of_lt (by omega) R.w3_active)
  have hrn_w3 : (H.states R.w3).localRnH = (H.states (R.w1 + 1)).regRn := by
    rw [hst45.2.2.2.2.2.1, hs4.2.2.1, hst34.2.2.2.2.2.1, hs3.2.2.1,
      hst23.2.2.2.2.2.1, hs2.2.2.1, hst12.2.2.2.2.2.1, hs1.2.2.1, hs1.2.2.2]
  have hth : (H.states (R.w2 + 1)).regTh = (H.states R.r1).regTp := by
    rw [hs3.2.2.2, hst23.2.2.2.2.2.2.2.1, hs2.2.2.2]
  have hdn : (H.states R.w3).localDnH = (H.states R.r2).regDn := by
    rw [hst45.2.2.2.2.2.2.1, hs4.2.2.2]
  refine ⟨by rw [hs1.2.2.2, hcnt.1], hrn_w3, hth, hdn, ?_⟩
  rw [hs5.2.2, hrn_w3, hdn]

/-! ### Uniqueness, non-overlap, and owner mapping `[a]` -/

/-- Two `DeliverTuple`s starting at the same `enq` have identical step indices. -/
theorem deliverTuple_unique {D₁ D₂ : DeliverTuple H} (h : D₁.enq = D₂.enq) :
    D₁.w1 = D₂.w1 ∧ D₁.r1 = D₂.r1 ∧ D₁.w2 = D₂.w2 ∧ D₁.r2 = D₂.r2 ∧ D₁.w3 = D₂.w3 ∧
    D₁.letter = D₂.letter := by
  have ha1 := D₁.lt_enq_w1; have ha2 := D₁.lt_w1_r1; have ha3 := D₁.lt_r1_w2
  have ha4 := D₁.lt_w2_r2; have ha5 := D₁.lt_r2_w3
  have hb1 := D₂.lt_enq_w1; have hb2 := D₂.lt_w1_r1; have hb3 := D₂.lt_r1_w2
  have hb4 := D₂.lt_w2_r2; have hb5 := D₂.lt_r2_w3
  have hlet : D₁.letter = D₂.letter := by
    have h1 := D₁.act_enq; rw [h, D₂.act_enq] at h1; exact (MailboxAction.pEnq.inj h1).symm
  have hw3_eq : D₁.w3 = D₂.w3 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : H.isPostmanStep D₁.w3 :=
        H.isPostmanStep_of_eq D₁.act_w3 MailboxAction.isPostman_pWriteFp
      rcases D₂.no_postman_between D₁.w3 (by omega) hlt hp with hEq | hEq | hEq | hEq <;>
        have := D₁.act_w3 <;> rw [hEq] at this
      · rw [D₂.act_w1] at this; cases this
      · rw [D₂.act_r1] at this; cases this
      · rw [D₂.act_w2] at this; cases this
      · rw [D₂.act_r2] at this; cases this
    · have hp : H.isPostmanStep D₂.w3 :=
        H.isPostmanStep_of_eq D₂.act_w3 MailboxAction.isPostman_pWriteFp
      rcases D₁.no_postman_between D₂.w3 (by omega) hgt hp with hEq | hEq | hEq | hEq <;>
        have := D₂.act_w3 <;> rw [hEq] at this
      · rw [D₁.act_w1] at this; cases this
      · rw [D₁.act_r1] at this; cases this
      · rw [D₁.act_w2] at this; cases this
      · rw [D₁.act_r2] at this; cases this
  have hmem : ∀ k, D₁.enq < k → k < D₁.w3 → H.isPostmanStep k →
      k = D₂.w1 ∨ k = D₂.r1 ∨ k = D₂.w2 ∨ k = D₂.r2 := fun k h1 h2 hp ↦
    D₂.no_postman_between k (by omega) (by omega) hp
  have hw1 : D₁.w1 = D₂.w1 := by
    have hp : H.isPostmanStep D₁.w1 :=
      H.isPostmanStep_of_eq D₁.act_w1 MailboxAction.isPostman_pWriteDn
    rcases hmem D₁.w1 ha1 (by omega) hp with hEq | hEq | hEq | hEq
    · exact hEq
    · have := D₁.act_w1; rw [hEq, D₂.act_r1] at this; cases this
    · have := D₁.act_w1; rw [hEq, D₂.act_w2] at this; cases this
    · have := D₁.act_w1; rw [hEq, D₂.act_r2] at this; cases this
  have hr1 : D₁.r1 = D₂.r1 := by
    have hp : H.isPostmanStep D₁.r1 :=
      H.isPostmanStep_of_eq D₁.act_r1 MailboxAction.isPostman_pReadTh
    rcases hmem D₁.r1 (by omega) (by omega) hp with hEq | hEq | hEq | hEq
    · have := D₁.act_r1; rw [hEq, D₂.act_w1] at this; cases this
    · exact hEq
    · have := D₁.act_r1; rw [hEq, D₂.act_w2] at this; cases this
    · have := D₁.act_r1; rw [hEq, D₂.act_r2] at this; cases this
  have hw2 : D₁.w2 = D₂.w2 := by
    have hp : H.isPostmanStep D₁.w2 :=
      H.isPostmanStep_of_eq D₁.act_w2 MailboxAction.isPostman_pWriteTp
    rcases hmem D₁.w2 (by omega) (by omega) hp with hEq | hEq | hEq | hEq
    · have := D₁.act_w2; rw [hEq, D₂.act_w1] at this; cases this
    · have := D₁.act_w2; rw [hEq, D₂.act_r1] at this; cases this
    · exact hEq
    · have := D₁.act_w2; rw [hEq, D₂.act_r2] at this; cases this
  have hr2 : D₁.r2 = D₂.r2 := by
    have hp : H.isPostmanStep D₁.r2 :=
      H.isPostmanStep_of_eq D₁.act_r2 MailboxAction.isPostman_pReadRn
    rcases hmem D₁.r2 (by omega) (by omega) hp with hEq | hEq | hEq | hEq
    · have := D₁.act_r2; rw [hEq, D₂.act_w1] at this; cases this
    · have := D₁.act_r2; rw [hEq, D₂.act_r1] at this; cases this
    · have := D₁.act_r2; rw [hEq, D₂.act_w2] at this; cases this
    · exact hEq
  exact ⟨hw1, hr1, hw2, hr2, hw3_eq, hlet⟩

/-- Two `DeliverTuple`s with `D₁.enq < D₂.enq` are strictly non-overlapping (`D₁.w3 < D₂.enq`). -/
theorem deliverTuple_disjoint {D₁ D₂ : DeliverTuple H} (h : D₁.enq < D₂.enq) : D₁.w3 < D₂.enq := by
  by_contra hge
  by_cases hEq : D₂.enq = D₁.w3
  · have := D₂.act_enq; rw [hEq, D₁.act_w3] at this; cases this
  · have hp : H.isPostmanStep D₂.enq :=
      H.isPostmanStep_of_eq D₂.act_enq (MailboxAction.isPostman_pEnq _)
    rcases D₁.no_postman_between D₂.enq h (by omega) hp with hEq' | hEq' | hEq' | hEq' <;>
      have := D₂.act_enq <;> rw [hEq'] at this
    · rw [D₁.act_w1] at this; cases this
    · rw [D₁.act_r1] at this; cases this
    · rw [D₁.act_w2] at this; cases this
    · rw [D₁.act_r2] at this; cases this

/-- If no `pEnq` occurs in `[a, b)` and `(H.states a).pcP = .enq`, then
`(H.states b).pcP = .enq`. -/
theorem pcP_eq_enq_of_no_pEnq {a b : ℕ} (hab : a ≤ b)
    (hact : ∀ k, a ≤ k → k < b → H.active k)
    (ha : (H.states a).pcP = .enq) (hnone : ∀ k, a ≤ k → k < b → ¬ H.isPEnq k) :
    (H.states b).pcP = .enq := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact ha
  | succ k ih =>
    by_cases hEq : a = k + 1
    · subst hEq; exact ha
    · have ihk := ih (by omega) (fun j h1 h2 ↦ hact j h1 (by omega))
        (fun j h1 h2 ↦ hnone j h1 (by omega))
      by_cases hp : H.isPostmanStep k
      · have hpenq := (H.postman_action_of_pc (hact k (by omega) (by omega)) hp).1 ihk
        exact (hnone k (by omega) (by omega) hpenq).elim
      · exact (H.postman_stutter (hact k (by omega) (by omega)) hp).1.trans ihk

/-- Owner mapping `[a]` for postman steps with `pcP ≠ .enq`. -/
theorem exists_deliverTuple_of_postman_step {w : ℕ} (hw : H.active w)
    (hp : H.isPostmanStep w) (hne : (H.states w).pcP ≠ .enq) :
    ∃ D : DeliverTuple H, D.enq < w ∧ w ≤ D.w3 ∧
      (w = D.w1 ∨ w = D.r1 ∨ w = D.w2 ∨ w = D.r2 ∨ w = D.w3) := by
  cases hlast : lastIdxBefore H.isPEnq w with
  | bot =>
    have hnone := (lastIdxBefore_eq_bot_iff H.isPEnq w).1 hlast
    have hpc0 : (H.states 0).pcP = .enq := by rw [H.init]; rfl
    have hpcw := H.pcP_eq_enq_of_no_pEnq (Nat.zero_le w)
      (fun k _ hk ↦ H.active_of_lt hk hw) hpc0 (fun k _ hk ↦ hnone k hk)
    exact (hne hpcw).elim
  | coe t0 =>
    obtain ⟨ht0_lt, ht0_enq, hnone⟩ := (lastIdxBefore_eq_coe_iff H.isPEnq w t0).1 hlast
    obtain ⟨ℓ, hact0⟩ := (H.isPEnq_iff_exists).1 ht0_enq
    obtain ⟨D, hDenq, _⟩ := H.exists_deliverTuple (H.active_of_lt ht0_lt hw) hact0
    have hD1 := D.lt_enq_w1; have hD2 := D.lt_w1_r1; have hD3 := D.lt_r1_w2
    have hD4 := D.lt_w2_r2; have hD5 := D.lt_r2_w3
    have hw_le : w ≤ D.w3 := by
      by_contra hgt
      have hs := H.step_pWriteFp D.w3_active D.act_w3
      have hpcw := H.pcP_eq_enq_of_no_pEnq (by omega : D.w3 + 1 ≤ w)
        (fun k _ hk ↦ H.active_of_lt hk hw) hs.2.1
        (fun k hk1 hk2 ↦ hnone k (by omega) hk2)
      exact hne hpcw
    refine ⟨D, by omega, hw_le, ?_⟩
    by_cases hEq : w = D.w3
    · exact Or.inr (Or.inr (Or.inr (Or.inr hEq)))
    · rcases D.no_postman_between w (by omega) (by omega) hp with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Owner mapping `[a]` for `pWriteDn`. -/
theorem exists_deliverTuple_of_pWriteDn {w : ℕ} (hw : H.active w) (hact : H.actions w = .pWriteDn) :
    ∃ D : DeliverTuple H, D.w1 = w := by
  have hp : H.isPostmanStep w := H.isPostmanStep_of_eq hact MailboxAction.isPostman_pWriteDn
  have hs := H.step_pWriteDn hw hact
  obtain ⟨D, _, _, hcases⟩ :=
    H.exists_deliverTuple_of_postman_step hw hp (by rw [hs.1]; decide)
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨D, rfl⟩
  · rw [D.act_r1] at hact; cases hact
  · rw [D.act_w2] at hact; cases hact
  · rw [D.act_r2] at hact; cases hact
  · rw [D.act_w3] at hact; cases hact

/-- Owner mapping `[a]` for `pWriteTp`. -/
theorem exists_deliverTuple_of_pWriteTp {w : ℕ} (hw : H.active w) (hact : H.actions w = .pWriteTp) :
    ∃ D : DeliverTuple H, D.w2 = w := by
  have hp : H.isPostmanStep w := H.isPostmanStep_of_eq hact MailboxAction.isPostman_pWriteTp
  have hs := H.step_pWriteTp hw hact
  obtain ⟨D, _, _, hcases⟩ :=
    H.exists_deliverTuple_of_postman_step hw hp (by rw [hs.1]; decide)
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [D.act_w1] at hact; cases hact
  · rw [D.act_r1] at hact; cases hact
  · exact ⟨D, rfl⟩
  · rw [D.act_r2] at hact; cases hact
  · rw [D.act_w3] at hact; cases hact

/-- Owner mapping `[a]` for `pWriteFp`. -/
theorem exists_deliverTuple_of_pWriteFp {w : ℕ} (hw : H.active w) (hact : H.actions w = .pWriteFp) :
    ∃ D : DeliverTuple H, D.w3 = w := by
  have hp : H.isPostmanStep w := H.isPostmanStep_of_eq hact MailboxAction.isPostman_pWriteFp
  have hs := H.step_pWriteFp hw hact
  obtain ⟨D, _, _, hcases⟩ :=
    H.exists_deliverTuple_of_postman_step hw hp (by rw [hs.1]; decide)
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [D.act_w1] at hact; cases hact
  · rw [D.act_r1] at hact; cases hact
  · rw [D.act_w2] at hact; cases hact
  · rw [D.act_r2] at hact; cases hact
  · exact ⟨D, rfl⟩

/-- Two `RemoveTuple`s starting at the same `deq` have identical step indices. -/
theorem removeTuple_unique {R₁ R₂ : RemoveTuple H} (h : R₁.deq = R₂.deq) :
    R₁.w1 = R₂.w1 ∧ R₁.r1 = R₂.r1 ∧ R₁.w2 = R₂.w2 ∧ R₁.r2 = R₂.r2 ∧ R₁.w3 = R₂.w3 := by
  have ha1 := R₁.lt_deq_w1; have ha2 := R₁.lt_w1_r1; have ha3 := R₁.lt_r1_w2
  have ha4 := R₁.lt_w2_r2; have ha5 := R₁.lt_r2_w3
  have hb1 := R₂.lt_deq_w1; have hb2 := R₂.lt_w1_r1; have hb3 := R₂.lt_r1_w2
  have hb4 := R₂.lt_w2_r2; have hb5 := R₂.lt_r2_w3
  have hw3_eq : R₁.w3 = R₂.w3 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hh : H.isHomeownerStep R₁.w3 :=
        H.isHomeownerStep_of_eq R₁.act_w3 MailboxAction.isHomeowner_hRemWriteFh
      rcases R₂.no_homeowner_between R₁.w3 (by omega) hlt hh with hEq | hEq | hEq | hEq <;>
        have := R₁.act_w3 <;> rw [hEq] at this
      · rw [R₂.act_w1] at this; cases this
      · rw [R₂.act_r1] at this; cases this
      · rw [R₂.act_w2] at this; cases this
      · rw [R₂.act_r2] at this; cases this
    · have hh : H.isHomeownerStep R₂.w3 :=
        H.isHomeownerStep_of_eq R₂.act_w3 MailboxAction.isHomeowner_hRemWriteFh
      rcases R₁.no_homeowner_between R₂.w3 (by omega) hgt hh with hEq | hEq | hEq | hEq <;>
        have := R₂.act_w3 <;> rw [hEq] at this
      · rw [R₁.act_w1] at this; cases this
      · rw [R₁.act_r1] at this; cases this
      · rw [R₁.act_w2] at this; cases this
      · rw [R₁.act_r2] at this; cases this
  have hw1 : R₁.w1 = R₂.w1 := by
    have hh : H.isHomeownerStep R₁.w1 :=
      H.isHomeownerStep_of_eq R₁.act_w1 MailboxAction.isHomeowner_hRemWriteRn
    rcases R₂.no_homeowner_between R₁.w1 (by omega) (by omega) hh with hEq | hEq | hEq | hEq
    · exact hEq
    · have := R₁.act_w1; rw [hEq, R₂.act_r1] at this; cases this
    · have := R₁.act_w1; rw [hEq, R₂.act_w2] at this; cases this
    · have := R₁.act_w1; rw [hEq, R₂.act_r2] at this; cases this
  have hr1 : R₁.r1 = R₂.r1 := by
    have hh : H.isHomeownerStep R₁.r1 :=
      H.isHomeownerStep_of_eq R₁.act_r1 MailboxAction.isHomeowner_hRemReadTp
    rcases R₂.no_homeowner_between R₁.r1 (by omega) (by omega) hh with hEq | hEq | hEq | hEq
    · have := R₁.act_r1; rw [hEq, R₂.act_w1] at this; cases this
    · exact hEq
    · have := R₁.act_r1; rw [hEq, R₂.act_w2] at this; cases this
    · have := R₁.act_r1; rw [hEq, R₂.act_r2] at this; cases this
  have hw2 : R₁.w2 = R₂.w2 := by
    have hh : H.isHomeownerStep R₁.w2 :=
      H.isHomeownerStep_of_eq R₁.act_w2 MailboxAction.isHomeowner_hRemWriteTh
    rcases R₂.no_homeowner_between R₁.w2 (by omega) (by omega) hh with hEq | hEq | hEq | hEq
    · have := R₁.act_w2; rw [hEq, R₂.act_w1] at this; cases this
    · have := R₁.act_w2; rw [hEq, R₂.act_r1] at this; cases this
    · exact hEq
    · have := R₁.act_w2; rw [hEq, R₂.act_r2] at this; cases this
  have hr2 : R₁.r2 = R₂.r2 := by
    have hh : H.isHomeownerStep R₁.r2 :=
      H.isHomeownerStep_of_eq R₁.act_r2 MailboxAction.isHomeowner_hRemReadDn
    rcases R₂.no_homeowner_between R₁.r2 (by omega) (by omega) hh with hEq | hEq | hEq | hEq
    · have := R₁.act_r2; rw [hEq, R₂.act_w1] at this; cases this
    · have := R₁.act_r2; rw [hEq, R₂.act_r1] at this; cases this
    · have := R₁.act_r2; rw [hEq, R₂.act_w2] at this; cases this
    · exact hEq
  exact ⟨hw1, hr1, hw2, hr2, hw3_eq⟩

/-- Two `LongCheckTuple`s starting at the same `r0` have identical step indices. -/
theorem longCheckTuple_unique {C₁ C₂ : LongCheckTuple H} (h : C₁.r0 = C₂.r0) :
    C₁.r1 = C₂.r1 ∧ C₁.r2 = C₂.r2 ∧ C₁.r3 = C₂.r3 := by
  have ha1 := C₁.lt_r0_r1; have ha2 := C₁.lt_r1_r2; have ha3 := C₁.lt_r2_r3
  have hb1 := C₂.lt_r0_r1; have hb2 := C₂.lt_r1_r2; have hb3 := C₂.lt_r2_r3
  have hr3_eq : C₁.r3 = C₂.r3 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hh : H.isHomeownerStep C₁.r3 :=
        H.isHomeownerStep_of_eq C₁.act_r3 MailboxAction.isHomeowner_hCheckReadFp
      rcases C₂.no_homeowner_between C₁.r3 (by omega) hlt hh with hEq | hEq <;>
        have := C₁.act_r3 <;> rw [hEq] at this
      · rw [C₂.act_r1] at this; cases this
      · rw [C₂.act_r2] at this; cases this
    · have hh : H.isHomeownerStep C₂.r3 :=
        H.isHomeownerStep_of_eq C₂.act_r3 MailboxAction.isHomeowner_hCheckReadFp
      rcases C₁.no_homeowner_between C₂.r3 (by omega) hgt hh with hEq | hEq <;>
        have := C₂.act_r3 <;> rw [hEq] at this
      · rw [C₁.act_r1] at this; cases this
      · rw [C₁.act_r2] at this; cases this
  have hr1 : C₁.r1 = C₂.r1 := by
    have hh : H.isHomeownerStep C₁.r1 :=
      H.isHomeownerStep_of_eq C₁.act_r1 MailboxAction.isHomeowner_hCheckReadTh
    rcases C₂.no_homeowner_between C₁.r1 (by omega) (by omega) hh with hEq | hEq
    · exact hEq
    · have := C₁.act_r1; rw [hEq, C₂.act_r2] at this; cases this
  have hr2 : C₁.r2 = C₂.r2 := by
    have hh : H.isHomeownerStep C₁.r2 :=
      H.isHomeownerStep_of_eq C₁.act_r2 MailboxAction.isHomeowner_hCheckReadTp
    rcases C₂.no_homeowner_between C₁.r2 (by omega) (by omega) hh with hEq | hEq
    · have := C₁.act_r2; rw [hEq, C₂.act_r1] at this; cases this
    · exact hEq
  exact ⟨hr1, hr2, hr3_eq⟩

/-- If no `hRemDeq` occurs in `[a, b)` and `(H.states a).pcH` is not inside a `remove` body,
then `(H.states b).pcH` stays outside the `remove` body. -/
theorem pcH_not_in_remove_of_no_deq {a b : ℕ} (hab : a ≤ b)
    (hact : ∀ k, a ≤ k → k < b → H.active k)
    (ha : (H.states a).pcH = .checkReadFh ∨ (H.states a).pcH = .checkReadTh ∨
      (H.states a).pcH = .checkReadTp ∨ (H.states a).pcH = .checkReadFp ∨
      (H.states a).pcH = .remDeq)
    (hnone : ∀ k, a ≤ k → k < b → H.actions k ≠ .hRemDeq) :
    (H.states b).pcH = .checkReadFh ∨ (H.states b).pcH = .checkReadTh ∨
      (H.states b).pcH = .checkReadTp ∨ (H.states b).pcH = .checkReadFp ∨
      (H.states b).pcH = .remDeq := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact ha
  | succ k ih =>
    by_cases hEq : a = k + 1
    · subst hEq; exact ha
    · have ihk := ih (by omega) (fun j h1 h2 ↦ hact j h1 (by omega))
        (fun j h1 h2 ↦ hnone j h1 (by omega))
      exact mailboxTr_pcH_not_in_remove (H.valid k (hact k (by omega) (by omega)))
        (hnone k (by omega) (by omega)) ihk

/-- Owner mapping `[a]` for homeowner `remove` interior steps (`w1, r1, w2, r2, w3`). -/
theorem exists_removeTuple_of_rem_interior {w : ℕ} (hw : H.active w)
    (hh : H.isHomeownerStep w)
    (hmid : (H.states w).pcH = .remWriteRn ∨ (H.states w).pcH = .remReadTp ∨
      (H.states w).pcH = .remWriteTh ∨ (H.states w).pcH = .remReadDn ∨
      (H.states w).pcH = .remWriteFh) :
    ∃ R : RemoveTuple H, R.deq < w ∧ w ≤ R.w3 ∧
      (w = R.w1 ∨ w = R.r1 ∨ w = R.w2 ∨ w = R.r2 ∨ w = R.w3) := by
  cases hlast : lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemDeq) w with
  | bot =>
    have hnone := (lastIdxBefore_eq_bot_iff (fun k ↦ (H.actions k).tag = .hRemDeq) w).1 hlast
    have hpc0 : (H.states 0).pcH = .checkReadFh := by rw [H.init]; rfl
    have hout := H.pcH_not_in_remove_of_no_deq (Nat.zero_le w)
      (fun k _ hk ↦ H.active_of_lt hk hw) (Or.inl hpc0)
      (fun k _ hk hEq ↦ hnone k hk ((MailboxAction.tag_eq_hRemDeq_iff _).2 hEq))
    rcases hout with h | h | h | h | h <;>
      rcases hmid with m | m | m | m | m <;> rw [h] at m <;> cases m
  | coe t0 =>
    obtain ⟨ht0_lt, ht0_deq_tag, hnone⟩ :=
      (lastIdxBefore_eq_coe_iff (fun k ↦ (H.actions k).tag = .hRemDeq) w t0).1 hlast
    have ht0_deq : H.actions t0 = .hRemDeq := (MailboxAction.tag_eq_hRemDeq_iff _).1 ht0_deq_tag
    obtain ⟨R, hRdeq⟩ := H.exists_removeTuple (H.active_of_lt ht0_lt hw) ht0_deq
    have hR1 := R.lt_deq_w1; have hR2 := R.lt_w1_r1; have hR3 := R.lt_r1_w2
    have hR4 := R.lt_w2_r2; have hR5 := R.lt_r2_w3
    have hw_le : w ≤ R.w3 := by
      by_contra hgt
      have hs := H.step_hRemWriteFh R.w3_active R.act_w3
      have hout := H.pcH_not_in_remove_of_no_deq (by omega : R.w3 + 1 ≤ w)
        (fun k _ hk ↦ H.active_of_lt hk hw) (Or.inl hs.2.1)
        (fun k hk1 hk2 hEq ↦ hnone k (by omega) hk2 ((MailboxAction.tag_eq_hRemDeq_iff _).2 hEq))
      rcases hout with h | h | h | h | h <;>
        rcases hmid with m | m | m | m | m <;> rw [h] at m <;> cases m
    refine ⟨R, by omega, hw_le, ?_⟩
    by_cases hEq : w = R.w3
    · exact Or.inr (Or.inr (Or.inr (Or.inr hEq)))
    · rcases R.no_homeowner_between w (by omega) (by omega) hh with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Owner mapping `[a]` for `hRemWriteRn`. -/
theorem exists_removeTuple_of_hRemWriteRn {w : ℕ} (hw : H.active w)
    (hact : H.actions w = .hRemWriteRn) : ∃ R : RemoveTuple H, R.w1 = w := by
  have hh : H.isHomeownerStep w :=
    H.isHomeownerStep_of_eq hact MailboxAction.isHomeowner_hRemWriteRn
  have hs := H.step_hRemWriteRn hw hact
  obtain ⟨R, _, _, hcases⟩ := H.exists_removeTuple_of_rem_interior hw hh (Or.inl hs.1)
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨R, rfl⟩
  · rw [R.act_r1] at hact; cases hact
  · rw [R.act_w2] at hact; cases hact
  · rw [R.act_r2] at hact; cases hact
  · rw [R.act_w3] at hact; cases hact

/-- Owner mapping `[a]` for `hRemWriteTh`. -/
theorem exists_removeTuple_of_hRemWriteTh {w : ℕ} (hw : H.active w)
    (hact : H.actions w = .hRemWriteTh) : ∃ R : RemoveTuple H, R.w2 = w := by
  have hh : H.isHomeownerStep w :=
    H.isHomeownerStep_of_eq hact MailboxAction.isHomeowner_hRemWriteTh
  have hs := H.step_hRemWriteTh hw hact
  obtain ⟨R, _, _, hcases⟩ :=
    H.exists_removeTuple_of_rem_interior hw hh (Or.inr (Or.inr (Or.inl hs.1)))
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [R.act_w1] at hact; cases hact
  · rw [R.act_r1] at hact; cases hact
  · exact ⟨R, rfl⟩
  · rw [R.act_r2] at hact; cases hact
  · rw [R.act_w3] at hact; cases hact

/-- Owner mapping `[a]` for `hRemWriteFh`. -/
theorem exists_removeTuple_of_hRemWriteFh {w : ℕ} (hw : H.active w)
    (hact : H.actions w = .hRemWriteFh) : ∃ R : RemoveTuple H, R.w3 = w := by
  have hh : H.isHomeownerStep w :=
    H.isHomeownerStep_of_eq hact MailboxAction.isHomeowner_hRemWriteFh
  have hs := H.step_hRemWriteFh hw hact
  obtain ⟨R, _, _, hcases⟩ :=
    H.exists_removeTuple_of_rem_interior hw hh (Or.inr (Or.inr (Or.inr (Or.inr hs.1))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [R.act_w1] at hact; cases hact
  · rw [R.act_r1] at hact; cases hact
  · rw [R.act_w2] at hact; cases hact
  · rw [R.act_r2] at hact; cases hact
  · exact ⟨R, rfl⟩

/-! ### High-level operation type `RunOp H` and homeowner protocol Eq. `(FF)` -/

/-- Whether step `t` opens a high-level operation execution (`deliver`, `check`, or `remove`). -/
@[expose]
def isOpStart (t : ℕ) : Prop :=
  H.active t ∧ (H.isPEnq t ∨ H.actions t = .hCheckReadFh ∨ H.actions t = .hRemDeq)

/-- A completed high-level operation execution of `H`, uniquely identified by its starting step
timestamp `start` (`Section 3`, `main.tex:802–841`). -/
@[ext]
structure RunOp where
  /-- Step index of the first atomic action (`enq(D)`, `r0(C)`, or `deq(R)`). -/
  start : ℕ
  /-- Proof that `start` is an active operation-opening step. -/
  valid_start : H.isOpStart start

/-- Kind (`deliver`, `check`, `remove`) of a high-level operation `X : RunOp H`. -/
@[expose]
def RunOp.kind (X : RunOp H) : OpKind :=
  match H.actions X.start with
  | .pEnq _ => .deliver
  | .hCheckReadFh => .check
  | .hRemDeq => .remove
  | _ => .check

theorem RunOp.kind_deliver_iff (X : RunOp H) : X.kind = .deliver ↔ H.isPEnq X.start := by
  unfold RunOp.kind
  rcases X.valid_start.2 with hp | hc | hr
  · obtain ⟨ℓ, hℓ⟩ := H.isPEnq_iff_exists.1 hp
    rw [hℓ]; exact ⟨fun _ ↦ hp, fun _ ↦ rfl⟩
  · rw [hc]
    exact ⟨fun h ↦ (by cases h), fun hp ↦ (H.not_isPEnq_of_eq hc (fun _ h ↦ by cases h) hp).elim⟩
  · rw [hr]
    exact ⟨fun h ↦ (by cases h), fun hp ↦ (H.not_isPEnq_of_eq hr (fun _ h ↦ by cases h) hp).elim⟩

theorem RunOp.kind_check_iff (X : RunOp H) :
    X.kind = .check ↔ H.actions X.start = .hCheckReadFh := by
  unfold RunOp.kind
  rcases X.valid_start.2 with hp | hc | hr
  · obtain ⟨ℓ, hℓ⟩ := H.isPEnq_iff_exists.1 hp
    rw [hℓ]; exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · rw [hc]; simp
  · rw [hr]; simp

theorem RunOp.kind_remove_iff (X : RunOp H) :
    X.kind = .remove ↔ H.actions X.start = .hRemDeq := by
  unfold RunOp.kind
  rcases X.valid_start.2 with hp | hc | hr
  · obtain ⟨ℓ, hℓ⟩ := H.isPEnq_iff_exists.1 hp
    rw [hℓ]; exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · rw [hc]; simp
  · rw [hr]; simp

/-- Extract the letter parameter of a `deliver` `RunOp`. -/
private theorem RunOp.exists_deliver_letter {X : RunOp H} (hD : X.kind = .deliver) :
    ∃ ℓ, H.actions X.start = .pEnq ℓ :=
  (H.isPEnq_iff_exists).1 ((X.kind_deliver_iff H).1 hD)

/-- Extract `DeliverTuple` from a `deliver` `RunOp`. -/
noncomputable def RunOp.deliverTuple {X : RunOp H} (hD : X.kind = .deliver) : DeliverTuple H :=
  (H.exists_deliverTuple X.valid_start.1 (X.exists_deliver_letter H hD).choose_spec).choose

theorem RunOp.deliverTuple_enq {X : RunOp H} (hD : X.kind = .deliver) :
    (X.deliverTuple H hD).enq = X.start := by
  unfold RunOp.deliverTuple
  exact (H.exists_deliverTuple X.valid_start.1
    (X.exists_deliver_letter H hD).choose_spec).choose_spec.1

/-- Extract `LongCheckTuple` from a long `check` `RunOp`. -/
noncomputable def RunOp.longCheckTuple {X : RunOp H} (hC : X.kind = .check)
    (hlong : (H.states X.start).regFh = false) : LongCheckTuple H :=
  (H.exists_longCheckTuple X.valid_start.1 ((X.kind_check_iff H).1 hC) hlong).choose

theorem RunOp.longCheckTuple_r0 {X : RunOp H} (hC : X.kind = .check)
    (hlong : (H.states X.start).regFh = false) :
    (X.longCheckTuple H hC hlong).r0 = X.start :=
  (H.exists_longCheckTuple X.valid_start.1 ((X.kind_check_iff H).1 hC) hlong).choose_spec

/-- Extract `RemoveTuple` from a `remove` `RunOp`. -/
noncomputable def RunOp.removeTuple {X : RunOp H} (hR : X.kind = .remove) : RemoveTuple H :=
  (H.exists_removeTuple X.valid_start.1 ((X.kind_remove_iff H).1 hR)).choose

theorem RunOp.removeTuple_deq {X : RunOp H} (hR : X.kind = .remove) :
    (X.removeTuple H hR).deq = X.start :=
  (H.exists_removeTuple X.valid_start.1 ((X.kind_remove_iff H).1 hR)).choose_spec

/-- Whether a `check` operation is short (`regFh = true` at `r0(C)`). -/
@[expose]
def RunOp.isShortCheck (X : RunOp H) : Prop :=
  X.kind = .check ∧ (H.states X.start).regFh = true

/-- Whether a `check` operation is long (`regFh = false` at `r0(C)`). -/
@[expose]
def RunOp.isLongCheck (X : RunOp H) : Prop :=
  X.kind = .check ∧ (H.states X.start).regFh = false

/-- Last action timestamp `End(X)` of operation `X` (`w3(D)`, `r0(C)` or `r3(C)`, or `w3(R)`). -/
noncomputable def RunOp.endTime (X : RunOp H) : ℕ :=
  if hD : X.kind = .deliver then
    (X.deliverTuple H hD).w3
  else if hC : X.kind = .check then
    if hfh : (H.states X.start).regFh = false then
      (X.longCheckTuple H hC hfh).r3
    else X.start
  else if hR : X.kind = .remove then
    (X.removeTuple H hR).w3
  else X.start

theorem RunOp.endTime_deliver {X : RunOp H} (hD : X.kind = .deliver) :
    X.endTime H = (X.deliverTuple H hD).w3 := by
  unfold RunOp.endTime
  exact dite_eq_left hD

theorem RunOp.endTime_shortCheck {X : RunOp H} (hC : X.kind = .check)
    (hshort : (H.states X.start).regFh = true) : X.endTime H = X.start := by
  unfold RunOp.endTime
  rw [dite_eq_right (by rw [hC]; decide), dite_eq_left hC,
    dite_eq_right (by rw [hshort]; decide)]

theorem RunOp.endTime_longCheck {X : RunOp H} (hC : X.kind = .check)
    (hlong : (H.states X.start).regFh = false) :
    X.endTime H = (X.longCheckTuple H hC hlong).r3 := by
  unfold RunOp.endTime
  rw [dite_eq_right (by rw [hC]; decide), dite_eq_left hC, dite_eq_left hlong]

theorem RunOp.endTime_remove {X : RunOp H} (hR : X.kind = .remove) :
    X.endTime H = (X.removeTuple H hR).w3 := by
  unfold RunOp.endTime
  rw [dite_eq_right (by rw [hR]; decide), dite_eq_right (by rw [hR]; decide), dite_eq_left hR]

theorem RunOp.start_le_endTime (X : RunOp H) : X.start ≤ X.endTime H := by
  cases hk : X.kind with
  | deliver =>
    rw [X.endTime_deliver H hk]
    let hD := X.deliverTuple H hk
    have henq : hD.enq = X.start := X.deliverTuple_enq H hk
    have := hD.lt_enq_w1; have := hD.lt_w1_r1; have := hD.lt_r1_w2
    have := hD.lt_w2_r2; have := hD.lt_r2_w3
    change X.start ≤ hD.w3
    omega
  | check =>
    by_cases hfh : (H.states X.start).regFh = false
    · rw [X.endTime_longCheck H hk hfh]
      let hC := X.longCheckTuple H hk hfh
      have hr0 : hC.r0 = X.start := X.longCheckTuple_r0 H hk hfh
      have := hC.lt_r0_r1; have := hC.lt_r1_r2; have := hC.lt_r2_r3
      change X.start ≤ hC.r3
      omega
    · have htrue : (H.states X.start).regFh = true := by
        cases h : (H.states X.start).regFh <;> simp [h] at hfh ⊢
      rw [X.endTime_shortCheck H hk htrue]
  | remove =>
    rw [X.endTime_remove H hk]
    let hR := X.removeTuple H hk
    have hdeq : hR.deq = X.start := X.removeTuple_deq H hk
    have := hR.lt_deq_w1; have := hR.lt_w1_r1; have := hR.lt_r1_w2
    have := hR.lt_w2_r2; have := hR.lt_r2_w3
    change X.start ≤ hR.w3
    omega

theorem RunOp.endTime_active (X : RunOp H) : H.active (X.endTime H) := by
  cases hk : X.kind with
  | deliver => rw [X.endTime_deliver H hk]; exact (X.deliverTuple H hk).w3_active
  | check =>
    by_cases hfh : (H.states X.start).regFh = false
    · rw [X.endTime_longCheck H hk hfh]; exact (X.longCheckTuple H hk hfh).r3_active
    · have htrue : (H.states X.start).regFh = true := by
        cases h : (H.states X.start).regFh <;> simp [h] at hfh ⊢
      rw [X.endTime_shortCheck H hk htrue]; exact X.valid_start.1
  | remove => rw [X.endTime_remove H hk]; exact (X.removeTuple H hk).w3_active

/-- Real-time precedence `<` on high-level operation executions: `X < Y ↔ End(X) < Begin(Y)`
(`Section 3`, `main.tex:804–809`). -/
@[expose]
def opLt (X Y : RunOp H) : Prop :=
  X.endTime H < Y.start

/-- Characterization of `opLt H`. -/
theorem opLt_iff (X Y : RunOp H) : H.opLt X Y ↔ X.endTime H < Y.start := Iff.rfl

/-- `opLt H` is an interval order (`Cslib`'s `Relation.IsIntervalOrder`, `PL` 1a). -/
theorem isIntervalOrder_opLt : Relation.IsIntervalOrder (H.opLt) := by
  refine ⟨@IsStrictOrder.mk _ _ ⟨fun x h ↦ ?_⟩ ⟨fun x y z hxy hyz ↦ ?_⟩, ?_⟩
  · have := x.start_le_endTime H; unfold opLt at h; omega
  · have := y.start_le_endTime H; unfold opLt at hxy hyz ⊢; omega
  · rintro a₁ b₁ a₂ b₂ ⟨h₁, h₂⟩
    unfold opLt at h₁ h₂ ⊢
    omega

/-- Finiteness property (`PL` 1b, `main.tex:1186, 1325`): for every `A`, only finitely many `Y`
fail `opLt H A Y`. -/
theorem not_opLt_finite (A : RunOp H) : {Y : RunOp H | ¬ H.opLt A Y}.Finite := by
  have hinj : Function.Injective (fun Y : RunOp H ↦ Y.start) := fun _ _ h ↦ RunOp.ext h
  have hsub : {Y : RunOp H | ¬ H.opLt A Y} ⊆
      (fun Y : RunOp H ↦ Y.start) ⁻¹' Set.Iic (A.endTime H) := by
    intro Y hY
    change ¬ A.endTime H < Y.start at hY
    change Y.start ≤ A.endTime H
    omega
  exact ((Set.finite_Iic (A.endTime H)).preimage hinj.injOn).subset hsub

/-- Non-overlap of any two homeowner operations: `X.start < Y.start → X.endTime H < Y.start`. -/
theorem homeowner_disjoint {X Y : RunOp H} (hX : X.kind.isHomeowner) (hY : Y.kind.isHomeowner)
    (hlt : X.start < Y.start) : X.endTime H < Y.start := by
  have hYh : H.isHomeownerStep Y.start := by
    rcases (OpKind.isHomeowner_iff_check_or_remove Y.kind).1 hY with hC | hR
    · exact H.isHomeownerStep_of_eq ((Y.kind_check_iff H).1 hC)
        MailboxAction.isHomeowner_hCheckReadFh
    · exact H.isHomeownerStep_of_eq ((Y.kind_remove_iff H).1 hR)
        MailboxAction.isHomeowner_hRemDeq
  have hYact : H.actions Y.start = .hCheckReadFh ∨ H.actions Y.start = .hRemDeq := by
    rcases (OpKind.isHomeowner_iff_check_or_remove Y.kind).1 hY with hC | hR
    · exact Or.inl ((Y.kind_check_iff H).1 hC)
    · exact Or.inr ((Y.kind_remove_iff H).1 hR)
  rcases (OpKind.isHomeowner_iff_check_or_remove X.kind).1 hX with hXC | hXR
  · by_cases hfh : (H.states X.start).regFh = false
    · rw [X.endTime_longCheck H hXC hfh]
      let C := X.longCheckTuple H hXC hfh
      have hr0 : C.r0 = X.start := X.longCheckTuple_r0 H hXC hfh
      change C.r3 < Y.start
      by_contra hge
      by_cases hEq : Y.start = C.r3
      · rcases hYact with h | h <;> rw [hEq, C.act_r3] at h <;> cases h
      · rcases C.no_homeowner_between Y.start (by omega) (by omega) hYh with h1 | h2 <;>
          rcases hYact with h | h
        · rw [h1, C.act_r1] at h; cases h
        · rw [h1, C.act_r1] at h; cases h
        · rw [h2, C.act_r2] at h; cases h
        · rw [h2, C.act_r2] at h; cases h
    · have htrue : (H.states X.start).regFh = true := by
        cases h : (H.states X.start).regFh <;> simp [h] at hfh ⊢
      rw [X.endTime_shortCheck H hXC htrue]
      exact hlt
  · rw [X.endTime_remove H hXR]
    let R := X.removeTuple H hXR
    have hdeq : R.deq = X.start := X.removeTuple_deq H hXR
    change R.w3 < Y.start
    by_contra hge
    by_cases hEq : Y.start = R.w3
    · rcases hYact with h | h <;> rw [hEq, R.act_w3] at h <;> cases h
    · rcases R.no_homeowner_between Y.start (by omega) (by omega) hYh with h1 | h2 | h3 | h4 <;>
        rcases hYact with h | h
      · rw [h1, R.act_w1] at h; cases h
      · rw [h1, R.act_w1] at h; cases h
      · rw [h2, R.act_r1] at h; cases h
      · rw [h2, R.act_r1] at h; cases h
      · rw [h3, R.act_w2] at h; cases h
      · rw [h3, R.act_w2] at h; cases h
      · rw [h4, R.act_r2] at h; cases h
      · rw [h4, R.act_r2] at h; cases h

/-- `opLt` agrees with `start < start` on `deliver` operations. -/
theorem opLt_iff_start_lt_of_deliver {D₁ D₂ : RunOp H}
    (h1 : D₁.kind = .deliver) (h2 : D₂.kind = .deliver) :
    H.opLt D₁ D₂ ↔ D₁.start < D₂.start := by
  constructor
  · intro hlt
    have := D₁.start_le_endTime H
    unfold opLt at hlt
    omega
  · intro hlt
    unfold opLt
    rw [D₁.endTime_deliver H h1]
    have hdisj := H.deliverTuple_disjoint (D₁ := D₁.deliverTuple H h1) (D₂ := D₂.deliverTuple H h2)
      (by rw [D₁.deliverTuple_enq H h1, D₂.deliverTuple_enq H h2]; exact hlt)
    rw [D₂.deliverTuple_enq H h2] at hdisj
    exact hdisj

/-- `opLt` agrees with `start < start` on homeowner operations. -/
theorem opLt_iff_start_lt_of_homeowner {X Y : RunOp H}
    (hX : X.kind.isHomeowner) (hY : Y.kind.isHomeowner) :
    H.opLt X Y ↔ X.start < Y.start := by
  constructor
  · intro hlt
    have := X.start_le_endTime H
    unfold opLt at hlt
    omega
  · exact H.homeowner_disjoint hX hY

/-- Return value of a `check` operation (`true` = positive, `false` = negative), determined by
whether `pcH` transitions to `.remDeq` at `endTime C + 1` (`main.tex:567–576, 874–875`). -/
noncomputable def checkVal (X : RunOp H) : Bool :=
  decide ((H.states (X.endTime H + 1)).pcH = .remDeq)

/-- Exact characterization of `checkVal` on short `check` operations. -/
theorem checkVal_short {C : RunOp H} (hC : C.kind = .check)
    (hshort : (H.states C.start).regFh = true) : H.checkVal C = true := by
  unfold checkVal
  rw [C.endTime_shortCheck H hC hshort]
  have hs := H.step_hCheckReadFh C.valid_start.1 ((C.kind_check_iff H).1 hC)
  simp [hs.2.2, hshort]

/-- Exact characterization of `checkVal` on long `check` operations. -/
theorem checkVal_long_iff {C : RunOp H} (hC : C.kind = .check)
    (hlong : (H.states C.start).regFh = false) :
    H.checkVal C = true ↔
      (H.states (C.longCheckTuple H hC hlong).r2).regTp ≠
        (H.states (C.longCheckTuple H hC hlong).r1).regTh ∧
      (H.states (C.longCheckTuple H hC hlong).r3).regFp =
        colorToFp (H.states (C.longCheckTuple H hC hlong).r2).regTp := by
  unfold checkVal
  rw [C.endTime_longCheck H hC hlong]
  have hv := H.longCheckTuple_values (C.longCheckTuple H hC hlong)
  rw [hv.2.2]
  by_cases hp : (H.states (C.longCheckTuple H hC hlong).r2).regTp ≠
      (H.states (C.longCheckTuple H hC hlong).r1).regTh ∧
      (H.states (C.longCheckTuple H hC hlong).r3).regFp =
        colorToFp (H.states (C.longCheckTuple H hC hlong).r2).regTp
  · simp [hp]
  · simp [hp]

/-- Homeowner protocol Eq. `(FF)` part 1 (`PL` 6b): every `remove` operation `R` is immediately
preceded among homeowner operations by a positive `check` operation `C`. -/
theorem remove_prev_pos_check (R : RunOp H) (hR : R.kind = .remove) :
    ∃ C : RunOp H, C.kind = .check ∧ H.checkVal C = true ∧ H.opLt C R ∧
      ∀ X : RunOp H, X.kind.isHomeowner → ¬ (H.opLt C X ∧ H.opLt X R) := by
  have hdeq : H.actions R.start = .hRemDeq := (R.kind_remove_iff H).1 hR
  have hpcR : (H.states R.start).pcH = .remDeq := (H.step_hRemDeq R.valid_start.1 hdeq).1
  let isHStart : ℕ → Prop := fun k ↦
    (H.actions k).tag = .hCheckReadFh ∨ (H.actions k).tag = .hRemDeq
  cases hlast : lastIdxBefore isHStart R.start with
  | bot =>
    have hnone_start := (lastIdxBefore_eq_bot_iff isHStart R.start).1 hlast
    have hstay : ∀ m ≤ R.start, (H.states m).pcH = .checkReadFh := by
      intro m hm
      induction m with
      | zero => rw [H.init]; rfl
      | succ k ih =>
        have ihk := ih (by omega)
        by_cases hh : H.isHomeownerStep k
        · have hchk := (H.homeowner_action_of_pc (H.active_of_lt (by omega) R.valid_start.1) hh).1
            ihk
          exact (hnone_start k (by omega)
            (Or.inl ((MailboxAction.tag_eq_hCheckReadFh_iff _).2 hchk))).elim
        · exact (H.homeowner_stutter (H.active_of_lt (by omega) R.valid_start.1) hh).1.trans ihk
    have := hstay R.start (le_refl _)
    rw [hpcR] at this; cases this
  | coe t0 =>
    obtain ⟨ht0_lt, ht0_st_tag, hnone⟩ := (lastIdxBefore_eq_coe_iff isHStart R.start t0).1 hlast
    have ht0_st : H.actions t0 = .hCheckReadFh ∨ H.actions t0 = .hRemDeq :=
      match ht0_st_tag with
      | Or.inl h => Or.inl ((MailboxAction.tag_eq_hCheckReadFh_iff _).1 h)
      | Or.inr h => Or.inr ((MailboxAction.tag_eq_hRemDeq_iff _).1 h)
    have hX0_valid : H.isOpStart t0 := ⟨H.active_of_lt ht0_lt R.valid_start.1,
      match ht0_st with | Or.inl h => Or.inr (Or.inl h) | Or.inr h => Or.inr (Or.inr h)⟩
    let X0 : RunOp H := ⟨t0, hX0_valid⟩
    have hX0_st : X0.start = t0 := rfl
    have hX0_ho : X0.kind.isHomeowner := by
      rcases ht0_st with h | h
      · have : X0.kind = .check := (X0.kind_check_iff H).2 h; simp [this]
      · have : X0.kind = .remove := (X0.kind_remove_iff H).2 h; simp [this]
    have hlt0 : X0.endTime H < R.start :=
      H.homeowner_disjoint hX0_ho (by simp [hR]) ht0_lt
    have hno_ho : ∀ k, X0.endTime H + 1 ≤ k → k < R.start → ¬ H.isHomeownerStep k := by
      have hpc_after : (H.states (X0.endTime H + 1)).pcH = .checkReadFh ∨
          (H.states (X0.endTime H + 1)).pcH = .remDeq := by
        rcases ht0_st with h | h
        · have hC : X0.kind = .check := (X0.kind_check_iff H).2 h
          by_cases hfh : (H.states t0).regFh = false
          · rw [X0.endTime_longCheck H hC hfh]
            have hv := H.longCheckTuple_values (X0.longCheckTuple H hC hfh)
            rw [hv.2.2]
            split <;> simp
          · have htrue : (H.states t0).regFh = true := by
              cases h' : (H.states t0).regFh <;> simp [h'] at hfh ⊢
            rw [X0.endTime_shortCheck H hC htrue, hX0_st]
            have hs := H.step_hCheckReadFh (H.active_of_lt ht0_lt R.valid_start.1) h
            right; simp [hs.2.2, htrue]
        · have hRem : X0.kind = .remove := (X0.kind_remove_iff H).2 h
          rw [X0.endTime_remove H hRem]
          exact Or.inl (H.step_hRemWriteFh (X0.removeTuple H hRem).w3_active
            (X0.removeTuple H hRem).act_w3).2.1
      have hinv : ∀ m ≤ R.start, X0.endTime H + 1 ≤ m →
          (H.states m).pcH = (H.states (X0.endTime H + 1)).pcH ∧
          ∀ k, X0.endTime H + 1 ≤ k → k < m → ¬ H.isHomeownerStep k := by
        intro m hm1 hm2
        induction m with
        | zero => omega
        | succ j ih =>
          by_cases hEq : X0.endTime H + 1 = j + 1
          · exact ⟨congrArg (fun x ↦ (H.states x).pcH) hEq.symm, fun k hk1 hk2 ↦ by omega⟩
          · obtain ⟨ihpc, ihn⟩ := ih (by omega) (by omega)
            have hj_not : ¬ H.isHomeownerStep j := by
              intro hhj
              have hacts := H.homeowner_action_of_pc (H.active_of_lt (by omega) R.valid_start.1) hhj
              rcases hpc_after with hcf | hrd
              · exact hnone j (by have := X0.start_le_endTime H; omega) (by omega)
                  (Or.inl ((MailboxAction.tag_eq_hCheckReadFh_iff _).2 (hacts.1 (ihpc.trans hcf))))
              · exact hnone j (by have := X0.start_le_endTime H; omega) (by omega)
                  (Or.inr ((MailboxAction.tag_eq_hRemDeq_iff _).2
                    (hacts.2.2.2.2.1 (ihpc.trans hrd))))
            have hst := H.homeowner_stutter (H.active_of_lt (by omega) R.valid_start.1) hj_not
            refine ⟨hst.1.trans ihpc, fun k hk1 hk2 ↦ ?_⟩
            by_cases hkj : k = j
            · subst hkj; exact hj_not
            · exact ihn k hk1 (by omega)
      exact (hinv R.start (le_refl _) (by omega)).2
    have hpc_eq := (H.homeowner_stutter_range (by omega : X0.endTime H + 1 ≤ R.start)
      (fun k _ hk2 ↦ H.active_of_lt hk2 R.valid_start.1) hno_ho).1
    have hpc_rem : (H.states (X0.endTime H + 1)).pcH = .remDeq := hpc_eq.symm.trans hpcR
    have hX0_chk : X0.kind = .check := by
      rcases ht0_st with h | h
      · exact (X0.kind_check_iff H).2 h
      · have hRem : X0.kind = .remove := (X0.kind_remove_iff H).2 h
        rw [X0.endTime_remove H hRem] at hpc_rem
        have hs := H.step_hRemWriteFh (X0.removeTuple H hRem).w3_active
          (X0.removeTuple H hRem).act_w3
        rw [hs.2.1] at hpc_rem; cases hpc_rem
    refine ⟨X0, hX0_chk, by simp [checkVal, hpc_rem], hlt0, ?_⟩
    intro X hX ⟨hCX, hXR⟩
    have h1 : t0 < X.start := (H.opLt_iff_start_lt_of_homeowner hX0_ho hX).1 hCX
    have h2 : X.start < R.start := (H.opLt_iff_start_lt_of_homeowner hX (by simp [hR])).1 hXR
    rcases (OpKind.isHomeowner_iff_check_or_remove X.kind).1 hX with hC' | hR'
    · exact hnone X.start h1 h2
        (Or.inl ((MailboxAction.tag_eq_hCheckReadFh_iff _).2 ((X.kind_check_iff H).1 hC')))
    · exact hnone X.start h1 h2
        (Or.inr ((MailboxAction.tag_eq_hRemDeq_iff _).2 ((X.kind_remove_iff H).1 hR')))

/-- Homeowner protocol Eq. `(FF)` part 2 (`PL` 6a generalized): between a positive `check` `C'`
and any later `check` `C`, there is a `remove` operation `R`. -/
theorem pos_check_next_remove {C' C : RunOp H}
    (hpos : H.checkVal C' = true) (hC : C.kind = .check) (hlt : H.opLt C' C) :
    ∃ R : RunOp H, R.kind = .remove ∧ H.opLt C' R ∧ H.opLt R C := by
  have hpc_after : (H.states (C'.endTime H + 1)).pcH = .remDeq := by
    unfold checkVal at hpos
    exact of_decide_eq_true hpos
  have hpcC : (H.states C.start).pcH = .checkReadFh :=
    (H.step_hCheckReadFh C.valid_start.1 ((C.kind_check_iff H).1 hC)).1
  have hle : C'.endTime H + 1 ≤ C.start := by unfold opLt at hlt; omega
  have hex_deq : ∃ t, C'.endTime H + 1 ≤ t ∧ t < C.start ∧ H.actions t = .hRemDeq := by
    by_contra hnone
    push Not at hnone
    have hstay : ∀ m ≤ C.start, C'.endTime H + 1 ≤ m → (H.states m).pcH = .remDeq := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ j ih =>
        by_cases hEq : C'.endTime H + 1 = j + 1
        · exact (congrArg (fun x ↦ (H.states x).pcH) hEq.symm).trans hpc_after
        · have ihj := ih (by omega) (by omega)
          by_cases hh : H.isHomeownerStep j
          · have hdeq := (H.homeowner_action_of_pc (H.active_of_lt (by omega) C.valid_start.1)
              hh).2.2.2.2.1 ihj
            exact (hnone j (by omega) (by omega) hdeq).elim
          · exact (H.homeowner_stutter (H.active_of_lt (by omega) C.valid_start.1) hh).1.trans ihj
    have := hstay C.start (le_refl _) hle
    rw [hpcC] at this; cases this
  obtain ⟨t, ht1, ht2, hdeq⟩ := hex_deq
  let R : RunOp H := ⟨t, ⟨H.active_of_lt ht2 C.valid_start.1, Or.inr (Or.inr hdeq)⟩⟩
  have hR : R.kind = .remove := (R.kind_remove_iff H).2 hdeq
  refine ⟨R, hR, ?_, ?_⟩
  · unfold opLt; change C'.endTime H < t; omega
  · exact (H.opLt_iff_start_lt_of_homeowner (by simp [hR]) (by simp [hC])).2 ht2

/-! ### FIFO Queue correspondence lemma (`main.tex:663, 838, 1225–1232`) -/

/-- Sequence of letters enqueued strictly before step `t`. -/
@[expose]
def enqList (H : MailboxRun Letter) : ℕ → List Letter
  | 0 => []
  | t + 1 =>
    match H.actions t with
    | .pEnq ℓ => H.enqList t ++ [ℓ]
    | _ => H.enqList t

/-- Length of `enqList H t` equals `countBefore H.isPEnq t`. -/
theorem enqList_length (t : ℕ) : (H.enqList t).length = countBefore H.isPEnq t := by
  induction t with
  | zero => simp only [enqList, List.length_nil, countBefore_zero]
  | succ k ih =>
    rw [countBefore_succ]
    simp only [enqList]
    cases hact : H.actions k with
    | pEnq ℓ =>
      rw [ite_eq_left (H.isPEnq_of_eq hact), List.length_append, List.length_singleton, ih]
    | _ =>
      rw [ite_eq_right (H.not_isPEnq_of_eq hact (fun _ h ↦ by cases h)), add_zero, ih]

/-- Queue invariant: as long as `deqCount ≤ enqCount` at every step `< t`, `(H.states t).queue`
is literally `(H.enqList t).drop (countBefore (fun j ↦ (H.actions j).tag = .hRemDeq) t)`. -/
theorem queue_eq_enqList_drop (t : ℕ) (ht : ∀ k < t, H.active k)
    (hle : ∀ k < t,
      countBefore (fun j ↦ (H.actions j).tag = .hRemDeq) k ≤ countBefore H.isPEnq k) :
    (H.states t).queue =
      (H.enqList t).drop (countBefore (fun j ↦ (H.actions j).tag = .hRemDeq) t) := by
  induction t with
  | zero =>
    rw [H.init, MailboxState.init_fields.2.2.2.2.2.2.1, countBefore_zero]
    rfl
  | succ k ih =>
    have ihk := ih (fun j hj ↦ ht j (by omega)) (fun j hj ↦ hle j (by omega))
    have hactk := ht k (by omega)
    have hlek := hle k (by omega)
    rw [countBefore_succ]
    cases hact : H.actions k with
    | pEnq ℓ =>
      have hq := (H.step_pEnq hactk hact).2.2.2
      have hnt : (MailboxAction.pEnq ℓ).tag ≠ .hRemDeq := fun h ↦ by
        have := (MailboxAction.tag_eq_hRemDeq_iff _).1 h; cases this
      rw [hq, ihk, ite_eq_right hnt, add_zero]
      simp only [enqList, hact]
      rw [List.drop_append_of_le_length (by rw [H.enqList_length k]; exact hlek)]
    | hRemDeq =>
      have hq := (H.step_hRemDeq hactk hact).2.2.2
      have htg : (MailboxAction.hRemDeq : MailboxAction Letter).tag = .hRemDeq :=
        (MailboxAction.tag_eq_hRemDeq_iff _).2 rfl
      rw [hq, ihk, ite_eq_left htg]
      simp only [enqList, hact]
      rw [List.tail_drop]
    | _ =>
      have hnt : (H.actions k).tag ≠ .hRemDeq := fun h ↦ by
        have := (MailboxAction.tag_eq_hRemDeq_iff _).1 h; rw [hact] at this; cases this
      rw [hact] at hnt
      have hq := mailboxTr_queue_pres (H.valid k hactk) (fun _ h ↦ by rw [hact] at h; cases h)
        (fun h ↦ by rw [hact] at h; cases h)
      rw [hq, ihk, ite_eq_right hnt, add_zero]
      simp only [enqList, hact]

/-- For any `pEnq` at step `t` with letter `ℓ`, `(H.enqList s)[countBefore H.isPEnq t] = ℓ` for
every `s > t`. -/
theorem enqList_getElem_of_pEnq {t s : ℕ} {ℓ : Letter} (hts : t < s)
    (hact : H.actions t = .pEnq ℓ) :
    (H.enqList s)[countBefore H.isPEnq t]'(by
      rw [H.enqList_length s]
      exact countBefore_lt_of_between H.isPEnq (le_refl t) hts (H.isPEnq_of_eq hact)) = ℓ := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hEq : t = k
    · subst hEq
      have hlen : (H.enqList t).length = countBefore H.isPEnq t := H.enqList_length t
      simp [enqList, hact, hlen]
    · have ihk := ih (by omega)
      have hlt : countBefore H.isPEnq t < (H.enqList k).length := by
        rw [H.enqList_length k]
        exact countBefore_lt_of_between H.isPEnq (le_refl t) (by omega) (H.isPEnq_of_eq hact)
      obtain ⟨a, hactk⟩ : ∃ a, H.actions k = a := ⟨H.actions k, rfl⟩
      simp only [enqList, hactk]
      cases a
      · rw [List.getElem_append_left hlt]; exact ihk
      all_goals exact ihk

end MailboxRun

end Papers.arxiv_1307_5619
