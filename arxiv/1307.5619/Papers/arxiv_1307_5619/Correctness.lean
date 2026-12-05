module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Abraham, Gal Amram, "On the Mailbox
   Problem", arXiv:1307.5619, https://arxiv.org/abs/1307.5619. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_5619.Linearization
public import Papers.arxiv_1307_5619.ExtendedRun

/-!
# Correctness Proof (Section 3 Part 1) and End-to-End Linearizability of the 6/4 Mailbox Algorithm

Formalizes Part 1 of Section 3 of Abraham & Amram (`main.tex:868–1101`) for any concrete
`MailboxRun Letter`, bridges concrete runs to the Section 4 `TarskianExecution` model (`PL` 1–9),
and establishes the end-to-end linearizability theorem (Figure `FL`, items 1–4) and unconditional
FIFO queue non-emptiness (`main.tex:663, 838, 1177–1233`).

## Main definitions

* `MailboxRun.toTarskianExecution`: canonical `TarskianExecution (RunOp H)` instance (`PL` 1–9).
* `MailboxRun.opDelivLetter`, `MailboxRun.opRemLetter`: delivered and dequeued letter maps.

## Main results

* `MailboxRun.lemma_RR`: Lemma `RR` (`R₁ < R₂ → α(R₁) ≤ α(R₂)`).
* `MailboxRun.prop_NP`: Proposition `NP` (`C < D → ρ(C) < D`).
* `MailboxRun.lemma_lemm1`: Lemma `lemm1` (`C < R → ρ(C) ≤ α(R)`).
* `MailboxRun.lemma_Q`: Lemma `Q` (positivity characterization for long `check` operations).
* `MailboxRun.lemma_P`: Lemma `P` (`w2(ρ(C)) < r1(pre_rem(C)) → C` negative).
* `MailboxRun.prop_P11`: Proposition `P11` (positive `check` has `ρ(C) ≠ I_p` and
  `rn(C) < dn(ρ(C))`).
* `MailboxRun.prop_P1`, `MailboxRun.prop_P2`: Propositions `P1` and `P2` (present inside
  `\ignore{...}` at `main.tex:1029–1044`).
* `MailboxRun.prop_P3_claim`, `MailboxRun.prop_P3`: inner `Claim` and Proposition `P3`
  (`D < C ∧ rn(C) < dn(D) → C` positive).
* `MailboxRun.mailbox_queue_nonempty_at_dequeue`: queue is always nonempty at every `remove` step.
* `MailboxRun.mailbox_ltStar_linearization_satisfies_spec`: every linear extension of `<*` satisfies
  the full linear mailbox specification (Figure `FL`, items 1–4).
* `MailboxRun.mailbox_linearizable`: every `MailboxRun Letter` is linearizable to Figure `FL`
  (with corollaries for quiescent finite `Cslib.LTS.Execution` and fair infinite
  `Cslib.LTS.OmegaExecution`).
-/

public section

namespace Papers.arxiv_1307_5619

namespace MailboxRun

variable {Letter : Type*} (H : MailboxRun Letter)

/-! ### Section 3 Part 1: Lemmas `RR`, `lemm1`, `Q`, `P` and Propositions `NP`–`P3` -/

/-- **Lemma `RR`** (`main.tex:869–872`): if `R₁ < R₂` are two `remove` operations, then
`α(R₁) ≤ α(R₂)`. -/
theorem lemma_RR {R₁ R₂ : RunOp H} (hR₁ : R₁.kind = .remove) (hR₂ : R₂.kind = .remove)
    (hlt : H.opLt R₁ R₂) : (H.alphaRemove R₁ hR₁).le H (H.alphaRemove R₂ hR₂) := by
  have h12 : (R₁.removeTuple H hR₁).r2 ≤ (R₂.removeTuple H hR₂).r2 := by
    rw [opLt_iff, R₁.endTime_remove H hR₁] at hlt
    have hdeq := R₂.removeTuple_deq H hR₂
    have := (R₁.removeTuple H hR₁).lt_r2_w3
    have := (R₂.removeTuple H hR₂).lt_deq_w1; have := (R₂.removeTuple H hR₂).lt_w1_r1
    have := (R₂.removeTuple H hR₂).lt_r1_w2; have := (R₂.removeTuple H hR₂).lt_w2_r2
    omega
  refine ((H.alphaRemove R₁ hR₁).le_iff_wPos H (H.alphaRemove R₂ hR₂)).1.2 ?_
  rw [H.alphaRemove_w1Pos, H.alphaRemove_w1Pos]
  exact lastIdxBefore_mono _ h12

/-- **Proposition `NP`** (`main.tex:902–905`): if `C < D` (`check` before `deliver`), then
`ρ(C) < D`. -/
theorem prop_NP {C D : RunOp H} (hC : C.kind = .check) (hD : D.kind = .deliver)
    (hlt : H.opLt C D) : (H.rhoExt C hC).lt H (.ofDeliver D hD) := by
  by_cases hlong : (H.states C.start).regFh = false
  · rw [H.rhoExt_long hC hlong]
    refine ((H.ownerOfWriteFp _ _).lt_iff_wPos H (.ofDeliver D hD)).2.2.2 ?_
    rw [H.ownerOfWriteFp_w3Pos, ExtDeliver.w3Pos_ofDeliver]
    rw [opLt_iff, C.endTime_longCheck H hC hlong] at hlt
    have henq := D.deliverTuple_enq H hD
    have := (D.deliverTuple H hD).lt_enq_w1; have := (D.deliverTuple H hD).lt_w1_r1
    have := (D.deliverTuple H hD).lt_r1_w2; have := (D.deliverTuple H hD).lt_w2_r2
    have := (D.deliverTuple H hD).lt_r2_w3
    cases h : lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteFp)
        (C.longCheckTuple H hC hlong).r3 with
    | bot => exact WithBot.bot_lt_coe _
    | coe w =>
      have hw := ((lastIdxBefore_eq_coe_iff _ _ w).1 h).1
      exact (WithBot.coe_lt_coe (a := w) (b := (D.deliverTuple H hD).w3)).2 (by omega)
  · have hshort : (H.states C.start).regFh = true := by
      cases h : (H.states C.start).regFh <;> simp [h] at hlong ⊢
    obtain ⟨R, hR, hpr, hrho⟩ := H.rhoExt_short hC hshort
    rw [hrho]
    refine ((H.alphaRemove R hR).lt_iff_wPos H (.ofDeliver D hD)).1.2 ?_
    rw [H.alphaRemove_w1Pos, ExtDeliver.w1Pos_ofDeliver]
    have hRC := ((H.preRem_spec hC).2 R hR hpr).1
    have hRD : H.opLt R D := H.isIntervalOrder_opLt.1.toIsTrans.trans R C D hRC hlt
    rw [opLt_iff, R.endTime_remove H hR] at hRD
    have henq := D.deliverTuple_enq H hD
    have := (R.removeTuple H hR).lt_r2_w3
    have := (D.deliverTuple H hD).lt_enq_w1
    cases h : lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteDn) (R.removeTuple H hR).r2 with
    | bot => exact WithBot.bot_lt_coe _
    | coe w =>
      have hw := ((lastIdxBefore_eq_coe_iff _ _ w).1 h).1
      exact (WithBot.coe_lt_coe (a := w) (b := (D.deliverTuple H hD).w1)).2 (by omega)

/-- **Lemma `lemm1`** (`main.tex:907–910`): if `C < R` (`check` before `remove`), then
`ρ(C) ≤ α(R)`. -/
theorem lemma_lemm1 {C R : RunOp H} (hC : C.kind = .check) (hR : R.kind = .remove)
    (hlt : H.opLt C R) : (H.rhoExt C hC).le H (H.alphaRemove R hR) := by
  by_cases hlong : (H.states C.start).regFh = false
  · rw [H.rhoExt_long hC hlong]
    cases h : H.ownerOfWriteFp (C.longCheckTuple H hC hlong).r3
        (fun _ hk ↦ H.active_of_lt hk (C.longCheckTuple H hC hlong).r3_active) with
    | initP => exact bot_le
    | ofDeliver D hD =>
      have hw3 := H.ownerOfWriteFp_w3Pos (C.longCheckTuple H hC hlong).r3
        (fun _ hk ↦ H.active_of_lt hk (C.longCheckTuple H hC hlong).r3_active)
      rw [h, ExtDeliver.w3Pos_ofDeliver] at hw3
      have hDw3 : (D.deliverTuple H hD).w3 < (C.longCheckTuple H hC hlong).r3 :=
        ((lastIdxBefore_eq_coe_iff _ _ _).1 hw3.symm).1
      rw [opLt_iff, C.endTime_longCheck H hC hlong] at hlt
      have hRdeq := R.removeTuple_deq H hR
      have := (D.deliverTuple H hD).lt_w1_r1; have := (D.deliverTuple H hD).lt_r1_w2
      have := (D.deliverTuple H hD).lt_w2_r2; have := (D.deliverTuple H hD).lt_r2_w3
      have := (R.removeTuple H hR).lt_deq_w1; have := (R.removeTuple H hR).lt_w1_r1
      have := (R.removeTuple H hR).lt_r1_w2; have := (R.removeTuple H hR).lt_w2_r2
      have hDw1_lt : (D.deliverTuple H hD).w1 < (R.removeTuple H hR).r2 := by omega
      refine ((ExtDeliver.ofDeliver D hD).le_iff_wPos H (H.alphaRemove R hR)).1.2 ?_
      rw [ExtDeliver.w1Pos_ofDeliver, H.alphaRemove_w1Pos]
      exact coe_le_lastIdxBefore _ hDw1_lt
        ((MailboxAction.tag_eq_pWriteDn_iff _).2 (D.deliverTuple H hD).act_w1)
  · have hshort : (H.states C.start).regFh = true := by
      cases h : (H.states C.start).regFh <;> simp [h] at hlong ⊢
    obtain ⟨R', hR', hpr, hrho⟩ := H.rhoExt_short hC hshort
    rw [hrho]
    have hR'C := ((H.preRem_spec hC).2 R' hR' hpr).1
    exact H.lemma_RR hR' hR (H.isIntervalOrder_opLt.1.toIsTrans.trans R' C R hR'C hlt)

/-- **Lemma `Q`** (`main.tex:966–971`): a long `check` `C` is positive iff `ρ(C)` is positive,
`color(C) ≠ color(pre_rem(C))`, and `color(ρ(C)) = color(C)`. -/
theorem lemma_Q {C : RunOp H} (hC : C.kind = .check)
    (hlong : (H.states C.start).regFh = false) :
    H.checkVal C = true ↔
      (H.rhoExt C hC).isPos H ∧
      H.longCheckColor hC hlong ≠ (H.preRem C hC).color H ∧
      (H.rhoExt C hC).color H = H.longCheckColor hC hlong := by
  set lc := C.longCheckTuple H hC hlong
  rw [H.checkVal_long_iff hC hlong]
  have h12 := lc.lt_r1_r2; have h23 := lc.lt_r2_r3
  have hr1a : ∀ k < lc.r1, H.active k := fun _ hk ↦ H.active_of_lt (by omega) lc.r3_active
  have hr3a : ∀ k < lc.r3, H.active k := fun _ hk ↦ H.active_of_lt hk lc.r3_active
  have hth : (H.states lc.r1).regTh = (H.preRem C hC).color H := by
    rw [H.regTh_eq_owner_color lc.r1 hr1a, H.ownerOfWriteTh_at_longCheck_r1 hC hlong]
  have hfp := H.regFp_eq_owner lc.r3 hr3a
  rw [← H.rhoExt_long hC hlong] at hfp
  rw [← H.longCheckColor_eq hC hlong, hth]
  by_cases hpos : (H.rhoExt C hC).isPos H
  · rw [hfp.1 hpos]
    constructor
    · rintro ⟨hne, heq⟩
      exact ⟨hpos, hne, colorToFp_injective heq⟩
    · rintro ⟨_, hne, heq⟩
      exact ⟨hne, congrArg colorToFp heq⟩
  · rw [hfp.2 hpos]
    constructor
    · rintro ⟨_, heq⟩
      exact (colorToFp_ne_fpEmpty _ heq.symm).elim
    · rintro ⟨hp, _⟩
      exact (hpos hp).elim

/-- **Lemma `P`** (`main.tex:976–980`): for a long `check` `C`, if `ρ(C) = D` (a `deliver`),
`pre_rem(C) = S` (a `remove`), and `w2(D) < r1(S)`, then `C` is negative. -/
theorem lemma_P {C D S : RunOp H} (hC : C.kind = .check)
    (hlong : (H.states C.start).regFh = false)
    (hD : D.kind = .deliver) (hS : S.kind = .remove)
    (hrho : H.rhoExt C hC = .ofDeliver D hD)
    (hpre : H.preRem C hC = .ofRemove S hS)
    (hlt : (D.deliverTuple H hD).w2 < (S.removeTuple H hS).r1) :
    H.checkVal C = false := by
  by_contra hnotfalse
  have hpos : H.checkVal C = true := by cases h : H.checkVal C <;> simp [h] at hnotfalse ⊢
  obtain ⟨_, hne_col, hrho_col⟩ := (H.lemma_Q hC hlong).1 hpos
  rw [hrho] at hrho_col
  rw [hpre] at hne_col
  set dt := D.deliverTuple H hD
  set st := S.removeTuple H hS
  set lc := C.longCheckTuple H hC hlong
  have hS1 := st.lt_r1_w2; have hS2 := st.lt_w2_r2; have hS3 := st.lt_r2_w3
  have hr1Sa : ∀ k < st.r1, H.active k := fun _ hk ↦ H.active_of_lt (by omega) st.w3_active
  have hSC := ((H.preRem_spec hC).2 S hS hpre).1
  rw [opLt_iff, S.endTime_remove H hS] at hSC
  change st.w3 < C.start at hSC
  have hr0C : lc.r0 = C.start := C.longCheckTuple_r0 H hC hlong
  have hC01 := lc.lt_r0_r1; have hC12 := lc.lt_r1_r2; have hC23 := lc.lt_r2_r3
  have hr2Ca : ∀ k < lc.r2, H.active k := fun _ hk ↦ H.active_of_lt (by omega) lc.r3_active
  -- Let `D' = [ω(r1(S))]` be the write on `T_P` read by `S`.
  have hD_le_D' : (ExtDeliver.ofDeliver D hD).le H (H.ownerOfWriteTp st.r1 hr1Sa) := by
    refine ((ExtDeliver.ofDeliver D hD).le_iff_wPos H _).2.1.2 ?_
    rw [ExtDeliver.w2Pos_ofDeliver, H.ownerOfWriteTp_w2Pos]
    exact coe_le_lastIdxBefore _ hlt ((MailboxAction.tag_eq_pWriteTp_iff _).2 dt.act_w2)
  have hScol : (ExtRemove.ofRemove S hS).color H = (H.ownerOfWriteTp st.r1 hr1Sa).color H := by
    rw [ExtRemove.color_ofRemove_eq_regTp, H.regTp_eq_owner_color st.r1 hr1Sa]
  cases hD' : H.ownerOfWriteTp st.r1 hr1Sa with
  | initP =>
    rw [hD'] at hD_le_D'
    exact (ExtDeliver.not_ofDeliver_le_initP H D hD hD_le_D').elim
  | ofDeliver D' hD'k =>
    rw [hD'] at hD_le_D' hScol
    by_cases hEq : D = D'
    · -- Case 1: `D' = D`, so `color(S) = color(D) = color(C)`.
      subst hEq
      exact hne_col (hrho_col.symm.trans hScol.symm)
    · -- Case 2: `D < D'`, so `w2(D') < r1(S) < r2(C) < r3(C) < w3(D')` and `color(C) = color(D')`.
      set d't := D'.deliverTuple H hD'k
      have hDD' : (ExtDeliver.ofDeliver D hD).lt H (.ofDeliver D' hD'k) := by
        have hne' : (ExtDeliver.ofDeliver D hD).pos H ≠ (ExtDeliver.ofDeliver D' hD'k).pos H :=
          fun hp ↦ hEq (by
            have := ExtDeliver.pos_injective H hp
            cases this; rfl)
        exact lt_of_le_of_ne hD_le_D' hne'
      have hw3_lt : dt.w3 < d't.w3 := by
        have h := ((ExtDeliver.ofDeliver D hD).lt_iff_wPos H (.ofDeliver D' hD'k)).2.2.1 hDD'
        rw [ExtDeliver.w3Pos_ofDeliver, ExtDeliver.w3Pos_ofDeliver] at h
        exact WithBot.coe_lt_coe.1 h
      have hD'w2_lt_r1S : d't.w2 < st.r1 := by
        have hw2 := H.ownerOfWriteTp_w2Pos st.r1 hr1Sa
        rw [hD', ExtDeliver.w2Pos_ofDeliver] at hw2
        exact ((lastIdxBefore_eq_coe_iff _ _ _).1 hw2.symm).1
      -- `C.r3 < D'.w3` because `ρ(C) = D` and `D.w3 < D'.w3`.
      have hr3_lt_D'w3 : lc.r3 < d't.w3 := by
        by_contra hge
        have hne_step : d't.w3 ≠ lc.r3 := by
          intro heq
          have h1 := d't.act_w3; rw [heq, lc.act_r3] at h1; cases h1
        have hlt_r3 : d't.w3 < lc.r3 := by omega
        have hcoe := coe_le_lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteFp) hlt_r3
          ((MailboxAction.tag_eq_pWriteFp_iff _).2 d't.act_w3)
        rw [← H.ownerOfWriteFp_w3Pos lc.r3 (fun _ hk ↦ H.active_of_lt hk lc.r3_active),
            ← H.rhoExt_long hC hlong, hrho, ExtDeliver.w3Pos_ofDeliver] at hcoe
        have hle_w3 : d't.w3 ≤ dt.w3 := WithBot.coe_le_coe.1 hcoe
        omega
      -- No `pWriteTp` occurs in `(D'.w2, C.r2)` because `(D'.w2, C.r2) ⊆ (D'.enq, D'.w3)`.
      have hD'enq_lt_w2 : d't.enq < d't.w2 := by
        have := d't.lt_enq_w1; have := d't.lt_w1_r1; have := d't.lt_r1_w2; omega
      have hlast_r2C : lastIdxBefore (fun k ↦ (H.actions k).tag = .pWriteTp) lc.r2 = ↑d't.w2 := by
        refine (lastIdxBefore_eq_coe_iff _ _ _).2 ⟨by omega,
          (MailboxAction.tag_eq_pWriteTp_iff _).2 d't.act_w2, fun w' hw1 hw2 htag ↦ ?_⟩
        have hactw' : H.actions w' = .pWriteTp := (MailboxAction.tag_eq_pWriteTp_iff _).1 htag
        have hp : H.isPostmanStep w' :=
          H.isPostmanStep_of_eq hactw' MailboxAction.isPostman_pWriteTp
        rcases d't.no_postman_between w' (by omega) (by omega) hp with h1 | h2 | h3 | h4
        · rw [h1, d't.act_w1] at hactw'; cases hactw'
        · rw [h2, d't.act_r1] at hactw'; cases hactw'
        · omega
        · rw [h4, d't.act_r2] at hactw'; cases hactw'
      have hown_r2C : H.ownerOfWriteTp lc.r2 hr2Ca = .ofDeliver D' hD'k := by
        have hw2 := H.ownerOfWriteTp_w2Pos lc.r2 hr2Ca
        rw [hlast_r2C, ← ExtDeliver.w2Pos_ofDeliver H D' hD'k] at hw2
        have hle1 := ((H.ownerOfWriteTp lc.r2 hr2Ca).le_iff_wPos H (.ofDeliver D' hD'k)).2.1.2
          (le_of_eq hw2)
        have hle2 := ((ExtDeliver.ofDeliver D' hD'k).le_iff_wPos H
          (H.ownerOfWriteTp lc.r2 hr2Ca)).2.1.2 (le_of_eq hw2.symm)
        exact ExtDeliver.pos_injective H (le_antisymm hle1 hle2)
      have hCcol : H.longCheckColor hC hlong = (ExtDeliver.ofDeliver D' hD'k).color H := by
        rw [H.longCheckColor_eq, H.regTp_eq_owner_color lc.r2 hr2Ca, hown_r2C]
      exact hne_col (hCcol.trans hScol.symm)

/-- **Proposition `P11`** (`main.tex:995–1003`, `PL` 7): if `C` is a positive `check` operation,
then `ρ(C)` is a `deliver` operation `D` (not `I_p`) and `rn(C) < dn(D)`. -/
theorem prop_P11 {C : RunOp H} (hC : C.kind = .check) (hpos : H.checkVal C = true) :
    ∃ D hD, H.rhoExt C hC = .ofDeliver D hD ∧ H.opRn C < H.opDn D := by
  by_cases hlong : (H.states C.start).regFh = false
  · -- Longer `check` case (`main.tex:1015–1028`).
    obtain ⟨hrho_pos, _, _⟩ := (H.lemma_Q hC hlong).1 hpos
    cases hrho : H.rhoExt C hC with
    | initP => rw [hrho] at hrho_pos; exact (ExtDeliver.not_isPos_initP H hrho_pos).elim
    | ofDeliver D hD =>
      refine ⟨D, hD, rfl, ?_⟩
      rw [hrho] at hrho_pos
      have hrnD_lt : (H.alphaDeliver D hD).rn H < H.opDn D :=
        (ExtDeliver.isPos_ofDeliver_iff H D hD).1 hrho_pos
      set dt := D.deliverTuple H hD
      set lc := C.longCheckTuple H hC hlong
      -- Prove `α(D) = pre_rem(C)`.
      have hDw3_lt : dt.w3 < lc.r3 := by
        have hw3 := H.ownerOfWriteFp_w3Pos lc.r3 (fun _ hk ↦ H.active_of_lt hk lc.r3_active)
        rw [← H.rhoExt_long hC hlong, hrho, ExtDeliver.w3Pos_ofDeliver] at hw3
        exact ((lastIdxBefore_eq_coe_iff _ _ _).1 hw3.symm).1
      have hle_pre : (H.alphaDeliver D hD).le H (H.preRem C hC) := by
        cases hα : H.alphaDeliver D hD with
        | initH => exact bot_le
        | ofRemove R hR =>
          have hw1 := H.alphaDeliver_w1Pos D hD
          rw [hα, ExtRemove.w1Pos_ofRemove] at hw1
          have hRw1_lt : (R.removeTuple H hR).w1 < dt.r2 :=
            ((lastIdxBefore_eq_coe_iff _ _ _).1 hw1.symm).1
          have hRdeq := R.removeTuple_deq H hR
          have := (R.removeTuple H hR).lt_deq_w1
          have := dt.lt_r2_w3
          exact H.remove_le_preRem_of_step_lt_r3 hC hlong hR (by change R.start < lc.r3; omega)
      have hα_eq : H.alphaDeliver D hD = H.preRem C hC := by
        by_contra hne
        have hlt_pre : (H.alphaDeliver D hD).lt H (H.preRem C hC) :=
          lt_of_le_of_ne hle_pre (fun hp ↦ hne (ExtRemove.pos_injective H hp))
        cases hpr : H.preRem C hC with
        | initH =>
          rw [hpr] at hlt_pre
          exact (ExtRemove.not_lt_initH H _ hlt_pre).elim
        | ofRemove S hS =>
          rw [hpr] at hlt_pre
          have hSw1_not_lt : ¬ (S.removeTuple H hS).w1 < dt.r2 := by
            intro hlt_w1
            have hcoe := coe_le_lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteRn) hlt_w1
              ((MailboxAction.tag_eq_hRemWriteRn_iff _).2 (S.removeTuple H hS).act_w1)
            rw [← H.alphaDeliver_w1Pos D hD, ← ExtRemove.w1Pos_ofRemove H S hS] at hcoe
            have hSle := ((ExtRemove.ofRemove S hS).le_iff_wPos H (H.alphaDeliver D hD)).1.2 hcoe
            exact not_lt_of_ge hSle hlt_pre
          have hne_step : (S.removeTuple H hS).w1 ≠ dt.r2 := by
            intro heq
            have h1 := (S.removeTuple H hS).act_w1; rw [heq, dt.act_r2] at h1; cases h1
          have hw2_lt_r1 : dt.w2 < (S.removeTuple H hS).r1 := by
            have := dt.lt_w2_r2; have := (S.removeTuple H hS).lt_w1_r1; omega
          have hfalse := H.lemma_P hC hlong hD hS hrho hpr hw2_lt_r1
          rw [hpos] at hfalse; cases hfalse
      rw [← H.preRem_rn_eq_opRn hC, ← hα_eq]
      exact hrnD_lt
  · -- Short `check` case (`main.tex:1004–1014`).
    have hshort : (H.states C.start).regFh = true := by
      cases h : (H.states C.start).regFh <;> simp [h] at hlong ⊢
    obtain ⟨R, hR, hpr, hrho⟩ := H.rhoExt_short hC hshort
    have hRpos : (ExtRemove.ofRemove R hR).isPos H := by
      rw [← hpr]
      exact (H.isShortCheck_iff_preRem_isPos hC).1 hshort
    have hrn_lt : H.opRn C < (H.alphaRemove R hR).dn H := by
      rw [← H.preRem_rn_eq_opRn hC, hpr]
      exact (ExtRemove.isPos_ofRemove_iff H R hR).1 hRpos
    cases hα : H.alphaRemove R hR with
    | initP =>
      rw [hα, ExtDeliver.dn_initP] at hrn_lt
      omega
    | ofDeliver D hD =>
      rw [hα] at hrn_lt hrho
      exact ⟨D, hD, hrho, hrn_lt⟩

/-- **Proposition `P2`** (`main.tex:1038–1044`, inside `\ignore{...}`): a `remove` operation `R` is
positive iff `rn(R) < dn(α(R))`. -/
theorem prop_P2 {R : RunOp H} (hR : R.kind = .remove) :
    (ExtRemove.ofRemove R hR).isPos H ↔ H.opRn R < (H.alphaRemove R hR).dn H :=
  ExtRemove.isPos_ofRemove_iff H R hR

/-- **Proposition `P1`** (`main.tex:1030–1036`, inside `\ignore{...}`): for every `remove`
operation `R`, `rn(R) ≤ dn(α(R))` (and in particular `α(R) ≠ I_p`). -/
theorem prop_P1 {R : RunOp H} (hR : R.kind = .remove) :
    H.opRn R ≤ (H.alphaRemove R hR).dn H ∧ H.alphaRemove R hR ≠ .initP := by
  obtain ⟨C, hC, hpos, hCR, hnone⟩ := H.remove_prev_pos_check R hR
  obtain ⟨D', hD', hrho, hrnC_lt⟩ := H.prop_P11 hC hpos
  have hle_α : (ExtDeliver.ofDeliver D' hD').le H (H.alphaRemove R hR) := by
    rw [← hrho]
    exact H.lemma_lemm1 hC hR hCR
  have hdn_le : H.opDn D' ≤ (H.alphaRemove R hR).dn H := ExtDeliver.dn_mono H hle_α
  have hrnR : H.opRn R = H.opRn C + 1 := by
    have hCR_st : C.start < R.start :=
      (H.opLt_iff_start_lt_of_homeowner (by simp [hC]) (by simp [hR])).1 hCR
    rw [opRn_eq, opRn_eq]
    have hRdeq : (H.actions R.start).tag = .hRemDeq :=
      (MailboxAction.tag_eq_hRemDeq_iff _).2 ((R.kind_remove_iff H).1 hR)
    have hstep : countBefore (fun k ↦ (H.actions k).tag = .hRemDeq) (R.start + 1) =
        countBefore (fun k ↦ (H.actions k).tag = .hRemDeq) R.start + 1 := by
      rw [countBefore_succ, ite_eq_left hRdeq]
    rw [hstep]
    congr 1
    symm
    exact countBefore_eq_of_none (fun k ↦ (H.actions k).tag = .hRemDeq) (by omega)
      (fun k hk1 hk2 htag ↦ by
        have hdeq : H.actions k = .hRemDeq := (MailboxAction.tag_eq_hRemDeq_iff _).1 htag
        let X : RunOp H := ⟨k, ⟨H.active_of_lt hk2 R.valid_start.1, Or.inr (Or.inr hdeq)⟩⟩
        have hXst : X.start = k := rfl
        have hX : X.kind = .remove := (X.kind_remove_iff H).2 hdeq
        exact hnone X (by simp [hX])
          ⟨(H.opLt_iff_start_lt_of_homeowner (by simp [hC]) (by simp [hX])).2 (by omega),
           (H.opLt_iff_start_lt_of_homeowner (by simp [hX]) (by simp [hR])).2 (by omega)⟩)
  have hle : H.opRn R ≤ (H.alphaRemove R hR).dn H := by omega
  refine ⟨hle, fun hbot ↦ ?_⟩
  rw [hbot, ExtDeliver.dn_initP] at hle
  omega

/-- **Inner Claim of Proposition `P3`** (`main.tex:1076–1083`): if `C` is a long `check`,
`R = pre_rem(C)` is a `remove`, and `E` is any `deliver` with `w2(R) < r1(E) < r3(C)`, then
`[ω(r1(E))] = R` and `color(E) = 1 - color(R)`. -/
theorem prop_P3_claim {C R E : RunOp H} (hC : C.kind = .check)
    (hlong : (H.states C.start).regFh = false) (hR : R.kind = .remove) (hE : E.kind = .deliver)
    (hpre : H.preRem C hC = .ofRemove R hR)
    (h1 : (R.removeTuple H hR).w2 < (E.deliverTuple H hE).r1)
    (h2 : (E.deliverTuple H hE).r1 < (C.longCheckTuple H hC hlong).r3) :
    H.ownerOfWriteTh (E.deliverTuple H hE).r1 (fun _ hk ↦
      H.active_of_lt (lt_trans hk h2) (C.longCheckTuple H hC hlong).r3_active) =
      .ofRemove R hR ∧
    (ExtDeliver.ofDeliver E hE).color H = flipColor ((ExtRemove.ofRemove R hR).color H) := by
  set rt := R.removeTuple H hR
  set et := E.deliverTuple H hE
  set lc := C.longCheckTuple H hC hlong
  have hr1Ea : ∀ k < et.r1, H.active k := fun _ hk ↦ H.active_of_lt (lt_trans hk h2) lc.r3_active
  have hlast : lastIdxBefore (fun k ↦ (H.actions k).tag = .hRemWriteTh) et.r1 = ↑rt.w2 := by
    refine (lastIdxBefore_eq_coe_iff _ _ _).2 ⟨h1,
      (MailboxAction.tag_eq_hRemWriteTh_iff _).2 rt.act_w2, fun w' hw1 hw2 htag ↦ ?_⟩
    obtain ⟨R't, hR'w2⟩ := H.exists_removeTuple_of_hRemWriteTh (hr1Ea w' hw2)
      ((MailboxAction.tag_eq_hRemWriteTh_iff _).1 htag)
    let R' : RunOp H := R't.toRunOp H
    have hR'k : R'.kind = .remove := R't.toRunOp_kind H
    have hR'w2' : (R'.removeTuple H hR'k).w2 = w' := by
      have hu := H.removeTuple_unique (R'.removeTuple_deq H hR'k)
      rw [hu.2.2.1, hR'w2]
    have hR'st : R'.start < lc.r3 := by
      have hdeq := R'.removeTuple_deq H hR'k
      have := (R'.removeTuple H hR'k).lt_deq_w1; have := (R'.removeTuple H hR'k).lt_w1_r1
      have := (R'.removeTuple H hR'k).lt_r1_w2
      omega
    have hle := H.remove_le_preRem_of_step_lt_r3 hC hlong hR'k hR'st
    rw [hpre] at hle
    have hw2le := ((ExtRemove.ofRemove R' hR'k).le_iff_wPos H (.ofRemove R hR)).2.1.1 hle
    rw [ExtRemove.w2Pos_ofRemove, ExtRemove.w2Pos_ofRemove] at hw2le
    have hle_w2 : (R'.removeTuple H hR'k).w2 ≤ rt.w2 := WithBot.coe_le_coe.1 hw2le
    omega
  have hown : H.ownerOfWriteTh et.r1 hr1Ea = .ofRemove R hR := by
    have hw2 := H.ownerOfWriteTh_w2Pos et.r1 hr1Ea
    rw [hlast, ← ExtRemove.w2Pos_ofRemove H R hR] at hw2
    have hle1 := ((H.ownerOfWriteTh et.r1 hr1Ea).le_iff_wPos H (.ofRemove R hR)).2.1.2
      (le_of_eq hw2)
    have hle2 := ((ExtRemove.ofRemove R hR).le_iff_wPos H
      (H.ownerOfWriteTh et.r1 hr1Ea)).2.1.2 (le_of_eq hw2.symm)
    exact ExtRemove.pos_injective H (le_antisymm hle1 hle2)
  refine ⟨hown, ?_⟩
  rw [ExtDeliver.color_ofDeliver_eq_flip, H.regTh_eq_owner_color et.r1 hr1Ea, hown]

/-- **Proposition `P3`** (`main.tex:1045–1101`, `PL` 8): if `D < C` (`deliver` before `check`) and
`rn(C) < dn(D)`, then `C` is positive. -/
theorem prop_P3 {D C : RunOp H} (hD : D.kind = .deliver) (hC : C.kind = .check)
    (hlt : H.opLt D C) (hrn : H.opRn C < H.opDn D) : H.checkVal C = true := by
  by_cases hlong : (H.states C.start).regFh = false
  · -- Longer `check` case (`main.tex:1050–1100`).
    set lc := C.longCheckTuple H hC hlong
    set dt := D.deliverTuple H hD
    have hr0C : lc.r0 = C.start := C.longCheckTuple_r0 H hC hlong
    have hC01 := lc.lt_r0_r1; have hC12 := lc.lt_r1_r2; have hC23 := lc.lt_r2_r3
    have hD1 := dt.lt_enq_w1; have hD2 := dt.lt_w1_r1; have hD3 := dt.lt_r1_w2
    have hD4 := dt.lt_w2_r2; have hD5 := dt.lt_r2_w3
    have hDw3_lt_C0 : dt.w3 < C.start := by
      rw [opLt_iff, D.endTime_deliver H hD] at hlt; exact hlt
    have hr2Ca : ∀ k < lc.r2, H.active k := fun _ hk ↦ H.active_of_lt (by omega) lc.r3_active
    have hr3Ca : ∀ k < lc.r3, H.active k := fun _ hk ↦ H.active_of_lt hk lc.r3_active
    -- Both `E₀ = ρ(C)` and `E = [ω(r2(C))]` satisfy `D ≤ E₀` and `D ≤ E`.
    have hD_le_E0 : (ExtDeliver.ofDeliver D hD).le H (H.rhoExt C hC) := by
      rw [H.rhoExt_long hC hlong]
      refine ((ExtDeliver.ofDeliver D hD).le_iff_wPos H _).2.2.2 ?_
      rw [ExtDeliver.w3Pos_ofDeliver, H.ownerOfWriteFp_w3Pos]
      exact coe_le_lastIdxBefore _ (by change dt.w3 < lc.r3; omega)
        ((MailboxAction.tag_eq_pWriteFp_iff _).2 dt.act_w3)
    have hD_le_E : (ExtDeliver.ofDeliver D hD).le H (H.ownerOfWriteTp lc.r2 hr2Ca) := by
      refine ((ExtDeliver.ofDeliver D hD).le_iff_wPos H _).2.1.2 ?_
      rw [ExtDeliver.w2Pos_ofDeliver, H.ownerOfWriteTp_w2Pos]
      exact coe_le_lastIdxBefore _ (by change dt.w2 < lc.r2; omega)
        ((MailboxAction.tag_eq_pWriteTp_iff _).2 dt.act_w2)
    cases hE0 : H.rhoExt C hC with
    | initP =>
      rw [hE0] at hD_le_E0
      exact (ExtDeliver.not_ofDeliver_le_initP H D hD hD_le_E0).elim
    | ofDeliver E0 hE0k =>
      cases hE : H.ownerOfWriteTp lc.r2 hr2Ca with
      | initP =>
        rw [hE] at hD_le_E
        exact (ExtDeliver.not_ofDeliver_le_initP H D hD hD_le_E).elim
      | ofDeliver E hEk =>
        rw [hE0] at hD_le_E0
        rw [hE] at hD_le_E
        set e0t := E0.deliverTuple H hE0k
        set et := E.deliverTuple H hEk
        have hE0w3_lt : e0t.w3 < lc.r3 := by
          have hw3 := H.ownerOfWriteFp_w3Pos lc.r3 hr3Ca
          rw [← H.rhoExt_long hC hlong, hE0, ExtDeliver.w3Pos_ofDeliver] at hw3
          exact ((lastIdxBefore_eq_coe_iff _ _ _).1 hw3.symm).1
        have hEw2_lt : et.w2 < lc.r2 := by
          have hw2 := H.ownerOfWriteTp_w2Pos lc.r2 hr2Ca
          rw [hE, ExtDeliver.w2Pos_ofDeliver] at hw2
          exact ((lastIdxBefore_eq_coe_iff _ _ _).1 hw2.symm).1
        have hE0r1_lt : e0t.r1 < lc.r3 := by
          have := e0t.lt_r1_w2; have := e0t.lt_w2_r2; have := e0t.lt_r2_w3; omega
        have hE0r2_lt : e0t.r2 < lc.r3 := lt_trans e0t.lt_r2_w3 hE0w3_lt
        have hEr1_lt : et.r1 < lc.r3 := by
          have := et.lt_r1_w2; omega
        have hE0_dn : H.opRn C < H.opDn E0 := lt_of_lt_of_le hrn (ExtDeliver.dn_mono H hD_le_E0)
        -- Split on `pre_rem(C) = I_h` vs `pre_rem(C) = R`.
        cases hpr : H.preRem C hC with
        | initH =>
          have hno_rem_th : ∀ t' < lc.r3, (ht' : ∀ k < t', H.active k) →
              H.ownerOfWriteTh t' ht' = .initH := by
            intro t' ht' hact'
            cases ho : H.ownerOfWriteTh t' hact' with
            | initH => rfl
            | ofRemove R' hR' =>
              have hw2 := H.ownerOfWriteTh_w2Pos t' hact'
              rw [ho, ExtRemove.w2Pos_ofRemove] at hw2
              have hw2lt := ((lastIdxBefore_eq_coe_iff _ _ _).1 hw2.symm).1
              have hR'deq := R'.removeTuple_deq H hR'
              have := (R'.removeTuple H hR').lt_deq_w1; have := (R'.removeTuple H hR').lt_w1_r1
              have := (R'.removeTuple H hR').lt_r1_w2
              have hle := H.remove_le_preRem_of_step_lt_r3 hC hlong hR'
                (by change R'.start < lc.r3; omega)
              rw [hpr] at hle
              exact (ExtRemove.not_ofRemove_le_initH H R' hR' hle).elim
          have hαE0 : H.alphaDeliver E0 hE0k = .initH := by
            cases hα : H.alphaDeliver E0 hE0k with
            | initH => rfl
            | ofRemove R' hR' =>
              have hw1 := H.alphaDeliver_w1Pos E0 hE0k
              rw [hα, ExtRemove.w1Pos_ofRemove] at hw1
              have hw1lt : (R'.removeTuple H hR').w1 < e0t.r2 :=
                ((lastIdxBefore_eq_coe_iff _ _ _).1 hw1.symm).1
              have hR'deq := R'.removeTuple_deq H hR'
              have := (R'.removeTuple H hR').lt_deq_w1
              have hle := H.remove_le_preRem_of_step_lt_r3 hC hlong hR'
                (by change R'.start < lc.r3; omega)
              rw [hpr] at hle
              exact (ExtRemove.not_ofRemove_le_initH H R' hR' hle).elim
          have hE0_col : (ExtDeliver.ofDeliver E0 hE0k).color H = 1 := by
            rw [ExtDeliver.color_ofDeliver_eq_flip,
                H.regTh_eq_owner_color e0t.r1 (fun _ hk ↦ H.active_of_lt (by omega) lc.r3_active),
                hno_rem_th e0t.r1 hE0r1_lt _, ExtRemove.color_initH]
            rfl
          have hE_col : (ExtDeliver.ofDeliver E hEk).color H = 1 := by
            rw [ExtDeliver.color_ofDeliver_eq_flip,
                H.regTh_eq_owner_color et.r1 (fun _ hk ↦ H.active_of_lt (by omega) lc.r3_active),
                hno_rem_th et.r1 hEr1_lt _, ExtRemove.color_initH]
            rfl
          have hE0_pos : (ExtDeliver.ofDeliver E0 hE0k).isPos H := by
            rw [ExtDeliver.isPos_ofDeliver_iff, hαE0, ExtRemove.rn_initH]
            omega
          have hC_col : H.longCheckColor hC hlong = 1 := by
            rw [H.longCheckColor_eq, H.regTp_eq_owner_color lc.r2 hr2Ca, hE, hE_col]
          refine (H.lemma_Q hC hlong).2 ⟨?_, ?_, ?_⟩
          · rw [hE0]; exact hE0_pos
          · rw [hpr, hC_col, ExtRemove.color_initH]; decide
          · rw [hE0, hE0_col, hC_col]
        | ofRemove R hR =>
          set rt := R.removeTuple H hR
          by_cases hDw1_lt : dt.w1 < rt.r2
          · -- Subcase `w1(D) < r2(R)`: then `R` is positive, contradicting `C` being long!
            have hD_le_αR : (ExtDeliver.ofDeliver D hD).le H (H.alphaRemove R hR) := by
              refine ((ExtDeliver.ofDeliver D hD).le_iff_wPos H _).1.2 ?_
              rw [ExtDeliver.w1Pos_ofDeliver, H.alphaRemove_w1Pos]
              exact coe_le_lastIdxBefore _ hDw1_lt
                ((MailboxAction.tag_eq_pWriteDn_iff _).2 dt.act_w1)
            have hRpos : (ExtRemove.ofRemove R hR).isPos H := by
              rw [H.prop_P2 hR]
              have hdn : H.opDn D ≤ (H.alphaRemove R hR).dn H := ExtDeliver.dn_mono H hD_le_αR
              have hrnR : H.opRn R = H.opRn C := by
                have := H.preRem_rn_eq_opRn hC
                rw [hpr] at this; exact this
              omega
            have hshort : (H.states C.start).regFh = true :=
              (H.isShortCheck_iff_preRem_isPos hC).2 (by rw [hpr]; exact hRpos)
            rw [hlong] at hshort; cases hshort
          · -- Subcase `r2(R) < w1(D)`: apply the Inner Claim to `E0` and `E`.
            have hne_rw : rt.r2 ≠ dt.w1 := by
              intro heq; have h1 := rt.act_r2; rw [heq, dt.act_w1] at h1; cases h1
            have hr2R_lt_Dw1 : rt.r2 < dt.w1 := by omega
            have hD_le_E0_r1 : dt.r1 ≤ e0t.r1 := by
              have hst : D.start ≤ E0.start := WithBot.coe_le_coe.1 hD_le_E0
              by_cases hEq : D = E0
              · subst hEq; exact le_refl _
              · have hlt_st : dt.enq < e0t.enq := by
                  have h1 : dt.enq = D.start := D.deliverTuple_enq H hD
                  have h2 : e0t.enq = E0.start := E0.deliverTuple_enq H hE0k
                  have : D.start ≠ E0.start := fun h ↦ hEq (RunOp.ext h)
                  omega
                have := H.deliverTuple_disjoint hlt_st
                have := e0t.lt_enq_w1; have := e0t.lt_w1_r1; omega
            have hD_le_E_r1 : dt.r1 ≤ et.r1 := by
              have hst : D.start ≤ E.start := WithBot.coe_le_coe.1 hD_le_E
              by_cases hEq : D = E
              · subst hEq; exact le_refl _
              · have hlt_st : dt.enq < et.enq := by
                  have h1 : dt.enq = D.start := D.deliverTuple_enq H hD
                  have h2 : et.enq = E.start := E.deliverTuple_enq H hEk
                  have : D.start ≠ E.start := fun h ↦ hEq (RunOp.ext h)
                  omega
                have := H.deliverTuple_disjoint hlt_st
                have := et.lt_enq_w1; have := et.lt_w1_r1; omega
            have hRw2_lt_Dr1 : rt.w2 < dt.r1 := by
              have := rt.lt_w2_r2; omega
            have hclaimE0 := H.prop_P3_claim hC hlong hR hE0k hpr
              (by change rt.w2 < e0t.r1; omega) hE0r1_lt
            have hclaimE := H.prop_P3_claim hC hlong hR hEk hpr
              (by change rt.w2 < et.r1; omega) hEr1_lt
            -- Show `α(E0) = R`.
            have hαE0 : H.alphaDeliver E0 hE0k = .ofRemove R hR := by
              have hRw1_lt : rt.w1 < e0t.r2 := by
                have := rt.lt_w1_r1; have := rt.lt_r1_w2
                have := e0t.lt_r1_w2; have := e0t.lt_w2_r2; omega
              have hle1 : (ExtRemove.ofRemove R hR).le H (H.alphaDeliver E0 hE0k) := by
                refine ((ExtRemove.ofRemove R hR).le_iff_wPos H _).1.2 ?_
                rw [ExtRemove.w1Pos_ofRemove, H.alphaDeliver_w1Pos]
                exact coe_le_lastIdxBefore _ hRw1_lt
                  ((MailboxAction.tag_eq_hRemWriteRn_iff _).2 rt.act_w1)
              have hle2 : (H.alphaDeliver E0 hE0k).le H (.ofRemove R hR) := by
                cases hα : H.alphaDeliver E0 hE0k with
                | initH => exact bot_le
                | ofRemove R' hR' =>
                  have hw1 := H.alphaDeliver_w1Pos E0 hE0k
                  rw [hα, ExtRemove.w1Pos_ofRemove] at hw1
                  have hw1lt : (R'.removeTuple H hR').w1 < e0t.r2 :=
                    ((lastIdxBefore_eq_coe_iff _ _ _).1 hw1.symm).1
                  have hR'deq := R'.removeTuple_deq H hR'
                  have := (R'.removeTuple H hR').lt_deq_w1
                  have hle := H.remove_le_preRem_of_step_lt_r3 hC hlong hR'
                    (by change R'.start < lc.r3; omega)
                  rw [hpr] at hle; exact hle
              exact ExtRemove.pos_injective H (le_antisymm hle2 hle1)
            have hE0_pos : (ExtDeliver.ofDeliver E0 hE0k).isPos H := by
              rw [ExtDeliver.isPos_ofDeliver_iff, hαE0]
              have hrnR : (ExtRemove.ofRemove R hR).rn H = H.opRn C := by
                rw [← hpr]; exact H.preRem_rn_eq_opRn hC
              omega
            have hC_col : H.longCheckColor hC hlong =
                flipColor ((ExtRemove.ofRemove R hR).color H) := by
              rw [H.longCheckColor_eq, H.regTp_eq_owner_color lc.r2 hr2Ca, hE, hclaimE.2]
            refine (H.lemma_Q hC hlong).2 ⟨?_, ?_, ?_⟩
            · rw [hE0]; exact hE0_pos
            · rw [hpr, hC_col]; exact flipColor_ne _
            · rw [hE0, hclaimE0.2, hC_col]
  · -- Short `check` is always positive.
    have hshort : (H.states C.start).regFh = true := by
      cases h : (H.states C.start).regFh <;> simp [h] at hlong ⊢
    exact H.checkVal_short hC hshort

/-! ### Construction of `TarskianExecution (RunOp H)` (`PL` axioms 1–9, Section 4) -/

/-- `opRn X` equals `{R : RunOp H | R.kind = .remove ∧ (R < X ∨ R = X)}.ncard` for every homeowner
operation `X` (`PL` 4b). -/
theorem opRn_eq_card (X : RunOp H) (hX : X.kind.isHomeowner) :
    H.opRn X = {R : RunOp H | R.kind = .remove ∧ (H.opLt R X ∨ R = X)}.ncard := by
  classical
  rw [opRn_eq, countBefore_eq_ncard]
  let S₁ : Set ℕ := {k : ℕ | k < X.start + 1 ∧ (H.actions k).tag = .hRemDeq}
  let S₂ : Set (RunOp H) := {R : RunOp H | R.kind = .remove ∧ (H.opLt R X ∨ R = X)}
  have hfin₁ : S₁.Finite := (Set.finite_lt_nat _).subset (fun _ h ↦ h.1)
  have hfin₂ : S₂.Finite := by
    have hinj : Function.Injective (fun R : RunOp H ↦ R.start) := fun _ _ h ↦ RunOp.ext h
    have hsub : S₂ ⊆ (fun R : RunOp H ↦ R.start) ⁻¹' Set.Iic X.start := by
      rintro R ⟨hR, hlt | rfl⟩
      · have := (H.opLt_iff_start_lt_of_homeowner (by simp [hR]) hX).1 hlt
        exact le_of_lt this
      · exact le_refl R.start
    exact ((Set.finite_Iic X.start).preimage hinj.injOn).subset hsub
  have hle₁ : S₁.ncard ≤ S₂.ncard := by
    let f : ℕ → RunOp H := fun k ↦
      if hk : k ∈ S₁ then
        ⟨k, ⟨H.active_of_le (Nat.le_of_lt_succ hk.1) X.valid_start.1,
          Or.inr (Or.inr ((MailboxAction.tag_eq_hRemDeq_iff _).1 hk.2))⟩⟩
      else X
    have hf_maps : Set.MapsTo f S₁ S₂ := by
      intro k hk
      simp only [f, dite_eq_left hk]
      have hdeq : H.actions k = .hRemDeq := (MailboxAction.tag_eq_hRemDeq_iff _).1 hk.2
      let R : RunOp H := ⟨k, ⟨H.active_of_le (Nat.le_of_lt_succ hk.1) X.valid_start.1,
        Or.inr (Or.inr hdeq)⟩⟩
      have hRst : R.start = k := rfl
      have hR : R.kind = .remove := (R.kind_remove_iff H).2 hdeq
      change R.kind = .remove ∧ (H.opLt R X ∨ R = X)
      refine ⟨hR, ?_⟩
      by_cases hEq : k = X.start
      · exact Or.inr (RunOp.ext (hRst.trans hEq))
      · exact Or.inl ((H.opLt_iff_start_lt_of_homeowner (by simp [hR]) hX).2 (by
          have := hk.1; omega))
    have hf_inj : Set.InjOn f S₁ := by
      intro a ha b hb hab
      simp only [f, dite_eq_left ha, dite_eq_left hb] at hab
      exact congrArg RunOp.start hab
    exact Set.ncard_le_ncard_of_injOn f hf_maps hf_inj hfin₂
  have hle₂ : S₂.ncard ≤ S₁.ncard := by
    have hg_maps : Set.MapsTo (fun R : RunOp H ↦ R.start) S₂ S₁ := by
      rintro R ⟨hR, hlt | rfl⟩
      · have := (H.opLt_iff_start_lt_of_homeowner (by simp [hR]) hX).1 hlt
        exact ⟨by dsimp only; omega,
          (MailboxAction.tag_eq_hRemDeq_iff _).2 ((R.kind_remove_iff H).1 hR)⟩
      · exact ⟨by dsimp only; omega,
          (MailboxAction.tag_eq_hRemDeq_iff _).2 ((R.kind_remove_iff H).1 hR)⟩
    have hg_inj : Set.InjOn (fun R : RunOp H ↦ R.start) S₂ := fun _ _ _ _ h ↦ RunOp.ext h
    exact Set.ncard_le_ncard_of_injOn _ hg_maps hg_inj hfin₁
  exact le_antisymm hle₁ hle₂

/-- Downward-closedness of `opDn` on `deliver` operations (`PL` 3d). -/
theorem opDn_downward_closed {D : RunOp H} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < H.opDn D) :
    ∃ D' : RunOp H, D'.kind = .deliver ∧ H.opDn D' = j := by
  have hstep : ∀ t ≤ D.start + 1, ∀ m, 1 ≤ m → m ≤ countBefore H.isPEnq t →
      ∃ k < t, H.isPEnq k ∧ countBefore H.isPEnq (k + 1) = m := by
    intro t
    induction t with
    | zero => intro _ m hm1 hm2; rw [countBefore_zero] at hm2; omega
    | succ s ih =>
      intro hs m hm1 hm2
      by_cases hPs : H.isPEnq s
      · have hcnt : countBefore H.isPEnq (s + 1) = countBefore H.isPEnq s + 1 := by
          rw [countBefore_succ, ite_eq_left hPs]
        by_cases hEq : m = countBefore H.isPEnq (s + 1)
        · exact ⟨s, by omega, hPs, hEq.symm⟩
        · obtain ⟨k, hk1, hk2, hk3⟩ := ih (by omega) m hm1 (by omega)
          exact ⟨k, by omega, hk2, hk3⟩
      · have hcnt : countBefore H.isPEnq (s + 1) = countBefore H.isPEnq s := by
          rw [countBefore_succ, ite_eq_right hPs, add_zero]
        obtain ⟨k, hk1, hk2, hk3⟩ := ih (by omega) m hm1 (by omega)
        exact ⟨k, by omega, hk2, hk3⟩
  obtain ⟨k, hk_lt, hk_enq, hk_cnt⟩ := hstep (D.start + 1) (le_refl _) j hj1 (le_of_lt hj2)
  let D' : RunOp H := ⟨k, ⟨H.active_of_le (Nat.le_of_lt_succ hk_lt) D.valid_start.1, Or.inl hk_enq⟩⟩
  exact ⟨D', (D'.kind_deliver_iff H).2 hk_enq, hk_cnt⟩

/-- Every concrete `MailboxRun Letter` canonically instantiates the abstract Section 4
`TarskianExecution` (`PL` axioms 1–9). -/
noncomputable def toTarskianExecution : TarskianExecution (RunOp H) where
  lt := H.opLt
  kind := RunOp.kind H
  checkVal := H.checkVal
  dn := H.opDn
  rn := H.opRn
  rho := H.rho
  lt_interval_order := H.isIntervalOrder_opLt
  not_lt_finite := H.not_opLt_finite
  deliver_total := fun d₁ d₂ h1 h2 hne ↦ by
    rcases lt_or_gt_of_ne (fun h ↦ hne (RunOp.ext h)) with hlt | hgt
    · exact Or.inl ((H.opLt_iff_start_lt_of_deliver h1 h2).2 hlt)
    · exact Or.inr ((H.opLt_iff_start_lt_of_deliver h2 h1).2 hgt)
  dn_pos := fun d hd ↦
    countBefore_lt_of_between H.isPEnq (w := d.start) (Nat.zero_le _) (by omega)
      ((d.kind_deliver_iff H).1 hd)
  dn_lt_iff := fun d₁ d₂ h1 h2 ↦ by
    have h := (ExtDeliver.ofDeliver d₁ h1).dn_lt_iff H (.ofDeliver d₂ h2)
    rw [ExtDeliver.dn_ofDeliver, ExtDeliver.dn_ofDeliver, ExtDeliver.lt_ofDeliver_iff,
      ← H.opLt_iff_start_lt_of_deliver h1 h2] at h
    exact h
  dn_downward_closed := fun _ _ _ hj1 hj2 ↦ H.opDn_downward_closed hj1 hj2
  homeowner_total := fun x y hx hy hne ↦ by
    rcases lt_or_gt_of_ne (fun h ↦ hne (RunOp.ext h)) with hlt | hgt
    · exact Or.inl ((H.opLt_iff_start_lt_of_homeowner hx hy).2 hlt)
    · exact Or.inr ((H.opLt_iff_start_lt_of_homeowner hy hx).2 hgt)
  rn_eq_card := H.opRn_eq_card
  pos_check_next_remove := fun _ _ _ hpos hC hlt ↦ H.pos_check_next_remove hpos hC hlt
  remove_prev_pos_check := H.remove_prev_pos_check
  rho_spec := fun C hC hpos ↦ by
    obtain ⟨D, hD, hrho, hrn⟩ := H.prop_P11 hC hpos
    rw [H.rho_eq_of_rhoExt hC hD hrho]
    exact ⟨hD, hrn⟩
  check_pos_of_deliver_lt := fun _ _ hD hC hlt hrn ↦ H.prop_P3 hD hC hlt hrn
  rho_lt_of_lt_deliver := fun C D hC hpos hD hCD ↦ by
    obtain ⟨D', hD', hrho, _⟩ := H.prop_P11 hC hpos
    rw [H.rho_eq_of_rhoExt hC hD' hrho]
    have hnp := H.prop_NP hC hD hCD
    rw [hrho] at hnp
    exact (H.opLt_iff_start_lt_of_deliver hD' hD).2 (WithBot.coe_lt_coe.1 hnp)

/-! ### End-to-End Queue Non-Emptiness and Full Linearizability (Figure `FL`, items 1–4) -/

/-- Letter delivered by operation `X` (`some ℓ` on `deliver(ℓ)`, `none` otherwise). -/
@[expose]
def opDelivLetter (X : RunOp H) : Option Letter :=
  match H.actions X.start with
  | .pEnq ℓ => some ℓ
  | _ => none

/-- Letter removed by operation `X` from the head of the FIFO queue
(`(H.states X.start).queue.head?` on `remove`, `none` otherwise). -/
@[expose]
def opRemLetter (X : RunOp H) : Option Letter :=
  if X.kind = .remove then (H.states X.start).queue.head? else none

/-- Characterization of `opRemLetter` on a `remove` operation. -/
theorem opRemLetter_of_remove {X : RunOp H} (hX : X.kind = .remove) :
    H.opRemLetter X = (H.states X.start).queue.head? := by
  unfold opRemLetter
  exact ite_eq_left hX

/-- For every `remove` `R`, its matching `deliver` `D` (`dn D = rn R`) exists and enqueues strictly
before `R` dequeues (`D.start < R.start`, `main.tex:1225–1232`). -/
theorem exists_matching_deliver_enq_lt_deq {R : RunOp H} (hR : R.kind = .remove) :
    ∃ D : RunOp H, D.kind = .deliver ∧ H.opDn D = H.opRn R ∧ D.start < R.start :=
  exists_matching_deliver_begin_lt H.toTarskianExecution (beginTime := RunOp.start)
    (endTime := fun X ↦ X.endTime H) (fun _ _ ↦ Iff.rfl) hR

/-- At every step `k` with `∀ j < k, H.active j`, at most as many `deq` actions as `enq` actions
have occurred strictly before `k`. -/
theorem deqCount_le_enqCount (k : ℕ) (hk : ∀ j < k, H.active j) :
    countBefore (fun j ↦ (H.actions j).tag = .hRemDeq) k ≤ countBefore H.isPEnq k := by
  cases hlast : lastIdxBefore (fun j ↦ (H.actions j).tag = .hRemDeq) k with
  | bot =>
    have hnone := (lastIdxBefore_eq_bot_iff _ k).1 hlast
    have hzero : countBefore (fun j ↦ (H.actions j).tag = .hRemDeq) k = 0 := by
      rw [← countBefore_eq_of_none _ (Nat.zero_le k) (fun j _ hj ↦ hnone j hj)]; rfl
    omega
  | coe r =>
    obtain ⟨hr_lt, hr_tag, hnone⟩ := (lastIdxBefore_eq_coe_iff _ k r).1 hlast
    have hr_deq : H.actions r = .hRemDeq := (MailboxAction.tag_eq_hRemDeq_iff _).1 hr_tag
    let R : RunOp H := ⟨r, ⟨hk r hr_lt, Or.inr (Or.inr hr_deq)⟩⟩
    have hRst : R.start = r := rfl
    have hR : R.kind = .remove := (R.kind_remove_iff H).2 hr_deq
    obtain ⟨D, _, hdn_eq, hDltR⟩ := H.exists_matching_deliver_enq_lt_deq hR
    have hcnt_eq : countBefore (fun j ↦ (H.actions j).tag = .hRemDeq) k = H.opRn R :=
      (countBefore_eq_of_none _ (by omega : r + 1 ≤ k)
        (fun j hj1 hj2 ↦ hnone j (by omega) hj2)).symm
    have hmono : H.opDn D ≤ countBefore H.isPEnq k :=
      countBefore_mono H.isPEnq (by omega)
    omega

/-- **Unconditional FIFO Queue Non-Emptiness** (`main.tex:663, 838`): at every `remove` operation
`R` in any `MailboxRun Letter`, the mailbox queue is nonempty when `deq(R)` executes. -/
theorem mailbox_queue_nonempty_at_dequeue {R : RunOp H} (hR : R.kind = .remove) :
    (H.states R.start).queue ≠ [] := by
  obtain ⟨D, _, hdn_eq, hDltR⟩ := H.exists_matching_deliver_enq_lt_deq hR
  have hact : ∀ k < R.start, H.active k := fun _ hk ↦ H.active_of_lt hk R.valid_start.1
  have hq := H.queue_eq_enqList_drop R.start hact (fun k hk ↦
    H.deqCount_le_enqCount k (fun j hj ↦ hact j (lt_trans hj hk)))
  have hRtag : (H.actions R.start).tag = .hRemDeq :=
    (MailboxAction.tag_eq_hRemDeq_iff _).2 ((R.kind_remove_iff H).1 hR)
  have hrn_succ : H.opRn R = countBefore (fun j ↦ (H.actions j).tag = .hRemDeq) R.start + 1 := by
    rw [opRn_eq, countBefore_succ, ite_eq_left hRtag]
  have hmono : H.opDn D ≤ countBefore H.isPEnq R.start :=
    countBefore_mono H.isPEnq (by omega)
  have hlen : 0 < (H.states R.start).queue.length := by
    rw [hq, List.length_drop, H.enqList_length]
    omega
  intro hemp
  rw [hemp] at hlen
  simp at hlen

/-- Exact FIFO letter matching: if `D` (`deliver`) and `R` (`remove`) satisfy `dn(D) = rn(R)`,
then `R` dequeues the exact letter delivered by `D`. -/
theorem remove_letter_eq_deliver_letter {D R : RunOp H} (hD : D.kind = .deliver)
    (hR : R.kind = .remove) (heq : H.opDn D = H.opRn R) :
    ∃ ℓ : Letter, H.opDelivLetter D = some ℓ ∧ H.opRemLetter R = some ℓ := by
  obtain ⟨D', hD', hdn', hD'ltR⟩ := H.exists_matching_deliver_enq_lt_deq hR
  have hDD' : D = D' := (H.toTarskianExecution).dn_injective hD hD' (heq.trans hdn'.symm)
  subst hDD'
  obtain ⟨ℓ, hactD⟩ := (H.isPEnq_iff_exists).1 ((D.kind_deliver_iff H).1 hD)
  refine ⟨ℓ, by unfold opDelivLetter; rw [hactD], ?_⟩
  unfold opRemLetter
  rw [ite_eq_left hR]
  have hact : ∀ k < R.start, H.active k := fun _ hk ↦ H.active_of_lt hk R.valid_start.1
  have hq := H.queue_eq_enqList_drop R.start hact (fun k hk ↦
    H.deqCount_le_enqCount k (fun j hj ↦ hact j (lt_trans hj hk)))
  have hRtag : (H.actions R.start).tag = .hRemDeq :=
    (MailboxAction.tag_eq_hRemDeq_iff _).2 ((R.kind_remove_iff H).1 hR)
  have hDtag : H.isPEnq D.start := (D.kind_deliver_iff H).1 hD
  have hidx_eq : countBefore (fun j ↦ (H.actions j).tag = .hRemDeq) R.start =
      countBefore H.isPEnq D.start := by
    have h1 : H.opRn R = countBefore (fun j ↦ (H.actions j).tag = .hRemDeq) R.start + 1 := by
      rw [opRn_eq, countBefore_succ, ite_eq_left hRtag]
    have h2 : H.opDn D = countBefore H.isPEnq D.start + 1 := by
      rw [opDn_eq, countBefore_succ, ite_eq_left hDtag]
    omega
  rw [hq, hidx_eq]
  have hget := H.enqList_getElem_of_pEnq hD'ltR hactD
  have hlt_len : countBefore H.isPEnq D.start < (H.enqList R.start).length := by
    rw [H.enqList_length]
    exact countBefore_lt_of_between H.isPEnq (le_refl _) hD'ltR hDtag
  rw [List.head?_drop, List.getElem?_eq_getElem hlt_len, hget]

/-- **Main Theorem (Concrete 6/4 Algorithm, Full Figure `FL` items 1–4)** (`main.tex:1177–1233`):
for any `MailboxRun Letter`, EVERY strict total order `prec` extending `<*` on `RunOp H` satisfies
the full linear mailbox specification (all 4 items of Figure `FL`, including FIFO letter matching)
and extends real-time precedence `H.opLt`. -/
theorem mailbox_ltStar_linearization_satisfies_spec {prec : RunOp H → RunOp H → Prop}
    (hsto : IsStrictTotalOrder (RunOp H) prec)
    (hext : ∀ x y : RunOp H, ltStar H.toTarskianExecution x y → prec x y) :
    (∀ x y : RunOp H, H.opLt x y → prec x y) ∧
    SatisfiesLinearMailbox (RunOp.kind H) H.checkVal H.opDelivLetter H.opRemLetter prec := by
  let M := H.toTarskianExecution
  have hcore := linear_extension_satisfies_core_spec M hsto hext
  refine ⟨fun x y hxy ↦ hext x y ((ltStar_iff M x y).2 (Or.inl hxy)), ⟨hcore, ?_⟩⟩
  intro R hR
  obtain ⟨D, hD, hdn_eq, _⟩ := H.exists_matching_deliver_enq_lt_deq hR
  refine ⟨D, hD, ?_, H.remove_letter_eq_deliver_letter hD hR hdn_eq⟩
  change delivOrderIdx prec M.kind D = remOrderIdx prec M.kind R
  rw [delivOrderIdx_eq_dn M hsto hext hD, remOrderIdx_eq_rn M hsto hext hR]
  exact hdn_eq

/-- **End-to-End Linearizability Theorem** (`main.tex:535–542, 1177–1233`): every concrete
`MailboxRun Letter` admits a linearization `prec` extending real-time precedence `H.opLt` and
satisfying the full Figure `FL` mailbox specification (items 1–4). -/
theorem mailbox_linearizable :
    ∃ prec : RunOp H → RunOp H → Prop,
      (∀ x y : RunOp H, H.opLt x y → prec x y) ∧
      SatisfiesLinearMailbox (RunOp.kind H) H.checkVal H.opDelivLetter H.opRemLetter prec := by
  obtain ⟨prec, hsto, hext⟩ := exists_linear_extension_ltStar H.toTarskianExecution
  exact ⟨prec, H.mailbox_ltStar_linearization_satisfies_spec hsto hext⟩

/-- Corollary for quiescent finite `Cslib.LTS.Execution`s: every quiescent finite execution of
`mailboxLTS Letter` starting from `MailboxState.init` is linearizable to Figure `FL`. -/
theorem finite_execution_linearizable {μs : List (MailboxAction Letter)}
    {sEnd : MailboxState Letter} {sl : List (MailboxState Letter)}
    (hex : (mailboxLTS Letter).Execution MailboxState.init μs sEnd sl)
    (hq : sEnd.IsQuiescent) :
    let H := MailboxRun.ofFiniteExecution hex hq
    ∃ prec : RunOp H → RunOp H → Prop,
      (∀ x y : RunOp H, H.opLt x y → prec x y) ∧
      SatisfiesLinearMailbox (RunOp.kind H) H.checkVal H.opDelivLetter H.opRemLetter prec :=
  (MailboxRun.ofFiniteExecution hex hq).mailbox_linearizable

/-- Corollary for fair infinite `Cslib.LTS.OmegaExecution`s: every infinite execution of
`mailboxLTS Letter` in which both processes complete every invoked operation is linearizable to
Figure `FL`. -/
theorem omega_execution_linearizable {ss : Cslib.ωSequence (MailboxState Letter)}
    {μs : Cslib.ωSequence (MailboxAction Letter)}
    (hex : (mailboxLTS Letter).OmegaExecution ss μs)
    (hinit : ss 0 = MailboxState.init)
    (hdel : ∀ t : ℕ, (∃ ℓ, μs t = .pEnq ℓ) → ∃ t' : ℕ, t < t' ∧ μs t' = .pWriteFp)
    (hchk : ∀ t : ℕ, μs t = .hCheckReadFh → (ss t).regFh = false →
      ∃ t' : ℕ, t < t' ∧ μs t' = .hCheckReadFp)
    (hrem : ∀ t : ℕ, μs t = .hRemDeq → ∃ t' : ℕ, t < t' ∧ μs t' = .hRemWriteFh) :
    let H := MailboxRun.ofOmegaExecution hex hinit hdel hchk hrem
    ∃ prec : RunOp H → RunOp H → Prop,
      (∀ x y : RunOp H, H.opLt x y → prec x y) ∧
      SatisfiesLinearMailbox (RunOp.kind H) H.checkVal H.opDelivLetter H.opRemLetter prec :=
  (MailboxRun.ofOmegaExecution hex hinit hdel hchk hrem).mailbox_linearizable

end MailboxRun

end Papers.arxiv_1307_5619
