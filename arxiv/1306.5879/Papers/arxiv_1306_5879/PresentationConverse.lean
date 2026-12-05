module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v1), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1306_5879.PresentationConverseMap

import Mathlib.Tactic

/-!
# Converse Equivalence: Type-$\Sigma$ Expanding Maps to Regular Cantor Presentations

This module proves the converse half of the equivalence between Markov-domain regular Cantor
presentations (`RegularCantorPresentation`) and $C^{1+\varepsilon}$ expanding maps of type
$\Sigma$ (`TypeSigmaExpandingMap`) from Section 2 (`H.tex`, line 205), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.toRegularCantorPresentation`: realizes any
  topologically mixing (`IsMixingSFT B`) full-interval `TypeSigmaExpandingMap B` over a nonempty
  finite alphabet `A` as a `RegularCantorPresentation B.card` on pairwise-disjoint translated
  subintervals $\{I(a, b) + c_a \mid (a, b) \in B\}$ in $\mathbb{R}$.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.isAffine_toRegularCantorPresentation`:
  preserves `IsAffine`.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.mem_toRegularCantorPresentation_cantorSet_iff`:
  exact identification between `(g.toRegularCantorPresentation hB hcov).cantorSet` and
  `g.cantorSet`.

## Source correspondence

* Section 2, Part 1 (`H.tex`, line 205): equivalence between expanding maps $g$ of type $\Sigma$
  and Markov-domain regular Cantor presentations $(\psi, \{K_i\})$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function Metric Set Topology
open scoped NNReal

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

private lemma converse_isCantorSet [Nonempty A] (g : TypeSigmaExpandingMap B)
    (hB : IsMixingSFT B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e)) :
    Descriptive.IsCantorSet {x : ℝ | ∀ k : ℕ, ((conversePsi g)^[k]) x ∈
        ⋃ j : Fin B.card, Icc (converseLeft g j) (converseRight g j)} := by
  let K_P : Set ℝ := {x | ∀ k : ℕ, ((conversePsi g)^[k]) x ∈
      ⋃ j : Fin B.card, Icc (converseLeft g j) (converseRight g j)}
  have hclosed_dom : IsClosed (⋃ j : Fin B.card, Icc (converseLeft g j) (converseRight g j)) :=
    isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
  have hcomp_dom : IsCompact (⋃ j : Fin B.card, Icc (converseLeft g j) (converseRight g j)) :=
    isCompact_iUnion fun _ ↦ isCompact_Icc
  have hcont_dom : ContinuousOn (conversePsi g)
      (⋃ j : Fin B.card, Icc (converseLeft g j) (converseRight g j)) := by
    intro x hx; obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    have hsub : ContinuousOn (conversePsi g) (branchOpenNbhd g (converseEquiv B j)) := by
      have h1 : ContinuousOn (fun z ↦ g.branch (converseEquiv B j)
          (z - converseOffset g (converseEquiv B j).1.1) +
          converseOffset g (converseEquiv B j).1.2) (branchOpenNbhd g (converseEquiv B j)) :=
        ((g.contDiffOn_branch (converseEquiv B j)).continuousOn.comp
          (continuous_id.sub continuous_const).continuousOn
          fun (_ : ℝ) (hz : _ ∈ branchOpenNbhd g (converseEquiv B j)) ↦ hz.2).add
          continuousOn_const
      exact h1.congr fun z hz ↦ conversePsi_eq g j hz
    exact (hsub.continuousAt ((isOpen_branchOpenNbhd g (converseEquiv B j)).mem_nhds
      (converseIcc_subset_nbhd g j hxj))).continuousWithinAt
  have hK_closed : IsClosed K_P := by
    have hind : ∀ k : ℕ, IsClosed
        (⋂ m ≤ k, ((conversePsi g)^[m]) ⁻¹'
          (⋃ j : Fin B.card, Icc (converseLeft g j) (converseRight g j))) := by
      intro k; induction k with
      | zero => simpa using hclosed_dom
      | succ k ih =>
        have heq : (⋂ m ≤ k + 1, ((conversePsi g)^[m]) ⁻¹'
              (⋃ j, Icc (converseLeft g j) (converseRight g j))) =
            (⋃ j, Icc (converseLeft g j) (converseRight g j)) ∩
              conversePsi g ⁻¹' (⋂ m ≤ k, ((conversePsi g)^[m]) ⁻¹'
                (⋃ j, Icc (converseLeft g j) (converseRight g j))) := by
          ext x; simp only [mem_iInter, mem_preimage, mem_inter_iff]; constructor
          · intro h; refine ⟨by simpa using h 0 (Nat.zero_le _), fun m hm ↦ ?_⟩
            rw [← Function.iterate_succ_apply]; exact h (m + 1) (Nat.succ_le_succ hm)
          · rintro ⟨h0, hs⟩ m hm; cases m with
            | zero => simpa using h0
            | succ m => rw [Function.iterate_succ_apply]; exact hs m (Nat.succ_le_succ_iff.mp hm)
        rw [heq]; exact hcont_dom.preimage_isClosed_of_isClosed hclosed_dom ih
    have heq_KP : K_P = ⋂ k : ℕ, ⋂ m ≤ k, ((conversePsi g)^[m]) ⁻¹'
        (⋃ j, Icc (converseLeft g j) (converseRight g j)) := by
      ext x; simp only [K_P, Set.mem_ofPred_eq, mem_iInter, mem_preimage]
      exact ⟨fun h _ m _ ↦ h m, fun h k ↦ h k k le_rfl⟩
    rw [heq_KP]; exact isClosed_iInter hind
  have hK_comp : IsCompact K_P :=
    hcomp_dom.of_isClosed_subset hK_closed fun x hx ↦ by simpa [K_P] using hx 0
  have hK_ne : K_P.Nonempty := by
    obtain ⟨N, hN1, hmix⟩ := hB
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    obtain ⟨w₀, -, -⟩ := hmix N le_rfl a₀ a₀
    let e₀ : B := ⟨(w₀ ⟨0, Nat.succ_pos N⟩, w₀ ⟨1, Nat.succ_lt_succ hN1⟩),
      by simpa [Fin.val_castSucc, Fin.val_succ] using w₀.step_mem ⟨0, hN1⟩⟩
    obtain ⟨w, hw0, hwn⟩ := hmix N le_rfl e₀.1.2 e₀.1.1
    let cyc : ℕ → Fin B.card := fun k ↦
      if hk0 : k % (N + 1) = 0 then (converseEquiv B).symm e₀
      else (converseEquiv B).symm ⟨(w ⟨k % (N + 1) - 1, by
            have := Nat.mod_lt k (by omega : 0 < N + 1); omega⟩,
          w ⟨k % (N + 1), Nat.mod_lt k (by omega : 0 < N + 1)⟩),
        by
          have hstep := w.step_mem ⟨k % (N + 1) - 1, by
            have := Nat.mod_lt k (by omega : 0 < N + 1); omega⟩
          simpa [Fin.val_castSucc, Fin.val_succ,
            show k % (N + 1) - 1 + 1 = k % (N + 1) by omega] using hstep⟩
    have hcyc : ∀ k, (converseEquiv B (cyc k)).1.2 =
        (converseEquiv B (cyc (k + 1))).1.1 := by
      intro k; by_cases h0 : k % (N + 1) = 0
      · have hlt : 1 < N + 1 := by omega
        have h1 : (k + 1) % (N + 1) = 1 := by
          rw [Nat.add_mod, h0, zero_add, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        have h1ne : (1 : ℕ) ≠ 0 := one_ne_zero
        simp only [cyc, h0, h1, h1ne, dite_true, dite_false, Equiv.apply_symm_apply]
        change e₀.1.2 = w ⟨1 - 1, by omega⟩
        have h0_eq : (⟨1 - 1, by omega⟩ : Fin (N + 1)) = 0 := rfl
        rw [h0_eq]; simpa [AdmissibleWord.head_def] using hw0.symm
      · have hmod : k % (N + 1) < N + 1 := Nat.mod_lt k (by omega)
        by_cases hlast : k % (N + 1) = N
        · have h1 : (k + 1) % (N + 1) = 0 := by
            rw [Nat.add_mod, hlast]; simp
          simp only [cyc, h0, h1, dite_false, dite_true, Equiv.apply_symm_apply]
          change w ⟨k % (N + 1), hmod⟩ = e₀.1.1
          have hfin' : (⟨k % (N + 1), hmod⟩ : Fin (N + 1)) = Fin.last N := by
            ext; simp [hlast]
          rw [hfin']; simpa [AdmissibleWord.last_def] using hwn
        · have h1 : (k + 1) % (N + 1) = k % (N + 1) + 1 := by
            have hlt1 : 1 < N + 1 := by omega
            have hlt2 : k % (N + 1) + 1 < N + 1 := by omega
            rw [Nat.add_mod, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
          have h1ne : (k + 1) % (N + 1) ≠ 0 := by omega
          simp only [cyc, h0, h1ne, dite_false, Equiv.apply_symm_apply]
          change w ⟨k % (N + 1), hmod⟩ = w ⟨(k + 1) % (N + 1) - 1, _⟩
          congr 1; ext; dsimp; omega
    obtain ⟨x, hxk⟩ := exists_orbit_of_seq g cyc hcyc
    exact ⟨x, fun k ↦ mem_iUnion.mpr ⟨cyc k, hxk k⟩⟩
  have hK_preperfect : Preperfect K_P := by
    rw [preperfect_iff_nhds]; intro x hx U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨aMax, e₁, e₂, he_ne, he1_fst, he2_fst⟩ :=
      exists_two_outgoing_at_maxBaseLength g hcov
    obtain ⟨N, hN1, hmix⟩ := hB
    have htend : Tendsto (fun n : ℕ ↦ g.contractionRate ^ n * g.maxBaseLength) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one g.contractionRate_pos.le
        g.contractionRate_lt_one).mul_const g.maxBaseLength
    obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    obtain ⟨seqX, hcompX, hmemX⟩ := (orbit_iff_seq g hcov x).mp hx
    obtain ⟨w_to, hw_to_head, hw_to_last⟩ := hmix N le_rfl (converseEquiv B (seqX M)).1.2 aMax
    obtain ⟨w_l1, hw_l1_head, hw_l1_last⟩ := hmix N le_rfl e₁.1.2 aMax
    obtain ⟨w_l2, hw_l2_head, hw_l2_last⟩ := hmix N le_rfl e₂.1.2 aMax
    let mkSeq : B → AdmissibleWord B N → ℕ → Fin B.card := fun e_br w_back k ↦
      if hkM : k ≤ M then seqX k
      else if hkMN : k ≤ M + N then
        (converseEquiv B).symm ⟨(w_to ⟨k - (M + 1), by omega⟩, w_to ⟨k - M, by omega⟩),
          by
            have hstep := w_to.step_mem ⟨k - (M + 1), by omega⟩
            simpa [Fin.val_castSucc, Fin.val_succ, show k - (M + 1) + 1 = k - M by omega]
              using hstep⟩
      else if k = M + N + 1 then (converseEquiv B).symm e_br
      else
        let r := (k - (M + N + 2)) % (N + 1)
        if hr : r = N then (converseEquiv B).symm e_br
        else (converseEquiv B).symm ⟨(w_back ⟨r, by
              have hrm := Nat.mod_lt (k - (M + N + 2)) (by omega : 0 < N + 1); omega⟩,
            w_back ⟨r + 1, by
              have hrm := Nat.mod_lt (k - (M + N + 2)) (by omega : 0 < N + 1); omega⟩),
          by
            have hstep := w_back.step_mem ⟨r, by
              have hrm := Nat.mod_lt (k - (M + N + 2)) (by omega : 0 < N + 1); omega⟩
            simpa [Fin.val_castSucc, Fin.val_succ] using hstep⟩
    have hmkComp : ∀ e_br w_back, e_br.1.1 = aMax → w_back.head = e_br.1.2 →
        w_back.last = aMax → ∀ k, (converseEquiv B (mkSeq e_br w_back k)).1.2 =
          (converseEquiv B (mkSeq e_br w_back (k + 1))).1.1 := by
      intro e_br w_back he_fst hwb_h hwb_l k
      by_cases hkM : k < M
      · have h1 : k ≤ M := hkM.le; have h2 : k + 1 ≤ M := hkM
        simp only [mkSeq, h1, h2, dite_true]; exact hcompX k
      · by_cases hkMeq : k = M
        · rw [hkMeq]
          simp only [mkSeq, le_rfl, show ¬ M + 1 ≤ M by omega, show M + 1 ≤ M + N by omega,
            dite_true, dite_false, Equiv.apply_symm_apply]
          simpa [AdmissibleWord.head_def] using hw_to_head.symm
        · by_cases hkMN : k < M + N
          · simp only [mkSeq, show ¬ k ≤ M by omega, show k ≤ M + N by omega,
              show ¬ k + 1 ≤ M by omega, show k + 1 ≤ M + N by omega,
              dite_true, dite_false, Equiv.apply_symm_apply]
            congr 1; ext; dsimp; omega
          · by_cases hkMNeq : k = M + N
            · rw [hkMNeq]
              simp only [mkSeq, show ¬ M + N ≤ M by omega, le_rfl,
                show ¬ M + N + 1 ≤ M by omega, show ¬ M + N + 1 ≤ M + N by omega,
                dite_true, dite_false, ite_true, Equiv.apply_symm_apply]
              have hfin : (⟨M + N - M, by omega⟩ : Fin (N + 1)) = Fin.last N :=
                Fin.ext (by dsimp; omega)
              rw [hfin]; simpa [AdmissibleWord.last_def, he_fst] using hw_to_last
            · by_cases hkBr : k = M + N + 1
              · rw [hkBr]
                have hr0 : (M + N + 1 + 1 - (M + N + 2)) % (N + 1) = 0 := by simp
                have hrne : (0 : ℕ) ≠ N := by omega
                simp only [mkSeq, show ¬ M + N + 1 ≤ M by omega,
                  show ¬ M + N + 1 ≤ M + N by omega, show ¬ M + N + 1 + 1 ≤ M by omega,
                  show ¬ M + N + 1 + 1 ≤ M + N by omega, show M + N + 1 + 1 ≠ M + N + 1 by omega,
                  dite_false, ite_true, ite_false, hr0, hrne, Equiv.apply_symm_apply]
                simpa [AdmissibleWord.head_def] using hwb_h.symm
              · simp only [mkSeq, show ¬ k ≤ M by omega, show ¬ k ≤ M + N by omega,
                  show ¬ k + 1 ≤ M by omega, show ¬ k + 1 ≤ M + N by omega,
                  show k + 1 ≠ M + N + 1 by omega, hkBr, dite_false, ite_false]
                have hsub1 : k + 1 - (M + N + 2) = (k - (M + N + 2)) + 1 := by omega
                simp only [hsub1]
                by_cases hr : (k - (M + N + 2)) % (N + 1) = N
                · have hr1 : ((k - (M + N + 2)) + 1) % (N + 1) = 0 := by
                    rw [Nat.add_mod, hr]; simp
                  have hrne : (0 : ℕ) ≠ N := by omega
                  simp only [hr, hr1, hrne, dite_true, dite_false, Equiv.apply_symm_apply]
                  simpa [AdmissibleWord.head_def] using hwb_h.symm
                · have hmod : (k - (M + N + 2)) % (N + 1) < N + 1 := Nat.mod_lt _ (by omega)
                  have hr1 : ((k - (M + N + 2)) + 1) % (N + 1) =
                      (k - (M + N + 2)) % (N + 1) + 1 := by
                    have hlt1 : 1 < N + 1 := by omega
                    have hlt2 : (k - (M + N + 2)) % (N + 1) + 1 < N + 1 := by omega
                    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
                  by_cases hrN : (k - (M + N + 2)) % (N + 1) + 1 = N
                  · simp only [hr, hr1, hrN, dite_true, dite_false, Equiv.apply_symm_apply, he_fst]
                    have hfin : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
                    change w_back ⟨N, _⟩ = aMax
                    rw [hfin]; simpa [AdmissibleWord.last_def] using hwb_l
                  · simp only [hr, hr1, hrN, dite_false, Equiv.apply_symm_apply]
    obtain ⟨y₁, hy₁_k⟩ := exists_orbit_of_seq g (mkSeq e₁ w_l1)
      (hmkComp e₁ w_l1 he1_fst hw_l1_head hw_l1_last)
    obtain ⟨y₂, hy₂_k⟩ := exists_orbit_of_seq g (mkSeq e₂ w_l2)
      (hmkComp e₂ w_l2 he2_fst hw_l2_head hw_l2_last)
    have hy_ne : y₁ ≠ y₂ := fun heq ↦ by
      have h1 := hy₁_k (M + N + 1)
      have h2 := hy₂_k (M + N + 1)
      have hk1 : mkSeq e₁ w_l1 (M + N + 1) = (converseEquiv B).symm e₁ := by
        simp [mkSeq, show ¬ M + N + 1 ≤ M by omega, show ¬ M + N + 1 ≤ M + N by omega]
      have hk2 : mkSeq e₂ w_l2 (M + N + 1) = (converseEquiv B).symm e₂ := by
        simp [mkSeq, show ¬ M + N + 1 ≤ M by omega, show ¬ M + N + 1 ≤ M + N by omega]
      rw [hk1, heq] at h1; rw [hk2] at h2
      have h1' : ((conversePsi g)^[M + N + 1]) y₂ ∈ branchOpenNbhd g e₁ := by
        have := converseIcc_subset_nbhd g ((converseEquiv B).symm e₁) h1
        rwa [(converseEquiv B).apply_symm_apply] at this
      have h2' : ((conversePsi g)^[M + N + 1]) y₂ ∈ branchOpenNbhd g e₂ := by
        have := converseIcc_subset_nbhd g ((converseEquiv B).symm e₂) h2
        rwa [(converseEquiv B).apply_symm_apply] at this
      exact Set.disjoint_left.mp (disjoint_branchOpenNbhd g he_ne) h1' h2'
    have hclose : ∀ y, (∀ k ≤ M, ((conversePsi g)^[k]) y ∈
          Icc (converseLeft g (seqX k)) (converseRight g (seqX k))) →
        dist y x < ε := fun y hy_agree ↦ by
      have hx_wM := mem_wordInterval_seqWord g seqX hcompX M 0 x
        fun k _ ↦ by simpa using hmemX k
      have hy_wM := mem_wordInterval_seqWord g seqX hcompX M 0 y
        fun k hk ↦ by simpa using hy_agree k hk
      rw [g.wordInterval_eq_Icc, Function.iterate_zero, id_eq] at hx_wM hy_wM
      have hdiam : |y - x| ≤ g.wordLength (seqWord (converseEquiv B) seqX hcompX 0 M) := by
        rw [TypeSigmaExpandingMap.wordLength_def]
        exact abs_sub_le_iff.mpr ⟨by linarith [hy_wM.2, hx_wM.1],
          by linarith [hx_wM.2, hy_wM.1]⟩
      have hlen_le : g.wordLength (seqWord (converseEquiv B) seqX hcompX 0 M) ≤
          g.contractionRate ^ M * g.maxBaseLength := by
        have hpow : g.contractionRate ^ (M + 1) ≤ g.contractionRate ^ M :=
          pow_le_pow_of_le_one g.contractionRate_pos.le g.contractionRate_lt_one.le
            (Nat.le_succ M)
        exact (g.wordLength_le_geometric _).trans
          (mul_le_mul_of_nonneg_right hpow g.maxBaseLength_pos.le)
      rw [Real.dist_eq]; exact (hdiam.trans hlen_le).trans_lt hM
    have hy1K : y₁ ∈ K_P := fun k ↦ mem_iUnion.mpr ⟨mkSeq e₁ w_l1 k, hy₁_k k⟩
    have hy2K : y₂ ∈ K_P := fun k ↦ mem_iUnion.mpr ⟨mkSeq e₂ w_l2 k, hy₂_k k⟩
    have hy1_ag : ∀ k ≤ M, ((conversePsi g)^[k]) y₁ ∈
        Icc (converseLeft g (seqX k)) (converseRight g (seqX k)) :=
      fun k hk ↦ by simpa [mkSeq, hk] using hy₁_k k
    have hy2_ag : ∀ k ≤ M, ((conversePsi g)^[k]) y₂ ∈
        Icc (converseLeft g (seqX k)) (converseRight g (seqX k)) :=
      fun k hk ↦ by simpa [mkSeq, hk] using hy₂_k k
    rcases ne_or_eq y₁ x with h1 | h1
    · exact ⟨y₁, ⟨hball (hclose y₁ hy1_ag), hy1K⟩, h1⟩
    · exact ⟨y₂, ⟨hball (hclose y₂ hy2_ag), hy2K⟩, fun h2 ↦ hy_ne (h1.trans h2.symm)⟩
  have hK_tdis : IsTotallyDisconnected K_P := by
    intro S hSK hS x hx y hy
    by_contra hne
    have hxy_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have htend : Tendsto (fun n : ℕ ↦ g.contractionRate ^ n * g.maxBaseLength) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one g.contractionRate_pos.le
        g.contractionRate_lt_one).mul_const g.maxBaseLength
    obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (half_pos hxy_pos))).exists
    obtain ⟨seqX, hcompX, hmemX⟩ := (orbit_iff_seq g hcov x).mp (hSK hx)
    obtain ⟨seqY, _, hmemY⟩ := (orbit_iff_seq g hcov y).mp (hSK hy)
    have hdiff : ∃ k ≤ M, seqX k ≠ seqY k := by
      by_contra hall; push Not at hall
      have hx_wM := mem_wordInterval_seqWord g seqX hcompX M 0 x
        fun k _ ↦ by simpa using hmemX k
      have hy_wM := mem_wordInterval_seqWord g seqX hcompX M 0 y fun k hk ↦ by
        simp only [zero_add] at hk ⊢; rw [hall k hk]; exact hmemY k
      rw [g.wordInterval_eq_Icc, Function.iterate_zero, id_eq] at hx_wM hy_wM
      have hdiam : |x - y| ≤ g.wordLength (seqWord (converseEquiv B) seqX hcompX 0 M) := by
        rw [TypeSigmaExpandingMap.wordLength_def]
        exact abs_sub_le_iff.mpr ⟨by linarith [hx_wM.2, hy_wM.1],
          by linarith [hy_wM.2, hx_wM.1]⟩
      have hlen_le : g.wordLength (seqWord (converseEquiv B) seqX hcompX 0 M) ≤
          g.contractionRate ^ M * g.maxBaseLength := by
        have hpow : g.contractionRate ^ (M + 1) ≤ g.contractionRate ^ M :=
          pow_le_pow_of_le_one g.contractionRate_pos.le g.contractionRate_lt_one.le
            (Nat.le_succ M)
        exact (g.wordLength_le_geometric _).trans
          (mul_le_mul_of_nonneg_right hpow g.maxBaseLength_pos.le)
      linarith [hM, hdiam.trans hlen_le]
    obtain ⟨k, _, hkne⟩ := hdiff
    let U1 : Set ℝ := ((conversePsi g)^[k]) ⁻¹' branchOpenNbhd g (converseEquiv B (seqX k))
    let U2 : Set ℝ := ((conversePsi g)^[k]) ⁻¹'
      (⋃ j ≠ seqX k, branchOpenNbhd g (converseEquiv B j))
    have hiter_cont : ∀ d : ℕ, ContinuousOn ((conversePsi g)^[d]) K_P := fun d ↦ by
      induction d with
      | zero => exact continuousOn_id
      | succ d ih =>
        rw [Function.iterate_succ']; refine hcont_dom.comp ih fun z hz ↦ ?_
        exact (hz d : _)
    have hS_sub : S ⊆ (U1 ∩ K_P) ∪ (U2 ∩ K_P) := fun z hz ↦ by
      obtain ⟨j, hzj⟩ := mem_iUnion.mp (hSK hz k)
      by_cases hj : j = seqX k
      · left; exact ⟨by subst hj; exact converseIcc_subset_nbhd g _ hzj, hSK hz⟩
      · right; exact ⟨mem_iUnion₂.mpr ⟨j, hj, converseIcc_subset_nbhd g _ hzj⟩, hSK hz⟩
    have hdisj_U : Disjoint (U1 ∩ K_P) (U2 ∩ K_P) := Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz2.1
      exact Set.disjoint_left.mp
        (disjoint_branchOpenNbhd g fun h ↦ hj ((converseEquiv B).injective h).symm) hz1.1 hzj
    have hcont_k : Continuous (K_P.domRestrict ((conversePsi g)^[k])) :=
      continuousOn_iff_continuous_domRestrict.mp (hiter_cont k)
    obtain ⟨V₁, hV₁, hV₁_eq⟩ := isOpen_induced_iff.mp
      ((isOpen_branchOpenNbhd g (converseEquiv B (seqX k))).preimage hcont_k)
    have hO2 : IsOpen (⋃ j ≠ seqX k, branchOpenNbhd g (converseEquiv B j)) :=
      isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_branchOpenNbhd g (converseEquiv B j)
    obtain ⟨V₂, hV₂, hV₂_eq⟩ := isOpen_induced_iff.mp (hO2.preimage hcont_k)
    have hV₁K : U1 ∩ K_P = V₁ ∩ K_P := by
      ext z; constructor
      · rintro ⟨hz1, hzK⟩
        have hz_sub : (⟨z, hzK⟩ : K_P) ∈ ((↑) : K_P → ℝ) ⁻¹' V₁ := by rw [hV₁_eq]; exact hz1
        exact ⟨hz_sub, hzK⟩
      · rintro ⟨hzW, hzK⟩
        have hz_sub : (⟨z, hzK⟩ : K_P) ∈ ((↑) : K_P → ℝ) ⁻¹' V₁ := hzW
        rw [hV₁_eq] at hz_sub; exact ⟨hz_sub, hzK⟩
    have hV₂K : U2 ∩ K_P = V₂ ∩ K_P := by
      ext z; constructor
      · rintro ⟨hz2, hzK⟩
        have hz_sub : (⟨z, hzK⟩ : K_P) ∈ ((↑) : K_P → ℝ) ⁻¹' V₂ := by rw [hV₂_eq]; exact hz2
        exact ⟨hz_sub, hzK⟩
      · rintro ⟨hzW, hzK⟩
        have hz_sub : (⟨z, hzK⟩ : K_P) ∈ ((↑) : K_P → ℝ) ⁻¹' V₂ := hzW
        rw [hV₂_eq] at hz_sub; exact ⟨hz_sub, hzK⟩
    have hS_cov : S ⊆ V₁ ∪ V₂ := fun z hz ↦ (hS_sub hz).elim
      (fun h ↦ Or.inl (by rw [hV₁K] at h; exact h.1))
      (fun h ↦ Or.inr (by rw [hV₂K] at h; exact h.1))
    have hxV1 : x ∈ S ∩ V₁ := by
      have hxU : x ∈ U1 ∩ K_P := ⟨converseIcc_subset_nbhd g (seqX k) (hmemX k), hSK hx⟩
      rw [hV₁K] at hxU; exact ⟨hx, hxU.1⟩
    have hyV2 : y ∈ S ∩ V₂ := by
      have hyU : y ∈ U2 ∩ K_P :=
        ⟨mem_iUnion₂.mpr ⟨seqY k, hkne.symm, converseIcc_subset_nbhd g (seqY k) (hmemY k)⟩,
          hSK hy⟩
      rw [hV₂K] at hyU; exact ⟨hy, hyU.1⟩
    obtain ⟨z, hzS, hz1, hz2⟩ := hS V₁ V₂ hV₁ hV₂ hS_cov ⟨x, hxV1⟩ ⟨y, hyV2⟩
    exact Set.disjoint_left.mp hdisj_U (by rw [hV₁K]; exact ⟨hz1, hSK hzS⟩)
      (by rw [hV₂K]; exact ⟨hz2, hSK hzS⟩)
  exact ⟨hK_ne, hK_comp, ⟨hK_closed, hK_preperfect⟩, hK_tdis⟩

/-- Converse realization (`H.tex` line 205): any mixing full-interval `TypeSigmaExpandingMap B`
over a nonempty finite alphabet `A` yields a `RegularCantorPresentation B.card` whose Markov
intervals are the disjointly embedded subintervals `{I(a, b) | (a, b) ∈ B}`. -/
noncomputable def TypeSigmaExpandingMap.toRegularCantorPresentation [Nonempty A]
    (g : TypeSigmaExpandingMap B) (hB : IsMixingSFT B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e)) :
    RegularCantorPresentation B.card where
  leftEnd := converseLeft g
  rightEnd := converseRight g
  lt_end := fun i ↦ by
    rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B i)]
  pairwise_disjoint := fun i j hij ↦
    (disjoint_branchOpenNbhd g fun h ↦ hij ((converseEquiv B).injective h)).mono
      (converseIcc_subset_nbhd g i) (converseIcc_subset_nbhd g j)
  domainNbhd := ⋃ i : Fin B.card, branchOpenNbhd g (converseEquiv B i)
  isOpen_domainNbhd := isOpen_iUnion fun i ↦ isOpen_branchOpenNbhd g (converseEquiv B i)
  markov_subset_domainNbhd := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, converseIcc_subset_nbhd g i hxi⟩
  expandingMap := conversePsi g
  holderExp := g.holderExp
  holderExp_pos := g.holderExp_pos
  holderConst := g.holderConst
  contDiffOn_nbhd := by
    refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    refine ⟨branchOpenNbhd g (converseEquiv B i), isOpen_branchOpenNbhd g (converseEquiv B i),
      hxi, ?_⟩
    have hcomp : ContDiffOn ℝ 1 (fun z ↦ g.branch (converseEquiv B i)
          (z - converseOffset g (converseEquiv B i).1.1) +
          converseOffset g (converseEquiv B i).1.2)
        ((⋃ j : Fin B.card, branchOpenNbhd g (converseEquiv B j)) ∩
          branchOpenNbhd g (converseEquiv B i)) := by
      refine ContDiffOn.add ((g.contDiffOn_branch (converseEquiv B i)).comp
        (ContDiff.sub contDiff_id contDiff_const).contDiffOn fun z hz ↦ hz.2.2)
        contDiffOn_const
    exact hcomp.congr fun z hz ↦ conversePsi_eq g i hz.2
  holderOn_deriv := fun i x hx y hy ↦ by
    have hderiv : ∀ z ∈ Icc (converseLeft g i) (converseRight g i),
        deriv (conversePsi g) z =
          deriv (g.branch (converseEquiv B i))
            (z - converseOffset g (converseEquiv B i).1.1) := by
      intro z hz
      have hev : conversePsi g =ᶠ[𝓝 z] fun w ↦
          g.branch (converseEquiv B i) (w - converseOffset g (converseEquiv B i).1.1) +
            converseOffset g (converseEquiv B i).1.2 := by
        filter_upwards [(isOpen_branchOpenNbhd g (converseEquiv B i)).mem_nhds
          (converseIcc_subset_nbhd g i hz)] with w hw
        exact conversePsi_eq g i hw
      rw [hev.deriv_eq, deriv_add_const, deriv_comp_sub_const]
    rw [hderiv x hx, hderiv y hy]
    have hx' : x - converseOffset g (converseEquiv B i).1.1 ∈
        g.subInterval (converseEquiv B i) :=
      ⟨by rw [converseLeft_def] at hx; linarith [hx.1],
       by rw [converseRight_def] at hx; linarith [hx.2]⟩
    have hy' : y - converseOffset g (converseEquiv B i).1.1 ∈
        g.subInterval (converseEquiv B i) :=
      ⟨by rw [converseLeft_def] at hy; linarith [hy.1],
       by rw [converseRight_def] at hy; linarith [hy.2]⟩
    have hed : edist (x - converseOffset g (converseEquiv B i).1.1)
        (y - converseOffset g (converseEquiv B i).1.1) = edist x y := by
      simp [edist_dist, Real.dist_eq]
    simpa [hed] using (g.holderOn_deriv (converseEquiv B i)).edist_le hx' hy'
  one_lt_abs_deriv := fun i x hx ↦ by
    have hev : conversePsi g =ᶠ[𝓝 x] fun w ↦
        g.branch (converseEquiv B i) (w - converseOffset g (converseEquiv B i).1.1) +
          converseOffset g (converseEquiv B i).1.2 := by
      filter_upwards [(isOpen_branchOpenNbhd g (converseEquiv B i)).mem_nhds
        (converseIcc_subset_nbhd g i hx)] with w hw
      exact conversePsi_eq g i hw
    rw [hev.deriv_eq, deriv_add_const, deriv_comp_sub_const]
    exact g.one_lt_abs_deriv (converseEquiv B i)
      (x - converseOffset g (converseEquiv B i).1.1)
      ⟨by rw [converseLeft_def] at hx; linarith [hx.1],
       by rw [converseRight_def] at hx; linarith [hx.2]⟩
  image_eq_convexHull := fun i ↦ by
    let S : Finset (Fin B.card) :=
      Finset.univ.filter fun j ↦ (converseEquiv B j).1.1 = (converseEquiv B i).1.2
    have hSne : S.Nonempty := by
      obtain ⟨N, hN1, hmix⟩ := hB
      obtain ⟨w, hw0, -⟩ := hmix N le_rfl (converseEquiv B i).1.2 (converseEquiv B i).1.2
      let e0 : B := ⟨(w 0, w ⟨1, Nat.succ_lt_succ hN1⟩), by
        simpa [Fin.val_castSucc, Fin.val_succ] using w.step_mem ⟨0, hN1⟩⟩
      refine ⟨(converseEquiv B).symm e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [(converseEquiv B).apply_symm_apply]; simpa [AdmissibleWord.head_def] using hw0
    refine ⟨S, hSne, ?_⟩
    rw [conversePsi_image_Icc g hcov i]
    congr 1; ext y; simp [S]
  boundary_mem := fun i ↦ by
    have hend : ∀ j : Fin B.card,
        conversePsi g (converseLeft g j) ∈
          {y | ∃ l : Fin B.card, y = converseLeft g l ∨ y = converseRight g l} ∧
        conversePsi g (converseRight g j) ∈
          {y | ∃ l : Fin B.card, y = converseLeft g l ∨ y = converseRight g l} := by
      intro j
      have hle : converseLeft g j ≤ converseRight g j := by
        rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B j)]
      have hL_in : converseLeft g j ∈ Icc (converseLeft g j) (converseRight g j) :=
        left_mem_Icc.mpr hle
      have hR_in : converseRight g j ∈ Icc (converseLeft g j) (converseRight g j) :=
        right_mem_Icc.mpr hle
      let S : Finset (Fin B.card) :=
        Finset.univ.filter fun l ↦ (converseEquiv B l).1.1 = (converseEquiv B j).1.2
      have hSne : S.Nonempty := by
        obtain ⟨N, hN1, hmix⟩ := hB
        obtain ⟨w, hw0, -⟩ := hmix N le_rfl (converseEquiv B j).1.2 (converseEquiv B j).1.2
        let e0 : B := ⟨(w 0, w ⟨1, Nat.succ_lt_succ hN1⟩), by
          simpa [Fin.val_castSucc, Fin.val_succ] using w.step_mem ⟨0, hN1⟩⟩
        refine ⟨(converseEquiv B).symm e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [(converseEquiv B).apply_symm_apply]; simpa [AdmissibleWord.head_def] using hw0
      have himg_eq : conversePsi g '' Icc (converseLeft g j) (converseRight g j) =
          Icc (S.inf' hSne (converseLeft g)) (S.sup' hSne (converseRight g)) := by
        rw [conversePsi_image_Icc g hcov j]
        refine le_antisymm (convexHull_min (iUnion₂_subset fun l hl ↦ ?_) (convex_Icc _ _)) ?_
        · have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
          exact Icc_subset_Icc (Finset.inf'_le (converseLeft g) hlS)
            (Finset.le_sup' (converseRight g) hlS)
        · obtain ⟨l₁, hl₁, hl₁_eq⟩ := Finset.exists_mem_eq_inf' hSne (converseLeft g)
          obtain ⟨l₂, hl₂, hl₂_eq⟩ := Finset.exists_mem_eq_sup' hSne (converseRight g)
          have hl12 : S.inf' hSne (converseLeft g) ≤ S.sup' hSne (converseRight g) := by
            have h1 := Finset.inf'_le (converseLeft g) hl₁
            have h2 := Finset.le_sup' (converseRight g) hl₁
            have hlt : converseLeft g l₁ < converseRight g l₁ := by
              rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B l₁)]
            linarith
          rw [← segment_eq_Icc hl12]
          refine (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨l₁, (Finset.mem_filter.mp hl₁).2, ?_⟩))
            (subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨l₂, (Finset.mem_filter.mp hl₂).2, ?_⟩))
          · rw [hl₁_eq]; exact left_mem_Icc.mpr (by
              rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B l₁)])
          · rw [hl₂_eq]; exact right_mem_Icc.mpr (by
              rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B l₂)])
      have hends : ∀ x ∈ Icc (converseLeft g j) (converseRight g j),
          (x = converseLeft g j ∨ x = converseRight g j) →
          conversePsi g x = S.inf' hSne (converseLeft g) ∨
            conversePsi g x = S.sup' hSne (converseRight g) := by
        intro x _ hLR
        have hcont : ContinuousOn (conversePsi g)
            (Icc (converseLeft g j) (converseRight g j)) :=
          ((g.contDiffOn_branch (converseEquiv B j)).continuousOn.comp
            (continuous_id.sub continuous_const).continuousOn
            fun z hz ↦ (converseIcc_subset_nbhd g j hz).2).add continuousOn_const |>.congr
            fun z hz ↦ conversePsi_eq g j (converseIcc_subset_nbhd g j hz)
        have hmono_or_anti : StrictMonoOn (conversePsi g)
              (Icc (converseLeft g j) (converseRight g j)) ∨
            StrictAntiOn (conversePsi g) (Icc (converseLeft g j) (converseRight g j)) := by
          rcases g.strictMonoOn_or_strictAntiOn_branch (converseEquiv B j) with hm | ha
          · left; intro u hu v hv huv
            rw [conversePsi_eq g j (converseIcc_subset_nbhd g j hu),
              conversePsi_eq g j (converseIcc_subset_nbhd g j hv)]
            rw [converseLeft_def, converseRight_def] at hu hv
            have hm' := hm
              (show u - converseOffset g (converseEquiv B j).1.1 ∈
                  g.subInterval (converseEquiv B j) from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
              (show v - converseOffset g (converseEquiv B j).1.1 ∈
                  g.subInterval (converseEquiv B j) from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
              (by linarith)
            linarith
          · right; intro u hu v hv huv
            rw [conversePsi_eq g j (converseIcc_subset_nbhd g j hu),
              conversePsi_eq g j (converseIcc_subset_nbhd g j hv)]
            rw [converseLeft_def, converseRight_def] at hu hv
            have ha' := ha
              (show u - converseOffset g (converseEquiv B j).1.1 ∈
                  g.subInterval (converseEquiv B j) from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
              (show v - converseOffset g (converseEquiv B j).1.1 ∈
                  g.subInterval (converseEquiv B j) from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
              (by linarith)
            linarith
        have hlt_j : converseLeft g j < converseRight g j := by
          rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B j)]
        rcases hmono_or_anti with hm | ha
        · have himg2 := hcont.image_Icc_of_monotoneOn hle hm.monotoneOn
          rw [himg2] at himg_eq
          rcases (Icc_eq_Icc_iff (hm hL_in hR_in hlt_j).le).mp himg_eq with ⟨h1, h2⟩
          exact hLR.elim (fun h ↦ Or.inl (h ▸ h1)) (fun h ↦ Or.inr (h ▸ h2))
        · have himg2 := hcont.image_Icc_of_antitoneOn hle ha.antitoneOn
          rw [himg2] at himg_eq
          rcases (Icc_eq_Icc_iff (ha hL_in hR_in hlt_j).le).mp himg_eq with ⟨h1, h2⟩
          exact hLR.elim (fun h ↦ Or.inr (h ▸ h2)) (fun h ↦ Or.inl (h ▸ h1))
      obtain ⟨l₁, _, hl₁_eq⟩ := Finset.exists_mem_eq_inf' hSne (converseLeft g)
      obtain ⟨l₂, _, hl₂_eq⟩ := Finset.exists_mem_eq_sup' hSne (converseRight g)
      refine ⟨?_, ?_⟩
      · rcases hends _ hL_in (Or.inl rfl) with h | h
        · exact ⟨l₁, Or.inl (h.trans hl₁_eq)⟩
        · exact ⟨l₂, Or.inr (h.trans hl₂_eq)⟩
      · rcases hends _ hR_in (Or.inr rfl) with h | h
        · exact ⟨l₁, Or.inl (h.trans hl₁_eq)⟩
        · exact ⟨l₂, Or.inr (h.trans hl₂_eq)⟩
    have hstep_end : ∀ k : ℕ, ∀ y : ℝ,
        (∃ l : Fin B.card, y = converseLeft g l ∨ y = converseRight g l) →
        ∃ l : Fin B.card, ((conversePsi g)^[k]) y = converseLeft g l ∨
          ((conversePsi g)^[k]) y = converseRight g l := by
      intro k; induction k with
      | zero => intro y hy; exact hy
      | succ k ih =>
        intro y hy; rw [Function.iterate_succ_apply']
        obtain ⟨l, hl⟩ := ih y hy
        exact hl.elim (fun h ↦ h ▸ (hend l).1) (fun h ↦ h ▸ (hend l).2)
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨l, hl⟩ := hstep_end k (converseLeft g i) ⟨i, Or.inl rfl⟩
      exact mem_iUnion.mpr ⟨l, hl.elim
        (fun h ↦ by
          rw [h]
          exact left_mem_Icc.mpr (by
            rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B l)]))
        (fun h ↦ by
          rw [h]
          exact right_mem_Icc.mpr (by
            rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B l)]))⟩
    · obtain ⟨l, hl⟩ := hstep_end k (converseRight g i) ⟨i, Or.inr rfl⟩
      exact mem_iUnion.mpr ⟨l, hl.elim
        (fun h ↦ by
          rw [h]
          exact left_mem_Icc.mpr (by
            rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B l)]))
        (fun h ↦ by
          rw [h]
          exact right_mem_Icc.mpr (by
            rw [converseLeft_def, converseRight_def]; linarith [g.lt_sub (converseEquiv B l)]))⟩
  mixing := by
    obtain ⟨N, _, hmix⟩ := hB
    refine ⟨N + 1, fun n hn i ↦ ?_⟩
    ext y; simp only [mem_image, mem_inter_iff]
    constructor
    · rintro ⟨x, ⟨hxK, _⟩, rfl⟩ k
      simpa [← Function.iterate_add_apply] using hxK (k + n)
    · intro hyK
      obtain ⟨seqY, _, hmemY⟩ := (orbit_iff_seq g hcov y).mp hyK
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_of_le' (by omega)
      have hmN : N ≤ m := by omega
      obtain ⟨w_mid, hw_head, hw_last⟩ :=
        hmix m hmN (converseEquiv B i).1.2 (converseEquiv B (seqY 0)).1.1
      let w_full : AdmissibleWord B (m + 1) :=
        { toFun := fun k ↦
            if hk : k.1 = 0 then (converseEquiv B i).1.1 else w_mid ⟨k.1 - 1, by omega⟩
          step_mem := fun k ↦ by
            rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
            · simp only [Fin.val_castSucc, Fin.val_succ, hk0, dite_true,
                show (0 : ℕ) + 1 ≠ 0 by omega, dite_false, Nat.add_sub_cancel]
              change ((converseEquiv B i).1.1, w_mid ⟨0, by omega⟩) ∈ B
              have hw0 : w_mid ⟨0, by omega⟩ = (converseEquiv B i).1.2 := hw_head
              rw [hw0]; exact (converseEquiv B i).2
            · have hk1 : k.1 ≠ 0 := hkpos.ne'
              change ((if hk : (k.castSucc : ℕ) = 0 then (converseEquiv B i).1.1
                else w_mid ⟨(k.castSucc : ℕ) - 1, by
                  have := k.isLt; simp only [Fin.val_castSucc]; omega⟩),
                w_mid ⟨(k.succ : ℕ) - 1, by
                  have := k.isLt; simp only [Fin.val_succ]; omega⟩) ∈ B
              simp only [Fin.val_castSucc, Fin.val_succ, hk1, dite_false, Nat.add_sub_cancel]
              have hst := w_mid.step_mem ⟨k.1 - 1, by omega⟩
              simpa [Fin.val_castSucc, Fin.val_succ, show k.1 - 1 + 1 = k.1 by omega] using hst }
      let t0 := y - converseOffset g (converseEquiv B (seqY 0)).1.1
      have ht0 : t0 ∈ g.baseInterval w_full.last := by
        have hlast : w_full.last = (converseEquiv B (seqY 0)).1.1 := by
          change w_mid ⟨m + 1 - 1, by omega⟩ = _
          have hfin : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (Nat.add_sub_cancel m 1)
          rw [hfin]; simpa [AdmissibleWord.last_def] using hw_last
        rw [hlast]
        have h0 := hmemY 0
        simp only [Function.iterate_zero, id_eq] at h0
        rw [converseLeft_def, converseRight_def] at h0
        exact g.sub_subset_base _ ⟨by linarith [h0.1], by linarith [h0.2]⟩
      let x := g.wordInvBranch w_full t0 + converseOffset g (converseEquiv B i).1.1
      obtain ⟨hx_pre, hx_end⟩ := wordInvBranch_conversePsi g (m + 1) w_full t0 ht0
      have hx_end_y : ((conversePsi g)^[m + 1]) x = y := by
        have hlast : w_full.last = (converseEquiv B (seqY 0)).1.1 := by
          change w_mid ⟨m + 1 - 1, by omega⟩ = _
          have hfin : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (Nat.add_sub_cancel m 1)
          rw [hfin]; simpa [AdmissibleWord.last_def] using hw_last
        have hx_eq : x = g.wordInvBranch w_full t0 + converseOffset g w_full.head := rfl
        rw [hx_eq, hx_end, hlast]; dsimp [t0]; ring
      refine ⟨x, ⟨fun k ↦ ?_, ?_⟩, hx_end_y⟩
      · by_cases hk : k < m + 1
        · exact hx_pre k hk
        · obtain ⟨d, hd⟩ : ∃ d, k = d + (m + 1) := ⟨k - (m + 1), by omega⟩
          rw [hd, Function.iterate_add_apply, hx_end_y]; exact hyK d
      · have he_eq : (⟨(w_full 0, w_full 1), w_full.step_mem 0⟩ : B) = converseEquiv B i := by
          ext
          · simp [w_full]
          · change w_mid ⟨0, by omega⟩ = (converseEquiv B i).1.2; exact hw_head
        have htail_m : g.wordInvBranch w_full.tail t0 ∈
            g.baseInterval (converseEquiv B i).1.2 := by
          have h1 : w_full 1 = (converseEquiv B i).1.2 := hw_head
          have hm := g.mapsTo_wordInvBranch w_full.tail (by simpa using ht0)
          rwa [AdmissibleWord.tail_head, h1] at hm
        have hinv := g.mapsTo_invBranch (converseEquiv B i) htail_m
        have hx_inv : g.wordInvBranch w_full t0 =
            g.invBranch (converseEquiv B i) (g.wordInvBranch w_full.tail t0) := by
          rw [TypeSigmaExpandingMap.wordInvBranch_succ_apply, he_eq]
        have hx_sub : g.wordInvBranch w_full t0 ∈ g.subInterval (converseEquiv B i) :=
          hx_inv.symm ▸ hinv
        rw [TypeSigmaExpandingMap.mem_subInterval_iff] at hx_sub
        have hx_def :
            x = g.wordInvBranch w_full t0 + converseOffset g (converseEquiv B i).1.1 := rfl
        rw [converseLeft_def, converseRight_def, hx_def]
        exact ⟨by linarith [hx_sub.1], by linarith [hx_sub.2]⟩
  isCantorSet := by exact converse_isCantorSet g hB hcov

@[simp, grind =] lemma toRegularCantorPresentation_leftEnd [Nonempty A]
    (g : TypeSigmaExpandingMap B) (hB : IsMixingSFT B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e))
    (i : Fin B.card) :
    (g.toRegularCantorPresentation hB hcov).leftEnd i = converseLeft g i := rfl

@[simp, grind =] lemma toRegularCantorPresentation_rightEnd [Nonempty A]
    (g : TypeSigmaExpandingMap B) (hB : IsMixingSFT B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e))
    (i : Fin B.card) :
    (g.toRegularCantorPresentation hB hcov).rightEnd i = converseRight g i := rfl

@[simp, grind =] lemma toRegularCantorPresentation_expandingMap [Nonempty A]
    (g : TypeSigmaExpandingMap B) (hB : IsMixingSFT B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e)) :
    (g.toRegularCantorPresentation hB hcov).expandingMap = conversePsi g := rfl

@[simp, grind =] lemma toRegularCantorPresentation_markovInterval [Nonempty A]
    (g : TypeSigmaExpandingMap B) (hB : IsMixingSFT B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e))
    (i : Fin B.card) :
    (g.toRegularCantorPresentation hB hcov).markovInterval i =
      Icc (converseLeft g i) (converseRight g i) := rfl

lemma TypeSigmaExpandingMap.toRegularCantorPresentation_expandingMap_apply [Nonempty A]
    (g : TypeSigmaExpandingMap B) (hB : IsMixingSFT B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e))
    (i : Fin B.card) {x : ℝ}
    (hx : x ∈ (g.toRegularCantorPresentation hB hcov).markovInterval i) :
    (g.toRegularCantorPresentation hB hcov).expandingMap x =
      g.branch (converseEquiv B i) (x - converseOffset g (converseEquiv B i).1.1) +
        converseOffset g (converseEquiv B i).1.2 :=
  conversePsi_eq g i (converseIcc_subset_nbhd g i (by simpa using hx))

/-- `TypeSigmaExpandingMap.toRegularCantorPresentation` preserves the affine property. -/
theorem TypeSigmaExpandingMap.isAffine_toRegularCantorPresentation [Nonempty A]
    (g : TypeSigmaExpandingMap B) (hB : IsMixingSFT B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e))
    (hg : g.IsAffine) :
    (g.toRegularCantorPresentation hB hcov).IsAffine := by
  intro i
  rcases hg (converseEquiv B i) with ⟨p, q, hpq⟩
  refine ⟨p, fun x hx ↦ ?_⟩
  rw [RegularCantorPresentation.markovInterval_apply,
    toRegularCantorPresentation_leftEnd, toRegularCantorPresentation_rightEnd] at hx
  have hev : (g.toRegularCantorPresentation hB hcov).expandingMap =ᶠ[𝓝 x] fun w ↦
      g.branch (converseEquiv B i) (w - converseOffset g (converseEquiv B i).1.1) +
        converseOffset g (converseEquiv B i).1.2 := by
    filter_upwards [(isOpen_branchOpenNbhd g (converseEquiv B i)).mem_nhds
      (converseIcc_subset_nbhd g i hx)] with w hw
    exact conversePsi_eq g i hw
  have hsub : x - converseOffset g (converseEquiv B i).1.1 ∈ g.subInterval (converseEquiv B i) :=
    ⟨by rw [converseLeft_def] at hx; linarith [hx.1],
     by rw [converseRight_def] at hx; linarith [hx.2]⟩
  have hconst : deriv (g.branch (converseEquiv B i))
      (x - converseOffset g (converseEquiv B i).1.1) = p := by
    have hdw : derivWithin (g.branch (converseEquiv B i))
        (g.subInterval (converseEquiv B i)) (x - converseOffset g (converseEquiv B i).1.1) =
        deriv (g.branch (converseEquiv B i)) (x - converseOffset g (converseEquiv B i).1.1) :=
      (g.differentiableAt_branch (converseEquiv B i) hsub).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (g.lt_sub (converseEquiv B i)) _ hsub)
    have hdw_aff : derivWithin (fun t ↦ p * t + q) (g.subInterval (converseEquiv B i))
        (x - converseOffset g (converseEquiv B i).1.1) = p := by
      have hhas : HasDerivWithinAt (fun t ↦ p * t + q) p (g.subInterval (converseEquiv B i))
          (x - converseOffset g (converseEquiv B i).1.1) := by
        simpa using ((hasDerivAt_id _).const_mul p |>.add_const q).hasDerivWithinAt
      exact hhas.derivWithin (uniqueDiffOn_Icc (g.lt_sub (converseEquiv B i)) _ hsub)
    have hcongr : derivWithin (g.branch (converseEquiv B i))
        (g.subInterval (converseEquiv B i)) (x - converseOffset g (converseEquiv B i).1.1) =
        derivWithin (fun t ↦ p * t + q) (g.subInterval (converseEquiv B i))
          (x - converseOffset g (converseEquiv B i).1.1) :=
      derivWithin_congr (fun t ht ↦ hpq t ht) (hpq _ hsub)
    rw [← hdw, hcongr, hdw_aff]
  rw [hev.deriv_eq, deriv_add_const, deriv_comp_sub_const, hconst]

/-- Exact identification of `(g.toRegularCantorPresentation hB hcov).cantorSet` with
`g.cantorSet` up to the base-interval offset translation. -/
theorem TypeSigmaExpandingMap.mem_toRegularCantorPresentation_cantorSet_iff [Nonempty A]
    (g : TypeSigmaExpandingMap B) (hB : IsMixingSFT B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e)) {x : ℝ} :
    x ∈ (g.toRegularCantorPresentation hB hcov).cantorSet ↔
      ∃ i : Fin B.card, x ∈ (g.toRegularCantorPresentation hB hcov).markovInterval i ∧
        (x - converseOffset g (converseEquiv B i).1.1, (converseEquiv B i).1.1) ∈ g.cantorSet := by
  constructor
  · intro hx
    have hx' : ∀ k : ℕ, ((conversePsi g)^[k]) x ∈
        ⋃ j : Fin B.card, Icc (converseLeft g j) (converseRight g j) := fun k ↦ by
      simpa [RegularCantorPresentation.mem_cantorSet, RegularCantorPresentation.mem_markovDomain,
        RegularCantorPresentation.markovInterval_apply,
        toRegularCantorPresentation_leftEnd, toRegularCantorPresentation_rightEnd,
        toRegularCantorPresentation_expandingMap] using hx k
    obtain ⟨seq, hcomp, hmem⟩ := (orbit_iff_seq g hcov x).mp hx'
    refine ⟨seq 0, by simpa using hmem 0, fun n ↦ ?_⟩
    cases n with
    | zero =>
      refine ⟨AdmissibleWord.nil B (converseEquiv B (seq 0)).1.1, rfl, ?_⟩
      rw [TypeSigmaExpandingMap.wordInterval_zero, AdmissibleWord.head_def,
        AdmissibleWord.nil_apply]
      have h0 := hmem 0
      simp only [Function.iterate_zero, id_eq] at h0
      rw [converseLeft_def, converseRight_def] at h0
      exact g.sub_subset_base _ ⟨by linarith [h0.1], by linarith [h0.2]⟩
    | succ d =>
      exact ⟨seqWord (converseEquiv B) seq hcomp 0 d, seqWord_head (converseEquiv B) seq hcomp 0 d,
        by simpa using mem_wordInterval_seqWord g seq hcomp d 0 x fun k _ ↦ by simpa using hmem k⟩
  · rintro ⟨i, _, hgx⟩ k
    obtain ⟨w, hw_head, u, hu, hwu⟩ := (g.mem_cantorSet_iff _).mp hgx (k + 1)
    have hx_eq : x = g.wordInvBranch w u + converseOffset g w.head := by
      rw [hw_head, hwu]; ring
    rw [hx_eq]
    simpa [RegularCantorPresentation.mem_markovDomain,
      RegularCantorPresentation.markovInterval_apply,
      toRegularCantorPresentation_leftEnd, toRegularCantorPresentation_rightEnd,
      toRegularCantorPresentation_expandingMap] using
      (wordInvBranch_conversePsi g (k + 1) w u hu).1 k (Nat.lt_succ_self k)

end Papers.arxiv_1306_5879
