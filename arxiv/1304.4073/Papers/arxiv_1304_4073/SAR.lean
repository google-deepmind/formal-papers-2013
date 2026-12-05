module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Wan, "Simultaneous approximation for
   scheduling problems", arXiv:1304.4073, https://arxiv.org/abs/1304.4073. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1304_4073.Defs

import Papers.arxiv_1304_4073.Schedules
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Simultaneous Approximation Ratio (`SAR`) for `Pm`, `Qm`, and `Rm`

Formalizes the Section 1 `SAR` characterization in Long Wan, *"Simultaneous approximation for
scheduling problems"* (`arXiv:1304.4073`, `main.tex:160-165`):

* Under each processing mode (`NP`, `PP`, `FP`), `SAR(Pm) = m` for `m ≥ 1`.
* Under each processing mode (`NP`, `PP`, `FP`), `SAR(Qm) = (∑_i s_i) / s_1` for fixed
  related machine speeds `s_1 ≥ s_2 ≥ ⋯ ≥ s_m > 0` (`m ≥ 1`).
* Under each processing mode (`NP`, `PP`, `FP`), `SAR(Rm) = +∞` (`⊤ : ℝ≥0∞`) for `m ≥ 2`.
-/

public section

namespace Papers.arxiv_1304_4073

open Finset
open scoped ENNReal

/-! ### Helper lemmas for single-machine schedules and `coordRatio` -/

private theorem le_sortDescVec_zero {m : ℕ} (hm : 0 < m) (Y : Fin m → ℝ) (i : Fin m) :
    Y i ≤ sortDescVec Y ⟨0, hm⟩ := by
  have h1 : sortDescVec Y ((Tuple.sortDesc Y).symm i) ≤ sortDescVec Y ⟨0, hm⟩ :=
    antitone_sortDescVec Y (Fin.le_def.mpr (Nat.zero_le _))
  rw [sortDescVec_apply, Equiv.apply_symm_apply] at h1
  exact h1

private theorem sortDescVec_single_machine {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) :
    sortDescVec (fun i : Fin m ↦ if i = ⟨0, hm⟩ then c else 0) =
      fun i : Fin m ↦ if i = ⟨0, hm⟩ then c else 0 := by
  refine sortDescVec_eq_self_of_antitone fun i j hij ↦ ?_
  split_ifs with hj hi
  · exact le_rfl
  · exfalso
    have : i.val ≤ j.val := Fin.le_def.mp hij
    have : j.val = 0 := congrArg Fin.val hj
    exact hi (Fin.ext (by omega))
  · exact hc
  · exact le_rfl

private theorem single_machine_np_load {m : ℕ} (hm : 0 < m) (I : RelatedInstance m) :
    (fun i : Fin m ↦ if i = ⟨0, hm⟩ then (∑ j : Fin I.n, I.p j) / I.speeds.speed ⟨0, hm⟩ else 0) ∈
      loadSetNP I.toUnrelated := by
  rw [mem_loadSetNP_iff]
  let S : NonPreemptiveSchedule m I.toUnrelated.n := ⟨fun _ ↦ ⟨0, hm⟩⟩
  refine ⟨S, ?_⟩
  ext i
  rw [NonPreemptiveSchedule.load_eq_sum]
  split_ifs with hi
  · subst hi
    simp only [S, filter_true, Finset.sum_div]
    rfl
  · have hne : (⟨0, hm⟩ : Fin m) ≠ i := fun h ↦ hi h.symm
    simp only [S, hne, filter_false, sum_empty]

private theorem exists_unique_nonzero_of_coord_le_single {m : ℕ} (hm : 0 < m) {X : Fin m → ℝ}
    (hzero : ∀ i : Fin m, i ≠ ⟨0, hm⟩ → sortDescVec X i = 0) :
    ∃ i₀ : Fin m, X i₀ = sortDescVec X ⟨0, hm⟩ ∧ ∀ i : Fin m, i ≠ i₀ → X i = 0 := by
  refine ⟨Tuple.sortDesc X ⟨0, hm⟩, (sortDescVec_apply X ⟨0, hm⟩).symm, fun i hi ↦ ?_⟩
  have hne : (Tuple.sortDesc X).symm i ≠ ⟨0, hm⟩ := by
    intro heq
    apply hi
    have := congrArg (Tuple.sortDesc X) heq
    simpa using this
  have h1 := hzero ((Tuple.sortDesc X).symm i) hne
  rw [sortDescVec_apply, Equiv.apply_symm_apply] at h1
  exact h1

private theorem sarQmFixed_upper_of_load_bound {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (I : IdenticalInstance m) (V : Set (Fin m → ℝ))
    (hsingle : (fun i : Fin m ↦
        if i = ⟨0, hm⟩ then (∑ j : Fin I.n, I.p j) / s.speed ⟨0, hm⟩ else 0) ∈ V)
    (hnonneg : ∀ Y ∈ V, ∀ i, 0 ≤ Y i)
    (hwork : ∀ Y ∈ V, ∑ j : Fin I.n, I.p j ≤ ∑ i : Fin m, s.speed i * Y i) :
    bestCoordRatio V ≤ ENNReal.ofReal ((∑ i : Fin m, s.speed i) / s.speed ⟨0, hm⟩) := by
  let P := ∑ j : Fin I.n, I.p j
  have hP0 : 0 ≤ P := sum_nonneg fun j _ ↦ I.p_nonneg j
  have hs0 : 0 < s.speed ⟨0, hm⟩ := s.speed_pos ⟨0, hm⟩
  have hsum_s_nonneg : 0 ≤ ∑ i : Fin m, s.speed i :=
    sum_nonneg fun i _ ↦ le_of_lt (s.speed_pos i)
  have hratio_nonneg : 0 ≤ (∑ i : Fin m, s.speed i) / s.speed ⟨0, hm⟩ :=
    div_nonneg hsum_s_nonneg (le_of_lt hs0)
  refine (bestCoordRatio_le_of_mem hsingle).trans ?_
  refine coordRatio_le_ofReal hratio_nonneg fun Y hY i ↦ ?_
  rw [sortDescVec_single_machine hm (div_nonneg hP0 (le_of_lt hs0))]
  dsimp only
  split_ifs with hi
  · subst hi
    have h1 : P ≤ (∑ k : Fin m, s.speed k) * sortDescVec Y ⟨0, hm⟩ := by
      calc P ≤ ∑ k : Fin m, s.speed k * Y k := hwork Y hY
        _ ≤ ∑ k : Fin m, s.speed k * sortDescVec Y ⟨0, hm⟩ :=
            sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (le_sortDescVec_zero hm Y k) (le_of_lt (s.speed_pos k))
        _ = (∑ k : Fin m, s.speed k) * sortDescVec Y ⟨0, hm⟩ := (sum_mul ..).symm
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hs0)
  · exact mul_nonneg hratio_nonneg (sortDescVec_nonneg (hnonneg Y hY) i)

/-- Greedy non-preemptive distribution of `N` jobs of size `1 / N` across machines `0, ..., m - 1`
approximating the proportional loads `1 / ∑ s_k`. -/
private theorem exists_balanced_np_unit_jobs {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) (N : ℕ) (hN : 0 < N) :
    let I : IdenticalInstance m := ⟨N, fun _ ↦ (1 : ℝ) / N, fun _ ↦ by positivity⟩
    ∃ S : NonPreemptiveSchedule m N, ∀ i : Fin m,
      S.load (RelatedInstance.ofIdentical s I).toUnrelated.p i ≤
        1 / (∑ k : Fin m, s.speed k) + 1 / ((N : ℝ) * s.speed ⟨m - 1, Nat.sub_lt hm one_pos⟩) := by
  intro I
  classical
  let Ssum := ∑ k : Fin m, s.speed k
  have hSsum_pos : 0 < Ssum := sum_pos (fun k _ ↦ s.speed_pos k) ⟨⟨0, hm⟩, mem_univ _⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Assign `c i = ⌊N * s_i / Ssum⌋` jobs to each machine `i < m - 1` (adjusted if needed)
  -- Simpler: define cumulative target counts `q k = ⌊N * (∑_{i < k} s_i) / Ssum⌋` for `k ≤ m`.
  let q : ℕ → ℕ := fun k ↦
    if k < m then Nat.floor ((N : ℝ) * (∑ i : Fin m with i.val < k, s.speed i) / Ssum) else N
  have hq0 : q 0 = 0 := by simp [q, hm]
  have hqm : q m = N := by simp [q]
  have hq_mono : ∀ k₁ k₂, k₁ ≤ k₂ → q k₁ ≤ q k₂ := by
    intro k₁ k₂ h12
    simp only [q]
    split_ifs with h1 h2
    · refine Nat.floor_mono ?_
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hSsum_pos)
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hNpos)
      refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ le_of_lt (s.speed_pos i))
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      omega
    · refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hSsum_pos]
      have hsub : ∑ i : Fin m with i.val < k₁, s.speed i ≤ Ssum :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ le_of_lt (s.speed_pos i)
      nlinarith
    · omega
    · exact le_rfl
  -- Assign job `j : Fin N` to the unique machine `i` with `q i ≤ j.val < q (i + 1)`.
  have hex : ∀ j : Fin N, ∃ i : Fin m, q i.val ≤ j.val ∧ j.val < q (i.val + 1) := by
    intro j
    have hne : (univ.filter fun i : Fin m ↦ q i.val ≤ j.val).Nonempty :=
      ⟨⟨0, hm⟩, by simp [hq0]⟩
    let i₀ := (univ.filter fun i : Fin m ↦ q i.val ≤ j.val).max' hne
    have hi₀_mem : q i₀.val ≤ j.val := (mem_filter.mp (max'_mem _ hne)).2
    refine ⟨i₀, hi₀_mem, ?_⟩
    by_contra hge
    push Not at hge
    by_cases hlast : i₀.val + 1 < m
    · let i₁ : Fin m := ⟨i₀.val + 1, hlast⟩
      have hi₁_mem : i₁ ∈ univ.filter fun i : Fin m ↦ q i.val ≤ j.val := by
        simp [i₁, hge]
      have hle := le_max' _ i₁ hi₁_mem
      have : i₀.val + 1 ≤ i₀.val := Fin.le_def.mp hle
      omega
    · have heq : i₀.val + 1 = m := by omega
      rw [heq, hqm] at hge
      omega
  let assign : Fin N → Fin m := fun j ↦ (hex j).choose
  refine ⟨⟨assign⟩, fun i ↦ ?_⟩
  have hcard : (univ.filter fun j : Fin N ↦ assign j = i).card ≤ q (i.val + 1) - q i.val := by
    have hsub : (univ.filter fun j : Fin N ↦ assign j = i).image Fin.val ⊆
        Finset.Ico (q i.val) (q (i.val + 1)) := by
      intro v hv
      rcases mem_image.mp hv with ⟨j, hj, rfl⟩
      have heq : assign j = i := (mem_filter.mp hj).2
      have hspec := (hex j).choose_spec
      rw [show (hex j).choose = i from heq] at hspec
      exact Finset.mem_Ico.mpr hspec
    calc (univ.filter fun j : Fin N ↦ assign j = i).card
        = ((univ.filter fun j : Fin N ↦ assign j = i).image Fin.val).card :=
          (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.Ico (q i.val) (q (i.val + 1))).card := card_le_card hsub
      _ = q (i.val + 1) - q i.val := Nat.card_Ico _ _
  have hq_diff : ((q (i.val + 1) - q i.val : ℕ) : ℝ) ≤
      (N : ℝ) * s.speed i / Ssum + 1 := by
    have hle_q : q i.val ≤ q (i.val + 1) := hq_mono _ _ (Nat.le_succ _)
    rw [Nat.cast_sub hle_q]
    have hupper : (q (i.val + 1) : ℝ) ≤
        (N : ℝ) * (∑ k : Fin m with k.val < i.val + 1, s.speed k) / Ssum := by
      simp only [q]
      split_ifs with hlt
      · exact Nat.floor_le (div_nonneg (mul_nonneg (le_of_lt hNpos)
          (sum_nonneg fun k _ ↦ le_of_lt (s.speed_pos k))) (le_of_lt hSsum_pos))
      · have hfull : (univ.filter fun k : Fin m ↦ k.val < i.val + 1) = univ := by
          ext k; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
        rw [hfull]
        have hS : Ssum ≠ 0 := ne_of_gt hSsum_pos
        field_simp
        rfl
    have hlower : (N : ℝ) * (∑ k : Fin m with k.val < i.val, s.speed k) / Ssum - 1 <
        (q i.val : ℝ) := by
      simp only [q, i.isLt, ↓reduceIte]
      exact Nat.sub_one_lt_floor _
    have hsplit_sum :
        ∑ k : Fin m with k.val < i.val + 1, s.speed k =
          (∑ k : Fin m with k.val < i.val, s.speed k) + s.speed i := by
      have hEq : (univ.filter fun k : Fin m ↦ k.val < i.val + 1) =
          insert i (univ.filter fun k : Fin m ↦ k.val < i.val) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [hEq, sum_insert (by simp), add_comm]
    rw [hsplit_sum] at hupper
    have hring : (N : ℝ) * ((∑ k : Fin m with k.val < i.val, s.speed k) + s.speed i) / Ssum -
        (N : ℝ) * (∑ k : Fin m with k.val < i.val, s.speed k) / Ssum =
        (N : ℝ) * s.speed i / Ssum := by ring
    linarith
  let p_mat : Fin m → Fin N → ℝ := fun i _ ↦ (1 / (N : ℝ)) / s.speed i
  let S : NonPreemptiveSchedule m N := ⟨assign⟩
  change S.load p_mat i ≤ 1 / Ssum + 1 / ((N : ℝ) * s.speed ⟨m - 1, Nat.sub_lt hm one_pos⟩)
  have hload_eq :
      S.load p_mat i =
      ((univ.filter fun j : Fin N ↦ assign j = i).card : ℝ) * (1 / (N : ℝ) / s.speed i) := by
    rw [NonPreemptiveSchedule.load_eq_sum]
    simp [S, p_mat]
  rw [hload_eq]
  have hsi_pos : 0 < s.speed i := s.speed_pos i
  have hsm_le : s.speed ⟨m - 1, Nat.sub_lt hm one_pos⟩ ≤ s.speed i :=
    hs (Fin.le_def.mpr (by dsimp only; omega))
  have hsm_pos : 0 < s.speed ⟨m - 1, Nat.sub_lt hm one_pos⟩ := s.speed_pos _
  have hcardR : ((univ.filter fun j : Fin N ↦ assign j = i).card : ℝ) ≤
      (N : ℝ) * s.speed i / Ssum + 1 :=
    (Nat.cast_le.mpr hcard).trans hq_diff
  calc ((univ.filter fun j : Fin N ↦ assign j = i).card : ℝ) * (1 / (N : ℝ) / s.speed i)
      ≤ ((N : ℝ) * s.speed i / Ssum + 1) * (1 / (N : ℝ) / s.speed i) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = 1 / Ssum + 1 / ((N : ℝ) * s.speed i) := by
        have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
        have hsi0 : s.speed i ≠ 0 := ne_of_gt hsi_pos
        have hS0 : Ssum ≠ 0 := ne_of_gt hSsum_pos
        field_simp
    _ ≤ 1 / Ssum + 1 / ((N : ℝ) * s.speed ⟨m - 1, Nat.sub_lt hm one_pos⟩) := by
        gcongr

private theorem sarQmFixed_lower_np_pp {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) (mode : UnrelatedInstance m → Set (Fin m → ℝ))
    (hnp : ∀ I : UnrelatedInstance m, loadSetNP I ⊆ mode I)
    (hnonneg : ∀ I : UnrelatedInstance m, ∀ Y ∈ mode I, ∀ i, 0 ≤ Y i)
    (hwork : ∀ I : IdenticalInstance m,
      ∀ Y ∈ mode (RelatedInstance.ofIdentical s I).toUnrelated,
        ∑ j : Fin I.n, I.p j ≤ ∑ i : Fin m, s.speed i * Y i) :
    ENNReal.ofReal ((∑ i : Fin m, s.speed i) / s.speed ⟨0, hm⟩) ≤
      ⨆ I : IdenticalInstance m,
        bestCoordRatio (mode (RelatedInstance.ofIdentical s I).toUnrelated) := by
  let Ssum := ∑ i : Fin m, s.speed i
  have hs0 : 0 < s.speed ⟨0, hm⟩ := s.speed_pos ⟨0, hm⟩
  have hSsum_pos : 0 < Ssum := sum_pos (fun k _ ↦ s.speed_pos k) ⟨⟨0, hm⟩, mem_univ _⟩
  by_cases hm1 : m = 1
  · subst hm1
    let I1 : IdenticalInstance 1 := ⟨1, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
    refine le_trans ?_ (le_iSup_of_le I1 le_rfl)
    have hEq : (∑ i : Fin 1, s.speed i) / s.speed ⟨0, hm⟩ = 1 := by
      rw [Fin.sum_univ_one]
      exact div_self (ne_of_gt hs0)
    rw [hEq, ENNReal.ofReal_one]
    rw [le_bestCoordRatio_iff]
    intro X hX
    rw [← ENNReal.ofReal_one]
    refine ofReal_le_coordRatio fun a ha hY ↦ ?_
    have hXX := hY X hX ⟨0, hm⟩
    have hXpos : 0 < sortDescVec X ⟨0, hm⟩ := by
      have hw := hwork I1 X hX
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at hw
      dsimp only [I1] at hw
      have h0eq : (0 : Fin 1) = ⟨0, hm⟩ := rfl
      rw [h0eq] at hw
      have : 0 < X ⟨0, hm⟩ := by nlinarith
      have hsd : sortDescVec X ⟨0, hm⟩ = X ⟨0, hm⟩ :=
        congrFun (sortDescVec_eq_self_of_antitone (fun i j _ ↦ by
          rw [Subsingleton.elim i j])) ⟨0, hm⟩
      linarith
    nlinarith
  · have hm2 : 2 ≤ m := by omega
    let sm := s.speed ⟨m - 1, Nat.sub_lt hm one_pos⟩
    have hsm_pos : 0 < sm := s.speed_pos _
    suffices hlt : ∀ b : ℝ, b < Ssum / s.speed ⟨0, hm⟩ →
        ENNReal.ofReal b ≤ ⨆ I : IdenticalInstance m,
          bestCoordRatio (mode (RelatedInstance.ofIdentical s I).toUnrelated) by
      by_contra hgt
      push Not at hgt
      set R := ⨆ I : IdenticalInstance m,
        bestCoordRatio (mode (RelatedInstance.ofIdentical s I).toUnrelated)
      have hR_ne : R ≠ ⊤ := ne_top_of_lt (lt_trans hgt ENNReal.ofReal_lt_top)
      have htoReal_lt : R.toReal < Ssum / s.speed ⟨0, hm⟩ := by
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hgt
        rwa [ENNReal.toReal_ofReal (div_nonneg (le_of_lt hSsum_pos) (le_of_lt hs0))] at this
      let b := (R.toReal + Ssum / s.speed ⟨0, hm⟩) / 2
      have hb_lt : b < Ssum / s.speed ⟨0, hm⟩ := by dsimp only [b]; linarith
      have hb_gt : R.toReal < b := by dsimp only [b]; linarith
      have hle_b := hlt b hb_lt
      have hR_eq : ENNReal.ofReal R.toReal = R := ENNReal.ofReal_toReal hR_ne
      have hlt_b : R < ENNReal.ofReal b := by
        rw [← hR_eq]
        have hb_pos : 0 < b := by linarith [ENNReal.toReal_nonneg (a := R)]
        exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hb_gt
      exact not_lt_of_ge hle_b hlt_b
    intro b hb
    by_cases hb0 : b ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hb0]; exact bot_le
    push Not at hb0
    -- Choose N large enough that b * (1 / Ssum + 1 / (N * sm)) ≤ 1 / s_0
    have hgap : 0 < 1 / s.speed ⟨0, hm⟩ - b / Ssum := by
      have : b * s.speed ⟨0, hm⟩ < Ssum := (lt_div_iff₀ hs0).mp hb
      have h1 : b / Ssum < 1 / s.speed ⟨0, hm⟩ := by
        rw [div_lt_div_iff₀ hSsum_pos hs0]; linarith
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (b / (sm * (1 / s.speed ⟨0, hm⟩ - b / Ssum)))
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hN
      have : 0 < b / (sm * (1 / s.speed ⟨0, hm⟩ - b / Ssum)) := by positivity
      linarith
    let I : IdenticalInstance m := ⟨N, fun _ ↦ (1 : ℝ) / N, fun _ ↦ by positivity⟩
    refine le_trans ?_ (le_iSup_of_le I le_rfl)
    rw [le_bestCoordRatio_iff]
    intro X hX
    refine ofReal_le_coordRatio fun a ha hY ↦ ?_
    let J := RelatedInstance.ofIdentical s I
    have hP_eq : ∑ j : Fin I.n, I.p j = 1 := by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNpos)
      simp [I, hN0]
    have hsingle_mem : (fun i : Fin m ↦ if i = ⟨0, hm⟩ then 1 / s.speed ⟨0, hm⟩ else 0) ∈
        mode J.toUnrelated := by
      have h := single_machine_np_load hm J
      rw [show ∑ j : Fin J.n, J.p j = 1 from hP_eq] at h
      exact hnp J.toUnrelated h
    have hzero : ∀ i : Fin m, i ≠ ⟨0, hm⟩ → sortDescVec X i = 0 := by
      intro i hi
      have hle := hY _ hsingle_mem i
      rw [sortDescVec_single_machine hm (by positivity)] at hle
      simp only [hi, ↓reduceIte, mul_zero] at hle
      exact le_antisymm hle (sortDescVec_nonneg (hnonneg _ X hX) i)
    rcases exists_unique_nonzero_of_coord_le_single hm hzero with
      ⟨i₀, hi₀_eq, hi₀_zero⟩
    have hX0_ge : 1 / s.speed ⟨0, hm⟩ ≤ sortDescVec X ⟨0, hm⟩ := by
      have hw := hwork I X hX
      rw [hP_eq] at hw
      have hsum_single : ∑ i : Fin m, s.speed i * X i = s.speed i₀ * X i₀ := by
        refine sum_eq_single i₀ (fun i _ hi ↦ by rw [hi₀_zero i hi, mul_zero])
          (fun h ↦ absurd (mem_univ _) h)
      rw [hsum_single, hi₀_eq] at hw
      have hsi₀_le : s.speed i₀ ≤ s.speed ⟨0, hm⟩ := hs (Fin.le_def.mpr (Nat.zero_le _))
      have hX0_nonneg : 0 ≤ sortDescVec X ⟨0, hm⟩ := sortDescVec_nonneg (hnonneg _ X hX) ⟨0, hm⟩
      have h1 : 1 ≤ s.speed ⟨0, hm⟩ * sortDescVec X ⟨0, hm⟩ :=
        hw.trans (mul_le_mul_of_nonneg_right hsi₀_le hX0_nonneg)
      exact (div_le_iff₀' hs0).mpr h1
    rcases exists_balanced_np_unit_jobs hm s hs N hNpos with ⟨Sbal, hSbal⟩
    have hbal_mem : Sbal.load J.toUnrelated.p ∈ mode J.toUnrelated :=
      hnp J.toUnrelated (mem_loadSetNP_iff.mpr ⟨Sbal, rfl⟩)
    have hbal_max : sortDescVec (Sbal.load J.toUnrelated.p) ⟨0, hm⟩ ≤
        1 / Ssum + 1 / ((N : ℝ) * sm) := by
      rw [sortDescVec_apply]
      exact hSbal (Tuple.sortDesc (Sbal.load J.toUnrelated.p) ⟨0, hm⟩)
    have hcmp := hY _ hbal_mem ⟨0, hm⟩
    have h1 : 1 / s.speed ⟨0, hm⟩ ≤ a * (1 / Ssum + 1 / ((N : ℝ) * sm)) :=
      hX0_ge.trans (hcmp.trans (mul_le_mul_of_nonneg_left hbal_max ha))
    have h2 : b * (1 / Ssum + 1 / ((N : ℝ) * sm)) ≤ 1 / s.speed ⟨0, hm⟩ := by
      have hN' : b / (sm * (1 / s.speed ⟨0, hm⟩ - b / Ssum)) < (N : ℝ) := hN
      have hdenom : 0 < sm * (1 / s.speed ⟨0, hm⟩ - b / Ssum) := by positivity
      have h3 : b < (N : ℝ) * (sm * (1 / s.speed ⟨0, hm⟩ - b / Ssum)) :=
        (div_lt_iff₀ hdenom).mp hN'
      have h4 : b / ((N : ℝ) * sm) < 1 / s.speed ⟨0, hm⟩ - b / Ssum := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have h5 : b * (1 / Ssum + 1 / ((N : ℝ) * sm)) = b / Ssum + b / ((N : ℝ) * sm) := by ring
      linarith
    have hpos_fac : 0 < 1 / Ssum + 1 / ((N : ℝ) * sm) := by positivity
    nlinarith

/-! ### `SAR(Qm)` for fixed speeds (`main.tex:163-164`) -/

/-- `SAR(Qm(NP)) = (∑_i s_i) / s_1` for fixed speeds `s_1 ≥ ⋯ ≥ s_m > 0` (`main.tex:163-164`). -/
theorem sarQmNPFixed_eq {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m) (hs : Antitone s.speed) :
    sarQmNPFixed s = ENNReal.ofReal ((∑ i : Fin m, s.speed i) / s.speed ⟨0, hm⟩) := by
  rw [sarQmNPFixed_eq_iSup]
  have hwork_np : ∀ I : IdenticalInstance m,
      ∀ Y ∈ loadSetNP (RelatedInstance.ofIdentical s I).toUnrelated,
        ∑ j : Fin I.n, I.p j ≤ ∑ i : Fin m, s.speed i * Y i := by
    intro I Y hY
    rcases mem_loadSetNP_iff.mp hY with ⟨S_raw, rfl⟩
    let S : NonPreemptiveSchedule m I.n := S_raw
    let pI : Fin m → Fin I.n → ℝ := fun i j ↦ I.p j / s.speed i
    change ∑ j : Fin I.n, I.p j ≤ ∑ i : Fin m, s.speed i * S.load pI i
    have hsum : ∑ i : Fin m, s.speed i * S.load pI i = ∑ j : Fin I.n, I.p j := by
      have h1 : ∀ i : Fin m, s.speed i * S.load pI i =
          ∑ j : Fin I.n with S.assign j = i, I.p j := fun i ↦ by
        rw [NonPreemptiveSchedule.load_eq_sum, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        dsimp only [pI]
        exact mul_div_cancel₀ _ (ne_of_gt (s.speed_pos i))
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := S.assign) (f := I.p)
        (fun _ _ ↦ mem_univ _)
    exact le_of_eq hsum.symm
  apply le_antisymm
  · refine iSup_le fun I ↦ sarQmFixed_upper_of_load_bound hm s I _
      (single_machine_np_load hm (RelatedInstance.ofIdentical s I))
      (fun Y hY i ↦ loadSetNP_nonneg _ hY i) (hwork_np I)
  · exact sarQmFixed_lower_np_pp hm s hs loadSetNP (fun _ ↦ subset_rfl)
      (fun I Y hY i ↦ loadSetNP_nonneg I hY i) hwork_np

/-- `SAR(Qm(PP)) = (∑_i s_i) / s_1` for fixed speeds `s_1 ≥ ⋯ ≥ s_m > 0` (`main.tex:163-164`). -/
theorem sarQmPPFixed_eq {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m) (hs : Antitone s.speed) :
    sarQmPPFixed s = ENNReal.ofReal ((∑ i : Fin m, s.speed i) / s.speed ⟨0, hm⟩) := by
  rw [sarQmPPFixed_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun I ↦ sarQmFixed_upper_of_load_bound hm s I _
      (loadSetNP_subset_loadSetPP _ (single_machine_np_load hm (RelatedInstance.ofIdentical s I)))
      (fun Y hY i ↦ loadSetPP_nonneg _ hY i) ?_
    intro Y hY
    rcases mem_loadSetPP_iff.mp hY with ⟨S, rfl⟩
    exact S.sum_speed_mul_load_ge_related s I.p
  · refine sarQmFixed_lower_np_pp hm s hs loadSetPP loadSetNP_subset_loadSetPP
      (fun I Y hY i ↦ loadSetPP_nonneg I hY i) ?_
    intro I Y hY
    rcases mem_loadSetPP_iff.mp hY with ⟨S, rfl⟩
    exact S.sum_speed_mul_load_ge_related s I.p

/-- `SAR(Qm(FP)) = (∑_i s_i) / s_1` for fixed speeds `s_1 ≥ ⋯ ≥ s_m > 0` (`main.tex:163-164`). -/
theorem sarQmFPFixed_eq {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m) (hs : Antitone s.speed) :
    sarQmFPFixed s = ENNReal.ofReal ((∑ i : Fin m, s.speed i) / s.speed ⟨0, hm⟩) := by
  rw [sarQmFPFixed_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun I ↦ sarQmFixed_upper_of_load_bound hm s I _
      (loadSetNP_subset_loadSetFP _ (single_machine_np_load hm (RelatedInstance.ofIdentical s I)))
      (fun Y hY i ↦ loadSetFP_nonneg _ hY i) ?_
    intro Y hY
    rcases mem_loadSetFP_iff.mp hY with ⟨S, rfl⟩
    exact le_of_eq (S.sum_speed_mul_load_related s I.p).symm
  · refine sarQmFixed_lower_np_pp hm s hs loadSetFP loadSetNP_subset_loadSetFP
      (fun I Y hY i ↦ loadSetFP_nonneg I hY i) ?_
    intro I Y hY
    rcases mem_loadSetFP_iff.mp hY with ⟨S, rfl⟩
    exact le_of_eq (S.sum_speed_mul_load_related s I.p).symm

/-! ### `SAR(Pm) = m` (`main.tex:162-163`) -/

private def unitSpeeds (m : ℕ) : RelatedSpeeds m :=
  ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩

private theorem unitSpeeds_antitone (m : ℕ) : Antitone (unitSpeeds m).speed :=
  fun _ _ _ ↦ le_rfl

private theorem unitSpeeds_ratio {m : ℕ} (hm : 0 < m) :
    (∑ i : Fin m, (unitSpeeds m).speed i) / (unitSpeeds m).speed ⟨0, hm⟩ = (m : ℝ) := by
  simp [unitSpeeds]

private theorem ofIdentical_unitSpeeds_eq {m : ℕ} (I : IdenticalInstance m) :
    (RelatedInstance.ofIdentical (unitSpeeds m) I).toUnrelated = I.toUnrelated := by
  ext
  · rfl
  · refine heq_of_eq (funext fun i ↦ funext fun (j : Fin I.n) ↦ ?_)
    change I.p j / (unitSpeeds m).speed i = I.p j
    simp [unitSpeeds]

/-- `SAR(Pm(NP)) = m` for `m ≥ 1` (`main.tex:162-163`). -/
theorem sarPmNP_eq {m : ℕ} (hm : 0 < m) : sarPmNP m = ENNReal.ofReal (m : ℝ) := by
  have hEq : sarPmNP m = sarQmNPFixed (unitSpeeds m) := by
    rw [sarPmNP_eq_iSup, sarQmNPFixed_eq_iSup]
    simp only [ofIdentical_unitSpeeds_eq]
  rw [hEq, sarQmNPFixed_eq hm (unitSpeeds m) (unitSpeeds_antitone m), unitSpeeds_ratio hm]

/-- `SAR(Pm(PP)) = m` for `m ≥ 1` (`main.tex:162-163`). -/
theorem sarPmPP_eq {m : ℕ} (hm : 0 < m) : sarPmPP m = ENNReal.ofReal (m : ℝ) := by
  have hEq : sarPmPP m = sarQmPPFixed (unitSpeeds m) := by
    rw [sarPmPP_eq_iSup, sarQmPPFixed_eq_iSup]
    simp only [ofIdentical_unitSpeeds_eq]
  rw [hEq, sarQmPPFixed_eq hm (unitSpeeds m) (unitSpeeds_antitone m), unitSpeeds_ratio hm]

/-- `SAR(Pm(FP)) = m` for `m ≥ 1` (`main.tex:162-163`). -/
theorem sarPmFP_eq {m : ℕ} (hm : 0 < m) : sarPmFP m = ENNReal.ofReal (m : ℝ) := by
  have hEq : sarPmFP m = sarQmFPFixed (unitSpeeds m) := by
    rw [sarPmFP_eq_iSup, sarQmFPFixed_eq_iSup]
    simp only [ofIdentical_unitSpeeds_eq]
  rw [hEq, sarQmFPFixed_eq hm (unitSpeeds m) (unitSpeeds_antitone m), unitSpeeds_ratio hm]

/-! ### `SAR(Rm) = +∞` for `m ≥ 2` (`main.tex:164-165`) -/

private theorem sarRm_eq_top_of_mode {m : ℕ} (hm : 2 ≤ m)
    (mode : UnrelatedInstance m → Set (Fin m → ℝ))
    (hnp : ∀ I : UnrelatedInstance m, loadSetNP I ⊆ mode I)
    (hnonneg : ∀ I : UnrelatedInstance m, ∀ Y ∈ mode I, ∀ i, 0 ≤ Y i)
    (hfrac : ∀ I : UnrelatedInstance m, ∀ Y ∈ mode I,
      ∃ F : FractionalSchedule m I.n, ∀ i, F.load I.p i ≤ Y i) :
    (⨆ I : UnrelatedInstance m, bestCoordRatio (mode I)) = ⊤ := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
  let M : ℝ := max 1 (c.toReal + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMc : c.toReal + 1 ≤ M := le_max_right _ _
  let I : UnrelatedInstance m :=
    ⟨2, fun i j ↦ if (i = ⟨0, hm0⟩ ∧ j = 0) ∨ (i = ⟨1, hm1⟩ ∧ j = 1) then 1 else M,
      fun i j ↦ by split_ifs <;> linarith⟩
  have hle_sup : bestCoordRatio (mode I) ≤ ⨆ J : UnrelatedInstance m, bestCoordRatio (mode J) :=
    le_iSup_of_le I le_rfl
  refine le_trans ?_ hle_sup
  have hc_le_M : c ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hc_ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine hc_le_M.trans ?_
  rw [le_bestCoordRatio_iff]
  intro X hX
  refine ofReal_le_coordRatio fun a ha hY ↦ ?_
  -- Schedule Y_one: both jobs on machine 0
  let Sone : NonPreemptiveSchedule m I.n := ⟨fun _ ↦ ⟨0, hm0⟩⟩
  have hSone_load : Sone.load I.p = fun i : Fin m ↦ if i = ⟨0, hm0⟩ then 1 + M else 0 := by
    ext i
    rw [NonPreemptiveSchedule.load_eq_sum]
    simp only [Sone, I]
    split_ifs with hi
    · subst hi
      simp only [filter_true, Fin.sum_univ_two]
      have h01 : (⟨0, hm0⟩ : Fin m) ≠ ⟨1, hm1⟩ := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)
      simp [h01]
    · have hne : (⟨0, hm0⟩ : Fin m) ≠ i := fun h ↦ hi h.symm
      simp only [hne, filter_false, sum_empty]
  have hSone_mem : (fun i : Fin m ↦ if i = ⟨0, hm0⟩ then 1 + M else 0) ∈ mode I :=
    hSone_load ▸ hnp I (mem_loadSetNP_iff.mpr ⟨Sone, rfl⟩)
  have hzero : ∀ i : Fin m, i ≠ ⟨0, hm0⟩ → sortDescVec X i = 0 := by
    intro i hi
    have hle := hY _ hSone_mem i
    rw [sortDescVec_single_machine hm0 (by linarith)] at hle
    simp only [hi, ↓reduceIte, mul_zero] at hle
    exact le_antisymm hle (sortDescVec_nonneg (hnonneg I X hX) i)
  rcases exists_unique_nonzero_of_coord_le_single hm0 hzero with
    ⟨i₀, hi₀_eq, hi₀_zero⟩
  rcases hfrac I X hX with ⟨F, hFle⟩
  have hF_zero : ∀ i : Fin m, i ≠ i₀ → ∀ j : Fin 2, F.frac i j = 0 := by
    intro i hi j
    have hsum_le : F.load I.p i ≤ 0 := (hFle i).trans (le_of_eq (hi₀_zero i hi))
    rw [FractionalSchedule.load_eq_sum] at hsum_le
    have hterm_le : F.frac i j * I.p i j ≤ 0 := by
      have hle_sum : F.frac i j * I.p i j ≤ ∑ j' : Fin 2, F.frac i j' * I.p i j' :=
        single_le_sum (fun j' _ ↦ mul_nonneg (F.frac_nonneg i j') (I.p_nonneg i j')) (mem_univ j)
      exact hle_sum.trans hsum_le
    have hp_pos : 0 < I.p i j := by
      dsimp only [I]; split_ifs <;> linarith
    have hnonneg_f : 0 ≤ F.frac i j := F.frac_nonneg i j
    nlinarith
  have hF_one : ∀ j : Fin 2, F.frac i₀ j = 1 := by
    intro j
    have hsum := F.frac_sum j
    rw [sum_eq_single i₀ (fun i _ hi ↦ hF_zero i hi j) (fun h ↦ absurd (mem_univ _) h)] at hsum
    exact hsum
  have hX0_ge : M ≤ sortDescVec X ⟨0, hm0⟩ := by
    let p2 : Fin m → Fin 2 → ℝ := fun i j ↦
      if (i = ⟨0, hm0⟩ ∧ j = 0) ∨ (i = ⟨1, hm1⟩ ∧ j = 1) then 1 else M
    let F' : FractionalSchedule m 2 := F
    have h1 : F'.load p2 i₀ ≤ X i₀ := hFle i₀
    rw [hi₀_eq, FractionalSchedule.load_eq_sum] at h1
    simp only [Fin.sum_univ_two, show F'.frac i₀ 0 = 1 from hF_one 0,
      show F'.frac i₀ 1 = 1 from hF_one 1, one_mul] at h1
    have h01 : (⟨0, hm0⟩ : Fin m) ≠ ⟨1, hm1⟩ := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)
    have hp_sum : M ≤ p2 i₀ 0 + p2 i₀ 1 := by
      dsimp only [p2]
      by_cases hi0 : i₀ = ⟨0, hm0⟩
      · subst hi0; simp [h01]
      · by_cases hi1 : i₀ = ⟨1, hm1⟩
        · subst hi1; simp [h01.symm]
        · simp [hi0, hi1]; linarith
    linarith
  -- Schedule Y_bal: job 0 on machine 0, job 1 on machine 1 (load ≤ 1 on every machine)
  let Sbal : NonPreemptiveSchedule m I.n :=
    ⟨fun j ↦ if j = 0 then ⟨0, hm0⟩ else ⟨1, hm1⟩⟩
  have hSbal_le : ∀ i : Fin m, Sbal.load I.p i ≤ 1 := by
    intro i
    rw [NonPreemptiveSchedule.load_eq_sum]
    change ∑ j : Fin 2 with (if j = 0 then (⟨0, hm0⟩ : Fin m) else ⟨1, hm1⟩) = i, I.p i j ≤ 1
    have h01 : (⟨0, hm0⟩ : Fin m) ≠ ⟨1, hm1⟩ := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)
    by_cases h0 : i = ⟨0, hm0⟩
    · subst h0
      have hfilt : (univ.filter fun j : Fin 2 ↦ (if j = 0 then (⟨0, hm0⟩ : Fin m) else ⟨1, hm1⟩) =
          ⟨0, hm0⟩) = {0} := by
        ext j; fin_cases j <;> simp [h01.symm]
      rw [hfilt, sum_singleton]
      simp [I]
    · by_cases h1 : i = ⟨1, hm1⟩
      · subst h1
        have hfilt : (univ.filter fun j : Fin 2 ↦ (if j = 0 then (⟨0, hm0⟩ : Fin m) else ⟨1, hm1⟩) =
            ⟨1, hm1⟩) = {1} := by
          ext j; fin_cases j <;> simp [h01]
        rw [hfilt, sum_singleton]
        simp [I]
      · have hfilt : (univ.filter fun j : Fin 2 ↦ (if j = 0 then (⟨0, hm0⟩ : Fin m) else ⟨1, hm1⟩) =
            i) = ∅ := by
          ext j; fin_cases j <;> simp [h0, h1, eq_comm]
        rw [hfilt, sum_empty]
        exact zero_le_one
  have hSbal_mem : Sbal.load I.p ∈ mode I := hnp I (mem_loadSetNP_iff.mpr ⟨Sbal, rfl⟩)
  have hcmp := hY _ hSbal_mem ⟨0, hm0⟩
  have hbal0 : sortDescVec (Sbal.load I.p) ⟨0, hm0⟩ ≤ 1 := by
    rw [sortDescVec_apply]
    exact hSbal_le (Tuple.sortDesc (Sbal.load I.p) ⟨0, hm0⟩)
  nlinarith

/-- `SAR(Rm(NP)) = +∞` for `m ≥ 2` (`main.tex:164-165`). -/
theorem sarRmNP_eq_top {m : ℕ} (hm : 2 ≤ m) : sarRmNP m = ⊤ := by
  rw [sarRmNP_eq_iSup]
  exact sarRm_eq_top_of_mode hm loadSetNP (fun _ ↦ subset_rfl)
    (fun I Y hY i ↦ loadSetNP_nonneg I hY i) fun I Y hY ↦ by
      rcases mem_loadSetFP_iff.mp (loadSetNP_subset_loadSetFP I hY) with ⟨F, rfl⟩
      exact ⟨F, fun _ ↦ le_rfl⟩

/-- `SAR(Rm(PP)) = +∞` for `m ≥ 2` (`main.tex:164-165`). -/
theorem sarRmPP_eq_top {m : ℕ} (hm : 2 ≤ m) : sarRmPP m = ⊤ := by
  rw [sarRmPP_eq_iSup]
  exact sarRm_eq_top_of_mode hm loadSetPP loadSetNP_subset_loadSetPP
    (fun I Y hY i ↦ loadSetPP_nonneg I hY i) fun _ Y hY ↦ by
      rcases mem_loadSetPP_iff.mp hY with ⟨S, rfl⟩
      exact ⟨S.toFractional, fun i ↦ S.load_toFractional_le i⟩

/-- `SAR(Rm(FP)) = +∞` for `m ≥ 2` (`main.tex:164-165`). -/
theorem sarRmFP_eq_top {m : ℕ} (hm : 2 ≤ m) : sarRmFP m = ⊤ := by
  rw [sarRmFP_eq_iSup]
  exact sarRm_eq_top_of_mode hm loadSetFP loadSetNP_subset_loadSetFP
    (fun I Y hY i ↦ loadSetFP_nonneg I hY i) fun _ Y hY ↦ by
      rcases mem_loadSetFP_iff.mp hY with ⟨F, rfl⟩
      exact ⟨F, fun _ ↦ le_rfl⟩

end Papers.arxiv_1304_4073

end
