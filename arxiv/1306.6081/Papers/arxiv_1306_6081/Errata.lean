module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh,
   "An improvement of the Beck-Fiala theorem", arXiv:1306.6081v1 (2013-06-25),
   https://arxiv.org/abs/1306.6081. Original paper copyright (c) 2013 Boris Bukh,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   legalcode: https://creativecommons.org/licenses/by/3.0/legalcode), provided without
   warranties (Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_1306_6081.Correctness

/-!
# Formal Counterexamples and Repaired Bounds (`arXiv:1306.6081v1`)

This module formalizes the two statement discrepancies found in Boris Bukh's paper
*An improvement of the Beck-Fiala theorem* (`arXiv:1306.6081v1`, 2013-06-25):

1. **Inequality `(4e)` at $\Delta = 11$** (`bf2.tex`, lines 364 and 375):
   `\eqref{eq:const_inequalities}` asserts $\mathrm{Tw}_{\Delta - 1} \le \log_2 \log_2 d$ under
   $\Delta > 10$. For $d = T(10) + 1$, we have $\Delta = \log^* d = 11 > 10$, yet
   $\log_2 \log_2 d < T(8) + 1 < \mathrm{Tw}_{10}$. All main results hold and `(4e)` holds for
   $12 \le \Delta$.
2. **Lemma `lem:other_chi_bound` and Invariants `12`/`13` $R_D$ scaling** (`bf2.tex`, lines
   448–472, 598–623, and 885–887): `lem:other_chi_bound` asserts
   $\varepsilon_i \chi(S) - \gamma \mathrm{Th}_{\varepsilon_i}(S) \le \Delta + 2 - 2^{D[S]+1}$ for
   all $0 \le \gamma \le 1$, omitting the factor $(1 - \gamma)$ when $\Delta + 2 - 2^{D[S]+1} < 0$.
   On genuine set families with $d = T(11) + 1$, $\Delta = \log^* d = 12$,
   $W = \mathrm{cohortSize}\, d$, and maximum degree at most $d$, concrete valid states at $D = 4$
   violate the unscaled inequality, and an actual `AlgoStep.step6` execution on a state satisfying
   all unscaled invariants `1`–`14` violates unscaled Invariant `12-`. Retaining $(1 - \gamma)$ on
   $\Delta + 2 - 2^{D+1}$ and scaling $R_D$ by $(1 - \alpha/2)$ in Invariants `12`/`13` resolves
   both cleanly.

## Main declarations

- `Papers.«arxiv-1306.6081».counterexample_d_ineq_e`: $d = T(10) + 1$ satisfies `10 < logStar d` and
  `Real.logb 2 (Real.logb 2 d) < tw (logStar d) (logStar d - 1)`.
- `Papers.«arxiv-1306.6081».repaired_ineq_e`: `(4e)` holds for all $d$ with $12 \le \log^* d$.
- `Papers.«arxiv-1306.6081».counterexample_other_chi_bound`: concrete cohort and coloring on
  `Fin (towerExp 11 + 1)` with `HasMaxDegreeLe F d`, `delta = logStar d = 12`,
  `W = cohortSize d`, `D = 4`, and `γ = alphaConst / 2` satisfying all invariants (`1`–`14`,
  including `8+`), yet violating the unscaled `lem:other_chi_bound` conclusion.
- `Papers.«arxiv-1306.6081».counterexample_step6_unscaled_rConst`: concrete state on `Fin (5 * d)`
  with `d = towerExp 11 + 1`, `delta = logStar d = 12`, `W = cohortSize d`, and `HasMaxDegreeLe F d`
  satisfying all unscaled invariants `1`–`14`, whose `AlgoStep.step6` successor violates unscaled
  Invariant `12-`.
- `Papers.«arxiv-1306.6081».repaired_other_chi_bound`: repaired `lem:other_chi_bound` retaining
  `1 - γ`.

## Source correspondence

From `bf2.tex`:
- Section 3, standing threshold $\Delta > 10$ (line 364) and `(4e)` (line 375).
- Section 3, Invariants `12-`/`12+`/`13-`/`13+` (lines 448–472) and Step 6 verification
  (`verif{i:Cchifreen}`, lines 885–887).
- Section 4, Lemma `lem:other_chi_bound` (lines 598–623).

## Formalization notes

See `README.md#formalization-notes` for full details and proof analysis.
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

private lemma pow_add_one_le_two_pow (n : ℕ) : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  rw [pow_succ']
  omega

private lemma pow_add_one_lt_two_pow {n : ℕ} (hn : 2 ≤ n) : 2 ^ n + 1 < 2 ^ (n + 1) := by
  have h2 : 4 ≤ 2 ^ n := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa using this
  rw [pow_succ']
  omega

private lemma towerExp_add_two_lt {k : ℕ} (hk : 2 ≤ towerExp k) :
    towerExp (k + 2) + 1 < 2 ^ (2 ^ (towerExp k + 1)) := by
  rw [towerExp_succ, towerExp_succ]
  have hstep1 : 2 ^ (2 ^ towerExp k) + 1 ≤ 2 ^ (2 ^ towerExp k + 1) :=
    pow_add_one_le_two_pow (2 ^ towerExp k)
  have hlt3 : 2 ^ towerExp k + 1 < 2 ^ (towerExp k + 1) := pow_add_one_lt_two_pow hk
  exact lt_of_le_of_lt hstep1 (Nat.pow_lt_pow_right (by norm_num) hlt3)

private lemma towerExp_add_four_add_one_le_tw (k : ℕ) :
    towerExp (k + 4) + 1 ≤ tw 11 (2 * k + 2) := by
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.mul_zero, Nat.zero_add, towerExp_succ, tw_add_two, tw_zero]
    have hpow := pow_add_one_le_two_pow (towerExp 3)
    have hexp : towerExp 3 + 1 ≤ 8 * 11 := by
      rw [towerExp_three]
      norm_num
    exact hpow.trans (Nat.pow_le_pow_right (by norm_num) hexp)
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, towerExp_succ,
      show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, tw_add_two]
    have hpow := pow_add_one_le_two_pow (towerExp (k + 4))
    have hmul : towerExp (k + 4) + 1 ≤ 8 * tw 11 (2 * k + 2) := by omega
    exact hpow.trans (Nat.pow_le_pow_right (by norm_num) hmul)

private lemma logb_logb_towerExp_add_two_lt {k : ℕ} (hk : 2 ≤ towerExp k) :
    Real.logb 2 (Real.logb 2 ((towerExp (k + 2) + 1 : ℕ) : ℝ)) < ((towerExp k + 1 : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < ((towerExp (k + 2) + 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.succ_pos _)
  have hd_lt : towerExp (k + 2) + 1 < 2 ^ (2 ^ (towerExp k + 1)) := towerExp_add_two_lt hk
  have hd_lt_real :
      ((towerExp (k + 2) + 1 : ℕ) : ℝ) < (2 : ℝ) ^ ((2 ^ (towerExp k + 1) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hd_lt
  have hlog1 :
      Real.logb 2 ((towerExp (k + 2) + 1 : ℕ) : ℝ) < ((2 ^ (towerExp k + 1) : ℕ) : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hd_pos]
    exact hd_lt_real
  have hlogd1 : (1 : ℝ) < ((towerExp (k + 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_lt_succ (towerExp_pos (k + 2))
  have hlogd_pos : 0 < Real.logb 2 ((towerExp (k + 2) + 1 : ℕ) : ℝ) :=
    Real.logb_pos (by norm_num) hlogd1
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hlogd_pos, Real.rpow_natCast]
  have hcast : ((2 ^ (towerExp k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (towerExp k + 1) := by
    norm_cast
  rwa [← hcast]

private lemma counterexample_aux {m k : ℕ} (hm : m = k + 2) (hk : 2 ≤ towerExp k)
    (htw : towerExp k + 1 ≤ tw (m + 1) m) :
    let d : ℕ := towerExp m + 1
    m < logStar d ∧
      Real.logb 2 (Real.logb 2 d) < (tw (logStar d) (logStar d - 1) : ℝ) := by
  dsimp only
  have hls : logStar ((towerExp m + 1 : ℕ) : ℝ) = m + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact logStar_towerExp_add_one m
  refine ⟨by omega, ?_⟩
  rw [hls]
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  have hlog2 : Real.logb 2 (Real.logb 2 ((towerExp m + 1 : ℕ) : ℝ)) <
      ((towerExp k + 1 : ℕ) : ℝ) := by
    rw [hm]
    exact logb_logb_towerExp_add_two_lt hk
  exact hlog2.trans_le (Nat.cast_le.mpr htw)

/-- Counterexample witnessing that inequality `(4e)` (`\mathrm{Tw}_{\Delta-1} \le \log_2\log_2 d`)
of `bf2.tex` (lines 364, 375) does not hold for all $d$ satisfying $\Delta = \log^* d > 10$: for
$d = T(10) + 1$, we have $\Delta = 11 > 10$, yet $\log_2 \log_2 d < \mathrm{Tw}_{\Delta - 1}$. -/
theorem counterexample_d_ineq_e :
    let d : ℕ := towerExp 10 + 1
    10 < logStar d ∧
      Real.logb 2 (Real.logb 2 d) < (tw (logStar d) (logStar d - 1) : ℝ) := by
  have hge2 : 2 ≤ towerExp 8 := by
    have hlt := towerExp_strictMono (by decide : 1 < 8)
    rw [towerExp_one] at hlt
    exact hlt.le
  have htw : towerExp 8 + 1 ≤ tw (10 + 1) 10 := by
    have h := towerExp_add_four_add_one_le_tw 4
    rwa [show 4 + 4 = 8 by decide, show 2 * 4 + 2 = 10 by decide] at h
  exact counterexample_aux (m := 10) (k := 8) rfl hge2 htw

/-- Repaired inequality `(4e)` of Section 3 (`bf2.tex`, line 375): under the strengthened threshold
`12 ≤ logStar d` (equivalently `towerExp 11 < d`), $\mathrm{Tw}_{\Delta - 1} \le \log_2 \log_2 d$.
-/
theorem repaired_ineq_e {d : ℕ} (hd : 12 ≤ logStar d) :
    (tw (logStar d) (logStar d - 1) : ℝ) ≤ Real.logb 2 (Real.logb 2 d) :=
  const_ineq_e hd

/-!
### Counterexamples for `lem:other_chi_bound` and Unscaled `R_D` on Genuine `d > T(11)` States
-/

private lemma exists_logStar_succ_params (k : ℕ) (hk : 4 < k) :
    ∃ d : ℕ, logStar (d : ℝ) = k + 1 ∧ 65536 < d := by
  refine ⟨towerExp k + 1, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact logStar_towerExp_add_one k
  · have hlt := towerExp_strictMono hk
    rw [towerExp_four] at hlt
    omega

private lemma exists_d_logStar_eq_twelve :
    ∃ d : ℕ,
      logStar (d : ℝ) = 12 ∧ 65536 < d ∧ 32 < cohortSize d ∧ 20 + cohortSize d < d ∧
        cohortSize d * 110592 ≤ d := by
  obtain ⟨d, hls, h65⟩ := exists_logStar_succ_params 11 (by decide)
  have h12 : 12 ≤ logStar d := by omega
  have hls' : logStar d = 12 := hls
  have hh := const_ineq_h h12 (r := 0) (by omega)
  have htw : 12 ≤ tw (logStar d) 0 := by rw [tw_zero]; exact h12
  have hpow6 : 64 ≤ 2 ^ (8 * tw (logStar d) 0 + 6) :=
    (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h32 : 32 < cohortSize d :=
    (le_trans (by decide : 32 ≤ 64 * 12) (Nat.mul_le_mul hpow6 htw)).trans_lt hh
  have hdiv : cohortSize d * 110592 ≤ d := by
    have htw1 : 12 ≤ tw 12 (12 - 1) := const_ineq_a 12 (12 - 1)
    have hden : 110592 ≤ 64 * (logStar d) ^ 2 * tw (logStar d) (logStar d - 1) := by
      rw [hls']
      calc
        110592 = 64 * 12 ^ 2 * 12 := by norm_num
        _ ≤ 64 * 12 ^ 2 * tw 12 (12 - 1) := by gcongr
    calc
      cohortSize d * 110592
        ≤ cohortSize d * (64 * (logStar d) ^ 2 * tw (logStar d) (logStar d - 1)) :=
          Nat.mul_le_mul_left _ hden
      _ ≤ d := by rw [cohortSize_def]; exact Nat.div_mul_le_self _ _
  refine ⟨d, hls', h65, h32, by omega, hdiv⟩

private lemma floatSize_le_card {X : Type*} (χ : X → ℝ) (A : Finset X) :
    floatSize χ A ≤ A.card := by
  classical
  rw [floatSize_def]
  exact Finset.card_filter_le _ _

private def intervalFinset (n lo hi : ℕ) (hhi : hi ≤ n) : Finset (Fin n) :=
  (Finset.Ico lo hi).attach.map
    ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hhi⟩,
      fun _ _ h ↦ Subtype.ext (Fin.ext_iff.mp h)⟩

private lemma mem_intervalFinset {n lo hi : ℕ} (hhi : hi ≤ n) {x : Fin n} :
    x ∈ intervalFinset n lo hi hhi ↔ lo ≤ x.1 ∧ x.1 < hi := by
  simp only [intervalFinset, Finset.mem_map, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_Ico, Fin.ext_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro hx; exact ⟨x.1, hx, rfl⟩

private lemma card_intervalFinset {n lo hi : ℕ} (hhi : hi ≤ n) :
    (intervalFinset n lo hi hhi).card = hi - lo := by
  rw [intervalFinset, Finset.card_map, Finset.card_attach, Nat.card_Ico]

private lemma sum_intervalFinset_const {n lo hi : ℕ} (hhi : hi ≤ n)
    (f : Fin n → ℝ) (c : ℝ) (hf : ∀ x : Fin n, lo ≤ x.1 → x.1 < hi → f x = c) :
    ∑ x ∈ intervalFinset n lo hi hhi, f x = ((hi - lo : ℕ) : ℝ) * c := by
  have hcongr : ∑ x ∈ intervalFinset n lo hi hhi, f x =
      ∑ _x ∈ intervalFinset n lo hi hhi, c := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hlo, hhi'⟩ := (mem_intervalFinset hhi).mp hx
    exact hf x hlo hhi'
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_intervalFinset hhi]

private lemma counterexample_other_chi_bound_aux {d delta W : ℕ}
    (hdelta12 : delta = 12) (hd_big : 65536 < d) (hW_gt16 : 16 < W) (h20W : 20 + W < d) :
    ∃ (F : Finset (Finset (Fin d))) (st : AlgoState (Fin d)) (C : Cohort (Fin d))
      (S : Finset (Fin d)),
      HasMaxDegreeLe F d ∧ st.Invariants F d delta W ∧ C ∈ st.cohorts ∧ S ∈ C.sets ∧
        ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) <
          signVal C.sign * colorSum st.chi S - (alphaConst / 2) * thSigned C.sign st.chi S := by
  classical
  let b0 : Fin d := ⟨0, by omega⟩
  let S : Finset (Fin d) := intervalFinset d 0 20 (by omega)
  let bSet (i : Fin (W - 1)) : Finset (Fin d) := {b0, ⟨20 + i.1, by omega⟩}
  let B : Finset (Finset (Fin d)) := Finset.univ.image bSet
  let F : Finset (Finset (Fin d)) := insert S B
  let χ : Fin d → ℝ := fun x ↦ if x.1 = 0 then 1 - alphaConst else if x.1 < 20 then -1 else 0
  let C : Cohort (Fin d) :=
    { sets := {S}
      banner := b0
      sign := true
      r := 0
      matching := ∅
      defeats := fun _ ↦ 4 }
  let st : AlgoState (Fin d) :=
    { chi := χ
      benign := B
      general := ∅
      cohorts := [C] }
  have hbSet_inj : ∀ i j : Fin (W - 1), bSet i = bSet j → i = j := by
    intro i j hij
    have hmem : (⟨20 + i.1, by omega⟩ : Fin d) ∈ bSet j := by
      rw [← hij]; simp [bSet]
    simp only [bSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    rcases hmem with h0 | hEq
    · change 20 + i.1 = 0 at h0; omega
    · exact Fin.ext (by omega)
  have hS_not_B : S ∉ B := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    have h0 : (⟨20 + i.1, by omega⟩ : Fin d) ∈ S := by rw [← hi]; simp [bSet]
    rw [mem_intervalFinset (by omega)] at h0
    change 0 ≤ 20 + i.1 ∧ 20 + i.1 < 20 at h0
    omega
  have hB_card : B.card = W - 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ hbSet_inj i j h), Finset.card_univ,
      Fintype.card_fin]
  have hF_card : F.card = W := by
    rw [Finset.card_insert_of_notMem hS_not_B, hB_card]
    omega
  have hdeg : HasMaxDegreeLe F d := by
    intro x
    rw [vertexDegree_eq_card_filter]
    by_cases hx0 : x.1 = 0
    · calc
        (F.filter fun T ↦ x ∈ T).card ≤ F.card := Finset.card_filter_le _ _
        _ = W := hF_card
        _ ≤ d := by omega
    · by_cases hx20 : x.1 < 20
      · have hsub : F.filter (fun T ↦ x ∈ T) ⊆ {S} := by
          intro T hT
          rw [Finset.mem_filter] at hT
          rcases Finset.mem_insert.mp hT.1 with rfl | hTB
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_image] at hTB
            obtain ⟨i, _, rfl⟩ := hTB
            simp only [bSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hT
            rcases hT.2 with h | h
            · exact absurd h hx0
            · change x.1 = 20 + i.1 at h; omega
        exact (Finset.card_le_card hsub).trans (by simp; omega)
      · have huniq : ∀ T₁ ∈ F.filter (fun T ↦ x ∈ T), ∀ T₂ ∈ F.filter (fun T ↦ x ∈ T), T₁ = T₂ := by
          intro T₁ hT₁ T₂ hT₂
          rw [Finset.mem_filter] at hT₁ hT₂
          have hmemB : ∀ T ∈ F, x ∈ T → ∃ i : Fin (W - 1), T = bSet i ∧ 20 + i.1 = x.1 := by
            intro T hTF hxT
            rcases Finset.mem_insert.mp hTF with rfl | hTB
            · rw [mem_intervalFinset (by omega)] at hxT; omega
            · rw [Finset.mem_image] at hTB
              obtain ⟨i, _, rfl⟩ := hTB
              simp only [bSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxT
              rcases hxT with h | h
              · exact absurd h hx0
              · exact ⟨i, rfl, h.symm⟩
          obtain ⟨i₁, rfl, hi₁⟩ := hmemB T₁ hT₁.1 hT₁.2
          obtain ⟨i₂, rfl, hi₂⟩ := hmemB T₂ hT₂.1 hT₂.2
          have hi : i₁ = i₂ := Fin.ext (by omega)
          rw [hi]
        exact (Finset.card_le_one.mpr huniq).trans (by omega)
  have hχ_bnd : ∀ x : Fin d, |χ x| ≤ 1 := by
    intro x
    dsimp [χ]
    split_ifs <;> simp [alphaConst_def]; norm_num
  have hfr_iff : ∀ x : Fin d, isFrozenAt χ x ↔ 0 < x.1 ∧ x.1 < 20 := by
    intro x
    rw [isFrozenAt_iff]
    dsimp [χ]
    by_cases hx0 : x.1 = 0
    · simp [hx0, alphaConst_def]; norm_num
    · by_cases hx20 : x.1 < 20 <;> simp [hx0, hx20]; omega
  have hS_float : S.filter (fun x ↦ ¬ isFrozenAt χ x) = {b0} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton, mem_intervalFinset (by omega), hfr_iff,
      Fin.ext_iff]
    constructor
    · rintro ⟨⟨_, hx20⟩, hnf⟩; change x.1 = 0; omega
    · intro hx; change x.1 = 0 at hx; refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hS_fr_set : S.filter (fun x ↦ isFrozenAt χ x) = intervalFinset d 1 20 (by omega) := by
    ext x
    rw [Finset.mem_filter, mem_intervalFinset (by omega), mem_intervalFinset (by omega), hfr_iff]
    omega
  have hS_sz : floatSize χ S = 1 := by
    rw [floatSize_def, hS_float, Finset.card_singleton]
  have hS_fr : frozenSum χ S = -19 := by
    rw [frozenSum_def, hS_fr_set]
    rw [sum_intervalFinset_const (by omega) χ (-1) (fun x h1 h2 ↦ by
      dsimp [χ]; simp [show x.1 ≠ 0 by omega, h2])]
    norm_num
  have hS_fl : floatSum χ S = 1 - alphaConst := by
    rw [floatSum_def, hS_float, Finset.sum_singleton]
    dsimp [χ]
    simp [b0]
  have hS_chi : colorSum χ S = -19 + (1 - alphaConst) := by
    rw [← frozenSum_add_floatSum, hS_fr, hS_fl]
  have hS_thPos : thPos χ S = -18 := by
    rw [thPos_def, hS_sz, hS_fr]; norm_num
  have hS_thNeg : thNeg χ S = 20 := by
    rw [thNeg_def, hS_sz, hS_fr]; norm_num
  have hwf : st.WellFormed F delta :=
    { chi_bound := hχ_bnd
      benign_general_disj := by simp [st]
      benign_cohort_disj := fun C' hC' ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simpa [C, Finset.disjoint_singleton_right] using hS_not_B
      general_cohort_disj := fun C' hC' ↦ by simp [st]
      cohorts_pairwise_disj := by simp [st]
      cover := by
        simp only [st, C, List.foldr_cons, List.foldr_nil, Finset.union_empty,
          Finset.union_singleton]
        ext T
        simp [F, Finset.mem_insert]
      cohort_r_lt := fun C' hC' ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C, hdelta12]
      matching_non_diag := fun C' hC' e he ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at he
      matching_mem_sets := fun C' hC' e he ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at he
      matching_disjoint := fun C' hC' ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] }
  have hbenign_bnd : ∀ T ∈ B, thMax χ T ≤ 2 * (d : ℝ) - (delta : ℝ) := by
    intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨i, _, rfl⟩ := hT
    have hcard : (bSet i).card ≤ 2 := Finset.card_le_two
    have hth1 : thPos χ (bSet i) ≤ 2 * ((bSet i).card : ℝ) := by
      have h1 : (floatSize χ (bSet i) : ℝ) ≤ (bSet i).card := by
        exact_mod_cast floatSize_le_card χ (bSet i)
      have h2 : frozenSum χ (bSet i) ≤ (bSet i).card := by
        rw [frozenSum_def]
        calc
          ∑ x ∈ (bSet i).filter (isFrozenAt χ), χ x
            ≤ ∑ x ∈ (bSet i).filter (isFrozenAt χ), |χ x| :=
              Finset.sum_le_sum fun _ _ ↦ le_abs_self _
          _ ≤ ∑ _x ∈ (bSet i).filter (isFrozenAt χ), (1 : ℝ) :=
            Finset.sum_le_sum fun x _ ↦ hχ_bnd x
          _ = ((bSet i).filter (isFrozenAt χ)).card := by simp
          _ ≤ ((bSet i).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      rw [thPos_def]; linarith
    have hth2 : thNeg χ (bSet i) ≤ 2 * ((bSet i).card : ℝ) := by
      have h1 : (floatSize χ (bSet i) : ℝ) ≤ (bSet i).card := by
        exact_mod_cast floatSize_le_card χ (bSet i)
      have h2 : -frozenSum χ (bSet i) ≤ (bSet i).card := by
        rw [frozenSum_def, ← Finset.sum_neg_distrib]
        calc
          ∑ x ∈ (bSet i).filter (isFrozenAt χ), -χ x
            ≤ ∑ x ∈ (bSet i).filter (isFrozenAt χ), |-χ x| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
          _ ≤ ∑ _x ∈ (bSet i).filter (isFrozenAt χ), (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_; simpa using hχ_bnd x
          _ = ((bSet i).filter (isFrozenAt χ)).card := by simp
          _ ≤ ((bSet i).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      rw [thNeg_def]; linarith
    have hcr : ((bSet i).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
    rw [thMax_def, hdelta12, show ((12 : ℕ) : ℝ) = 12 by norm_num]
    exact max_le (by linarith) (by linarith)
  have hinv : st.Invariants F d delta W :=
    { wf := hwf
      benign_bound := fun T hT ↦ hbenign_bnd T hT
      danger_bound := fun T hT _ ↦ by
        rcases Finset.mem_insert.mp hT with rfl | hTB
        · rw [show st.chi = χ from rfl, thMax_def, hS_thPos, hS_thNeg]
          have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
          exact max_le (by linarith) (by linarith)
        · have hb := hbenign_bnd T hTB
          have hdel : (0 : ℝ) ≤ delta := Nat.cast_nonneg _
          linarith
      banner_mem := fun C' hC' T hT ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_singleton] at hT; subst hT
        rw [mem_intervalFinset (by omega)]
        change 0 ≤ 0 ∧ 0 < 20; omega
      eq_matching := fun C' hC' e he ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at he
      small_size := fun C' hC' T hT ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_singleton] at hT; subst hT
        change floatSize χ S + 2 ^ 4 ≤ d + 1
        rw [hS_sz]; omega
      other_threat_pos := fun C' hC' _ T hT ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_singleton] at hT; subst hT
        change thPos χ S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (4 + 1)
        rw [hS_thPos, hdelta12]; norm_num
      other_threat_neg := fun C' hC' hsign ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at hsign
      coh_opp_threat_pos := fun C' hC' _ T hT ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_singleton] at hT; subst hT
        have hbnf : ¬ isFrozenAt χ b0 := by rw [hfr_iff]; simp [b0]
        refine ⟨?_, fun hfr ↦ absurd hfr hbnf⟩
        change thNeg χ S ≤ 2 * (d : ℝ) - ((0 : ℕ) : ℝ)
        rw [hS_thNeg, Nat.cast_zero]
        have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
        linarith
      coh_opp_threat_neg := fun C' hC' hsign ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at hsign
      coh_frozen_banner_size := fun C' hC' hfr ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        have hbnf : ¬ isFrozenAt χ b0 := by rw [hfr_iff]; simp [b0]
        exact absurd hfr hbnf
      banner_cnt := fun b ↦ by
        dsimp only
        have hsum_bd :
            ((st.cohorts.filter fun D ↦ @decide (D.banner = b)
              (Classical.decEq (Fin d) D.banner b)).map
              fun D ↦ (W : ℤ) - (D.sets.card : ℤ)).sum ≤
              if C.banner = b then (W : ℤ) - 1 else 0 := by
          dsimp [st]
          rw [List.filter_cons, List.filter_nil]
          by_cases hc : C.banner = b
          · have hdt : @decide (C.banner = b) (Classical.decEq (Fin d) C.banner b) = true :=
              @decide_eq_true (C.banner = b) (Classical.decEq (Fin d) C.banner b) hc
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), hdt]
            simp [C]
          · have hdf : @decide (C.banner = b) (Classical.decEq (Fin d) C.banner b) = false :=
              @decide_eq_false (C.banner = b) (Classical.decEq (Fin d) C.banner b) hc
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), hdf]
            simp
        by_cases hb : b = b0
        · subst hb
          have hmemB : ∀ T ∈ B, b0 ∈ T := by
            intro T hT
            rw [Finset.mem_image] at hT
            obtain ⟨i, _, rfl⟩ := hT
            simp [bSet]
          have hfilt : (B.filter fun T ↦ b0 ∈ T) = B := Finset.filter_true_of_mem hmemB
          have hC0 : C.banner = b0 := rfl
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hC0 h)] at hsum_bd
          change ((st.cohorts.filter fun D ↦ @decide (D.banner = b0)
            (Classical.decEq (Fin d) D.banner b0)).map
            fun D ↦ (W : ℤ) - (D.sets.card : ℤ)).sum ≤ _
          have hrhs : (W : ℤ) - 1 ≤
              (({S ∈ st.benign | b0 ∈ S} : Finset (Finset (Fin d))).card : ℤ) := by
            have hconv : ({S ∈ st.benign | b0 ∈ S} : Finset (Finset (Fin d))) =
                B.filter (fun T ↦ b0 ∈ T) := by
              change @Finset.filter (Finset (Fin d)) (fun S ↦ b0 ∈ S) _ B =
                B.filter (fun T ↦ b0 ∈ T)
              congr 1
            rw [hconv, hfilt, hB_card]
            omega
          convert hsum_bd.trans hrhs
        · have hne : C.banner ≠ b := fun h ↦ hb h.symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hsum_bd
          exact hsum_bd.trans (Int.natCast_nonneg _)
      elim_sum := fun C' hC' ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        change 2 ^ 4 ≤ W
        omega
      gen_chi_pos := fun _ hT ↦ by simp [st] at hT
      gen_chi_neg := fun _ hT ↦ by simp [st] at hT
      coh_chi_free_neg := fun C' hC' hsign ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at hsign
      coh_chi_free_pos := fun C' hC' _ T hT _ ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_singleton] at hT; subst hT
        change -colorSum χ S - (2 : ℝ) ^ 4 * (betaConst delta 0 : ℝ) * (χ b0 - 1 + alphaConst) ≤
          (2 : ℝ) ^ 4 * (tw delta 0 : ℝ) - (alphaConst / 2) * thPos χ S -
            (1 - alphaConst / 2) * (rConst delta 4 : ℝ)
        have hb0_val : χ b0 = 1 - alphaConst := by simp [χ, b0]
        rw [hS_chi, hS_thPos, hb0_val, hdelta12]
        simp only [alphaConst_def, betaConst_def, rConst_def, tw_zero]
        norm_num
      coh_chi_matched_neg := fun C' hC' hsign ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at hsign
      coh_chi_matched_pos := fun C' hC' _ e he ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at he
      d_bound := fun C' hC' T hT ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_singleton] at hT; subst hT
        change 4 ≤ 4 * tw delta 0
        rw [tw_zero, hdelta12]; omega }
  refine ⟨F, st, C, S, hdeg, hinv, by simp [st], by simp [C], ?_⟩
  change (delta : ℝ) + 2 - (2 : ℝ) ^ (4 + 1) <
    signVal true * colorSum χ S - (alphaConst / 2) * thSigned true χ S
  rw [signVal_true, one_mul, thSigned_true, hS_chi, hS_thPos, hdelta12, alphaConst_def]
  norm_num

/-- Concrete witness on `Fin (towerExp 11 + 1)` showing that the unscaled conclusion of
`lem:other_chi_bound` (`bf2.tex`, line 601:
$\varepsilon_i \chi(S) - \gamma \mathrm{Th}_{\varepsilon_i}(S) \le \Delta + 2 - 2^{D[S]+1}$)
fails when $\Delta + 2 - 2^{D[S]+1} < 0$, while satisfying **every** standing assumption of the
paper ($d = T(11) + 1$, $\Delta = \log^* d = 12$, $W = \mathrm{cohortSize}\, d$,
`HasMaxDegreeLe F d`, and all 14 invariants `st.Invariants F d delta W`). -/
theorem counterexample_other_chi_bound :
    ∃ (d : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X) (F : Finset (Finset X))
      (st : AlgoState X) (C : Cohort X) (S : Finset X),
      let delta := logStar d
      let W := cohortSize d
      12 ≤ delta ∧ HasMaxDegreeLe F d ∧ st.Invariants F d delta W ∧
        0 ≤ alphaConst / 2 ∧ alphaConst / 2 ≤ 1 ∧ C ∈ st.cohorts ∧ S ∈ C.sets ∧
        ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) <
          signVal C.sign * colorSum st.chi S - (alphaConst / 2) * thSigned C.sign st.chi S := by
  obtain ⟨d, hls, h65, hW32, h20W, _⟩ := exists_d_logStar_eq_twelve
  obtain ⟨F, st, C, S, hdeg, hinv, hC, hS, hlt⟩ := counterexample_other_chi_bound_aux
    hls h65 (by omega : 16 < cohortSize d) h20W
  exact ⟨d, Fin d, inferInstance, inferInstance, F, st, C, S,
    by omega, hdeg, hinv,
    by rw [alphaConst_def]; norm_num, by rw [alphaConst_def]; norm_num, hC, hS, hlt⟩

/-- Unscaled Cohort Invariant `12-` (without the `(1 - α/2)` factor on `R_D`), matching `bf2.tex`
line 451 literally. -/
def UnscaledInv12Neg {X : Type*} (st : AlgoState X) (delta : ℕ) : Prop :=
  ∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets, ¬ C.isMatched S →
    colorSum st.chi S +
      (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * (st.chi C.banner + 1 - alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * thNeg st.chi S - (rConst delta (C.defeats S) : ℝ)

/-- Unscaled Cohort Invariant `12+` (without the `(1 - α/2)` factor on `R_D`), matching `bf2.tex`
line 456 literally. -/
def UnscaledInv12Pos {X : Type*} (st : AlgoState X) (delta : ℕ) : Prop :=
  ∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets, ¬ C.isMatched S →
    -colorSum st.chi S -
      (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * (st.chi C.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * thPos st.chi S - (rConst delta (C.defeats S) : ℝ)

/-- Unscaled Cohort Invariant `13-` (without the `(1 - α/2)` factor on `R_D`), matching `bf2.tex`
line 463 literally. -/
def UnscaledInv13Neg {X : Type*} (st : AlgoState X) (delta : ℕ) : Prop :=
  ∀ C ∈ st.cohorts, C.sign = false → ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
    colorSum st.chi S + colorSum st.chi S' +
      (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
        (st.chi C.banner + 1 - alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
        (alphaConst / 2) * (thNeg st.chi S + thNeg st.chi S') -
        2 * (rConst delta (C.defeats S) : ℝ)

/-- Unscaled Cohort Invariant `13+` (without the `(1 - α/2)` factor on `R_D`), matching `bf2.tex`
line 469 literally. -/
def UnscaledInv13Pos {X : Type*} (st : AlgoState X) (delta : ℕ) : Prop :=
  ∀ C ∈ st.cohorts, C.sign = true → ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
    -colorSum st.chi S - colorSum st.chi S' -
      (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
        (st.chi C.banner - 1 + alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
        (alphaConst / 2) * (thPos st.chi S + thPos st.chi S') -
        2 * (rConst delta (C.defeats S) : ℝ)

/-- Full unscaled Invariants `1`–`14` of `bf2.tex` lines 404–474 (identical to
`AlgoState.Invariants` except that Invariants `12±` and `13±` use unscaled `rConst` /
`2 * rConst`). -/
structure AlgoState.UnscaledInvariants {X : Type*} [DecidableEq X] (st : AlgoState X)
    (F : Finset (Finset X)) (d delta W : ℕ) : Prop where
  wf : st.WellFormed F delta
  benign_bound : ∀ S ∈ st.benign, thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
  danger_bound : ∀ S ∈ F, floatSize st.chi S ≤ d → thMax st.chi S ≤ 2 * (d : ℝ)
  banner_mem : ∀ C ∈ st.cohorts, ∀ S ∈ C.sets, C.banner ∈ S
  eq_matching : ∀ C ∈ st.cohorts, ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, C.defeats S = C.defeats S'
  small_size : ∀ C ∈ st.cohorts, ∀ S ∈ C.sets,
    floatSize st.chi S + 2 ^ (C.defeats S) ≤ d + 1
  other_threat_pos : ∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets,
    thPos st.chi S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)
  other_threat_neg : ∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets,
    thNeg st.chi S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)
  banner_cnt : ∀ b : X,
    have := Classical.decEq X
    ((st.cohorts.filter fun C ↦ decide (C.banner = b)).map
      fun C ↦ (W : ℤ) - (C.sets.card : ℤ)).sum ≤
      ((st.benign.filter fun S ↦ b ∈ S).card : ℤ)
  elim_sum : ∀ C ∈ st.cohorts, (∑ S ∈ C.sets, 2 ^ (C.defeats S)) ≤ W
  gen_chi_pos : ∀ S ∈ st.general,
    (2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S → d ≤ floatSize st.chi S →
      colorSum st.chi S ≤ 0) ∧
    (∀ r : ℕ, r < delta → thPos st.chi S = 2 * (d : ℝ) - (r : ℝ) →
      floatSize st.chi S ≤ d →
        colorSum st.chi S ≤ (tw delta r : ℝ) - (alphaConst / 2) * thNeg st.chi S)
  gen_chi_neg : ∀ S ∈ st.general,
    (2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S → d ≤ floatSize st.chi S →
      -colorSum st.chi S ≤ 0) ∧
    (∀ r : ℕ, r < delta → thNeg st.chi S = 2 * (d : ℝ) - (r : ℝ) →
      floatSize st.chi S ≤ d →
        -colorSum st.chi S ≤ (tw delta r : ℝ) - (alphaConst / 2) * thPos st.chi S)
  coh_chi_free_neg : UnscaledInv12Neg st delta
  coh_chi_free_pos : UnscaledInv12Pos st delta
  coh_chi_matched_neg : UnscaledInv13Neg st delta
  coh_chi_matched_pos : UnscaledInv13Pos st delta
  d_bound : ∀ C ∈ st.cohorts, ∀ S ∈ C.sets, C.defeats S ≤ 4 * tw delta C.r

private lemma counterexample_step6_unscaled_rConst_aux {d delta W : ℕ}
    (hdelta12 : delta = 12) (hd_big : 65536 < d) (hW_gt32 : 32 < W) (hW_le : W * 110592 ≤ d) :
    ∃ (F : Finset (Finset (Fin (5 * d)))) (st st' : AlgoState (Fin (5 * d))),
      HasMaxDegreeLe F d ∧
        st.UnscaledInvariants F d delta W ∧
        AlgoStep F d delta W st st' ∧
        ¬ UnscaledInv12Neg st' delta ∧
        ¬ st'.UnscaledInvariants F d delta W := by
  classical
  let N := 5 * d
  have h4d_W : 4 * d + 650 + (W - 2) ≤ N := by omega
  let b0 : Fin N := ⟨0, by omega⟩
  let S' : Finset (Fin N) := intervalFinset N 0 20 (by omega)
  let S_fr : Finset (Fin N) := intervalFinset N 20 (d + 40) (by omega)
  let S_z : Finset (Fin N) := intervalFinset N (d + 40) (d + 640) (by omega)
  let S_neg : Finset (Fin N) := intervalFinset N (d + 640) (2 * d + 8) (by omega)
  let T_pos : Finset (Fin N) := intervalFinset N (2 * d + 8) (4 * d + 650) (by omega)
  let S : Finset (Fin N) := insert b0 (S_fr ∪ S_z ∪ S_neg)
  let T : Finset (Fin N) := S_neg ∪ T_pos
  let bSet (i : Fin (W - 2)) : Finset (Fin N) := {b0, ⟨4 * d + 650 + i.1, by omega⟩}
  let B : Finset (Finset (Fin N)) := Finset.univ.image bSet
  let F : Finset (Finset (Fin N)) := {S, S', T} ∪ B
  let cNeg : ℝ := -((d : ℝ) - 647.125) / ((d : ℝ) - 632)
  let cPos : ℝ := ((d : ℝ) - 647.125) / (2 * (d : ℝ) + 642)
  let χ : Fin N → ℝ := fun x ↦
    if x.1 = 0 then -(1 - alphaConst)
    else if x.1 < 20 then 1
    else if x.1 < d + 40 then 1
    else if x.1 < d + 640 then 0
    else if x.1 < 2 * d + 8 then cNeg
    else if x.1 < 4 * d + 650 then cPos
    else 0
  let C : Cohort (Fin N) :=
    { sets := {S, S'}
      banner := b0
      sign := false
      r := 0
      matching := {s(S, S')}
      defeats := fun _ ↦ 4 }
  let st : AlgoState (Fin N) :=
    { chi := χ
      benign := B
      general := {T}
      cohorts := [C] }
  have hcNeg_bounds : -1 < cNeg ∧ cNeg < -(1 - alphaConst) := by
    have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
    dsimp [cNeg]
    rw [alphaConst_def]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hcPos_bounds : 0 < cPos ∧ cPos < 1 - alphaConst := by
    have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
    dsimp [cPos]
    rw [alphaConst_def]
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hχ_bnd : ∀ x : Fin N, |χ x| ≤ 1 := by
    intro x
    dsimp [χ]
    split_ifs <;> rw [abs_le]
    · rw [alphaConst_def]; constructor <;> norm_num
    · constructor <;> norm_num
    · constructor <;> norm_num
    · constructor <;> norm_num
    · constructor <;> linarith [hcNeg_bounds.1, hcNeg_bounds.2]
    · constructor <;> linarith [hcPos_bounds.1, hcPos_bounds.2]
    · constructor <;> norm_num
  have hfr_iff : ∀ x : Fin N, isFrozenAt χ x ↔ 1 ≤ x.1 ∧ x.1 < d + 40 := by
    intro x
    rw [isFrozenAt_iff]
    by_cases h0 : x.1 = 0
    · have hc : χ x = -(1 - alphaConst) := by dsimp [χ]; simp [h0]
      rw [hc, alphaConst_def]
      constructor
      · intro h; norm_num at h
      · intro h; omega
    · by_cases h20 : x.1 < 20
      · have hc : χ x = 1 := by dsimp [χ]; simp [h0, h20]
        rw [hc]
        exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ Or.inl rfl⟩
      · by_cases hd40 : x.1 < d + 40
        · have hc : χ x = 1 := by dsimp [χ]; simp [h0, h20, hd40]
          rw [hc]
          exact ⟨fun _ ↦ ⟨by omega, hd40⟩, fun _ ↦ Or.inl rfl⟩
        · have hnot : ¬ (1 ≤ x.1 ∧ x.1 < d + 40) := by omega
          by_cases hd640 : x.1 < d + 640
          · have hc : χ x = 0 := by dsimp [χ]; simp [h0, h20, hd40, hd640]
            rw [hc]
            exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hnot⟩
          · by_cases h2d : x.1 < 2 * d + 8
            · have hc : χ x = cNeg := by dsimp [χ]; simp [h0, h20, hd40, hd640, h2d]
              rw [hc]
              refine ⟨fun h ↦ ?_, fun h ↦ absurd h hnot⟩
              rcases h with h1 | hm1
              · linarith [hcNeg_bounds.2,
                  show (1 - alphaConst : ℝ) = 3 / 4 by rw [alphaConst_def]; norm_num]
              · linarith [hcNeg_bounds.1]
            · by_cases h4d : x.1 < 4 * d + 650
              · have hc : χ x = cPos := by dsimp [χ]; simp [h0, h20, hd40, hd640, h2d, h4d]
                rw [hc]
                refine ⟨fun h ↦ ?_, fun h ↦ absurd h hnot⟩
                rcases h with h1 | hm1
                · linarith [hcPos_bounds.2,
                    show (1 - alphaConst : ℝ) = 3 / 4 by rw [alphaConst_def]; norm_num]
                · linarith [hcPos_bounds.1]
              · have hc : χ x = 0 := by dsimp [χ]; simp [h0, h20, hd40, hd640, h2d, h4d]
                rw [hc]
                exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hnot⟩
  -- Helper membership lemmas for S, S', T, B:
  have hS_ne_S' : S ≠ S' := by
    intro heq
    have h20 : (⟨20, by omega⟩ : Fin N) ∈ S := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      rw [mem_intervalFinset (by omega)]
      change 20 ≤ 20 ∧ 20 < d + 40
      omega
    rw [heq, mem_intervalFinset (by omega)] at h20
    change 0 ≤ 20 ∧ 20 < 20 at h20
    omega
  have hmem_S_iff : ∀ x : Fin N, x ∈ S ↔
      x.1 = 0 ∨ (20 ≤ x.1 ∧ x.1 < 2 * d + 8) := by
    intro x
    simp only [S, Finset.mem_insert, Finset.mem_union]
    rw [Fin.ext_iff, mem_intervalFinset (by omega), mem_intervalFinset (by omega),
      mem_intervalFinset (by omega)]
    change x.1 = 0 ∨ ((20 ≤ x.1 ∧ x.1 < d + 40) ∨ (d + 40 ≤ x.1 ∧ x.1 < d + 640)) ∨
      (d + 640 ≤ x.1 ∧ x.1 < 2 * d + 8) ↔ x.1 = 0 ∨ (20 ≤ x.1 ∧ x.1 < 2 * d + 8)
    omega
  have hmem_T_iff : ∀ x : Fin N, x ∈ T ↔ d + 640 ≤ x.1 ∧ x.1 < 4 * d + 650 := by
    intro x
    simp only [T, Finset.mem_union]
    rw [mem_intervalFinset (by omega), mem_intervalFinset (by omega)]
    omega
  have hbSet_inj : ∀ i j : Fin (W - 2), bSet i = bSet j → i = j := by
    intro i j hij
    have hmem : (⟨4 * d + 650 + i.1, by omega⟩ : Fin N) ∈ bSet j := by
      rw [← hij]; simp [bSet]
    simp only [bSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    rcases hmem with h | h
    · have hi := i.isLt; change 4 * d + 650 + i.1 = 0 at h; omega
    · exact Fin.ext (by omega)
  have hS_not_B : S ∉ B := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨i, _, hi⟩ := hm
    have hm1 : (⟨4 * d + 650 + i.1, by omega⟩ : Fin N) ∈ S := by rw [← hi]; simp [bSet]
    rw [hmem_S_iff] at hm1
    change 4 * d + 650 + i.1 = 0 ∨ (20 ≤ 4 * d + 650 + i.1 ∧ 4 * d + 650 + i.1 < 2 * d + 8) at hm1
    omega
  have hS'_not_B : S' ∉ B := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨i, _, hi⟩ := hm
    have hm1 : (⟨4 * d + 650 + i.1, by omega⟩ : Fin N) ∈ S' := by rw [← hi]; simp [bSet]
    rw [mem_intervalFinset (by omega)] at hm1
    change 0 ≤ 4 * d + 650 + i.1 ∧ 4 * d + 650 + i.1 < 20 at hm1
    omega
  have hT_not_B : T ∉ B := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨i, _, hi⟩ := hm
    have hm0 : b0 ∈ T := by rw [← hi]; simp [bSet]
    rw [hmem_T_iff] at hm0
    change d + 640 ≤ 0 ∧ 0 < 4 * d + 650 at hm0
    omega
  have hT_ne_S : T ≠ S := by
    intro h
    have hm0 : b0 ∈ T := by rw [h, hmem_S_iff]; left; rfl
    rw [hmem_T_iff] at hm0; change d + 640 ≤ 0 ∧ 0 < 4 * d + 650 at hm0; omega
  have hT_ne_S' : T ≠ S' := by
    intro h
    have hm0 : b0 ∈ T := by
      rw [h, mem_intervalFinset (by omega)]; change 0 ≤ 0 ∧ 0 < 20; omega
    rw [hmem_T_iff] at hm0; change d + 640 ≤ 0 ∧ 0 < 4 * d + 650 at hm0; omega
  have hB_card : B.card = W - 2 := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ hbSet_inj i j h), Finset.card_univ,
      Fintype.card_fin]
  have hdeg : HasMaxDegreeLe F d := by
    intro x
    rw [vertexDegree_eq_card_filter]
    by_cases hx0 : x.1 = 0
    · have hcardF : F.card ≤ 3 + B.card := by
        calc
          F.card ≤ ({S, S', T} : Finset (Finset (Fin N))).card + B.card := Finset.card_union_le _ _
          _ ≤ 3 + B.card := Nat.add_le_add_right Finset.card_le_three _
      calc
        (F.filter fun A ↦ x ∈ A).card ≤ F.card := Finset.card_filter_le _ _
        _ ≤ 3 + (W - 2) := by omega
        _ ≤ d := by omega
    · by_cases hx4d : x.1 < 4 * d + 650
      · have hsub : F.filter (fun A ↦ x ∈ A) ⊆ {S, S', T} := by
          intro A hA
          rw [Finset.mem_filter] at hA
          rcases Finset.mem_union.mp hA.1 with h1 | hAB
          · exact h1
          · rw [Finset.mem_image] at hAB
            obtain ⟨i, _, rfl⟩ := hAB
            simp only [bSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hA
            rcases hA.2 with h | h
            · exact absurd h hx0
            · have : 4 * d + 650 + i.1 = x.1 := h.symm
              omega
        exact (Finset.card_le_card hsub).trans (Finset.card_le_three.trans (by omega))
      · have huniq : ∀ A₁ ∈ F.filter (fun A ↦ x ∈ A), ∀ A₂ ∈ F.filter (fun A ↦ x ∈ A), A₁ = A₂ := by
          intro A₁ hA₁ A₂ hA₂
          rw [Finset.mem_filter] at hA₁ hA₂
          have hmemB : ∀ A ∈ F, x ∈ A →
              ∃ i : Fin (W - 2), A = bSet i ∧ 4 * d + 650 + i.1 = x.1 := by
            intro A hAF hxA
            rcases Finset.mem_union.mp hAF with h1 | hAB
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              rcases h1 with rfl | rfl | rfl
              · rw [hmem_S_iff] at hxA; omega
              · rw [mem_intervalFinset (by omega)] at hxA; omega
              · rw [hmem_T_iff] at hxA; omega
            · rw [Finset.mem_image] at hAB
              obtain ⟨i, _, rfl⟩ := hAB
              simp only [bSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxA
              rcases hxA with h | h
              · exact absurd h hx0
              · exact ⟨i, rfl, h.symm⟩
          obtain ⟨i₁, rfl, hi₁⟩ := hmemB A₁ hA₁.1 hA₁.2
          obtain ⟨i₂, rfl, hi₂⟩ := hmemB A₂ hA₂.1 hA₂.2
          have hi : i₁ = i₂ := Fin.ext (by omega)
          rw [hi]
        exact (Finset.card_le_one.mpr huniq).trans (by omega)
  -- S' calculations:
  have hS'_fl_set : S'.filter (fun x ↦ ¬ isFrozenAt χ x) = {b0} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton, mem_intervalFinset (by omega), hfr_iff,
      Fin.ext_iff]
    change (0 ≤ x.1 ∧ x.1 < 20) ∧ ¬ (1 ≤ x.1 ∧ x.1 < d + 40) ↔ x.1 = 0
    omega
  have hS'_fr_set : S'.filter (fun x ↦ isFrozenAt χ x) = intervalFinset N 1 20 (by omega) := by
    ext x
    rw [Finset.mem_filter, mem_intervalFinset (by omega), mem_intervalFinset (by omega), hfr_iff]
    omega
  have hS'_sz : floatSize χ S' = 1 := by
    rw [floatSize_def, hS'_fl_set, Finset.card_singleton]
  have hS'_fr : frozenSum χ S' = 19 := by
    rw [frozenSum_def, hS'_fr_set]
    rw [sum_intervalFinset_const (by omega) χ 1 (fun x h1 h2 ↦ by
      dsimp [χ]; simp [show x.1 ≠ 0 by omega, h2])]
    norm_num
  have hS'_fl : floatSum χ S' = -(1 - alphaConst) := by
    rw [floatSum_def, hS'_fl_set, Finset.sum_singleton]
    dsimp [χ]; simp [b0]
  have hS'_chi : colorSum χ S' = 19 - (1 - alphaConst) := by
    rw [← frozenSum_add_floatSum, hS'_fr, hS'_fl]; ring
  have hS'_thNeg : thNeg χ S' = -18 := by
    rw [thNeg_def, hS'_sz, hS'_fr]; norm_num
  have hS'_thPos : thPos χ S' = 20 := by
    rw [thPos_def, hS'_sz, hS'_fr]; norm_num
  -- S calculations:
  have hS_fl_set : S.filter (fun x ↦ ¬ isFrozenAt χ x) = insert b0 (S_z ∪ S_neg) := by
    ext x
    rw [Finset.mem_filter, hmem_S_iff x, Finset.mem_insert, Finset.mem_union]
    rw [hfr_iff x, Fin.ext_iff,
      mem_intervalFinset (by omega), mem_intervalFinset (by omega)]
    change (x.1 = 0 ∨ 20 ≤ x.1 ∧ x.1 < 2 * d + 8) ∧ ¬ (1 ≤ x.1 ∧ x.1 < d + 40) ↔
      x.1 = 0 ∨ (d + 40 ≤ x.1 ∧ x.1 < d + 640) ∨ (d + 640 ≤ x.1 ∧ x.1 < 2 * d + 8)
    omega
  have hS_fr_set : S.filter (fun x ↦ isFrozenAt χ x) = S_fr := by
    ext x
    rw [Finset.mem_filter, hmem_S_iff, hfr_iff, mem_intervalFinset (by omega)]
    omega
  have hSz_disj : Disjoint S_z S_neg := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [mem_intervalFinset (by omega)] at h1 h2
    omega
  have hb0_not_un : b0 ∉ S_z ∪ S_neg := by
    rw [Finset.mem_union, mem_intervalFinset (by omega), mem_intervalFinset (by omega)]
    change ¬ ((d + 40 ≤ 0 ∧ 0 < d + 640) ∨ (d + 640 ≤ 0 ∧ 0 < 2 * d + 8))
    omega
  have hS_sz : floatSize χ S = d - 31 := by
    rw [floatSize_def, hS_fl_set, Finset.card_insert_of_notMem hb0_not_un,
      Finset.card_union_of_disjoint hSz_disj]
    rw [card_intervalFinset (by omega), card_intervalFinset (by omega)]
    omega
  have hS_fr : frozenSum χ S = (d : ℝ) + 20 := by
    rw [frozenSum_def, hS_fr_set]
    rw [sum_intervalFinset_const (by omega) χ 1 (fun x h1 h2 ↦ by
      dsimp [χ]
      have h0 : x.1 ≠ 0 := by omega
      have hn20 : ¬ x.1 < 20 := by omega
      simp [h0, hn20, h2])]
    have : ((d + 40 - 20 : ℕ) : ℝ) = (d : ℝ) + 20 := by
      have : d + 40 - 20 = d + 20 := by omega
      rw [this]; push_cast; ring
    rw [this, mul_one]
  have hS_neg_sum : ∑ x ∈ S_neg, χ x = -((d : ℝ) - 647.125) := by
    rw [sum_intervalFinset_const (by omega) χ cNeg (fun x h1 h2 ↦ by
      dsimp [χ]
      have h0 : x.1 ≠ 0 := by omega
      have hn20 : ¬ x.1 < 20 := by omega
      have hnd40 : ¬ x.1 < d + 40 := by omega
      have hnd640 : ¬ x.1 < d + 640 := by omega
      simp [h0, hn20, hnd40, hnd640, h2])]
    have hc : ((2 * d + 8 - (d + 640) : ℕ) : ℝ) = (d : ℝ) - 632 := by
      have hle : 640 ≤ d := by omega
      have : 2 * d + 8 - (d + 640) = d - 632 := by omega
      rw [this]
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hc]
    dsimp [cNeg]
    have hne : (d : ℝ) - 632 ≠ 0 := by
      have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
      linarith
    field_simp [hne]
  have hS_fl : floatSum χ S = -(d : ℝ) + 646.375 := by
    rw [floatSum_def, hS_fl_set, Finset.sum_insert hb0_not_un, Finset.sum_union hSz_disj]
    have hb0_val : χ b0 = -(1 - alphaConst) := by dsimp [χ]; simp [b0]
    have hSz_zero : ∑ x ∈ S_z, χ x = 0 := by
      rw [sum_intervalFinset_const (by omega) χ 0 (fun x h1 h2 ↦ by
        dsimp [χ]
        have h0 : x.1 ≠ 0 := by omega
        have hn20 : ¬ x.1 < 20 := by omega
        have hnd40 : ¬ x.1 < d + 40 := by omega
        simp [h0, hn20, hnd40, h2])]
      simp
    rw [hb0_val, hSz_zero, hS_neg_sum, alphaConst_def]
    ring
  have hS_chi : colorSum χ S = 666.375 := by
    rw [← frozenSum_add_floatSum, hS_fr, hS_fl]; ring
  have hS_thNeg : thNeg χ S = -51 := by
    rw [thNeg_def, hS_sz, hS_fr]
    have hle : 31 ≤ d := by omega
    rw [Nat.cast_sub hle]
    push_cast; ring
  have hS_thPos : thPos χ S = 2 * (d : ℝ) - 11 := by
    rw [thPos_def, hS_sz, hS_fr]
    have hle : 31 ≤ d := by omega
    rw [Nat.cast_sub hle]
    push_cast; ring
  -- T calculations:
  have hT_disj : Disjoint S_neg T_pos := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [mem_intervalFinset (by omega)] at h1 h2
    omega
  have hT_fl_set : T.filter (fun x ↦ ¬ isFrozenAt χ x) = T := by
    ext x
    rw [Finset.mem_filter, hmem_T_iff, hfr_iff]
    omega
  have hT_fr_set : T.filter (fun x ↦ isFrozenAt χ x) = ∅ := by
    ext x
    rw [Finset.mem_filter, hmem_T_iff, hfr_iff]
    simp; omega
  have hT_sz : floatSize χ T = 3 * d + 10 := by
    rw [floatSize_def, hT_fl_set, show T = S_neg ∪ T_pos from rfl,
      Finset.card_union_of_disjoint hT_disj,
      card_intervalFinset (by omega), card_intervalFinset (by omega)]
    omega
  have hT_fr : frozenSum χ T = 0 := by
    rw [frozenSum_def, hT_fr_set, Finset.sum_empty]
  have hT_pos_sum : ∑ x ∈ T_pos, χ x = (d : ℝ) - 647.125 := by
    rw [sum_intervalFinset_const (by omega) χ cPos (fun x h1 h2 ↦ by
      dsimp [χ]
      have h0 : x.1 ≠ 0 := by omega
      have hn20 : ¬ x.1 < 20 := by omega
      have hnd40 : ¬ x.1 < d + 40 := by omega
      have hnd640 : ¬ x.1 < d + 640 := by omega
      have hn2d8 : ¬ x.1 < 2 * d + 8 := by omega
      simp [h0, hn20, hnd40, hnd640, hn2d8, h2])]
    have hc : ((4 * d + 650 - (2 * d + 8) : ℕ) : ℝ) = 2 * (d : ℝ) + 642 := by
      have : 4 * d + 650 - (2 * d + 8) = 2 * d + 642 := by omega
      rw [this]; push_cast; ring
    rw [hc]
    dsimp [cPos]
    have hne : 2 * (d : ℝ) + 642 ≠ 0 := by positivity
    field_simp [hne]
  have hT_chi : colorSum χ T = 0 := by
    rw [colorSum_def, show T = S_neg ∪ T_pos from rfl, Finset.sum_union hT_disj]
    change (∑ x ∈ S_neg, χ x) + (∑ x ∈ T_pos, χ x) = 0
    rw [hS_neg_sum, hT_pos_sum]; ring
  have hT_thPos : thPos χ T = 3 * (d : ℝ) + 10 := by
    rw [thPos_def, hT_sz, hT_fr]; push_cast; ring
  have hT_thNeg : thNeg χ T = 3 * (d : ℝ) + 10 := by
    rw [thNeg_def, hT_sz, hT_fr]; push_cast; ring
  -- WellFormed & invariants:
  have hwf : st.WellFormed F delta :=
    { chi_bound := hχ_bnd
      benign_general_disj := by simp [st, hT_not_B]
      benign_cohort_disj := fun C' hC' ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        rw [Finset.disjoint_right]
        intro A hA
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · exact hS_not_B
        · exact hS'_not_B
      general_cohort_disj := fun C' hC' ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        rw [Finset.disjoint_left]
        intro A hA
        simp only [st, Finset.mem_singleton] at hA; subst hA
        simp [C, hT_ne_S, hT_ne_S']
      cohorts_pairwise_disj := by simp [st]
      cover := by
        simp only [st, C, List.foldr_cons, List.foldr_nil, Finset.union_empty]
        ext A
        simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl | rfl) | hB)
          · right; left; rfl
          · right; right; rfl
          · left; right; rfl
          · left; left; exact hB
        · rintro ((hB | rfl) | (rfl | rfl))
          · right; exact hB
          · left; right; right; rfl
          · left; left; rfl
          · left; right; left; rfl
      cohort_r_lt := fun C' hC' ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C, hdelta12]
      matching_non_diag := fun C' hC' e he ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_singleton] at he; subst he
        simpa [Sym2.mk_isDiag_iff] using hS_ne_S'
      matching_mem_sets := fun C' hC' e he A hA ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_singleton] at he; subst he
        simp only [Sym2.mem_iff] at hA
        rcases hA with rfl | rfl <;> simp [C]
      matching_disjoint := fun C' hC' ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] }
  have hben_bnd : ∀ A ∈ st.benign, thMax st.chi A ≤ 2 * (d : ℝ) - (delta : ℝ) := by
    intro A hA
    change A ∈ B at hA
    rw [Finset.mem_image] at hA
    obtain ⟨i, _, rfl⟩ := hA
    have hcard : (bSet i).card ≤ 2 := Finset.card_le_two
    have h1 : thPos χ (bSet i) ≤ 2 * ((bSet i).card : ℝ) := by
      have ha : (floatSize χ (bSet i) : ℝ) ≤ (bSet i).card := by
        exact_mod_cast floatSize_le_card χ (bSet i)
      have hb : frozenSum χ (bSet i) ≤ (bSet i).card := by
        rw [frozenSum_def]
        calc
          ∑ x ∈ (bSet i).filter (isFrozenAt χ), χ x
            ≤ ∑ x ∈ (bSet i).filter (isFrozenAt χ), |χ x| :=
              Finset.sum_le_sum fun _ _ ↦ le_abs_self _
          _ ≤ ∑ _x ∈ (bSet i).filter (isFrozenAt χ), (1 : ℝ) :=
            Finset.sum_le_sum fun x _ ↦ hχ_bnd x
          _ = ((bSet i).filter (isFrozenAt χ)).card := by simp
          _ ≤ (bSet i).card := by exact_mod_cast Finset.card_filter_le _ _
      rw [thPos_def]; linarith
    have h2 : thNeg χ (bSet i) ≤ 2 * ((bSet i).card : ℝ) := by
      have ha : (floatSize χ (bSet i) : ℝ) ≤ (bSet i).card := by
        exact_mod_cast floatSize_le_card χ (bSet i)
      have hb : -frozenSum χ (bSet i) ≤ (bSet i).card := by
        rw [frozenSum_def, ← Finset.sum_neg_distrib]
        calc
          ∑ x ∈ (bSet i).filter (isFrozenAt χ), -χ x
            ≤ ∑ x ∈ (bSet i).filter (isFrozenAt χ), |-χ x| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
          _ ≤ ∑ _x ∈ (bSet i).filter (isFrozenAt χ), (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_; simpa using hχ_bnd x
          _ = ((bSet i).filter (isFrozenAt χ)).card := by simp
          _ ≤ (bSet i).card := by exact_mod_cast Finset.card_filter_le _ _
      rw [thNeg_def]; linarith
    have hcr : ((bSet i).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
    change thMax χ (bSet i) ≤ 2 * (d : ℝ) - (delta : ℝ)
    rw [thMax_def, hdelta12, show ((12 : ℕ) : ℝ) = 12 by norm_num]
    exact max_le (by linarith) (by linarith)
  -- Preconditions for Step 6:
  have hnot1 : ¬ CanStep1 st d delta := by
    rw [canStep1_iff]
    rintro ⟨A, hA, hth⟩
    simp only [st, Finset.mem_singleton] at hA; subst hA
    change thMax χ T ≤ 2 * (d : ℝ) - (delta : ℝ) at hth
    rw [thMax_def, hT_thPos, hT_thNeg, max_self, hdelta12] at hth
    linarith
  have hnot2 : ¬ CanStep2 st := by
    rw [canStep2_iff]
    rintro ⟨C', hC', hE⟩
    simp only [st, List.mem_singleton] at hC'; subst hC'
    have hmem : S ∈ C.sets := by simp [C]
    rw [hE] at hmem; simp at hmem
  have hnot3 : ¬ CanStep3 st d delta := by
    rw [canStep3_iff]
    rintro ⟨x, hx | hx⟩
    · rw [canStep3Pos_iff] at hx
      obtain ⟨hpos, hnf, _⟩ := hx
      change 1 - alphaConst < χ x at hpos
      change ¬ isFrozenAt χ x at hnf
      dsimp [χ] at hpos
      by_cases h0 : x.1 = 0
      · simp [h0, alphaConst_def] at hpos; linarith
      · by_cases h20 : x.1 < 20
        · exact hnf ((hfr_iff x).mpr ⟨by omega, by omega⟩)
        · by_cases hd40 : x.1 < d + 40
          · exact hnf ((hfr_iff x).mpr ⟨by omega, hd40⟩)
          · by_cases hd640 : x.1 < d + 640
            · simp [h0, h20, hd40, hd640, alphaConst_def] at hpos; linarith
            · by_cases h2d : x.1 < 2 * d + 8
              · simp [h0, h20, hd40, hd640, h2d, alphaConst_def] at hpos
                linarith [hcNeg_bounds.2,
                  show (1 - alphaConst : ℝ) = 3 / 4 by rw [alphaConst_def]; norm_num]
              · by_cases h4d : x.1 < 4 * d + 650
                · simp [h0, h20, hd40, hd640, h2d, h4d] at hpos
                  linarith [hcPos_bounds.2]
                · simp [h0, h20, hd40, hd640, h2d, h4d, alphaConst_def] at hpos; linarith
    · rw [canStep3Neg_iff] at hx
      obtain ⟨hneg, _, hblk⟩ := hx
      have hblkT := hblk T (by simp [st])
      change 1 - alphaConst < -χ x at hneg
      have hxT : x ∈ T := by
        rw [hmem_T_iff]
        by_cases h0 : x.1 = 0
        · have hc : χ x = -(1 - alphaConst) := by dsimp [χ]; simp [h0]
          rw [hc, neg_neg] at hneg; linarith
        · by_cases h20 : x.1 < 20
          · have hc : χ x = 1 := by dsimp [χ]; simp [h0, h20]
            rw [hc, alphaConst_def] at hneg; linarith
          · by_cases hd40 : x.1 < d + 40
            · have hc : χ x = 1 := by dsimp [χ]; simp [h0, h20, hd40]
              rw [hc, alphaConst_def] at hneg; linarith
            · by_cases hd640 : x.1 < d + 640
              · have hc : χ x = 0 := by dsimp [χ]; simp [h0, h20, hd40, hd640]
                rw [hc, alphaConst_def] at hneg; linarith
              · by_cases h2d : x.1 < 2 * d + 8
                · omega
                · by_cases h4d : x.1 < 4 * d + 650
                  · have hc : χ x = cPos := by
                      dsimp [χ]; simp [h0, h20, hd40, hd640, h2d, h4d]
                    rw [hc] at hneg
                    linarith [hcPos_bounds.1,
                      show 0 < 1 - alphaConst by rw [alphaConst_def]; norm_num]
                  · have hc : χ x = 0 := by
                      dsimp [χ]; simp [h0, h20, hd40, hd640, h2d, h4d]
                    rw [hc, alphaConst_def] at hneg; linarith
      apply hblkT hxT
      refine ⟨by change d + 1 ≤ floatSize χ T; rw [hT_sz]; omega, ?_⟩
      change 2 * (d : ℝ) - (delta : ℝ) < thNeg χ T
      rw [hT_thNeg, hdelta12]
      have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
      linarith
  have hnot4 : ¬ CanStep4 st d delta := by
    rw [canStep4_iff]
    rintro ⟨C', hC', A, hA, hunm, _⟩
    simp only [st, List.mem_singleton] at hC'; subst hC'
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hA
    apply hunm
    rcases hA with rfl | rfl
    · exact ⟨s(S, S'), by simp [C], by simp⟩
    · exact ⟨s(S, S'), by simp [C], by simp⟩
  have hnot5 : ¬ CanStep5 st := by
    rw [canStep5_iff]
    rintro ⟨C', hC', hfr⟩
    simp only [st, List.mem_singleton] at hC'; subst hC'
    change isFrozenAt χ b0 at hfr
    rw [hfr_iff] at hfr
    simp [b0] at hfr
  have hstep6 : AlgoStep F d delta W st
      { st with
        benign := if thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
          then insert S (insert S' st.benign) else insert S' st.benign
        cohorts := [] ++ { C with
          sets := if thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
            then (C.sets.erase S').erase S else C.sets.erase S'
          matching := C.matching.erase s(S, S')
          defeats := fun A ↦ if A = S then C.defeats S + 1 else C.defeats A } :: [] } := by
    refine AlgoStep.step6 hnot1 hnot2 hnot3 hnot4 hnot5 [] [] C rfl s(S, S') (by simp [C])
      S S' rfl hS_ne_S' ?_ ?_
    · change floatSize χ S' ≤ floatSize χ S
      rw [hS'_sz, hS_sz]; omega
    · change floatSize χ S + floatSize χ S' + 2 ^ (4 + 1) - 2 ≤ d
      rw [hS'_sz, hS_sz]; omega
  let st' : AlgoState (Fin N) :=
    { st with
      benign := if thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
        then insert S (insert S' st.benign) else insert S' st.benign
      cohorts := [] ++ { C with
        sets := if thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
          then (C.sets.erase S').erase S else C.sets.erase S'
        matching := C.matching.erase s(S, S')
        defeats := fun A ↦ if A = S then C.defeats S + 1 else C.defeats A } :: [] }
  have hnot_benS : ¬ thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ) := by
    change ¬ thMax χ S ≤ 2 * (d : ℝ) - (delta : ℝ)
    rw [thMax_def, hS_thNeg, hS_thPos, hdelta12, show ((12 : ℕ) : ℝ) = 12 by norm_num]
    push Not
    exact lt_max_of_lt_right (by linarith)
  have hnot_unscaled' : ¬ UnscaledInv12Neg st' delta := by
    intro h12'
    let C' := { C with
      sets := if thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
        then (C.sets.erase S').erase S else C.sets.erase S'
      matching := C.matching.erase s(S, S')
      defeats := fun A ↦ if A = S then C.defeats S + 1 else C.defeats A }
    have hC' : C' ∈ st'.cohorts := by simp [st', C']
    have hSC' : S ∈ C'.sets := by
      simp only [C', hnot_benS, ↓reduceIte, Finset.mem_erase]
      exact ⟨hS_ne_S', by simp [C]⟩
    have hunm' : ¬ C'.isMatched S := by
      rw [Cohort.isMatched_iff]
      simp [C', C]
    have hineq := h12' C' hC' rfl S hSC' hunm'
    have hdef : C'.defeats S = 5 := by simp [C', C]
    have hcr : C'.r = 0 := by simp [C', C]
    have hchi' : st'.chi = χ := rfl
    have hban : χ C'.banner = -(1 - alphaConst) := by
      dsimp [C', C, χ]; simp [b0]
    rw [hchi'] at hineq
    rw [hdef, hcr, hban, hS_chi, hS_thNeg, hdelta12] at hineq
    simp only [betaConst_def, rConst_def, tw_zero, alphaConst_def] at hineq
    norm_num at hineq
  refine ⟨F, st, st', hdeg, ?_, hstep6, hnot_unscaled',
    fun hinv' ↦ hnot_unscaled' hinv'.coh_chi_free_neg⟩
  refine
    { wf := hwf
      benign_bound := hben_bnd
      danger_bound := fun A hA hsz ↦ by
        rcases Finset.mem_union.mp hA with hA3 | hAB
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hA3
          rcases hA3 with rfl | rfl | rfl
          · change thMax χ S ≤ 2 * (d : ℝ)
            rw [thMax_def, hS_thNeg, hS_thPos]
            have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
            exact max_le (by linarith) (by linarith)
          · change thMax χ S' ≤ 2 * (d : ℝ)
            rw [thMax_def, hS'_thNeg, hS'_thPos]
            have hdr : (65536 : ℝ) < d := by exact_mod_cast hd_big
            exact max_le (by linarith) (by linarith)
          · exfalso
            change floatSize χ T ≤ d at hsz
            rw [hT_sz] at hsz; omega
        · have hb := hben_bnd A hAB
          have hdel : (0 : ℝ) ≤ delta := Nat.cast_nonneg _
          linarith
      banner_mem := fun C' hC' A hA ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · rw [hmem_S_iff]; left; rfl
        · rw [mem_intervalFinset (by omega)]; change 0 ≤ 0 ∧ 0 < 20; omega
      eq_matching := fun C' hC' _ _ _ _ _ _ ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; rfl
      small_size := fun C' hC' A hA ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · change floatSize χ S + 2 ^ 4 ≤ d + 1; rw [hS_sz]; omega
        · change floatSize χ S' + 2 ^ 4 ≤ d + 1; rw [hS'_sz]; omega
      other_threat_pos := fun C' hC' hs ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at hs
      other_threat_neg := fun C' hC' _ A hA ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · change thNeg χ S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (4 + 1)
          rw [hS_thNeg, hdelta12]; norm_num
        · change thNeg χ S' ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (4 + 1)
          rw [hS'_thNeg, hdelta12]; norm_num
      banner_cnt := fun b ↦ by
        dsimp only
        have hcardC : C.sets.card = 2 := Finset.card_pair hS_ne_S'
        have hsum_bd :
            ((st.cohorts.filter fun D ↦ @decide (D.banner = b)
              (Classical.decEq (Fin N) D.banner b)).map
              fun D ↦ (W : ℤ) - (D.sets.card : ℤ)).sum ≤
              if C.banner = b then (W : ℤ) - 2 else 0 := by
          dsimp [st]
          rw [List.filter_cons, List.filter_nil]
          by_cases hc : C.banner = b
          · have hdt : @decide (C.banner = b) (Classical.decEq (Fin N) C.banner b) = true :=
              @decide_eq_true (C.banner = b) (Classical.decEq (Fin N) C.banner b) hc
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), hdt]
            simp [hcardC]
          · have hdf : @decide (C.banner = b) (Classical.decEq (Fin N) C.banner b) = false :=
              @decide_eq_false (C.banner = b) (Classical.decEq (Fin N) C.banner b) hc
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), hdf]
            simp
        by_cases hb : b = b0
        · subst hb
          have hmemB : ∀ A ∈ B, b0 ∈ A := by
            intro A hA
            rw [Finset.mem_image] at hA
            obtain ⟨i, _, rfl⟩ := hA
            simp [bSet]
          have hfilt : (B.filter fun A ↦ b0 ∈ A) = B := Finset.filter_true_of_mem hmemB
          have hC0 : C.banner = b0 := rfl
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hC0 h)] at hsum_bd
          change ((st.cohorts.filter fun D ↦ @decide (D.banner = b0)
            (Classical.decEq (Fin N) D.banner b0)).map
            fun D ↦ (W : ℤ) - (D.sets.card : ℤ)).sum ≤ _
          have hrhs : (W : ℤ) - 2 ≤
              (({A ∈ st.benign | b0 ∈ A} : Finset (Finset (Fin N))).card : ℤ) := by
            have hconv : ({A ∈ st.benign | b0 ∈ A} : Finset (Finset (Fin N))) =
                B.filter (fun A ↦ b0 ∈ A) := by
              change @Finset.filter (Finset (Fin N)) (fun A ↦ b0 ∈ A) _ B =
                B.filter (fun A ↦ b0 ∈ A)
              congr 1
            rw [hconv, hfilt, hB_card]
            omega
          convert hsum_bd.trans hrhs
        · have hne : C.banner ≠ b := fun h ↦ hb h.symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hsum_bd
          exact hsum_bd.trans (Int.natCast_nonneg _)
      elim_sum := fun C' hC' ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        change (∑ _A ∈ ({S, S'} : Finset (Finset (Fin N))), 2 ^ 4) ≤ W
        rw [Finset.sum_pair hS_ne_S']; omega
      gen_chi_pos := fun A hA ↦ by
        simp only [st, Finset.mem_singleton] at hA; subst hA
        refine ⟨fun _ _ ↦ by change colorSum χ T ≤ 0; rw [hT_chi], fun _ _ _ hsz ↦ ?_⟩
        change floatSize χ T ≤ d at hsz; rw [hT_sz] at hsz; omega
      gen_chi_neg := fun A hA ↦ by
        simp only [st, Finset.mem_singleton] at hA; subst hA
        refine ⟨fun _ _ ↦ by change -colorSum χ T ≤ 0; rw [hT_chi]; norm_num, fun _ _ _ hsz ↦ ?_⟩
        change floatSize χ T ≤ d at hsz; rw [hT_sz] at hsz; omega
      coh_chi_free_neg := fun C' hC' _ A hA hunm ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        exfalso; apply hunm
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> exact ⟨s(S, S'), by simp [C], by simp⟩
      coh_chi_free_pos := fun C' hC' hs ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at hs
      coh_chi_matched_neg := fun C' hC' _ e he A hA A' hA' hne ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        simp only [C, Finset.mem_singleton] at he; subst he
        simp only [Sym2.mem_iff] at hA hA'
        have hb0_val : χ b0 = -(1 - alphaConst) := by dsimp [χ]; simp [b0]
        have hsum_id : colorSum χ A + colorSum χ A' = colorSum χ S + colorSum χ S' ∧
            thNeg χ A + thNeg χ A' = thNeg χ S + thNeg χ S' := by
          rcases hA with rfl | rfl <;> rcases hA' with rfl | rfl
          · exact absurd rfl hne
          · exact ⟨rfl, rfl⟩
          · exact ⟨add_comm _ _, add_comm _ _⟩
          · exact absurd rfl hne
        change colorSum χ A + colorSum χ A' +
          (2 : ℝ) ^ (4 + 1) * (betaConst delta 0 : ℝ) * (χ b0 + 1 - alphaConst) ≤
          (2 : ℝ) ^ (4 + 1) * (tw delta 0 : ℝ) - (alphaConst / 2) * (thNeg χ A + thNeg χ A') -
            2 * (rConst delta 4 : ℝ)
        rw [hsum_id.1, hsum_id.2, hS_chi, hS'_chi, hS_thNeg, hS'_thNeg, hb0_val, hdelta12]
        simp only [betaConst_def, rConst_def, tw_zero, alphaConst_def]
        norm_num
      coh_chi_matched_pos := fun C' hC' hs ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'; simp [C] at hs
      d_bound := fun C' hC' _ _ ↦ by
        simp only [st, List.mem_singleton] at hC'; subst hC'
        change 4 ≤ 4 * tw delta 0
        rw [tw_zero, hdelta12]; omega }

/-- Concrete `AlgoStep.step6` counterexample on `Fin (5 * d)` (`d = towerExp 11 + 1`,
`delta = logStar d = 12`, `W = cohortSize d`) satisfying `HasMaxDegreeLe F d` and all fourteen
unscaled invariants `AlgoState.UnscaledInvariants F d delta W` (`bf2.tex`, lines 404–474), whose
Step 6 successor `st'` violates unscaled Invariant `12-` (`bf2.tex`, lines 885–887). -/
theorem counterexample_step6_unscaled_rConst :
    ∃ (d : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X) (F : Finset (Finset X))
      (st st' : AlgoState X),
      let delta := logStar d
      let W := cohortSize d
      12 ≤ delta ∧ HasMaxDegreeLe F d ∧
        st.UnscaledInvariants F d delta W ∧
        AlgoStep F d delta W st st' ∧
        ¬ UnscaledInv12Neg st' delta ∧
        ¬ st'.UnscaledInvariants F d delta W := by
  obtain ⟨d, hls, h65, hW32, _, hdiv⟩ := exists_d_logStar_eq_twelve
  obtain ⟨F, st, st', hdeg, hinv, hstep, hnot12, hnotinv⟩ :=
    counterexample_step6_unscaled_rConst_aux hls h65 hW32 hdiv
  exact ⟨d, Fin (5 * d), inferInstance, inferInstance, F, st, st',
    by omega, hdeg, hinv, hstep, hnot12, hnotinv⟩

/-- Repaired Lemma `lem:other_chi_bound`: retaining the factor `(1 - γ)` on
$\Delta + 2 - 2^{D[S]+1}$ makes the bound hold for all `D` and `0 ≤ γ ≤ 1`. -/
theorem repaired_other_chi_bound {X : Type*} [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {d delta W : ℕ} (hinv : st.Invariants F d delta W)
    {C : Cohort X} (hC : C ∈ st.cohorts) {S : Finset X} (hS : S ∈ C.sets)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    signVal C.sign * colorSum st.chi S - γ * thSigned C.sign st.chi S ≤
      (1 - γ) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) :=
  cohort_other_chi_bound hinv hC hS hγ0 hγ1

end Papers.arxiv_1306_6081
