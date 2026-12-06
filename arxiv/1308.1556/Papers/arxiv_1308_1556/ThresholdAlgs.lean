module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglei Song, "On the Independent Set and
   Common Subgraph Problems in Random Graphs", arXiv:1308.1556, https://arxiv.org/abs/1308.1556.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Threshold Algorithms in `TimeM ℕ` for Theorems 4.1 and 5.1

Provides computable `TimeM ℕ` integer approximations (with explicit tick accounting) for the
asymptotic threshold parameters used in Sections 4 and 5 of `arXiv:1308.1556`:

- `natLog2M`: computes `Nat.log2 n` in `Nat.log2 n + 1` ticks.
- `natSqrtM`: computes `Nat.sqrt n` by binary search in at most `Nat.log2 n + 2` ticks.
- `natCbrtCeilM`: computes `⌈m ^ (1 / 3)⌉` in at most `m + 1` ticks.
- `pow2M`: computes `2 ^ k` in `k + 1` ticks.
- `lcsThresholdM`: computes `(Nat.sqrt n + 1) * ⌈(Nat.log2 n + 1) ^ (2 / 3)⌉` in `O((log₂ n)^2)`
  ticks, satisfying `⌈n^(1/2) (log₂ n)^(2/3)⌉ ≤ ret ≤ 6 * n^(1/2) (log₂ n)^(2/3)` for all `n ≥ 2`.
- `approxBlockSizeM`: computes `2 ^ (Nat.sqrt (Nat.log2 n) + 1)` in `O(log₂ n)` ticks, satisfying
  `2 ^ √(log₂ n) ≤ ret ≤ 2 * 2 ^ √(log₂ n)` for all `n ≥ 1`.
-/

public section

namespace Papers.arxiv_1308_1556

open Cslib.Algorithms.Lean

private lemma two_pow_log2_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.log2_def]
    split_ifs with hn2
    · have h1 := ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num)) (by omega)
      rw [pow_succ']
      omega
    · have : n = 1 := by omega
      subst this
      simp

private lemma lt_two_pow_succ_log2 (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.log2_def]
    split_ifs with hn2
    · have h1 := ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num))
      rw [pow_succ']
      omega
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> norm_num

private lemma log2_le_self (n : ℕ) : Nat.log2 n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hp := two_pow_log2_le hn
    have hlt : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    omega

private lemma log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have h1 : 2 ^ Nat.log2 a < 2 ^ (Nat.log2 b + 1) :=
      lt_of_le_of_lt (le_trans (two_pow_log2_le ha) hab) (lt_two_pow_succ_log2 b)
    have h2 : Nat.log2 a < Nat.log2 b + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
    omega

/-- Compute `Nat.log2 n` in `TimeM ℕ`, charging `1` tick per halving step. -/
def natLog2M (n : ℕ) : TimeM ℕ ℕ :=
  if h : n < 2 then
    do ✓ return 0
  else
    do
      ✓
      let r ← natLog2M (n / 2)
      return (r + 1)
termination_by n
decreasing_by omega

/-- `natLog2M n` returns `Nat.log2 n`. -/
@[simp]
theorem ret_natLog2M (n : ℕ) : (natLog2M n).ret = Nat.log2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold natLog2M
    rw [Nat.log2_def]
    split_ifs with hlt hge
    · simp at hlt hge; omega
    · simp
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      rw [ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num))]
    · omega

/-- `natLog2M n` charges exactly `Nat.log2 n + 1` ticks. -/
@[simp]
theorem time_natLog2M (n : ℕ) : (natLog2M n).time = Nat.log2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold natLog2M
    rw [Nat.log2_def]
    split_ifs with hlt hge
    · omega
    · simp
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      rw [ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num))]
      omega
    · omega

/-- Binary-search step for `Nat.sqrt n` on `[lo, hi]`. -/
def natSqrtAuxM (n lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : hi ≤ lo then
    do ✓ return lo
  else
    let mid := (lo + hi + 1) / 2
    do
      ✓
      if mid * mid ≤ n then
        natSqrtAuxM n mid hi
      else
        natSqrtAuxM n lo (mid - 1)
termination_by hi - lo
decreasing_by all_goals omega

private lemma ret_natSqrtAuxM_spec (n : ℕ) :
    ∀ d lo hi : ℕ, hi - lo = d → lo ≤ hi → lo * lo ≤ n → n < (hi + 1) * (hi + 1) →
      (natSqrtAuxM n lo hi).ret = Nat.sqrt n := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi hd hle hlo hhi
    unfold natSqrtAuxM
    split_ifs with hcond
    · have hEq : lo = hi := by omega
      subst hEq
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact Nat.eq_sqrt.mpr ⟨hlo, hhi⟩
    · dsimp only
      set mid := (lo + hi + 1) / 2
      have hlo_mid : lo < mid := by omega
      have hmid_hi : mid ≤ hi := by omega
      split_ifs with hsq
      · simp only [TimeM.ret_bind]
        exact ih (hi - mid) (by omega) mid hi rfl hmid_hi hsq hhi
      · simp only [TimeM.ret_bind]
        have hlt : n < (mid - 1 + 1) * (mid - 1 + 1) := by
          have : mid - 1 + 1 = mid := by omega
          rw [this]
          omega
        exact ih (mid - 1 - lo) (by omega) lo (mid - 1) rfl (by omega) hlo hlt

private lemma time_natSqrtAuxM_le (n : ℕ) :
    ∀ d lo hi : ℕ, hi - lo = d → (natSqrtAuxM n lo hi).time ≤ Nat.log2 d + 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi hd
    unfold natSqrtAuxM
    split_ifs with hcond
    · simp
    · dsimp only
      set mid := (lo + hi + 1) / 2
      have hd1 : 1 ≤ d := by omega
      rcases Nat.eq_or_lt_of_le hd1 with rfl | hd2
      · have hhi_eq : hi = lo + 1 := by omega
        have hmid_eq : mid = hi := by dsimp only [mid]; omega
        split_ifs with hsq
        · simp only [TimeM.time_bind, TimeM.time_tick]
          unfold natSqrtAuxM
          split_ifs with hle <;> [simp; omega]
        · simp only [TimeM.time_bind, TimeM.time_tick]
          unfold natSqrtAuxM
          split_ifs with hle <;> [simp; omega]
      · have hsub1 : hi - mid ≤ d / 2 := by omega
        have hsub2 : mid - 1 - lo ≤ d / 2 := by omega
        have hlog_step : ∀ x : ℕ, x ≤ d / 2 → Nat.log2 x + 1 ≤ Nat.log2 d := by
          intro x hx
          have hd_log : Nat.log2 d = Nat.log2 (d / 2) + 1 := by
            conv_lhs => rw [Nat.log2_def]
            split_ifs with h2d
            · rfl
            · omega
          rw [hd_log]
          exact Nat.add_le_add_right (log2_mono hx) 1
        split_ifs with hsq
        · simp only [TimeM.time_bind, TimeM.time_tick]
          have h1 := ih (hi - mid) (by omega) mid hi rfl
          have h2 := hlog_step (hi - mid) hsub1
          omega
        · simp only [TimeM.time_bind, TimeM.time_tick]
          have h1 := ih (mid - 1 - lo) (by omega) lo (mid - 1) rfl
          have h2 := hlog_step (mid - 1 - lo) hsub2
          omega

/-- Compute `Nat.sqrt n` by binary search on `[0, n]` in `O(log n)` ticks. -/
def natSqrtM (n : ℕ) : TimeM ℕ ℕ :=
  natSqrtAuxM n 0 n

/-- `natSqrtM n` returns `Nat.sqrt n`. -/
@[simp]
theorem ret_natSqrtM (n : ℕ) : (natSqrtM n).ret = Nat.sqrt n := by
  refine ret_natSqrtAuxM_spec n n 0 n (by omega) (Nat.zero_le n) (by simp) ?_
  nlinarith

/-- `natSqrtM n` takes at most `Nat.log2 n + 2` ticks. -/
theorem time_natSqrtM_le (n : ℕ) : (natSqrtM n).time ≤ Nat.log2 n + 2 :=
  time_natSqrtAuxM_le n n 0 n (by omega)

/-- Linear scan for the least `k` with `m ≤ k ^ 3`. -/
def natCbrtCeilAuxM (m k : ℕ) : ℕ → TimeM ℕ ℕ
  | 0 => do ✓ return k
  | fuel + 1 => do
    ✓
    if m ≤ k * k * k then return k else natCbrtCeilAuxM m (k + 1) fuel

private lemma natCbrtCeilAuxM_spec (m : ℕ) :
    ∀ fuel k : ℕ, (∀ j < k, j * j * j < m) → m ≤ (k + fuel) ^ 3 →
      m ≤ (natCbrtCeilAuxM m k fuel).ret ^ 3 ∧
        (∀ j < (natCbrtCeilAuxM m k fuel).ret, j * j * j < m) ∧
        (natCbrtCeilAuxM m k fuel).time ≤ fuel + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hlt hle
    simp only [natCbrtCeilAuxM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [add_zero] at hle
    exact ⟨hle, hlt, le_rfl⟩
  | succ f ih =>
    intro k hlt hle
    unfold natCbrtCeilAuxM
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    split_ifs with hmk
    · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
      have hpow : k * k * k = k ^ 3 := by ring
      exact ⟨hpow ▸ hmk, hlt, by omega⟩
    · have hlt' : ∀ j < k + 1, j * j * j < m := by
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
        · exact hlt j hj'
        · omega
      have hle' : m ≤ (k + 1 + f) ^ 3 := by
        have : k + 1 + f = k + (f + 1) := by omega
        rw [this]
        exact hle
      obtain ⟨h1, h2, h3⟩ := ih (k + 1) hlt' hle'
      exact ⟨h1, h2, by omega⟩

/-- Compute `⌈m ^ (1 / 3)⌉` in `TimeM ℕ`, taking at most `m + 1` ticks. -/
def natCbrtCeilM (m : ℕ) : TimeM ℕ ℕ :=
  natCbrtCeilAuxM m 0 m

/-- Exact specification of `natCbrtCeilM m`: least `r` with `m ≤ r ^ 3`. -/
theorem natCbrtCeilM_spec (m : ℕ) :
    m ≤ (natCbrtCeilM m).ret ^ 3 ∧
      (∀ j < (natCbrtCeilM m).ret, j * j * j < m) ∧
      (natCbrtCeilM m).time ≤ m + 1 := by
  refine natCbrtCeilAuxM_spec m m 0 (fun _ h ↦ absurd h (Nat.not_lt_zero _)) ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : 1 ≤ m ^ 2 := by nlinarith
    calc
      m = m * 1 := (mul_one m).symm
      _ ≤ m * m ^ 2 := Nat.mul_le_mul_left m h1
      _ = (0 + m) ^ 3 := by ring

/-- Compute `2 ^ k` iteratively in `TimeM ℕ`, charging `k + 1` ticks. -/
def pow2M : ℕ → TimeM ℕ ℕ
  | 0 => do ✓ return 1
  | k + 1 => do
    ✓
    let r ← pow2M k
    return (2 * r)

/-- Result of `pow2M`. -/
@[simp]
theorem ret_pow2M (k : ℕ) : (pow2M k).ret = 2 ^ k := by
  induction k with
  | zero => simp [pow2M]
  | succ k ih => simp [pow2M, ih, pow_succ']

/-- Time cost of `pow2M`. -/
@[simp]
theorem time_pow2M (k : ℕ) : (pow2M k).time = k + 1 := by
  induction k with
  | zero => simp [pow2M]
  | succ k ih => simp [pow2M, ih]; omega

/-- Computable threshold `(Nat.sqrt n + 1) * ⌈(Nat.log2 n + 1) ^ (2 / 3)⌉` in `TimeM ℕ`
for Theorem 4.1 (`main.tex:528`). -/
def lcsThresholdM (n : ℕ) : TimeM ℕ ℕ := do
  let s ← natSqrtM n
  let l ← natLog2M n
  let c ← natCbrtCeilM ((l + 1) ^ 2)
  ✓ return ((s + 1) * c)

/-- For `n ≥ 2`, `(lcsThresholdM n).ret` is at least `⌈n^(1/2) * (log₂ n)^(2/3)⌉`. -/
theorem ceil_le_ret_lcsThresholdM {n : ℕ} (hn2 : 2 ≤ n) :
    Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3)) ≤
      (lcsThresholdM n).ret := by
  set c : ℕ := (natCbrtCeilM ((Nat.log2 n + 1) ^ 2)).ret
  have hret : (lcsThresholdM n).ret = (Nat.sqrt n + 1) * c := by
    simp [lcsThresholdM, c]
  rw [hret]
  refine Nat.ceil_le.mpr ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ))
    simpa using h
  have hlog_lt : Real.logb 2 (n : ℝ) < ((Nat.log2 n + 1 : ℕ) : ℝ) := by
    have hlt_nat : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_succ_log2 n
    have hlt_R : (n : ℝ) < (2 : ℝ) ^ ((Nat.log2 n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlt_nat
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hn_pos hlt_R
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have hsqrt_gt : (n : ℝ) ^ ((1 : ℝ) / 2) < ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
    have hlt_nat : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hlt_R : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by
      have h : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (by simpa [sq] using hlt_nat : n < (Nat.sqrt n + 1) ^ 2)
      simpa using h
    have hpow := Real.rpow_lt_rpow (Nat.cast_nonneg n) hlt_R (by norm_num : (0 : ℝ) < 1 / 2)
    have hrhs : (((Nat.sqrt n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
        ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    linarith
  have hc_spec := natCbrtCeilM_spec ((Nat.log2 n + 1) ^ 2)
  have hc_ge : (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) ≤ (c : ℝ) := by
    have h1 : (Real.logb 2 (n : ℝ)) ^ (2 : ℝ) ≤ (((Nat.log2 n + 1) ^ 2 : ℕ) : ℝ) := by
      have hsq : (Real.logb 2 (n : ℝ)) ^ 2 ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ (by linarith) (le_of_lt hlog_lt) 2
      simpa [Nat.cast_pow] using hsq
    have h2 : (((Nat.log2 n + 1) ^ 2 : ℕ) : ℝ) ≤ (c : ℝ) ^ (3 : ℝ) := by
      have hcR : (((Nat.log2 n + 1) ^ 2 : ℕ) : ℝ) ≤ (c : ℝ) ^ 3 := by
        exact_mod_cast hc_spec.1
      simpa using hcR
    have h13 := Real.rpow_le_rpow (by positivity) (le_trans h1 h2) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hlhs : ((Real.logb 2 (n : ℝ)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) =
        (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul (by linarith)]
      norm_num
    have hrhs : ((c : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = (c : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    linarith
  have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) ≤
      ((Nat.sqrt n + 1 : ℕ) : ℝ) * (c : ℝ) :=
    mul_le_mul (le_of_lt hsqrt_gt) hc_ge (by positivity) (Nat.cast_nonneg _)
  exact_mod_cast hmul

/-- For `n ≥ 2`, `(lcsThresholdM n).ret ≤ 6 * n^(1/2) * (log₂ n)^(2/3)`. -/
theorem ret_lcsThresholdM_le_six_mul {n : ℕ} (hn2 : 2 ≤ n) :
    ((lcsThresholdM n).ret : ℝ) ≤
      6 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3)) := by
  set c : ℕ := (natCbrtCeilM ((Nat.log2 n + 1) ^ 2)).ret
  have hret : (lcsThresholdM n).ret = (Nat.sqrt n + 1) * c := by
    simp [lcsThresholdM, c]
  rw [hret]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hnR
    simpa using h
  have hsqrt_le : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq_nat : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hsq_R : (Nat.sqrt n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) := by
      have h : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by simpa [sq] using hsq_nat)
      simpa using h
    have hr := Real.rpow_le_rpow (by positivity) hsq_R (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : ((Nat.sqrt n : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = (Nat.sqrt n : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    push_cast
    linarith
  have hlog2_le : (Nat.log2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hle_nat : 2 ^ Nat.log2 n ≤ n := two_pow_log2_le (by omega)
    have hle_R : (2 : ℝ) ^ ((Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_nat
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle_R
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hc_spec := natCbrtCeilM_spec ((Nat.log2 n + 1) ^ 2)
  change (Nat.log2 n + 1) ^ 2 ≤ c ^ 3 ∧ (∀ j < c, j * j * j < (Nat.log2 n + 1) ^ 2) ∧ _ at hc_spec
  have hc_ge2 : 2 ≤ c := by
    by_contra hlt
    have hle1 : c ≤ 1 := by omega
    have h1 : c ^ 3 ≤ 1 := Nat.pow_le_pow_left hle1 3
    have hlog_ge1_nat : 1 ≤ Nat.log2 n := by
      rw [Nat.log2_def]
      split_ifs
      omega
    have h2 : 4 ≤ (Nat.log2 n + 1) ^ 2 := by nlinarith
    have := hc_spec.1
    omega
  have hc_le : (c : ℝ) ≤ 3 * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) := by
    have hprev := hc_spec.2.1 (c - 1) (by omega)
    have hprev_R : ((c - 1 : ℕ) : ℝ) ^ (3 : ℝ) ≤ 4 * (Real.logb 2 (n : ℝ)) ^ (2 : ℝ) := by
      have h1 : ((c - 1 : ℕ) : ℝ) ^ 3 ≤ (((Nat.log2 n + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [pow_succ, mul_assoc] using le_of_lt hprev :
          (c - 1) ^ 3 ≤ (Nat.log2 n + 1) ^ 2)
      have h2 : ((Nat.log2 n + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
        push_cast; linarith
      have h3 : (((Nat.log2 n + 1) ^ 2 : ℕ) : ℝ) ≤ 4 * (Real.logb 2 (n : ℝ)) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
        have : (2 * Real.logb 2 (n : ℝ)) ^ 2 = 4 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
        push_cast at hsq ⊢
        linarith
      simpa using le_trans h1 h3
    have h13 := Real.rpow_le_rpow (by positivity) hprev_R (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hlhs : (((c - 1 : ℕ) : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = ((c - 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hrhs : (4 * (Real.logb 2 (n : ℝ)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) ≤
        2 * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by linarith)]
      have h4_le : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
        have h8 : (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
        have h := Real.rpow_le_rpow (by norm_num) h8 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have h2 : ((2 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = 2 := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hpow_nn : 0 ≤ (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) * (1 / 3)) := by positivity
      calc
        (4 : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) * (1 / 3))
            ≤ 2 * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) * (1 / 3)) :=
              mul_le_mul_of_nonneg_right h4_le hpow_nn
        _ = 2 * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) := by norm_num
    have hsub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hge1_L : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow hlog_ge1 (by norm_num)
    linarith
  have hmul : ((Nat.sqrt n + 1 : ℕ) : ℝ) * (c : ℝ) ≤
      (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (3 * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3)) :=
    mul_le_mul hsqrt_le hc_le (Nat.cast_nonneg _) (by positivity)
  push_cast at hmul ⊢
  linarith

/-- Running time of `lcsThresholdM n` for `n ≥ 2`: `≤ n ^ 5`. -/
theorem time_lcsThresholdM_le_pow5 {n : ℕ} (hn2 : 2 ≤ n) :
    (lcsThresholdM n).time ≤ n ^ 5 := by
  simp only [lcsThresholdM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
    ret_natLog2M]
  have h1 := time_natSqrtM_le n
  have h2 := time_natLog2M n
  have h3 := (natCbrtCeilM_spec ((Nat.log2 n + 1) ^ 2)).2.2
  have hlog_le : Nat.log2 n ≤ n := log2_le_self n
  have htot : (natSqrtM n).time + (natLog2M n).time +
      (natCbrtCeilM ((Nat.log2 n + 1) ^ 2)).time + 1 ≤ 8 * n ^ 2 := by
    nlinarith
  have hn3 : 8 ≤ n ^ 3 := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hn2 3)
  have hle : (natSqrtM n).time + (natLog2M n).time +
      (natCbrtCeilM ((Nat.log2 n + 1) ^ 2)).time + 1 ≤ n ^ 3 * n ^ 2 :=
    le_trans htot (Nat.mul_le_mul_right _ hn3)
  have hpow : n ^ 3 * n ^ 2 = n ^ 5 := by rw [← pow_add]
  omega

/-- Running time of `lcsThresholdM n` for `n ≥ 2` bounded as `2 ^ (5 * log₂ n)`. -/
theorem time_lcsThresholdM_le_rpow5L {n : ℕ} (hn2 : 2 ≤ n) :
    ((lcsThresholdM n).time : ℝ) ≤ (2 : ℝ) ^ (5 * Real.logb 2 (n : ℝ)) := by
  have h5 : ((lcsThresholdM n).time : ℝ) ≤ (n : ℝ) ^ 5 :=
    by exact_mod_cast time_lcsThresholdM_le_pow5 hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog5 : (n : ℝ) ^ 5 = (2 : ℝ) ^ (5 * Real.logb 2 (n : ℝ)) := by
    have hnr : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
    conv_lhs => rw [hnr]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  linarith

/-- Computable block size `2 ^ (Nat.sqrt (Nat.log2 n) + 1)` in `TimeM ℕ`
for Theorem 5.1 (`main.tex:606-607`). -/
def approxBlockSizeM (n : ℕ) : TimeM ℕ ℕ := do
  let l ← natLog2M n
  let r ← natSqrtM l
  pow2M (r + 1)

/-- `approxBlockSizeM n` returns `2 ^ (Nat.sqrt (Nat.log2 n) + 1)`. -/
@[simp]
theorem ret_approxBlockSizeM (n : ℕ) :
    (approxBlockSizeM n).ret = 2 ^ (Nat.sqrt (Nat.log2 n) + 1) := by
  simp [approxBlockSizeM]

/-- For every `n ≥ 1`, `2 ^ √(log₂ n) ≤ (approxBlockSizeM n).ret`. -/
theorem rpow_sqrt_logb_le_approxBlockSizeM {n : ℕ} (hn1 : 1 ≤ n) :
    (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) ≤ ((approxBlockSizeM n).ret : ℝ) := by
  rw [ret_approxBlockSizeM]
  have hcast : ((2 ^ (Nat.sqrt (Nat.log2 n) + 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((Nat.sqrt (Nat.log2 n) + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  rw [hcast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_lt : Real.logb 2 (n : ℝ) < ((Nat.log2 n + 1 : ℕ) : ℝ) := by
    have hlt_nat : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_succ_log2 n
    have hlt_R : (n : ℝ) < (2 : ℝ) ^ ((Nat.log2 n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlt_nat
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hn_pos hlt_R
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have hsq_nat : Nat.log2 n + 1 ≤ (Nat.sqrt (Nat.log2 n) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (Nat.log2 n)
    nlinarith
  have hsq_R : Real.logb 2 (n : ℝ) ≤ ((Nat.sqrt (Nat.log2 n) + 1 : ℕ) : ℝ) ^ 2 :=
    le_trans (le_of_lt hlog_lt) (by exact_mod_cast hsq_nat)
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hsq_R⟩

/-- For every `n ≥ 1`, `(approxBlockSizeM n).ret ≤ 2 * 2 ^ √(log₂ n)`. -/
theorem approxBlockSizeM_le_two_mul_rpow {n : ℕ} (hn1 : 1 ≤ n) :
    ((approxBlockSizeM n).ret : ℝ) ≤ 2 * (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) := by
  rw [ret_approxBlockSizeM, pow_succ']
  have hcast : ((2 * 2 ^ Nat.sqrt (Nat.log2 n) : ℕ) : ℝ) =
      2 * (2 : ℝ) ^ (Nat.sqrt (Nat.log2 n) : ℝ) := by
    push_cast
    rw [Real.rpow_natCast]
  rw [hcast]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (by norm_num)
  have hlog2_le : (Nat.log2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hle_nat : 2 ^ Nat.log2 n ≤ n := two_pow_log2_le hn1
    have hle_R : (2 : ℝ) ^ ((Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_nat
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle_R
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hsq : (Nat.sqrt (Nat.log2 n) : ℝ) ^ 2 ≤ Real.logb 2 (n : ℝ) := by
    have hnat : Nat.sqrt (Nat.log2 n) * Nat.sqrt (Nat.log2 n) ≤ Nat.log2 n :=
      Nat.sqrt_le (Nat.log2 n)
    have hR : (Nat.sqrt (Nat.log2 n) : ℝ) ^ 2 ≤ (Nat.log2 n : ℝ) := by
      exact_mod_cast (by simpa [sq] using hnat)
    exact le_trans hR hlog2_le
  exact (Real.le_sqrt_of_sq_le hsq)

/-- Running time of `approxBlockSizeM n`: `≤ 4 * n + 6`. -/
theorem time_approxBlockSizeM_le (n : ℕ) :
    (approxBlockSizeM n).time ≤ 4 * n + 6 := by
  simp only [approxBlockSizeM, TimeM.time_bind, ret_natLog2M, ret_natSqrtM, time_pow2M]
  have h1 := time_natLog2M n
  have h2 := time_natSqrtM_le (Nat.log2 n)
  have hlog_n : Nat.log2 n ≤ n := log2_le_self n
  have hlog_l : Nat.log2 (Nat.log2 n) ≤ Nat.log2 n := log2_le_self (Nat.log2 n)
  have hsqrt_l : Nat.sqrt (Nat.log2 n) ≤ Nat.log2 n := Nat.sqrt_le_self _
  omega

end Papers.arxiv_1308_1556
