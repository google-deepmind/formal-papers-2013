module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Brown, Veselin Jungić, Andrew Poelstra,
   "On Double 3-Term Arithmetic Progressions", arXiv:1304.1829 (v1),
   https://arxiv.org/abs/1304.1829v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1304_1829.Defs

import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Packed SWAR Verifier for Double 4-Term Arithmetic Progressions

This module develops and proves sound a bit-parallel SIMD-within-a-register (SWAR) verifier over
arbitrary-precision `ℕ` integers for certifying that a `2`-coloring of `[1, N]` (`N < 32768`)
contains no monochromatic double `4`-term arithmetic progression, used to prove Theorem 3
(`w*(2, 4) ≥ 30830`) of Tom Brown, Veselin Jungić, and Andrew Poelstra,
*On Double 3-Term Arithmetic Progressions*, `arXiv:1304.1829v1`, under standard Lean axioms:

1. **Packed `16`-bit lanes (`laneAt`, `pow65536`, `treePack`)**:
   encodes strictly increasing sequences in `[1, 32767]` as `16`-bit lanes (`< 32768`) inside a
   single `ℕ` with `laneAt x i = (x / 65536 ^ i) % 65536`.
2. **Sign-bit-guarded parallel subtraction (`swarCheckFast`, `swarCheckRange1024`)**:
   for each index step `d`, adds the MSB guard `32768` to every `16`-bit lane of `x / 65536 ^ d`
   before subtracting `x`, isolating every consecutive difference without cross-lane carry or
   borrow whenever lanes are `< 32768`, and checks in parallel via bitwise XOR/OR folding that no
   index `p₀` with `p₀ + 3 * d < len` has three equal consecutive step-`d` differences.
3. **Tree-structured bit-to-lane partition verifier (`verifyMatchTree256`)**:
   certifies in `O(N log N)` operations that two packed lane integers `x₀, x₁` enumerate the exact
   sorted color classes `colorClassIcc N c 0` and `colorClassIcc N c 1` of a binary coloring.

## Main declarations

- `Papers.arxiv_1304_1829.pow65536`, `Papers.arxiv_1304_1829.treePack`,
  `Papers.arxiv_1304_1829.laneAt`.
- `Papers.arxiv_1304_1829.makeMaskPair`, `Papers.arxiv_1304_1829.buildPows3`,
  `Papers.arxiv_1304_1829.swarCheckFast`, `Papers.arxiv_1304_1829.swarCheckRange1024`.
- `Papers.arxiv_1304_1829.not_listHasDoubleFourAP_of_swar`,
  `Papers.arxiv_1304_1829.verifyMatchTree256`,
  `Papers.arxiv_1304_1829.not_hasMonoDoubleArithProg_of_swar_and_match`.

## Source correspondence

Supports Theorem 3 (`BJP_Nov-AVT.tex:214-217`, `arXiv:1304.1829v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1304_1829

/-! ### 1. Base-`65536` Lane Packing and Extraction -/

/-- Pairwise base-`base` combination step for balanced `O(N log N)` integer packing. -/
@[expose] def stepPairPack (base : ℕ) : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a + base * b) :: stepPairPack base rest

/-- Balanced binary-tree evaluation of a chunk list in base `base`. -/
@[expose] def treePack (base : ℕ) : ℕ → List ℕ → ℕ
  | 0, xs => match xs with | a :: _ => a | [] => 0
  | fuel + 1, xs => treePack (base * base) fuel (stepPairPack base xs)

/-- Fast binary exponentiation `65536 ^ n` bounded by `fuel` halving steps (`2 ^ fuel > n`),
keeping all literal exponents `≤ 1` for kernel evaluation. -/
@[expose] def pow65536 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    let half := pow65536 fuel (n / 2)
    let sq := half * half
    if n % 2 == 1 then sq * 65536 else sq

/-- Exact equivalence `pow65536 fuel n = 65536 ^ n` whenever `n < 2 ^ fuel`. -/
theorem pow65536_eq_pow (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    pow65536 fuel n = 65536 ^ n := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    rfl
  | succ fuel ih =>
    simp only [pow65536]
    have hdiv : n / 2 < 2 ^ fuel := by
      rw [pow_succ] at hn
      omega
    rw [ih (n / 2) hdiv]
    have hsplit : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hcond : (n % 2 == 1) = false := by rw [hmod]; rfl
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← pow_add, show n / 2 + n / 2 = n by omega]
    · have hcond : (n % 2 == 1) = true := by rw [hmod]; rfl
      rw [hcond]
      simp only [↓reduceIte]
      rw [← pow_add, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega]

/-- Extracts the `i`-th `16`-bit lane `(x / 65536 ^ i) % 65536` of a packed integer `x`. -/
def laneAt (x i : ℕ) : ℕ :=
  (x / 65536 ^ i) % 65536

/-- Definitional equality for `laneAt`. -/
theorem laneAt_def (x i : ℕ) : laneAt x i = (x / 65536 ^ i) % 65536 := by rfl

theorem laneAt_zero (x : ℕ) : laneAt x 0 = x % 65536 := by
  simp [laneAt_def]

theorem laneAt_div_pow (x d i : ℕ) : laneAt (x / 65536 ^ d) i = laneAt x (i + d) := by
  rw [laneAt_def, laneAt_def, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm]

theorem laneAt_mod_pow (x m i : ℕ) :
    laneAt (x % 65536 ^ m) i = if i < m then laneAt x i else 0 := by
  by_cases hi : i < m
  · simp only [hi, ↓reduceIte, laneAt_def]
    obtain ⟨r, hr⟩ : ∃ r, m = i + 1 + r := ⟨m - (i + 1), by omega⟩
    have hpow : 65536 ^ m = 65536 ^ i * (65536 * 65536 ^ r) := by
      rw [hr, pow_add, pow_add, pow_one]; ring
    conv_rhs => rw [← Nat.div_add_mod x (65536 ^ m)]
    have hpos : 0 < 65536 ^ i := pow_pos (by norm_num) i
    have hrew : 65536 ^ m * (x / 65536 ^ m) + x % 65536 ^ m =
        x % 65536 ^ m + ((x / 65536 ^ m) * (65536 * 65536 ^ r)) * 65536 ^ i := by
      rw [hpow]; ring
    rw [hrew, Nat.add_mul_div_right _ _ hpos]
    have hmul : (x / 65536 ^ m) * (65536 * 65536 ^ r) =
        ((x / 65536 ^ m) * 65536 ^ r) * 65536 := by ring
    rw [hmul, Nat.add_mul_mod_self_right]
  · simp only [hi, ↓reduceIte, laneAt_def]
    have hge : m ≤ i := Nat.le_of_not_lt hi
    have hlt : x % 65536 ^ m < 65536 ^ i :=
      lt_of_lt_of_le (Nat.mod_lt _ (pow_pos (by norm_num) m))
        (Nat.pow_le_pow_right (by norm_num) hge)
    rw [Nat.div_eq_zero_iff.mpr (Or.inr hlt), Nat.zero_mod]

theorem laneAt_lt (x i : ℕ) : laneAt x i < 65536 :=
  Nat.mod_lt _ (by norm_num)

private lemma testBit_laneAt (x i b : ℕ) (hb : b < 16) :
    (laneAt x i).testBit b = x.testBit (16 * i + b) := by
  have h65536 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  rw [laneAt_def, h65536, ← pow_mul, Nat.testBit_mod_two_pow]
  simp only [hb, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

private lemma laneAt_eq_of_testBit_eq {x y : ℕ} {i : ℕ}
    (h : ∀ b < 16, x.testBit (16 * i + b) = y.testBit (16 * i + b)) :
    laneAt x i = laneAt y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 16
  · rw [testBit_laneAt x i b hb, testBit_laneAt y i b hb, h b hb]
  · have hge : 16 ≤ b := Nat.le_of_not_lt hb
    have hpow : 2 ^ 16 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hge
    have hx : laneAt x i < 2 ^ b := lt_of_lt_of_le (by simpa using laneAt_lt x i) hpow
    have hy : laneAt y i < 2 ^ b := lt_of_lt_of_le (by simpa using laneAt_lt y i) hpow
    rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

/-! ### 2. SWAR Masks and Guarded Lane Subtraction -/

/-- Recursively builds `(mask1, 65536 ^ (2 ^ fuel))` where `mask1 = ∑_{i < 2^fuel} 65536 ^ i` places
`1` in the low bit of each of the first `2 ^ fuel` `16`-bit lanes. -/
@[expose] def makeMaskPair : ℕ → ℕ × ℕ
  | 0 => (1, 65536)
  | fuel + 1 =>
    let (m, p) := makeMaskPair fuel
    (m + m * p, p * p)

private lemma makeMaskPair_snd (fuel : ℕ) :
    (makeMaskPair fuel).2 = 65536 ^ (2 ^ fuel) := by
  induction fuel with
  | zero => simp [makeMaskPair]
  | succ fuel ih =>
    simp only [makeMaskPair, ih, pow_succ, pow_mul]
    ring

private lemma makeMaskPair_fst_mul (fuel : ℕ) :
    (makeMaskPair fuel).1 * 65535 + 1 = 65536 ^ (2 ^ fuel) := by
  induction fuel with
  | zero => decide
  | succ fuel ih =>
    have hsnd := makeMaskPair_snd fuel
    simp only [makeMaskPair]
    set m := (makeMaskPair fuel).1
    set p := (makeMaskPair fuel).2
    have hp : p = 65536 ^ (2 ^ fuel) := hsnd
    have hm : m * 65535 + 1 = p := ih.trans hp.symm
    have hgoal : (m + m * p) * 65535 + 1 = p * p := by
      have h1 : (m + m * p) * 65535 + 1 + p = (m * 65535 + 1) * (1 + p) := by ring
      rw [hm] at h1
      have h2 : p * (1 + p) = p * p + p := by ring
      rw [h2] at h1
      exact Nat.add_right_cancel h1
    rw [hgoal, hp, ← pow_add]
    congr 1
    ring

private lemma laneAt_makeMaskPair_fst (fuel i : ℕ) :
    laneAt (makeMaskPair fuel).1 i = if i < 2 ^ fuel then 1 else 0 := by
  induction fuel generalizing i with
  | zero =>
    simp only [makeMaskPair, Nat.pow_zero, Nat.lt_one_iff]
    rcases eq_or_ne i 0 with rfl | hne
    · decide
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, laneAt_def]
      have hgt : 1 < 65536 ^ (k + 1) := by
        rw [pow_succ']
        have hpos : 1 ≤ 65536 ^ k := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      rw [Nat.div_eq_zero_iff.mpr (Or.inr hgt), Nat.zero_mod]
  | succ fuel ih =>
    have hsnd := makeMaskPair_snd fuel
    have hlt_m : (makeMaskPair fuel).1 < 65536 ^ (2 ^ fuel) := by
      have hm := makeMaskPair_fst_mul fuel
      omega
    simp only [makeMaskPair, hsnd]
    set m := (makeMaskPair fuel).1
    set p := 65536 ^ (2 ^ fuel)
    change laneAt (m + m * p) i = if i < 2 ^ (fuel + 1) then 1 else 0
    by_cases hi : i < 2 ^ fuel
    · have hlt2 : i < 2 ^ (fuel + 1) := by rw [pow_succ]; omega
      simp only [hlt2, ↓reduceIte]
      obtain ⟨r, hr⟩ : ∃ r, 2 ^ fuel = i + 1 + r := ⟨2 ^ fuel - (i + 1), by omega⟩
      have hp_eq : p = 65536 ^ i * (65536 * 65536 ^ r) := by
        dsimp [p]; rw [hr, pow_add, pow_add, pow_one]; ring
      have hdiv : (m + m * p) / 65536 ^ i = m / 65536 ^ i + m * (65536 * 65536 ^ r) := by
        have hpos : 0 < 65536 ^ i := pow_pos (by norm_num) i
        have heq : m + m * p = m + (m * (65536 * 65536 ^ r)) * 65536 ^ i := by
          rw [hp_eq]; ring
        rw [heq, Nat.add_mul_div_right _ _ hpos]
      have hmod : (m / 65536 ^ i + m * (65536 * 65536 ^ r)) % 65536 = (m / 65536 ^ i) % 65536 := by
        have hmul : m * (65536 * 65536 ^ r) = (m * 65536 ^ r) * 65536 := by ring
        rw [hmul, Nat.add_mul_mod_self_right]
      calc
        laneAt (m + m * p) i = (m / 65536 ^ i) % 65536 := by rw [laneAt_def, hdiv, hmod]
        _ = laneAt m i := rfl
        _ = 1 := by simp [ih i, hi]
    · have hge : 2 ^ fuel ≤ i := Nat.le_of_not_lt hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hpow : 65536 ^ (2 ^ fuel + j) = p * 65536 ^ j := by dsimp [p]; rw [pow_add]
      have hdiv1 : (m + m * p) / p = m := by
        have hp_pos : 0 < p := pow_pos (by norm_num) _
        rw [Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_zero_iff.mpr (Or.inr hlt_m), zero_add]
      have hl : laneAt (m + m * p) (2 ^ fuel + j) = laneAt m j := by
        rw [laneAt_def, hpow, ← Nat.div_div_eq_div_mul, hdiv1, ← laneAt_def]
      rw [hl, ih j]
      have htwo : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [pow_succ]; ring
      rw [htwo]
      by_cases hj : j < 2 ^ fuel <;> simp [hj]

private lemma lane_decomp_step (y i : ℕ) :
    y % 65536 ^ (i + 1) = y % 65536 ^ i + laneAt y i * 65536 ^ i := by
  have hdm := (Nat.div_add_mod (y % 65536 ^ (i + 1)) (65536 ^ i)).symm
  have hmod_mod : (y % 65536 ^ (i + 1)) % 65536 ^ i = y % 65536 ^ i :=
    Nat.mod_mod_of_dvd y (pow_dvd_pow 65536 (Nat.le_succ i))
  have hpos_i1 : 0 < 65536 ^ (i + 1) := pow_pos (by norm_num) (i + 1)
  have hlt1 : y % 65536 ^ (i + 1) < 65536 ^ (i + 1) := Nat.mod_lt y hpos_i1
  rw [pow_succ] at hlt1
  have hlt_q : (y % (65536 ^ i * 65536)) / 65536 ^ i < 65536 := Nat.div_lt_of_lt_mul hlt1
  have heq_l : (y % 65536 ^ (i + 1)) / 65536 ^ i = laneAt y i := by
    have hlt_q' : (y % 65536 ^ (i + 1)) / 65536 ^ i < 65536 := by rwa [pow_succ]
    rw [← Nat.mod_eq_of_lt hlt_q', ← laneAt_def, laneAt_mod_pow]
    simp
  rw [hmod_mod, heq_l] at hdm
  linarith

private lemma laneAt_guard (fuel i : ℕ) :
    laneAt ((makeMaskPair fuel).1 * 32768) i = if i < 2 ^ fuel then 32768 else 0 := by
  set m := (makeMaskPair fuel).1
  have htight : ∀ k, m % 65536 ^ k * 65535 < 65536 ^ k := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ihk =>
      rw [lane_decomp_step m k, pow_succ]
      have hl : laneAt m k ≤ 1 := by
        rw [laneAt_makeMaskPair_fst]
        split_ifs <;> omega
      nlinarith [pow_pos (by norm_num : 0 < 65536) k]
  have hrem_lt : (m % 65536 ^ i) * 32768 < 65536 ^ i := by
    nlinarith [htight i, pow_pos (by norm_num : 0 < 65536) i]
  have hsplit : m = 65536 ^ i * (m / 65536 ^ i) + m % 65536 ^ i := (Nat.div_add_mod m _).symm
  have hdiv : m / 65536 ^ i = 65536 * ((m / 65536 ^ i) / 65536) + laneAt m i :=
    (Nat.div_add_mod (m / 65536 ^ i) 65536).symm
  have hmul : m * 32768 =
      (m % 65536 ^ i) * 32768 +
        (((m / 65536 ^ i) / 65536) * 32768 * 65536 + laneAt m i * 32768) * 65536 ^ i := by
    conv_lhs => rw [hsplit, hdiv]
    ring
  have hpos : 0 < 65536 ^ i := pow_pos (by norm_num) i
  rw [laneAt_def, hmul, Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), zero_add,
    Nat.mul_add_mod_self_right, laneAt_makeMaskPair_fst]
  split_ifs <;> norm_num

/-- Exact isolation of `16`-bit lanes under guarded subtraction `(a + guard) - x` when every lane
`j < N` satisfies `laneAt a j < 32768`, `laneAt x j < 32768`, `laneAt guard j = 32768`, and
`a < 65536 ^ N`, `x < 65536 ^ N`. -/
private lemma laneAt_guarded_sub (a x guard N : ℕ)
    (ha_top : a < 65536 ^ N) (hx_top : x < 65536 ^ N)
    (ha : ∀ j < N, laneAt a j < 32768)
    (hx : ∀ j < N, laneAt x j < 32768)
    (hg : ∀ j < N, laneAt guard j = 32768) :
    ∀ i < N, laneAt ((a + guard) - x) i = laneAt a i + 32768 - laneAt x i := by
  have hprefix : ∀ k ≤ N,
      a % 65536 ^ k + guard % 65536 ^ k < 65536 ^ k ∧
        x % 65536 ^ k ≤ a % 65536 ^ k + guard % 65536 ^ k := by
    intro k hkN
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      obtain ⟨hsum_lt, hle⟩ := ih (by omega)
      rw [lane_decomp_step a k, lane_decomp_step guard k, lane_decomp_step x k]
      have hak := ha k (by omega)
      have hxk := hx k (by omega)
      have hgk := hg k (by omega)
      have hx_rem := Nat.mod_lt x (pow_pos (by norm_num : 0 < 65536) k)
      rw [pow_succ]
      constructor
      · nlinarith [pow_pos (by norm_num : 0 < 65536) k]
      · nlinarith [pow_pos (by norm_num : 0 < 65536) k]
  intro i hiN
  obtain ⟨hsum_i, hle_i⟩ := hprefix i (by omega)
  obtain ⟨_, hle_N⟩ := hprefix N le_rfl
  have ha_modN : a % 65536 ^ N = a := Nat.mod_eq_of_lt ha_top
  have hx_modN : x % 65536 ^ N = x := Nat.mod_eq_of_lt hx_top
  set P := 65536 ^ (i + 1)
  have hP_eq : P = 65536 ^ i * 65536 := by dsimp [P]; rw [pow_succ]
  have hsplit_ag : a + guard =
      (a % 65536 ^ i + guard % 65536 ^ i) +
        (laneAt a i + 32768) * 65536 ^ i +
        (a / P + guard / P) * P := by
    have h1 := (Nat.div_add_mod a P).symm
    have h2 := (Nat.div_add_mod guard P).symm
    dsimp [P] at h1 h2 ⊢
    rw [lane_decomp_step a i] at h1
    rw [lane_decomp_step guard i, hg i hiN] at h2
    conv_lhs => rw [h1, h2]
    ring
  have hsplit_x : x =
      x % 65536 ^ i + laneAt x i * 65536 ^ i + (x / P) * P := by
    have h1 := (Nat.div_add_mod x P).symm
    dsimp [P] at h1 ⊢
    rw [lane_decomp_step x i] at h1
    conv_lhs => rw [h1]
    ring
  have hx_hi_zero : x / P ≤ a / P + guard / P := by
    have hle_N' : x ≤ a + guard % 65536 ^ N := by rwa [hx_modN, ha_modN] at hle_N
    have hg_le : guard % 65536 ^ N ≤ guard := Nat.mod_le _ _
    have hag_ge_x : x ≤ a + guard := by omega
    obtain ⟨hsum_i1, _⟩ := hprefix (i + 1) (by omega)
    have hag_div : (a + guard) / P = a / P + guard / P := by
      have h1 := (Nat.div_add_mod a P).symm
      have h2 := (Nat.div_add_mod guard P).symm
      have heq : a + guard = (a % P + guard % P) + (a / P + guard / P) * P := by
        conv_lhs => rw [h1, h2]
        ring
      have hP_pos : 0 < P := pow_pos (by norm_num) (i + 1)
      rw [heq, Nat.add_mul_div_right _ _ hP_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr hsum_i1), zero_add]
    rw [← hag_div]
    exact Nat.div_le_div_right hag_ge_x
  set remDiff := (a % 65536 ^ i + guard % 65536 ^ i) - x % 65536 ^ i
  set midDiff := laneAt a i + 32768 - laneAt x i
  set hiDiff := (a / P + guard / P) - x / P
  have hrem_lt : remDiff < 65536 ^ i := by dsimp [remDiff]; omega
  have hmid_lt : midDiff < 65536 := by
    have := ha i hiN; have := hx i hiN; dsimp [midDiff]; omega
  have hxa : laneAt x i ≤ laneAt a i + 32768 := by have := hx i hiN; omega
  have hsub_eq : (a + guard) - x =
      remDiff + (midDiff + hiDiff * 65536) * 65536 ^ i := by
    have hadd_eq : remDiff + (midDiff + hiDiff * 65536) * 65536 ^ i + x = a + guard := by
      rw [hsplit_ag, hsplit_x, hP_eq]
      have hr_add : remDiff + x % 65536 ^ i = a % 65536 ^ i + guard % 65536 ^ i :=
        Nat.sub_add_cancel hle_i
      have hm_add : midDiff + laneAt x i = laneAt a i + 32768 :=
        Nat.sub_add_cancel hxa
      have hh_add : hiDiff + x / P = a / P + guard / P :=
        Nat.sub_add_cancel hx_hi_zero
      calc
        remDiff + (midDiff + hiDiff * 65536) * 65536 ^ i +
            (x % 65536 ^ i + laneAt x i * 65536 ^ i + x / P * (65536 ^ i * 65536))
          = (remDiff + x % 65536 ^ i) + (midDiff + laneAt x i) * 65536 ^ i +
              (hiDiff + x / P) * (65536 ^ i * 65536) := by ring
        _ = a % 65536 ^ i + guard % 65536 ^ i + (laneAt a i + 32768) * 65536 ^ i +
              (a / P + guard / P) * (65536 ^ i * 65536) := by rw [hr_add, hm_add, hh_add]
    exact Nat.sub_eq_of_eq_add hadd_eq.symm
  rw [laneAt_def, hsub_eq, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) i),
    Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt]

/-! ### 3. Fast SWAR Step, Tree Traversal, and Double 4-AP Soundness -/

/-- Builds the descending power table
`[(2^k, 65536^(2^k), (65536^(2^k))^3), ..., (1, 65536, 65536^3)]`. -/
@[expose] def buildPows3 : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(1, 65536, 65536 * 65536 * 65536)]
  | k + 1 =>
    match buildPows3 k with
    | [] => []
    | (h, hp, hp3) :: rest => (2 * h, hp * hp, hp3 * hp3) :: (h, hp, hp3) :: rest

/-- Single SWAR step testing whether a packed sequence `x` of length `len` has **no** three equal
consecutive step-`d` differences. -/
@[expose] def swarCheckLeaf (x guardMask mask1 len d pd xShift pValid : ℕ) : Bool :=
  if d == 0 || 3 * d >= len then true
  else
    let wd := (xShift + guardMask) - x
    let wd1 := wd / pd
    let wd2 := wd1 / pd
    let comb := (wd ^^^ wd1) ||| (wd1 ^^^ wd2)
    let m8 := comb ||| (comb / 256)
    let m4 := m8 ||| (m8 / 16)
    let m2 := m4 ||| (m4 / 4)
    let m1 := m2 ||| (m2 / 2)
    let target := mask1 &&& (pValid - 1)
    (m1 &&& target) == target

/-- Divide-and-conquer SWAR traversal over a power-of-`2` block of step sizes `d`, carrying
`pd = 65536 ^ lo`, `xShift = x / pd`, and `pValid = 65536 ^ (len - 3 * lo)`. -/
@[expose] def swarCheckFast (x guardMask mask1 len : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, pd, xShift, pValid => swarCheckLeaf x guardMask mask1 len d pd xShift pValid
  | (half, hp, hp3) :: rest, lo, pd, xShift, pValid =>
    if 3 * lo >= len then true
    else
      swarCheckFast x guardMask mask1 len rest lo pd xShift pValid &&
        (if 3 * (lo + half) >= len then true
         else
           swarCheckFast x guardMask mask1 len rest (lo + half) (pd * hp) (xShift / hp)
             (pValid / hp3))

/-- Checks a `1024`-step block `[lo, lo + 1024)` of `d` values on a packed sequence `x` of length
`len ≤ 16384`. -/
@[expose] def swarCheckRange1024 (x len lo : ℕ) : Bool :=
  let mask1 := (makeMaskPair 14).1
  let guardMask := mask1 * 32768
  let pd := pow65536 14 lo
  let xShift := x / pd
  let pValid := pow65536 14 (len - 3 * lo)
  swarCheckFast x guardMask mask1 len (buildPows3 9) lo pd xShift pValid

private lemma swarCheckLeaf_sound {x len d : ℕ}
    (hlen_le : len ≤ 16384)
    (hx_top : x < 65536 ^ len)
    (hx_lanes : ∀ j < len, laneAt x j < 32768)
    (hd_pos : 0 < d) (hd_lt : 3 * d < len)
    (hok : swarCheckLeaf x ((makeMaskPair 14).1 * 32768) (makeMaskPair 14).1 len d
      (65536 ^ d) (x / 65536 ^ d) (65536 ^ (len - 3 * d)) = true)
    (p₀ : ℕ) (hp₀ : p₀ + 3 * d < len) :
    ¬ (laneAt x (p₀ + d) + 32768 - laneAt x p₀ =
         laneAt x (p₀ + 2 * d) + 32768 - laneAt x (p₀ + d) ∧
       laneAt x (p₀ + 2 * d) + 32768 - laneAt x (p₀ + d) =
         laneAt x (p₀ + 3 * d) + 32768 - laneAt x (p₀ + 2 * d)) := by
  unfold swarCheckLeaf at hok
  have hcond : (d == 0 || decide (len ≤ 3 * d)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  change (if (d == 0 || decide (len ≤ 3 * d)) = true then true else _) = true at hok
  rw [hcond] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hok
  set mask1 := (makeMaskPair 14).1
  set guardMask := mask1 * 32768
  set pd := 65536 ^ d
  set wd := (x / pd + guardMask) - x
  set wd1 := wd / pd
  set wd2 := wd1 / pd
  set comb := (wd ^^^ wd1) ||| (wd1 ^^^ wd2)
  set m8 := comb ||| (comb / 256)
  set m4 := m8 ||| (m8 / 16)
  set m2 := m4 ||| (m4 / 4)
  set m1 := m2 ||| (m2 / 2)
  set pValid := 65536 ^ (len - 3 * d)
  set target := mask1 &&& (pValid - 1)
  have hp₀_valid : p₀ < len - 3 * d := by omega
  have h214 : (2 ^ 14 : ℕ) = 16384 := by norm_num
  have hp₀_14 : p₀ < 2 ^ 14 := by omega
  have hbit_mask1 : mask1.testBit (16 * p₀) = true := by
    have h0 := testBit_laneAt mask1 p₀ 0 (by omega)
    rw [Nat.add_zero] at h0
    have hl : laneAt mask1 p₀ = 1 := by
      dsimp [mask1]
      rw [laneAt_makeMaskPair_fst, ite_eq_left_iff.mpr fun hnot ↦ absurd hp₀_14 hnot]
    rw [← h0, hl]
    rfl
  have hbit_pvalid : (pValid - 1).testBit (16 * p₀) = true := by
    have hpv : pValid = 2 ^ (16 * (len - 3 * d)) := by
      dsimp [pValid]
      have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
      rw [h16, ← pow_mul]
    rw [hpv, Nat.testBit_two_pow_sub_one]
    simp [hp₀_valid]
  have hbit_target : target.testBit (16 * p₀) = true := by
    dsimp [target]
    rw [Nat.testBit_and, hbit_mask1, hbit_pvalid]
    rfl
  have hbit_m1 : m1.testBit (16 * p₀) = true := by
    have h := congrArg (fun z : ℕ ↦ z.testBit (16 * p₀)) hok
    rw [Nat.testBit_and, hbit_target, Bool.and_true] at h
    exact h
  have hex_bit : ∃ b < 16, comb.testBit (16 * p₀ + b) = true := by
    have d2 : (2 : ℕ) = 2 ^ 1 := rfl
    have d4 : (4 : ℕ) = 2 ^ 2 := rfl
    have d16 : (16 : ℕ) = 2 ^ 4 := rfl
    have d256 : (256 : ℕ) = 2 ^ 8 := rfl
    have hm1_exp : ∀ k, m1.testBit k = (m2.testBit k || m2.testBit (k + 1)) := fun k ↦ by
      dsimp [m1]; rw [d2, Nat.testBit_or, Nat.testBit_div_two_pow]
    have hm2_exp : ∀ k, m2.testBit k = (m4.testBit k || m4.testBit (k + 2)) := fun k ↦ by
      dsimp [m2]; rw [d4, Nat.testBit_or, Nat.testBit_div_two_pow]
    have hm4_exp : ∀ k, m4.testBit k = (m8.testBit k || m8.testBit (k + 4)) := fun k ↦ by
      dsimp [m4]; rw [d16, Nat.testBit_or, Nat.testBit_div_two_pow]
    have hm8_exp : ∀ k, m8.testBit k = (comb.testBit k || comb.testBit (k + 8)) := fun k ↦ by
      dsimp [m8]; rw [d256, Nat.testBit_or, Nat.testBit_div_two_pow]
    by_contra hall
    push Not at hall
    have hfalse : ∀ b < 16, comb.testBit (16 * p₀ + b) = false := fun b hb ↦
      Bool.eq_false_iff.mpr (hall b hb)
    have h8 : ∀ b < 8, m8.testBit (16 * p₀ + b) = false := fun b hb ↦ by
      rw [hm8_exp, show 16 * p₀ + b + 8 = 16 * p₀ + (b + 8) by omega,
        hfalse b (by omega), hfalse (b + 8) (by omega)]
      rfl
    have h4 : ∀ b < 4, m4.testBit (16 * p₀ + b) = false := fun b hb ↦ by
      rw [hm4_exp, show 16 * p₀ + b + 4 = 16 * p₀ + (b + 4) by omega,
        h8 b (by omega), h8 (b + 4) (by omega)]
      rfl
    have h2 : ∀ b < 2, m2.testBit (16 * p₀ + b) = false := fun b hb ↦ by
      rw [hm2_exp, show 16 * p₀ + b + 2 = 16 * p₀ + (b + 2) by omega,
        h4 b (by omega), h4 (b + 2) (by omega)]
      rfl
    have h1 : m1.testBit (16 * p₀ + 0) = false := by
      rw [hm1_exp, show 16 * p₀ + 0 + 1 = 16 * p₀ + 1 by omega,
        h2 0 (by omega), h2 1 (by omega)]
      rfl
    rw [Nat.add_zero] at h1
    rw [h1] at hbit_m1
    exact Bool.false_ne_true hbit_m1
  set M14 := 2 ^ 14
  have hM14_eq : M14 = 16384 := h214
  have hlen_M14 : len ≤ M14 := by omega
  have hwd_lanes : ∀ q < M14,
      laneAt wd q = laneAt x (q + d) + 32768 - laneAt x q := by
    intro q hq
    have h65536_gt : (0 : ℕ) < 65536 := by decide
    have hx_16384 : x < 65536 ^ M14 :=
      lt_of_lt_of_le hx_top (Nat.pow_le_pow_right h65536_gt hlen_M14)
    have hx_shift_top : x / pd < 65536 ^ M14 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hx_16384
    have hx_lanes_16384 : ∀ j < M14, laneAt x j < 32768 := by
      intro j _
      by_cases hjl : j < len
      · exact hx_lanes j hjl
      · have hzero : x / 65536 ^ j = 0 :=
          Nat.div_eq_zero_iff.mpr (Or.inr
            (lt_of_lt_of_le hx_top (Nat.pow_le_pow_right h65536_gt (Nat.le_of_not_lt hjl))))
        rw [laneAt_def, hzero]
        decide
    have ha_lanes : ∀ j < M14, laneAt (x / pd) j < 32768 := by
      intro j _
      rw [laneAt_div_pow]
      by_cases hjl : j + d < len
      · exact hx_lanes (j + d) hjl
      · have hzero : x / 65536 ^ (j + d) = 0 :=
          Nat.div_eq_zero_iff.mpr (Or.inr
            (lt_of_lt_of_le hx_top (Nat.pow_le_pow_right h65536_gt (Nat.le_of_not_lt hjl))))
        rw [laneAt_def, hzero]
        decide
    have hg_lanes : ∀ j < M14, laneAt guardMask j = 32768 := by
      intro j hj
      dsimp [guardMask, mask1]
      rw [laneAt_guard, ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot]
    have hsub := laneAt_guarded_sub (x / pd) x guardMask M14 hx_shift_top hx_16384
      ha_lanes hx_lanes_16384 hg_lanes q hq
    simpa [wd, pd, laneAt_div_pow] using hsub
  rintro ⟨heq1, heq2⟩
  obtain ⟨b, hb16, hcomb_b⟩ := hex_bit
  have hwd_p0 : laneAt wd p₀ = laneAt x (p₀ + d) + 32768 - laneAt x p₀ :=
    hwd_lanes p₀ (by omega)
  have hwd1_p0 : laneAt wd1 p₀ = laneAt x (p₀ + 2 * d) + 32768 - laneAt x (p₀ + d) := by
    dsimp [wd1, pd]
    rw [laneAt_div_pow, hwd_lanes (p₀ + d) (by omega)]
    ring_nf
  have hwd2_p0 : laneAt wd2 p₀ = laneAt x (p₀ + 3 * d) + 32768 - laneAt x (p₀ + 2 * d) := by
    dsimp [wd2, wd1, pd]
    rw [laneAt_div_pow, laneAt_div_pow, hwd_lanes (p₀ + d + d) (by omega)]
    ring_nf
  have hl1 : laneAt wd p₀ = laneAt wd1 p₀ := by rw [hwd_p0, hwd1_p0, heq1]
  have hl2 : laneAt wd1 p₀ = laneAt wd2 p₀ := by rw [hwd1_p0, hwd2_p0, heq2]
  have hb0 : wd.testBit (16 * p₀ + b) = wd1.testBit (16 * p₀ + b) := by
    rw [← testBit_laneAt wd p₀ b hb16, ← testBit_laneAt wd1 p₀ b hb16, hl1]
  have hb1 : wd1.testBit (16 * p₀ + b) = wd2.testBit (16 * p₀ + b) := by
    rw [← testBit_laneAt wd1 p₀ b hb16, ← testBit_laneAt wd2 p₀ b hb16, hl2]
  dsimp [comb] at hcomb_b
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_xor, hb0, hb1, Bool.xor_self] at hcomb_b
  exact Bool.false_ne_true hcomb_b

private lemma swarCheckLeaf_of_le {x gm m1 len d pd xShift pv : ℕ} (hle : len ≤ 3 * d) :
    swarCheckLeaf x gm m1 len d pd xShift pv = true := by
  unfold swarCheckLeaf
  have hc : (d == 0 || decide (len ≤ 3 * d)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hle
  change (if (d == 0 || decide (len ≤ 3 * d)) = true then true else _) = true
  rw [hc]; simp

private lemma buildPows3_head (k : ℕ) :
    ∃ rest, buildPows3 k =
      (2 ^ k, 65536 ^ (2 ^ k), (65536 ^ (2 ^ k)) ^ 3) :: rest := by
  induction k with
  | zero => exact ⟨[], by simp [buildPows3]⟩
  | succ m ihm =>
    rcases ihm with ⟨r, hr⟩
    refine ⟨(2 ^ m, 65536 ^ (2 ^ m), (65536 ^ (2 ^ m)) ^ 3) :: r, ?_⟩
    conv_lhs => unfold buildPows3
    rw [hr]; dsimp only
    have h1 : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
    have h2 : 65536 ^ (2 ^ m) * 65536 ^ (2 ^ m) = 65536 ^ (2 ^ (m + 1)) := by
      rw [← pow_add, pow_succ]; congr 1; ring
    have h3 : (65536 ^ (2 ^ m)) ^ 3 * (65536 ^ (2 ^ m)) ^ 3 = (65536 ^ (2 ^ (m + 1))) ^ 3 := by
      rw [← mul_pow, h2]
    rw [h1, h2, h3]

private lemma buildPows3_succ (k : ℕ) :
    buildPows3 (k + 1) =
      (2 ^ (k + 1), 65536 ^ (2 ^ (k + 1)), (65536 ^ (2 ^ (k + 1))) ^ 3) :: buildPows3 k := by
  obtain ⟨rest, hbk⟩ := buildPows3_head k
  conv_lhs => unfold buildPows3
  rw [hbk]; dsimp only
  have h1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
  have h2 : 65536 ^ (2 ^ k) * 65536 ^ (2 ^ k) = 65536 ^ (2 ^ (k + 1)) := by
    rw [← pow_add, pow_succ]; congr 1; ring
  have h3 : (65536 ^ (2 ^ k)) ^ 3 * (65536 ^ (2 ^ k)) ^ 3 = (65536 ^ (2 ^ (k + 1))) ^ 3 := by
    rw [← mul_pow, h2]
  rw [h1, h2, h3]

private lemma buildPows3_spec (k : ℕ) :
    ∃ topSpan : ℕ, topSpan = 2 ^ (k + 1) ∧
      ∀ (x gm m1 len lo : ℕ),
        swarCheckFast x gm m1 len (buildPows3 k) lo (65536 ^ lo) (x / 65536 ^ lo)
          (65536 ^ (len - 3 * lo)) = true →
        ∀ d, lo ≤ d → d < lo + topSpan →
          swarCheckLeaf x gm m1 len d (65536 ^ d) (x / 65536 ^ d)
            (65536 ^ (len - 3 * d)) = true := by
  induction k with
  | zero =>
    refine ⟨2, rfl, fun x gm m1 len lo hok d hlo hhi ↦ ?_⟩
    simp only [buildPows3, swarCheckFast] at hok
    by_cases h3lo : len ≤ 3 * lo
    · exact swarCheckLeaf_of_le (by omega)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3lo, Bool.and_eq_true] at hok
      obtain ⟨hokL, hokR⟩ := hok
      rcases (by omega : d = lo ∨ d = lo + 1) with rfl | rfl
      · exact hokL
      · by_cases h3hi : len ≤ 3 * (lo + 1)
        · exact swarCheckLeaf_of_le h3hi
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3hi] at hokR
          have hpd : 65536 ^ lo * 65536 = 65536 ^ (lo + 1) := by rw [pow_succ]
          have hxs : x / 65536 ^ lo / 65536 = x / 65536 ^ (lo + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ]
          have hpv : 65536 ^ (len - 3 * lo) / (65536 * 65536 * 65536) =
              65536 ^ (len - 3 * (lo + 1)) := by
            have hsub : len - 3 * lo = (len - 3 * (lo + 1)) + 3 := by omega
            have hcube : (65536 * 65536 * 65536 : ℕ) = 65536 ^ 3 := by ring
            rw [hsub, pow_add, hcube, Nat.mul_div_cancel _ (pow_pos (by norm_num) 3)]
          rwa [hpd, hxs, hpv] at hokR
  | succ k ih =>
    obtain ⟨_, hspan_k, hspec_k⟩ := ih
    refine ⟨2 ^ (k + 2), rfl, fun x gm m1 len lo hok d hlo hhi ↦ ?_⟩
    rw [buildPows3_succ k] at hok
    simp only [swarCheckFast] at hok
    by_cases h3lo : len ≤ 3 * lo
    · exact swarCheckLeaf_of_le (by omega)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3lo, Bool.and_eq_true] at hok
      obtain ⟨hokL, hokR⟩ := hok
      by_cases hd_mid : d < lo + 2 ^ (k + 1)
      · exact hspec_k x gm m1 len lo hokL d hlo (hspan_k ▸ hd_mid)
      · have hge_mid : lo + 2 ^ (k + 1) ≤ d := Nat.le_of_not_lt hd_mid
        by_cases h3mid : len ≤ 3 * (lo + 2 ^ (k + 1))
        · exact swarCheckLeaf_of_le (by omega)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3mid] at hokR
          have hpd : 65536 ^ lo * 65536 ^ (2 ^ (k + 1)) = 65536 ^ (lo + 2 ^ (k + 1)) := by
            rw [← pow_add]
          have hxs : x / 65536 ^ lo / 65536 ^ (2 ^ (k + 1)) = x / 65536 ^ (lo + 2 ^ (k + 1)) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add]
          have hpv : 65536 ^ (len - 3 * lo) / (65536 ^ (2 ^ (k + 1))) ^ 3 =
              65536 ^ (len - 3 * (lo + 2 ^ (k + 1))) := by
            have hsub : len - 3 * lo = (len - 3 * (lo + 2 ^ (k + 1))) + 3 * 2 ^ (k + 1) := by omega
            have hpow3 : (65536 ^ (2 ^ (k + 1))) ^ 3 = 65536 ^ (3 * 2 ^ (k + 1)) := by
              rw [← pow_mul, mul_comm]
            rw [hsub, pow_add, hpow3, Nat.mul_div_cancel _ (pow_pos (by norm_num) _)]
          rw [hpd, hxs, hpv] at hokR
          have hhi' : d < (lo + 2 ^ (k + 1)) + 2 ^ (k + 1) := by
            have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
            omega
          exact hspec_k x gm m1 len (lo + 2 ^ (k + 1)) hokR d hge_mid (hspan_k ▸ hhi')

/-- **SWAR Soundness Theorem**: if `x` packs `len < 16384` lanes `< 32768` (`x < 65536 ^ len`) and
all six `1024`-step blocks (`0, 1024, 2048, 3072, 4096, 5120`) evaluate to `true`, then the
unpacked list `[laneAt x 0, ..., laneAt x (len - 1)]` contains **no** double `4`-term arithmetic
progression. -/
theorem not_listHasDoubleFourAP_of_swar {x len : ℕ}
    (hlen_lt : len < 16384)
    (hx_top : x < 65536 ^ len)
    (hx_lanes : ∀ j < len, laneAt x j < 32768)
    (hs0 : swarCheckRange1024 x len 0 = true)
    (hs1 : swarCheckRange1024 x len 1024 = true)
    (hs2 : swarCheckRange1024 x len 2048 = true)
    (hs3 : swarCheckRange1024 x len 3072 = true)
    (hs4 : swarCheckRange1024 x len 4096 = true)
    (hs5 : swarCheckRange1024 x len 5120 = true) :
    ¬ ListHasDoubleArithProg 4 (List.ofFn fun i : Fin len ↦ laneAt x i.1) := by
  rw [listHasDoubleArithProg_iff]
  rintro ⟨p₀, d, a₀, Δ, hd_pos, _, hap⟩
  obtain ⟨h0, e0⟩ := hap 0 (by omega)
  obtain ⟨h1, e1⟩ := hap 1 (by omega)
  obtain ⟨h2, e2⟩ := hap 2 (by omega)
  obtain ⟨h3, e3⟩ := hap 3 (by omega)
  simp only [List.length_ofFn, List.getElem_ofFn, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    at h0 h1 h2 h3 e0 e1 e2 e3
  have hd_lt : 3 * d < len := by omega
  have hd_bound : d < 6144 := by omega
  have hleaf : swarCheckLeaf x ((makeMaskPair 14).1 * 32768) (makeMaskPair 14).1 len d
      (65536 ^ d) (x / 65536 ^ d) (65536 ^ (len - 3 * d)) = true := by
    obtain ⟨_, hspan, hspec⟩ := buildPows3_spec 9
    have hspan_eq : (2 ^ (9 + 1) : ℕ) = 1024 := by norm_num
    rw [hspan_eq] at hspan
    have runBlock : ∀ lo, lo ≤ 5120 → swarCheckRange1024 x len lo = true →
        lo ≤ d → d < lo + 1024 →
        swarCheckLeaf x ((makeMaskPair 14).1 * 32768) (makeMaskPair 14).1 len d
          (65536 ^ d) (x / 65536 ^ d) (65536 ^ (len - 3 * d)) = true := by
      intro lo hlo_le hok hd_lo hd_hi
      unfold swarCheckRange1024 at hok
      have h214 : (2 ^ 14 : ℕ) = 16384 := by norm_num
      have hsub_lt : len - 3 * lo < 2 ^ 14 := by omega
      rw [pow65536_eq_pow 14 lo (by omega),
        pow65536_eq_pow 14 (len - 3 * lo) hsub_lt] at hok
      exact hspec x _ _ len lo hok d hd_lo (hspan ▸ hd_hi)
    by_cases h1024 : d < 1024
    · exact runBlock 0 (by omega) hs0 (by omega) h1024
    · by_cases h2048 : d < 2048
      · exact runBlock 1024 (by omega) hs1 (by omega) h2048
      · by_cases h3072 : d < 3072
        · exact runBlock 2048 (by omega) hs2 (by omega) h3072
        · by_cases h4096 : d < 4096
          · exact runBlock 3072 (by omega) hs3 (by omega) h4096
          · by_cases h5120 : d < 5120
            · exact runBlock 4096 (by omega) hs4 (by omega) h5120
            · exact runBlock 5120 (by omega) hs5 (by omega) hd_bound
  refine swarCheckLeaf_sound (le_of_lt hlen_lt) hx_top hx_lanes hd_pos hd_lt hleaf p₀ h3 ⟨?_, ?_⟩
  · rw [e0, e1, e2]; omega
  · rw [e1, e2, e3]; omega

/-! ### 4. Bit-to-Lane Partition Verifier and Bridge to `colorClassIcc` -/

/-- Single position check matching `1`-indexed position `pos ≤ limit` with bit `bit ∈ {0, 1}`
against the head `16`-bit lane of `rx0` (when `bit = 0`) or `rx1` (when `bit = 1`). -/
@[expose] def stepMatchBit (limit pos bit rx0 rx1 : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  if pos > limit then (true, rx0, rx1, 0, 0)
  else if bit == 1 then (rx1 % 65536 == pos, rx0, rx1 / 65536, 0, 1)
  else (rx0 % 65536 == pos, rx0 / 65536, rx1, 1, 0)

/-- Checks `8` consecutive positions `[lo + 1, lo + 8]` from byte `b`. -/
@[expose] def checkMatchByte (limit lo b rx0 rx1 : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  let (o0, x0, x1, a0, b0) := stepMatchBit limit (lo + 1) (b % 2) rx0 rx1
  let (o1, x0, x1, a1, b1) := stepMatchBit limit (lo + 2) ((b / 2) % 2) x0 x1
  let (o2, x0, x1, a2, b2) := stepMatchBit limit (lo + 3) ((b / 4) % 2) x0 x1
  let (o3, x0, x1, a3, b3) := stepMatchBit limit (lo + 4) ((b / 8) % 2) x0 x1
  let (o4, x0, x1, a4, b4) := stepMatchBit limit (lo + 5) ((b / 16) % 2) x0 x1
  let (o5, x0, x1, a5, b5) := stepMatchBit limit (lo + 6) ((b / 32) % 2) x0 x1
  let (o6, x0, x1, a6, b6) := stepMatchBit limit (lo + 7) ((b / 64) % 2) x0 x1
  let (o7, x0, x1, a7, b7) := stepMatchBit limit (lo + 8) ((b / 128) % 2) x0 x1
  (o0 && o1 && o2 && o3 && o4 && o5 && o6 && o7,
   x0, x1, a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7,
   b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7)

/-- Binary-tree check over `8 * 2 ^ k` bits (`k ≤ 5`, up to `256` bits). -/
@[expose] def checkMatchTreeByte (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | 0, lo, b, rx0, rx1 => checkMatchByte limit lo b rx0 rx1
  | k + 1, lo, b, rx0, rx1 =>
    let b64 := (65536 * 65536) * (65536 * 65536)
    let span := 8 * (2 ^ k)
    let split := match k with
      | 0 => 256
      | 1 => 65536
      | 2 => 65536 * 65536
      | 3 => b64
      | _ => b64 * b64
    let (okL, rx0L, rx1L, aL, bL) := checkMatchTreeByte limit k lo (b % split) rx0 rx1
    if !okL then (false, rx0L, rx1L, aL, bL)
    else
      let (okR, rx0R, rx1R, aR, bR) := checkMatchTreeByte limit k (lo + span) (b / split) rx0L rx1L
      (okR, rx0R, rx1R, aL + aR, bL + bR)

/-- Builds `(span, 2^span, 65536^span)` bases starting at `span = 256`. -/
@[expose] def buildSpanBases256 : ℕ → List (ℕ × ℕ × ℕ)
  | 0 =>
    let b64 := (65536 * 65536) * (65536 * 65536)
    [(256, (b64 * b64) * (b64 * b64), pow65536 9 256)]
  | k + 1 =>
    match buildSpanBases256 k with
    | [] => []
    | (s, bb, lc) :: rest => (2 * s, bb * bb, lc * lc) :: (s, bb, lc) :: rest

/-- `O(N log N)` tree verifier checking that `bits` on `[0, limit)` partitions `[1, limit]` into the
packed lane sequences `wx0` and `wx1`, returning `(ok, count0, count1)`. -/
@[expose] def verifyMatchTree256 (limit : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | [], lo, b, wx0, wx1 =>
    let (ok, _, _, a, c) := checkMatchTreeByte limit 5 lo b wx0 wx1
    (ok, a, c)
  | (s, bb, lc) :: rest, lo, b, wx0, wx1 =>
    if lo >= limit then (true, 0, 0)
    else
      let (okL, aL, bL) := verifyMatchTree256 limit rest lo (b % bb) (wx0 % lc) (wx1 % lc)
      if !okL then (false, 0, 0)
      else
        let p0L := pow65536 15 aL
        let p1L := pow65536 15 bL
        let (okR, aR, bR) :=
          verifyMatchTree256 limit rest (lo + s) (b / bb) (wx0 / p0L) (wx1 / p1L)
        (okR, aL + aR, bL + bR)

/-- Semantic specification for a verified span `[lo + 1, min limit (lo + span)]`: `a` elements of
`rx0` and `c` elements of `rx1` are consumed, their lanes are strictly increasing, and every entry
lies in `[lo + 1, min limit (lo + span)]` with matching bit in `b`. -/
private structure MatchSpec (limit lo span b rx0 rx1 a c : ℕ) : Prop where
  count_sum : a + c = min limit (lo + span) - min limit lo
  mono0 : StrictMonoOn (laneAt rx0) (Set.Iio a)
  mono1 : StrictMonoOn (laneAt rx1) (Set.Iio c)
  mem0 : ∀ i < a, lo + 1 ≤ laneAt rx0 i ∧ laneAt rx0 i ≤ min limit (lo + span) ∧
    b.testBit (laneAt rx0 i - (lo + 1)) = false
  mem1 : ∀ i < c, lo + 1 ≤ laneAt rx1 i ∧ laneAt rx1 i ≤ min limit (lo + span) ∧
    b.testBit (laneAt rx1 i - (lo + 1)) = true

private lemma matchSpec_empty {limit lo span b rx0 rx1 : ℕ} (hle : limit ≤ lo) :
    MatchSpec limit lo span b rx0 rx1 0 0 :=
  { count_sum := by omega
    mono0 := fun _ hx _ _ _ ↦ by simp only [Set.mem_Iio] at hx; omega
    mono1 := fun _ hx _ _ _ ↦ by simp only [Set.mem_Iio] at hx; omega
    mem0 := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
    mem1 := fun _ hi ↦ absurd hi (Nat.not_lt_zero _) }

private lemma matchSpec_congr_lanes {limit lo span b rx0 rx0' rx1 rx1' a c : ℕ}
    (h0 : ∀ i < a, laneAt rx0 i = laneAt rx0' i)
    (h1 : ∀ i < c, laneAt rx1 i = laneAt rx1' i)
    (h : MatchSpec limit lo span b rx0 rx1 a c) :
    MatchSpec limit lo span b rx0' rx1' a c :=
  { count_sum := h.count_sum
    mono0 := fun i hi j hj hij ↦ by
      rw [← h0 i hi, ← h0 j hj]
      exact h.mono0 hi hj hij
    mono1 := fun i hi j hj hij ↦ by
      rw [← h1 i hi, ← h1 j hj]
      exact h.mono1 hi hj hij
    mem0 := fun i hi ↦ by rw [← h0 i hi]; exact h.mem0 i hi
    mem1 := fun i hi ↦ by rw [← h1 i hi]; exact h.mem1 i hi }

private lemma matchSpec_append {limit lo s₁ s₂ b bL bR rx0 rx1 aL bL_cnt aR bR_cnt : ℕ}
    (hbL : ∀ j < s₁, bL.testBit j = b.testBit j)
    (hbR : ∀ j < s₂, bR.testBit j = b.testBit (s₁ + j))
    (hL : MatchSpec limit lo s₁ bL rx0 rx1 aL bL_cnt)
    (hR : MatchSpec limit (lo + s₁) s₂ bR (rx0 / 65536 ^ aL) (rx1 / 65536 ^ bL_cnt) aR bR_cnt) :
    MatchSpec limit lo (s₁ + s₂) b rx0 rx1 (aL + aR) (bL_cnt + bR_cnt) where
  count_sum := by
    have cL := hL.count_sum
    have cR := hR.count_sum
    omega
  mono0 := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    by_cases hijL : j < aL
    · exact hL.mono0 (by omega : i < aL) hijL hij
    · by_cases hiL : i < aL
      · have hle_i := (hL.mem0 i hiL).2.1
        have hge_j := (hR.mem0 (j - aL) (by omega)).1
        rw [laneAt_div_pow, show j - aL + aL = j by omega] at hge_j
        omega
      · have hlt_sub : i - aL < j - aL := by omega
        have hm := hR.mono0 (by simp; omega : i - aL ∈ Set.Iio aR)
          (by simp; omega : j - aL ∈ Set.Iio aR) hlt_sub
        simpa only [laneAt_div_pow, show i - aL + aL = i by omega,
          show j - aL + aL = j by omega] using hm
  mono1 := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    by_cases hijL : j < bL_cnt
    · exact hL.mono1 (by omega : i < bL_cnt) hijL hij
    · by_cases hiL : i < bL_cnt
      · have hle_i := (hL.mem1 i hiL).2.1
        have hge_j := (hR.mem1 (j - bL_cnt) (by omega)).1
        rw [laneAt_div_pow, show j - bL_cnt + bL_cnt = j by omega] at hge_j
        omega
      · have hlt_sub : i - bL_cnt < j - bL_cnt := by omega
        have hm := hR.mono1 (by simp; omega : i - bL_cnt ∈ Set.Iio bR_cnt)
          (by simp; omega : j - bL_cnt ∈ Set.Iio bR_cnt) hlt_sub
        simpa only [laneAt_div_pow, show i - bL_cnt + bL_cnt = i by omega,
          show j - bL_cnt + bL_cnt = j by omega] using hm
  mem0 := by
    intro i hi
    by_cases hiL : i < aL
    · obtain ⟨h1, h2, h3⟩ := hL.mem0 i hiL
      refine ⟨h1, by omega, ?_⟩
      rw [← hbL (laneAt rx0 i - (lo + 1)) (by omega)]
      exact h3
    · obtain ⟨h1, h2, h3⟩ := hR.mem0 (i - aL) (by omega)
      rw [laneAt_div_pow, show i - aL + aL = i by omega] at h1 h2 h3
      refine ⟨by omega, by omega, ?_⟩
      have hidx : laneAt rx0 i - (lo + 1) = s₁ + (laneAt rx0 i - (lo + s₁ + 1)) := by omega
      rw [hidx, ← hbR (laneAt rx0 i - (lo + s₁ + 1)) (by omega)]
      exact h3
  mem1 := by
    intro i hi
    by_cases hiL : i < bL_cnt
    · obtain ⟨h1, h2, h3⟩ := hL.mem1 i hiL
      refine ⟨h1, by omega, ?_⟩
      rw [← hbL (laneAt rx1 i - (lo + 1)) (by omega)]
      exact h3
    · obtain ⟨h1, h2, h3⟩ := hR.mem1 (i - bL_cnt) (by omega)
      rw [laneAt_div_pow, show i - bL_cnt + bL_cnt = i by omega] at h1 h2 h3
      refine ⟨by omega, by omega, ?_⟩
      have hidx : laneAt rx1 i - (lo + 1) = s₁ + (laneAt rx1 i - (lo + s₁ + 1)) := by omega
      rw [hidx, ← hbR (laneAt rx1 i - (lo + s₁ + 1)) (by omega)]
      exact h3

private lemma stepMatchBit_spec {limit lo bit rx0 rx1 : ℕ} {ok : Bool} {rx0' rx1' a c : ℕ}
    (heq : stepMatchBit limit (lo + 1) (bit % 2) rx0 rx1 = (ok, rx0', rx1', a, c))
    (hok : ok = true) :
    rx0' = rx0 / 65536 ^ a ∧ rx1' = rx1 / 65536 ^ c ∧
      MatchSpec limit lo 1 (bit % 2) rx0 rx1 a c := by
  unfold stepMatchBit at heq
  by_cases hgt : lo + 1 > limit
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h] at heq
    injection heq with _ h2
    injection h2 with hrx0 h3
    injection h3 with hrx1 h4
    injection h4 with ha hc
    subst hrx0 hrx1 ha hc
    exact ⟨by simp, by simp, matchSpec_empty (by omega)⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt] at heq
    have hle : lo + 1 ≤ limit := Nat.le_of_not_lt hgt
    rcases Nat.mod_two_eq_zero_or_one bit with hmod | hmod
    · rw [hmod] at heq ⊢
      have hcond : ((0 : ℕ) == 1) = false := rfl
      rw [hcond] at heq
      simp only [Bool.false_eq_true, ↓reduceIte] at heq
      injection heq with hok_eq h2
      injection h2 with hrx0 h3
      injection h3 with hrx1 h4
      injection h4 with ha hc
      subst hrx0 hrx1 ha hc
      have hlane0 : laneAt rx0 0 = lo + 1 := by
        rw [hok] at hok_eq
        rw [laneAt_zero]
        exact beq_iff_eq.mp hok_eq
      refine ⟨by simp, by simp, ?_⟩
      exact
        { count_sum := by omega
          mono0 := fun i hi j hj _ ↦ by simp only [Set.mem_Iio] at hi hj; omega
          mono1 := fun _ hx _ _ _ ↦ by simp only [Set.mem_Iio] at hx; omega
          mem0 := fun i hi ↦ by
            obtain rfl : i = 0 := by omega
            rw [hlane0]
            exact ⟨le_rfl, by omega, by simp⟩
          mem1 := fun _ hi ↦ absurd hi (Nat.not_lt_zero _) }
    · rw [hmod] at heq ⊢
      have hcond : ((1 : ℕ) == 1) = true := rfl
      rw [hcond] at heq
      simp only [↓reduceIte] at heq
      injection heq with hok_eq h2
      injection h2 with hrx0 h3
      injection h3 with hrx1 h4
      injection h4 with ha hc
      subst hrx0 hrx1 ha hc
      have hlane1 : laneAt rx1 0 = lo + 1 := by
        rw [hok] at hok_eq
        rw [laneAt_zero]
        exact beq_iff_eq.mp hok_eq
      refine ⟨by simp, by simp, ?_⟩
      exact
        { count_sum := by omega
          mono0 := fun _ hx _ _ _ ↦ by simp only [Set.mem_Iio] at hx; omega
          mono1 := fun i hi j hj _ ↦ by simp only [Set.mem_Iio] at hi hj; omega
          mem0 := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
          mem1 := fun i hi ↦ by
            obtain rfl : i = 0 := by omega
            rw [hlane1]
            exact ⟨le_rfl, by omega, by simp⟩ }

private lemma testBit_mod_two_eq (x j : ℕ) (hj : j < 1) :
    (x % 2).testBit j = x.testBit j := by
  obtain rfl : j = 0 := by omega
  have h2 : (2 : ℕ) = 2 ^ 1 := rfl
  rw [h2, Nat.testBit_mod_two_pow]
  simp

private lemma stepMatchBit_chain {limit lo k b rx0 rx1 x0 x1 x0' x1' a c a' c' : ℕ} {ok : Bool}
    (hprev : x0 = rx0 / 65536 ^ a ∧ x1 = rx1 / 65536 ^ c ∧ MatchSpec limit lo k b rx0 rx1 a c)
    (heq : stepMatchBit limit (lo + (k + 1)) ((b / 2 ^ k) % 2) x0 x1 = (ok, x0', x1', a', c'))
    (hok : ok = true) :
    x0' = rx0 / 65536 ^ (a + a') ∧ x1' = rx1 / 65536 ^ (c + c') ∧
      MatchSpec limit lo (k + 1) b rx0 rx1 (a + a') (c + c') := by
  obtain ⟨hx0, hx1, sprev⟩ := hprev
  have heq' : stepMatchBit limit ((lo + k) + 1) ((b / 2 ^ k) % 2) x0 x1 =
      (ok, x0', x1', a', c') := by rwa [Nat.add_assoc]
  obtain ⟨hx0', hx1', sstep⟩ := stepMatchBit_spec heq' hok
  rw [hx0] at hx0' sstep
  rw [hx1] at hx1' sstep
  refine ⟨?_, ?_, matchSpec_append (fun _ _ ↦ rfl) (fun j hj ↦ ?_) sprev sstep⟩
  · rw [hx0', Nat.div_div_eq_div_mul, ← pow_add]
  · rw [hx1', Nat.div_div_eq_div_mul, ← pow_add]
  · rw [testBit_mod_two_eq _ j hj, Nat.testBit_div_two_pow, Nat.add_comm]

private lemma checkMatchByte_spec {limit lo b rx0 rx1 : ℕ} {ok : Bool} {rx0' rx1' a c : ℕ}
    (heq : checkMatchByte limit lo b rx0 rx1 = (ok, rx0', rx1', a, c))
    (hok : ok = true) :
    rx0' = rx0 / 65536 ^ a ∧ rx1' = rx1 / 65536 ^ c ∧
      MatchSpec limit lo 8 b rx0 rx1 a c := by
  unfold checkMatchByte at heq
  rcases h0 : stepMatchBit limit (lo + 1) (b % 2) rx0 rx1 with ⟨o0, x0_1, x1_1, a0, b0⟩
  rw [h0] at heq; dsimp only at heq
  rcases h1 : stepMatchBit limit (lo + 2) (b / 2 % 2) x0_1 x1_1 with ⟨o1, x0_2, x1_2, a1, b1⟩
  rw [h1] at heq; dsimp only at heq
  rcases h2 : stepMatchBit limit (lo + 3) (b / 4 % 2) x0_2 x1_2 with ⟨o2, x0_3, x1_3, a2, b2⟩
  rw [h2] at heq; dsimp only at heq
  rcases h3 : stepMatchBit limit (lo + 4) (b / 8 % 2) x0_3 x1_3 with ⟨o3, x0_4, x1_4, a3, b3⟩
  rw [h3] at heq; dsimp only at heq
  rcases h4 : stepMatchBit limit (lo + 5) (b / 16 % 2) x0_4 x1_4 with ⟨o4, x0_5, x1_5, a4, b4⟩
  rw [h4] at heq; dsimp only at heq
  rcases h5 : stepMatchBit limit (lo + 6) (b / 32 % 2) x0_5 x1_5 with ⟨o5, x0_6, x1_6, a5, b5⟩
  rw [h5] at heq; dsimp only at heq
  rcases h6 : stepMatchBit limit (lo + 7) (b / 64 % 2) x0_6 x1_6 with ⟨o6, x0_7, x1_7, a6, b6⟩
  rw [h6] at heq; dsimp only at heq
  rcases h7 : stepMatchBit limit (lo + 8) (b / 128 % 2) x0_7 x1_7 with ⟨o7, x0_8, x1_8, a7, b7⟩
  rw [h7] at heq; dsimp only at heq
  injection heq with hok_all h_rest
  injection h_rest with hx0 hx1_rest
  injection hx1_rest with hx1 ha_rest
  injection ha_rest with ha hc
  subst hx0 hx1 ha hc
  rw [hok] at hok_all
  simp only [Bool.and_eq_true] at hok_all
  obtain ⟨⟨⟨⟨⟨⟨⟨ho0, ho1⟩, ho2⟩, ho3⟩, ho4⟩, ho5⟩, ho6⟩, ho7⟩ := hok_all
  obtain ⟨rx0_1_eq, rx1_1_eq, s0_raw⟩ := stepMatchBit_spec h0 ho0
  have s0 : MatchSpec limit lo 1 b rx0 rx1 a0 b0 :=
    { count_sum := s0_raw.count_sum
      mono0 := s0_raw.mono0
      mono1 := s0_raw.mono1
      mem0 := fun i hi ↦ by
        obtain ⟨u, v, w⟩ := s0_raw.mem0 i hi
        rw [testBit_mod_two_eq b _ (by omega)] at w
        exact ⟨u, v, w⟩
      mem1 := fun i hi ↦ by
        obtain ⟨u, v, w⟩ := s0_raw.mem1 i hi
        rw [testBit_mod_two_eq b _ (by omega)] at w
        exact ⟨u, v, w⟩ }
  have c1 := stepMatchBit_chain ⟨rx0_1_eq, rx1_1_eq, s0⟩
    (show stepMatchBit limit (lo + 2) ((b / 2 ^ 1) % 2) x0_1 x1_1 = _ from h1) ho1
  have c2 := stepMatchBit_chain c1
    (show stepMatchBit limit (lo + 3) ((b / 2 ^ 2) % 2) x0_2 x1_2 = _ from h2) ho2
  have c3 := stepMatchBit_chain c2
    (show stepMatchBit limit (lo + 4) ((b / 2 ^ 3) % 2) x0_3 x1_3 = _ from h3) ho3
  have c4 := stepMatchBit_chain c3
    (show stepMatchBit limit (lo + 5) ((b / 2 ^ 4) % 2) x0_4 x1_4 = _ from h4) ho4
  have c5 := stepMatchBit_chain c4
    (show stepMatchBit limit (lo + 6) ((b / 2 ^ 5) % 2) x0_5 x1_5 = _ from h5) ho5
  have c6 := stepMatchBit_chain c5
    (show stepMatchBit limit (lo + 7) ((b / 2 ^ 6) % 2) x0_6 x1_6 = _ from h6) ho6
  exact stepMatchBit_chain c6
    (show stepMatchBit limit (lo + 8) ((b / 2 ^ 7) % 2) x0_7 x1_7 = _ from h7) ho7

private lemma checkMatchTreeByte_spec (k : ℕ) (hk : k ≤ 5) :
    ∀ {limit lo b rx0 rx1 : ℕ} {ok : Bool} {rx0' rx1' a c : ℕ},
      checkMatchTreeByte limit k lo b rx0 rx1 = (ok, rx0', rx1', a, c) →
      ok = true →
      rx0' = rx0 / 65536 ^ a ∧ rx1' = rx1 / 65536 ^ c ∧
        MatchSpec limit lo (8 * 2 ^ k) b rx0 rx1 a c := by
  induction k with
  | zero =>
    intro limit lo b rx0 rx1 ok rx0' rx1' a c heq hok
    have heq' : checkMatchByte limit lo b rx0 rx1 = (ok, rx0', rx1', a, c) := heq
    have h8 : 8 * 2 ^ 0 = 8 := rfl
    rw [h8]
    exact checkMatchByte_spec heq' hok
  | succ k ih =>
    intro limit lo b rx0 rx1 ok rx0' rx1' a c heq hok
    have hk_le4 : k ≤ 4 := by omega
    unfold checkMatchTreeByte at heq
    dsimp only at heq
    set b64 := (65536 * 65536) * (65536 * 65536)
    set span := 8 * 2 ^ k
    set split := match k with
      | 0 => 256
      | 1 => 65536
      | 2 => 65536 * 65536
      | 3 => b64
      | _ => b64 * b64
    have hsplit_pow : split = 2 ^ span := by
      have h8 : (256 : ℕ) = 2 ^ 8 := by norm_num
      have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
      have h32 : (65536 * 65536 : ℕ) = 2 ^ 32 := by rw [h16, ← pow_add]
      have hb64 : ((65536 * 65536) * (65536 * 65536) : ℕ) = 2 ^ 64 := by rw [h32, ← pow_add]
      have hb128 : (((65536 * 65536) * (65536 * 65536)) *
          ((65536 * 65536) * (65536 * 65536)) : ℕ) = 2 ^ 128 := by rw [hb64, ← pow_add]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
        rfl | rfl | rfl | rfl | rfl
      · dsimp only [split, span]; exact h8
      · dsimp only [split, span]; exact h16
      · dsimp only [split, span]; exact h32
      · dsimp only [split, span, b64]; rw [show (8 * 2 ^ 3 : ℕ) = 64 by norm_num]; exact hb64
      · dsimp only [split, span, b64]; rw [show (8 * 2 ^ 4 : ℕ) = 128 by norm_num]; exact hb128
    rcases hL : checkMatchTreeByte limit k lo (b % split) rx0 rx1 with ⟨okL, rx0L, rx1L, aL, bL⟩
    rw [hL] at heq
    dsimp only at heq
    by_cases hokL : okL = true
    · rw [hokL] at heq
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      rcases hR : checkMatchTreeByte limit k (lo + span) (b / split) rx0L rx1L with
        ⟨okR, rx0R, rx1R, aR, bR⟩
      rw [hR] at heq
      dsimp only at heq
      injection heq with hokR h_rest
      injection h_rest with hrx0 h_rest2
      injection h_rest2 with hrx1 h_rest3
      injection h_rest3 with ha hc
      subst hrx0 hrx1 ha hc
      rw [hok] at hokR
      obtain ⟨rx0L_eq, rx1L_eq, specL⟩ := ih (by omega) hL hokL
      obtain ⟨rx0R_eq, rx1R_eq, specR⟩ := ih (by omega) hR hokR
      rw [rx0L_eq] at specR rx0R_eq
      rw [rx1L_eq] at specR rx1R_eq
      have hspan2 : 8 * 2 ^ (k + 1) = span + span := by dsimp [span]; rw [pow_succ]; ring
      rw [hspan2]
      refine ⟨?_, ?_, matchSpec_append ?_ ?_ specL specR⟩
      · rw [rx0R_eq, Nat.div_div_eq_div_mul, ← pow_add]
      · rw [rx1R_eq, Nat.div_div_eq_div_mul, ← pow_add]
      · intro j hj
        rw [hsplit_pow, Nat.testBit_mod_two_pow]
        simp [hj]
      · intro j _
        rw [hsplit_pow, Nat.testBit_div_two_pow, Nat.add_comm]
    · have hokL_f : okL = false := Bool.eq_false_iff.mpr hokL
      rw [hokL_f] at heq
      simp only [Bool.not_false, ↓reduceIte] at heq
      injection heq with hok_f _
      rw [hok] at hok_f
      exact absurd hok_f Bool.false_ne_true

private lemma buildSpanBases256_zero_eq :
    buildSpanBases256 0 = [(256, 2 ^ 256, 65536 ^ 256)] := by
  have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  have h32 : (65536 * 65536 : ℕ) = 2 ^ 32 := by rw [h16, ← pow_add]
  have h64 : ((65536 * 65536) * (65536 * 65536) : ℕ) = 2 ^ 64 := by rw [h32, ← pow_add]
  have h128 : (((65536 * 65536) * (65536 * 65536)) * ((65536 * 65536) * (65536 * 65536)) : ℕ) =
      2 ^ 128 := by rw [h64, ← pow_add]
  have h256 : ((((65536 * 65536) * (65536 * 65536)) * ((65536 * 65536) * (65536 * 65536))) *
      (((65536 * 65536) * (65536 * 65536)) * ((65536 * 65536) * (65536 * 65536))) : ℕ) =
      2 ^ 256 := by rw [h128, ← pow_add]
  simp only [buildSpanBases256]
  exact congrArg (· :: []) (Prod.ext rfl (Prod.ext h256 (pow65536_eq_pow 9 256 (by norm_num))))

private lemma buildSpanBases256_head (k : ℕ) (hk : k ≤ 6) :
    ∃ rest, buildSpanBases256 k =
      (256 * 2 ^ k, 2 ^ (256 * 2 ^ k), 65536 ^ (256 * 2 ^ k)) :: rest := by
  induction k with
  | zero =>
    exact ⟨[], by simpa only [Nat.pow_zero, Nat.mul_one] using buildSpanBases256_zero_eq⟩
  | succ m ihm =>
    rcases ihm (by omega) with ⟨r, hr⟩
    refine ⟨(256 * 2 ^ m, 2 ^ (256 * 2 ^ m), 65536 ^ (256 * 2 ^ m)) :: r, ?_⟩
    conv_lhs => unfold buildSpanBases256
    rw [hr]; dsimp only
    have hs : 2 * (256 * 2 ^ m) = 256 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    have hsum : 256 * 2 ^ m + 256 * 2 ^ m = 256 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    rw [hs, ← pow_add, ← pow_add, hsum]

private lemma verifyMatchTree256_nil {limit lo b wx0 wx1 : ℕ} {ok : Bool} {a c : ℕ}
    (heq : verifyMatchTree256 limit [] lo b wx0 wx1 = (ok, a, c)) (hok : ok = true) :
    MatchSpec limit lo 256 b wx0 wx1 a c := by
  unfold verifyMatchTree256 at heq
  rcases h : checkMatchTreeByte limit 5 lo b wx0 wx1 with ⟨ok', x0', x1', a', c'⟩
  rw [h] at heq; dsimp only at heq
  injection heq with hok' hrest
  injection hrest with ha hc
  subst ha hc
  rw [hok] at hok'
  obtain ⟨_, _, spec⟩ := checkMatchTreeByte_spec 5 le_rfl h hok'
  have h8_5 : 8 * 2 ^ 5 = 256 := by norm_num
  rwa [h8_5] at spec

private lemma verifyMatchTree256_spec_aux (limit : ℕ) :
    ∀ k ≤ 6, ∀ {lo b wx0 wx1 : ℕ} {ok : Bool} {a c : ℕ},
      verifyMatchTree256 limit (buildSpanBases256 k) lo b wx0 wx1 = (ok, a, c) →
      ok = true →
      MatchSpec limit lo (256 * 2 ^ (k + 1)) b wx0 wx1 a c := by
  intro k
  induction k with
  | zero =>
    intro _ lo b wx0 wx1 ok a c heq hok
    rw [buildSpanBases256_zero_eq] at heq
    unfold verifyMatchTree256 at heq
    by_cases hge : limit ≤ lo
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h] at heq
      injection heq with _ h2; injection h2 with ha hc; subst ha hc
      exact matchSpec_empty hge
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at heq
      rcases hL : verifyMatchTree256 limit [] lo (b % 2 ^ 256)
          (wx0 % 65536 ^ 256) (wx1 % 65536 ^ 256) with ⟨okL, aL, bL⟩
      rw [hL] at heq; dsimp only at heq
      by_cases hokL : okL = true
      · rw [hokL] at heq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
        have specL_raw := verifyMatchTree256_nil hL hokL
        have haL_le : aL ≤ 256 := by have := specL_raw.count_sum; omega
        have hbL_le : bL ≤ 256 := by have := specL_raw.count_sum; omega
        have h215 : (2 ^ 15 : ℕ) = 32768 := by norm_num
        rw [pow65536_eq_pow 15 aL (by omega), pow65536_eq_pow 15 bL (by omega)] at heq
        rcases hR : verifyMatchTree256 limit [] (lo + 256) (b / 2 ^ 256)
            (wx0 / 65536 ^ aL) (wx1 / 65536 ^ bL) with ⟨okR, aR, bR⟩
        rw [hR] at heq; dsimp only at heq
        injection heq with hokR h_rest; injection h_rest with ha hc; subst ha hc
        rw [hok] at hokR
        have specR := verifyMatchTree256_nil hR hokR
        have specL : MatchSpec limit lo 256 (b % 2 ^ 256) wx0 wx1 aL bL :=
          matchSpec_congr_lanes
            (fun i hi ↦ by
              rw [laneAt_mod_pow, ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : i < 256) hnot])
            (fun i hi ↦ by
              rw [laneAt_mod_pow, ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : i < 256) hnot])
            specL_raw
        rw [show 256 * 2 ^ (0 + 1) = 256 + 256 by norm_num]
        exact matchSpec_append
          (fun j hj ↦ by rw [Nat.testBit_mod_two_pow]; simp [hj])
          (fun j _ ↦ by rw [Nat.testBit_div_two_pow, Nat.add_comm]) specL specR
      · rw [Bool.eq_false_iff.mpr hokL] at heq
        simp only [Bool.not_false, ↓reduceIte] at heq
        injection heq with hok_f _
        exact absurd (hok ▸ hok_f) Bool.false_ne_true
  | succ k ih =>
    intro hk1 lo b wx0 wx1 ok a c heq hok
    obtain ⟨rest, hbk⟩ := buildSpanBases256_head k (by omega)
    have hbk1 : buildSpanBases256 (k + 1) =
        (256 * 2 ^ (k + 1), 2 ^ (256 * 2 ^ (k + 1)), 65536 ^ (256 * 2 ^ (k + 1))) ::
          buildSpanBases256 k := by
      conv_lhs => unfold buildSpanBases256
      rw [hbk]; dsimp only
      have hs : 2 * (256 * 2 ^ k) = 256 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have hsum : 256 * 2 ^ k + 256 * 2 ^ k = 256 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [hs, ← pow_add, ← pow_add, hsum]
    rw [hbk1] at heq
    set s := 256 * 2 ^ (k + 1)
    set bb := 2 ^ s
    set lc := 65536 ^ s
    unfold verifyMatchTree256 at heq
    by_cases hge : limit ≤ lo
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h] at heq
      injection heq with _ h2
      injection h2 with ha hc
      subst ha hc
      exact matchSpec_empty hge
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at heq
      rcases hL : verifyMatchTree256 limit (buildSpanBases256 k) lo (b % bb)
          (wx0 % lc) (wx1 % lc) with ⟨okL, aL, bL⟩
      rw [hL] at heq
      dsimp only at heq
      by_cases hokL : okL = true
      · rw [hokL] at heq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
        have specL_raw := ih (by omega) hL hokL
        change MatchSpec limit lo s (b % bb) (wx0 % lc) (wx1 % lc) aL bL at specL_raw
        have haL_s : aL ≤ s := by have := specL_raw.count_sum; omega
        have hbL_s : bL ≤ s := by have := specL_raw.count_sum; omega
        have hs_le : s ≤ 16384 := by
          dsimp [s]
          have hpow_le : 2 ^ (k + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hk1
          have h64 : (2 ^ 6 : ℕ) = 64 := by norm_num
          omega
        have h215 : (2 ^ 15 : ℕ) = 32768 := by norm_num
        have hp0 : pow65536 15 aL = 65536 ^ aL := pow65536_eq_pow 15 aL (by omega)
        have hp1 : pow65536 15 bL = 65536 ^ bL := pow65536_eq_pow 15 bL (by omega)
        rw [hp0, hp1] at heq
        rcases hR : verifyMatchTree256 limit (buildSpanBases256 k) (lo + s) (b / bb)
            (wx0 / 65536 ^ aL) (wx1 / 65536 ^ bL) with ⟨okR, aR, bR⟩
        rw [hR] at heq
        dsimp only at heq
        injection heq with hokR h_rest
        injection h_rest with ha hc
        subst ha hc
        rw [hok] at hokR
        have specR := ih (by omega) hR hokR
        change MatchSpec limit (lo + s) s (b / bb)
          (wx0 / 65536 ^ aL) (wx1 / 65536 ^ bL) aR bR at specR
        have specL : MatchSpec limit lo s (b % bb) wx0 wx1 aL bL :=
          matchSpec_congr_lanes
            (fun i hi ↦ by
              dsimp [lc]
              rw [laneAt_mod_pow, ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : i < s) hnot])
            (fun i hi ↦ by
              dsimp [lc]
              rw [laneAt_mod_pow, ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : i < s) hnot])
            specL_raw
        have hs2 : 256 * 2 ^ (k + 1 + 1) = s + s := by dsimp [s]; rw [pow_succ]; ring
        rw [hs2]
        refine matchSpec_append ?_ ?_ specL specR
        · intro j hj
          dsimp [bb]
          rw [Nat.testBit_mod_two_pow]
          simp [hj]
        · intro j _
          dsimp [bb]
          rw [Nat.testBit_div_two_pow, Nat.add_comm]
      · have hokL_f : okL = false := Bool.eq_false_iff.mpr hokL
        rw [hokL_f] at heq
        simp only [Bool.not_false, ↓reduceIte] at heq
        injection heq with hok_f _
        rw [hok] at hok_f
        exact absurd hok_f Bool.false_ne_true

private lemma eq_sort_of_pairwise_subset_card {H : Finset ℕ} {xs : List ℕ}
    (hstrict : xs.Pairwise (· < ·)) (hmem : ∀ z ∈ xs, z ∈ H) (hlen : xs.length = H.card) :
    H.sort (· ≤ ·) = xs := by
  have hsort_strict : (H.sort (· ≤ ·)).Pairwise (· < ·) :=
    List.SortedLE.sortedLT_of_nodup (List.sortedLE_iff_pairwise.mpr (H.pairwise_sort (· ≤ ·)))
      (H.sort_nodup (· ≤ ·)) |>.pairwise
  have hnodup_xs : xs.Nodup := hstrict.imp ne_of_lt
  have hto : xs.toFinset = H :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ hmem z (List.mem_toFinset.mp hz))
      (by rw [List.toFinset_card_of_nodup hnodup_xs, hlen])
  refine List.Pairwise.eq_of_mem_iff hsort_strict hstrict fun z ↦ ?_
  rw [Finset.mem_sort, ← hto, List.mem_toFinset]

private lemma colorClassIcc_sort_eq_of_matchSpec {N bits wx0 wx1 a c : ℕ}
    (hN : N ≤ 32768)
    (hspec : MatchSpec N 0 32768 bits wx0 wx1 a c) :
    let col : ℕ → Fin 2 := fun n ↦ if bits.testBit (n - 1) then 1 else 0
    (colorClassIcc N col 0).sort (· ≤ ·) = List.ofFn (fun i : Fin a ↦ laneAt wx0 i.1) ∧
      (colorClassIcc N col 1).sort (· ≤ ·) = List.ofFn (fun i : Fin c ↦ laneAt wx1 i.1) := by
  intro col
  let xs0 := List.ofFn (fun i : Fin a ↦ laneAt wx0 i.1)
  let xs1 := List.ofFn (fun i : Fin c ↦ laneAt wx1 i.1)
  have hmin1 : min N (0 + 32768) = N := Nat.min_eq_left hN
  have hmin0 : min N 0 = 0 := Nat.min_eq_right (Nat.zero_le N)
  have hsum : a + c = N := by
    have hs := hspec.count_sum
    rw [hmin1, hmin0, Nat.sub_zero] at hs
    exact hs
  have hp0 : xs0.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [xs0, List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
    exact hspec.mono0 hi hj hij
  have hp1 : xs1.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [xs1, List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
    exact hspec.mono1 hi hj hij
  have hm0 : ∀ z ∈ xs0, z ∈ colorClassIcc N col 0 := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨h1, h2, hb⟩ := hspec.mem0 i.1 i.2
    rw [hmin1] at h2
    rw [mem_colorClassIcc]
    refine ⟨⟨h1, h2⟩, ?_⟩
    dsimp [col]
    rw [show laneAt wx0 i.1 - 1 = laneAt wx0 i.1 - (0 + 1) by rfl, hb]
    rfl
  have hm1 : ∀ z ∈ xs1, z ∈ colorClassIcc N col 1 := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨h1, h2, hb⟩ := hspec.mem1 i.1 i.2
    rw [hmin1] at h2
    rw [mem_colorClassIcc]
    refine ⟨⟨h1, h2⟩, ?_⟩
    dsimp [col]
    rw [show laneAt wx1 i.1 - 1 = laneAt wx1 i.1 - (0 + 1) by rfl, hb]
    rfl
  have hle0 : a ≤ (colorClassIcc N col 0).card := by
    have hsub : xs0.toFinset ⊆ colorClassIcc N col 0 :=
      fun z hz ↦ hm0 z (List.mem_toFinset.mp hz)
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (hp0.imp ne_of_lt), List.length_ofFn] at hc
  have hle1 : c ≤ (colorClassIcc N col 1).card := by
    have hsub : xs1.toFinset ⊆ colorClassIcc N col 1 :=
      fun z hz ↦ hm1 z (List.mem_toFinset.mp hz)
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (hp1.imp ne_of_lt), List.length_ofFn] at hc
  have hpart : (colorClassIcc N col 0).card + (colorClassIcc N col 1).card = N := by
    have hdisj : Disjoint (colorClassIcc N col 0) (colorClassIcc N col 1) := by
      rw [Finset.disjoint_left]
      intro z hz0 hz1
      rw [mem_colorClassIcc] at hz0 hz1
      exact Fin.zero_ne_one (hz0.2.symm.trans hz1.2)
    have hunion : colorClassIcc N col 0 ∪ colorClassIcc N col 1 = Finset.Icc 1 N := by
      ext z
      simp only [Finset.mem_union, mem_colorClassIcc, Finset.mem_Icc]
      rcases col z with ⟨v, hv⟩
      have hv01 : v = 0 ∨ v = 1 := by omega
      rcases hv01 with rfl | rfl <;> simp
    have hcard := (Finset.card_union_of_disjoint hdisj).symm
    rw [hunion, Nat.card_Icc, show N + 1 - 1 = N by omega] at hcard
    exact hcard
  have hcard0 : xs0.length = (colorClassIcc N col 0).card := by
    rw [List.length_ofFn]; omega
  have hcard1 : xs1.length = (colorClassIcc N col 1).card := by
    rw [List.length_ofFn]; omega
  exact ⟨eq_sort_of_pairwise_subset_card hp0 hm0 hcard0,
    eq_sort_of_pairwise_subset_card hp1 hm1 hcard1⟩

/-- **Combined SWAR + Partition Soundness Theorem**: if `verifyMatchTree256 N (buildSpanBases256 6)
0 bits wx0 wx1 = (true, len0, len1)` holds with `N < 32768`, `len0 < 16384`, `len1 < 16384`,
`wx0 < 65536 ^ len0`, `wx1 < 65536 ^ len1`, and all six `1024`-step SWAR blocks evaluate to `true`
for both `wx0` and `wx1`, then the `2`-coloring `n ↦ if bits.testBit (n - 1) then 1 else 0` of
`[1, N]` has **no** monochromatic double `4`-term arithmetic progression. -/
theorem not_hasMonoDoubleArithProg_of_swar_and_match {N bits wx0 wx1 len0 len1 : ℕ}
    (hN : N < 32768)
    (hlen0 : len0 < 16384) (hlen1 : len1 < 16384)
    (htop0 : wx0 < 65536 ^ len0) (htop1 : wx1 < 65536 ^ len1)
    (hmatch : verifyMatchTree256 N (buildSpanBases256 6) 0 bits wx0 wx1 = (true, len0, len1))
    (hs0_0 : swarCheckRange1024 wx0 len0 0 = true)
    (hs0_1 : swarCheckRange1024 wx0 len0 1024 = true)
    (hs0_2 : swarCheckRange1024 wx0 len0 2048 = true)
    (hs0_3 : swarCheckRange1024 wx0 len0 3072 = true)
    (hs0_4 : swarCheckRange1024 wx0 len0 4096 = true)
    (hs0_5 : swarCheckRange1024 wx0 len0 5120 = true)
    (hs1_0 : swarCheckRange1024 wx1 len1 0 = true)
    (hs1_1 : swarCheckRange1024 wx1 len1 1024 = true)
    (hs1_2 : swarCheckRange1024 wx1 len1 2048 = true)
    (hs1_3 : swarCheckRange1024 wx1 len1 3072 = true)
    (hs1_4 : swarCheckRange1024 wx1 len1 4096 = true)
    (hs1_5 : swarCheckRange1024 wx1 len1 5120 = true) :
    ¬ HasMonoDoubleArithProg 2 4 N (fun n ↦ if bits.testBit (n - 1) then 1 else 0) := by
  have hspec := verifyMatchTree256_spec_aux N 6 le_rfl hmatch rfl
  have hspan : 256 * 2 ^ (6 + 1) = 32768 := by norm_num
  rw [hspan] at hspec
  obtain ⟨hsort0, hsort1⟩ := colorClassIcc_sort_eq_of_matchSpec (le_of_lt hN) hspec
  have hlanes0 : ∀ j < len0, laneAt wx0 j < 32768 := fun j hj ↦ by
    have hm := (hspec.mem0 j hj).2.1
    omega
  have hlanes1 : ∀ j < len1, laneAt wx1 j < 32768 := fun j hj ↦ by
    have hm := (hspec.mem1 j hj).2.1
    omega
  have hno0 := not_listHasDoubleFourAP_of_swar hlen0 htop0 hlanes0
    hs0_0 hs0_1 hs0_2 hs0_3 hs0_4 hs0_5
  have hno1 := not_listHasDoubleFourAP_of_swar hlen1 htop1 hlanes1
    hs1_0 hs1_1 hs1_2 hs1_3 hs1_4 hs1_5
  rw [hasMonoDoubleArithProg_iff]
  rintro ⟨⟨i, hi⟩, hprog⟩
  rw [finsetHasDoubleArithProg_iff_sort] at hprog
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · change ListHasDoubleArithProg 4 ((colorClassIcc N _ 0).sort (· ≤ ·)) at hprog
    rw [hsort0] at hprog
    exact hno0 hprog
  · change ListHasDoubleArithProg 4 ((colorClassIcc N _ 1).sort (· ≤ ·)) at hprog
    rw [hsort1] at hprog
    exact hno1 hprog

end Papers.arxiv_1304_1829
