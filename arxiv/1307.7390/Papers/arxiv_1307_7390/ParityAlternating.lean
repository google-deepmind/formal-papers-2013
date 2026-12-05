module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, and
   Mark C. Wilson, "Congruence successions in compositions", arXiv:1307.7390 (v1),
   https://arxiv.org/abs/1307.7390. Original paper copyright (c) 2013 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1307_7390.Successions

/-!
# Parity Successions and Enumeration of Parity-Alternating Compositions (`arXiv:1307.7390v1`)

Combinatorial recurrences and closed-form binomial enumerations for compositions of `n` counted by
their number of parity successions (`m = 2`) and for parity-alternating compositions (`a = 0`).

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-1307.7390»`:

- **Signed recurrence (`countParityInt`)**: `countParityInt`, `countParityInt_def`,
  `countParityInt_ofNat`, `countParityInt_neg`, `countParityInt_rec`, `countParity_rec_two_le`,
  and `countParity_rec_nat`.
- **Fixed-length parity-alternating enumeration**: `countParity_two_mul_zero`,
  `countParity_two_mul_zero_all`, and `countParity_two_mul_add_one_zero`.
- **Total parity-alternating recurrence**: `parityAltCount_four`, `parityAltCount_rec_nat`,
  and `parityAltCount_rec`.
- **Binomial sum formulas**: `parityAltCount_two_mul` and `parityAltCount_two_mul_add_one`.

## Source correspondence

Formalizes Section 3 of `arXiv:1307.7390v1` (`main.tex`,
lines 181–303):
- Theorem 5 (Eq. (8), lines 189–195): `countParityInt_rec`, `countParity_rec_two_le`, and
  `countParity_rec_nat` (where `countParityInt` formalizes the convention `c(n, d, a) = 0` for
  `a < 0`).
- Proposition 6 (Eqs. (10)–(11), lines 237–250): `countParity_two_mul_zero`,
  `countParity_two_mul_zero_all` (explicitly separating `d = 0` where $\binom{m}{-1} = 0$), and
  `countParity_two_mul_add_one_zero`.
- Proposition 7 (Eq. (14), lines 270–276): `parityAltCount_four`, `parityAltCount_rec_nat`,
  and `parityAltCount_rec`.
- Corollary 8 (Eqs. (15)–(16), lines 292–302): `parityAltCount_two_mul` and
  `parityAltCount_two_mul_add_one`.
-/

public section

open scoped Finset

namespace Papers.arxiv_1307_7390

open Composition

/-! ### Signed extension and order-4 recurrence for `countParity` -/

/-- Signed extension of `countParity` taking value `0` for `a < 0`. -/
@[expose] def countParityInt (n d : ℕ) (a : ℤ) : ℤ :=
  if 0 ≤ a then (countParity n d a.toNat : ℤ) else 0

/-- Unfolding lemma for `countParityInt`. -/
theorem countParityInt_def (n d : ℕ) (a : ℤ) :
    countParityInt n d a = if 0 ≤ a then (countParity n d a.toNat : ℤ) else 0 :=
  rfl

/-- Evaluation of `countParityInt` on nonnegative integers `a : ℕ`. -/
@[simp]
theorem countParityInt_ofNat (n d a : ℕ) :
    countParityInt n d (a : ℤ) = (countParity n d a : ℤ) := by
  simp [countParityInt_def]

/-- `countParityInt` vanishes for `a < 0`. -/
@[simp]
theorem countParityInt_neg (n d : ℕ) {a : ℤ} (ha : a < 0) :
    countParityInt n d a = 0 := by
  simp [countParityInt_def, not_le.mpr ha]

private def countParityOdd (n d a : ℕ) : ℕ :=
  ∑ fp ∈ (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 1), countCongrFirst 2 0 fp n d a

private def countParityEven (n d a : ℕ) : ℕ :=
  ∑ fp ∈ (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 0), countCongrFirst 2 0 fp n d a

private lemma countParityOdd_zero_left (d a : ℕ) : countParityOdd 0 d a = 0 := by
  simp [countParityOdd]

private lemma countParityEven_zero_left (d a : ℕ) : countParityEven 0 d a = 0 := by
  simp [countParityEven]

private lemma countParityOdd_zero_length (n a : ℕ) : countParityOdd n 0 a = 0 := by
  simp [countParityOdd, countCongrFirst_eq_zero_of_length_zero]

private lemma countParityEven_zero_length (n a : ℕ) : countParityEven n 0 a = 0 := by
  simp [countParityEven, countCongrFirst_eq_zero_of_length_zero]

private lemma countParityOdd_eq_zero_of_length_gt {n d a : ℕ} (h : n < d) :
    countParityOdd n d a = 0 := by
  simp [countParityOdd, countCongrFirst_eq_zero_of_length_gt h]

private lemma countParityEven_eq_zero_of_length_gt {n d a : ℕ} (h : n < d) :
    countParityEven n d a = 0 := by
  simp [countParityEven, countCongrFirst_eq_zero_of_length_gt h]

private lemma countParityOdd_add_even (n : ℕ) {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    countParityOdd n d a + countParityEven n d a = countParity n d a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : d ≠ 0 := by omega
    rw [countParityOdd_zero_left, countParityEven_zero_left, zero_add,
      countParity_def, countMCongr_def, countCongr_zero_left]
    simp [hd0]
  · rw [countParityOdd, countParityEven, countParity_def, countMCongr_def,
      ← sum_countCongrFirst_eq_countCongr 2 0 a hn hd]
    have hev : (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 0) =
        (Finset.Icc 1 n).filter (fun fp ↦ ¬ fp % 2 = 1) := by
      ext fp
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ by omega
    rw [hev]
    exact Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun fp ↦ fp % 2 = 1)
      (fun fp ↦ countCongrFirst 2 0 fp n d a)

private lemma sum_parity_erase {r : ℕ} (hr : r < 2) (n d a : ℕ) :
    ∑ fp ∈ (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = r ∧ fp ≠ 2 - r),
      countCongrFirst 2 0 fp n d a =
      ∑ fp ∈ (Finset.Icc 1 (n - 2)).filter (fun fp ↦ fp % 2 = r),
        countCongrFirst 2 0 fp (n - 2) d a := by
  refine Finset.sum_bij (fun fp _ ↦ fp - 2) ?_ ?_ ?_ ?_
  · intro fp hfp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hfp ⊢
    omega
  · intro fp₁ hfp₁ fp₂ hfp₂ h
    simp only [Finset.mem_filter, Finset.mem_Icc] at hfp₁ hfp₂
    omega
  · intro fp' hfp'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hfp' ⊢
    refine ⟨2 + fp', ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
  · intro fp hfp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hfp
    have hfp_sub : fp = 2 + (fp - 2) := by omega
    have hn_sub : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hfp_sub, hn_sub]
    exact countCongrFirst_add_mod 0 (n - 2) d a (by decide : 1 ≤ 2) (by omega)

private lemma countParityOdd_rec {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    countParityOdd n d a =
      countParityOdd (n - 2) d a + countParityEven (n - 1) (d - 1) a +
        (if 1 ≤ a then countParityOdd (n - 1) (d - 1) (a - 1) else 0) := by
  rw [countParityOdd]
  have h1 : 1 ∈ (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 1) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hn⟩, by decide⟩
  have herase : ((Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 1)).erase 1 =
      (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 1 ∧ fp ≠ 1) := by
    ext fp
    simp only [Finset.mem_erase, Finset.mem_filter]
    tauto
  rw [← Finset.add_sum_erase _ _ h1, herase, sum_parity_erase (by decide : 1 < 2),
    ← countParityOdd]
  have hd_eq : d = (d - 1) + 1 := by omega
  conv_lhs => arg 1; rw [hd_eq]
  rw [countCongrFirst_succ_length 2 0 a (by decide : 1 ≤ 1) hn (by omega : 1 ≤ d - 1)]
  have hfilt0 : (Finset.Icc 1 (n - 1)).filter (fun t ↦ ¬ t ≡ 1 + 0 [MOD 2]) =
      (Finset.Icc 1 (n - 1)).filter (fun t ↦ t % 2 = 0) := by
    refine Finset.filter_congr fun t _ ↦ ?_
    rw [Nat.ModEq]
    omega
  have hfilt1 : (Finset.Icc 1 (n - 1)).filter (fun t ↦ t ≡ 1 + 0 [MOD 2]) =
      (Finset.Icc 1 (n - 1)).filter (fun t ↦ t % 2 = 1) := by
    refine Finset.filter_congr fun t _ ↦ ?_
    rw [Nat.ModEq]
  rw [hfilt0, hfilt1, ← countParityEven, ← countParityOdd]
  omega

private lemma countParityEven_rec {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    countParityEven n d a =
      countParityEven (n - 2) d a + countParityOdd (n - 2) (d - 1) a +
        (if 1 ≤ a then countParityEven (n - 2) (d - 1) (a - 1) else 0) := by
  rw [countParityEven]
  have h2 : 2 ∈ (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 0) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hn⟩, by decide⟩
  have herase : ((Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 0)).erase 2 =
      (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 0 ∧ fp ≠ 2) := by
    ext fp
    simp only [Finset.mem_erase, Finset.mem_filter]
    tauto
  rw [← Finset.add_sum_erase _ _ h2, herase, sum_parity_erase (by decide : 0 < 2),
    ← countParityEven]
  have hd_eq : d = (d - 1) + 1 := by omega
  conv_lhs => arg 1; rw [hd_eq]
  rw [countCongrFirst_succ_length 2 0 a (by decide : 1 ≤ 2) hn (by omega : 1 ≤ d - 1)]
  have hfilt1 : (Finset.Icc 1 (n - 2)).filter (fun t ↦ ¬ t ≡ 2 + 0 [MOD 2]) =
      (Finset.Icc 1 (n - 2)).filter (fun t ↦ t % 2 = 1) := by
    refine Finset.filter_congr fun t _ ↦ ?_
    rw [Nat.ModEq]
    omega
  have hfilt0 : (Finset.Icc 1 (n - 2)).filter (fun t ↦ t ≡ 2 + 0 [MOD 2]) =
      (Finset.Icc 1 (n - 2)).filter (fun t ↦ t % 2 = 0) := by
    refine Finset.filter_congr fun t _ ↦ ?_
    rw [Nat.ModEq]
  rw [hfilt1, hfilt0, ← countParityOdd, ← countParityEven]
  omega

private def countParityOddInt (n d : ℕ) (a : ℤ) : ℤ :=
  if 0 ≤ a then (countParityOdd n d a.toNat : ℤ) else 0

private def countParityEvenInt (n d : ℕ) (a : ℤ) : ℤ :=
  if 0 ≤ a then (countParityEven n d a.toNat : ℤ) else 0

private lemma countParityInt_eq_odd_add_even (n : ℕ) {d : ℕ} (hd : 1 ≤ d) (a : ℤ) :
    countParityInt n d a = countParityOddInt n d a + countParityEvenInt n d a := by
  rw [countParityInt_def, countParityOddInt, countParityEvenInt]
  split_ifs with ha
  · norm_cast
    exact (countParityOdd_add_even n hd a.toNat).symm
  · rfl

private lemma countParityOddInt_rec (n : ℕ) {d : ℕ} (hd : 2 ≤ d) (a : ℤ) :
    countParityOddInt n d a =
      countParityOddInt (n - 2) d a + countParityEvenInt (n - 1) (d - 1) a +
        countParityOddInt (n - 1) (d - 1) (a - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [countParityOddInt, countParityEvenInt, countParityOdd_zero_left,
      countParityEven_zero_left]
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have ha1 : ¬ (1 : ℤ) ≤ a := by omega
      simp only [countParityOddInt, countParityEvenInt, not_le.mpr ha, ↓reduceIte,
        Int.sub_nonneg, ha1, add_zero]
    · have hrec := countParityOdd_rec hn hd 0
      simp only [Nat.not_le.mpr (Nat.zero_lt_one), ↓reduceIte, add_zero] at hrec
      simp only [countParityOddInt, countParityEvenInt, le_refl, ↓reduceIte, Int.toNat_zero,
        Int.sub_nonneg, show ¬ (1 : ℤ) ≤ 0 by decide, add_zero]
      exact_mod_cast hrec
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
      have hk : 1 ≤ k := by omega
      have h1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
      have htoNat : ((k : ℤ) - 1).toNat = k - 1 := by omega
      simp only [countParityOddInt, countParityEvenInt, Int.natCast_nonneg, ↓reduceIte,
        Int.toNat_natCast, h1, htoNat]
      norm_cast
      simpa [hk] using countParityOdd_rec hn hd k

private lemma countParityEvenInt_rec (n : ℕ) {d : ℕ} (hd : 2 ≤ d) (a : ℤ) :
    countParityEvenInt n d a =
      countParityEvenInt (n - 2) d a + countParityOddInt (n - 2) (d - 1) a +
        countParityEvenInt (n - 2) (d - 1) (a - 1) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hlt : ∀ m a', countParityEven n m a' = 0 := by
      intro m a'
      rw [countParityEven]
      have hemp : (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro fp hfp
        rw [Finset.mem_Icc] at hfp
        omega
      rw [hemp, Finset.sum_empty]
    have hn0 : n - 2 = 0 := by omega
    simp [countParityEvenInt, countParityOddInt, hn0, hlt, countParityEven_zero_left,
      countParityOdd_zero_left]
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have ha1 : ¬ (1 : ℤ) ≤ a := by omega
      simp only [countParityEvenInt, countParityOddInt, not_le.mpr ha, ↓reduceIte,
        Int.sub_nonneg, ha1, add_zero]
    · have hrec := countParityEven_rec hn2 hd 0
      simp only [Nat.not_le.mpr (Nat.zero_lt_one), ↓reduceIte, add_zero] at hrec
      simp only [countParityEvenInt, countParityOddInt, le_refl, ↓reduceIte, Int.toNat_zero,
        Int.sub_nonneg, show ¬ (1 : ℤ) ≤ 0 by decide, add_zero]
      exact_mod_cast hrec
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
      have hk : 1 ≤ k := by omega
      have h1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
      have htoNat : ((k : ℤ) - 1).toNat = k - 1 := by omega
      simp only [countParityEvenInt, countParityOddInt, Int.natCast_nonneg, ↓reduceIte,
        Int.toNat_natCast, h1, htoNat]
      norm_cast
      simpa [hk] using countParityEven_rec hn2 hd k

/-- Order-4 recurrence satisfied by `countParityInt` for `4 ≤ n`, `3 ≤ d`, and all
`a : ℤ`. -/
theorem countParityInt_rec {n d : ℕ} (a : ℤ) (hn : 4 ≤ n) (hd : 3 ≤ d) :
    countParityInt n d a =
      countParityInt (n - 1) (d - 1) (a - 1) + 2 * countParityInt (n - 2) d a +
        countParityInt (n - 2) (d - 1) (a - 1) + countParityInt (n - 3) (d - 2) a -
        countParityInt (n - 3) (d - 1) (a - 1) - countParityInt (n - 3) (d - 2) (a - 2) -
        countParityInt (n - 4) d a - countParityInt (n - 4) (d - 1) (a - 1) := by
  have eqO₁ := countParityOddInt_rec n (by omega : 2 ≤ d) a
  have eqO₂ := countParityOddInt_rec (n - 2) (by omega : 2 ≤ d) a
  have eqO₃ := countParityOddInt_rec (n - 2) (by omega : 2 ≤ d - 1) (a - 1)
  have eqO₄ := countParityOddInt_rec (n - 2) (by omega : 2 ≤ d - 1) a
  have eqE₁ := countParityEvenInt_rec n (by omega : 2 ≤ d) a
  have eqE₂ := countParityEvenInt_rec (n - 2) (by omega : 2 ≤ d) a
  have eqE₃ := countParityEvenInt_rec (n - 1) (by omega : 2 ≤ d - 1) (a - 1)
  have eqE₄ := countParityEvenInt_rec (n - 1) (by omega : 2 ≤ d - 1) a
  have hn4 : n - 2 - 2 = n - 4 := by omega
  have hn3a : n - 1 - 2 = n - 3 := by omega
  have hn3b : n - 2 - 1 = n - 3 := by omega
  have hd2 : d - 1 - 1 = d - 2 := by omega
  have ha2 : a - 1 - 1 = a - 2 := by omega
  rw [hn4, hn3b] at eqO₂
  rw [hn4, hn3b, hd2, ha2] at eqO₃
  rw [hn4, hn3b, hd2] at eqO₄
  rw [hn4] at eqE₂
  rw [hn3a, hd2, ha2] at eqE₃
  rw [hn3a, hd2] at eqE₄
  rw [countParityInt_eq_odd_add_even n (by omega),
    countParityInt_eq_odd_add_even (n - 1) (by omega),
    countParityInt_eq_odd_add_even (n - 2) (by omega),
    countParityInt_eq_odd_add_even (n - 2) (by omega),
    countParityInt_eq_odd_add_even (n - 3) (by omega),
    countParityInt_eq_odd_add_even (n - 3) (by omega),
    countParityInt_eq_odd_add_even (n - 3) (by omega),
    countParityInt_eq_odd_add_even (n - 4) (by omega),
    countParityInt_eq_odd_add_even (n - 4) (by omega)]
  omega

/-- Signed `ℤ`-valued recurrence for `countParity` when `4 ≤ n`, `3 ≤ d`, and
`2 ≤ a`. -/
theorem countParity_rec_two_le {n d a : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) (ha : 2 ≤ a) :
    (countParity n d a : ℤ) =
      countParity (n - 1) (d - 1) (a - 1) + 2 * countParity (n - 2) d a +
        countParity (n - 2) (d - 1) (a - 1) + countParity (n - 3) (d - 2) a -
        countParity (n - 3) (d - 1) (a - 1) - countParity (n - 3) (d - 2) (a - 2) -
        countParity (n - 4) d a - countParity (n - 4) (d - 1) (a - 1) := by
  have h := countParityInt_rec (a : ℤ) hn hd
  have ha1 : (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) := by omega
  have ha2 : (a : ℤ) - 2 = ((a - 2 : ℕ) : ℤ) := by omega
  simpa only [ha1, ha2, countParityInt_ofNat] using h

/-- Natural-number form of the order-4 recurrence for `countParity` when `4 ≤ n`,
`3 ≤ d`, and `2 ≤ a`. -/
theorem countParity_rec_nat {n d a : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) (ha : 2 ≤ a) :
    countParity n d a + countParity (n - 3) (d - 1) (a - 1) +
        countParity (n - 3) (d - 2) (a - 2) + countParity (n - 4) d a +
        countParity (n - 4) (d - 1) (a - 1) =
      countParity (n - 1) (d - 1) (a - 1) + 2 * countParity (n - 2) d a +
        countParity (n - 2) (d - 1) (a - 1) + countParity (n - 3) (d - 2) a := by
  have h := countParity_rec_two_le hn hd ha
  omega

/-! ### Exact enumeration of fixed-length parity-alternating compositions -/

private def altOddCount (L p : ℕ) : ℕ :=
  if p % 2 = 0 then L / 2 else (L + 1) / 2

private lemma altOddCount_succ (L p : ℕ) :
    altOddCount (L + 1) p = p % 2 + altOddCount L (1 - p % 2) := by
  simp only [altOddCount]
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h]; omega

private def reconstructBlocks (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: t => (if p % 2 = 0 then 2 * y else 2 * y - 1) :: reconstructBlocks (1 - p % 2) t

private lemma reconstructBlocks_length (p : ℕ) (l : List ℕ) :
    (reconstructBlocks p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons y t ih => simp [reconstructBlocks, ih]

private lemma reconstructBlocks_pos (p : ℕ) {l : List ℕ} (hl : ∀ y ∈ l, 1 ≤ y) :
    ∀ x ∈ reconstructBlocks p l, 1 ≤ x := by
  induction l generalizing p with
  | nil => simp [reconstructBlocks]
  | cons y t ih =>
    intro x hx
    simp only [reconstructBlocks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hy : 1 ≤ y := hl y List.mem_cons_self
      split_ifs <;> omega
    · exact ih (1 - p % 2) (fun z hz ↦ hl z (List.mem_cons_of_mem y hz)) x hx

private lemma reconstructBlocks_map_succ_div_two (p : ℕ) {l : List ℕ} (hl : ∀ y ∈ l, 1 ≤ y) :
    (reconstructBlocks p l).map (fun x ↦ (x + 1) / 2) = l := by
  induction l generalizing p with
  | nil => rfl
  | cons y t ih =>
    have hy : 1 ≤ y := hl y List.mem_cons_self
    have ht : ∀ z ∈ t, 1 ≤ z := fun z hz ↦ hl z (List.mem_cons_of_mem y hz)
    simp only [reconstructBlocks, List.map_cons]
    congr 1
    · split_ifs <;> omega
    · exact ih (1 - p % 2) ht

private lemma reconstructBlocks_head?_getD (p : ℕ) {l : List ℕ} (hne : l ≠ [])
    (hl : ∀ y ∈ l, 1 ≤ y) :
    (reconstructBlocks p l).head?.getD 0 % 2 = p % 2 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons y t =>
    have hy : 1 ≤ y := hl y List.mem_cons_self
    simp only [reconstructBlocks, List.head?_cons, Option.getD_some]
    split_ifs <;> omega

private lemma reconstructBlocks_listCongrSuccessions (p : ℕ) {l : List ℕ}
    (hl : ∀ y ∈ l, 1 ≤ y) :
    listCongrSuccessions 2 0 (reconstructBlocks p l) = 0 := by
  induction l generalizing p with
  | nil => simp [reconstructBlocks]
  | cons y t ih =>
    have ht : ∀ z ∈ t, 1 ≤ z := fun z hz ↦ hl z (List.mem_cons_of_mem y hz)
    cases t with
    | nil => simp [reconstructBlocks]
    | cons y' u =>
      have hy : 1 ≤ y := hl y List.mem_cons_self
      have hy' : 1 ≤ y' := ht y' List.mem_cons_self
      have ih' := ih (1 - p % 2) ht
      simp only [reconstructBlocks] at ih' ⊢
      rw [listCongrSuccessions_cons_cons, ih', add_zero]
      have hne : ¬ (if (1 - p % 2) % 2 = 0 then 2 * y' else 2 * y' - 1) ≡
          (if p % 2 = 0 then 2 * y else 2 * y - 1) + 0 [MOD 2] := by
        rw [Nat.ModEq]
        split_ifs <;> omega
      simp only [hne, ↓reduceIte]

private lemma reconstructBlocks_sum (p : ℕ) {l : List ℕ} (hl : ∀ y ∈ l, 1 ≤ y) :
    (reconstructBlocks p l).sum + altOddCount l.length p = 2 * l.sum := by
  induction l generalizing p with
  | nil => simp [reconstructBlocks, altOddCount]
  | cons y t ih =>
    have hy : 1 ≤ y := hl y List.mem_cons_self
    have ht : ∀ z ∈ t, 1 ≤ z := fun z hz ↦ hl z (List.mem_cons_of_mem y hz)
    have ih' := ih (1 - p % 2) ht
    simp only [reconstructBlocks, List.sum_cons, List.length_cons, altOddCount_succ]
    split_ifs <;> omega

private lemma tail_alt_props {x : ℕ} {t : List ℕ}
    (halt : listCongrSuccessions 2 0 (x :: t) = 0) {p : ℕ} (hx : x % 2 = p % 2) :
    listCongrSuccessions 2 0 t = 0 ∧
      (t ≠ [] → t.head?.getD 0 % 2 = (1 - p % 2) % 2) := by
  cases t with
  | nil => exact ⟨rfl, fun h ↦ absurd rfl h⟩
  | cons y u =>
    rw [listCongrSuccessions_cons_cons] at halt
    have hne : ¬ y ≡ x [MOD 2] := by
      intro hmod
      simp only [add_zero, hmod, ↓reduceIte] at halt
      omega
    rw [Nat.ModEq] at hne
    refine ⟨by omega, fun _ ↦ ?_⟩
    simp only [List.head?_cons, Option.getD_some]
    omega

private lemma two_mul_sum_map_succ_div_two (l : List ℕ) (halt : listCongrSuccessions 2 0 l = 0)
    (p : ℕ) (hp : l ≠ [] → l.head?.getD 0 % 2 = p % 2) :
    2 * (l.map (fun x ↦ (x + 1) / 2)).sum = l.sum + altOddCount l.length p := by
  induction l generalizing p with
  | nil => simp [altOddCount]
  | cons x t ih =>
    have hx : x % 2 = p % 2 := by simpa using hp (List.cons_ne_nil x t)
    obtain ⟨halt_t, hp_t⟩ := tail_alt_props halt hx
    have ih' := ih halt_t (1 - p % 2) hp_t
    simp only [List.map_cons, List.sum_cons, List.length_cons, altOddCount_succ]
    omega

private lemma reconstructBlocks_map_eq_self (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x)
    (halt : listCongrSuccessions 2 0 l = 0) (p : ℕ)
    (hp : l ≠ [] → l.head?.getD 0 % 2 = p % 2) :
    reconstructBlocks p (l.map (fun x ↦ (x + 1) / 2)) = l := by
  induction l generalizing p with
  | nil => rfl
  | cons x t ih =>
    have hx1 : 1 ≤ x := hl x List.mem_cons_self
    have hxp : x % 2 = p % 2 := by simpa using hp (List.cons_ne_nil x t)
    have ht : ∀ z ∈ t, 1 ≤ z := fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
    obtain ⟨halt_t, hp_t⟩ := tail_alt_props halt hxp
    simp only [List.map_cons, reconstructBlocks]
    congr 1
    · split_ifs <;> omega
    · exact ih ht halt_t (1 - p % 2) hp_t

private lemma card_parityAlt_firstParity {n L p : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) (hp : p < 2) :
    #{c : Composition n |
        c.length = L ∧ paritySuccessions c = 0 ∧ c.blocks.head?.getD 0 % 2 = p} =
      if (n + altOddCount L p) % 2 = 0 then ((n + altOddCount L p) / 2 - 1).choose (L - 1)
      else 0 := by
  split_ifs with heven
  · set m := (n + altOddCount L p) / 2
    have hm : 1 ≤ m := by omega
    rw [← card_composition_length_eq_choose hm hL]
    refine Finset.card_bij
      (fun (c : Composition n)
          (hc : c ∈ (Finset.univ : Finset (Composition n)).filter fun c ↦
            c.length = L ∧ paritySuccessions c = 0 ∧ c.blocks.head?.getD 0 % 2 = p) ↦
        ({ blocks := c.blocks.map (fun x ↦ (x + 1) / 2)
           blocks_pos := by
             intro y hy
             rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
             have hx1 := c.one_le_blocks hx
             omega
           blocks_sum := by
             have hc' := (Finset.mem_filter.mp hc).2
             have halt : listCongrSuccessions 2 0 c.blocks = 0 := hc'.2.1
             have hlen : c.blocks.length = L := hc'.1
             have hp' : c.blocks ≠ [] → c.blocks.head?.getD 0 % 2 = p % 2 := by
               intro _
               rw [hc'.2.2]
               omega
             have hsum := two_mul_sum_map_succ_div_two c.blocks halt p hp'
             rw [hlen, c.blocks_sum] at hsum
             omega } : Composition m)) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      change (c.blocks.map (fun x ↦ (x + 1) / 2)).length = L
      rw [List.length_map]
      exact hc.1
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      have hmap : c₁.blocks.map (fun x ↦ (x + 1) / 2) = c₂.blocks.map (fun x ↦ (x + 1) / 2) :=
        congrArg blocks heq
      have hrec := congrArg (reconstructBlocks p) hmap
      have hr₁ := reconstructBlocks_map_eq_self c₁.blocks (fun _ hx ↦ c₁.one_le_blocks hx)
        hc₁.2.1 p (by
        intro _
        rw [hc₁.2.2]
        omega)
      have hr₂ := reconstructBlocks_map_eq_self c₂.blocks (fun _ hx ↦ c₂.one_le_blocks hx)
        hc₂.2.1 p (by
        intro _
        rw [hc₂.2.2]
        omega)
      rw [hr₁, hr₂] at hrec
      ext1
      exact hrec
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hne : u.blocks ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, blocks_length]
        omega
      let c : Composition n :=
        { blocks := reconstructBlocks p u.blocks
          blocks_pos := fun hx ↦ by
            have := reconstructBlocks_pos p (fun _ hy ↦ u.one_le_blocks hy) _ hx
            omega
          blocks_sum := by
            have hsum := reconstructBlocks_sum p (fun _ hy ↦ u.one_le_blocks hy)
            rw [u.blocks_length, hu, u.blocks_sum] at hsum
            omega }
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [c, length]
          rw [reconstructBlocks_length, u.blocks_length, hu]
        · rw [paritySuccessions_def, mCongrSuccessions_def, congrSuccessions_def]
          exact reconstructBlocks_listCongrSuccessions p (fun _ hy ↦ u.one_le_blocks hy)
        · dsimp only [c]
          rw [reconstructBlocks_head?_getD p hne (fun _ hy ↦ u.one_le_blocks hy)]
          omega
      · ext1
        exact reconstructBlocks_map_succ_div_two p (fun _ hy ↦ u.one_le_blocks hy)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    have halt : listCongrSuccessions 2 0 c.blocks = 0 := hc.2.1
    have hp' : c.blocks ≠ [] → c.blocks.head?.getD 0 % 2 = p % 2 := by
      intro _
      rw [hc.2.2]
      omega
    have hsum := two_mul_sum_map_succ_div_two c.blocks halt p hp'
    rw [c.blocks_length, hc.1, c.blocks_sum] at hsum
    omega

private lemma countParity_zero_eq_add_firstParity (n L : ℕ) :
    countParity n L 0 =
      #{c : Composition n |
          c.length = L ∧ paritySuccessions c = 0 ∧ c.blocks.head?.getD 0 % 2 = 0} +
        #{c : Composition n |
          c.length = L ∧ paritySuccessions c = 0 ∧ c.blocks.head?.getD 0 % 2 = 1} := by
  rw [countParity_def, countMCongr_def, countCongr_def]
  have hS : #{c : Composition n | c.length = L ∧ congrSuccessions 2 0 c = 0} =
      #((Finset.univ.filter fun c : Composition n ↦ c.length = L ∧ paritySuccessions c = 0)) :=
    rfl
  rw [hS]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun c : Composition n ↦ c.length = L ∧ paritySuccessions c = 0)
    (fun c : Composition n ↦ c.blocks.head?.getD 0 % 2 = 0)
  rw [← hpart]
  congr 1
  · congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, by omega⟩⟩

/-- Exact count of parity-alternating compositions of `n` having positive even length `2 * d`
(`1 ≤ n`, `1 ≤ d`). -/
theorem countParity_two_mul_zero {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    countParity n (2 * d) 0 =
      if n ≡ d [MOD 2] then 2 * ((n + d) / 2 - 1).choose (2 * d - 1) else 0 := by
  rw [countParity_zero_eq_add_firstParity,
    card_parityAlt_firstParity hn (by omega : 1 ≤ 2 * d) (by decide),
    card_parityAlt_firstParity hn (by omega : 1 ≤ 2 * d) (by decide)]
  have ha0 : altOddCount (2 * d) 0 = d := by
    simp [altOddCount]
  have ha1 : altOddCount (2 * d) 1 = d := by
    simp [altOddCount]
    omega
  rw [ha0, ha1]
  have hmod : (n + d) % 2 = 0 ↔ n ≡ d [MOD 2] := by
    rw [Nat.ModEq]
    omega
  by_cases h : n ≡ d [MOD 2]
  · have h0 : (n + d) % 2 = 0 := hmod.mpr h
    simp only [h0, ↓reduceIte, h]
    omega
  · have h1 : (n + d) % 2 ≠ 0 := mt hmod.mp h
    simp only [h1, ↓reduceIte, h, add_zero]

/-- Exact count of parity-alternating compositions of `n` having even length `2 * d` for all
`d : ℕ` (`1 ≤ n`). -/
theorem countParity_two_mul_zero_all {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    countParity n (2 * d) 0 =
      if d = 0 then 0
      else if n ≡ d [MOD 2] then 2 * ((n + d) / 2 - 1).choose (2 * d - 1) else 0 := by
  cases d with
  | zero =>
    simp only [mul_zero, ↓reduceIte, countParity_def, countMCongr_def, countCongr_zero_length,
      show n ≠ 0 by omega, false_and]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact countParity_two_mul_zero hn (Nat.succ_pos k)

/-- Exact count of parity-alternating compositions of `n` having odd length `2 * d + 1`
(`1 ≤ n`, `d : ℕ`). -/
theorem countParity_two_mul_add_one_zero {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    countParity n (2 * d + 1) 0 =
      if n ≡ d [MOD 2] then ((n + d) / 2 - 1).choose (2 * d)
      else ((n + d - 1) / 2).choose (2 * d) := by
  rw [countParity_zero_eq_add_firstParity,
    card_parityAlt_firstParity hn (by omega : 1 ≤ 2 * d + 1) (by decide),
    card_parityAlt_firstParity hn (by omega : 1 ≤ 2 * d + 1) (by decide)]
  have ha0 : altOddCount (2 * d + 1) 0 = d := by
    simp [altOddCount]
    omega
  have ha1 : altOddCount (2 * d + 1) 1 = d + 1 := by
    simp [altOddCount]
    omega
  rw [ha0, ha1]
  have hmod : (n + d) % 2 = 0 ↔ n ≡ d [MOD 2] := by
    rw [Nat.ModEq]
    omega
  have hdiv : (n + (d + 1)) / 2 - 1 = (n + d - 1) / 2 := by omega
  by_cases h : n ≡ d [MOD 2]
  · have h0 : (n + d) % 2 = 0 := hmod.mpr h
    have h1 : (n + (d + 1)) % 2 ≠ 0 := by omega
    simp only [h0, h1, ↓reduceIte, h, add_zero, Nat.add_sub_cancel]
  · have h0 : (n + d) % 2 ≠ 0 := mt hmod.mp h
    have h1 : (n + (d + 1)) % 2 = 0 := by omega
    simp only [h0, h1, ↓reduceIte, h, zero_add, Nat.add_sub_cancel, hdiv]

/-! ### Order-4 recurrence for `parityAltCount` -/

private def parityAltOddCount (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n + 1), countParityOdd n d 0

private def parityAltEvenCount (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n + 1), countParityEven n d 0

private lemma parityAltOddCount_add_even {n : ℕ} (hn : 1 ≤ n) :
    parityAltOddCount n + parityAltEvenCount n = parityAltCount n := by
  rw [parityAltOddCount, parityAltEvenCount, ← Finset.sum_add_distrib,
    ← sum_countParity_eq_parityAltCount]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [countParityOdd_zero_length, countParityEven_zero_length, zero_add,
      countParity_def, countMCongr_def, countCongr_zero_length]
    simp [show n ≠ 0 by omega]
  · exact countParityOdd_add_even n hd 0

private lemma countParityMod_one_length (r n : ℕ) :
    ∑ fp ∈ (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = r), countCongrFirst 2 0 fp n 1 0 =
      if 1 ≤ n ∧ n % 2 = r then 1 else 0 := by
  have hsing : ∀ fp ∈ (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = r),
      countCongrFirst 2 0 fp n 1 0 = if fp = n then 1 else 0 := by
    intro fp hfp
    rw [Finset.mem_filter, Finset.mem_Icc] at hfp
    rw [countCongrFirst_one_length]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hsing]
  split_ifs with hn
  · have hmem : n ∈ (Finset.Icc 1 n).filter (fun fp ↦ fp % 2 = r) := by
      simp [Finset.mem_filter, Finset.mem_Icc, hn]
    rw [Finset.sum_ite_eq']
    simp only [hmem, ↓reduceIte]
  · rw [Finset.sum_eq_zero]
    intro fp hfp
    rw [Finset.mem_filter, Finset.mem_Icc] at hfp
    simp only [show fp ≠ n by omega, ↓reduceIte]

private lemma sum_range_eq_of_gt {m N : ℕ} (hm : m ≤ N) (f : ℕ → ℕ)
    (hf : ∀ d, m < d → f d = 0) :
    ∑ d ∈ Finset.range (N + 1), f d = ∑ d ∈ Finset.range (m + 1), f d := by
  have hsplit : N + 1 = (m + 1) + (N - m) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ d ∈ Finset.range (N - m), f (m + 1 + d) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ hf (m + 1 + d) (by omega)
  rw [hzero, add_zero]

private lemma parityAltOddCount_rec {n : ℕ} (hn : 2 ≤ n) :
    parityAltOddCount n = parityAltOddCount (n - 2) + parityAltEvenCount (n - 1) := by
  have hsplit_n : n + 1 = 2 + (n - 1) := by omega
  have hLHS : parityAltOddCount n = countParityOdd n 1 0 +
      ∑ d ∈ Finset.range (n - 1), countParityOdd n (d + 2) 0 := by
    rw [parityAltOddCount, hsplit_n, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_range_one, countParityOdd_zero_length, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ by rw [Nat.add_comm 2 d]
  have hstep : ∑ d ∈ Finset.range (n - 1), countParityOdd n (d + 2) 0 =
      (∑ d ∈ Finset.range (n - 1), countParityOdd (n - 2) (d + 2) 0) +
        (∑ d ∈ Finset.range (n - 1), countParityEven (n - 1) (d + 1) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hrec := countParityOdd_rec (by omega : 1 ≤ n) (by omega : 2 ≤ d + 2) 0
    simpa using hrec
  have hO : countParityOdd n 1 0 +
      ∑ d ∈ Finset.range (n - 1), countParityOdd (n - 2) (d + 2) 0 =
      parityAltOddCount (n - 2) := by
    have h1 : countParityOdd n 1 0 = countParityOdd (n - 2) 1 0 := by
      rw [countParityOdd, countParityOdd, countParityMod_one_length, countParityMod_one_length]
      split_ifs <;> omega
    rw [h1, parityAltOddCount,
      ← sum_range_eq_of_gt (by omega : n - 2 ≤ n) (fun d ↦ countParityOdd (n - 2) d 0)
        (fun d hd ↦ countParityOdd_eq_zero_of_length_gt hd),
      hsplit_n, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one,
      countParityOdd_zero_length, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ by rw [Nat.add_comm 2 d]
  have hE : ∑ d ∈ Finset.range (n - 1), countParityEven (n - 1) (d + 1) 0 =
      parityAltEvenCount (n - 1) := by
    rw [parityAltEvenCount,
      ← sum_range_eq_of_gt (by omega : n - 1 ≤ n - 1) (fun d ↦ countParityEven (n - 1) d 0)
        (fun d hd ↦ countParityEven_eq_zero_of_length_gt hd)]
    have hsp : (n - 1) + 1 = 1 + (n - 1) := by omega
    rw [hsp, Finset.sum_range_add, Finset.sum_range_one, countParityEven_zero_length, zero_add]
    refine Finset.sum_congr rfl fun d _ ↦ by rw [Nat.add_comm 1 d]
  rw [hLHS, hstep]
  omega

private lemma parityAltEvenCount_rec {n : ℕ} (hn : 3 ≤ n) :
    parityAltEvenCount n = parityAltEvenCount (n - 2) + parityAltOddCount (n - 2) := by
  have hsplit_n : n + 1 = 2 + (n - 1) := by omega
  have hLHS : parityAltEvenCount n = countParityEven n 1 0 +
      ∑ d ∈ Finset.range (n - 1), countParityEven n (d + 2) 0 := by
    rw [parityAltEvenCount, hsplit_n, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_range_one, countParityEven_zero_length, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ by rw [Nat.add_comm 2 d]
  have hstep : ∑ d ∈ Finset.range (n - 1), countParityEven n (d + 2) 0 =
      (∑ d ∈ Finset.range (n - 1), countParityEven (n - 2) (d + 2) 0) +
        (∑ d ∈ Finset.range (n - 1), countParityOdd (n - 2) (d + 1) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hrec := countParityEven_rec (by omega : 2 ≤ n) (by omega : 2 ≤ d + 2) 0
    simpa using hrec
  have hE : countParityEven n 1 0 +
      ∑ d ∈ Finset.range (n - 1), countParityEven (n - 2) (d + 2) 0 =
      parityAltEvenCount (n - 2) := by
    have h1 : countParityEven n 1 0 = countParityEven (n - 2) 1 0 := by
      rw [countParityEven, countParityEven, countParityMod_one_length, countParityMod_one_length]
      split_ifs <;> omega
    rw [h1, parityAltEvenCount,
      ← sum_range_eq_of_gt (by omega : n - 2 ≤ n) (fun d ↦ countParityEven (n - 2) d 0)
        (fun d hd ↦ countParityEven_eq_zero_of_length_gt hd),
      hsplit_n, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one,
      countParityEven_zero_length, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ by rw [Nat.add_comm 2 d]
  have hO : ∑ d ∈ Finset.range (n - 1), countParityOdd (n - 2) (d + 1) 0 =
      parityAltOddCount (n - 2) := by
    rw [parityAltOddCount,
      ← sum_range_eq_of_gt (by omega : n - 2 ≤ n - 1) (fun d ↦ countParityOdd (n - 2) d 0)
        (fun d hd ↦ countParityOdd_eq_zero_of_length_gt hd)]
    have hsp : (n - 1) + 1 = 1 + (n - 1) := by omega
    rw [hsp, Finset.sum_range_add, Finset.sum_range_one, countParityOdd_zero_length, zero_add]
    refine Finset.sum_congr rfl fun d _ ↦ by rw [Nat.add_comm 1 d]
  rw [hLHS, hstep]
  omega

/-- Concrete check: `parityAltCount 4 = 2`. -/
theorem parityAltCount_four : parityAltCount 4 = 2 := by
  rw [← sum_countParity_eq_parityAltCount]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : countParity 4 0 0 = 0 := by
    rw [countParity_def, countMCongr_def, countCongr_zero_length]
    decide
  have h1 : countParity 4 1 0 = 1 := by
    rw [countParity_def, countMCongr_def, countCongr_one_length 2 0 (by decide : 1 ≤ 4) 0]
    decide
  have h2 : countParity 4 2 0 = 0 := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, countParity_two_mul_zero (by decide) (by decide)]
    decide
  have h3 : countParity 4 3 0 = 1 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, countParity_two_mul_add_one_zero (by decide) 1]
    decide
  have h4 : countParity 4 4 0 = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, countParity_two_mul_zero (by decide) (by decide)]
    decide
  rw [h0, h1, h2, h3, h4]

/-- Natural-number form of the order-4 recurrence for `parityAltCount` (`4 ≤ n`). -/
theorem parityAltCount_rec_nat {n : ℕ} (hn : 4 ≤ n) :
    parityAltCount n + parityAltCount (n - 4) =
      2 * parityAltCount (n - 2) + parityAltCount (n - 3) := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · simp [parityAltCount_four, parityAltCount_zero, parityAltCount_two, parityAltCount_one]
  · have hsum_n := parityAltOddCount_add_even (by omega : 1 ≤ n)
    have hsum_2 := parityAltOddCount_add_even (by omega : 1 ≤ n - 2)
    have hsum_3 := parityAltOddCount_add_even (by omega : 1 ≤ n - 3)
    have hsum_4 := parityAltOddCount_add_even (by omega : 1 ≤ n - 4)
    have hO_n := parityAltOddCount_rec (by omega : 2 ≤ n)
    have hE_n := parityAltEvenCount_rec (by omega : 3 ≤ n)
    have hE_1 := parityAltEvenCount_rec (by omega : 3 ≤ n - 1)
    have hE_2 := parityAltEvenCount_rec (by omega : 3 ≤ n - 2)
    rw [show n - 1 - 2 = n - 3 by omega] at hE_1
    rw [show n - 2 - 2 = n - 4 by omega] at hE_2
    omega

/-- Order-4 recurrence for `parityAltCount` over `ℤ` (`4 ≤ n`). -/
theorem parityAltCount_rec {n : ℕ} (hn : 4 ≤ n) :
    (parityAltCount n : ℤ) =
      2 * parityAltCount (n - 2) + parityAltCount (n - 3) - parityAltCount (n - 4) := by
  have h := parityAltCount_rec_nat hn
  omega

/-! ### Explicit binomial sum identities for `parityAltCount` -/

private lemma choose_add_two_eq (a b : ℕ) (hb : 2 ≤ b) :
    (a + 2).choose b = a.choose b + 2 * a.choose (b - 1) + a.choose (b - 2) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [show c + 2 - 1 = c + 1 by omega, show c + 2 - 2 = c by omega,
    Nat.choose_succ_succ (a + 1) (c + 1), Nat.choose_succ_succ a c,
    Nat.choose_succ_succ a (c + 1)]
  simp only [Nat.succ_eq_add_one]
  rw [show c + 1 + 1 = c + 2 by omega]
  omega

private lemma sum_range_four_mul (f : ℕ → ℕ) (k : ℕ) :
    ∑ L ∈ Finset.range (4 * k), f L =
      ∑ d ∈ Finset.range k, (f (4 * d) + f (4 * d + 1) + f (4 * d + 2) + f (4 * d + 3)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

/-- Explicit binomial sum formula for `parityAltCount (2 * n)`. -/
theorem parityAltCount_two_mul (n : ℕ) :
    parityAltCount (2 * n) =
      ∑ d ∈ Finset.range ((n + 1) / 3 + 1), (n + d + 1).choose (4 * d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [parityAltCount_zero]
  · rw [← sum_countParity_eq_parityAltCount]
    have hext : ∑ L ∈ Finset.range (2 * n + 1), countParity (2 * n) L 0 =
        ∑ L ∈ Finset.range (4 * n + 3), countParity (2 * n) L 0 := by
      have hsp : 4 * n + 3 = (2 * n + 1) + (2 * n + 2) := by omega
      conv_rhs => rw [hsp, Finset.sum_range_add]
      have hzero : ∑ L ∈ Finset.range (2 * n + 2), countParity (2 * n) (2 * n + 1 + L) 0 = 0 :=
        Finset.sum_eq_zero fun L _ ↦ by
          rw [countParity_def, countMCongr_def]
          exact countCongr_eq_zero_of_length_gt (by omega)
      rw [hzero, add_zero]
    rw [hext, show 4 * n + 3 = 3 + 4 * n by omega, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hg0 : countParity (2 * n) 0 0 = 0 := by
      rw [countParity_def, countMCongr_def, countCongr_zero_length]
      simp [show 2 * n ≠ 0 by omega]
    have hg1 : countParity (2 * n) 1 0 = (n + 0 + 1).choose (4 * 0) := by
      rw [countParity_def, countMCongr_def, countCongr_one_length 2 0 (by omega : 1 ≤ 2 * n) 0]
      simp
    have hg2 : countParity (2 * n) 2 0 = 0 := by
      rw [show (2 : ℕ) = 2 * 1 by rfl, countParity_two_mul_zero (by omega) (by decide)]
      simp only [show ¬ 2 * n ≡ 1 [MOD 2] by rw [Nat.ModEq]; omega, ↓reduceIte]
    have h4 : ∑ L ∈ Finset.range (4 * n), countParity (2 * n) (3 + L) 0 =
        ∑ d ∈ Finset.range n, (n + (d + 1) + 1).choose (4 * (d + 1)) := by
      rw [sum_range_four_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have h3 : countParity (2 * n) (3 + 4 * d) 0 = (n + d).choose (4 * d + 2) := by
        rw [show 3 + 4 * d = 2 * (2 * d + 1) + 1 by omega,
          countParity_two_mul_add_one_zero (by omega : 1 ≤ 2 * n) (2 * d + 1)]
        simp only [show ¬ 2 * n ≡ 2 * d + 1 [MOD 2] by rw [Nat.ModEq]; omega, ↓reduceIte]
        congr 1 <;> omega
      have h4' : countParity (2 * n) (3 + (4 * d + 1)) 0 = 2 * (n + d).choose (4 * d + 3) := by
        rw [show 3 + (4 * d + 1) = 2 * (2 * d + 2) by omega,
          countParity_two_mul_zero (by omega : 1 ≤ 2 * n) (by omega : 1 ≤ 2 * d + 2)]
        simp only [show 2 * n ≡ 2 * d + 2 [MOD 2] by rw [Nat.ModEq]; omega, ↓reduceIte]
        congr 2 <;> omega
      have h5 : countParity (2 * n) (3 + (4 * d + 2)) 0 = (n + d).choose (4 * d + 4) := by
        rw [show 3 + (4 * d + 2) = 2 * (2 * d + 2) + 1 by omega,
          countParity_two_mul_add_one_zero (by omega : 1 ≤ 2 * n) (2 * d + 2)]
        simp only [show 2 * n ≡ 2 * d + 2 [MOD 2] by rw [Nat.ModEq]; omega, ↓reduceIte]
        congr 1 <;> omega
      have h6 : countParity (2 * n) (3 + (4 * d + 3)) 0 = 0 := by
        rw [show 3 + (4 * d + 3) = 2 * (2 * d + 3) by omega,
          countParity_two_mul_zero (by omega : 1 ≤ 2 * n) (by omega : 1 ≤ 2 * d + 3)]
        simp only [show ¬ 2 * n ≡ 2 * d + 3 [MOD 2] by rw [Nat.ModEq]; omega, ↓reduceIte]
      rw [h3, h4', h5, h6, add_zero]
      have hch := choose_add_two_eq (n + d) (4 * d + 4) (by omega)
      simp only [show 4 * d + 4 - 1 = 4 * d + 3 by omega,
        show 4 * d + 4 - 2 = 4 * d + 2 by omega] at hch
      rw [show n + (d + 1) + 1 = n + d + 2 by omega, show 4 * (d + 1) = 4 * d + 4 by omega, hch]
      omega
    rw [hg0, hg1, hg2, zero_add, add_zero, h4, add_comm ((n + 0 + 1).choose (4 * 0)),
      ← Finset.sum_range_succ' (fun d ↦ (n + d + 1).choose (4 * d)) n]
    have hle : (n + 1) / 3 ≤ n := by omega
    exact sum_range_eq_of_gt hle (fun d ↦ (n + d + 1).choose (4 * d)) fun d hd ↦
      Nat.choose_eq_zero_of_lt (by omega)

/-- Explicit binomial sum formula for `parityAltCount (2 * n + 1)`. -/
theorem parityAltCount_two_mul_add_one (n : ℕ) :
    parityAltCount (2 * n + 1) =
      ∑ d ∈ Finset.range (n / 3 + 1), (n + d + 2).choose (4 * d + 2) := by
  rw [← sum_countParity_eq_parityAltCount]
  have hext : ∑ L ∈ Finset.range (2 * n + 2), countParity (2 * n + 1) L 0 =
      ∑ L ∈ Finset.range (4 * (n + 1)), countParity (2 * n + 1) L 0 := by
    have hsp : 4 * (n + 1) = (2 * n + 2) + (2 * n + 2) := by omega
    conv_rhs => rw [hsp, Finset.sum_range_add]
    have hzero : ∑ L ∈ Finset.range (2 * n + 2),
        countParity (2 * n + 1) (2 * n + 2 + L) 0 = 0 :=
      Finset.sum_eq_zero fun L _ ↦ by
        rw [countParity_def, countMCongr_def]
        exact countCongr_eq_zero_of_length_gt (by omega)
    rw [hzero, add_zero]
  rw [hext, sum_range_four_mul]
  have h4 : ∑ d ∈ Finset.range (n + 1),
      (countParity (2 * n + 1) (4 * d) 0 + countParity (2 * n + 1) (4 * d + 1) 0 +
        countParity (2 * n + 1) (4 * d + 2) 0 + countParity (2 * n + 1) (4 * d + 3) 0) =
      ∑ d ∈ Finset.range (n + 1), (n + d + 2).choose (4 * d + 2) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have h0 : countParity (2 * n + 1) (4 * d) 0 = 0 := by
      rw [show 4 * d = 2 * (2 * d) by omega,
        countParity_two_mul_zero_all (by omega : 1 ≤ 2 * n + 1) (2 * d)]
      split_ifs with hd0 hmod
      · rfl
      · rw [Nat.ModEq] at hmod; omega
      · rfl
    have h1 : countParity (2 * n + 1) (4 * d + 1) 0 = (n + d).choose (4 * d) := by
      rw [show 4 * d + 1 = 2 * (2 * d) + 1 by omega,
        countParity_two_mul_add_one_zero (by omega : 1 ≤ 2 * n + 1) (2 * d)]
      simp only [show ¬ 2 * n + 1 ≡ 2 * d [MOD 2] by rw [Nat.ModEq]; omega, ↓reduceIte]
      congr 1 <;> omega
    have h2 : countParity (2 * n + 1) (4 * d + 2) 0 = 2 * (n + d).choose (4 * d + 1) := by
      rw [show 4 * d + 2 = 2 * (2 * d + 1) by omega,
        countParity_two_mul_zero (by omega : 1 ≤ 2 * n + 1) (by omega : 1 ≤ 2 * d + 1)]
      simp only [show 2 * n + 1 ≡ 2 * d + 1 [MOD 2] by rw [Nat.ModEq]; omega, ↓reduceIte]
      congr 2 <;> omega
    have h3 : countParity (2 * n + 1) (4 * d + 3) 0 = (n + d).choose (4 * d + 2) := by
      rw [show 4 * d + 3 = 2 * (2 * d + 1) + 1 by omega,
        countParity_two_mul_add_one_zero (by omega : 1 ≤ 2 * n + 1) (2 * d + 1)]
      simp only [show 2 * n + 1 ≡ 2 * d + 1 [MOD 2] by rw [Nat.ModEq]; omega, ↓reduceIte]
      congr 1 <;> omega
    rw [h0, h1, h2, h3, zero_add]
    have hch := choose_add_two_eq (n + d) (4 * d + 2) (by omega)
    simp only [show 4 * d + 2 - 1 = 4 * d + 1 by omega,
      show 4 * d + 2 - 2 = 4 * d by omega] at hch
    rw [hch]
    omega
  rw [h4]
  have hle : n / 3 ≤ n := Nat.div_le_self n 3
  exact sum_range_eq_of_gt hle (fun d ↦ (n + d + 2).choose (4 * d + 2)) fun d hd ↦
    Nat.choose_eq_zero_of_lt (by omega)

end Papers.arxiv_1307_7390
