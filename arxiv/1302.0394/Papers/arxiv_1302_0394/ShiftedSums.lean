module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogang Liu, Yuan Luo, "The weight
   distributions of some cyclic codes with three or four nonzeros over F3", arXiv:1302.0394
   (v1), https://arxiv.org/abs/1302.0394v1. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1302_0394.FourthMoment

import Mathlib.FieldTheory.Finite.Trace
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Shifted Quadratic Exponential Sums and Table II (`TAB01`, Lemma `C001`, `TAB02`)

This module formalizes under standard Lean axioms the first half of Section 4 of
`arXivcyclic.tex` (`arXiv:1302.0394v1`) over $\mathbb{F}_3$ for
$m \equiv 1 \pmod 4$ and $3 \nmid m$:

1. **Rank and quadratic-character classification (`TAB01`)**: exact 1-to-1 correspondence between
   the 10 pairs `((rank H : ℤ) = (m : ℤ) - (j : ℤ), diagQuadChar H = δ)` (`j ∈ {0, 1, 2, 3, 4}`,
   `δ ∈ {1, -1}`) of `FiniteField.traceQuadMatrix 3 2 α b` for nonzero `α` and the 10 value sets
   `expSumTriplesSet 3 F ε j` (`ε = tab01Sign j δ`) with multiplicities
   `n_0, n_{±1, 1}, n_2, n_{±1, 3}, n_4`, together with the `ℕ`-rank specializations for $1 < m$.
2. **Shifted exponential-sum multiplicities (`C001` and all 40 cells of `TAB02`)**: bijectivity
   of `traceShiftVec 3 b : F → (Fin m → ZMod 3)`, unconditional evaluation over `ℚ` (`zpow`) of
   every `(rank, Δ)` block (`c001_tab02_block_rat`) and the global shifted-sum distribution
   (`c001_tab02`) for all $m \equiv 1 \pmod 4$ with $3 \nmid m$ (including $m = 1$), plus explicit
   natural-number / integer evaluations of all 40 cells (`c001_tab02_r_*_delta_*`,
   `c001_tab02_nat`) when $1 < m$.

## Main declarations

* `tab01Sign`, `tab01Sign_def`, `tab01Sign_involutive`, `tab01Sign_mem`,
  `mem_expSumTriplesSet_iff_rank_and_diagQuadChar`,
  `mem_expSumTriplesSet_iff_rank_and_diagQuadChar_int`, `rank_eq_sub_imp_ne_zero`,
  `tab01_card_rank_and_diagQuadChar`, `tab01_card_rank_and_diagQuadChar_int`.
* `traceShiftVec_bijective`, `card_expSumShiftedQuadPoly_eq_zero`,
  `card_expSumShiftedQuadPoly_eq_stdAddChar_mul`, `tab02CountZero`, `tab02CountShift`,
  `tab02CountShift_explicit`, `tab02CountZeroQ`, `tab02CountShiftQ`, `tab02CountShiftQ_explicit`,
  `tab02BlockPred`, `c001_tab02_block`, `c001_tab02_block_rat`, `c001_tab02_r_m_delta_one`,
  `c001_tab02_r_m_delta_two`, `c001_tab02_r_m_sub_one_delta_one`,
  `c001_tab02_r_m_sub_one_delta_two`, `c001_tab02_r_m_sub_two_delta_one`,
  `c001_tab02_r_m_sub_two_delta_two`, `c001_tab02_r_m_sub_three_delta_one`,
  `c001_tab02_r_m_sub_three_delta_two`, `c001_tab02_r_m_sub_four_delta_one`,
  `c001_tab02_r_m_sub_four_delta_two`, `shifted_val_disjoint_across_blocks`,
  `expSumTripleVal_ne_zero`, `c001_tab02_nat`, `c001_tab02`.

## Source correspondence

* `arXivcyclic.tex` (`arXiv:1302.0394v1`): Section 4 (`TAB01`,
  `SE0003`, `C001`, `TAB02`, `N001`, `N01`, `QE01`, `QE02`, `N02`, `SE0001`, `SE0002`).
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_1302_0394

section TernaryHelpers

local instance instFactPrimeThreeShifted : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Exhaustive case split for `c : ZMod 3`. -/
theorem zmod_three_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  revert c; decide

/-- Over `ZMod 3`, `Fintype.card F = 3 ^ m` implies `Module.finrank (ZMod 3) F = m`. -/
theorem finrank_zmod_three_eq_of_card {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hF : Fintype.card F = 3 ^ m) : Module.finrank (ZMod 3) F = m := by
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := F)
  rw [Nat.card_eq_fintype_card, Nat.card_zmod, hF] at hpow
  exact (Nat.pow_right_injective (by decide : 1 < 3) hpow).symm

/-- Real and imaginary parts of `ZMod.stdAddChar (1 : ZMod 3)` and `ZMod.stdAddChar (2 : ZMod 3)`.
-/
theorem stdAddChar_zmod_three_re_im :
    (ZMod.stdAddChar (1 : ZMod 3)).re = -1 / 2 ∧
    (ZMod.stdAddChar (1 : ZMod 3)).im = Real.sqrt 3 / 2 ∧
    (ZMod.stdAddChar (2 : ZMod 3)).re = -1 / 2 ∧
    (ZMod.stdAddChar (2 : ZMod 3)).im = -(Real.sqrt 3 / 2) := by
  have hsum : 1 + ZMod.stdAddChar (1 : ZMod 3) + ZMod.stdAddChar (2 : ZMod 3) = 0 := by
    have h := AddChar.sum_mulShift (1 : ZMod 3) (ZMod.isPrimitive_stdAddChar 3)
    rw [show (if (1 : ZMod 3) = 0 then Fintype.card (ZMod 3) else 0) = 0 by decide, Nat.cast_zero,
      show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h
    simp only [mul_one, AddChar.map_zero_eq_one] at h; linear_combination h
  have hsub : ZMod.stdAddChar (1 : ZMod 3) - ZMod.stdAddChar (2 : ZMod 3) =
      Complex.I * (Real.sqrt 3 : ℂ) := by
    have hG := ZMod.sum_legendreSym_mul_stdAddChar_prime_eq (p := 3) (by decide) (a := 1)
      (by decide)
    rw [show legendreSym 3 1 = 1 by decide, show (3 - 1) / 2 % 2 = 1 by decide, pow_one,
      show ((3 : ℕ) : ℝ) = 3 by norm_num,
      show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      show legendreSym 3 ((0 : ZMod 3).val : ℤ) = 0 by decide,
      show legendreSym 3 ((1 : ZMod 3).val : ℤ) = 1 by decide,
      show legendreSym 3 ((2 : ZMod 3).val : ℤ) = -1 by decide] at hG
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul,
      zero_add] at hG; exact hG
  have h1 : ZMod.stdAddChar (1 : ZMod 3) = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
    linear_combination (hsum + hsub) / 2
  have h2 : ZMod.stdAddChar (2 : ZMod 3) = (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
    linear_combination (hsum - hsub) / 2
  rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im]; ring

private lemma stdAddChar_zmod_three_two_eq_sq :
    ZMod.stdAddChar (2 : ZMod 3) = ZMod.stdAddChar (1 : ZMod 3) ^ 2 := by
  rw [sq, ← AddChar.map_add_eq_mul]; rfl

end TernaryHelpers

/-! ### 1. Section 4, Table I (`TAB01`): Rank and `diagQuadChar` correspondence -/

section Tab01

local instance instFactPrimeThreeTab01 : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Local `Invertible (2 : ZMod 3)` instance for Section `Tab01`. -/
noncomputable local instance instInvTwoTab01 : Invertible (2 : ZMod 3) :=
  invertibleTwoZMod (by decide)

/-- Sign map linking `(j, δ)` (`rank H = m - j`, `diagQuadChar H = δ ∈ {1, -1}`) to the sign `ε`
of `expSumTriplesSet 3 F ε j` when `m % 4 = 1`: `δ` for `j ∈ {0, 1, 4}` and `-δ` for `j ∈ {2, 3}`
(accounting for `I ^ (m - j)` at `j = 2, 3`). -/
def tab01Sign (j : ℕ) (δ : ℤ) : ℤ :=
  if j = 2 ∨ j = 3 then -δ else δ

/-- Defining equation for `tab01Sign`. -/
theorem tab01Sign_def (j : ℕ) (δ : ℤ) :
    tab01Sign j δ = if j = 2 ∨ j = 3 then -δ else δ := rfl

/-- `tab01Sign j` is an involution on `ℤ`. -/
@[simp, grind =]
theorem tab01Sign_involutive (j : ℕ) (δ : ℤ) : tab01Sign j (tab01Sign j δ) = δ := by
  rw [tab01Sign_def, tab01Sign_def]; split_ifs <;> ring

/-- `tab01Sign j` preserves the sign set `{1, -1}`. -/
theorem tab01Sign_mem {j : ℕ} {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    tab01Sign j δ = 1 ∨ tab01Sign j δ = -1 := by
  rw [tab01Sign_def]; rcases hδ with rfl | rfl <;> split_ifs <;> simp

private lemma complex_I_pow_of_mod_four {r : ℕ} :
    Complex.I ^ r =
      if r % 4 = 0 then 1 else if r % 4 = 1 then Complex.I
      else if r % 4 = 2 then -1 else -Complex.I := by
  conv_lhs => rw [← Nat.div_add_mod r 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have hlt : r % 4 < 4 := Nat.mod_lt r (by decide)
  interval_cases hrem : r % 4 <;> simp [pow_succ]

/-- **Rank and `diagQuadChar` membership equivalence (`1 < m`)**: for `1 < m`, `m % 4 = 1`,
`|F| = 3 ^ m`, `j ∈ {0, 1, 2, 3, 4}`, and `δ ∈ {1, -1}`, a triple `α : Fin 3 → F` belongs to
`expSumTriplesSet 3 F (tab01Sign j δ) j` if and only if `α ≠ 0`,
`(traceQuadMatrix 3 2 α b).rank = m - j`, and `(traceQuadMatrix_isSymm 3 2 α b).diagQuadChar = δ`.
-/
theorem mem_expSumTriplesSet_iff_rank_and_diagQuadChar {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1)
    (hF : Fintype.card F = 3 ^ m) (b : Module.Basis (Fin m) (ZMod 3) F)
    {j : ℕ} (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (α : Fin 3 → F) :
    α ∈ expSumTriplesSet 3 F (tab01Sign j δ) j ↔
      α ≠ 0 ∧ (FiniteField.traceQuadMatrix 3 2 α b).rank = m - j ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 α b).diagQuadChar = δ := by
  have hm5 : 5 ≤ m := by omega
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  have hfin : Module.finrank (ZMod 3) F = m := finrank_zmod_three_eq_of_card hF
  let H := FiniteField.traceQuadMatrix 3 2 α b
  have hH : H.IsSymm := FiniteField.traceQuadMatrix_isSymm 3 2 α b
  have hrpow_even (k : ℕ) (hk : Even (m + k)) :
      (((3 : ℝ) ^ (((m : ℝ) + (k : ℝ)) / 2) : ℝ) : ℂ) = (3 : ℂ) ^ ((m + k) / 2) := by
    have h2 : m + k = 2 * ((m + k) / 2) := by obtain ⟨t, ht⟩ := hk; omega
    have hexp : ((m : ℝ) + (k : ℝ)) / 2 = (((m + k) / 2 : ℕ) : ℝ) := by
      have : (m : ℝ) + (k : ℝ) = ((2 * ((m + k) / 2) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this ⊢; linarith
    rw [hexp, Real.rpow_natCast]; push_cast; rfl
  have heval : ∀ {j' : ℕ}, j' ∈ ({0, 1, 2, 3, 4} : Finset ℕ) → H.rank = m - j' →
      expSumQuadPoly 3 F 2 α = expSumTripleVal 3 F (tab01Sign j' hH.diagQuadChar) j' := by
    intro j' hj' hr'
    rw [expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix (by decide) 2 α b,
      fl002_part_i_mod_four_eq_three (p := 3) (by decide) hH, hr', expSumTripleVal_def, hfin]
    have hjle : j' ≤ m := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj'; omega
    rw [show ((m : ℝ) - ((m - j' : ℕ) : ℝ) / 2) = (((m : ℝ) + (j' : ℝ)) / 2) by
      rw [Nat.cast_sub hjle]; ring]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · rw [complex_I_pow_of_mod_four, tab01Sign_def]
      simp only [show (m - 0) % 4 = 1 by omega, Nat.reduceEqDiff, ↓reduceIte, or_self,
        (by decide : Even 0)]; ring
    · rw [complex_I_pow_of_mod_four, tab01Sign_def]
      simp only [show (m - 1) % 4 = 0 by omega, Nat.reduceEqDiff, ↓reduceIte, or_self,
        (by decide : ¬ Even 1), show ((3 : ℕ) : ℝ) = 3 by norm_num]
      rw [hrpow_even 1 ⟨(m + 1) / 2, by omega⟩]; ring
    · rw [complex_I_pow_of_mod_four, tab01Sign_def]
      simp only [show (m - 2) % 4 = 3 by omega, Nat.reduceEqDiff, ↓reduceIte, true_or,
        (by decide : Even 2), Int.cast_neg]; ring
    · rw [complex_I_pow_of_mod_four, tab01Sign_def]
      simp only [show (m - 3) % 4 = 2 by omega, Nat.reduceEqDiff, ↓reduceIte, or_true,
        (by decide : ¬ Even 3), Int.cast_neg, show ((3 : ℕ) : ℝ) = 3 by norm_num]
      rw [show (((m : ℝ) + (3 : ℝ)) / 2) = (((m : ℝ) + ((3 : ℕ) : ℝ)) / 2) by norm_num,
        hrpow_even 3 ⟨(m + 3) / 2, by omega⟩]; ring
    · rw [complex_I_pow_of_mod_four, tab01Sign_def]
      simp only [show (m - 4) % 4 = 1 by omega, Nat.reduceEqDiff, ↓reduceIte, or_self,
        (by decide : Even 4)]; ring
  constructor
  · intro hmem
    have hα : α ≠ 0 := (mem_expSumTriplesSet_iff.mp hmem).1
    have hα_prod : (α 0, α 1, α 2) ≠ (0, 0, 0) := fun h0 ↦ hα <| by
      ext i; fin_cases i
      · exact congrArg Prod.fst h0
      · exact congrArg (fun t : F × F × F ↦ t.2.1) h0
      · exact congrArg (fun t : F × F × F ↦ t.2.2) h0
    have hr_mem : H.rank ∈ ({m, m - 1, m - 2, m - 3, m - 4} : Set ℕ) := by
      dsimp only [H]; rw [show α = ![α 0, α 1, α 2] by ext i; fin_cases i <;> rfl]
      exact rq02_rank_mem (p := 3) (by decide) (by omega) b hα_prod
    let j' : ℕ := m - H.rank
    have hj'_mem : j' ∈ ({0, 1, 2, 3, 4} : Finset ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_mem
      simp only [Finset.mem_insert, Finset.mem_singleton, j']; omega
    have hr_eq : H.rank = m - j' := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_mem; dsimp only [j']; omega
    have hmem' : α ∈ expSumTriplesSet 3 F (tab01Sign j' hH.diagQuadChar) j' :=
      mem_expSumTriplesSet_iff.mpr ⟨hα, heval hj'_mem hr_eq⟩
    have hδ' : hH.diagQuadChar = 1 ∨ hH.diagQuadChar = -1 := hH.diagQuadChar_eq_one_or_neg_one
    have heq_pair : tab01Sign j δ = tab01Sign j' hH.diagQuadChar ∧ j = j' := by
      by_contra hnot
      exact Finset.disjoint_left.mp (disjoint_expSumTriplesSet hm_odd hF (tab01Sign_mem hδ)
        (tab01Sign_mem hδ') (by tauto)) hmem hmem'
    rcases heq_pair with ⟨hsign, hj_eq⟩
    rw [← hj_eq] at hsign hr_eq
    have hδ_eq : δ = hH.diagQuadChar := by simpa using congrArg (tab01Sign j) hsign
    exact ⟨hα, hr_eq, hδ_eq.symm⟩
  · rintro ⟨hα, hr, hdiag⟩
    exact mem_expSumTriplesSet_iff.mpr ⟨hα, hdiag ▸ heval hj hr⟩

/-- **Signed-rank and `diagQuadChar` membership equivalence (all `m % 4 = 1`)**: for any
`m % 4 = 1`, `|F| = 3 ^ m`, `j ∈ {0, 1, 2, 3, 4}`, and `δ ∈ {1, -1}`, a triple `α : Fin 3 → F`
belongs to `expSumTriplesSet 3 F (tab01Sign j δ) j` if and only if `α ≠ 0`,
`((traceQuadMatrix 3 2 α b).rank : ℤ) = (m : ℤ) - (j : ℤ)`, and
`(traceQuadMatrix_isSymm 3 2 α b).diagQuadChar = δ`. -/
theorem mem_expSumTriplesSet_iff_rank_and_diagQuadChar_int {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {m : ℕ} (hm4 : m % 4 = 1)
    (hF : Fintype.card F = 3 ^ m) (b : Module.Basis (Fin m) (ZMod 3) F)
    {j : ℕ} (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (α : Fin 3 → F) :
    α ∈ expSumTriplesSet 3 F (tab01Sign j δ) j ↔
      α ≠ 0 ∧ ((FiniteField.traceQuadMatrix 3 2 α b).rank : ℤ) = (m : ℤ) - (j : ℤ) ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 α b).diagQuadChar = δ := by
  by_cases hm1 : 1 < m
  · rw [mem_expSumTriplesSet_iff_rank_and_diagQuadChar hm1 hm4 hF b hj hδ]
    have hj_le : j ≤ m := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun hr ↦ by omega, fun hrZ ↦ by omega⟩
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    have hfin : Module.finrank (ZMod 3) F = 1 := finrank_zmod_three_eq_of_card hF
    let H := FiniteField.traceQuadMatrix 3 2 α b
    have hH : H.IsSymm := FiniteField.traceQuadMatrix_isSymm 3 2 α b
    have hr_le : H.rank ≤ 1 := by simpa using H.rank_le_width
    have heval1 : ∀ {j' : ℕ}, (j' = 0 ∨ j' = 1) → H.rank = 1 - j' →
        expSumQuadPoly 3 F 2 α = expSumTripleVal 3 F (tab01Sign j' hH.diagQuadChar) j' := by
      rintro j' (rfl | rfl) hr'
      · rw [expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix (by decide) 2 α b,
          fl002_part_i_mod_four_eq_three (p := 3) (by decide) hH, hr', expSumTripleVal_def, hfin]
        simp only [Nat.sub_zero, pow_one, tab01Sign_def, Nat.reduceEqDiff, or_self, ↓reduceIte,
          (by decide : Even 0), Nat.cast_one, Nat.cast_zero, show ((3 : ℕ) : ℝ) = 3 by norm_num]
        rw [show ((1 : ℝ) - (1 : ℝ) / 2) = (((1 : ℝ) + (0 : ℝ)) / 2) by ring]; ring
      · rw [expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix (by decide) 2 α b,
          fl002_part_i_mod_four_eq_three (p := 3) (by decide) hH, hr', expSumTripleVal_def, hfin]
        simp only [Nat.sub_self, pow_zero, one_mul, tab01Sign_def, Nat.reduceEqDiff, or_self,
          ↓reduceIte, (by decide : ¬ Even 1), Nat.cast_zero, Nat.cast_one, zero_div, sub_zero,
          Real.rpow_one, show (1 + 1) / 2 = 1 by decide]
        norm_num
    constructor
    · intro hmem
      have hα : α ≠ 0 := (mem_expSumTriplesSet_iff.mp hmem).1
      let j' : ℕ := 1 - H.rank
      have hj'01 : j' = 0 ∨ j' = 1 := by dsimp [j']; omega
      have hr_eq : H.rank = 1 - j' := by dsimp [j']; omega
      have hmem' : α ∈ expSumTriplesSet 3 F (tab01Sign j' hH.diagQuadChar) j' :=
        mem_expSumTriplesSet_iff.mpr ⟨hα, heval1 hj'01 hr_eq⟩
      have hδ' : hH.diagQuadChar = 1 ∨ hH.diagQuadChar = -1 := hH.diagQuadChar_eq_one_or_neg_one
      have heq_pair : tab01Sign j δ = tab01Sign j' hH.diagQuadChar ∧ j = j' := by
        by_contra hnot
        exact Finset.disjoint_left.mp (disjoint_expSumTriplesSet ⟨0, rfl⟩ hF (tab01Sign_mem hδ)
          (tab01Sign_mem hδ') (by tauto)) hmem hmem'
      rcases heq_pair with ⟨hsign, hj_eq⟩
      rw [← hj_eq] at hsign
      have hr_j : H.rank = 1 - j := by rw [hj_eq]; exact hr_eq
      have hδ_eq : δ = hH.diagQuadChar := by simpa using congrArg (tab01Sign j) hsign
      have hr_int : ((FiniteField.traceQuadMatrix 3 2 α b).rank : ℤ) = 1 - (j : ℤ) := by
        change (H.rank : ℤ) = 1 - (j : ℤ)
        rw [hr_j]
        rcases (hj_eq ▸ hj'01 : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
      exact ⟨hα, hr_int, hδ_eq.symm⟩
    · rintro ⟨hα, hrZ, hdiag⟩
      change (H.rank : ℤ) = 1 - (j : ℤ) at hrZ
      have hj01 : j = 0 ∨ j = 1 := by omega
      have hrN : H.rank = 1 - j := by
        rcases hj01 with rfl | rfl <;> exact Int.ofNat.inj hrZ
      exact mem_expSumTriplesSet_iff.mpr ⟨hα, hdiag ▸ heval1 hj01 hrN⟩

/-- When `1 < m` and `m % 4 = 1`, any `α : Fin 3 → F` whose matrix has rank `m - j`
(`j ∈ {0, 1, 2, 3, 4}`) is nonzero. -/
theorem rank_eq_sub_imp_ne_zero {F : Type*} [Field F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (b : Module.Basis (Fin m) (ZMod 3) F)
    {j : ℕ} (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) {α : Fin 3 → F}
    (hr : (FiniteField.traceQuadMatrix 3 2 α b).rank = m - j) : α ≠ 0 := by
  rintro rfl
  rw [FiniteField.traceQuadMatrix_zero, Matrix.rank_zero] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega

/-- **Rank and `diagQuadChar` block cardinality (`1 < m`)**: for `1 < m`, `m % 4 = 1`,
`|F| = 3 ^ m`, `j ∈ {0, 1, 2, 3, 4}`, and `δ ∈ {1, -1}`, the number of triples `α : Fin 3 → F`
with `(traceQuadMatrix 3 2 α b).rank = m - j` and `diagQuadChar = δ` equals
`nExpSum 3 F (tab01Sign j δ) j`. -/
theorem tab01_card_rank_and_diagQuadChar {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) {j : ℕ} (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ))
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    #{α : Fin 3 → F | (FiniteField.traceQuadMatrix 3 2 α b).rank = m - j ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 α b).diagQuadChar = δ} =
      nExpSum 3 F (tab01Sign j δ) j := by
  rw [nExpSum_def]; congr 1; ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mem_expSumTriplesSet_iff_rank_and_diagQuadChar hm1 hm4 hF b hj hδ]
  exact ⟨fun ⟨hr, hd⟩ ↦ ⟨rank_eq_sub_imp_ne_zero hm1 hm4 b hj hr, hr, hd⟩,
    fun ⟨_, hr, hd⟩ ↦ ⟨hr, hd⟩⟩

/-- **Signed-rank and `diagQuadChar` block cardinality (all `m % 4 = 1`)**: for any `m % 4 = 1`,
`|F| = 3 ^ m`, `j ∈ {0, 1, 2, 3, 4}`, and `δ ∈ {1, -1}`, the number of nonzero triples
`α : Fin 3 → F` with `((traceQuadMatrix 3 2 α b).rank : ℤ) = (m : ℤ) - (j : ℤ)` and
`diagQuadChar = δ` equals `nExpSum 3 F (tab01Sign j δ) j`. -/
theorem tab01_card_rank_and_diagQuadChar_int {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {m : ℕ} (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) {j : ℕ} (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ))
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    let _ : DecidableEq F := Classical.decEq F
    #{α : Fin 3 → F | α ≠ 0 ∧
        ((FiniteField.traceQuadMatrix 3 2 α b).rank : ℤ) = (m : ℤ) - (j : ℤ) ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 α b).diagQuadChar = δ} =
      nExpSum 3 F (tab01Sign j δ) j := by
  classical
  intro _
  rw [nExpSum_def]; congr 1; ext α
  simp [mem_expSumTriplesSet_iff_rank_and_diagQuadChar_int hm4 hF b hj hδ]

end Tab01

/-! ### 2. Section 4, Lemma `C001` & All 40 Cells of Table II (`TAB02`) -/

section LemmaC001

local instance instFactPrimeThreeC001 : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Local `Invertible (2 : ZMod 3)` instance for affine-shift evaluation. -/
noncomputable local instance instInvTwoC001 : Invertible (2 : ZMod 3) :=
  invertibleTwoZMod (by decide)

/-- The coordinate shift map `traceShiftVec p b : F → (Fin m → ZMod p)` is bijective for any basis
`b : Module.Basis (Fin m) (ZMod p) F` of a finite extension `F / 𝔽_p`. -/
theorem traceShiftVec_bijective {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) :
    Function.Bijective (traceShiftVec p b) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hinj : Function.Injective (traceShiftVec p b) := fun δ₁ δ₂ h ↦ by
    have hdiff (x : F) : Algebra.trace (ZMod p) F ((δ₁ - δ₂) * x) = 0 := by
      have hvec : traceShiftVec p b (δ₁ - δ₂) = 0 := by
        ext i; rw [traceShiftVec_def, sub_mul, map_sub, ← traceShiftVec_def, ← traceShiftVec_def,
          h, sub_self, Pi.zero_apply]
      have htr := traceShiftVec_dotProduct p b (δ₁ - δ₂) (b.equivFun x)
      rw [b.equivFun.symm_apply_apply, hvec, zero_dotProduct] at htr
      exact htr.symm
    exact sub_eq_zero.mp ((traceForm_nondegenerate (ZMod p) F).1 (δ₁ - δ₂) fun y ↦ by
      rw [Algebra.traceForm_apply]; exact hdiff y)
  have hcard : Fintype.card F = Fintype.card (Fin m → ZMod p) := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rw [Nat.card_eq_fintype_card, Nat.card_zmod, Module.finrank_eq_card_basis b,
      Fintype.card_fin] at hpow
    rw [hpow, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private lemma ncard_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x : α | P x}.ncard = #{x : α | P x} := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter P)]; congr 1; ext x; simp

/-- Per-triple fiber count of `δ : F` with `expSumShiftedQuadPoly 3 F 2 α δ = 0`. -/
theorem card_expSumShiftedQuadPoly_eq_zero {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (b : Module.Basis (Fin m) (ZMod 3) F) (α : Fin 3 → F) :
    {δ : F | expSumShiftedQuadPoly 3 F 2 α δ = 0}.ncard =
      3 ^ m - 3 ^ (FiniteField.traceQuadMatrix 3 2 α b).rank := by
  classical
  rw [ncard_eq_card_filter]
  let e : F ≃ (Fin m → ZMod 3) := Equiv.ofBijective _ (traceShiftVec_bijective b)
  have hH := FiniteField.traceQuadMatrix_isSymm 3 2 α b
  have h0 := hH.card_sum_stdAddChar_dotProduct_mulVec_add_dotProduct_eq_zero (by decide)
  rw [Fintype.card_fin] at h0; rw [← h0]
  refine Finset.card_bij (fun δ _ ↦ e δ) (fun δ hδ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun A hA ↦ ⟨e.symm A, ?_, e.apply_symm_apply A⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.ofBijective_apply] at hδ ⊢
    rwa [← expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 α δ b]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    rw [expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 α (e.symm A) b]
    have he : traceShiftVec 3 b (e.symm A) = A := e.apply_symm_apply A
    rwa [he]

/-- Per-triple fiber count of `δ : F` with
`expSumShiftedQuadPoly 3 F 2 α δ = ZMod.stdAddChar c * expSumQuadPoly 3 F 2 α`. -/
theorem card_expSumShiftedQuadPoly_eq_stdAddChar_mul {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod 3) F) (α : Fin 3 → F)
    (c : ZMod 3) :
    {δ : F | expSumShiftedQuadPoly 3 F 2 α δ = ZMod.stdAddChar c * expSumQuadPoly 3 F 2 α}.ncard =
      Matrix.IsSymm.countAffineShift (FiniteField.traceQuadMatrix 3 2 α b) c := by
  classical
  rw [ncard_eq_card_filter]
  let e : F ≃ (Fin m → ZMod 3) := Equiv.ofBijective _ (traceShiftVec_bijective b)
  have hH := FiniteField.traceQuadMatrix_isSymm 3 2 α b
  rw [← hH.card_sum_stdAddChar_dotProduct_mulVec_add_dotProduct_eq (by decide) c]
  refine Finset.card_bij (fun δ _ ↦ e δ) (fun δ hδ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun A hA ↦ ⟨e.symm A, ?_, e.apply_symm_apply A⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.ofBijective_apply] at hδ ⊢
    rwa [← expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 α δ b,
      ← expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix (by decide) 2 α b]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    rw [expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 α (e.symm A) b,
      expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix (by decide) 2 α b]
    have he : traceShiftVec 3 b (e.symm A) = A := e.apply_symm_apply A
    rwa [he]

/-- Per-triple fiber count of `δ_shift : F` with `S'(α, δ_shift) = 0` at rank `m - j`. -/
def tab02CountZero (m j : ℕ) : ℕ := 3 ^ m - 3 ^ (m - j)

/-- Defining equation for `tab02CountZero`. -/
theorem tab02CountZero_def (m j : ℕ) : tab02CountZero m j = 3 ^ m - 3 ^ (m - j) := rfl

/-- Natural-exponent per-triple fiber count for `S' = ζ_3^c * S` at rank `m - j` and
`diagQuadChar = δ`. -/
def tab02CountShift (m j : ℕ) (δ : ℤ) (c : ZMod 3) : ℤ :=
  if Even j then
    (3 : ℤ) ^ (m - j - 1) +
      (-1 : ℤ) ^ ((m - j - 1) / 2) * δ * quadraticChar (ZMod 3) (-c) *
        (3 : ℤ) ^ ((m - j - 1) / 2)
  else
    (3 : ℤ) ^ (m - j - 1) +
      (-1 : ℤ) ^ ((m - j) / 2) * δ * (3 : ℤ) ^ ((m - j) / 2 - 1) *
        (if c = 0 then 2 else -1)

/-- Defining equation for `tab02CountShift`. -/
theorem tab02CountShift_def (m j : ℕ) (δ : ℤ) (c : ZMod 3) :
    tab02CountShift m j δ c =
      if Even j then
        (3 : ℤ) ^ (m - j - 1) +
          (-1 : ℤ) ^ ((m - j - 1) / 2) * δ * quadraticChar (ZMod 3) (-c) *
            (3 : ℤ) ^ ((m - j - 1) / 2)
      else
        (3 : ℤ) ^ (m - j - 1) +
          (-1 : ℤ) ^ ((m - j) / 2) * δ * (3 : ℤ) ^ ((m - j) / 2 - 1) *
            (if c = 0 then 2 else -1) := rfl

private lemma countAffineShift_eq_tab02CountShift {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1)
    {H : Matrix (Fin m) (Fin m) (ZMod 3)} (hH : H.IsSymm) {j : ℕ}
    (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) (hr : H.rank = m - j) {δ : ℤ}
    (hδ : hH.diagQuadChar = δ) (c : ZMod 3) :
    (Matrix.IsSymm.countAffineShift H c : ℤ) = tab02CountShift m j δ c := by
  have hm5 : 5 ≤ m := by omega
  have hchar_pow (k : ℕ) : quadraticChar (ZMod 3) ((-1 : ZMod 3) ^ k) = (-1 : ℤ) ^ k := by
    rw [map_pow, show quadraticChar (ZMod 3) (-1) = -1 by decide]
  rw [tab02CountShift_def]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · rw [hH.countAffineShift_of_rank_eq_two_mul_add_one (k := (m - 1) / 2) (by omega) c,
      hr, ZMod.card, hchar_pow, hδ]; simp [(by decide : Even 0)]
  · rw [hH.countAffineShift_of_rank_eq_two_mul_add_two (k := (m - 1) / 2 - 1) (by omega) c,
      hr, ZMod.card, hchar_pow, hδ]; simp [(by decide : ¬ Even 1)]
  · rw [hH.countAffineShift_of_rank_eq_two_mul_add_one (k := (m - 3) / 2) (by omega) c,
      hr, ZMod.card, hchar_pow, hδ]; simp [(by decide : Even 2)]
  · rw [hH.countAffineShift_of_rank_eq_two_mul_add_two (k := (m - 3) / 2 - 1) (by omega) c,
      hr, ZMod.card, hchar_pow, hδ]; simp [(by decide : ¬ Even 3)]
  · rw [hH.countAffineShift_of_rank_eq_two_mul_add_one (k := (m - 5) / 2) (by omega) c,
      hr, ZMod.card, hchar_pow, hδ]; simp [(by decide : Even 4)]

/-- **Per-block shifted-sum multiplicity theorem (`1 < m`)**: for any `(j, δ)` with
`j ∈ {0, 1, 2, 3, 4}` and `δ ∈ {1, -1}`, over all pairs `(α, δ_shift) ∈ (Fin 3 → F) × F` in the
`(rank = m - j, diagQuadChar = δ)` block, the multiplicities of `S'(α, δ_shift)` taking `0` and
`ζ_3^c * S` (`c = 0, 1, 2`) are `n_{ε, j} * tab02CountZero m j` and
`n_{ε, j} * tab02CountShift m j δ c`. -/
theorem c001_tab02_block {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) {j : ℕ} (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ))
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    let ε := tab01Sign j δ; let S := expSumTripleVal 3 F ε j
    ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = m - j ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
        expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0}.ncard = nExpSum 3 F ε j * tab02CountZero m j) ∧
    (∀ c : ZMod 3,
      ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = m - j ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
          expSumShiftedQuadPoly 3 F 2 p.1 p.2 = ZMod.stdAddChar c * S}.ncard : ℤ) =
        (nExpSum 3 F ε j : ℤ) * tab02CountShift m j δ c) := by
  classical
  intro ε S
  let B : Finset (Fin 3 → F) := Finset.univ.filter fun α ↦
    (FiniteField.traceQuadMatrix 3 2 α b).rank = m - j ∧
      (FiniteField.traceQuadMatrix_isSymm 3 2 α b).diagQuadChar = δ
  have hB_card : B.card = nExpSum 3 F ε j := by
    convert tab01_card_rank_and_diagQuadChar hm1 hm4 hF b hj hδ
  have hB_S : ∀ α ∈ B, expSumQuadPoly 3 F 2 α = S := fun α hα ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hα
    exact (mem_expSumTriplesSet_iff.mp ((mem_expSumTriplesSet_iff_rank_and_diagQuadChar
      hm1 hm4 hF b hj hδ α).mpr ⟨rank_eq_sub_imp_ne_zero hm1 hm4 b hj hα.1, hα.1, hα.2⟩)).2
  have hfib_sum (Q : (Fin 3 → F) → F → Prop) [∀ α, DecidablePred (Q α)] :
      #{p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = m - j ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧ Q p.1 p.2} =
        ∑ α ∈ B, #{x : F | Q α x} := by
    have hbij : (Finset.univ.filter fun p : (Fin 3 → F) × F ↦
        (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = m - j ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧ Q p.1 p.2) =
        B.biUnion (fun α ↦ (Finset.univ.filter (Q α)).image (fun x ↦ (α, x))) := by
      ext ⟨α, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq, B]
      exact ⟨fun ⟨hr, hd, hq⟩ ↦ ⟨α, ⟨hr, hd⟩, x, hq, rfl, rfl⟩,
        fun ⟨_, ⟨hr, hd⟩, _, hq, h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨hr, hd, hq⟩⟩
    rw [hbij, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun α _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro α₁ _ α₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  refine ⟨?_, fun c ↦ ?_⟩
  · rw [ncard_eq_card_filter, hfib_sum (fun α x ↦ expSumShiftedQuadPoly 3 F 2 α x = 0)]
    have hconst : ∀ α ∈ B, #{x : F | expSumShiftedQuadPoly 3 F 2 α x = 0} =
        tab02CountZero m j := fun α hα ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hα
      rw [← ncard_eq_card_filter, card_expSumShiftedQuadPoly_eq_zero b α, hα.1, tab02CountZero_def]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hB_card, smul_eq_mul]
  · rw [ncard_eq_card_filter,
      hfib_sum (fun α x ↦ expSumShiftedQuadPoly 3 F 2 α x = ZMod.stdAddChar c * S), Nat.cast_sum]
    have hconst : ∀ α ∈ B,
        (#{x : F | expSumShiftedQuadPoly 3 F 2 α x = ZMod.stdAddChar c * S} : ℤ) =
          tab02CountShift m j δ c := fun α hα ↦ by
      have hSα := hB_S α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hα
      simp_rw [← ncard_eq_card_filter, ← hSα, card_expSumShiftedQuadPoly_eq_stdAddChar_mul b α c]
      exact countAffineShift_eq_tab02CountShift hm1 hm4
        (FiniteField.traceQuadMatrix_isSymm 3 2 α b) hj hα.1 hα.2 c
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hB_card, nsmul_eq_mul]

/-- Explicit closed-form evaluation of `tab02CountShift m j δ c` across all 30 `(j, δ, c)` triples
(`j ∈ {0, 1, 2, 3, 4}`, `δ ∈ {1, -1}`, `c ∈ ZMod 3`) when `1 < m` and `m % 4 = 1`. -/
theorem tab02CountShift_explicit {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) :
    let qm1 := (3 : ℤ) ^ (m - 1); let qhm1 := (3 : ℤ) ^ ((m - 1) / 2)
    let qm2 := (3 : ℤ) ^ (m - 2); let qhm3 := (3 : ℤ) ^ ((m - 3) / 2)
    let qm3 := (3 : ℤ) ^ (m - 3); let qm4 := (3 : ℤ) ^ (m - 4)
    let qhm5 := (3 : ℤ) ^ ((m - 5) / 2); let qm5 := (3 : ℤ) ^ (m - 5)
    (tab02CountShift m 0 1 0 = qm1 ∧ tab02CountShift m 0 1 1 = qm1 - qhm1 ∧
      tab02CountShift m 0 1 2 = qm1 + qhm1) ∧
    (tab02CountShift m 0 (-1) 0 = qm1 ∧ tab02CountShift m 0 (-1) 1 = qm1 + qhm1 ∧
      tab02CountShift m 0 (-1) 2 = qm1 - qhm1) ∧
    (tab02CountShift m 1 1 0 = qm2 + 2 * qhm3 ∧ tab02CountShift m 1 1 1 = qm2 - qhm3 ∧
      tab02CountShift m 1 1 2 = qm2 - qhm3) ∧
    (tab02CountShift m 1 (-1) 0 = qm2 - 2 * qhm3 ∧ tab02CountShift m 1 (-1) 1 = qm2 + qhm3 ∧
      tab02CountShift m 1 (-1) 2 = qm2 + qhm3) ∧
    (tab02CountShift m 2 1 0 = qm3 ∧ tab02CountShift m 2 1 1 = qm3 + qhm3 ∧
      tab02CountShift m 2 1 2 = qm3 - qhm3) ∧
    (tab02CountShift m 2 (-1) 0 = qm3 ∧ tab02CountShift m 2 (-1) 1 = qm3 - qhm3 ∧
      tab02CountShift m 2 (-1) 2 = qm3 + qhm3) ∧
    (tab02CountShift m 3 1 0 = qm4 - 2 * qhm5 ∧ tab02CountShift m 3 1 1 = qm4 + qhm5 ∧
      tab02CountShift m 3 1 2 = qm4 + qhm5) ∧
    (tab02CountShift m 3 (-1) 0 = qm4 + 2 * qhm5 ∧ tab02CountShift m 3 (-1) 1 = qm4 - qhm5 ∧
      tab02CountShift m 3 (-1) 2 = qm4 - qhm5) ∧
    (tab02CountShift m 4 1 0 = qm5 ∧ tab02CountShift m 4 1 1 = qm5 - qhm5 ∧
      tab02CountShift m 4 1 2 = qm5 + qhm5) ∧
    (tab02CountShift m 4 (-1) 0 = qm5 ∧ tab02CountShift m 4 (-1) 1 = qm5 + qhm5 ∧
      tab02CountShift m 4 (-1) 2 = qm5 - qhm5) := by
  have hev0 : Even ((m - 1) / 2) := ⟨(m - 1) / 4, by omega⟩
  have hodd2 : Odd ((m - 3) / 2) := ⟨(m - 5) / 4, by omega⟩
  have hev4 : Even ((m - 5) / 2) := ⟨(m - 5) / 4, by omega⟩
  dsimp only
  simp only [tab02CountShift_def, (by decide : Even 0), (by decide : ¬ Even 1),
    (by decide : Even 2), (by decide : ¬ Even 3), (by decide : Even 4), ↓reduceIte,
    show quadraticChar (ZMod 3) (-(0 : ZMod 3)) = 0 by decide,
    show quadraticChar (ZMod 3) (-(1 : ZMod 3)) = -1 by decide,
    show quadraticChar (ZMod 3) (-(2 : ZMod 3)) = 1 by decide,
    (by decide : (1 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 0), Nat.sub_zero,
    show m - 1 - 1 = m - 2 by omega, show m - 2 - 1 = m - 3 by omega,
    show m - 3 - 1 = m - 4 by omega, show m - 4 - 1 = m - 5 by omega,
    show (m - 1) / 2 - 1 = (m - 3) / 2 by omega, show (m - 3) / 2 - 1 = (m - 5) / 2 by omega,
    hev0.neg_one_pow, hodd2.neg_one_pow, hev4.neg_one_pow]
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

/-- Rational signed-exponent per-triple fiber count for `S' = 0` at signed rank `(m : ℤ) - j`. -/
def tab02CountZeroQ (m j : ℕ) : ℚ :=
  (3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - (j : ℤ))

/-- Defining equation for `tab02CountZeroQ`. -/
theorem tab02CountZeroQ_def (m j : ℕ) :
    tab02CountZeroQ m j = (3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - (j : ℤ)) := rfl

/-- Rational signed-exponent per-triple fiber count for `S' = ζ_3^c * S` at signed rank
`(m : ℤ) - j` and `diagQuadChar = δ`. -/
def tab02CountShiftQ (m j : ℕ) (δ : ℤ) (c : ZMod 3) : ℚ :=
  if Even j then
    (3 : ℚ) ^ ((m : ℤ) - (j : ℤ) - 1) +
      (-1 : ℚ) ^ (((m : ℤ) - (j : ℤ) - 1) / 2) * (δ : ℚ) *
        (quadraticChar (ZMod 3) (-c) : ℚ) * (3 : ℚ) ^ (((m : ℤ) - (j : ℤ) - 1) / 2)
  else
    (3 : ℚ) ^ ((m : ℤ) - (j : ℤ) - 1) +
      (-1 : ℚ) ^ (((m : ℤ) - (j : ℤ)) / 2) * (δ : ℚ) *
        (3 : ℚ) ^ (((m : ℤ) - (j : ℤ)) / 2 - 1) * (if c = 0 then 2 else -1)

/-- Defining equation for `tab02CountShiftQ`. -/
theorem tab02CountShiftQ_def (m j : ℕ) (δ : ℤ) (c : ZMod 3) :
    tab02CountShiftQ m j δ c =
      if Even j then
        (3 : ℚ) ^ ((m : ℤ) - (j : ℤ) - 1) +
          (-1 : ℚ) ^ (((m : ℤ) - (j : ℤ) - 1) / 2) * (δ : ℚ) *
            (quadraticChar (ZMod 3) (-c) : ℚ) * (3 : ℚ) ^ (((m : ℤ) - (j : ℤ) - 1) / 2)
      else
        (3 : ℚ) ^ ((m : ℤ) - (j : ℤ) - 1) +
          (-1 : ℚ) ^ (((m : ℤ) - (j : ℤ)) / 2) * (δ : ℚ) *
            (3 : ℚ) ^ (((m : ℤ) - (j : ℤ)) / 2 - 1) * (if c = 0 then 2 else -1) := rfl

private lemma tab02CountShiftQ_eq_cast_of_one_lt {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) {j : ℕ}
    (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) (δ : ℤ) (c : ZMod 3) :
    tab02CountShiftQ m j δ c = (tab02CountShift m j δ c : ℚ) := by
  have hm5 : 5 ≤ m := by omega
  rw [tab02CountShiftQ_def, tab02CountShift_def]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · simp only [(by decide : Even 0), ↓reduceIte, Nat.cast_zero, sub_zero, Nat.sub_zero,
      show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega,
      show ((m - 1 : ℕ) : ℤ) / 2 = (((m - 1) / 2 : ℕ) : ℤ) by omega, zpow_natCast]
    push_cast; ring
  · simp only [(by decide : ¬ Even 1), ↓reduceIte, Nat.cast_one]
    rw [show (m : ℤ) - 1 - 1 = ((m - 1 - 1 : ℕ) : ℤ) by omega,
      show ((m : ℤ) - 1) / 2 = (((m - 1) / 2 : ℕ) : ℤ) by omega,
      show (((m - 1) / 2 : ℕ) : ℤ) - 1 = (((m - 1) / 2 - 1 : ℕ) : ℤ) by omega,
      zpow_natCast, zpow_natCast, zpow_natCast]
    split_ifs <;> push_cast <;> ring
  · simp only [(by decide : Even 2), ↓reduceIte, Nat.cast_ofNat,
      show (m : ℤ) - 2 - 1 = ((m - 2 - 1 : ℕ) : ℤ) by omega,
      show ((m - 2 - 1 : ℕ) : ℤ) / 2 = (((m - 2 - 1) / 2 : ℕ) : ℤ) by omega, zpow_natCast]
    push_cast; ring
  · simp only [(by decide : ¬ Even 3), ↓reduceIte, Nat.cast_ofNat]
    rw [show (m : ℤ) - 3 - 1 = ((m - 3 - 1 : ℕ) : ℤ) by omega,
      show ((m : ℤ) - 3) / 2 = (((m - 3) / 2 : ℕ) : ℤ) by omega,
      show (((m - 3) / 2 : ℕ) : ℤ) - 1 = (((m - 3) / 2 - 1 : ℕ) : ℤ) by omega,
      zpow_natCast, zpow_natCast, zpow_natCast]
    split_ifs <;> push_cast <;> ring
  · simp only [(by decide : Even 4), ↓reduceIte, Nat.cast_ofNat,
      show (m : ℤ) - 4 - 1 = ((m - 4 - 1 : ℕ) : ℤ) by omega,
      show ((m - 4 - 1 : ℕ) : ℤ) / 2 = (((m - 4 - 1) / 2 : ℕ) : ℤ) by omega, zpow_natCast]
    push_cast; ring

/-- Explicit closed-form evaluation in `ℚ` of `tab02CountShiftQ m j δ c` across all 30 `(j, δ, c)`
triples (`j ∈ {0, 1, 2, 3, 4}`, `δ ∈ {1, -1}`, `c ∈ ZMod 3`) for every `m % 4 = 1`. -/
theorem tab02CountShiftQ_explicit {m : ℕ} (hm4 : m % 4 = 1) :
    let qm1 := (3 : ℚ) ^ ((m : ℤ) - 1); let qhm1 := (3 : ℚ) ^ (((m : ℤ) - 1) / 2)
    let qm2 := (3 : ℚ) ^ ((m : ℤ) - 2); let qhm3 := (3 : ℚ) ^ (((m : ℤ) - 3) / 2)
    let qm3 := (3 : ℚ) ^ ((m : ℤ) - 3); let qm4 := (3 : ℚ) ^ ((m : ℤ) - 4)
    let qhm5 := (3 : ℚ) ^ (((m : ℤ) - 5) / 2); let qm5 := (3 : ℚ) ^ ((m : ℤ) - 5)
    (tab02CountShiftQ m 0 1 0 = qm1 ∧ tab02CountShiftQ m 0 1 1 = qm1 - qhm1 ∧
      tab02CountShiftQ m 0 1 2 = qm1 + qhm1) ∧
    (tab02CountShiftQ m 0 (-1) 0 = qm1 ∧ tab02CountShiftQ m 0 (-1) 1 = qm1 + qhm1 ∧
      tab02CountShiftQ m 0 (-1) 2 = qm1 - qhm1) ∧
    (tab02CountShiftQ m 1 1 0 = qm2 + 2 * qhm3 ∧ tab02CountShiftQ m 1 1 1 = qm2 - qhm3 ∧
      tab02CountShiftQ m 1 1 2 = qm2 - qhm3) ∧
    (tab02CountShiftQ m 1 (-1) 0 = qm2 - 2 * qhm3 ∧ tab02CountShiftQ m 1 (-1) 1 = qm2 + qhm3 ∧
      tab02CountShiftQ m 1 (-1) 2 = qm2 + qhm3) ∧
    (tab02CountShiftQ m 2 1 0 = qm3 ∧ tab02CountShiftQ m 2 1 1 = qm3 + qhm3 ∧
      tab02CountShiftQ m 2 1 2 = qm3 - qhm3) ∧
    (tab02CountShiftQ m 2 (-1) 0 = qm3 ∧ tab02CountShiftQ m 2 (-1) 1 = qm3 - qhm3 ∧
      tab02CountShiftQ m 2 (-1) 2 = qm3 + qhm3) ∧
    (tab02CountShiftQ m 3 1 0 = qm4 - 2 * qhm5 ∧ tab02CountShiftQ m 3 1 1 = qm4 + qhm5 ∧
      tab02CountShiftQ m 3 1 2 = qm4 + qhm5) ∧
    (tab02CountShiftQ m 3 (-1) 0 = qm4 + 2 * qhm5 ∧ tab02CountShiftQ m 3 (-1) 1 = qm4 - qhm5 ∧
      tab02CountShiftQ m 3 (-1) 2 = qm4 - qhm5) ∧
    (tab02CountShiftQ m 4 1 0 = qm5 ∧ tab02CountShiftQ m 4 1 1 = qm5 - qhm5 ∧
      tab02CountShiftQ m 4 1 2 = qm5 + qhm5) ∧
    (tab02CountShiftQ m 4 (-1) 0 = qm5 ∧ tab02CountShiftQ m 4 (-1) 1 = qm5 + qhm5 ∧
      tab02CountShiftQ m 4 (-1) 2 = qm5 - qhm5) := by
  let t : ℤ := (m / 4 : ℕ)
  have hm_eq : (m : ℤ) = 4 * t + 1 := by dsimp [t]; omega
  have hs0 : (-1 : ℚ) ^ (((m : ℤ) - 1) / 2) = 1 := by
    rw [show ((m : ℤ) - 1) / 2 = 2 * t by omega, _root_.zpow_mul]; norm_num
  have hs2 : (-1 : ℚ) ^ (((m : ℤ) - 3) / 2) = -1 := by
    rw [show ((m : ℤ) - 3) / 2 = 2 * t - 1 by omega, zpow_sub₀ (by norm_num), _root_.zpow_mul]
    norm_num
  have hs4 : (-1 : ℚ) ^ (((m : ℤ) - 5) / 2) = 1 := by
    rw [show ((m : ℤ) - 5) / 2 = 2 * (t - 1) by omega, _root_.zpow_mul]; norm_num
  dsimp only
  simp only [tab02CountShiftQ_def, (by decide : Even 0), (by decide : ¬ Even 1),
    (by decide : Even 2), (by decide : ¬ Even 3), (by decide : Even 4), ↓reduceIte,
    show quadraticChar (ZMod 3) (-(0 : ZMod 3)) = 0 by decide,
    show quadraticChar (ZMod 3) (-(1 : ZMod 3)) = -1 by decide,
    show quadraticChar (ZMod 3) (-(2 : ZMod 3)) = 1 by decide,
    (by decide : (1 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 0), Nat.cast_zero, sub_zero,
    Nat.cast_one, Nat.cast_ofNat,
    show (m : ℤ) - 1 - 1 = (m : ℤ) - 2 by ring, show (m : ℤ) - 2 - 1 = (m : ℤ) - 3 by ring,
    show (m : ℤ) - 3 - 1 = (m : ℤ) - 4 by ring, show (m : ℤ) - 4 - 1 = (m : ℤ) - 5 by ring,
    show ((m : ℤ) - 1) / 2 - 1 = ((m : ℤ) - 3) / 2 by omega,
    show ((m : ℤ) - 3) / 2 - 1 = ((m : ℤ) - 5) / 2 by omega, hs0, hs2, hs4]
  push_cast
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

/-- Four-cell multiplicity predicate for a `(rank = r, diagQuadChar = δ)` block with base
Gauss-sum value `S` (`0`, `S`, `ζ_3 * S`, `ζ_3^2 * S`). -/
def tab02BlockPred {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (b : Module.Basis (Fin m) (ZMod 3) F) (r : ℕ) (δ : ℤ) (S : ℂ) (c₀ c₁ c₂ c₃ : ℕ) : Prop :=
  let ζ := ZMod.stdAddChar (1 : ZMod 3)
  ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = r ∧
      (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
      expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0}.ncard = c₀) ∧
  ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = r ∧
      (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
      expSumShiftedQuadPoly 3 F 2 p.1 p.2 = S}.ncard = c₁) ∧
  ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = r ∧
      (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
      expSumShiftedQuadPoly 3 F 2 p.1 p.2 = ζ * S}.ncard = c₂) ∧
  ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = r ∧
      (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
      expSumShiftedQuadPoly 3 F 2 p.1 p.2 = ζ ^ 2 * S}.ncard = c₃)

/-- Defining equation for `tab02BlockPred`. -/
theorem tab02BlockPred_def {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (b : Module.Basis (Fin m) (ZMod 3) F) (r : ℕ) (δ : ℤ) (S : ℂ) (c₀ c₁ c₂ c₃ : ℕ) :
    tab02BlockPred b r δ S c₀ c₁ c₂ c₃ =
      let ζ := ZMod.stdAddChar (1 : ZMod 3)
      ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = r ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
          expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0}.ncard = c₀) ∧
      ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = r ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
          expSumShiftedQuadPoly 3 F 2 p.1 p.2 = S}.ncard = c₁) ∧
      ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = r ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
          expSumShiftedQuadPoly 3 F 2 p.1 p.2 = ζ * S}.ncard = c₂) ∧
      ({p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = r ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
          expSumShiftedQuadPoly 3 F 2 p.1 p.2 = ζ ^ 2 * S}.ncard = c₃) := rfl

private lemma tab02BlockPred_of_block {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) (j : ℕ) (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ))
    (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (n : ℕ) (hn : nExpSum 3 F (tab01Sign j δ) j = n)
    {c₀ c₁ c₂ c₃ : ℕ} (h₀ : n * tab02CountZero m j = c₀)
    (h₁ : (n : ℤ) * tab02CountShift m j δ 0 = c₁) (h₂ : (n : ℤ) * tab02CountShift m j δ 1 = c₂)
    (h₃ : (n : ℤ) * tab02CountShift m j δ 2 = c₃) :
    tab02BlockPred b (m - j) δ (expSumTripleVal 3 F (tab01Sign j δ) j) c₀ c₁ c₂ c₃ := by
  have hblk := c001_tab02_block hm1 hm4 hF b hj hδ
  rw [tab02BlockPred_def]
  refine ⟨by rw [hblk.1, hn, h₀],
    Int.ofNat_inj.mp (by simpa [hn, h₁] using hblk.2 0),
    Int.ofNat_inj.mp (by simpa [hn, h₂] using hblk.2 1),
    Int.ofNat_inj.mp (by simpa [stdAddChar_zmod_three_two_eq_sq, hn, h₃] using hblk.2 2)⟩

/-- Shifted-sum multiplicities for the block `r = m`, `diagQuadChar = 1` (`Δ = 1`). -/
theorem c001_tab02_r_m_delta_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b m 1 (expSumTripleVal 3 F 1 0) 0 (nExpSumEven 3 F 0 * 3 ^ (m - 1))
      (nExpSumEven 3 F 0 * (3 ^ (m - 1) - 3 ^ ((m - 1) / 2)))
      (nExpSumEven 3 F 0 * (3 ^ (m - 1) + 3 ^ ((m - 1) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).1
  have hle : 3 ^ ((m - 1) / 2) ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact tab02BlockPred_of_block hm1 hm4 hF b 0 (by decide) 1 (Or.inl rfl)
    (nExpSumEven 3 F 0) (by simp [tab01Sign_def, nExpSumEven_def]) (by simp [tab02CountZero_def])
    (by rw [hexp.1]; push_cast; rfl) (by rw [hexp.2.1, Nat.cast_mul, Nat.cast_sub hle]; rfl)
    (by rw [hexp.2.2]; push_cast; rfl)

/-- Shifted-sum multiplicities for the block `r = m`, `diagQuadChar = -1` (`Δ = 2`). -/
theorem c001_tab02_r_m_delta_two {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b m (-1) (expSumTripleVal 3 F (-1) 0) 0 (nExpSumEven 3 F 0 * 3 ^ (m - 1))
      (nExpSumEven 3 F 0 * (3 ^ (m - 1) + 3 ^ ((m - 1) / 2)))
      (nExpSumEven 3 F 0 * (3 ^ (m - 1) - 3 ^ ((m - 1) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).2.1
  have hsym := (nExpSum_one_eq_neg_one (p := 3) (by decide) ⟨m / 2, by omega⟩ hF
    (by decide : Even 0)).symm
  have hle : 3 ^ ((m - 1) / 2) ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact tab02BlockPred_of_block hm1 hm4 hF b 0 (by decide) (-1) (Or.inr rfl)
    (nExpSumEven 3 F 0) (by simp [tab01Sign_def, hsym, nExpSumEven_def])
    (by simp [tab02CountZero_def]) (by rw [hexp.1]; push_cast; rfl)
    (by rw [hexp.2.1]; push_cast; rfl) (by rw [hexp.2.2, Nat.cast_mul, Nat.cast_sub hle]; rfl)

/-- Shifted-sum multiplicities for the block `r = m - 1`, `diagQuadChar = 1` (`Δ = 1`). -/
theorem c001_tab02_r_m_sub_one_delta_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b (m - 1) 1 (expSumTripleVal 3 F 1 1)
      (nExpSum 3 F 1 1 * (3 ^ m - 3 ^ (m - 1)))
      (nExpSum 3 F 1 1 * (3 ^ (m - 2) + 2 * 3 ^ ((m - 3) / 2)))
      (nExpSum 3 F 1 1 * (3 ^ (m - 2) - 3 ^ ((m - 3) / 2)))
      (nExpSum 3 F 1 1 * (3 ^ (m - 2) - 3 ^ ((m - 3) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).2.2.1
  have hle : 3 ^ ((m - 3) / 2) ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  exact tab02BlockPred_of_block hm1 hm4 hF b 1 (by decide) 1 (Or.inl rfl)
    (nExpSum 3 F 1 1) (by simp [tab01Sign_def]) (by simp [tab02CountZero_def])
    (by rw [hexp.1]; push_cast; rfl) (by rw [hexp.2.1, Nat.cast_mul, Nat.cast_sub hle]; rfl)
    (by rw [hexp.2.2, Nat.cast_mul, Nat.cast_sub hle]; rfl)

/-- Shifted-sum multiplicities for the block `r = m - 1`, `diagQuadChar = -1` (`Δ = 2`). -/
theorem c001_tab02_r_m_sub_one_delta_two {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b (m - 1) (-1) (expSumTripleVal 3 F (-1) 1)
      (nExpSum 3 F (-1) 1 * (3 ^ m - 3 ^ (m - 1)))
      (nExpSum 3 F (-1) 1 * (3 ^ (m - 2) - 2 * 3 ^ ((m - 3) / 2)))
      (nExpSum 3 F (-1) 1 * (3 ^ (m - 2) + 3 ^ ((m - 3) / 2)))
      (nExpSum 3 F (-1) 1 * (3 ^ (m - 2) + 3 ^ ((m - 3) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).2.2.2.1
  have hle : 2 * 3 ^ ((m - 3) / 2) ≤ 3 ^ (m - 2) :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)).trans
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega))
  exact tab02BlockPred_of_block hm1 hm4 hF b 1 (by decide) (-1) (Or.inr rfl)
    (nExpSum 3 F (-1) 1) (by simp [tab01Sign_def]) (by simp [tab02CountZero_def])
    (by rw [hexp.1, Nat.cast_mul, Nat.cast_sub hle]; push_cast; rfl)
    (by rw [hexp.2.1]; push_cast; rfl) (by rw [hexp.2.2]; push_cast; rfl)

/-- Shifted-sum multiplicities for the block `r = m - 2`, `diagQuadChar = 1` (`Δ = 1`). -/
theorem c001_tab02_r_m_sub_two_delta_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b (m - 2) 1 (expSumTripleVal 3 F (-1) 2)
      (nExpSumEven 3 F 2 * (3 ^ m - 3 ^ (m - 2))) (nExpSumEven 3 F 2 * 3 ^ (m - 3))
      (nExpSumEven 3 F 2 * (3 ^ (m - 3) + 3 ^ ((m - 3) / 2)))
      (nExpSumEven 3 F 2 * (3 ^ (m - 3) - 3 ^ ((m - 3) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).2.2.2.2.1
  have hsym := (nExpSum_one_eq_neg_one (p := 3) (by decide) ⟨m / 2, by omega⟩ hF
    (by decide : Even 2)).symm
  have hle : 3 ^ ((m - 3) / 2) ≤ 3 ^ (m - 3) := Nat.pow_le_pow_right (by decide) (by omega)
  exact tab02BlockPred_of_block hm1 hm4 hF b 2 (by decide) 1 (Or.inl rfl)
    (nExpSumEven 3 F 2) (by simp [tab01Sign_def, hsym, nExpSumEven_def])
    (by simp [tab02CountZero_def]) (by rw [hexp.1]; push_cast; rfl)
    (by rw [hexp.2.1]; push_cast; rfl) (by rw [hexp.2.2, Nat.cast_mul, Nat.cast_sub hle]; rfl)

/-- Shifted-sum multiplicities for the block `r = m - 2`, `diagQuadChar = -1` (`Δ = 2`). -/
theorem c001_tab02_r_m_sub_two_delta_two {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b (m - 2) (-1) (expSumTripleVal 3 F 1 2)
      (nExpSumEven 3 F 2 * (3 ^ m - 3 ^ (m - 2))) (nExpSumEven 3 F 2 * 3 ^ (m - 3))
      (nExpSumEven 3 F 2 * (3 ^ (m - 3) - 3 ^ ((m - 3) / 2)))
      (nExpSumEven 3 F 2 * (3 ^ (m - 3) + 3 ^ ((m - 3) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).2.2.2.2.2.1
  have hle : 3 ^ ((m - 3) / 2) ≤ 3 ^ (m - 3) := Nat.pow_le_pow_right (by decide) (by omega)
  exact tab02BlockPred_of_block hm1 hm4 hF b 2 (by decide) (-1) (Or.inr rfl)
    (nExpSumEven 3 F 2) (by simp [tab01Sign_def, nExpSumEven_def]) (by simp [tab02CountZero_def])
    (by rw [hexp.1]; push_cast; rfl) (by rw [hexp.2.1, Nat.cast_mul, Nat.cast_sub hle]; rfl)
    (by rw [hexp.2.2]; push_cast; rfl)

/-- Shifted-sum multiplicities for the block `r = m - 3`, `diagQuadChar = 1` (`Δ = 1`). -/
theorem c001_tab02_r_m_sub_three_delta_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b (m - 3) 1 (expSumTripleVal 3 F (-1) 3)
      (nExpSum 3 F (-1) 3 * (3 ^ m - 3 ^ (m - 3)))
      (nExpSum 3 F (-1) 3 * (3 ^ (m - 4) - 2 * 3 ^ ((m - 5) / 2)))
      (nExpSum 3 F (-1) 3 * (3 ^ (m - 4) + 3 ^ ((m - 5) / 2)))
      (nExpSum 3 F (-1) 3 * (3 ^ (m - 4) + 3 ^ ((m - 5) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).2.2.2.2.2.2.1
  have hle : 2 * 3 ^ ((m - 5) / 2) ≤ 3 ^ (m - 4) :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)).trans
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega))
  exact tab02BlockPred_of_block hm1 hm4 hF b 3 (by decide) 1 (Or.inl rfl)
    (nExpSum 3 F (-1) 3) (by simp [tab01Sign_def]) (by simp [tab02CountZero_def])
    (by rw [hexp.1, Nat.cast_mul, Nat.cast_sub hle]; push_cast; rfl)
    (by rw [hexp.2.1]; push_cast; rfl) (by rw [hexp.2.2]; push_cast; rfl)

/-- Shifted-sum multiplicities for the block `r = m - 3`, `diagQuadChar = -1` (`Δ = 2`). -/
theorem c001_tab02_r_m_sub_three_delta_two {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b (m - 3) (-1) (expSumTripleVal 3 F 1 3)
      (nExpSum 3 F 1 3 * (3 ^ m - 3 ^ (m - 3)))
      (nExpSum 3 F 1 3 * (3 ^ (m - 4) + 2 * 3 ^ ((m - 5) / 2)))
      (nExpSum 3 F 1 3 * (3 ^ (m - 4) - 3 ^ ((m - 5) / 2)))
      (nExpSum 3 F 1 3 * (3 ^ (m - 4) - 3 ^ ((m - 5) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).2.2.2.2.2.2.2.1
  have hle : 3 ^ ((m - 5) / 2) ≤ 3 ^ (m - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  exact tab02BlockPred_of_block hm1 hm4 hF b 3 (by decide) (-1) (Or.inr rfl)
    (nExpSum 3 F 1 3) (by simp [tab01Sign_def]) (by simp [tab02CountZero_def])
    (by rw [hexp.1]; push_cast; rfl) (by rw [hexp.2.1, Nat.cast_mul, Nat.cast_sub hle]; rfl)
    (by rw [hexp.2.2, Nat.cast_mul, Nat.cast_sub hle]; rfl)

/-- Shifted-sum multiplicities for the block `r = m - 4`, `diagQuadChar = 1` (`Δ = 1`). -/
theorem c001_tab02_r_m_sub_four_delta_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b (m - 4) 1 (expSumTripleVal 3 F 1 4)
      (nExpSumEven 3 F 4 * (3 ^ m - 3 ^ (m - 4))) (nExpSumEven 3 F 4 * 3 ^ (m - 5))
      (nExpSumEven 3 F 4 * (3 ^ (m - 5) - 3 ^ ((m - 5) / 2)))
      (nExpSumEven 3 F 4 * (3 ^ (m - 5) + 3 ^ ((m - 5) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).2.2.2.2.2.2.2.2.1
  have hle : 3 ^ ((m - 5) / 2) ≤ 3 ^ (m - 5) := Nat.pow_le_pow_right (by decide) (by omega)
  exact tab02BlockPred_of_block hm1 hm4 hF b 4 (by decide) 1 (Or.inl rfl)
    (nExpSumEven 3 F 4) (by simp [tab01Sign_def, nExpSumEven_def]) (by simp [tab02CountZero_def])
    (by rw [hexp.1]; push_cast; rfl) (by rw [hexp.2.1, Nat.cast_mul, Nat.cast_sub hle]; rfl)
    (by rw [hexp.2.2]; push_cast; rfl)

/-- Shifted-sum multiplicities for the block `r = m - 4`, `diagQuadChar = -1` (`Δ = 2`). -/
theorem c001_tab02_r_m_sub_four_delta_two {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) :
    tab02BlockPred b (m - 4) (-1) (expSumTripleVal 3 F (-1) 4)
      (nExpSumEven 3 F 4 * (3 ^ m - 3 ^ (m - 4))) (nExpSumEven 3 F 4 * 3 ^ (m - 5))
      (nExpSumEven 3 F 4 * (3 ^ (m - 5) + 3 ^ ((m - 5) / 2)))
      (nExpSumEven 3 F 4 * (3 ^ (m - 5) - 3 ^ ((m - 5) / 2))) := by
  have hexp := (tab02CountShift_explicit hm1 hm4).2.2.2.2.2.2.2.2.2
  have hsym := (nExpSum_one_eq_neg_one (p := 3) (by decide) ⟨m / 2, by omega⟩ hF
    (by decide : Even 4)).symm
  have hle : 3 ^ ((m - 5) / 2) ≤ 3 ^ (m - 5) := Nat.pow_le_pow_right (by decide) (by omega)
  exact tab02BlockPred_of_block hm1 hm4 hF b 4 (by decide) (-1) (Or.inr rfl)
    (nExpSumEven 3 F 4) (by simp [tab01Sign_def, hsym, nExpSumEven_def])
    (by simp [tab02CountZero_def]) (by rw [hexp.1]; push_cast; rfl)
    (by rw [hexp.2.1]; push_cast; rfl) (by rw [hexp.2.2, Nat.cast_mul, Nat.cast_sub hle]; rfl)

/-- Distinct triples `(c, ε, j)` produce distinct shifted exponential-sum values
`ZMod.stdAddChar c * expSumTripleVal 3 F ε j`. -/
theorem shifted_val_disjoint_across_blocks {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {m : ℕ} (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {j₁ j₂ : ℕ} {c₁ c₂ : ZMod 3}
    (heq : ZMod.stdAddChar c₁ * expSumTripleVal 3 F ε₁ j₁ =
      ZMod.stdAddChar c₂ * expSumTripleVal 3 F ε₂ j₂) :
    c₁ = c₂ ∧ ε₁ = ε₂ ∧ j₁ = j₂ := by
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  have hfin : Module.finrank (ZMod 3) F = m := finrank_zmod_three_eq_of_card hF
  have hnorm_z (c : ZMod 3) : ‖ZMod.stdAddChar c‖ = 1 := by
    rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  have hnorm_S (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (j : ℕ) :
      ‖expSumTripleVal 3 F ε j‖ ^ 2 = (3 : ℝ) ^ (m + j) := by
    have hεn : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
    rw [expSumTripleVal_def, hfin]
    split_ifs with hj
    · simp only [norm_mul, hεn, Complex.norm_I, one_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num),
        show ((m : ℝ) + (j : ℝ)) / 2 * ((2 : ℕ) : ℝ) = ((m + j : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, show ((3 : ℕ) : ℝ) = 3 by norm_num]
    · have hmj : 2 * ((m + j) / 2) = m + j := by
        obtain ⟨k, hk⟩ := hm_odd.add_odd (Nat.not_even_iff_odd.mp hj); omega
      simp only [norm_mul, hεn, one_mul, norm_pow, Complex.norm_natCast]
      rw [← pow_mul, mul_comm ((m + j) / 2) 2, hmj, show ((3 : ℕ) : ℝ) = 3 by norm_num]
  have hnorm_eq : (3 : ℝ) ^ (m + j₁) = (3 : ℝ) ^ (m + j₂) := by
    have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) heq
    simp only [norm_mul, hnorm_z, one_mul] at h
    rwa [hnorm_S ε₁ hε₁ j₁, hnorm_S ε₂ hε₂ j₂] at h
  have hj_eq : j₁ = j₂ := by
    have := (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective hnorm_eq; omega
  subst hj_eq
  have h3_ne : expSumTripleVal 3 F 1 j₁ ≠ 0 := fun h0 ↦ by
    have hn := hnorm_S 1 (Or.inl rfl) j₁
    rw [h0, norm_zero, zero_pow two_ne_zero] at hn
    exact pow_ne_zero _ (by norm_num) hn.symm
  have hval_sign (ε : ℤ) : expSumTripleVal 3 F ε j₁ = (ε : ℂ) * expSumTripleVal 3 F 1 j₁ := by
    rw [expSumTripleVal_def, expSumTripleVal_def]; split_ifs <;> simp [mul_assoc]
  rw [hval_sign ε₁, hval_sign ε₂] at heq
  have hchar_eq : ZMod.stdAddChar c₁ * (ε₁ : ℂ) = ZMod.stdAddChar c₂ * (ε₂ : ℂ) :=
    mul_right_cancel₀ h3_ne (by linear_combination heq)
  have hε₁_ne : (ε₁ : ℂ) ≠ 0 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hzc₂_ne : ZMod.stdAddChar c₂ ≠ 0 := by rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _
  have hc_eq : c₁ = c₂ := by
    by_cases hε_eq : ε₁ = ε₂
    · subst hε_eq; exact ZMod.injective_stdAddChar (mul_right_cancel₀ hε₁_ne hchar_eq)
    · exfalso
      have hε_neg : (ε₂ : ℂ) = -(ε₁ : ℂ) := by
        rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
          [exact absurd rfl hε_eq; norm_num; norm_num; exact absurd rfl hε_eq]
      rw [hε_neg] at hchar_eq
      have hzc_eq : ZMod.stdAddChar c₁ = -ZMod.stdAddChar c₂ :=
        mul_right_cancel₀ hε₁_ne (by linear_combination hchar_eq)
      have hneg1 : ZMod.stdAddChar (c₁ - c₂) = -1 := by
        refine mul_right_cancel₀ hzc₂_ne ?_
        rw [← AddChar.map_add_eq_mul, sub_add_cancel, hzc_eq]; ring
      have hpow3 : ZMod.stdAddChar (c₁ - c₂) ^ 3 = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, show (3 : ℕ) • (c₁ - c₂) = 0 by
          have : ∀ z : ZMod 3, (3 : ℕ) • z = 0 := by decide
          exact this _, AddChar.map_zero_eq_one]
      rw [hneg1] at hpow3; norm_num at hpow3
  subst hc_eq
  exact ⟨rfl, Int.cast_injective (mul_left_cancel₀ hzc₂_ne hchar_eq), rfl⟩

/-- `expSumTripleVal 3 F ε j` is nonzero whenever `ε ∈ {1, -1}`. -/
theorem expSumTripleVal_ne_zero {F : Type*} [Field F] [Algebra (ZMod 3) F] {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (j : ℕ) : expSumTripleVal 3 F ε j ≠ 0 := by
  have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  rw [expSumTripleVal_def]
  split_ifs
  · exact mul_ne_zero (mul_ne_zero hε_ne Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne')
  · exact mul_ne_zero hε_ne (pow_ne_zero _ (by norm_num))

/-- **Natural-exponent global shifted-sum distribution over `(𝔽_q^3 \ {0}) × 𝔽_q` (`1 < m`)**: for
`1 < m`, `m % 4 = 1`, `¬ 3 ∣ m`, and `|F| = 3 ^ m`, across all `(α, δ_shift) ∈ (𝔽_q^3 \ {0}) × 𝔽_q`:
(1) the multiplicity of `S'(α, δ_shift) = 0` is the sum over `j ∈ {1, 2, 3, 4}` of the vanishing
fiber counts, and (2) for every `(j, δ, c)` (`j ∈ {0, 1, 2, 3, 4}`, `δ ∈ {1, -1}`, `c ∈ ZMod 3`),
the multiplicity of `S'(α, δ_shift) = ζ_3^c * expSumTripleVal 3 F (tab01Sign j δ) j` equals
`(nExpSum 3 F (tab01Sign j δ) j : ℤ) * tab02CountShift m j δ c`. -/
theorem c001_tab02_nat {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm1 : 1 < m) (hm4 : m % 4 = 1) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    ({p : (Fin 3 → F) × F | p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0}.ncard =
      (nExpSum 3 F 1 1 + nExpSum 3 F (-1) 1) * (3 ^ m - 3 ^ (m - 1)) +
        2 * nExpSumEven 3 F 2 * (3 ^ m - 3 ^ (m - 2)) +
        (nExpSum 3 F (-1) 3 + nExpSum 3 F 1 3) * (3 ^ m - 3 ^ (m - 3)) +
        2 * nExpSumEven 3 F 4 * (3 ^ m - 3 ^ (m - 4))) ∧
    (∀ j ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ∀ δ ∈ ({1, -1} : Finset ℤ), ∀ c : ZMod 3,
      ({p : (Fin 3 → F) × F | p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 =
          ZMod.stdAddChar c * expSumTripleVal 3 F (tab01Sign j δ) j}.ncard : ℤ) =
        (nExpSum 3 F (tab01Sign j δ) j : ℤ) * tab02CountShift m j δ c) := by
  classical
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  let b : Module.Basis (Fin m) (ZMod 3) F :=
    Module.finBasisOfFinrankEq (ZMod 3) F (finrank_zmod_three_eq_of_card hF)
  let idx : Finset (ℕ × ℤ) := ({0, 1, 2, 3, 4} : Finset ℕ) ×ˢ ({1, -1} : Finset ℤ)
  have hpart (Q : (Fin 3 → F) × F → Prop) [DecidablePred Q] :
      #{p : (Fin 3 → F) × F | p.1 ≠ 0 ∧ Q p} =
        ∑ jd ∈ idx, #{p : (Fin 3 → F) × F |
          (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = m - jd.1 ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = jd.2 ∧ Q p} := by
    have hunion : (Finset.univ.filter fun p : (Fin 3 → F) × F ↦ p.1 ≠ 0 ∧ Q p) =
        idx.biUnion (fun jd ↦ Finset.univ.filter fun p : (Fin 3 → F) × F ↦
          (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = m - jd.1 ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = jd.2 ∧ Q p) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, idx]
      constructor
      · rintro ⟨hp1, hQ⟩
        obtain ⟨ε, hε, j, hj, hmem⟩ :=
          mem_expSumTriplesSet_of_ne_zero (p := 3) (by decide) hm_odd hm3 hF hp1
        have hδ : tab01Sign j ε ∈ ({1, -1} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hε ⊢; exact tab01Sign_mem hε
        rw [← tab01Sign_involutive j ε] at hmem
        have hrd := (mem_expSumTriplesSet_iff_rank_and_diagQuadChar hm1 hm4 hF b hj
          (by simpa using hδ) p.1).mp hmem
        exact ⟨(j, tab01Sign j ε), ⟨hj, hδ⟩, hrd.2.1, hrd.2.2, hQ⟩
      · rintro ⟨⟨j, δ⟩, ⟨hj, _⟩, hr, _, hQ⟩
        exact ⟨rank_eq_sub_imp_ne_zero hm1 hm4 b hj hr, hQ⟩
    rw [hunion, Finset.card_biUnion]
    rintro ⟨j₁, δ₁⟩ h₁ ⟨j₂, δ₂⟩ h₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      idx] at h₁ h₂
    exact hne (Prod.ext (by have := hp₁.1.symm.trans hp₂.1; omega) (hp₁.2.1.symm.trans hp₂.2.1))
  refine ⟨?_, fun j hj δ hδ c ↦ ?_⟩
  · rw [ncard_eq_card_filter, hpart (fun p ↦ expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0)]
    simp_rw [← ncard_eq_card_filter]
    dsimp only [idx]; rw [Finset.sum_product]
    simp_rw [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1} : Finset ℤ)), Finset.sum_singleton]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [Nat.sub_zero]
    rw [(c001_tab02_r_m_delta_one hm1 hm4 hF b).1,
      (c001_tab02_r_m_delta_two hm1 hm4 hF b).1,
      (c001_tab02_r_m_sub_one_delta_one hm1 hm4 hF b).1,
      (c001_tab02_r_m_sub_one_delta_two hm1 hm4 hF b).1,
      (c001_tab02_r_m_sub_two_delta_one hm1 hm4 hF b).1,
      (c001_tab02_r_m_sub_two_delta_two hm1 hm4 hF b).1,
      (c001_tab02_r_m_sub_three_delta_one hm1 hm4 hF b).1,
      (c001_tab02_r_m_sub_three_delta_two hm1 hm4 hF b).1,
      (c001_tab02_r_m_sub_four_delta_one hm1 hm4 hF b).1,
      (c001_tab02_r_m_sub_four_delta_two hm1 hm4 hF b).1]
    ring
  · have hδ' : δ = 1 ∨ δ = -1 := by simpa using hδ
    rw [ncard_eq_card_filter, hpart (fun p ↦ expSumShiftedQuadPoly 3 F 2 p.1 p.2 =
      ZMod.stdAddChar c * expSumTripleVal 3 F (tab01Sign j δ) j), Nat.cast_sum,
      Finset.sum_eq_single (j, δ)]
    · rw [← ncard_eq_card_filter]
      exact (c001_tab02_block hm1 hm4 hF b hj hδ').2 c
    · rintro ⟨j', δ'⟩ hjd' hne
      simp only [Finset.mem_product, idx] at hjd'
      have hδ'' : δ' = 1 ∨ δ' = -1 := by simpa using hjd'.2
      suffices h0 : #{p : (Fin 3 → F) × F | (FiniteField.traceQuadMatrix 3 2 p.1 b).rank = m - j' ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ' ∧
          expSumShiftedQuadPoly 3 F 2 p.1 p.2 =
            ZMod.stdAddChar c * expSumTripleVal 3 F (tab01Sign j δ) j} = 0 by rw [h0, Nat.cast_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨α, x⟩ _ ⟨hr', hd', hval⟩
      have hSα : expSumQuadPoly 3 F 2 α = expSumTripleVal 3 F (tab01Sign j' δ') j' :=
        (mem_expSumTriplesSet_iff.mp ((mem_expSumTriplesSet_iff_rank_and_diagQuadChar
          hm1 hm4 hF b hjd'.1 hδ'' α).mpr
          ⟨rank_eq_sub_imp_ne_zero hm1 hm4 b hjd'.1 hr', hr', hd'⟩)).2
      have hH := FiniteField.traceQuadMatrix_isSymm 3 2 α b
      by_cases hsol : ∃ Y : Fin m → ZMod 3,
          (2 : ZMod 3) • (FiniteField.traceQuadMatrix 3 2 α b *ᵥ Y) + traceShiftVec 3 b x = 0
      · obtain ⟨Y, hY⟩ := hsol
        rw [expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 α x b,
          fl002_part_ii_solvable (by decide) hH hY,
          ← expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix (by decide) 2 α b, hSα] at hval
        obtain ⟨_, hsign, rfl⟩ := shifted_val_disjoint_across_blocks hm4 hF
          (tab01Sign_mem hδ'') (tab01Sign_mem hδ') hval
        exact hne (Prod.ext rfl (by simpa using congrArg (tab01Sign j') hsign))
      · rw [expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 α x b,
          fl002_part_ii_unsolvable (by decide) hH hsol] at hval
        exact mul_ne_zero (by rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _)
          (expSumTripleVal_ne_zero (tab01Sign_mem hδ') j) hval.symm
    · intro hnot; exact absurd (Finset.mk_mem_product hj hδ) hnot

private lemma countAffineShift_eq_tab02CountShiftQ_of_one {H : Matrix (Fin 1) (Fin 1) (ZMod 3)}
    (hH : H.IsSymm) {j : ℕ} (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ))
    (hr : (H.rank : ℤ) = 1 - (j : ℤ)) {δ : ℤ} (hδ : hH.diagQuadChar = δ) (c : ZMod 3) :
    (Matrix.IsSymm.countAffineShift H c : ℚ) = tab02CountShiftQ 1 j δ c := by
  have hr_le : H.rank ≤ 1 := by simpa using H.rank_le_width
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · have hr1 : H.rank = 1 := by omega
    have hc := hH.countAffineShift_of_rank_eq_two_mul_add_one (k := 0) (by omega) c
    have hq : (Matrix.IsSymm.countAffineShift H c : ℚ) =
        ((1 : ℤ) + (quadraticChar (ZMod 3) ((-1 : ZMod 3) ^ 0) : ℚ) *
          (hH.diagQuadChar : ℚ) * (quadraticChar (ZMod 3) (-c) : ℚ)) := by
      have hc' := congrArg (Int.cast (R := ℚ)) hc
      simpa [hr1, ZMod.card] using hc'
    rw [hq, hδ, tab02CountShiftQ_def]
    simp [(by decide : Even 0)]
  · have hr0 : H.rank = 0 := by omega
    have hH0 : H = 0 := by
      ext a b
      rw [Fin.eq_zero a, Fin.eq_zero b]
      by_contra hnz
      have hdet : H.det ≠ 0 := by simpa [Matrix.det_fin_one] using hnz
      have h1 : H.rank = 1 := by
        simpa using Matrix.rank_of_isUnit H
          ((Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr hdet))
      omega
    subst hH0
    have hdiag1 : (Matrix.isSymm_zero (n := Fin 1) (α := ZMod 3)).diagQuadChar = 1 :=
      Matrix.IsSymm.diagQuadChar_zero
    have hδ1 : δ = 1 := hδ.symm.trans hdiag1
    have hZ3 : ringChar (ZMod 3) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; decide
    rw [Matrix.IsSymm.countAffineShift_of_rank_zero hZ3 hH hr0 c, tab02CountShiftQ_def, hδ1]
    simp only [(by decide : ¬ Even 1), ↓reduceIte, Nat.cast_one, sub_self, zero_sub]
    rcases zmod_three_cases c with rfl | rfl | rfl <;>
      simp only [(by decide : (1 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 0), ↓reduceIte] <;>
      norm_num
  all_goals omega

/-- **Unconditional rational per-block shifted-sum theorem (all `m % 4 = 1`)**:
for any `m % 4 = 1`, `|F| = 3 ^ m` (including `m = 1`), `j ∈ {0, 1, 2, 3, 4}`, and `δ ∈ {1, -1}`,
over all nonzero triples `α : Fin 3 → F` with signed rank `(rank : ℤ) = (m : ℤ) - (j : ℤ)` and
`diagQuadChar = δ`, the shifted-sum multiplicities in `ℚ` are
`(n_{ε, j} : ℚ) * tab02CountZeroQ m j` and `(n_{ε, j} : ℚ) * tab02CountShiftQ m j δ c`. -/
theorem c001_tab02_block_rat {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m) (b : Module.Basis (Fin m) (ZMod 3) F)
    {j : ℕ} (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    let ε := tab01Sign j δ; let S := expSumTripleVal 3 F ε j
    ({p : (Fin 3 → F) × F | p.1 ≠ 0 ∧
        ((FiniteField.traceQuadMatrix 3 2 p.1 b).rank : ℤ) = (m : ℤ) - (j : ℤ) ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
        expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0}.ncard : ℚ) =
      (nExpSum 3 F ε j : ℚ) * tab02CountZeroQ m j ∧
    (∀ c : ZMod 3,
      ({p : (Fin 3 → F) × F | p.1 ≠ 0 ∧
          ((FiniteField.traceQuadMatrix 3 2 p.1 b).rank : ℤ) = (m : ℤ) - (j : ℤ) ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧
          expSumShiftedQuadPoly 3 F 2 p.1 p.2 = ZMod.stdAddChar c * S}.ncard : ℚ) =
        (nExpSum 3 F ε j : ℚ) * tab02CountShiftQ m j δ c) := by
  classical
  intro ε S
  let B : Finset (Fin 3 → F) := Finset.univ.filter fun α ↦
    α ≠ 0 ∧ ((FiniteField.traceQuadMatrix 3 2 α b).rank : ℤ) = (m : ℤ) - (j : ℤ) ∧
      (FiniteField.traceQuadMatrix_isSymm 3 2 α b).diagQuadChar = δ
  have hB_card : B.card = nExpSum 3 F ε j := by
    convert tab01_card_rank_and_diagQuadChar_int hm4 hF b hj hδ
  have hB_S : ∀ α ∈ B, expSumQuadPoly 3 F 2 α = S := fun α hα ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hα
    exact (mem_expSumTriplesSet_iff.mp ((mem_expSumTriplesSet_iff_rank_and_diagQuadChar_int
      hm4 hF b hj hδ α).mpr hα)).2
  have hfib_sum (Q : (Fin 3 → F) → F → Prop) [∀ α, DecidablePred (Q α)] :
      #{p : (Fin 3 → F) × F | p.1 ≠ 0 ∧
        ((FiniteField.traceQuadMatrix 3 2 p.1 b).rank : ℤ) = (m : ℤ) - (j : ℤ) ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧ Q p.1 p.2} =
        ∑ α ∈ B, #{x : F | Q α x} := by
    have hbij : (Finset.univ.filter fun p : (Fin 3 → F) × F ↦ p.1 ≠ 0 ∧
        ((FiniteField.traceQuadMatrix 3 2 p.1 b).rank : ℤ) = (m : ℤ) - (j : ℤ) ∧
        (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ ∧ Q p.1 p.2) =
        B.biUnion (fun α ↦ (Finset.univ.filter (Q α)).image (fun x ↦ (α, x))) := by
      ext ⟨α, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq, B]
      exact ⟨fun ⟨hn, hr, hd, hq⟩ ↦ ⟨α, ⟨hn, hr, hd⟩, x, hq, rfl, rfl⟩,
        fun ⟨_, ⟨hn, hr, hd⟩, _, hq, h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨hn, hr, hd, hq⟩⟩
    rw [hbij, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun α _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro α₁ _ α₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  refine ⟨?_, fun c ↦ ?_⟩
  · rw [ncard_eq_card_filter, hfib_sum (fun α x ↦ expSumShiftedQuadPoly 3 F 2 α x = 0),
      Nat.cast_sum]
    have hconst : ∀ α ∈ B, (#{x : F | expSumShiftedQuadPoly 3 F 2 α x = 0} : ℚ) =
        tab02CountZeroQ m j := fun α hα ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hα
      rw [← ncard_eq_card_filter, card_expSumShiftedQuadPoly_eq_zero b α]
      have hle : (FiniteField.traceQuadMatrix 3 2 α b).rank ≤ m := by
        simpa using (FiniteField.traceQuadMatrix 3 2 α b).rank_le_width
      have hpow_le : 3 ^ (FiniteField.traceQuadMatrix 3 2 α b).rank ≤ 3 ^ m :=
        Nat.pow_le_pow_right (by decide) hle
      have hr_eq : ((FiniteField.traceQuadMatrix 3 2 α b).rank : ℤ) = (m : ℤ) - (j : ℤ) :=
        hα.2.1
      rw [Nat.cast_sub hpow_le, tab02CountZeroQ_def]
      push_cast; rw [← zpow_natCast, ← zpow_natCast, hr_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hB_card, nsmul_eq_mul]
  · rw [ncard_eq_card_filter,
      hfib_sum (fun α x ↦ expSumShiftedQuadPoly 3 F 2 α x = ZMod.stdAddChar c * S), Nat.cast_sum]
    have hconst : ∀ α ∈ B,
        (#{x : F | expSumShiftedQuadPoly 3 F 2 α x = ZMod.stdAddChar c * S} : ℚ) =
          tab02CountShiftQ m j δ c := fun α hα ↦ by
      have hSα := hB_S α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hα
      simp_rw [← ncard_eq_card_filter, ← hSα, card_expSumShiftedQuadPoly_eq_stdAddChar_mul b α c]
      by_cases hm1 : 1 < m
      · have hjle : j ≤ m := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega
        rw [tab02CountShiftQ_eq_cast_of_one_lt hm1 hm4 hj δ c, ← Int.cast_natCast]
        congr 1
        exact countAffineShift_eq_tab02CountShift hm1 hm4
          (FiniteField.traceQuadMatrix_isSymm 3 2 α b) hj (by omega) hα.2.2 c
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        exact countAffineShift_eq_tab02CountShiftQ_of_one
          (FiniteField.traceQuadMatrix_isSymm 3 2 α b) hj hα.2.1 hα.2.2 c
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hB_card, nsmul_eq_mul]

/-- **Global shifted-sum distribution over `(𝔽_q^3 \ {0}) × 𝔽_q` in `ℚ` (`m % 4 = 1`, `¬ 3 ∣ m`)**:
for any `m % 4 = 1`, `¬ 3 ∣ m`, and `|F| = 3 ^ m` (including `m = 1`), across all
`(α, δ_shift) ∈ (𝔽_q^3 \ {0}) × 𝔽_q`: (1) the multiplicity of `S'(α, δ_shift) = 0` in `ℚ` is the
rational signed-exponent sum across `j ∈ {1, 2, 3, 4}`, and (2) for every `(j, δ, c)`
(`j ∈ {0, 1, 2, 3, 4}`, `δ ∈ {1, -1}`, `c ∈ ZMod 3`), the multiplicity in `ℚ` of
`S'(α, δ_shift) = ζ_3^c * expSumTripleVal 3 F (tab01Sign j δ) j` equals
`(nExpSum 3 F (tab01Sign j δ) j : ℚ) * tab02CountShiftQ m j δ c`. -/
theorem c001_tab02 {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm4 : m % 4 = 1) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    ({p : (Fin 3 → F) × F | p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0}.ncard : ℚ) =
      ((nExpSum 3 F 1 1 + nExpSum 3 F (-1) 1 : ℕ) : ℚ) *
          ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 1)) +
        2 * (nExpSumEven 3 F 2 : ℚ) * ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 2)) +
        ((nExpSum 3 F (-1) 3 + nExpSum 3 F 1 3 : ℕ) : ℚ) *
          ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 3)) +
        2 * (nExpSumEven 3 F 4 : ℚ) * ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 4)) ∧
    (∀ j ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ∀ δ ∈ ({1, -1} : Finset ℤ), ∀ c : ZMod 3,
      ({p : (Fin 3 → F) × F | p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 =
          ZMod.stdAddChar c * expSumTripleVal 3 F (tab01Sign j δ) j}.ncard : ℚ) =
        (nExpSum 3 F (tab01Sign j δ) j : ℚ) * tab02CountShiftQ m j δ c) := by
  classical
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  let b : Module.Basis (Fin m) (ZMod 3) F :=
    Module.finBasisOfFinrankEq (ZMod 3) F (finrank_zmod_three_eq_of_card hF)
  let idx : Finset (ℕ × ℤ) := ({0, 1, 2, 3, 4} : Finset ℕ) ×ˢ ({1, -1} : Finset ℤ)
  have hpart (Q : (Fin 3 → F) × F → Prop) [DecidablePred Q] :
      #{p : (Fin 3 → F) × F | p.1 ≠ 0 ∧ Q p} =
        ∑ jd ∈ idx, #{p : (Fin 3 → F) × F | p.1 ≠ 0 ∧
          ((FiniteField.traceQuadMatrix 3 2 p.1 b).rank : ℤ) = (m : ℤ) - (jd.1 : ℤ) ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = jd.2 ∧ Q p} := by
    have hunion : (Finset.univ.filter fun p : (Fin 3 → F) × F ↦ p.1 ≠ 0 ∧ Q p) =
        idx.biUnion (fun jd ↦ Finset.univ.filter fun p : (Fin 3 → F) × F ↦ p.1 ≠ 0 ∧
          ((FiniteField.traceQuadMatrix 3 2 p.1 b).rank : ℤ) = (m : ℤ) - (jd.1 : ℤ) ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = jd.2 ∧ Q p) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, idx]
      constructor
      · rintro ⟨hp1, hQ⟩
        obtain ⟨ε, hε, j, hj, hmem⟩ :=
          mem_expSumTriplesSet_of_ne_zero (p := 3) (by decide) hm_odd hm3 hF hp1
        have hδ : tab01Sign j ε ∈ ({1, -1} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hε ⊢; exact tab01Sign_mem hε
        rw [← tab01Sign_involutive j ε] at hmem
        have hrd := (mem_expSumTriplesSet_iff_rank_and_diagQuadChar_int hm4 hF b hj
          (by simpa using hδ) p.1).mp hmem
        exact ⟨(j, tab01Sign j ε), ⟨hj, hδ⟩, hp1, hrd.2.1, hrd.2.2, hQ⟩
      · rintro ⟨_, _, hp1, _, _, hQ⟩
        exact ⟨hp1, hQ⟩
    rw [hunion, Finset.card_biUnion]
    rintro ⟨j₁, δ₁⟩ h₁ ⟨j₂, δ₂⟩ h₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      idx] at h₁ h₂
    exact hne (Prod.ext (by have := hp₁.2.1.symm.trans hp₂.2.1; omega)
      (hp₁.2.2.1.symm.trans hp₂.2.2.1))
  refine ⟨?_, fun j hj δ hδ c ↦ ?_⟩
  · rw [ncard_eq_card_filter, hpart (fun p ↦ expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0),
      Nat.cast_sum]
    simp_rw [← ncard_eq_card_filter]
    have hblk (j' : ℕ) (hj' : j' ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) (δ' : ℤ)
        (hδ' : δ' = 1 ∨ δ' = -1) :
        ({p : (Fin 3 → F) × F | p.1 ≠ 0 ∧
            ((FiniteField.traceQuadMatrix 3 2 p.1 b).rank : ℤ) = (m : ℤ) - (j' : ℤ) ∧
            (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ' ∧
            expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0}.ncard : ℚ) =
          (nExpSum 3 F (tab01Sign j' δ') j' : ℚ) * tab02CountZeroQ m j' :=
      (c001_tab02_block_rat hm4 hF b hj' hδ').1
    have hsym2 := (nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 2)).symm
    have hsym4 := (nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 4)).symm
    dsimp only [idx]; rw [Finset.sum_product]
    simp_rw [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1} : Finset ℤ)), Finset.sum_singleton]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hblk 0 (by decide) 1 (Or.inl rfl), hblk 0 (by decide) (-1) (Or.inr rfl),
      hblk 1 (by decide) 1 (Or.inl rfl), hblk 1 (by decide) (-1) (Or.inr rfl),
      hblk 2 (by decide) 1 (Or.inl rfl), hblk 2 (by decide) (-1) (Or.inr rfl),
      hblk 3 (by decide) 1 (Or.inl rfl), hblk 3 (by decide) (-1) (Or.inr rfl),
      hblk 4 (by decide) 1 (Or.inl rfl), hblk 4 (by decide) (-1) (Or.inr rfl)]
    have hs21 : tab01Sign 2 1 = -1 := by decide
    have hs2m : tab01Sign 2 (-1) = 1 := by decide
    have hs31 : tab01Sign 3 1 = -1 := by decide
    have hs3m : tab01Sign 3 (-1) = 1 := by decide
    have hs01 : tab01Sign 0 1 = 1 := by decide
    have hs0m : tab01Sign 0 (-1) = -1 := by decide
    have hs11 : tab01Sign 1 1 = 1 := by decide
    have hs1m : tab01Sign 1 (-1) = -1 := by decide
    have hs41 : tab01Sign 4 1 = 1 := by decide
    have hs4m : tab01Sign 4 (-1) = -1 := by decide
    rw [hs01, hs0m, hs11, hs1m, hs21, hs2m, hs31, hs3m, hs41, hs4m, hsym2, hsym4]
    simp only [tab02CountZeroQ_def, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [← nExpSumEven_def 3 F 2, ← nExpSumEven_def 3 F 4]; push_cast; ring
  · have hδ' : δ = 1 ∨ δ = -1 := by simpa using hδ
    rw [ncard_eq_card_filter, hpart (fun p ↦ expSumShiftedQuadPoly 3 F 2 p.1 p.2 =
      ZMod.stdAddChar c * expSumTripleVal 3 F (tab01Sign j δ) j), Nat.cast_sum,
      Finset.sum_eq_single (j, δ)]
    · rw [← ncard_eq_card_filter]
      exact (c001_tab02_block_rat hm4 hF b hj hδ').2 c
    · rintro ⟨j', δ'⟩ hjd' hne
      simp only [Finset.mem_product, idx] at hjd'
      have hδ'' : δ' = 1 ∨ δ' = -1 := by simpa using hjd'.2
      suffices h0 : #{p : (Fin 3 → F) × F | p.1 ≠ 0 ∧
          ((FiniteField.traceQuadMatrix 3 2 p.1 b).rank : ℤ) = (m : ℤ) - (j' : ℤ) ∧
          (FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b).diagQuadChar = δ' ∧
          expSumShiftedQuadPoly 3 F 2 p.1 p.2 =
            ZMod.stdAddChar c * expSumTripleVal 3 F (tab01Sign j δ) j} = 0 by rw [h0, Nat.cast_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨α, x⟩ _ ⟨hn', hr', hd', hval⟩
      have hSα : expSumQuadPoly 3 F 2 α = expSumTripleVal 3 F (tab01Sign j' δ') j' :=
        (mem_expSumTriplesSet_iff.mp ((mem_expSumTriplesSet_iff_rank_and_diagQuadChar_int
          hm4 hF b hjd'.1 hδ'' α).mpr ⟨hn', hr', hd'⟩)).2
      have hH := FiniteField.traceQuadMatrix_isSymm 3 2 α b
      by_cases hsol : ∃ Y : Fin m → ZMod 3,
          (2 : ZMod 3) • (FiniteField.traceQuadMatrix 3 2 α b *ᵥ Y) + traceShiftVec 3 b x = 0
      · obtain ⟨Y, hY⟩ := hsol
        rw [expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 α x b,
          fl002_part_ii_solvable (by decide) hH hY,
          ← expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix (by decide) 2 α b, hSα] at hval
        obtain ⟨_, hsign, rfl⟩ := shifted_val_disjoint_across_blocks hm4 hF
          (tab01Sign_mem hδ'') (tab01Sign_mem hδ') hval
        exact hne (Prod.ext rfl (by simpa using congrArg (tab01Sign j') hsign))
      · rw [expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 α x b,
          fl002_part_ii_unsolvable (by decide) hH hsol] at hval
        exact mul_ne_zero (by rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _)
          (expSumTripleVal_ne_zero (tab01Sign_mem hδ') j) hval.symm
    · intro hnot; exact absurd (Finset.mk_mem_product hj hδ) hnot

end LemmaC001

end Papers.arxiv_1302_0394

