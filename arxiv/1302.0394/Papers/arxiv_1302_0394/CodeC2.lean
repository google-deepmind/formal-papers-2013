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

public import Papers.arxiv_1302_0394.ShiftedSums
public import Papers.arxiv_1302_0394.CodeC1

/-!
# The Four-Nonzero Ternary Cyclic Code $\mathcal{C}_2$ and Its Weight Distribution (`C022`, `TAB03`)

This module formalizes under standard Lean axioms the second half of Section 4 of
`arXivcyclic.tex` (`arXiv:1302.0394v1`) for the ternary cyclic code
$\mathcal{C}_2$ of length $l = 3^m - 1$ with nonzeros $\pi^{-1}, \pi^{-2}, \pi^{-4}, \pi^{-10}$
over $\mathbb{F}_3$:

1. **Punctured shifted sum multiplicities (`C022`, Part 1 / `TAB03`)**: via the identity
   `puncturedExpSumShiftedQuadPoly 3 F 2 α δ = 2 * (expSumShiftedQuadPoly 3 F 2 α δ).re` and
   `ShiftedSums.lean`, we determine all 11 values `codeC2PuncturedVal m k` and exact
   multiplicities unconditionally over `ℚ` (`codeC2MultiplicityQ F m k`,
   `c022_puncturedExpSum_card_rat`) for all $m \equiv 1 \pmod 4$ with $3 \nmid m$ (including
   $m = 1$), together with the natural-number multiplicity form (`codeC2Multiplicity F m k`,
   `c022_puncturedExpSum_card`) when $1 < m$.
2. **Complete weight distribution of $\mathcal{C}_2$ (`C022`, Part 2 / `TAB03`)**: for $1 < m$,
   $m \equiv 1 \pmod 4$, and $3 \nmid m$, we prove all 11 positive weights `codeC2Weight m k` are
   pairwise distinct, `weightDistribution 0 = 1`,
   `weightDistribution (codeC2Weight m k) = codeC2Multiplicity F m k`, and
   `weightDistribution w = 0` outside `{0} ∪ Set.range (codeC2Weight m)`.
3. **Example 2 (`example_codeC2_m5`)**: specialization to `GaloisField 3 5` ($m = 5$, $q = 243$)
   via `example_codeC2_of_card_eq_three_pow_five`, yielding all 10 nonzero positive weights
   (`A_{243} = 0`) and exact multiplicities of Example 2.
4. **Sharpness counterexample at $m = 1$**: `c022_m_eq_one_counterexample` proves that on
   `F = ZMod 3`, `π = 2` ($1 \equiv 1 \pmod 4$, $3 \nmid 1$), `codeC2 (ZMod 3) 2 = ⊤` has size `9`
   and weight distribution `(A_0, A_1, A_2) = (1, 4, 4)` rather than matching the `36` nonzero
   tuples with `R' = 0`.

## Main declarations

* `codeC2PuncturedVal`, `codeC2Weight`, `codeC2Multiplicity`, `codeC2MultiplicityQ`,
  `puncturedExpSumShiftedQuadPoly_three_eq_two_mul_re`.
* `c022_codeC2Weight_pos`, `c022_codeC2Weight_injective`, `c022_codeC2PuncturedVal_injective`,
  `c022_puncturedExpSum_card_rat`, `c022_puncturedExpSum_card`, `c022_weightDistribution_zero`,
  `c022_weightDistribution_at_row`, `c022_weightDistribution_of_notMem`,
  `c022_weightDistribution_codeC2`.
* `example_codeC2_of_card_eq_three_pow_five`, `example_codeC2_m5`.
* `c022_m_eq_one_counterexample`.

## Source correspondence

* `arXivcyclic.tex` (`arXiv:1302.0394v1`): Section 4 (`C022`,
  `TAB03`, and Example 2, lines 1410–1462).

## Formalization Notes

* Theorem `C022` in Section 4 of `arXiv:1302.0394v1` states only $m \equiv 1 \pmod 4$ and
  $3 \nmid m$, omitting the standing bound $m > 1$ (present in Theorem `C002` of Section 3.4, and
  equivalent here to $m \ge 5$). While the $R'(\alpha, \beta, \gamma, \delta)$-multiplicity
  formulas hold in exact rational arithmetic (`ℚ` with signed integer powers $3^{m-k}$) even at
  $m = 1$ (`c022_puncturedExpSum_card_rat`), the weight distribution of $\mathcal{C}_2$ fails at
  $m = 1$ ($F = \mathbb{F}_3$, $\pi = 2$) because $\pi^{-2} = \pi^{-4} = \pi^{-10} = 1$ collide,
  so $\mathcal{C}_2 = \mathbb{F}_3^2$ has size $9$ rather than $81$ and
  `(A_0, A_1, A_2) = (1, 4, 4)` (`c022_m_eq_one_counterexample`).
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_1302_0394

/-! ### 1. Section 4, Theorem `C022` and All 11 Rows of Table III (`TAB03`) -/

section TheoremC022

local instance instFactPrimeThreeC022 : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Local `Invertible (2 : ZMod 3)` instance for punctured exponential-sum evaluation. -/
noncomputable local instance instInvTwoC022 : Invertible (2 : ZMod 3) :=
  invertibleTwoZMod (by decide)

/-- Signed offsets `(w_k - 2 * 3^(m-1)) / 3^((m-1)/2)` for the 11 punctured-sum classes. -/
private def codeC2Offset : Fin 11 → ℤ
  | 0 => 0 | 1 => 1 | 2 => -1 | 3 => -3 | 4 => 3 | 5 => -2
  | 6 => 2 | 7 => -6 | 8 => 6 | 9 => 9 | 10 => -9

private lemma codeC2Offset_injective : Function.Injective codeC2Offset := by decide

/-- The 11 target integer values of `puncturedExpSumShiftedQuadPoly 3 F 2 α δ` (`R'(α, β, γ, δ)`)
indexed by `k : Fin 11`. -/
def codeC2PuncturedVal (m : ℕ) : Fin 11 → ℤ
  | 0 => 0
  | 1 => -((3 : ℤ) ^ ((m + 1) / 2))
  | 2 => (3 : ℤ) ^ ((m + 1) / 2)
  | 3 => (3 : ℤ) ^ ((m + 3) / 2)
  | 4 => -((3 : ℤ) ^ ((m + 3) / 2))
  | 5 => 2 * (3 : ℤ) ^ ((m + 1) / 2)
  | 6 => -(2 * (3 : ℤ) ^ ((m + 1) / 2))
  | 7 => 2 * (3 : ℤ) ^ ((m + 3) / 2)
  | 8 => -(2 * (3 : ℤ) ^ ((m + 3) / 2))
  | 9 => -((3 : ℤ) ^ ((m + 5) / 2))
  | 10 => (3 : ℤ) ^ ((m + 5) / 2)

/-- The 11 positive codeword weights of `codeC2 F π` indexed by `k : Fin 11`. -/
def codeC2Weight (m : ℕ) : Fin 11 → ℕ
  | 0 => 2 * 3 ^ (m - 1)
  | 1 => 2 * 3 ^ (m - 1) + 3 ^ ((m - 1) / 2)
  | 2 => 2 * 3 ^ (m - 1) - 3 ^ ((m - 1) / 2)
  | 3 => 2 * 3 ^ (m - 1) - 3 ^ ((m + 1) / 2)
  | 4 => 2 * 3 ^ (m - 1) + 3 ^ ((m + 1) / 2)
  | 5 => 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m - 1) / 2)
  | 6 => 2 * 3 ^ (m - 1) + 2 * 3 ^ ((m - 1) / 2)
  | 7 => 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m + 1) / 2)
  | 8 => 2 * 3 ^ (m - 1) + 2 * 3 ^ ((m + 1) / 2)
  | 9 => 2 * 3 ^ (m - 1) + 3 ^ ((m + 3) / 2)
  | 10 => 2 * 3 ^ (m - 1) - 3 ^ ((m + 3) / 2)

/-- Natural-exponent multiplicity formulas in `ℕ` for the 11 punctured-sum / weight classes, noting
that in index `0` `(3^m - 3^(m-2)) + 3^(m-3) = 3^m - 2 * 3^(m-3)` and
`(3^m - 3^(m-4)) + 3^(m-5) = 3^m - 2 * 3^(m-5)`. -/
noncomputable def codeC2Multiplicity (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (m : ℕ) : Fin 11 → ℕ
  | 0 => 2 * nExpSumEven 3 F 0 * 3 ^ (m - 1) +
      (nExpSum 3 F (-1) 1 + nExpSum 3 F 1 1) * (3 ^ m - 3 ^ (m - 1)) +
      2 * nExpSumEven 3 F 2 * (3 ^ m - 2 * 3 ^ (m - 3)) +
      (nExpSum 3 F (-1) 3 + nExpSum 3 F 1 3) * (3 ^ m - 3 ^ (m - 3)) +
      2 * nExpSumEven 3 F 4 * (3 ^ m - 2 * 3 ^ (m - 5)) + 3 ^ m - 1
  | 1 => 2 * nExpSumEven 3 F 0 * (3 ^ (m - 1) - 3 ^ ((m - 1) / 2)) +
      2 * nExpSum 3 F 1 1 * (3 ^ (m - 2) - 3 ^ ((m - 3) / 2))
  | 2 => 2 * nExpSumEven 3 F 0 * (3 ^ (m - 1) + 3 ^ ((m - 1) / 2)) +
      2 * nExpSum 3 F (-1) 1 * (3 ^ (m - 2) + 3 ^ ((m - 3) / 2))
  | 3 => 2 * nExpSumEven 3 F 2 * (3 ^ (m - 3) + 3 ^ ((m - 3) / 2)) +
      2 * nExpSum 3 F (-1) 3 * (3 ^ (m - 4) + 3 ^ ((m - 5) / 2))
  | 4 => 2 * nExpSumEven 3 F 2 * (3 ^ (m - 3) - 3 ^ ((m - 3) / 2)) +
      2 * nExpSum 3 F 1 3 * (3 ^ (m - 4) - 3 ^ ((m - 5) / 2))
  | 5 => nExpSum 3 F 1 1 * (3 ^ (m - 2) + 2 * 3 ^ ((m - 3) / 2))
  | 6 => nExpSum 3 F (-1) 1 * (3 ^ (m - 2) - 2 * 3 ^ ((m - 3) / 2))
  | 7 => nExpSum 3 F 1 3 * (3 ^ (m - 4) + 2 * 3 ^ ((m - 5) / 2))
  | 8 => nExpSum 3 F (-1) 3 * (3 ^ (m - 4) - 2 * 3 ^ ((m - 5) / 2))
  | 9 => 2 * nExpSumEven 3 F 4 * (3 ^ (m - 5) - 3 ^ ((m - 5) / 2))
  | 10 => 2 * nExpSumEven 3 F 4 * (3 ^ (m - 5) + 3 ^ ((m - 5) / 2))

/-- Signed-exponent multiplicity formulas in `ℚ` for the 11 punctured-sum classes, valid for all
`m % 4 = 1` with `¬ 3 ∣ m` (including `m = 1`). -/
noncomputable def codeC2MultiplicityQ (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (m : ℕ) : Fin 11 → ℚ
  | 0 => 2 * (nExpSumEven 3 F 0 : ℚ) * (3 : ℚ) ^ ((m : ℤ) - 1) +
      ((nExpSum 3 F (-1) 1 + nExpSum 3 F 1 1 : ℕ) : ℚ) *
        ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 1)) +
      2 * (nExpSumEven 3 F 2 : ℚ) * ((3 : ℚ) ^ (m : ℤ) - 2 * (3 : ℚ) ^ ((m : ℤ) - 3)) +
      ((nExpSum 3 F (-1) 3 + nExpSum 3 F 1 3 : ℕ) : ℚ) *
        ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 3)) +
      2 * (nExpSumEven 3 F 4 : ℚ) * ((3 : ℚ) ^ (m : ℤ) - 2 * (3 : ℚ) ^ ((m : ℤ) - 5)) +
      (3 : ℚ) ^ (m : ℤ) - 1
  | 1 => 2 * (nExpSumEven 3 F 0 : ℚ) *
        ((3 : ℚ) ^ ((m : ℤ) - 1) - (3 : ℚ) ^ (((m : ℤ) - 1) / 2)) +
      2 * (nExpSum 3 F 1 1 : ℚ) *
        ((3 : ℚ) ^ ((m : ℤ) - 2) - (3 : ℚ) ^ (((m : ℤ) - 3) / 2))
  | 2 => 2 * (nExpSumEven 3 F 0 : ℚ) *
        ((3 : ℚ) ^ ((m : ℤ) - 1) + (3 : ℚ) ^ (((m : ℤ) - 1) / 2)) +
      2 * (nExpSum 3 F (-1) 1 : ℚ) *
        ((3 : ℚ) ^ ((m : ℤ) - 2) + (3 : ℚ) ^ (((m : ℤ) - 3) / 2))
  | 3 => 2 * (nExpSumEven 3 F 2 : ℚ) *
        ((3 : ℚ) ^ ((m : ℤ) - 3) + (3 : ℚ) ^ (((m : ℤ) - 3) / 2)) +
      2 * (nExpSum 3 F (-1) 3 : ℚ) *
        ((3 : ℚ) ^ ((m : ℤ) - 4) + (3 : ℚ) ^ (((m : ℤ) - 5) / 2))
  | 4 => 2 * (nExpSumEven 3 F 2 : ℚ) *
        ((3 : ℚ) ^ ((m : ℤ) - 3) - (3 : ℚ) ^ (((m : ℤ) - 3) / 2)) +
      2 * (nExpSum 3 F 1 3 : ℚ) *
        ((3 : ℚ) ^ ((m : ℤ) - 4) - (3 : ℚ) ^ (((m : ℤ) - 5) / 2))
  | 5 => (nExpSum 3 F 1 1 : ℚ) *
      ((3 : ℚ) ^ ((m : ℤ) - 2) + 2 * (3 : ℚ) ^ (((m : ℤ) - 3) / 2))
  | 6 => (nExpSum 3 F (-1) 1 : ℚ) *
      ((3 : ℚ) ^ ((m : ℤ) - 2) - 2 * (3 : ℚ) ^ (((m : ℤ) - 3) / 2))
  | 7 => (nExpSum 3 F 1 3 : ℚ) *
      ((3 : ℚ) ^ ((m : ℤ) - 4) + 2 * (3 : ℚ) ^ (((m : ℤ) - 5) / 2))
  | 8 => (nExpSum 3 F (-1) 3 : ℚ) *
      ((3 : ℚ) ^ ((m : ℤ) - 4) - 2 * (3 : ℚ) ^ (((m : ℤ) - 5) / 2))
  | 9 => 2 * (nExpSumEven 3 F 4 : ℚ) *
      ((3 : ℚ) ^ ((m : ℤ) - 5) - (3 : ℚ) ^ (((m : ℤ) - 5) / 2))
  | 10 => 2 * (nExpSumEven 3 F 4 : ℚ) *
      ((3 : ℚ) ^ ((m : ℤ) - 5) + (3 : ℚ) ^ (((m : ℤ) - 5) / 2))

/-- Over `𝔽_3`, `puncturedExpSumShiftedQuadPoly` equals twice the real part of
`expSumShiftedQuadPoly`. -/
theorem puncturedExpSumShiftedQuadPoly_three_eq_two_mul_re {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] (α : Fin 3 → F) (δ : F) :
    puncturedExpSumShiftedQuadPoly 3 F 2 α δ = 2 * ((expSumShiftedQuadPoly 3 F 2 α δ).re : ℂ) := by
  rw [puncturedExpSumShiftedQuadPoly_def, show (Finset.univ.erase (0 : ZMod 3)) = {1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : (fun i ↦ algebraMap (ZMod 3) F 1 * α i) = α := by ext i; simp
  have hd1 : algebraMap (ZMod 3) F 1 * δ = δ := by simp
  have hconj : expSumShiftedQuadPoly 3 F 2 (fun i ↦ algebraMap (ZMod 3) F 2 * α i)
      (algebraMap (ZMod 3) F 2 * δ) = star (expSumShiftedQuadPoly 3 F 2 α δ) := by
    rw [show (2 : ZMod 3) = -1 by decide, expSumShiftedQuadPoly_def, expSumShiftedQuadPoly_def,
      star_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpoly : traceQuadPoly 3 2 (fun i ↦ algebraMap (ZMod 3) F (-1) * α i) x +
        algebraMap (ZMod 3) F (-1) * δ * x = -(traceQuadPoly 3 2 α x + δ * x) := by
      simp only [traceQuadPoly_def, map_neg, map_one, neg_one_mul]
      have hterm (i : Fin 3) : -(α i) * x ^ (3 ^ (i : ℕ) + 1) = -(α i * x ^ (3 ^ (i : ℕ) + 1)) :=
        neg_mul _ _
      simp_rw [hterm]; rw [Finset.sum_neg_distrib]; ring
    rw [hpoly, map_neg, AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
    exact Complex.inv_eq_conj (Circle.norm_coe _)
  rw [h1, hd1, hconj, RCLike.star_def, Complex.add_conj]; push_cast; ring

private lemma puncturedExpSumShiftedQuadPoly_zero_left {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod 3) F) {δ : F} (hδ : δ ≠ 0) :
    puncturedExpSumShiftedQuadPoly 3 F 2 0 δ = 0 := by
  have hA : traceShiftVec 3 b δ ≠ 0 := fun h0 ↦ hδ <| (traceShiftVec_bijective b).1 <| by
    rw [h0]; ext i; simp [traceShiftVec_def]
  refine r0022_quadPoly_unsolvable (by decide) b 2 0 δ ?_
  rintro ⟨Y, hY⟩
  rw [FiniteField.traceQuadMatrix_zero, zero_mulVec, smul_zero, zero_add] at hY
  exact hA hY

private lemma codeC2PuncturedVal_eq_offset {m : ℕ} (hm4 : m % 4 = 1) (k : Fin 11) :
    codeC2PuncturedVal m k = -3 * codeC2Offset k * (3 : ℤ) ^ ((m - 1) / 2) := by
  have h1Z : (3 : ℤ) ^ ((m + 1) / 2) = 3 * (3 : ℤ) ^ ((m - 1) / 2) := by
    rw [show (m + 1) / 2 = (m - 1) / 2 + 1 by omega, pow_succ']
  have h3Z : (3 : ℤ) ^ ((m + 3) / 2) = 9 * (3 : ℤ) ^ ((m - 1) / 2) := by
    rw [show (m + 3) / 2 = (m - 1) / 2 + 2 by omega, pow_add, show (3 : ℤ) ^ 2 = 9 by decide,
      mul_comm]
  have h5Z : (3 : ℤ) ^ ((m + 5) / 2) = 27 * (3 : ℤ) ^ ((m - 1) / 2) := by
    rw [show (m + 5) / 2 = (m - 1) / 2 + 3 by omega, pow_add, show (3 : ℤ) ^ 3 = 27 by decide,
      mul_comm]
  fin_cases k <;> simp only [codeC2PuncturedVal, codeC2Offset, h1Z, h3Z, h5Z] <;> ring

private lemma codeC2Weight_and_val_offset {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (k : Fin 11) :
    let u : ℤ := (3 : ℤ) ^ ((m - 1) / 2)
    (codeC2Weight m k : ℤ) = 2 * (3 : ℤ) ^ (m - 1) + codeC2Offset k * u ∧
    codeC2PuncturedVal m k = -3 * codeC2Offset k * u := by
  have hu_ge : 9 ≤ 3 ^ ((m - 1) / 2) :=
    (show 9 = 3 ^ 2 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hm1_pow : 3 ^ (m - 1) = 3 ^ ((m - 1) / 2) * 3 ^ ((m - 1) / 2) := by
    rw [← pow_add, show (m - 1) / 2 + (m - 1) / 2 = m - 1 by omega]
  have hp1 : 3 ^ ((m + 1) / 2) = 3 * 3 ^ ((m - 1) / 2) := by
    rw [show (m + 1) / 2 = (m - 1) / 2 + 1 by omega, pow_succ']
  have hp3 : 3 ^ ((m + 3) / 2) = 9 * 3 ^ ((m - 1) / 2) := by
    rw [show (m + 3) / 2 = (m - 1) / 2 + 2 by omega, pow_add, show 3 ^ 2 = 9 by decide, mul_comm]
  have hsub (c : ℕ) (hc : c ≤ 9) : c * 3 ^ ((m - 1) / 2) ≤ 2 * 3 ^ (m - 1) := by
    rw [hm1_pow]; generalize 3 ^ ((m - 1) / 2) = u at hu_ge ⊢; nlinarith
  have hsub6 : 2 * (3 * 3 ^ ((m - 1) / 2)) ≤ 2 * 3 ^ (m - 1) := by
    rw [← mul_assoc]; exact hsub 6 (by decide)
  dsimp only
  refine ⟨?_, codeC2PuncturedVal_eq_offset hm4 k⟩
  fin_cases k <;> simp only [codeC2Weight, codeC2Offset, hp1, hp3]
  · push_cast; ring
  · push_cast; ring
  · rw [Nat.cast_sub (by simpa using hsub 1 (by decide))]; push_cast; ring
  · rw [Nat.cast_sub (hsub 3 (by decide))]; push_cast; ring
  · push_cast; ring
  · rw [Nat.cast_sub (hsub 2 (by decide))]; push_cast; ring
  · push_cast; ring
  · rw [Nat.cast_sub hsub6]; push_cast; ring
  · push_cast; ring
  · push_cast; ring
  · rw [Nat.cast_sub (hsub 9 (by decide))]; push_cast; ring

/-- All 11 weights `codeC2Weight m k` are strictly positive when `1 < m` and `m % 4 = 1`. -/
theorem c022_codeC2Weight_pos {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (k : Fin 11) :
    0 < codeC2Weight m k := by
  have h := (codeC2Weight_and_val_offset hm1 hm4 k).1
  have hu_ge : (9 : ℤ) ≤ (3 : ℤ) ^ ((m - 1) / 2) := by
    exact_mod_cast (show 9 = 3 ^ 2 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hm1_pow : (3 : ℤ) ^ (m - 1) = (3 : ℤ) ^ ((m - 1) / 2) * (3 : ℤ) ^ ((m - 1) / 2) := by
    rw [← pow_add, show (m - 1) / 2 + (m - 1) / 2 = m - 1 by omega]
  have hlo : -9 ≤ codeC2Offset k := by fin_cases k <;> decide
  have hposZ : (0 : ℤ) < (codeC2Weight m k : ℤ) := by
    rw [h, hm1_pow]; generalize (3 : ℤ) ^ ((m - 1) / 2) = u at hu_ge ⊢; nlinarith
  exact Nat.cast_pos.mp hposZ

/-- The 11 weights `codeC2Weight m k` (`k : Fin 11`) are pairwise distinct when `1 < m` and
`m % 4 = 1`. -/
theorem c022_codeC2Weight_injective {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) :
    Function.Injective (codeC2Weight m) := fun k₁ k₂ hk ↦ by
  have h1 := (codeC2Weight_and_val_offset hm1 hm4 k₁).1
  have h2 := (codeC2Weight_and_val_offset hm1 hm4 k₂).1
  have hcast : (codeC2Weight m k₁ : ℤ) = (codeC2Weight m k₂ : ℤ) := congrArg Nat.cast hk
  have hu : (3 : ℤ) ^ ((m - 1) / 2) ≠ 0 := pow_ne_zero _ (by decide)
  exact codeC2Offset_injective (mul_right_cancel₀ hu (by linarith))

private lemma three_mul_codeC2Weight_eq {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (k : Fin 11) :
    3 * (codeC2Weight m k : ℤ) = 6 * (3 : ℤ) ^ (m - 1) - codeC2PuncturedVal m k := by
  obtain ⟨hw, hv⟩ := codeC2Weight_and_val_offset hm1 hm4 k; linarith

/-- The 11 integers `codeC2PuncturedVal m k` are pairwise distinct for every `m % 4 = 1`. -/
theorem c022_codeC2PuncturedVal_injective {m : ℕ} (hm4 : m % 4 = 1) :
    Function.Injective (codeC2PuncturedVal m) := fun k₁ k₂ hk ↦ by
  rw [codeC2PuncturedVal_eq_offset hm4 k₁, codeC2PuncturedVal_eq_offset hm4 k₂] at hk
  have hu : (3 : ℤ) ^ ((m - 1) / 2) ≠ 0 := pow_ne_zero _ (by decide)
  have hmul : -3 * codeC2Offset k₁ = -3 * codeC2Offset k₂ := mul_right_cancel₀ hu hk
  exact codeC2Offset_injective (by linarith)

private lemma two_mul_re_stdAddChar_mul_expSumTripleVal {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {m : ℕ} (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (ε : ℤ) (j : ℕ) (c : ZMod 3) :
    2 * ((ZMod.stdAddChar c * expSumTripleVal 3 F ε j).re : ℂ) =
      if Even j then
        if c = 0 then 0
        else if c = 1 then -((ε : ℂ) * (3 : ℂ) ^ ((m + j + 1) / 2))
        else (ε : ℂ) * (3 : ℂ) ^ ((m + j + 1) / 2)
      else
        if c = 0 then 2 * (ε : ℂ) * (3 : ℂ) ^ ((m + j) / 2)
        else -((ε : ℂ) * (3 : ℂ) ^ ((m + j) / 2)) := by
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  have hfin : Module.finrank (ZMod 3) F = m := finrank_zmod_three_eq_of_card hF
  obtain ⟨hr1, hi1, hr2, hi2⟩ := stdAddChar_zmod_three_re_im
  rcases Nat.even_or_odd j with hj | hj
  · have hmj_eq : m + j = 2 * ((m + j - 1) / 2) + 1 := by
      obtain ⟨t, ht⟩ := hm_odd.add_even hj; omega
    have hrpow : (3 : ℝ) ^ (((m : ℝ) + (j : ℝ)) / 2) =
        Real.sqrt 3 * (3 : ℝ) ^ ((m + j - 1) / 2) := by
      have hexp : ((m : ℝ) + (j : ℝ)) / 2 = (((m + j - 1) / 2 : ℕ) : ℝ) + 1 / 2 := by
        have : (m : ℝ) + (j : ℝ) = ((2 * ((m + j - 1) / 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hmj_eq
        rw [this]; push_cast; ring
      rw [hexp, Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_comm]
    let r : ℝ := (ε : ℝ) * Real.sqrt 3 * (3 : ℝ) ^ ((m + j - 1) / 2)
    have hS : expSumTripleVal 3 F ε j = Complex.I * (r : ℂ) := by
      rw [expSumTripleVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h, hfin,
        show ((3 : ℕ) : ℝ) = 3 by norm_num, hrpow]; dsimp only [r]; push_cast; ring
    have hre_I (w : ℂ) : (w * (Complex.I * (r : ℂ))).re = -w.im * r := by
      simp [Complex.mul_re, Complex.mul_im]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, hS, hre_I,
      show (m + j + 1) / 2 = (m + j - 1) / 2 + 1 by omega, pow_succ']
    rcases zmod_three_cases c with rfl | rfl | rfl
    · simp [AddChar.map_zero_eq_one]
    · simp only [one_ne_zero, ↓reduceIte, hi1]; dsimp only [r]
      have : -(Real.sqrt 3 / 2) * ((ε : ℝ) * Real.sqrt 3 * (3 : ℝ) ^ ((m + j - 1) / 2)) =
          -(3 * (ε : ℝ) * (3 : ℝ) ^ ((m + j - 1) / 2)) / 2 := by
        linear_combination -(ε : ℝ) * (3 : ℝ) ^ ((m + j - 1) / 2) * hsq3 / 2
      rw [this]; push_cast; ring
    · simp only [(by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1), ↓reduceIte, hi2]
      dsimp only [r]
      have : -(-(Real.sqrt 3 / 2)) * ((ε : ℝ) * Real.sqrt 3 * (3 : ℝ) ^ ((m + j - 1) / 2)) =
          (3 * (ε : ℝ) * (3 : ℝ) ^ ((m + j - 1) / 2)) / 2 := by
        linear_combination (ε : ℝ) * (3 : ℝ) ^ ((m + j - 1) / 2) * hsq3 / 2
      rw [this]; push_cast; ring
  · have hnot_ev : ¬ Even j := Nat.not_even_iff_odd.mpr hj
    let r : ℝ := (ε : ℝ) * (3 : ℝ) ^ ((m + j) / 2)
    have hS : expSumTripleVal 3 F ε j = (r : ℂ) := by
      rw [expSumTripleVal_odd_eq hF ε hj]; dsimp only [r]; push_cast; rfl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_ev, hS]
    have hre_R (w : ℂ) : (w * (r : ℂ)).re = w.re * r := by simp [Complex.mul_re]
    rw [hre_R]
    rcases zmod_three_cases c with rfl | rfl | rfl
    · simp [AddChar.map_zero_eq_one, r]; ring
    · simp only [one_ne_zero, ↓reduceIte, hr1]; dsimp only [r]; push_cast; ring
    · simp only [(by decide : (2 : ZMod 3) ≠ 0), ↓reduceIte, hr2]; dsimp only [r]; push_cast; ring

/-- Class index `k : Fin 11` of `2 * Re(ζ_3^c * S)` corresponding to a shifted-sum triple
`(j, bδ, c)` (`bδ = true` for `diagQuadChar = 1`, `false` for `diagQuadChar = -1`). -/
private def tab02CellToRow : Fin 5 → Bool → ZMod 3 → Fin 11
  | 0, true, 0 => 0 | 0, true, 1 => 1 | 0, true, 2 => 2
  | 0, false, 0 => 0 | 0, false, 1 => 2 | 0, false, 2 => 1
  | 1, true, 0 => 5 | 1, true, 1 => 1 | 1, true, 2 => 1
  | 1, false, 0 => 6 | 1, false, 1 => 2 | 1, false, 2 => 2
  | 2, true, 0 => 0 | 2, true, 1 => 3 | 2, true, 2 => 4
  | 2, false, 0 => 0 | 2, false, 1 => 4 | 2, false, 2 => 3
  | 3, true, 0 => 8 | 3, true, 1 => 3 | 3, true, 2 => 3
  | 3, false, 0 => 7 | 3, false, 1 => 4 | 3, false, 2 => 4
  | 4, true, 0 => 0 | 4, true, 1 => 9 | 4, true, 2 => 10
  | 4, false, 0 => 0 | 4, false, 1 => 10 | 4, false, 2 => 9

private lemma two_mul_re_eq_codeC2PuncturedVal {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {m : ℕ} (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (j : Fin 5) (bδ : Bool) (c : ZMod 3) :
    let δ : ℤ := if bδ then 1 else -1
    2 * ((ZMod.stdAddChar c * expSumTripleVal 3 F (tab01Sign j.1 δ) j.1).re : ℂ) =
      (codeC2PuncturedVal m (tab02CellToRow j bδ c) : ℂ) := by
  intro δ
  rw [two_mul_re_stdAddChar_mul_expSumTripleVal hm4 hF]
  have hm2 : (m + 2 + 1) / 2 = (m + 3) / 2 := by omega
  have hm4' : (m + 4 + 1) / 2 = (m + 5) / 2 := by omega
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  fin_cases j <;> cases bδ <;> rcases zmod_three_cases c with rfl | rfl | rfl <;>
    simp [δ, tab01Sign_def, tab02CellToRow, codeC2PuncturedVal, hm2, hm4', h20, h21,
      (by decide : Even 0), (by decide : ¬ Even 1), (by decide : Even 2), (by decide : ¬ Even 3),
      (by decide : Even 4)]

private lemma c022_sum_cells_eq_multiplicity_rat {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {m : ℕ} (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m) (k : Fin 11) :
    (if k = 0 then (3 : ℚ) ^ (m : ℤ) - 1 else 0) +
      (if k = 0 then
          ((nExpSum 3 F 1 1 + nExpSum 3 F (-1) 1 : ℕ) : ℚ) *
              ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 1)) +
            2 * (nExpSumEven 3 F 2 : ℚ) * ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 2)) +
            ((nExpSum 3 F (-1) 3 + nExpSum 3 F 1 3 : ℕ) : ℚ) *
              ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 3)) +
            2 * (nExpSumEven 3 F 4 : ℚ) * ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 4))
        else 0) +
      ∑ j : Fin 5, ∑ bδ : Bool, ∑ c : ZMod 3,
        (if tab02CellToRow j bδ c = k then
          (nExpSum 3 F (tab01Sign j.1 (if bδ then 1 else -1)) j.1 : ℚ) *
            tab02CountShiftQ m j.1 (if bδ then 1 else -1) c
        else 0) =
      codeC2MultiplicityQ F m k := by
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  have hsym0 := (nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 0)).symm
  have hsym2 := (nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 2)).symm
  have hsym4 := (nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 4)).symm
  have hp_m2 : (3 : ℚ) ^ ((m : ℤ) - 2) = 3 * (3 : ℚ) ^ ((m : ℤ) - 3) := by
    rw [show (m : ℤ) - 2 = ((m : ℤ) - 3) + 1 by ring, zpow_add_one₀ (by norm_num), mul_comm]
  have hp_m4 : (3 : ℚ) ^ ((m : ℤ) - 4) = 3 * (3 : ℚ) ^ ((m : ℤ) - 5) := by
    rw [show (m : ℤ) - 4 = ((m : ℤ) - 5) + 1 by ring, zpow_add_one₀ (by norm_num), mul_comm]
  rcases tab02CountShiftQ_explicit hm4 with ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b⟩
  rw [Fin.sum_univ_five]
  simp only [Fintype.sum_bool, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))), Finset.sum_singleton]
  fin_cases k
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h0a.1, h0b.1, h2a.1, h2b.1, h4a.1,
      h4b.1, hsym0, hsym2, hsym4, ← nExpSumEven_def, hp_m2, hp_m4]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h0a.2.1, h0b.2.2, h1a.2.1, h1a.2.2,
      hsym0, ← nExpSumEven_def]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h0a.2.2, h0b.2.1, h1b.2.1, h1b.2.2,
      hsym0, ← nExpSumEven_def]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h2a.2.1, h2b.2.2, h3a.2.1, h3a.2.2,
      hsym2, ← nExpSumEven_def]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h2a.2.2, h2b.2.1, h3b.2.1, h3b.2.2,
      hsym2, ← nExpSumEven_def]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h1a.1]
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h1b.1]
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h3b.1]
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h3a.1]
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h4a.2.1, h4b.2.2, hsym4,
      ← nExpSumEven_def]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2MultiplicityQ, h4a.2.2, h4b.2.1, hsym4,
      ← nExpSumEven_def]; ring

private lemma c022_sum_cells_eq_multiplicity {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m) (k : Fin 11) :
    ((if k = 0 then 3 ^ m - 1 else 0 : ℕ) : ℤ) +
      ((if k = 0 then
          (nExpSum 3 F 1 1 + nExpSum 3 F (-1) 1) * (3 ^ m - 3 ^ (m - 1)) +
            2 * nExpSumEven 3 F 2 * (3 ^ m - 3 ^ (m - 2)) +
            (nExpSum 3 F (-1) 3 + nExpSum 3 F 1 3) * (3 ^ m - 3 ^ (m - 3)) +
            2 * nExpSumEven 3 F 4 * (3 ^ m - 3 ^ (m - 4))
        else 0 : ℕ) : ℤ) +
      ∑ j : Fin 5, ∑ bδ : Bool, ∑ c : ZMod 3,
        (if tab02CellToRow j bδ c = k then
          (nExpSum 3 F (tab01Sign j.1 (if bδ then 1 else -1)) j.1 : ℤ) *
            tab02CountShift m j.1 (if bδ then 1 else -1) c
        else 0) =
      (codeC2Multiplicity F m k : ℤ) := by
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  have hsym0 := (nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 0)).symm
  have hsym2 := (nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 2)).symm
  have hsym4 := (nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 4)).symm
  have h1m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hle_m1 : 3 ^ (m - 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hle_m2 : 3 ^ (m - 2) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hle_m3 : 3 ^ (m - 3) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hle_m4 : 3 ^ (m - 4) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hle_2m3 : 2 * 3 ^ (m - 3) ≤ 3 ^ m := by
    have : 3 * 3 ^ (m - 3) ≤ 3 ^ m := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hle_2m5 : 2 * 3 ^ (m - 5) ≤ 3 ^ m := by
    have : 3 * 3 ^ (m - 5) ≤ 3 ^ m := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hle_hm1 : 3 ^ ((m - 1) / 2) ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle_hm3_2 : 3 ^ ((m - 3) / 2) ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle_2hm3_2 : 2 * 3 ^ ((m - 3) / 2) ≤ 3 ^ (m - 2) := by
    have : 3 * 3 ^ ((m - 3) / 2) ≤ 3 ^ (m - 2) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hle_hm3_3 : 3 ^ ((m - 3) / 2) ≤ 3 ^ (m - 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle_hm5_4 : 3 ^ ((m - 5) / 2) ≤ 3 ^ (m - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle_2hm5_4 : 2 * 3 ^ ((m - 5) / 2) ≤ 3 ^ (m - 4) := by
    have : 3 * 3 ^ ((m - 5) / 2) ≤ 3 ^ (m - 4) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hle_hm5_5 : 3 ^ ((m - 5) / 2) ≤ 3 ^ (m - 5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp_m2 : (3 : ℤ) ^ (m - 2) = 3 * (3 : ℤ) ^ (m - 3) := by
    rw [show m - 2 = (m - 3) + 1 by omega, pow_succ']
  have hp_m4 : (3 : ℤ) ^ (m - 4) = 3 * (3 : ℤ) ^ (m - 5) := by
    rw [show m - 4 = (m - 5) + 1 by omega, pow_succ']
  rcases tab02CountShift_explicit hm1 hm4 with ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b⟩
  rw [Fin.sum_univ_five]
  simp only [Fintype.sum_bool, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))), Finset.sum_singleton]
  fin_cases k
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h0a.1, h0b.1, h2a.1, h2b.1, h4a.1,
      h4b.1, hsym0, hsym2, hsym4, ← nExpSumEven_def, Nat.cast_sub h1m, Nat.cast_sub hle_m1,
      Nat.cast_sub hle_m2, Nat.cast_sub hle_m3, Nat.cast_sub hle_m4, Nat.cast_sub hle_2m3,
      Nat.cast_sub hle_2m5, hp_m2, hp_m4]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h0a.2.1, h0b.2.2, h1a.2.1, h1a.2.2,
      hsym0, ← nExpSumEven_def, Nat.cast_sub hle_hm1, Nat.cast_sub hle_hm3_2]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h0a.2.2, h0b.2.1, h1b.2.1, h1b.2.2,
      hsym0, ← nExpSumEven_def]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h2a.2.1, h2b.2.2, h3a.2.1, h3a.2.2,
      hsym2, ← nExpSumEven_def]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h2a.2.2, h2b.2.1, h3b.2.1, h3b.2.2,
      hsym2, ← nExpSumEven_def, Nat.cast_sub hle_hm3_3, Nat.cast_sub hle_hm5_4]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h1a.1]
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h1b.1, Nat.cast_sub hle_2hm3_2]
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h3b.1]
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h3a.1, Nat.cast_sub hle_2hm5_4]
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h4a.2.1, h4b.2.2, hsym4,
      ← nExpSumEven_def, Nat.cast_sub hle_hm5_5]; ring
  · simp [tab02CellToRow, tab01Sign_def, codeC2Multiplicity, h4a.2.2, h4b.2.1, hsym4,
      ← nExpSumEven_def]; ring

private lemma c022_cell_trichotomy {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm4 : m % 4 = 1) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m)
    (b : Module.Basis (Fin m) (ZMod 3) F) (p : (Fin 3 → F) × F) (hp : p ≠ (0, 0)) :
    (p.1 = 0 ∧ p.2 ≠ 0 ∧ puncturedExpSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0) ∨
    (p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0 ∧
      puncturedExpSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0) ∨
    (∃ j : Fin 5, ∃ bδ : Bool, ∃ c : ZMod 3,
      p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 =
        ZMod.stdAddChar c * expSumTripleVal 3 F (tab01Sign j.1 (if bδ then 1 else -1)) j.1 ∧
      puncturedExpSumShiftedQuadPoly 3 F 2 p.1 p.2 =
        (codeC2PuncturedVal m (tab02CellToRow j bδ c) : ℂ)) := by
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  by_cases hp1 : p.1 = 0
  · left
    have hp2 : p.2 ≠ 0 := fun h2 ↦ hp (Prod.ext hp1 h2)
    exact ⟨hp1, hp2, hp1 ▸ puncturedExpSumShiftedQuadPoly_zero_left b hp2⟩
  · by_cases hS' : expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0
    · right; left
      exact ⟨hp1, hS', by rw [puncturedExpSumShiftedQuadPoly_three_eq_two_mul_re, hS']; simp⟩
    · right; right
      obtain ⟨ε, hε, jn, hjn, hmem⟩ :=
        mem_expSumTriplesSet_of_ne_zero (p := 3) (by decide) hm_odd hm3 hF hp1
      let j : Fin 5 := ⟨jn, by simp only [Finset.mem_insert, Finset.mem_singleton] at hjn; omega⟩
      let δ : ℤ := tab01Sign jn ε
      have hδ : δ = 1 ∨ δ = -1 :=
        tab01Sign_mem (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hε)
      let bδ : Bool := decide (δ = 1)
      have hsign : tab01Sign j.1 (if bδ then 1 else -1) = ε := by
        rw [show (if bδ then (1 : ℤ) else -1) = δ by rcases hδ with h1 | h1 <;> simp [bδ, h1]]
        exact tab01Sign_involutive jn ε
      have hH := FiniteField.traceQuadMatrix_isSymm 3 2 p.1 b
      have hsol : ∃ Y : Fin m → ZMod 3,
          (2 : ZMod 3) • (FiniteField.traceQuadMatrix 3 2 p.1 b *ᵥ Y) +
            traceShiftVec 3 b p.2 = 0 := by
        by_contra hnsol
        exact hS' (by rw [expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 p.1 p.2 b]
                      exact fl002_part_ii_unsolvable (by decide) hH hnsol)
      obtain ⟨Y, hY⟩ := hsol
      let c : ZMod 3 := (2 : ZMod 3)⁻¹ * (traceShiftVec 3 b p.2 ⬝ᵥ Y)
      have hSval : expSumShiftedQuadPoly 3 F 2 p.1 p.2 =
          ZMod.stdAddChar c * expSumTripleVal 3 F (tab01Sign j.1 (if bδ then 1 else -1)) j.1 := by
        rw [hsign, expSumShiftedQuadPoly_eq_sum_stdAddChar (by decide) 2 p.1 p.2 b,
          fl002_part_ii_solvable (by decide) hH hY,
          ← expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix (by decide) 2 p.1 b,
          (mem_expSumTriplesSet_iff.mp hmem).2]
      exact ⟨j, bδ, c, hp1, hSval, by
        rw [puncturedExpSumShiftedQuadPoly_three_eq_two_mul_re, hSval,
          two_mul_re_eq_codeC2PuncturedVal hm4 hF j bδ c]⟩

private lemma ncard_eq_card_filter_c022 {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x : α | P x}.ncard = #{x : α | P x} := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter P)]; congr 1; ext x; simp

/-- **Unconditional rational multiplicities of `R'(α, β, γ, δ)`**:
for any `m % 4 = 1`, `¬ 3 ∣ m`, and `|F| = 3 ^ m` (including `m = 1`), every pair
`(α, δ) ∈ (Fin 3 → F) × F` with `(α, δ) ≠ (0, 0)` satisfies
`puncturedExpSumShiftedQuadPoly 3 F 2 α δ = codeC2PuncturedVal m k` for a unique `k : Fin 11`,
and its multiplicity equals `codeC2MultiplicityQ F m k` in `ℚ`. -/
theorem c022_puncturedExpSum_card_rat {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hm4 : m % 4 = 1) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    (∀ p : (Fin 3 → F) × F, p ≠ (0, 0) →
      ∃ k : Fin 11, puncturedExpSumShiftedQuadPoly 3 F 2 p.1 p.2 = (codeC2PuncturedVal m k : ℂ)) ∧
    (∀ k : Fin 11,
      ({p : (Fin 3 → F) × F | p ≠ (0, 0) ∧
        puncturedExpSumShiftedQuadPoly 3 F 2 p.1 p.2 = (codeC2PuncturedVal m k : ℂ)}.ncard : ℚ) =
        codeC2MultiplicityQ F m k) := by
  classical
  let b : Module.Basis (Fin m) (ZMod 3) F :=
    Module.finBasisOfFinrankEq (ZMod 3) F (finrank_zmod_three_eq_of_card hF)
  refine ⟨fun p hp ↦ ?_, fun k ↦ ?_⟩
  · rcases c022_cell_trichotomy hm4 hm3 hF b p hp with
        ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨j, bδ, c, _, _, hk⟩
    · exact ⟨0, by simpa [codeC2PuncturedVal] using h0⟩
    · exact ⟨0, by simpa [codeC2PuncturedVal] using h0⟩
    · exact ⟨tab02CellToRow j bδ c, hk⟩
  · rw [ncard_eq_card_filter_c022]
    let S0 : Finset ((Fin 3 → F) × F) :=
      Finset.univ.filter fun p ↦ p.1 = 0 ∧ p.2 ≠ 0 ∧ (0 : ℂ) = (codeC2PuncturedVal m k : ℂ)
    let S1 : Finset ((Fin 3 → F) × F) :=
      Finset.univ.filter fun p ↦ p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0 ∧
        (0 : ℂ) = (codeC2PuncturedVal m k : ℂ)
    let Scell (t : Fin 5 × Bool × ZMod 3) : Finset ((Fin 3 → F) × F) :=
      if tab02CellToRow t.1 t.2.1 t.2.2 = k then
        Finset.univ.filter fun p ↦ p.1 ≠ 0 ∧
          expSumShiftedQuadPoly 3 F 2 p.1 p.2 = ZMod.stdAddChar t.2.2 *
            expSumTripleVal 3 F (tab01Sign t.1.1 (if t.2.1 then 1 else -1)) t.1.1
      else ∅
    let T : Finset ((Fin 3 → F) × F) :=
      Finset.univ.filter fun p ↦ p ≠ (0, 0) ∧
        puncturedExpSumShiftedQuadPoly 3 F 2 p.1 p.2 = (codeC2PuncturedVal m k : ℂ)
    have hinj_val : Function.Injective (fun k' : Fin 11 ↦ (codeC2PuncturedVal m k' : ℂ)) :=
      fun k₁ k₂ h ↦ c022_codeC2PuncturedVal_injective hm4 (Int.cast_injective h)
    have hT_eq : T = (S0 ∪ S1) ∪ Finset.univ.biUnion Scell := by
      ext p
      simp only [T, S0, S1, Scell, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      constructor
      · rintro ⟨hp, hR⟩
        rcases c022_cell_trichotomy hm4 hm3 hF b p hp with
            ⟨hp1, hp2, h0⟩ | ⟨hp1, hS0, h0⟩ | ⟨j, bδ, c, hp1, hSc, hRc⟩
        · exact Or.inl (Or.inl ⟨hp1, hp2, h0.symm.trans hR⟩)
        · exact Or.inl (Or.inr ⟨hp1, hS0, h0.symm.trans hR⟩)
        · refine Or.inr ⟨(j, bδ, c), ?_⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hinj_val (hRc.symm.trans hR)) h]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hSc⟩
      · rintro ((⟨hp1, hp2, h0⟩ | ⟨hp1, hS0, h0⟩) | ⟨⟨j, bδ, c⟩, hmem⟩)
        · exact ⟨fun h ↦ hp2 (congrArg Prod.snd h), by
            rw [hp1, puncturedExpSumShiftedQuadPoly_zero_left b hp2, h0]⟩
        · exact ⟨fun h ↦ hp1 (congrArg Prod.fst h), by
            rw [puncturedExpSumShiftedQuadPoly_three_eq_two_mul_re, hS0]; simpa using h0⟩
        · by_cases hrow : tab02CellToRow j bδ c = k
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrow h, Finset.mem_filter] at hmem
            exact ⟨fun h ↦ hmem.2.1 (congrArg Prod.fst h), by
              rw [puncturedExpSumShiftedQuadPoly_three_eq_two_mul_re, hmem.2.2,
                two_mul_re_eq_codeC2PuncturedVal hm4 hF j bδ c, hrow]⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrow] at hmem
            exact absurd hmem (Finset.notMem_empty _)
    have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p hp0 hp1 ↦
      (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp0).2.1
    have hdisj_outer : Disjoint (S0 ∪ S1) (Finset.univ.biUnion Scell) := by
      refine Finset.disjoint_left.mpr fun p hp01 hpcell ↦ ?_
      obtain ⟨t, _, hpt⟩ := Finset.mem_biUnion.mp hpcell
      dsimp only [Scell] at hpt
      by_cases hrow : tab02CellToRow t.1 t.2.1 t.2.2 = k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrow h, Finset.mem_filter] at hpt
        rcases Finset.mem_union.mp hp01 with hp0 | hp1
        · exact hpt.2.1 (Finset.mem_filter.mp hp0).2.1
        · exact mul_ne_zero (by rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _)
            (expSumTripleVal_ne_zero (tab01Sign_mem (by cases t.2.1 <;> simp)) t.1.1)
            (hpt.2.2.symm.trans (Finset.mem_filter.mp hp1).2.2.1)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrow] at hpt
        exact Finset.notMem_empty _ hpt
    have hdisj_cells :
        ((Finset.univ : Finset (Fin 5 × Bool × ZMod 3)) : Set _).PairwiseDisjoint Scell := by
      rintro ⟨j₁, b₁, c₁⟩ _ ⟨j₂, b₂, c₂⟩ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      dsimp only [Scell] at hp₁ hp₂
      by_cases hrow₁ : tab02CellToRow j₁ b₁ c₁ = k
      · by_cases hrow₂ : tab02CellToRow j₂ b₂ c₂ = k
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrow₁ h, Finset.mem_filter] at hp₁
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hrow₂ h, Finset.mem_filter] at hp₂
          have hδ₁ : (if b₁ then (1 : ℤ) else -1) = 1 ∨ (if b₁ then (1 : ℤ) else -1) = -1 := by
            cases b₁ <;> simp
          have hδ₂ : (if b₂ then (1 : ℤ) else -1) = 1 ∨ (if b₂ then (1 : ℤ) else -1) = -1 := by
            cases b₂ <;> simp
          obtain ⟨hc, hsign, hj_val⟩ := shifted_val_disjoint_across_blocks hm4 hF
            (tab01Sign_mem hδ₁) (tab01Sign_mem hδ₂) (hp₁.2.2.symm.trans hp₂.2.2)
          have hj_eq : j₁ = j₂ := Fin.ext hj_val; subst hj_eq hc
          have hd_eq : (if b₁ then (1 : ℤ) else -1) = (if b₂ then (1 : ℤ) else -1) := by
            simpa using congrArg (tab01Sign j₁.1) hsign
          have hb_eq : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hd_eq ⊢
          subst hb_eq; exact hne rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrow₂] at hp₂
          exact Finset.notMem_empty _ hp₂
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrow₁] at hp₁
        exact Finset.notMem_empty _ hp₁
    have hT_card : T.card = S0.card + S1.card + ∑ t : Fin 5 × Bool × ZMod 3, (Scell t).card := by
      rw [hT_eq, Finset.card_union_of_disjoint hdisj_outer,
        Finset.card_union_of_disjoint hdisj01, Finset.card_biUnion hdisj_cells]
    change (T.card : ℚ) = codeC2MultiplicityQ F m k
    rw [hT_card, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
    have hc001 := c001_tab02 hm4 hm3 hF
    have h0iff : ((0 : ℂ) = (codeC2PuncturedVal m k : ℂ)) ↔ k = 0 :=
      ⟨fun h ↦ hinj_val (by simpa [codeC2PuncturedVal] using h.symm),
       fun h ↦ by subst h; simp [codeC2PuncturedVal]⟩
    have hS0_card : (S0.card : ℚ) = if k = 0 then (3 : ℚ) ^ (m : ℤ) - 1 else 0 := by
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte]
        have hS0_eq : S0 = (Finset.univ.erase (0 : F)).image (fun δ ↦ ((0 : Fin 3 → F), δ)) := by
          ext ⟨α, δ⟩
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_erase, Prod.mk.injEq, h0iff]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨δ, ⟨h2, trivial⟩, h1.symm, rfl⟩,
            fun ⟨δ', ⟨h2, _⟩, h1, h3⟩ ↦ ⟨h1.symm, h3 ▸ h2, trivial⟩⟩
        rw [hS0_eq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hF,
          Nat.cast_sub (Nat.one_le_pow m 3 (by decide)), zpow_natCast]; push_cast; rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
        have h0c : S0.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _; rw [h0iff]; tauto
        simp [h0c]
    have hS1_card : (S1.card : ℚ) = if k = 0 then
        ((nExpSum 3 F 1 1 + nExpSum 3 F (-1) 1 : ℕ) : ℚ) *
            ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 1)) +
          2 * (nExpSumEven 3 F 2 : ℚ) * ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 2)) +
          ((nExpSum 3 F (-1) 3 + nExpSum 3 F 1 3 : ℕ) : ℚ) *
            ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 3)) +
          2 * (nExpSumEven 3 F 4 : ℚ) * ((3 : ℚ) ^ (m : ℤ) - (3 : ℚ) ^ ((m : ℤ) - 4))
        else 0 := by
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte]
        have hS1_eq : S1 = Finset.univ.filter fun p : (Fin 3 → F) × F ↦
            p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0 := by ext p; simp [S1, h0iff]
        rw [hS1_eq, ← ncard_eq_card_filter_c022]; exact hc001.1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
        have h0c : S1.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _; rw [h0iff]; tauto
        simp [h0c]
    rw [hS0_card, hS1_card]
    have hsum30 : (∑ t : Fin 5 × Bool × ZMod 3, ((Scell t).card : ℚ)) =
        ∑ j : Fin 5, ∑ bδ : Bool, ∑ c : ZMod 3,
          if tab02CellToRow j bδ c = k then
            (nExpSum 3 F (tab01Sign j.1 (if bδ then 1 else -1)) j.1 : ℚ) *
              tab02CountShiftQ m j.1 (if bδ then 1 else -1) c
          else 0 := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun bδ _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [Scell]
      by_cases hrow : tab02CellToRow j bδ c = k
      · simp only [hrow, ↓reduceIte, ← ncard_eq_card_filter_c022]
        have hjmem : j.1 ∈ ({0, 1, 2, 3, 4} : Finset ℕ) := by
          have := j.2; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hδmem : (if bδ then (1 : ℤ) else -1) ∈ ({1, -1} : Finset ℤ) := by cases bδ <;> simp
        exact hc001.2 j.1 hjmem (if bδ then 1 else -1) hδmem c
      · simp [hrow]
    rw [hsum30]
    exact c022_sum_cells_eq_multiplicity_rat hm4 hF k

/-- **Natural-number multiplicities of `R'(α, β, γ, δ)` (`1 < m`)**:
for `1 < m`, `m % 4 = 1`, `¬ 3 ∣ m`, and `|F| = 3 ^ m`, every pair `(α, δ) ∈ (Fin 3 → F) × F`
with `(α, δ) ≠ (0, 0)` satisfies
`puncturedExpSumShiftedQuadPoly 3 F 2 α δ = codeC2PuncturedVal m k` for a unique `k : Fin 11`,
and its multiplicity equals `codeC2Multiplicity F m k`. -/
theorem c022_puncturedExpSum_card {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm1 : 1 < m) (hm4 : m % 4 = 1) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    (∀ p : (Fin 3 → F) × F, p ≠ (0, 0) →
      ∃ k : Fin 11, puncturedExpSumShiftedQuadPoly 3 F 2 p.1 p.2 = (codeC2PuncturedVal m k : ℂ)) ∧
    (∀ k : Fin 11,
      {p : (Fin 3 → F) × F | p ≠ (0, 0) ∧
        puncturedExpSumShiftedQuadPoly 3 F 2 p.1 p.2 = (codeC2PuncturedVal m k : ℂ)}.ncard =
        codeC2Multiplicity F m k) := by
  classical
  refine ⟨(c022_puncturedExpSum_card_rat hm4 hm3 hF).1, fun k ↦ ?_⟩
  rw [ncard_eq_card_filter_c022]
  let S0 : Finset ((Fin 3 → F) × F) :=
    Finset.univ.filter fun p ↦ p.1 = 0 ∧ p.2 ≠ 0 ∧ (0 : ℂ) = (codeC2PuncturedVal m k : ℂ)
  let S1 : Finset ((Fin 3 → F) × F) :=
    Finset.univ.filter fun p ↦ p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0 ∧
      (0 : ℂ) = (codeC2PuncturedVal m k : ℂ)
  let Scell (t : Fin 5 × Bool × ZMod 3) : Finset ((Fin 3 → F) × F) :=
    if tab02CellToRow t.1 t.2.1 t.2.2 = k then
      Finset.univ.filter fun p ↦ p.1 ≠ 0 ∧
        expSumShiftedQuadPoly 3 F 2 p.1 p.2 = ZMod.stdAddChar t.2.2 *
          expSumTripleVal 3 F (tab01Sign t.1.1 (if t.2.1 then 1 else -1)) t.1.1
    else ∅
  let T : Finset ((Fin 3 → F) × F) :=
    Finset.univ.filter fun p ↦ p ≠ (0, 0) ∧
      puncturedExpSumShiftedQuadPoly 3 F 2 p.1 p.2 = (codeC2PuncturedVal m k : ℂ)
  let b : Module.Basis (Fin m) (ZMod 3) F :=
    Module.finBasisOfFinrankEq (ZMod 3) F (finrank_zmod_three_eq_of_card hF)
  have hinj_val : Function.Injective (fun k' : Fin 11 ↦ (codeC2PuncturedVal m k' : ℂ)) :=
    fun k₁ k₂ h ↦ c022_codeC2PuncturedVal_injective hm4 (Int.cast_injective h)
  have hT_eq : T = (S0 ∪ S1) ∪ Finset.univ.biUnion Scell := by
    ext p
    simp only [T, S0, S1, Scell, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨hp, hR⟩
      rcases c022_cell_trichotomy hm4 hm3 hF b p hp with
          ⟨hp1, hp2, h0⟩ | ⟨hp1, hS0, h0⟩ | ⟨j, bδ, c, hp1, hSc, hRc⟩
      · exact Or.inl (Or.inl ⟨hp1, hp2, h0.symm.trans hR⟩)
      · exact Or.inl (Or.inr ⟨hp1, hS0, h0.symm.trans hR⟩)
      · refine Or.inr ⟨(j, bδ, c), ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hinj_val (hRc.symm.trans hR)) h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hSc⟩
    · rintro ((⟨hp1, hp2, h0⟩ | ⟨hp1, hS0, h0⟩) | ⟨⟨j, bδ, c⟩, hmem⟩)
      · exact ⟨fun h ↦ hp2 (congrArg Prod.snd h), by
          rw [hp1, puncturedExpSumShiftedQuadPoly_zero_left b hp2, h0]⟩
      · exact ⟨fun h ↦ hp1 (congrArg Prod.fst h), by
          rw [puncturedExpSumShiftedQuadPoly_three_eq_two_mul_re, hS0]; simpa using h0⟩
      · by_cases hrow : tab02CellToRow j bδ c = k
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrow h, Finset.mem_filter] at hmem
          exact ⟨fun h ↦ hmem.2.1 (congrArg Prod.fst h), by
            rw [puncturedExpSumShiftedQuadPoly_three_eq_two_mul_re, hmem.2.2,
              two_mul_re_eq_codeC2PuncturedVal hm4 hF j bδ c, hrow]⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrow] at hmem
          exact absurd hmem (Finset.notMem_empty _)
  have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p hp0 hp1 ↦
    (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp0).2.1
  have hdisj_outer : Disjoint (S0 ∪ S1) (Finset.univ.biUnion Scell) := by
    refine Finset.disjoint_left.mpr fun p hp01 hpcell ↦ ?_
    obtain ⟨t, _, hpt⟩ := Finset.mem_biUnion.mp hpcell
    dsimp only [Scell] at hpt
    by_cases hrow : tab02CellToRow t.1 t.2.1 t.2.2 = k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrow h, Finset.mem_filter] at hpt
      rcases Finset.mem_union.mp hp01 with hp0 | hp1
      · exact hpt.2.1 (Finset.mem_filter.mp hp0).2.1
      · exact mul_ne_zero (by rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _)
          (expSumTripleVal_ne_zero (tab01Sign_mem (by cases t.2.1 <;> simp)) t.1.1)
          (hpt.2.2.symm.trans (Finset.mem_filter.mp hp1).2.2.1)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrow] at hpt
      exact Finset.notMem_empty _ hpt
  have hdisj_cells :
      ((Finset.univ : Finset (Fin 5 × Bool × ZMod 3)) : Set _).PairwiseDisjoint Scell := by
    rintro ⟨j₁, b₁, c₁⟩ _ ⟨j₂, b₂, c₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    dsimp only [Scell] at hp₁ hp₂
    by_cases hrow₁ : tab02CellToRow j₁ b₁ c₁ = k
    · by_cases hrow₂ : tab02CellToRow j₂ b₂ c₂ = k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrow₁ h, Finset.mem_filter] at hp₁
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrow₂ h, Finset.mem_filter] at hp₂
        have hδ₁ : (if b₁ then (1 : ℤ) else -1) = 1 ∨ (if b₁ then (1 : ℤ) else -1) = -1 := by
          cases b₁ <;> simp
        have hδ₂ : (if b₂ then (1 : ℤ) else -1) = 1 ∨ (if b₂ then (1 : ℤ) else -1) = -1 := by
          cases b₂ <;> simp
        obtain ⟨hc, hsign, hj_val⟩ := shifted_val_disjoint_across_blocks hm4 hF
          (tab01Sign_mem hδ₁) (tab01Sign_mem hδ₂) (hp₁.2.2.symm.trans hp₂.2.2)
        have hj_eq : j₁ = j₂ := Fin.ext hj_val; subst hj_eq hc
        have hd_eq : (if b₁ then (1 : ℤ) else -1) = (if b₂ then (1 : ℤ) else -1) := by
          simpa using congrArg (tab01Sign j₁.1) hsign
        have hb_eq : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hd_eq ⊢
        subst hb_eq; exact hne rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrow₂] at hp₂
        exact Finset.notMem_empty _ hp₂
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrow₁] at hp₁
      exact Finset.notMem_empty _ hp₁
  have hT_card : T.card = S0.card + S1.card + ∑ t : Fin 5 × Bool × ZMod 3, (Scell t).card := by
    rw [hT_eq, Finset.card_union_of_disjoint hdisj_outer,
      Finset.card_union_of_disjoint hdisj01, Finset.card_biUnion hdisj_cells]
  change T.card = codeC2Multiplicity F m k
  rw [hT_card]
  have hc001 := c001_tab02_nat hm1 hm4 hm3 hF
  have h0iff : ((0 : ℂ) = (codeC2PuncturedVal m k : ℂ)) ↔ k = 0 :=
    ⟨fun h ↦ hinj_val (by simpa [codeC2PuncturedVal] using h.symm),
     fun h ↦ by subst h; simp [codeC2PuncturedVal]⟩
  have hS0_card : S0.card = if k = 0 then 3 ^ m - 1 else 0 := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]
      have hS0_eq : S0 = (Finset.univ.erase (0 : F)).image (fun δ ↦ ((0 : Fin 3 → F), δ)) := by
        ext ⟨α, δ⟩
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq, h0iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨δ, ⟨h2, trivial⟩, h1.symm, rfl⟩,
          fun ⟨δ', ⟨h2, _⟩, h1, h3⟩ ↦ ⟨h1.symm, h3 ▸ h2, trivial⟩⟩
      rw [hS0_eq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hF]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]; intro p _; rw [h0iff]; tauto
  have hS1_card : S1.card = if k = 0 then
      (nExpSum 3 F 1 1 + nExpSum 3 F (-1) 1) * (3 ^ m - 3 ^ (m - 1)) +
        2 * nExpSumEven 3 F 2 * (3 ^ m - 3 ^ (m - 2)) +
        (nExpSum 3 F (-1) 3 + nExpSum 3 F 1 3) * (3 ^ m - 3 ^ (m - 3)) +
        2 * nExpSumEven 3 F 4 * (3 ^ m - 3 ^ (m - 4)) else 0 := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]
      have hS1_eq : S1 = Finset.univ.filter fun p : (Fin 3 → F) × F ↦
          p.1 ≠ 0 ∧ expSumShiftedQuadPoly 3 F 2 p.1 p.2 = 0 := by ext p; simp [S1, h0iff]
      rw [hS1_eq, ← ncard_eq_card_filter_c022]; exact hc001.1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]; intro p _; rw [h0iff]; tauto
  refine Int.ofNat_inj.mp ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, hS0_card, hS1_card]
  have hsum30 : (∑ t : Fin 5 × Bool × ZMod 3, ((Scell t).card : ℤ)) =
      ∑ j : Fin 5, ∑ bδ : Bool, ∑ c : ZMod 3,
        if tab02CellToRow j bδ c = k then
          (nExpSum 3 F (tab01Sign j.1 (if bδ then 1 else -1)) j.1 : ℤ) *
            tab02CountShift m j.1 (if bδ then 1 else -1) c
        else 0 := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun bδ _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [Scell]
    by_cases hrow : tab02CellToRow j bδ c = k
    · simp only [hrow, ↓reduceIte, ← ncard_eq_card_filter_c022]
      have hjmem : j.1 ∈ ({0, 1, 2, 3, 4} : Finset ℕ) := by
        have := j.2; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hδmem : (if bδ then (1 : ℤ) else -1) ∈ ({1, -1} : Finset ℤ) := by cases bδ <;> simp
      exact hc001.2 j.1 hjmem (if bδ then 1 else -1) hδmem c
    · simp [hrow]
  rw [hsum30]
  exact c022_sum_cells_eq_multiplicity hm1 hm4 hF k

private lemma hammingNorm_codeC2Map_eq_iff {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {π : F} {m : ℕ} (hm1 : 1 ≤ m) (hF : Fintype.card F = 3 ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) (α : Fin 3 → F) (δ : F) :
    (3 : ℂ) * (hammingNorm (codeC2Map F π (Fin.cons δ α)) : ℂ) =
      6 * (3 : ℂ) ^ (m - 1) - puncturedExpSumShiftedQuadPoly 3 F 2 α δ := by
  have hs : ∀ j : Fin 4, 0 < (![1, 2, 4, 10] : Fin 4 → ℕ) j := fun j ↦ by fin_cases j <;> decide
  have hw := hammingNorm_tupleCyclicEvalMap_eq 3 F hm1 hF hπ ![1, 2, 4, 10] hs (Fin.cons δ α)
  rw [← codeC2Map_def] at hw
  have hR : puncturedExpSumTuple 3 F ![1, 2, 4, 10] (Fin.cons δ α) =
      puncturedExpSumShiftedQuadPoly 3 F 2 α δ := by
    rw [show Fin.cons δ α = ![δ, α 0, α 1, α 2] by ext j; fin_cases j <;> rfl,
      ← puncturedExpSumShiftedQuadPoly_two_eq_puncturedExpSumTuple,
      show ![α 0, α 1, α 2] = α by ext i; fin_cases i <;> rfl]
  rw [hR] at hw; linear_combination 3 * hw

/-- Weight `0` of `codeC2 F π` has multiplicity `1` when `1 < m`, `m % 4 = 1`, `|F| = 3 ^ m`,
and `π` is primitive. -/
theorem c022_weightDistribution_zero {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {π : F} {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hF : Fintype.card F = 3 ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution 0 = 1 := by
  have hm5 : 5 ≤ m := by omega
  rw [weightDistribution_codeC2_eq_card_filter F hm5 hF hπ 0]
  have hset : (Finset.univ.filter fun c : Fin 4 → F ↦ hammingNorm (codeC2Map F π c) = 0) = {0} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hammingNorm_eq_zero]
    exact ⟨fun hc ↦ codeC2Map_injective F hm5 hF hπ (by rw [hc, map_zero]),
      fun hc ↦ by rw [hc, map_zero]⟩
  rw [hset, Finset.card_singleton]

/-- Exact weight distribution of `codeC2 F π` at each of the 11 positive weights `codeC2Weight m k`
when `1 < m`, `m % 4 = 1`, `¬ 3 ∣ m`, `|F| = 3 ^ m`, and `π` is primitive. -/
theorem c022_weightDistribution_at_row {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {π : F} {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = 3 ^ m) (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) (k : Fin 11) :
    (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution (codeC2Weight m k) =
      codeC2Multiplicity F m k := by
  classical
  have hm5 : 5 ≤ m := by omega
  rw [weightDistribution_codeC2_eq_card_filter F hm5 hF hπ (codeC2Weight m k),
    ← (c022_puncturedExpSum_card hm1 hm4 hm3 hF).2 k, ncard_eq_card_filter_c022]
  have hpos : 0 < codeC2Weight m k := c022_codeC2Weight_pos hm1 hm4 k
  have hrelC : (3 : ℂ) * (codeC2Weight m k : ℂ) =
      6 * (3 : ℂ) ^ (m - 1) - (codeC2PuncturedVal m k : ℂ) := by
    exact_mod_cast three_mul_codeC2Weight_eq hm1 hm4 k
  let e : ((Fin 3 → F) × F) ≃ (Fin 4 → F) :=
    ⟨fun p ↦ Fin.cons p.2 p.1, fun c ↦ (Fin.tail c, c 0), fun ⟨_, _⟩ ↦ by simp, Fin.cons_self_tail⟩
  refine Finset.card_bij (fun c _ ↦ e.symm c) (fun c hc ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun p hp ↦ ⟨e p, ?_, e.symm_apply_apply p⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have hc0 : e.symm c ≠ (0, 0) := fun h0 ↦ by
      have hc_eq : c = 0 := by
        have := congrArg e h0; rw [e.apply_symm_apply] at this; rw [this]
        ext j; fin_cases j <;> rfl
      rw [hc_eq, map_zero, hammingNorm_zero] at hc; omega
    have hw := hammingNorm_codeC2Map_eq_iff (by omega) hF hπ (e.symm c).1 (e.symm c).2
    rw [show Fin.cons (e.symm c).2 (e.symm c).1 = c from e.apply_symm_apply c, hc] at hw
    exact ⟨hc0, by linear_combination hw - hrelC⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hw := hammingNorm_codeC2Map_eq_iff (by omega) hF hπ p.1 p.2
    rw [hp.2] at hw
    exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
      (by linear_combination hw - hrelC))

/-- Vanishing of `weightDistribution w` for `codeC2 F π` outside `{0}` and
`Set.range (codeC2Weight m)`. -/
theorem c022_weightDistribution_of_notMem {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {π : F} {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = 3 ^ m) (hπ : IsPrimitiveRoot π (Fintype.card F - 1))
    {w : ℕ} (hw0 : w ≠ 0) (hw : ∀ k : Fin 11, w ≠ codeC2Weight m k) :
    (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution w = 0 := by
  have hm5 : 5 ≤ m := by omega
  rw [weightDistribution_codeC2_eq_card_filter F hm5 hF hπ w, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro c _ hcw
  have hc_ne : (Fin.tail c, c 0) ≠ (0, 0) := fun h0 ↦ by
    have ht : Fin.tail c = 0 := congrArg Prod.fst h0
    have hz : c 0 = 0 := congrArg Prod.snd h0
    have hc0 : c = 0 := by rw [← Fin.cons_self_tail c, ht, hz]; ext j; fin_cases j <;> rfl
    rw [hc0, map_zero, hammingNorm_zero] at hcw; exact hw0 hcw.symm
  obtain ⟨k, hk⟩ := (c022_puncturedExpSum_card hm1 hm4 hm3 hF).1 (Fin.tail c, c 0) hc_ne
  have hrel := hammingNorm_codeC2Map_eq_iff (by omega) hF hπ (Fin.tail c) (c 0)
  rw [Fin.cons_self_tail c, hcw, hk] at hrel
  have hrelC : (3 : ℂ) * (codeC2Weight m k : ℂ) =
      6 * (3 : ℂ) ^ (m - 1) - (codeC2PuncturedVal m k : ℂ) := by
    exact_mod_cast three_mul_codeC2Weight_eq hm1 hm4 k
  exact hw k (Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
    (by linear_combination hrel - hrelC)))

/-- Complete weight distribution of `codeC2 F π`: for `1 < m`, `m % 4 = 1`, `¬ 3 ∣ m`,
`|F| = 3 ^ m`, and a primitive `(|F| - 1)`-th root of unity `π : F`, all 11 weights
`codeC2Weight m k` are positive and pairwise distinct, `weightDistribution 0 = 1`,
`weightDistribution (codeC2Weight m k) = codeC2Multiplicity F m k`, and `weightDistribution w = 0`
outside `{0} ∪ Set.range (codeC2Weight m)`. -/
theorem c022_weightDistribution_codeC2 {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {π : F} {m : ℕ} (hm1 : 1 < m) (hm4 : m % 4 = 1) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = 3 ^ m) (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    (∀ k : Fin 11, 0 < codeC2Weight m k) ∧
    Function.Injective (codeC2Weight m) ∧
    (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution 0 = 1 ∧
    (∀ k : Fin 11,
      (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution
        (codeC2Weight m k) = codeC2Multiplicity F m k) ∧
    (∀ w : ℕ, w ≠ 0 → (∀ k : Fin 11, w ≠ codeC2Weight m k) →
      (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution w = 0) :=
  ⟨c022_codeC2Weight_pos hm1 hm4, c022_codeC2Weight_injective hm1 hm4,
    c022_weightDistribution_zero hm1 hm4 hF hπ,
    c022_weightDistribution_at_row hm1 hm4 hm3 hF hπ,
    fun _ hw0 hw ↦ c022_weightDistribution_of_notMem hm1 hm4 hm3 hF hπ hw0 hw⟩

end TheoremC022

/-! ### 2. Section 4, Example 2 (`m = 5`, `GaloisField 3 5`) -/

section Example2

local instance instFactPrimeThreeEx2 : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Explicit numerical weight distribution of `codeC2 F π` for any field `F / 𝔽_3` of cardinality
`3 ^ 5 = 243` and primitive element `π : F`. -/
theorem example_codeC2_of_card_eq_three_pow_five {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {π : F} (hF : Fintype.card F = 3 ^ 5)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    let W := (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution
    W 0 = 1 ∧ W 162 = 1618713316 ∧ W 171 = 782825472 ∧ W 153 = 947952720 ∧
      W 135 = 6853440 ∧ W 189 = 3455760 ∧ W 144 = 84092580 ∧ W 180 = 42810768 ∧
      W 108 = 72600 ∧ W 216 = 7260 ∧ W 243 = 0 ∧ W 81 = 484 ∧
      ∀ w : ℕ, w ∉ ({0, 162, 171, 153, 135, 189, 144, 180, 108, 216, 81} : Set ℕ) → W w = 0 := by
  obtain ⟨hn0, hn2, hn4, hn11, hnm11, hn13, hnm13, _⟩ := nExpSum_of_card_eq_three_pow_five hF
  have hm1 : 1 < 5 := by decide
  have hm4 : 5 % 4 = 1 := by decide
  have hm3 : ¬ 3 ∣ 5 := by decide
  have hrow := c022_weightDistribution_at_row hm1 hm4 hm3 hF hπ
  have h243 :
      (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution 243 = 0 := by
    have h := hrow 9; rw [codeC2Weight, codeC2Multiplicity, hn4] at h; norm_num at h; exact h
  refine ⟨c022_weightDistribution_zero hm1 hm4 hF hπ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h243, ?_, fun w hw ↦ ?_⟩
  · have h := hrow 0; rw [codeC2Weight, codeC2Multiplicity, hn0, hn2, hn4, hn11, hnm11, hn13,
      hnm13] at h; norm_num at h; exact h
  · have h := hrow 1; rw [codeC2Weight, codeC2Multiplicity, hn0, hn11] at h; norm_num at h; exact h
  · have h := hrow 2; rw [codeC2Weight, codeC2Multiplicity, hn0, hnm11] at h; norm_num at h; exact h
  · have h := hrow 3; rw [codeC2Weight, codeC2Multiplicity, hn2, hnm13] at h; norm_num at h; exact h
  · have h := hrow 4; rw [codeC2Weight, codeC2Multiplicity, hn2, hn13] at h; norm_num at h; exact h
  · have h := hrow 5; rw [codeC2Weight, codeC2Multiplicity, hn11] at h; norm_num at h; exact h
  · have h := hrow 6; rw [codeC2Weight, codeC2Multiplicity, hnm11] at h; norm_num at h; exact h
  · have h := hrow 7; rw [codeC2Weight, codeC2Multiplicity, hn13] at h; norm_num at h; exact h
  · have h := hrow 8; rw [codeC2Weight, codeC2Multiplicity, hnm13] at h; norm_num at h; exact h
  · have h := hrow 10; rw [codeC2Weight, codeC2Multiplicity, hn4] at h; norm_num at h; exact h
  · by_cases hw243 : w = 243
    · rw [hw243]; exact h243
    · refine c022_weightDistribution_of_notMem hm1 hm4 hm3 hF hπ ?_ fun k ↦ ?_
      · intro h0; exact hw (by simp [h0])
      · fin_cases k <;> intro hwk <;>
          simp only [codeC2Weight, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.reducePow,
            Nat.reduceMul] at hwk
        all_goals first | exact hw243 hwk | exact hw (by simp [hwk])

/-- Concrete specialization over `GaloisField 3 5` ($m = 5, p = 3, q = 243$): there exists a
primitive element $\pi$ of `GaloisField 3 5`, and for every primitive element $\pi$ the cyclic code
`codeC2 (GaloisField 3 5) π` has exact weight distribution
$A_0 = 1$, $A_{81} = 484$, $A_{108} = 72600$, $A_{135} = 6853440$, $A_{144} = 84092580$,
$A_{153} = 947952720$, $A_{162} = 1618713316$, $A_{171} = 782825472$, $A_{180} = 42810768$,
$A_{189} = 3455760$, $A_{216} = 7260$, $A_{243} = 0$, and $A_w = 0$ for all other weights $w$. -/
theorem example_codeC2_m5 :
    let _ : Fintype (GaloisField 3 5) := Fintype.ofFinite (GaloisField 3 5)
    (∃ π : GaloisField 3 5, IsPrimitiveRoot π (Fintype.card (GaloisField 3 5) - 1)) ∧
    ∀ π : GaloisField 3 5, IsPrimitiveRoot π (Fintype.card (GaloisField 3 5) - 1) →
      let W := (codeC2 (GaloisField 3 5) π :
        Set (Fin (Fintype.card (GaloisField 3 5) - 1) → ZMod 3)).weightDistribution
      W 0 = 1 ∧ W 162 = 1618713316 ∧ W 171 = 782825472 ∧ W 153 = 947952720 ∧
        W 135 = 6853440 ∧ W 189 = 3455760 ∧ W 144 = 84092580 ∧ W 180 = 42810768 ∧
        W 108 = 72600 ∧ W 216 = 7260 ∧ W 243 = 0 ∧ W 81 = 484 ∧
        ∀ w : ℕ, w ∉ ({0, 162, 171, 153, 135, 189, 144, 180, 108, 216, 81} : Set ℕ) → W w = 0 := by
  intro _
  have hcard : Fintype.card (GaloisField 3 5) = 3 ^ 5 := by
    rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card 3 (n := 5) (by decide)
  obtain ⟨π₀, hπ₀, _⟩ := exists_codeC1_codeC2_galoisField_three_five
  exact ⟨⟨π₀, hπ₀⟩, fun π hπ ↦ example_codeC2_of_card_eq_three_pow_five hcard hπ⟩

end Example2

/-! ### 3. Genuine `m = 1` (`ZMod 3`) counterexample for Theorem `C022` -/

section CounterexampleC022

local instance instFactPrimeThreeC022CE : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma zmod3_fin2_hammingNorm_counts :
    #{v : Fin (Fintype.card (ZMod 3) - 1) → ZMod 3 | hammingNorm v = 0} = 1 ∧
    #{v : Fin (Fintype.card (ZMod 3) - 1) → ZMod 3 | hammingNorm v = 1} = 4 ∧
    #{v : Fin (Fintype.card (ZMod 3) - 1) → ZMod 3 | hammingNorm v = 2} = 4 := by
  refine ⟨by decide, by decide, by decide⟩

private lemma zmod3_card_punctured_zero_eq_36 :
    #{p : (Fin 3 → ZMod 3) × ZMod 3 |
      p ≠ (0, 0) ∧ (p.2 + (p.1 0 + p.1 1 + p.1 2) ≠ 0) ∧
        (2 * p.2 + (p.1 0 + p.1 1 + p.1 2) ≠ 0)} = 36 := by decide

private lemma zmod3_codeC2_surj_check (v : Fin (Fintype.card (ZMod 3) - 1) → ZMod 3)
    (i : Fin (Fintype.card (ZMod 3) - 1)) :
    let i0 : Fin (Fintype.card (ZMod 3) - 1) := ⟨0, by decide⟩
    let i1 : Fin (Fintype.card (ZMod 3) - 1) := ⟨1, by decide⟩
    let c : Fin 4 → ZMod 3 := ![v i1 - v i0, 2 * v i0 - v i1, 0, 0]
    let s : Fin 4 → ℕ := ![1, 2, 4, 10]
    c 0 * (2 ^ s 0) ^ (i : ℕ) + c 1 * (2 ^ s 1) ^ (i : ℕ) +
      c 2 * (2 ^ s 2) ^ (i : ℕ) + c 3 * (2 ^ s 3) ^ (i : ℕ) = v i := by
  revert v i; decide

private lemma zmod3_codeC2_eval_check (p : (Fin 3 → ZMod 3) × ZMod 3)
    (i : Fin (Fintype.card (ZMod 3) - 1)) :
    let c : Fin 4 → ZMod 3 := Fin.cons p.2 p.1
    let s : Fin 4 → ℕ := ![1, 2, 4, 10]
    c 0 * (2 ^ s 0) ^ (i : ℕ) + c 1 * (2 ^ s 1) ^ (i : ℕ) +
      c 2 * (2 ^ s 2) ^ (i : ℕ) + c 3 * (2 ^ s 3) ^ (i : ℕ) =
      p.2 * 2 ^ (i : ℕ) + (p.1 0 + p.1 1 + p.1 2) := by
  revert p i; decide

private lemma zmod3_fin2_hammingNorm_eq_two_iff (u : Fin (Fintype.card (ZMod 3) - 1) → ZMod 3) :
    hammingNorm u = 2 ↔ u ⟨0, by decide⟩ ≠ 0 ∧ u ⟨1, by decide⟩ ≠ 0 := by
  revert u; decide

/-- Sharpness witness for `1 < m`: on `F = ZMod 3` with `π = 2`, the conditions `1 % 4 = 1`,
`¬ 3 ∣ 1`, `|ZMod 3| = 3 ^ 1`, and `IsPrimitiveRoot (2 : ZMod 3) (|ZMod 3| - 1)` all hold, yet
`codeC2 (ZMod 3) 2 = ⊤` has size `9` with weight distribution `(A_0, A_1, A_2) = (1, 4, 4)`,
whereas `36` nonzero `4`-tuples have `puncturedExpSumShiftedQuadPoly = 0` at weight
`codeC2Weight 1 0 = 2` (`4 ≠ 36`). -/
theorem c022_m_eq_one_counterexample :
    (1 % 4 = 1) ∧ (¬ 3 ∣ 1) ∧ (Fintype.card (ZMod 3) = 3 ^ 1) ∧
    IsPrimitiveRoot (2 : ZMod 3) (Fintype.card (ZMod 3) - 1) ∧
    Nat.card (codeC2 (ZMod 3) 2) = 9 ∧
    (codeC2 (ZMod 3) 2 : Set (Fin (Fintype.card (ZMod 3) - 1) → ZMod 3)).weightDistribution 0 = 1 ∧
    (codeC2 (ZMod 3) 2 : Set (Fin (Fintype.card (ZMod 3) - 1) → ZMod 3)).weightDistribution 1 = 4 ∧
    (codeC2 (ZMod 3) 2 : Set (Fin (Fintype.card (ZMod 3) - 1) → ZMod 3)).weightDistribution 2 = 4 ∧
    codeC2Weight 1 0 = 2 ∧
    {p : (Fin 3 → ZMod 3) × ZMod 3 |
      p ≠ (0, 0) ∧ puncturedExpSumShiftedQuadPoly 3 (ZMod 3) 2 p.1 p.2 = 0}.ncard = 36 := by
  classical
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by decide
  have hπ : IsPrimitiveRoot (2 : ZMod 3) (Fintype.card (ZMod 3) - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    change 2 ∣ l; by_contra hnot
    have hpow : (2 : ZMod 3) ^ l = (2 : ZMod 3) ^ (l % 2) := by
      conv_lhs => rw [← Nat.div_add_mod l 2, pow_add, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide,
        one_pow, one_mul]
    rw [hpow, show l % 2 = 1 by omega, pow_one] at hl
    exact absurd hl (by decide)
  have htop : codeC2 (ZMod 3) 2 = ⊤ := by
    rw [eq_top_iff]; intro v _; rw [codeC2_eq_range, LinearMap.mem_range]
    let i0 : Fin (Fintype.card (ZMod 3) - 1) := ⟨0, by decide⟩
    let i1 : Fin (Fintype.card (ZMod 3) - 1) := ⟨1, by decide⟩
    refine ⟨![v i1 - v i0, 2 * v i0 - v i1, 0, 0], ?_⟩
    ext i; rw [codeC2Map_def, tupleCyclicEvalMap_apply, Fin.sum_univ_four]
    simp only [Algebra.trace_self, LinearMap.id_coe, id_eq]
    exact zmod3_codeC2_surj_check v i
  have hset_univ : (codeC2 (ZMod 3) 2 : Set (Fin (Fintype.card (ZMod 3) - 1) → ZMod 3)) =
      Set.univ := by rw [htop]; rfl
  have hcard9 : Nat.card (codeC2 (ZMod 3) 2) = 9 := by
    rw [htop, Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide
  have hw_calc (w : ℕ) :
      (codeC2 (ZMod 3) 2 : Set (Fin (Fintype.card (ZMod 3) - 1) → ZMod 3)).weightDistribution w =
        #{v : Fin (Fintype.card (ZMod 3) - 1) → ZMod 3 | hammingNorm v = w} := by
    rw [hset_univ, Set.weightDistribution_def, Nat.card_eq_fintype_card]
    convert Fintype.card_subtype (fun v : Fin (Fintype.card (ZMod 3) - 1) → ZMod 3 ↦
      hammingNorm v = w) using 1
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp)
  have hR0_iff (p : (Fin 3 → ZMod 3) × ZMod 3) :
      puncturedExpSumShiftedQuadPoly 3 (ZMod 3) 2 p.1 p.2 = 0 ↔
        hammingNorm (codeC2Map (ZMod 3) 2 (Fin.cons p.2 p.1)) = 2 := by
    have hw := hammingNorm_codeC2Map_eq_iff (by decide : 1 ≤ 1) hcard hπ p.1 p.2
    simp only [Nat.sub_self, pow_zero, mul_one] at hw
    constructor
    · intro h0; rw [h0, sub_zero] at hw
      exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
        (by push_cast; linear_combination hw))
    · intro h2; rw [h2] at hw; push_cast at hw; linear_combination hw
  have hcnt36 : {p : (Fin 3 → ZMod 3) × ZMod 3 |
      p ≠ (0, 0) ∧ puncturedExpSumShiftedQuadPoly 3 (ZMod 3) 2 p.1 p.2 = 0}.ncard = 36 := by
    rw [ncard_eq_card_filter_c022, ← zmod3_card_punctured_zero_eq_36]; congr 1
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR0_iff]
    refine and_congr_right fun _ ↦ ?_
    have hmap (i : Fin (Fintype.card (ZMod 3) - 1)) :
        codeC2Map (ZMod 3) 2 (Fin.cons p.2 p.1) i =
          p.2 * 2 ^ (i : ℕ) + (p.1 0 + p.1 1 + p.1 2) := by
      rw [codeC2Map_def, tupleCyclicEvalMap_apply, Fin.sum_univ_four]
      simp only [Algebra.trace_self, LinearMap.id_coe, id_eq]
      exact zmod3_codeC2_eval_check p i
    rw [zmod3_fin2_hammingNorm_eq_two_iff, hmap ⟨0, by decide⟩, hmap ⟨1, by decide⟩]
    simp [mul_comm]
  obtain ⟨hw0, hw1, hw2⟩ := zmod3_fin2_hammingNorm_counts
  refine ⟨by decide, by decide, hcard, hπ, hcard9, ?_, ?_, ?_, by decide, hcnt36⟩
  · rw [hw_calc 0]; convert hw0
  · rw [hw_calc 1]; convert hw1
  · rw [hw_calc 2]; convert hw2

end CounterexampleC022

end Papers.arxiv_1302_0394

