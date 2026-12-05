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

public import Papers.arxiv_1302_0394.AssociationSchemes

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplicities, Fifth Moment, and Weight Distribution of the Ternary Cyclic Code $\mathcal{C}_1$

This module formalizes under standard Lean axioms the main Section 3.4 results for the three-nonzero
ternary cyclic code $\mathcal{C}_1$ (`arXivcyclic.tex`, lines
984–1035 and 1053–1124):

1. **Closed-form exponential-sum multiplicities (`CQ002`)**: for $p = 3$, $q = 3^m$, odd $m > 1$,
   and $3 \nmid m$, we define `cq002AuxA` and `cq002AuxB`, prove the equivalent expression
   `cq002AuxB_eq_alt`, derive the $2 \times 2$ linear system for $(2 n_2, 2 n_4)$, and solve for
   all seven multiplicity quantities $2 n_0, 2 n_4, 2 n_2, 2 n_{1,3}, 2 n_{-1,3}, 2 n_{1,1},
   2 n_{-1,1}$ in $\mathbb{Q}$.
2. **Five-variable system count (`M05`)**: we define `solCountFive` and prove its closed-form
   expression via the fifth moment of $S(\alpha, \beta, \gamma)$.
3. **Five-weight distribution of $\mathcal{C}_1$ (`C002`)**: we prove the complete weight
   distribution of `codeC1 F π`, establish positivity and strict ordering of all five nonzero
   weights, and show all other weights have multiplicity $0$.
4. **Explicit $m = 5$ evaluation (`Example 1`)**: we evaluate all seven multiplicities over
   $\mathbb{F}_{3^5}$ (`nExpSum_of_card_eq_three_pow_five`, `nExpSum_galoisField_three_five`) and
   verify $A_0 = 1$, $A_{162} = 9740258$, $A_{144} = 2548260$, $A_{180} = 2038608$,
   $A_{108} = 14520$, $A_{216} = 7260$, and $A_w = 0$ elsewhere (`example_codeC1_m5`).

## Main declarations

* `cq002AuxA`, `cq002AuxB`, `cq002AuxB_eq_alt`, `cq002_aux_system`, `cq002`.
* `solCountFive`, `solCountFive_eq_card_tuple`, `m05_fifth_moment`, `m05_solCountFive_eq`.
* `c002_weight_identities`, `c002_weights_strict_order`, `c002_weightDistribution`.
* `nExpSum_of_card_eq_three_pow_five`, `nExpSum_galoisField_three_five`, `example_codeC1_m5`.

## Source correspondence

* `arXivcyclic.tex` (`arXiv:1302.0394v1`): Section 3.4 (`CQ002`,
  `M05`, `C002`, and Example 1 on lines 1114–1123).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1302_0394

private lemma five_le_of_one_lt_odd_not_dvd_three {m : ℕ} (hm1 : 1 < m) (hm_odd : Odd m)
    (hm3 : ¬ 3 ∣ m) : 5 ≤ m := by
  rcases hm_odd with ⟨k, rfl⟩
  by_contra hlt
  have hk1 : k = 1 := by omega
  subst hk1
  exact hm3 (by decide)

/-! ### 1. Section 3.4: Corollary `CQ002` (closed-form multiplicities for $p = 3$) -/

section CorollaryCQ002

local instance instFactPrimeThreeCodeC1 : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- First auxiliary rational linear combination $A$ of distance-distribution coefficients at
$p = 3$. -/
def cq002AuxA (m : ℕ) : ℚ :=
  ((3 : ℚ) ^ (3 * m + 2) - (3 : ℚ) ^ (m - 1) * ((3 : ℚ) ^ m - 1) - (3 : ℚ) ^ 2) / ((3 : ℚ) + 1) -
    (ef002DistCoeff 3 m 0 : ℚ) * ((3 : ℚ) ^ 2 - (3 : ℚ) + 1) / (3 : ℚ) -
    (ef002DistCoeff 3 m 1 : ℚ) * ((3 : ℚ) - 1)

/-- Defining equation for `cq002AuxA`. -/
theorem cq002AuxA_def (m : ℕ) :
    cq002AuxA m =
      ((3 : ℚ) ^ (3 * m + 2) - (3 : ℚ) ^ (m - 1) * ((3 : ℚ) ^ m - 1) - (3 : ℚ) ^ 2) /
          ((3 : ℚ) + 1) -
        (ef002DistCoeff 3 m 0 : ℚ) * ((3 : ℚ) ^ 2 - (3 : ℚ) + 1) / (3 : ℚ) -
        (ef002DistCoeff 3 m 1 : ℚ) * ((3 : ℚ) - 1) := rfl

/-- Second auxiliary rational linear combination $B$ of distance-distribution coefficients at
$p = 3$. -/
def cq002AuxB (m : ℕ) : ℚ :=
  (((3 : ℚ) ^ m - 1) * (8 * (3 : ℚ) ^ m - 9) * (3 : ℚ) ^ (m - 2) + (3 : ℚ) ^ 4 -
      (3 : ℚ) ^ (3 * m + 4)) / ((3 : ℚ) ^ 2 - 1) +
    (ef002DistCoeff 3 m 0 : ℚ) * (((3 : ℚ) ^ 4 + (3 : ℚ) ^ 2 + 1) / (3 : ℚ) ^ 2) +
    (ef002DistCoeff 3 m 1 : ℚ) * ((3 : ℚ) ^ 2 + 1)

/-- Defining equation for `cq002AuxB`. -/
theorem cq002AuxB_def (m : ℕ) :
    cq002AuxB m =
      (((3 : ℚ) ^ m - 1) * (8 * (3 : ℚ) ^ m - 9) * (3 : ℚ) ^ (m - 2) + (3 : ℚ) ^ 4 -
          (3 : ℚ) ^ (3 * m + 4)) / ((3 : ℚ) ^ 2 - 1) +
        (ef002DistCoeff 3 m 0 : ℚ) * (((3 : ℚ) ^ 4 + (3 : ℚ) ^ 2 + 1) / (3 : ℚ) ^ 2) +
        (ef002DistCoeff 3 m 1 : ℚ) * ((3 : ℚ) ^ 2 + 1) := rfl

/-- Equivalent expanded rational form for `cq002AuxB m`. -/
theorem cq002AuxB_eq_alt (m : ℕ) :
    cq002AuxB m =
      (((3 : ℚ) ^ m - 1) * (8 * (3 : ℚ) ^ m - 9) * (3 : ℚ) ^ (m - 2) -
          (3 : ℚ) ^ (3 * m) + 1) / ((3 : ℚ) ^ 2 - 1) -
        ((3 : ℚ) ^ 2 + 1) * ((3 : ℚ) ^ (3 * m) - 1) +
        (ef002DistCoeff 3 m 0 : ℚ) * (((3 : ℚ) ^ 4 + (3 : ℚ) ^ 2 + 1) / (3 : ℚ) ^ 2) +
        (ef002DistCoeff 3 m 1 : ℚ) * ((3 : ℚ) ^ 2 + 1) := by
  rw [cq002AuxB_def, pow_add (3 : ℚ) (3 * m) 4]
  ring

/-- Intermediate $2 \times 2$ linear system $2 n_2 + 3^2 \cdot 2 n_4 = A$ and
$2 n_2 + 3^4 \cdot 2 n_4 = B$ over $\mathbb{F}_{3^m}$ for $m > 1$ odd with $3 \nmid m$. -/
theorem cq002_aux_system {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm1 : 1 < m) (hm_odd : Odd m) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    (2 * (nExpSumEven 3 F 2 : ℚ) + (3 : ℚ) ^ 2 * (2 * (nExpSumEven 3 F 4 : ℚ)) = cq002AuxA m) ∧
    (2 * (nExpSumEven 3 F 2 : ℚ) + (3 : ℚ) ^ 4 * (2 * (nExpSumEven 3 F 4 : ℚ)) = cq002AuxB m) := by
  have hm5 : 5 ≤ m := five_le_of_one_lt_odd_not_dvd_three hm1 hm_odd hm3
  obtain ⟨t, hm_eq⟩ := id hm_odd
  have ht : 2 ≤ t := by omega
  obtain ⟨hcq0, hcq1, _⟩ := cq02_eq (p := 3) (by decide) hm_eq ht hF
  have hcard := es002_eq_card (p := 3) (by decide) hm_odd hm3 hF
  have hsec := es002_eq_second (p := 3) (by decide) hm_odd hm3 hF
  have hc02 := c02_eq hm_odd hm3 hF
  have hq0 : (2 : ℚ) * (nExpSumEven 3 F 0 : ℚ) = (ef002DistCoeff 3 m 0 : ℚ) := by
    exact_mod_cast hcq0
  have hq1 : (nExpSum 3 F (-1) 1 : ℚ) + (nExpSum 3 F 1 1 : ℚ) +
      2 * (nExpSumEven 3 F 2 : ℚ) = (ef002DistCoeff 3 m 1 : ℚ) := by exact_mod_cast hcq1
  have hqcard : 2 * ((nExpSumEven 3 F 0 : ℚ) + (nExpSumEven 3 F 2 : ℚ) +
        (nExpSumEven 3 F 4 : ℚ)) +
      (nExpSum 3 F (-1) 1 : ℚ) + (nExpSum 3 F 1 1 : ℚ) +
      (nExpSum 3 F (-1) 3 : ℚ) + (nExpSum 3 F 1 3 : ℚ) =
      (3 : ℚ) ^ (3 * m) - 1 := by exact_mod_cast hcard
  have hqsec : -(2 : ℚ) * ((nExpSumEven 3 F 0 : ℚ) + (3 : ℚ) ^ 2 * (nExpSumEven 3 F 2 : ℚ) +
        (3 : ℚ) ^ 4 * (nExpSumEven 3 F 4 : ℚ)) +
      (3 : ℚ) * ((nExpSum 3 F 1 1 : ℚ) + (nExpSum 3 F (-1) 1 : ℚ)) +
      (3 : ℚ) ^ 3 * ((nExpSum 3 F 1 3 : ℚ) + (nExpSum 3 F (-1) 3 : ℚ)) =
      (3 : ℚ) ^ m * ((3 : ℚ) ^ m - 1) := by exact_mod_cast hsec
  have hqc02 : 2 * (nExpSumEven 3 F 0 : ℚ) +
      (3 : ℚ) ^ 2 * ((nExpSum 3 F (-1) 1 : ℚ) + (nExpSum 3 F 1 1 : ℚ)) +
      (3 : ℚ) ^ 4 * (2 * (nExpSumEven 3 F 2 : ℚ)) +
      (3 : ℚ) ^ 6 * ((nExpSum 3 F (-1) 3 : ℚ) + (nExpSum 3 F 1 3 : ℚ)) +
      (3 : ℚ) ^ 8 * (2 * (nExpSumEven 3 F 4 : ℚ)) =
      (8 * ((3 : ℚ) ^ m - 1) ^ 2 - (3 : ℚ) ^ m + 1) * (3 : ℚ) ^ m := by exact_mod_cast hc02
  have hm_sub1 : (3 : ℚ) ^ m = (3 : ℚ) * (3 : ℚ) ^ (m - 1) := by
    conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
  have hm_sub2 : (3 : ℚ) ^ m = (3 : ℚ) ^ 2 * (3 : ℚ) ^ (m - 2) := by
    conv_lhs => rw [show m = 2 + (m - 2) by omega, pow_add]
  have hp3m2 : (3 : ℚ) ^ (3 * m + 2) = (3 : ℚ) ^ 2 * (3 : ℚ) ^ (3 * m) := by
    rw [pow_add, mul_comm]
  have hp3m4 : (3 : ℚ) ^ (3 * m + 4) = (3 : ℚ) ^ 4 * (3 : ℚ) ^ (3 * m) := by
    rw [pow_add, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [cq002AuxA_def, hp3m2]
    have hsec' : -(2 : ℚ) * ((nExpSumEven 3 F 0 : ℚ) + 9 * (nExpSumEven 3 F 2 : ℚ) +
          81 * (nExpSumEven 3 F 4 : ℚ)) +
        3 * ((nExpSum 3 F 1 1 : ℚ) + (nExpSum 3 F (-1) 1 : ℚ)) +
        27 * ((nExpSum 3 F 1 3 : ℚ) + (nExpSum 3 F (-1) 3 : ℚ)) =
        3 * (3 : ℚ) ^ (m - 1) * ((3 : ℚ) ^ m - 1) := by
      calc -(2 : ℚ) * ((nExpSumEven 3 F 0 : ℚ) + 9 * (nExpSumEven 3 F 2 : ℚ) +
              81 * (nExpSumEven 3 F 4 : ℚ)) +
            3 * ((nExpSum 3 F 1 1 : ℚ) + (nExpSum 3 F (-1) 1 : ℚ)) +
            27 * ((nExpSum 3 F 1 3 : ℚ) + (nExpSum 3 F (-1) 3 : ℚ))
          = (3 : ℚ) ^ m * ((3 : ℚ) ^ m - 1) := by norm_num at hqsec ⊢; exact hqsec
        _ = 3 * (3 : ℚ) ^ (m - 1) * ((3 : ℚ) ^ m - 1) := by rw [hm_sub1]
    linear_combination (-1 / 12 : ℚ) * hsec' + (9 / 4 : ℚ) * hqcard -
      (7 / 3 : ℚ) * hq0 - 2 * hq1
  · rw [cq002AuxB_def, hp3m4]
    have hc02' : 2 * (nExpSumEven 3 F 0 : ℚ) +
        9 * ((nExpSum 3 F (-1) 1 : ℚ) + (nExpSum 3 F 1 1 : ℚ)) +
        81 * (2 * (nExpSumEven 3 F 2 : ℚ)) +
        729 * ((nExpSum 3 F (-1) 3 : ℚ) + (nExpSum 3 F 1 3 : ℚ)) +
        6561 * (2 * (nExpSumEven 3 F 4 : ℚ)) =
        ((3 : ℚ) ^ m - 1) * (8 * (3 : ℚ) ^ m - 9) * (9 * (3 : ℚ) ^ (m - 2)) := by
      calc 2 * (nExpSumEven 3 F 0 : ℚ) +
            9 * ((nExpSum 3 F (-1) 1 : ℚ) + (nExpSum 3 F 1 1 : ℚ)) +
            81 * (2 * (nExpSumEven 3 F 2 : ℚ)) +
            729 * ((nExpSum 3 F (-1) 3 : ℚ) + (nExpSum 3 F 1 3 : ℚ)) +
            6561 * (2 * (nExpSumEven 3 F 4 : ℚ))
          = (8 * ((3 : ℚ) ^ m - 1) ^ 2 - (3 : ℚ) ^ m + 1) * (3 : ℚ) ^ m := by
              norm_num at hqc02 ⊢; exact hqc02
        _ = ((3 : ℚ) ^ m - 1) * (8 * (3 : ℚ) ^ m - 9) * (3 : ℚ) ^ m := by ring
        _ = ((3 : ℚ) ^ m - 1) * (8 * (3 : ℚ) ^ m - 9) * (9 * (3 : ℚ) ^ (m - 2)) := by
              rw [hm_sub2]; ring
    linear_combination (1 / 72 : ℚ) * hc02' - (81 / 8 : ℚ) * hqcard +
      (91 / 9 : ℚ) * hq0 + 10 * hq1

/-- **Closed-form exponential-sum multiplicities over $\mathbb{F}_{3^m}$**: all seven rational
multiplicity equations for $m > 1$ odd with $3 \nmid m$. -/
theorem cq002 {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm1 : 1 < m) (hm_odd : Odd m) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    (2 * (nExpSumEven 3 F 0 : ℚ) = (ef002DistCoeff 3 m 0 : ℚ)) ∧
    (2 * (nExpSumEven 3 F 4 : ℚ) =
      (cq002AuxB m - cq002AuxA m) / ((3 : ℚ) ^ 2 * ((3 : ℚ) ^ 2 - 1))) ∧
    (2 * (nExpSumEven 3 F 2 : ℚ) =
      ((3 : ℚ) ^ 2 * cq002AuxA m - cq002AuxB m) / ((3 : ℚ) ^ 2 - 1)) ∧
    (2 * (nExpSum 3 F 1 3 : ℚ) =
      (3 : ℚ) ^ ((m - 3) / 2) *
          (((3 : ℚ) ^ m - 1) * ((3 : ℚ) ^ (m - 1) - 1) / ((3 : ℚ) ^ 2 - 1)) +
        (3 : ℚ) ^ (3 * m) - 1 - (ef002DistCoeff 3 m 0 : ℚ) - (ef002DistCoeff 3 m 1 : ℚ) -
        2 * (nExpSumEven 3 F 4 : ℚ)) ∧
    (2 * (nExpSum 3 F (-1) 3 : ℚ) =
      (3 : ℚ) ^ (3 * m) - 1 - (ef002DistCoeff 3 m 0 : ℚ) - (ef002DistCoeff 3 m 1 : ℚ) -
        2 * (nExpSumEven 3 F 4 : ℚ) -
        (3 : ℚ) ^ ((m - 3) / 2) *
          (((3 : ℚ) ^ m - 1) * ((3 : ℚ) ^ (m - 1) - 1) / ((3 : ℚ) ^ 2 - 1))) ∧
    (2 * (nExpSum 3 F 1 1 : ℚ) =
      ((3 : ℚ) ^ (m + 2) - 4 * (3 : ℚ) ^ (m - 1) + (3 : ℚ) ^ 2) / ((3 : ℚ) ^ 2 - 1) *
          (3 : ℚ) ^ ((m - 1) / 2) * ((3 : ℚ) ^ m - 1) +
        (ef002DistCoeff 3 m 1 : ℚ) - 2 * (nExpSumEven 3 F 2 : ℚ)) ∧
    (2 * (nExpSum 3 F (-1) 1 : ℚ) =
      (ef002DistCoeff 3 m 1 : ℚ) - 2 * (nExpSumEven 3 F 2 : ℚ) -
        ((3 : ℚ) ^ (m + 2) - 4 * (3 : ℚ) ^ (m - 1) + (3 : ℚ) ^ 2) / ((3 : ℚ) ^ 2 - 1) *
          (3 : ℚ) ^ ((m - 1) / 2) * ((3 : ℚ) ^ m - 1)) := by
  have hm5 : 5 ≤ m := five_le_of_one_lt_odd_not_dvd_three hm1 hm_odd hm3
  obtain ⟨t, hm_eq⟩ := id hm_odd
  have ht : 2 ≤ t := by omega
  obtain ⟨hsysA, hsysB⟩ := cq002_aux_system hm1 hm_odd hm3 hF
  obtain ⟨hcq0, hcq1, hcq2⟩ := cq02_eq (p := 3) (by decide) hm_eq ht hF
  have hsum_dist := ef002DistCoeff_sum_eq (p := 3) (by decide) hm_eq
  have hfst := es002_eq_first (p := 3) (by decide) hm_odd hm3 hF
  have htrd := es002_eq_third (p := 3) (by decide) hm_odd hm3 hF
  have hq0 : 2 * (nExpSumEven 3 F 0 : ℚ) = (ef002DistCoeff 3 m 0 : ℚ) := by exact_mod_cast hcq0
  have hq1 : (nExpSum 3 F (-1) 1 : ℚ) + (nExpSum 3 F 1 1 : ℚ) +
      2 * (nExpSumEven 3 F 2 : ℚ) = (ef002DistCoeff 3 m 1 : ℚ) := by exact_mod_cast hcq1
  have hq2 : (nExpSum 3 F (-1) 3 : ℚ) + (nExpSum 3 F 1 3 : ℚ) +
      2 * (nExpSumEven 3 F 4 : ℚ) = (ef002DistCoeff 3 m 2 : ℚ) := by exact_mod_cast hcq2
  have hqsum : (ef002DistCoeff 3 m 0 : ℚ) + (ef002DistCoeff 3 m 1 : ℚ) +
      (ef002DistCoeff 3 m 2 : ℚ) = (3 : ℚ) ^ (3 * m) - 1 := by exact_mod_cast hsum_dist
  have hqfst : (nExpSum 3 F 1 1 : ℚ) - (nExpSum 3 F (-1) 1 : ℚ) +
      3 * ((nExpSum 3 F 1 3 : ℚ) - (nExpSum 3 F (-1) 3 : ℚ)) =
      (3 : ℚ) ^ ((m - 1) / 2) * ((3 : ℚ) ^ (2 * m) - 1) := by exact_mod_cast hfst
  have hqtrd : (nExpSum 3 F 1 1 : ℚ) - (nExpSum 3 F (-1) 1 : ℚ) +
      27 * ((nExpSum 3 F 1 3 : ℚ) - (nExpSum 3 F (-1) 3 : ℚ)) =
      4 * (3 : ℚ) ^ (3 * ((m - 1) / 2)) * ((3 : ℚ) ^ m - 1) := by
    have h' : (nExpSum 3 F 1 1 : ℚ) - (nExpSum 3 F (-1) 1 : ℚ) +
        (3 : ℚ) ^ 3 * ((nExpSum 3 F 1 3 : ℚ) - (nExpSum 3 F (-1) 3 : ℚ)) =
        ((3 : ℚ) + 1) * (3 : ℚ) ^ (3 * ((m - 1) / 2)) * ((3 : ℚ) ^ m - 1) := by
      exact_mod_cast htrd
    norm_num at h' ⊢; exact h'
  have hp_t : (3 : ℚ) ^ ((m - 1) / 2) = 3 * (3 : ℚ) ^ ((m - 3) / 2) := by
    rw [show (m - 1) / 2 = 1 + (m - 3) / 2 by omega, pow_add, pow_one]
  have hp_3t : (3 : ℚ) ^ (3 * ((m - 1) / 2)) =
      3 * (3 : ℚ) ^ ((m - 3) / 2) * (3 : ℚ) ^ (m - 1) := by
    calc (3 : ℚ) ^ (3 * ((m - 1) / 2))
        = (3 : ℚ) ^ (1 + (m - 3) / 2 + (m - 1)) := by congr 1; omega
      _ = 3 * (3 : ℚ) ^ ((m - 3) / 2) * (3 : ℚ) ^ (m - 1) := by rw [pow_add, pow_add, pow_one]
  have hp_2m : (3 : ℚ) ^ (2 * m) - 1 = ((3 : ℚ) ^ m - 1) * ((3 : ℚ) ^ m + 1) := by
    rw [show 2 * m = m + m by omega, pow_add]; ring
  have hp_m1 : (3 : ℚ) ^ m = 3 * (3 : ℚ) ^ (m - 1) := by
    conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
  have hp_m2 : (3 : ℚ) ^ (m + 2) = 27 * (3 : ℚ) ^ (m - 1) := by
    rw [show m + 2 = 3 + (m - 1) by omega, pow_add]; norm_num
  have hdiff3 : (nExpSum 3 F 1 3 : ℚ) - (nExpSum 3 F (-1) 3 : ℚ) =
      (3 : ℚ) ^ ((m - 3) / 2) *
        (((3 : ℚ) ^ m - 1) * ((3 : ℚ) ^ (m - 1) - 1) / ((3 : ℚ) ^ 2 - 1)) := by
    have h24 : 24 * ((nExpSum 3 F 1 3 : ℚ) - (nExpSum 3 F (-1) 3 : ℚ)) =
        3 * (3 : ℚ) ^ ((m - 3) / 2) * ((3 : ℚ) ^ m - 1) * ((3 : ℚ) ^ (m - 1) - 1) := by
      calc 24 * ((nExpSum 3 F 1 3 : ℚ) - (nExpSum 3 F (-1) 3 : ℚ))
          = 4 * (3 : ℚ) ^ (3 * ((m - 1) / 2)) * ((3 : ℚ) ^ m - 1) -
              (3 : ℚ) ^ ((m - 1) / 2) * ((3 : ℚ) ^ (2 * m) - 1) := by
              linear_combination hqtrd - hqfst
        _ = 3 * (3 : ℚ) ^ ((m - 3) / 2) * ((3 : ℚ) ^ m - 1) *
              (4 * (3 : ℚ) ^ (m - 1) - ((3 : ℚ) ^ m + 1)) := by
              rw [hp_3t, hp_t, hp_2m]; ring
        _ = 3 * (3 : ℚ) ^ ((m - 3) / 2) * ((3 : ℚ) ^ m - 1) * ((3 : ℚ) ^ (m - 1) - 1) := by
              congr 1; rw [hp_m1]; ring
    norm_num
    linear_combination (1 / 24 : ℚ) * h24
  have hdiff1 : (nExpSum 3 F 1 1 : ℚ) - (nExpSum 3 F (-1) 1 : ℚ) =
      ((3 : ℚ) ^ (m + 2) - 4 * (3 : ℚ) ^ (m - 1) + (3 : ℚ) ^ 2) / ((3 : ℚ) ^ 2 - 1) *
        (3 : ℚ) ^ ((m - 1) / 2) * ((3 : ℚ) ^ m - 1) := by
    have hsub3 : 3 * ((nExpSum 3 F 1 3 : ℚ) - (nExpSum 3 F (-1) 3 : ℚ)) =
        (3 : ℚ) ^ ((m - 1) / 2) * ((3 : ℚ) ^ m - 1) * ((3 : ℚ) ^ (m - 1) - 1) / 8 := by
      rw [hdiff3, hp_t]; norm_num; ring
    have hd1 : (nExpSum 3 F 1 1 : ℚ) - (nExpSum 3 F (-1) 1 : ℚ) =
        (3 : ℚ) ^ ((m - 1) / 2) * ((3 : ℚ) ^ m - 1) *
          (((3 : ℚ) ^ m + 1) - ((3 : ℚ) ^ (m - 1) - 1) / 8) := by
      rw [hp_2m] at hqfst; linear_combination hqfst - hsub3
    have hm_lhs : (3 : ℚ) ^ m + 1 - ((3 : ℚ) ^ (m - 1) - 1) / 8 =
        (23 * (3 : ℚ) ^ (m - 1) + 9) / 8 := by rw [hp_m1]; ring
    rw [hd1, hm_lhs, hp_m2]
    norm_num
    ring
  refine ⟨hq0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num at hsysA hsysB ⊢; linear_combination (1 / 72 : ℚ) * (hsysB - hsysA)
  · norm_num at hsysA hsysB ⊢; linear_combination (1 / 8 : ℚ) * (9 * hsysA - hsysB)
  · linear_combination hdiff3 + hq2 + hqsum
  · linear_combination hq2 + hqsum - hdiff3
  · linear_combination hdiff1 + hq1
  · linear_combination hq1 - hdiff1

end CorollaryCQ002

/-! ### 2. Section 3.4: Lemma `M05` (five-variable homogeneous system count) -/

section LemmaM05

local instance instFactPrimeThreeM05 : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Homogeneous five-variable point count over $F$:
$M_5 = \#\{(x_0, \dots, x_4) \in F^5 \mid \sum x_i^2 = \sum x_i^4 = \sum x_i^{10} = 0\}$. -/
noncomputable def solCountFive (F : Type*) [Field F] [Fintype F] : ℕ :=
  let _ := Classical.decEq F
  #{x : Fin 5 → F | (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ 4) = 0 ∧ (∑ i, x i ^ 10) = 0}

/-- Defining equation for `solCountFive`. -/
theorem solCountFive_def (F : Type*) [Field F] [Fintype F] :
    solCountFive F =
      let _ := Classical.decEq F
      #{x : Fin 5 → F | (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ 4) = 0 ∧ (∑ i, x i ^ 10) = 0} := rfl

/-- Explicit $5$-tuple $(x, y, z, w, u)$ form of `solCountFive`. -/
theorem solCountFive_eq_card_tuple (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    solCountFive F =
      #{t : F × F × F × F × F |
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2.1 ^ 2 + t.2.2.2.2 ^ 2 = 0 ∧
        t.1 ^ 4 + t.2.1 ^ 4 + t.2.2.1 ^ 4 + t.2.2.2.1 ^ 4 + t.2.2.2.2 ^ 4 = 0 ∧
        t.1 ^ 10 + t.2.1 ^ 10 + t.2.2.1 ^ 10 + t.2.2.2.1 ^ 10 + t.2.2.2.2 ^ 10 = 0} := by
  classical
  rw [solCountFive_def]; dsimp only
  refine Finset.card_bij (fun x _ ↦ (x 0, x 1, x 2, x 3, x 4))
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_five] at hx ⊢
      exact hx)
    (fun x₁ _ x₂ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq
      ext i
      fin_cases i <;>
        [exact heq.1; exact heq.2.1; exact heq.2.2.1; exact heq.2.2.2.1; exact heq.2.2.2.2])
    (fun ⟨a, b, c, d, e⟩ h ↦ by
      refine ⟨![a, b, c, d, e], ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_five] at h ⊢
      exact h)

/-- Fifth-moment identity for $S(\alpha, \beta, \gamma)$ over $\mathbb{F}_{3^m}$ with odd $m$ and
$3 \nmid m$. -/
theorem m05_fifth_moment {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm_odd : Odd m) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    (solCountFive F : ℤ) * (3 : ℤ) ^ (3 * m) =
      (3 : ℤ) ^ (5 * m) +
        (3 : ℤ) ^ (5 * ((m + 1) / 2)) * ((nExpSum 3 F 1 1 : ℤ) - (nExpSum 3 F (-1) 1 : ℤ)) +
        (3 : ℤ) ^ (5 * ((m + 3) / 2)) * ((nExpSum 3 F 1 3 : ℤ) - (nExpSum 3 F (-1) 3 : ℤ)) := by
  classical
  have hsol := sum_expSumQuadPoly_pow_eq_solCount (p := 3) (F := F) 5
  have hcard5 : #{x : Fin 5 → F | (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ (3 + 1)) = 0 ∧
      (∑ i, x i ^ (3 ^ 2 + 1)) = 0} = solCountFive F := by
    rw [solCountFive_def]; rfl
  rw [hcard5, hF, Nat.cast_pow, ← pow_mul, mul_comm m 3] at hsol
  have hexp := sum_expSumQuadPoly_pow_eq (p := 3) (by decide) hm_odd hm3 hF 5
  rw [hexp,
    sum_signs_js_expand (fun ε j ↦ (nExpSum 3 F ε j : ℂ) * expSumTripleVal 3 F ε j ^ 5)] at hsol
  have hev (j : ℕ) (hj : Even j) :
      (nExpSum 3 F 1 j : ℂ) * expSumTripleVal 3 F 1 j ^ 5 +
        (nExpSum 3 F (-1) j : ℂ) * expSumTripleVal 3 F (-1) j ^ 5 = 0 := by
    rw [← nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF hj,
      expSumTripleVal_even_neg j hj]
    ring
  rw [hev 0 (by decide), hev 2 (by decide), hev 4 (by decide)] at hsol
  have h1p : expSumTripleVal 3 F 1 1 = (3 : ℂ) ^ ((m + 1) / 2) := by
    simpa using expSumTripleVal_odd_eq hF 1 (by decide : Odd 1)
  have h1m : expSumTripleVal 3 F (-1) 1 = -((3 : ℂ) ^ ((m + 1) / 2)) := by
    simpa using expSumTripleVal_odd_eq hF (-1) (by decide : Odd 1)
  have h3p : expSumTripleVal 3 F 1 3 = (3 : ℂ) ^ ((m + 3) / 2) := by
    simpa using expSumTripleVal_odd_eq hF 1 (by decide : Odd 3)
  have h3m : expSumTripleVal 3 F (-1) 3 = -((3 : ℂ) ^ ((m + 3) / 2)) := by
    simpa using expSumTripleVal_odd_eq hF (-1) (by decide : Odd 3)
  rw [h1p, h1m, h3p, h3m] at hsol
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [show (3 : ℂ) ^ (5 * m) = ((3 : ℂ) ^ m) ^ 5 by rw [← pow_mul, mul_comm],
    show (3 : ℂ) ^ (5 * ((m + 1) / 2)) = ((3 : ℂ) ^ ((m + 1) / 2)) ^ 5 by rw [← pow_mul, mul_comm],
    show (3 : ℂ) ^ (5 * ((m + 3) / 2)) = ((3 : ℂ) ^ ((m + 3) / 2)) ^ 5 by rw [← pow_mul, mul_comm]]
  linear_combination -hsol

/-- **Five-variable algebraic system point count**: exact rational solution count of
$\sum_{i=1}^5 x_i^2 = \sum_{i=1}^5 x_i^4 = \sum_{i=1}^5 x_i^{10} = 0$ over $\mathbb{F}_{3^m}$
for all odd $m$ with $3 \nmid m$. -/
theorem m05_solCountFive_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm_odd : Odd m) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    (solCountFive F : ℚ) =
      (3 : ℚ) ^ (2 * m) +
        (3 : ℚ) ^ (((5 : ℤ) - (m : ℤ)) / 2) *
          ((nExpSum 3 F 1 1 : ℚ) - (nExpSum 3 F (-1) 1 : ℚ) +
            (3 : ℚ) ^ 5 * ((nExpSum 3 F 1 3 : ℚ) - (nExpSum 3 F (-1) 3 : ℚ))) := by
  have hm5 := m05_fifth_moment hm_odd hm3 hF
  have hQ : (solCountFive F : ℚ) * (3 : ℚ) ^ (3 * m) =
      (3 : ℚ) ^ (5 * m) +
        (3 : ℚ) ^ (5 * ((m + 1) / 2)) * ((nExpSum 3 F 1 1 : ℚ) - (nExpSum 3 F (-1) 1 : ℚ)) +
        (3 : ℚ) ^ (5 * ((m + 3) / 2)) * ((nExpSum 3 F 1 3 : ℚ) - (nExpSum 3 F (-1) 3 : ℚ)) := by
    exact_mod_cast hm5
  have h3_ne : (3 : ℚ) ^ (3 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5m : (3 : ℚ) ^ (5 * m) = (3 : ℚ) ^ (2 * m) * (3 : ℚ) ^ (3 * m) := by
    rw [← pow_add, show 2 * m + 3 * m = 5 * m by omega]
  have h3_add : (3 : ℚ) ^ (5 * ((m + 3) / 2)) =
      (3 : ℚ) ^ (5 * ((m + 1) / 2)) * (3 : ℚ) ^ 5 := by
    obtain ⟨k, rfl⟩ := hm_odd
    rw [← pow_add, show 5 * ((2 * k + 1 + 1) / 2) + 5 = 5 * ((2 * k + 1 + 3) / 2) by omega]
  have hzpow : (3 : ℚ) ^ (((5 : ℤ) - (m : ℤ)) / 2) * (3 : ℚ) ^ (3 * m) =
      (3 : ℚ) ^ (5 * ((m + 1) / 2)) := by
    rw [← zpow_natCast (3 : ℚ) (3 * m), ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0),
      ← zpow_natCast (3 : ℚ) (5 * ((m + 1) / 2))]
    congr 1
    obtain ⟨k, rfl⟩ := hm_odd; omega
  rw [h5m, h3_add, ← hzpow] at hQ
  apply mul_right_cancel₀ h3_ne
  linear_combination hQ

end LemmaM05

/-! ### 3. Section 3.4: Main Theorem `C002` (weight distribution of `codeC1`) -/

section TheoremC002

local instance instFactPrimeThreeC002 : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Exact identities simplifying $3^{m-1}(3-1) \mp \frac{3-1}{3} 3^{(m+1)/2}$ and
$3^{m-1}(3-1) \mp \frac{3-1}{3} 3^{(m+3)/2}$ to $2 \cdot 3^{m-1} \mp 2 \cdot 3^{(m-1)/2}$ and
$2 \cdot 3^{m-1} \mp 2 \cdot 3^{(m+1)/2}$ for odd $m$. -/
theorem c002_weight_identities {m : ℕ} (hm_odd : Odd m) :
    (3 ^ (m - 1) * (3 - 1) = 2 * 3 ^ (m - 1)) ∧
    (3 ^ (m - 1) * (3 - 1) - (3 - 1) * 3 ^ ((m + 1) / 2) / 3 =
      2 * 3 ^ (m - 1) - 2 * 3 ^ ((m - 1) / 2)) ∧
    (3 ^ (m - 1) * (3 - 1) + (3 - 1) * 3 ^ ((m + 1) / 2) / 3 =
      2 * 3 ^ (m - 1) + 2 * 3 ^ ((m - 1) / 2)) ∧
    (3 ^ (m - 1) * (3 - 1) - (3 - 1) * 3 ^ ((m + 3) / 2) / 3 =
      2 * 3 ^ (m - 1) - 2 * 3 ^ ((m + 1) / 2)) ∧
    (3 ^ (m - 1) * (3 - 1) + (3 - 1) * 3 ^ ((m + 3) / 2) / 3 =
      2 * 3 ^ (m - 1) + 2 * 3 ^ ((m + 1) / 2)) := by
  obtain ⟨k, rfl⟩ := hm_odd
  have h1 : (2 * k + 1 + 1) / 2 = (2 * k + 1 - 1) / 2 + 1 := by omega
  have h2 : (2 * k + 1 + 3) / 2 = (2 * k + 1 + 1) / 2 + 1 := by omega
  have hd1 : (3 - 1) * 3 ^ ((2 * k + 1 + 1) / 2) / 3 = 2 * 3 ^ ((2 * k + 1 - 1) / 2) := by
    rw [h1, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
  have hd2 : (3 - 1) * 3 ^ ((2 * k + 1 + 3) / 2) / 3 = 2 * 3 ^ ((2 * k + 1 + 1) / 2) := by
    rw [h2, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
  rw [hd1, hd2]
  exact ⟨Nat.mul_comm _ _, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩

/-- Strict positivity and total ordering of the five nonzero weights of `codeC1` for odd $m > 1$
with $3 \nmid m$. -/
theorem c002_weights_strict_order {m : ℕ} (hm1 : 1 < m) (hm_odd : Odd m) (hm3 : ¬ 3 ∣ m) :
    0 < 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m + 1) / 2) ∧
    2 * 3 ^ (m - 1) - 2 * 3 ^ ((m + 1) / 2) < 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m - 1) / 2) ∧
    2 * 3 ^ (m - 1) - 2 * 3 ^ ((m - 1) / 2) < 2 * 3 ^ (m - 1) ∧
    2 * 3 ^ (m - 1) < 2 * 3 ^ (m - 1) + 2 * 3 ^ ((m - 1) / 2) ∧
    2 * 3 ^ (m - 1) + 2 * 3 ^ ((m - 1) / 2) < 2 * 3 ^ (m - 1) + 2 * 3 ^ ((m + 1) / 2) := by
  have hm5 := five_le_of_one_lt_odd_not_dvd_three hm1 hm_odd hm3
  obtain ⟨k, rfl⟩ := hm_odd
  have hk2 : 2 ≤ k := by omega
  have hp_pos : 0 < 3 ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (by decide))
  have h1 : (2 * k + 1 - 1) / 2 = k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h3 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h1, h2, h3]
  have hle : 3 ^ (k + 2) ≤ 3 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ, mul_comm]
  have hp2 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_add]; norm_num; ring
  omega

private lemma puncturedExpSumTuple_three_eq_add_star {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] (α : Fin 3 → F) :
    puncturedExpSumTuple 3 F ![2, 4, 10] α =
      expSumQuadPoly 3 F 2 α + star (expSumQuadPoly 3 F 2 α) := by
  have her : (Finset.univ.erase (0 : ZMod 3)) = {1, -1} := by decide
  have h1_ne : (1 : ZMod 3) ≠ -1 := by decide
  have hs : (![2, 3 + 1, 3 ^ 2 + 1] : Fin 3 → ℕ) = ![2, 4, 10] := by
    ext i; fin_cases i <;> decide
  rw [puncturedExpSumTuple_def, her, Finset.sum_pair h1_ne, expSumQuadPoly_two_eq_expSumTuple, hs]
  congr 1
  · congr 1; ext j; simp
  · rw [expSumTuple_def, expSumTuple_def, star_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsum_neg : (∑ j : Fin 3, (algebraMap (ZMod 3) F (-1) * α j) *
          x ^ (![2, 4, 10] : Fin 3 → ℕ) j) =
        -(∑ j : Fin 3, α j * x ^ (![2, 4, 10] : Fin 3 → ℕ) j) := by
      rw [map_neg, map_one, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_neg, map_neg]
    set u := Algebra.trace (ZMod 3) F (∑ j : Fin 3, α j * x ^ (![2, 4, 10] : Fin 3 → ℕ) j)
    have hpow3 : (ZMod.stdAddChar u) ^ 3 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, show 3 • u = 0 by
        have := card_nsmul_eq_zero (x := u); rwa [ZMod.card] at this, AddChar.map_zero_eq_one]
    have hnorm : ‖ZMod.stdAddChar u‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 3 ≠ 0)).mp
        (by rw [← norm_pow, hpow3, norm_one])
    have hmul1 : ZMod.stdAddChar u * ZMod.stdAddChar (-u) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hmul2 : ZMod.stdAddChar u * star (ZMod.stdAddChar u) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul1) (hmul1.trans hmul2.symm)

private lemma hammingNorm_codeC1Map_of_mem_expSumTriplesSet {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {π : F} {m : ℕ} (hm1 : 1 < m) (hm_odd : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = 3 ^ m) (hπ : IsPrimitiveRoot π (Fintype.card F - 1))
    {ε : ℤ} {j : ℕ} {α : Fin 3 → F} (hα : α ∈ expSumTriplesSet 3 F ε j) :
    (Even j → hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1)) ∧
    (j = 1 → ε = 1 → hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m - 1) / 2)) ∧
    (j = 1 → ε = -1 → hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1) + 2 * 3 ^ ((m - 1) / 2)) ∧
    (j = 3 → ε = 1 → hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m + 1) / 2)) ∧
    (j = 3 → ε = -1 → hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1) + 2 * 3 ^ ((m + 1) / 2)) := by
  have hm5 := five_le_of_one_lt_odd_not_dvd_three hm1 hm_odd hm3
  obtain ⟨_, _, _, _, _⟩ := c002_weights_strict_order hm1 hm_odd hm3
  have hwt := hammingNorm_tupleCyclicEvalMap_eq 3 F (by omega : 1 ≤ m) hF hπ ![2, 4, 10]
    (fun idx ↦ by fin_cases idx <;> decide) α
  rw [← codeC1Map_def, puncturedExpSumTuple_three_eq_add_star,
    (mem_expSumTriplesSet_iff.mp hα).2] at hwt
  have hwt3 : (3 : ℂ) * (hammingNorm (codeC1Map F π α) : ℂ) =
      6 * (3 : ℂ) ^ (m - 1) - (expSumTripleVal 3 F ε j + star (expSumTripleVal 3 F ε j)) := by
    rw [hwt]
    linear_combination -(expSumTripleVal 3 F ε j + star (expSumTripleVal 3 F ε j)) *
      mul_inv_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
  obtain ⟨k, rfl⟩ := hm_odd
  have hcast (w : ℕ) (hw : (3 : ℂ) * (hammingNorm (codeC1Map F π α) : ℂ) = (3 : ℂ) * (w : ℂ)) :
      hammingNorm (codeC1Map F π α) = w :=
    Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) hw)
  have hstar_odd (ε' : ℤ) (n : ℕ) :
      star ((ε' : ℂ) * ((3 : ℕ) : ℂ) ^ n) = (ε' : ℂ) * (3 : ℂ) ^ n := by
    rw [Complex.star_def, map_mul, map_intCast, map_pow, map_natCast, Nat.cast_ofNat]
  have hk_div : (2 * k + 1 - 1) / 2 = k := by omega
  have hp1 : (3 : ℂ) ^ ((2 * k + 1 + 1) / 2) = 3 * (3 : ℂ) ^ k := by
    rw [show (2 * k + 1 + 1) / 2 = 1 + k by omega, pow_add, pow_one]
  have hp3 : (3 : ℂ) ^ ((2 * k + 1 + 3) / 2) = 3 * (3 : ℂ) ^ ((2 * k + 1 + 1) / 2) := by
    rw [show (2 * k + 1 + 3) / 2 = 1 + (2 * k + 1 + 1) / 2 by omega, pow_add, pow_one]
  refine ⟨fun hj ↦ hcast _ ?_, fun hj hε ↦ hcast _ ?_, fun hj hε ↦ hcast _ ?_,
    fun hj hε ↦ hcast _ ?_, fun hj hε ↦ hcast _ ?_⟩
  · rw [hwt3, expSumTripleVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    simp only [Complex.star_def, map_mul, map_intCast, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  · subst hj; subst hε
    rw [hwt3, expSumTripleVal_odd_eq hF 1 (by decide : Odd 1), hstar_odd, Nat.cast_sub (by omega),
      hk_div]
    push_cast; rw [hp1]; ring
  · subst hj; subst hε
    rw [hwt3, expSumTripleVal_odd_eq hF (-1) (by decide : Odd 1), hstar_odd, hk_div]
    push_cast; rw [hp1]; ring
  · subst hj; subst hε
    rw [hwt3, expSumTripleVal_odd_eq hF 1 (by decide : Odd 3), hstar_odd, Nat.cast_sub (by omega)]
    push_cast; rw [hp3]; ring
  · subst hj; subst hε
    rw [hwt3, expSumTripleVal_odd_eq hF (-1) (by decide : Odd 3), hstar_odd]
    push_cast; rw [hp3]; ring

/-- **Complete five-weight distribution of `codeC1 F π`** over $\mathbb{F}_{3^m}$ for $m > 1$ odd
with $3 \nmid m$. -/
theorem c002_weightDistribution {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {π : F}
    {m : ℕ} (hm1 : 1 < m) (hm_odd : Odd m) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    let W := (codeC1 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution
    W 0 = 1 ∧
    W (2 * 3 ^ (m - 1)) = 2 * (nExpSumEven 3 F 0 + nExpSumEven 3 F 2 + nExpSumEven 3 F 4) ∧
    W (2 * 3 ^ (m - 1) - 2 * 3 ^ ((m - 1) / 2)) = nExpSum 3 F 1 1 ∧
    W (2 * 3 ^ (m - 1) + 2 * 3 ^ ((m - 1) / 2)) = nExpSum 3 F (-1) 1 ∧
    W (2 * 3 ^ (m - 1) - 2 * 3 ^ ((m + 1) / 2)) = nExpSum 3 F 1 3 ∧
    W (2 * 3 ^ (m - 1) + 2 * 3 ^ ((m + 1) / 2)) = nExpSum 3 F (-1) 3 ∧
    ∀ w : ℕ, w ∉ ({0, 2 * 3 ^ (m - 1), 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m - 1) / 2),
        2 * 3 ^ (m - 1) + 2 * 3 ^ ((m - 1) / 2), 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m + 1) / 2),
        2 * 3 ^ (m - 1) + 2 * 3 ^ ((m + 1) / 2)} : Set ℕ) → W w = 0 := by
  classical
  intro W
  have hm5 := five_le_of_one_lt_odd_not_dvd_three hm1 hm_odd hm3
  have hinj := codeC1Map_injective F hm5 hF hπ
  obtain ⟨ho1, ho2, ho3, ho4, ho5⟩ := c002_weights_strict_order hm1 hm_odd hm3
  have hW_eq (w : ℕ) : W w = #{α : Fin 3 → F | hammingNorm (codeC1Map F π α) = w} :=
    weightDistribution_codeC1_eq_card_filter F hm5 hF hπ w
  have h0_iff (α : Fin 3 → F) : hammingNorm (codeC1Map F π α) = 0 ↔ α = 0 := by
    rw [hammingNorm_eq_zero, map_eq_zero_iff _ hinj]
  have hclass {α : Fin 3 → F} (hα : α ≠ 0) :
      ∃ ε ∈ ({1, -1} : Finset ℤ), ∃ j ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
        α ∈ expSumTriplesSet 3 F ε j :=
    mem_expSumTriplesSet_of_ne_zero (p := 3) (by decide) hm_odd hm3 hF hα
  have hwt_val {ε : ℤ} {j : ℕ} {α : Fin 3 → F} (hmem : α ∈ expSumTriplesSet 3 F ε j) :=
    hammingNorm_codeC1Map_of_mem_expSumTriplesSet hm1 hm_odd hm3 hF hπ hmem
  have hodd_filter (ε₀ : ℤ) (hε₀ : ε₀ = 1 ∨ ε₀ = -1) (j₀ w₀ : ℕ) (hw₀ : 0 < w₀)
      (heval : ∀ α, α ∈ expSumTriplesSet 3 F ε₀ j₀ → hammingNorm (codeC1Map F π α) = w₀)
      (hother : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ j ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
        (ε, j) ≠ (ε₀, j₀) → ∀ α ∈ expSumTriplesSet 3 F ε j,
          hammingNorm (codeC1Map F π α) ≠ w₀) :
      (Finset.univ.filter fun α : Fin 3 → F ↦ hammingNorm (codeC1Map F π α) = w₀) =
        expSumTriplesSet 3 F ε₀ j₀ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hw ↦ ?_, heval α⟩
    have hα0 : α ≠ 0 := fun h0 ↦ by rw [(h0_iff α).mpr h0] at hw; omega
    obtain ⟨ε, hε, j, hj, hm'⟩ := hclass hα0
    by_cases heq : (ε, j) = (ε₀, j₀)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hm'
    · exact absurd hw (hother ε hε j hj heq α hm')
  have hother_check {ε : ℤ} (hε : ε ∈ ({1, -1} : Finset ℤ)) {j : ℕ}
      (hj : j ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) {α : Fin 3 → F}
      (hm' : α ∈ expSumTriplesSet 3 F ε j) :
      (j = 0 ∨ j = 2 ∨ j = 4) ∧ hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1) ∨
      j = 1 ∧ ε = 1 ∧ hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m - 1) / 2) ∨
      j = 1 ∧ ε = -1 ∧ hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1) + 2 * 3 ^ ((m - 1) / 2) ∨
      j = 3 ∧ ε = 1 ∧ hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1) - 2 * 3 ^ ((m + 1) / 2) ∨
      j = 3 ∧ ε = -1 ∧ hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1) + 2 * 3 ^ ((m + 1) / 2) := by
    have hv := hwt_val hm'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hε hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨Or.inl rfl, hv.1 (by decide)⟩
    · rcases hε with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl, hv.2.1 rfl rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hv.2.2.1 rfl rfl⟩))
    · exact Or.inl ⟨Or.inr (Or.inl rfl), hv.1 (by decide)⟩
    · rcases hε with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hv.2.2.2.1 rfl rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hv.2.2.2.2 rfl rfl⟩)))
    · exact Or.inl ⟨Or.inr (Or.inr rfl), hv.1 (by decide)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW_eq 0]
    have hf0 : (Finset.univ.filter fun α : Fin 3 → F ↦ hammingNorm (codeC1Map F π α) = 0) =
        {0} := by ext α; simp [h0_iff]
    rw [hf0, Finset.card_singleton]
  · rw [hW_eq]
    let S : Finset (ℤ × ℕ) := ({1, -1} : Finset ℤ) ×ˢ ({0, 2, 4} : Finset ℕ)
    have hfilt_ev : (Finset.univ.filter fun α : Fin 3 → F ↦
          hammingNorm (codeC1Map F π α) = 2 * 3 ^ (m - 1)) =
        S.biUnion (fun x ↦ expSumTriplesSet 3 F x.1 x.2) := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, S]
      refine ⟨fun hw ↦ ?_, ?_⟩
      · have hα0 : α ≠ 0 := fun h0 ↦ by rw [(h0_iff α).mpr h0] at hw; omega
        obtain ⟨ε, hε, j, hj, hm'⟩ := hclass hα0
        rcases hother_check hε hj hm' with ⟨hjev, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ |
          ⟨_, _, h5⟩
        · exact ⟨(ε, j), ⟨hε, by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hjev⟩,
            hm'⟩
        · omega
        · omega
        · omega
        · omega
      · rintro ⟨⟨ε, j⟩, ⟨_, hj⟩, hm'⟩
        dsimp only at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> exact (hwt_val hm').1 (by decide)
    have hdisj : (S : Set (ℤ × ℕ)).PairwiseDisjoint (fun x ↦ expSumTriplesSet 3 F x.1 x.2) := by
      rintro ⟨ε₁, j₁⟩ hx₁ ⟨ε₂, j₂⟩ hx₂ hne
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        S] at hx₁ hx₂
      exact disjoint_expSumTriplesSet hm_odd hF hx₁.1 hx₂.1
        (by by_contra h; apply hne; ext <;> omega)
    rw [hfilt_ev, Finset.card_biUnion hdisj]
    change ∑ x ∈ ({1, -1} : Finset ℤ) ×ˢ ({0, 2, 4} : Finset ℕ), nExpSum 3 F x.1 x.2 = _
    rw [Finset.sum_product]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      show (1 : ℤ) ≠ -1 by decide]
    rw [← nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 0),
      ← nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 2),
      ← nExpSum_one_eq_neg_one (p := 3) (by decide) hm_odd hF (by decide : Even 4),
      ← nExpSumEven_def, ← nExpSumEven_def, ← nExpSumEven_def]
    ring
  · rw [hW_eq, hodd_filter 1 (Or.inl rfl) 1 _ (by omega)
      (fun _ hm' ↦ (hwt_val hm').2.1 rfl rfl) (fun ε hε j hj hne α hm' ↦ by
        rcases hother_check hε hj hm' with
          ⟨_, h⟩ | ⟨rfl, rfl, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        all_goals first | exact absurd rfl hne | omega), ← nExpSum_def]
  · rw [hW_eq, hodd_filter (-1) (Or.inr rfl) 1 _ (by omega)
      (fun _ hm' ↦ (hwt_val hm').2.2.1 rfl rfl) (fun ε hε j hj hne α hm' ↦ by
        rcases hother_check hε hj hm' with
          ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨rfl, rfl, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        all_goals first | exact absurd rfl hne | omega), ← nExpSum_def]
  · rw [hW_eq, hodd_filter 1 (Or.inl rfl) 3 _ (by omega)
      (fun _ hm' ↦ (hwt_val hm').2.2.2.1 rfl rfl) (fun ε hε j hj hne α hm' ↦ by
        rcases hother_check hε hj hm' with
          ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, rfl, _⟩ | ⟨_, _, h⟩
        all_goals first | exact absurd rfl hne | omega), ← nExpSum_def]
  · rw [hW_eq, hodd_filter (-1) (Or.inr rfl) 3 _ (by omega)
      (fun _ hm' ↦ (hwt_val hm').2.2.2.2 rfl rfl) (fun ε hε j hj hne α hm' ↦ by
        rcases hother_check hε hj hm' with
          ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, rfl, _⟩
        all_goals first | exact absurd rfl hne | omega), ← nExpSum_def]
  · intro w hw
    rw [hW_eq w, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro α hα
    have hw_eq := (Finset.mem_filter.mp hα).2
    by_cases hα0 : α = 0
    · rw [(h0_iff α).mpr hα0] at hw_eq
      exact hw (by simp [← hw_eq])
    · obtain ⟨ε, hε, j, hj, hm'⟩ := hclass hα0
      rcases hother_check hε hj hm' with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        exact hw (by simp [← hw_eq, h])

end TheoremC002

/-! ### 4. Section 3.4: Explicit $m = 5$ multiplicities and Example 1 (`GaloisField 3 5`) -/

section Example1

local instance instFactPrimeThreeEx1 : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Explicit exponential-sum multiplicities and `solCountFive` for any field $F$ over
$\mathbb{F}_3$ of cardinality $3^5 = 243$. -/
theorem nExpSum_of_card_eq_three_pow_five {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (hF : Fintype.card F = 3 ^ 5) :
    nExpSumEven 3 F 0 = 4586868 ∧
    nExpSumEven 3 F 2 = 283140 ∧
    nExpSumEven 3 F 4 = 121 ∧
    nExpSum 3 F 1 1 = 2548260 ∧
    nExpSum 3 F (-1) 1 = 2038608 ∧
    nExpSum 3 F 1 3 = 14520 ∧
    nExpSum 3 F (-1) 3 = 7260 ∧
    solCountFive F = 2332881 := by
  have hc := cq002 (F := F) (m := 5) (by decide) ⟨2, rfl⟩ (by decide) hF
  have hm5 := m05_solCountFive_eq (F := F) (m := 5) ⟨2, rfl⟩ (by decide) hF
  have ha0 : ef002DistCoeff 3 5 0 = 9173736 := by decide
  have ha1 : ef002DistCoeff 3 5 1 = 5153148 := by decide
  have hA : cq002AuxA 5 = 568458 := by rw [cq002AuxA_def, ha0, ha1]; norm_num
  have hB : cq002AuxB 5 = 585882 := by rw [cq002AuxB_def, ha0, ha1]; norm_num
  rcases hc with ⟨h0, h4, h2, h13, hm13, h11, hm11⟩
  rw [ha0] at h0 h13 hm13
  rw [ha1] at h13 hm13 h11 hm11
  rw [hA, hB] at h4 h2
  have hn4Q : (nExpSumEven 3 F 4 : ℚ) = 121 := by norm_num at h4; linarith
  have hn2Q : (nExpSumEven 3 F 2 : ℚ) = 283140 := by norm_num at h2; linarith
  have hn0Q : (nExpSumEven 3 F 0 : ℚ) = 4586868 := by norm_num at h0; linarith
  rw [hn4Q] at h13 hm13
  rw [hn2Q] at h11 hm11
  have hn13Q : (nExpSum 3 F 1 3 : ℚ) = 14520 := by norm_num at h13; linarith
  have hnm13Q : (nExpSum 3 F (-1) 3 : ℚ) = 7260 := by norm_num at hm13; linarith
  have hn11Q : (nExpSum 3 F 1 1 : ℚ) = 2548260 := by norm_num at h11; linarith
  have hnm11Q : (nExpSum 3 F (-1) 1 : ℚ) = 2038608 := by norm_num at hm11; linarith
  rw [hn11Q, hnm11Q, hn13Q, hnm13Q] at hm5
  have hsolQ : (solCountFive F : ℚ) = 2332881 := by norm_num at hm5; exact hm5
  exact ⟨by exact_mod_cast hn0Q, by exact_mod_cast hn2Q, by exact_mod_cast hn4Q,
    by exact_mod_cast hn11Q, by exact_mod_cast hnm11Q, by exact_mod_cast hn13Q,
    by exact_mod_cast hnm13Q, by exact_mod_cast hsolQ⟩

/-- Specialization of `nExpSum_of_card_eq_three_pow_five` to `GaloisField 3 5`. -/
theorem nExpSum_galoisField_three_five :
    let _ : Fintype (GaloisField 3 5) := Fintype.ofFinite (GaloisField 3 5)
    nExpSumEven 3 (GaloisField 3 5) 0 = 4586868 ∧
    nExpSumEven 3 (GaloisField 3 5) 2 = 283140 ∧
    nExpSumEven 3 (GaloisField 3 5) 4 = 121 ∧
    nExpSum 3 (GaloisField 3 5) 1 1 = 2548260 ∧
    nExpSum 3 (GaloisField 3 5) (-1) 1 = 2038608 ∧
    nExpSum 3 (GaloisField 3 5) 1 3 = 14520 ∧
    nExpSum 3 (GaloisField 3 5) (-1) 3 = 7260 ∧
    solCountFive (GaloisField 3 5) = 2332881 := by
  intro _
  have hcard : Fintype.card (GaloisField 3 5) = 3 ^ 5 := by
    rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card 3 (n := 5) (by decide)
  exact nExpSum_of_card_eq_three_pow_five hcard

/-- **Weight distribution of `codeC1` over `GaloisField 3 5`** ($m = 5, p = 3, q = 243$): there
exists a primitive element $\pi$, and for every primitive element $\pi$ of `GaloisField 3 5` the
cyclic code `codeC1 (GaloisField 3 5) π` has weight distribution $A_0 = 1$,
$A_{162} = 9740258$, $A_{144} = 2548260$, $A_{180} = 2038608$, $A_{108} = 14520$, $A_{216} = 7260$,
and $A_w = 0$ for all other weights $w$. -/
theorem example_codeC1_m5 :
    let _ : Fintype (GaloisField 3 5) := Fintype.ofFinite (GaloisField 3 5)
    (∃ π : GaloisField 3 5, IsPrimitiveRoot π (Fintype.card (GaloisField 3 5) - 1)) ∧
    ∀ π : GaloisField 3 5, IsPrimitiveRoot π (Fintype.card (GaloisField 3 5) - 1) →
      let W := (codeC1 (GaloisField 3 5) π :
        Set (Fin (Fintype.card (GaloisField 3 5) - 1) → ZMod 3)).weightDistribution
      W 0 = 1 ∧
      W 162 = 9740258 ∧
      W 144 = 2548260 ∧
      W 180 = 2038608 ∧
      W 108 = 14520 ∧
      W 216 = 7260 ∧
      ∀ w : ℕ, w ∉ ({0, 162, 144, 180, 108, 216} : Set ℕ) → W w = 0 := by
  intro _
  have hcard : Fintype.card (GaloisField 3 5) = 3 ^ 5 := by
    rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card 3 (n := 5) (by decide)
  obtain ⟨π₀, hπ₀, _⟩ := exists_codeC1_codeC2_galoisField_three_five
  refine ⟨⟨π₀, hπ₀⟩, fun π hπ ↦ ?_⟩
  obtain ⟨hn0, hn2, hn4, hn11, hnm11, hn13, hnm13, _⟩ := nExpSum_of_card_eq_three_pow_five hcard
  have hdist := c002_weightDistribution (F := GaloisField 3 5) (π := π) (m := 5)
    (by decide) ⟨2, rfl⟩ (by decide) hcard hπ
  dsimp only at hdist ⊢
  rw [hn0, hn2, hn4, hn11, hnm11, hn13, hnm13,
    show 2 * (4586868 + 283140 + 121) = 9740258 by decide,
    show 2 * 3 ^ (5 - 1) - 2 * 3 ^ ((5 - 1) / 2) = 144 by decide,
    show 2 * 3 ^ (5 - 1) + 2 * 3 ^ ((5 - 1) / 2) = 180 by decide,
    show 2 * 3 ^ (5 - 1) - 2 * 3 ^ ((5 + 1) / 2) = 108 by decide,
    show 2 * 3 ^ (5 - 1) + 2 * 3 ^ ((5 + 1) / 2) = 216 by decide,
    show 2 * 3 ^ (5 - 1) = 162 by decide] at hdist
  exact hdist

end Example1

end Papers.arxiv_1302_0394
