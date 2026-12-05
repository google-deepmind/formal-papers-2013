module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Murphy, Eyvindur Ari Palsson, and
   Giorgis Petridis, "The Cardinality of Sumsets: Different Summands", arXiv:1309.2191 (v3),
   https://arxiv.org/abs/1309.2191. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_2191.MainEqual

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FinCases

/-!
# Main Sumset Cardinality Bound (Theorem 1.3) and Large-`h` Asymptotics

This module deduces Theorem 1.3 (`main.tex:119–126, 210–229`) from Proposition 3.1 via rational
approximation and Cartesian product scaling, proves the large-`h` asymptotic behavior of
`(1 - 1 / h) ^ (h - 1) / h` (Note after Theorem 1.3, `main.tex:128–130`), and exhibits a concrete
non-degenerate witness in `ZMod 16`:

* `Papers.«arxiv-1309.2191».theorem_main_quantitative`: quantitative Theorem 1.3 for arbitrary
  positive real growth parameters `α_1, ..., α_h > 0`.
* `Papers.«arxiv-1309.2191».theorem_main`: asymptotic `1 + o_{m → ∞}(1)` form of Theorem 1.3.
* `Papers.«arxiv-1309.2191».tendsto_main_const_exp`,
  `Papers.«arxiv-1309.2191».theorem_main_large_h_ratio`: large-`h` limit
  `(1 - 1 / h) ^ (h - 1) → exp (-1)` and constant ratio convergence to `1`.
* `Papers.«arxiv-1309.2191».exists_nontrivial_main_theorem_witness`: concrete non-degenerate
  intended-domain witness in `ZMod 16` satisfying all hypotheses of `main_equal_quantitative` and
  `theorem_main_quantitative` and instantiating `HypercubeGraph.restrictedAdditionGraph`.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 1 (Theorem 1.3,
  `main.tex:119–126`, and Note after Theorem 1.3, `main.tex:128–130`) and Section 3 (deduction of
  Theorem 1.3, `main.tex:210–229`).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1309_2191

universe u

private lemma finset_sum_eq_empty_of_exists_empty {M : Type*} [AddCommGroup M] [DecidableEq M]
    {h : ℕ} (B : Fin h → Finset M) {i : Fin h} (hi : B i = ∅) :
    Finset.univ.sum B = ∅ := by
  rw [← Finset.add_sum_erase Finset.univ B (Finset.mem_univ i), hi, Finset.empty_add]

/-! ### Theorem 1.3 (`main.tex:119–126, 210–229`) -/

private lemma sum_product_finset {M₁ M₂ : Type*} [AddCommGroup M₁] [DecidableEq M₁]
    [AddCommGroup M₂] [DecidableEq M₂] {h : ℕ}
    (B₁ : Fin h → Finset M₁) (B₂ : Fin h → Finset M₂) (I : Finset (Fin h)) :
    I.sum (fun i ↦ B₁ i ×ˢ B₂ i) = I.sum B₁ ×ˢ I.sum B₂ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    ext ⟨x, y⟩
    simp [Finset.mem_zero]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih,
      Finset.product_add_product_comm]

private lemma sum_single_icc_eq_piFinset {h : ℕ} (n : Fin h → ℕ) (I : Finset (Fin h)) :
    I.sum (fun i ↦ (Finset.Icc (1 : ℤ) (n i : ℤ)).image (Pi.single i)) =
      Fintype.piFinset fun j : Fin h ↦ if j ∈ I then Finset.Icc (1 : ℤ) (n j : ℤ) else {0} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    ext x
    simp only [Finset.sum_empty, Fintype.mem_piFinset, Finset.notMem_empty, ↓reduceIte,
      Finset.mem_singleton, Finset.mem_zero, funext_iff, Pi.zero_apply]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, ih]
    ext x
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_Icc, Fintype.mem_piFinset,
      Finset.mem_insert]
    constructor
    · rintro ⟨u, ⟨k, hk, rfl⟩, v, hv, rfl⟩ j
      have hvj := hv j
      by_cases hj : j = i
      · subst hj
        simp only [hi, ↓reduceIte, Finset.mem_singleton] at hvj
        simp [hvj, hk]
      · simp only [hj, false_or, Pi.add_apply, Pi.single_eq_of_ne hj, zero_add]
        exact hvj
    · intro hx
      refine ⟨Pi.single i (x i), ⟨x i, ?_, rfl⟩, Function.update x i 0, ?_, ?_⟩
      · have hxi := hx i
        simp only [true_or, ↓reduceIte, Finset.mem_Icc] at hxi
        exact hxi
      · intro j
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · have hxj := hx j
          simp only [hj, false_or] at hxj
          rw [Function.update_of_ne hj]
          exact hxj
      · ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]

private lemma sum_single_icc_card {h : ℕ} (n : Fin h → ℕ) :
    (Finset.univ.sum (fun i ↦ (Finset.Icc (1 : ℤ) (n i : ℤ)).image (Pi.single i))).card =
      ∏ i : Fin h, n i := by
  have hpi := sum_single_icc_eq_piFinset n Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at hpi
  rw [hpi, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Icc]
  omega

/-- Quantitative Theorem 1.3 (`main.tex:119–126, 210–229`): for `1 ≤ h`, `2 ≤ m`, positive
real numbers `α_1, ..., α_h`, and finite sets `A, B_1, ..., B_h` in a commutative group `M` with
`|A| = m` and `|A + B_i| ≤ α_i m` for all `i`,
`|A + B_1 + ... + B_h| ≤ (1 + mainErrorTerm h m) * ((1 - 1/h)^(h-1)/h) * (∏ i, α_i) * m^(2 - 1/h)`.
-/
theorem theorem_main_quantitative {M : Type*} [AddCommGroup M] [DecidableEq M]
    {h m : ℕ} (hh : 1 ≤ h) (hm : 2 ≤ m) (α : Fin h → ℝ) (hα : ∀ i : Fin h, 0 < α i)
    (A : Finset M) (B : Fin h → Finset M)
    (hA : A.card = m) (hB : ∀ i : Fin h, ((A + B i).card : ℝ) ≤ α i * (m : ℝ)) :
    ((A + Finset.univ.sum B).card : ℝ) ≤
      (1 + mainErrorTerm h m) *
        (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * (∏ i : Fin h, α i) *
          (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
  by_cases hB_ne : ∀ i : Fin h, (B i).Nonempty
  · have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hAB_pos : ∀ i : Fin h, 0 < (A + B i).card :=
      fun i ↦ (hA_ne.add (hB_ne i)).card_pos
    let q : Fin h → ℚ := fun i ↦ ((A + B i).card : ℚ) / (m : ℚ)
    have hm_pos_rat : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
    have hq_pos : ∀ i : Fin h, 0 < q i :=
      fun i ↦ div_pos (Nat.cast_pos.mpr (hAB_pos i)) hm_pos_rat
    let a : Fin h → ℕ := fun i ↦ (q i).num.natAbs
    let b : Fin h → ℕ := fun i ↦ (q i).den
    have ha_cast : ∀ i : Fin h, (a i : ℤ) = (q i).num := fun i ↦
      Int.natAbs_of_nonneg (Rat.num_pos.mpr (hq_pos i)).le
    have ha_pos : ∀ i : Fin h, 0 < a i := fun i ↦ by
      have : (0 : ℤ) < (a i : ℤ) := by rw [ha_cast i]; exact Rat.num_pos.mpr (hq_pos i)
      exact_mod_cast this
    have hb_pos : ∀ i : Fin h, 0 < b i := fun i ↦ (q i).den_pos
    have hq_eq : ∀ i : Fin h, q i = (a i : ℚ) / (b i : ℚ) := by
      intro i
      rw [← Rat.num_div_den (q i)]
      have hnum : ((q i).num : ℚ) = (a i : ℚ) := by exact_mod_cast (ha_cast i).symm
      rw [hnum]
    let n : Fin h → ℕ := fun i ↦ b i * ∏ j ∈ Finset.univ.erase i, a j
    let α' : ℚ := ∏ j : Fin h, (a j : ℚ)
    have hα'_pos : 0 < α' := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (ha_pos j)
    have hn_pos : ∀ i : Fin h, 0 < n i := fun i ↦
      Nat.mul_pos (hb_pos i) (Finset.prod_pos fun j _ ↦ ha_pos j)
    have hnq_eq : ∀ i : Fin h, (n i : ℚ) * q i = α' := by
      intro i
      rw [hq_eq i]
      have hb_ne : (b i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hb_pos i).ne'
      dsimp only [n, α']
      push_cast
      calc ((b i : ℚ) * ∏ j ∈ Finset.univ.erase i, (a j : ℚ)) * ((a i : ℚ) / (b i : ℚ))
          = (a i : ℚ) * ∏ j ∈ Finset.univ.erase i, (a j : ℚ) := by
              field_simp [hb_ne]
        _ = ∏ j : Fin h, (a j : ℚ) :=
            Finset.mul_prod_erase Finset.univ (fun j ↦ (a j : ℚ)) (Finset.mem_univ i)
    let T : Fin h → Finset (Fin h → ℤ) :=
      fun i ↦ (Finset.Icc (1 : ℤ) (n i : ℤ)).image (Pi.single i)
    let A' : Finset (M × (Fin h → ℤ)) := A ×ˢ {(0 : Fin h → ℤ)}
    let B' : Fin h → Finset (M × (Fin h → ℤ)) := fun i ↦ B i ×ˢ T i
    have hA'_card : A'.card = m := by
      rw [Finset.card_product, Finset.card_singleton, mul_one, hA]
    have hT_card : ∀ i : Fin h, (T i).card = n i := by
      intro i
      dsimp only [T]
      rw [Finset.card_image_of_injective _ (Pi.single_injective i), Int.card_Icc]
      omega
    have hB'_bound : ∀ i : Fin h, ((A' + B' i).card : ℝ) ≤ (α' : ℝ) * (m : ℝ) := by
      intro i
      have hprod_eq : A' + B' i = (A + B i) ×ˢ T i := by
        dsimp only [A', B']
        rw [Finset.product_add_product_comm]
        have h0T : ({(0 : Fin h → ℤ)} : Finset (Fin h → ℤ)) + T i = T i := by
          change (0 : Finset (Fin h → ℤ)) + T i = T i
          exact zero_add (T i)
        rw [h0T]
      have hcard_rat : (((A' + B' i).card : ℕ) : ℚ) = α' * (m : ℚ) := by
        rw [hprod_eq, Finset.card_product, hT_card i]
        push_cast
        have hABq : ((A + B i).card : ℚ) = q i * (m : ℚ) := by
          dsimp only [q]
          rw [div_mul_cancel₀ _ hm_pos_rat.ne']
        rw [hABq]
        calc q i * (m : ℚ) * (n i : ℚ)
            = ((n i : ℚ) * q i) * (m : ℚ) := by ring
          _ = α' * (m : ℚ) := by rw [hnq_eq i]
      have hcard_real : ((A' + B' i).card : ℝ) = (α' : ℝ) * (m : ℝ) := by
        exact_mod_cast hcard_rat
      exact hcard_real.le
    have h_eq_bound := main_equal_quantitative hh hm hα'_pos A' B' hA'_card hB'_bound
    have hsum_B'_eq : Finset.univ.sum B' = Finset.univ.sum B ×ˢ Finset.univ.sum T :=
      sum_product_finset B T Finset.univ
    have hAB'_sum_eq : A' + Finset.univ.sum B' = (A + Finset.univ.sum B) ×ˢ Finset.univ.sum T := by
      dsimp only [A']
      rw [hsum_B'_eq, Finset.product_add_product_comm]
      have h0S : ({(0 : Fin h → ℤ)} : Finset (Fin h → ℤ)) + Finset.univ.sum T =
          Finset.univ.sum T := by
        change (0 : Finset (Fin h → ℤ)) + Finset.univ.sum T = Finset.univ.sum T
        exact zero_add _
      rw [h0S]
    have hlhs_card :
        ((A' + Finset.univ.sum B').card : ℝ) =
          ((A + Finset.univ.sum B).card : ℝ) * (∏ i : Fin h, (n i : ℝ)) := by
      rw [hAB'_sum_eq, Finset.card_product, sum_single_icc_card n]
      push_cast
      rfl
    have hα'_pow :
        (α' : ℝ) ^ h = (∏ i : Fin h, (n i : ℝ)) * (∏ i : Fin h, (q i : ℝ)) := by
      have hq : (α' : ℚ) ^ h = (∏ i : Fin h, (n i : ℚ)) * (∏ i : Fin h, q i) := by
        calc (α' : ℚ) ^ h
            = ∏ _i : Fin h, α' := by simp [Finset.prod_const]
          _ = ∏ i : Fin h, ((n i : ℚ) * q i) := Finset.prod_congr rfl fun i _ ↦ (hnq_eq i).symm
          _ = (∏ i : Fin h, (n i : ℚ)) * (∏ i : Fin h, q i) := Finset.prod_mul_distrib
      exact_mod_cast hq
    have hq_le_α : (∏ i : Fin h, (q i : ℝ)) ≤ ∏ i : Fin h, α i := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ (Rat.cast_pos.mpr (hq_pos i)).le) fun i _ ↦ ?_
      have hm_pos_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq_real : (q i : ℝ) = ((A + B i).card : ℝ) / (m : ℝ) := by
        dsimp only [q]
        push_cast
        rfl
      rw [hq_real, div_le_iff₀ hm_pos_real]
      exact hB i
    have hprod_n_pos : 0 < ∏ i : Fin h, (n i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hn_pos i)
    have herr_nonneg : 0 ≤ 1 + mainErrorTerm h m := by linarith [mainErrorTerm_nonneg hh hm]
    have h1h_nonneg : 0 ≤ (1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have : 1 / (h : ℝ) ≤ 1 := div_le_one_of_le₀ hh1 (by positivity)
      have : 0 ≤ 1 - 1 / (h : ℝ) := by linarith
      positivity
    have hm_pow_nonneg : 0 ≤ (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)) := by positivity
    have hbound_prod :
        ((A + Finset.univ.sum B).card : ℝ) * (∏ i : Fin h, (n i : ℝ)) ≤
          ((1 + mainErrorTerm h m) *
            (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * (∏ i : Fin h, α i) *
              (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)))) * (∏ i : Fin h, (n i : ℝ)) := by
      rw [← hlhs_card]
      refine h_eq_bound.trans ?_
      rw [hα'_pow]
      have hα_prod_le :
          (∏ i : Fin h, (n i : ℝ)) * (∏ i : Fin h, (q i : ℝ)) ≤
            (∏ i : Fin h, (n i : ℝ)) * (∏ i : Fin h, α i) :=
        mul_le_mul_of_nonneg_left hq_le_α hprod_n_pos.le
      calc (1 + mainErrorTerm h m) *
            (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) *
              ((∏ i : Fin h, (n i : ℝ)) * (∏ i : Fin h, (q i : ℝ))) *
              (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)))
          ≤ (1 + mainErrorTerm h m) *
              (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) *
                ((∏ i : Fin h, (n i : ℝ)) * (∏ i : Fin h, α i)) *
                (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
              gcongr
        _ = ((1 + mainErrorTerm h m) *
              (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * (∏ i : Fin h, α i) *
                (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)))) * (∏ i : Fin h, (n i : ℝ)) := by ring
    exact le_of_mul_le_mul_right hbound_prod hprod_n_pos
  · push Not at hB_ne
    obtain ⟨i, hi_emp⟩ := hB_ne
    have hsum_emp : Finset.univ.sum B = ∅ := finset_sum_eq_empty_of_exists_empty B hi_emp
    rw [hsum_emp, Finset.add_empty, Finset.card_empty, Nat.cast_zero]
    have herr : 0 ≤ 1 + mainErrorTerm h m := by linarith [mainErrorTerm_nonneg hh hm]
    have h1h : 0 ≤ 1 - 1 / (h : ℝ) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have : 1 / (h : ℝ) ≤ 1 := div_le_one_of_le₀ hh1 (by positivity)
      linarith
    have hprod_nonneg : 0 ≤ ∏ i : Fin h, α i := Finset.prod_nonneg fun j _ ↦ (hα j).le
    positivity

/-- Asymptotic `1 + o_{m → ∞}(1)` form of Theorem 1.3 (`main.tex:119–126`): for every `h ≥ 1`,
positive real tuple `α : Fin h → ℝ`, and `ε > 0`, there exists `M₀` such that for all `m ≥ M₀`,
commutative groups `M`, and finite sets `A, B_1, ..., B_h ⊆ M` with `|A| = m` and
`|A + B_i| ≤ α_i m`,
`|A + B_1 + ... + B_h| ≤ (1 + ε) * ((1 - 1/h)^(h-1)/h) * (∏ i, α_i) * m^(2 - 1/h)`. -/
theorem theorem_main {h : ℕ} (hh : 1 ≤ h) (α : Fin h → ℝ) (hα : ∀ i : Fin h, 0 < α i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ {M : Type u} [AddCommGroup M] [DecidableEq M]
      (A : Finset M) (B : Fin h → Finset M),
      A.card = m → (∀ i : Fin h, ((A + B i).card : ℝ) ≤ α i * (m : ℝ)) →
      ((A + Finset.univ.sum B).card : ℝ) ≤
        (1 + ε) *
          (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * (∏ i : Fin h, α i) *
            (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
  obtain ⟨M₁, hM₁⟩ :=
    Filter.eventually_atTop.mp ((tendsto_mainErrorTerm_zero h hh).eventually (Iio_mem_nhds hε))
  refine ⟨max 2 M₁, fun m hm M _ _ A B hA hB ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left 2 M₁).trans hm
  have hm1 : M₁ ≤ m := (le_max_right 2 M₁).trans hm
  have hquant := theorem_main_quantitative hh hm2 α hα A B hA hB
  have hle : 1 + mainErrorTerm h m ≤ 1 + ε := by linarith [hM₁ m hm1]
  have hC_nonneg : 0 ≤ ((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * (∏ i : Fin h, α i) *
      (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)) := by
    have h1h : 0 ≤ 1 - 1 / (h : ℝ) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have : 1 / (h : ℝ) ≤ 1 := div_le_one_of_le₀ hh1 (by positivity)
      linarith
    have hprod_nonneg : 0 ≤ ∏ i : Fin h, α i := Finset.prod_nonneg fun j _ ↦ (hα j).le
    positivity
  exact hquant.trans (mul_le_mul_of_nonneg_right hle hC_nonneg)

/-! ### Large-`h` asymptotic constant (Note after Theorem 1.3, `main.tex:128–130`) -/

/-- The constant `(1 - 1 / h) ^ (h - 1)` converges to `exp (-1)` as `h → ∞`. -/
theorem tendsto_main_const_exp :
    Filter.Tendsto (fun h : ℕ ↦ (1 - 1 / (h : ℝ)) ^ (h - 1))
      Filter.atTop (nhds (Real.exp (-1))) := by
  have hpow : Filter.Tendsto (fun h : ℕ ↦ (1 + (-1 : ℝ) / (h : ℝ)) ^ h)
      Filter.atTop (nhds (Real.exp (-1))) :=
    Real.tendsto_one_add_div_pow_exp (-1)
  have hden : Filter.Tendsto (fun h : ℕ ↦ 1 - 1 / (h : ℝ)) Filter.atTop (nhds 1) := by
    have h1h : Filter.Tendsto (fun h : ℕ ↦ (1 : ℝ) / (h : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h1h
  have hdiv : Filter.Tendsto (fun h : ℕ ↦ (1 + (-1 : ℝ) / (h : ℝ)) ^ h / (1 - 1 / (h : ℝ)))
      Filter.atTop (nhds (Real.exp (-1))) := by
    simpa [Pi.div_def] using hpow.div hden one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with h hh
  have hh_ge : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hne : 1 - 1 / (h : ℝ) ≠ 0 := by
    have : 1 / (h : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh_ge
    linarith
  have hbase : 1 + (-1 : ℝ) / (h : ℝ) = 1 - 1 / (h : ℝ) := by ring
  rw [hbase]
  nth_rw 2 [← Nat.sub_add_cancel (by omega : 1 ≤ h)]
  rw [pow_succ, mul_div_cancel_right₀ _ hne]

/-- The ratio between the main theorem constant `(1 - 1 / h) ^ (h - 1) / h` and its large-`h`
approximation `exp (-1) / h` converges to `1` as `h → ∞` (`main.tex:128–130`). -/
theorem theorem_main_large_h_ratio :
    Filter.Tendsto
      (fun h : ℕ ↦ ((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) / (Real.exp (-1) / (h : ℝ)))
      Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun h : ℕ ↦ (1 - 1 / (h : ℝ)) ^ (h - 1) / Real.exp (-1))
      Filter.atTop (nhds 1) := by
    have h := tendsto_main_const_exp.div tendsto_const_nhds (Real.exp_ne_zero (-1))
    rwa [div_self (Real.exp_ne_zero (-1))] at h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with h hh
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hh_ne, Real.exp_ne_zero (-1)]

/-! ### Non-vacuity and intended-domain witnesses -/

/-- Concrete non-degenerate intended-domain witness in `ZMod 16` (`h = 2`, `m = 4`):
`A = {0, 1, 2, 3}`, `E = {0, 1}`, `B 0 = {0, 2}`, `B 1 = {0, 4}` satisfy all hypotheses of
`main_equal_quantitative` (`α_eq = 2`) and `theorem_main_quantitative` (`α = ![3/2, 2]`), with
`|A + B 0| = 6 > 4`, `|A + B 1| = 8 > 4`, `|A + B 0| ≠ |A + B 1|`, and active square-commutative
instantiation of `HypercubeGraph.restrictedAdditionGraph A E B` having nonempty layers `0` and
`2`. -/
theorem exists_nontrivial_main_theorem_witness :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : DecidableEq M)
      (A E : Finset M) (B : Fin 2 → Finset M) (α_eq : ℚ) (α : Fin 2 → ℝ),
      0 < α_eq ∧ (∀ i : Fin 2, 0 < α i) ∧
      A.card = 4 ∧ E ⊆ A ∧ E.Nonempty ∧ (A \ E).Nonempty ∧
      (∀ i : Fin 2, A.card < (A + B i).card) ∧
      (A + B 0).card ≠ (A + B 1).card ∧
      (∀ i : Fin 2, ((A + B i).card : ℝ) ≤ (α_eq : ℝ) * (A.card : ℝ)) ∧
      (∀ i : Fin 2, ((A + B i).card : ℝ) ≤ α i * (A.card : ℝ)) ∧
      (HypercubeGraph.restrictedAdditionGraph A E B).IsSquareCommutative ∧
      ((HypercubeGraph.restrictedAdditionGraph A E B).toLayeredGraph.layerSet 0).Nonempty ∧
      ((HypercubeGraph.restrictedAdditionGraph A E B).toLayeredGraph.layerSet
        ⟨2, Nat.lt_succ_self 2⟩).Nonempty := by
  let A : Finset (ZMod 16) := {0, 1, 2, 3}
  let E : Finset (ZMod 16) := {0, 1}
  let B : Fin 2 → Finset (ZMod 16) := fun i ↦ if i = 0 then {0, 2} else {0, 4}
  let α_eq : ℚ := 2
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then (3 : ℝ) / 2 else 2
  have hA_card : A.card = 4 := by decide
  have hEA : E ⊆ A := by decide
  have hE_ne : E.Nonempty := by decide
  have hAE_ne : (A \ E).Nonempty := by decide
  have hAB0_card : (A + B 0).card = 6 := by decide
  have hAB1_card : (A + B 1).card = 8 := by decide
  have hsum_mem0 : (2 : ZMod 16) ∈ A \ E := by decide
  have hsum_mem2 : (8 : ZMod 16) ∈
      (A + (Finset.univ : Finset (Fin 2)).sum B) \
        (E + (Finset.univ : Finset (Fin 2)).sum B) := by decide
  let G := HypercubeGraph.restrictedAdditionGraph A E B
  let v0 : G.V := ⟨∅, ⟨2, by simpa using hsum_mem0⟩⟩
  let v2 : G.V := ⟨Finset.univ, ⟨8, hsum_mem2⟩⟩
  have hv0_mem : v0 ∈ G.toLayeredGraph.layerSet 0 :=
    HypercubeGraph.mem_layerSet_toLayeredGraph_zero.mpr rfl
  have hv2_mem : v2 ∈ G.toLayeredGraph.layerSet ⟨2, Nat.lt_succ_self 2⟩ :=
    HypercubeGraph.mem_layerSet_toLayeredGraph_top.mpr rfl
  refine ⟨ZMod 16, inferInstance, inferInstance, A, E, B, α_eq, α,
    by norm_num [α_eq], ?_, hA_card, hEA, hE_ne, hAE_ne, ?_, ?_, ?_, ?_,
    HypercubeGraph.isSquareCommutative_restrictedAdditionGraph A E B,
    ⟨v0, hv0_mem⟩, ⟨v2, hv2_mem⟩⟩
  · intro i; fin_cases i <;> norm_num [α]
  · intro i
    fin_cases i
    · dsimp; rw [hA_card, hAB0_card]; omega
    · dsimp; rw [hA_card, hAB1_card]; omega
  · rw [hAB0_card, hAB1_card]; omega
  · intro i; fin_cases i <;> norm_num [α_eq, hA_card, hAB0_card, hAB1_card]
  · intro i; fin_cases i <;> norm_num [α, hA_card, hAB0_card, hAB1_card]

end Papers.arxiv_1309_2191
