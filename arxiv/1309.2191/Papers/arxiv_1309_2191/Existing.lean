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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_1309_2191.RuzsaBalister
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Existing Sumset Bounds and Ruzsa's Dense-Subset Bound

This module formalizes Sections 1 and 2 (Theorem 1.1, Eq. (2.1), and Ruzsa's dense-subset sumset
bound) of `main.tex` (`arXiv:1309.2191v3`):

* The intermediate sumset inequality Eq. (2.1) and Theorem 1.1.
* Ruzsa's dense-subset sumset bound (Section 2, `main.tex:184–186`), together with a boundary
  witness showing that the displayed inequality requires `ε ≤ 1` (and `2 ≤ h`) and the formalized
  bound under `2 ≤ h` and `0 < ε ≤ 1`.

## Main declarations

* `Papers.«arxiv-1309.2191».card_add_sum_le_rpow_mul`: Eq. (2.1).
* `Papers.«arxiv-1309.2191».card_add_sum_le`: Theorem 1.1.
* `Papers.«arxiv-1309.2191».exists_dense_subset_sumset_counterexample`: boundary witness for the
  unguarded dense-subset sumset bound when `ε > 1`.
* `Papers.«arxiv-1309.2191».exists_dense_subset_sumset_le`: dense-subset sumset bound for `2 ≤ h`
  and `0 < ε ≤ 1`.
* `Papers.«arxiv-1309.2191».exists_nondegenerate_sumset_witness`: concrete non-degenerate witness
  in `ℤ` jointly inhabiting the hypotheses and conclusions of the main bounds.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 1 (Theorem 1.1,
  `main.tex:98–103`) and Section 2 (Eq. (2.1), `main.tex:164–166`, and Ruzsa's dense-subset
  bound, `main.tex:184–186`).

## Formalization notes

See `Papers/arxiv-1309.2191/README.md`:
* Ruzsa's dense-subset sumset bound (Section 2, `main.tex:184–186`) states that for any `ε > 0`
  there exists nonempty `X ⊆ A` with `|X| > (1 - ε) |A|` and
  `|X + ∑ B| ≤ ((h ε^{1-h} - 1) / (h - 1)) (∏ α_i) |X| ≤ 2 ε^{1-h} (∏ α_i) |X|`.
  The displayed multipliers implicitly assume `2 ≤ h` and `ε ≤ 1`: for `h = 2`, `ε = 3`, `A = {0}`,
  `B_0 = B_1 = {0}`, and `α_i = 1`, every nonempty `X ⊆ A` satisfies `|X| > (1 - ε)|A|` while
  `((h ε^{1-h} - 1)/(h - 1)) = -1/3 < 1` and `2 ε^{1-h} = 2/3 < 1`
  (`exists_dense_subset_sumset_counterexample`). Both inequalities hold for `2 ≤ h` and
  `0 < ε ≤ 1` (`exists_dense_subset_sumset_le`).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1309_2191

/-! ### Eq. (2.1) and Theorem 1.1 (`main.tex:98–103, 164–166`) -/

/-- Intermediate sumset inequality (Eq. (2.1), `main.tex:164–166`): specialization of
`card_add_subset_sum_le` to `C = ∑ i, B_i`. -/
theorem card_add_sum_le_rpow_mul {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) {α : Fin h → ℝ}
    (hα : ∀ i, 0 < α i) {M : Type*} [AddCommGroup M] [DecidableEq M]
    (A : Finset M) (B : Fin h → Finset M) (hA : A.card = m)
    (hAB : ∀ i, ((A + B i).card : ℝ) ≤ α i * (m : ℝ)) :
    ((A + Finset.univ.sum B).card : ℝ) ≤
      (∏ i : Fin h, α i) ^ ((1 : ℝ) / h) * (m : ℝ) *
        ((Finset.univ.sum B).card : ℝ) ^ (1 - (1 : ℝ) / h) :=
  card_add_subset_sum_le hh hm hα A B hA hAB Subset.rfl

/-- **Theorem 1.1** (`main.tex:98–103`):
for `1 ≤ h`, `1 ≤ m`, positive reals `α_1, ..., α_h`, and finite sets `A, B_1, ..., B_h` in an
abelian group `M` with `|A| = m` and `|A + B_i| ≤ α_i m`,
`|A + ∑ i, B_i| ≤ (∏ i, α_i) m^{2 - 1/h}`. -/
theorem card_add_sum_le {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) {α : Fin h → ℝ}
    (hα : ∀ i, 0 < α i) {M : Type*} [AddCommGroup M] [DecidableEq M]
    (A : Finset M) (B : Fin h → Finset M) (hA : A.card = m)
    (hAB : ∀ i, ((A + B i).card : ℝ) ≤ α i * (m : ℝ)) :
    ((A + Finset.univ.sum B).card : ℝ) ≤
      (∏ i : Fin h, α i) * (m : ℝ) ^ (2 - (1 : ℝ) / h) := by
  have h1 := card_add_sum_le_rpow_mul hh hm hα A B hA hAB
  obtain ⟨X, _, _, hX_main, h_sum_le, h_tail⟩ :=
    exists_subset_add_sum_card_le hh hm hα A B hA hAB
  have hsum_bound : ((Finset.univ.sum B).card : ℝ) ≤ (∏ i : Fin h, α i) * (m : ℝ) :=
    h_sum_le.trans (hX_main.trans h_tail)
  have hexp_nn : 0 ≤ 1 - (1 : ℝ) / h := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have : (1 : ℝ) / h ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  have hprod_pos : 0 < ∏ i : Fin h, α i := Finset.prod_pos fun i _ ↦ hα i
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2 : ((Finset.univ.sum B).card : ℝ) ^ (1 - (1 : ℝ) / h) ≤
      ((∏ i : Fin h, α i) * (m : ℝ)) ^ (1 - (1 : ℝ) / h) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hsum_bound hexp_nn
  rw [Real.mul_rpow hprod_pos.le hm_pos.le] at h2
  have hpre_nn : 0 ≤ (∏ i : Fin h, α i) ^ ((1 : ℝ) / h) * (m : ℝ) := by positivity
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hpre_nn)
  have hrhs_eq :
      (∏ i : Fin h, α i) ^ ((1 : ℝ) / h) * (m : ℝ) *
        ((∏ i : Fin h, α i) ^ (1 - (1 : ℝ) / h) * (m : ℝ) ^ (1 - (1 : ℝ) / h)) =
      (∏ i : Fin h, α i) * (m : ℝ) ^ (2 - (1 : ℝ) / h) := by
    have hp_rpow : (∏ i : Fin h, α i) ^ ((1 : ℝ) / h) *
        (∏ i : Fin h, α i) ^ (1 - (1 : ℝ) / h) = ∏ i : Fin h, α i := by
      rw [← Real.rpow_add hprod_pos]
      norm_num
    have hm_rpow : (m : ℝ) * (m : ℝ) ^ (1 - (1 : ℝ) / h) = (m : ℝ) ^ (2 - (1 : ℝ) / h) := by
      nth_rw 1 [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]
      ring_nf
    calc (∏ i : Fin h, α i) ^ ((1 : ℝ) / h) * (m : ℝ) *
          ((∏ i : Fin h, α i) ^ (1 - (1 : ℝ) / h) * (m : ℝ) ^ (1 - (1 : ℝ) / h))
        = ((∏ i : Fin h, α i) ^ ((1 : ℝ) / h) * (∏ i : Fin h, α i) ^ (1 - (1 : ℝ) / h)) *
            ((m : ℝ) * (m : ℝ) ^ (1 - (1 : ℝ) / h)) := by ring
      _ = (∏ i : Fin h, α i) * (m : ℝ) ^ (2 - (1 : ℝ) / h) := by rw [hp_rpow, hm_rpow]
  rwa [hrhs_eq] at h3

/-! ### Ruzsa's dense-subset sumset bound (Section 2, `main.tex:184–186`) -/

/-- Boundary witness for Ruzsa's dense-subset sumset bound (Section 2, `main.tex:184–186`):
the unguarded dense-subset sumset bound fails when `ε > 1`: in `ℤ` with `h = 2`, `ε = 3`,
`A = {0}`, `B_0 = B_1 = {0}`, and `α _ = 1`, every nonempty subset `X ⊆ A` satisfies
`|X| > (1 - ε)|A|` while `((h ε^{1-h} - 1)/(h - 1)) (∏ α_i) |X| = -1/3 < 1 = |X + ∑ B|`
and `2 ε^{1-h} (∏ α_i) |X| = 2/3 < 1 = |X + ∑ B|`. -/
theorem exists_dense_subset_sumset_counterexample :
    ∃ (h m : ℕ) (α : Fin h → ℝ) (A : Finset ℤ) (B : Fin h → Finset ℤ) (ε : ℝ),
      1 ≤ h ∧ 1 ≤ m ∧ (∀ i, 0 < α i) ∧ A.card = m ∧
      (∀ i, ((A + B i).card : ℝ) ≤ α i * (m : ℝ)) ∧ 0 < ε ∧
      ∀ X ⊆ A, X.Nonempty →
        (1 - ε) * (A.card : ℝ) < (X.card : ℝ) ∧
        (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) *
            (∏ i : Fin h, α i) * (X.card : ℝ) <
          ((X + Finset.univ.sum B).card : ℝ) ∧
        2 * ε ^ (1 - (h : ℝ)) * (∏ i : Fin h, α i) * (X.card : ℝ) <
          ((X + Finset.univ.sum B).card : ℝ) := by
  refine ⟨2, 1, fun _ ↦ 1, {0}, fun _ ↦ {0}, 3, by omega, by omega,
    fun _ ↦ by norm_num, by simp, fun _ ↦ by simp, by norm_num, ?_⟩
  intro X hXA hX_ne
  have hX_eq : X = {0} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨hX_ne, fun x hx ↦ Finset.mem_singleton.mp (hXA hx)⟩
  subst hX_eq
  have hsum : (Finset.univ.sum fun _ : Fin 2 ↦ ({0} : Finset ℤ)) = {0} := by
    rw [Fin.sum_univ_two]
    simp
  have hpow : (3 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 3 := by
    norm_num [Real.rpow_neg]
  rw [hsum]
  simp only [Finset.card_singleton, Nat.cast_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_pow, mul_one, Finset.singleton_add, zero_vadd]
  norm_num [hpow]

private lemma dense_subset_endpoint_ineq {h : ℕ} (hh : 2 ≤ h) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ ((h : ℝ) - 1) * t ^ h - (h : ℝ) * t ^ (h - 1) + 1 := by
  have ht_sub : 0 ≤ t - 1 := sub_nonneg.mpr ht
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (h - 1), (t ^ (h - 1) - t ^ k) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk_lt : k < h - 1 := Finset.mem_range.mp hk
    exact sub_nonneg.mpr (pow_le_pow_right₀ ht hk_lt.le)
  have hgeom : (t - 1) * ∑ k ∈ Finset.range (h - 1), t ^ k = t ^ (h - 1) - 1 :=
    mul_geom_sum t (h - 1)
  have hid : ((h : ℝ) - 1) * t ^ h - (h : ℝ) * t ^ (h - 1) + 1 =
      (t - 1) * ∑ k ∈ Finset.range (h - 1), (t ^ (h - 1) - t ^ k) := by
    have h_split : ∑ k ∈ Finset.range (h - 1), (t ^ (h - 1) - t ^ k) =
        ((h : ℝ) - 1) * t ^ (h - 1) - ∑ k ∈ Finset.range (h - 1), t ^ k := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
    have h_pow_h : t * t ^ (h - 1) = t ^ h := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
    rw [h_split, mul_sub, hgeom]
    have h_expand : (t - 1) * (((h : ℝ) - 1) * t ^ (h - 1)) =
        ((h : ℝ) - 1) * (t * t ^ (h - 1)) - ((h : ℝ) - 1) * t ^ (h - 1) := by ring
    rw [h_expand, h_pow_h]
    ring
  rw [hid]
  exact mul_nonneg ht_sub hsum_nonneg

private lemma dense_subset_algebraic_step {h : ℕ} (hh : 2 ≤ h) {ε δ y : ℝ}
    (hε0 : 0 < ε) (hεδ : ε ≤ δ) (hδ1 : δ ≤ 1) (hy0 : 0 ≤ y) (hyδ : y ≤ δ) :
    ((1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1) + y * (1 / δ) ^ h ≤
      (((h : ℝ) * (1 / ε) ^ (h - 1) - 1) / ((h : ℝ) - 1)) * (1 - δ + y) := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le hε0 hεδ
  have hm1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have h_eps_base : (1 / ε) ^ (h - 1) - 1 ≤
      ((h : ℝ) * (1 / ε) ^ (h - 1) - 1) * (1 - ε) := by
    let t : ℝ := 1 / ε
    have ht : 1 ≤ t := (one_le_div hε0).mpr (hεδ.trans hδ1)
    have hend := dense_subset_endpoint_ineq hh ht
    have hpow_h : t ^ h = t * t ^ (h - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
    have hεt : ε * t = 1 := mul_one_div_cancel hε0.ne'
    have hmul : ((h : ℝ) * t ^ (h - 1) - 1) * (1 - ε) - (t ^ (h - 1) - 1) =
        ε * (((h : ℝ) - 1) * t ^ h - (h : ℝ) * t ^ (h - 1) + 1) := by
      rw [hpow_h]
      calc ((h : ℝ) * t ^ (h - 1) - 1) * (1 - ε) - (t ^ (h - 1) - 1)
          = ((h : ℝ) - 1) * t ^ (h - 1) - (h : ℝ) * ε * t ^ (h - 1) + ε := by ring
        _ = ((h : ℝ) - 1) * (ε * t) * t ^ (h - 1) - (h : ℝ) * ε * t ^ (h - 1) + ε := by
            rw [hεt, mul_one]
        _ = ε * (((h : ℝ) - 1) * (t * t ^ (h - 1)) - (h : ℝ) * t ^ (h - 1) + 1) := by ring
    have hnonneg : 0 ≤ ε * (((h : ℝ) - 1) * t ^ h - (h : ℝ) * t ^ (h - 1) + 1) :=
      mul_nonneg hε0.le hend
    dsimp [t] at hmul hnonneg
    linarith [hnonneg, hmul]
  have h_y0_num : (1 / δ) ^ (h - 1) - 1 ≤
      ((h : ℝ) * (1 / ε) ^ (h - 1) - 1) * (1 - δ) := by
    by_cases hε1 : ε = 1
    · have hδ1' : δ = 1 := le_antisymm hδ1 (hε1 ▸ hεδ)
      simp [hδ1']
    · have hε_lt1 : ε < 1 := lt_of_le_of_ne (hεδ.trans hδ1) hε1
      have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt1
      let x : ℝ := 1 / δ
      let t : ℝ := 1 / ε
      have hx1 : 1 ≤ x := (one_le_div hδ_pos).mpr hδ1
      have hxt : x ≤ t := one_div_le_one_div_of_le hε0 hεδ
      have ht1 : 1 < t := (one_lt_div hε0).mpr hε_lt1
      have hx_pos : 0 < x := by linarith
      have ht_pos : 0 < t := by linarith
      have hxδ : x * δ = 1 := one_div_mul_cancel hδ_pos.ne'
      have htε : t * ε = 1 := one_div_mul_cancel hε0.ne'
      have hsum_le : ∑ k ∈ Finset.range (h - 1), x ^ k ≤ ∑ k ∈ Finset.range (h - 1), t ^ k :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ hx_pos.le hxt k
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (h - 1), x ^ k :=
        Finset.sum_nonneg fun k _ ↦ pow_nonneg hx_pos.le k
      have hstep : x * (t - 1) * (x ^ (h - 1) - 1) ≤ t * (x - 1) * (t ^ (h - 1) - 1) := by
        rw [← mul_geom_sum x (h - 1), ← mul_geom_sum t (h - 1)]
        have h1 : x * (t - 1) * ((x - 1) * ∑ k ∈ Finset.range (h - 1), x ^ k) =
            (x - 1) * (t - 1) * (x * ∑ k ∈ Finset.range (h - 1), x ^ k) := by ring
        have h2 : t * (x - 1) * ((t - 1) * ∑ k ∈ Finset.range (h - 1), t ^ k) =
            (x - 1) * (t - 1) * (t * ∑ k ∈ Finset.range (h - 1), t ^ k) := by ring
        rw [h1, h2]
        have hxt_sum : x * ∑ k ∈ Finset.range (h - 1), x ^ k ≤
            t * ∑ k ∈ Finset.range (h - 1), t ^ k :=
          mul_le_mul hxt hsum_le hsum_nn ht_pos.le
        exact mul_le_mul_of_nonneg_left hxt_sum (mul_nonneg (sub_nonneg.mpr hx1)
          (sub_nonneg.mpr ht1.le))
      have hl_eq : (x ^ (h - 1) - 1) * (1 - ε) * (x * t) = x * (t - 1) * (x ^ (h - 1) - 1) := by
        calc (x ^ (h - 1) - 1) * (1 - ε) * (x * t)
            = x * (t - t * ε) * (x ^ (h - 1) - 1) := by ring
          _ = x * (t - 1) * (x ^ (h - 1) - 1) := by rw [htε]
      have hr_eq : (1 - δ) * (t ^ (h - 1) - 1) * (x * t) = t * (x - 1) * (t ^ (h - 1) - 1) := by
        calc (1 - δ) * (t ^ (h - 1) - 1) * (x * t)
            = t * (x - x * δ) * (t ^ (h - 1) - 1) := by ring
          _ = t * (x - 1) * (t ^ (h - 1) - 1) := by rw [hxδ]
      have hmul_xt : (x ^ (h - 1) - 1) * (1 - ε) ≤ (1 - δ) * (t ^ (h - 1) - 1) := by
        have hxt_pos : 0 < x * t := mul_pos hx_pos ht_pos
        rw [← hl_eq, ← hr_eq] at hstep
        exact le_of_mul_le_mul_right hstep hxt_pos
      have hcomb : (x ^ (h - 1) - 1) * (1 - ε) ≤
          ((h : ℝ) * t ^ (h - 1) - 1) * (1 - δ) * (1 - ε) := by
        have h1 : (1 - δ) * (t ^ (h - 1) - 1) ≤ (1 - δ) * (((h : ℝ) * t ^ (h - 1) - 1) * (1 - ε)) :=
          mul_le_mul_of_nonneg_left h_eps_base (sub_nonneg.mpr hδ1)
        exact hmul_xt.trans (h1.trans_eq (by ring))
      exact le_of_mul_le_mul_right hcomb h1ε_pos
  have h_y0 : ((1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1) ≤
      (((h : ℝ) * (1 / ε) ^ (h - 1) - 1) / ((h : ℝ) - 1)) * (1 - δ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h_y0_num hm1_pos.le
  have h_yδ : ((1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1) + (1 / δ) ^ (h - 1) ≤
      ((h : ℝ) * (1 / ε) ^ (h - 1) - 1) / ((h : ℝ) - 1) := by
    have hpow_le : (1 / δ) ^ (h - 1) ≤ (1 / ε) ^ (h - 1) :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hε0 hεδ) (h - 1)
    have hlhs_eq : ((1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1) + (1 / δ) ^ (h - 1) =
        ((h : ℝ) * (1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1) := by
      field_simp
      ring
    rw [hlhs_eq]
    refine div_le_div_of_nonneg_right ?_ hm1_pos.le
    gcongr
  have hw0 : 0 ≤ 1 - y / δ := sub_nonneg.mpr ((div_le_one hδ_pos).mpr hyδ)
  have hw1 : 0 ≤ y / δ := div_nonneg hy0 hδ_pos.le
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h_y0 hw0) (mul_le_mul_of_nonneg_left h_yδ hw1)
  have hpow_hδ : (1 / δ) ^ h = (1 / δ) * (1 / δ) ^ (h - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have h_lhs_comb :
      (1 - y / δ) * (((1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1)) +
          (y / δ) * (((1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1) + (1 / δ) ^ (h - 1)) =
        ((1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1) + y * (1 / δ) ^ h := by
    rw [hpow_hδ]
    field_simp
    ring
  have h_rhs_comb :
      (1 - y / δ) * ((((h : ℝ) * (1 / ε) ^ (h - 1) - 1) / ((h : ℝ) - 1)) * (1 - δ)) +
          (y / δ) * (((h : ℝ) * (1 / ε) ^ (h - 1) - 1) / ((h : ℝ) - 1)) =
        (((h : ℝ) * (1 / ε) ^ (h - 1) - 1) / ((h : ℝ) - 1)) * (1 - δ + y) := by
    field_simp
    ring
  rw [h_lhs_comb, h_rhs_comb] at hcomb
  exact hcomb

private lemma dense_subset_peel_ind {h m : ℕ} (hh : 2 ≤ h) (hm : 1 ≤ m) {α : Fin h → ℝ}
    (hα : ∀ i, 0 < α i) {M : Type*} [AddCommGroup M] [DecidableEq M]
    (A : Finset M) (B : Fin h → Finset M) (hA : A.card = m)
    (hAB : ∀ i, ((A + B i).card : ℝ) ≤ α i * (m : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) :
    ∀ k : ℕ, ∀ X₀ ⊆ A, (A \ X₀).card = k → (X₀.card : ℝ) ≤ (1 - ε) * (m : ℝ) →
      ((X₀ + Finset.univ.sum B).card : ℝ) ≤
        ((∏ i : Fin h, α i) / ((h : ℝ) - 1)) *
          ((m : ℝ) ^ h / ((A \ X₀).card : ℝ) ^ (h - 1) - (m : ℝ)) →
      ∃ X ⊆ A, X.Nonempty ∧ (1 - ε) * (A.card : ℝ) < (X.card : ℝ) ∧
        ((X + Finset.univ.sum B).card : ℝ) ≤
          (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) *
            (∏ i : Fin h, α i) * (X.card : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X₀ hX₀A hk hX₀_le hX₀_bound
    let R : Finset M := A \ X₀
    have hcard_split : R.card + X₀.card = A.card := Finset.card_sdiff_add_card_eq_card hX₀A
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hR_pos_nat : 0 < R.card := by
      have hX₀_lt_m : (X₀.card : ℝ) < m := by
        have hlt : (1 - ε) * (m : ℝ) < (m : ℝ) := by nlinarith
        exact hX₀_le.trans_lt hlt
      have hX₀_lt : X₀.card < m := by exact_mod_cast hX₀_lt_m
      omega
    have hR_ne : R.Nonempty := Finset.card_pos.mp hR_pos_nat
    obtain ⟨Y, hYR, hY_ne, hY_bound⟩ := exists_subset_sum_card_le (by omega : 1 ≤ h) hR_ne B
    let Pα : ℝ := ∏ i : Fin h, α i
    have hPα_pos : 0 < Pα := Finset.prod_pos fun i _ ↦ hα i
    have hR_sub_A : R ⊆ A := Finset.sdiff_subset
    have hP_le : (∏ i : Fin h, ((R + B i).card : ℝ) / (R.card : ℝ)) ≤
        Pα * ((m : ℝ) / (R.card : ℝ)) ^ h := by
      have hprod_eq : Pα * ((m : ℝ) / (R.card : ℝ)) ^ h =
          ∏ i : Fin h, (α i * (m : ℝ) / (R.card : ℝ)) := by
        simp_rw [mul_div_assoc]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_eq]
      refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 : ((R + B i).card : ℝ) ≤ ((A + B i).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.add_subset_add_right hR_sub_A)
      exact h1.trans (hAB i)
    have hY_sum_le : ((Y + Finset.univ.sum B).card : ℝ) ≤
        Pα * ((m : ℝ) / (R.card : ℝ)) ^ h * (Y.card : ℝ) :=
      hY_bound.trans (mul_le_mul_of_nonneg_right hP_le (Nat.cast_nonneg _))
    let X₁ : Finset M := X₀ ∪ Y
    have hX₁A : X₁ ⊆ A := Finset.union_subset hX₀A (hYR.trans hR_sub_A)
    have hX₁_ne : X₁.Nonempty := hY_ne.mono Finset.subset_union_right
    have hdisj : Disjoint X₀ Y :=
      Finset.disjoint_left.mpr fun z hzX hzY ↦ (Finset.mem_sdiff.mp (hYR hzY)).2 hzX
    have hX₁_card : X₁.card = X₀.card + Y.card := Finset.card_union_of_disjoint hdisj
    have hX₁_sum_split : ((X₁ + Finset.univ.sum B).card : ℝ) ≤
        ((X₀ + Finset.univ.sum B).card : ℝ) + ((Y + Finset.univ.sum B).card : ℝ) := by
      have h1 : (X₁ + Finset.univ.sum B).card ≤
          (X₀ + Finset.univ.sum B).card + (Y + Finset.univ.sum B).card := by
        dsimp [X₁]
        rw [Finset.union_add]
        exact Finset.card_union_le _ _
      exact_mod_cast h1
    have hR₁_eq : A \ X₁ = R \ Y := by
      ext z
      simp only [Finset.mem_sdiff, X₁, R, Finset.mem_union]
      tauto
    have hR₁_card : (A \ X₁).card + Y.card = R.card := by
      rw [hR₁_eq]
      exact Finset.card_sdiff_add_card_eq_card hYR
    have hm1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
      have : (2 : ℝ) ≤ h := by exact_mod_cast hh
      linarith
    by_cases h_small : (X₁.card : ℝ) ≤ (1 - ε) * (m : ℝ)
    · have hk₁_lt : (A \ X₁).card < k := by
        have hY_pos : 0 < Y.card := hY_ne.card_pos
        change R.card = k at hk
        omega
      have hR₁_pos_nat : 0 < (A \ X₁).card := by
        have hX₁_lt_m : (X₁.card : ℝ) < m := by
          have hlt : (1 - ε) * (m : ℝ) < (m : ℝ) := by nlinarith
          exact h_small.trans_lt hlt
        have hX₁_lt : X₁.card < m := by exact_mod_cast hX₁_lt_m
        have hsplit₁ : (A \ X₁).card + X₁.card = A.card := Finset.card_sdiff_add_card_eq_card hX₁A
        omega
      let N₀ := R.card
      let N₁ := (A \ X₁).card
      have htel := sum_Icc_inv_pow_le hh hR₁_pos_nat (by omega : N₁ ≤ N₀)
      have hY_Icc : (Y.card : ℝ) / (N₀ : ℝ) ^ h ≤
          ∑ u ∈ Finset.Icc (N₁ + 1) N₀, (1 : ℝ) / (u : ℝ) ^ h := by
        have hcard_Icc : (Finset.Icc (N₁ + 1) N₀).card = Y.card := by
          rw [Nat.card_Icc]
          omega
        calc (Y.card : ℝ) / (N₀ : ℝ) ^ h
            = ∑ _ ∈ Finset.Icc (N₁ + 1) N₀, (1 : ℝ) / (N₀ : ℝ) ^ h := by
              rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul, mul_one_div]
          _ ≤ ∑ u ∈ Finset.Icc (N₁ + 1) N₀, (1 : ℝ) / (u : ℝ) ^ h := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              have hu_ge1 : 1 ≤ u := by
                have := (Finset.mem_Icc.mp hu).1
                omega
              have hu_pos : (0 : ℝ) < (u : ℝ) ^ h := by positivity
              have hu_le : (u : ℝ) ^ h ≤ (N₀ : ℝ) ^ h := by
                have : (u : ℝ) ≤ N₀ := by exact_mod_cast (Finset.mem_Icc.mp hu).2
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) this h
              exact one_div_le_one_div_of_le hu_pos hu_le
      have hY_tel : ((Y + Finset.univ.sum B).card : ℝ) ≤
          (Pα / ((h : ℝ) - 1)) * ((m : ℝ) ^ h / (N₁ : ℝ) ^ (h - 1) -
            (m : ℝ) ^ h / (N₀ : ℝ) ^ (h - 1)) := by
        have hpm_nn : 0 ≤ Pα * (m : ℝ) ^ h := by positivity
        have h1 : Pα * ((m : ℝ) / (N₀ : ℝ)) ^ h * (Y.card : ℝ) =
            Pα * (m : ℝ) ^ h * ((Y.card : ℝ) / (N₀ : ℝ) ^ h) := by
          rw [div_pow]
          ring
        have h2 : Pα * (m : ℝ) ^ h * ((Y.card : ℝ) / (N₀ : ℝ) ^ h) ≤
            Pα * (m : ℝ) ^ h * ((1 / ((h : ℝ) - 1)) *
              (1 / (N₁ : ℝ) ^ (h - 1) - 1 / (N₀ : ℝ) ^ (h - 1))) :=
          mul_le_mul_of_nonneg_left (hY_Icc.trans htel) hpm_nn
        have h3 : Pα * (m : ℝ) ^ h * ((1 / ((h : ℝ) - 1)) *
              (1 / (N₁ : ℝ) ^ (h - 1) - 1 / (N₀ : ℝ) ^ (h - 1))) =
            (Pα / ((h : ℝ) - 1)) * ((m : ℝ) ^ h / (N₁ : ℝ) ^ (h - 1) -
              (m : ℝ) ^ h / (N₀ : ℝ) ^ (h - 1)) := by ring
        exact hY_sum_le.trans (h1.le.trans (h2.trans h3.le))
      have hX₁_bound : ((X₁ + Finset.univ.sum B).card : ℝ) ≤
          (Pα / ((h : ℝ) - 1)) * ((m : ℝ) ^ h / ((A \ X₁).card : ℝ) ^ (h - 1) - (m : ℝ)) := by
        change ((X₁ + Finset.univ.sum B).card : ℝ) ≤
          (Pα / ((h : ℝ) - 1)) * ((m : ℝ) ^ h / (N₁ : ℝ) ^ (h - 1) - (m : ℝ))
        have hsum := add_le_add hX₀_bound hY_tel
        have hcancel : (Pα / ((h : ℝ) - 1)) * ((m : ℝ) ^ h / (N₀ : ℝ) ^ (h - 1) - (m : ℝ)) +
              (Pα / ((h : ℝ) - 1)) * ((m : ℝ) ^ h / (N₁ : ℝ) ^ (h - 1) -
                (m : ℝ) ^ h / (N₀ : ℝ) ^ (h - 1)) =
            (Pα / ((h : ℝ) - 1)) * ((m : ℝ) ^ h / (N₁ : ℝ) ^ (h - 1) - (m : ℝ)) := by ring
        exact hX₁_sum_split.trans (hsum.trans hcancel.le)
      exact ih (A \ X₁).card hk₁_lt X₁ hX₁A rfl h_small hX₁_bound
    · push Not at h_small
      have hX₁_dense : (1 - ε) * (A.card : ℝ) < (X₁.card : ℝ) := by rwa [hA]
      let δ : ℝ := (R.card : ℝ) / (m : ℝ)
      let y : ℝ := (Y.card : ℝ) / (m : ℝ)
      have hR_le_m : R.card ≤ m := by omega
      have hX₀_eq_sub : (X₀.card : ℝ) = (m : ℝ) - (R.card : ℝ) := by
        have : X₀.card + R.card = m := by omega
        exact_mod_cast (by omega : X₀.card = m - R.card)
      have hεR : ε * (m : ℝ) ≤ (R.card : ℝ) := by linarith
      have hεδ : ε ≤ δ := (le_div_iff₀ hm_pos).mpr hεR
      have hδ1 : δ ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hR_le_m)
      have hy0 : 0 ≤ y := by positivity
      have hyδ : y ≤ δ := by
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        exact_mod_cast Finset.card_le_card hYR
      have halg := dense_subset_algebraic_step hh hε0 hεδ hδ1 hy0 hyδ
      have hR_pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr hR_pos_nat
      have h_pow_h1 : (m : ℝ) ^ h / (R.card : ℝ) ^ (h - 1) - (m : ℝ) =
          (m : ℝ) * ((1 / δ) ^ (h - 1) - 1) := by
        have hδ_eq : 1 / δ = (m : ℝ) / (R.card : ℝ) := by dsimp [δ]; rw [one_div_div]
        rw [hδ_eq, div_pow]
        have hm_split : (m : ℝ) ^ h = (m : ℝ) * (m : ℝ) ^ (h - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
        rw [hm_split]
        ring
      have h_Y_eq : ((m : ℝ) / (R.card : ℝ)) ^ h * (Y.card : ℝ) =
          (m : ℝ) * (y * (1 / δ) ^ h) := by
        have hδ_eq : 1 / δ = (m : ℝ) / (R.card : ℝ) := by dsimp [δ]; rw [one_div_div]
        rw [hδ_eq]
        dsimp [y]
        field_simp
      have hX₁_eq_m : (m : ℝ) * (1 - δ + y) = (X₁.card : ℝ) := by
        dsimp [δ, y]
        have hX₁_cast : (X₁.card : ℝ) = (X₀.card : ℝ) + (Y.card : ℝ) := by exact_mod_cast hX₁_card
        rw [hX₁_cast, hX₀_eq_sub]
        field_simp
      have h_eps_rpow : (1 / ε) ^ (h - 1) = ε ^ (1 - (h : ℝ)) := by
        have hexp : (1 : ℝ) - (h : ℝ) = -((h - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
          ring
        rw [hexp, Real.rpow_neg hε0.le, Real.rpow_natCast, one_div_pow, one_div]
      have h_lhs_le : ((X₁ + Finset.univ.sum B).card : ℝ) ≤
          Pα * (m : ℝ) * (((1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1) + y * (1 / δ) ^ h) := by
        calc ((X₁ + Finset.univ.sum B).card : ℝ)
            ≤ ((X₀ + Finset.univ.sum B).card : ℝ) + ((Y + Finset.univ.sum B).card : ℝ) :=
              hX₁_sum_split
          _ ≤ (Pα / ((h : ℝ) - 1)) * ((m : ℝ) ^ h / (R.card : ℝ) ^ (h - 1) - (m : ℝ)) +
                Pα * ((m : ℝ) / (R.card : ℝ)) ^ h * (Y.card : ℝ) :=
              add_le_add hX₀_bound hY_sum_le
          _ = Pα * (m : ℝ) * (((1 / δ) ^ (h - 1) - 1) / ((h : ℝ) - 1) + y * (1 / δ) ^ h) := by
              rw [h_pow_h1, mul_assoc Pα, h_Y_eq]
              ring
      have h_rhs_le : Pα * (m : ℝ) *
            ((((h : ℝ) * (1 / ε) ^ (h - 1) - 1) / ((h : ℝ) - 1)) * (1 - δ + y)) =
          (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) * Pα * (X₁.card : ℝ) := by
        rw [h_eps_rpow]
        calc Pα * (m : ℝ) *
              ((((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) * (1 - δ + y))
            = (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) * Pα *
                ((m : ℝ) * (1 - δ + y)) := by ring
          _ = (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) * Pα * (X₁.card : ℝ) := by
              rw [hX₁_eq_m]
      refine ⟨X₁, hX₁A, hX₁_ne, hX₁_dense, ?_⟩
      exact h_lhs_le.trans ((mul_le_mul_of_nonneg_left halg (mul_nonneg hPα_pos.le hm_pos.le)).trans
        h_rhs_le.le)

/-- **Ruzsa's dense-subset sumset bound** (Section 2, `main.tex:184–186`, with local boundary
hypotheses `2 ≤ h` and `0 < ε ≤ 1`): for `2 ≤ h`, `1 ≤ m`, positive reals `α_1, ..., α_h`, finite
sets `A, B_1, ..., B_h` in an abelian group `M` with `|A| = m` and `|A + B_i| ≤ α_i m`, and any
`0 < ε ≤ 1`, there exists a nonempty subset `X ⊆ A` with `|X| > (1 - ε) |A|` satisfying
`|X + ∑ i, B_i| ≤ ((h ε^{1-h} - 1)/(h - 1)) (∏ i, α_i) |X| ≤ 2 ε^{1-h} (∏ i, α_i) |X|`. -/
theorem exists_dense_subset_sumset_le {h m : ℕ} (hh : 2 ≤ h) (hm : 1 ≤ m) {α : Fin h → ℝ}
    (hα : ∀ i, 0 < α i) {M : Type*} [AddCommGroup M] [DecidableEq M]
    (A : Finset M) (B : Fin h → Finset M) (hA : A.card = m)
    (hAB : ∀ i, ((A + B i).card : ℝ) ≤ α i * (m : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ X ⊆ A, X.Nonempty ∧ (1 - ε) * (A.card : ℝ) < (X.card : ℝ) ∧
      ((X + Finset.univ.sum B).card : ℝ) ≤
        (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) *
          (∏ i : Fin h, α i) * (X.card : ℝ) ∧
      (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) *
          (∏ i : Fin h, α i) * (X.card : ℝ) ≤
        2 * ε ^ (1 - (h : ℝ)) * (∏ i : Fin h, α i) * (X.card : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hbase_le : ((∅ : Finset M).card : ℝ) ≤ (1 - ε) * (m : ℝ) := by
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (sub_nonneg.mpr hε1) hm_pos.le
  have hbase_bound : (((∅ : Finset M) + Finset.univ.sum B).card : ℝ) ≤
      ((∏ i : Fin h, α i) / ((h : ℝ) - 1)) *
        ((m : ℝ) ^ h / ((A \ ∅).card : ℝ) ^ (h - 1) - (m : ℝ)) := by
    simp only [Finset.empty_add, Finset.card_empty, Nat.cast_zero, Finset.sdiff_empty, hA]
    have hpow_div : (m : ℝ) ^ h / (m : ℝ) ^ (h - 1) = (m : ℝ) := by
      have hm_split : (m : ℝ) ^ h = (m : ℝ) * (m : ℝ) ^ (h - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
      rw [hm_split]
      have hm1_ne : (m : ℝ) ^ (h - 1) ≠ 0 := pow_ne_zero _ hm_pos.ne'
      field_simp
    rw [hpow_div, sub_self, mul_zero]
  obtain ⟨X, hXA, hX_ne, hX_dense, hX_bound⟩ :=
    dense_subset_peel_ind hh hm hα A B hA hAB hε0 A.card ∅ (Finset.empty_subset A)
      (by simp) hbase_le hbase_bound
  have hm1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have h_coeff_le : ((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1) ≤
      2 * ε ^ (1 - (h : ℝ)) := by
    rw [div_le_iff₀ hm1_pos]
    have h_diff : 2 * ε ^ (1 - (h : ℝ)) * ((h : ℝ) - 1) - ((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) =
        ((h : ℝ) - 2) * ε ^ (1 - (h : ℝ)) + 1 := by ring
    have h2_le : (0 : ℝ) ≤ (h : ℝ) - 2 := by
      have : (2 : ℝ) ≤ h := by exact_mod_cast hh
      linarith
    have hrpow_nn : 0 ≤ ε ^ (1 - (h : ℝ)) := Real.rpow_nonneg hε0.le _
    linarith [mul_nonneg h2_le hrpow_nn]
  have hPα_nn : 0 ≤ ∏ i : Fin h, α i := Finset.prod_nonneg fun i _ ↦ (hα i).le
  have h_second : (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) *
        (∏ i : Fin h, α i) * (X.card : ℝ) ≤
      2 * ε ^ (1 - (h : ℝ)) * (∏ i : Fin h, α i) * (X.card : ℝ) := by
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h_coeff_le hPα_nn) (Nat.cast_nonneg _)
  exact ⟨X, hXA, hX_ne, hX_dense, hX_bound, h_second⟩

/-! ### Non-degenerate intended-domain witness -/

/-- Concrete non-degenerate intended-domain witness in `ℤ` (`h = 2`, `m = 3`, `A = {0, 1, 2}`,
`B_0 = {0, 1}`, `B_1 = {0, 2}`, `C = {0, 1, 2}`, `ε = 1 / 2`) verifying joint satisfiability of
all hypotheses and conclusions of `card_add_subset_sum_le`, `card_add_sum_le`, and
`exists_dense_subset_sumset_le`. -/
theorem exists_nondegenerate_sumset_witness :
    ∃ (h m : ℕ) (α : Fin h → ℝ) (A : Finset ℤ) (B : Fin h → Finset ℤ)
      (C : Finset ℤ) (ε : ℝ),
      2 ≤ h ∧ 2 ≤ m ∧ (∀ i, 0 < α i) ∧ A.card = m ∧
      (∀ i, ((A + B i).card : ℝ) ≤ α i * (m : ℝ)) ∧
      C ⊆ Finset.univ.sum B ∧ 2 ≤ C.card ∧
      0 < ε ∧ ε ≤ 1 ∧
      ((A + C).card : ℝ) ≤
        (∏ i : Fin h, α i) ^ ((1 : ℝ) / h) * (m : ℝ) * (C.card : ℝ) ^ (1 - (1 : ℝ) / h) ∧
      ((A + Finset.univ.sum B).card : ℝ) ≤
        (∏ i : Fin h, α i) * (m : ℝ) ^ (2 - (1 : ℝ) / h) ∧
      (∃ X ⊆ A, X.Nonempty ∧ (1 - ε) * (A.card : ℝ) < (X.card : ℝ) ∧
        ((X + Finset.univ.sum B).card : ℝ) ≤
          (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) *
            (∏ i : Fin h, α i) * (X.card : ℝ) ∧
        (((h : ℝ) * ε ^ (1 - (h : ℝ)) - 1) / ((h : ℝ) - 1)) *
            (∏ i : Fin h, α i) * (X.card : ℝ) ≤
          2 * ε ^ (1 - (h : ℝ)) * (∏ i : Fin h, α i) * (X.card : ℝ)) := by
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 / 3 else 5 / 3
  let A : Finset ℤ := {0, 1, 2}
  let B : Fin 2 → Finset ℤ := fun i ↦ if i = 0 then {0, 1} else {0, 2}
  let C : Finset ℤ := {0, 1, 2}
  have hα : ∀ i, 0 < α i := by
    intro i
    fin_cases i <;> simp [α]
  have hA : A.card = 3 := by decide
  have hAB : ∀ i, ((A + B i).card : ℝ) ≤ α i * (3 : ℝ) := by
    intro i
    fin_cases i
    · have hcard : (A + B 0).card = 4 := by decide
      simp [α, hcard]
    · have hcard : (A + B 1).card = 5 := by decide
      simp [α, hcard]
  have hsumB : Finset.univ.sum B = {0, 1, 2, 3} := by
    rw [Fin.sum_univ_two]
    decide
  have hC : C ⊆ Finset.univ.sum B := by
    rw [hsumB]
    decide
  have hC_card : 2 ≤ C.card := by decide
  have hBB := card_add_subset_sum_le (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) hα A B hA hAB hC
  have hEx := card_add_sum_le (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) hα A B hA hAB
  have hDense := exists_dense_subset_sumset_le (by omega : 2 ≤ 2) (by omega : 1 ≤ 3)
    hα A B hA hAB (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  exact ⟨2, 3, α, A, B, C, 1 / 2, by omega, by omega, hα, hA, hAB, hC, hC_card,
    by norm_num, by norm_num, hBB, hEx, hDense⟩

end Papers.arxiv_1309_2191
