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

public import Papers.arxiv_1309_2191.RestrictedSumset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Equal-Growth Sumset Bound (Proposition 3.1)

This module formalizes the equal-growth parameter case (Proposition 3.1, `main.tex:199–205`,
proof `main.tex:260–345`) of `main.tex` (`arXiv:1309.2191v3`),
together with the explicit relative error term `mainErrorTerm h m` vanishing as `m → ∞`.

## Main declarations

* `Papers.«arxiv-1309.2191».mainErrorTerm`: explicit relative error term vanishing as `m → ∞`.
* `Papers.«arxiv-1309.2191».tendsto_mainErrorTerm_zero`: proof that `mainErrorTerm h m → 0` as
  `m → ∞` for every `1 ≤ h`.
* `Papers.«arxiv-1309.2191».main_equal_quantitative`: quantitative Proposition 3.1 for equal
  rational growth parameter `α > 0`.
* `Papers.«arxiv-1309.2191».proposition_main_equal`: asymptotic `1 + o_{m → ∞}(1)` form of
  Proposition 3.1.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 3:
  Proposition 3.1 (`main.tex:199–205`, proof `main.tex:260–345`).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1309_2191

universe u

/-! ### Explicit quantitative error term -/

/-- Explicit relative error term `η(h, m)` in the quantitative upper bounds for
`|A + B_1 + ... + B_h|`: `0` for `h ≤ 1`, and
`(1 - m^(-(1/h)))⁻¹ * (1 + (h / (1 - 1/h)^(h - 1)) * m^(-(1 - 1/h))) - 1` for `2 ≤ h`. -/
noncomputable def mainErrorTerm (h m : ℕ) : ℝ :=
  if h ≤ 1 then 0
  else
    (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
      (1 + (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ)))) - 1

/-- Definitional unfolding of `mainErrorTerm`. -/
theorem mainErrorTerm_def (h m : ℕ) :
    mainErrorTerm h m =
      if h ≤ 1 then 0
      else
        (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
          (1 + (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ)))) - 1 :=
  rfl

/-- `mainErrorTerm 1 m = 0`. -/
@[simp]
theorem mainErrorTerm_one (m : ℕ) : mainErrorTerm 1 m = 0 := by
  simp [mainErrorTerm]

/-- Explicit formula for `mainErrorTerm h m` when `2 ≤ h`. -/
theorem mainErrorTerm_of_two_le {h : ℕ} (hh : 2 ≤ h) (m : ℕ) :
    mainErrorTerm h m =
      (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
        (1 + (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ)))) - 1 := by
  have hnot : ¬ h ≤ 1 := by omega
  simp [mainErrorTerm, hnot]

/-- Nonnegativity of `mainErrorTerm h m` for `1 ≤ h` and `2 ≤ m`. -/
theorem mainErrorTerm_nonneg {h m : ℕ} (hh : 1 ≤ h) (hm : 2 ≤ m) :
    0 ≤ mainErrorTerm h m := by
  rcases Nat.eq_or_lt_of_le hh with rfl | hh2
  · simp
  · have hh2' : 2 ≤ h := hh2
    rw [mainErrorTerm_of_two_le hh2']
    have hm1 : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr (by omega)
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have hpow_neg : -(1 / (h : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
    have hrpow_lt : (m : ℝ) ^ (-(1 / (h : ℝ))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hm1 hpow_neg
    have hrpow_pos : 0 < (m : ℝ) ^ (-(1 / (h : ℝ))) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hden_pos : 0 < 1 - (m : ℝ) ^ (-(1 / (h : ℝ))) := sub_pos.mpr hrpow_lt
    have hden_lt : 1 - (m : ℝ) ^ (-(1 / (h : ℝ))) < 1 := by linarith
    have hinv_gt : 1 < (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ :=
      (one_lt_inv₀ hden_pos).mpr hden_lt
    have hconst_pos : 0 < 1 - 1 / (h : ℝ) := by
      have hh_ge : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2'
      have : 1 / (h : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh_ge
      linarith
    have hterm_nonneg :
        0 ≤ (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ))) := by
      positivity
    have hfac_ge :
        1 ≤ 1 + (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ))) :=
      le_add_of_nonneg_right hterm_nonneg
    have hprod_ge :
        1 ≤ (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
          (1 + (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ)))) := by
      nlinarith
    linarith

/-- For every `1 ≤ h`, `mainErrorTerm h m → 0` as `m → ∞`. -/
theorem tendsto_mainErrorTerm_zero (h : ℕ) (hh : 1 ≤ h) :
    Filter.Tendsto (mainErrorTerm h) Filter.atTop (nhds 0) := by
  rcases Nat.eq_or_lt_of_le hh with rfl | hh2
  · have hfun : mainErrorTerm 1 = fun _ ↦ 0 := funext mainErrorTerm_one
    rw [hfun]
    exact tendsto_const_nhds
  · have hh2' : 2 ≤ h := hh2
    have hfun : mainErrorTerm h = fun m : ℕ ↦
        (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
          (1 + (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ)))) - 1 := by
      funext m
      exact mainErrorTerm_of_two_le hh2' m
    rw [hfun]
    have hm_cast : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hpow1_pos : (0 : ℝ) < 1 / (h : ℝ) := by positivity
    have ht1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / (h : ℝ)))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hpow1_pos).comp hm_cast
    have hpow2_pos : (0 : ℝ) < 1 - 1 / (h : ℝ) := by
      have hh_ge : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2'
      have : 1 / (h : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh_ge
      linarith
    have ht2 :
        Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 - 1 / (h : ℝ)))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hpow2_pos).comp hm_cast
    have hinv :
        Filter.Tendsto (fun m : ℕ ↦ (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹) Filter.atTop (nhds 1) := by
      have hsub : Filter.Tendsto (fun m : ℕ ↦ 1 - (m : ℝ) ^ (-(1 / (h : ℝ))))
          Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub ht1
      simpa using hsub.inv₀ (by norm_num)
    have hadd : Filter.Tendsto (fun m : ℕ ↦
        1 + (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ))))
        Filter.atTop (nhds 1) := by
      have hmul : Filter.Tendsto (fun m : ℕ ↦
          (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ))))
          Filter.atTop (nhds ((h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * 0)) :=
        tendsto_const_nhds.mul ht2
      simpa using tendsto_const_nhds.add hmul
    simpa using (hinv.mul hadd).sub (tendsto_const_nhds (x := (1 : ℝ)))

/-! ### Helper lemmas for Proposition 3.1 -/

private lemma finset_sum_eq_empty_of_exists_empty {M : Type*} [AddCommGroup M] [DecidableEq M]
    {h : ℕ} (B : Fin h → Finset M) {i : Fin h} (hi : B i = ∅) :
    Finset.univ.sum B = ∅ := by
  rw [← Finset.add_sum_erase Finset.univ B (Finset.mem_univ i), hi, Finset.empty_add]

private lemma card_le_card_add_of_nonempty {M : Type*} [AddCommGroup M] [DecidableEq M]
    (Z : Finset M) {B : Finset M} (hB : B.Nonempty) :
    Z.card ≤ (Z + B).card := by
  obtain ⟨b, hb⟩ := hB
  calc Z.card
      = (Z.image (· + b)).card := (Finset.card_image_of_injective Z (add_left_injective b)).symm
    _ ≤ (Z + B).card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.add_mem_add hz hb

private lemma card_sdiff_union_eq {M : Type*} [DecidableEq M] (U V W : Finset M) :
    ((U ∪ V) \ W).card = (U \ W).card + (V \ (W ∪ U)).card := by
  have hunion : (U ∪ V) \ W = (U \ W) ∪ (V \ (W ∪ U)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hdisj : Disjoint (U \ W) (V \ (W ∪ U)) := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    simp only [Finset.mem_sdiff, Finset.mem_union] at hxU hxV
    exact hxV.2 (Or.inr hxU.1)
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_add_sdiff_split {M : Type*} [AddCommGroup M] [DecidableEq M]
    {A E X : Finset M} (hE : E ⊆ A) (hX : X ⊆ A \ E) (T : Finset M) :
    ((A + T) \ (E + T)).card = ((X + T) \ (E + T)).card + ((A + T) \ ((E ∪ X) + T)).card := by
  have hEX_sub : E ∪ X ⊆ A := Finset.union_subset hE (hX.trans Finset.sdiff_subset)
  have hET_sub : E + T ⊆ (E ∪ X) + T := Finset.add_subset_add_right Finset.subset_union_left
  have hEXT_sub : (E ∪ X) + T ⊆ A + T := Finset.add_subset_add_right hEX_sub
  have hpart : (A + T) \ (E + T) = ((E ∪ X) + T) \ (E + T) ∪ ((A + T) \ ((E ∪ X) + T)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxA, hxE⟩
      by_cases hxEX : x ∈ (E ∪ X) + T
      · exact Or.inl ⟨hxEX, hxE⟩
      · exact Or.inr ⟨hxA, hxEX⟩
    · rintro (⟨hxEX, hxE⟩ | ⟨hxA, hxEX⟩)
      · exact ⟨hEXT_sub hxEX, hxE⟩
      · refine ⟨hxA, fun hxE ↦ hxEX (hET_sub hxE)⟩
  have hdisj : Disjoint (((E ∪ X) + T) \ (E + T)) ((A + T) \ ((E ∪ X) + T)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hsdiff_eq : ((E ∪ X) + T) \ (E + T) = (X + T) \ (E + T) := by
    rw [Finset.union_add]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hpart, Finset.card_union_of_disjoint hdisj, hsdiff_eq]

private lemma secant_min_pow_le {h : ℕ} (hh : 2 ≤ h) {μ₁ μ_star t : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hlt : μ₁ < μ_star) (hle : μ₁ ≤ t) :
    min (t ^ h) (μ_star ^ h) ≤ μ₁ ^ h + (t - μ₁) * ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) := by
  have hdiff_pos : 0 < μ_star - μ₁ := sub_pos.mpr hlt
  have hμ_star_nonneg : 0 ≤ μ_star := hμ₁.trans hlt.le
  have hpow_diff_nonneg : 0 ≤ μ_star ^ h - μ₁ ^ h :=
    sub_nonneg.mpr (pow_le_pow_left₀ hμ₁ hlt.le h)
  have hslope_nonneg : 0 ≤ (μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁) :=
    div_nonneg hpow_diff_nonneg hdiff_pos.le
  by_cases ht : t ≤ μ_star
  · have hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ h) :=
      (strictConvexOn_pow hh).convexOn
    let θ : ℝ := (t - μ₁) / (μ_star - μ₁)
    have hθ_nonneg : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hle) hdiff_pos.le
    have hθ_le : θ ≤ 1 := (div_le_one hdiff_pos).mpr (sub_le_sub_right ht μ₁)
    have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le
    have hsum : (1 - θ) + θ = 1 := by ring
    have hcomb : (1 - θ) * μ₁ + θ * μ_star = t := by
      dsimp only [θ]
      field_simp [hdiff_pos.ne']
      ring
    have hineq := hconv.2 (Set.mem_Ici.mpr hμ₁) (Set.mem_Ici.mpr hμ_star_nonneg)
      h1θ_nonneg hθ_nonneg hsum
    simp only [smul_eq_mul] at hineq
    rw [hcomb] at hineq
    have hrhs_eq :
        (1 - θ) * μ₁ ^ h + θ * μ_star ^ h =
          μ₁ ^ h + (t - μ₁) * ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) := by
      dsimp only [θ]
      field_simp [hdiff_pos.ne']
      ring
    exact (min_le_left _ _).trans (hineq.trans_eq hrhs_eq)
  · have ht_gt : μ_star < t := lt_of_not_ge ht
    have hrhs_ge :
        μ_star ^ h ≤ μ₁ ^ h + (t - μ₁) * ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) := by
      have h1 : (μ_star - μ₁) * ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) ≤
          (t - μ₁) * ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right ht_gt.le μ₁) hslope_nonneg
      have h2 : μ₁ ^ h + (μ_star - μ₁) * ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) = μ_star ^ h := by
        field_simp [hdiff_pos.ne']
        ring
      linarith
    exact (min_le_right _ _).trans hrhs_ge

private lemma am_gm_aux {h : ℕ} (hh : 2 ≤ h) {μ₁ α : ℝ} (hμ₁ : 0 ≤ μ₁) (hle : μ₁ ≤ α) :
    (α - μ₁) * μ₁ ^ (h - 1) ≤ (1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ) * α ^ h := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  let w₁ : ℝ := 1 / (h : ℝ)
  let w₂ : ℝ := 1 - 1 / (h : ℝ)
  let p₁ : ℝ := ((h : ℝ) - 1) * (α - μ₁)
  let p₂ : ℝ := μ₁
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by
    dsimp only [w₂]
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
    have : 1 / (h : ℝ) ≤ 1 := (div_le_one hh_pos).mpr this
    linarith
  have hp₁ : 0 ≤ p₁ := mul_nonneg hh1_pos.le (sub_nonneg.mpr hle)
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hμ₁ hw_sum
  have harith : w₁ * p₁ + w₂ * p₂ = (1 - 1 / (h : ℝ)) * α := by
    dsimp only [w₁, w₂, p₁, p₂]
    field_simp [hh_pos.ne']
    ring
  rw [harith] at hamgm
  have hpow := pow_le_pow_left₀ (by positivity) hamgm h
  have hlhs_pow : (p₁ ^ w₁ * p₂ ^ w₂) ^ h = ((h : ℝ) - 1) * ((α - μ₁) * μ₁ ^ (h - 1)) := by
    rw [mul_pow, ← Real.rpow_natCast (p₁ ^ w₁) h, ← Real.rpow_natCast (p₂ ^ w₂) h,
      ← Real.rpow_mul hp₁, ← Real.rpow_mul hμ₁]
    have hw1h : w₁ * (h : ℝ) = 1 := by dsimp only [w₁]; field_simp [hh_pos.ne']
    have hw2h : w₂ * (h : ℝ) = ((h - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      dsimp only [w₂]
      field_simp [hh_pos.ne']
    rw [hw1h, hw2h, Real.rpow_one, Real.rpow_natCast]
    dsimp only [p₁, p₂]
    ring
  have hrhs_pow :
      ((1 - 1 / (h : ℝ)) * α) ^ h =
        ((h : ℝ) - 1) * ((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ) * α ^ h) := by
    rw [mul_pow]
    have hpow_succ : (1 - 1 / (h : ℝ)) ^ h = (1 - 1 / (h : ℝ)) ^ (h - 1) * (1 - 1 / (h : ℝ)) := by
      nth_rw 2 [← Nat.sub_add_cancel (by omega : 1 ≤ h)]
      exact pow_succ _ _
    rw [hpow_succ]
    have hfrac : 1 - 1 / (h : ℝ) = ((h : ℝ) - 1) / (h : ℝ) := by
      field_simp [hh_pos.ne']
    rw [hfrac]
    ring
  rw [hlhs_pow, hrhs_pow] at hpow
  exact le_of_mul_le_mul_left hpow hh1_pos

private noncomputable def muRemoved {M : Type*} [AddCommGroup M] [DecidableEq M]
    (h : ℕ) (B : Fin h → Finset M) (E Z : Finset M) : ℝ :=
  (1 / (h : ℝ)) * ∑ i : Fin h, (((Z + B i) \ (E + B i)).card : ℝ) / (Z.card : ℝ)

private lemma main_equal_partition_induction {M : Type*} [AddCommGroup M] [DecidableEq M]
    {h : ℕ} (hh : 2 ≤ h) (A : Finset M) (B : Fin h → Finset M)
    {μ₁ μ_star : ℝ} (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ_star)
    (hS_bound : ((Finset.univ.sum B).card : ℝ) ≤ μ_star ^ h) :
    ∀ (n : ℕ) (E : Finset M),
      E ⊆ A → (A \ E).card = n → (∀ Z ⊆ A \ E, Z.Nonempty → μ₁ ≤ muRemoved h B E Z) →
      (((A + Finset.univ.sum B) \ (E + Finset.univ.sum B)).card : ℝ) ≤
        μ₁ ^ h * ((A \ E).card : ℝ) +
          ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) *
            ((1 / (h : ℝ)) * ∑ i : Fin h, (((A + B i) \ (E + B i)).card : ℝ) -
              μ₁ * ((A \ E).card : ℝ)) := by
  let S := Finset.univ.sum B
  let slope := (μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hE_sub hn h_min
    by_cases hn0 : n = 0
    · subst hn0
      have hAE_emp : A \ E = ∅ := Finset.card_eq_zero.mp hn
      have hA_eq : A = E :=
        Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hAE_emp) hE_sub
      subst hA_eq
      simp
    · have hAE_ne : (A \ E).Nonempty := Finset.card_pos.mp (hn ▸ Nat.pos_of_ne_zero hn0)
      let subs : Finset (Finset M) := (A \ E).powerset.filter Finset.Nonempty
      have hsubs_ne : subs.Nonempty :=
        ⟨A \ E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hAE_ne⟩⟩
      obtain ⟨X, hX_mem, hX_min_sub⟩ := Finset.exists_min_image subs (muRemoved h B E) hsubs_ne
      obtain ⟨hX_pow, hX_ne⟩ := Finset.mem_filter.mp hX_mem
      have hX_sub : X ⊆ A \ E := Finset.mem_powerset.mp hX_pow
      have hX_min : ∀ Z ⊆ A \ E, Z.Nonempty → muRemoved h B E X ≤ muRemoved h B E Z := by
        intro Z hZ hZ_ne
        exact hX_min_sub Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ, hZ_ne⟩)
      let μ := muRemoved h B E X
      have hμ₁_le_μ : μ₁ ≤ μ := h_min X hX_sub hX_ne
      have hhh_pos : (0 : ℝ) < (h : ℝ) := by positivity
      have hX_restrict :
          (((X + S) \ (E + S)).card : ℝ) ≤ μ ^ h * (X.card : ℝ) := by
        have hmin_sum : ∀ Z ⊆ A \ E, Z.Nonempty →
            (∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ) / (X.card : ℝ)) ≤
              (∑ i : Fin h, (((Z + B i) \ (E + B i)).card : ℝ) / (Z.card : ℝ)) := by
          intro Z hZ hZ_ne
          have hle := mul_le_mul_of_nonneg_left (hX_min Z hZ hZ_ne) hhh_pos.le
          dsimp only [muRemoved] at hle
          rwa [← mul_assoc, mul_one_div_cancel hhh_pos.ne', one_mul,
            ← mul_assoc, mul_one_div_cancel hhh_pos.ne', one_mul] at hle
        exact card_sum_sdiff_le_of_minimizes_removed_sumset (by omega : 1 ≤ h) A E B hX_ne hX_sub
          hmin_sum
      have hX_prod : (((X + S) \ (E + S)).card : ℝ) ≤ μ_star ^ h * (X.card : ℝ) := by
        have h1 : ((X + S) \ (E + S)).card ≤ (X + S).card :=
          Finset.card_le_card Finset.sdiff_subset
        have h2 : (X + S).card ≤ X.card * S.card := Finset.card_add_le
        calc (((X + S) \ (E + S)).card : ℝ)
            ≤ (X.card : ℝ) * (S.card : ℝ) := by exact_mod_cast h1.trans h2
          _ ≤ (X.card : ℝ) * μ_star ^ h :=
              mul_le_mul_of_nonneg_left hS_bound (Nat.cast_nonneg _)
          _ = μ_star ^ h * (X.card : ℝ) := mul_comm _ _
      have hX_min_bound :
          (((X + S) \ (E + S)).card : ℝ) ≤ min (μ ^ h) (μ_star ^ h) * (X.card : ℝ) := by
        have hle := le_min hX_restrict hX_prod
        rwa [min_mul_of_nonneg _ _ (Nat.cast_nonneg X.card)]
      have hsec := secant_min_pow_le hh hμ₁.le hlt hμ₁_le_μ
      have hX_sec :
          (((X + S) \ (E + S)).card : ℝ) ≤
            μ₁ ^ h * (X.card : ℝ) +
              slope * ((1 / (h : ℝ)) * ∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ) -
                μ₁ * (X.card : ℝ)) := by
        have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
        have hμX :
            μ * (X.card : ℝ) = (1 / (h : ℝ)) * ∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ) := by
          dsimp only [μ, muRemoved]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ hX_pos.ne'
        have hmul := mul_le_mul_of_nonneg_right hsec hX_pos.le
        have hcalc : (μ₁ ^ h + (μ - μ₁) * slope) * (X.card : ℝ) =
            μ₁ ^ h * (X.card : ℝ) + slope * (μ * (X.card : ℝ) - μ₁ * (X.card : ℝ)) := by
          dsimp only [slope]
          ring
        rw [hcalc, hμX] at hmul
        exact hX_min_bound.trans hmul
      let E' := E ∪ X
      have hE'_sub : E' ⊆ A := Finset.union_subset hE_sub (hX_sub.trans Finset.sdiff_subset)
      have hAE_split : A \ E = X ∪ (A \ E') := by
        ext x
        simp only [E', Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxA, hxE⟩
          by_cases hxX : x ∈ X
          · exact Or.inl hxX
          · exact Or.inr ⟨hxA, fun h ↦ h.elim hxE hxX⟩
        · rintro (hxX | ⟨hxA, hxEX⟩)
          · exact Finset.mem_sdiff.mp (hX_sub hxX)
          · exact ⟨hxA, fun hxE ↦ hxEX (Or.inl hxE)⟩
      have hAE_disj : Disjoint X (A \ E') := by
        rw [Finset.disjoint_left]
        intro x hxX hxAE'
        exact (Finset.mem_sdiff.mp hxAE').2 (Finset.mem_union_right E hxX)
      have hcard_AE : (A \ E).card = X.card + (A \ E').card := by
        rw [hAE_split, Finset.card_union_of_disjoint hAE_disj]
      have hAE'_lt : (A \ E').card < n := by
        have := hX_ne.card_pos
        omega
      have h_min' : ∀ Z ⊆ A \ E', Z.Nonempty → μ₁ ≤ muRemoved h B E' Z := by
        intro Z hZ hZ_ne
        have hXZ_sub : X ∪ Z ⊆ A \ E := by
          refine Finset.union_subset hX_sub (fun z hz ↦ ?_)
          have hz' := Finset.mem_sdiff.mp (hZ hz)
          exact Finset.mem_sdiff.mpr ⟨hz'.1, fun hzE ↦ hz'.2 (Finset.mem_union_left X hzE)⟩
        have hXZ_disj : Disjoint X Z := by
          rw [Finset.disjoint_left]
          intro z hzX hzZ
          exact (Finset.mem_sdiff.mp (hZ hzZ)).2 (Finset.mem_union_right E hzX)
        have hXZ_ne : (X ∪ Z).Nonempty := Finset.Nonempty.inl hX_ne
        have hXZ_card : ((X ∪ Z).card : ℝ) = (X.card : ℝ) + (Z.card : ℝ) := by
          rw [Finset.card_union_of_disjoint hXZ_disj, Nat.cast_add]
        have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ_ne.card_pos
        have hXZ_pos : (0 : ℝ) < ((X ∪ Z).card : ℝ) := by
          have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
          rw [hXZ_card]
          linarith
        have hmin_XZ : μ ≤ muRemoved h B E (X ∪ Z) := hX_min (X ∪ Z) hXZ_sub hXZ_ne
        have hmul := mul_le_mul_of_nonneg_left hmin_XZ hXZ_pos.le
        have hmu_XZ : muRemoved h B E (X ∪ Z) * ((X ∪ Z).card : ℝ) =
            μ * (X.card : ℝ) + muRemoved h B E' Z * (Z.card : ℝ) := by
          dsimp only [muRemoved, μ]
          rw [← Finset.sum_div, mul_assoc, div_mul_cancel₀ _ hXZ_pos.ne']
          have hsum_split :
              ∑ i : Fin h, ((((X ∪ Z) + B i) \ (E + B i)).card : ℝ) =
                (∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ)) +
                  ∑ i : Fin h, (((Z + B i) \ (E' + B i)).card : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.union_add]
            have hE'B : E' + B i = (E + B i) ∪ (X + B i) := Finset.union_add
            have hcs := card_sdiff_union_eq (X + B i) (Z + B i) (E + B i)
            rw [← hE'B] at hcs
            exact_mod_cast hcs
          have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
          rw [hsum_split, mul_add]
          congr 1
          · rw [← Finset.sum_div, mul_assoc, div_mul_cancel₀ _ hX_pos.ne']
          · rw [← Finset.sum_div, mul_assoc, div_mul_cancel₀ _ hZ_pos.ne']
        have hle_mul : μ * ((X.card : ℝ) + (Z.card : ℝ)) ≤
            μ * (X.card : ℝ) + muRemoved h B E' Z * (Z.card : ℝ) := by
          calc μ * ((X.card : ℝ) + (Z.card : ℝ))
              = ((X ∪ Z).card : ℝ) * μ := by rw [← hXZ_card, mul_comm]
            _ ≤ ((X ∪ Z).card : ℝ) * muRemoved h B E (X ∪ Z) := hmul
            _ = muRemoved h B E (X ∪ Z) * ((X ∪ Z).card : ℝ) := mul_comm _ _
            _ = μ * (X.card : ℝ) + muRemoved h B E' Z * (Z.card : ℝ) := hmu_XZ
        have hle_Z : μ * (Z.card : ℝ) ≤ muRemoved h B E' Z * (Z.card : ℝ) := by linarith
        exact hμ₁_le_μ.trans (le_of_mul_le_mul_right hle_Z hZ_pos)
      have h_ih := ih (A \ E').card hAE'_lt E' hE'_sub rfl h_min'
      have hS_split : (((A + S) \ (E + S)).card : ℝ) =
          (((X + S) \ (E + S)).card : ℝ) + (((A + S) \ (E' + S)).card : ℝ) := by
        exact_mod_cast card_add_sdiff_split hE_sub hX_sub S
      have hB_split :
          (∑ i : Fin h, (((A + B i) \ (E + B i)).card : ℝ)) =
            (∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ)) +
              ∑ i : Fin h, (((A + B i) \ (E' + B i)).card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact_mod_cast card_add_sdiff_split hE_sub hX_sub (B i)
      have hAE_cast : ((A \ E).card : ℝ) = (X.card : ℝ) + ((A \ E').card : ℝ) := by
        exact_mod_cast hcard_AE
      rw [hS_split, hB_split, hAE_cast]
      linarith

/-! ### Proposition 3.1 (`main.tex:199–205, 260–345`) -/

private lemma main_equal_error_combine {h m : ℕ} (hh : 2 ≤ h) (hm : 2 ≤ m)
    {μ₁ μ_star α : ℝ} (hμ₁_pos : 0 < μ₁) (hμ₁_le_α : μ₁ ≤ α) (hμ_lt : μ₁ < μ_star)
    (hμ_star_eq : μ_star = μ₁ * (m : ℝ) ^ (1 / (h : ℝ)))
    (hμ_star_pow : μ_star ^ h = μ₁ ^ h * (m : ℝ)) :
    μ₁ ^ h * (m : ℝ) + ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) * ((α - μ₁) * (m : ℝ)) ≤
      (1 + mainErrorTerm h m) *
        (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * α ^ h * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt_one : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hα_nonneg : 0 ≤ α := hμ₁_pos.le.trans hμ₁_le_α
  have h1h_pos : 0 < 1 - 1 / (h : ℝ) := by
    have hh_ge : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have : 1 / (h : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh_ge
    linarith
  let C_h : ℝ := (1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)
  have hden_pos : 0 < 1 - (m : ℝ) ^ (-(1 / (h : ℝ))) := by
    have : (m : ℝ) ^ (-(1 / (h : ℝ))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hm_gt_one (neg_lt_zero.mpr (by positivity))
    linarith
  have hden_lt : 1 - (m : ℝ) ^ (-(1 / (h : ℝ))) < 1 := by
    have : 0 < (m : ℝ) ^ (-(1 / (h : ℝ))) := Real.rpow_pos_of_pos hm_pos _
    linarith
  have hinv_gt_one : 1 < (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ :=
    (one_lt_inv₀ hden_pos).mpr hden_lt
  have hterm1 : μ₁ ^ h * (m : ℝ) ≤
      (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ * (α ^ h * (m : ℝ)) := by
    have h1 : μ₁ ^ h * (m : ℝ) ≤ α ^ h * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ₁_pos.le hμ₁_le_α h) hm_pos.le
    have h2 : α ^ h * (m : ℝ) ≤
        (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ * (α ^ h * (m : ℝ)) :=
      le_mul_of_one_le_left (by positivity) hinv_gt_one.le
    exact h1.trans h2
  have hslope_bound :
      (μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁) ≤
        (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
          (μ₁ ^ (h - 1) * (m : ℝ) ^ (1 - 1 / (h : ℝ))) := by
    have hnum_le : μ_star ^ h - μ₁ ^ h ≤ μ₁ ^ h * (m : ℝ) := by
      rw [hμ_star_pow]
      have : 0 < μ₁ ^ h := pow_pos hμ₁_pos h
      linarith
    have hden_eq : μ_star - μ₁ =
        μ₁ * (m : ℝ) ^ (1 / (h : ℝ)) * (1 - (m : ℝ) ^ (-(1 / (h : ℝ)))) := by
      have hmul_inv : (m : ℝ) ^ (1 / (h : ℝ)) * (m : ℝ) ^ (-(1 / (h : ℝ))) = 1 := by
        rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
      calc μ_star - μ₁
          = μ₁ * (m : ℝ) ^ (1 / (h : ℝ)) - μ₁ := by rw [hμ_star_eq]
        _ = μ₁ * ((m : ℝ) ^ (1 / (h : ℝ)) -
              (m : ℝ) ^ (1 / (h : ℝ)) * (m : ℝ) ^ (-(1 / (h : ℝ)))) := by
              rw [hmul_inv]; ring
        _ = μ₁ * (m : ℝ) ^ (1 / (h : ℝ)) * (1 - (m : ℝ) ^ (-(1 / (h : ℝ)))) := by ring
    have hμ_diff_pos : 0 < μ_star - μ₁ := sub_pos.mpr hμ_lt
    have hstep1 : (μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁) ≤
        (μ₁ ^ h * (m : ℝ)) / (μ_star - μ₁) :=
      div_le_div_of_nonneg_right hnum_le hμ_diff_pos.le
    have hpow_h : μ₁ ^ h = μ₁ * μ₁ ^ (h - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ h)]
      exact pow_succ' μ₁ (h - 1)
    have hpow_m : (m : ℝ) = (m : ℝ) ^ (1 - 1 / (h : ℝ)) * (m : ℝ) ^ (1 / (h : ℝ)) := by
      rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
    have hstep2 : (μ₁ ^ h * (m : ℝ)) / (μ_star - μ₁) =
        (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ * (μ₁ ^ (h - 1) * (m : ℝ) ^ (1 - 1 / (h : ℝ))) := by
      rw [hden_eq, hpow_h]
      nth_rw 1 [hpow_m]
      have hr1_ne : (m : ℝ) ^ (1 / (h : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      field_simp [hμ₁_pos.ne', hden_pos.ne', hr1_ne]
    exact hstep1.trans_eq hstep2
  have hterm2 :
      ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) * ((α - μ₁) * (m : ℝ)) ≤
        (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
          (C_h * α ^ h * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
    have ham : (α - μ₁) * (m : ℝ) ≥ 0 := mul_nonneg (sub_nonneg.mpr hμ₁_le_α) hm_pos.le
    have h1 :
        ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) * ((α - μ₁) * (m : ℝ)) ≤
          ((1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ * (μ₁ ^ (h - 1) * (m : ℝ) ^ (1 - 1 / (h : ℝ)))) *
            ((α - μ₁) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hslope_bound ham
    have hm_rpow :
        (m : ℝ) ^ (1 - 1 / (h : ℝ)) * (m : ℝ) = (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)) := by
      nth_rw 2 [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]
      congr 1
      ring
    have h2 :
        ((1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ * (μ₁ ^ (h - 1) * (m : ℝ) ^ (1 - 1 / (h : ℝ)))) *
            ((α - μ₁) * (m : ℝ)) =
          (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
            (((α - μ₁) * μ₁ ^ (h - 1)) * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
      rw [← hm_rpow]
      ring
    have hamgm := am_gm_aux hh hμ₁_pos.le hμ₁_le_α
    have h3 :
        (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
            (((α - μ₁) * μ₁ ^ (h - 1)) * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) ≤
          (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
            ((C_h * α ^ h) * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
      gcongr
    calc ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) * ((α - μ₁) * (m : ℝ))
        ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := h3
      _ = (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
            (C_h * α ^ h * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by ring
  have hcomb : μ₁ ^ h * (m : ℝ) + ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) * ((α - μ₁) * (m : ℝ)) ≤
      (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
        (α ^ h * (m : ℝ) + C_h * α ^ h * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
    calc μ₁ ^ h * (m : ℝ) + ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) * ((α - μ₁) * (m : ℝ))
        ≤ (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ * (α ^ h * (m : ℝ)) +
            (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
              (C_h * α ^ h * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := add_le_add hterm1 hterm2
      _ = _ := by ring
  have hm_split : (m : ℝ) = (m : ℝ) ^ (-(1 - 1 / (h : ℝ))) * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)) := by
    rw [← Real.rpow_add hm_pos]
    have hexp : -(1 - 1 / (h : ℝ)) + (2 - (1 : ℝ) / (h : ℝ)) = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hC_cancel : ((h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1)) * C_h = 1 := by
    dsimp only [C_h]
    have h1h_ne : (1 - 1 / (h : ℝ)) ^ (h - 1) ≠ 0 := pow_ne_zero _ h1h_pos.ne'
    calc ((h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1)) * ((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ))
        = ((h : ℝ) / (h : ℝ)) *
            ((1 - 1 / (h : ℝ)) ^ (h - 1) / (1 - 1 / (h : ℝ)) ^ (h - 1)) := by ring
      _ = 1 * 1 := by rw [div_self hh_pos.ne', div_self h1h_ne]
      _ = 1 := one_mul 1
  refine hcomb.trans_eq ?_
  rw [mainErrorTerm_of_two_le hh]
  nth_rw 2 [hm_split]
  calc (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
        (α ^ h * ((m : ℝ) ^ (-(1 - 1 / (h : ℝ))) * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) +
          C_h * α ^ h * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)))
      = (1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
          (((h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1)) * C_h *
            (α ^ h * ((m : ℝ) ^ (-(1 - 1 / (h : ℝ))) * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)))) +
            C_h * α ^ h * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by rw [hC_cancel, one_mul]
    _ = (1 + ((1 - (m : ℝ) ^ (-(1 / (h : ℝ))))⁻¹ *
          (1 + (h : ℝ) / (1 - 1 / (h : ℝ)) ^ (h - 1) * (m : ℝ) ^ (-(1 - 1 / (h : ℝ)))) - 1)) *
          (C_h * α ^ h * (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by ring

/-- Quantitative Proposition 3.1 (`main.tex:199–205, 260–345`): for `1 ≤ h`, `2 ≤ m`,
`α : ℚ` (`0 < α`), and finite sets `A, B_1, ..., B_h` in an abelian group with `|A| = m` and
`|A + B_i| ≤ α m` for all `i`,
`|A + B_1 + ... + B_h| ≤ (1 + mainErrorTerm h m) * ((1 - 1/h)^(h-1)/h) * α^h * m^(2 - 1/h)`. -/
theorem main_equal_quantitative {M : Type*} [AddCommGroup M] [DecidableEq M]
    {h m : ℕ} (hh : 1 ≤ h) (hm : 2 ≤ m) {α : ℚ} (hα : 0 < α)
    (A : Finset M) (B : Fin h → Finset M)
    (hA : A.card = m) (hB : ∀ i : Fin h, ((A + B i).card : ℝ) ≤ (α : ℝ) * (m : ℝ)) :
    ((A + Finset.univ.sum B).card : ℝ) ≤
      (1 + mainErrorTerm h m) *
        (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * (α : ℝ) ^ h *
          (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
  rcases Nat.eq_or_lt_of_le hh with rfl | hh2
  · have hsum : Finset.univ.sum B = B 0 := Fin.sum_univ_one B
    rw [hsum, mainErrorTerm_one]
    norm_num
    exact hB 0
  · have hh2' : 2 ≤ h := hh2
    have hα_pos : (0 : ℝ) < (α : ℝ) := Rat.cast_pos.mpr hα
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    by_cases hB_ne : ∀ i : Fin h, (B i).Nonempty
    · have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
      let subs0 : Finset (Finset M) := (A \ ∅).powerset.filter Finset.Nonempty
      have hsubs0_ne : subs0.Nonempty :=
        ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp), hA_ne⟩⟩
      obtain ⟨X₁, hX₁_mem, hX₁_min_sub⟩ := Finset.exists_min_image subs0 (muRemoved h B ∅) hsubs0_ne
      obtain ⟨hX₁_pow, hX₁_ne⟩ := Finset.mem_filter.mp hX₁_mem
      have hX₁_sub : X₁ ⊆ A := by simpa using Finset.mem_powerset.mp hX₁_pow
      have hX₁_min : ∀ Z ⊆ A \ ∅, Z.Nonempty → muRemoved h B ∅ X₁ ≤ muRemoved h B ∅ Z := by
        intro Z hZ hZ_ne
        exact hX₁_min_sub Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ, hZ_ne⟩)
      let μ₁ := muRemoved h B ∅ X₁
      have hμ₁_ge_one : 1 ≤ μ₁ := by
        have hX₁_pos : (0 : ℝ) < (X₁.card : ℝ) := Nat.cast_pos.mpr hX₁_ne.card_pos
        have hterm : ∀ i : Fin h,
            1 ≤ (((X₁ + B i) \ (∅ + B i)).card : ℝ) / (X₁.card : ℝ) := by
          intro i
          rw [Finset.empty_add, Finset.sdiff_empty, le_div_iff₀ hX₁_pos, one_mul]
          exact_mod_cast card_le_card_add_of_nonempty X₁ (hB_ne i)
        have hsum_ge :
            (h : ℝ) ≤ ∑ i : Fin h, (((X₁ + B i) \ (∅ + B i)).card : ℝ) / (X₁.card : ℝ) := by
          calc (h : ℝ)
              = ∑ _i : Fin h, (1 : ℝ) := by simp
            _ ≤ ∑ i : Fin h, (((X₁ + B i) \ (∅ + B i)).card : ℝ) / (X₁.card : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ hterm i
        have := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
        simpa [μ₁, muRemoved, hh_pos.ne'] using this
      have hμ₁_pos : 0 < μ₁ := by linarith
      have hμ₁_le_α : μ₁ ≤ (α : ℝ) := by
        have hA_min := hX₁_min A (by simp) hA_ne
        have hmuA : muRemoved h B ∅ A ≤ (α : ℝ) := by
          dsimp only [muRemoved]
          have hterm : ∀ i : Fin h,
              (((A + B i) \ (∅ + B i)).card : ℝ) / (A.card : ℝ) ≤ (α : ℝ) := by
            intro i
            rw [Finset.empty_add, Finset.sdiff_empty, hA, div_le_iff₀ hm_pos]
            exact hB i
          calc (1 / (h : ℝ)) * ∑ i : Fin h, (((A + B i) \ (∅ + B i)).card : ℝ) / (A.card : ℝ)
              ≤ (1 / (h : ℝ)) * ∑ _i : Fin h, (α : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
            _ = (α : ℝ) := by simp [hh_pos.ne']
        exact hA_min.trans hmuA
      let S := Finset.univ.sum B
      have hX₁_S_bound : ((X₁ + S).card : ℝ) ≤ μ₁ ^ h * (m : ℝ) := by
        have hmin_sum : ∀ Z ⊆ A \ ∅, Z.Nonempty →
            (∑ i : Fin h, (((X₁ + B i) \ (∅ + B i)).card : ℝ) / (X₁.card : ℝ)) ≤
              (∑ i : Fin h, (((Z + B i) \ (∅ + B i)).card : ℝ) / (Z.card : ℝ)) := by
          intro Z hZ hZ_ne
          have hle := mul_le_mul_of_nonneg_left (hX₁_min Z hZ hZ_ne) hh_pos.le
          dsimp only [muRemoved] at hle
          rwa [← mul_assoc, mul_one_div_cancel hh_pos.ne', one_mul,
            ← mul_assoc, mul_one_div_cancel hh_pos.ne', one_mul] at hle
        have hres := card_sum_sdiff_le_of_minimizes_removed_sumset hh A ∅ B hX₁_ne
          (by simpa using hX₁_sub) hmin_sum
        rw [Finset.empty_add, Finset.sdiff_empty] at hres
        have hcard_le : (X₁.card : ℝ) ≤ (m : ℝ) := by
          rw [← hA]
          exact_mod_cast Finset.card_le_card hX₁_sub
        exact hres.trans (mul_le_mul_of_nonneg_left hcard_le (pow_nonneg hμ₁_pos.le h))
      have hS_bound : (S.card : ℝ) ≤ μ₁ ^ h * (m : ℝ) := by
        have hS_le : S.card ≤ (X₁ + S).card := by
          rw [add_comm]
          exact card_le_card_add_of_nonempty S hX₁_ne
        exact (Nat.cast_le.mpr hS_le).trans hX₁_S_bound
      let μ_star : ℝ := μ₁ * (m : ℝ) ^ (1 / (h : ℝ))
      have hm_gt_one : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr (by omega)
      have hrpow_gt_one : 1 < (m : ℝ) ^ (1 / (h : ℝ)) :=
        Real.one_lt_rpow hm_gt_one (by positivity)
      have hμ_lt : μ₁ < μ_star := lt_mul_of_one_lt_right hμ₁_pos hrpow_gt_one
      have hμ_star_pow : μ_star ^ h = μ₁ ^ h * (m : ℝ) := by
        dsimp only [μ_star]
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / (h : ℝ))) h,
          ← Real.rpow_mul hm_pos.le]
        have hpow_one : (1 / (h : ℝ)) * (h : ℝ) = 1 := by field_simp [hh_pos.ne']
        rw [hpow_one, Real.rpow_one]
      have hS_bound' : (S.card : ℝ) ≤ μ_star ^ h := by rwa [hμ_star_pow]
      have h_ind := main_equal_partition_induction hh2' A B hμ₁_pos hμ_lt hS_bound'
        (A \ ∅).card ∅ (Finset.empty_subset A) rfl hX₁_min
      simp only [Finset.empty_add, Finset.sdiff_empty, hA] at h_ind
      have hsum_AB :
          (1 / (h : ℝ)) * ∑ i : Fin h, ((A + B i).card : ℝ) ≤ (α : ℝ) * (m : ℝ) := by
        calc (1 / (h : ℝ)) * ∑ i : Fin h, ((A + B i).card : ℝ)
            ≤ (1 / (h : ℝ)) * ∑ _i : Fin h, (α : ℝ) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hB i) (by positivity)
          _ = (α : ℝ) * (m : ℝ) := by simp [hh_pos.ne']
      have hslope_nonneg : 0 ≤ (μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁) :=
        div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hμ₁_pos.le hμ_lt.le h))
          (sub_pos.mpr hμ_lt).le
      have h_lin : ((A + S).card : ℝ) ≤
          μ₁ ^ h * (m : ℝ) +
            ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) * (((α : ℝ) - μ₁) * (m : ℝ)) := by
        have h1 : ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) *
              ((1 / (h : ℝ)) * ∑ i : Fin h, ((A + B i).card : ℝ) - μ₁ * (m : ℝ)) ≤
            ((μ_star ^ h - μ₁ ^ h) / (μ_star - μ₁)) * (((α : ℝ) - μ₁) * (m : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hslope_nonneg
          linarith
        exact h_ind.trans (add_le_add_right h1 _)
      exact h_lin.trans
        (main_equal_error_combine hh2' hm hμ₁_pos hμ₁_le_α hμ_lt rfl hμ_star_pow)
    · push Not at hB_ne
      obtain ⟨i, hi_emp⟩ := hB_ne
      have hsum_emp : Finset.univ.sum B = ∅ := finset_sum_eq_empty_of_exists_empty B hi_emp
      rw [hsum_emp, Finset.add_empty, Finset.card_empty, Nat.cast_zero]
      have herr : 0 ≤ 1 + mainErrorTerm h m := by linarith [mainErrorTerm_nonneg hh hm]
      have h1h : 0 ≤ 1 - 1 / (h : ℝ) := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        have : 1 / (h : ℝ) ≤ 1 := div_le_one_of_le₀ hh1 (by positivity)
        linarith
      positivity

/-- Asymptotic `1 + o_{m → ∞}(1)` form of Proposition 3.1 (`main.tex:199–205`):
for every `h ≥ 1`, positive rational `α`, and `ε > 0`, there exists `M₀` such that for all `m ≥ M₀`,
commutative groups `M`, and finite sets `A, B_1, ..., B_h ⊆ M` with `|A| = m` and
`|A + B_i| ≤ α m`,
`|A + B_1 + ... + B_h| ≤ (1 + ε) * ((1 - 1/h)^(h-1)/h) * α^h * m^(2 - 1/h)`. -/
theorem proposition_main_equal {h : ℕ} (hh : 1 ≤ h) {α : ℚ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ {M : Type u} [AddCommGroup M] [DecidableEq M]
      (A : Finset M) (B : Fin h → Finset M),
      A.card = m → (∀ i : Fin h, ((A + B i).card : ℝ) ≤ (α : ℝ) * (m : ℝ)) →
      ((A + Finset.univ.sum B).card : ℝ) ≤
        (1 + ε) *
          (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * (α : ℝ) ^ h *
            (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) := by
  obtain ⟨M₁, hM₁⟩ :=
    Filter.eventually_atTop.mp ((tendsto_mainErrorTerm_zero h hh).eventually (Iio_mem_nhds hε))
  refine ⟨max 2 M₁, fun m hm M _ _ A B hA hB ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left 2 M₁).trans hm
  have hm1 : M₁ ≤ m := (le_max_right 2 M₁).trans hm
  have hquant := main_equal_quantitative hh hm2 hα A B hA hB
  have hle : 1 + mainErrorTerm h m ≤ 1 + ε := by linarith [hM₁ m hm1]
  have hC_nonneg : 0 ≤ ((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * (α : ℝ) ^ h *
      (m : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)) := by
    have h1h : 0 ≤ 1 - 1 / (h : ℝ) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have : 1 / (h : ℝ) ≤ 1 := div_le_one_of_le₀ hh1 (by positivity)
      linarith
    have hα_nonneg : (0 : ℝ) ≤ (α : ℝ) := (Rat.cast_pos.mpr hα).le
    positivity
  exact hquant.trans (mul_le_mul_of_nonneg_right hle hC_nonneg)

end Papers.arxiv_1309_2191
