module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Boros and Eszter Gselmann, "Hyers--Ulam stability of derivations and linear functions",
arXiv:1307.0638v1 (2013-07-02; DOI: 10.1007/s00010-010-0026-1),
https://arxiv.org/abs/1307.0638v1.
Original paper copyright (c) 2013 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1307_0638.Preliminaries

import PaperLib.Analysis.Real.CauchyFunctional

/-!
# Section 2 Inequalities for Additive Functions (`arxiv-1307.0638`)

This module formalizes Section 2 of Boros and Gselmann, *Hyers--Ulam stability of derivations and
linear functions* (`arXiv:1307.0638`):

1. *Rational-density scaling* (`Real.abs_pow_sub_mul_zpow_le_of_interval`): upgrading a constant
   bound on `|f (x ^ n) - x ^ (n - m) * g (x ^ m)|` over a positive-length interval `I` to the
   global power-weighted bound `L * |x| ^ n` on `ℝ \ {0}`.
2. *Proof-step counterexample and `S_n`-symmetrized Lemma 2.1* (`Real.cyclicH`,
   `Real.not_isSymmetric_cyclicH_finFour`, `Real.exists_derivation_of_abs_pow_sub_le_on_interval`,
   `Real.exists_derivation_of_abs_pow_sub_le`): exhibiting the non-symmetry of the cyclic average
   `Real.cyclicH` for `n = 4, m = 2` on general additive maps `ℝ →+ ℝ`, and proving Lemma 2.1
   via full `S_n`-symmetrization (`MultilinearMap.symmetrize`) across the same-sign and
   opposite-exponent regimes (`n = -m ∨ n.sign = m.sign`), in both the interval-localized and
   global forms.
3. *Lemma 2.2 and Rational-Power Corollary*
   (`Real.exists_derivation_of_abs_pow_sub_mul_le_on_interval`,
   `Real.exists_derivation_of_abs_pow_sub_mul_le`,
   `Real.exists_derivation_of_abs_rpow_sub_le_on_interval`,
   `Real.exists_derivation_of_abs_zpow_sub_le_on_interval`): proving Lemma 2.2 for all distinct
   nonzero integers `n, m ∈ ℤ \ {0}` (removing the restriction `n, m ≠ 1` and localizing to an
   interval `I` of positive length), together with the single-function rational-power corollary on
   positive intervals `I ⊆ Set.Ioi 0`.
4. *Non-vacuity witnesses*: concrete non-linear additive pairs `(f, g)` built from a nonzero
   `ℚ`-derivation (`Real.exists_derivation_ne_zero`) jointly satisfying all hypotheses of the
   interval-localized Lemma 2.1, Lemma 2.2, and rational-power Corollary.

## Main declarations

- `Papers.arxiv_1307_0638.cyclicH`, `Papers.arxiv_1307_0638.cyclicH_def`,
  `Papers.arxiv_1307_0638.cyclicH_apply`,
  `Papers.arxiv_1307_0638.not_isSymmetric_cyclicH_finFour`: cyclic average from the proof of
  Lemma 2.1 and its `(n, m) = (4, 2)` symmetry counterexample.
- `Papers.arxiv_1307_0638.abs_pow_sub_mul_zpow_le_of_interval`: rational-density scaling lemma.
- `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le_on_interval`,
  `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le`: interval-localized and global
  Lemma 2.1.
- `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le_on_interval`,
  `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le`: interval-localized and global
  Lemma 2.3.
- `Papers.arxiv_1307_0638.exists_derivation_of_abs_rpow_sub_le_on_interval`,
  `Papers.arxiv_1307_0638.exists_derivation_of_abs_zpow_sub_le_on_interval`: rational-power and
  integer-power Corollary 2.4.
- `Papers.arxiv_1307_0638.exists_addMonoidHom_pair_not_linear_abs_pow_sub_le_on_interval`,
  `Papers.arxiv_1307_0638.exists_addMonoidHom_not_linear_abs_rpow_sub_le_on_interval`: non-linear
  derivation witnesses establishing joint satisfiability of the Section 2 hypotheses.

## Source correspondence

- `main.tex` (Section 2):
  - Proof of Lemma 2.1, cyclic `H` (lines 371–382): `Papers.arxiv_1307_0638.cyclicH`,
    `Papers.arxiv_1307_0638.not_isSymmetric_cyclicH_finFour`.
  - Lemma 2.1: `Papers.arxiv_1307_0638.abs_pow_sub_mul_zpow_le_of_interval`,
    `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le_on_interval`,
    `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le`.
  - Lemma 2.3: `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le_on_interval`,
    `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le`.
  - Corollary 2.4: `Papers.arxiv_1307_0638.exists_derivation_of_abs_rpow_sub_le_on_interval`,
    `Papers.arxiv_1307_0638.exists_derivation_of_abs_zpow_sub_le_on_interval`.

## Formalization notes

See `README.md#formalization-notes` regarding the cyclic-shift formula for `H` in the proof
of Lemma 2.1 (`Papers.arxiv_1307_0638.not_isSymmetric_cyclicH_finFour`).
-/

@[expose] public section

namespace Papers.arxiv_1307_0638

open Filter Finset MeasureTheory Real Set

section CyclicCounterexample

/-- Cyclic-shift average subtracting `(1 / n)` times the sum over `s : Fin n` of
`(∏ i : Fin (n - m), x ((s + i) % n)) * g (∏ j : Fin m, x ((s + (n - m) + j) % n))`
from `f (∏ i, x i)` for `f, g : ℝ → ℝ`, `n, m : ℕ`, and `x : Fin n → ℝ`. -/
noncomputable def cyclicH (f g : ℝ → ℝ) (n m : ℕ) (x : Fin n → ℝ) : ℝ :=
  f (∏ i : Fin n, x i) -
    (1 / (n : ℝ)) * ∑ s : Fin n,
      (∏ i : Fin (n - m),
        x ⟨(s.1 + i.1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩) *
      g (∏ j : Fin m,
        x ⟨(s.1 + (n - m) + j.1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩)

/-- Definitional equality for `Real.cyclicH`. -/
theorem cyclicH_def (f g : ℝ → ℝ) (n m : ℕ) :
    cyclicH f g n m = fun x : Fin n → ℝ ↦
      f (∏ i : Fin n, x i) -
        (1 / (n : ℝ)) * ∑ s : Fin n,
          (∏ i : Fin (n - m),
            x ⟨(s.1 + i.1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩) *
          g (∏ j : Fin m,
            x ⟨(s.1 + (n - m) + j.1) % n,
              Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩) :=
  rfl

/-- Pointwise evaluation formula for `Real.cyclicH`. -/
@[simp, grind =]
theorem cyclicH_apply (f g : ℝ → ℝ) (n m : ℕ) (x : Fin n → ℝ) :
    cyclicH f g n m x =
      f (∏ i : Fin n, x i) -
        (1 / (n : ℝ)) * ∑ s : Fin n,
          (∏ i : Fin (n - m),
            x ⟨(s.1 + i.1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩) *
          g (∏ j : Fin m,
            x ⟨(s.1 + (n - m) + j.1) % n,
              Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩) :=
  rfl

/-- Counterexample showing that `Real.cyclicH` for `n = 4, m = 2` need not be invariant under
coordinate permutations even when `f` and `g` are additive endomorphisms `ℝ →+ ℝ`. -/
theorem not_isSymmetric_cyclicH_finFour :
    ∃ (f g : ℝ →+ ℝ) (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ),
      cyclicH f g 4 2 (x ∘ σ) ≠ cyclicH f g 4 2 x := by
  obtain ⟨g, hg1, hgsqrt⟩ := exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  have hg2 : g 2 = 0 := by
    have hsq : (2 : ℝ) = ((2 : ℚ) : ℝ) * (1 : ℝ) := by norm_num
    rw [hsq, addMonoidHom_ratCast_mul g 2 1, hg1, mul_zero]
  let x : Fin 4 → ℝ := fun i ↦ if i.1 < 2 then 1 else √2
  let x' : Fin 4 → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 else √2
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hxσ : x ∘ σ = x' := by
    have hσ0 : σ 0 = 0 := by decide
    have hσ1 : σ 1 = 2 := by decide
    have hσ2 : σ 2 = 1 := by decide
    have hσ3 : σ 3 = 3 := by decide
    ext i
    fin_cases i
    · simp [x, x', hσ0]
    · simp [x, x', hσ1]
    · simp [x, x', hσ2]
    · simp [x, x', hσ3]
  refine ⟨0, g, σ, x, ?_⟩
  have hx1 : cyclicH (0 : ℝ →+ ℝ) g 4 2 x = -(√2 / 2) := by
    rw [cyclicH_apply, Fin.sum_univ_four]
    simp only [AddMonoidHom.zero_apply, Fin.prod_univ_two, zero_sub, Nat.reduceSub, Nat.add_zero,
      Nat.zero_mod, Nat.mod_self, Nat.reduceAdd, Nat.reduceMod, Nat.one_mod, Fin.coe_ofNat_eq_mod,
      x]
    norm_num [hg1, hg2, hgsqrt]
    ring
  have hx2 : cyclicH (0 : ℝ →+ ℝ) g 4 2 (x ∘ σ) = -√2 := by
    rw [hxσ, cyclicH_apply, Fin.sum_univ_four]
    simp only [AddMonoidHom.zero_apply, Fin.prod_univ_two, zero_sub, Nat.reduceSub, Nat.add_zero,
      Nat.zero_mod, Nat.mod_self, Nat.reduceAdd, Nat.reduceMod, Nat.one_mod, Fin.coe_ofNat_eq_mod,
      x']
    norm_num [hgsqrt]
    ring
  rw [hx1, hx2]
  have hpos : (0 : ℝ) < √2 := by positivity
  intro heq
  linarith

end CyclicCounterexample

section RationalScaling

private lemma exists_Ioo_nonzero_closure_subset {I : Set ℝ}
    (hI : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ I) :
    ∃ a b : ℝ, a < b ∧ (0 < a ∨ b < 0) ∧ Set.Ioo a b ⊆ I := by
  obtain ⟨a, b, hab, hsub⟩ := hI
  by_cases hb : 0 < b
  · let a' : ℝ := max a 0
    have ha'b : a' < b := max_lt hab hb
    refine ⟨(a' + b) / 2, b, by linarith, Or.inl (by linarith [le_max_right a 0]), ?_⟩
    intro x hx
    exact hsub ⟨lt_of_le_of_lt (le_max_left a 0) (by linarith [hx.1]), hx.2⟩
  · have hb0 : b ≤ 0 := not_lt.mp hb
    refine ⟨a, (a + b) / 2, by linarith, Or.inr (by linarith), ?_⟩
    intro x hx
    exact hsub ⟨hx.1, lt_trans hx.2 (by linarith)⟩

/-- **Rational-Density Scaling Lemma.** If additive functions `f, g : ℝ →+ ℝ` satisfy
`|f (x ^ n) - x ^ (n - m) * g (x ^ m)| ≤ K` on a set `I` containing a non-degenerate open
interval, then there exists `L ≥ 0` such that `|f (x ^ n) - x ^ (n - m) * g (x ^ m)| ≤ L * |x| ^ n`
for all `x ≠ 0`. -/
theorem abs_pow_sub_mul_zpow_le_of_interval {f g : ℝ →+ ℝ} {n m : ℤ} {I : Set ℝ}
    (hI : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ I) {K : ℝ}
    (hbdd : ∀ x ∈ I, x ≠ 0 → |f (x ^ n) - x ^ (n - m) * g (x ^ m)| ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, x ≠ 0 →
      |f (x ^ n) - x ^ (n - m) * g (x ^ m)| ≤ L * |x| ^ n := by
  obtain ⟨a, b, hab, hab_nz, hsub⟩ := exists_Ioo_nonzero_closure_subset hI
  have hmid_mem : (a + b) / 2 ∈ I := hsub ⟨by linarith, by linarith⟩
  have hmid_ne : (a + b) / 2 ≠ 0 := by
    rcases hab_nz with ha | hb <;> linarith
  have hK : 0 ≤ K := (abs_nonneg _).trans (hbdd _ hmid_mem hmid_ne)
  let m₀ : ℝ := min |a| |b|
  let M₀ : ℝ := max |a| |b|
  have hm₀_pos : 0 < m₀ := by
    rcases hab_nz with ha | hb
    · exact lt_min (abs_pos.mpr ha.ne') (abs_pos.mpr (ha.trans hab).ne')
    · exact lt_min (abs_pos.mpr (hab.trans hb).ne) (abs_pos.mpr hb.ne)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hm₀_pos (min_le_of_left_le (le_max_left |a| |b|))
  let L : ℝ := max (m₀ ^ (-n)) (M₀ ^ (-n)) * K
  have hL : 0 ≤ L := mul_nonneg (le_trans (by positivity) (le_max_left _ _)) hK
  refine ⟨L, hL, fun x hx ↦ ?_⟩
  have hrat : ∃ r : ℚ, a < (r : ℝ) * x ∧ (r : ℝ) * x < b := by
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have hdiv_lt : b / x < a / x := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_lt_mul_of_neg_right hab (inv_lt_zero.mpr hx_neg)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hdiv_lt
      have hr1' := mul_lt_mul_of_neg_right hr1 hx_neg
      have hr2' := mul_lt_mul_of_neg_right hr2 hx_neg
      rw [div_mul_cancel₀ _ hx] at hr1' hr2'
      exact ⟨r, hr2', hr1'⟩
    · have hdiv_lt : a / x < b / x := div_lt_div_of_pos_right hab hx_pos
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hdiv_lt
      have hr1' := mul_lt_mul_of_pos_right hr1 hx_pos
      have hr2' := mul_lt_mul_of_pos_right hr2 hx_pos
      rw [div_mul_cancel₀ _ hx] at hr1' hr2'
      exact ⟨r, hr1', hr2'⟩
  obtain ⟨r, hr1, hr2⟩ := hrat
  have hrx_mem : (r : ℝ) * x ∈ I := hsub ⟨hr1, hr2⟩
  have hrx_bounds : m₀ < |(r : ℝ) * x| ∧ |(r : ℝ) * x| < M₀ := by
    rcases hab_nz with ha | hb
    · have hy_pos : 0 < (r : ℝ) * x := ha.trans hr1
      rw [abs_of_pos hy_pos]
      exact ⟨(min_le_left |a| |b|).trans_lt (by rwa [abs_of_pos ha]),
        hr2.trans_le ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    · have hy_neg : (r : ℝ) * x < 0 := hr2.trans hb
      rw [abs_of_neg hy_neg]
      have ha_neg : a < 0 := hab.trans hb
      exact ⟨(min_le_right |a| |b|).trans_lt (by rw [abs_of_neg hb]; linarith),
        (by rw [abs_of_neg ha_neg]; linarith : -((r : ℝ) * x) < |a|).trans_le
          (le_max_left |a| |b|)⟩
  have hrx_ne : (r : ℝ) * x ≠ 0 := abs_pos.mp (hm₀_pos.trans hrx_bounds.1)
  have hr_ne_R : (r : ℝ) ≠ 0 := right_ne_zero_of_mul (by rwa [mul_comm] at hrx_ne)
  have hr_ne : r ≠ 0 := by exact_mod_cast hr_ne_R
  have hscale : f (((r : ℝ) * x) ^ n) - ((r : ℝ) * x) ^ (n - m) * g (((r : ℝ) * x) ^ m) =
      (r : ℝ) ^ n * (f (x ^ n) - x ^ (n - m) * g (x ^ m)) := by
    have hf_sc : f (((r : ℝ) * x) ^ n) = (r : ℝ) ^ n * f (x ^ n) := by
      rw [mul_zpow, show (r : ℝ) ^ n = ((r ^ n : ℚ) : ℝ) by push_cast; rfl,
        addMonoidHom_ratCast_mul]
    have hg_sc : g (((r : ℝ) * x) ^ m) = (r : ℝ) ^ m * g (x ^ m) := by
      rw [mul_zpow, show (r : ℝ) ^ m = ((r ^ m : ℚ) : ℝ) by push_cast; rfl,
        addMonoidHom_ratCast_mul]
    have hrpow : (r : ℝ) ^ (n - m) * (r : ℝ) ^ m = (r : ℝ) ^ n := by
      rw [← zpow_add₀ hr_ne_R, sub_add_cancel]
    rw [hf_sc, hg_sc, mul_zpow]
    calc (r : ℝ) ^ n * f (x ^ n) - (r : ℝ) ^ (n - m) * x ^ (n - m) * ((r : ℝ) ^ m * g (x ^ m))
        = (r : ℝ) ^ n * f (x ^ n) -
            ((r : ℝ) ^ (n - m) * (r : ℝ) ^ m) * (x ^ (n - m) * g (x ^ m)) := by ring
      _ = (r : ℝ) ^ n * (f (x ^ n) - x ^ (n - m) * g (x ^ m)) := by rw [hrpow]; ring
  have hK_rx := hbdd ((r : ℝ) * x) hrx_mem hrx_ne
  rw [hscale, abs_mul, abs_zpow] at hK_rx
  have hrn_pos : 0 < |(r : ℝ)| ^ n := zpow_pos (abs_pos.mpr hr_ne_R) n
  have hdiv : |f (x ^ n) - x ^ (n - m) * g (x ^ m)| ≤ K * |(r : ℝ)| ^ (-n) := by
    rw [zpow_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀' hrn_pos).mpr hK_rx
  have hrx_abs : |(r : ℝ) * x| = |(r : ℝ)| * |x| := abs_mul (r : ℝ) x
  have h_abs_r_pow : |(r : ℝ)| ^ (-n) ≤ max (m₀ ^ (-n)) (M₀ ^ (-n)) * |x| ^ n := by
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hr_pos : 0 < |(r : ℝ)| := abs_pos.mpr hr_ne_R
    rcases le_or_gt 0 n with hn0 | hn0
    · have hm_lt : m₀ < |(r : ℝ)| * |x| := hrx_abs ▸ hrx_bounds.1
      have hinv : |(r : ℝ)|⁻¹ ≤ m₀⁻¹ * |x| := by
        rw [inv_mul_eq_div]
        refine (inv_le_iff_one_le_mul₀ hr_pos).mpr ?_
        rw [div_mul_eq_mul_div, one_le_div hm₀_pos]
        linarith
      have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hinv n.toNat
      have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, hn_eq,
        inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hM_lt : |(r : ℝ)| * |x| < M₀ := hrx_abs ▸ hrx_bounds.2
      have hr_le : |(r : ℝ)| ≤ M₀ * |x|⁻¹ :=
        (le_mul_inv_iff₀ hx_pos).mpr hM_lt.le
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hr_le (-n).toNat
      have hneg_eq : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, hneg_eq,
        inv_zpow, ← zpow_neg, neg_neg] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  calc |f (x ^ n) - x ^ (n - m) * g (x ^ m)|
      ≤ K * |(r : ℝ)| ^ (-n) := hdiv
    _ ≤ K * (max (m₀ ^ (-n)) (M₀ ^ (-n)) * |x| ^ n) :=
        mul_le_mul_of_nonneg_left h_abs_r_pow hK
    _ = L * |x| ^ n := by dsimp [L]; ring

end RationalScaling

section WeightedPowerBounds

private lemma prod_finset_update_split {α : Type*} [DecidableEq α] (s : Finset α) (v : α → ℝ)
    (i : α) (x y : ℝ) :
    (∏ j ∈ s, Function.update v i (x + y) j) =
      if i ∈ s then
        (∏ j ∈ s, Function.update v i x j) + (∏ j ∈ s, Function.update v i y j)
      else ∏ j ∈ s, v j := by
  split_ifs with hi
  · rw [← Finset.mul_prod_erase s _ hi, ← Finset.mul_prod_erase s _ hi,
      ← Finset.mul_prod_erase s _ hi]
    simp only [Function.update_self]
    have hrest : ∀ z : ℝ,
        (∏ j ∈ s.erase i, Function.update v i z j) = ∏ j ∈ s.erase i, v j := by
      intro z
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hrest (x + y), hrest x, hrest y, add_mul]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne]
    intro hji; subst hji; exact hi hj

private lemma isMultiadditive_prod_sub_prod_mul (f g : ℝ →+ ℝ) {a b : ℕ} (hba : b < a) :
    GroupPolynomial.IsMultiadditive (fun v : Fin a → ℝ ↦
      f (∏ i : Fin a, v i) -
        (∏ i ∈ Finset.univ.filter (fun j : Fin a ↦ j.1 < a - b), v i) *
          g (∏ i ∈ Finset.univ.filter (fun j : Fin a ↦ a - b ≤ j.1), v i)) := by
  rw [GroupPolynomial.isMultiadditive_iff]
  intro v i x y
  let s₁ : Finset (Fin a) := Finset.univ.filter (fun j : Fin a ↦ j.1 < a - b)
  let s₂ : Finset (Fin a) := Finset.univ.filter (fun j : Fin a ↦ a - b ≤ j.1)
  have hf_add : f (∏ j : Fin a, Function.update v i (x + y) j) =
      f (∏ j : Fin a, Function.update v i x j) +
        f (∏ j : Fin a, Function.update v i y j) := by
    rw [prod_finset_update_split]
    simp only [Finset.mem_univ, ↓reduceIte, map_add]
  have h1 := prod_finset_update_split s₁ v i x y
  have h2 := prod_finset_update_split s₂ v i x y
  by_cases hi1 : i.1 < a - b
  · have hi_s1 : i ∈ s₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩
    have hi_s2 : i ∉ s₂ := by simp [s₂]; omega
    simp only [hi_s1, ↓reduceIte] at h1
    simp only [hi_s2, ↓reduceIte] at h2
    have h2x : (∏ j ∈ s₂, Function.update v i x j) = ∏ j ∈ s₂, v j :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne]; intro hji; subst hji; exact hi_s2 hj
    have h2y : (∏ j ∈ s₂, Function.update v i y j) = ∏ j ∈ s₂, v j :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne]; intro hji; subst hji; exact hi_s2 hj
    rw [hf_add, h1, h2, h2x, h2y]
    ring
  · have hi_s1 : i ∉ s₁ := by simp [s₁]; omega
    have hi_s2 : i ∈ s₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    simp only [hi_s1, ↓reduceIte] at h1
    simp only [hi_s2, ↓reduceIte] at h2
    have h1x : (∏ j ∈ s₁, Function.update v i x j) = ∏ j ∈ s₁, v j :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne]; intro hji; subst hji; exact hi_s1 hj
    have h1y : (∏ j ∈ s₁, Function.update v i y j) = ∏ j ∈ s₁, v j :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne]; intro hji; subst hji; exact hi_s1 hj
    rw [hf_add, h1, h2, h1x, h1y, map_add]
    ring

private lemma filter_lt_sub_card (a b : ℕ) :
    (Finset.univ.filter (fun j : Fin a ↦ j.1 < a - b)).card = a - b := by
  have heq : Finset.univ.filter (fun j : Fin a ↦ j.1 < a - b) =
      (Finset.range (a - b)).attach.map
        ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.sub_le a b)⟩,
          fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun hj ↦ ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨k, hk, hkj⟩ ↦ by subst hkj; exact hk⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma filter_ge_sub_card (a b : ℕ) (hba : b ≤ a) :
    (Finset.univ.filter (fun j : Fin a ↦ a - b ≤ j.1)).card = b := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin a ↦ j.1 < a - b))
      (Finset.univ.filter (fun j : Fin a ↦ a - b ≤ j.1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter] at hj1 hj2
    omega
  have hunion : Finset.univ.filter (fun j : Fin a ↦ j.1 < a - b) ∪
      Finset.univ.filter (fun j : Fin a ↦ a - b ≤ j.1) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (lt_or_ge j.1 (a - b))
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, filter_lt_sub_card a b] at hsum
  omega

private lemma exists_derivation_of_abs_pow_sub_le_zpow_pos_lt {f g : ℝ →+ ℝ} {a b : ℕ}
    (hb : 0 < b) (hba : b < a) {L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ x : ℝ, x ≠ 0 → |f (x ^ a) - x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b)| ≤ L * |x| ^ a) :
    ∃ F G : Derivation ℚ ℝ ℝ,
      (∀ x : ℝ, (a : ℝ) * F x = (b : ℝ) * G x) ∧
      (∀ x : ℝ, f x = F x + f 1 * x) ∧
      (∀ x : ℝ, g x = G x + g 1 * x) := by
  let s₁ : Finset (Fin a) := Finset.univ.filter (fun j : Fin a ↦ j.1 < a - b)
  let s₂ : Finset (Fin a) := Finset.univ.filter (fun j : Fin a ↦ a - b ≤ j.1)
  let H₀ : (Fin a → ℝ) → ℝ := fun v ↦
    f (∏ i : Fin a, v i) - (∏ i ∈ s₁, v i) * g (∏ i ∈ s₂, v i)
  have hH₀_add : GroupPolynomial.IsMultiadditive H₀ := isMultiadditive_prod_sub_prod_mul f g hba
  let H := hH₀_add.toMultilinearMap.toRatMultilinearMap.symmetrize
  have hH_sym : H.IsSymmetric := MultilinearMap.isSymmetric_symmetrize _
  have hH_add : GroupPolynomial.IsMultiadditive H :=
    GroupPolynomial.isMultiadditive_multilinearMap H
  have hH_diag : ∀ t : ℝ, H.evalDiag t = f (t ^ a) - t ^ ((a : ℤ) - (b : ℤ)) * g (t ^ b) := by
    intro t
    have hdiag : H.evalDiag t = H₀ (fun _ ↦ t) := by
      dsimp only [H]
      rw [MultilinearMap.evalDiag_symmetrize, MultilinearMap.evalDiag_toRatMultilinearMap,
        MultilinearMap.evalDiag_apply, hH₀_add.toMultilinearMap_apply]
    rw [hdiag]
    simp only [H₀, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [filter_lt_sub_card a b, filter_ge_sub_card a b hba.le,
      ← zpow_natCast t (a - b), Int.ofNat_sub hba.le]
  have hdiag_bd : ∀ t : ℝ, |H.evalDiag t| ≤ L * |t| ^ a := by
    intro t
    rw [hH_diag t]
    by_cases ht : t = 0
    · subst ht
      have hpow0 : (0 : ℝ) ^ ((a : ℤ) - (b : ℤ)) = 0 := zero_zpow _ (by omega)
      have hpa : (0 : ℝ) ^ a = 0 := zero_pow (by omega)
      simp [hpow0, hpa]
    · exact hbdd t ht
  let T : Set (Fin a → ℝ) := Set.univ.pi (fun _ : Fin a ↦ Set.Icc (0 : ℝ) 1)
  have hT_meas : MeasurableSet T := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hT_pos : 0 < volume T := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  have hH_bdd : ∀ h ∈ T, H h ≤ (a.factorial : ℝ)⁻¹ * (2 ^ a * (L * (a : ℝ) ^ a)) := by
    intro h hh
    have hrec := hH_sym.apply_eq_inv_factorial_smul_fwdDiffList h
    rw [TauCeti.fwdDiffList_ofFn_eq_sum_finset] at hrec
    have hrec_eq : H h = (a.factorial : ℝ)⁻¹ *
        ∑ s : Finset (Fin a), (-1 : ℝ) ^ (a - s.card) * H.evalDiag (∑ i ∈ s, h i) := by
      rw [hrec]
      simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, smul_sum, zsmul_eq_mul, zero_add,
        Int.cast_pow, Int.cast_neg, Int.cast_one, ← Finset.mul_sum]
    rw [hrec_eq]
    have hsum_bd : ∑ s : Finset (Fin a), |(-1 : ℝ) ^ (a - s.card) * H.evalDiag (∑ i ∈ s, h i)| ≤
        2 ^ a * (L * (a : ℝ) ^ a) := by
      have hterm : ∀ s : Finset (Fin a),
          |(-1 : ℝ) ^ (a - s.card) * H.evalDiag (∑ i ∈ s, h i)| ≤ L * (a : ℝ) ^ a := by
        intro s
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine (hdiag_bd (∑ i ∈ s, h i)).trans ?_
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ a) hL
        have hhi : ∀ i ∈ s, |h i| ≤ 1 := fun i _ ↦ by
          have hi := hh i (Set.mem_univ i)
          rw [Set.mem_Icc] at hi
          rw [abs_of_nonneg hi.1]
          exact hi.2
        calc |∑ i ∈ s, h i|
            ≤ ∑ i ∈ s, |h i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum hhi
          _ = (s.card : ℝ) := by simp
          _ ≤ (a : ℝ) := by exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin a))
      calc ∑ s : Finset (Fin a), |(-1 : ℝ) ^ (a - s.card) * H.evalDiag (∑ i ∈ s, h i)|
          ≤ ∑ _s : Finset (Fin a), (L * (a : ℝ) ^ a) := Finset.sum_le_sum fun s _ ↦ hterm s
        _ = 2 ^ a * (L * (a : ℝ) ^ a) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; rfl
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_bd) (by positivity)
  have hH_cont : Continuous H :=
    continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos hH_add
      hT_meas.nullMeasurableSet hT_pos hH_bdd
  have hH_prod := isMultiadditive_eq_mul_prod_of_continuous hH_add hH_cont
  have hH_one : H (fun _ ↦ 1) = f 1 - g 1 := by
    rw [← MultilinearMap.evalDiag_apply H (1 : ℝ), hH_diag 1,
      one_pow, one_zpow, one_pow, one_mul]
  have hfg_eq : ∀ x : ℝ, f (x ^ a) - x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b) =
      (f 1 - g 1) * x ^ a := by
    intro x
    have hx := hH_prod (fun _ ↦ x)
    rw [← MultilinearMap.evalDiag_apply H x, hH_diag x, hH_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hx
    exact hx
  let F₀ : ℝ →+ ℝ :=
    ⟨⟨fun x ↦ f x - f 1 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  let G₀ : ℝ →+ ℝ :=
    ⟨⟨fun x ↦ g x - g 1 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  have heq₀ : ∀ x : ℝ, x ≠ 0 → F₀ (x ^ (a : ℤ)) = x ^ ((a : ℤ) - (b : ℤ)) * G₀ (x ^ (b : ℤ)) := by
    intro x hx
    have h1 := hfg_eq x
    have hpow : x ^ ((a : ℤ) - (b : ℤ)) * x ^ (b : ℤ) = x ^ (a : ℤ) := by
      rw [← zpow_add₀ hx, sub_add_cancel]
    change f (x ^ (a : ℤ)) - f 1 * x ^ (a : ℤ) =
      x ^ ((a : ℤ) - (b : ℤ)) * (g (x ^ (b : ℤ)) - g 1 * x ^ (b : ℤ))
    rw [zpow_natCast, zpow_natCast]
    calc f (x ^ a) - f 1 * x ^ a
        = x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b) + (f 1 - g 1) * x ^ a - f 1 * x ^ a := by linarith
      _ = x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b) - g 1 * x ^ a := by ring
      _ = x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b) -
            g 1 * (x ^ ((a : ℤ) - (b : ℤ)) * x ^ b) := by
          rw [← zpow_natCast x b, ← zpow_natCast x a, hpow]
      _ = x ^ ((a : ℤ) - (b : ℤ)) * (g (x ^ b) - g 1 * x ^ b) := by ring
  obtain ⟨F, G, hrel, hF₀, hG₀⟩ := kannappan_kurepa (by omega : (a : ℤ) ≠ 0)
    (by omega : (b : ℤ) ≠ 0) (by omega : (a : ℤ) ≠ (b : ℤ)) heq₀
  have hF01 : F₀ 1 = 0 := by simp [F₀]
  have hG01 : G₀ 1 = 0 := by simp [G₀]
  refine ⟨F, G, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx := hrel x
    exact_mod_cast hx
  · have hFx := hF₀ x
    rw [hF01, zero_mul, add_zero] at hFx
    change f x - f 1 * x = F x at hFx
    linarith
  · have hGx := hG₀ x
    rw [hG01, zero_mul, add_zero] at hGx
    change g x - g 1 * x = G x at hGx
    linarith

private lemma exists_derivation_of_abs_pow_sub_le_zpow_pos {f g : ℝ →+ ℝ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ x : ℝ, x ≠ 0 → |f (x ^ a) - x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b)| ≤ L * |x| ^ a) :
    ∃ F G : Derivation ℚ ℝ ℝ,
      (∀ x : ℝ, (a : ℝ) * F x = (b : ℝ) * G x) ∧
      (∀ x : ℝ, f x = F x + f 1 * x) ∧
      (∀ x : ℝ, g x = G x + g 1 * x) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hswap : ∀ x : ℝ, x ≠ 0 →
        |g (x ^ b) - x ^ ((b : ℤ) - (a : ℤ)) * f (x ^ a)| ≤ L * |x| ^ b := by
      intro x hx
      have h1 := hbdd x hx
      have hpow1 : x ^ ((b : ℤ) - (a : ℤ)) * x ^ ((a : ℤ) - (b : ℤ)) = 1 := by
        rw [← zpow_add₀ hx]; simp
      have hpow2 : |x| ^ ((b : ℤ) - (a : ℤ)) * |x| ^ a = |x| ^ b := by
        rw [← zpow_natCast |x| a, ← zpow_add₀ (abs_pos.mpr hx).ne', ← zpow_natCast |x| b]
        congr 1; ring
      have heq : g (x ^ b) - x ^ ((b : ℤ) - (a : ℤ)) * f (x ^ a) =
          -(x ^ ((b : ℤ) - (a : ℤ))) * (f (x ^ a) - x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b)) := by
        calc g (x ^ b) - x ^ ((b : ℤ) - (a : ℤ)) * f (x ^ a)
            = (x ^ ((b : ℤ) - (a : ℤ)) * x ^ ((a : ℤ) - (b : ℤ))) * g (x ^ b) -
                x ^ ((b : ℤ) - (a : ℤ)) * f (x ^ a) := by rw [hpow1, one_mul]
          _ = -(x ^ ((b : ℤ) - (a : ℤ))) *
                (f (x ^ a) - x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b)) := by ring
      rw [heq, abs_mul, abs_neg, abs_zpow]
      calc |x| ^ ((b : ℤ) - (a : ℤ)) * |f (x ^ a) - x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b)|
          ≤ |x| ^ ((b : ℤ) - (a : ℤ)) * (L * |x| ^ a) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L * (|x| ^ ((b : ℤ) - (a : ℤ)) * |x| ^ a) := by ring
        _ = L * |x| ^ b := by rw [hpow2]
    obtain ⟨G, F, hrel, hgG, hfF⟩ := exists_derivation_of_abs_pow_sub_le_zpow_pos_lt ha hlt hL hswap
    exact ⟨F, G, fun x ↦ (hrel x).symm, hfF, hgG⟩
  · exact exists_derivation_of_abs_pow_sub_le_zpow_pos_lt hb hgt hL hbdd

private lemma exists_derivation_of_abs_pow_sub_le_zpow_neg_self {f g : ℝ →+ ℝ} {m : ℤ}
    (hm : m ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ x : ℝ, x ≠ 0 → |f (x ^ (-m)) - x ^ (-m - m) * g (x ^ m)| ≤ L * |x| ^ (-m)) :
    ∃ F G : Derivation ℚ ℝ ℝ,
      (∀ x : ℝ, ((-m : ℤ) : ℝ) * F x = (m : ℝ) * G x) ∧
      (∀ x : ℝ, f x = F x + f 1 * x) ∧
      (∀ x : ℝ, g x = G x + g 1 * x) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hpos_eq : ∀ u : ℝ, 0 < u → |f u⁻¹ - u⁻¹ ^ 2 * g u| ≤ L * u⁻¹ := by
    intro u hu
    let x : ℝ := u ^ ((m : ℝ)⁻¹)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hu _
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hxm : x ^ m = u := by
      dsimp [x]
      rw [← Real.rpow_intCast (u ^ ((m : ℝ)⁻¹)) m, ← Real.rpow_mul hu.le,
        inv_mul_cancel₀ hmR, Real.rpow_one]
    have hxnegm : x ^ (-m) = u⁻¹ := by rw [zpow_neg, hxm]
    have hx2m : x ^ (-m - m) = u⁻¹ ^ 2 := by
      rw [show -m - m = (-m) * 2 by ring, zpow_mul, hxnegm, zpow_two, sq]
    have hbd := hbdd x hx_ne
    rw [hxnegm, hx2m, hxm] at hbd
    have habs : |x| ^ (-m) = u⁻¹ := by
      rw [abs_of_pos hx_pos, hxnegm]
    rwa [habs] at hbd
  have hg_sq_bd : ∀ u ∈ Set.Ioo (1 : ℝ) 2,
      |g (u ^ (2 : ℤ)) - u ^ ((2 : ℤ) - (1 : ℤ)) * (2 * g u)| ≤ 36 * L + 4 * |g 1| := by
    intro u hu
    have hu1 : 1 < u := hu.1
    have hu2 : u < 2 := hu.2
    have hu_pos : 0 < u := by linarith
    have hu1_pos : 0 < u + 1 := by linarith
    have huu1_pos : 0 < u * (u + 1) := mul_pos hu_pos hu1_pos
    have hf_part : f (u * (u + 1))⁻¹ = f u⁻¹ - f (u + 1)⁻¹ := by
      have hsplit : (u * (u + 1))⁻¹ = u⁻¹ - (u + 1)⁻¹ := by
        field_simp [hu_pos.ne', hu1_pos.ne']; ring
      rw [hsplit, map_sub]
    have h1 := hpos_eq u hu_pos
    have h2 := hpos_eq (u + 1) hu1_pos
    have h3 := hpos_eq (u * (u + 1)) huu1_pos
    have hfrac : (u⁻¹ ^ 2 * g u - (u + 1)⁻¹ ^ 2 * g (u + 1) -
        (u * (u + 1))⁻¹ ^ 2 * g (u * (u + 1))) =
        -((f u⁻¹ - u⁻¹ ^ 2 * g u) - (f (u + 1)⁻¹ - (u + 1)⁻¹ ^ 2 * g (u + 1)) -
          (f (u * (u + 1))⁻¹ - (u * (u + 1))⁻¹ ^ 2 * g (u * (u + 1)))) := by
      rw [hf_part]; ring
    have hfrac_bd : |u⁻¹ ^ 2 * g u - (u + 1)⁻¹ ^ 2 * g (u + 1) -
        (u * (u + 1))⁻¹ ^ 2 * g (u * (u + 1))| ≤
        L * u⁻¹ + L * (u + 1)⁻¹ + L * (u * (u + 1))⁻¹ := by
      rw [hfrac, abs_neg]
      calc |(f u⁻¹ - u⁻¹ ^ 2 * g u) - (f (u + 1)⁻¹ - (u + 1)⁻¹ ^ 2 * g (u + 1)) -
              (f (u * (u + 1))⁻¹ - (u * (u + 1))⁻¹ ^ 2 * g (u * (u + 1)))|
          ≤ |(f u⁻¹ - u⁻¹ ^ 2 * g u) - (f (u + 1)⁻¹ - (u + 1)⁻¹ ^ 2 * g (u + 1))| +
              |f (u * (u + 1))⁻¹ - (u * (u + 1))⁻¹ ^ 2 * g (u * (u + 1))| := abs_sub _ _
        _ ≤ (|f u⁻¹ - u⁻¹ ^ 2 * g u| + |f (u + 1)⁻¹ - (u + 1)⁻¹ ^ 2 * g (u + 1)|) +
              |f (u * (u + 1))⁻¹ - (u * (u + 1))⁻¹ ^ 2 * g (u * (u + 1))| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ L * u⁻¹ + L * (u + 1)⁻¹ + L * (u * (u + 1))⁻¹ := by linarith
    have hg_id : u ^ 2 * (u + 1) ^ 2 * (u⁻¹ ^ 2 * g u - (u + 1)⁻¹ ^ 2 * g (u + 1) -
        (u * (u + 1))⁻¹ ^ 2 * g (u * (u + 1))) = 2 * u * g u - g (u ^ 2) - u ^ 2 * g 1 := by
      have hg1 : g (u + 1) = g u + g 1 := g.map_add u 1
      have hg2 : g (u * (u + 1)) = g (u ^ 2) + g u := by
        rw [show u * (u + 1) = u ^ 2 + u by ring, g.map_add]
      rw [hg1, hg2]
      field_simp [hu_pos.ne', hu1_pos.ne']
      ring
    have hmul_bd := mul_le_mul_of_nonneg_left hfrac_bd
      (by positivity : 0 ≤ u ^ 2 * (u + 1) ^ 2)
    conv_lhs at hmul_bd =>
      rw [← abs_of_pos (by positivity : 0 < u ^ 2 * (u + 1) ^ 2), ← abs_mul, hg_id]
    have hrhs_alg : u ^ 2 * (u + 1) ^ 2 * (L * u⁻¹ + L * (u + 1)⁻¹ + L * (u * (u + 1))⁻¹) =
        L * (u * (u + 1) ^ 2 + u ^ 2 * (u + 1) + u * (u + 1)) := by
      field_simp [hu_pos.ne', hu1_pos.ne']
    rw [hrhs_alg] at hmul_bd
    have hpoly_le : u * (u + 1) ^ 2 + u ^ 2 * (u + 1) + u * (u + 1) ≤ 36 := by
      nlinarith
    have h2u_eq : g (u ^ (2 : ℤ)) - u ^ ((2 : ℤ) - (1 : ℤ)) * (2 * g u) =
        -(2 * u * g u - g (u ^ 2) - u ^ 2 * g 1) - u ^ 2 * g 1 := by
      simp only [zpow_two, ← sq, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]; ring
    have hu2_le : u ^ 2 ≤ 4 := by nlinarith
    rw [h2u_eq]
    calc |-(2 * u * g u - g (u ^ 2) - u ^ 2 * g 1) - u ^ 2 * g 1|
        ≤ |-(2 * u * g u - g (u ^ 2) - u ^ 2 * g 1)| + |u ^ 2 * g 1| := abs_sub _ _
      _ = |2 * u * g u - g (u ^ 2) - u ^ 2 * g 1| + u ^ 2 * |g 1| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg u)]
      _ ≤ L * 36 + 4 * |g 1| := add_le_add (hmul_bd.trans (mul_le_mul_of_nonneg_left hpoly_le hL))
          (mul_le_mul_of_nonneg_right hu2_le (abs_nonneg _))
      _ = 36 * L + 4 * |g 1| := by ring
  let g₂ : ℝ →+ ℝ := ⟨⟨fun x ↦ 2 * g x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  obtain ⟨L_g, hLg, hgw⟩ := abs_pow_sub_mul_zpow_le_of_interval (f := g) (g := g₂) (n := 2) (m := 1)
    ⟨1, 2, by norm_num, Subset.rfl⟩ (fun x hx _ ↦ by simpa [g₂] using hg_sq_bd x hx)
  obtain ⟨G, _, _, hgG, _⟩ := exists_derivation_of_abs_pow_sub_le_zpow_pos (f := g) (g := g₂)
    (a := 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) hLg (fun x hx ↦ by
      simpa [zpow_natCast] using hgw x hx)
  have hfG_bd : ∀ v ∈ Set.Ioo (0 : ℝ) 1, |f v + G v - g 1 * v| ≤ L := by
    intro v hv
    have hv_pos : 0 < v := hv.1
    have hv_lt : v < 1 := hv.2
    have hinv := hpos_eq v⁻¹ (inv_pos.mpr hv_pos)
    rw [inv_inv] at hinv
    have hg_inv : g v⁻¹ = G v⁻¹ + g 1 * v⁻¹ := hgG v⁻¹
    have hG_inv : G v⁻¹ = -(v⁻¹ ^ 2) * G v := by
      simpa using G.map_zpow_real hv_pos.ne' (-1)
    have heq_v : f v + G v - g 1 * v = f v - v ^ 2 * g v⁻¹ := by
      rw [hg_inv, hG_inv]
      field_simp [hv_pos.ne']
      ring
    rw [heq_v]
    calc |f v - v ^ 2 * g v⁻¹|
        ≤ L * v := hinv
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hv_lt.le hL
      _ = L := mul_one L
  let diff : ℝ →+ ℝ :=
    ⟨⟨fun x ↦ f x + G x - g 1 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add, map_add]; ring⟩
  have hdiff_lin := eq_mul_one_of_bddAbove_Ioo (f := diff) zero_lt_one
    (fun v hv ↦ (le_abs_self _).trans (hfG_bd v hv))
  have hc_val : diff 1 = f 1 - g 1 := by simp [diff, G.map_one_eq_zero]
  refine ⟨-G, G, fun x ↦ ?_, fun x ↦ ?_, hgG⟩
  · simp only [neg_apply, mul_neg, Int.cast_neg]
    ring
  · have hdx := hdiff_lin x
    rw [hc_val] at hdx
    change f x + G x - g 1 * x = (f 1 - g 1) * x at hdx
    simp only [neg_apply]
    linarith

end WeightedPowerBounds

section TwoFunctionAdditiveInequality

/-- **Interval-Localized Two-Function Power-Inequality Decomposition.** Let `f, g : ℝ →+ ℝ` be
additive functions and `n, m : ℤ` be distinct nonzero integers with `n = -m ∨ n.sign = m.sign`.
Suppose there exists a set `I` containing a non-degenerate open interval `(a, b)` on which
`|f (x ^ n) - x ^ (n - m) * g (x ^ m)| ≤ K` for `x ≠ 0`. Then there exist `ℚ`-derivations
`F, G : Derivation ℚ ℝ ℝ` such that `(n : ℝ) * F x = (m : ℝ) * G x`, `f x = F x + f 1 * x`,
and `g x = G x + g 1 * x` for all `x : ℝ`. -/
theorem exists_derivation_of_abs_pow_sub_le_on_interval {f g : ℝ →+ ℝ} {n m : ℤ} (hn : n ≠ 0)
    (hm : m ≠ 0) (hnm : n ≠ m) (hsign : n = -m ∨ n.sign = m.sign) {I : Set ℝ}
    (hI : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ I) {K : ℝ}
    (hbdd : ∀ x ∈ I, x ≠ 0 → |f (x ^ n) - x ^ (n - m) * g (x ^ m)| ≤ K) :
    ∃ F G : Derivation ℚ ℝ ℝ,
      (∀ x : ℝ, (n : ℝ) * F x = (m : ℝ) * G x) ∧
      (∀ x : ℝ, f x = F x + f 1 * x) ∧
      (∀ x : ℝ, g x = G x + g 1 * x) := by
  obtain ⟨L, hL, hweighted⟩ := abs_pow_sub_mul_zpow_le_of_interval hI hbdd
  rcases hsign with rfl | hsign_eq
  · obtain ⟨F, G, hrel, hfF, hgG⟩ :=
      exists_derivation_of_abs_pow_sub_le_zpow_neg_self hm hL hweighted
    exact ⟨F, G, hrel, hfF, hgG⟩
  · rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
    · have hm_neg : m < 0 := by
        have hs : n.sign = -1 := Int.sign_eq_neg_one_iff_neg.mpr hn_neg
        rw [hs] at hsign_eq
        exact Int.sign_eq_neg_one_iff_neg.mp hsign_eq.symm
      let a : ℕ := (-n).toNat
      let b : ℕ := (-m).toNat
      have ha_eq : (a : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      have hb_eq : (b : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hpos_bd : ∀ y : ℝ, y ≠ 0 →
          |f (y ^ a) - y ^ ((a : ℤ) - (b : ℤ)) * g (y ^ b)| ≤ L * |y| ^ a := by
        intro y hy
        have hy' := hweighted y⁻¹ (inv_ne_zero hy)
        have hyn : (y⁻¹) ^ n = y ^ a := by
          rw [inv_zpow', ← zpow_natCast, ha_eq]
        have hym : (y⁻¹) ^ m = y ^ b := by
          rw [inv_zpow', ← zpow_natCast, hb_eq]
        have hynm : (y⁻¹) ^ (n - m) = y ^ ((a : ℤ) - (b : ℤ)) := by
          rw [inv_zpow', ha_eq, hb_eq]; congr 1; ring
        have habs : |y⁻¹| ^ n = |y| ^ a := by
          rw [abs_inv, inv_zpow', ← zpow_natCast, ha_eq]
        rwa [hyn, hym, hynm, habs] at hy'
      obtain ⟨F, G, hrel, hfF, hgG⟩ := exists_derivation_of_abs_pow_sub_le_zpow_pos
        (by omega) (by omega) (by omega) hL hpos_bd
      refine ⟨F, G, fun x ↦ ?_, hfF, hgG⟩
      have hx := hrel x
      have haR : (a : ℝ) = -(n : ℝ) := by exact_mod_cast ha_eq
      have hbR : (b : ℝ) = -(m : ℝ) := by exact_mod_cast hb_eq
      rw [haR, hbR] at hx
      linarith
    · have hm_pos : 0 < m := by
        have hs : n.sign = 1 := Int.sign_eq_one_iff_pos.mpr hn_pos
        rw [hs] at hsign_eq
        exact Int.sign_eq_one_iff_pos.mp hsign_eq.symm
      let a : ℕ := n.toNat
      let b : ℕ := m.toNat
      have ha_eq : (a : ℤ) = n := Int.toNat_of_nonneg (by omega)
      have hb_eq : (b : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have hpos_bd : ∀ x : ℝ, x ≠ 0 →
          |f (x ^ a) - x ^ ((a : ℤ) - (b : ℤ)) * g (x ^ b)| ≤ L * |x| ^ a := by
        intro x hx
        have hx' := hweighted x hx
        rwa [← zpow_natCast x a, ← zpow_natCast x b, ha_eq, hb_eq,
          ← zpow_natCast |x| a, ha_eq]
      obtain ⟨F, G, hrel, hfF, hgG⟩ := exists_derivation_of_abs_pow_sub_le_zpow_pos
        (by omega) (by omega) (by omega) hL hpos_bd
      refine ⟨F, G, fun x ↦ ?_, hfF, hgG⟩
      have hx := hrel x
      have haR : (a : ℝ) = (n : ℝ) := by exact_mod_cast ha_eq
      have hbR : (b : ℝ) = (m : ℝ) := by exact_mod_cast hb_eq
      rwa [haR, hbR] at hx

/-- **Global Two-Function Power-Inequality Decomposition.** Let `f, g : ℝ →+ ℝ` be additive
functions, `n, m : ℤ` be distinct nonzero integers with `n = -m ∨ n.sign = m.sign`, and suppose
`|f (x ^ n) - x ^ (n - m) * g (x ^ m)| ≤ K` for all `x ≠ 0`. Then there exist `ℚ`-derivations
`F, G : Derivation ℚ ℝ ℝ` such that `(n : ℝ) * F x = (m : ℝ) * G x`, `f x = F x + f 1 * x`,
and `g x = G x + g 1 * x` for all `x : ℝ`. -/
theorem exists_derivation_of_abs_pow_sub_le {f g : ℝ →+ ℝ} {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hnm : n ≠ m) (hsign : n = -m ∨ n.sign = m.sign) {K : ℝ}
    (hbdd : ∀ x : ℝ, x ≠ 0 → |f (x ^ n) - x ^ (n - m) * g (x ^ m)| ≤ K) :
    ∃ F G : Derivation ℚ ℝ ℝ,
      (∀ x : ℝ, (n : ℝ) * F x = (m : ℝ) * G x) ∧
      (∀ x : ℝ, f x = F x + f 1 * x) ∧
      (∀ x : ℝ, g x = G x + g 1 * x) :=
  exists_derivation_of_abs_pow_sub_le_on_interval hn hm hnm hsign
    ⟨1, 2, by norm_num, Subset.rfl⟩ (fun x _ hx ↦ hbdd x hx)

end TwoFunctionAdditiveInequality

section SingleFunctionAdditiveInequality

/-- **Interval-Localized Single-Function Power-Inequality Decomposition.** Let `f : ℝ →+ ℝ` be an
additive function, `κ : ℝ`, `n, m : ℤ` be distinct nonzero integers, and suppose there exists a
set `I` containing a non-degenerate open interval `(a, b)` on which
`|f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ K` for `x ≠ 0`. Then there exists a `ℚ`-derivation
`F : Derivation ℚ ℝ ℝ` such that `((n : ℝ) - κ * (m : ℝ)) * F x = 0` and `f x = F x + f 1 * x`
for all `x : ℝ`. -/
theorem exists_derivation_of_abs_pow_sub_mul_le_on_interval {f : ℝ →+ ℝ} {κ : ℝ} {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) (hnm : n ≠ m) {I : Set ℝ}
    (hI : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ I) {K : ℝ}
    (hbdd : ∀ x ∈ I, x ≠ 0 → |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ K) :
    ∃ F : Derivation ℚ ℝ ℝ,
      (∀ x : ℝ, ((n : ℝ) - κ * (m : ℝ)) * F x = 0) ∧
      (∀ x : ℝ, f x = F x + f 1 * x) := by
  let gκ : ℝ →+ ℝ := ⟨⟨fun x ↦ κ * f x, by simp⟩, fun x y ↦ by dsimp; rw [map_add, mul_add]⟩
  have hbdd_gκ : ∀ x ∈ I, x ≠ 0 → |f (x ^ n) - x ^ (n - m) * gκ (x ^ m)| ≤ K := fun x hx hx0 ↦ by
    simpa [gκ, mul_left_comm, mul_assoc] using hbdd x hx hx0
  by_cases hsign : n = -m ∨ n.sign = m.sign
  · obtain ⟨F, G, hrel, hfF, hgG⟩ :=
      exists_derivation_of_abs_pow_sub_le_on_interval hn hm hnm hsign hI hbdd_gκ
    refine ⟨F, fun x ↦ ?_, hfF⟩
    have hGx : G x = κ * F x := by
      have h1 := hgG x
      have h2 := hfF x
      dsimp [gκ] at h1
      rw [h2] at h1
      linarith
    have hrel_x := hrel x
    rw [hGx] at hrel_x
    linarith
  · obtain ⟨L, hL, hweighted⟩ := abs_pow_sub_mul_zpow_le_of_interval hI hbdd_gκ
    have hweighted' : ∀ x : ℝ, x ≠ 0 →
        |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ L * |x| ^ n := fun x hx ↦ by
      simpa [gκ, mul_left_comm, mul_assoc] using hweighted x hx
    let g₂ : ℝ →+ ℝ :=
      ⟨⟨fun x ↦ κ ^ 2 * f x, by simp⟩, fun x y ↦ by dsimp; rw [map_add, mul_add]⟩
    have hsq_bd : ∀ x ∈ Set.Ioo (1 : ℝ) 2, x ≠ 0 →
        |f (x ^ (n ^ 2)) - x ^ (n ^ 2 - m ^ 2) * g₂ (x ^ (m ^ 2))| ≤
          L * (1 + |κ|) * 2 ^ (n ^ 2) := by
      intro x hx hx0
      have h1 := hweighted' (x ^ n) (zpow_ne_zero n hx0)
      have h2 := hweighted' (x ^ m) (zpow_ne_zero m hx0)
      have hxn : (x ^ n) ^ n = x ^ (n ^ 2) := by rw [← zpow_mul, sq]
      have hxm_l : (x ^ n) ^ m = (x ^ m) ^ n := by rw [← zpow_mul, ← zpow_mul, mul_comm]
      have hxm_r : (x ^ m) ^ m = x ^ (m ^ 2) := by rw [← zpow_mul, sq]
      have hp1 : (x ^ n) ^ (n - m) = x ^ (n * (n - m)) := by rw [← zpow_mul]
      have hp2 : (x ^ m) ^ (n - m) = x ^ (m * (n - m)) := by rw [← zpow_mul]
      have hpow_comb : x ^ (n * (n - m)) * x ^ (m * (n - m)) = x ^ (n ^ 2 - m ^ 2) := by
        rw [← zpow_add₀ hx0]; congr 1; ring
      have hpow_abs : |x ^ n| ^ n = |x| ^ (n ^ 2) := by
        rw [abs_zpow, ← zpow_mul, sq]
      have hpow_abs2 : |x ^ (n * (n - m))| * |x ^ m| ^ n = |x| ^ (n ^ 2) := by
        rw [abs_zpow, abs_zpow, ← zpow_mul, ← zpow_add₀ (abs_pos.mpr hx0).ne']
        congr 1; ring
      have hdecomp : f (x ^ (n ^ 2)) - x ^ (n ^ 2 - m ^ 2) * g₂ (x ^ (m ^ 2)) =
          (f ((x ^ n) ^ n) - κ * (x ^ n) ^ (n - m) * f ((x ^ n) ^ m)) +
            κ * x ^ (n * (n - m)) *
              (f ((x ^ m) ^ n) - κ * (x ^ m) ^ (n - m) * f ((x ^ m) ^ m)) := by
        dsimp [g₂]
        rw [hxn, hxm_l, hxm_r, hp1, hp2]
        calc f (x ^ (n ^ 2)) - x ^ (n ^ 2 - m ^ 2) * (κ ^ 2 * f (x ^ (m ^ 2)))
            = f (x ^ (n ^ 2)) -
                κ ^ 2 * (x ^ (n * (n - m)) * x ^ (m * (n - m))) * f (x ^ (m ^ 2)) := by
              rw [hpow_comb]; ring
          _ = _ := by ring
      have hx_le : |x| ^ (n ^ 2) ≤ (2 : ℝ) ^ (n ^ 2) := by
        have hx1 : (1 : ℝ) ≤ |x| := by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1.le
        have hx2 : |x| ≤ 2 := by rw [abs_of_pos (by linarith [hx.1])]; exact hx.2.le
        have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
        have := pow_le_pow_left₀ (abs_nonneg x) hx2 (n ^ 2).toNat
        rwa [← zpow_natCast |x|, ← zpow_natCast (2 : ℝ), Int.toNat_of_nonneg hn2] at this
      calc |f (x ^ (n ^ 2)) - x ^ (n ^ 2 - m ^ 2) * g₂ (x ^ (m ^ 2))|
          ≤ |f ((x ^ n) ^ n) - κ * (x ^ n) ^ (n - m) * f ((x ^ n) ^ m)| +
              |κ * x ^ (n * (n - m)) *
                (f ((x ^ m) ^ n) - κ * (x ^ m) ^ (n - m) * f ((x ^ m) ^ m))| := by
            rw [hdecomp]; exact abs_add_le _ _
        _ ≤ L * |x ^ n| ^ n +
              |κ| * |x ^ (n * (n - m))| * (L * |x ^ m| ^ n) := by
            refine add_le_add h1 ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = L * (1 + |κ|) * |x| ^ (n ^ 2) := by
            rw [hpow_abs]
            have h2' : |κ| * |x ^ (n * (n - m))| * (L * |x ^ m| ^ n) =
                L * |κ| * (|x ^ (n * (n - m))| * |x ^ m| ^ n) := by ring
            rw [h2', hpow_abs2]; ring
        _ ≤ L * (1 + |κ|) * 2 ^ (n ^ 2) :=
            mul_le_mul_of_nonneg_left hx_le (by positivity)
    have hn2_ne : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    have hn2_m2 : n ^ 2 ≠ m ^ 2 := by
      intro heq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with rfl | rfl
      · exact hnm rfl
      · exact hsign (Or.inl rfl)
    have hsign2 : n ^ 2 = -(m ^ 2) ∨ (n ^ 2).sign = (m ^ 2).sign := by
      right
      rw [Int.sign_eq_one_iff_pos.mpr (lt_of_le_of_ne (sq_nonneg n) hn2_ne.symm),
        Int.sign_eq_one_iff_pos.mpr (lt_of_le_of_ne (sq_nonneg m) hm2_ne.symm)]
    obtain ⟨F, _, _, hfF, _⟩ := exists_derivation_of_abs_pow_sub_le_on_interval
      hn2_ne hm2_ne hn2_m2 hsign2 ⟨1, 2, by norm_num, Subset.rfl⟩ hsq_bd
    let hfun : ℝ →+ ℝ :=
      ⟨⟨fun x ↦ ((n : ℝ) - κ * (m : ℝ)) * F x, by simp⟩,
        fun x y ↦ by dsimp; rw [map_add, mul_add]⟩
    have hfun_bd : ∀ x ∈ Set.Ioo (1 : ℝ) 2, hfun x ≤ (L + |(1 - κ) * f 1|) * 2 := by
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hx2 : x ≤ 2 := hx.2.le
      have hbd_x := hweighted' x hx_ne
      have hFn : F (x ^ n) = (n : ℝ) * x ^ (n - 1) * F x := F.map_zpow_real hx_ne n
      have hFm : F (x ^ m) = (m : ℝ) * x ^ (m - 1) * F x := F.map_zpow_real hx_ne m
      have hpow_m : x ^ (n - m) * x ^ (m - 1) = x ^ (n - 1) := by
        rw [← zpow_add₀ hx_ne]; congr 1; ring
      have hpow_n : x ^ (n - m) * x ^ m = x ^ n := by
        rw [← zpow_add₀ hx_ne]; congr 1; ring
      have hid : f (x ^ n) - κ * x ^ (n - m) * f (x ^ m) =
          ((n : ℝ) - κ * (m : ℝ)) * x ^ (n - 1) * F x + (1 - κ) * f 1 * x ^ n := by
        rw [hfF (x ^ n), hfF (x ^ m), hFn, hFm]
        calc (n : ℝ) * x ^ (n - 1) * F x + f 1 * x ^ n -
                κ * x ^ (n - m) * ((m : ℝ) * x ^ (m - 1) * F x + f 1 * x ^ m)
            = (n : ℝ) * x ^ (n - 1) * F x + f 1 * x ^ n -
                κ * (m : ℝ) * (x ^ (n - m) * x ^ (m - 1)) * F x -
                κ * f 1 * (x ^ (n - m) * x ^ m) := by ring
          _ = ((n : ℝ) - κ * (m : ℝ)) * x ^ (n - 1) * F x + (1 - κ) * f 1 * x ^ n := by
              rw [hpow_m, hpow_n]; ring
      have hxn_pos : 0 < x ^ (n - 1) := zpow_pos hx_pos (n - 1)
      have hxn_eq : x ^ n = x ^ (n - 1) * x := by
        rw [← zpow_add_one₀ hx_ne (n - 1), sub_add_cancel]
      have habs_x : |x| = x := abs_of_pos hx_pos
      have hmul_bd : |((n : ℝ) - κ * (m : ℝ)) * F x| * x ^ (n - 1) ≤
          (L + |(1 - κ) * f 1|) * x * x ^ (n - 1) := by
        have htri : |((n : ℝ) - κ * (m : ℝ)) * x ^ (n - 1) * F x| ≤
            |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| + |(1 - κ) * f 1 * x ^ n| := by
          have hsub : ((n : ℝ) - κ * (m : ℝ)) * x ^ (n - 1) * F x =
              (f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)) - (1 - κ) * f 1 * x ^ n := by
            linarith
          rw [hsub]
          exact abs_sub _ _
        calc |((n : ℝ) - κ * (m : ℝ)) * F x| * x ^ (n - 1)
            = |((n : ℝ) - κ * (m : ℝ)) * x ^ (n - 1) * F x| := by
              conv_lhs => rw [← abs_of_pos hxn_pos, ← abs_mul, mul_right_comm]
          _ ≤ L * |x| ^ n + |(1 - κ) * f 1 * x ^ n| := htri.trans (add_le_add hbd_x le_rfl)
          _ = (L + |(1 - κ) * f 1|) * x * x ^ (n - 1) := by
              rw [habs_x, abs_mul, abs_of_pos (zpow_pos hx_pos n), hxn_eq]; ring
      have hF_abs := le_of_mul_le_mul_right hmul_bd hxn_pos
      refine (le_abs_self _).trans (hF_abs.trans ?_)
      exact mul_le_mul_of_nonneg_left hx2 (by positivity)
    have hfun_lin := eq_mul_one_of_bddAbove_Ioo (f := hfun) (by norm_num : (1 : ℝ) < 2) hfun_bd
    refine ⟨F, fun x ↦ ?_, hfF⟩
    have hx := hfun_lin x
    have hfun1 : hfun 1 = 0 := by simp [hfun, F.map_one_eq_zero]
    rwa [hfun1, zero_mul] at hx

/-- **Global Single-Function Power-Inequality Decomposition.** Let `f : ℝ →+ ℝ` be an additive
function, `κ : ℝ`, `n, m : ℤ` be distinct nonzero integers, and suppose
`|f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ K` for all `x ≠ 0`. Then there exists a
`ℚ`-derivation `F : Derivation ℚ ℝ ℝ` such that `((n : ℝ) - κ * (m : ℝ)) * F x = 0` and
`f x = F x + f 1 * x` for all `x : ℝ`. -/
theorem exists_derivation_of_abs_pow_sub_mul_le {f : ℝ →+ ℝ} {κ : ℝ} {n m : ℤ} (hn : n ≠ 0)
    (hm : m ≠ 0) (hnm : n ≠ m) {K : ℝ}
    (hbdd : ∀ x : ℝ, x ≠ 0 → |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ K) :
    ∃ F : Derivation ℚ ℝ ℝ,
      (∀ x : ℝ, ((n : ℝ) - κ * (m : ℝ)) * F x = 0) ∧
      (∀ x : ℝ, f x = F x + f 1 * x) :=
  exists_derivation_of_abs_pow_sub_mul_le_on_interval hn hm hnm
    ⟨1, 2, by norm_num, Subset.rfl⟩ (fun x _ hx ↦ hbdd x hx)

/-- **Interval-Localized Rational-Power Derivation Decomposition.** Let `f : ℝ →+ ℝ` be an
additive function and `r ∈ ℚ \ {0, 1}`. Assume there exists a subset `I ⊆ (0, ∞)` containing a
non-degenerate open interval `(a, b)` on which `|f (x ^ r) - r * x ^ (r - 1) * f x| ≤ K`.
Then there exists a `ℚ`-derivation `F : Derivation ℚ ℝ ℝ` such that `f x = F x + f 1 * x`
for all `x : ℝ`. -/
theorem exists_derivation_of_abs_rpow_sub_le_on_interval {f : ℝ →+ ℝ} {r : ℚ}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0)
    (hI_len : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ I) {K : ℝ}
    (hbdd : ∀ x ∈ I, |f (x ^ (r : ℝ)) - (r : ℝ) * x ^ ((r : ℝ) - 1) * f x| ≤ K) :
    ∃ F : Derivation ℚ ℝ ℝ, ∀ x : ℝ, f x = F x + f 1 * x := by
  obtain ⟨a, b, hab, hsub⟩ := hI_len
  let a' : ℝ := (a + b) / 2
  have ha'b : a' < b := by dsimp [a']; linarith
  have ha'_mem : a' ∈ Set.Ioo a b := ⟨by dsimp [a']; linarith, ha'b⟩
  have ha'_pos : 0 < a' := hI_pos (hsub ha'_mem)
  have hsub' : Set.Ioo a' b ⊆ I := fun x hx ↦ hsub ⟨lt_trans ha'_mem.1 hx.1, hx.2⟩
  let n : ℤ := r.num
  let m : ℤ := (r.den : ℤ)
  have hn : n ≠ 0 := Rat.num_ne_zero.mpr hr0
  have hm_nat : 0 < r.den := r.pos
  have hm : m ≠ 0 := Int.natCast_ne_zero.mpr hm_nat.ne'
  have hnm : n ≠ m := by
    intro heq
    apply hr1
    rw [← Rat.num_div_den r]
    have heq' : (r.num : ℚ) = (r.den : ℚ) := by exact_mod_cast heq
    rw [heq', div_self (by exact_mod_cast hm_nat.ne')]
  have hrR : (r : ℝ) = (n : ℝ) / (m : ℝ) := by
    conv_lhs => rw [← Rat.num_div_den r]
    push_cast; rfl
  let α : ℝ := (r.den : ℝ)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (by positivity)
  have hα_lt : a' ^ α < b ^ α := Real.rpow_lt_rpow ha'_pos.le ha'b hα_pos
  have hJ_bd : ∀ y ∈ Set.Ioo (a' ^ α) (b ^ α), y ≠ 0 →
      |f (y ^ n) - (r : ℝ) * y ^ (n - m) * f (y ^ m)| ≤ K := by
    intro y hy _
    have hy_pos : 0 < y := lt_trans (Real.rpow_pos_of_pos ha'_pos α) hy.1
    have hpow_lt1 : a' < y ^ r.den := by
      have ha_eq : (a' ^ α) ^ r.den = a' := Real.rpow_inv_natCast_pow ha'_pos.le hm_nat.ne'
      calc a' = (a' ^ α) ^ r.den := ha_eq.symm
        _ < y ^ r.den := pow_lt_pow_left₀ hy.1 (Real.rpow_nonneg ha'_pos.le α) hm_nat.ne'
    have hpow_lt2 : y ^ r.den < b := by
      have hb_eq : (b ^ α) ^ r.den = b :=
        Real.rpow_inv_natCast_pow (ha'_pos.trans ha'b).le hm_nat.ne'
      calc y ^ r.den < (b ^ α) ^ r.den := pow_lt_pow_left₀ hy.2 hy_pos.le hm_nat.ne'
        _ = b := hb_eq
    have hx_mem : y ^ r.den ∈ I := hsub' ⟨hpow_lt1, hpow_lt2⟩
    have hx_n : (y ^ r.den) ^ (r : ℝ) = y ^ n := by
      rw [← Real.rpow_natCast y r.den, ← Real.rpow_mul hy_pos.le, hrR]
      have hm_neR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hmul : (r.den : ℝ) * ((n : ℝ) / (m : ℝ)) = (n : ℝ) := by
        change (m : ℝ) * ((n : ℝ) / (m : ℝ)) = (n : ℝ)
        exact mul_div_cancel₀ _ hm_neR
      rw [hmul, Real.rpow_intCast]
    have hx_nm : (y ^ r.den) ^ ((r : ℝ) - 1) = y ^ (n - m) := by
      rw [← Real.rpow_natCast y r.den, ← Real.rpow_mul hy_pos.le, hrR]
      have hm_neR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hmul : (r.den : ℝ) * ((n : ℝ) / (m : ℝ) - 1) = ((n - m : ℤ) : ℝ) := by
        have hm_eq : (r.den : ℝ) = (m : ℝ) := by dsimp [m]; norm_cast
        rw [hm_eq, mul_sub, mul_div_cancel₀ _ hm_neR, mul_one, Int.cast_sub]
      rw [hmul, Real.rpow_intCast]
    have hx_m : y ^ m = y ^ r.den := zpow_natCast y r.den
    have hbd := hbdd (y ^ r.den) hx_mem
    rwa [hx_n, hx_nm, ← hx_m] at hbd
  obtain ⟨F, _, hfF⟩ := exists_derivation_of_abs_pow_sub_mul_le_on_interval hn hm hnm
    ⟨a' ^ α, b ^ α, hα_lt, Subset.rfl⟩ hJ_bd
  exact ⟨F, hfF⟩

/-- **Interval-Localized Integer-Power Derivation Decomposition.** Let `f : ℝ →+ ℝ` be an
additive function and `k : ℤ` with `k ≠ 0` and `k ≠ 1`. Assume there exists a set `I ⊆ ℝ`
containing a non-degenerate open interval `(a, b)` on which
`|f (x ^ k) - (k : ℝ) * x ^ (k - 1) * f x| ≤ K` for `x ≠ 0`. Then there exists a `ℚ`-derivation
`F : Derivation ℚ ℝ ℝ` such that `f x = F x + f 1 * x` for all `x : ℝ`. -/
theorem exists_derivation_of_abs_zpow_sub_le_on_interval {f : ℝ →+ ℝ} {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) {I : Set ℝ} (hI : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ I)
    {K : ℝ} (hbdd : ∀ x ∈ I, x ≠ 0 → |f (x ^ k) - (k : ℝ) * x ^ (k - 1) * f x| ≤ K) :
    ∃ F : Derivation ℚ ℝ ℝ, ∀ x : ℝ, f x = F x + f 1 * x := by
  obtain ⟨F, _, hfF⟩ := exists_derivation_of_abs_pow_sub_mul_le_on_interval hk0 one_ne_zero hk1 hI
    (fun x hx hx0 ↦ by simpa [zpow_one] using hbdd x hx hx0)
  exact ⟨F, hfF⟩

end SingleFunctionAdditiveInequality

section AdditiveInequalityWitnesses

/-- Non-vacuity witness for the interval-localized two-function power inequality: there exist
genuinely non-linear additive functions `f, g : ℝ →+ ℝ` with `f ≠ g` satisfying
`|f (x ^ 2) - x ^ (2 - 1) * g (x ^ 1)| ≤ 8` on `Set.Ioo 1 2`. -/
theorem exists_addMonoidHom_pair_not_linear_abs_pow_sub_le_on_interval :
    ∃ f g : ℝ →+ ℝ, f ≠ g ∧ (¬ ∀ x : ℝ, f x = f 1 * x) ∧
      ∀ x ∈ Set.Ioo (1 : ℝ) 2, x ≠ 0 →
        |f (x ^ (2 : ℤ)) - x ^ ((2 : ℤ) - (1 : ℤ)) * g (x ^ (1 : ℤ))| ≤ 8 := by
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero
  let f : ℝ →+ ℝ :=
    ⟨⟨fun x ↦ D x + 3 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  let g : ℝ →+ ℝ :=
    ⟨⟨fun x ↦ 2 * D x + 5 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro hfg
    have h1 := DFunLike.congr_fun hfg 1
    simp [f, g, D.map_one_eq_zero] at h1
  · intro hlin
    apply hD
    ext x
    have hx := hlin x
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, D.map_one_eq_zero, zero_add,
      mul_one] at hx
    change D x = 0
    linarith
  · intro x hx hx0
    have hDx2 : D (x ^ (2 : ℤ)) = 2 * x * D x := by
      simpa using D.map_zpow_real hx0 2
    have hid : f (x ^ (2 : ℤ)) - x ^ ((2 : ℤ) - (1 : ℤ)) * g (x ^ (1 : ℤ)) = -2 * x ^ 2 := by
      simp only [f, g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, show (2 : ℤ) - 1 = 1 by norm_num,
        zpow_one]
      rw [show x ^ (2 : ℤ) = x ^ 2 by norm_cast] at hDx2 ⊢
      rw [hDx2]
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg x)]
    nlinarith [hx.1, hx.2]

/-- Non-vacuity witness for the interval-localized rational-power inequality: there exists a
non-linear additive function `f : ℝ →+ ℝ` satisfying
`|f (x ^ (3 / 2)) - (3 / 2) * x ^ (1 / 2) * f x| ≤ 12` on `Set.Ioo 1 4`. -/
theorem exists_addMonoidHom_not_linear_abs_rpow_sub_le_on_interval :
    ∃ f : ℝ →+ ℝ, (¬ ∀ x : ℝ, f x = f 1 * x) ∧
      ∀ x ∈ Set.Ioo (1 : ℝ) 4,
        |f (x ^ ((3 / 2 : ℚ) : ℝ)) - ((3 / 2 : ℚ) : ℝ) * x ^ (((3 / 2 : ℚ) : ℝ) - 1) * f x| ≤
          12 := by
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero
  let f : ℝ →+ ℝ :=
    ⟨⟨fun x ↦ D x + 3 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  refine ⟨f, ?_, ?_⟩
  · intro hlin
    apply hD
    ext x
    have hx := hlin x
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, D.map_one_eq_zero, zero_add,
      mul_one] at hx
    change D x = 0
    linarith
  · intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    let y : ℝ := x ^ ((2 : ℝ)⁻¹)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
    have hy2 : y ^ 2 = x := Real.rpow_inv_natCast_pow hx_pos.le (by norm_num)
    have hy3 : x ^ ((3 / 2 : ℚ) : ℝ) = y ^ 3 := by
      rw [← hy2, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy_pos.le]
      norm_num
    have hy1 : x ^ (((3 / 2 : ℚ) : ℝ) - 1) = y := by
      rw [← hy2, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy_pos.le]
      norm_num
    have hDy3 : D (y ^ 3) = 3 * y ^ 2 * D y := by
      simpa [zpow_natCast, show (3 : ℤ) - 1 = (2 : ℕ) by norm_num] using
        D.map_zpow_real hy_pos.ne' 3
    have hDy2 : D (y ^ 2) = 2 * y * D y := by
      simpa [zpow_natCast] using D.map_zpow_real hy_pos.ne' 2
    have hid : f (x ^ ((3 / 2 : ℚ) : ℝ)) -
        ((3 / 2 : ℚ) : ℝ) * x ^ (((3 / 2 : ℚ) : ℝ) - 1) * f x = -(3 / 2 : ℝ) * y ^ 3 := by
      rw [hy3, hy1, ← hy2]
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hDy3, hDy2]
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 / 2),
      abs_of_pos (pow_pos hy_pos 3)]
    have hy_lt : y < 2 := by
      have hy_sq : y ^ 2 < 2 ^ 2 := by rw [hy2]; linarith [hx.2]
      nlinarith
    have hy3_lt : y ^ 3 < 8 := by nlinarith
    linarith

end AdditiveInequalityWitnesses

end Papers.arxiv_1307_0638
