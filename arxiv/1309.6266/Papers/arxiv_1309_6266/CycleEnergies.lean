/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Mushtaq A. Bhat, "Energy of
   signed digraphs", arXiv:1309.6266v1, https://arxiv.org/abs/1309.6266. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6266.StrongComponents

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Energies of Signed Directed Cycles

This module formalizes the first part of Section 3 of S. Pirzada and Mushtaq A. Bhat,
*Energy of signed digraphs* (`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- `SignedDigraph.posCycle_eigenvalues`, `SignedDigraph.negCycle_eigenvalues`: exact eigenvalue
  multisets of positive and negative directed cycles `C_n` and `bfC_n`.
- `SignedDigraph.posCycle_energy_eq_sum_cos`, `SignedDigraph.negCycle_energy_eq_sum_cos`:
  trigonometric cosine-modulus sum formulas for cycle energies.
- `SignedDigraph.posCycle_energy_mod4_zero`, `SignedDigraph.posCycle_energy_odd`,
  `SignedDigraph.posCycle_energy_mod4_two`: exact closed-form energies for `C_n`
  (`2 cot(π/n)`, `csc(π/(2n))`, `2 csc(π/n)`).
- `SignedDigraph.negCycle_energy_mod4_zero`, `SignedDigraph.negCycle_energy_odd`,
  `SignedDigraph.negCycle_energy_mod4_two`, `SignedDigraph.negCycle_four_energy`,
  `SignedDigraph.posCycle_three_energy`: exact closed-form energies for `bfC_n`
  (`2 csc(π/n)`, `csc(π/(2n))`, `2 cot(π/n)`) and benchmark values.
- **Theorem 3.1**: `SignedDigraph.negCycle_two_energy_eq_zero`,
  `SignedDigraph.negCycle_energy_strictMono`,
  `SignedDigraph.unicyclic_nonBalanced_energy_le_negCycle`.
- **Theorem 3.2**: `SignedDigraph.posCycle_energy_eq_negCycle_of_odd`,
  `SignedDigraph.negCycle_energy_gt_posCycle_iff`,
  `SignedDigraph.negCycle_energy_lt_posCycle_iff`.

## Source correspondence

- Section 3 (cycle energy formulas, Theorem 3.1, Theorem 3.2) of `arXiv:1309.6266v1`.

## Formalization Notes

- In the intermediate odd-order derivation of Section 3 (`n = 2k + 1`), the paper writes a
  leading factor of `2` in `2 csc(π / (2n))`, whereas the summary table and true formula
  have `csc(π / (2n)) = (sin(π / (2n)))⁻¹` (e.g., `E(C_3) = 2 ≠ 4`; see `posCycle_three_energy`).
-/

@[expose] public section

open scoped Polynomial Real

namespace Papers.arxiv_1309_6266

/-! ### 1. Eigenvalues of Positive and Negative Cycles -/

section CycleEigenvalues

private theorem roots_X_pow_sub_one (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.X ^ n - 1 : ℂ[X]).roots =
      (Finset.range n).val.map (fun j : ℕ ↦ Complex.exp (2 * j * Real.pi * Complex.I / n)) := by
  classical
  let ζ : ℕ → ℂ := fun j ↦ Complex.exp (2 * j * Real.pi * Complex.I / n)
  let s : Finset ℂ := (Finset.range n).image ζ
  have hζ_inj : Set.InjOn ζ (Finset.range n) := by
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    rcases hab with ⟨m, hm⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcalc : ((a : ℂ) - b) = m * n := by
      have hm' := congrArg (fun z : ℂ ↦ z * (n : ℂ) / (2 * Real.pi * Complex.I)) hm
      field_simp [hpi, Complex.I_ne_zero, hnC] at hm' ⊢
      linear_combination hm'
    have hZ : (a : ℤ) - b = m * n := by exact_mod_cast hcalc
    have haZ : (a : ℤ) < n := by exact_mod_cast ha
    have hbZ : (b : ℤ) < n := by exact_mod_cast hb
    have hm0 : m = 0 := by
      rcases le_or_gt m (-1) with hm1 | hm1
      · nlinarith
      · rcases le_or_gt 1 m with hm2 | hm2
        · nlinarith
        · omega
    subst hm0; omega
  have hs_le : s.val ≤ (Polynomial.X ^ n - 1 : ℂ[X]).roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro z hz
    rw [Finset.mem_val] at hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    rw [← Polynomial.C_1, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : ℂ)),
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    have hpow : (ζ j) ^ n = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * j * Real.pi * Complex.I / n) = j * (2 * Real.pi * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hnC]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    rw [hpow, sub_self]
  have hs_card : (Polynomial.X ^ n - 1 : ℂ[X]).roots.card ≤ s.val.card := by
    rw [Finset.card_val, show s = (Finset.range n).image ζ from rfl,
      Finset.card_image_of_injOn hζ_inj, Finset.card_range]
    exact (Polynomial.card_roots' _).trans
      (by rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C])
  have heq : (Polynomial.X ^ n - 1 : ℂ[X]).roots = s.val :=
    (Multiset.eq_of_le_of_card_le hs_le hs_card).symm
  exact heq.trans (Finset.image_val_of_injOn hζ_inj)

private theorem roots_X_pow_add_one (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.X ^ n + 1 : ℂ[X]).roots =
      (Finset.range n).val.map
        (fun j : ℕ ↦ Complex.exp ((2 * j + 1) * Real.pi * Complex.I / n)) := by
  classical
  let ζ : ℕ → ℂ := fun j ↦ Complex.exp ((2 * j + 1) * Real.pi * Complex.I / n)
  let s : Finset ℂ := (Finset.range n).image ζ
  have hζ_inj : Set.InjOn ζ (Finset.range n) := by
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    rcases hab with ⟨m, hm⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcalc : ((a : ℂ) - b) = m * n := by
      have hm' := congrArg (fun z : ℂ ↦ z * (n : ℂ) / (2 * Real.pi * Complex.I)) hm
      field_simp [hpi, Complex.I_ne_zero, hnC] at hm' ⊢
      linear_combination hm' / 2
    have hZ : (a : ℤ) - b = m * n := by exact_mod_cast hcalc
    have haZ : (a : ℤ) < n := by exact_mod_cast ha
    have hbZ : (b : ℤ) < n := by exact_mod_cast hb
    have hm0 : m = 0 := by
      rcases le_or_gt m (-1) with hm1 | hm1
      · nlinarith
      · rcases le_or_gt 1 m with hm2 | hm2
        · nlinarith
        · omega
    subst hm0; omega
  have hs_le : s.val ≤ (Polynomial.X ^ n + 1 : ℂ[X]).roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro z hz
    rw [Finset.mem_val] at hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    rw [← Polynomial.C_1,
      Polynomial.mem_roots (Polynomial.monic_X_pow_add_C (1 : ℂ) (by omega)).ne_zero,
      Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    have hpow : (ζ j) ^ n = -1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * ((2 * j + 1) * Real.pi * Complex.I / n) =
          j * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hnC]
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
    rw [hpow, neg_add_cancel]
  have hs_card : (Polynomial.X ^ n + 1 : ℂ[X]).roots.card ≤ s.val.card := by
    rw [Finset.card_val, show s = (Finset.range n).image ζ from rfl,
      Finset.card_image_of_injOn hζ_inj, Finset.card_range]
    exact (Polynomial.card_roots' _).trans
      (by rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C])
  have heq : (Polynomial.X ^ n + 1 : ℂ[X]).roots = s.val :=
    (Multiset.eq_of_le_of_card_le hs_le hs_card).symm
  exact heq.trans (Finset.image_val_of_injOn hζ_inj)

namespace SignedDigraph

theorem posCycle_eigenvalues {n : ℕ} (hn : 1 ≤ n) :
    (posCycle n).eigenvalues =
      (Finset.range n).val.map
        (fun j : ℕ ↦ Complex.exp (2 * j * Real.pi * Complex.I / n)) := by
  rw [eigenvalues_def, posCycle_charpoly hn, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]
  exact roots_X_pow_sub_one n hn

theorem negCycle_eigenvalues {n : ℕ} (hn : 1 ≤ n) :
    (negCycle n).eigenvalues =
      (Finset.range n).val.map
        (fun j : ℕ ↦ Complex.exp ((2 * j + 1) * Real.pi * Complex.I / n)) := by
  rw [eigenvalues_def, negCycle_charpoly hn, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]
  exact roots_X_pow_add_one n hn

theorem posCycle_energy_eq_sum_cos {n : ℕ} (hn : 1 ≤ n) :
    (posCycle n).energy = ∑ j ∈ Finset.range n, |Real.cos (2 * j * Real.pi / n)| := by
  rw [energy_eq_sum_abs_re, posCycle_eigenvalues hn, Multiset.map_map]
  change ((Finset.range n).val.map fun j : ℕ ↦
      |(Complex.exp (2 * j * Real.pi * Complex.I / n)).re|).sum =
    ∑ j ∈ Finset.range n, |Real.cos (2 * j * Real.pi / n)|
  rw [Finset.sum_eq_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ ↦ ?_)
  have harg : (2 * (j : ℂ) * Real.pi * Complex.I / n) =
      ((2 * j * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero]

theorem negCycle_energy_eq_sum_cos {n : ℕ} (hn : 1 ≤ n) :
    (negCycle n).energy = ∑ j ∈ Finset.range n, |Real.cos ((2 * j + 1) * Real.pi / n)| := by
  rw [energy_eq_sum_abs_re, negCycle_eigenvalues hn, Multiset.map_map]
  change ((Finset.range n).val.map fun j : ℕ ↦
      |(Complex.exp ((2 * j + 1) * Real.pi * Complex.I / n)).re|).sum =
    ∑ j ∈ Finset.range n, |Real.cos ((2 * j + 1) * Real.pi / n)|
  rw [Finset.sum_eq_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ ↦ ?_)
  have harg : ((2 * (j : ℂ) + 1) * Real.pi * Complex.I / n) =
      (((2 * j + 1) * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero]

/-- For odd `n`, `E(C_n) = E(bfC_n)` (**Theorem 3.2(1)**). -/
theorem posCycle_energy_eq_negCycle_of_odd {n : ℕ} (hodd : Odd n) :
    (posCycle n).energy = (negCycle n).energy := by
  rcases hodd with ⟨k, rfl⟩
  have hn : 1 ≤ 2 * k + 1 := by omega
  rw [posCycle_energy_eq_sum_cos hn, negCycle_energy_eq_sum_cos hn]
  refine Finset.sum_bij (fun j _ ↦ (j + k) % (2 * k + 1)) (fun j _ ↦ ?_)
    (fun a ha b hb h ↦ ?_) (fun b hb ↦ ?_) (fun j hj ↦ ?_)
  · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · rw [Finset.mem_range] at ha hb
    have hmod : (a + k) ≡ (b + k) [MOD (2 * k + 1)] := h
    have : (a + k + (k + 1)) % (2 * k + 1) = (b + k + (k + 1)) % (2 * k + 1) := by
      simpa [Nat.ModEq, Nat.add_mod] using hmod.add_right (k + 1)
    have ha' : a + k + (k + 1) = a + (2 * k + 1) := by omega
    have hb' : b + k + (k + 1) = b + (2 * k + 1) := by omega
    rw [ha', hb', Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb] at this
    exact this
  · rw [Finset.mem_range] at hb
    refine ⟨(b + k + 1) % (2 * k + 1), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [Nat.mod_add_mod, show b + k + 1 + k = b + (2 * k + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hb]
  · rw [Finset.mem_range] at hj
    have hN0 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    by_cases hle : j + k < 2 * k + 1
    · rw [Nat.mod_eq_of_lt hle]
      have harg : (2 * ((j + k : ℕ) : ℝ) + 1) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) =
          2 * (j : ℝ) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) + Real.pi := by
        push_cast; field_simp [hN0]; ring
      rw [harg, Real.cos_add_pi, abs_neg]
    · have hmod : (j + k) % (2 * k + 1) = j + k - (2 * k + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hsub : 2 * k + 1 ≤ j + k := by omega
      have harg : 2 * (j : ℝ) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) =
          (2 * ((j + k - (2 * k + 1) : ℕ) : ℝ) + 1) * Real.pi / ((2 * k + 1 : ℕ) : ℝ) +
            Real.pi := by
        rw [Nat.cast_sub hsub]; push_cast; field_simp [hN0]; ring
      rw [harg, Real.cos_add_pi, abs_neg]

end SignedDigraph

end CycleEigenvalues

/-! ### 2. Closed-Form Trigonometric Energy Formulas (Section 3) -/

section TrigEnergyFormulas

private theorem two_mul_sin_mul_sum_cos (a d : ℝ) (M : ℕ) :
    2 * Real.sin (d / 2) * ∑ j ∈ Finset.range M, Real.cos (a + j * d) =
      Real.sin (a + (M - 1 / 2 : ℝ) * d) - Real.sin (a - d / 2) := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero]
    ring_nf
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep : 2 * Real.sin (d / 2) * Real.cos (a + (m : ℝ) * d) =
        Real.sin (a + ((m + 1 : ℕ) - 1 / 2 : ℝ) * d) - Real.sin (a + (m - 1 / 2 : ℝ) * d) := by
      have h1 := Real.sin_add (a + (m : ℝ) * d) (d / 2)
      have h2 := Real.sin_sub (a + (m : ℝ) * d) (d / 2)
      have harg1 : a + (m : ℝ) * d + d / 2 = a + ((m + 1 : ℕ) - 1 / 2 : ℝ) * d := by
        push_cast; ring
      have harg2 : a + (m : ℝ) * d - d / 2 = a + (m - 1 / 2 : ℝ) * d := by ring
      rw [harg1] at h1
      rw [harg2] at h2
      linarith
    rw [hstep]
    ring

private theorem sum_cos_eq_div_two_sin (a d : ℝ) (M : ℕ) (hsin : Real.sin (d / 2) ≠ 0) :
    ∑ j ∈ Finset.range M, Real.cos (a + j * d) =
      (Real.sin (a + (M - 1 / 2 : ℝ) * d) - Real.sin (a - d / 2)) / (2 * Real.sin (d / 2)) :=
  eq_div_iff (mul_ne_zero two_ne_zero hsin) |>.mpr (by
    have h := two_mul_sin_mul_sum_cos a d M
    linarith)

private theorem abs_cos_of_nonneg_le_pi_div_two {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ Real.pi / 2) :
    |Real.cos x| = Real.cos x :=
  abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx⟩)

private theorem abs_cos_of_pi_div_two_le_pi {x : ℝ} (h1 : Real.pi / 2 ≤ x) (h2 : x ≤ Real.pi) :
    |Real.cos x| = -Real.cos x := by
  have h : 0 ≤ Real.cos (Real.pi - x) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_pi_sub] at h
  exact abs_of_nonpos (by linarith)

private theorem sum_range_reflect {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range N, f (N - 1 - j) = ∑ j ∈ Finset.range N, f j := by
  refine Finset.sum_bij (fun j _ ↦ N - 1 - j) (fun j hj ↦ ?_) (fun a ha b hb h ↦ ?_)
    (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hj ⊢; omega
  · rw [Finset.mem_range] at ha hb; omega
  · rw [Finset.mem_range] at hb
    refine ⟨N - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩

namespace SignedDigraph

/-- For `n = 4k` (`k ≥ 1`), `E(C_n) = 2 cot(π / n)`. -/
theorem posCycle_energy_mod4_zero {k : ℕ} (hk : 1 ≤ k) :
    (posCycle (4 * k)).energy = 2 * Real.cot (Real.pi / (4 * k)) := by
  have hn : 1 ≤ 4 * k := by omega
  rw [posCycle_energy_eq_sum_cos hn]
  let f : ℕ → ℝ := fun j ↦ |Real.cos (2 * j * Real.pi / ((4 * k : ℕ) : ℝ))|
  change ∑ j ∈ Finset.range (4 * k), f j = 2 * Real.cot (Real.pi / (4 * k))
  have hsymm : ∀ j ∈ Finset.range (2 * k), f (2 * k + j) = f j := by
    intro j _
    dsimp [f]
    have hk_ne : ((4 * k : ℕ) : ℝ) ≠ 0 := by positivity
    have harg : 2 * ((2 * k + j : ℕ) : ℝ) * Real.pi / (4 * k : ℕ) =
        2 * (j : ℝ) * Real.pi / (4 * k : ℕ) + Real.pi := by
      push_cast; field_simp [hk_ne]; ring
    rw [harg, Real.cos_add_pi, abs_neg]
  have hdouble : ∑ j ∈ Finset.range (4 * k), f j = 2 * ∑ j ∈ Finset.range (2 * k), f j := by
    have hsplit : 4 * k = 2 * k + 2 * k := by omega
    rw [hsplit, Finset.sum_range_add]
    have h2 : ∑ j ∈ Finset.range (2 * k), f (2 * k + j) = ∑ j ∈ Finset.range (2 * k), f j :=
      Finset.sum_congr rfl hsymm
    rw [h2]; ring
  have hhalf_symm : ∀ j ∈ Finset.range k, f (2 * k - j) = f j := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp [f]
    have hk_ne : ((4 * k : ℕ) : ℝ) ≠ 0 := by positivity
    have hle : j ≤ 2 * k := by omega
    have harg : 2 * ((2 * k - j : ℕ) : ℝ) * Real.pi / (4 * k : ℕ) =
        Real.pi - 2 * (j : ℝ) * Real.pi / (4 * k : ℕ) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp [hk_ne]
      ring
    rw [harg, Real.cos_pi_sub, abs_neg]
  have hinner : ∑ j ∈ Finset.range (2 * k), f j =
      1 + 2 * ∑ j ∈ Finset.range (k - 1), Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k))) := by
    have hk_split : 2 * k = (k + 1) + (k - 1) := by omega
    have h1 : ∑ j ∈ Finset.range (2 * k), f j =
        (∑ j ∈ Finset.range (k + 1), f j) + ∑ j ∈ Finset.range (k - 1), f (k + 1 + j) := by
      conv_lhs => rw [hk_split, Finset.sum_range_add]
    have hhead : ∑ j ∈ Finset.range (k + 1), f j =
        f 0 + (∑ j ∈ Finset.range (k - 1), f (1 + j)) + f k := by
      have hk1 : k + 1 = 1 + (k - 1) + 1 := by omega
      rw [hk1, Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_range_one]
      have hlast : 1 + (k - 1) = k := by omega
      rw [hlast]
    have hf0 : f 0 = 1 := by simp [f]
    have hfk : f k = 0 := by
      dsimp [f]
      have harg : 2 * (k : ℝ) * Real.pi / (4 * k : ℕ) = Real.pi / 2 := by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hk0]; ring
      rw [harg, Real.cos_pi_div_two, abs_zero]
    have hlow : ∀ j ∈ Finset.range (k - 1),
        f (1 + j) = Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      dsimp [f]
      have harg : 2 * ((1 + j : ℕ) : ℝ) * Real.pi / (4 * k : ℕ) =
          ((j + 1 : ℕ) : ℝ) * (Real.pi / (2 * k)) := by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hk0]; ring
      rw [harg]
      refine abs_cos_of_nonneg_le_pi_div_two (by positivity) ?_
      have hle : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : j + 1 ≤ k)
      calc ((j + 1 : ℕ) : ℝ) * (Real.pi / (2 * k))
        _ ≤ k * (Real.pi / (2 * k)) := by gcongr
        _ = Real.pi / 2 := by
            have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hk0]
    have hhigh : ∑ j ∈ Finset.range (k - 1), f (k + 1 + j) =
        ∑ j ∈ Finset.range (k - 1), Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k))) := by
      calc ∑ j ∈ Finset.range (k - 1), f (k + 1 + j)
        _ = ∑ j ∈ Finset.range (k - 1), f (k + 1 + (k - 1 - 1 - j)) :=
            (sum_range_reflect (k - 1) (fun j ↦ f (k + 1 + j))).symm
        _ = ∑ j ∈ Finset.range (k - 1), f (2 * k - (1 + j)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            congr 1; omega
        _ = ∑ j ∈ Finset.range (k - 1), f (1 + j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact hhalf_symm (1 + j) (Finset.mem_range.mpr (by omega))
        _ = ∑ j ∈ Finset.range (k - 1), Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k))) :=
            Finset.sum_congr rfl hlow
    rw [h1, hhead, hf0, hfk, Finset.sum_congr rfl hlow, hhigh]
    ring
  rw [hdouble, hinner]
  have hd_pos : 0 < Real.pi / (4 * k : ℝ) := by positivity
  have hd_lt : Real.pi / (4 * k : ℝ) < Real.pi := by
    have h1lt : (1 : ℝ) < 4 * k := by exact_mod_cast (by omega : 1 < 4 * k)
    exact div_lt_self Real.pi_pos h1lt
  have hsin_ne : Real.sin (Real.pi / (4 * k)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt).ne'
  have hsum : ∑ j ∈ Finset.range (k - 1), Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k))) =
      (Real.cos (Real.pi / (4 * k)) - Real.sin (Real.pi / (4 * k))) /
        (2 * Real.sin (Real.pi / (4 * k))) := by
    have hprep : ∑ j ∈ Finset.range (k - 1), Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k))) =
        ∑ j ∈ Finset.range (k - 1),
          Real.cos (Real.pi / (2 * k) + (j : ℝ) * (Real.pi / (2 * k))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; push_cast; ring
    rw [hprep, sum_cos_eq_div_two_sin (Real.pi / (2 * k)) (Real.pi / (2 * k)) (k - 1)
      (by convert hsin_ne using 2; ring)]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : Real.pi / (2 * k) + (((k - 1 : ℕ) : ℝ) - 1 / 2) * (Real.pi / (2 * k)) =
        Real.pi / 2 - Real.pi / (4 * k) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hk0]; ring
    have h2 : Real.pi / (2 * k) - (Real.pi / (2 * k)) / 2 = Real.pi / (4 * k) := by
      field_simp [hk0]; ring
    have hdiv : (Real.pi / (2 * k)) / 2 = Real.pi / (4 * k) := by field_simp [hk0]; ring
    rw [h1, h2, hdiv, Real.sin_pi_div_two_sub]
  rw [hsum, Real.cot_eq_cos_div_sin]
  field_simp [hsin_ne]
  ring

/-- For odd `n ≥ 1`, `E(C_n) = csc(π / (2n)) = (sin(π / (2n)))⁻¹`. -/
theorem posCycle_energy_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    (posCycle n).energy = (Real.sin (Real.pi / (2 * n)))⁻¹ := by
  rw [posCycle_energy_eq_sum_cos hn]
  rcases hodd with ⟨k, rfl⟩
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp
  let N := 2 * k + 1
  let f : ℕ → ℝ := fun j ↦ |Real.cos (2 * j * Real.pi / (N : ℝ))|
  change ∑ j ∈ Finset.range N, f j = (Real.sin (Real.pi / (2 * (N : ℝ))))⁻¹
  have hsymm : ∀ j ∈ Finset.range k, f (N - 1 - j) = f (1 + j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp [f]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : 1 + j ≤ N := by omega
    have harg : 2 * ((N - 1 - j : ℕ) : ℝ) * Real.pi / N =
        2 * Real.pi - 2 * ((1 + j : ℕ) : ℝ) * Real.pi / N := by
      rw [show N - 1 - j = N - (1 + j) by omega, Nat.cast_sub hle]
      push_cast; field_simp [hN0]
    rw [harg, Real.cos_two_pi_sub]
  have hsplit1 : ∑ j ∈ Finset.range N, f j = 1 + 2 * ∑ j ∈ Finset.range k, f (1 + j) := by
    have hN1 : N = 1 + (k + k) := by dsimp [N]; omega
    rw [hN1, Finset.sum_range_add, Finset.sum_range_one]
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0, Finset.sum_range_add]
    have hrefl : ∑ j ∈ Finset.range k, f (1 + (k + j)) = ∑ j ∈ Finset.range k, f (1 + j) := by
      calc ∑ j ∈ Finset.range k, f (1 + (k + j))
        _ = ∑ j ∈ Finset.range k, f (1 + (k + (k - 1 - j))) :=
            (sum_range_reflect k (fun j ↦ f (1 + (k + j)))).symm
        _ = ∑ j ∈ Finset.range k, f (N - 1 - j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            congr 1; dsimp [N]; omega
        _ = ∑ j ∈ Finset.range k, f (1 + j) := Finset.sum_congr rfl hsymm
    rw [hrefl]; ring
  let m := k / 2
  have hm_le : m ≤ k := Nat.div_le_self k 2
  have hlow : ∀ j ∈ Finset.range m,
      f (1 + j) = Real.cos (2 * ((1 + j : ℕ) : ℝ) * Real.pi / N) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp [f]
    refine abs_cos_of_nonneg_le_pi_div_two (by positivity) ?_
    have h4 : 4 * (1 + j) ≤ N := by dsimp [N, m] at *; omega
    have hleR : 4 * ((1 + j : ℕ) : ℝ) ≤ N := by exact_mod_cast h4
    have hNpos : (0 : ℝ) < N := by positivity
    rw [div_le_div_iff₀ hNpos zero_lt_two]
    nlinarith [Real.pi_pos]
  have hhigh : ∀ j ∈ Finset.range (k - m),
      f (1 + (m + j)) = -Real.cos (2 * ((1 + m + j : ℕ) : ℝ) * Real.pi / N) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp [f]
    have hadd : (1 + (m + j) : ℕ) = 1 + m + j := by omega
    rw [hadd]
    refine abs_cos_of_pi_div_two_le_pi ?_ ?_
    · have h4 : N ≤ 4 * (1 + m + j) := by dsimp [N, m] at *; omega
      have hleR : (N : ℝ) ≤ 4 * ((1 + m + j : ℕ) : ℝ) := by exact_mod_cast h4
      have hNpos : (0 : ℝ) < N := by positivity
      rw [div_le_div_iff₀ zero_lt_two hNpos]
      nlinarith [Real.pi_pos]
    · have h2 : 2 * (1 + m + j) ≤ N := by dsimp [N, m] at *; omega
      have hleR : 2 * ((1 + m + j : ℕ) : ℝ) ≤ N := by exact_mod_cast h2
      have hNpos : (0 : ℝ) < N := by positivity
      rw [div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos]
  have hsum_k : ∑ j ∈ Finset.range k, f (1 + j) =
      (∑ j ∈ Finset.range m, Real.cos (2 * ((1 + j : ℕ) : ℝ) * Real.pi / N)) -
      ∑ j ∈ Finset.range (k - m), Real.cos (2 * ((1 + m + j : ℕ) : ℝ) * Real.pi / N) := by
    conv_lhs => rw [show k = m + (k - m) by omega, Finset.sum_range_add]
    rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  rw [hsplit1, hsum_k]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_eq : (N : ℝ) = 2 * k + 1 := by dsimp [N]; push_cast; ring
  have hd_pos : 0 < Real.pi / N := by positivity
  have hd_lt : Real.pi / N < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N))
  have hsin_ne : Real.sin (Real.pi / N) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt).ne'
  have hhalf_pos : 0 < Real.pi / (2 * N) := by positivity
  have hhalf_lt : Real.pi / (2 * N) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two
      (by exact_mod_cast (by omega : 2 < 2 * N))
  have hsin_half_ne : Real.sin (Real.pi / (2 * N)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hhalf_pos (hhalf_lt.trans (by linarith [Real.pi_pos]))).ne'
  have hcos_half_ne : Real.cos (Real.pi / (2 * N)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hhalf_lt⟩).ne'
  have hS1 : ∑ j ∈ Finset.range m, Real.cos (2 * ((1 + j : ℕ) : ℝ) * Real.pi / N) =
      (Real.sin ((2 * (m : ℝ) + 1) * Real.pi / N) - Real.sin (Real.pi / N)) /
        (2 * Real.sin (Real.pi / N)) := by
    have hprep : ∑ j ∈ Finset.range m, Real.cos (2 * ((1 + j : ℕ) : ℝ) * Real.pi / N) =
        ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi / N + (j : ℝ) * (2 * Real.pi / N)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; push_cast; ring
    rw [hprep, sum_cos_eq_div_two_sin (2 * Real.pi / N) (2 * Real.pi / N) m
      (by convert hsin_ne using 2; ring)]
    have ha1 : 2 * Real.pi / N + ((m : ℝ) - 1 / 2) * (2 * Real.pi / N) =
        (2 * (m : ℝ) + 1) * Real.pi / N := by field_simp [hN0]; ring
    have ha2 : 2 * Real.pi / N - (2 * Real.pi / N) / 2 = Real.pi / N := by
      field_simp [hN0]; norm_num
    have hdiv : (2 * Real.pi / N) / 2 = Real.pi / N := by field_simp [hN0]
    rw [ha1, ha2, hdiv]
  have hS2 : ∑ j ∈ Finset.range (k - m), Real.cos (2 * ((1 + m + j : ℕ) : ℝ) * Real.pi / N) =
      (0 - Real.sin ((2 * (m : ℝ) + 1) * Real.pi / N)) / (2 * Real.sin (Real.pi / N)) := by
    have hprep : ∑ j ∈ Finset.range (k - m), Real.cos (2 * ((1 + m + j : ℕ) : ℝ) * Real.pi / N) =
        ∑ j ∈ Finset.range (k - m),
          Real.cos (2 * ((1 + m : ℕ) : ℝ) * Real.pi / N + (j : ℝ) * (2 * Real.pi / N)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; push_cast; ring
    rw [hprep, sum_cos_eq_div_two_sin (2 * ((1 + m : ℕ) : ℝ) * Real.pi / N) (2 * Real.pi / N)
      (k - m) (by convert hsin_ne using 2; ring)]
    have ha1 : 2 * ((1 + m : ℕ) : ℝ) * Real.pi / N + (((k - m : ℕ) : ℝ) - 1 / 2) *
        (2 * Real.pi / N) = Real.pi := by
      rw [Nat.cast_sub hm_le]; push_cast; field_simp [hN0]; rw [hN_eq]; ring
    have ha2 : 2 * ((1 + m : ℕ) : ℝ) * Real.pi / N - (2 * Real.pi / N) / 2 =
        (2 * (m : ℝ) + 1) * Real.pi / N := by
      push_cast; field_simp [hN0]; ring
    have hdiv : (2 * Real.pi / N) / 2 = Real.pi / N := by field_simp [hN0]
    rw [ha1, ha2, hdiv, Real.sin_pi]
  have hsin_mid : Real.sin ((2 * (m : ℝ) + 1) * Real.pi / N) = Real.cos (Real.pi / (2 * N)) := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hm_eq : (m : ℝ) = r := by dsimp [m]; exact_mod_cast (by omega : (r + r) / 2 = r)
      have hN_eq' : (N : ℝ) = 4 * r + 1 := by dsimp [N]; push_cast; ring
      have harg : (2 * (m : ℝ) + 1) * Real.pi / N = Real.pi / (2 * N) + Real.pi / 2 := by
        rw [hm_eq]; field_simp [hN0]; rw [hN_eq']; ring
      rw [harg, Real.sin_add_pi_div_two]
    · have hm_eq : (m : ℝ) = r := by dsimp [m]; exact_mod_cast (by omega : (2 * r + 1) / 2 = r)
      have hN_eq' : (N : ℝ) = 4 * r + 3 := by dsimp [N]; push_cast; ring
      have harg : (2 * (m : ℝ) + 1) * Real.pi / N = Real.pi / 2 - Real.pi / (2 * N) := by
        rw [hm_eq]; field_simp [hN0]; rw [hN_eq']; ring
      rw [harg, Real.sin_pi_div_two_sub]
  have hdouble_sin : Real.sin (Real.pi / N) =
      2 * Real.sin (Real.pi / (2 * N)) * Real.cos (Real.pi / (2 * N)) := by
    have h := Real.sin_two_mul (Real.pi / (2 * N))
    have harg : 2 * (Real.pi / (2 * N)) = Real.pi / N := by field_simp [hN0]
    rwa [harg] at h
  rw [hS1, hS2, hsin_mid]
  rw [hdouble_sin]
  field_simp [hsin_half_ne, hcos_half_ne]
  ring

/-- For `n = 4k + 2`, `E(C_n) = 2 csc(π / n) = 2 / sin(π / n)`. -/
theorem posCycle_energy_mod4_two (k : ℕ) :
    (posCycle (4 * k + 2)).energy = 2 / Real.sin (Real.pi / (4 * k + 2)) := by
  have hn : 1 ≤ 4 * k + 2 := by omega
  rw [posCycle_energy_eq_sum_cos hn]
  let f : ℕ → ℝ := fun j ↦ |Real.cos (2 * j * Real.pi / ((4 * k + 2 : ℕ) : ℝ))|
  change ∑ j ∈ Finset.range (4 * k + 2), f j = 2 / Real.sin (Real.pi / (4 * k + 2))
  have hsymm1 : ∀ j ∈ Finset.range (2 * k + 1), f (2 * k + 1 + j) = f j := by
    intro j _
    dsimp [f]
    have hN0 : ((4 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have harg : 2 * ((2 * k + 1 + j : ℕ) : ℝ) * Real.pi / (4 * k + 2 : ℕ) =
        2 * (j : ℝ) * Real.pi / (4 * k + 2 : ℕ) + Real.pi := by
      push_cast; field_simp [hN0]; ring
    rw [harg, Real.cos_add_pi, abs_neg]
  have hdouble : ∑ j ∈ Finset.range (4 * k + 2), f j =
      2 * ∑ j ∈ Finset.range (2 * k + 1), f j := by
    have hsplit : 4 * k + 2 = (2 * k + 1) + (2 * k + 1) := by omega
    rw [hsplit, Finset.sum_range_add, Finset.sum_congr rfl hsymm1]
    ring
  have hsymm2 : ∀ j ∈ Finset.range k, f (2 * k + 1 - (1 + j)) = f (1 + j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp [f]
    have hN0 : ((4 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hle : 1 + j ≤ 2 * k + 1 := by omega
    have harg : 2 * ((2 * k + 1 - (1 + j) : ℕ) : ℝ) * Real.pi / (4 * k + 2 : ℕ) =
        Real.pi - 2 * ((1 + j : ℕ) : ℝ) * Real.pi / (4 * k + 2 : ℕ) := by
      rw [Nat.cast_sub hle]; push_cast; field_simp [hN0]; ring
    rw [harg, Real.cos_pi_sub, abs_neg]
  have hinner : ∑ j ∈ Finset.range (2 * k + 1), f j =
      1 + 2 * ∑ j ∈ Finset.range k, Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k + 1))) := by
    have hsplit : 2 * k + 1 = 1 + (k + k) := by omega
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_one]
    have hf0 : f 0 = 1 := by simp [f]
    have hlow : ∀ j ∈ Finset.range k,
        f (1 + j) = Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k + 1))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      dsimp [f]
      have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have harg : 2 * ((1 + j : ℕ) : ℝ) * Real.pi / (4 * k + 2 : ℕ) =
          ((j + 1 : ℕ) : ℝ) * (Real.pi / (2 * k + 1)) := by
        push_cast; field_simp [hk0]; ring
      rw [harg]
      refine abs_cos_of_nonneg_le_pi_div_two (by positivity) ?_
      have hle : 2 * ((j + 1 : ℕ) : ℝ) ≤ 2 * k + 1 := by
        exact_mod_cast (by omega : 2 * (j + 1) ≤ 2 * k + 1)
      have hkpos : (0 : ℝ) < 2 * k + 1 := by positivity
      rw [← mul_div_assoc, div_le_div_iff₀ hkpos zero_lt_two]
      nlinarith [Real.pi_pos]
    have hhigh : ∑ j ∈ Finset.range k, f (1 + (k + j)) =
        ∑ j ∈ Finset.range k, Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k + 1))) := by
      calc ∑ j ∈ Finset.range k, f (1 + (k + j))
        _ = ∑ j ∈ Finset.range k, f (1 + (k + (k - 1 - j))) :=
            (sum_range_reflect k (fun j ↦ f (1 + (k + j)))).symm
        _ = ∑ j ∈ Finset.range k, f (2 * k + 1 - (1 + j)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            congr 1; omega
        _ = ∑ j ∈ Finset.range k, f (1 + j) := Finset.sum_congr rfl hsymm2
        _ = ∑ j ∈ Finset.range k, Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k + 1))) :=
            Finset.sum_congr rfl hlow
    rw [hf0, Finset.sum_range_add, Finset.sum_congr rfl hlow, hhigh]
    ring
  rw [hdouble, hinner]
  have hd_pos : 0 < Real.pi / (4 * k + 2 : ℝ) := by positivity
  have hd_lt : Real.pi / (4 * k + 2 : ℝ) < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * k + 2))
  have hsin_ne : Real.sin (Real.pi / (4 * k + 2)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt).ne'
  have hsum : ∑ j ∈ Finset.range k, Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k + 1))) =
      (1 - Real.sin (Real.pi / (4 * k + 2))) / (2 * Real.sin (Real.pi / (4 * k + 2))) := by
    have hprep : ∑ j ∈ Finset.range k, Real.cos ((j + 1 : ℕ) * (Real.pi / (2 * k + 1))) =
        ∑ j ∈ Finset.range k,
          Real.cos (Real.pi / (2 * k + 1) + (j : ℝ) * (Real.pi / (2 * k + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; push_cast; ring
    rw [hprep, sum_cos_eq_div_two_sin (Real.pi / (2 * k + 1)) (Real.pi / (2 * k + 1)) k
      (by
        rw [div_div, show (2 * (k : ℝ) + 1) * 2 = 4 * k + 2 by ring]
        exact hsin_ne)]
    have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have ha1 : Real.pi / (2 * k + 1) + ((k : ℝ) - 1 / 2) * (Real.pi / (2 * k + 1)) =
        Real.pi / 2 := by
      field_simp [hk0]; ring
    have ha2 : Real.pi / (2 * k + 1) - (Real.pi / (2 * k + 1)) / 2 = Real.pi / (4 * k + 2) := by
      field_simp [hk0]; ring
    have hdiv : (Real.pi / (2 * k + 1)) / 2 = Real.pi / (4 * k + 2) := by
      field_simp [hk0]; ring
    rw [ha1, ha2, hdiv, Real.sin_pi_div_two]
  rw [hsum]
  field_simp [hsin_ne]
  ring

/-- For `n = 4k` (`k ≥ 1`), `E(bfC_n) = 2 csc(π / n) = 2 / sin(π / n)`. -/
theorem negCycle_energy_mod4_zero {k : ℕ} (hk : 1 ≤ k) :
    (negCycle (4 * k)).energy = 2 / Real.sin (Real.pi / (4 * k)) := by
  have hn : 1 ≤ 4 * k := by omega
  rw [negCycle_energy_eq_sum_cos hn]
  let f : ℕ → ℝ := fun j ↦ |Real.cos ((2 * j + 1) * Real.pi / ((4 * k : ℕ) : ℝ))|
  change ∑ j ∈ Finset.range (4 * k), f j = 2 / Real.sin (Real.pi / (4 * k))
  have hsymm1 : ∀ j ∈ Finset.range (2 * k), f (2 * k + j) = f j := by
    intro j _
    dsimp [f]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (2 * ((2 * k + j : ℕ) : ℝ) + 1) * Real.pi / (4 * k : ℕ) =
        (2 * (j : ℝ) + 1) * Real.pi / (4 * k : ℕ) + Real.pi := by
      push_cast; field_simp [hk0]; ring
    rw [harg, Real.cos_add_pi, abs_neg]
  have hsymm2 : ∀ j ∈ Finset.range k, f (2 * k - 1 - j) = f j := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp [f]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : j + 1 ≤ 2 * k := by omega
    have harg : (2 * ((2 * k - 1 - j : ℕ) : ℝ) + 1) * Real.pi / (4 * k : ℕ) =
        Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (4 * k : ℕ) := by
      rw [show 2 * k - 1 - j = 2 * k - (j + 1) by omega, Nat.cast_sub hle]
      push_cast; field_simp [hk0]; ring
    rw [harg, Real.cos_pi_sub, abs_neg]
  have hquad : ∑ j ∈ Finset.range (4 * k), f j =
      4 * ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k)) := by
    have hsplit1 : 4 * k = 2 * k + 2 * k := by omega
    have hsplit2 : 2 * k = k + k := by omega
    have hlow : ∀ j ∈ Finset.range k,
        f j = Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      dsimp [f]
      push_cast
      refine abs_cos_of_nonneg_le_pi_div_two (by positivity) ?_
      have hle : (2 * (j : ℝ) + 1) ≤ 2 * k := by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * k)
      have hkpos : (0 : ℝ) < 4 * k := by positivity
      rw [div_le_div_iff₀ hkpos zero_lt_two]
      nlinarith [Real.pi_pos]
    have hhigh : ∑ j ∈ Finset.range k, f (k + j) =
        ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k)) := by
      calc ∑ j ∈ Finset.range k, f (k + j)
        _ = ∑ j ∈ Finset.range k, f (k + (k - 1 - j)) :=
            (sum_range_reflect k (fun j ↦ f (k + j))).symm
        _ = ∑ j ∈ Finset.range k, f (2 * k - 1 - j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            congr 1; omega
        _ = ∑ j ∈ Finset.range k, f j := Finset.sum_congr rfl hsymm2
        _ = ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k)) :=
            Finset.sum_congr rfl hlow
    rw [hsplit1, Finset.sum_range_add, Finset.sum_congr rfl hsymm1]
    conv_lhs => rw [hsplit2, Finset.sum_range_add, Finset.sum_congr rfl hlow, hhigh]
    ring
  rw [hquad]
  have hd_pos : 0 < Real.pi / (4 * k : ℝ) := by positivity
  have hd_lt : Real.pi / (4 * k : ℝ) < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * k))
  have hsin_ne : Real.sin (Real.pi / (4 * k)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt).ne'
  have hsum : ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k)) =
      (1 - 0) / (2 * Real.sin (Real.pi / (4 * k))) := by
    have hprep : ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k)) =
        ∑ j ∈ Finset.range k,
          Real.cos (Real.pi / (4 * k) + (j : ℝ) * (Real.pi / (2 * k))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]; ring
    rw [hprep, sum_cos_eq_div_two_sin (Real.pi / (4 * k)) (Real.pi / (2 * k)) k
      (by convert hsin_ne using 2; ring)]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha1 : Real.pi / (4 * k) + ((k : ℝ) - 1 / 2) * (Real.pi / (2 * k)) = Real.pi / 2 := by
      field_simp [hk0]; ring
    have ha2 : Real.pi / (4 * k) - (Real.pi / (2 * k)) / 2 = 0 := by
      field_simp [hk0]; ring
    have hdiv : (Real.pi / (2 * k)) / 2 = Real.pi / (4 * k) := by
      field_simp [hk0]; ring
    rw [ha1, ha2, hdiv, Real.sin_pi_div_two, Real.sin_zero]
  rw [hsum]
  field_simp [hsin_ne]
  ring

/-- For odd `n ≥ 1`, `E(bfC_n) = csc(π / (2n)) = (sin(π / (2n)))⁻¹`. -/
theorem negCycle_energy_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    (negCycle n).energy = (Real.sin (Real.pi / (2 * n)))⁻¹ := by
  rw [← posCycle_energy_eq_negCycle_of_odd hodd, posCycle_energy_odd hn hodd]

/-- For `n = 4k + 2`, `E(bfC_n) = 2 cot(π / n)`. -/
theorem negCycle_energy_mod4_two (k : ℕ) :
    (negCycle (4 * k + 2)).energy = 2 * Real.cot (Real.pi / (4 * k + 2)) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · rw [show 4 * 0 + 2 = 2 by rfl, negCycle_energy_eq_sum_cos (by decide)]
    have h0 : |Real.cos ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / ((2 : ℕ) : ℝ))| = 0 := by norm_num
    have h1 : |Real.cos ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / ((2 : ℕ) : ℝ))| = 0 := by
      have harg : (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 + Real.pi := by
        norm_num; ring
      rw [harg, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, abs_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, add_zero]
    have hpi2 : Real.pi / ((4 * (0 : ℕ) + 2 : ℕ) : ℝ) = Real.pi / 2 := by norm_num
    rw [show (4 * ((0 : ℕ) : ℝ) + 2) = ((4 * (0 : ℕ) + 2 : ℕ) : ℝ) by norm_num, hpi2,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero]
  have hn : 1 ≤ 4 * k + 2 := by omega
  rw [negCycle_energy_eq_sum_cos hn]
  let f : ℕ → ℝ := fun j ↦ |Real.cos ((2 * j + 1) * Real.pi / ((4 * k + 2 : ℕ) : ℝ))|
  change ∑ j ∈ Finset.range (4 * k + 2), f j = 2 * Real.cot (Real.pi / (4 * k + 2))
  have hsymm1 : ∀ j ∈ Finset.range (2 * k + 1), f (2 * k + 1 + j) = f j := by
    intro j _
    dsimp [f]
    have hN0 : ((4 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have harg : (2 * ((2 * k + 1 + j : ℕ) : ℝ) + 1) * Real.pi / (4 * k + 2 : ℕ) =
        (2 * (j : ℝ) + 1) * Real.pi / (4 * k + 2 : ℕ) + Real.pi := by
      push_cast; field_simp [hN0]; ring
    rw [harg, Real.cos_add_pi, abs_neg]
  have hsymm2 : ∀ j ∈ Finset.range k, f (2 * k - j) = f j := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp [f]
    have hN0 : ((4 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hle : j ≤ 2 * k := by omega
    have harg : (2 * ((2 * k - j : ℕ) : ℝ) + 1) * Real.pi / (4 * k + 2 : ℕ) =
        Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (4 * k + 2 : ℕ) := by
      rw [Nat.cast_sub hle]; push_cast; field_simp [hN0]; ring
    rw [harg, Real.cos_pi_sub, abs_neg]
  have hfk : f k = 0 := by
    dsimp [f]
    have hN0 : ((4 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have harg : (2 * (k : ℝ) + 1) * Real.pi / (4 * k + 2 : ℕ) = Real.pi / 2 := by
      push_cast; field_simp [hN0]; ring
    rw [harg, Real.cos_pi_div_two, abs_zero]
  have hquad : ∑ j ∈ Finset.range (4 * k + 2), f j =
      4 * ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k + 2)) := by
    have hsplit1 : 4 * k + 2 = (2 * k + 1) + (2 * k + 1) := by omega
    have hsplit2 : 2 * k + 1 = (k + 1) + k := by omega
    have hlow : ∀ j ∈ Finset.range k,
        f j = Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k + 2)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      dsimp [f]
      push_cast
      refine abs_cos_of_nonneg_le_pi_div_two (by positivity) ?_
      have hle : (2 * (j : ℝ) + 1) ≤ 2 * k + 1 := by
        exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * k + 1)
      have hNpos : (0 : ℝ) < 4 * k + 2 := by positivity
      rw [div_le_div_iff₀ hNpos zero_lt_two]
      nlinarith [Real.pi_pos]
    have hhigh : ∑ j ∈ Finset.range k, f (k + 1 + j) =
        ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k + 2)) := by
      calc ∑ j ∈ Finset.range k, f (k + 1 + j)
        _ = ∑ j ∈ Finset.range k, f (k + 1 + (k - 1 - j)) :=
            (sum_range_reflect k (fun j ↦ f (k + 1 + j))).symm
        _ = ∑ j ∈ Finset.range k, f (2 * k - j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            congr 1; omega
        _ = ∑ j ∈ Finset.range k, f j := Finset.sum_congr rfl hsymm2
        _ = ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k + 2)) :=
            Finset.sum_congr rfl hlow
    rw [hsplit1, Finset.sum_range_add, Finset.sum_congr rfl hsymm1]
    conv_lhs => rw [hsplit2, Finset.sum_range_add, Finset.sum_range_succ, hfk, add_zero,
      Finset.sum_congr rfl hlow, hhigh]
    ring
  rw [hquad]
  have hd_pos : 0 < Real.pi / (4 * k + 2 : ℝ) := by positivity
  have hd_lt : Real.pi / (4 * k + 2 : ℝ) < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * k + 2))
  have hsin_ne : Real.sin (Real.pi / (4 * k + 2)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt).ne'
  have hsum : ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k + 2)) =
      (Real.cos (Real.pi / (4 * k + 2)) - 0) / (2 * Real.sin (Real.pi / (4 * k + 2))) := by
    have hprep : ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (4 * k + 2)) =
        ∑ j ∈ Finset.range k,
          Real.cos (Real.pi / (4 * k + 2) + (j : ℝ) * (Real.pi / (2 * k + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk0]; ring
    rw [hprep, sum_cos_eq_div_two_sin (Real.pi / (4 * k + 2)) (Real.pi / (2 * k + 1)) k
      (by
        rw [div_div, show (2 * (k : ℝ) + 1) * 2 = 4 * k + 2 by ring]
        exact hsin_ne)]
    have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have ha1 : Real.pi / (4 * k + 2) + ((k : ℝ) - 1 / 2) * (Real.pi / (2 * k + 1)) =
        Real.pi / 2 - Real.pi / (4 * k + 2) := by
      field_simp [hk0]; ring
    have ha2 : Real.pi / (4 * k + 2) - (Real.pi / (2 * k + 1)) / 2 = 0 := by
      field_simp [hk0]; ring
    have hdiv : (Real.pi / (2 * k + 1)) / 2 = Real.pi / (4 * k + 2) := by
      field_simp [hk0]; ring
    rw [ha1, ha2, hdiv, Real.sin_pi_div_two_sub, Real.sin_zero]
  rw [hsum, Real.cot_eq_cos_div_sin]
  field_simp [hsin_ne]
  ring

/-- Benchmark from **Example 2.5** and **Example 3.4**: `E(bfC_4) = 2 √2`. -/
theorem negCycle_four_energy : (negCycle 4).energy = 2 * Real.sqrt 2 := by
  have h := negCycle_energy_mod4_zero (k := 1) (by decide)
  norm_num [Real.sin_pi_div_four] at h ⊢
  rw [h]
  field_simp
  ring_nf
  norm_num

/-- Benchmark from Section 3: `E(C_3) = 2 = csc(π / 6)` (refuting the `2 csc(π / (2n))` typo
in the intermediate odd-order derivation). -/
theorem posCycle_three_energy :
    (posCycle 3).energy = 2 ∧ (posCycle 3).energy ≠ 2 / Real.sin (Real.pi / 6) := by
  have h := posCycle_energy_odd (n := 3) (by decide) (by decide)
  norm_num [Real.sin_pi_div_six] at h
  rw [h]
  norm_num [Real.sin_pi_div_six]

/-- Minimal energy among negative cycles of order `n ≥ 2` (**Theorem 3.1**): `E(bfC_2) = 0`. -/
theorem negCycle_two_energy_eq_zero : (negCycle 2).energy = 0 := by
  have h := negCycle_energy_mod4_two 0
  norm_num [Real.cot_eq_cos_div_sin] at h
  exact h

end SignedDigraph

end TrigEnergyFormulas

/-! ### 3. Monotonicity and Unicyclic Maximality (Theorems 3.1 and 3.2) -/

section MonotonicityAndComparison

private theorem one_sub_sq_div_two_lt_cos {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 < Real.cos x := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [← mul_div_cancel₀ x two_ne_zero, Real.cos_two_mul', Real.cos_sq']
    ring
  have hsin : Real.sin (x / 2) < x / 2 := Real.sin_lt (by positivity)
  by_cases hx2 : x / 2 ≤ Real.pi
  · have hpos : 0 ≤ Real.sin (x / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hx2
    have hsq : Real.sin (x / 2) ^ 2 < (x / 2) ^ 2 := by nlinarith
    rw [hcos]; nlinarith
  · have h3 : 3 < x / 2 := by linarith [Real.pi_gt_three]
    have h1 : 1 - x ^ 2 / 2 < -1 := by nlinarith
    linarith [Real.neg_one_le_cos x]

private theorem cos_lt_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [← mul_div_cancel₀ x two_ne_zero, Real.cos_two_mul', Real.cos_sq']
    ring
  have hsin_lb : x / 2 - (x / 2) ^ 3 / 6 < Real.sin (x / 2) := Real.sin_gt_sub_cube (by positivity)
  have hpos_lb : 0 < x / 2 - (x / 2) ^ 3 / 6 := by
    have hsq1 : (x / 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 < Real.sin (x / 2) ^ 2 := by nlinarith
  rw [hcos]
  nlinarith [sq_nonneg (x ^ 3)]

namespace SignedDigraph

private theorem negCycle_energy_lt_succ {n : ℕ} (hn : 2 ≤ n) :
    (negCycle n).energy < (negCycle (n + 1)).energy := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [negCycle_two_energy_eq_zero, negCycle_energy_odd (by decide) (by decide)]
    norm_num [Real.sin_pi_div_six]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
  · rw [negCycle_energy_odd (by decide) (by decide), negCycle_four_energy]
    norm_num [Real.sin_pi_div_six]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hk_rem : ∃ k : ℕ, 1 ≤ k ∧ (n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3) :=
    ⟨n / 4, by omega, by omega⟩
  rcases hk_rem with ⟨k, hk1, rfl | rfl | rfl | rfl⟩
  · -- Case 4k -> 4k + 1
    rw [negCycle_energy_mod4_zero hk1, negCycle_energy_odd (by omega) ⟨2 * k, by omega⟩]
    have ha_pos : 0 < Real.pi / (4 * k : ℝ) := by positivity
    have ha_lt : Real.pi / (4 * k : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * k))
    have hb_pos : 0 < Real.pi / (2 * (4 * k + 1 : ℕ) : ℝ) := by positivity
    have hb_lt : Real.pi / (2 * (4 * k + 1 : ℕ) : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 2 * (4 * k + 1)))
    have hsa_pos : 0 < Real.sin (Real.pi / (4 * k)) := Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt
    have hsb_pos : 0 < Real.sin (Real.pi / (2 * (4 * k + 1 : ℕ))) :=
      Real.sin_pos_of_pos_of_lt_pi hb_pos hb_lt
    rw [div_lt_iff₀ hsa_pos, inv_eq_one_div, mul_comm (1 / _), mul_one_div, lt_div_iff₀ hsb_pos]
    have hsin_b : Real.sin (Real.pi / (2 * (4 * k + 1 : ℕ))) <
        Real.pi / (2 * (4 * k + 1 : ℕ)) := Real.sin_lt hb_pos
    have hsin_a : Real.pi / (4 * k) - (Real.pi / (4 * k)) ^ 3 / 6 < Real.sin (Real.pi / (4 * k)) :=
      Real.sin_gt_sub_cube ha_pos
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hpi_u : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
    have hpoly : 2 * (Real.pi / (2 * (4 * k + 1 : ℕ))) <
        Real.pi / (4 * k) - (Real.pi / (4 * k)) ^ 3 / 6 := by
      rw [← sub_pos]
      have hnum : (Real.pi / (4 * k) - (Real.pi / (4 * k)) ^ 3 / 6) -
          2 * (Real.pi / (2 * (4 * k + 1 : ℕ))) =
          Real.pi * (96 * (k : ℝ) ^ 2 - (4 * k + 1) * Real.pi ^ 2) /
            (384 * (k : ℝ) ^ 3 * (4 * k + 1)) := by
        push_cast; field_simp; ring
      rw [hnum]
      refine div_pos (mul_pos Real.pi_pos ?_) (by positivity)
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    linarith
  · -- Case 4k + 1 -> 4k + 2
    rw [negCycle_energy_odd (by omega) ⟨2 * k, by omega⟩, negCycle_energy_mod4_two k,
      Real.cot_eq_cos_div_sin, inv_eq_one_div, mul_div_assoc']
    have ha_pos : 0 < Real.pi / (2 * (4 * k + 1 : ℕ) : ℝ) := by positivity
    have ha_lt : Real.pi / (2 * (4 * k + 1 : ℕ) : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 2 * (4 * k + 1)))
    have hb_pos : 0 < Real.pi / (4 * k + 2 : ℝ) := by positivity
    have hb_lt : Real.pi / (4 * k + 2 : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * k + 2))
    have hsa_pos : 0 < Real.sin (Real.pi / (2 * (4 * k + 1 : ℕ))) :=
      Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt
    have hsb_pos : 0 < Real.sin (Real.pi / (4 * k + 2)) :=
      Real.sin_pos_of_pos_of_lt_pi hb_pos hb_lt
    rw [div_lt_div_iff₀ hsa_pos hsb_pos, one_mul]
    have hsb_lt : Real.sin (Real.pi / (4 * k + 2)) < Real.pi / (4 * k + 2) := Real.sin_lt hb_pos
    have hcb_gt : 1 - (Real.pi / (4 * k + 2)) ^ 2 / 2 < Real.cos (Real.pi / (4 * k + 2)) :=
      one_sub_sq_div_two_lt_cos hb_pos
    have hsa_gt : Real.pi / (2 * (4 * k + 1 : ℕ)) -
        (Real.pi / (2 * (4 * k + 1 : ℕ))) ^ 3 / 6 <
        Real.sin (Real.pi / (2 * (4 * k + 1 : ℕ))) :=
      Real.sin_gt_sub_cube ha_pos
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hpi_u : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
    have hcb_nn : 0 < 1 - (Real.pi / (4 * k + 2)) ^ 2 / 2 := by
      have : Real.pi / (4 * k + 2) ≤ 3.15 / 6 := by
        calc Real.pi / (4 * k + 2) ≤ 3.15 / (4 * k + 2) := by gcongr
          _ ≤ 3.15 / 6 := by gcongr; linarith
      nlinarith
    have hpoly : Real.pi / (4 * k + 2) <
        2 * (1 - (Real.pi / (4 * k + 2)) ^ 2 / 2) *
          (Real.pi / (2 * (4 * k + 1 : ℕ)) - (Real.pi / (2 * (4 * k + 1 : ℕ))) ^ 3 / 6) := by
      rw [← sub_pos]
      have hnum : 2 * (1 - (Real.pi / (4 * k + 2)) ^ 2 / 2) *
            (Real.pi / (2 * (4 * k + 1 : ℕ)) - (Real.pi / (2 * (4 * k + 1 : ℕ))) ^ 3 / 6) -
            Real.pi / (4 * k + 2) =
          Real.pi * (48 * (4 * k + 1) ^ 2 * (4 * k + 2) -
            2 * Real.pi ^ 2 * (4 * k + 2) ^ 2 -
            24 * Real.pi ^ 2 * (4 * k + 1) ^ 2 +
            Real.pi ^ 4) / (48 * (4 * k + 1) ^ 3 * (4 * k + 2) ^ 2) := by
        push_cast; field_simp; ring
      rw [hnum]
      refine div_pos (mul_pos Real.pi_pos ?_) (by positivity)
      have hpi4 : 0 < Real.pi ^ 4 := by positivity
      have h41 : (5 : ℝ) ≤ 4 * k + 1 := by linarith
      have h42 : (6 : ℝ) ≤ 4 * k + 2 := by linarith
      nlinarith [sq_nonneg (4 * (k : ℝ) + 1)]
    have hmul : (1 - (Real.pi / (4 * k + 2)) ^ 2 / 2) *
        (Real.pi / (2 * (4 * k + 1 : ℕ)) - (Real.pi / (2 * (4 * k + 1 : ℕ))) ^ 3 / 6) <
        Real.cos (Real.pi / (4 * k + 2)) * Real.sin (Real.pi / (2 * (4 * k + 1 : ℕ))) := by
      have hp1 : 0 < Real.pi / (2 * (4 * k + 1 : ℕ)) -
          (Real.pi / (2 * (4 * k + 1 : ℕ))) ^ 3 / 6 := by
        have hlt1 : Real.pi / (2 * (4 * k + 1 : ℕ)) < 1 := by
          have h6 : (6 : ℝ) ≤ 2 * (4 * k + 1 : ℕ) := by
            exact_mod_cast (by omega : 6 ≤ 2 * (4 * k + 1))
          calc Real.pi / (2 * (4 * k + 1 : ℕ)) < 3.15 / (2 * (4 * k + 1 : ℕ)) := by gcongr
            _ ≤ 3.15 / 6 := by gcongr
            _ < 1 := by norm_num
        nlinarith [sq_nonneg (Real.pi / (2 * (4 * k + 1 : ℕ)))]
      nlinarith
    linarith
  · -- Case 4k + 2 -> 4k + 3
    rw [negCycle_energy_mod4_two k, negCycle_energy_odd (by omega) ⟨2 * k + 1, by omega⟩,
      Real.cot_eq_cos_div_sin, mul_div_assoc', inv_eq_one_div]
    have ha_pos : 0 < Real.pi / (4 * k + 2 : ℝ) := by positivity
    have ha_lt : Real.pi / (4 * k + 2 : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * k + 2))
    have hb_pos : 0 < Real.pi / (2 * (4 * k + 3 : ℕ) : ℝ) := by positivity
    have hb_lt : Real.pi / (2 * (4 * k + 3 : ℕ) : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 2 * (4 * k + 3)))
    have hsa_pos : 0 < Real.sin (Real.pi / (4 * k + 2)) := Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt
    have hsb_pos : 0 < Real.sin (Real.pi / (2 * (4 * k + 3 : ℕ))) :=
      Real.sin_pos_of_pos_of_lt_pi hb_pos hb_lt
    rw [div_lt_div_iff₀ hsa_pos hsb_pos, one_mul]
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hpi_u : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
    have hpi4 : Real.pi ^ 4 < 3.15 ^ 4 := by nlinarith
    have ha_le2 : Real.pi / (4 * k + 2 : ℝ) ≤ 2 := by
      calc Real.pi / (4 * k + 2 : ℝ) ≤ 3.15 / 6 := by gcongr; linarith
        _ ≤ 2 := by norm_num
    have hca_lt : Real.cos (Real.pi / (4 * k + 2)) <
        1 - (Real.pi / (4 * k + 2)) ^ 2 / 2 + (Real.pi / (4 * k + 2)) ^ 4 / 24 :=
      cos_lt_one_sub_sq_div_two_add_pow_four ha_pos ha_le2
    have hsb_lt : Real.sin (Real.pi / (2 * (4 * k + 3 : ℕ))) < Real.pi / (2 * (4 * k + 3 : ℕ)) :=
      Real.sin_lt hb_pos
    have hsa_gt : Real.pi / (4 * k + 2) - (Real.pi / (4 * k + 2)) ^ 3 / 6 <
        Real.sin (Real.pi / (4 * k + 2)) := Real.sin_gt_sub_cube ha_pos
    have hcos_pos : 0 < Real.cos (Real.pi / (4 * k + 2)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩
      exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two
        (by exact_mod_cast (by omega : 2 < 4 * k + 2))
    have hpoly : 2 * (1 - (Real.pi / (4 * k + 2)) ^ 2 / 2 + (Real.pi / (4 * k + 2)) ^ 4 / 24) *
        (Real.pi / (2 * (4 * k + 3 : ℕ))) <
        Real.pi / (4 * k + 2) - (Real.pi / (4 * k + 2)) ^ 3 / 6 := by
      rw [← sub_pos]
      have hnum : (Real.pi / (4 * k + 2) - (Real.pi / (4 * k + 2)) ^ 3 / 6) -
            2 * (1 - (Real.pi / (4 * k + 2)) ^ 2 / 2 + (Real.pi / (4 * k + 2)) ^ 4 / 24) *
              (Real.pi / (2 * (4 * k + 3 : ℕ))) =
          Real.pi * (24 * (4 * k + 2) ^ 3 +
            4 * Real.pi ^ 2 * (4 * k + 2) * (2 * (4 * k + 2) - 1) -
            Real.pi ^ 4) / (24 * (4 * k + 2) ^ 4 * (4 * k + 3)) := by
        push_cast; field_simp; ring
      rw [hnum]
      refine div_pos (mul_pos Real.pi_pos ?_) (by positivity)
      have h42 : (6 : ℝ) ≤ 4 * k + 2 := by linarith
      have hpos42 : 0 < 2 * (4 * (k : ℝ) + 2) - 1 := by linarith
      have hpi2_pos : 0 < 4 * Real.pi ^ 2 * (4 * (k : ℝ) + 2) * (2 * (4 * k + 2) - 1) := by
        positivity
      nlinarith [sq_nonneg (4 * (k : ℝ) + 2)]
    have hmul : 2 * Real.cos (Real.pi / (4 * k + 2)) *
        Real.sin (Real.pi / (2 * (4 * k + 3 : ℕ))) <
        2 * (1 - (Real.pi / (4 * k + 2)) ^ 2 / 2 + (Real.pi / (4 * k + 2)) ^ 4 / 24) *
          (Real.pi / (2 * (4 * k + 3 : ℕ))) := by
      nlinarith
    linarith
  · -- Case 4k + 3 -> 4k + 4
    rw [negCycle_energy_odd (by omega) ⟨2 * k + 1, by omega⟩,
      show 4 * k + 3 + 1 = 4 * (k + 1) by omega,
      negCycle_energy_mod4_zero (by omega : 1 ≤ k + 1)]
    have ha_pos : 0 < Real.pi / (2 * (4 * k + 3 : ℕ) : ℝ) := by positivity
    have ha_lt : Real.pi / (2 * (4 * k + 3 : ℕ) : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 2 * (4 * k + 3)))
    have hb_pos : 0 < Real.pi / (4 * (k + 1 : ℕ) : ℝ) := by positivity
    have hb_lt : Real.pi / (4 * (k + 1 : ℕ) : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * (k + 1)))
    have hsa_pos : 0 < Real.sin (Real.pi / (2 * (4 * k + 3 : ℕ))) :=
      Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt
    have hsb_pos : 0 < Real.sin (Real.pi / (4 * (k + 1 : ℕ))) :=
      Real.sin_pos_of_pos_of_lt_pi hb_pos hb_lt
    rw [inv_eq_one_div, div_lt_div_iff₀ hsa_pos hsb_pos, one_mul]
    have hsb_lt : Real.sin (Real.pi / (4 * (k + 1 : ℕ))) < Real.pi / (4 * (k + 1 : ℕ)) :=
      Real.sin_lt hb_pos
    have hsa_gt : Real.pi / (2 * (4 * k + 3 : ℕ)) -
        (Real.pi / (2 * (4 * k + 3 : ℕ))) ^ 3 / 6 <
        Real.sin (Real.pi / (2 * (4 * k + 3 : ℕ))) :=
      Real.sin_gt_sub_cube ha_pos
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hpi_u : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
    have hpoly : Real.pi / (4 * (k + 1 : ℕ)) <
        2 * (Real.pi / (2 * (4 * k + 3 : ℕ)) - (Real.pi / (2 * (4 * k + 3 : ℕ))) ^ 3 / 6) := by
      rw [← sub_pos]
      have hnum : 2 * (Real.pi / (2 * (4 * k + 3 : ℕ)) -
            (Real.pi / (2 * (4 * k + 3 : ℕ))) ^ 3 / 6) - Real.pi / (4 * (k + 1 : ℕ)) =
          Real.pi * (24 * (4 * k + 3) ^ 2 - (4 * k + 4) * Real.pi ^ 2) /
            (24 * (4 * k + 3) ^ 3 * (4 * k + 4)) := by
        push_cast; field_simp; ring
      rw [hnum]
      refine div_pos (mul_pos Real.pi_pos ?_) (by positivity)
      nlinarith
    linarith

/-- **Theorem 3.1 (strict monotonicity of `E(bfC_n)`)**: for `2 ≤ m < n`,
`E(bfC_m) < E(bfC_n)`. -/
theorem negCycle_energy_strictMono {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (negCycle m).energy < (negCycle n).energy := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmn) with hlt | rfl
    · exact (ih hlt).trans (negCycle_energy_lt_succ (by omega))
    · exact negCycle_energy_lt_succ hm

theorem negCycle_energy_mono {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (negCycle m).energy ≤ (negCycle n).energy := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (negCycle_energy_strictMono hm hlt).le

/-- **Theorem 3.1 (unicyclic maximality)**: any non-cycle-balanced unicyclic sidigraph `S`
on `n` vertices (having a unique directed cycle `C₀` of length `l ≥ 2` with `c(C₀) = -1`)
satisfies `E(S) ≤ E(bfC_n)`. -/
theorem unicyclic_nonBalanced_energy_le_negCycle {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (C₀ : List V) (hC₀ : S.IsDirectedCycle' C₀)
    (huniq : ∀ C : List V, S.IsDirectedCycle' C → C ~r C₀)
    (hl2 : 2 ≤ C₀.length) (hneg : S.cycleSignList C₀ = -1) :
    S.energy ≤ (negCycle (Fintype.card V)).energy := by
  have hl1 : 1 ≤ C₀.length := by omega
  have hln : C₀.length ≤ Fintype.card V :=
    (isDirectedCycle'_iff_forall.mp hC₀).2.1.length_le_card
  have hchar := charpoly_of_uniqueDirectedCycle S C₀ hC₀ huniq
  rw [hneg] at hchar
  have hS_eq : S.energy = (negCycle C₀.length).energy := by
    rw [energy_def, energy_def, matrixEnergy_def, matrixEnergy_def, ← charpoly_def, ← charpoly_def,
      hchar, negCycle_charpoly hl1]
    have hmap1 : Polynomial.map (algebraMap ℝ ℂ)
        (Polynomial.X ^ (Fintype.card V - C₀.length) *
          (Polynomial.X ^ C₀.length - Polynomial.C ((-1 : ℤ) : ℝ))) =
        Polynomial.X ^ (Fintype.card V - C₀.length) * (Polynomial.X ^ C₀.length + 1) := by
      simp
    have hmap2 : Polynomial.map (algebraMap ℝ ℂ) (Polynomial.X ^ C₀.length + 1 : ℝ[X]) =
        Polynomial.X ^ C₀.length + 1 := by simp
    rw [hmap1, hmap2]
    have hpow_ne : (Polynomial.X ^ (Fintype.card V - C₀.length) : ℂ[X]) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    have hadd_ne : (Polynomial.X ^ C₀.length + 1 : ℂ[X]) ≠ 0 := by
      rw [← Polynomial.C_1]
      exact (Polynomial.monic_X_pow_add_C (1 : ℂ) (by omega : C₀.length ≠ 0)).ne_zero
    rw [polyRealPartEnergy_mul hpow_ne hadd_ne, polyRealPartEnergy_X_pow, zero_add]
  rw [hS_eq]
  exact negCycle_energy_mono hl2 hln

/-- **Theorem 3.2(2)**: For even `n ≥ 2`, `E(bfC_n) > E(C_n)` if and only if `4 ∣ n`. -/
theorem negCycle_energy_gt_posCycle_iff {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (posCycle n).energy < (negCycle n).energy ↔ 4 ∣ n := by
  rcases heven with ⟨m, rfl⟩
  have hm_rem : (m + m) % 4 = 0 ∨ (m + m) % 4 = 2 := by omega
  rcases hm_rem with h0 | h2
  · obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 ≤ k ∧ m + m = 4 * k := ⟨(m + m) / 4, by omega, by omega⟩
    rw [hk2]
    have h4 : 4 ∣ 4 * k := ⟨k, rfl⟩
    refine iff_of_true ?_ h4
    rw [posCycle_energy_mod4_zero hk1, negCycle_energy_mod4_zero hk1, Real.cot_eq_cos_div_sin,
      mul_div_assoc']
    have ha_pos : 0 < Real.pi / (4 * k : ℝ) := by positivity
    have ha_lt : Real.pi / (4 * k : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * k))
    have hsa_pos : 0 < Real.sin (Real.pi / (4 * k)) := Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt
    rw [div_lt_div_iff_of_pos_right hsa_pos]
    have hcos_lt : Real.cos (Real.pi / (4 * k)) < 1 := by
      simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ha_lt.le ha_pos
    linarith
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m + m = 4 * k + 2 := ⟨(m + m) / 4, by omega⟩
    rw [hk]
    have hn4 : ¬ 4 ∣ 4 * k + 2 := by omega
    refine iff_of_false (not_lt_of_ge ?_) hn4
    rw [posCycle_energy_mod4_two k, negCycle_energy_mod4_two k, Real.cot_eq_cos_div_sin,
      mul_div_assoc']
    have ha_pos : 0 < Real.pi / (4 * k + 2 : ℝ) := by positivity
    have ha_lt : Real.pi / (4 * k + 2 : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * k + 2))
    have hsa_pos : 0 < Real.sin (Real.pi / (4 * k + 2)) := Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt
    rw [div_le_div_iff_of_pos_right hsa_pos]
    have hcos_le : Real.cos (Real.pi / (4 * k + 2)) ≤ 1 := Real.cos_le_one _
    linarith

/-- **Theorem 3.2(3)**: For even `n ≥ 2`, `E(bfC_n) < E(C_n)` if and only if `n % 4 = 2`. -/
theorem negCycle_energy_lt_posCycle_iff {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (negCycle n).energy < (posCycle n).energy ↔ n % 4 = 2 := by
  rcases heven with ⟨m, rfl⟩
  have hm_rem : (m + m) % 4 = 0 ∨ (m + m) % 4 = 2 := by omega
  rcases hm_rem with h0 | h2
  · obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 ≤ k ∧ m + m = 4 * k := ⟨(m + m) / 4, by omega, by omega⟩
    rw [hk2]
    have hn2 : (4 * k) % 4 ≠ 2 := by omega
    refine iff_of_false (not_lt_of_gt ?_) hn2
    exact (negCycle_energy_gt_posCycle_iff (by omega) ⟨2 * k, by omega⟩).mpr ⟨k, rfl⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m + m = 4 * k + 2 := ⟨(m + m) / 4, by omega⟩
    rw [hk]
    have hmod2 : (4 * k + 2) % 4 = 2 := by omega
    refine iff_of_true ?_ hmod2
    rw [posCycle_energy_mod4_two k, negCycle_energy_mod4_two k, Real.cot_eq_cos_div_sin,
      mul_div_assoc']
    have ha_pos : 0 < Real.pi / (4 * k + 2 : ℝ) := by positivity
    have ha_lt : Real.pi / (4 * k + 2 : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 4 * k + 2))
    have hsa_pos : 0 < Real.sin (Real.pi / (4 * k + 2)) := Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt
    rw [div_lt_div_iff_of_pos_right hsa_pos]
    have hcos_lt : Real.cos (Real.pi / (4 * k + 2)) < 1 := by
      simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ha_lt.le ha_pos
    linarith

end SignedDigraph

end MonotonicityAndComparison

end Papers.arxiv_1309_6266
