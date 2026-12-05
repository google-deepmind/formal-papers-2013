/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jamal Rooin and Hossein Dehghan, "Some Monotonicity Properties of Convex Functions with
Applications", arXiv:1310.6698 (v1), https://arxiv.org/abs/1310.6698 (published DOI:
10.1007/s00009-014-0440-z). Original paper copyright (c) 2013 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1310_6698.RiemannConvergence

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Applications to Real Normed Linear Spaces

This module formalizes Section 3.1 of Rooin and Dehghan (`arXiv:1310.6698v1`):
- convexity of $\varphi(t) = \|(1 - t)x + ty\|^p$ on $\mathbb{R}$ for $p \ge 1$, and strict
  convexity when $X$ is strictly convex and $x, y$ are linearly independent;
- Theorem 3.1: the unnumbered discrete-ratio display, equation `(3.1)`, and the unnumbered
  Hermite--Hadamard chain inequality, together with their strict versions when $X$ is strictly
  convex and $x, y$ are linearly independent.

## Main declarations

* `convexOn_segment_norm_rpow`: convexity of $t \mapsto \|(1 - t)x + ty\|^p$ for $p \ge 1$.
* `strictConvexOn_segment_norm_rpow`: strict convexity of $t \mapsto \|(1 - t)x + ty\|^p$ when
  $X$ is a strictly convex real normed space, $x, y$ are linearly independent, and $p \ge 1$.
* `segment_norm_rpow_ratio_le`, `segment_norm_rpow_le_ratio`: Theorem 3.1, unnumbered ratio
  display (left and right inequalities).
* `segment_norm_rpow_integral_bounds`, `segment_norm_rpow_hermiteHadamard`: Theorem 3.1, equation
  `(3.1)` and the unnumbered Hermite--Hadamard chain inequality.
* `segment_norm_rpow_ratio_lt`, `segment_norm_rpow_lt_ratio`,
  `segment_norm_rpow_integral_strict_bounds`: strict versions for strictly convex normed spaces
  and linearly independent $x, y$.

## Source correspondence

Read against `fivemonotonicity.tex` (`arXiv:1310.6698v1`):

* Section 3.1, introductory remark (lines 362--370): `convexOn_segment_norm_rpow`,
  `strictConvexOn_segment_norm_rpow`.
* Section 3.1, Theorem 3.1 (unnumbered displays and equation `(3.1)`, lines 372--393):
  `segment_norm_rpow_ratio_le`, `segment_norm_rpow_le_ratio`,
  `segment_norm_rpow_integral_bounds`, `segment_norm_rpow_hermiteHadamard`,
  `segment_norm_rpow_ratio_lt`, `segment_norm_rpow_lt_ratio`,
  `segment_norm_rpow_integral_strict_bounds`.
-/

public section

open Finset MeasureTheory

namespace Papers.arxiv_1310_6698

section Convexity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For `x, y ∈ X` and `p ≥ 1`, `φ(t) = ‖(1 - t) • x + t • y‖ ^ p` is convex on `ℝ`. -/
theorem convexOn_segment_norm_rpow (x y : X) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖ ^ p) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hlin : (1 - (a * s + b * t)) • x + (a * s + b * t) • y =
      a • ((1 - s) • x + s • y) + b • ((1 - t) • x + t • y) := by
    have h1 : 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) := by nlinarith
    rw [h1, add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    abel
  have hconv := (TauCeti.convexOn_norm_rpow (E := X) hp).2
    (Set.mem_univ ((1 - s) • x + s • y)) (Set.mem_univ ((1 - t) • x + t • y)) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  rwa [hlin]

/-- In a strictly convex real normed space, if `x, y : X` are linearly independent and `p ≥ 1`,
then `φ(t) = ‖(1 - t) • x + t • y‖ ^ p` is strictly convex on `ℝ`. -/
theorem strictConvexOn_segment_norm_rpow [StrictConvexSpace ℝ X] {x y : X}
    (hind : LinearIndependent ℝ ![x, y]) {p : ℝ} (hp : 1 ≤ p) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖ ^ p) := by
  refine ⟨convex_univ, fun s _ t _ hst a b ha hb hab ↦ ?_⟩
  have hlin : (1 - (a * s + b * t)) • x + (a * s + b * t) • y =
      a • ((1 - s) • x + s • y) + b • ((1 - t) • x + t • y) := by
    have h1 : 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) := by nlinarith
    rw [h1, add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    abel
  let u : X := a • ((1 - s) • x + s • y)
  let v : X := b • ((1 - t) • x + t • y)
  have hnot_ray : ¬ SameRay ℝ u v := by
    intro hray
    rcases hray with hu0 | hv0 | ⟨r₁, r₂, hr₁, hr₂, heq⟩
    · have h0 : (a * (1 - s)) • x + (a * s) • y = 0 := by
        simpa only [u, smul_add, smul_smul] using hu0
      have hcoef := Fintype.linearIndependent_iff.mp hind ![a * (1 - s), a * s] (by
        simpa [Fin.sum_univ_two] using h0)
      have hc0 : a * (1 - s) = 0 := hcoef 0
      have hc1 : a * s = 0 := hcoef 1
      linarith
    · have h0 : (b * (1 - t)) • x + (b * t) • y = 0 := by
        simpa only [v, smul_add, smul_smul] using hv0
      have hcoef := Fintype.linearIndependent_iff.mp hind ![b * (1 - t), b * t] (by
        simpa [Fin.sum_univ_two] using h0)
      have hc0 : b * (1 - t) = 0 := hcoef 0
      have hc1 : b * t = 0 := hcoef 1
      linarith
    · have h0 : (r₁ * (a * (1 - s)) - r₂ * (b * (1 - t))) • x +
          (r₁ * (a * s) - r₂ * (b * t)) • y = 0 := by
        have hsub : r₁ • u - r₂ • v = 0 := sub_eq_zero.mpr heq
        have hu' : r₁ • u = (r₁ * (a * (1 - s))) • x + (r₁ * (a * s)) • y := by
          simp only [u, smul_add, smul_smul]
        have hv' : r₂ • v = (r₂ * (b * (1 - t))) • x + (r₂ * (b * t)) • y := by
          simp only [v, smul_add, smul_smul]
        rw [hu', hv'] at hsub
        rw [sub_smul, sub_smul, ← hsub]
        abel
      have hcoef := Fintype.linearIndependent_iff.mp hind
        ![r₁ * (a * (1 - s)) - r₂ * (b * (1 - t)), r₁ * (a * s) - r₂ * (b * t)] (by
          simpa [Fin.sum_univ_two] using h0)
      have hc0 : r₁ * (a * (1 - s)) - r₂ * (b * (1 - t)) = 0 := hcoef 0
      have hc1 : r₁ * (a * s) - r₂ * (b * t) = 0 := hcoef 1
      have hsum : r₁ * a = r₂ * b := by linarith
      have hst_eq : r₂ * b * (s - t) = 0 := by
        have hmul_s : r₁ * (a * s) = (r₁ * a) * s := by ring
        have hmul_t : r₂ * (b * t) = (r₂ * b) * t := by ring
        rw [hmul_s, hmul_t, hsum] at hc1
        linarith
      have hrb_pos : 0 < r₂ * b := mul_pos hr₂ hb
      exact hst (sub_eq_zero.mp ((mul_eq_zero.mp hst_eq).resolve_left hrb_pos.ne'))
  have hnorm_lt : ‖u + v‖ < ‖u‖ + ‖v‖ :=
    lt_of_le_of_ne (norm_add_le u v) (fun heq ↦ hnot_ray (sameRay_iff_norm_add.mpr heq))
  have hnorm_u : ‖u‖ = a * ‖(1 - s) • x + s • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
  have hnorm_v : ‖v‖ = b * ‖(1 - t) • x + t • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hb.le]
  simp only [smul_eq_mul]
  rw [hlin]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  calc ‖u + v‖ ^ p
      < (‖u‖ + ‖v‖) ^ p := Real.rpow_lt_rpow (norm_nonneg _) hnorm_lt hp0
    _ = (a * ‖(1 - s) • x + s • y‖ + b * ‖(1 - t) • x + t • y‖) ^ p := by rw [hnorm_u, hnorm_v]
    _ ≤ a * ‖(1 - s) • x + s • y‖ ^ p + b * ‖(1 - t) • x + t • y‖ ^ p := by
      simpa only [smul_eq_mul] using
        (convexOn_rpow hp).2 (Set.mem_Ici.mpr (norm_nonneg _)) (Set.mem_Ici.mpr (norm_nonneg _))
          ha.le hb.le hab

end Convexity

section Theorem31

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_unifNode_eq (x y : X) (p : ℝ) {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    ‖(1 - unifNode 0 1 k i) • x + unifNode 0 1 k i • y‖ ^ p =
      ‖((k - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p / (k : ℝ) ^ p := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnode : unifNode 0 1 k i = (i : ℝ) / (k : ℝ) := by
    rw [unifNode_def]; ring
  have hsub : 1 - (i : ℝ) / (k : ℝ) = ((k - i : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub hi]; field_simp [hk0]
  rw [hnode, hsub]
  have hvec : (((k - i : ℕ) : ℝ) / (k : ℝ)) • x + ((i : ℝ) / (k : ℝ)) • y =
      (k : ℝ)⁻¹ • (((k - i : ℕ) : ℝ) • x + (i : ℝ) • y) := by
    rw [smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hkpos.le),
    Real.mul_rpow (inv_nonneg.mpr hkpos.le) (norm_nonneg _), Real.inv_rpow hkpos.le,
    inv_mul_eq_div]

private lemma sum_interior_norm_rpow_pos {x y : X} (hxy : x ≠ 0 ∨ y ≠ 0) {p : ℝ}
    {n : ℕ} (hn : 2 ≤ n) :
    0 < ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p := by
  have hnonneg : ∀ i ∈ Icc 1 n,
      0 ≤ ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p := fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) p
  have h1_mem : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2_mem : 2 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hn⟩
  by_cases h1 : ((n + 1 - 1 : ℕ) : ℝ) • x + (1 : ℝ) • y ≠ 0
  · refine sum_pos' hnonneg ⟨1, h1_mem, ?_⟩
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (by simpa using h1)) p
  · push Not at h1
    refine sum_pos' hnonneg ⟨2, h2_mem, ?_⟩
    have h2 : ((n + 1 - 2 : ℕ) : ℝ) • x + ((2 : ℕ) : ℝ) • y ≠ 0 := by
      intro h2eq
      have h1' : (n : ℝ) • x + y = 0 := by simpa using h1
      have h2' : ((n : ℝ) - 1) • x + (2 : ℝ) • y = 0 := by
        have hcast : ((n + 1 - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have : n + 1 - 2 = n - 1 := by omega
          rw [this, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast] at h2eq
        simpa using h2eq
      have hcomb : ((n : ℝ) + 1) • x = 0 := by
        have hdiff : (2 : ℝ) • ((n : ℝ) • x + y) - (((n : ℝ) - 1) • x + (2 : ℝ) • y) = 0 := by
          rw [h1', h2', smul_zero, sub_zero]
        have heq : (2 : ℝ) • ((n : ℝ) • x + y) - (((n : ℝ) - 1) • x + (2 : ℝ) • y) =
            ((n : ℝ) + 1) • x := by
          rw [smul_add, smul_smul, sub_smul, one_smul]
          have : (2 * (n : ℝ)) • x - ((n : ℝ) • x - x) = ((n : ℝ) + 1) • x := by
            rw [add_smul, one_smul, sub_sub_eq_add_sub, two_mul, add_smul]; abel
          calc (2 * (n : ℝ)) • x + (2 : ℝ) • y - ((n : ℝ) • x - x + (2 : ℝ) • y)
              = (2 * (n : ℝ)) • x - ((n : ℝ) • x - x) := by abel
            _ = ((n : ℝ) + 1) • x := this
        rwa [heq] at hdiff
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hx0 : x = 0 := (smul_eq_zero.mp hcomb).resolve_left hn1
      have hy0 : y = 0 := by simpa [hx0] using h1'
      rcases hxy with hx | hy
      · exact hx hx0
      · exact hy hy0
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr h2) p

private lemma sum_full_norm_rpow_pos {x y : X} (hxy : x ≠ 0 ∨ y ≠ 0) {p : ℝ} (n : ℕ) :
    0 < ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p := by
  have hnonneg : ∀ i ∈ Icc 0 (n + 1),
      0 ≤ ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p := fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) p
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases hxy with hx | hy
  · refine sum_pos' hnonneg ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, ?_⟩
    have hv : ((n + 1 - 0 : ℕ) : ℝ) • x + ((0 : ℕ) : ℝ) • y ≠ 0 := by
      simp [hn1, hx]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) p
  · refine sum_pos' hnonneg ⟨n + 1, mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, ?_⟩
    have hv : ((n + 1 - (n + 1) : ℕ) : ℝ) • x + ((n + 1 : ℕ) : ℝ) • y ≠ 0 := by
      simp [hn1, hy]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) p

private lemma sum_norm_unifNode_eq (x y : X) (p : ℝ) {s : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hs : ∀ i ∈ s, i ≤ k) :
    ∑ i ∈ s, ‖(1 - unifNode 0 1 k i) • x + unifNode 0 1 k i • y‖ ^ p =
      (∑ i ∈ s, ‖((k - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) / (k : ℝ) ^ p := by
  rw [sum_div]
  exact sum_congr rfl fun i hi ↦ norm_unifNode_eq x y p hk (hs i hi)

/-- For `x, y ∈ X` not both zero, `p ≥ 1`, and `n ≥ 2`, the `(1/p)`-th power of
`(n * ∑_{i=1}^{n-1} ‖(n-i)x + iy‖^p) / ((n-1) * ∑_{i=1}^n ‖(n+1-i)x + iy‖^p)`
is at most `n / (n + 1)`. -/
theorem segment_norm_rpow_ratio_le {x y : X} (hxy : x ≠ 0 ∨ y ≠ 0) {p : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (hn : 2 ≤ n) :
    (((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p)) ^
        (1 / p) ≤
      (n : ℝ) / ((n : ℝ) + 1) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden_pos : 0 < ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p :=
    sum_interior_norm_rpow_pos hxy hn
  have hnum_nonneg : 0 ≤ ∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p :=
    sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖ ^ p) :=
    (convexOn_segment_norm_rpow x y hp).subset (Set.subset_univ _) (convex_Icc 0 1)
  have hB := lowerRiemannAvg_le_succ zero_lt_one hconv hn
  rw [lowerRiemannAvg_def, lowerRiemannAvg_def, Nat.add_sub_cancel,
    sum_norm_unifNode_eq x y p (by omega) (fun i hi ↦ (mem_Icc.mp hi).2.trans (Nat.sub_le n 1)),
    sum_norm_unifNode_eq x y p (by omega) (fun i hi ↦ (mem_Icc.mp hi).2.trans (Nat.le_succ n)),
    sub_zero] at hB
  push_cast at hB
  have hpow_le :
      ((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) ≤
      ((n : ℝ) / ((n : ℝ) + 1)) ^ p := by
    rw [Real.div_rpow hn_pos.le hn1_pos.le,
      div_le_div_iff₀ (mul_pos hnm1_pos hden_pos) (Real.rpow_pos_of_pos hn1_pos p)]
    have hmul := mul_le_mul_of_nonneg_left hB
      (mul_pos (mul_pos hnm1_pos hn_pos)
        (mul_pos (Real.rpow_pos_of_pos hn_pos p) (Real.rpow_pos_of_pos hn1_pos p))).le
    have hnp : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn_pos p).ne'
    have hn1p : ((n : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn1_pos p).ne'
    have hsimpL : ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) ^ p * ((n : ℝ) + 1) ^ p) *
        (1 / ((n : ℝ) - 1) *
          ((∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) / (n : ℝ) ^ p)) =
        (n : ℝ) * (∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) *
          ((n : ℝ) + 1) ^ p := by
      field_simp [hnm1_pos.ne', hnp]
    have hsimpR : ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) ^ p * ((n : ℝ) + 1) ^ p) *
        (1 / ((n : ℝ) + 1 - 1) *
          ((∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
            ((n : ℝ) + 1) ^ p)) =
        (n : ℝ) ^ p *
          (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) := by
      have : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
      rw [this]; field_simp [hn_pos.ne', hn1p]
    rw [hsimpL, hsimpR] at hmul
    exact hmul
  calc (((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
          (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p)) ^
          (1 / p)
      ≤ (((n : ℝ) / ((n : ℝ) + 1)) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (div_nonneg (mul_nonneg hn_pos.le hnum_nonneg)
          (mul_pos hnm1_pos hden_pos).le) hpow_le (one_div_nonneg.mpr hp0.le)
    _ = (n : ℝ) / ((n : ℝ) + 1) := by
        rw [← Real.rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hp0.ne',
          Real.rpow_one]

/-- For `x, y ∈ X` not both zero, `p ≥ 1`, and `n ≥ 1`, `n / (n + 1)` is at most the `(1/p)`-th
power of `((n+2) * ∑_{i=0}^n ‖(n-i)x + iy‖^p) / ((n+1) * ∑_{i=0}^{n+1} ‖(n+1-i)x + iy‖^p)`. -/
theorem segment_norm_rpow_le_ratio {x y : X} (hxy : x ≠ 0 ∨ y ≠ 0) {p : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / ((n : ℝ) + 1) ≤
      ((((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p)) ^
        (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hden_pos : 0 < ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p :=
    sum_full_norm_rpow_pos hxy n
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖ ^ p) :=
    (convexOn_segment_norm_rpow x y hp).subset (Set.subset_univ _) (convex_Icc 0 1)
  have hA := upperRiemannAvg_succ_le zero_lt_one hconv hn
  rw [upperRiemannAvg_def, upperRiemannAvg_def,
    sum_norm_unifNode_eq x y p hn (fun _ hi ↦ (mem_Icc.mp hi).2),
    sum_norm_unifNode_eq x y p (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2), sub_zero] at hA
  push_cast at hA
  have hpow_le : ((n : ℝ) / ((n : ℝ) + 1)) ^ p ≤
      (((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) := by
    rw [Real.div_rpow hn_pos.le hn1_pos.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn1_pos p) (mul_pos hn1_pos hden_pos)]
    have hmul := mul_le_mul_of_nonneg_left hA
      (mul_pos (mul_pos hn1_pos hn2_pos)
        (mul_pos (Real.rpow_pos_of_pos hn_pos p) (Real.rpow_pos_of_pos hn1_pos p))).le
    have hnp : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn_pos p).ne'
    have hn1p : ((n : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn1_pos p).ne'
    have hsimpL : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) ^ p * ((n : ℝ) + 1) ^ p) *
        (1 / ((n : ℝ) + 1 + 1) *
          ((∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
            ((n : ℝ) + 1) ^ p)) =
        (n : ℝ) ^ p *
          (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) := by
      have : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [this]; field_simp [hn2_pos.ne', hn1p]
    have hsimpR : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) ^ p * ((n : ℝ) + 1) ^ p) *
        (1 / ((n : ℝ) + 1) *
          ((∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) / (n : ℝ) ^ p)) =
        ((n : ℝ) + 2) * (∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) *
          ((n : ℝ) + 1) ^ p := by
      field_simp [hn1_pos.ne', hnp]
    rw [hsimpL, hsimpR] at hmul
    exact hmul
  calc (n : ℝ) / ((n : ℝ) + 1)
      = (((n : ℝ) / ((n : ℝ) + 1)) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hp0.ne',
          Real.rpow_one]
    _ ≤ ((((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p)) ^
        (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hn_pos.le hn1_pos.le) p) hpow_le
        (one_div_nonneg.mpr hp0.le)

/-- For `x, y ∈ X`, `p ≥ 1`, `m ≥ 2`, and `n ≥ 1`,
`(∑_{i=1}^{m-1} ‖(m-i)x + iy‖^p) / (m^p (m - 1)) ≤ ∫_0^1 ‖(1 - t)x + ty‖^p dt` and
`∫_0^1 ‖(1 - t)x + ty‖^p dt ≤ (∑_{i=0}^n ‖(n-i)x + iy‖^p) / (n^p (n + 1))`. -/
theorem segment_norm_rpow_integral_bounds (x y : X) {p : ℝ} (hp : 1 ≤ p)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 (m - 1), ‖((m - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        ((m : ℝ) ^ p * ((m : ℝ) - 1)) ≤
        ∫ t in (0 : ℝ)..1, ‖(1 - t) • x + t • y‖ ^ p ∧
      ∫ t in (0 : ℝ)..1, ‖(1 - t) • x + t • y‖ ^ p ≤
        (∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
          ((n : ℝ) ^ p * ((n : ℝ) + 1)) := by
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖ ^ p) :=
    (convexOn_segment_norm_rpow x y hp).subset (Set.subset_univ _) (convex_Icc 0 1)
  have hlow := lowerRiemannAvg_le_integral_avg zero_lt_one hconv hm
  have hup := integral_avg_le_upperRiemannAvg zero_lt_one hconv hn
  rw [sum_norm_unifNode_eq x y p (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.sub_le m 1)),
    sub_zero, inv_one, one_mul] at hlow
  rw [sum_norm_unifNode_eq x y p hn (fun _ hi ↦ (mem_Icc.mp hi).2),
    sub_zero, inv_one, one_mul] at hup
  constructor
  · convert hlow using 1; rw [div_mul_eq_div_div_swap]; ring
  · convert hup using 1; rw [div_mul_eq_div_div_swap]; ring

/-- For `x, y ∈ X` and `p ≥ 1`,
`‖(x + y) / 2‖^p ≤ ∫_0^1 ‖(1 - t)x + ty‖^p dt ≤ (‖x‖^p + ‖y‖^p) / 2`. -/
theorem segment_norm_rpow_hermiteHadamard (x y : X) {p : ℝ} (hp : 1 ≤ p) :
    ‖(2⁻¹ : ℝ) • (x + y)‖ ^ p ≤ ∫ t in (0 : ℝ)..1, ‖(1 - t) • x + t • y‖ ^ p ∧
      ∫ t in (0 : ℝ)..1, ‖(1 - t) • x + t • y‖ ^ p ≤ (‖x‖ ^ p + ‖y‖ ^ p) / 2 := by
  have h := segment_norm_rpow_integral_bounds x y hp (m := 2) (n := 1) le_rfl le_rfl
  constructor
  · convert h.1 using 1
    rw [show (2 - 1 : ℕ) = 1 by rfl, Icc_self, sum_singleton]
    have hnorm : ‖(2⁻¹ : ℝ) • (x + y)‖ ^ p = ‖x + y‖ ^ p / (2 : ℝ) ^ p := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        Real.mul_rpow (by norm_num) (norm_nonneg _), Real.inv_rpow (by norm_num), inv_mul_eq_div]
    rw [hnorm]
    norm_num
  · convert h.2 using 1
    have h01 : Icc 0 1 = {0, 1} := by decide
    rw [h01, sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    norm_num

/-- In a strictly convex real normed space, if `x, y` are linearly independent, `p ≥ 1`, and
`n ≥ 2`, then the `(1/p)`-th power of
`(n * ∑_{i=1}^{n-1} ‖(n-i)x + iy‖^p) / ((n-1) * ∑_{i=1}^n ‖(n+1-i)x + iy‖^p)`
is strictly less than `n / (n + 1)`. -/
theorem segment_norm_rpow_ratio_lt [StrictConvexSpace ℝ X] {x y : X}
    (hind : LinearIndependent ℝ ![x, y]) {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    (((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p)) ^
        (1 / p) <
      (n : ℝ) / ((n : ℝ) + 1) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx0 : x ≠ 0 := by
    have := hind.ne_zero (0 : Fin 2); simpa using this
  have hden_pos : 0 < ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p :=
    sum_interior_norm_rpow_pos (Or.inl hx0) hn
  have hnum_nonneg : 0 ≤ ∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p :=
    sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hconv : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖ ^ p) :=
    (strictConvexOn_segment_norm_rpow hind hp).subset (Set.subset_univ _) (convex_Icc 0 1)
  have hB := lowerRiemannAvg_lt_succ zero_lt_one hconv hn
  rw [lowerRiemannAvg_def, lowerRiemannAvg_def, Nat.add_sub_cancel,
    sum_norm_unifNode_eq x y p (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.sub_le n 1)),
    sum_norm_unifNode_eq x y p (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.le_succ n)),
    sub_zero] at hB
  push_cast at hB
  have hpow_lt :
      ((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) <
      ((n : ℝ) / ((n : ℝ) + 1)) ^ p := by
    rw [Real.div_rpow hn_pos.le hn1_pos.le,
      div_lt_div_iff₀ (mul_pos hnm1_pos hden_pos) (Real.rpow_pos_of_pos hn1_pos p)]
    have hmul := mul_lt_mul_of_pos_left hB
      (mul_pos (mul_pos hnm1_pos hn_pos)
        (mul_pos (Real.rpow_pos_of_pos hn_pos p) (Real.rpow_pos_of_pos hn1_pos p)))
    have hnp : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn_pos p).ne'
    have hn1p : ((n : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn1_pos p).ne'
    have hsimpL : ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) ^ p * ((n : ℝ) + 1) ^ p) *
        (1 / ((n : ℝ) - 1) *
          ((∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) / (n : ℝ) ^ p)) =
        (n : ℝ) * (∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) *
          ((n : ℝ) + 1) ^ p := by
      field_simp [hnm1_pos.ne', hnp]
    have hsimpR : ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) ^ p * ((n : ℝ) + 1) ^ p) *
        (1 / ((n : ℝ) + 1 - 1) *
          ((∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
            ((n : ℝ) + 1) ^ p)) =
        (n : ℝ) ^ p *
          (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) := by
      have : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
      rw [this]; field_simp [hn_pos.ne', hn1p]
    rw [hsimpL, hsimpR] at hmul
    exact hmul
  calc (((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
          (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p)) ^
          (1 / p)
      < (((n : ℝ) / ((n : ℝ) + 1)) ^ p) ^ (1 / p) :=
        Real.rpow_lt_rpow (div_nonneg (mul_nonneg hn_pos.le hnum_nonneg)
          (mul_pos hnm1_pos hden_pos).le) hpow_lt (one_div_pos.mpr hp0)
    _ = (n : ℝ) / ((n : ℝ) + 1) := by
        rw [← Real.rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hp0.ne',
          Real.rpow_one]

/-- In a strictly convex real normed space, if `x, y` are linearly independent, `p ≥ 1`, and
`n ≥ 1`, then `n / (n + 1)` is strictly less than the `(1/p)`-th power of
`((n+2) * ∑_{i=0}^n ‖(n-i)x + iy‖^p) / ((n+1) * ∑_{i=0}^{n+1} ‖(n+1-i)x + iy‖^p)`. -/
theorem segment_norm_rpow_lt_ratio [StrictConvexSpace ℝ X] {x y : X}
    (hind : LinearIndependent ℝ ![x, y]) {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / ((n : ℝ) + 1) <
      ((((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p)) ^
        (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hx0 : x ≠ 0 := by
    have := hind.ne_zero (0 : Fin 2); simpa using this
  have hden_pos : 0 < ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p :=
    sum_full_norm_rpow_pos (Or.inl hx0) n
  have hconv : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖ ^ p) :=
    (strictConvexOn_segment_norm_rpow hind hp).subset (Set.subset_univ _) (convex_Icc 0 1)
  have hA := upperRiemannAvg_succ_lt zero_lt_one hconv hn
  rw [upperRiemannAvg_def, upperRiemannAvg_def,
    sum_norm_unifNode_eq x y p hn (fun _ hi ↦ (mem_Icc.mp hi).2),
    sum_norm_unifNode_eq x y p (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2), sub_zero] at hA
  push_cast at hA
  have hpow_lt : ((n : ℝ) / ((n : ℝ) + 1)) ^ p <
      (((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) := by
    rw [Real.div_rpow hn_pos.le hn1_pos.le,
      div_lt_div_iff₀ (Real.rpow_pos_of_pos hn1_pos p) (mul_pos hn1_pos hden_pos)]
    have hmul := mul_lt_mul_of_pos_left hA
      (mul_pos (mul_pos hn1_pos hn2_pos)
        (mul_pos (Real.rpow_pos_of_pos hn_pos p) (Real.rpow_pos_of_pos hn1_pos p)))
    have hnp : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn_pos p).ne'
    have hn1p : ((n : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn1_pos p).ne'
    have hsimpL : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) ^ p * ((n : ℝ) + 1) ^ p) *
        (1 / ((n : ℝ) + 1 + 1) *
          ((∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
            ((n : ℝ) + 1) ^ p)) =
        (n : ℝ) ^ p *
          (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) := by
      have : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [this]; field_simp [hn2_pos.ne', hn1p]
    have hsimpR : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) ^ p * ((n : ℝ) + 1) ^ p) *
        (1 / ((n : ℝ) + 1) *
          ((∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) / (n : ℝ) ^ p)) =
        ((n : ℝ) + 2) * (∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) *
          ((n : ℝ) + 1) ^ p := by
      field_simp [hn1_pos.ne', hnp]
    rw [hsimpL, hsimpR] at hmul
    exact hmul
  calc (n : ℝ) / ((n : ℝ) + 1)
      = (((n : ℝ) / ((n : ℝ) + 1)) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hp0.ne',
          Real.rpow_one]
    _ < ((((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), ‖((n + 1 - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p)) ^
        (1 / p) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hn_pos.le hn1_pos.le) p) hpow_lt
        (one_div_pos.mpr hp0)

/-- In a strictly convex real normed space, if `x, y` are linearly independent, `p ≥ 1`, `m ≥ 2`,
and `n ≥ 1`, then the segment-norm integral lies strictly between the `m`-node interior average
and the `n`-node full-partition average. -/
theorem segment_norm_rpow_integral_strict_bounds [StrictConvexSpace ℝ X] {x y : X}
    (hind : LinearIndependent ℝ ![x, y]) {p : ℝ} (hp : 1 ≤ p)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 (m - 1), ‖((m - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
        ((m : ℝ) ^ p * ((m : ℝ) - 1)) <
        ∫ t in (0 : ℝ)..1, ‖(1 - t) • x + t • y‖ ^ p ∧
      ∫ t in (0 : ℝ)..1, ‖(1 - t) • x + t • y‖ ^ p <
        (∑ i ∈ Icc 0 n, ‖((n - i : ℕ) : ℝ) • x + (i : ℝ) • y‖ ^ p) /
          ((n : ℝ) ^ p * ((n : ℝ) + 1)) := by
  have hconv : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖ ^ p) :=
    (strictConvexOn_segment_norm_rpow hind hp).subset (Set.subset_univ _) (convex_Icc 0 1)
  have hlow := lowerRiemannAvg_lt_integral_avg zero_lt_one hconv hm
  have hup := integral_avg_lt_upperRiemannAvg zero_lt_one hconv hn
  rw [sum_norm_unifNode_eq x y p (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.sub_le m 1)),
    sub_zero, inv_one, one_mul] at hlow
  rw [sum_norm_unifNode_eq x y p hn (fun _ hi ↦ (mem_Icc.mp hi).2),
    sub_zero, inv_one, one_mul] at hup
  constructor
  · convert hlow using 1; rw [div_mul_eq_div_div_swap]; ring
  · convert hup using 1; rw [div_mul_eq_div_div_swap]; ring

/-- On the strictly convex space `EuclideanSpace ℝ (Fin 2)` with standard basis vectors `e₀, e₁`
and parameters `p = 2, n = 2`, `e₀` and `e₁` are linearly independent and both strict segment-norm
discrete-ratio and integral bounds hold simultaneously. -/
private theorem euclideanPlane_segment_norm_strict_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    LinearIndependent ℝ ![e₀, e₁] ∧
      (((2 : ℝ) * ∑ i ∈ Finset.Icc 1 1, ‖((2 - i : ℕ) : ℝ) • e₀ + (i : ℝ) • e₁‖ ^ (2 : ℝ)) /
          (((2 : ℝ) - 1) *
            ∑ i ∈ Finset.Icc 1 2, ‖((3 - i : ℕ) : ℝ) • e₀ + (i : ℝ) • e₁‖ ^ (2 : ℝ))) ^
          (1 / (2 : ℝ)) <
        (2 : ℝ) / 3 ∧
      (∑ i ∈ Finset.Icc 1 1, ‖((2 - i : ℕ) : ℝ) • e₀ + (i : ℝ) • e₁‖ ^ (2 : ℝ)) /
          ((2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) - 1)) <
        ∫ t in (0 : ℝ)..1, ‖(1 - t) • e₀ + t • e₁‖ ^ (2 : ℝ) := by
  intro e₀ e₁
  have hind : LinearIndependent ℝ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hc
    fin_cases i <;> simpa [e₀, e₁, Fin.sum_univ_two] using h0
  refine ⟨hind, ?_, ?_⟩
  · have h := segment_norm_rpow_ratio_lt hind (p := 2) (by norm_num) (n := 2) le_rfl
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using h
  · exact (segment_norm_rpow_integral_strict_bounds hind (p := 2) (by norm_num)
      (m := 2) (n := 2) le_rfl (by omega)).1

end Theorem31

end Papers.arxiv_1310_6698
