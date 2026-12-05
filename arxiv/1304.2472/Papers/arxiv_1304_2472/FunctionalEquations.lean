module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobushige Kurokawa and Hiroyuki Ochiai,
   "Dualities for absolute zeta functions and multiple gamma functions", arXiv:1304.2472 (v1),
   https://arxiv.org/abs/1304.2472v1. Original paper copyright (c) 2013 Nobushige Kurokawa and
   Hiroyuki Ochiai, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/
public import Papers.arxiv_1304_2472.MultiPeriod
public import Papers.arxiv_1304_2472.MultipleGammaReal

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Split Torus Absolute Zeta Functions, Kurokawa Tensor Powers, and Functional Equation Dualities

This module establishes the unit-period specialization bridge, the split-torus evaluations, and the
functional-equation dualities of Nobushige Kurokawa and Hiroyuki Ochiai, *Dualities for absolute
zeta functions and multiple gamma functions* (`arXiv:1304.2472v1`):

1. **Unit-period bridge between multi-period and single-period negative-order functions**:
   identifies `multiPeriodHurwitzZeta`, `multiPeriodGamma`, and `multiPeriodSine` at the unit
   period tuple `(1, …, 1)` with `Complex.multipleHurwitzZeta (-(r : ℝ))`,
   `Complex.multipleGamma (-(r : ℝ))`, and `Complex.multipleSine (-(r : ℤ))`.
2. **Absolute Hurwitz zeta and absolute zeta functions of split tori `SplitTorus r`**:
   proves the convergent right-half-plane integral identity `absHurwitzIntegral_splitTorus`, the
   slit-plane Hurwitz identity `schemeAbsHurwitzZeta_splitTorus`, the non-positive integer
   continuation `schemeAbsHurwitzZeta_splitTorus_neg_natCast`, the punctured-plane identities
   equating `schemeAbsZeta (SplitTorus r) s` with `Complex.multipleGamma (-(r : ℝ)) (s - r)`, the
   closed binomial rational product over `0 ≤ j ≤ r`, and the reciprocal Kurokawa tensor power
   `((1 - 1 / s)^{\otimes r})⁻¹`, together with the convergent exponential integral representation
   `schemeAbsZeta_splitTorus_eq_exp_integral` for `0 < r` and `(r : ℝ) < s.re`.
3. **Functional equation equivalence and unconditional reflection duality**:
   proves the ratio formula `schemeAbsZeta_splitTorus_div_eq_inv_multipleSine` expressing
   $\zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(s) /
   \zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(r - s)^{(-1)^r}$
   as $S_{-r}(s - r)^{-1}$, deduces both the pointwise and globally quantified equivalences between
   the
   reflection functional equation and `S_{-r} = 1`, establishes the unconditional functional
   equation `schemeAbsZeta_splitTorus_funcEq` for `0 < r` from `Complex.multipleSine_of_neg_int`,
   and records concrete evaluations at `(r, s) = (1, 2)`, `r = 0`, and `(r, s) = (3, 5)`.
4. **Infinite-sum multiple-Hurwitz and multiple-gamma kernel instantiations**:
   proves that the infinite-sum binomial kernel `u ↦ ((1 - u⁻¹) ^ (-r) : ℂ)` satisfies
   `HasAbsHurwitzAt` on `0 < s.re` and `r < w.re` with `absHurwitzW` and `absHurwitzZeta` equal to
   `Complex.multipleHurwitzZeta r w s`, and satisfies `HasAbsZetaAt` for every real `r < 0` on
   `0 < s.re` with `absZeta` equal to `Complex.multipleGamma r s` (including non-integer orders
   `r ∉ -ℕ` where `ζ_r(w; s)` is not entire in `w`), illustrated on the direct sum with `SpecF1` at
   `r = -1 / 2` in `absZeta_countingDirectSum_specF1_neg_half`.

## Main declarations

* `multiPeriodHurwitzZeta_unit_eq_multipleHurwitzSeries`,
  `multiPeriodHurwitzZeta_unit_eq_multipleHurwitzZeta`,
  `multiPeriodGamma_unit_eq_multipleGamma`, `multiPeriodSine_unit_eq_multipleSine`
* `absHurwitzIntegral_splitTorus`, `schemeAbsHurwitzZeta_splitTorus`,
  `schemeAbsHurwitzZeta_splitTorus_neg_natCast`
* `schemeAbsZeta_splitTorus_eq_prod_neg_one_pow`, `schemeAbsZeta_splitTorus_eq_prod`,
  `schemeAbsZeta_splitTorus_eq_multipleGamma`,
  `schemeAbsZeta_splitTorus_eq_inv_kurokawaTensorPow`,
  `integrableOn_splitTorus_log_inv_Ioi_one`, `schemeAbsZeta_splitTorus_eq_exp_integral`,
  `schemeAbsZeta_splitTorus_eq_exp_integral_cpow_neg_one`,
  `schemeAbsZeta_splitTorus_ne_prod_Icc_one`
* `schemeAbsZeta_splitTorus_ne_zero`, `schemeAbsZeta_splitTorus_sub_ne_zero`,
  `schemeAbsZeta_splitTorus_div_eq_inv_multipleSine`,
  `schemeAbsZeta_splitTorus_funcEq_iff_multipleSine_eq_one`,
  `forall_schemeAbsZeta_splitTorus_funcEq_iff_forall_multipleSine_eq_one`,
  `schemeAbsZeta_splitTorus_funcEq`, `schemeAbsZeta_splitTorus_zero_ne_funcEq`,
  `schemeAbsZeta_splitTorus_three_five`
* `absHurwitzW_multipleHurwitzKernel`, `hasAbsHurwitzAt_multipleHurwitzKernel`,
  `absHurwitzZeta_multipleHurwitzKernel`, `hasAbsZetaAt_multipleHurwitzKernel`,
  `absZeta_multipleHurwitzKernel`, `absZeta_countingDirectSum_specF1_neg_half`

## Source correspondence

Corresponds to `arXiv:1304.2472v1`:
* Section 1, Theorem B(1) (p. 3, lines 215–218) and Section 2, Theorem 2 and Example 4 (pp. 6–7,
  lines 430–485): direct-sum multiplicativity and canonical Riemann–Hurwitz normalization on the
  infinite-sum multiple-Hurwitz kernel `(1 - u⁻¹)^(-r)` (`r < 0`, including `r = -1/2`).
* Section 1, Theorem C (p. 4, lines 244–262): split-torus Hurwitz identity, multiple-gamma /
  product / Kurokawa tensor-power chain, and functional equation equivalence with `S_{-r}(x) = 1`.
* Section 2 (p. 5, line 364): specialization of multi-period negative-order functions at
  `\underline{\omega} = (1, …, 1)`.
* Section 5, Theorem 3 (pp. 8–9, lines 573–605): integral proof of
  `\zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(s) = \Gamma_{-r}(s - r)` and exponential integral
  representation on `\mathrm{Re}(s) > r`.
* Section 6, Theorem 4 (p. 9, lines 606–639): reflection ratio identity with `S_{-r}(s - r)⁻¹`,
  equivalence between the functional equation and `S_{-r}(x) = 1`, and deduction of Theorem C(3).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1304_2472

/-! ### 1. Unit-period bridge between `MultiPeriod` and `MultipleGamma` -/

private lemma shift_neg_natCast_ne_zero {r : ℕ} {x : ℂ} (hx : ∀ n ≤ r, x + (n : ℂ) ≠ 0) :
    ∀ n ≤ r, (-(r : ℂ) - x) + (n : ℂ) ≠ 0 := by
  intro n hn hzero
  have hsub : (-(r : ℂ) - x) + (n : ℂ) = -(x + ((r - n : ℕ) : ℂ)) := by
    rw [Nat.cast_sub hn]; ring
  rw [hsub, neg_eq_zero] at hzero
  exact hx (r - n) (Nat.sub_le r n) hzero

/-- At the unit period tuple `(1, …, 1)`, `multiPeriodHurwitzZeta` agrees identically with
`Complex.multipleHurwitzSeries (-(r : ℝ))` for all `r : ℕ` and `w, x : ℂ`. -/
theorem multiPeriodHurwitzZeta_unit_eq_multipleHurwitzSeries (r : ℕ) (w x : ℂ) :
    multiPeriodHurwitzZeta (fun _ : Fin r ↦ (1 : ℝ)) w x =
      Complex.multipleHurwitzSeries (-(r : ℝ)) w x :=
  (multiPeriodHurwitzZeta_const_one r w x).trans
    (Complex.multipleHurwitzSeries_neg_natCast r w x).symm

/-- At the unit period tuple `(1, …, 1)`, `multiPeriodHurwitzZeta` agrees with
`Complex.multipleHurwitzZeta (-(r : ℝ))` for every `x : ℂ` avoiding `{-n | n ≤ r}` and all
`w : ℂ`. -/
theorem multiPeriodHurwitzZeta_unit_eq_multipleHurwitzZeta {r : ℕ} {x : ℂ}
    (hx : ∀ n ≤ r, x + (n : ℂ) ≠ 0) (w : ℂ) :
    multiPeriodHurwitzZeta (fun _ : Fin r ↦ (1 : ℝ)) w x =
      Complex.multipleHurwitzZeta (-(r : ℝ)) w x :=
  (multiPeriodHurwitzZeta_const_one r w x).trans (Complex.multipleHurwitzZeta_neg_natCast hx w).symm

/-- At the unit period tuple `(1, …, 1)`, `multiPeriodGamma` agrees with
`Complex.multipleGamma (-(r : ℝ))` for every `x : ℂ` avoiding `{-n | n ≤ r}`. -/
theorem multiPeriodGamma_unit_eq_multipleGamma {r : ℕ} {x : ℂ}
    (hx : ∀ n ≤ r, x + (n : ℂ) ≠ 0) :
    multiPeriodGamma (fun _ : Fin r ↦ (1 : ℝ)) x =
      Complex.multipleGamma (-(r : ℝ)) x :=
  (multiPeriodGamma_const_one r hx).trans (Complex.multipleGamma_neg_natCast hx).symm

/-- At the unit period tuple `(1, …, 1)`, `multiPeriodSine` agrees with
`Complex.multipleSine (-(r : ℤ))` for every `x : ℂ` avoiding `{-n | n ≤ r}`. -/
theorem multiPeriodSine_unit_eq_multipleSine {r : ℕ} {x : ℂ}
    (hx : ∀ n ≤ r, x + (n : ℂ) ≠ 0) :
    multiPeriodSine (fun _ : Fin r ↦ (1 : ℝ)) x =
      Complex.multipleSine (-(r : ℤ)) x := by
  rw [multiPeriodSine_def]
  simp only [Complex.ofReal_one, Finset.sum_const, Finset.card_fin, nsmul_one]
  rw [multiPeriodGamma_unit_eq_multipleGamma hx,
    multiPeriodGamma_unit_eq_multipleGamma (shift_neg_natCast_ne_zero hx), Complex.multipleSine_def,
    Int.cast_neg, Int.cast_natCast, Int.cast_neg, Int.cast_natCast, Int.negOnePow_neg,
    Int.coe_negOnePow_natCast]

/-! ### 2. Split torus absolute Hurwitz zeta and absolute zeta functions -/

private lemma splitTorus_integrand_factor (r : ℕ) (s : ℂ) {u : ℝ} (hu : 1 < u) :
    countingFunction (SplitTorus r) u * (u : ℂ) ^ (-s - 1) =
      (((1 - u⁻¹) ^ (- -(r : ℝ)) : ℝ) : ℂ) * (u : ℂ) ^ (-(s - (r : ℂ)) - 1) := by
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
  have hbase : (u : ℂ) - 1 = (1 - (u : ℂ)⁻¹) * (u : ℂ) := by
    rw [sub_mul, one_mul, inv_mul_cancel₀ hu_ne]
  have hcast : (((1 - u⁻¹) ^ (- -(r : ℝ)) : ℝ) : ℂ) = (1 - (u : ℂ)⁻¹) ^ r := by
    rw [neg_neg, Real.rpow_natCast]
    push_cast
    rfl
  rw [countingFunction_splitTorus, hbase, mul_pow, ← hcast, mul_assoc,
    ← Complex.cpow_natCast (u : ℂ) r, ← Complex.cpow_add _ _ hu_ne]
  congr 2
  ring

/-- On the convergence half-planes `(r : ℝ) < s.re` and `-(r : ℝ) < w.re`, the defining integral
of the absolute Hurwitz zeta function of `SplitTorus r` equals
`Complex.multipleHurwitzZeta (-(r : ℝ)) w (s - r)`. -/
theorem absHurwitzIntegral_splitTorus {r : ℕ} {w s : ℂ}
    (hs : (r : ℝ) < s.re) (hw : -(r : ℝ) < w.re) :
    absHurwitzIntegral (countingFunction (SplitTorus r)) w s =
      Complex.multipleHurwitzZeta (-(r : ℝ)) w (s - (r : ℂ)) := by
  have hsr : 0 < (s - (r : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  rw [absHurwitzIntegral_def, Complex.multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_one hsr hw]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
  rw [splitTorus_integrand_factor r s hu]

private noncomputable def splitTorusIntExpPoly (r : ℕ) : ℂ →₀ ℤ :=
  ∑ j ∈ Finset.range (r + 1),
    Finsupp.single (j : ℂ) ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ))

private lemma splitTorusIntExpPoly_apply (r : ℕ) (α : ℂ) :
    splitTorusIntExpPoly r α =
      ∑ j ∈ Finset.range (r + 1),
        Finsupp.single (j : ℂ) ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ)) α :=
  map_sum (Finsupp.lapply (R := ℤ) α) _ (Finset.range (r + 1))

private lemma splitTorusIntExpPoly_apply_natCast {r j : ℕ} (hj : j ≤ r) :
    splitTorusIntExpPoly r (j : ℂ) = (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) := by
  rw [splitTorusIntExpPoly_apply, Finset.sum_eq_single j]
  · exact Finsupp.single_eq_same
  · intro k _ hkj
    exact Finsupp.single_eq_of_ne (Nat.cast_injective.ne hkj.symm)
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

private lemma support_splitTorusIntExpPoly_subset (r : ℕ) :
    (splitTorusIntExpPoly r).support ⊆ (Finset.range (r + 1)).image (Nat.cast : ℕ → ℂ) := by
  intro α hα
  rw [Finsupp.mem_support_iff, splitTorusIntExpPoly_apply] at hα
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  have hαj : α = (j : ℂ) := by
    by_contra h
    exact hne (Finsupp.single_eq_of_ne h)
  exact hαj ▸ Finset.mem_image_of_mem _ hj

private lemma evalIntExpPoly_splitTorusIntExpPoly (r : ℕ) (u : ℝ) :
    evalIntExpPoly (splitTorusIntExpPoly r) u = countingFunction (SplitTorus r) u := by
  rw [evalIntExpPoly_def,
    Finset.sum_subset (support_splitTorusIntExpPoly_subset r) fun α _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, Int.cast_zero, zero_mul]]
  rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h, countingFunction_splitTorus,
    sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [splitTorusIntExpPoly_apply_natCast hj_le, Complex.cpow_natCast]
  push_cast
  ring

private lemma sub_natCast_mem_slitPlane {r : ℕ} {s : ℂ} (hs : s - (r : ℂ) ∈ Complex.slitPlane)
    {j : ℕ} (hj : j ≤ r) : s - (j : ℂ) ∈ Complex.slitPlane := by
  have hdom := Complex.isRightwardDomain_slitPlane_sub ({0} : Finset ℂ)
  have hmem : s - (r : ℂ) ∈ {z : ℂ | ∀ β ∈ ({0} : Finset ℂ), z - β ∈ Complex.slitPlane} := by
    simpa using hs
  have hshift := hdom.add_ofReal_mem hmem (Nat.cast_nonneg (α := ℝ) (r - j))
  have hrew : (s - (r : ℂ)) + (((r - j : ℕ) : ℝ) : ℂ) = s - (j : ℂ) := by
    rw [Complex.ofReal_natCast, Nat.cast_sub hj]
    ring
  rw [hrew] at hshift
  simpa using hshift

private lemma add_natCast_ne_zero_of_ne_natCast {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    ∀ n ≤ r, (s - (r : ℂ)) + (n : ℂ) ≠ 0 := by
  intro n hn
  have hrew : (s - (r : ℂ)) + (n : ℂ) = s - ((r - n : ℕ) : ℂ) := by
    rw [Nat.cast_sub hn]; ring
  rw [hrew]
  exact sub_ne_zero.mpr (hs (r - n) (Nat.sub_le r n))

/-- For every `r : ℕ`, `w : ℂ`, and `s : ℂ` with `s - (r : ℂ) ∈ Complex.slitPlane`, the absolute
Hurwitz zeta function of the rank-`r` split torus `SplitTorus r` satisfies
`Z_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(w; s) = \zeta_{-r}(w; s - r)`. -/
theorem schemeAbsHurwitzZeta_splitTorus {r : ℕ} (w : ℂ) {s : ℂ}
    (hs : s - (r : ℂ) ∈ Complex.slitPlane) :
    schemeAbsHurwitzZeta (SplitTorus r) w s =
      Complex.multipleHurwitzZeta (-(r : ℝ)) w (s - (r : ℂ)) := by
  let mC : ℂ →₀ ℂ := (splitTorusIntExpPoly r).mapRange (Int.cast : ℤ → ℂ) Int.cast_zero
  have hsupp : mC.support = (splitTorusIntExpPoly r).support :=
    Finsupp.support_mapRange_of_injective Int.cast_zero _ Int.cast_injective
  have hcongr : Set.EqOn (countingFunction (SplitTorus r)) (evalExpPoly mC) (Ioi 1) :=
    fun u _ ↦ (evalIntExpPoly_splitTorusIntExpPoly r u).symm.trans
      (evalIntExpPoly_eq_evalExpPoly (splitTorusIntExpPoly r) u)
  have hslit : ∀ α ∈ mC.support, s - α ∈ Complex.slitPlane := fun α hα ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp
      (support_splitTorusIntExpPoly_subset r (hsupp ▸ hα))
    exact sub_natCast_mem_slitPlane hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hs_ne : ∀ j ≤ r, s ≠ (j : ℂ) := fun j hj ↦
    sub_ne_zero.mp (Complex.slitPlane_ne_zero (sub_natCast_mem_slitPlane hs hj))
  rw [schemeAbsHurwitzZeta_def, absHurwitzZeta_eq_of_eqOn hcongr,
    absHurwitzZeta_evalExpPoly mC w hslit, hsupp,
    Finset.sum_subset (support_splitTorusIntExpPoly_subset r) fun α _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp (hsupp ▸ hnot), zero_mul],
    Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h,
    ← Finset.sum_range_reflect _ (r + 1),
    Complex.multipleHurwitzZeta_neg_natCast (add_natCast_ne_zero_of_ne_natCast hs_ne) w]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hsub1 : r + 1 - 1 - n = r - n := by omega
  have hsub2 : r - (r - n) = n := by omega
  have hs_sub : s - ((r - n : ℕ) : ℂ) = (s - (r : ℂ)) + (n : ℂ) := by
    rw [Nat.cast_sub hn_le]; ring
  rw [hsub1]
  change (mC ((r - n : ℕ) : ℂ)) * (s - ((r - n : ℕ) : ℂ)) ^ (-w) = _
  rw [Finsupp.mapRange_apply, splitTorusIntExpPoly_apply_natCast (Nat.sub_le r n), hsub2,
    Nat.choose_symm hn_le, hs_sub]
  push_cast
  rfl

/-- At any non-positive integer `w = -(k : ℂ)` (`k : ℕ`), `schemeAbsHurwitzZeta (SplitTorus r)`
agrees with `Complex.multipleHurwitzZeta (-(r : ℝ)) (-(k : ℂ)) (s - r)` for every `s : ℂ` avoiding
`{0, 1, …, r}` (with no slit-plane restriction). -/
theorem schemeAbsHurwitzZeta_splitTorus_neg_natCast {r : ℕ} (k : ℕ) {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsHurwitzZeta (SplitTorus r) (-(k : ℂ)) s =
      Complex.multipleHurwitzZeta (-(r : ℝ)) (-(k : ℂ)) (s - (r : ℂ)) := by
  let mC : ℂ →₀ ℂ := (splitTorusIntExpPoly r).mapRange (Int.cast : ℤ → ℂ) Int.cast_zero
  have hsupp : mC.support = (splitTorusIntExpPoly r).support :=
    Finsupp.support_mapRange_of_injective Int.cast_zero _ Int.cast_injective
  have hcongr : Set.EqOn (countingFunction (SplitTorus r)) (evalExpPoly mC) (Ioi 1) :=
    fun u _ ↦ (evalIntExpPoly_splitTorusIntExpPoly r u).symm.trans
      (evalIntExpPoly_eq_evalExpPoly (splitTorusIntExpPoly r) u)
  rw [schemeAbsHurwitzZeta_def, absHurwitzZeta_eq_of_eqOn hcongr,
    absHurwitzZeta_evalExpPoly_neg_natCast mC s k, hsupp,
    Finset.sum_subset (support_splitTorusIntExpPoly_subset r) fun α _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp (hsupp ▸ hnot), zero_mul],
    Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h,
    ← Finset.sum_range_reflect _ (r + 1),
    Complex.multipleHurwitzZeta_neg_natCast (add_natCast_ne_zero_of_ne_natCast hs) (-(k : ℂ))]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hsub1 : r + 1 - 1 - n = r - n := by omega
  have hsub2 : r - (r - n) = n := by omega
  have hs_sub : s - ((r - n : ℕ) : ℂ) = (s - (r : ℂ)) + (n : ℂ) := by
    rw [Nat.cast_sub hn_le]; ring
  rw [hsub1]
  change (mC ((r - n : ℕ) : ℂ)) * (s - ((r - n : ℕ) : ℂ)) ^ k = _
  rw [Finsupp.mapRange_apply, splitTorusIntExpPoly_apply_natCast (Nat.sub_le r n), hsub2,
    Nat.choose_symm hn_le, hs_sub, neg_neg, Complex.cpow_natCast]
  push_cast
  rfl

private lemma negOnePow_sub_sub_one_eq {r j : ℕ} (hj : j ≤ r) :
    (Int.negOnePow ((r : ℤ) - (j : ℤ) - 1) : ℤ) = (-1 : ℤ) ^ (r - j + 1) := by
  have hsub : (r : ℤ) - (j : ℤ) = ((r - j : ℕ) : ℤ) := by omega
  rw [hsub]
  generalize r - j = m
  cases m with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, Int.negOnePow_neg,
      Int.coe_negOnePow_natCast]
  | succ d =>
    rw [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by omega, Int.coe_negOnePow_natCast,
      pow_succ (-1 : ℤ) (d + 1), pow_succ (-1 : ℤ) d]
    ring

/-- Closed binomial rational product formula for the absolute zeta function of `SplitTorus r`
throughout `ℂ \ {0, 1, …, r}`, written with natural-number sign exponents `(-1)^(r - j + 1)`. -/
theorem schemeAbsZeta_splitTorus_eq_prod_neg_one_pow {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsZeta (SplitTorus r) s =
      ∏ j ∈ Finset.range (r + 1),
        (s - (j : ℂ)) ^ ((-1 : ℤ) ^ (r - j + 1) * (r.choose j : ℤ)) := by
  have hcongr : Set.EqOn (countingFunction (SplitTorus r))
      (evalIntExpPoly (splitTorusIntExpPoly r)) (Ioi 1) :=
    fun u _ ↦ (evalIntExpPoly_splitTorusIntExpPoly r u).symm
  have hne : ∀ α ∈ (splitTorusIntExpPoly r).support, s ≠ α := fun α hα ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (support_splitTorusIntExpPoly_subset r hα)
    exact hs j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [schemeAbsZeta_def, absZeta_eq_of_eqOn hcongr, absZeta_intExpPoly _ hne,
    Finset.prod_subset (support_splitTorusIntExpPoly_subset r) fun α _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, neg_zero, zpow_zero],
    Finset.prod_image fun _ _ _ _ h ↦ Nat.cast_injective h]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [splitTorusIntExpPoly_apply_natCast hj_le, pow_succ]
  congr 1
  ring

/-- Closed binomial rational product formula for the absolute zeta function of `SplitTorus r`
throughout `ℂ \ {0, 1, …, r}`:
$\zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(s) =
\prod_{j = 0}^r (s - j)^{(-1)^{r - j - 1} \binom{r}{j}}$,
with the integer sign exponent expressed via `Int.negOnePow ((r : ℤ) - (j : ℤ) - 1)`. -/
theorem schemeAbsZeta_splitTorus_eq_prod {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsZeta (SplitTorus r) s =
      ∏ j ∈ Finset.range (r + 1),
        (s - (j : ℂ)) ^ ((Int.negOnePow ((r : ℤ) - (j : ℤ) - 1) : ℤ) * (r.choose j : ℤ)) := by
  rw [schemeAbsZeta_splitTorus_eq_prod_neg_one_pow hs]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [negOnePow_sub_sub_one_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- For every `r : ℕ` and `s : ℂ` avoiding `{0, 1, …, r}`, the absolute zeta function of
`SplitTorus r` equals `Complex.multipleGamma (-(r : ℝ)) (s - (r : ℂ))`. -/
theorem schemeAbsZeta_splitTorus_eq_multipleGamma {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsZeta (SplitTorus r) s =
      Complex.multipleGamma (-(r : ℝ)) (s - (r : ℂ)) := by
  rw [schemeAbsZeta_splitTorus_eq_prod_neg_one_pow hs,
    ← Finset.prod_range_reflect _ (r + 1),
    Complex.multipleGamma_neg_natCast (add_natCast_ne_zero_of_ne_natCast hs)]
  refine Finset.prod_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hsub1 : r + 1 - 1 - n = r - n := by omega
  have hsub2 : r - (r - n) + 1 = n + 1 := by omega
  have hs_sub : s - ((r - n : ℕ) : ℂ) = (s - (r : ℂ)) + (n : ℂ) := by
    rw [Nat.cast_sub hn_le]; ring
  rw [hsub1, hsub2, Nat.choose_symm hn_le, hs_sub]

/-- For every `r : ℕ` and `s : ℂ` avoiding `{0, 1, …, r}`, the absolute zeta function of
`SplitTorus r` equals the reciprocal `r`-fold Kurokawa tensor power
`((1 - 1 / s)^{\otimes r})⁻¹`. -/
theorem schemeAbsZeta_splitTorus_eq_inv_kurokawaTensorPow {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsZeta (SplitTorus r) s =
      (kurokawaTensorPow (fun z : ℂ ↦ 1 - 1 / z) r s)⁻¹ :=
  (schemeAbsZeta_splitTorus_eq_prod_neg_one_pow hs).trans
    (inv_kurokawaTensorPow_one_sub_one_div r s).symm

/-- For positive rank `0 < r` and `(r : ℝ) < s.re`, the logarithmic integrand
`u ↦ N_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(u) u^{-s - 1} (\log u)⁻¹` is Bochner integrable on
`(1, ∞)`. -/
theorem integrableOn_splitTorus_log_inv_Ioi_one {r : ℕ} (hr : 0 < r) {s : ℂ}
    (hs : (r : ℝ) < s.re) :
    IntegrableOn
      (fun u : ℝ ↦
        countingFunction (SplitTorus r) u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ)⁻¹)
      (Ioi 1) := by
  have hr_neg : -(r : ℝ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hr)
  have hsr : 0 < (s - (r : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  refine (Complex.integrableOn_multipleGamma_log_inv_Ioi_one hr_neg hsr).congr_fun
    (fun u (hu : 1 < u) ↦ ?_) measurableSet_Ioi
  rw [splitTorus_integrand_factor r s hu]

/-- For positive rank `0 < r` and `(r : ℝ) < s.re`, the absolute zeta function of `SplitTorus r`
admits the convergent exponential integral representation
$\zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(s) =
\exp(\int_1^\infty N_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(u) u^{-s - 1} (\log u)^{-1} \, du)$. -/
theorem schemeAbsZeta_splitTorus_eq_exp_integral {r : ℕ} (hr : 0 < r) {s : ℂ}
    (hs : (r : ℝ) < s.re) :
    schemeAbsZeta (SplitTorus r) s =
      Complex.exp
        (∫ u : ℝ in Ioi 1,
          countingFunction (SplitTorus r) u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ)⁻¹) := by
  have hr_neg : -(r : ℝ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hr)
  have hsr : 0 < (s - (r : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hs_ne : ∀ j ≤ r, s ≠ (j : ℂ) := fun j hj hEq ↦ by
    have hre := congrArg Complex.re hEq
    simp only [Complex.natCast_re] at hre
    have hjr : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj
    linarith
  rw [schemeAbsZeta_splitTorus_eq_multipleGamma hs_ne,
    Complex.multipleGamma_eq_exp_integral_of_neg hr_neg hsr]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
  rw [splitTorus_integrand_factor r s hu]

/-- Variant of `schemeAbsZeta_splitTorus_eq_exp_integral` with `(Real.log u : ℂ) ^ (-1 : ℂ)` in
place of `(Real.log u : ℂ)⁻¹` for `0 < r` and `(r : ℝ) < s.re`. -/
theorem schemeAbsZeta_splitTorus_eq_exp_integral_cpow_neg_one {r : ℕ} (hr : 0 < r) {s : ℂ}
    (hs : (r : ℝ) < s.re) :
    schemeAbsZeta (SplitTorus r) s =
      Complex.exp
        (∫ u : ℝ in Ioi 1,
          countingFunction (SplitTorus r) u * (u : ℂ) ^ (-s - 1) *
            (Real.log u : ℂ) ^ (-1 : ℂ)) := by
  rw [schemeAbsZeta_splitTorus_eq_exp_integral hr hs]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [Complex.cpow_neg_one]

/-- Counterexample at `r = 1`, `s = 2` (`0 < r`, `1 < s.re`, `∀ j ≤ 1, (2 : ℂ) ≠ j`) showing
that `\zeta_{\mathbb{G}_{\mathrm{m}}}(2) = 2`, which differs from the product over `1 ≤ j ≤ r`
when the `j = 0` factor is omitted. -/
theorem schemeAbsZeta_splitTorus_ne_prod_Icc_one :
    schemeAbsZeta (SplitTorus 1) 2 = 2 ∧
      schemeAbsZeta (SplitTorus 1) 2 ≠
        ∏ j ∈ Finset.Icc (1 : ℕ) 1,
          ((2 : ℂ) - (j : ℂ)) ^
            ((Int.negOnePow ((1 : ℤ) - (j : ℤ) - 1) : ℤ) * ((1 : ℕ).choose j : ℤ)) := by
  have hs : ∀ j : ℕ, j ≤ 1 → (2 : ℂ) ≠ (j : ℂ) := by
    intro j hj
    interval_cases j <;> norm_num
  have hval : schemeAbsZeta (SplitTorus 1) 2 = 2 := by
    rw [schemeAbsZeta_splitTorus_eq_prod_neg_one_pow hs, Finset.prod_range_succ,
      Finset.prod_range_one]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, Finset.Icc_self, Finset.prod_singleton]
  simp only [Nat.cast_one, Nat.choose_self, mul_one,
    show (1 : ℤ) - 1 - 1 = -((1 : ℕ) : ℤ) by norm_num, Int.negOnePow_neg]
  norm_num

/-! ### 3. Functional equation duality with negative-order multiple sine functions -/

private lemma sub_ne_natCast_of_ne_natCast {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    ∀ j ≤ r, (r : ℂ) - s ≠ (j : ℂ) := by
  intro j hj hEq
  have hs_eq : s = ((r - j : ℕ) : ℂ) := by
    rw [Nat.cast_sub hj]
    linear_combination -hEq
  exact hs (r - j) (Nat.sub_le r j) hs_eq

/-- Nonvanishing of `schemeAbsZeta (SplitTorus r) s` for `s : ℂ` avoiding `{0, 1, …, r}`. -/
theorem schemeAbsZeta_splitTorus_ne_zero {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsZeta (SplitTorus r) s ≠ 0 := by
  rw [schemeAbsZeta_splitTorus_eq_multipleGamma hs]
  exact Complex.multipleGamma_ne_zero_of_neg_natCast (add_natCast_ne_zero_of_ne_natCast hs)

/-- Nonvanishing of the reflected value `schemeAbsZeta (SplitTorus r) (r - s)` whenever `s`
avoids `{0, 1, …, r}`. -/
theorem schemeAbsZeta_splitTorus_sub_ne_zero {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsZeta (SplitTorus r) ((r : ℂ) - s) ≠ 0 :=
  schemeAbsZeta_splitTorus_ne_zero (sub_ne_natCast_of_ne_natCast hs)

/-- Ratio identity relating the reflection quotient of `schemeAbsZeta (SplitTorus r)` to the
reciprocal negative-order multiple sine function `S_{-r}(s - r)⁻¹` for `s` avoiding
`{0, 1, …, r}`. -/
theorem schemeAbsZeta_splitTorus_div_eq_inv_multipleSine {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsZeta (SplitTorus r) s /
        (schemeAbsZeta (SplitTorus r) ((r : ℂ) - s)) ^ ((-1 : ℤ) ^ r) =
      (Complex.multipleSine (-(r : ℤ)) (s - (r : ℂ)))⁻¹ := by
  rw [schemeAbsZeta_splitTorus_eq_multipleGamma hs,
    schemeAbsZeta_splitTorus_eq_multipleGamma (sub_ne_natCast_of_ne_natCast hs),
    Complex.multipleSine_def, Int.cast_neg, Int.cast_natCast, Int.cast_neg, Int.cast_natCast,
    Int.negOnePow_neg, Int.coe_negOnePow_natCast,
    show -(r : ℂ) - (s - (r : ℂ)) = (r : ℂ) - s - (r : ℂ) by ring,
    mul_inv, inv_inv, ← div_eq_mul_inv]

/-- Pointwise equivalence between the reflection functional equation of
`schemeAbsZeta (SplitTorus r)` at `s` and the simplicity identity `S_{-r}(s - r) = 1` for `s`
avoiding `{0, 1, …, r}`. -/
theorem schemeAbsZeta_splitTorus_funcEq_iff_multipleSine_eq_one {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsZeta (SplitTorus r) s =
        (schemeAbsZeta (SplitTorus r) ((r : ℂ) - s)) ^ ((-1 : ℤ) ^ r) ↔
      Complex.multipleSine (-(r : ℤ)) (s - (r : ℂ)) = 1 := by
  have hpow_ne : (schemeAbsZeta (SplitTorus r) ((r : ℂ) - s)) ^ ((-1 : ℤ) ^ r) ≠ 0 :=
    zpow_ne_zero _ (schemeAbsZeta_splitTorus_sub_ne_zero hs)
  rw [← div_eq_one_iff_eq hpow_ne, schemeAbsZeta_splitTorus_div_eq_inv_multipleSine hs, inv_eq_one]

/-- Global equivalence between the reflection functional equation of
`schemeAbsZeta (SplitTorus r)` on `ℂ \ {0, 1, …, r}` and the identity `S_{-r}(x) = 1` on
`ℂ \ {-n | n ≤ r}`. -/
theorem forall_schemeAbsZeta_splitTorus_funcEq_iff_forall_multipleSine_eq_one (r : ℕ) :
    (∀ s : ℂ, (∀ j ≤ r, s ≠ (j : ℂ)) →
        schemeAbsZeta (SplitTorus r) s =
          (schemeAbsZeta (SplitTorus r) ((r : ℂ) - s)) ^ ((-1 : ℤ) ^ r)) ↔
      (∀ x : ℂ, (∀ n ≤ r, x + (n : ℂ) ≠ 0) →
        Complex.multipleSine (-(r : ℤ)) x = 1) := by
  refine ⟨fun hFE x hx ↦ ?_, fun hSine s hs ↦ ?_⟩
  · have hs : ∀ j ≤ r, x + (r : ℂ) ≠ (j : ℂ) := by
      intro j hj hEq
      have hzero : x + ((r - j : ℕ) : ℂ) = 0 := by
        rw [Nat.cast_sub hj]
        linear_combination hEq
      exact hx (r - j) (Nat.sub_le r j) hzero
    simpa [add_sub_cancel_right] using
      (schemeAbsZeta_splitTorus_funcEq_iff_multipleSine_eq_one hs).mp (hFE (x + (r : ℂ)) hs)
  · exact (schemeAbsZeta_splitTorus_funcEq_iff_multipleSine_eq_one hs).mpr
      (hSine (s - (r : ℂ)) (add_natCast_ne_zero_of_ne_natCast hs))

/-- Reflection functional equation for the absolute zeta function of a positive-rank split torus
`SplitTorus r` (`0 < r`): for every `s : ℂ` avoiding `{0, 1, …, r}`,
$\zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(s) =
\zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(r - s)^{(-1)^r}$. -/
theorem schemeAbsZeta_splitTorus_funcEq {r : ℕ} (hr : 0 < r) {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    schemeAbsZeta (SplitTorus r) s =
      (schemeAbsZeta (SplitTorus r) ((r : ℂ) - s)) ^ ((-1 : ℤ) ^ r) := by
  have hr_neg : -(r : ℤ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hr)
  exact (forall_schemeAbsZeta_splitTorus_funcEq_iff_forall_multipleSine_eq_one r).mpr
    (fun x hx ↦ Complex.multipleSine_of_neg_int (x := x) hr_neg (by simpa using hx)) s hs

/-- At rank `r = 0`, `schemeAbsZeta (SplitTorus 0) s = s⁻¹` does not satisfy the positive-rank
reflection equation for any `s ≠ 0` (reflecting `S_0(s) = -1 ≠ 1`). -/
theorem schemeAbsZeta_splitTorus_zero_ne_funcEq {s : ℂ} (hs : s ≠ 0) :
    schemeAbsZeta (SplitTorus 0) s = s⁻¹ ∧
      schemeAbsZeta (SplitTorus 0) s ≠
        (schemeAbsZeta (SplitTorus 0) ((0 : ℂ) - s)) ^ ((-1 : ℤ) ^ 0) := by
  have hs0 : ∀ j : ℕ, j ≤ 0 → s ≠ (j : ℂ) := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simpa using hs
  have hval : schemeAbsZeta (SplitTorus 0) s = s⁻¹ := by
    rw [schemeAbsZeta_splitTorus_eq_prod_neg_one_pow hs0, Finset.prod_range_one]
    simp
  refine ⟨hval, fun hEq ↦ ?_⟩
  have hs1 := (schemeAbsZeta_splitTorus_funcEq_iff_multipleSine_eq_one hs0).mp (by simpa using hEq)
  simp only [Nat.cast_zero, neg_zero, sub_zero] at hs1
  rw [Complex.multipleSine_zero hs] at hs1
  norm_num at hs1

/-! ### 4. Concrete rank-`3` benchmark evaluation -/

/-- Joint benchmark at rank `r = 3` and `s = 5` (`3 < s.re`) evaluating
`schemeAbsZeta (SplitTorus 3) 5 = 135 / 128`, `Complex.multipleGamma (-3) 2 = 135 / 128`,
`(kurokawaTensorPow (fun z ↦ 1 - 1 / z) 3 5)⁻¹ = 135 / 128`,
`schemeAbsZeta (SplitTorus 3) (-2) = 128 / 135`, and the reflection functional equation
`schemeAbsZeta (SplitTorus 3) 5 = (schemeAbsZeta (SplitTorus 3) (3 - 5)) ^ ((-1 : ℤ) ^ 3)`. -/
theorem schemeAbsZeta_splitTorus_three_five :
    schemeAbsZeta (SplitTorus 3) 5 = 135 / 128 ∧
      Complex.multipleGamma (-3) 2 = 135 / 128 ∧
      (kurokawaTensorPow (fun z : ℂ ↦ 1 - 1 / z) 3 5)⁻¹ = 135 / 128 ∧
      schemeAbsZeta (SplitTorus 3) (-2) = 128 / 135 ∧
      schemeAbsZeta (SplitTorus 3) 5 =
        (schemeAbsZeta (SplitTorus 3) ((3 : ℂ) - 5)) ^ ((-1 : ℤ) ^ 3) := by
  have hs5 : ∀ j : ℕ, j ≤ 3 → (5 : ℂ) ≠ (j : ℂ) := by
    intro j hj
    interval_cases j <;> norm_num
  have hsm2 : ∀ j : ℕ, j ≤ 3 → (-2 : ℂ) ≠ (j : ℂ) := by
    intro j hj
    interval_cases j <;> norm_num
  have hval5 : schemeAbsZeta (SplitTorus 3) 5 = 135 / 128 := by
    rw [schemeAbsZeta_splitTorus_eq_prod_neg_one_pow hs5, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have hgamma : Complex.multipleGamma (-3) 2 = 135 / 128 := by
    have heq := schemeAbsZeta_splitTorus_eq_multipleGamma hs5
    norm_num at heq
    exact heq.symm.trans hval5
  have hkur : (kurokawaTensorPow (fun z : ℂ ↦ 1 - 1 / z) 3 5)⁻¹ = 135 / 128 :=
    (schemeAbsZeta_splitTorus_eq_inv_kurokawaTensorPow hs5).symm.trans hval5
  have hvalm2 : schemeAbsZeta (SplitTorus 3) (-2) = 128 / 135 := by
    rw [schemeAbsZeta_splitTorus_eq_prod_neg_one_pow hsm2, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  exact ⟨hval5, hgamma, hkur, hvalm2, schemeAbsZeta_splitTorus_funcEq (by norm_num) hs5⟩

/-! ### 5. Infinite-sum multiple-Hurwitz kernel instantiations -/

private lemma hasRhpContinuation_absHurwitzIntegral_multipleHurwitzKernel {r : ℝ} {w s : ℂ}
    (hs : 0 < s.re) (hw : r < w.re) :
    Complex.HasRhpContinuation
      (fun w' ↦ absHurwitzIntegral (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w' s) w
      (Complex.multipleHurwitzZeta r w s) := by
  have hs_ne : ∀ n : ℕ, s + (n : ℂ) ≠ 0 := fun n hzero ↦ by
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont := Complex.hasRhpContinuation_multipleHurwitzSeries_of_re_pos r hs hw
  rw [← Complex.multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero hs hw] at hcont
  refine hcont.congr_re_gt (M := max r 0) fun w' hw' ↦ ?_
  have hwr' : r < w'.re := (le_max_left r 0).trans_lt hw'
  rw [← Complex.multipleHurwitzZeta_eq_multipleHurwitzSeries hwr' hs_ne,
    Complex.multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_one hs hwr', absHurwitzIntegral_def]

/-- On the convergence half-planes `0 < s.re` and `r < w.re`, the intermediate `w`-continuation
`absHurwitzW` of the infinite-sum binomial kernel `u ↦ ((1 - u⁻¹) ^ (-r) : ℂ)` equals
`Complex.multipleHurwitzZeta r w s`. -/
theorem absHurwitzW_multipleHurwitzKernel {r : ℝ} {w s : ℂ} (hs : 0 < s.re) (hw : r < w.re) :
    absHurwitzW (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w s =
      Complex.multipleHurwitzZeta r w s := by
  rw [absHurwitzW_def]
  exact (hasRhpContinuation_absHurwitzIntegral_multipleHurwitzKernel hs hw).rhpContinuation_eq

private lemma analyticOnNhd_integral_multipleHurwitz_Ioi_zero_right {r : ℝ} {w : ℂ}
    (hw : r < w.re) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) * (t : ℂ) ^ (w - 1))
      {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) hopen
  have hz₀_pos : 0 < z₀.re := hz₀
  have hw1 : r < (w + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  let z_half : ℂ := ((z₀.re / 2 : ℝ) : ℂ)
  have hz_half : 0 < z_half.re := by
    simp only [z_half, Complex.ofReal_re]
    exact half_pos hz₀_pos
  let S : Set ℂ := {z : ℂ | z₀.re / 2 < z.re}
  have hS_nhds : S ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz₀_pos)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℂ → ℝ → ℂ := fun z t ↦
    (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) * (t : ℂ) ^ (w - 1)
  let K' : ℂ → ℝ → ℂ := fun z t ↦
    -((((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) *
      (t : ℂ) ^ ((w + 1) - 1))
  let bound : ℝ → ℝ := fun t ↦
    ‖(((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z_half * (t : ℂ)) *
      (t : ℂ) ^ ((w + 1) - 1)‖
  have hK_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (K z) μ := by
    filter_upwards [hS_nhds] with z (hz : z₀.re / 2 < z.re)
    exact (Complex.integrableOn_multipleHurwitz_Ioi_zero
      ((half_pos hz₀_pos).trans hz) hw).aestronglyMeasurable
  have hK_int : Integrable (K z₀) μ :=
    Complex.integrableOn_multipleHurwitz_Ioi_zero hz₀_pos hw
  have hK'_meas : AEStronglyMeasurable (K' z₀) μ :=
    (Complex.integrableOn_multipleHurwitz_Ioi_zero hz₀_pos hw1).neg.aestronglyMeasurable
  have hbound_int : Integrable bound μ :=
    (Complex.integrableOn_multipleHurwitz_Ioi_zero hz_half hw1).norm
  have hderiv_le : ∀ᵐ t ∂μ, ∀ z ∈ S, ‖K' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z
      (hz : z₀.re / 2 < z.re)
    dsimp only [K', bound]
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Real.exp_le_exp.mpr ?_
    have hre₁ : (-z * (t : ℂ)).re = -(z.re * t) := by simp
    have hre₂ : (-z_half * (t : ℂ)).re = -(z₀.re / 2 * t) := by simp [z_half]
    rw [hre₁, hre₂]
    nlinarith
  have hderiv : ∀ᵐ t ∂μ, ∀ z ∈ S, HasDerivAt (fun z : ℂ ↦ K z t) (K' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z _
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hlin : HasDerivAt (fun y : ℂ ↦ -y * (t : ℂ)) (-(t : ℂ)) z :=
      (((hasDerivAt_id z).neg).mul_const (t : ℂ)).congr_deriv (by ring)
    have hd := (hlin.cexp.const_mul (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ)).mul_const
      ((t : ℂ) ^ (w - 1))
    refine hd.congr_deriv ?_
    dsimp only [K']
    have hpow : (t : ℂ) * (t : ℂ) ^ (w - 1) = (t : ℂ) ^ ((w + 1) - 1) := by
      nth_rw 1 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht_ne]
      congr 1
      ring
    linear_combination
      -((((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) * hpow
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K') hS_nhds
    hK_meas hK_int hK'_meas hderiv_le hbound_int
    hderiv).2.differentiableAt.differentiableWithinAt

private lemma analyticOnNhd_absHurwitzW_multipleHurwitzKernel {r : ℝ} {w : ℂ} (hw : r < w.re) :
    AnalyticOnNhd ℂ
      (fun s' : ℂ ↦ absHurwitzW (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w s')
      {s' : ℂ | 0 < s'.re} := by
  have hopen : IsOpen {s' : ℂ | 0 < s'.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ((analyticOnNhd_const (v := (Complex.Gamma w)⁻¹)).mul
    (analyticOnNhd_integral_multipleHurwitz_Ioi_zero_right hw)).congr hopen fun s' hs' ↦ ?_
  rw [absHurwitzW_multipleHurwitzKernel hs' hw,
    Complex.multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero hs' hw]

private lemma hasRhpContinuation_absHurwitzW_multipleHurwitzKernel {r : ℝ} {w s : ℂ}
    (hs : 0 < s.re) (hw : r < w.re) :
    Complex.HasRhpContinuation
      (fun s' ↦ absHurwitzW (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w s') s
      (Complex.multipleHurwitzZeta r w s) := by
  have hanal : AnalyticOnNhd ℂ
      (fun s' : ℂ ↦ absHurwitzW (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w s')
      ({s' : ℂ | 0 < s'.re} \ ∅) := by
    simpa using analyticOnNhd_absHurwitzW_multipleHurwitzKernel hw
  have hcont := Complex.hasRhpContinuation_of_analyticOnNhd (M := 0)
    (Complex.isRightwardDomain_re_gt 0) finite_empty hanal (fun _ _ ↦ rfl) ⟨hs, notMem_empty s⟩
  rwa [absHurwitzW_multipleHurwitzKernel hs hw] at hcont

/-- For every `r : ℝ`, `0 < s.re`, and `r < w.re`, the infinite-sum binomial kernel
`u ↦ ((1 - u⁻¹) ^ (-r) : ℂ)` satisfies `HasAbsHurwitzAt` at `(w, s)` (including non-integer
orders `r ∉ -ℕ` where `ζ_r(w; s)` is not entire in `w`). -/
theorem hasAbsHurwitzAt_multipleHurwitzKernel {r : ℝ} {w s : ℂ} (hs : 0 < s.re) (hw : r < w.re) :
    HasAbsHurwitzAt (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w s := by
  rw [hasAbsHurwitzAt_def]
  exact ⟨⟨0, fun s' hs' ↦
    ⟨⟨r, fun w' hw' ↦ Complex.integrableOn_multipleHurwitz_Ioi_one hs' hw'⟩,
      Complex.multipleHurwitzZeta r w s',
      hasRhpContinuation_absHurwitzIntegral_multipleHurwitzKernel hs' hw⟩⟩,
    Complex.multipleHurwitzZeta r w s,
    hasRhpContinuation_absHurwitzW_multipleHurwitzKernel hs hw⟩

/-- On the half-planes `0 < s.re` and `r < w.re`, the absolute Hurwitz zeta function of the
infinite-sum binomial kernel `u ↦ ((1 - u⁻¹) ^ (-r) : ℂ)` equals
`Complex.multipleHurwitzZeta r w s`. -/
theorem absHurwitzZeta_multipleHurwitzKernel {r : ℝ} {w s : ℂ} (hs : 0 < s.re) (hw : r < w.re) :
    absHurwitzZeta (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w s =
      Complex.multipleHurwitzZeta r w s := by
  rw [absHurwitzZeta_def]
  exact (hasRhpContinuation_absHurwitzW_multipleHurwitzKernel hs hw).rhpContinuation_eq

private lemma hasRhpContinuation_absZeta_multipleHurwitzKernel {r : ℝ} (hr : r < 0) {s : ℂ}
    (hs : 0 < s.re) :
    Complex.HasRhpContinuation
      (fun s' ↦ Complex.exp (deriv
        (fun w ↦ absHurwitzZeta (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w s') 0))
      s (Complex.multipleGamma r s) := by
  have hr0 : r < (0 : ℂ).re := by simpa using hr
  let F0 : ℂ → ℂ := fun z ↦ ∫ t : ℝ in Ioi 0,
    (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) * (t : ℂ) ^ ((0 : ℂ) - 1)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF0_anal : AnalyticOnNhd ℂ F0 {z : ℂ | 0 < z.re} :=
    analyticOnNhd_integral_multipleHurwitz_Ioi_zero_right hr0
  have hG_anal : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (F0 z)) ({z : ℂ | 0 < z.re} \ ∅) := by
    have hexp : DifferentiableOn ℂ (fun z ↦ Complex.exp (F0 z)) {z : ℂ | 0 < z.re} :=
      Complex.differentiable_exp.comp_differentiableOn hF0_anal.differentiableOn
    simpa using hexp.analyticOnNhd hopen
  have heq : ∀ s' : ℂ, 0 < s'.re → Complex.exp (F0 s') =
      Complex.exp (deriv
        (fun w ↦ absHurwitzZeta (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w s') 0) := by
    intro s' hs'
    congr 1
    have hnhds : {w : ℂ | r < w.re} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr0
    have hev : (fun w ↦ absHurwitzZeta (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) w s') =ᶠ[𝓝 0]
        fun w ↦ (Complex.Gamma w)⁻¹ * ∫ t : ℝ in Ioi 0,
          (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-s' * (t : ℂ)) *
            (t : ℂ) ^ (w - 1) := by
      filter_upwards [hnhds] with w hw
      rw [absHurwitzZeta_multipleHurwitzKernel hs' hw,
        Complex.multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero hs' hw]
    have hcont_at : ContinuousAt
        (fun w : ℂ ↦ ∫ t : ℝ in Ioi 0,
          (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-s' * (t : ℂ)) *
            (t : ℂ) ^ (w - 1)) 0 :=
      (Complex.analyticOnNhd_integral_multipleHurwitz_Ioi_zero r hs' 0 hr0).continuousAt
    exact ((Complex.hasDerivAt_inv_Gamma_mul_zero hcont_at).congr_of_eventuallyEq hev).deriv.symm
  have hval : Complex.exp (F0 s) = Complex.multipleGamma r s := by
    rw [Complex.multipleGamma_eq_exp_integral_Ioi_zero_of_neg hr hs]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [zero_sub, Complex.cpow_neg_one]
  have hcont := Complex.hasRhpContinuation_of_analyticOnNhd (M := 0)
    (Complex.isRightwardDomain_re_gt 0) finite_empty hG_anal heq ⟨hs, notMem_empty s⟩
  rwa [hval] at hcont

/-- For every negative real order `r < 0` and `s : ℂ` with `0 < s.re`, the infinite-sum binomial
kernel `u ↦ ((1 - u⁻¹) ^ (-r) : ℂ)` satisfies `HasAbsZetaAt` at `s`, witnessed on the open
neighborhood `V = {w' : ℂ | r < w'.re}` of `w = 0`. -/
theorem hasAbsZetaAt_multipleHurwitzKernel {r : ℝ} (hr : r < 0) {s : ℂ} (hs : 0 < s.re) :
    HasAbsZetaAt (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) s := by
  rw [hasAbsZetaAt_def]
  refine ⟨⟨0, {w' : ℂ | r < w'.re}, isOpen_lt continuous_const Complex.continuous_re,
    by simpa using hr,
    fun s' hs' ↦ ⟨r, fun w' hw' ↦ Complex.integrableOn_multipleHurwitz_Ioi_one hs' hw'⟩,
    fun w' hw' ↦ ⟨fun s' hs' ↦ ⟨Complex.multipleHurwitzZeta r w' s',
      hasRhpContinuation_absHurwitzIntegral_multipleHurwitzKernel hs' hw'⟩,
      analyticOnNhd_absHurwitzW_multipleHurwitzKernel hw'⟩⟩,
    Complex.multipleGamma r s, hasRhpContinuation_absZeta_multipleHurwitzKernel hr hs⟩

/-- For every negative real order `r < 0` and `s : ℂ` with `0 < s.re`, the absolute zeta function
of the infinite-sum binomial kernel `u ↦ ((1 - u⁻¹) ^ (-r) : ℂ)` equals
`Complex.multipleGamma r s`. -/
theorem absZeta_multipleHurwitzKernel {r : ℝ} (hr : r < 0) {s : ℂ} (hs : 0 < s.re) :
    absZeta (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) s = Complex.multipleGamma r s := by
  rw [absZeta_def]
  exact (hasRhpContinuation_absZeta_multipleHurwitzKernel hr hs).rhpContinuation_eq

/-- Direct-sum multiplicativity for `countingFunction SpecF1` and the non-integer order `r = -1 / 2`
infinite-sum kernel `u ↦ ((1 - u⁻¹) ^ (-(-1 / 2 : ℝ)) : ℂ)` (whose Hurwitz continuation has a
singularity at `w = -1 / 2` and is not entire on `Set.univ`) across `0 < s.re`. -/
theorem absZeta_countingDirectSum_specF1_neg_half {s : ℂ} (hs : 0 < s.re) :
    absZeta (countingDirectSum (countingFunction SpecF1)
      (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-(-1 / 2 : ℝ)) : ℝ) : ℂ))) s =
      (1 / s) * Complex.multipleGamma (-1 / 2) s := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hne₁ : ∀ α ∈ (Finsupp.single (0 : ℂ) (1 : ℤ)).support, s ≠ α := fun α hα ↦ by
    rw [Finsupp.support_single 0 one_ne_zero, Finset.mem_singleton] at hα
    exact hα ▸ hs_ne
  have h₁ : HasAbsZetaAt (countingFunction SpecF1) s :=
    (hasAbsZetaAt_evalIntExpPoly _ hne₁).congr_eqOn fun _ _ ↦ by simp [countingFunction_specF1]
  have h₂ : HasAbsZetaAt (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-(-1 / 2 : ℝ)) : ℝ) : ℂ)) s :=
    hasAbsZetaAt_multipleHurwitzKernel (by norm_num) hs
  rw [absZeta_countingDirectSum h₁ h₂, ← schemeAbsZeta_def, schemeAbsZeta_specF1 hs_ne,
    absZeta_multipleHurwitzKernel (by norm_num) hs]

end Papers.arxiv_1304_2472

end
