module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, and
   Mark C. Wilson, "Congruence successions in compositions", arXiv:1307.7390 (v1),
   https://arxiv.org/abs/1307.7390. Original paper copyright (c) 2013 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1307_7390.DominantRoot
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Dominant Simple-Pole Asymptotics and Section 4 Bounds (`arXiv:1307.7390v1`)

Unique dominant singularity, simple-pole singularity transfer, first-order asymptotics for
`noMCongrCount m` (`m ≥ 1`) and `parityAltCount` (`m = 2`), verified interval bounds, and
disproofs / clarifications for Section 4 statement discrepancies in Mansour, Shattuck, and Wilson
(`arXiv:1307.7390v1`).

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-1307.7390»`:

- **Unique dominant simple pole (`m ≥ 2`)**: `denomPoly_eq_zero_of_norm_le`,
  `denomPolyReal_derivative_eval_rho`, `denomPoly_derivative_eval_rho_ne_zero`, and
  `exists_radius_gt_rho_denomPoly_ne_zero`.
- **First-order coefficient asymptotics (`m ≥ 1` and `m = 2`)**: `noMCongrCount_isEquivalent`,
  `parityAltSeries_mul_denomPolyReal_two`, `parityAltCount_isEquivalent`,
  `parityAltCount_isEquivalent_HReal`, `inv_rho_two_bounds`, and `asympConst_two_bounds`.
- **Analytic tail bounds and Section 4 discrepancy witnesses**: `carlitz_tail_bound`,
  `one_sub_pow_sub_pow_pos`, `exists_norm_denomFactor_two_gt`,
  `exists_norm_denomFactor_three_a_two_gt_a_one`, `denomFactorReal_two_one_sign_ne`,
  `parityAltSeries_mul_denomPolyReal_two_ne_plus`, `denomPolyTwoBivar`,
  `denomPolyTwoBivar_def`, `denomPolyTwoBivar_singular_locus_iff`, and
  `denomPolyTwoBivar_singular_locus`.

## Source correspondence

Formalizes lines 387–436 of Section 4 in `arXiv:1307.7390v1`
(`main.tex`):
- Lines 387–395: `carlitz_tail_bound`, `one_sub_pow_sub_pow_pos`.
- Lines 399–405: `denomPoly_eq_zero_of_norm_le`, `denomPoly_derivative_eval_rho_ne_zero`,
  `noMCongrCount_isEquivalent`.
- Lines 407–413 (Theorem 9): `parityAltCount_isEquivalent`,
  `parityAltCount_isEquivalent_HReal`, `inv_rho_two_bounds`, `asympConst_two_bounds`.
- Lines 422–435: `denomPolyTwoBivar`, `denomPolyTwoBivar_singular_locus_iff`,
  `denomPolyTwoBivar_singular_locus`.

## Formalization notes

- Lines 317–321 state that on `|x| = r`, `|1 + x^a - x^m|` is maximized when `x^a - x^m` is
  positive real (at `a = 1`) and minimized when negative real (at `a = 1`);
  `exists_norm_denomFactor_two_gt` (`m = 2, r = 1/2`) and
  `exists_norm_denomFactor_three_a_two_gt_a_one` (`m = 3, r = 7/10`) refute both statements.
- Line 387 prints `1 - x^a + x^m` instead of `1 + x^a - x^m` (`denomFactorReal_two_one_sign_ne`).
- Line 407 prints the numerator of `F_2(x, 1, 0)` as `1 + x + x^2` instead of `1 + x - x^2`
  (`parityAltSeries_mul_denomPolyReal_two_ne_plus`).
- Line 422 prints `+ x^2 y / (...)` instead of `- x^2 y / (...)` before expanding `F_2(x, y, q)`
  (`denomPolyTwoBivar_sign_mismatch`).
- Lines 427–435 state that `H_x, H_y, H_q` never vanish simultaneously on `H_m = 0`; for `m = 2`,
  `denomPolyTwoBivar_singular_locus_iff` shows their complete simultaneous vanishing locus in `ℂ³`
  is `{(1, 0, q), (-1, 0, q) : q ∈ ℂ}` (with `(1, 0, q)` isolated in
  `denomPolyTwoBivar_singular_locus`).
-/

public section

open Filter Asymptotics
open scoped Finset Nat PowerSeries Topology

namespace Papers.arxiv_1307_7390

open Composition

/-! ### Dominant simple zero of `denomPoly m` for `m ≥ 2` -/

private lemma det_updateRow_sub {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (j : α) (u v : α → R) :
    (M.updateRow j (u - v)).det = (M.updateRow j u).det - (M.updateRow j v).det := by
  rw [sub_eq_add_neg, show -v = (-1 : R) • v by ext; simp,
    Matrix.det_updateRow_add, Matrix.det_updateRow_smul]; ring

private lemma det_diagonal_sub_mulVec_helper {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (D u v : α → R) (k : α) :
    (Matrix.of fun i j ↦ if i = k then u k * v j else if i = j then D i else 0).det =
      u k * v k * ∏ b ∈ Finset.univ.erase k, D b := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm α)]
  · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, Matrix.of_apply, one_smul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun b hb ↦ by
      rw [ite_eq_right (Finset.mem_erase.mp hb).1]; simp only [ite_true]
  · intro σ _ hσ1
    have hex : ∃ m : α, m ≠ k ∧ σ m ≠ m := by
      by_contra h; push Not at h
      apply hσ1; ext j
      by_cases hjk : j = k
      · subst hjk; by_contra hsk
        exact hsk (σ.injective (h (σ j) hsk))
      · exact h j hjk
    obtain ⟨m, hmk, hsm⟩ := hex
    let i := σ⁻¹ m
    have hsi : σ i = m := Equiv.apply_symm_apply σ m
    have hne_i : σ i ≠ i := by
      intro heq
      have hm1 : i = m := heq.symm.trans hsi
      rw [hm1] at hsi
      exact hsm hsi
    have hzero : (if σ i = k then u k * v i else if σ i = i then D (σ i) else 0) = 0 := by
      rw [ite_eq_right (hsi ▸ hmk), ite_eq_right hne_i]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hzero), smul_zero]
  · intro h1; exact absurd (Finset.mem_univ _) h1

private lemma det_updateRow_mul_col_zero {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) {i k : α} (hik : k ≠ i) (c₁ c₂ : R) (v : α → R) (hk : M k = c₁ • v) :
    (M.updateRow i (c₂ • v)).det = 0 := by
  have h1 : (M.updateRow i (c₂ • v)).updateRow k (c₁ • v) = M.updateRow i (c₂ • v) := by
    ext x j; by_cases hxk : x = k
    · subst hxk; simp [hk, hik]
    · simp [hxk]
  have h2 : (M.updateRow i (c₂ • v)).updateRow k v =
      ((M.updateRow i v).updateRow k v).updateRow i (c₂ • v) := by
    ext x j; by_cases hxk : x = k <;> by_cases hxi : x = i <;> simp [hxk, hxi, hik, hik.symm]
  rw [← h1, Matrix.det_updateRow_smul, h2, Matrix.det_updateRow_smul,
    Matrix.det_zero_of_row_eq hik (by simp [hik]), mul_zero, mul_zero]

private lemma det_diagonal_sub_outer {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (D u v : α → R) :
    (Matrix.of fun i j ↦ (if i = j then D i else 0) - u i * v j).det =
      ∏ a : α, D a - ∑ a : α, u a * v a * ∏ b ∈ Finset.univ.erase a, D b := by
  have haux : ∀ s : Finset α,
      (Matrix.of fun i j ↦
        if i ∈ s then (if i = j then D i else 0) - u i * v j
        else if i = j then D i else 0).det =
        ∏ a : α, D a - ∑ a ∈ s, u a * v a * ∏ b ∈ Finset.univ.erase a, D b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty, sub_zero]
      rw [show (Matrix.of fun i j ↦ if i = j then D i else (0 : R)) = Matrix.diagonal D from
        Matrix.ext fun i j ↦ by simp [Matrix.diagonal_apply], Matrix.det_diagonal]
    | @insert k s hk ih =>
      let A : Matrix α α R := Matrix.of fun i j ↦
        if i ∈ s then (if i = j then D i else 0) - u i * v j else if i = j then D i else 0
      have hA_eq : (Matrix.of fun i j ↦
          if i ∈ insert k s then (if i = j then D i else 0) - u i * v j
          else if i = j then D i else 0) =
          A.updateRow k ((fun j ↦ if k = j then D k else 0) - fun j ↦ u k * v j) :=
        Matrix.ext fun i j ↦ by by_cases hik : i = k <;> simp [A, hik]
      have hA_k : A.updateRow k (fun j ↦ if k = j then D k else 0) = A :=
        Matrix.ext fun i j ↦ by by_cases hik : i = k <;> simp [A, hik, hk]
      rw [hA_eq, det_updateRow_sub, hA_k, ih]
      have hC_step : ∀ t : Finset α, k ∉ t →
          (Matrix.of fun i j ↦ if i = k then u k * v j
            else if i ∈ t then (if i = j then D i else 0) - u i * v j
            else if i = j then D i else 0).det =
          (Matrix.of fun i j ↦
            if i = k then u k * v j else if i = j then D i else 0).det := by
        intro t hkt
        induction t using Finset.induction_on with
        | empty => simp
        | @insert i t' hit' iht' =>
          have hki : k ≠ i := fun h ↦ hkt (h ▸ Finset.mem_insert_self i t')
          let B : Matrix α α R := Matrix.of fun x j ↦
            if x = k then u k * v j
            else if x ∈ t' then (if x = j then D x else 0) - u x * v j
            else if x = j then D x else 0
          have hB1 : (Matrix.of fun x j ↦ if x = k then u k * v j
              else if x ∈ insert i t' then (if x = j then D x else 0) - u x * v j
              else if x = j then D x else 0) =
              B.updateRow i ((fun j ↦ if i = j then D i else 0) - fun j ↦ u i * v j) :=
            Matrix.ext fun x j ↦ by by_cases hxi : x = i <;> simp [B, hxi, hki.symm]
          have hB2 : B.updateRow i (fun j ↦ if i = j then D i else 0) = B :=
            Matrix.ext fun x j ↦ by by_cases hxi : x = i <;> simp [B, hxi, hki.symm, hit']
          have hBk : B k = u k • v := funext fun j ↦ by simp [B]
          have hsmul : (B.updateRow i fun j ↦ u i * v j) = B.updateRow i (u i • v) := rfl
          rw [hB1, det_updateRow_sub, hB2, hsmul,
            det_updateRow_mul_col_zero B hki (u k) (u i) v hBk, sub_zero,
            iht' fun h ↦ hkt (Finset.mem_insert_of_mem h)]
      have hC_eq : A.updateRow k (fun j ↦ u k * v j) =
          Matrix.of fun i j ↦ if i = k then u k * v j
            else if i ∈ s then (if i = j then D i else 0) - u i * v j
            else if i = j then D i else 0 :=
        Matrix.ext fun i j ↦ by by_cases hik : i = k <;> simp [A, hik]
      rw [hC_eq, hC_step s hk, det_diagonal_sub_mulVec_helper D u v k, Finset.sum_insert hk]; ring
  simpa using haux Finset.univ

private lemma denomPoly_eq_det (m : ℕ) (z : ℂ) :
    (denomPoly m).eval z =
      (Matrix.of fun i j : Fin m ↦
        if i = j then 1 - z ^ m else - z ^ (i.1 + 1)).det := by
  let D : Fin m → ℂ := fun i ↦ 1 + z ^ (i.1 + 1) - z ^ m
  let u : Fin m → ℂ := fun i ↦ z ^ (i.1 + 1)
  let v : Fin m → ℂ := fun _ ↦ 1
  have hmat : (Matrix.of fun i j : Fin m ↦ if i = j then 1 - z ^ m else - z ^ (i.1 + 1)) =
      Matrix.of fun i j : Fin m ↦ (if i = j then D i else 0) - u i * v j :=
    Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [D, u, v, hij]; ring
  rw [hmat, det_diagonal_sub_outer D u v]
  let e : Fin m ≃ Finset.Icc 1 m :=
    { toFun := fun i ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩⟩
      invFun := fun b ↦ ⟨b.1 - 1, by have := Finset.mem_Icc.mp b.2; omega⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun b ↦ by ext; have := Finset.mem_Icc.mp b.2; dsimp; omega }
  rw [denomPoly_def, Polynomial.eval_sub, numPoly_eval, ← Polynomial.coe_evalRingHom, map_sum]
  congr 1
  · rw [← Finset.prod_coe_sort (Finset.Icc 1 m)]
    exact (Fintype.prod_equiv e D (fun b ↦ 1 + z ^ b.1 - z ^ m) fun _ ↦ rfl).symm
  · rw [← Finset.sum_coe_sort (Finset.Icc 1 m)]
    refine (Fintype.sum_equiv e (fun a ↦ u a * v a * ∏ b ∈ Finset.univ.erase a, D b)
      (fun a ↦ (Polynomial.X ^ a.1 * ∏ b ∈ (Finset.Icc 1 m).erase a.1, denomFactor m b).eval z)
      fun a ↦ ?_).symm
    simp only [u, v, mul_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, denomFactor_eval, e, Equiv.coe_fn_mk]
    congr 1
    refine Finset.prod_bij (fun (b : Fin m) _ ↦ b.1 + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro b hb; rw [Finset.mem_erase] at hb ⊢
      exact ⟨fun h ↦ hb.1 (Fin.ext (by simp at h; omega)), Finset.mem_Icc.mpr ⟨by omega, b.isLt⟩⟩
    · intro b₁ _ b₂ _ h; exact Fin.ext (by omega)
    · intro b hb; rw [Finset.mem_erase, Finset.mem_Icc] at hb
      refine ⟨⟨b - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ hb.1 ?_, Finset.mem_univ _⟩,
        by dsimp; omega⟩
      have := congrArg Fin.val h; dsimp at this; omega

private lemma eq_ofReal_norm_of_norm_one_sub_eq {ζ : ℂ} (hζ1 : ‖ζ‖ ≤ 1)
    (heq : ‖1 - ζ‖ = 1 - ‖ζ‖) : ζ = (‖ζ‖ : ℂ) := by
  have h1 : 0 ≤ 1 - ‖ζ‖ := sub_nonneg.mpr hζ1
  have hsq : ‖1 - ζ‖ ^ 2 = (1 - ‖ζ‖) ^ 2 := by rw [heq]
  have hre : ‖1 - ζ‖ ^ 2 = (1 - ζ.re) ^ 2 + ζ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hn : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  exact Complex.ext (by rw [Complex.ofReal_re]; nlinarith)
    (by rw [Complex.ofReal_im]; nlinarith)

private lemma norm_add_eq_of_norm_sum_eq {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (hs : ‖∑ x ∈ s, f x‖ = ∑ x ∈ s, ‖f x‖) {x y : ι} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ‖f x + f y‖ = ‖f x‖ + ‖f y‖ := by
  classical
  have hsum_eq : ∑ z ∈ s, f z = f x + f y + ∑ z ∈ (s.erase x).erase y, f z := by
    rw [← Finset.add_sum_erase s f hx,
      ← Finset.add_sum_erase (s.erase x) f (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)]; ring
  have hnorm_eq : ∑ z ∈ s, ‖f z‖ = ‖f x‖ + ‖f y‖ + ∑ z ∈ (s.erase x).erase y, ‖f z‖ := by
    rw [← Finset.add_sum_erase s (fun z ↦ ‖f z‖) hx,
      ← Finset.add_sum_erase (s.erase x) (fun z ↦ ‖f z‖) (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)]
    ring
  have h1 : ‖∑ z ∈ s, f z‖ ≤ ‖f x + f y‖ + ∑ z ∈ (s.erase x).erase y, ‖f z‖ := by
    rw [hsum_eq]; exact (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
  linarith [norm_add_le (f x) (f y)]

private lemma unit_eq_of_norm_add_eq {ξ η : ℂ} (hξ : ξ ≠ 0) (hη : η ≠ 0)
    (heq : ‖ξ + η‖ = ‖ξ‖ + ‖η‖) : ξ / (‖ξ‖ : ℂ) = η / (‖η‖ : ℂ) := by
  let u : ℂ := ξ / (‖ξ‖ : ℂ); let v : ℂ := η / (‖η‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_pos_iff.mpr hξ).ne']
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_pos_iff.mpr hη).ne']
  have hsq_sum : ‖ξ + η‖ ^ 2 = (‖ξ‖ + ‖η‖) ^ 2 := by rw [heq]
  have hre : (ξ * starRingEnd ℂ η).re = ‖ξ‖ * ‖η‖ := by
    have h1 : ‖ξ + η‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * (ξ * starRingEnd ℂ η).re + ‖η‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    linarith
  have huv_re : (u * starRingEnd ℂ v).re = 1 := by
    have h1 : u * starRingEnd ℂ v = (ξ * starRingEnd ℂ η) / ((‖ξ‖ * ‖η‖ : ℝ) : ℂ) := by
      simp only [u, v, map_div₀, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [h1, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, hre]
    field_simp [(norm_pos_iff.mpr hξ).ne', (norm_pos_iff.mpr hη).ne']
  have huv_norm : ‖u * starRingEnd ℂ v‖ ^ 2 = 1 := by
    rw [norm_mul, Complex.norm_conj, hu_norm, hv_norm]; norm_num
  have huv_eq : u * starRingEnd ℂ v = 1 := by
    have hns : (u * starRingEnd ℂ v).re ^ 2 + (u * starRingEnd ℂ v).im ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at huv_norm; linarith
    exact Complex.ext (by simpa [Complex.one_re] using huv_re)
      (by rw [Complex.one_im]; nlinarith [huv_re])
  have hv_star : starRingEnd ℂ v * v = 1 := by
    have h1 : (starRingEnd ℂ v * v).re = ‖v‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
    rw [hv_norm, one_pow] at h1
    exact Complex.ext (by simpa [Complex.one_re] using h1)
      (by simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring)
  calc u = u * (starRingEnd ℂ v * v) := by rw [hv_star, mul_one]
    _ = (u * starRingEnd ℂ v) * v := by ring
    _ = v := by rw [huv_eq, one_mul]

/-- **Key dominant-singularity uniqueness theorem for all `m ≥ 2`**: if `‖z‖ ≤ rho m` and
`(denomPoly m).eval z = 0`, then `z = (rho m : ℂ)`. -/
theorem denomPoly_eq_zero_of_norm_le {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ‖z‖ ≤ rho m) (h0 : (denomPoly m).eval z = 0) : z = (rho m : ℂ) := by
  have hm1 : 1 ≤ m := by omega
  set r : ℝ := rho m
  have hr_pos : 0 < r := rho_pos hm1; have hr_lt : r < 1 := rho_lt_one hm
  have hz_ne : z ≠ 0 := fun hz0 ↦ by subst hz0; simp at h0
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (by rw [← denomPoly_eq_det m z, h0])
  have hw_eq : ∀ a : Fin m, (1 - z ^ m) * w a = z ^ (a.1 + 1) * ∑ b ∈ Finset.univ.erase a, w b := by
    intro a; have hrow := congrFun hMw a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply] at hrow
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), ite_eq_left rfl] at hrow
    have hrest : ∑ b ∈ Finset.univ.erase a, (if a = b then 1 - z ^ m else -z ^ (a.1 + 1)) * w b =
        - (z ^ (a.1 + 1) * ∑ b ∈ Finset.univ.erase a, w b) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hb).1.symm]; ring
    rw [hrest] at hrow; exact eq_of_sub_eq_zero hrow
  let u : Fin m → ℝ := fun a ↦ r ^ (a.1 + 1) / (1 + r ^ (a.1 + 1) - r ^ m)
  have hu_pos : ∀ a : Fin m, 0 < u a := fun a ↦ div_pos (by positivity) (by
    have hge := one_le_denomFactorReal_eval
      (Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt a.isLt⟩) hr_pos.le hr_lt.le
    rw [Nat.succ_eq_add_one] at hge
    linarith)
  have hu_sum : ∑ a : Fin m, u a = 1 := by
    have hH := HReal_rho hm1; rw [HReal_def, sub_eq_zero] at hH
    have hH' : ∑ a ∈ Finset.Icc 1 m, r ^ a / (1 + r ^ a - r ^ m) = 1 := hH.symm
    rw [← hH']
    refine Finset.sum_bij (fun a _ ↦ a.1 + 1)
      (fun a _ ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt a.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩,
        Finset.mem_univ _, by have hmem := Finset.mem_Icc.mp hk; change (k - 1) + 1 = k; omega⟩)
      fun _ _ ↦ rfl
  have hu_eq : ∀ a : Fin m, (1 - r ^ m) * u a = r ^ (a.1 + 1) * ∑ b ∈ Finset.univ.erase a, u b := by
    intro a
    have hden : 1 + r ^ (a.1 + 1) - r ^ m ≠ 0 := by
      have hge := one_le_denomFactorReal_eval
        (Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt a.isLt⟩) hr_pos.le hr_lt.le
      rw [Nat.succ_eq_add_one] at hge
      linarith
    have h1 : (1 + r ^ (a.1 + 1) - r ^ m) * u a = r ^ (a.1 + 1) := mul_div_cancel₀ _ hden
    have h2 : ∑ b ∈ Finset.univ.erase a, u b = 1 - u a := by
      linarith [Finset.add_sum_erase Finset.univ u (Finset.mem_univ a), hu_sum]
    rw [h2]; linarith
  have hnemp : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let lam : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a : Fin m ↦ ‖w a‖ / u a
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun a : Fin m ↦ ‖w a‖ / u a
  have hw_le : ∀ b : Fin m, ‖w b‖ ≤ lam * u b := fun b ↦
    (div_le_iff₀ (hu_pos b)).mp (Finset.le_sup' (fun a : Fin m ↦ ‖w a‖ / u a) (Finset.mem_univ b))
  have hlam_pos : 0 < lam := by
    obtain ⟨a, ha⟩ : ∃ a : Fin m, w a ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
    exact (div_pos (norm_pos_iff.mpr ha) (hu_pos a)).trans_le
      (Finset.le_sup' (fun a : Fin m ↦ ‖w a‖ / u a) (Finset.mem_univ a))
  have ha₀_eq : ‖w a₀‖ = lam * u a₀ := (div_eq_iff (hu_pos a₀).ne').mp ha₀.symm
  have hlu_nn : 0 ≤ lam * u a₀ := mul_nonneg hlam_pos.le (hu_pos a₀).le
  have hlu_pos : 0 < lam * u a₀ := mul_pos hlam_pos (hu_pos a₀)
  have hzm_le : ‖z‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
  have hrm_lt : r ^ m < 1 := pow_lt_one₀ hr_pos.le hr_lt (by omega)
  have h1 : (1 - r ^ m) * (lam * u a₀) ≤ (1 - ‖z‖ ^ m) * (lam * u a₀) :=
    mul_le_mul_of_nonneg_right (by linarith) hlu_nn
  have h2 : (1 - ‖z‖ ^ m) * (lam * u a₀) ≤ ‖1 - z ^ m‖ * (lam * u a₀) :=
    mul_le_mul_of_nonneg_right
      (by simpa [norm_one, norm_pow] using norm_sub_norm_le (1 : ℂ) (z ^ m)) hlu_nn
  have h3 : ‖1 - z ^ m‖ * (lam * u a₀) ≤ ‖z‖ ^ (a₀.1 + 1) * ∑ b ∈ Finset.univ.erase a₀, ‖w b‖ := by
    rw [← ha₀_eq, ← norm_mul, hw_eq a₀, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have h4 : ‖z‖ ^ (a₀.1 + 1) * ∑ b ∈ Finset.univ.erase a₀, ‖w b‖ ≤
      r ^ (a₀.1 + 1) * ∑ b ∈ Finset.univ.erase a₀, (lam * u b) :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz _) (Finset.sum_le_sum fun b _ ↦ hw_le b)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  have h5 : r ^ (a₀.1 + 1) * ∑ b ∈ Finset.univ.erase a₀, (lam * u b) =
      (1 - r ^ m) * (lam * u a₀) := by
    rw [← Finset.mul_sum, mul_left_comm, ← hu_eq a₀]; ring
  have h1m_eq : ‖1 - z ^ m‖ = 1 - r ^ m := mul_right_cancel₀ hlu_pos.ne' (by linarith)
  have hz_pow_eq : ‖z‖ ^ m = r ^ m := mul_right_cancel₀ hlu_pos.ne' (by linarith)
  have hnorm_z : ‖z‖ = r := le_antisymm hz (by
    by_contra hlt; push Not at hlt
    exact (pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega : m ≠ 0)).ne hz_pow_eq)
  have hzm_real : z ^ m = (r ^ m : ℂ) := by
    have h := eq_ofReal_norm_of_norm_one_sub_eq
      (by rw [norm_pow, hnorm_z]; exact hrm_lt.le) (by rw [h1m_eq, norm_pow, hnorm_z])
    simpa [norm_pow, hnorm_z, Complex.ofReal_pow] using h
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have hfac : (z - (r : ℂ)) * (z + (r : ℂ)) = 0 := by linear_combination hzm_real
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact eq_of_sub_eq_zero hsub
    · exfalso; have hneg : z = -(r : ℂ) := eq_neg_of_add_eq_zero_left hadd
      rw [hneg, denomPoly_two] at h0
      have hr_eval : (denomPolyReal 2).eval r = 0 := denomPolyReal_eval_rho (by decide)
      rw [denomPolyReal_two] at hr_eval
      have h0_re := congrArg Complex.re h0
      have hre_val : (Polynomial.eval (-(r : ℂ))
          (1 - 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4)).re =
          1 - 2 * r ^ 2 + r ^ 3 + r ^ 4 := by
        have hpoly : Polynomial.eval (-(r : ℂ))
            (1 - 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4) =
            ((1 - 2 * r ^ 2 + r ^ 3 + r ^ 4 : ℝ) : ℂ) := by simp; ring
        rw [hpoly, Complex.ofReal_re]
      rw [hre_val, Complex.zero_re] at h0_re
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X] at hr_eval
      linarith [pow_pos hr_pos 3]
  · have hsum_w_eq : ∑ b ∈ Finset.univ.erase a₀, ‖w b‖ =
        ∑ b ∈ Finset.univ.erase a₀, (lam * u b) :=
      mul_left_cancel₀ (pow_pos hr_pos _).ne' (by rw [hnorm_z] at h3 h4; linarith)
    have hw_all : ∀ b : Fin m, ‖w b‖ = lam * u b := fun b ↦ by
      by_cases hba : b = a₀
      · subst hba; exact ha₀_eq
      · by_contra hne
        exact (Finset.sum_lt_sum (fun x _ ↦ hw_le x)
          ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩,
            lt_of_le_of_ne (hw_le b) hne⟩).ne hsum_w_eq
    have hw_ne_all : ∀ b : Fin m, w b ≠ 0 := fun b ↦
      norm_pos_iff.mp (by rw [hw_all b]; exact mul_pos hlam_pos (hu_pos b))
    have hnorm_sum_eq : ∀ a : Fin m, ‖∑ b ∈ Finset.univ.erase a, w b‖ =
        ∑ b ∈ Finset.univ.erase a, ‖w b‖ := fun a ↦ by
      refine mul_left_cancel₀ (pow_pos hz_pos (a.1 + 1)).ne' ?_
      have hmul_u := congrArg (lam * ·) (hu_eq a)
      have hsum_u : lam * (r ^ (a.1 + 1) * ∑ b ∈ Finset.univ.erase a, u b) =
          r ^ (a.1 + 1) * ∑ b ∈ Finset.univ.erase a, lam * u b := by
        rw [mul_left_comm, Finset.mul_sum]
      rw [hsum_u] at hmul_u
      calc ‖z‖ ^ (a.1 + 1) * ‖∑ b ∈ Finset.univ.erase a, w b‖
          = ‖z ^ (a.1 + 1) * ∑ b ∈ Finset.univ.erase a, w b‖ := by rw [← norm_pow, ← norm_mul]
        _ = ‖(1 - z ^ m) * w a‖ := by rw [hw_eq a]
        _ = (1 - r ^ m) * (lam * u a) := by rw [norm_mul, h1m_eq, hw_all a]
        _ = lam * ((1 - r ^ m) * u a) := by ring
        _ = r ^ (a.1 + 1) * ∑ b ∈ Finset.univ.erase a, (lam * u b) := hmul_u
        _ = ‖z‖ ^ (a.1 + 1) * ∑ b ∈ Finset.univ.erase a, ‖w b‖ := by
            rw [hnorm_z]
            exact congrArg (r ^ (a.1 + 1) * ·)
              (Finset.sum_congr rfl fun b _ ↦ (hw_all b).symm)
    let z0 : Fin m := ⟨0, by omega⟩; let α : ℂ := w z0 / (‖w z0‖ : ℂ)
    have hα_ne : α ≠ 0 :=
      div_ne_zero (hw_ne_all z0) (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hw_ne_all z0)).ne')
    have hunit : ∀ b : Fin m, w b / (‖w b‖ : ℂ) = α := fun b ↦ by
      by_cases hb0 : b = z0
      · subst hb0; rfl
      · obtain ⟨c, hcb, hc0⟩ : ∃ c : Fin m, c ≠ b ∧ c ≠ z0 := by
          by_cases h1 : b.1 = 1
          · exact ⟨⟨2, by omega⟩, fun h ↦ by simp [Fin.ext_iff, h1] at h,
              fun h ↦ by simp [Fin.ext_iff, z0] at h⟩
          · exact ⟨⟨1, by omega⟩, fun h ↦ h1 (congrArg Fin.val h).symm,
              fun h ↦ by simp [Fin.ext_iff, z0] at h⟩
        exact unit_eq_of_norm_add_eq (hw_ne_all b) (hw_ne_all z0)
          (norm_add_eq_of_norm_sum_eq (hnorm_sum_eq c)
            (Finset.mem_erase.mpr ⟨hcb.symm, Finset.mem_univ b⟩)
            (Finset.mem_erase.mpr ⟨hc0.symm, Finset.mem_univ z0⟩) hb0)
    have hw_rep : ∀ b : Fin m, w b = ((lam * u b : ℝ) : ℂ) * α := fun b ↦ by
      have hwb : ‖w b‖ ≠ 0 := (norm_pos_iff.mpr (hw_ne_all b)).ne'
      calc w b = (w b / (‖w b‖ : ℂ)) * (‖w b‖ : ℂ) :=
            (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hwb)).symm
        _ = ((lam * u b : ℝ) : ℂ) * α := by rw [hunit b, hw_all b, mul_comm]
    have hmain := hw_eq z0; rw [hzm_real, hw_rep z0] at hmain
    have hsum_rep : ∑ b ∈ Finset.univ.erase z0, w b =
        ((∑ b ∈ Finset.univ.erase z0, lam * u b : ℝ) : ℂ) * α := by
      simp_rw [hw_rep, ← Finset.sum_mul, Complex.ofReal_sum]
    rw [hsum_rep] at hmain
    have hcancel : (lam : ℂ) * α ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne') hα_ne
    have hsum_u_pos : 0 < ∑ b ∈ Finset.univ.erase z0, u b :=
      Finset.sum_pos (fun b _ ↦ hu_pos b)
        ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, z0], Finset.mem_univ _⟩⟩
    have hlhs_c : (1 - (r : ℂ) ^ m) * ((lam * u z0 : ℝ) : ℂ) * α =
        z * ((∑ b ∈ Finset.univ.erase z0, u b : ℝ) : ℂ) * ((lam : ℂ) * α) := by
      calc (1 - (r : ℂ) ^ m) * ((lam * u z0 : ℝ) : ℂ) * α
          = (1 - (r : ℂ) ^ m) * (((lam * u z0 : ℝ) : ℂ) * α) := by ring
        _ = z ^ (z0.1 + 1) * (((∑ b ∈ Finset.univ.erase z0, lam * u b : ℝ) : ℂ) * α) := hmain
        _ = z * ((∑ b ∈ Finset.univ.erase z0, u b : ℝ) : ℂ) * ((lam : ℂ) * α) := by
            simp only [z0, zero_add, pow_one, ← Finset.mul_sum, Complex.ofReal_mul]; ring
    have hrhs_c : (1 - (r : ℂ) ^ m) * ((lam * u z0 : ℝ) : ℂ) * α =
        (r : ℂ) * ((∑ b ∈ Finset.univ.erase z0, u b : ℝ) : ℂ) * ((lam : ℂ) * α) := by
      have hc : (((1 - r ^ m) * u z0 : ℝ) : ℂ) * ((lam : ℂ) * α) =
          ((r ^ (z0.1 + 1) * ∑ b ∈ Finset.univ.erase z0, u b : ℝ) : ℂ) * ((lam : ℂ) * α) :=
        congrArg (fun t : ℝ ↦ (t : ℂ) * ((lam : ℂ) * α)) (hu_eq z0)
      calc (1 - (r : ℂ) ^ m) * ((lam * u z0 : ℝ) : ℂ) * α
          = (((1 - r ^ m) * u z0 : ℝ) : ℂ) * ((lam : ℂ) * α) := by push_cast; ring
        _ = ((r ^ (z0.1 + 1) * ∑ b ∈ Finset.univ.erase z0, u b : ℝ) : ℂ) * ((lam : ℂ) * α) := hc
        _ = (r : ℂ) * ((∑ b ∈ Finset.univ.erase z0, u b : ℝ) : ℂ) * ((lam : ℂ) * α) := by
            simp [z0]
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hsum_u_pos.ne')
      (mul_right_cancel₀ hcancel (hlhs_c.symm.trans hrhs_c))

/-- Derivative of `denomPolyReal m` at `rho m`. -/
theorem denomPolyReal_derivative_eval_rho {m : ℕ} (hm : 1 ≤ m) :
    (denomPolyReal m).derivative.eval (rho m) =
      (numPolyReal m).eval (rho m) * deriv (HReal m) (rho m) := by
  have hr0 : 0 < rho m := rho_pos hm; have hr1 : rho m ≤ 1 := rho_le_one hm
  have hhas_P : HasDerivAt (fun x ↦ (numPolyReal m).eval x)
      ((numPolyReal m).derivative.eval (rho m)) (rho m) :=
    Polynomial.hasDerivAt (numPolyReal m) (rho m)
  have hhas_H : HasDerivAt (HReal m) (deriv (HReal m) (rho m)) (rho m) := by
    rw [deriv_HReal_eq hm hr0.le hr1]
    exact hasDerivAt_HReal hm fun _ ha ↦
      (zero_lt_one.trans_le (one_le_denomFactorReal_eval ha hr0.le hr1)).ne'
  have hne_all : ∀ a : Finset.Icc 1 m, ∀ᶠ x in 𝓝 (rho m), 1 + x ^ a.1 - x ^ m ≠ 0 := fun a ↦
    ((continuous_const.add (continuous_pow a.1)).sub (continuous_pow m)).continuousAt.eventually_ne
      (zero_lt_one.trans_le (one_le_denomFactorReal_eval a.2 hr0.le hr1)).ne'
  have hcongr : (fun x ↦ (numPolyReal m).eval x * HReal m x) =ᶠ[𝓝 (rho m)]
      fun x ↦ (denomPolyReal m).eval x := by
    filter_upwards [Filter.eventually_all.mpr hne_all] with x hx
    exact (denomPolyReal_eval_eq_numPolyReal_mul_HReal m fun a ha ↦ hx ⟨a, ha⟩).symm
  have hderiv_eq : (denomPolyReal m).derivative.eval (rho m) =
      (numPolyReal m).derivative.eval (rho m) * HReal m (rho m) +
        (numPolyReal m).eval (rho m) * deriv (HReal m) (rho m) := by
    rw [← (Polynomial.hasDerivAt (denomPolyReal m) (rho m)).deriv, ← (hhas_P.mul hhas_H).deriv]
    exact hcongr.symm.deriv_eq
  rw [hderiv_eq, HReal_rho hm, mul_zero, zero_add]

/-- `(rho m : ℂ)` is a simple root of `denomPoly m` for every `1 ≤ m`. -/
theorem denomPoly_derivative_eval_rho_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (denomPoly m).derivative.eval (rho m : ℂ) ≠ 0 := by
  have hnum_pos : 0 < (numPolyReal m).eval (rho m) := by
    rw [numPolyReal_eval]
    exact Finset.prod_pos fun _ ha ↦
      zero_lt_one.trans_le (one_le_denomFactorReal_eval ha (rho_pos hm).le (rho_le_one hm))
  have hder_neg : (denomPolyReal m).derivative.eval (rho m) < 0 := by
    rw [denomPolyReal_derivative_eval_rho hm]
    exact mul_neg_of_pos_of_neg hnum_pos (deriv_HReal_rho_neg hm)
  rw [← map_denomPolyReal, Polynomial.derivative_map, eval_map_ofReal]
  exact Complex.ofReal_ne_zero.mpr hder_neg.ne

/-- For every `2 ≤ m`, there exists `R > rho m` such that `(denomPoly m).eval z ≠ 0` on
`Metric.ball 0 R \ {(rho m : ℂ)}`. -/
theorem exists_radius_gt_rho_denomPoly_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    ∃ R : ℝ, rho m < R ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R \ {(rho m : ℂ)}, (denomPoly m).eval z ≠ 0 := by
  let S : Finset ℂ := (denomPoly m).roots.toFinset.erase (rho m : ℂ)
  by_cases hS : S.Nonempty
  · let M : ℝ := S.inf' hS fun w ↦ ‖w‖
    have hM_gt : rho m < M := by
      rw [Finset.lt_inf'_iff]; intro w hw; have hmem := Finset.mem_erase.mp hw
      have hroot : (denomPoly m).eval w = 0 :=
        (Polynomial.mem_roots (denomPoly_ne_zero m)).mp (Multiset.mem_toFinset.mp hmem.2)
      by_contra hle; push Not at hle; exact hmem.1 (denomPoly_eq_zero_of_norm_le hm hle hroot)
    refine ⟨(rho m + M) / 2, by linarith, fun z hz hev ↦ ?_⟩
    have hMle : M ≤ ‖z‖ := Finset.inf'_le (fun w ↦ ‖w‖) (Finset.mem_erase.mpr
      ⟨hz.2, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (denomPoly_ne_zero m)).mpr hev)⟩)
    have hlt : ‖z‖ < (rho m + M) / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
    linarith
  · refine ⟨rho m + 1, by linarith, fun z hz hev ↦ ?_⟩
    exact hS ⟨z, Finset.mem_erase.mpr
      ⟨hz.2, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (denomPoly_ne_zero m)).mpr hev)⟩⟩

/-! ### Dominant simple-pole transfer for all `m ≥ 1` -/

private lemma onOpenDisc_taylor_of_differentiableOn {g : ℂ → ℂ} {R : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) :
    (PowerSeries.mk fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n g 0).OnOpenDisc R ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R,
        (PowerSeries.mk fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n g 0).evalAt z = g z := by
  let T : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n g 0
  have hT_hasSum : ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun n ↦ PowerSeries.coeff n T * z ^ n) (g z) :=
    fun z hz ↦ (Complex.hasSum_taylorSeries_on_ball hg hz).congr_fun fun n ↦ by
      simp only [T, PowerSeries.coeff_mk, sub_zero, smul_eq_mul]; ring
  have hT_disc : T.OnOpenDisc R := by
    rw [PowerSeries.onOpenDisc_iff]
    intro r hr hrR; rw [PowerSeries.isRestricted_iff']
    have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]
        using hrR
    have hlim := (hT_hasSum (r : ℂ) hz).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hlim
    exact hlim.congr fun n ↦ by simp [norm_pow, Real.norm_of_nonneg hr.le]
  refine ⟨hT_disc, fun z hz ↦ ?_⟩
  rw [PowerSeries.evalAt_def]
  exact (hT_hasSum z hz).tsum_eq

private lemma eq_zero_of_onOpenDisc_evalAt_zero {D : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hD : D.OnOpenDisc R) (heval : ∀ z ∈ Metric.ball (0 : ℂ) R, D.evalAt z = 0) :
    D = 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n ↦
    PowerSeries.coeff n D
  have hr2 : 0 < R / 2 := half_pos hR
  have hrest : D.IsRestricted (R / 2) :=
    hD.isRestricted (by rw [abs_of_pos hr2]; exact half_lt_self hR)
  have hp_rad : ENNReal.ofReal (R / 2) ≤ p.radius := by
    have hrad : (D.radius : ENNReal) = p.radius := by
      simpa [p] using PowerSeries.radius_eq_radius_ofScalars ℂ D
    rw [← hrad]
    have h := PowerSeries.le_radius_of_isRestricted hrest
    rwa [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hr2.le] at h
  have hball : HasFPowerSeriesOnBall D.evalAt p 0 p.radius := by
    have hfun : p.sum = D.evalAt := funext fun z ↦ (PowerSeries.evalAt_eq_ofScalarsSum D z).symm
    rw [← hfun]
    exact p.hasFPowerSeriesOnBall ((ENNReal.ofReal_pos.mpr hr2).trans_le hp_rad)
  have hev0 : D.evalAt =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR) fun z hz ↦ heval z hz
  ext n
  have hfac := hball.factorial_smul (1 : ℂ) n
  have hiter : iteratedDeriv n (fun z : ℂ ↦ D.evalAt z) 0 =
      (iteratedFDeriv ℂ n (fun z : ℂ ↦ D.evalAt z) 0) fun _ ↦ (1 : ℂ) :=
    iteratedDeriv_eq_iteratedFDeriv (𝕜 := ℂ) (f := fun z : ℂ ↦ D.evalAt z) (n := n) (x := 0)
  rw [← hiter] at hfac
  have hderiv0 : iteratedDeriv n (fun z : ℂ ↦ D.evalAt z) 0 = 0 := by
    have heq := Filter.EventuallyEq.iteratedDeriv_eq (𝕜 := ℂ) n hev0
    simpa [iteratedDeriv_const] using heq
  rw [hderiv0] at hfac
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, nsmul_eq_mul, one_pow, smul_eq_mul,
    mul_one] at hfac
  have hzero : PowerSeries.coeff n D = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  simpa using hzero

/-- **Exact first-order asymptotics for `noMCongrCount m` for every `1 ≤ m`**:
`noMCongrCount m n ~ (1 / (-rho m * deriv (HReal m) (rho m))) * ((rho m) ^ n)⁻¹` as `n → ∞`. -/
theorem noMCongrCount_isEquivalent {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ ↦ (noMCongrCount m n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (1 / (-rho m * deriv (HReal m) (rho m))) * ((rho m) ^ n)⁻¹) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hone : ∀ n : ℕ, noMCongrCount 1 n = 1 := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact noMCongrCount_zero 1
      · have hsing : ({c : Composition n | mCongrSuccessions 1 c = 0} : Finset (Composition n)) =
            {single n hn} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hc ↦ (eq_single_iff_length hn).mpr ?_, fun h ↦ by subst h; simp⟩
          by_contra hlen; have hpos := c.length_pos_of_pos hn
          rw [mCongrSuccessions_def, congrSuccessions_eq_zero_iff] at hc
          exact hc 0 (by omega) Nat.modEq_one
        rw [noMCongrCount_def, hsing, Finset.card_singleton]
    have hconst : 1 / (-rho 1 * deriv (HReal 1) (rho 1)) = 1 := by
      rw [rho_one, deriv_HReal_eq le_rfl zero_le_one le_rfl,
        show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]; simp
    refine isEquivalent_of_tendsto_one ?_
    have hratio : (fun n : ℕ ↦ (noMCongrCount 1 n : ℝ) /
        (1 / (-rho 1 * deriv (HReal 1) (rho 1)) * (rho 1 ^ n)⁻¹)) = fun _ ↦ 1 := by
      ext n; rw [hone n, hconst, rho_one, one_pow, inv_one, mul_one, div_one, Nat.cast_one]
    change Tendsto (fun n : ℕ ↦ (noMCongrCount 1 n : ℝ) /
        (1 / (-rho 1 * deriv (HReal 1) (rho 1)) * (rho 1 ^ n)⁻¹)) atTop (𝓝 1)
    rw [hratio]; exact tendsto_const_nhds
  · obtain ⟨R, hR_gt, hR_ne⟩ := exists_radius_gt_rho_denomPoly_ne_zero hm2
    let r : ℝ := rho m
    have hr_pos : 0 < r := rho_pos hm; have hr_lt : r < 1 := rho_lt_one hm2
    have hder_neg : deriv (HReal m) r < 0 := deriv_HReal_rho_neg hm
    let c : ℝ := 1 / (-r * deriv (HReal m) r)
    have hc_pos : 0 < c :=
      one_div_pos.mpr (mul_pos_of_neg_of_neg (neg_neg_of_pos hr_pos) hder_neg)
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr (denomPolyReal_eval_rho hm)
    change denomPolyReal m = (Polynomial.X - Polynomial.C r) * Q₁ at hQ₁
    have hQ₁_eval_r : Q₁.eval r = (denomPolyReal m).derivative.eval r := by
      have hd := congrArg (Polynomial.eval r) (congrArg Polynomial.derivative hQ₁)
      simpa [Polynomial.derivative_mul] using hd.symm
    have hc_num : (numPolyReal m + Polynomial.C (c * r) * Q₁).eval r = 0 := by
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hQ₁_eval_r,
        denomPolyReal_derivative_eval_rho hm]
      change (numPolyReal m).eval r + c * r * ((numPolyReal m).eval r * deriv (HReal m) r) = 0
      have hne1 : -r * deriv (HReal m) r ≠ 0 :=
        (mul_pos_of_neg_of_neg (neg_neg_of_pos hr_pos) hder_neg).ne'
      dsimp only [c]; field_simp [hne1, hr_pos.ne', hder_neg.ne]; ring
    obtain ⟨P₂, hP₂⟩ := Polynomial.dvd_iff_isRoot.mpr hc_num
    let poleSer : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ c * (r ^ n)⁻¹
    let remSer : ℝ⟦X⟧ := noMCongrSeries m - poleSer
    have hX_pole : (PowerSeries.X - PowerSeries.C r : ℝ⟦X⟧) * poleSer =
        (- PowerSeries.C (c * r) : ℝ⟦X⟧) := by
      ext n
      rw [show (PowerSeries.X - PowerSeries.C r : ℝ⟦X⟧) =
          PowerSeries.X ^ 1 - PowerSeries.C r by simp,
        sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      cases n with
      | zero =>
        simp only [map_neg, PowerSeries.coeff_C, ↓reduceIte,
          poleSer, PowerSeries.coeff_mk, pow_zero, inv_one, mul_one,
          show ¬(1 ≤ 0) from by omega, ↓reduceIte]; ring
      | succ k =>
        simp only [map_neg, PowerSeries.coeff_C, le_add_iff_nonneg_left,
          zero_le, ↓reduceIte, add_tsub_cancel_right, show k + 1 ≠ 0 from Nat.succ_ne_zero k,
          poleSer, PowerSeries.coeff_mk, pow_succ]
        field_simp [hr_pos.ne']; ring
    have hdenom_pole : (denomPolyReal m : ℝ⟦X⟧) * poleSer =
        - (PowerSeries.C (c * r) * (Q₁ : ℝ⟦X⟧)) := by
      rw [hQ₁]; push_cast
      rw [mul_comm (PowerSeries.X - PowerSeries.C r : ℝ⟦X⟧) (Q₁ : ℝ⟦X⟧),
        mul_assoc, hX_pole]; ring
    have hQ₁_rem : (Q₁ : ℝ⟦X⟧) * remSer = (P₂ : ℝ⟦X⟧) := by
      have hmul : (PowerSeries.X - PowerSeries.C r : ℝ⟦X⟧) * ((Q₁ : ℝ⟦X⟧) * remSer) =
          (PowerSeries.X - PowerSeries.C r : ℝ⟦X⟧) * (P₂ : ℝ⟦X⟧) := by
        have h1 : (PowerSeries.X - PowerSeries.C r : ℝ⟦X⟧) * ((Q₁ : ℝ⟦X⟧) * remSer) =
            (denomPolyReal m : ℝ⟦X⟧) * noMCongrSeries m -
              (denomPolyReal m : ℝ⟦X⟧) * poleSer := by
          rw [hQ₁]; push_cast; ring
        rw [h1, mul_comm (denomPolyReal m : ℝ⟦X⟧) (noMCongrSeries m),
          noMCongrSeries_mul_denomPolyReal hm, hdenom_pole, sub_neg_eq_add]
        have hP₂' := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) hP₂
        simpa [Polynomial.coeToPowerSeries.ringHom_apply] using hP₂'
      have hX_ne : (PowerSeries.X - PowerSeries.C r : ℝ⟦X⟧) ≠ 0 := fun h0 ↦ by
        have := congrArg (PowerSeries.coeff 1) h0; simp at this
      exact mul_left_cancel₀ hX_ne hmul
    let Q₁C : Polynomial ℂ := Q₁.map (algebraMap ℝ ℂ)
    let P₂C : Polynomial ℂ := P₂.map (algebraMap ℝ ℂ)
    let remSerC : ℂ⟦X⟧ := remSer.map (algebraMap ℝ ℂ)
    have hQ₁C_ne : ∀ z ∈ Metric.ball (0 : ℂ) R, Q₁C.eval z ≠ 0 := fun z hz ↦ by
      by_cases hzr : z = (r : ℂ)
      · subst hzr
        have hnum_pos : 0 < (numPolyReal m).eval r := by
          rw [numPolyReal_eval]
          exact Finset.prod_pos fun _ ha ↦
            zero_lt_one.trans_le (one_le_denomFactorReal_eval ha hr_pos.le hr_lt.le)
        have hder_ne : (denomPolyReal m).derivative.eval r ≠ 0 := by
          rw [denomPolyReal_derivative_eval_rho hm]; exact mul_ne_zero hnum_pos.ne' hder_neg.ne
        rw [eval_map_ofReal, hQ₁_eval_r]; exact Complex.ofReal_ne_zero.mpr hder_ne
      · have hdz : (denomPoly m).eval z ≠ 0 := hR_ne z ⟨hz, hzr⟩
        have hfac : (denomPoly m).eval z = (z - (r : ℂ)) * Q₁C.eval z := by
          have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hQ₁
          rw [map_denomPolyReal, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C] at this
          simpa [Q₁C] using congrArg (Polynomial.eval z) this
        rw [hfac] at hdz; exact right_ne_zero_of_mul hdz
    let g : ℂ → ℂ := fun z ↦ P₂C.eval z / Q₁C.eval z
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := fun z hz ↦
      ((Polynomial.differentiableAt P₂C).div
        (Polynomial.differentiableAt Q₁C) (hQ₁C_ne z hz)).differentiableWithinAt
    have hR_pos : 0 < R := hr_pos.trans hR_gt
    obtain ⟨hT_disc, hT_eval⟩ := onOpenDisc_taylor_of_differentiableOn hg_diff
    set T : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n g 0
    have hmap : ∀ p : Polynomial ℝ, PowerSeries.map (algebraMap ℝ ℂ) (p : ℝ⟦X⟧) =
        ((p.map (algebraMap ℝ ℂ) : Polynomial ℂ) : ℂ⟦X⟧) := fun p ↦ by ext n; simp
    have hQ₁C_remC : (Q₁C : ℂ⟦X⟧) * remSerC = (P₂C : ℂ⟦X⟧) := by
      have h := congrArg (PowerSeries.map (algebraMap ℝ ℂ)) hQ₁_rem
      rw [map_mul, hmap, hmap] at h; exact h
    have hQ₁C_T : (Q₁C : ℂ⟦X⟧) * T = (P₂C : ℂ⟦X⟧) := by
      rw [← sub_eq_zero]
      refine eq_zero_of_onOpenDisc_evalAt_zero hR_pos
        (((PowerSeries.onOpenDisc_coe Q₁C).mul hT_disc).sub (PowerSeries.onOpenDisc_coe P₂C))
        fun z hz ↦ ?_
      have hzb : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have h1 : ((Q₁C : ℂ⟦X⟧) * T).evalAt z = Q₁C.eval z * T.evalAt z := by
        rw [PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_coe Q₁C) hT_disc hzb,
          PowerSeries.evalAt_coe]; simp
      rw [sub_eq_add_neg, PowerSeries.OnOpenDisc.evalAt_add
        ((PowerSeries.onOpenDisc_coe Q₁C).mul hT_disc)
        (PowerSeries.onOpenDisc_coe P₂C).neg hzb]
      simp only [PowerSeries.evalAt_neg, PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval]
      rw [h1, hT_eval z hz]; simp only [g, mul_div_cancel₀ _ (hQ₁C_ne z hz), add_neg_cancel]
    have hQ₁C_ser_ne : (Q₁C : ℂ⟦X⟧) ≠ 0 := fun h0 ↦ by
      have hev0 := congrArg (fun f : ℂ⟦X⟧ ↦ PowerSeries.coeff 0 f) h0
      have hQ0 := hQ₁C_ne 0 (Metric.mem_ball_self hR_pos)
      simp only [Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, map_zero] at hev0
      exact hQ0 hev0
    have hremC_eq : remSer.map (algebraMap ℝ ℂ) = T :=
      mul_left_cancel₀ hQ₁C_ser_ne (hQ₁C_remC.trans hQ₁C_T.symm)
    have hrem_disc : remSer.OnOpenDisc R := by
      rw [PowerSeries.onOpenDisc_iff]
      intro s hs hsR
      have hsT : T.IsRestricted s := (PowerSeries.onOpenDisc_iff.mp hT_disc) s hs hsR
      have hsC : remSerC.IsRestricted s := by
        simpa [remSerC, hremC_eq] using hsT
      rw [PowerSeries.isRestricted_iff'] at hsC ⊢
      exact hsC.congr fun n ↦ by
        simp [remSerC, PowerSeries.coeff_map, Complex.norm_real]
    have hrest : Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff n remSer‖ * r ^ n) atTop (𝓝 0) :=
      (PowerSeries.isRestricted_iff' r remSer).mp
        ((PowerSeries.onOpenDisc_iff.mp hrem_disc) r hr_pos hR_gt)
    have hrem_zero : Tendsto (fun n : ℕ ↦ PowerSeries.coeff n remSer * r ^ n) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine hrest.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hr_pos.le]
    have hratio : Tendsto (fun n : ℕ ↦ 1 + PowerSeries.coeff n remSer * r ^ n / c) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hrem_zero.div_const c)
    refine isEquivalent_of_tendsto_one ?_
    refine hratio.congr fun n ↦ ?_
    have ha : (noMCongrCount m n : ℝ) = c * (r ^ n)⁻¹ + PowerSeries.coeff n remSer := by
      simp [remSer, poleSer]
    have hpow : r ^ n ≠ 0 := pow_ne_zero n hr_pos.ne'
    change 1 + PowerSeries.coeff n remSer * r ^ n / c =
      (noMCongrCount m n : ℝ) / (c * (r ^ n)⁻¹)
    rw [ha]
    field_simp [hc_pos.ne', hpow]

/-! ### `m = 2` parity-alternating asymptotics and explicit bounds -/

private lemma denomPolyReal_two_deriv_eval (x : ℝ) :
    (denomPolyReal 2).derivative.eval x = 4 * x ^ 3 - 3 * x ^ 2 - 4 * x := by
  rw [denomPolyReal_two]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, Polynomial.derivative_X_pow,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_add, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_C]
  ring

/-- Exact rational generating series for `parityAltCount`:
`noMCongrSeries 2 * (1 - 2 X^2 - X^3 + X^4) = 1 + X - X^2`. -/
theorem parityAltSeries_mul_denomPolyReal_two :
    noMCongrSeries 2 *
        ((1 - 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4 : Polynomial ℝ) :
          ℝ⟦X⟧) = ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℝ) : ℝ⟦X⟧) := by
  simpa [denomPolyReal_two, numPolyReal_two] using
    noMCongrSeries_mul_denomPolyReal (by decide : 1 ≤ 2)

/-- Exact first-order asymptotics for `parityAltCount n`: `parityAltCount n` is asymptotic to
`((1 + rho 2 - rho 2 ^ 2) / (-rho 2 * (4 * rho 2 ^ 3 - 3 * rho 2 ^ 2 - 4 * rho 2)))` times
`((rho 2) ^ n)⁻¹`. -/
theorem parityAltCount_isEquivalent :
    (fun n : ℕ ↦ (parityAltCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        ((1 + rho 2 - rho 2 ^ 2) /
          (-rho 2 * (4 * rho 2 ^ 3 - 3 * rho 2 ^ 2 - 4 * rho 2))) * ((rho 2) ^ n)⁻¹) := by
  have hcount : ∀ n : ℕ, noMCongrCount 2 n = parityAltCount n := fun _ ↦ rfl
  have hbase := noMCongrCount_isEquivalent (m := 2) (by decide : 1 ≤ 2)
  have hnum : (numPolyReal 2).eval (rho 2) = 1 + rho 2 - rho 2 ^ 2 := by
    rw [numPolyReal_two]; simp
  have hnum_ne : (numPolyReal 2).eval (rho 2) ≠ 0 := by
    rw [numPolyReal_eval]
    exact (Finset.prod_pos fun _ ha ↦
      zero_lt_one.trans_le (one_le_denomFactorReal_eval ha (rho_pos (by decide)).le
        (rho_le_one (by decide)))).ne'
  have hconst : 1 / (-rho 2 * deriv (HReal 2) (rho 2)) =
      (1 + rho 2 - rho 2 ^ 2) / (-rho 2 * (4 * rho 2 ^ 3 - 3 * rho 2 ^ 2 - 4 * rho 2)) := by
    rw [← hnum, ← denomPolyReal_two_deriv_eval, denomPolyReal_derivative_eval_rho (by decide)]
    field_simp [hnum_ne]
  refine (hbase.congr_left (Eventually.of_forall fun n ↦ by simp [hcount])).congr_right
    (Eventually.of_forall fun _ ↦ by rw [hconst])

/-- First-order asymptotics for `parityAltCount n` in terms of `deriv (HReal 2) (rho 2)`:
`parityAltCount n ~ (1 / (-rho 2 * deriv (HReal 2) (rho 2))) * ((rho 2) ^ n)⁻¹`. -/
theorem parityAltCount_isEquivalent_HReal :
    (fun n : ℕ ↦ (parityAltCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (1 / (-rho 2 * deriv (HReal 2) (rho 2))) * ((rho 2) ^ n)⁻¹) :=
  noMCongrCount_isEquivalent (m := 2) (by decide)

/-- Verified interval bound `1.490215 < (rho 2)⁻¹ < 1.490217`. -/
theorem inv_rho_two_bounds : (1.490215 : ℝ) < (rho 2)⁻¹ ∧ (rho 2)⁻¹ < 1.490217 := by
  obtain ⟨hlo, hhi⟩ := rho_two_tight_bounds
  have hr_pos : 0 < rho 2 := rho_pos (by decide)
  exact ⟨(lt_inv_comm₀ (by norm_num) hr_pos).mpr (hhi.trans (by norm_num)),
    (inv_lt_comm₀ hr_pos (by norm_num)).mpr
      ((by norm_num : (1.490217 : ℝ)⁻¹ < 0.6710435).trans hlo)⟩

/-- Verified interval bound `0.64363 < 1 / (-rho 2 * deriv (HReal 2) (rho 2)) < 0.64365`. -/
theorem asympConst_two_bounds :
    (0.64363 : ℝ) < 1 / (-rho 2 * deriv (HReal 2) (rho 2)) ∧
      1 / (-rho 2 * deriv (HReal 2) (rho 2)) < 0.64365 := by
  obtain ⟨hlo, hhi⟩ := rho_two_bounds
  have hr_pos : 0 < rho 2 := rho_pos (by decide)
  have hr2_lo : (0.671043 : ℝ) ^ 2 < rho 2 ^ 2 := by nlinarith
  have hr2_hi : rho 2 ^ 2 < (0.671044 : ℝ) ^ 2 := by nlinarith
  have hnum_lo : 1 + (0.671043 : ℝ) - (0.671044 : ℝ) ^ 2 < 1 + rho 2 - rho 2 ^ 2 := by linarith
  have hnum_hi : 1 + rho 2 - rho 2 ^ 2 < 1 + (0.671044 : ℝ) - (0.671043 : ℝ) ^ 2 := by linarith
  have hquad_lo : 4 + 3 * (0.671043 : ℝ) - 4 * (0.671044 : ℝ) ^ 2 <
      4 + 3 * rho 2 - 4 * rho 2 ^ 2 := by linarith
  have hquad_hi : 4 + 3 * rho 2 - 4 * rho 2 ^ 2 <
      4 + 3 * (0.671044 : ℝ) - 4 * (0.671043 : ℝ) ^ 2 := by linarith
  have hden_eq : -rho 2 * (4 * rho 2 ^ 3 - 3 * rho 2 ^ 2 - 4 * rho 2) =
      rho 2 ^ 2 * (4 + 3 * rho 2 - 4 * rho 2 ^ 2) := by ring
  have hden_lo : (0.671043 : ℝ) ^ 2 * (4 + 3 * 0.671043 - 4 * 0.671044 ^ 2) <
      rho 2 ^ 2 * (4 + 3 * rho 2 - 4 * rho 2 ^ 2) := by nlinarith
  have hden_hi : rho 2 ^ 2 * (4 + 3 * rho 2 - 4 * rho 2 ^ 2) <
      (0.671044 : ℝ) ^ 2 * (4 + 3 * 0.671044 - 4 * 0.671043 ^ 2) := by nlinarith
  have hnum : (numPolyReal 2).eval (rho 2) = 1 + rho 2 - rho 2 ^ 2 := by
    rw [numPolyReal_two]; simp
  have hnum_ne : (numPolyReal 2).eval (rho 2) ≠ 0 := by linarith
  have hconst : 1 / (-rho 2 * deriv (HReal 2) (rho 2)) =
      (1 + rho 2 - rho 2 ^ 2) / (rho 2 ^ 2 * (4 + 3 * rho 2 - 4 * rho 2 ^ 2)) := by
    rw [← hden_eq, ← hnum, ← denomPolyReal_two_deriv_eval,
      denomPolyReal_derivative_eval_rho (by decide)]
    field_simp [hnum_ne]
  rw [hconst]
  have hden_pos : 0 < rho 2 ^ 2 * (4 + 3 * rho 2 - 4 * rho 2 ^ 2) := by linarith
  constructor
  · rw [lt_div_iff₀ hden_pos]
    have h1 : (0.64363 : ℝ) * ((0.671044 : ℝ) ^ 2 * (4 + 3 * 0.671044 - 4 * 0.671043 ^ 2)) <
        1 + (0.671043 : ℝ) - (0.671044 : ℝ) ^ 2 := by norm_num
    nlinarith
  · rw [div_lt_iff₀ hden_pos]
    have h2 : 1 + (0.671044 : ℝ) - (0.671043 : ℝ) ^ 2 <
        (0.64365 : ℝ) * ((0.671043 : ℝ) ^ 2 * (4 + 3 * 0.671043 - 4 * 0.671044 ^ 2)) := by norm_num
    nlinarith

/-- Verified Carlitz tail bound at `r = 7/10`:
`∑' k : ℕ, (7/10 : ℝ)^(k + 8) / (1 - (7/10 : ℝ)^8) < 0.204`. -/
theorem carlitz_tail_bound :
    (∑' k : ℕ, (7 / 10 : ℝ) ^ (k + 8) / (1 - (7 / 10 : ℝ) ^ 8)) < 0.204 := by
  have hfun : (fun k : ℕ ↦ (7 / 10 : ℝ) ^ (k + 8) / (1 - (7 / 10 : ℝ) ^ 8)) =
      fun k : ℕ ↦ ((7 / 10 : ℝ) ^ 8 / (1 - (7 / 10 : ℝ) ^ 8)) * (7 / 10 : ℝ) ^ k :=
    funext fun k ↦ by rw [pow_add]; ring
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Positivity of `1 - (7/10)^a - (7/10)^m` for `1 ≤ a` and `7 ≤ m`. -/
theorem one_sub_pow_sub_pow_pos {a m : ℕ} (ha : 1 ≤ a) (hm : 7 ≤ m) :
    0 < 1 - (7 / 10 : ℝ) ^ a - (7 / 10 : ℝ) ^ m := by
  have ha_le : (7 / 10 : ℝ) ^ a ≤ (7 / 10 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have hm_le : (7 / 10 : ℝ) ^ m ≤ (7 / 10 : ℝ) ^ 7 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  norm_num at ha_le hm_le; linarith

/-! ### Explicit bounds and circle/variety counterexamples -/

/-- Counterexample showing that on `‖x‖ = 1/2`, `‖1 + x - x^2‖` at `x = (1 + i√63) / 16`
strictly exceeds the value `5/4 = ‖1 + 1/2 - (1/2)^2‖` where `x - x^2` is positive real. -/
theorem exists_norm_denomFactor_two_gt :
    ∃ x : ℂ, ‖x‖ = 1 / 2 ∧
      ‖(denomFactor 2 1).eval (1 / 2 : ℂ)‖ < ‖(denomFactor 2 1).eval x‖ := by
  let s : ℝ := Real.sqrt 63
  have hs2 : s ^ 2 = 63 := Real.sq_sqrt (by norm_num)
  let x : ℂ := ⟨1 / 16, s / 16⟩
  have hx_norm : ‖x‖ = 1 / 2 := by
    have hsq : ‖x‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [x]; nlinarith [hs2]
    nlinarith [norm_nonneg x]
  have hev : ‖(denomFactor 2 1).eval x‖ ^ 2 = 121 / 64 := by
    rw [denomFactor_eval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [pow_one, pow_two, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im, x]
    calc (1 + 1 / 16 - (1 / 16 * (1 / 16) - s / 16 * (s / 16))) *
          (1 + 1 / 16 - (1 / 16 * (1 / 16) - s / 16 * (s / 16))) +
          (0 + s / 16 - (1 / 16 * (s / 16) + s / 16 * (1 / 16))) *
          (0 + s / 16 - (1 / 16 * (s / 16) + s / 16 * (1 / 16)))
        = 73441 / 65536 + s ^ 2 * (369 / 32768) + (s ^ 2) ^ 2 / 65536 := by ring
      _ = 121 / 64 := by rw [hs2]; norm_num
  have h12 : ‖(denomFactor 2 1).eval (1 / 2 : ℂ)‖ ^ 2 = 100 / 64 := by
    rw [denomFactor_eval, show (1 : ℂ) + (1 / 2 : ℂ) ^ 1 - (1 / 2 : ℂ) ^ 2 = ((5 / 4 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real]; norm_num
  refine ⟨x, hx_norm, ?_⟩
  nlinarith [norm_nonneg ((denomFactor 2 1).eval (1 / 2 : ℂ)),
    norm_nonneg ((denomFactor 2 1).eval x)]

/-- Counterexample showing that at `m = 3` and `‖x‖ = 7/10`, the `a = 2` modulus at `-7/10`
(`1.833`) strictly exceeds `‖(denomFactor 3 1).eval x‖` everywhere on the circle. -/
theorem exists_norm_denomFactor_three_a_two_gt_a_one :
    ∀ x : ℂ, ‖x‖ = 7 / 10 →
      ‖(denomFactor 3 1).eval x‖ < ‖(denomFactor 3 2).eval (-(7 / 10 : ℂ))‖ := by
  intro x hx
  have hx2 : x.re ^ 2 + x.im ^ 2 = 49 / 100 := by
    have := congrArg (· ^ 2) hx
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; nlinarith
  have him2 : x.im ^ 2 = 49 / 100 - x.re ^ 2 := by linarith
  have hxre_le : x.re ≤ 7 / 10 := by nlinarith [sq_nonneg x.im]
  have hxre_ge : -(7 / 10 : ℝ) ≤ x.re := by nlinarith [sq_nonneg x.im]
  have hev1 : ‖(denomFactor 3 1).eval x‖ ^ 2 =
      2087849 / 1000000 + 247 / 50 * x.re - 49 / 25 * x.re ^ 2 - 8 * x.re ^ 3 := by
    rw [denomFactor_eval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_zero, one_mul,
      Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im]
    calc (1 + x.re - ((x.re * x.re - x.im * x.im) * x.re -
            (x.re * x.im + x.im * x.re) * x.im)) *
          (1 + x.re - ((x.re * x.re - x.im * x.im) * x.re -
            (x.re * x.im + x.im * x.re) * x.im)) +
          (0 + x.im - ((x.re * x.re - x.im * x.im) * x.im +
            (x.re * x.im + x.im * x.re) * x.re)) *
          (0 + x.im - ((x.re * x.re - x.im * x.im) * x.im +
            (x.re * x.im + x.im * x.re) * x.re))
        = (1 + x.re - x.re ^ 3 + 3 * x.re * x.im ^ 2) ^ 2 +
            x.im ^ 2 * (1 - 3 * x.re ^ 2 + x.im ^ 2) ^ 2 := by ring
      _ = _ := by rw [him2]; ring
  have hbound : ‖(denomFactor 3 1).eval x‖ ^ 2 < 3359889 / 1000000 := by
    rw [hev1]
    have hdiff : 3359889 / 1000000 -
        (2087849 / 1000000 + 247 / 50 * x.re - 49 / 25 * x.re ^ 2 - 8 * x.re ^ 3) =
        (x.re - 3 / 8) ^ 2 * (8 * x.re + 199 / 25) + (-19 / 200 * x.re + 30533 / 200000) := by
      ring
    have hp1 : 0 ≤ (x.re - 3 / 8) ^ 2 * (8 * x.re + 199 / 25) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hp2 : 0 < -19 / 200 * x.re + 30533 / 200000 := by linarith
    linarith
  have hev2 : ‖(denomFactor 3 2).eval (-(7 / 10 : ℂ))‖ ^ 2 = 3359889 / 1000000 := by
    rw [denomFactor_eval, show (1 : ℂ) + (-(7 / 10 : ℂ)) ^ 2 - (-(7 / 10 : ℂ)) ^ 3 =
      ((1833 / 1000 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  nlinarith [norm_nonneg ((denomFactor 3 1).eval x),
    norm_nonneg ((denomFactor 3 2).eval (-(7 / 10 : ℂ)))]

/-- Disproof witness distinguishing `1 - x^a + x^m` from `1 + x^a - x^m` at
`m = 2`, `a = 1`, `x = 1/2`. -/
theorem denomFactorReal_two_one_sign_ne :
    (1 - (1 / 2 : ℝ) ^ 1 + (1 / 2 : ℝ) ^ 2) ≠ (denomFactorReal 2 1).eval (1 / 2) := by
  rw [denomFactorReal_eval]; norm_num

/-- Disproof witness showing `noMCongrSeries 2 * (1 - 2 X^2 - X^3 + X^4) ≠ 1 + X + X^2`. -/
theorem parityAltSeries_mul_denomPolyReal_two_ne_plus :
    noMCongrSeries 2 *
        ((1 - 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4 : Polynomial ℝ) :
          ℝ⟦X⟧) ≠ ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ) : ℝ⟦X⟧) := by
  intro h
  rw [parityAltSeries_mul_denomPolyReal_two] at h
  have hc := congrArg (PowerSeries.coeff 2) h
  simp only [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
  norm_num at hc

/-- Multivariate denominator polynomial `H_2(x, y, q)` of `F_2(x, y, q)`. -/
@[expose] def denomPolyTwoBivar (x y q : ℂ) : ℂ :=
  (1 - x ^ 2) ^ 2 - x ^ 3 * y ^ 2 - x * y * (1 - x ^ 2) * (1 + x) * q + x ^ 3 * y ^ 2 * q ^ 2

/-- Unfolding lemma for `denomPolyTwoBivar`. -/
theorem denomPolyTwoBivar_def (x y q : ℂ) :
    denomPolyTwoBivar x y q =
      (1 - x ^ 2) ^ 2 - x ^ 3 * y ^ 2 -
        x * y * (1 - x ^ 2) * (1 + x) * q + x ^ 3 * y ^ 2 * q ^ 2 := rfl

/-- Disproof witness evaluating at `(x, y, q) = (1/2, 1, 0)` to distinguish the subtracted and
added `x^2 y` terms in `H_2(x, y, q)`. -/
theorem denomPolyTwoBivar_sign_mismatch :
    let x : ℝ := 1 / 2
    let y : ℝ := 1
    let q : ℝ := 0
    (1 - x * y / (1 - x ^ 2 - x * y * (q - 1)) -
        x ^ 2 * y / (1 - x ^ 2 - x ^ 2 * y * (q - 1))) ≠
      (1 - x * y / (1 - x ^ 2 - x * y * (q - 1)) +
        x ^ 2 * y / (1 - x ^ 2 - x ^ 2 * y * (q - 1))) := by
  norm_num

/-- Exact characterization of the simultaneous vanishing locus of `denomPolyTwoBivar` and all
three partial derivatives in `ℂ³`: it is precisely `{(1, 0, q), (-1, 0, q) : q ∈ ℂ}`. -/
theorem denomPolyTwoBivar_singular_locus_iff (x y q : ℂ) :
    (denomPolyTwoBivar x y q = 0 ∧
      deriv (fun t ↦ denomPolyTwoBivar t y q) x = 0 ∧
      deriv (fun t ↦ denomPolyTwoBivar x t q) y = 0 ∧
      deriv (fun t ↦ denomPolyTwoBivar x y t) q = 0) ↔
    ((x = 1 ∨ x = -1) ∧ y = 0) := by
  constructor
  · rintro ⟨h0, _, hy, hq⟩
    have hy_deriv : HasDerivAt (fun t : ℂ ↦ denomPolyTwoBivar x t q)
        (-2 * x ^ 3 * y - x * (1 - x ^ 2) * (1 + x) * q + 2 * x ^ 3 * y * q ^ 2) y := by
      have hfun : (fun t : ℂ ↦ denomPolyTwoBivar x t q) = fun t ↦
          (1 - x ^ 2) ^ 2 + (-(x * (1 - x ^ 2) * (1 + x) * q)) * t +
            (x ^ 3 * (q ^ 2 - 1)) * t ^ 2 := by ext t; simp only [denomPolyTwoBivar_def]; ring
      rw [hfun]
      have hlin := ((hasDerivAt_const y ((1 - x ^ 2) ^ 2)).fun_add
        ((hasDerivAt_id y).const_mul (-(x * (1 - x ^ 2) * (1 + x) * q)))).fun_add
        ((hasDerivAt_pow 2 y).const_mul (x ^ 3 * (q ^ 2 - 1)))
      convert hlin using 1
      · ext t; simp
      · simp; ring
    have hq_deriv : HasDerivAt (fun t : ℂ ↦ denomPolyTwoBivar x y t)
        (-x * y * (1 - x ^ 2) * (1 + x) + 2 * x ^ 3 * y ^ 2 * q) q := by
      have hfun : (fun t : ℂ ↦ denomPolyTwoBivar x y t) = fun t ↦
          ((1 - x ^ 2) ^ 2 - x ^ 3 * y ^ 2) + (-(x * y * (1 - x ^ 2) * (1 + x))) * t +
            (x ^ 3 * y ^ 2) * t ^ 2 := by ext t; simp only [denomPolyTwoBivar_def]; ring
      rw [hfun]
      have hlin := ((hasDerivAt_const q ((1 - x ^ 2) ^ 2 - x ^ 3 * y ^ 2)).fun_add
        ((hasDerivAt_id q).const_mul (-(x * y * (1 - x ^ 2) * (1 + x))))).fun_add
        ((hasDerivAt_pow 2 q).const_mul (x ^ 3 * y ^ 2))
      convert hlin using 1
      · ext t; simp
      · simp; ring
    rw [hy_deriv.deriv] at hy
    rw [hq_deriv.deriv] at hq
    have hcomb : 2 * x ^ 3 * y ^ 2 = 0 := by linear_combination -(y * hy) + q * hq
    have hx_ne : x ≠ 0 := by intro hx0; subst hx0; simp [denomPolyTwoBivar_def] at h0
    rcases mul_eq_zero.mp hcomb with h2x | hy2
    · exact absurd ((mul_eq_zero.mp ((mul_eq_zero.mp h2x).resolve_left (by norm_num) |>
        fun h ↦ by simpa [pow_succ] using h)).resolve_right hx_ne) (by
          intro hx2; exact hx_ne (mul_self_eq_zero.mp (by simpa [sq] using hx2)))
    · have hy0 : y = 0 := mul_self_eq_zero.mp (by simpa [sq] using hy2)
      subst hy0
      simp only [denomPolyTwoBivar_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, zero_mul, add_zero] at h0
      have h1x2 : 1 - x ^ 2 = 0 := mul_self_eq_zero.mp (by simpa [sq] using h0)
      have hfac : (x - 1) * (x + 1) = 0 := by linear_combination -h1x2
      rcases mul_eq_zero.mp hfac with hx1 | hx1
      · exact ⟨Or.inl (sub_eq_zero.mp hx1), rfl⟩
      · exact ⟨Or.inr (eq_neg_of_add_eq_zero_left hx1), rfl⟩
  · rintro ⟨hx1 | hx1, rfl⟩
    · subst hx1
      refine ⟨by simp [denomPolyTwoBivar_def], ?_, ?_, ?_⟩
      · have hf : (fun t ↦ denomPolyTwoBivar t 0 q) = fun t ↦ (1 - t ^ 2) ^ 2 := by
          ext t; simp [denomPolyTwoBivar_def]
        rw [hf]
        have h1 : HasDerivAt (fun t : ℂ ↦ 1 - t ^ 2) (-(2 * 1)) 1 := by
          simpa using (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_pow 2 (1 : ℂ))
        simp [(h1.fun_pow 2).deriv]
      · have hf : (fun t ↦ denomPolyTwoBivar 1 t q) = fun t ↦ (q ^ 2 - 1) * t ^ 2 := by
          ext t; simp [denomPolyTwoBivar_def]; ring
        rw [hf]
        simp [((hasDerivAt_pow 2 (0 : ℂ)).const_mul (q ^ 2 - 1)).deriv]
      · have hf : (fun t ↦ denomPolyTwoBivar 1 0 t) = fun _ ↦ (0 : ℂ) := by
          ext t; simp [denomPolyTwoBivar_def]
        rw [hf]; simp
    · subst hx1
      refine ⟨by simp [denomPolyTwoBivar_def], ?_, ?_, ?_⟩
      · have hf : (fun t ↦ denomPolyTwoBivar t 0 q) = fun t ↦ (1 - t ^ 2) ^ 2 := by
          ext t; simp [denomPolyTwoBivar_def]
        rw [hf]
        have h1 : HasDerivAt (fun t : ℂ ↦ 1 - t ^ 2) (-(2 * (-1))) (-1) := by
          simpa using (hasDerivAt_const (-1 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_pow 2 (-1 : ℂ))
        simp [(h1.fun_pow 2).deriv]
      · have hf : (fun t ↦ denomPolyTwoBivar (-1) t q) = fun t ↦ (1 - q ^ 2) * t ^ 2 := by
          ext t; simp [denomPolyTwoBivar_def]; ring
        rw [hf]
        simp [((hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 - q ^ 2)).deriv]
      · have hf : (fun t ↦ denomPolyTwoBivar (-1) 0 t) = fun _ ↦ (0 : ℂ) := by
          ext t; simp [denomPolyTwoBivar_def]
        rw [hf]; simp

/-- At `(1, 0, q)`, `denomPolyTwoBivar` and all three partial derivatives vanish simultaneously
for every `q : ℂ`. -/
theorem denomPolyTwoBivar_singular_locus (q : ℂ) :
    denomPolyTwoBivar 1 0 q = 0 ∧
      deriv (fun x ↦ denomPolyTwoBivar x 0 q) 1 = 0 ∧
      deriv (fun y ↦ denomPolyTwoBivar 1 y q) 0 = 0 ∧
      deriv (fun t ↦ denomPolyTwoBivar 1 0 t) q = 0 :=
  (denomPolyTwoBivar_singular_locus_iff 1 0 q).mpr ⟨Or.inl rfl, rfl⟩

end Papers.arxiv_1307_7390
