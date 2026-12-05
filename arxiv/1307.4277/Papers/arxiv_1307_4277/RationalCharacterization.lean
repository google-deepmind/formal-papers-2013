module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, "Characterization of
   derivations through their actions on certain elementary functions", arXiv:1307.4277 (v1),
   https://arxiv.org/abs/1307.4277. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.KannappanKurepa
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_1307_4277.Regularity

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Characterization of Real Derivations Along Rational Functions (Theorem 1)

This module proves the full $\mathbf{GL}_2(\mathbb{Q})$ rational-function characterization of real
derivations cited as Theorem 1 (Gselmann 2013) in `main.tex`
(`arXiv:1307.4277v1`), completely under standard Lean axioms, together with a non-trivial
discontinuous witness showing that the hypotheses of Theorem 1 are satisfied by genuine non-linear
derivations.

## Main declarations

- `Papers.«arxiv-1307.4277».theorem1`:
  full formalization of Theorem 1 for every `n : ℤ` (`n ≠ 0`) and every
  `M : Matrix.GeneralLinearGroup (Fin 2) ℚ` satisfying the non-degeneracy conditions
  (`M.val 1 0 = 0 → n ≠ 1` and `M.val 1 1 = 0 → n ≠ -1`).
- `Papers.«arxiv-1307.4277».exists_nontrivial_witness_theorem1`:
  non-vacuity and sharpness witness exhibiting `n = 2`, a concrete `M ∈ GL (Fin 2) ℚ`, and
  discontinuous additive maps `f, g : ℝ →+ ℝ` satisfying all hypotheses of `theorem1` while
  failing to be `ℝ`-linear.

## Source correspondence

- `main.tex` (`arXiv:1307.4277v1`), Section 1:
  Theorem 1 (lines 183–212), proved here directly via elementary Vandermonde extraction and `C¹`
  diffeomorphism regularity transfer.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_1307_4277

/-! ### Elementary Algebraic, Diffeomorphism, and Vandermonde Helpers -/

private lemma bijOn_of_inv {η ξ : ℝ → ℝ} {U V : Set ℝ}
    (hη : MapsTo η U V) (hξ : MapsTo ξ V U)
    (hξη : ∀ u ∈ U, ξ (η u) = u) (hηξ : ∀ v ∈ V, η (ξ v) = v) :
    BijOn η U V ∧ BijOn ξ V U :=
  ⟨⟨hη, fun x hx y hy hxy ↦ by rw [← hξη x hx, ← hξη y hy, hxy],
      fun v hv ↦ ⟨ξ v, hξ hv, hηξ v hv⟩⟩,
   ⟨hξ, fun x hx y hy hxy ↦ by rw [← hηξ x hx, ← hηξ y hy, hxy],
      fun u hu ↦ ⟨η u, hη hu, hξη u hu⟩⟩⟩

private lemma isRegularOn_comp_inv {φ ξ η : ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hη : MapsTo η J I) (hξ : MapsTo ξ I J)
    (hξη : ∀ u ∈ J, ξ (η u) = u) (hηξ : ∀ v ∈ I, η (ξ v) = v)
    (hξ' : ∀ y ∈ I, DifferentiableAt ℝ ξ y) (hη' : ∀ u ∈ J, DifferentiableAt ℝ η u)
    (hφ : IsRegularOn φ I) : IsRegularOn (fun u ↦ φ (η u)) J :=
  have hb := bijOn_of_inv hη hξ hξη hηξ
  hφ.comp_of_bijOn_hasDerivAt hI hJ hb.2 hb.1 hξη
    (fun y hy ↦ (hξ' y hy).hasDerivAt) (fun u hu ↦ (hη' u hu).hasDerivAt)

private lemma isRegularOn_finset_sum_comp_inv {ι : Type*} (s : Finset ι) {φ : ℝ → ℝ}
    {D U : Set ℝ} (hU : IsOpen U) (V : ι → Set ℝ) (ξ η w : ι → ℝ → ℝ)
    (hV_open : ∀ i ∈ s, IsOpen (V i)) (hV_sub : ∀ i ∈ s, V i ⊆ D)
    (hη : ∀ i ∈ s, MapsTo (η i) U (V i)) (hξ : ∀ i ∈ s, MapsTo (ξ i) (V i) U)
    (hξη : ∀ i ∈ s, ∀ u ∈ U, ξ i (η i u) = u) (hηξ : ∀ i ∈ s, ∀ v ∈ V i, η i (ξ i v) = v)
    (hξ' : ∀ i ∈ s, ∀ y ∈ V i, DifferentiableAt ℝ (ξ i) y)
    (hη' : ∀ i ∈ s, ∀ u ∈ U, DifferentiableAt ℝ (η i) u)
    (hw : ∀ i ∈ s, ContinuousOn (w i) U) (hφ : IsRegularOn φ D) :
    IsRegularOn (fun u ↦ ∑ i ∈ s, w i u * φ (η i u)) U :=
  hφ.finset_sum_comp_bijOn_hasDerivAt s hU V ξ η (fun i ↦ deriv (ξ i)) (fun i ↦ deriv (η i)) w
    hV_open hV_sub
    (fun i hi ↦ (bijOn_of_inv (hη i hi) (hξ i hi) (hξη i hi) (hηξ i hi)).2)
    (fun i hi ↦ (bijOn_of_inv (hη i hi) (hξ i hi) (hξη i hi) (hηξ i hi)).1)
    hξη (fun i hi y hy ↦ (hξ' i hi y hy).hasDerivAt)
    (fun i hi u hu ↦ (hη' i hi u hu).hasDerivAt) hw

private def scaleAddHom (c : ℝ) (G : ℝ →+ ℝ) : ℝ →+ ℝ :=
  ⟨⟨fun x ↦ c * G x, by simp⟩, fun x y ↦ by dsimp; rw [map_add, mul_add]⟩

private lemma scaleAddHom_apply (c : ℝ) (G : ℝ →+ ℝ) (x : ℝ) : scaleAddHom c G x = c * G x := rfl

private def linearCombAddHom (a b : ℝ) (F H : ℝ →+ ℝ) : ℝ →+ ℝ :=
  ⟨⟨fun x ↦ a * F x + b * H x, by simp⟩, fun x y ↦ by dsimp; rw [map_add, map_add]; ring⟩

private lemma linearCombAddHom_apply (a b : ℝ) (F H : ℝ →+ ℝ) (x : ℝ) :
    linearCombAddHom a b F H x = a * F x + b * H x := rfl

private lemma addMonoidHom_ratCast_eq_zero {F : ℝ →+ ℝ} (hF1 : F 1 = 0) (q : ℚ) :
    F (q : ℝ) = 0 := by simpa [hF1] using Real.addMonoidHom_ratCast_mul F q 1

private lemma addMonoidHom_add_ratCast {F : ℝ →+ ℝ} (hF1 : F 1 = 0) (x : ℝ) (q : ℚ) :
    F (x + (q : ℝ)) = F x := by rw [map_add, addMonoidHom_ratCast_eq_zero hF1 q, add_zero]

private lemma addMonoidHom_inv_ratCast_mul (F : ℝ →+ ℝ) (q : ℚ) (x : ℝ) :
    F (((q : ℝ) * x)⁻¹) = (q : ℝ)⁻¹ * F x⁻¹ := by
  rw [mul_inv, show (q : ℝ)⁻¹ = ((q⁻¹ : ℚ) : ℝ) by push_cast; rfl,
    Real.addMonoidHom_ratCast_mul]

private lemma addMonoidHom_add_natCast_pow {F : ℝ →+ ℝ} (hF1 : F 1 = 0) (m : ℕ) (x : ℝ) (k : ℕ) :
    F ((x + (k : ℝ)) ^ m) =
      ∑ t : Fin m, (k : ℝ) ^ t.1 * ((m.choose t.1 : ℝ) * F (x ^ (m - t.1))) := by
  have hpow : (x + (k : ℝ)) ^ m = ∑ t ∈ Finset.range (m + 1),
      ((((k : ℚ) ^ t * (m.choose t : ℚ) : ℚ) : ℝ)) * x ^ (m - t) := by
    rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun t _ ↦ by push_cast; ring
  rw [hpow, map_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    addMonoidHom_ratCast_eq_zero hF1, add_zero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ by rw [Real.addMonoidHom_ratCast_mul]; push_cast; ring

private lemma addMonoidHom_one_add_natCast_mul_pow {F : ℝ →+ ℝ} (hF1 : F 1 = 0)
    (m : ℕ) (x : ℝ) (k : ℕ) :
    F ((1 + (k : ℝ) * x) ^ m) =
      ∑ j : Fin m, (k : ℝ) ^ (j.1 + 1) * ((m.choose (j.1 + 1) : ℝ) * F (x ^ (j.1 + 1))) := by
  have hpow : (1 + (k : ℝ) * x) ^ m = 1 + ∑ j ∈ Finset.range m,
      ((((k : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) : ℚ) : ℝ)) * x ^ (j + 1) := by
    rw [add_comm 1 _, add_pow, Finset.sum_range_succ', add_comm]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [hpow, map_add, hF1, zero_add, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.addMonoidHom_ratCast_mul]; push_cast; ring

private lemma isAdditiveDerivation_const_mul {F : ℝ → ℝ} (hF : Real.IsAdditiveDerivation F)
    (c : ℝ) : Real.IsAdditiveDerivation (fun x ↦ c * F x) :=
  ⟨fun x y ↦ by simp only [hF.1, mul_add], fun x y ↦ by simp only [hF.2]; ring⟩

private lemma isAdditiveDerivation_of_const_mul {F : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Real.IsAdditiveDerivation (fun x ↦ c * F x)) : Real.IsAdditiveDerivation F := by
  have h' := isAdditiveDerivation_const_mul h c⁻¹
  rwa [show (fun x ↦ c⁻¹ * (c * F x)) = F from funext fun x ↦ inv_mul_cancel_left₀ hc (F x)] at h'

private lemma eq_zero_of_isRegularOn_Ioo {K : ℝ →+ ℝ} (hK1 : K 1 = 0)
    {a b : ℝ} (hab : a < b) (hreg : IsRegularOn K (Ioo a b)) (x : ℝ) : K x = 0 := by
  have h := eq_mul_one_of_isRegularOn_Ioo hab hreg x; rw [hK1, zero_mul] at h; exact h

private lemma vandermonde_extract {m : ℕ} (v : Fin m → ℝ) (hv : Function.Injective v)
    (c h : Fin m → ℝ) (hh : ∀ i : Fin m, h i = ∑ j : Fin m, (v i) ^ j.1 * c j) (k : Fin m) :
    c k = ∑ i : Fin m, (Matrix.vandermonde v)⁻¹ k i * h i := by
  have hmul : (Matrix.vandermonde v)⁻¹ * Matrix.vandermonde v = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
  have hrhs : ∑ i : Fin m, (Matrix.vandermonde v)⁻¹ k i * h i =
      ∑ j : Fin m, ((Matrix.vandermonde v)⁻¹ * Matrix.vandermonde v) k j * c j := by
    simp_rw [hh, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.vandermonde_apply]; ring
  rw [hrhs, hmul, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Matrix.one_apply_ne (Ne.symm hjk)]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-! ### Helper 1: Positive Integer Power `m ≥ 2` on a Half-Line -/

private lemma derivation_of_pow_sub_mul_Ioi {F H : ℝ →+ ℝ} (hF1 : F 1 = 0) (hH1 : H 1 = 0)
    {m : ℕ} (hm : 2 ≤ m) {R : ℝ}
    (hreg : IsRegularOn (fun x ↦ F (x ^ m) - x ^ (m - 1) * H x) (Ioi R)) :
    Real.IsAdditiveDerivation F ∧ Real.IsAdditiveDerivation H := by
  let ψ : ℝ → ℝ := fun x ↦ F (x ^ m) - x ^ (m - 1) * H x
  let v : Fin m → ℝ := fun j ↦ (j.1 : ℝ)
  have hv : Function.Injective v := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  let C : Fin m → ℝ → ℝ := fun t x ↦
    (m.choose t.1 : ℝ) * F (x ^ (m - t.1)) - ((m - 1).choose t.1 : ℝ) * x ^ (m - 1 - t.1) * H x
  have hshift : ∀ (j : Fin m) (x : ℝ), ψ (x + v j) = ∑ t : Fin m, (v j) ^ t.1 * C t x := by
    intro j x
    have hHsh : H (x + (j.1 : ℝ)) = H x := by simpa using addMonoidHom_add_ratCast hH1 x (j.1 : ℚ)
    have h2 : (x + (j.1 : ℝ)) ^ (m - 1) * H (x + (j.1 : ℝ)) =
        ∑ t : Fin m, (j.1 : ℝ) ^ t.1 * (((m - 1).choose t.1 : ℝ) * x ^ (m - 1 - t.1) * H x) := by
      rw [hHsh, add_comm, add_pow, show m - 1 + 1 = m by omega,
        ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [ψ, v, C]
    rw [addMonoidHom_add_natCast_pow hF1 m x j.1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hC_reg : ∀ t : Fin m, IsRegularOn (C t) (Ioo (R + 1) (R + 2)) := fun t ↦ by
    have hcomb := hreg.finset_sum_comp_add_right (U := Ioo (R + 1) (R + 2)) Finset.univ isOpen_Ioi
      isOpen_Ioo v (fun j _ ↦ (Matrix.vandermonde v)⁻¹ t j)
      (fun j _ x hx ↦ by
        rw [mem_Ioo] at hx; change R < x + v j; linarith [hx.1, Nat.cast_nonneg (α := ℝ) j.1])
      (fun _ _ ↦ continuousOn_const)
    refine hcomb.congr measurableSet_Ioo fun x _ ↦
      (vandermonde_extract v hv (fun s ↦ C s x) (fun j ↦ ψ (x + v j)) (fun j ↦ hshift j x) t).symm
  have hH_eq : ∀ x : ℝ, H x = (m : ℝ) * F x := by
    let K : ℝ →+ ℝ := linearCombAddHom (m : ℝ) (-1) F H
    have hK_reg : IsRegularOn K (Ioo (R + 1) (R + 2)) := by
      refine (hC_reg ⟨m - 1, by omega⟩).congr measurableSet_Ioo fun x _ ↦ ?_
      have hc1 : m.choose (m - 1) = m := by
        rw [← Nat.choose_symm (by omega), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
      dsimp only [C]; rw [linearCombAddHom_apply, hc1, show m - (m - 1) = 1 by omega,
        Nat.sub_self, Nat.choose_self, pow_one, pow_zero]; simp; ring
    intro x
    have hKx := eq_zero_of_isRegularOn_Ioo (by simp [K, linearCombAddHom_apply, hF1, hH1])
      (by linarith) hK_reg x
    rw [linearCombAddHom_apply] at hKx; linarith
  have hF_sq : IsRegularOn (fun x ↦ F (x ^ 2) - 2 * x * F x) (Ioo (R + 1) (R + 2)) := by
    have hne : (m.choose 2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hm)).ne'
    refine ((hC_reg ⟨m - 2, by omega⟩).const_mul measurableSet_Ioo (m.choose 2 : ℝ)⁻¹).congr
      measurableSet_Ioo fun x _ ↦ ?_
    have hc2 : m.choose (m - 2) = m.choose 2 := by
      rw [← Nat.choose_symm (by omega), show m - (m - 2) = 2 by omega]
    have hc3 : (m - 1).choose (m - 2) = m - 1 := by
      rw [← Nat.choose_symm (by omega), show m - 1 - (m - 2) = 1 by omega, Nat.choose_one_right]
    have hnat : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    have hident : ((m - 1 : ℕ) : ℝ) * (m : ℝ) = 2 * (m.choose 2 : ℝ) := by
      exact_mod_cast (by linarith : (m - 1) * m = 2 * m.choose 2)
    dsimp only [C]; rw [hc2, hc3, show m - (m - 2) = 2 by omega, show m - 1 - (m - 2) = 1 by omega,
      pow_one, hH_eq x]
    rw [show (m.choose 2 : ℝ) * F (x ^ 2) - ((m - 1 : ℕ) : ℝ) * x * ((m : ℝ) * F x) =
        (m.choose 2 : ℝ) * (F (x ^ 2) - 2 * x * F x) by
      calc _ = (m.choose 2 : ℝ) * F (x ^ 2) - (((m - 1 : ℕ) : ℝ) * (m : ℝ)) * (x * F x) := by ring
        _ = (m.choose 2 : ℝ) * F (x ^ 2) - (2 * (m.choose 2 : ℝ)) * (x * F x) := by rw [hident]
        _ = _ := by ring, inv_mul_cancel_left₀ hne]
  have hFder : Real.IsAdditiveDerivation F := by
    simpa [hF1] using isAdditiveDerivation_sub_linear_of_sq_regularOn_Ioo (by linarith) hF_sq
  exact ⟨hFder, (funext hH_eq : (H : ℝ → ℝ) = _) ▸ isAdditiveDerivation_const_mul hFder (m : ℝ)⟩

/-! ### Helper 2: Reciprocal Equation on a Positive Open Interval -/

private lemma derivation_of_inv_add_sq_Ioo {F : ℝ →+ ℝ} (hF1 : F 1 = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hreg : IsRegularOn (fun y ↦ F y⁻¹ + y⁻¹ ^ 2 * F y) (Ioo a b)) :
    Real.IsAdditiveDerivation F := by
  let Ω : ℝ → ℝ := fun y ↦ F y⁻¹ + y⁻¹ ^ 2 * F y
  have hΩ_scale : ∀ (r : ℚ) (y : ℝ), r ≠ 0 → y ≠ 0 → (r : ℝ) * Ω ((r : ℝ) * y) = Ω y := by
    intro r y hr hy; dsimp only [Ω]
    rw [addMonoidHom_inv_ratCast_mul F r y, Real.addMonoidHom_ratCast_mul F r y]
    field_simp [Rat.cast_ne_zero.mpr hr, hy]
  obtain ⟨r₁, hr₁a, hr₁b⟩ := exists_rat_btwn hab
  obtain ⟨r₂, hr₂a, hr₂b⟩ := exists_rat_btwn (show a / 2 < b / 2 by linarith)
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := lt_trans ha hr₁a
  have hr₂_pos : (0 : ℝ) < (r₂ : ℝ) := by linarith
  have hr₁_ne : r₁ ≠ 0 := Rat.cast_ne_zero.mp hr₁_pos.ne'
  have hr₂_ne : r₂ ≠ 0 := Rat.cast_ne_zero.mp hr₂_pos.ne'
  let ε : ℝ := min (min ((r₁ : ℝ) - a) (b - (r₁ : ℝ))) (min (2 * (r₂ : ℝ) - a) (b - 2 * (r₂ : ℝ)))
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))
  have hε1 : ε ≤ (r₁ : ℝ) - a := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ b - (r₁ : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ 2 * (r₂ : ℝ) - a := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ b - 2 * (r₂ : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  let δ : ℝ := min (1 / 4) (min (ε / (2 * (r₁ : ℝ))) (ε / (8 * (r₂ : ℝ))))
  have hδ_pos : 0 < δ := lt_min (by norm_num)
    (lt_min (div_pos hε_pos (by positivity)) (div_pos hε_pos (by positivity)))
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_r₁ : 2 * (r₁ : ℝ) * δ ≤ ε := by
    have h1 : δ ≤ ε / (2 * (r₁ : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (r₁ : ℝ) by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  have hδ_r₂ : 8 * (r₂ : ℝ) * δ ≤ ε := by
    have h1 : δ ≤ ε / (8 * (r₂ : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 * (r₂ : ℝ) by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  let U : Set ℝ := Ioo (1 - δ) (1 + δ)
  let V : Option Bool → Set ℝ := fun i ↦ match i with
    | none => Ioo ((r₁ : ℝ) * (1 - δ)) ((r₁ : ℝ) * (1 + δ))
    | some false => Ioo ((r₂ : ℝ) * (2 - δ)) ((r₂ : ℝ) * (2 + δ))
    | some true => Ioo ((r₂ : ℝ) * ((1 - δ) ^ 2 + (1 - δ))) ((r₂ : ℝ) * ((1 + δ) ^ 2 + (1 + δ)))
  let η : Option Bool → ℝ → ℝ := fun i ↦ match i with
    | none => fun x ↦ (r₁ : ℝ) * x
    | some false => fun x ↦ (r₂ : ℝ) * (x + 1)
    | some true => fun x ↦ (r₂ : ℝ) * (x ^ 2 + x)
  let ξ : Option Bool → ℝ → ℝ := fun i ↦ match i with
    | none => fun y ↦ (r₁ : ℝ)⁻¹ * y
    | some false => fun y ↦ (r₂ : ℝ)⁻¹ * y - 1
    | some true => fun y ↦ (-1 + (1 + 4 * (r₂ : ℝ)⁻¹ * y) ^ ((2 : ℝ)⁻¹)) / 2
  let w : Option Bool → ℝ → ℝ := fun i ↦ match i with
    | none => fun x ↦ -(x ^ 2 * (x + 1) ^ 2 * (r₁ : ℝ))
    | some false => fun x ↦ x ^ 2 * (x + 1) ^ 2 * (r₂ : ℝ)
    | some true => fun x ↦ x ^ 2 * (x + 1) ^ 2 * (r₂ : ℝ)
  have hV_sub : ∀ i ∈ (Finset.univ : Finset (Option Bool)), V i ⊆ Ioo a b := by
    intro i _ y hy; rcases i with _ | _ | _ <;> rw [mem_Ioo] at hy ⊢
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
    · have hsq : (r₂ : ℝ) * δ ^ 2 ≤ (r₂ : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (by nlinarith) hr₂_pos.le
      have hsq0 : 0 ≤ (r₂ : ℝ) * δ ^ 2 := by positivity
      exact ⟨by nlinarith, by nlinarith⟩
  have hcomb := isRegularOn_finset_sum_comp_inv (U := U) (Finset.univ : Finset (Option Bool))
    isOpen_Ioo V ξ η w
    (fun i _ ↦ by rcases i with _ | _ | _ <;> exact isOpen_Ioo) hV_sub
    (fun i _ x hx ↦ by
      rw [mem_Ioo] at hx; rcases i with _ | _ | _
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨mul_lt_mul_of_pos_left (by nlinarith) hr₂_pos,
          mul_lt_mul_of_pos_left (by nlinarith) hr₂_pos⟩)
    (fun i _ y hy ↦ by
      rcases i with _ | _ | _
      · rw [mem_Ioo] at hy ⊢
        have h1 := mul_lt_mul_of_pos_left hy.1 (inv_pos.mpr hr₁_pos)
        have h2 := mul_lt_mul_of_pos_left hy.2 (inv_pos.mpr hr₁_pos)
        rw [inv_mul_cancel_left₀ hr₁_pos.ne'] at h1 h2; exact ⟨h1, h2⟩
      · rw [mem_Ioo] at hy ⊢
        have h1 := mul_lt_mul_of_pos_left hy.1 (inv_pos.mpr hr₂_pos)
        have h2 := mul_lt_mul_of_pos_left hy.2 (inv_pos.mpr hr₂_pos)
        rw [inv_mul_cancel_left₀ hr₂_pos.ne'] at h1 h2; exact ⟨by linarith, by linarith⟩
      · have hy_pos : 0 < y := lt_trans ha (hV_sub (some true) (Finset.mem_univ _) hy).1
        rw [mem_Ioo] at hy ⊢
        have h1 := mul_lt_mul_of_pos_left hy.1 (inv_pos.mpr hr₂_pos)
        have h2 := mul_lt_mul_of_pos_left hy.2 (inv_pos.mpr hr₂_pos)
        rw [inv_mul_cancel_left₀ hr₂_pos.ne'] at h1 h2
        have hr1 := Real.rpow_lt_rpow (sq_nonneg _)
          (show (2 * (1 - δ) + 1) ^ 2 < 1 + 4 * (r₂ : ℝ)⁻¹ * y by linarith)
          (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
        have hr2 := Real.rpow_lt_rpow (by positivity)
          (show 1 + 4 * (r₂ : ℝ)⁻¹ * y < (2 * (1 + δ) + 1) ^ 2 by linarith)
          (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
        rw [show (2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
          Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at hr1 hr2
        dsimp only [ξ]; norm_num at hr1 hr2
        exact ⟨by linarith, by linarith⟩)
    (fun i _ u hu ↦ by
      rw [mem_Ioo] at hu; rcases i with _ | _ | _
      · exact inv_mul_cancel_left₀ hr₁_pos.ne' u
      · dsimp [ξ, η]; rw [inv_mul_cancel_left₀ hr₂_pos.ne']; ring
      · dsimp [ξ, η]
        rw [show 1 + 4 * (r₂ : ℝ)⁻¹ * ((r₂ : ℝ) * (u ^ 2 + u)) = (2 * u + 1) ^ 2 by
            field_simp [hr₂_pos.ne']; ring,
          show (2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
          Real.pow_rpow_inv_natCast (by linarith) (by norm_num)]; ring)
    (fun i _ y hy ↦ by
      rcases i with _ | _ | _
      · exact mul_inv_cancel_left₀ hr₁_pos.ne' y
      · dsimp [ξ, η]; field_simp [hr₂_pos.ne']; ring
      · have hy_pos : 0 < y := lt_trans ha (hV_sub (some true) (Finset.mem_univ _) hy).1
        have hpos : 0 < 1 + 4 * (r₂ : ℝ)⁻¹ * y := by positivity
        dsimp [ξ, η]
        set s : ℝ := (1 + 4 * (r₂ : ℝ)⁻¹ * y) ^ ((2 : ℝ)⁻¹)
        have hs : s ^ 2 = 1 + 4 * (r₂ : ℝ)⁻¹ * y := by
          dsimp [s]; rw [show (2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.rpow_inv_natCast_pow hpos.le (by norm_num)
        rw [show ((-1 + s) / 2) ^ 2 + (-1 + s) / 2 = (s ^ 2 - 1) / 4 by ring, hs]
        field_simp [hr₂_pos.ne']; ring)
    (fun i _ y hy ↦ by
      rcases i with _ | _ | _
      · dsimp [ξ]; fun_prop
      · dsimp [ξ]; fun_prop
      · have hy_pos : 0 < y := lt_trans ha (hV_sub (some true) (Finset.mem_univ _) hy).1
        have hpos : 0 < 1 + 4 * (r₂ : ℝ)⁻¹ * y := by positivity
        have hlin : HasDerivAt (fun t ↦ 1 + 4 * (r₂ : ℝ)⁻¹ * t) (4 * (r₂ : ℝ)⁻¹) y := by
          simpa using ((hasDerivAt_id y).const_mul (4 * (r₂ : ℝ)⁻¹)).const_add 1
        exact (((hlin.rpow_const (Or.inl hpos.ne')).const_add (-1)).div_const 2).differentiableAt)
    (fun i _ x _ ↦ by rcases i with _ | _ | _ <;> dsimp [η] <;> fun_prop)
    (fun i _ ↦ by rcases i with _ | _ | _ <;> dsimp [w] <;> fun_prop)
    hreg
  have hsq_reg : IsRegularOn (fun x ↦ F (x ^ 2) - 2 * x * F x) U := by
    refine hcomb.congr measurableSet_Ioo fun x hx ↦ ?_
    rw [mem_Ioo] at hx; rw [Fintype.sum_option, Fintype.sum_bool]
    have hx_pos : 0 < x := by linarith
    have hx1_pos : 0 < x + 1 := by linarith
    have hx2_pos : 0 < x ^ 2 + x := by positivity
    change -(x ^ 2 * (x + 1) ^ 2 * (r₁ : ℝ)) * Ω ((r₁ : ℝ) * x) +
        (x ^ 2 * (x + 1) ^ 2 * (r₂ : ℝ) * Ω ((r₂ : ℝ) * (x ^ 2 + x)) +
          x ^ 2 * (x + 1) ^ 2 * (r₂ : ℝ) * Ω ((r₂ : ℝ) * (x + 1))) = F (x ^ 2) - 2 * x * F x
    have hsum : -(x ^ 2 * (x + 1) ^ 2 * (r₁ : ℝ)) * Ω ((r₁ : ℝ) * x) +
        (x ^ 2 * (x + 1) ^ 2 * (r₂ : ℝ) * Ω ((r₂ : ℝ) * (x ^ 2 + x)) +
          x ^ 2 * (x + 1) ^ 2 * (r₂ : ℝ) * Ω ((r₂ : ℝ) * (x + 1))) =
        x ^ 2 * (x + 1) ^ 2 * (Ω (x ^ 2 + x) - Ω x + Ω (x + 1)) := by
      calc _ = x ^ 2 * (x + 1) ^ 2 * ((r₂ : ℝ) * Ω ((r₂ : ℝ) * (x ^ 2 + x)) -
              (r₁ : ℝ) * Ω ((r₁ : ℝ) * x) + (r₂ : ℝ) * Ω ((r₂ : ℝ) * (x + 1))) := by ring
        _ = _ := by
          rw [hΩ_scale r₁ x hr₁_ne hx_pos.ne', hΩ_scale r₂ (x + 1) hr₂_ne hx1_pos.ne',
            hΩ_scale r₂ (x ^ 2 + x) hr₂_ne hx2_pos.ne']
    rw [hsum]; dsimp only [Ω]
    rw [show (x ^ 2 + x)⁻¹ = x⁻¹ - (x + 1)⁻¹ by field_simp [hx_pos.ne', hx1_pos.ne']; ring,
      map_sub, map_add, map_add, hF1, add_zero]
    field_simp [hx_pos.ne', hx1_pos.ne', hx2_pos.ne']; ring
  simpa [hF1] using isAdditiveDerivation_sub_linear_of_sq_regularOn_Ioo (by linarith) hsq_reg

/-! ### Helper 3: Negative Integer Power `-m` (`m ≥ 1`) on `(0, ∞)` -/

private lemma derivation_of_neg_pow_sub_mul_Ioi {F H : ℝ →+ ℝ} (hF1 : F 1 = 0) (hH1 : H 1 = 0)
    {m : ℕ} (hm : 1 ≤ m)
    (hreg : IsRegularOn (fun x ↦ F (x ^ (-(m : ℤ))) - x ^ (-(m : ℤ) - 1) * H x) (Ioi 0)) :
    Real.IsAdditiveDerivation F ∧ Real.IsAdditiveDerivation H := by
  let Ψ : ℝ → ℝ := fun x ↦ F (x ^ (-(m : ℤ))) - x ^ (-(m : ℤ) - 1) * H x
  have hΨ_pos : ∀ x : ℝ, 0 < x → Ψ x = F (x⁻¹ ^ m) - x⁻¹ ^ (m + 1) * H x := fun x _ ↦ by
    dsimp only [Ψ]; rw [zpow_neg, zpow_natCast, inv_pow,
      show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
  let v : Fin m → ℝ := fun s ↦ ((s.1 + 1 : ℕ) : ℝ)
  have hv : Function.Injective v := fun _ _ h ↦ Fin.ext (by have := Nat.cast_injective h; omega)
  have hv_pos : ∀ s : Fin m, 0 < v s := fun s ↦ Nat.cast_pos.mpr (Nat.succ_pos s.1)
  let C : Fin m → ℝ → ℝ := fun j z ↦
    (m.choose j.1 : ℝ) * F (z ^ (m - j.1)) +
      (m.choose (j.1 + 1) : ℝ) * z ^ (m + 1) * F (z⁻¹ ^ (j.1 + 1))
  have hcomb_eq : ∀ (s : Fin m) (z : ℝ), 0 < z →
      Ψ ((z + v s)⁻¹) + z ^ (m + 1) / v s * Ψ (z / (z + v s)) =
        ∑ j : Fin m, (v s) ^ j.1 * C j z := by
    intro s z hz
    have hvs := hv_pos s; have hB : 0 < z + v s := by linarith
    have h1 : Ψ ((z + v s)⁻¹) =
        (∑ j : Fin m, (v s) ^ j.1 * ((m.choose j.1 : ℝ) * F (z ^ (m - j.1)))) -
          (z + v s) ^ (m + 1) * H (z + v s)⁻¹ := by
      rw [hΨ_pos _ (inv_pos.mpr hB), inv_inv]
      simpa [v] using congrArg (· - (z + v s) ^ (m + 1) * H (z + v s)⁻¹)
        (addMonoidHom_add_natCast_pow hF1 m z (s.1 + 1))
    have hHfrac : H (z / (z + v s)) = -v s * H (z + v s)⁻¹ := by
      rw [show z / (z + v s) = 1 + ((-((s.1 + 1 : ℕ) : ℚ) : ℚ) : ℝ) * (z + v s)⁻¹ by
        dsimp only [v]; push_cast; field_simp [hB.ne']; ring,
        map_add, hH1, zero_add, Real.addMonoidHom_ratCast_mul]
      dsimp only [v]; push_cast; ring
    have hFfrac : F ((z / (z + v s))⁻¹ ^ m) =
        ∑ j : Fin m, (v s) ^ (j.1 + 1) * ((m.choose (j.1 + 1) : ℝ) * F (z⁻¹ ^ (j.1 + 1))) := by
      rw [show (z / (z + v s))⁻¹ = 1 + ((s.1 + 1 : ℕ) : ℝ) * z⁻¹ by
        dsimp only [v]; field_simp [hz.ne', hB.ne'],
        addMonoidHom_one_add_natCast_mul_pow hF1 m z⁻¹ (s.1 + 1)]
    have h2 : z ^ (m + 1) / v s * Ψ (z / (z + v s)) =
        (∑ j : Fin m, (v s) ^ j.1 *
          ((m.choose (j.1 + 1) : ℝ) * z ^ (m + 1) * F (z⁻¹ ^ (j.1 + 1)))) +
          (z + v s) ^ (m + 1) * H (z + v s)⁻¹ := by
      rw [hΨ_pos _ (div_pos hz hB), hFfrac, hHfrac, mul_sub, Finset.mul_sum]
      have hsum_eq : ∑ j : Fin m, z ^ (m + 1) / v s *
          ((v s) ^ (j.1 + 1) * ((m.choose (j.1 + 1) : ℝ) * F (z⁻¹ ^ (j.1 + 1)))) =
          ∑ j : Fin m, (v s) ^ j.1 *
            ((m.choose (j.1 + 1) : ℝ) * z ^ (m + 1) * F (z⁻¹ ^ (j.1 + 1))) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ (v s)]; field_simp [hvs.ne']
      have htail : z ^ (m + 1) / v s * ((z / (z + v s))⁻¹ ^ (m + 1) * (-v s * H (z + v s)⁻¹)) =
          -((z + v s) ^ (m + 1) * H (z + v s)⁻¹) := by
        rw [inv_div, div_pow]; field_simp [hz.ne', hvs.ne']
      rw [hsum_eq, htail, sub_neg_eq_add]
    rw [h1, h2, sub_add_add_cancel, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [C]; ring
  let c : Fin m → ℝ := fun s ↦ (Matrix.vandermonde v)⁻¹ ⟨m - 1, by omega⟩ s
  let ι := Option (Fin m ⊕ Fin m)
  let U : Set ℝ := Ioo 1 2
  let V : ι → Set ℝ := fun idx ↦ match idx with
    | none => Ioo 1 2
    | some (Sum.inl s) => Ioo ((2 + v s)⁻¹) ((1 + v s)⁻¹)
    | some (Sum.inr s) => Ioo (1 / (1 + v s)) (2 / (2 + v s))
  let η : ι → ℝ → ℝ := fun idx ↦ match idx with
    | none => id | some (Sum.inl s) => fun z ↦ (z + v s)⁻¹
    | some (Sum.inr s) => fun z ↦ z / (z + v s)
  let ξ : ι → ℝ → ℝ := fun idx ↦ match idx with
    | none => id | some (Sum.inl s) => fun y ↦ y⁻¹ - v s
    | some (Sum.inr s) => fun y ↦ v s * y / (1 - y)
  let w : ι → ℝ → ℝ := fun idx ↦ match idx with
    | none => fun z ↦ -(z ^ (m + 1)) | some (Sum.inl s) => fun _ ↦ c s
    | some (Sum.inr s) => fun z ↦ c s * z ^ (m + 1) / v s
  have hsum_reg := isRegularOn_finset_sum_comp_inv (U := U) (Finset.univ : Finset ι)
    isOpen_Ioo V ξ η w
    (fun idx _ ↦ by rcases idx with _ | s | s <;> exact isOpen_Ioo)
    (fun idx _ y hy ↦ by
      rcases idx with _ | s | s
      · exact lt_trans zero_lt_one hy.1
      · exact lt_trans (inv_pos.mpr (by linarith [hv_pos s])) hy.1
      · exact lt_trans (div_pos zero_lt_one (by linarith [hv_pos s])) hy.1)
    (fun idx _ z hz ↦ by
      rw [mem_Ioo] at hz; rcases idx with _ | s | s
      · exact hz
      · exact ⟨inv_strictAnti₀ (by linarith [hv_pos s]) (by linarith),
          inv_strictAnti₀ (by linarith [hv_pos s]) (by linarith)⟩
      · have hvs := hv_pos s
        exact ⟨(div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith),
          (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)⟩)
    (fun idx _ y hy ↦ by
      rcases idx with _ | s | s
      · exact hy
      · have hvs := hv_pos s; rw [mem_Ioo] at hy ⊢
        have hy_pos : 0 < y := lt_trans (inv_pos.mpr (by linarith)) hy.1
        have h1 : 1 + v s < y⁻¹ := by simpa using inv_strictAnti₀ hy_pos hy.2
        have h2 : y⁻¹ < 2 + v s := by simpa using inv_strictAnti₀ (inv_pos.mpr (by linarith)) hy.1
        exact ⟨by linarith, by linarith⟩
      · have hvs := hv_pos s; rw [mem_Ioo] at hy ⊢
        have hy1 := (div_lt_iff₀ (by linarith : 0 < 1 + v s)).mp hy.1
        have hy2 := (lt_div_iff₀ (by linarith : 0 < 2 + v s)).mp hy.2
        have h1y : 0 < 1 - y := by nlinarith
        exact ⟨(lt_div_iff₀ h1y).mpr (by linarith), (div_lt_iff₀ h1y).mpr (by linarith)⟩)
    (fun idx _ z hz ↦ by
      rcases idx with _ | s | s
      · rfl
      · dsimp [ξ, η]; rw [inv_inv]; ring
      · have hvs := hv_pos s; rw [mem_Ioo] at hz; have hzB : z + v s ≠ 0 := by linarith
        dsimp [ξ, η]; rw [show 1 - z / (z + v s) = v s / (z + v s) by field_simp [hzB]; ring]
        field_simp [hzB, hvs.ne'])
    (fun idx _ y hy ↦ by
      rcases idx with _ | s | s
      · rfl
      · dsimp [ξ, η]; rw [sub_add_cancel, inv_inv]
      · have hvs := hv_pos s; rw [mem_Ioo] at hy
        have hy2 := (lt_div_iff₀ (by linarith : 0 < 2 + v s)).mp hy.2
        have h1y : 1 - y ≠ 0 := by nlinarith
        dsimp [ξ, η]; rw [show v s * y / (1 - y) + v s = v s / (1 - y) by field_simp [h1y]; ring]
        field_simp [h1y, hvs.ne'])
    (fun idx _ y hy ↦ by
      rcases idx with _ | s | s
      · dsimp [ξ]; fun_prop
      · have hy_ne : y ≠ 0 := (lt_trans (inv_pos.mpr (by linarith [hv_pos s])) hy.1).ne'
        dsimp [ξ]; fun_prop (disch := assumption)
      · have hvs := hv_pos s; rw [mem_Ioo] at hy
        have hy2 := (lt_div_iff₀ (by linarith : 0 < 2 + v s)).mp hy.2
        have h1y : 1 - y ≠ 0 := by nlinarith
        dsimp [ξ]; fun_prop (disch := assumption))
    (fun idx _ z hz ↦ by
      rcases idx with _ | s | s
      · dsimp [η]; fun_prop
      · have hzB : z + v s ≠ 0 := by rw [mem_Ioo] at hz; linarith [hv_pos s]
        dsimp [η]; fun_prop (disch := assumption)
      · have hzB : z + v s ≠ 0 := by rw [mem_Ioo] at hz; linarith [hv_pos s]
        dsimp [η]; fun_prop (disch := assumption))
    (fun idx _ ↦ by rcases idx with _ | s | s <;> dsimp [w] <;> fun_prop)
    hreg
  have hH_eq : ∀ z : ℝ, H z = -(m : ℝ) * F z := by
    let K : ℝ →+ ℝ := linearCombAddHom (m : ℝ) 1 F H
    have hK_reg : IsRegularOn K U := by
      refine hsum_reg.congr measurableSet_Ioo fun z hz ↦ ?_
      have hz_pos : 0 < z := lt_trans zero_lt_one hz.1
      rw [Fintype.sum_option, Fintype.sum_sum_type, linearCombAddHom_apply]
      have hC_last := vandermonde_extract v hv (fun j ↦ C j z)
        (fun s ↦ Ψ ((z + v s)⁻¹) + z ^ (m + 1) / v s * Ψ (z / (z + v s)))
        (fun s ↦ hcomb_eq s z hz_pos) ⟨m - 1, by omega⟩
      have hC_eval : C ⟨m - 1, by omega⟩ z = (m : ℝ) * F z + z ^ (m + 1) * F (z⁻¹ ^ m) := by
        dsimp only [C]
        have hc1 : m.choose (m - 1) = m := by
          rw [← Nat.choose_symm (by omega), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
        rw [hc1, show m - (m - 1) = 1 by omega, show m - 1 + 1 = m by omega,
          Nat.choose_self, pow_one]; simp
      have hsplit : ∑ s : Fin m, c s * (Ψ ((z + v s)⁻¹) + z ^ (m + 1) / v s * Ψ (z / (z + v s))) =
          (∑ s : Fin m, c s * Ψ ((z + v s)⁻¹)) +
            ∑ s : Fin m, c s * z ^ (m + 1) / v s * Ψ (z / (z + v s)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hΨz : z ^ (m + 1) * Ψ z = z ^ (m + 1) * F (z⁻¹ ^ m) - H z := by
        rw [hΨ_pos z hz_pos, mul_sub]
        congr 1; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_pos.ne', one_pow, one_mul]
      change -(z ^ (m + 1)) * Ψ z +
          ((∑ s : Fin m, c s * Ψ ((z + v s)⁻¹)) +
            ∑ s : Fin m, c s * z ^ (m + 1) / v s * Ψ (z / (z + v s))) = (m : ℝ) * F z + 1 * H z
      linarith
    intro z
    have hKz := eq_zero_of_isRegularOn_Ioo (by simp [K, linearCombAddHom_apply, hF1, hH1])
      (by norm_num) hK_reg z
    rw [linearCombAddHom_apply] at hKz; linarith
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · have hinv_reg : IsRegularOn (fun y ↦ F y⁻¹ + y⁻¹ ^ 2 * F y) (Ioo 1 2) := by
      refine (hreg.mono (U := Ioo 1 2) fun x hx ↦ lt_trans zero_lt_one hx.1).congr
        measurableSet_Ioo fun x hx ↦ ?_
      change Ψ x = F x⁻¹ + x⁻¹ ^ 2 * F x
      rw [hΨ_pos x (lt_trans zero_lt_one hx.1), hH_eq x]; simp
    have hFder := derivation_of_inv_add_sq_Ioo hF1 zero_lt_one (by norm_num) hinv_reg
    exact ⟨hFder, (funext fun x ↦ by rw [hH_eq x]; ring : (H : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * F x) ▸
      isAdditiveDerivation_const_mul hFder (-1)⟩
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let η₂ : Bool → ℝ → ℝ := fun b ↦ if b then fun x ↦ x ^ (-(m : ℝ)) else id
    let ξ₂ : Bool → ℝ → ℝ := fun b ↦ if b then fun y ↦ y ^ (-(m : ℝ)⁻¹) else id
    let w₂ : Bool → ℝ → ℝ := fun b ↦ if b then fun _ ↦ 1 else fun x ↦ -((m : ℝ) * x ^ (m ^ 2 + m))
    have hcomb := isRegularOn_finset_sum_comp_inv (U := Ioi 0) (Finset.univ : Finset Bool)
      isOpen_Ioi (fun _ ↦ Ioi 0) ξ₂ η₂ w₂ (fun _ _ ↦ isOpen_Ioi) (fun _ _ ↦ Subset.rfl)
      (fun b _ x hx ↦ by cases b <;> [exact hx; exact Real.rpow_pos_of_pos hx _])
      (fun b _ y hy ↦ by cases b <;> [exact hy; exact Real.rpow_pos_of_pos hy _])
      (fun b _ x hx ↦ by
        cases b
        · rfl
        · dsimp [ξ₂, η₂]; rw [← Real.rpow_mul hx.le, neg_mul_neg, mul_inv_cancel₀ hm_ne,
            Real.rpow_one])
      (fun b _ y hy ↦ by
        cases b
        · rfl
        · dsimp [ξ₂, η₂]; rw [← Real.rpow_mul hy.le, neg_mul_neg, inv_mul_cancel₀ hm_ne,
            Real.rpow_one])
      (fun b _ y hy ↦ by
        cases b
        · exact differentiableAt_id
        · exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).differentiableAt)
      (fun b _ x hx ↦ by
        cases b
        · exact differentiableAt_id
        · exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt)
      (fun b _ ↦ by
        cases b
        · dsimp [w₂]; fun_prop
        · exact continuousOn_const)
      hreg
    have hpos_reg : IsRegularOn
        (fun x ↦ F (x ^ (m ^ 2)) - x ^ (m ^ 2 - 1) * (scaleAddHom (m ^ 2 : ℝ) F) x) (Ioi 0) := by
      refine hcomb.congr measurableSet_Ioi fun x hx ↦ ?_
      rw [Fintype.sum_bool, scaleAddHom_apply]
      change 1 * Ψ (x ^ (-(m : ℝ))) + -((m : ℝ) * x ^ (m ^ 2 + m)) * Ψ x =
        F (x ^ (m ^ 2)) - x ^ (m ^ 2 - 1) * ((m ^ 2 : ℝ) * F x)
      rw [one_mul, show x ^ (-(m : ℝ)) = x ^ (-(m : ℤ)) by rw [← Real.rpow_intCast]; push_cast; rfl]
      have hpow1 : (x ^ (-(m : ℤ))) ^ (-(m : ℤ)) = x ^ (m ^ 2) := by
        rw [← zpow_mul, neg_mul_neg, ← Nat.cast_mul, zpow_natCast, sq]
      have hpow2 : (x ^ (-(m : ℤ))) ^ (-(m : ℤ) - 1) = x ^ (m ^ 2 + m) := by
        rw [← zpow_mul, show -(m : ℤ) * (-(m : ℤ) - 1) = ((m ^ 2 + m : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast]
      have hpow3 : x ^ (m ^ 2 + m) * x ^ (-(m : ℤ) - 1) = x ^ (m ^ 2 - 1) := by
        rw [← zpow_natCast x (m ^ 2 + m), ← zpow_add₀ hx.ne',
          show ((m ^ 2 + m : ℕ) : ℤ) + (-(m : ℤ) - 1) = ((m ^ 2 - 1 : ℕ) : ℤ) by
            have : 1 ≤ m ^ 2 := by nlinarith
            omega, zpow_natCast]
      dsimp only [Ψ]; rw [hpow1, hpow2, hH_eq (x ^ (-(m : ℤ))), hH_eq x]
      calc _ = F (x ^ (m ^ 2)) - (m : ℝ) ^ 2 * (x ^ (m ^ 2 + m) * x ^ (-(m : ℤ) - 1)) * F x := by
            ring
        _ = F (x ^ (m ^ 2)) - (m : ℝ) ^ 2 * x ^ (m ^ 2 - 1) * F x := by rw [hpow3]
        _ = _ := by ring
    have hFder := (derivation_of_pow_sub_mul_Ioi hF1 (by simp [scaleAddHom_apply, hF1])
      (by nlinarith) hpos_reg).1
    exact ⟨hFder,
      (funext hH_eq : (H : ℝ → ℝ) = _) ▸ isAdditiveDerivation_const_mul hFder (-(m : ℝ))⟩

/-! ### Helper 4: Shifted Reciprocal Power `(x ^ m + α)⁻¹` (`m ≥ 1`, `α ≠ 0`) -/

private lemma derivation_of_inv_pow_add_rat_Ioi {F H : ℝ →+ ℝ} (hF1 : F 1 = 0) (hH1 : H 1 = 0)
    {m : ℕ} (hm : 1 ≤ m) {α : ℚ} (hα : α ≠ 0) {R : ℝ} (hR : 1 ≤ R) (hRα : |(α : ℝ)| < R ^ m)
    (hreg : IsRegularOn
      (fun x ↦ F (x ^ m + (α : ℝ))⁻¹ - x ^ (m - 1) * H x / (x ^ m + (α : ℝ)) ^ 2) (Ioi R)) :
    Real.IsAdditiveDerivation F ∧ Real.IsAdditiveDerivation H := by
  let Φ : ℝ → ℝ := fun x ↦ F (x ^ m + (α : ℝ))⁻¹ - x ^ (m - 1) * H x / (x ^ m + (α : ℝ)) ^ 2
  have hR_pos : 0 < R := by linarith
  have hm_ne : m ≠ 0 := by omega
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let q : ℚ := (2 : ℚ) ^ m
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by
    dsimp only [q]; push_cast
    exact (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hm)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let Θ : ℝ → ℝ := fun u ↦
    ((q : ℝ) * u + (α : ℝ)) ^ 2 / (q : ℝ) * F ((q : ℝ) * u + (α : ℝ))⁻¹ -
      (u + (α : ℝ)) ^ 2 * F (u + (α : ℝ))⁻¹
  have hΘ_reg : IsRegularOn Θ (Ioi (R ^ m)) := by
    let V : Bool → Set ℝ := fun b ↦ cond b (Ioi (2 * R)) (Ioi R)
    let η : Bool → ℝ → ℝ := fun b ↦ cond b (fun u ↦ 2 * u ^ (m : ℝ)⁻¹) (fun u ↦ u ^ (m : ℝ)⁻¹)
    let ξ : Bool → ℝ → ℝ := fun b ↦ cond b (fun y ↦ (y / 2) ^ m) (fun y ↦ y ^ m)
    let w : Bool → ℝ → ℝ := fun b ↦
      cond b (fun u ↦ ((q : ℝ) * u + (α : ℝ)) ^ 2 / (q : ℝ)) (fun u ↦ -((u + (α : ℝ)) ^ 2))
    have hcomb := isRegularOn_finset_sum_comp_inv (U := Ioi (R ^ m)) (Finset.univ : Finset Bool)
      isOpen_Ioi V ξ η w
      (fun b _ ↦ by cases b <;> exact isOpen_Ioi)
      (fun b _ y hy ↦ by
        cases b
        · exact hy
        · dsimp only [V, cond] at hy; rw [mem_Ioi] at hy ⊢; linarith)
      (fun b _ u hu ↦ by
        have h1 := Real.rpow_lt_rpow (by positivity) hu (inv_pos.mpr hm_r_pos)
        rw [Real.pow_rpow_inv_natCast hR_pos.le hm_ne] at h1
        cases b
        · exact h1
        · change 2 * R < 2 * u ^ (m : ℝ)⁻¹; linarith)
      (fun b _ y hy ↦ by
        cases b
        · exact pow_lt_pow_left₀ hy hR_pos.le hm_ne
        · dsimp only [V, cond] at hy; rw [mem_Ioi] at hy
          exact pow_lt_pow_left₀ (by linarith) hR_pos.le hm_ne)
      (fun b _ u hu ↦ by
        have hu_pos : 0 < u := lt_trans (by positivity) hu
        cases b
        · exact Real.rpow_inv_natCast_pow hu_pos.le hm_ne
        · dsimp [ξ, η, cond]; rw [mul_div_cancel_left₀ _ (by norm_num)]
          exact Real.rpow_inv_natCast_pow hu_pos.le hm_ne)
      (fun b _ y hy ↦ by
        cases b
        · exact Real.pow_rpow_inv_natCast (lt_trans hR_pos hy).le hm_ne
        · dsimp only [V, cond] at hy; rw [mem_Ioi] at hy; dsimp [ξ, η, cond]
          rw [Real.pow_rpow_inv_natCast (by linarith) hm_ne]; ring)
      (fun b _ y _ ↦ by cases b <;> dsimp [ξ, cond] <;> fun_prop)
      (fun b _ u hu ↦ by
        have hu_pos : 0 < u := lt_trans (by positivity) hu
        cases b
        · exact (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).differentiableAt
        · exact ((Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).const_mul 2).differentiableAt)
      (fun b _ ↦ by cases b <;> dsimp [w, cond] <;> fun_prop)
      hreg
    refine hcomb.congr measurableSet_Ioi fun u hu ↦ ?_
    rw [mem_Ioi] at hu; rw [Fintype.sum_bool]
    have hu_pos : 0 < u := lt_trans (by positivity) hu
    let x : ℝ := u ^ (m : ℝ)⁻¹
    have hxm : x ^ m = u := Real.rpow_inv_natCast_pow hu_pos.le hm_ne
    have h2xm : (2 * x) ^ m = (q : ℝ) * u := by rw [mul_pow, hxm]; dsimp [q]; push_cast; rfl
    have h2xH : (2 * x) ^ (m - 1) * H (2 * x) = (q : ℝ) * (x ^ (m - 1) * H x) := by
      rw [mul_pow, show H (2 * x) = 2 * H x by simpa using Real.addMonoidHom_ratCast_mul H 2 x]
      have hpow2 : (2 : ℝ) ^ (m - 1) * 2 = (q : ℝ) := by
        dsimp [q]; push_cast; rw [← pow_succ, show m - 1 + 1 = m by omega]
      calc _ = ((2 : ℝ) ^ (m - 1) * 2) * (x ^ (m - 1) * H x) := by ring
        _ = _ := by rw [hpow2]
    have hden1 : u + (α : ℝ) ≠ 0 := by linarith [neg_le_abs (α : ℝ)]
    have hden2 : (q : ℝ) * u + (α : ℝ) ≠ 0 := by nlinarith [neg_le_abs (α : ℝ)]
    change ((q : ℝ) * u + (α : ℝ)) ^ 2 / (q : ℝ) * Φ (2 * x) + -((u + (α : ℝ)) ^ 2) * Φ x = Θ u
    dsimp only [Φ, Θ]; rw [h2xm, h2xH, hxm]; field_simp [hq_pos.ne', hden1, hden2]; ring
  let γ : ℚ := (1 - q) / q * α
  have hγ_ne : γ ≠ 0 := mul_ne_zero (div_ne_zero (fun h ↦ by
    have : (1 : ℝ) - (q : ℝ) = 0 := by exact_mod_cast h
    linarith) (Rat.cast_ne_zero.mp hq_pos.ne')) hα
  let R₁ : ℝ := R ^ m + |(α : ℝ)|
  have hR₁_pos : 0 < R₁ := by positivity
  let Ψ₁ : ℝ → ℝ := fun v ↦ (v + (γ : ℝ)) ^ 2 * F (v + (γ : ℝ))⁻¹ - v ^ 2 * F v⁻¹
  have hΨ₁_reg : IsRegularOn Ψ₁ (Ioi R₁) := by
    refine ((hΘ_reg.comp_add_right isOpen_Ioi (-(α : ℝ))).mono (U := Ioi R₁) fun v hv ↦ by
      rw [mem_Ioi] at hv; change R ^ m < v + -(α : ℝ)
      dsimp only [R₁] at hv; linarith [le_abs_self (α : ℝ)]).congr measurableSet_Ioi fun v _ ↦ ?_
    dsimp only [Θ, Ψ₁]
    rw [show (q : ℝ) * (v + -(α : ℝ)) + (α : ℝ) = (q : ℝ) * (v + (γ : ℝ)) by
        dsimp only [γ]; push_cast; field_simp [hq_pos.ne']; ring,
      addMonoidHom_inv_ratCast_mul F q (v + (γ : ℝ)), show v + -(α : ℝ) + (α : ℝ) = v by ring]
    field_simp [hq_pos.ne']
  let R₂ : ℝ := R₁ / |(γ : ℝ)| + 1
  have hR₂_gt : 1 < R₂ := by
    dsimp only [R₂]; linarith [div_pos hR₁_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr hγ_ne))]
  let Λ : ℝ → ℝ := fun w ↦ (w + 1) ^ 2 * F (w + 1)⁻¹ - w ^ 2 * F w⁻¹
  have hΛ_reg : IsRegularOn Λ (Ioi R₂) := by
    rcases lt_or_gt_of_ne (Rat.cast_ne_zero (α := ℝ).mpr hγ_ne) with hγ_neg | hγ_pos
    · let t : ℚ := -γ
      have ht_eq : (t : ℝ) = -(γ : ℝ) := by dsimp [t]; push_cast; rfl
      have ht_pos : (0 : ℝ) < (t : ℝ) := ht_eq ▸ neg_pos.mpr hγ_neg
      have hpre_open : IsOpen ((fun z ↦ (t : ℝ) * z) ⁻¹' Ioi R₁) :=
        (continuous_const.mul continuous_id).isOpen_preimage _ isOpen_Ioi
      have h2 := ((hΨ₁_reg.comp_mul_left isOpen_Ioi ht_pos.ne').comp_add_right hpre_open 1).mono
        (U := Ioi R₂) fun w hw ↦ by
          rw [mem_Ioi] at hw; change R₁ < (t : ℝ) * (w + 1)
          dsimp only [R₂] at hw; rw [abs_of_neg hγ_neg, ← ht_eq] at hw
          have hmul := mul_lt_mul_of_pos_left hw ht_pos
          rw [mul_add, mul_div_cancel₀ _ ht_pos.ne'] at hmul; linarith
      refine (h2.const_mul measurableSet_Ioi (-(t : ℝ))⁻¹).congr measurableSet_Ioi fun w _ ↦ ?_
      dsimp only [Ψ₁, Λ]
      rw [show (t : ℝ) * (w + 1) + (γ : ℝ) = (t : ℝ) * w by rw [ht_eq]; ring,
        addMonoidHom_inv_ratCast_mul F t w, addMonoidHom_inv_ratCast_mul F t (w + 1)]
      field_simp [ht_pos.ne']; ring
    · have h1 := (hΨ₁_reg.comp_mul_left isOpen_Ioi hγ_pos.ne').mono (U := Ioi R₂) fun w hw ↦ by
        rw [mem_Ioi] at hw; change R₁ < (γ : ℝ) * w
        dsimp only [R₂] at hw; rw [abs_of_pos hγ_pos] at hw
        have hmul := mul_lt_mul_of_pos_left hw hγ_pos
        rw [mul_add, mul_div_cancel₀ _ hγ_pos.ne'] at hmul; linarith
      refine (h1.const_mul measurableSet_Ioi (γ : ℝ)⁻¹).congr measurableSet_Ioi fun w _ ↦ ?_
      dsimp only [Ψ₁, Λ]
      rw [show (γ : ℝ) * w + (γ : ℝ) = (γ : ℝ) * (w + 1) by ring,
        addMonoidHom_inv_ratCast_mul F γ (w + 1), addMonoidHom_inv_ratCast_mul F γ w]
      field_simp [hγ_pos.ne']
  let ε : ℝ := (2 * (R₂ + 1))⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
  have hε_lt : ε < 1 / 2 := by
    dsimp only [ε]; rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  let U : Set ℝ := Ioo (1 - ε) 1; let V : Set ℝ := Ioi ((1 - ε) / ε)
  have hV_sub : V ⊆ Ioi R₂ := fun w hw ↦ by
    rw [mem_Ioi] at hw ⊢
    have hcalc : (1 - ε) / ε = 2 * R₂ + 1 := by
      dsimp only [ε]; field_simp [show (2 * (R₂ + 1) : ℝ) ≠ 0 by linarith]; ring
    linarith
  have hΛ_pull : IsRegularOn (fun y ↦ Λ (y / (1 - y))) U :=
    isRegularOn_comp_inv (ξ := fun w ↦ w / (w + 1)) isOpen_Ioi isOpen_Ioo
      (fun y hy ↦ by
        rw [mem_Ioo] at hy; change (1 - ε) / ε < y / (1 - y)
        exact (div_lt_div_iff₀ hε_pos (by linarith [hy.2])).mpr (by nlinarith [hy.1, hy.2]))
      (fun w hw ↦ by
        have hw_gt : R₂ < w := hV_sub hw; rw [mem_Ioi] at hw
        have h1 := (div_lt_iff₀ hε_pos).mp hw
        exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith)⟩)
      (fun y hy ↦ by
        have h1y : 1 - y ≠ 0 := by linarith [hy.2]
        rw [show y / (1 - y) + 1 = 1 / (1 - y) by field_simp [h1y]; ring]; field_simp [h1y])
      (fun w hw ↦ by
        have hw_gt : R₂ < w := hV_sub hw
        have hw1 : w + 1 ≠ 0 := by linarith
        rw [show 1 - w / (w + 1) = 1 / (w + 1) by field_simp [hw1]; ring]; field_simp [hw1])
      (fun w hw ↦ by
        have hw_gt : R₂ < w := hV_sub hw
        have hw1 : w + 1 ≠ 0 := by linarith
        fun_prop (disch := assumption))
      (fun y hy ↦ by
        have h1y : 1 - y ≠ 0 := by linarith [hy.2]
        fun_prop (disch := assumption))
      (hΛ_reg.mono hV_sub)
  have hinv_reg : IsRegularOn (fun y ↦ F y⁻¹ + y⁻¹ ^ 2 * F y) U := by
    have hcont : ContinuousOn (fun y : ℝ ↦ -((1 - y) ^ 2 / y ^ 2)) U :=
      ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦
        pow_ne_zero 2 (by linarith [hy.1] : 0 < y).ne')
    refine (hΛ_pull.continuousOn_mul measurableSet_Ioo hcont).congr measurableSet_Ioo fun y hy ↦ ?_
    have hy_pos : 0 < y := by linarith [hy.1]
    have h1y : 1 - y ≠ 0 := by linarith [hy.2]
    dsimp only [Λ]
    rw [show y / (1 - y) + 1 = (1 - y)⁻¹ by field_simp [h1y]; ring, inv_inv, map_sub, hF1,
      zero_sub, inv_div, show (1 - y) / y = y⁻¹ - 1 by field_simp [hy_pos.ne'], map_sub, hF1,
      sub_zero]
    field_simp [hy_pos.ne', h1y]; ring
  have hFder : Real.IsAdditiveDerivation F :=
    derivation_of_inv_add_sq_Ioo hF1 (by linarith) (by linarith) hinv_reg
  have hH_eq : ∀ x : ℝ, H x = -(m : ℝ) * F x := by
    let K : ℝ →+ ℝ := linearCombAddHom (m : ℝ) 1 F H
    have hK_reg : IsRegularOn K (Ioo R (R + 1)) := by
      have hcont : ContinuousOn (fun x : ℝ ↦ -((x ^ m + (α : ℝ)) ^ 2 / x ^ (m - 1)))
          (Ioo R (R + 1)) :=
        ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
          pow_ne_zero _ (lt_trans hR_pos hx.1).ne')
      refine ((hreg.mono (U := Ioo R (R + 1)) fun x hx ↦ hx.1).continuousOn_mul
        measurableSet_Ioo hcont).congr measurableSet_Ioo fun x hx ↦ ?_
      have hx_pos : 0 < x := lt_trans hR_pos hx.1
      have hden : x ^ m + (α : ℝ) ≠ 0 := by
        have := pow_lt_pow_left₀ hx.1 hR_pos.le hm_ne; linarith [neg_le_abs (α : ℝ)]
      let D := hFder.toDerivation
      have hFx_inv : F (x ^ m + (α : ℝ))⁻¹ =
          -((m : ℝ) * x ^ (m - 1) * F x) / (x ^ m + (α : ℝ)) ^ 2 := by
        change D (x ^ m + (α : ℝ))⁻¹ = _
        rw [D.leibniz_inv, smul_eq_mul, map_add, show D (α : ℝ) = 0 from hFder.map_ratCast α,
          add_zero, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, hFder.toDerivation_apply, inv_pow]
        ring
      rw [linearCombAddHom_apply, hFx_inv]
      field_simp [hden, pow_ne_zero (m - 1) hx_pos.ne']; ring
    intro x
    have hKx := eq_zero_of_isRegularOn_Ioo (by simp [K, linearCombAddHom_apply, hF1, hH1])
      (by linarith) hK_reg x
    rw [linearCombAddHom_apply] at hKx; linarith
  exact ⟨hFder, (funext hH_eq : (H : ℝ → ℝ) = _) ▸ isAdditiveDerivation_const_mul hFder (-(m : ℝ))⟩

/-! ### Main Theorem (Theorem 1) and Non-Trivial Witness -/

private lemma derivation_of_zpow_sub_mul_Ioi {F H : ℝ →+ ℝ} (hF1 : F 1 = 0) (hH1 : H 1 = 0)
    {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hreg : IsRegularOn (fun x ↦ F (x ^ k) - x ^ (k - 1) * H x) (Ioi 0)) :
    Real.IsAdditiveDerivation F ∧ Real.IsAdditiveDerivation H := by
  rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
  · let m : ℕ := (-k).toNat
    rw [show k = -(m : ℤ) by omega] at hreg
    exact derivation_of_neg_pow_sub_mul_Ioi hF1 hH1 (by omega) hreg
  · let m : ℕ := k.toNat
    have hmk : (m : ℤ) = k := by omega
    refine derivation_of_pow_sub_mul_Ioi hF1 hH1 (m := m) (R := 0) (by omega) ?_
    refine hreg.congr measurableSet_Ioi fun x _ ↦ ?_
    rw [← hmk, zpow_natCast, show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, zpow_natCast]

/-- **Theorem 1** (`arXiv:1307.4277v1`, Gselmann 2013): Let `n ∈ ℤ \ {0}` and `M ∈ GL₂(ℚ)` satisfy
`M 1 0 = 0 → n ≠ 1` and `M 1 1 = 0 → n ≠ -1`. If `f, g : ℝ →+ ℝ` are additive functions such that
`x ↦ f ((a x^n + b) / (c x^n + d)) - x^(n-1) g(x) / (c x^n + d)^2` is regular on
`{x ∈ ℝ | x ≠ 0 ∧ c x^n + d ≠ 0}`, then `x ↦ f x - f 1 * x` and `x ↦ g x - g 1 * x` are real
additive derivations. -/
theorem theorem1 {n : ℤ} (hn : n ≠ 0) (M : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (hc : M.val 1 0 = 0 → n ≠ 1) (hd : M.val 1 1 = 0 → n ≠ -1)
    {f g : ℝ →+ ℝ}
    (hreg : IsRegularOn
      (fun x ↦ f (((M.val 0 0 : ℝ) * x ^ n + (M.val 0 1 : ℝ)) /
          ((M.val 1 0 : ℝ) * x ^ n + (M.val 1 1 : ℝ))) -
        x ^ (n - 1) * g x / ((M.val 1 0 : ℝ) * x ^ n + (M.val 1 1 : ℝ)) ^ 2)
      {x : ℝ | x ≠ 0 ∧ (M.val 1 0 : ℝ) * x ^ n + (M.val 1 1 : ℝ) ≠ 0}) :
    Real.IsAdditiveDerivation (fun x ↦ f x - f 1 * x) ∧
      Real.IsAdditiveDerivation (fun x ↦ g x - g 1 * x) := by
  let a : ℚ := M.val 0 0; let b : ℚ := M.val 0 1
  let c : ℚ := M.val 1 0; let d : ℚ := M.val 1 1
  let Δ : ℚ := a * d - b * c
  have hΔ : Δ ≠ 0 := by
    have hunit : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
    rw [Matrix.det_fin_two] at hunit; exact hunit.ne_zero
  let D : Set ℝ := {x : ℝ | x ≠ 0 ∧ (c : ℝ) * x ^ n + (d : ℝ) ≠ 0}
  have hD_open : IsOpen D :=
    ((continuousOn_const.mul (continuousOn_id.zpow₀ n fun _ hx ↦ Or.inl hx)).add
      continuousOn_const).isOpen_inter_preimage isOpen_ne isOpen_ne
  let F : ℝ →+ ℝ := ⟨⟨fun x ↦ f x - f 1 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  let G : ℝ →+ ℝ := ⟨⟨fun x ↦ g x - g 1 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  have hF1 : F 1 = 0 := by simp [F]
  have hG1 : G 1 = 0 := by simp [G]
  have hΦ_reg : IsRegularOn
      (fun x ↦ F (((a : ℝ) * x ^ n + (b : ℝ)) / ((c : ℝ) * x ^ n + (d : ℝ))) -
        x ^ (n - 1) * G x / ((c : ℝ) * x ^ n + (d : ℝ)) ^ 2) D := by
    have hxn : ContinuousOn (fun x : ℝ ↦ x ^ n) D :=
      continuousOn_id.zpow₀ n fun _ hx ↦ Or.inl hx.1
    have hxn1 : ContinuousOn (fun x : ℝ ↦ x ^ (n - 1)) D :=
      continuousOn_id.zpow₀ (n - 1) fun _ hx ↦ Or.inl hx.1
    have hden : ContinuousOn (fun x : ℝ ↦ (c : ℝ) * x ^ n + (d : ℝ)) D :=
      (continuousOn_const.mul hxn).add continuousOn_const
    have hcont : ContinuousOn
        (fun x : ℝ ↦ f 1 * (((a : ℝ) * x ^ n + (b : ℝ)) / ((c : ℝ) * x ^ n + (d : ℝ))) -
          x ^ (n - 1) * (g 1 * x) / ((c : ℝ) * x ^ n + (d : ℝ)) ^ 2) D :=
      (continuousOn_const.mul
        (((continuousOn_const.mul hxn).add continuousOn_const).div hden fun _ hx ↦ hx.2)).sub
        ((hxn1.mul (continuousOn_const.mul continuousOn_id)).div (hden.pow 2)
          fun _ hx ↦ pow_ne_zero 2 hx.2)
    refine (hreg.sub_continuousOn hD_open.measurableSet hcont).congr hD_open.measurableSet
      fun x _ ↦ by change _ = (f _ - f 1 * _) - x ^ (n - 1) * (g x - g 1 * x) / _; ring
  by_cases hc0 : c = 0
  · have ha0 : a ≠ 0 := fun ha ↦ hΔ (by dsimp [Δ]; rw [ha, hc0]; ring)
    have hd0 : d ≠ 0 := fun hd' ↦ hΔ (by dsimp [Δ]; rw [hd', hc0]; ring)
    have hsub : Ioi 0 ⊆ D := fun x hx ↦ ⟨hx.ne', by simp [hc0, Rat.cast_ne_zero.mpr hd0]⟩
    let s : ℝ := ((a : ℝ) * (d : ℝ))⁻¹
    have hs_ne : s ≠ 0 := inv_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr ha0)
      (Rat.cast_ne_zero.mpr hd0))
    let H : ℝ →+ ℝ := scaleAddHom s G
    have hpow_reg : IsRegularOn (fun x ↦ F (x ^ n) - x ^ (n - 1) * H x) (Ioi 0) := by
      refine ((hΦ_reg.mono hsub).const_mul measurableSet_Ioi ((d : ℝ) / (a : ℝ))).congr
        measurableSet_Ioi fun x _ ↦ ?_
      have hd_r : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd0
      have ha_r : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha0
      rw [hc0]; push_cast
      rw [show ((a : ℝ) * x ^ n + (b : ℝ)) / (0 * x ^ n + (d : ℝ)) =
          ((a / d : ℚ) : ℝ) * x ^ n + ((b / d : ℚ) : ℝ) by
        push_cast; rw [zero_mul, zero_add]; field_simp [hd_r],
        addMonoidHom_add_ratCast hF1, Real.addMonoidHom_ratCast_mul, scaleAddHom_apply]
      dsimp only [s]; push_cast; rw [zero_mul, zero_add]; field_simp [ha_r, hd_r]
    obtain ⟨hFder, hHder⟩ :=
      derivation_of_zpow_sub_mul_Ioi hF1 (by simp [H, scaleAddHom_apply, hG1]) hn (hc hc0) hpow_reg
    exact ⟨hFder, isAdditiveDerivation_of_const_mul hs_ne hHder⟩
  · let α : ℚ := d / c; let s : ℝ := -(Δ : ℝ)⁻¹
    have hs_ne : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Rat.cast_ne_zero.mpr hΔ))
    let H : ℝ →+ ℝ := scaleAddHom s G
    have hH1 : H 1 = 0 := by simp [H, scaleAddHom_apply, hG1]
    have hc_r : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc0
    have hΔ_r : (Δ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hΔ
    have hinv_reg : IsRegularOn
        (fun x ↦ F (x ^ n + (α : ℝ))⁻¹ - x ^ (n - 1) * H x / (x ^ n + (α : ℝ)) ^ 2) D := by
      refine (hΦ_reg.const_mul hD_open.measurableSet (-((c : ℝ) ^ 2 / (Δ : ℝ)))).congr
        hD_open.measurableSet fun x hx ↦ ?_
      have hden_eq : (c : ℝ) * x ^ n + (d : ℝ) = (c : ℝ) * (x ^ n + (α : ℝ)) := by
        dsimp only [α]; push_cast; field_simp [hc_r]
      have hden_ne : x ^ n + (α : ℝ) ≠ 0 := fun h0 ↦ hx.2 (by rw [hden_eq, h0, mul_zero])
      have hcx : x ^ n * (c : ℝ) + (d : ℝ) ≠ 0 := by simpa [mul_comm] using hx.2
      have hfrac : ((a : ℝ) * x ^ n + (b : ℝ)) / ((c : ℝ) * x ^ n + (d : ℝ)) =
          ((-(Δ / c ^ 2 : ℚ) : ℚ) : ℝ) * (x ^ n + (α : ℝ))⁻¹ + ((a / c : ℚ) : ℝ) := by
        rw [hden_eq]; dsimp only [α, Δ]; push_cast; field_simp [hc_r, hcx]; ring
      rw [hfrac, addMonoidHom_add_ratCast hF1, Real.addMonoidHom_ratCast_mul, hden_eq,
        scaleAddHom_apply]
      dsimp only [s]; push_cast; field_simp [hc_r, hΔ_r, hden_ne]; ring
    by_cases hd0 : d = 0
    · have hα0 : α = 0 := by simp [α, hd0]
      have hsub : Ioi 0 ⊆ D := fun x hx ↦
        ⟨hx.ne', by
          rw [hd0]; push_cast; rw [add_zero]
          exact mul_ne_zero hc_r (zpow_ne_zero n hx.ne')⟩
      have hpow_reg : IsRegularOn (fun x ↦ F (x ^ (-n)) - x ^ (-n - 1) * H x) (Ioi 0) := by
        refine (hinv_reg.mono hsub).congr measurableSet_Ioi fun x hx ↦ ?_
        rw [hα0]; push_cast; rw [add_zero, zpow_neg]
        have h1 : x ^ (n - 1) * H x / (x ^ n) ^ 2 = x ^ (-n - 1) * H x := by
          rw [div_eq_mul_inv, mul_right_comm, ← zpow_natCast (x ^ n) 2, ← zpow_mul, ← zpow_neg,
            ← zpow_add₀ hx.ne']; congr 2; ring
        rw [h1]
      obtain ⟨hFder, hHder⟩ := derivation_of_zpow_sub_mul_Ioi hF1 hH1 (neg_ne_zero.mpr hn)
        (fun h ↦ hd hd0 (by omega)) hpow_reg
      exact ⟨hFder, isAdditiveDerivation_of_const_mul hs_ne hHder⟩
    · have hα_ne : α ≠ 0 := div_ne_zero hd0 hc0
      rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
      · let m : ℕ := (-n).toNat
        have hm1 : 1 ≤ m := by omega
        have hmn : n = -(m : ℤ) := by omega
        let β : ℚ := α⁻¹; have hβ_ne : β ≠ 0 := inv_ne_zero hα_ne
        let R : ℝ := max 1 (|(β : ℝ)| + 1); have hR1 : 1 ≤ R := le_max_left _ _
        have hRβ : |(β : ℝ)| < R ^ m := by
          linarith [le_max_right (1 : ℝ) (|(β : ℝ)| + 1), le_self_pow₀ hR1 (by omega : m ≠ 0)]
        have hsub : Ioi R ⊆ D := fun x hx ↦ by
          rw [mem_Ioi] at hx; have hx_pos : 0 < x := by linarith
          have hxm : |(β : ℝ)| < x ^ m :=
            lt_trans hRβ (pow_lt_pow_left₀ hx (by linarith) (by omega))
          have hxb : x ^ m + (β : ℝ) ≠ 0 := by linarith [neg_le_abs (β : ℝ)]
          refine ⟨hx_pos.ne', ?_⟩
          rw [show (c : ℝ) * x ^ n + (d : ℝ) = (d : ℝ) * x ^ (-(m : ℤ)) * (x ^ m + (β : ℝ)) by
            rw [hmn, zpow_neg, zpow_natCast]; dsimp [β, α]; push_cast
            field_simp [hc_r, Rat.cast_ne_zero.mpr hd0, pow_ne_zero m hx_pos.ne']; ring]
          exact mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr hd0) (zpow_ne_zero _ hx_pos.ne')) hxb
        let Hneg : ℝ →+ ℝ := scaleAddHom (-1) H
        have hβ_reg : IsRegularOn
            (fun x ↦ F (x ^ m + (β : ℝ))⁻¹ - x ^ (m - 1) * Hneg x / (x ^ m + (β : ℝ)) ^ 2)
            (Ioi R) := by
          have hα_r : (α : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hα_ne
          refine ((hinv_reg.mono hsub).const_mul measurableSet_Ioi (-((α : ℝ) ^ 2))).congr
            measurableSet_Ioi fun x hx ↦ ?_
          rw [mem_Ioi] at hx; have hx_pos : 0 < x := by linarith
          have hxm : |(β : ℝ)| < x ^ m :=
            lt_trans hRβ (pow_lt_pow_left₀ hx (by linarith) (by omega))
          have hxb : x ^ m + (β : ℝ) ≠ 0 := by linarith [neg_le_abs (β : ℝ)]
          have h1a : 1 + x ^ m * (α : ℝ) ≠ 0 := fun h0 ↦ hxb ((mul_eq_zero.mp (by
            have : (α : ℝ) * (x ^ m + (β : ℝ)) = 1 + x ^ m * (α : ℝ) := by
              dsimp [β]; push_cast; field_simp [hα_r]; ring
            exact this.trans h0)).resolve_left hα_r)
          have hinv_id : (x ^ n + (α : ℝ))⁻¹ =
              ((-(α⁻¹ ^ 2 : ℚ) : ℚ) : ℝ) * (x ^ m + (β : ℝ))⁻¹ + (β : ℝ) := by
            rw [hmn, zpow_neg, zpow_natCast]; dsimp [β]; push_cast
            rw [show (x ^ m)⁻¹ + (α : ℝ) = (1 + x ^ m * (α : ℝ)) / x ^ m by
                field_simp [pow_ne_zero m hx_pos.ne'],
              show x ^ m + (α : ℝ)⁻¹ = (1 + x ^ m * (α : ℝ)) / (α : ℝ) by
                field_simp [hα_r]; ring, inv_div, inv_div]
            field_simp [hα_r, h1a]; ring
          have hterm2 : x ^ (n - 1) / (x ^ n + (α : ℝ)) ^ 2 =
              (α : ℝ)⁻¹ ^ 2 * (x ^ (m - 1) / (x ^ m + (β : ℝ)) ^ 2) := by
            have hxm_eq : x ^ m = x ^ (m - 1) * x := by
              rw [← pow_succ, show m - 1 + 1 = m by omega]
            rw [hmn, show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
              zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
              show (x ^ m)⁻¹ + (α : ℝ) = (1 + x ^ m * (α : ℝ)) / x ^ m by
                field_simp [pow_ne_zero m hx_pos.ne'],
              show x ^ (m + 1) = x ^ (m - 1) * x ^ 2 by
                rw [← pow_add, show m - 1 + 2 = m + 1 by omega], div_pow]
            dsimp [β]; push_cast
            have hden' : x ^ m * (α : ℝ) + 1 ≠ 0 := by rwa [add_comm]
            field_simp [hα_r, hxb, h1a, hden', hx_pos.ne', pow_ne_zero m hx_pos.ne',
              pow_ne_zero (m - 1) hx_pos.ne']
            rw [hxm_eq]; ring
          rw [hinv_id, addMonoidHom_add_ratCast hF1, Real.addMonoidHom_ratCast_mul,
            show x ^ (n - 1) * H x / (x ^ n + (α : ℝ)) ^ 2 =
              (x ^ (n - 1) / (x ^ n + (α : ℝ)) ^ 2) * H x by ring,
            hterm2, show Hneg x = -H x by simp [Hneg, scaleAddHom_apply]]
          push_cast; field_simp [hα_r, hxb]; ring
        obtain ⟨hFder, hHnegder⟩ := derivation_of_inv_pow_add_rat_Ioi hF1
          (by simp [Hneg, scaleAddHom_apply, hH1]) hm1 hβ_ne hR1 hRβ hβ_reg
        exact ⟨hFder, isAdditiveDerivation_of_const_mul hs_ne
          (isAdditiveDerivation_of_const_mul (c := (-1 : ℝ)) (by norm_num) hHnegder)⟩
      · let m : ℕ := n.toNat
        have hm1 : 1 ≤ m := by omega
        have hmn : (m : ℤ) = n := by omega
        let R : ℝ := max 1 (|(α : ℝ)| + 1); have hR1 : 1 ≤ R := le_max_left _ _
        have hRα : |(α : ℝ)| < R ^ m := by
          linarith [le_max_right (1 : ℝ) (|(α : ℝ)| + 1), le_self_pow₀ hR1 (by omega : m ≠ 0)]
        have hsub : Ioi R ⊆ D := fun x hx ↦ by
          rw [mem_Ioi] at hx; have hx_pos : 0 < x := by linarith
          have hxm : |(α : ℝ)| < x ^ m :=
            lt_trans hRα (pow_lt_pow_left₀ hx (by linarith) (by omega))
          have hxa : x ^ m + (α : ℝ) ≠ 0 := by linarith [neg_le_abs (α : ℝ)]
          refine ⟨hx_pos.ne', ?_⟩
          rw [show (c : ℝ) * x ^ n + (d : ℝ) = (c : ℝ) * (x ^ m + (α : ℝ)) by
            rw [← hmn, zpow_natCast]; dsimp [α]; push_cast; field_simp [hc_r]]
          exact mul_ne_zero hc_r hxa
        have hα_reg : IsRegularOn
            (fun x ↦ F (x ^ m + (α : ℝ))⁻¹ - x ^ (m - 1) * H x / (x ^ m + (α : ℝ)) ^ 2)
            (Ioi R) := by
          refine (hinv_reg.mono hsub).congr measurableSet_Ioi fun x _ ↦ ?_
          rw [← hmn, zpow_natCast, show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        obtain ⟨hFder, hHder⟩ := derivation_of_inv_pow_add_rat_Ioi hF1 hH1 hm1 hα_ne hR1 hRα hα_reg
        exact ⟨hFder, isAdditiveDerivation_of_const_mul hs_ne hHder⟩

/-- Non-vacuity and sharpness witness for `theorem1`: there exist `n = 2`, a concrete matrix
`M ∈ GL₂(ℚ)` with determinant `1`, and discontinuous additive maps `f, g : ℝ →+ ℝ` built from a
nonzero `ℚ`-derivation of `ℝ` satisfying every hypothesis of `theorem1` while neither `f` nor `g`
is `ℝ`-linear. -/
theorem exists_nontrivial_witness_theorem1 :
    ∃ (n : ℤ) (M : Matrix.GeneralLinearGroup (Fin 2) ℚ) (f g : ℝ →+ ℝ),
      n ≠ 0 ∧ (M.val 1 0 = 0 → n ≠ 1) ∧ (M.val 1 1 = 0 → n ≠ -1) ∧
      IsRegularOn
        (fun x ↦ f (((M.val 0 0 : ℝ) * x ^ n + (M.val 0 1 : ℝ)) /
            ((M.val 1 0 : ℝ) * x ^ n + (M.val 1 1 : ℝ))) -
          x ^ (n - 1) * g x / ((M.val 1 0 : ℝ) * x ^ n + (M.val 1 1 : ℝ)) ^ 2)
        {x : ℝ | x ≠ 0 ∧ (M.val 1 0 : ℝ) * x ^ n + (M.val 1 1 : ℝ) ≠ 0} ∧
      (∃ x : ℝ, f x ≠ f 1 * x) ∧ (∃ x : ℝ, g x ≠ g 1 * x) := by
  obtain ⟨D, hD⟩ := Real.exists_derivation_ne_zero
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, D x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hD (by ext x; exact hall x)
  let M : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    { val := !![1, 1; 1, 2], inv := !![2, -1; -1, 1]
      val_inv := Matrix.ext fun i j ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> norm_num
      inv_val := Matrix.ext fun i j ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> norm_num }
  let f : ℝ →+ ℝ := ⟨⟨fun x ↦ D x + x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  let g : ℝ →+ ℝ := ⟨⟨fun x ↦ 2 * D x + x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  refine ⟨2, M, f, g, by norm_num, fun h ↦ by simp [M] at h, fun h ↦ by simp [M] at h, ?_, ?_, ?_⟩
  · apply IsRegularOn.of_continuousOn
    have hcont : ContinuousOn
        (fun x : ℝ ↦ (x ^ 2 + 1) / (x ^ 2 + 2) - x ^ 2 / (x ^ 2 + 2) ^ 2)
        {x : ℝ | x ≠ 0 ∧ (M.val 1 0 : ℝ) * x ^ (2 : ℤ) + (M.val 1 1 : ℝ) ≠ 0} :=
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ _ ↦ by positivity).sub
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ _ ↦ by positivity)
    refine hcont.congr fun x _ ↦ ?_
    have hden : x ^ 2 + 2 ≠ 0 := by positivity
    have hD_frac : D ((x ^ 2 + 1) / (x ^ 2 + 2)) = 2 * x * D x / (x ^ 2 + 2) ^ 2 := by
      rw [show (x ^ 2 + 1) / (x ^ 2 + 2) = 1 - (x ^ 2 + 2)⁻¹ by field_simp [hden]; ring,
        map_sub, D.map_one_eq_zero, zero_sub, D.leibniz_inv, smul_eq_mul, map_add,
        show D 2 = 0 by simpa using D.map_algebraMap (2 : ℚ), add_zero, D.leibniz_pow x 2,
        nsmul_eq_mul, smul_eq_mul, inv_pow]; norm_num; ring
    have hM00 : (M.val 0 0 : ℝ) = 1 := by simp [M]
    have hM01 : (M.val 0 1 : ℝ) = 1 := by simp [M]
    have hM10 : (M.val 1 0 : ℝ) = 1 := by simp [M]
    have hM11 : (M.val 1 1 : ℝ) = 2 := by simp [M]
    change f (((M.val 0 0 : ℝ) * x ^ (2 : ℤ) + (M.val 0 1 : ℝ)) /
          ((M.val 1 0 : ℝ) * x ^ (2 : ℤ) + (M.val 1 1 : ℝ))) -
        x ^ ((2 : ℤ) - 1) * g x / ((M.val 1 0 : ℝ) * x ^ (2 : ℤ) + (M.val 1 1 : ℝ)) ^ 2 =
      (x ^ 2 + 1) / (x ^ 2 + 2) - x ^ 2 / (x ^ 2 + 2) ^ 2
    rw [hM00, hM01, hM10, hM11, one_mul, zpow_two, ← sq, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]
    change (D ((x ^ 2 + 1) / (x ^ 2 + 2)) + (x ^ 2 + 1) / (x ^ 2 + 2)) -
        x * (2 * D x + x) / (x ^ 2 + 2) ^ 2 = _
    rw [hD_frac]; ring
  · refine ⟨x₀, fun h ↦ hx₀ ?_⟩
    change D x₀ + x₀ = (D 1 + 1) * x₀ at h; rw [D.map_one_eq_zero] at h; linarith
  · refine ⟨x₀, fun h ↦ hx₀ ?_⟩
    change 2 * D x₀ + x₀ = (2 * D 1 + 1) * x₀ at h; rw [D.map_one_eq_zero] at h; linarith

end Papers.arxiv_1307_4277
