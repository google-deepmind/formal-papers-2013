module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Håstad, "Satisfying Degree- $d$
   Equations over GF[2] ${ }^{n}$", toc-v009a027, DOI:
   https://doi.org/10.4086/toc.2013.v009a027. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v009a027.ThreeSliceCaseII
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Slice Reduction for Theorem 2.2 (Appendix A)

This module proves the three-slice reduction `three_slice_case` used in the induction step of
Theorem 2.2 of Johan Håstad's paper
*"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"* (`doi:10.4086/toc.2013.v009a027`),
handling the 8 non-transverse cases, Case (3,3)-I (`D₀ = 0`), Case (3,3)-II-A (`D₀ ≠ 0, a = b`),
and delegating Case (3,3)-II-B (`D₀ ≠ 0, a ≠ b`) to `ThreeSliceCaseII`.

## Main results

* `Papers.toc_v009a027.satThreshold_le_inv_two_pow_pred`: `satThreshold d ≤ 2 ^ -(d - 1)`.
* `Papers.toc_v009a027.three_slice_case`: resolves the three-slice configuration for `d ≥ 3`.
-/

public section

namespace Papers.toc_v009a027

open Finset Cslib.BitString
open scoped BigOperators

private theorem zmod2_cases_i (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
private theorem zmod2_add_self_i (z : ZMod 2) : z + z = 0 := by decide +revert
private theorem zmod2_left_eq_one_of_mul {u v : ZMod 2} (h : 1 = u * v) : u = 1 := by
  revert u v h; decide

private theorem lift3_isAffine_i {ι : Type} [Finite ι]
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀}) (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (E : ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2) (hE : IsAffine E) :
    IsAffine (fun x : ι → Bool => E (fun j => x j.1.1.1)) := by
  have := Fintype.ofFinite ι
  classical
  exact comp_mem_lowDegree_of_isAffineMap hE (fun j => isAffine_coord j.1.1.1)

private theorem linearPart_lift3_i {ι : Type} [DecidableEq ι]
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀}) (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (E : ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (u : {j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z}) :
    linearPart (fun x : ι → Bool => E (fun j => x j.1.1.1)) u.1.1.1 = linearPart E u := by
  simp only [linearPart_apply]
  have hupd : (fun j : {j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} =>
      Function.update (fun _ : ι => false) u.1.1.1 true j.1.1.1) =
      Function.update (fun _ => false) u true := by
    funext j
    by_cases hju : j = u
    · subst hju; simp
    · have hne : j.1.1.1 ≠ u.1.1.1 := fun h => hju (Subtype.ext (Subtype.ext (Subtype.ext h)))
      simp [hju, hne]
  rw [hupd]

private theorem three_slice_eval_i {ι : Type} [DecidableEq ι] {f : (ι → Bool) → ZMod 2}
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀}) (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (h00 : coordSlice (coordSlice f x₀ false) x₁ false = 0)
    (h11_z : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z false = 0)
    (x : ι → Bool) :
    let w : {j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool := fun j => x j.1.1.1
    f x =
      if x x₀ = false then
        if x x₁.1 = false then 0
        else if x z.1.1 = false then
          coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false w
        else coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z true w
      else
        if x x₁.1 = false then
          if x z.1.1 = false then
            coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false w
          else coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z true w
        else
          if x z.1.1 = false then 0
          else coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z true w := by
  intro w
  have hx : x = insertCoord x₀ (x x₀)
      (insertCoord x₁ (x x₁.1) (insertCoord z (x z.1.1) w)) := by
    funext u
    by_cases h0 : u = x₀
    · subst h0; simp
    · by_cases h1 : (⟨u, h0⟩ : {j : ι // j ≠ x₀}) = x₁
      · have hu1 : u = x₁.1 := congrArg Subtype.val h1
        subst hu1; simp [h0]
      · by_cases h2 : (⟨⟨u, h0⟩, h1⟩ : {j : {j : ι // j ≠ x₀} // j ≠ x₁}) = z
        · have hu2 : u = z.1.1 := congrArg (fun t => t.1.1) h2
          subst hu2; simp [h0, h1]
        · simp [h0, h1, h2, w]
  conv_lhs => rw [hx]
  cases hb0 : x x₀ <;> cases hb1 : x x₁.1 <;> cases hbz : x z.1.1
  · exact congrFun h00 (insertCoord z false w)
  · exact congrFun h00 (insertCoord z true w)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrFun h11_z w
  · rfl

/-- Upper bound `satThreshold d ≤ 2 ^ -(d - 1)` for all `d ≥ 1`. -/
theorem satThreshold_le_inv_two_pow_pred {d : ℕ} (hd : 1 ≤ d) :
    satThreshold d ≤ (2 : ℝ)⁻¹ ^ (d - 1) := by
  rw [satThreshold_eq, inv_pow]
  have h1 : (2 : ℝ) / (2 : ℝ) ^ d = ((2 : ℝ) ^ (d - 1))⁻¹ := by
    cases d with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; rw [pow_succ]; field_simp
  have hpos : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (2 * d) := by positivity
  linarith

private theorem contra_of_noAffineFactor_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {f : (ι → Bool) → ZMod 2} (hno : NoAffineFactor f)
    (A : (ι → Bool) → ZMod 2) (hAff : IsAffine A)
    (hcoord_ne : ∃ i : ι, linearPart A i ≠ 0) (himp : ∀ x, f x = 1 → A x = 1) :
    satThreshold d ≤ gf2Weight f := by
  exfalso; apply hno; refine ⟨A, ⟨hAff, fun h0 => ?_⟩, himp⟩
  obtain ⟨i, hi⟩ := hcoord_ne; exact hi (congrFun h0 i)

private theorem three_slice_case_33_I {d : ℕ} (hd : 3 ≤ d)
    (hIH : ∀ k < d, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (g : (κ → Bool) → ZMod 2),
      g ∈ lowDegree (ZMod 2) κ k → g ≠ 0 →
      (NoAffineFactor g → 1 ≤ k → satThreshold k ≤ gf2Weight g) ∧
      (IsAffineFlatIndicator k g ∨ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ gf2Weight g))
    {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ZMod 2}
    (hno : NoAffineFactor f)
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀})
    (h00 : coordSlice (coordSlice f x₀ false) x₁ false = 0)
    (h11_ne : coordSlice (coordSlice f x₀ true) x₁ true ≠ 0)
    (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (h11_z : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z false = 0)
    (hD_deg : coordDeriv (coordDeriv f x₀) x₁ ∈ lowDegree (ZMod 2) _ (d - 2))
    (hwt_f : gf2Weight f = ((2 : ℝ)⁻¹ ^ (d - 1) + (2 : ℝ)⁻¹ ^ (d - 1) +
      gf2Weight (coordSlice (coordSlice f x₀ true) x₁ true)) / 4)
    (hD0_eq : coordSlice (coordDeriv (coordDeriv f x₀) x₁) z false =
      coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false +
      coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false)
    (hS11_1_eq : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z true =
      coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z true +
      coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z true +
      coordSlice (coordDeriv (coordDeriv f x₀) x₁) z true)
    (EA EB : Fin ((d - 2) + 1) → ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (aA bB : Fin ((d - 2) + 1) → ZMod 2)
    (hEA_aff : ∀ j, IsAffine (EA j))
    (hEA_li : LinearIndependent (ZMod 2) (fun j => linearPart (EA j)))
    (hA0_eq : coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false = ∏ j, EA j)
    (hA1_eq : coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z true =
      ∏ j, (EA j + fun _ => aA j))
    (hEB_aff : ∀ j, IsAffine (EB j))
    (hEB_li : LinearIndependent (ZMod 2) (fun j => linearPart (EB j)))
    (hB0_eq : coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false = ∏ j, EB j)
    (hB1_eq : coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z true =
      ∏ j, (EB j + fun _ => bB j))
    (hD0 : coordSlice (coordDeriv (coordDeriv f x₀) x₁) z false = 0) :
    satThreshold d ≤ gf2Weight f := by
  let ι₁ := {j : ι // j ≠ x₀}
  let ι₂ := {j : ι₁ // j ≠ x₁}
  let ι₃ := {j : ι₂ // j ≠ z}
  let S₀₁ := coordSlice (coordSlice f x₀ false) x₁ true
  let S₁₀ := coordSlice (coordSlice f x₀ true) x₁ false
  let S₁₁ := coordSlice (coordSlice f x₀ true) x₁ true
  let D : (ι₂ → Bool) → ZMod 2 := coordDeriv (coordDeriv f x₀) x₁
  change S₁₁ ≠ 0 at h11_ne
  change coordSlice S₁₁ z false = 0 at h11_z
  change D ∈ lowDegree (ZMod 2) ι₂ (d - 2) at hD_deg
  change gf2Weight f = ((2 : ℝ)⁻¹ ^ (d - 1) + (2 : ℝ)⁻¹ ^ (d - 1) + gf2Weight S₁₁) / 4 at hwt_f
  change coordSlice D z false = coordSlice S₀₁ z false + coordSlice S₁₀ z false at hD0_eq
  change coordSlice S₁₁ z true =
    coordSlice S₀₁ z true + coordSlice S₁₀ z true + coordSlice D z true at hS11_1_eq
  change coordSlice S₀₁ z false = ∏ j, EA j at hA0_eq
  change coordSlice S₀₁ z true = ∏ j, (EA j + fun _ => aA j) at hA1_eq
  change coordSlice S₁₀ z false = ∏ j, EB j at hB0_eq
  change coordSlice S₁₀ z true = ∏ j, (EB j + fun _ => bB j) at hB1_eq
  change coordSlice D z false = 0 at hD0
  have hgoal_of_S11_1 : (2 : ℝ)⁻¹ ^ (d - 3) ≤ gf2Weight (coordSlice S₁₁ z true) →
      satThreshold d ≤ gf2Weight f := by
    intro hle
    have hS11 : (2 : ℝ)⁻¹ ^ (d - 2) ≤ gf2Weight S₁₁ := by
      rw [gf2Weight_eq_avg_coordSlice S₁₁ z, h11_z, gf2Weight_zero, zero_add]
      rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]
      linarith
    have h2 : (2 : ℝ)⁻¹ ^ (d - 2) = 2 * (2 : ℝ)⁻¹ ^ (d - 1) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
    have hwf : (2 : ℝ)⁻¹ ^ (d - 1) ≤ gf2Weight f := by rw [hwt_f]; linarith
    exact (satThreshold_le_inv_two_pow_pred (by omega)).trans hwf
  have hcontra_aff := contra_of_noAffineFactor_coord (d := d) hno
  have hW_eq : (∏ j, EA j) = ∏ j, EB j := by
    rw [← hA0_eq, ← hB0_eq]
    funext w
    have h := congrFun hD0 w
    rw [hD0_eq] at h
    simp only [Pi.add_apply, Pi.zero_apply] at h
    have := congrArg (· + coordSlice S₁₀ z false w) h
    simpa [add_assoc, zmod2_add_self_i] using this
  obtain ⟨bA, hbA⟩ := exists_translate_of_flat_eq hEA_aff hEA_li hEB_aff hEB_li hW_eq bB
  have hB1_eq' : coordSlice S₁₀ z true = ∏ j, (EA j + fun _ => bA j) := hB1_eq.trans hbA
  let D₁ : (ι₃ → Bool) → ZMod 2 := coordSlice D z true
  have hD₁_deg : D₁ ∈ lowDegree (ZMod 2) ι₃ (d - 3) := by
    have hDeq : D₁ = coordDeriv D z := by funext w; simp [D₁, coordDeriv_apply, hD0]
    rw [hDeq]
    have hD' : D ∈ lowDegree (ZMod 2) ι₂ ((d - 3) + 1) := by
      rwa [show (d - 3) + 1 = d - 2 by omega]
    exact coordDeriv_mem_lowDegree hD' z
  by_cases hab : aA = bA
  · have hS11_eq_D : S₁₁ = D := by
      funext y
      have hy : y = insertCoord z (y z) (fun j => y j.1) := (insertCoord_eta z y).symm
      conv_lhs => rw [hy]
      conv_rhs => rw [hy]
      cases y z
      · rw [show S₁₁ (insertCoord z false _) = 0 from congrFun h11_z _,
          show D (insertCoord z false _) = 0 from congrFun hD0 _]
      · have h1 := congrFun hS11_1_eq (fun j => y j.1)
        rw [hA1_eq, hB1_eq', hab] at h1
        simp only [coordSlice_apply, Pi.add_apply, zmod2_add_self_i, zero_add] at h1
        exact h1
    have hge := theorem_2_1 (hS11_eq_D ▸ hD_deg) h11_ne
    have h2 : (2 : ℝ)⁻¹ ^ (d - 2) = 2 * (2 : ℝ)⁻¹ ^ (d - 1) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
    have hwf : (2 : ℝ)⁻¹ ^ (d - 1) ≤ gf2Weight f := by rw [hwt_f]; linarith
    exact (satThreshold_le_inv_two_pow_pred (by omega)).trans hwf
  · obtain ⟨G, hG_aff, hG_li, hU_eq, hG_constW⟩ :=
      parallel_flat_union EA hEA_aff hEA_li aA bA hab
    let U : (ι₃ → Bool) → ZMod 2 := ∏ m : Fin (d - 2), G m
    have hU_flat : IsAffineFlatIndicator (d - 2) U := ⟨G, hG_aff, hG_li, rfl⟩
    have hS11_1_U : coordSlice S₁₁ z true = U + D₁ := by
      rw [hS11_1_eq, hA1_eq, hB1_eq', hU_eq]
    have hGm_on_U_gen : ∀ m₀ y, U y = 1 → G m₀ y = 1 := by
      intro m₀ y hy; simp only [U, Finset.prod_apply] at hy
      rcases zmod2_cases_i (G m₀ y) with h0 | h1
      · rw [Finset.prod_eq_zero (Finset.mem_univ m₀) h0] at hy; exact absurd hy (by decide)
      · exact h1
    have hGm_ex_u : ∀ m₀ : Fin (d - 2), ∃ u : ι₃, linearPart (G m₀) u ≠ 0 := fun m₀ => by
      have hnc : linearPart (G m₀) ≠ 0 := fun h0 =>
        absurd ((linearIndependent_iff'.mp hG_li) {m₀} (fun _ => 1)
          (by simp [h0]) m₀ (Finset.mem_singleton_self m₀)) (by decide)
      by_contra hall; push Not at hall; exact hnc (funext hall)
    have hA1_imp_U : ∀ y, coordSlice S₀₁ z true y = 1 → U y = 1 := by
      intro y hy
      have hB10 : coordSlice S₁₀ z true y = 0 := by
        rw [hA1_eq] at hy; rw [hB1_eq']
        obtain ⟨j, hj⟩ : ∃ j, aA j ≠ bA j := by
          by_contra h; push Not at h; exact hab (funext h)
        simp only [Finset.prod_apply, Pi.add_apply] at hy ⊢
        have hEj : EA j y + aA j = 1 := by
          rcases zmod2_cases_i (EA j y + aA j) with h0 | h1
          · rw [Finset.prod_eq_zero (Finset.mem_univ j) h0] at hy; exact absurd hy (by decide)
          · exact h1
        have h0 : EA j y + bA j = 0 := by
          have : ∀ p q r : ZMod 2, q ≠ r → p + q = 1 → p + r = 0 := by decide
          exact this _ _ _ hj hEj
        exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      have := congrFun hU_eq y
      rw [← hA1_eq, ← hB1_eq'] at this
      simp only [Pi.add_apply] at this
      rw [hy, hB10, add_zero] at this
      exact this.symm
    have hB1_imp_U : ∀ y, coordSlice S₁₀ z true y = 1 → U y = 1 := by
      intro y hy
      have hA10 : coordSlice S₀₁ z true y = 0 := by
        rw [hB1_eq'] at hy; rw [hA1_eq]
        obtain ⟨j, hj⟩ : ∃ j, aA j ≠ bA j := by
          by_contra h; push Not at h; exact hab (funext h)
        simp only [Finset.prod_apply, Pi.add_apply] at hy ⊢
        have hEj : EA j y + bA j = 1 := by
          rcases zmod2_cases_i (EA j y + bA j) with h0 | h1
          · rw [Finset.prod_eq_zero (Finset.mem_univ j) h0] at hy; exact absurd hy (by decide)
          · exact h1
        have h0 : EA j y + aA j = 0 := by
          have : ∀ p q r : ZMod 2, q ≠ r → p + r = 1 → p + q = 0 := by decide
          exact this _ _ _ hj hEj
        exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      have := congrFun hU_eq y
      rw [← hA1_eq, ← hB1_eq'] at this
      simp only [Pi.add_apply] at this
      rw [hA10, hy, zero_add] at this
      exact this.symm
    by_cases hbig : (2 : ℝ)⁻¹ ^ (d - 3) ≤ gf2Weight (coordSlice S₁₁ z true)
    · exact hgoal_of_S11_1 hbig
    · push Not at hbig
      by_cases hD10 : D₁ = 0
      · let m₀ : Fin (d - 2) := ⟨0, by omega⟩
        obtain ⟨c₀, hc₀⟩ := hG_constW m₀
        obtain ⟨u₀, hu₀⟩ := hGm_ex_u m₀
        let A : (ι → Bool) → ZMod 2 := fun x =>
          G m₀ (fun j => x j.1.1.1) + (1 + c₀) * (1 + bitVal (ZMod 2) (x z.1.1))
        refine hcontra_aff A
          (isAffine_add (lift3_isAffine_i x₀ x₁ z (G m₀) (hG_aff m₀))
            (isAffine_smul (1 + c₀) (isAffine_add (isAffine_const 1) (isAffine_coord z.1.1))))
          ⟨u₀.1.1.1, ?_⟩ fun x hx => ?_
        · have hne : u₀.1.1.1 ≠ z.1.1 := fun h => u₀.2 (Subtype.ext (Subtype.ext h))
          change linearPart ((fun x => G m₀ (fun j => x j.1.1.1)) +
            (1 + c₀) • ((fun _ => 1) + fun x => bitVal (ZMod 2) (x z.1.1))) u₀.1.1.1 ≠ 0
          simp only [linearPart_add, linearPart_smul, linearPart_const, linearPart_coord,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add,
            Pi.single_eq_of_ne hne, mul_zero, add_zero]
          rw [linearPart_lift3_i]; exact hu₀
        · have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
          set w : ι₃ → Bool := fun j => x j.1.1.1
          cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
            simp only [h0, h1, hz, ↓reduceIte, Bool.true_eq_false] at hev
          · exact absurd hev (by decide)
          · exact absurd hev (by decide)
          · change 1 = coordSlice S₀₁ z false w at hev; rw [hA0_eq] at hev
            have hGw := hc₀ w hev.symm
            simp only [A, hz, bitVal_false, add_zero, mul_one]; rw [hGw]
            rcases zmod2_cases_i c₀ with rfl | rfl <;> decide
          · have hGw := hGm_on_U_gen m₀ w (hA1_imp_U w hev.symm)
            simp only [A, hz, bitVal_true, zmod2_add_self_i, mul_zero, add_zero]; exact hGw
          · change 1 = coordSlice S₁₀ z false w at hev; rw [hB0_eq, ← hW_eq] at hev
            have hGw := hc₀ w hev.symm
            simp only [A, hz, bitVal_false, add_zero, mul_one]; rw [hGw]
            rcases zmod2_cases_i c₀ with rfl | rfl <;> decide
          · have hGw := hGm_on_U_gen m₀ w (hB1_imp_U w hev.symm)
            simp only [A, hz, bitVal_true, zmod2_add_self_i, mul_zero, add_zero]; exact hGw
          · exact absurd hev (by decide)
          · change 1 = coordSlice S₁₁ z true w at hev
            rw [hS11_1_U, hD10, add_zero] at hev
            have hGw := hGm_on_U_gen m₀ w hev.symm
            simp only [A, hz, bitVal_true, zmod2_add_self_i, mul_zero, add_zero]; exact hGw
      · have hwt_D1_lt : gf2Weight D₁ < (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (d - 3) := by
          have htri : gf2Weight D₁ ≤ gf2Weight (U + D₁) + gf2Weight U := by
            have : D₁ = (U + D₁) + U := by
              funext w; simp only [Pi.add_apply]
              rw [add_comm (U w) (D₁ w), add_assoc, zmod2_add_self_i, add_zero]
            conv_lhs => rw [this]
            exact gf2Weight_add_le _ _
          rw [gf2Weight_of_isAffineFlatIndicator hU_flat] at htri
          rw [hS11_1_U] at hbig
          have h2 : (2 : ℝ)⁻¹ ^ (d - 2) = (2 : ℝ)⁻¹ ^ (d - 3) / 2 := by
            rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]; ring
          linarith
        have hD1_flat : IsAffineFlatIndicator (d - 3) D₁ := by
          rcases (hIH (d - 3) (by omega) ι₃ D₁ hD₁_deg hD10).2 with hf' | hge
          · exact hf'
          · linarith
        have hd2 : d - 2 = (d - 3) + 1 := by omega
        have hsub : ∀ w, U w = 1 → D₁ w = 1 :=
          flat_subset_of_wt_add_lt (hd2 ▸ hU_flat) hD1_flat (hS11_1_U ▸ hbig)
        obtain ⟨H, hH_aff, hH_li, hD1_eq⟩ := hD1_flat
        obtain ⟨m₀', _, hpick⟩ := flat_subset_codim_one_pick
          (G := fun m : Fin ((d - 3) + 1) => G (m.cast hd2.symm))
          (fun m => hG_aff _)
          (hG_li.comp (Fin.cast hd2.symm) (Fin.cast_injective _))
          hH_aff hH_li (fun w hw => by
            rw [← hD1_eq]; apply hsub w
            convert hw using 1
            simp only [U, Finset.prod_apply]
            exact (Finset.prod_equiv (finCongr hd2.symm) (fun _ => by simp)
              (fun _ _ => rfl)).symm)
        let m₀ : Fin (d - 2) := m₀'.cast hd2.symm
        have hU_eq_D1G : U = D₁ * G m₀ := by
          rw [hD1_eq, hpick]
          funext w; simp only [U, Finset.prod_apply]
          exact (Finset.prod_equiv (finCongr hd2.symm) (fun _ => by simp)
            (fun _ _ => rfl)).symm
        have hS11_1_G0 : ∀ w, coordSlice S₁₁ z true w = 1 → G m₀ w = 0 := by
          intro w hw
          rw [hS11_1_U, hU_eq_D1G] at hw
          simp only [Pi.add_apply, Pi.mul_apply] at hw
          rcases zmod2_cases_i (G m₀ w) with h0 | h1
          · exact h0
          · rw [h1, mul_one, zmod2_add_self_i] at hw; exact absurd hw (by decide)
        obtain ⟨c₀, hc₀⟩ := hG_constW m₀
        obtain ⟨u₀, hu₀⟩ := hGm_ex_u m₀
        let A : (ι → Bool) → ZMod 2 := fun x =>
          1 + bitVal (ZMod 2) (x x₀) + bitVal (ZMod 2) (x x₁.1) +
            G m₀ (fun j => x j.1.1.1) + (1 + c₀) * (1 + bitVal (ZMod 2) (x z.1.1))
        refine hcontra_aff A
          (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_const 1)
            (isAffine_coord x₀)) (isAffine_coord x₁.1))
            (lift3_isAffine_i x₀ x₁ z (G m₀) (hG_aff m₀)))
            (isAffine_smul (1 + c₀) (isAffine_add (isAffine_const 1) (isAffine_coord z.1.1))))
          ⟨u₀.1.1.1, ?_⟩ fun x hx => ?_
        · have hne0 : u₀.1.1.1 ≠ x₀ := u₀.1.1.2
          have hne1 : u₀.1.1.1 ≠ x₁.1 := fun h => u₀.1.2 (Subtype.ext h)
          have hnez : u₀.1.1.1 ≠ z.1.1 := fun h => u₀.2 (Subtype.ext (Subtype.ext h))
          change linearPart ((fun _ => 1) + (fun x => bitVal (ZMod 2) (x x₀)) +
            (fun x => bitVal (ZMod 2) (x x₁.1)) + (fun x => G m₀ (fun j => x j.1.1.1)) +
            (1 + c₀) • ((fun _ => 1) + fun x => bitVal (ZMod 2) (x z.1.1))) u₀.1.1.1 ≠ 0
          simp only [linearPart_add, linearPart_smul, linearPart_const, linearPart_coord,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add,
            Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hnez,
            mul_zero, add_zero]
          rw [linearPart_lift3_i]; exact hu₀
        · have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
          set w : ι₃ → Bool := fun j => x j.1.1.1
          cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
            simp only [h0, h1, hz, ↓reduceIte, Bool.true_eq_false] at hev
          · exact absurd hev (by decide)
          · exact absurd hev (by decide)
          · change 1 = coordSlice S₀₁ z false w at hev; rw [hA0_eq] at hev
            have hGw := hc₀ w hev.symm
            simp only [A, h0, h1, hz, bitVal_false, bitVal_true]; rw [hGw]
            rcases zmod2_cases_i c₀ with rfl | rfl <;> decide
          · have hGw := hGm_on_U_gen m₀ w (hA1_imp_U w hev.symm)
            simp only [A, h0, h1, hz, bitVal_false, bitVal_true]; rw [hGw]
            rcases zmod2_cases_i c₀ with rfl | rfl <;> decide
          · change 1 = coordSlice S₁₀ z false w at hev; rw [hB0_eq, ← hW_eq] at hev
            have hGw := hc₀ w hev.symm
            simp only [A, h0, h1, hz, bitVal_false, bitVal_true]; rw [hGw]
            rcases zmod2_cases_i c₀ with rfl | rfl <;> decide
          · have hGw := hGm_on_U_gen m₀ w (hB1_imp_U w hev.symm)
            simp only [A, h0, h1, hz, bitVal_false, bitVal_true]; rw [hGw]
            rcases zmod2_cases_i c₀ with rfl | rfl <;> decide
          · exact absurd hev (by decide)
          · have hGw := hS11_1_G0 w hev.symm
            simp only [A, h0, h1, hz, bitVal_true]; rw [hGw]
            rcases zmod2_cases_i c₀ with rfl | rfl <;> decide

private theorem three_slice_case_33_II {d : ℕ} (hd : 3 ≤ d)
    (hIH : ∀ k < d, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (g : (κ → Bool) → ZMod 2),
      g ∈ lowDegree (ZMod 2) κ k → g ≠ 0 →
      (NoAffineFactor g → 1 ≤ k → satThreshold k ≤ gf2Weight g) ∧
      (IsAffineFlatIndicator k g ∨ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ gf2Weight g))
    {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) ι d) (hno : NoAffineFactor f)
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀})
    (h00 : coordSlice (coordSlice f x₀ false) x₁ false = 0)
    (h11_ne : coordSlice (coordSlice f x₀ true) x₁ true ≠ 0)
    (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (h11_z : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z false = 0)
    (hD_deg : coordDeriv (coordDeriv f x₀) x₁ ∈ lowDegree (ZMod 2) _ (d - 2))
    (hwt_f : gf2Weight f = ((2 : ℝ)⁻¹ ^ (d - 1) + (2 : ℝ)⁻¹ ^ (d - 1) +
      gf2Weight (coordSlice (coordSlice f x₀ true) x₁ true)) / 4)
    (hD0_eq : coordSlice (coordDeriv (coordDeriv f x₀) x₁) z false =
      coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false +
      coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false)
    (hD0_deg : coordSlice (coordDeriv (coordDeriv f x₀) x₁) z false ∈ lowDegree (ZMod 2) _ (d - 2))
    (hS11_1_eq : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z true =
      coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z true +
      coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z true +
      coordSlice (coordDeriv (coordDeriv f x₀) x₁) z true)
    (EA EB : Fin ((d - 2) + 1) → ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (aA bB : Fin ((d - 2) + 1) → ZMod 2)
    (hEA_aff : ∀ j, IsAffine (EA j))
    (hEA_li : LinearIndependent (ZMod 2) (fun j => linearPart (EA j)))
    (hA0_eq : coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false = ∏ j, EA j)
    (hA1_eq : coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z true =
      ∏ j, (EA j + fun _ => aA j))
    (hEB_aff : ∀ j, IsAffine (EB j))
    (hEB_li : LinearIndependent (ZMod 2) (fun j => linearPart (EB j)))
    (hB0_eq : coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false = ∏ j, EB j)
    (hB1_eq : coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z true =
      ∏ j, (EB j + fun _ => bB j))
    (hD0 : coordSlice (coordDeriv (coordDeriv f x₀) x₁) z false ≠ 0) :
    satThreshold d ≤ gf2Weight f := by
  let ι₁ := {j : ι // j ≠ x₀}
  let ι₂ := {j : ι₁ // j ≠ x₁}
  let ι₃ := {j : ι₂ // j ≠ z}
  let S₀₁ := coordSlice (coordSlice f x₀ false) x₁ true
  let S₁₀ := coordSlice (coordSlice f x₀ true) x₁ false
  let S₁₁ := coordSlice (coordSlice f x₀ true) x₁ true
  let D : (ι₂ → Bool) → ZMod 2 := coordDeriv (coordDeriv f x₀) x₁
  change S₁₁ ≠ 0 at h11_ne
  change coordSlice S₁₁ z false = 0 at h11_z
  change D ∈ lowDegree (ZMod 2) ι₂ (d - 2) at hD_deg
  change gf2Weight f = ((2 : ℝ)⁻¹ ^ (d - 1) + (2 : ℝ)⁻¹ ^ (d - 1) + gf2Weight S₁₁) / 4 at hwt_f
  change coordSlice D z false = coordSlice S₀₁ z false + coordSlice S₁₀ z false at hD0_eq
  change coordSlice D z false ∈ lowDegree (ZMod 2) ι₃ (d - 2) at hD0_deg
  change coordSlice S₁₁ z true =
    coordSlice S₀₁ z true + coordSlice S₁₀ z true + coordSlice D z true at hS11_1_eq
  change coordSlice S₀₁ z false = ∏ j, EA j at hA0_eq
  change coordSlice S₀₁ z true = ∏ j, (EA j + fun _ => aA j) at hA1_eq
  change coordSlice S₁₀ z false = ∏ j, EB j at hB0_eq
  change coordSlice S₁₀ z true = ∏ j, (EB j + fun _ => bB j) at hB1_eq
  change coordSlice D z false ≠ 0 at hD0
  have hgoal_of_S11_1 : (2 : ℝ)⁻¹ ^ (d - 3) ≤ gf2Weight (coordSlice S₁₁ z true) →
      satThreshold d ≤ gf2Weight f := by
    intro hle
    have hS11 : (2 : ℝ)⁻¹ ^ (d - 2) ≤ gf2Weight S₁₁ := by
      rw [gf2Weight_eq_avg_coordSlice S₁₁ z, h11_z, gf2Weight_zero, zero_add]
      rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]
      linarith
    have h2 : (2 : ℝ)⁻¹ ^ (d - 2) = 2 * (2 : ℝ)⁻¹ ^ (d - 1) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
    have hwf : (2 : ℝ)⁻¹ ^ (d - 1) ≤ gf2Weight f := by rw [hwt_f]; linarith
    exact (satThreshold_le_inv_two_pow_pred (by omega)).trans hwf
  have hcontra_aff := contra_of_noAffineFactor_coord (d := d) hno
  have hwt_D0_le : gf2Weight (coordSlice D z false) ≤ (2 : ℝ)⁻¹ ^ (d - 2) := by
    rw [hD0_eq, hA0_eq, hB0_eq]
    have h1 := gf2Weight_add_le (coordSlice S₀₁ z false) (coordSlice S₁₀ z false)
    rw [hA0_eq, hB0_eq,
      gf2Weight_of_isAffineFlatIndicator ⟨EA, hEA_aff, hEA_li, rfl⟩,
      gf2Weight_of_isAffineFlatIndicator ⟨EB, hEB_aff, hEB_li, rfl⟩] at h1
    simp only [pow_succ] at h1; linarith
  have hwt_D0 : gf2Weight (coordSlice D z false) = (2 : ℝ)⁻¹ ^ (d - 2) :=
    le_antisymm hwt_D0_le (theorem_2_1 hD0_deg hD0)
  have hdisj : coordSlice S₀₁ z false * coordSlice S₁₀ z false = 0 := by
    have hadd := gf2Weight_add_eq (coordSlice S₀₁ z false) (coordSlice S₁₀ z false)
    rw [← hD0_eq, hwt_D0, hA0_eq, hB0_eq,
      gf2Weight_of_isAffineFlatIndicator ⟨EA, hEA_aff, hEA_li, rfl⟩,
      gf2Weight_of_isAffineFlatIndicator ⟨EB, hEB_aff, hEB_li, rfl⟩] at hadd
    simp only [pow_succ] at hadd
    rw [hA0_eq, hB0_eq]
    exact gf2Weight_eq_zero_iff.mp (by linarith)
  have hD0_flat : IsAffineFlatIndicator (d - 2) (coordSlice D z false) := by
    rcases (hIH (d - 2) (by omega) ι₃ (coordSlice D z false) hD0_deg hD0).2 with hf' | hge
    · exact hf'
    · have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (d - 2) := by positivity
      linarith
  obtain ⟨G, hG_aff, hG_li, hD0_G⟩ := hD0_flat
  have hGm_ex_u : ∀ m₀ : Fin (d - 2), ∃ u : ι₃, linearPart (G m₀) u ≠ 0 := fun m₀ => by
    have hnc : linearPart (G m₀) ≠ 0 := fun h0 =>
      absurd ((linearIndependent_iff'.mp hG_li) {m₀} (fun _ => 1)
        (by simp [h0]) m₀ (Finset.mem_singleton_self m₀)) (by decide)
    by_contra hall; push Not at hall; exact hnc (funext hall)
  have hA0_sub : ∀ w, (∏ j, EA j) w = 1 → (∏ m, G m) w = 1 := by
    intro w hw
    rw [← hD0_G, hD0_eq, Pi.add_apply, hA0_eq, hw]
    have hB0w : coordSlice S₁₀ z false w = 0 := by
      have := congrFun hdisj w
      simp only [Pi.mul_apply, Pi.zero_apply, hA0_eq, hw, one_mul] at this
      exact this
    rw [hB0w, add_zero]
  obtain ⟨jA, hli_GE, hpickA⟩ :=
    flat_subset_codim_one_pick hEA_aff hEA_li hG_aff hG_li hA0_sub
  let E_star : (ι₃ → Bool) → ZMod 2 := EA jA
  have hE_star_aff : IsAffine E_star := hEA_aff jA
  let F_all : Fin ((d - 2) + 1) → (ι₃ → Bool) → ZMod 2 :=
    Fin.snoc (α := fun _ => (ι₃ → Bool) → ZMod 2) G E_star
  have hF_aff : ∀ j, IsAffine (F_all j) := fun j => by
    refine Fin.lastCases ?_ (fun m => ?_) j
    · simpa only [F_all, Fin.snoc_last] using hE_star_aff
    · simpa only [F_all, Fin.snoc_castSucc] using hG_aff m
  have hF_li : LinearIndependent (ZMod 2) (fun j => linearPart (F_all j)) := by
    convert hli_GE using 1
    funext j; refine Fin.lastCases ?_ (fun m => ?_) j <;> simp [F_all, E_star]
  have hF_eq_A0 : (∏ j, F_all j) = ∏ j, EA j := by
    rw [← hpickA]; funext w; simp [F_all, E_star, Fin.prod_univ_castSucc]
  let F_all' : Fin ((d - 2) + 1) → (ι₃ → Bool) → ZMod 2 :=
    Fin.snoc (α := fun _ => (ι₃ → Bool) → ZMod 2) G (1 + E_star)
  have hF'_aff : ∀ j, IsAffine (F_all' j) := fun j => by
    refine Fin.lastCases ?_ (fun m => ?_) j
    · simp only [F_all', Fin.snoc_last]; exact isAffine_add (isAffine_const 1) hE_star_aff
    · simpa only [F_all', Fin.snoc_castSucc] using hG_aff m
  have hF'_li : LinearIndependent (ZMod 2) (fun j => linearPart (F_all' j)) := by
    convert hF_li using 1
    funext j
    refine Fin.lastCases ?_ (fun m => ?_) j
    · have hlin1 : linearPart (1 : (ι₃ → Bool) → ZMod 2) = 0 := linearPart_const 1
      simp [F_all', F_all, linearPart_add, hlin1]
    · simp [F_all', F_all]
  have hF'_eq_B0 : (∏ j, F_all' j) = ∏ j, EB j := by
    rw [← hB0_eq]
    funext w
    have h1 := congrFun hD0_eq w
    rw [hD0_G, hA0_eq, ← hpickA] at h1
    simp only [F_all', Finset.prod_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.add_apply, Pi.one_apply, Pi.mul_apply] at h1 ⊢
    have := congrArg (· + (∏ m : Fin (d - 2), G m w) * E_star w) h1
    have hself := zmod2_add_self_i ((∏ m : Fin (d - 2), G m w) * E_star w)
    calc (∏ m : Fin (d - 2), G m w) * (1 + E_star w)
        = (∏ m : Fin (d - 2), G m w) + (∏ m : Fin (d - 2), G m w) * E_star w := by ring
      _ = coordSlice S₁₀ z false w := by
          rw [this]; rw [add_comm ((∏ m, G m w) * E_star w) (coordSlice S₁₀ z false w),
            add_assoc, hself, add_zero]
  have hA0_F : coordSlice S₀₁ z false = (∏ m : Fin (d - 2), G m) * E_star := by
    rw [hA0_eq, ← hpickA]
  have hB0_F : coordSlice S₁₀ z false = (∏ m : Fin (d - 2), G m) * (1 + E_star) := by
    rw [hB0_eq, ← hF'_eq_B0]; funext w; simp [F_all', Fin.prod_univ_castSucc]
  obtain ⟨a_full, ha_full⟩ :=
    exists_translate_of_flat_eq hF_aff hF_li hEA_aff hEA_li hF_eq_A0 aA
  obtain ⟨b_full, hb_full⟩ :=
    exists_translate_of_flat_eq hF'_aff hF'_li hEB_aff hEB_li hF'_eq_B0 bB
  let a : Fin (d - 2) → ZMod 2 := fun m => a_full m.castSucc
  let a_star : ZMod 2 := a_full (Fin.last (d - 2))
  let b : Fin (d - 2) → ZMod 2 := fun m => b_full m.castSucc
  let b_star : ZMod 2 := b_full (Fin.last (d - 2))
  have hA1_F : coordSlice S₀₁ z true =
      (∏ m : Fin (d - 2), (G m + fun _ => a m)) * (E_star + fun _ => a_star) := by
    rw [hA1_eq, ha_full]; funext w; simp [F_all, a, a_star, Fin.prod_univ_castSucc]
  have hB1_F : coordSlice S₁₀ z true =
      (∏ m : Fin (d - 2), (G m + fun _ => b m)) * (1 + E_star + fun _ => b_star) := by
    rw [hB1_eq, hb_full]; funext w; simp [F_all', b, b_star, Fin.prod_univ_castSucc]
  let D₁ : (ι₃ → Bool) → ZMod 2 := coordDeriv D z
  have hD₁_deg : D₁ ∈ lowDegree (ZMod 2) ι₃ (d - 3) := by
    have hD' : D ∈ lowDegree (ZMod 2) ι₂ ((d - 3) + 1) := by
      rwa [show (d - 3) + 1 = d - 2 by omega]
    exact coordDeriv_mem_lowDegree hD' z
  have hD_true_eq : coordSlice D z true = (∏ m : Fin (d - 2), G m) + D₁ := by
    funext w; simp only [D₁, coordDeriv_apply, Pi.add_apply, hD0_G]
    rw [← add_assoc, zmod2_add_self_i, zero_add]
  have hS11_1_F : coordSlice S₁₁ z true =
      (∏ m : Fin (d - 2), (G m + fun _ => a m)) * (E_star + fun _ => a_star) +
      (∏ m : Fin (d - 2), (G m + fun _ => b m)) * (1 + E_star + fun _ => b_star) +
      (∏ m : Fin (d - 2), G m) + D₁ := by
    rw [hS11_1_eq, hA1_F, hB1_F, hD_true_eq]; ring
  by_cases hab : a = b
  · have hAB_sum :
        (∏ m : Fin (d - 2), (G m + fun _ => a m)) * (E_star + fun _ => a_star) +
        (∏ m : Fin (d - 2), (G m + fun _ => b m)) * (1 + E_star + fun _ => b_star) =
        (1 + a_star + b_star) • (∏ m : Fin (d - 2), (G m + fun _ => a m)) := by
      rw [← hab]; funext w
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        Finset.prod_apply]
      have hE2 := zmod2_add_self_i (E_star w)
      calc (∏ m, (G m w + a m)) * (E_star w + a_star) +
            (∏ m, (G m w + a m)) * (1 + E_star w + b_star)
          = (∏ m, (G m w + a m)) * ((E_star w + E_star w) + (1 + a_star + b_star)) := by ring
        _ = (1 + a_star + b_star) * ∏ m, (G m w + a m) := by rw [hE2, zero_add]; ring
    by_cases hstar : a_star = b_star
    · have hS11_deg : coordSlice S₁₁ z true ∈ lowDegree (ZMod 2) ι₃ (d - 3) := by
        rw [hS11_1_F, hAB_sum, hstar]
        have h1ab : 1 + b_star + b_star = (1 : ZMod 2) := by
          rw [add_assoc, zmod2_add_self_i, add_zero]
        rw [h1ab, one_smul]
        by_cases ha0 : a = 0
        · have hcancel : (∏ m : Fin (d - 2), (G m + fun _ => a m)) +
              (∏ m : Fin (d - 2), G m) = 0 := by
            funext w; simp [ha0, zmod2_add_self_i]
          rw [hcancel, zero_add]; exact hD₁_deg
        · have hd2' : d - 2 = (d - 3) + 1 := by omega
          obtain ⟨G', hG'_aff, hG'_li, hsum_eq, _⟩ := parallel_flat_union
            (fun m : Fin ((d - 3) + 1) => G (m.cast hd2'.symm))
            (fun m => hG_aff _)
            (hG_li.comp (Fin.cast hd2'.symm) (Fin.cast_injective _))
            (fun m => a (m.cast hd2'.symm)) (fun _ => 0)
            (fun h => ha0 (funext fun m => by
              have := congrFun h (m.cast hd2'); simpa using this))
          have hZZ : (∏ m : Fin (d - 2), (G m + fun _ => a m)) +
              (∏ m : Fin (d - 2), G m) = ∏ t : Fin (d - 3), G' t := by
            rw [← hsum_eq]
            funext w; simp only [Pi.add_apply, Finset.prod_apply, add_zero]
            congr 1
            · exact (Finset.prod_equiv (finCongr hd2'.symm) (fun _ => by simp)
                (fun _ _ => rfl)).symm
            · exact (Finset.prod_equiv (finCongr hd2'.symm) (fun _ => by simp)
                (fun _ _ => rfl)).symm
          rw [hZZ]
          exact Submodule.add_mem _
            (isAffineFlatIndicator_mem_lowDegree ⟨G', hG'_aff, hG'_li, rfl⟩).1 hD₁_deg
      have hS11_1_ne : coordSlice S₁₁ z true ≠ 0 := by
        intro h0; apply h11_ne; funext y
        have hy : y = insertCoord z (y z) (fun j => y j.1) := (insertCoord_eta z y).symm
        conv_lhs => rw [hy]
        cases y z
        · exact congrFun h11_z _
        · exact congrFun h0 _
      exact hgoal_of_S11_1 (theorem_2_1 hS11_deg hS11_1_ne)
    · have h1ab : 1 + a_star + b_star = 0 := by
        have : ∀ p q : ZMod 2, p ≠ q → 1 + p + q = 0 := by decide
        exact this _ _ hstar
      have hS11_Z : coordSlice S₁₁ z true = (∏ m : Fin (d - 2), G m) + D₁ := by
        rw [hS11_1_F, hAB_sum, h1ab, zero_smul, zero_add]
      have hG_of_prod_gen : ∀ m₀ y, (∏ m : Fin (d - 2), G m) y = 1 → G m₀ y = 1 := by
        intro m₀ y hy; simp only [Finset.prod_apply] at hy
        rcases zmod2_cases_i (G m₀ y) with h0 | h1
        · rw [Finset.prod_eq_zero (Finset.mem_univ m₀) h0] at hy; exact absurd hy (by decide)
        · exact h1
      have hG_of_prod_a_gen : ∀ (m₀ : Fin (d - 2)) (y : ι₃ → Bool),
          ((∏ m : Fin (d - 2), (G m + fun _ => a m)) : (ι₃ → Bool) → ZMod 2) y = 1 →
            G m₀ y = 1 + a m₀ := by
        intro m₀ y hy; simp only [Finset.prod_apply, Pi.add_apply] at hy
        have h1 : G m₀ y + a m₀ = 1 := by
          rcases zmod2_cases_i (G m₀ y + a m₀) with h0 | h1
          · rw [Finset.prod_eq_zero (Finset.mem_univ m₀) h0] at hy; exact absurd hy (by decide)
          · exact h1
        have := congrArg (· + a m₀) h1
        simpa [add_assoc, zmod2_add_self_i] using this
      by_cases hbig : (2 : ℝ)⁻¹ ^ (d - 3) ≤ gf2Weight (coordSlice S₁₁ z true)
      · exact hgoal_of_S11_1 hbig
      · push Not at hbig
        by_cases hD10 : D₁ = 0
        · by_cases ha0 : a = 0
          · have hGa : (∏ m : Fin (d - 2), (G m + fun _ => a m)) = ∏ m, G m := by
              rw [ha0]; funext y; simp
            let m₀ : Fin (d - 2) := ⟨0, by omega⟩
            obtain ⟨u₀, hu₀⟩ := hGm_ex_u m₀
            refine hcontra_aff (fun x => G m₀ (fun j => x j.1.1.1))
              (lift3_isAffine_i x₀ x₁ z (G m₀) (hG_aff m₀))
              ⟨u₀.1.1.1, by rw [linearPart_lift3_i]; exact hu₀⟩ fun x hx => ?_
            have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
            set w : ι₃ → Bool := fun j => x j.1.1.1
            cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
              simp only [h0, h1, hz, ↓reduceIte, Bool.true_eq_false] at hev
            · exact absurd hev (by decide)
            · exact absurd hev (by decide)
            · change 1 = coordSlice S₀₁ z false w at hev; rw [hA0_F] at hev
              exact hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
            · change 1 = coordSlice S₀₁ z true w at hev; rw [hA1_F, hGa] at hev
              exact hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
            · change 1 = coordSlice S₁₀ z false w at hev; rw [hB0_F] at hev
              exact hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
            · change 1 = coordSlice S₁₀ z true w at hev; rw [hB1_F, ← hab, hGa] at hev
              exact hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
            · exact absurd hev (by decide)
            · change 1 = coordSlice S₁₁ z true w at hev
              rw [hS11_Z, hD10, add_zero] at hev; exact hG_of_prod_gen m₀ w hev.symm
          · obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin (d - 2), a m₀ = 1 := by
              by_contra h; push Not at h
              exact ha0 (funext fun m => (zmod2_cases_i (a m)).resolve_right (h m))
            obtain ⟨u₀, hu₀⟩ := hGm_ex_u m₀
            let A : (ι → Bool) → ZMod 2 := fun x =>
              1 + bitVal (ZMod 2) (x x₀) + bitVal (ZMod 2) (x x₁.1) +
                bitVal (ZMod 2) (x z.1.1) + G m₀ (fun j => x j.1.1.1)
            refine hcontra_aff A
              (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_const 1)
                (isAffine_coord x₀)) (isAffine_coord x₁.1)) (isAffine_coord z.1.1))
                (lift3_isAffine_i x₀ x₁ z (G m₀) (hG_aff m₀)))
              ⟨u₀.1.1.1, ?_⟩ fun x hx => ?_
            · have hne0 : u₀.1.1.1 ≠ x₀ := u₀.1.1.2
              have hne1 : u₀.1.1.1 ≠ x₁.1 := fun h => u₀.1.2 (Subtype.ext h)
              have hnez : u₀.1.1.1 ≠ z.1.1 := fun h => u₀.2 (Subtype.ext (Subtype.ext h))
              change linearPart ((fun _ => 1) + (fun x => bitVal (ZMod 2) (x x₀)) +
                (fun x => bitVal (ZMod 2) (x x₁.1)) + (fun x => bitVal (ZMod 2) (x z.1.1)) +
                (fun x => G m₀ (fun j => x j.1.1.1))) u₀.1.1.1 ≠ 0
              simp only [linearPart_add, linearPart_const, linearPart_coord, Pi.add_apply, zero_add,
                Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hnez, add_zero]
              rw [linearPart_lift3_i]; exact hu₀
            · have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
              set w : ι₃ → Bool := fun j => x j.1.1.1
              cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
                simp only [h0, h1, hz, ↓reduceIte, Bool.true_eq_false] at hev
              · exact absurd hev (by decide)
              · exact absurd hev (by decide)
              · change 1 = coordSlice S₀₁ z false w at hev; rw [hA0_F] at hev
                have hg1 := hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, h0, h1, hz, bitVal_false, bitVal_true]; rw [hg1]; decide
              · change 1 = coordSlice S₀₁ z true w at hev; rw [hA1_F] at hev
                have hg0 : G m₀ w = 0 := by
                  simpa [hm₀, zmod2_add_self_i] using
                    hG_of_prod_a_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, h0, h1, hz, bitVal_false, bitVal_true]; rw [hg0]; decide
              · change 1 = coordSlice S₁₀ z false w at hev; rw [hB0_F] at hev
                have hg1 := hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, h0, h1, hz, bitVal_false, bitVal_true]; rw [hg1]; decide
              · change 1 = coordSlice S₁₀ z true w at hev; rw [hB1_F, ← hab] at hev
                have hg0 : G m₀ w = 0 := by
                  simpa [hm₀, zmod2_add_self_i] using
                    hG_of_prod_a_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, h0, h1, hz, bitVal_false, bitVal_true]; rw [hg0]; decide
              · exact absurd hev (by decide)
              · change 1 = coordSlice S₁₁ z true w at hev
                rw [hS11_Z, hD10, add_zero] at hev
                have hg1 := hG_of_prod_gen m₀ w hev.symm
                simp only [A, h0, h1, hz, bitVal_true]; rw [hg1]; decide
        · have hwt_D1_lt : gf2Weight D₁ < (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (d - 3) := by
            have htri : gf2Weight D₁ ≤
                gf2Weight ((∏ m : Fin (d - 2), G m) + D₁) + gf2Weight (∏ m : Fin (d - 2), G m) := by
              have : D₁ = ((∏ m : Fin (d - 2), G m) + D₁) + ∏ m : Fin (d - 2), G m := by
                funext w; simp only [Pi.add_apply]
                rw [add_comm _ (D₁ w), add_assoc, zmod2_add_self_i, add_zero]
              conv_lhs => rw [this]
              exact gf2Weight_add_le _ _
            rw [gf2Weight_of_isAffineFlatIndicator ⟨G, hG_aff, hG_li, rfl⟩] at htri
            rw [hS11_Z] at hbig
            have h2 : (2 : ℝ)⁻¹ ^ (d - 2) = (2 : ℝ)⁻¹ ^ (d - 3) / 2 := by
              rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]; ring
            linarith
          have hD1_flat : IsAffineFlatIndicator (d - 3) D₁ := by
            rcases (hIH (d - 3) (by omega) ι₃ D₁ hD₁_deg hD10).2 with hf' | hge
            · exact hf'
            · linarith
          have hd2 : d - 2 = (d - 3) + 1 := by omega
          have hsub : ∀ w, (∏ m : Fin (d - 2), G m) w = 1 → D₁ w = 1 :=
            flat_subset_of_wt_add_lt (hd2 ▸ ⟨G, hG_aff, hG_li, rfl⟩) hD1_flat (hS11_Z ▸ hbig)
          obtain ⟨H, hH_aff, hH_li, hD1_eq⟩ := hD1_flat
          obtain ⟨m₀', _, hpick⟩ := flat_subset_codim_one_pick
            (G := fun m : Fin ((d - 3) + 1) => G (m.cast hd2.symm))
            (fun m => hG_aff _)
            (hG_li.comp (Fin.cast hd2.symm) (Fin.cast_injective _))
            hH_aff hH_li (fun w hw => by
              rw [← hD1_eq]; apply hsub w
              convert hw using 1
              simp only [Finset.prod_apply]
              exact (Finset.prod_equiv (finCongr hd2.symm) (fun _ => by simp)
                (fun _ _ => rfl)).symm)
          let m₀ : Fin (d - 2) := m₀'.cast hd2.symm
          have hZ_eq_D1G : (∏ m : Fin (d - 2), G m) = D₁ * G m₀ := by
            rw [hD1_eq, hpick]
            funext w; simp only [Finset.prod_apply]
            exact (Finset.prod_equiv (finCongr hd2.symm) (fun _ => by simp)
              (fun _ _ => rfl)).symm
          have hS11_G0 : ∀ w, coordSlice S₁₁ z true w = 1 → G m₀ w = 0 := by
            intro w hw
            rw [hS11_Z, hZ_eq_D1G] at hw
            simp only [Pi.add_apply, Pi.mul_apply] at hw
            rcases zmod2_cases_i (G m₀ w) with h0 | h1
            · exact h0
            · rw [h1, mul_one, zmod2_add_self_i] at hw; exact absurd hw (by decide)
          obtain ⟨u₀, hu₀⟩ := hGm_ex_u m₀
          rcases zmod2_cases_i (a m₀) with ha0 | ha1
          · let A : (ι → Bool) → ZMod 2 := fun x =>
              1 + bitVal (ZMod 2) (x x₀) + bitVal (ZMod 2) (x x₁.1) +
                G m₀ (fun j => x j.1.1.1)
            refine hcontra_aff A
              (isAffine_add (isAffine_add (isAffine_add (isAffine_const 1)
                (isAffine_coord x₀)) (isAffine_coord x₁.1))
                (lift3_isAffine_i x₀ x₁ z (G m₀) (hG_aff m₀)))
              ⟨u₀.1.1.1, ?_⟩ fun x hx => ?_
            · have hne0 : u₀.1.1.1 ≠ x₀ := u₀.1.1.2
              have hne1 : u₀.1.1.1 ≠ x₁.1 := fun h => u₀.1.2 (Subtype.ext h)
              change linearPart ((fun _ => 1) + (fun x => bitVal (ZMod 2) (x x₀)) +
                (fun x => bitVal (ZMod 2) (x x₁.1)) +
                (fun x => G m₀ (fun j => x j.1.1.1))) u₀.1.1.1 ≠ 0
              simp only [linearPart_add, linearPart_const, linearPart_coord, Pi.add_apply, zero_add,
                Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, add_zero]
              rw [linearPart_lift3_i]; exact hu₀
            · have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
              set w : ι₃ → Bool := fun j => x j.1.1.1
              cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
                simp only [h0, h1, hz, ↓reduceIte, Bool.true_eq_false] at hev
              · exact absurd hev (by decide)
              · exact absurd hev (by decide)
              · change 1 = coordSlice S₀₁ z false w at hev; rw [hA0_F] at hev
                have hg1 := hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, h0, h1, bitVal_false, bitVal_true]; rw [hg1]; decide
              · change 1 = coordSlice S₀₁ z true w at hev; rw [hA1_F] at hev
                have hg1 : G m₀ w = 1 := by
                  simpa [ha0] using hG_of_prod_a_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, h0, h1, bitVal_false, bitVal_true]; rw [hg1]; decide
              · change 1 = coordSlice S₁₀ z false w at hev; rw [hB0_F] at hev
                have hg1 := hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, h0, h1, bitVal_false, bitVal_true]; rw [hg1]; decide
              · change 1 = coordSlice S₁₀ z true w at hev; rw [hB1_F, ← hab] at hev
                have hg1 : G m₀ w = 1 := by
                  simpa [ha0] using hG_of_prod_a_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, h0, h1, bitVal_false, bitVal_true]; rw [hg1]; decide
              · exact absurd hev (by decide)
              · have hg0 := hS11_G0 w hev.symm
                simp only [A, h0, h1, bitVal_true]; rw [hg0]; decide
          · let A : (ι → Bool) → ZMod 2 := fun x =>
              G m₀ (fun j => x j.1.1.1) + bitVal (ZMod 2) (x z.1.1)
            refine hcontra_aff A
              (isAffine_add (lift3_isAffine_i x₀ x₁ z (G m₀) (hG_aff m₀)) (isAffine_coord z.1.1))
              ⟨u₀.1.1.1, ?_⟩ fun x hx => ?_
            · have hnez : u₀.1.1.1 ≠ z.1.1 := fun h => u₀.2 (Subtype.ext (Subtype.ext h))
              change linearPart ((fun x => G m₀ (fun j => x j.1.1.1)) +
                (fun x => bitVal (ZMod 2) (x z.1.1))) u₀.1.1.1 ≠ 0
              simp only [linearPart_add, linearPart_coord, Pi.add_apply,
                Pi.single_eq_of_ne hnez, add_zero]
              rw [linearPart_lift3_i]; exact hu₀
            · have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
              set w : ι₃ → Bool := fun j => x j.1.1.1
              cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
                simp only [h0, h1, hz, ↓reduceIte, Bool.true_eq_false] at hev
              · exact absurd hev (by decide)
              · exact absurd hev (by decide)
              · change 1 = coordSlice S₀₁ z false w at hev; rw [hA0_F] at hev
                have hg1 := hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, hz, bitVal_false, add_zero]; exact hg1
              · change 1 = coordSlice S₀₁ z true w at hev; rw [hA1_F] at hev
                have hg0 : G m₀ w = 0 := by
                  simpa [ha1, zmod2_add_self_i] using
                    hG_of_prod_a_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, hz, bitVal_true]; rw [hg0, zero_add]
              · change 1 = coordSlice S₁₀ z false w at hev; rw [hB0_F] at hev
                have hg1 := hG_of_prod_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, hz, bitVal_false, add_zero]; exact hg1
              · change 1 = coordSlice S₁₀ z true w at hev; rw [hB1_F, ← hab] at hev
                have hg0 : G m₀ w = 0 := by
                  simpa [ha1, zmod2_add_self_i] using
                    hG_of_prod_a_gen m₀ w (zmod2_left_eq_one_of_mul hev)
                simp only [A, hz, bitVal_true]; rw [hg0, zero_add]
              · exact absurd hev (by decide)
              · have hg0 := hS11_G0 w hev.symm
                simp only [A, hz, bitVal_true]; rw [hg0, zero_add]
  · exact hgoal_of_S11_1 (three_slice_case_II_B hd hf hno x₀ x₁ z h00 h11_z
      G E_star hG_aff hE_star_aff hF_li a b a_star b_star hab D₁ hD₁_deg
      hA0_F hA1_F hB0_F hB1_F hS11_1_F)

/-- Three-slice reduction for `d ≥ 3`: given `f` on `(x₀, x₁, y)` with `NoAffineFactor f`,
`f(0, 0, y) = 0`, `S₀₁` and `S₁₀` both codimension-`(d - 1)` flat indicators, and `S₁₁` having
an affine factor `z`, we must have `satThreshold d ≤ gf2Weight f`. -/
theorem three_slice_case {d : ℕ} (hd : 3 ≤ d)
    (hIH : ∀ k < d, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (g : (κ → Bool) → ZMod 2),
      g ∈ lowDegree (ZMod 2) κ k → g ≠ 0 →
      (NoAffineFactor g → 1 ≤ k → satThreshold k ≤ gf2Weight g) ∧
      (IsAffineFlatIndicator k g ∨ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ gf2Weight g))
    {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) ι d) (hno : NoAffineFactor f)
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀})
    (h00 : coordSlice (coordSlice f x₀ false) x₁ false = 0)
    (h01 : IsAffineFlatIndicator (d - 1) (coordSlice (coordSlice f x₀ false) x₁ true))
    (h10 : IsAffineFlatIndicator (d - 1) (coordSlice (coordSlice f x₀ true) x₁ false))
    (h11_ne : coordSlice (coordSlice f x₀ true) x₁ true ≠ 0)
    (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (h11_z : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z false = 0) :
    satThreshold d ≤ gf2Weight f := by
  let ι₁ := {j : ι // j ≠ x₀}
  let ι₂ := {j : ι₁ // j ≠ x₁}
  let ι₃ := {j : ι₂ // j ≠ z}
  let f₀ := coordSlice f x₀ false
  let f₁ := coordSlice f x₀ true
  let S₀₁ := coordSlice f₀ x₁ true
  let S₁₀ := coordSlice f₁ x₁ false
  let S₁₁ := coordSlice f₁ x₁ true
  let D : (ι₂ → Bool) → ZMod 2 := coordDeriv (coordDeriv f x₀) x₁
  have hD_eq : D = S₀₁ + S₁₀ + S₁₁ := by
    funext y
    simp only [D, coordDeriv_apply, coordSlice_apply, Pi.add_apply, f₀, f₁, S₀₁, S₁₀, S₁₁]
    have hz0 := congrFun h00 y
    simp only [coordSlice_apply, Pi.zero_apply] at hz0
    rw [hz0]; ring
  have hD_deg : D ∈ lowDegree (ZMod 2) ι₂ (d - 2) := by
    have h1 : coordDeriv f x₀ ∈ lowDegree (ZMod 2) ι₁ (d - 1) := by
      have h' : f ∈ lowDegree (ZMod 2) ι ((d - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
      exact coordDeriv_mem_lowDegree h' x₀
    have h1' : coordDeriv f x₀ ∈ lowDegree (ZMod 2) ι₁ ((d - 2) + 1) := by
      rwa [show (d - 2) + 1 = d - 1 by omega]
    exact coordDeriv_mem_lowDegree h1' x₁
  have hwt_f : gf2Weight f = ((2 : ℝ)⁻¹ ^ (d - 1) + (2 : ℝ)⁻¹ ^ (d - 1) + gf2Weight S₁₁) / 4 := by
    rw [gf2Weight_eq_avg_coordSlice f x₀, gf2Weight_eq_avg_coordSlice f₀ x₁,
      gf2Weight_eq_avg_coordSlice f₁ x₁, h00, gf2Weight_zero, zero_add,
      gf2Weight_of_isAffineFlatIndicator h01, gf2Weight_of_isAffineFlatIndicator h10]
    ring
  have hcontra_aff := contra_of_noAffineFactor_coord (d := d) hno
  have hno_mixed : ∀ {g₁ g₂ : (ι₃ → Bool) → ZMod 2},
      IsAffineFlatIndicator (d - 1) g₁ →
      (g₂ = 0 ∨ IsAffineFlatIndicator (d - 2) g₂) →
      g₁ + g₂ ∈ lowDegree (ZMod 2) ι₃ (d - 2) → False := by
    intro g₁ g₂ hg₁ hg₂ hsum
    have hg₂_deg : g₂ ∈ lowDegree (ZMod 2) ι₃ (d - 2) := by
      rcases hg₂ with rfl | hflat
      · exact Submodule.zero_mem _
      · exact (isAffineFlatIndicator_mem_lowDegree hflat).1
    have hg₁_deg : g₁ ∈ lowDegree (ZMod 2) ι₃ (d - 2) := by
      have heq : g₁ = (g₁ + g₂) + g₂ := by
        funext w; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self_i, add_zero]
      rw [heq]; exact Submodule.add_mem _ hsum hg₂_deg
    have hge := theorem_2_1 hg₁_deg (isAffineFlatIndicator_mem_lowDegree hg₁).2
    rw [gf2Weight_of_isAffineFlatIndicator hg₁] at hge
    have hlt : (2 : ℝ)⁻¹ ^ (d - 1) < (2 : ℝ)⁻¹ ^ (d - 2) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (d - 2) := by positivity
      linarith
    linarith
  have hD0_eq : coordSlice D z false =
      coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false +
      coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false := by
    funext w
    have h1 := congrFun hD_eq (insertCoord z false w)
    have h2 := congrFun h11_z w
    simp only [coordSlice_apply, Pi.add_apply, Pi.zero_apply, S₀₁, S₁₀, S₁₁, f₀, f₁] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  have hD0_deg : coordSlice D z false ∈ lowDegree (ZMod 2) ι₃ (d - 2) :=
    coordSlice_mem_lowDegree hD_deg z false
  have hd1 : d - 1 = (d - 2) + 1 := by omega
  rcases isAffineFlatIndicator_slice_trichotomy (hd1 ▸ h01) z with
    ⟨hA0, hA1_flat⟩ | ⟨hA1, hA0_flat⟩ | ⟨EA, aA, hEA_aff, hEA_li, hA0_eq, hA1_eq⟩
  · rcases isAffineFlatIndicator_slice_trichotomy (hd1 ▸ h10) z with
      ⟨hB0, _⟩ | ⟨hB1, _⟩ | ⟨EB, _, hEB_aff, hEB_li, hB0_eq, _⟩
    · refine hcontra_aff (fun x => bitVal (ZMod 2) (x z.1.1)) (isAffine_coord z.1.1)
        ⟨z.1.1, by simp [linearPart_coord]⟩ fun x hx => ?_
      have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
      cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
        simp [h0, h1, hz, hA0, hB0, bitVal_true] at hev ⊢
    · refine hcontra_aff (fun x => 1 + bitVal (ZMod 2) (x x₁.1) + bitVal (ZMod 2) (x z.1.1))
        (isAffine_add (isAffine_add (isAffine_const 1) (isAffine_coord x₁.1))
          (isAffine_coord z.1.1))
        ⟨z.1.1, by
          have hne : z.1.1 ≠ x₁.1 := fun h => z.2 (Subtype.ext h)
          change linearPart ((fun _ => 1) + (fun x => bitVal (ZMod 2) (x x₁.1)) +
            (fun x => bitVal (ZMod 2) (x z.1.1))) z.1.1 ≠ 0
          simp [linearPart_add, linearPart_const, linearPart_coord, hne]⟩ fun x hx => ?_
      have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
      cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
        simp [h0, h1, hz, hA0, hB1, bitVal_false, bitVal_true, zmod2_add_self_i] at hev ⊢
    · exfalso
      refine hno_mixed (g₁ := coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false)
        (g₂ := 0) (hd1.symm ▸ ⟨EB, hEB_aff, hEB_li, hB0_eq⟩) (Or.inl rfl) ?_
      simpa [hD0_eq, hA0] using hD0_deg
  · rcases isAffineFlatIndicator_slice_trichotomy (hd1 ▸ h10) z with
      ⟨hB0, _⟩ | ⟨hB1, _⟩ | ⟨EB, _, hEB_aff, hEB_li, hB0_eq, _⟩
    · refine hcontra_aff (fun x => 1 + bitVal (ZMod 2) (x x₀) + bitVal (ZMod 2) (x z.1.1))
        (isAffine_add (isAffine_add (isAffine_const 1) (isAffine_coord x₀))
          (isAffine_coord z.1.1))
        ⟨z.1.1, by
          have hne : z.1.1 ≠ x₀ := z.1.2
          change linearPart ((fun _ => 1) + (fun x => bitVal (ZMod 2) (x x₀)) +
            (fun x => bitVal (ZMod 2) (x z.1.1))) z.1.1 ≠ 0
          simp [linearPart_add, linearPart_const, linearPart_coord, hne]⟩ fun x hx => ?_
      have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
      cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
        simp [h0, h1, hz, hA1, hB0, bitVal_false, bitVal_true, zmod2_add_self_i] at hev ⊢
    · refine hcontra_aff (fun x => bitVal (ZMod 2) (x x₀) + bitVal (ZMod 2) (x x₁.1) +
          bitVal (ZMod 2) (x z.1.1))
        (isAffine_add (isAffine_add (isAffine_coord x₀) (isAffine_coord x₁.1))
          (isAffine_coord z.1.1))
        ⟨z.1.1, by
          have hne0 : z.1.1 ≠ x₀ := z.1.2
          have hne1 : z.1.1 ≠ x₁.1 := fun h => z.2 (Subtype.ext h)
          change linearPart ((fun x => bitVal (ZMod 2) (x x₀)) +
            (fun x => bitVal (ZMod 2) (x x₁.1)) +
            (fun x => bitVal (ZMod 2) (x z.1.1))) z.1.1 ≠ 0
          simp [linearPart_add, linearPart_coord, hne0, hne1]⟩ fun x hx => ?_
      have hev := three_slice_eval_i x₀ x₁ z h00 h11_z x; rw [hx] at hev
      cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
        simp [h0, h1, hz, hA1, hB1, bitVal_false, bitVal_true, zmod2_add_self_i] at hev ⊢
    · exfalso
      refine hno_mixed (g₁ := coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false)
        (g₂ := coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false)
        (hd1.symm ▸ ⟨EB, hEB_aff, hEB_li, hB0_eq⟩) (Or.inr hA0_flat) ?_
      simpa [hD0_eq, add_comm] using hD0_deg
  · rcases isAffineFlatIndicator_slice_trichotomy (hd1 ▸ h10) z with
      ⟨hB0, _⟩ | ⟨hB1, hB0_flat⟩ | ⟨EB, bB, hEB_aff, hEB_li, hB0_eq, hB1_eq⟩
    · exfalso
      refine hno_mixed (g₁ := coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false)
        (g₂ := 0) (hd1.symm ▸ ⟨EA, hEA_aff, hEA_li, hA0_eq⟩) (Or.inl rfl) ?_
      simpa [hD0_eq, hB0] using hD0_deg
    · exfalso
      refine hno_mixed (g₁ := coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false)
        (g₂ := coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false)
        (hd1.symm ▸ ⟨EA, hEA_aff, hEA_li, hA0_eq⟩) (Or.inr hB0_flat) ?_
      simpa [hD0_eq] using hD0_deg
    · have hS11_1_eq : coordSlice S₁₁ z true =
          coordSlice S₀₁ z true + coordSlice S₁₀ z true + coordSlice D z true := by
        funext w
        have h1 := congrFun hD_eq (insertCoord z true w)
        simp only [coordSlice_apply, Pi.add_apply] at h1 ⊢
        rw [h1]
        set a := S₀₁ (insertCoord z true w)
        set b := S₁₀ (insertCoord z true w)
        set c := S₁₁ (insertCoord z true w)
        calc c = (a + a) + (b + b) + c := by
              rw [zmod2_add_self_i, zmod2_add_self_i, zero_add, zero_add]
          _ = a + b + (a + b + c) := by ring
      by_cases hD0 : coordSlice D z false = 0
      · exact three_slice_case_33_I hd hIH hno x₀ x₁ h00 h11_ne z h11_z hD_deg hwt_f
          hD0_eq hS11_1_eq EA EB aA bB hEA_aff hEA_li hA0_eq hA1_eq
          hEB_aff hEB_li hB0_eq hB1_eq hD0
      · exact three_slice_case_33_II hd hIH hf hno x₀ x₁ h00 h11_ne z h11_z hD_deg hwt_f
          hD0_eq hD0_deg hS11_1_eq EA EB aA bB hEA_aff hEA_li hA0_eq hA1_eq
          hEB_aff hEB_li hB0_eq hB1_eq hD0

end Papers.toc_v009a027
