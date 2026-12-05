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

public import Papers.toc_v009a027.FlatGeometry
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Slice Reduction Case (3,3)-II-B (Appendix A)

This helper module isolates Case (3,3)-II-B (`a ≠ b`) of the three-slice reduction in the proof
of Theorem 2.2 of Johan Håstad's paper
*"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"* (`doi:10.4086/toc.2013.v009a027`),
both for `d = 3` (via an explicit affine factor) and for `d ≥ 4` (via an orthogonal linear
combination `L_w` of the common flat equations).

## Main results

* `Papers.toc_v009a027.three_slice_case_II_B`: resolves Case (3,3)-II-B (`a ≠ b`), proving
  `gf2Weight (coordSlice S₁₁ z true) ≥ 2 ^ -(d - 3)`.
-/

public section

namespace Papers.toc_v009a027

open Finset Cslib.BitString
open scoped BigOperators

private theorem zmod2_cases_ii (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
private theorem zmod2_add_self_ii (z : ZMod 2) : z + z = 0 := by decide +revert

/-- A nonzero `ZMod 2`-linear combination exists in the kernel of a single linear functional on
`Fin (m + 2) → ZMod 2`. -/
private theorem exists_nonzero_orth_vec {m : ℕ} (v : Fin (m + 2) → ZMod 2) :
    ∃ lam : Fin (m + 2) → ZMod 2, lam ≠ 0 ∧ ∑ j, lam j * v j = 0 := by
  let φ : (Fin (m + 2) → ZMod 2) → ZMod 2 := fun lam => ∑ j, lam j * v j
  have hlt : Fintype.card (ZMod 2) < Fintype.card (Fin (m + 2) → ZMod 2) := by
    simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin]
    have : 4 ≤ 2 ^ (m + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨u, w, huw, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt
  refine ⟨u + w, ?_, ?_⟩
  · intro h0; apply huw; funext j
    have hj := congrFun h0 j
    simp only [Pi.add_apply, Pi.zero_apply] at hj
    have := congrArg (· + w j) hj
    simpa [add_assoc, zmod2_add_self_ii] using this
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    change φ u + φ w = 0
    rw [hφ, zmod2_add_self_ii]

/-- Finite `ZMod 2` verification for the `d = 3`, `a ≠ b` subcase: for every valid tuple
`(a0, b0, a_star, b_star, c)` with `a0 ≠ b0`, an explicit linear form in `(x₀, x₁, z, G0, E_star)`
with coefficient `1` on `E_star` equals `1` on all satisfying assignments of `f`. -/
private theorem d3_case_II_B_aff_coeffs (a0 b0 a_star b_star c : ZMod 2) (hab : a0 ≠ b0) :
    ∃ k0 kx0 kx1 kz kG : ZMod 2,
      ∀ b_x0 b_x1 b_z g e : ZMod 2,
        (if b_x0 = 0 then
          if b_x1 = 0 then 0
          else if b_z = 0 then g * e else (g + a0) * (e + a_star)
        else
          if b_x1 = 0 then
            if b_z = 0 then g * (1 + e) else (g + b0) * (1 + e + b_star)
          else
            if b_z = 0 then 0
            else (g + a0) * (e + a_star) + (g + b0) * (1 + e + b_star) + g + c) = 1 →
        k0 + kx0 * b_x0 + kx1 * b_x1 + kz * b_z + kG * g + e = 1 := by
  refine ⟨a0 + c + a_star + b_star, 1 + a0 + c, a0 + c,
    if a0 = 0 then a_star else b_star, a_star + b_star, ?_⟩
  revert a0 b0 a_star b_star c hab
  decide

private theorem lift3_isAffine {ι : Type} [Finite ι]
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀}) (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (E : ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2) (hE : IsAffine E) :
    IsAffine (fun x : ι → Bool => E (fun j => x j.1.1.1)) := by
  have := Fintype.ofFinite ι
  classical
  exact comp_mem_lowDegree_of_isAffineMap hE (fun j => isAffine_coord j.1.1.1)

private theorem linearPart_lift3 {ι : Type} [DecidableEq ι]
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

private theorem three_slice_eval {ι : Type} [DecidableEq ι] {f : (ι → Bool) → ZMod 2}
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

private theorem three_slice_case_II_B_d3
    {ι : Type} [Finite ι] [DecidableEq ι] {f : (ι → Bool) → ZMod 2}
    (hno : NoAffineFactor f)
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀}) (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (h00 : coordSlice (coordSlice f x₀ false) x₁ false = 0)
    (h11_z : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z false = 0)
    (G : Fin 1 → ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (E_star : ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (hG_aff : ∀ m, IsAffine (G m)) (hE_star_aff : IsAffine E_star)
    (hF_li : LinearIndependent (ZMod 2)
      (fun j : Fin 2 =>
        linearPart (Fin.snoc
          (α := fun _ => ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
          G E_star j)))
    (a b : Fin 1 → ZMod 2) (a_star b_star : ZMod 2) (hab : a ≠ b)
    (D₁ : ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (hD₁_deg : D₁ ∈ lowDegree (ZMod 2) _ 0)
    (hA0_F : coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false =
      (∏ m : Fin 1, G m) * E_star)
    (hA1_F : coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z true =
      (∏ m : Fin 1, (G m + fun _ => a m)) * (E_star + fun _ => a_star))
    (hB0_F : coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false =
      (∏ m : Fin 1, G m) * (1 + E_star))
    (hB1_F : coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z true =
      (∏ m : Fin 1, (G m + fun _ => b m)) * (1 + E_star + fun _ => b_star))
    (hS11_1_F : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z true =
      (∏ m : Fin 1, (G m + fun _ => a m)) * (E_star + fun _ => a_star) +
      (∏ m : Fin 1, (G m + fun _ => b m)) * (1 + E_star + fun _ => b_star) +
      (∏ m : Fin 1, G m) + D₁) : False := by
  have := Fintype.ofFinite ι
  let ι₃ := {j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z}
  let G0 : (ι₃ → Bool) → ZMod 2 := G ⟨0, by omega⟩
  have hG0_aff : IsAffine G0 := hG_aff ⟨0, by omega⟩
  have hE_nc : linearPart E_star ≠ 0 := fun h0 =>
    absurd ((linearIndependent_iff'.mp hF_li) {Fin.last 1} (fun _ => 1)
      (by simp only [Finset.sum_singleton, one_smul]; rw [Fin.snoc_last, h0])
      (Fin.last 1) (Finset.mem_singleton_self _)) (by decide)
  have hG0_E_li : LinearIndependent (ZMod 2) ![linearPart G0, linearPart E_star] := by
    convert hF_li using 1
    funext j; fin_cases j <;> rfl
  have hE_lin_ne_G0 : linearPart E_star ≠ linearPart G0 := by
    intro heq
    have h0 : (1 : ZMod 2) • linearPart G0 + (1 : ZMod 2) • linearPart E_star = 0 := by
      rw [one_smul, one_smul, heq]; funext i; exact zmod2_add_self_ii _
    have := (linearIndependent_iff'.mp hG0_E_li) Finset.univ (fun _ => 1)
      (by simpa [Fin.sum_univ_two] using h0) 0 (Finset.mem_univ 0)
    exact absurd this (by decide)
  have hex_E : ∃ u : ι₃, linearPart E_star u ≠ 0 := by
    by_contra h; push Not at h; exact hE_nc (funext h)
  obtain ⟨uE, huE⟩ := hex_E
  have hex_GE : ∃ u : ι₃, linearPart G0 u + linearPart E_star u ≠ 0 := by
    by_contra h; push Not at h; apply hE_lin_ne_G0; funext u
    have := congrArg (· + linearPart E_star u) (h u)
    simpa [add_assoc, zmod2_add_self_ii] using this.symm
  obtain ⟨uGE, huGE⟩ := hex_GE
  set c : ZMod 2 := D₁ (fun _ => false)
  have hD1_const : ∀ w, D₁ w = c := fun w =>
    eq_const_of_mem_lowDegree_zero hD₁_deg w (fun _ => false)
  have hab0 : a ⟨0, by omega⟩ ≠ b ⟨0, by omega⟩ := fun h =>
    hab (funext fun m => by fin_cases m; exact h)
  have hS11_eval (w : ι₃ → Bool) :
      coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z true w =
        (G0 w + a ⟨0, by omega⟩) * (E_star w + a_star) +
        (G0 w + b ⟨0, by omega⟩) * (1 + E_star w + b_star) + G0 w + c := by
    have := congrFun hS11_1_F w
    simpa [G0, hD1_const, Fin.prod_univ_one] using this
  have hA0_ev (w : ι₃ → Bool) :
      coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false w = G0 w * E_star w := by
    have := congrFun hA0_F w; simpa [G0, Fin.prod_univ_one] using this
  have hA1_ev (w : ι₃ → Bool) :
      coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z true w =
        (G0 w + a ⟨0, by omega⟩) * (E_star w + a_star) := by
    have := congrFun hA1_F w; simpa [G0, Fin.prod_univ_one] using this
  have hB0_ev (w : ι₃ → Bool) :
      coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false w =
        G0 w * (1 + E_star w) := by
    have := congrFun hB0_F w; simpa [G0, Fin.prod_univ_one] using this
  have hB1_ev (w : ι₃ → Bool) :
      coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z true w =
        (G0 w + b ⟨0, by omega⟩) * (1 + E_star w + b_star) := by
    have := congrFun hB1_F w; simpa [G0, Fin.prod_univ_one] using this
  obtain ⟨k0, kx0, kx1, kz, kG, hcoeffs⟩ :=
    d3_case_II_B_aff_coeffs (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) a_star b_star c hab0
  let A : (ι → Bool) → ZMod 2 := fun x =>
    k0 + kx0 * bitVal (ZMod 2) (x x₀) + kx1 * bitVal (ZMod 2) (x x₁.1) +
      kz * bitVal (ZMod 2) (x z.1.1) + kG * G0 (fun j => x j.1.1.1) +
      E_star (fun j => x j.1.1.1)
  have hA_aff : IsAffine A :=
    isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add
      (isAffine_const k0) (isAffine_smul kx0 (isAffine_coord x₀)))
      (isAffine_smul kx1 (isAffine_coord x₁.1)))
      (isAffine_smul kz (isAffine_coord z.1.1)))
      (isAffine_smul kG (lift3_isAffine x₀ x₁ z G0 hG0_aff)))
      (lift3_isAffine x₀ x₁ z E_star hE_star_aff)
  have hA_nc : linearPart A ≠ 0 := by
    intro hlin0
    rcases zmod2_cases_ii kG with hk0 | hk1
    · have hAt := congrFun hlin0 uE.1.1.1
      have hne0 : uE.1.1.1 ≠ x₀ := uE.1.1.2
      have hne1 : uE.1.1.1 ≠ x₁.1 := fun h => uE.1.2 (Subtype.ext h)
      have hnez : uE.1.1.1 ≠ z.1.1 := fun h => uE.2 (Subtype.ext (Subtype.ext h))
      change linearPart ((fun _ => k0) + kx0 • (fun x => bitVal (ZMod 2) (x x₀)) +
        kx1 • (fun x => bitVal (ZMod 2) (x x₁.1)) +
        kz • (fun x => bitVal (ZMod 2) (x z.1.1)) +
        kG • (fun x => G0 (fun j => x j.1.1.1)) +
        (fun x => E_star (fun j => x j.1.1.1))) uE.1.1.1 = 0 at hAt
      simp only [linearPart_add, linearPart_smul, linearPart_const, linearPart_coord,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add,
        Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hnez,
        hk0, mul_zero, zero_mul, add_zero] at hAt
      rw [linearPart_lift3] at hAt
      exact huE hAt
    · have hAt := congrFun hlin0 uGE.1.1.1
      have hne0 : uGE.1.1.1 ≠ x₀ := uGE.1.1.2
      have hne1 : uGE.1.1.1 ≠ x₁.1 := fun h => uGE.1.2 (Subtype.ext h)
      have hnez : uGE.1.1.1 ≠ z.1.1 := fun h => uGE.2 (Subtype.ext (Subtype.ext h))
      change linearPart ((fun _ => k0) + kx0 • (fun x => bitVal (ZMod 2) (x x₀)) +
        kx1 • (fun x => bitVal (ZMod 2) (x x₁.1)) +
        kz • (fun x => bitVal (ZMod 2) (x z.1.1)) +
        kG • (fun x => G0 (fun j => x j.1.1.1)) +
        (fun x => E_star (fun j => x j.1.1.1))) uGE.1.1.1 = 0 at hAt
      simp only [linearPart_add, linearPart_smul, linearPart_const, linearPart_coord,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add,
        Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hnez,
        hk1, mul_zero, one_mul, add_zero] at hAt
      rw [linearPart_lift3, linearPart_lift3] at hAt
      exact huGE hAt
  apply hno
  refine ⟨A, ⟨hA_aff, hA_nc⟩, fun x hx => ?_⟩
  have hev := three_slice_eval x₀ x₁ z h00 h11_z x; rw [hx] at hev
  apply hcoeffs (bitVal (ZMod 2) (x x₀)) (bitVal (ZMod 2) (x x₁.1))
    (bitVal (ZMod 2) (x z.1.1)) (G0 (fun j => x j.1.1.1)) (E_star (fun j => x j.1.1.1))
  cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
    simp only [h0, h1, hz, ↓reduceIte, Bool.true_eq_false, bitVal_false, bitVal_true, one_ne_zero,
      hA0_ev, hA1_ev, hB0_ev, hB1_ev, hS11_eval] at hev ⊢ <;>
    exact hev.symm

private theorem three_slice_case_II_B_d4_T0 {d : ℕ} (hd4 : 4 ≤ d)
    {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) ι d) (hno : NoAffineFactor f)
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀}) (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (h00 : coordSlice (coordSlice f x₀ false) x₁ false = 0)
    (h11_z : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z false = 0)
    (G : Fin (d - 2) → ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (lam : Fin (d - 2) → ZMod 2) (c₀ c₁ : ZMod 2)
    (e₃' : ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) ≃
      ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool))
    (he₃' : IsAffineEquiv e₃')
    (iL : {j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z})
    (hLw_e₃' : ∀ w, (∑ m : Fin (d - 2), lam m * G m (e₃' w)) + (1 + c₀ + c₁) =
      bitVal (ZMod 2) (w iL))
    (hLfull_aff : IsAffine (fun x : ι → Bool =>
      (∑ m : Fin (d - 2), lam m * G m (fun j => x j.1.1.1)) +
        c₁ * bitVal (ZMod 2) (x z.1.1) + (1 + c₀)))
    (hLfull_on_A0 : ∀ w, coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false w = 1 →
      (∑ m : Fin (d - 2), lam m * G m w) + (1 + c₀) = 1)
    (hLfull_on_B0 : ∀ w, coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false w = 1 →
      (∑ m : Fin (d - 2), lam m * G m w) + (1 + c₀) = 1)
    (hLfull_on_A1 : ∀ w, coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z true w = 1 →
      (∑ m : Fin (d - 2), lam m * G m w) + (1 + c₀ + c₁) = 1)
    (hLfull_on_B1 : ∀ w, coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z true w = 1 →
      (∑ m : Fin (d - 2), lam m * G m w) + (1 + c₀ + c₁) = 1) :
    (2 : ℝ)⁻¹ ^ (d - 3) ≤
      gf2Weight (coordSlice (coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z true ∘ e₃')
        iL false) := by
  let ι₁ := {j : ι // j ≠ x₀}
  let ι₂ := {j : ι₁ // j ≠ x₁}
  let ι₃ := {j : ι₂ // j ≠ z}
  let S₀₁ := coordSlice (coordSlice f x₀ false) x₁ true
  let S₁₀ := coordSlice (coordSlice f x₀ true) x₁ false
  let S₁₁ := coordSlice (coordSlice f x₀ true) x₁ true
  let T : (ι₃ → Bool) → ZMod 2 := coordSlice S₁₁ z true ∘ e₃'
  let L_full : (ι → Bool) → ZMod 2 := fun x =>
    (∑ m : Fin (d - 2), lam m * G m (fun j => x j.1.1.1)) +
      c₁ * bitVal (ZMod 2) (x z.1.1) + (1 + c₀)
  let liftE₃ : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x => insertCoord x₀ (x x₀)
        (insertCoord x₁ (x x₁.1) (insertCoord z (x z.1.1) (e₃' (fun j => x j.1.1.1))))
      invFun := fun x => insertCoord x₀ (x x₀)
        (insertCoord x₁ (x x₁.1) (insertCoord z (x z.1.1) (e₃'.symm (fun j => x j.1.1.1))))
      left_inv := fun x => by
        funext u
        by_cases h0 : u = x₀
        · subst h0; simp
        · by_cases h1 : (⟨u, h0⟩ : ι₁) = x₁
          · have hu1 : u = x₁.1 := congrArg Subtype.val h1
            subst hu1; simp [h0]
          · by_cases h2 : (⟨⟨u, h0⟩, h1⟩ : ι₂) = z
            · have hu2 : u = z.1.1 := congrArg (fun t => t.1.1) h2
              subst hu2; simp [h0, h1]
            · have hproj : (fun j : ι₃ => insertCoord x₀ (x x₀)
                  (insertCoord x₁ (x x₁.1)
                    (insertCoord z (x z.1.1) (e₃' (fun j => x j.1.1.1)))) j.1.1.1) =
                  e₃' (fun j => x j.1.1.1) := by
                funext j; simp [j.1.1.2, j.1.2, j.2]
              dsimp only; rw [hproj]; simp [h0, h1, h2]
      right_inv := fun x => by
        funext u
        by_cases h0 : u = x₀
        · subst h0; simp
        · by_cases h1 : (⟨u, h0⟩ : ι₁) = x₁
          · have hu1 : u = x₁.1 := congrArg Subtype.val h1
            subst hu1; simp [h0]
          · by_cases h2 : (⟨⟨u, h0⟩, h1⟩ : ι₂) = z
            · have hu2 : u = z.1.1 := congrArg (fun t => t.1.1) h2
              subst hu2; simp [h0, h1]
            · have hproj : (fun j : ι₃ => insertCoord x₀ (x x₀)
                  (insertCoord x₁ (x x₁.1)
                    (insertCoord z (x z.1.1) (e₃'.symm (fun j => x j.1.1.1)))) j.1.1.1) =
                  e₃'.symm (fun j => x j.1.1.1) := by
                funext j; simp [j.1.1.2, j.1.2, j.2]
              dsimp only; rw [hproj]; simp [h0, h1, h2] }
  have hliftE₃_aff : IsAffineEquiv liftE₃ := by
    have hmap : ∀ (e0 : (ι₃ → Bool) → (ι₃ → Bool)), IsAffineMap e0 →
        IsAffineMap (fun x : ι → Bool => insertCoord x₀ (x x₀)
          (insertCoord x₁ (x x₁.1)
            (insertCoord z (x z.1.1) (e0 (fun j => x j.1.1.1))))) := by
      intro e0 he0 u
      by_cases h0 : u = x₀
      · rw [h0]; simpa using isAffine_coord x₀
      · by_cases h1 : (⟨u, h0⟩ : ι₁) = x₁
        · have hu1 : u = x₁.1 := congrArg Subtype.val h1
          subst hu1; simpa [h0] using isAffine_coord x₁.1
        · by_cases h2 : (⟨⟨u, h0⟩, h1⟩ : ι₂) = z
          · have hu2 : u = z.1.1 := congrArg (fun t => t.1.1) h2
            subst hu2; simpa [h0, h1] using isAffine_coord z.1.1
          · have heq : (fun x : ι → Bool => bitVal (ZMod 2) (insertCoord x₀ (x x₀)
                (insertCoord x₁ (x x₁.1)
                  (insertCoord z (x z.1.1) (e0 (fun j => x j.1.1.1)))) u)) =
                fun x => bitVal (ZMod 2) (e0 (fun j => x j.1.1.1) ⟨⟨⟨u, h0⟩, h1⟩, h2⟩) := by
              funext x; simp [h0, h1, h2]
            rw [heq]
            exact lift3_isAffine x₀ x₁ z _ (he0 ⟨⟨⟨u, h0⟩, h1⟩, h2⟩)
    exact ⟨hmap e₃' he₃'.1, hmap e₃'.symm he₃'.2⟩
  let L_after : (ι → Bool) → ZMod 2 := L_full ∘ liftE₃
  have hL_after_eq : ∀ x, L_after x =
      bitVal (ZMod 2) (x iL.1.1.1) + c₁ * (1 + bitVal (ZMod 2) (x z.1.1)) := by
    intro x
    have hproj : (fun j : {j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} =>
        liftE₃ x j.1.1.1) = e₃' (fun j => x j.1.1.1) := by
      funext j; simp [liftE₃, j.1.1.2, j.1.2, j.2]
    have hz' : liftE₃ x z.1.1 = x z.1.1 := by
      simp [liftE₃, z.1.2, z.2]
    have hLw_at := hLw_e₃' (fun j => x j.1.1.1)
    simp only [L_after, Function.comp_apply, L_full, hz']
    simp_rw [hproj]
    calc (∑ m, lam m * G m (e₃' fun j => x j.1.1.1)) +
          c₁ * bitVal (ZMod 2) (x z.1.1) + (1 + c₀)
        = ((∑ m, lam m * G m (e₃' fun j => x j.1.1.1)) + (1 + c₀ + c₁)) +
          c₁ * (1 + bitVal (ZMod 2) (x z.1.1)) := by
            have hcc : c₁ + c₁ = 0 := zmod2_add_self_ii c₁
            calc _ = (∑ m, lam m * G m (e₃' fun j => x j.1.1.1)) +
                    c₁ * bitVal (ZMod 2) (x z.1.1) + (1 + c₀) + (c₁ + c₁) := by
                  rw [hcc, add_zero]
              _ = _ := by ring
      _ = bitVal (ZMod 2) (x iL.1.1.1) + c₁ * (1 + bitVal (ZMod 2) (x z.1.1)) := by
            rw [hLw_at]
  have hL_after_aff : IsAffine L_after :=
    comp_mem_lowDegree_of_isAffineMap hLfull_aff hliftE₃_aff.1
  have hL_after_lin : linearPart L_after iL.1.1.1 = 1 := by
    have hne : iL.1.1.1 ≠ z.1.1 := fun h => iL.2 (Subtype.ext (Subtype.ext h))
    have heq : L_after = (fun x => bitVal (ZMod 2) (x iL.1.1.1)) +
        c₁ • ((fun _ => 1) + fun x => bitVal (ZMod 2) (x z.1.1)) := funext hL_after_eq
    rw [heq, linearPart_add, linearPart_smul, linearPart_add, linearPart_const,
      linearPart_coord, linearPart_coord]
    simp [hne]
  let eShift := affineSwapEquiv L_after hL_after_aff iL.1.1.1 hL_after_lin
  have heShift := isAffineEquiv_affineSwapEquiv hL_after_aff hL_after_lin
  let f_s : (ι → Bool) → ZMod 2 := f ∘ liftE₃ ∘ eShift
  have hf_s_deg : f_s ∈ lowDegree (ZMod 2) ι d :=
    comp_mem_lowDegree_of_isAffineMap hf (isAffineEquiv_trans heShift hliftE₃_aff).1
  have hf_s_iL_false : ∀ x, x iL.1.1.1 = false →
      f_s x = bitVal (ZMod 2) (x x₀) * bitVal (ZMod 2) (x x₁.1) *
        bitVal (ZMod 2) (x z.1.1) *
        coordSlice T iL false (fun j => x j.1.1.1.1) := by
    intro x hxiL
    have hL0 : L_full (liftE₃ (eShift x)) = 0 := by
      have h1 := comp_affineSwapEquiv hL_after_aff hL_after_lin x
      simpa [L_after, hxiL, bitVal_false] using h1
    have hx0' : liftE₃ (eShift x) x₀ = x x₀ := by
      have hne : x₀ ≠ iL.1.1.1 := iL.1.1.2.symm
      simp only [liftE₃, Equiv.coe_fn_mk, insertCoord_self]
      change affineSwap L_after iL.1.1.1 x x₀ = x x₀
      simp [hne]
    have hx1' : liftE₃ (eShift x) x₁.1 = x x₁.1 := by
      have hne : x₁.1 ≠ iL.1.1.1 := fun h => iL.1.2 (Subtype.ext h.symm)
      simp only [liftE₃, Equiv.coe_fn_mk, insertCoord_of_ne x₁.2, insertCoord_self]
      change affineSwap L_after iL.1.1.1 x x₁.1 = x x₁.1
      simp [hne]
    have hxz' : liftE₃ (eShift x) z.1.1 = x z.1.1 := by
      have hne : z.1.1 ≠ iL.1.1.1 := fun h => iL.2 (Subtype.ext (Subtype.ext h.symm))
      simp only [liftE₃, Equiv.coe_fn_mk, insertCoord_of_ne z.1.2, insertCoord_of_ne z.2,
        insertCoord_self]
      change affineSwap L_after iL.1.1.1 x z.1.1 = x z.1.1
      simp [hne]
    have hev := three_slice_eval x₀ x₁ z h00 h11_z (liftE₃ (eShift x))
    rw [hx0', hx1', hxz'] at hev
    set w' : ι₃ → Bool := fun j => liftE₃ (eShift x) j.1.1.1
    have hw'_eq : w' = e₃' (fun j => eShift x j.1.1.1) := by
      funext j; simp [w', liftE₃]
    cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1
    · simp [f_s, hev, h0, h1, bitVal_false]
    · simp [f_s, hev, h0, h1, bitVal_false]
    · simp only [f_s, Function.comp_apply, hev, h0, h1, hz, ↓reduceIte,
        bitVal_false, bitVal_true, zero_mul]
      rcases zmod2_cases_ii (coordSlice S₀₁ z false w') with h | h
      · exact h
      · have h1' := hLfull_on_A0 w' h
        simp only [L_full, hxz', hz, bitVal_false, mul_zero, add_zero] at hL0
        exact absurd (h1'.symm.trans hL0) (by decide)
    · simp only [f_s, Function.comp_apply, hev, h0, h1, hz, ↓reduceIte,
        bitVal_false, bitVal_true, zero_mul]
      rcases zmod2_cases_ii (coordSlice S₀₁ z true w') with h | h
      · exact h
      · have h1' := hLfull_on_A1 w' h
        simp only [L_full, hxz', hz, bitVal_true, mul_one] at hL0
        have hsum_eq : (∑ m, lam m * G m w') + c₁ + (1 + c₀) =
            (∑ m, lam m * G m w') + (1 + c₀ + c₁) := by ring
        rw [hsum_eq, h1'] at hL0; exact absurd hL0 (by decide)
    · simp only [f_s, Function.comp_apply, hev, h0, h1, hz, ↓reduceIte,
        bitVal_false, bitVal_true, mul_zero, zero_mul]
      rcases zmod2_cases_ii (coordSlice S₁₀ z false w') with h | h
      · exact h
      · have h1' := hLfull_on_B0 w' h
        simp only [L_full, hxz', hz, bitVal_false, mul_zero, add_zero] at hL0
        exact absurd (h1'.symm.trans hL0) (by decide)
    · simp only [f_s, Function.comp_apply, hev, h0, h1, hz, ↓reduceIte,
        bitVal_false, bitVal_true, mul_zero, zero_mul]
      rcases zmod2_cases_ii (coordSlice S₁₀ z true w') with h | h
      · exact h
      · have h1' := hLfull_on_B1 w' h
        simp only [L_full, hxz', hz, bitVal_true, mul_one] at hL0
        have hsum_eq : (∑ m, lam m * G m w') + c₁ + (1 + c₀) =
            (∑ m, lam m * G m w') + (1 + c₀ + c₁) := by ring
        rw [hsum_eq, h1'] at hL0; exact absurd hL0 (by decide)
    · simp [f_s, hev, h0, h1, hz, bitVal_false]
    · simp only [f_s, Function.comp_apply, hev, h0, h1, hz,
        bitVal_true, one_mul, hw'_eq]
      have heShift_proj : (fun j : ι₃ => eShift x j.1.1.1) =
          insertCoord iL false (fun j : {j : ι₃ // j ≠ iL} => x j.1.1.1.1) := by
        funext j
        by_cases hji : j = iL
        · rw [hji]
          have hLval := hL_after_eq x
          rw [hxiL, hz, bitVal_false, bitVal_true, zmod2_add_self_ii, mul_zero,
            add_zero] at hLval
          simp only [insertCoord_self]
          change affineSwap L_after iL.1.1.1 x iL.1.1.1 = false
          simp [hLval]; rfl
        · have hne : j.1.1.1 ≠ iL.1.1.1 :=
            fun h => hji (Subtype.ext (Subtype.ext (Subtype.ext h)))
          change affineSwap L_after iL.1.1.1 x j.1.1.1 = _
          simp [hne, hji]
      rw [heShift_proj]; rfl
  have hT0_deg : coordSlice T iL false ∈
      lowDegree (ZMod 2) {j : ι₃ // j ≠ iL} (d - 3) := by
    let g0 : ({j : ι // j ≠ iL.1.1.1} → Bool) → ZMod 2 :=
      coordSlice f_s iL.1.1.1 false
    have hg0_deg : g0 ∈ lowDegree (ZMod 2) {j : ι // j ≠ iL.1.1.1} d :=
      coordSlice_mem_lowDegree hf_s_deg iL.1.1.1 false
    let y₀ : {j : ι // j ≠ iL.1.1.1} := ⟨x₀, iL.1.1.2.symm⟩
    let g1 := coordDeriv g0 y₀
    have hg1_deg : g1 ∈ lowDegree (ZMod 2) _ (d - 1) := by
      have h' : g0 ∈ lowDegree (ZMod 2) _ ((d - 1) + 1) := by
        rwa [Nat.sub_add_cancel (by omega)]
      exact coordDeriv_mem_lowDegree h' y₀
    let y₁ : {j : {j : ι // j ≠ iL.1.1.1} // j ≠ y₀} :=
      ⟨⟨x₁.1, fun h => iL.1.2 (Subtype.ext h.symm)⟩,
        fun h => x₁.2 (congrArg Subtype.val h)⟩
    let g2 := coordDeriv g1 y₁
    have hg2_deg : g2 ∈ lowDegree (ZMod 2) _ (d - 2) := by
      have h' : g1 ∈ lowDegree (ZMod 2) _ ((d - 2) + 1) := by
        rwa [show (d - 2) + 1 = d - 1 by omega]
      exact coordDeriv_mem_lowDegree h' y₁
    let y₂ : {j : {j : {j : ι // j ≠ iL.1.1.1} // j ≠ y₀} // j ≠ y₁} :=
      ⟨⟨⟨z.1.1, fun h => iL.2 (Subtype.ext (Subtype.ext h.symm))⟩,
        fun h => z.1.2 (congrArg Subtype.val h)⟩,
        fun h => z.2 (Subtype.ext (congrArg (fun t => t.1.1) h))⟩
    let g3 := coordDeriv g2 y₂
    have hg3_deg : g3 ∈ lowDegree (ZMod 2) _ (d - 3) := by
      have h' : g2 ∈ lowDegree (ZMod 2) _ ((d - 3) + 1) := by
        rwa [show (d - 3) + 1 = d - 2 by omega]
      exact coordDeriv_mem_lowDegree h' y₂
    let ι3' := {j : {j : {j : {j : ι // j ≠ iL.1.1.1} // j ≠ y₀} // j ≠ y₁} // j ≠ y₂}
    let emb : ({j : ι₃ // j ≠ iL} → Bool) → (ι3' → Bool) := fun w u =>
      w ⟨⟨⟨⟨u.1.1.1.1, fun h => u.1.1.2 (Subtype.ext h)⟩,
        fun h => by
          have hv : u.1.1.1.1 = x₁.1 := congrArg Subtype.val h
          exact u.1.2 (Subtype.ext (Subtype.ext hv))⟩,
        fun h => by
          have hv : u.1.1.1.1 = z.1.1 := congrArg (fun t : ι₂ => t.1.1) h
          exact u.2 (Subtype.ext (Subtype.ext (Subtype.ext hv)))⟩,
        fun h => by
          have hv : u.1.1.1.1 = iL.1.1.1 := congrArg (fun t : ι₃ => t.1.1.1) h
          exact u.1.1.1.2 hv⟩
    have hemb_aff : IsAffineMap emb := fun u => isAffine_coord _
    have heq_T0 : coordSlice T iL false = g3 ∘ emb := by
      funext w
      have eval_pt (b0 b1 b2 : Bool) :
          g0 (insertCoord y₀ b0 (insertCoord y₁ b1 (insertCoord y₂ b2 (emb w)))) =
            bitVal (ZMod 2) b0 * bitVal (ZMod 2) b1 * bitVal (ZMod 2) b2 *
              coordSlice T iL false w := by
        set pt := insertCoord iL.1.1.1 false
          (insertCoord y₀ b0 (insertCoord y₁ b1 (insertCoord y₂ b2 (emb w))))
        have hpt := hf_s_iL_false pt (by simp [pt])
        have hpx0 : pt x₀ = b0 := by simp [pt, y₀, iL.1.1.2.symm]
        have hpx1 : pt x₁.1 = b1 := by
          have h1 : x₁.1 ≠ iL.1.1.1 := fun h => iL.1.2 (Subtype.ext h.symm)
          have h2 : (⟨x₁.1, h1⟩ : {j : ι // j ≠ iL.1.1.1}) ≠ y₀ :=
            fun h => x₁.2 (congrArg Subtype.val h)
          simp [pt, h1, h2, y₁]
        have hpxz : pt z.1.1 = b2 := by
          have h1 : z.1.1 ≠ iL.1.1.1 := fun h => iL.2 (Subtype.ext (Subtype.ext h.symm))
          have h2 : (⟨z.1.1, h1⟩ : {j : ι // j ≠ iL.1.1.1}) ≠ y₀ :=
            fun h => z.1.2 (congrArg Subtype.val h)
          have h3 : (⟨⟨z.1.1, h1⟩, h2⟩ : {j : _ // j ≠ y₀}) ≠ y₁ := fun h => by
            have hv : z.1.1 = x₁.1 := congrArg (fun t : {j : _ // j ≠ y₀} => t.1.1) h
            exact z.2 (Subtype.ext hv)
          simp [pt, h1, h2, h3, y₂]
        have hpw : (fun j : {j : ι₃ // j ≠ iL} => pt j.1.1.1.1) = w := by
          funext j
          have h1 : j.1.1.1.1 ≠ iL.1.1.1 :=
            fun h => j.2 (Subtype.ext (Subtype.ext (Subtype.ext h)))
          have h2 : (⟨j.1.1.1.1, h1⟩ : {j : ι // j ≠ iL.1.1.1}) ≠ y₀ :=
            fun h => j.1.1.1.2 (congrArg Subtype.val h)
          have h3 : (⟨⟨j.1.1.1.1, h1⟩, h2⟩ : {j : _ // j ≠ y₀}) ≠ y₁ := fun h => by
            have hv : j.1.1.1.1 = x₁.1 := congrArg (fun t : {j : _ // j ≠ y₀} => t.1.1) h
            exact j.1.1.2 (Subtype.ext hv)
          have h4 : (⟨⟨⟨j.1.1.1.1, h1⟩, h2⟩, h3⟩ : {j : _ // j ≠ y₁}) ≠ y₂ := fun h => by
            have hv : j.1.1.1.1 = z.1.1 := congrArg (fun t : {j : _ // j ≠ y₁} => t.1.1.1) h
            exact j.1.2 (Subtype.ext (Subtype.ext hv))
          simp [pt, h1, h2, h3, h4, emb]
        simpa [g0, coordSlice_apply, pt, hpx0, hpx1, hpxz, hpw] using hpt
      simp only [Function.comp_apply, g3, g2, g1, coordDeriv_apply, coordSlice_apply,
        eval_pt, bitVal_false, bitVal_true, zero_mul, mul_zero, one_mul, zero_add]
    rw [heq_T0]
    exact comp_mem_lowDegree_of_isAffineMap hg3_deg hemb_aff
  have hT0_ne : coordSlice T iL false ≠ 0 := by
    intro h0
    apply hno
    refine ⟨L_full, ⟨hLfull_aff, fun hlin0 => ?_⟩, fun x hx => ?_⟩
    · have hc := eq_const_of_linearPart_eq_zero hLfull_aff hlin0
      have h1 := congrFun hc (liftE₃ (eShift (fun _ => false)))
      have h2 := congrFun hc (liftE₃ (eShift (Function.update (fun _ => false) iL.1.1.1 true)))
      have ha1 := comp_affineSwapEquiv hL_after_aff hL_after_lin (fun _ => false)
      have ha2 := comp_affineSwapEquiv hL_after_aff hL_after_lin
        (Function.update (fun _ => false) iL.1.1.1 true)
      simp only [L_after, Function.comp_apply, bitVal_false, bitVal_true,
        Function.update_self] at ha1 ha2
      exact absurd (ha1.symm.trans (h1.trans (h2.symm.trans ha2))) (by decide)
    · rcases zmod2_cases_ii (L_full x) with hL0 | hL1
      · exfalso
        let y := eShift.symm (liftE₃.symm x)
        have hyiL : y iL.1.1.1 = false := by
          have h1 := comp_affineSwapEquiv hL_after_aff hL_after_lin y
          have hy_eq : L_after (eShift y) = 0 := by
            simp only [L_after, Function.comp_apply, y, Equiv.apply_symm_apply, hL0]
          change L_after (eShift y) = bitVal (ZMod 2) (y iL.1.1.1) at h1
          rw [hy_eq] at h1
          cases hb : y iL.1.1.1
          · rfl
          · rw [hb, bitVal_true] at h1; exact absurd h1 (by decide)
        have hfs := hf_s_iL_false y hyiL
        simp only [f_s, Function.comp_apply, y, Equiv.apply_symm_apply, hx, h0,
          Pi.zero_apply, mul_zero] at hfs
        exact absurd hfs (by decide)
      · exact hL1
  exact theorem_2_1 hT0_deg hT0_ne

/-- Case (3,3)-II-B (`a ≠ b`) of the three-slice reduction for `d ≥ 3`: proves
`gf2Weight (coordSlice S₁₁ z true) ≥ 2 ^ -(d - 3)`. -/
theorem three_slice_case_II_B {d : ℕ} (hd : 3 ≤ d)
    {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) ι d) (hno : NoAffineFactor f)
    (x₀ : ι) (x₁ : {j : ι // j ≠ x₀}) (z : {j : {j : ι // j ≠ x₀} // j ≠ x₁})
    (h00 : coordSlice (coordSlice f x₀ false) x₁ false = 0)
    (h11_z : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z false = 0)
    (G : Fin (d - 2) → ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (E_star : ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (hG_aff : ∀ m, IsAffine (G m)) (hE_star_aff : IsAffine E_star)
    (hF_li : LinearIndependent (ZMod 2)
      (fun j : Fin ((d - 2) + 1) =>
        linearPart (Fin.snoc
          (α := fun _ => ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
          G E_star j)))
    (a b : Fin (d - 2) → ZMod 2) (a_star b_star : ZMod 2) (hab : a ≠ b)
    (D₁ : ({j : {j : {j : ι // j ≠ x₀} // j ≠ x₁} // j ≠ z} → Bool) → ZMod 2)
    (hD₁_deg : D₁ ∈ lowDegree (ZMod 2) _ (d - 3))
    (hA0_F : coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z false =
      (∏ m : Fin (d - 2), G m) * E_star)
    (hA1_F : coordSlice (coordSlice (coordSlice f x₀ false) x₁ true) z true =
      (∏ m : Fin (d - 2), (G m + fun _ => a m)) * (E_star + fun _ => a_star))
    (hB0_F : coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z false =
      (∏ m : Fin (d - 2), G m) * (1 + E_star))
    (hB1_F : coordSlice (coordSlice (coordSlice f x₀ true) x₁ false) z true =
      (∏ m : Fin (d - 2), (G m + fun _ => b m)) * (1 + E_star + fun _ => b_star))
    (hS11_1_F : coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z true =
      (∏ m : Fin (d - 2), (G m + fun _ => a m)) * (E_star + fun _ => a_star) +
      (∏ m : Fin (d - 2), (G m + fun _ => b m)) * (1 + E_star + fun _ => b_star) +
      (∏ m : Fin (d - 2), G m) + D₁) :
    (2 : ℝ)⁻¹ ^ (d - 3) ≤
      gf2Weight (coordSlice (coordSlice (coordSlice f x₀ true) x₁ true) z true) := by
  by_cases hd3 : d = 3
  · subst hd3
    exact (three_slice_case_II_B_d3 hno x₀ x₁ z h00 h11_z G E_star hG_aff hE_star_aff hF_li
      a b a_star b_star hab D₁ hD₁_deg hA0_F hA1_F hB0_F hB1_F hS11_1_F).elim
  · let ι₁ := {j : ι // j ≠ x₀}
    let ι₂ := {j : ι₁ // j ≠ x₁}
    let ι₃ := {j : ι₂ // j ≠ z}
    let S₀₁ := coordSlice (coordSlice f x₀ false) x₁ true
    let S₁₀ := coordSlice (coordSlice f x₀ true) x₁ false
    let S₁₁ := coordSlice (coordSlice f x₀ true) x₁ true
    let F_all : Fin ((d - 2) + 1) → (ι₃ → Bool) → ZMod 2 :=
      Fin.snoc (α := fun _ => (ι₃ → Bool) → ZMod 2) G E_star
    have hF_aff : ∀ j, IsAffine (F_all j) := fun j => by
      refine Fin.lastCases ?_ (fun m => ?_) j
      · simpa only [F_all, Fin.snoc_last] using hE_star_aff
      · simpa only [F_all, Fin.snoc_castSucc] using hG_aff m
    -- Subcase `d ≥ 4`: pick `lam ≠ 0` orthogonal to `a + b`!
    have hd4 : 4 ≤ d := by omega
    have hd2_eq : d - 2 = (d - 4) + 2 := by omega
    obtain ⟨lam', hlam'_ne, hlam'_orth⟩ :=
      exists_nonzero_orth_vec (fun m : Fin ((d - 4) + 2) =>
        a (m.cast hd2_eq.symm) + b (m.cast hd2_eq.symm))
    let lam : Fin (d - 2) → ZMod 2 := fun m => lam' (m.cast hd2_eq)
    have hlam_ne : lam ≠ 0 := fun h => hlam'_ne (funext fun m => by
      have := congrFun h (m.cast hd2_eq.symm); simpa [lam] using this)
    have hlam_orth : ∑ m : Fin (d - 2), lam m * (a m + b m) = 0 := by
      rw [← hlam'_orth]
      exact (Finset.sum_equiv (finCongr hd2_eq.symm) (fun _ => by simp)
        (fun m _ => by simp [lam])).symm
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin (d - 2), lam m₀ = 1 := by
      by_contra h; push Not at h
      exact hlam_ne (funext fun m => (zmod2_cases_ii (lam m)).resolve_right (h m))
    let c₀ : ZMod 2 := ∑ m : Fin (d - 2), lam m
    let c₁ : ZMod 2 := ∑ m : Fin (d - 2), lam m * a m
    have hc₁_b : ∑ m : Fin (d - 2), lam m * b m = c₁ := by
      have hsum : (∑ m, lam m * a m) + (∑ m, lam m * b m) = 0 := by
        rw [← Finset.sum_add_distrib]
        simpa only [mul_add] using hlam_orth
      calc ∑ m, lam m * b m
          = (∑ m, lam m * a m) + ((∑ m, lam m * a m) + ∑ m, lam m * b m) := by
            rw [← add_assoc, zmod2_add_self_ii, zero_add]
        _ = c₁ := by rw [hsum, add_zero]
    -- Straighten `(G 0, ..., G (d - 3), E_star)` on `ι₃` to distinct coordinates `σ`.
    obtain ⟨e₃, σ, he₃, hcoord₃⟩ := exists_affineEquiv_coords F_all hF_aff hF_li
    let u_coord : Fin (d - 2) → ι₃ := fun m => σ m.castSucc
    let v_coord : ι₃ := σ (Fin.last (d - 2))
    let L_w : (ι₃ → Bool) → ZMod 2 := fun w =>
      (∑ m : Fin (d - 2), lam m * G m w) + (1 + c₀ + c₁)
    have hLw_aff : IsAffine L_w := by
      have hsum_aff : IsAffine (fun w => ∑ m : Fin (d - 2), lam m * G m w) := by
        rw [isAffine_iff_mem_lowDegree]
        convert Submodule.sum_mem (lowDegree (ZMod 2) ι₃ 1)
          (t := Finset.univ) fun m _ => isAffine_smul (lam m) (hG_aff m) using 1
        funext w; simp
      exact isAffine_add hsum_aff (isAffine_const _)
    let L_w' : (ι₃ → Bool) → ZMod 2 := L_w ∘ e₃
    have hLw'_aff : IsAffine L_w' := comp_mem_lowDegree_of_isAffineMap hLw_aff he₃.1
    have hLw'_eq : ∀ w, L_w' w =
        (∑ m : Fin (d - 2), lam m * bitVal (ZMod 2) (w (u_coord m))) + (1 + c₀ + c₁) := by
      intro w
      simp only [L_w', Function.comp_apply, L_w]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hGm := hcoord₃ m.castSucc w
      simp only [F_all, Fin.snoc_castSucc] at hGm
      rw [hGm]
    have hLw'_lin_m₀ : linearPart L_w' (u_coord m₀) = 1 := by
      have hlin_s : ∀ (t : Finset (Fin (d - 2))),
          linearPart (fun w => ∑ m ∈ t, lam m * bitVal (ZMod 2) (w (u_coord m)))
            (u_coord m₀) =
            ∑ m ∈ t, lam m * (if u_coord m₀ = u_coord m then 1 else 0) := by
        intro t
        induction t using Finset.cons_induction with
        | empty => simp [linearPart_const]
        | cons k t hk ih =>
          have heq : (fun w : ι₃ → Bool => ∑ m ∈ Finset.cons k t hk,
              lam m * bitVal (ZMod 2) (w (u_coord m))) =
              (lam k • fun w : ι₃ → Bool => bitVal (ZMod 2) (w (u_coord k))) +
                (fun w : ι₃ → Bool => ∑ m ∈ t, lam m * bitVal (ZMod 2) (w (u_coord m))) := by
            funext w; rw [Finset.sum_cons]; rfl
          rw [heq, linearPart_add, linearPart_smul, linearPart_coord, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, ih, Finset.sum_cons, Pi.single_apply]
      have heq : L_w' = (fun w => ∑ m : Fin (d - 2),
          lam m * bitVal (ZMod 2) (w (u_coord m))) + fun _ => 1 + c₀ + c₁ :=
        funext hLw'_eq
      rw [heq, linearPart_add, linearPart_const, add_zero, hlin_s]
      rw [Finset.sum_eq_single m₀]
      · simp [hm₀]
      · intro m _ hmm₀
        have hne : u_coord m₀ ≠ u_coord m :=
          fun h => hmm₀ (Fin.castSucc_injective _ (σ.injective h.symm))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ m₀)).elim
    let eL := affineSwapEquiv L_w' hLw'_aff (u_coord m₀) hLw'_lin_m₀
    have heL := isAffineEquiv_affineSwapEquiv hLw'_aff hLw'_lin_m₀
    let e₃' := eL.trans e₃
    have he₃' : IsAffineEquiv e₃' := isAffineEquiv_trans heL he₃
    let iL : ι₃ := u_coord m₀
    have hLw_e₃' : ∀ w, L_w (e₃' w) = bitVal (ZMod 2) (w iL) :=
      fun w => comp_affineSwapEquiv hLw'_aff hLw'_lin_m₀ w
    have hGm_e₃' : ∀ m ≠ m₀, ∀ w, G m (e₃' w) = bitVal (ZMod 2) (w (u_coord m)) := by
      intro m hm w
      have hne : u_coord m ≠ iL := fun h => hm (Fin.castSucc_injective _ (σ.injective h))
      have h1 := hcoord₃ m.castSucc (eL w)
      simp only [F_all, Fin.snoc_castSucc] at h1
      change G m (e₃ (eL w)) = bitVal (ZMod 2) (w (u_coord m))
      rw [h1]
      change bitVal (ZMod 2) (affineSwap L_w' iL w (u_coord m)) = _
      simp [hne]
    have hE_e₃' : ∀ w, E_star (e₃' w) = bitVal (ZMod 2) (w v_coord) := by
      intro w
      have hne : v_coord ≠ iL := fun h => Fin.castSucc_ne_last m₀ (σ.injective h.symm)
      have h1 := hcoord₃ (Fin.last (d - 2)) (eL w)
      simp only [F_all, Fin.snoc_last] at h1
      change E_star (e₃ (eL w)) = bitVal (ZMod 2) (w v_coord)
      rw [h1]
      change bitVal (ZMod 2) (affineSwap L_w' iL w v_coord) = _
      simp [hne]
    let T : (ι₃ → Bool) → ZMod 2 := coordSlice S₁₁ z true ∘ e₃'
    suffices hT : (2 : ℝ)⁻¹ ^ (d - 3) ≤ gf2Weight (coordSlice T iL false) ∧
        (2 : ℝ)⁻¹ ^ (d - 3) ≤ gf2Weight (coordSlice T iL true) by
      rw [← gf2Weight_comp_equiv e₃' (coordSlice S₁₁ z true)]
      change (2 : ℝ)⁻¹ ^ (d - 3) ≤ gf2Weight T
      rw [gf2Weight_eq_avg_coordSlice T iL]
      linarith
    let L_full : (ι → Bool) → ZMod 2 := fun x =>
      (∑ m : Fin (d - 2), lam m * G m (fun j => x j.1.1.1)) +
        c₁ * bitVal (ZMod 2) (x z.1.1) + (1 + c₀)
    have hLfull_aff : IsAffine L_full := by
      have hsum_aff : IsAffine (fun x : ι → Bool =>
          ∑ m : Fin (d - 2), lam m * G m (fun j => x j.1.1.1)) := by
        rw [isAffine_iff_mem_lowDegree]
        convert Submodule.sum_mem (lowDegree (ZMod 2) ι 1)
          (t := Finset.univ) fun m _ =>
            isAffine_smul (lam m) (lift3_isAffine x₀ x₁ z (G m) (hG_aff m)) using 1
        funext x; simp
      exact isAffine_add (isAffine_add hsum_aff
        (isAffine_smul c₁ (isAffine_coord z.1.1))) (isAffine_const _)
    have hLfull_on_A0 : ∀ w, coordSlice S₀₁ z false w = 1 →
        (∑ m : Fin (d - 2), lam m * G m w) + (1 + c₀) = 1 := by
      intro w hw
      rw [show coordSlice S₀₁ z false = (∏ m, G m) * E_star from hA0_F] at hw
      have hGw : ∀ m, G m w = 1 := fun m => by
        simp only [Pi.mul_apply, Finset.prod_apply] at hw
        rcases zmod2_cases_ii (G m w) with h0 | h1
        · rw [Finset.prod_eq_zero (Finset.mem_univ m) h0, zero_mul] at hw
          exact absurd hw (by decide)
        · exact h1
      simp only [hGw, mul_one, c₀]
      rw [← add_assoc, add_comm (∑ m, lam m) 1, add_assoc, zmod2_add_self_ii, add_zero]
    have hLfull_on_B0 : ∀ w, coordSlice S₁₀ z false w = 1 →
        (∑ m : Fin (d - 2), lam m * G m w) + (1 + c₀) = 1 := by
      intro w hw
      rw [show coordSlice S₁₀ z false = (∏ m, G m) * (1 + E_star) from hB0_F] at hw
      have hGw : ∀ m, G m w = 1 := fun m => by
        simp only [Pi.mul_apply, Finset.prod_apply] at hw
        rcases zmod2_cases_ii (G m w) with h0 | h1
        · rw [Finset.prod_eq_zero (Finset.mem_univ m) h0, zero_mul] at hw
          exact absurd hw (by decide)
        · exact h1
      simp only [hGw, mul_one, c₀]
      rw [← add_assoc, add_comm (∑ m, lam m) 1, add_assoc, zmod2_add_self_ii, add_zero]
    have hLfull_on_A1 : ∀ w, coordSlice S₀₁ z true w = 1 → L_w w = 1 := by
      intro w hw
      rw [show coordSlice S₀₁ z true = _ from hA1_F] at hw
      have hGw : ∀ m, G m w = 1 + a m := fun m => by
        simp only [Pi.mul_apply, Finset.prod_apply, Pi.add_apply] at hw
        have h1 : G m w + a m = 1 := by
          rcases zmod2_cases_ii (G m w + a m) with h0 | h1
          · rw [Finset.prod_eq_zero (Finset.mem_univ m) h0, zero_mul] at hw
            exact absurd hw (by decide)
          · exact h1
        have := congrArg (· + a m) h1
        simpa [add_assoc, zmod2_add_self_ii] using this
      simp only [L_w, hGw, mul_add, mul_one, Finset.sum_add_distrib, c₀, c₁]
      have hself := zmod2_add_self_ii
      calc (∑ m, lam m) + (∑ m, lam m * a m) + (1 + ∑ m, lam m + ∑ m, lam m * a m)
          = ((∑ m, lam m) + (∑ m, lam m)) +
            ((∑ m, lam m * a m) + (∑ m, lam m * a m)) + 1 := by ring
        _ = 1 := by rw [hself, hself, zero_add, zero_add]
    have hLfull_on_B1 : ∀ w, coordSlice S₁₀ z true w = 1 → L_w w = 1 := by
      intro w hw
      rw [show coordSlice S₁₀ z true = _ from hB1_F] at hw
      have hGw : ∀ m, G m w = 1 + b m := fun m => by
        simp only [Pi.mul_apply, Finset.prod_apply, Pi.add_apply] at hw
        have h1 : G m w + b m = 1 := by
          rcases zmod2_cases_ii (G m w + b m) with h0 | h1
          · rw [Finset.prod_eq_zero (Finset.mem_univ m) h0, zero_mul] at hw
            exact absurd hw (by decide)
          · exact h1
        have := congrArg (· + b m) h1
        simpa [add_assoc, zmod2_add_self_ii] using this
      simp only [L_w, hGw, mul_add, mul_one, Finset.sum_add_distrib, hc₁_b, c₀, c₁]
      have hself := zmod2_add_self_ii
      calc (∑ m, lam m) + (∑ m, lam m * a m) + (1 + ∑ m, lam m + ∑ m, lam m * a m)
          = ((∑ m, lam m) + (∑ m, lam m)) +
            ((∑ m, lam m * a m) + (∑ m, lam m * a m)) + 1 := by ring
        _ = 1 := by rw [hself, hself, zero_add, zero_add]
    have hLw_nc : ∃ u : ι₃, linearPart L_w u ≠ 0 := by
      have hlin : linearPart L_w ≠ 0 := by
        intro h0
        have hc := eq_const_of_linearPart_eq_zero hLw_aff h0
        have h1 := hLw_e₃' (fun _ => false)
        have h2 := hLw_e₃' (Function.update (fun _ => false) iL true)
        rw [hc] at h1 h2
        simp only [bitVal_false, bitVal_true, Function.update_self] at h1 h2
        exact absurd (h1.symm.trans h2) (by decide)
      by_contra h; push Not at h; exact hlin (funext h)
    obtain ⟨uL, huL⟩ := hLw_nc
    constructor
    · exact three_slice_case_II_B_d4_T0 hd4 hf hno x₀ x₁ z h00 h11_z G lam c₀ c₁
        e₃' he₃' iL hLw_e₃' hLfull_aff hLfull_on_A0 hLfull_on_B0 hLfull_on_A1 hLfull_on_B1
    · -- **Second half**: `gf2Weight (coordSlice T iL true) ≥ 2 ^ -(d - 3)`.
      let ι₄ := {j : ι₃ // j ≠ iL}
      let T₁ : (ι₄ → Bool) → ZMod 2 := coordSlice T iL true
      have hv_ne_iL : v_coord ≠ iL := fun h => Fin.castSucc_ne_last m₀ (σ.injective h.symm)
      let v₄ : ι₄ := ⟨v_coord, hv_ne_iL⟩
      let emb_m : Fin (d - 3) ↪ Fin (d - 2) :=
        (Fin.succAboveEmb (m₀.cast (by omega : d - 2 = (d - 3) + 1))).trans
          (finCongr (by omega : (d - 3) + 1 = d - 2)).toEmbedding
      have hemb_ne : ∀ t : Fin (d - 3), emb_m t ≠ m₀ := fun t h =>
        Fin.succAbove_ne (m₀.cast (by omega)) t
          ((finCongr (by omega : (d - 3) + 1 = d - 2)).injective (by simpa [emb_m] using h))
      have hsum_emb : ∀ (g : Fin (d - 2) → ZMod 2),
          ∑ m ∈ Finset.univ.erase m₀, g m = ∑ t : Fin (d - 3), g (emb_m t) := fun g => by
        refine (Finset.sum_nbij emb_m (fun t _ => Finset.mem_erase.mpr
          ⟨hemb_ne t, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => emb_m.injective h) (fun m hm => ?_) (fun _ _ => rfl)).symm
        have hne' : m.cast (by omega : d - 2 = (d - 3) + 1) ≠ m₀.cast (by omega) :=
          fun h => Finset.ne_of_mem_erase hm (Fin.cast_injective _ h)
        obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hne'
        refine ⟨t, Finset.mem_univ t, ?_⟩
        simp only [emb_m, Function.Embedding.trans_apply, Fin.succAboveEmb_apply,
          Equiv.coe_toEmbedding, finCongr_apply, ht]
        exact Fin.cast_cast _ _
      have hprod_emb : ∀ (g : Fin (d - 2) → ZMod 2),
          ∏ m ∈ Finset.univ.erase m₀, g m = ∏ t : Fin (d - 3), g (emb_m t) := fun g => by
        refine (Finset.prod_nbij emb_m (fun t _ => Finset.mem_erase.mpr
          ⟨hemb_ne t, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => emb_m.injective h) (fun m hm => ?_) (fun _ _ => rfl)).symm
        have hne' : m.cast (by omega : d - 2 = (d - 3) + 1) ≠ m₀.cast (by omega) :=
          fun h => Finset.ne_of_mem_erase hm (Fin.cast_injective _ h)
        obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hne'
        refine ⟨t, Finset.mem_univ t, ?_⟩
        simp only [emb_m, Function.Embedding.trans_apply, Fin.succAboveEmb_apply,
          Equiv.coe_toEmbedding, finCongr_apply, ht]
        exact Fin.cast_cast _ _
      let u₄ : Fin (d - 3) → ι₄ := fun t =>
        ⟨u_coord (emb_m t), fun h => hemb_ne t (Fin.castSucc_injective _ (σ.injective h))⟩
      have hG_emb : ∀ (w : ι₄ → Bool) (t : Fin (d - 3)),
          G (emb_m t) (e₃' (insertCoord iL true w)) = bitVal (ZMod 2) (w (u₄ t)) := fun w t => by
        rw [hGm_e₃' (emb_m t) (hemb_ne t)]
        have hne : u_coord (emb_m t) ≠ iL :=
          fun h => hemb_ne t (Fin.castSucc_injective _ (σ.injective h))
        simp [hne, u₄]
      have hG_m₀_on_T1 (w : ι₄ → Bool) :
          G m₀ (e₃' (insertCoord iL true w)) =
            (∑ t : Fin (d - 3), lam (emb_m t) * bitVal (ZMod 2) (w (u₄ t))) + (c₀ + c₁) := by
        have hLw1 := hLw_e₃' (insertCoord iL true w)
        simp only [L_w, insertCoord_self, bitVal_true] at hLw1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀), hm₀, one_mul,
          hsum_emb (fun m => lam m * G m (e₃' (insertCoord iL true w)))] at hLw1
        simp_rw [hG_emb] at hLw1
        have hself := zmod2_add_self_ii
        set S := ∑ t : Fin (d - 3), lam (emb_m t) * bitVal (ZMod 2) (w (u₄ t))
        calc G m₀ (e₃' (insertCoord iL true w))
            = (G m₀ (e₃' (insertCoord iL true w)) + S + (1 + c₀ + c₁)) + S + (1 + c₀ + c₁) := by
              have h1 := hself S; have h2 := hself (1 + c₀ + c₁)
              calc _ = G m₀ (e₃' (insertCoord iL true w)) + (S + S) +
                    ((1 + c₀ + c₁) + (1 + c₀ + c₁)) := by rw [h1, h2, add_zero, add_zero]
                _ = _ := by ring
          _ = 1 + S + (1 + c₀ + c₁) := by rw [hLw1]
          _ = S + (c₀ + c₁) := by
              have h11 : (1 : ZMod 2) + 1 = 0 := hself 1
              calc _ = (1 + 1) + S + (c₀ + c₁) := by ring
                _ = _ := by rw [h11, zero_add]
      have hc0_split : ∑ t : Fin (d - 3), lam (emb_m t) = c₀ + 1 := by
        have h1 : c₀ = 1 + ∑ t : Fin (d - 3), lam (emb_m t) := by
          have h0 : c₀ = lam m₀ + ∑ m ∈ Finset.univ.erase m₀, lam m :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ m₀)).symm
          rwa [hm₀, hsum_emb] at h0
        calc ∑ t : Fin (d - 3), lam (emb_m t)
            = (1 + ∑ t : Fin (d - 3), lam (emb_m t)) + 1 := by
              rw [add_comm 1 _, add_assoc, zmod2_add_self_ii, add_zero]
          _ = c₀ + 1 := by rw [← h1]
      have hZa_red (k : Fin (d - 2) → ZMod 2) (hk : ∑ m, lam m * k m = c₁) (w : ι₄ → Bool) :
          (∏ m : Fin (d - 2), (G m (e₃' (insertCoord iL true w)) + k m)) =
          ∏ t : Fin (d - 3), (bitVal (ZMod 2) (w (u₄ t)) + k (emb_m t)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
          hprod_emb (fun m => G m (e₃' (insertCoord iL true w)) + k m)]
        simp_rw [hG_emb]
        by_cases hall : ∀ t : Fin (d - 3), bitVal (ZMod 2) (w (u₄ t)) + k (emb_m t) = 1
        · have hprod1 : ∏ t : Fin (d - 3), (bitVal (ZMod 2) (w (u₄ t)) + k (emb_m t)) = 1 :=
            Finset.prod_eq_one fun t _ => hall t
          have hbit_eq : ∀ t : Fin (d - 3),
              bitVal (ZMod 2) (w (u₄ t)) = 1 + k (emb_m t) := fun t => by
            have := congrArg (· + k (emb_m t)) (hall t)
            simpa [add_assoc, zmod2_add_self_ii] using this
          have hc1_split : ∑ t : Fin (d - 3), lam (emb_m t) * k (emb_m t) = c₁ + k m₀ := by
            have h1 : c₁ = k m₀ + ∑ t : Fin (d - 3), lam (emb_m t) * k (emb_m t) := by
              have h0 : c₁ = lam m₀ * k m₀ + ∑ m ∈ Finset.univ.erase m₀, lam m * k m := by
                rw [← hk]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ m₀)).symm
              rwa [hm₀, one_mul, hsum_emb (fun m => lam m * k m)] at h0
            calc ∑ t : Fin (d - 3), lam (emb_m t) * k (emb_m t)
                = (k m₀ + ∑ t : Fin (d - 3), lam (emb_m t) * k (emb_m t)) + k m₀ := by
                  rw [add_comm (k m₀) _, add_assoc, zmod2_add_self_ii, add_zero]
              _ = c₁ + k m₀ := by rw [← h1]
          have hm₀_1 : G m₀ (e₃' (insertCoord iL true w)) + k m₀ = 1 := by
            rw [hG_m₀_on_T1 w]
            simp_rw [hbit_eq, mul_add, mul_one, Finset.sum_add_distrib]
            rw [hc0_split, hc1_split]
            have hself := zmod2_add_self_ii
            calc (c₀ + 1) + (c₁ + k m₀) + (c₀ + c₁) + k m₀
                = (c₀ + c₀) + (c₁ + c₁) + (k m₀ + k m₀) + 1 := by ring
              _ = 1 := by rw [hself c₀, hself c₁, hself (k m₀), zero_add, zero_add, zero_add]
          rw [hprod1, hm₀_1, mul_one]
        · push Not at hall
          obtain ⟨t, ht⟩ := hall
          have ht0 : bitVal (ZMod 2) (w (u₄ t)) + k (emb_m t) = 0 :=
            (zmod2_cases_ii _).resolve_right ht
          rw [Finset.prod_eq_zero (Finset.mem_univ t) ht0, mul_zero]
      have hZ_red (w : ι₄ → Bool) :
          (∏ m : Fin (d - 2), G m (e₃' (insertCoord iL true w))) =
          (1 + c₁) * ∏ t : Fin (d - 3), bitVal (ZMod 2) (w (u₄ t)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
          hprod_emb (fun m => G m (e₃' (insertCoord iL true w)))]
        simp_rw [hG_emb]
        by_cases hall : ∀ t : Fin (d - 3), bitVal (ZMod 2) (w (u₄ t)) = 1
        · have hprod1 : ∏ t : Fin (d - 3), bitVal (ZMod 2) (w (u₄ t)) = 1 :=
            Finset.prod_eq_one fun t _ => hall t
          have hm₀_val : G m₀ (e₃' (insertCoord iL true w)) = 1 + c₁ := by
            rw [hG_m₀_on_T1 w]
            simp_rw [hall, mul_one]
            rw [hc0_split]
            calc c₀ + 1 + (c₀ + c₁) = (c₀ + c₀) + (1 + c₁) := by ring
              _ = 1 + c₁ := by rw [zmod2_add_self_ii, zero_add]
          rw [hprod1, hm₀_val, mul_one]
        · push Not at hall
          obtain ⟨t, ht⟩ := hall
          have ht0 : bitVal (ZMod 2) (w (u₄ t)) = 0 := (zmod2_cases_ii _).resolve_right ht
          rw [Finset.prod_eq_zero (Finset.mem_univ t) ht0, mul_zero, mul_zero]
      let D₁' : (ι₄ → Bool) → ZMod 2 := coordSlice (D₁ ∘ e₃') iL true
      have hD₁'_deg : D₁' ∈ lowDegree (ZMod 2) ι₄ (d - 3) :=
        coordSlice_mem_lowDegree (comp_mem_lowDegree_of_isAffineMap hD₁_deg he₃'.1) iL true
      have hT₁_eq (w : ι₄ → Bool) :
          T₁ w =
            (∏ t : Fin (d - 3), (bitVal (ZMod 2) (w (u₄ t)) + a (emb_m t))) *
              (bitVal (ZMod 2) (w v₄) + a_star) +
            (∏ t : Fin (d - 3), (bitVal (ZMod 2) (w (u₄ t)) + b (emb_m t))) *
              (1 + bitVal (ZMod 2) (w v₄) + b_star) +
            (1 + c₁) * (∏ t : Fin (d - 3), bitVal (ZMod 2) (w (u₄ t))) + D₁' w := by
        have h1 := congrFun hS11_1_F (e₃' (insertCoord iL true w))
        simp only [T₁, T, S₁₁, coordSlice_apply, Function.comp_apply, Pi.add_apply, Pi.mul_apply,
          Pi.one_apply, Finset.prod_apply] at h1 ⊢
        rw [h1, hE_e₃', show insertCoord iL true w v_coord = w v₄ by
          simp [hv_ne_iL, v₄]]
        rw [hZa_red a rfl w, hZa_red b hc₁_b w, hZ_red w]; rfl
      have hCv_deg : coordDeriv T₁ v₄ ∈ lowDegree (ZMod 2) {j : ι₄ // j ≠ v₄} (d - 4) := by
        have hu₄_ne_v₄ : ∀ t : Fin (d - 3), u₄ t ≠ v₄ := fun t h =>
          Fin.castSucc_ne_last (emb_m t) (σ.injective (congrArg Subtype.val h))
        let u₅ : Fin (d - 3) → {j : ι₄ // j ≠ v₄} := fun t => ⟨u₄ t, hu₄_ne_v₄ t⟩
        have hCv_eq : coordDeriv T₁ v₄ =
            ((∏ t : Fin (d - 3), (fun y => bitVal (ZMod 2) (y (u₅ t)) + a (emb_m t))) +
             (∏ t : Fin (d - 3), (fun y => bitVal (ZMod 2) (y (u₅ t)) + b (emb_m t)))) +
            coordDeriv D₁' v₄ := by
          funext y
          simp only [coordDeriv_apply, coordSlice_apply, Pi.add_apply, Finset.prod_apply, hT₁_eq]
          have hu_f : ∀ t, insertCoord v₄ false y (u₄ t) = y (u₅ t) := fun t => by
            simp [hu₄_ne_v₄ t, u₅]
          have hu_t : ∀ t, insertCoord v₄ true y (u₄ t) = y (u₅ t) := fun t => by
            simp [hu₄_ne_v₄ t, u₅]
          simp_rw [hu_f, hu_t]
          simp only [insertCoord_self, bitVal_false, bitVal_true]
          set pA := ∏ t : Fin (d - 3), (bitVal (ZMod 2) (y (u₅ t)) + a (emb_m t))
          set pB := ∏ t : Fin (d - 3), (bitVal (ZMod 2) (y (u₅ t)) + b (emb_m t))
          set pZ := (1 + c₁) * ∏ t : Fin (d - 3), bitVal (ZMod 2) (y (u₅ t))
          have hself := zmod2_add_self_ii
          calc (pA * (0 + a_star) + pB * (1 + 0 + b_star) + pZ +
                  D₁' (insertCoord v₄ false y)) +
                (pA * (1 + a_star) + pB * (1 + 1 + b_star) + pZ +
                  D₁' (insertCoord v₄ true y))
              = pA * (1 + (a_star + a_star)) +
                pB * (1 + (1 + 1) + (b_star + b_star)) + (pZ + pZ) +
                (D₁' (insertCoord v₄ false y) + D₁' (insertCoord v₄ true y)) := by ring
            _ = pA + pB + (D₁' (insertCoord v₄ false y) + D₁' (insertCoord v₄ true y)) := by
                  rw [hself a_star, hself 1, hself b_star, hself pZ]; simp
        rw [hCv_eq]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hab_sub : (fun t => a (emb_m t)) = (fun t => b (emb_m t))
          · have h0 :
                (∏ t : Fin (d - 3),
                  (fun y : {j : ι₄ // j ≠ v₄} → Bool => bitVal (ZMod 2) (y (u₅ t)) + a (emb_m t))) +
                (∏ t : Fin (d - 3),
                  (fun y : {j : ι₄ // j ≠ v₄} → Bool =>
                    bitVal (ZMod 2) (y (u₅ t)) + b (emb_m t))) = 0 := by
              funext y
              have hab_pt : ∀ c, a (emb_m c) = b (emb_m c) := congrFun hab_sub
              simp only [Pi.add_apply, Finset.prod_apply, Pi.zero_apply, hab_pt, zmod2_add_self_ii]
            rw [h0]; exact Submodule.zero_mem _
          · have hd3' : d - 3 = (d - 4) + 1 := by omega
            have hu₅_inj : Function.Injective u₅ := fun t₁ t₂ h =>
              emb_m.injective (Fin.castSucc_injective _ (σ.injective
                (congrArg Subtype.val (congrArg Subtype.val h))))
            let E5 : Fin ((d - 4) + 1) → ({j : ι₄ // j ≠ v₄} → Bool) → ZMod 2 :=
              fun t y => bitVal (ZMod 2) (y (u₅ (t.cast hd3'.symm)))
            obtain ⟨G5, hG5_aff, hG5_li, hsum5, _⟩ := parallel_flat_union E5
              (fun t => isAffine_coord _)
              (by
                rw [linearIndependent_iff']
                intro s μ hμ t hts
                have hat := congrFun hμ (u₅ (t.cast hd3'.symm))
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, E5,
                  linearPart_coord] at hat
                rw [← Finset.add_sum_erase _ _ hts, Pi.single_eq_same, mul_one] at hat
                have hrest : ∑ x ∈ s.erase t,
                    μ x * Pi.single (M := fun _ => ZMod 2) (u₅ (x.cast hd3'.symm)) (1 : ZMod 2)
                      (u₅ (t.cast hd3'.symm)) = 0 :=
                  Finset.sum_eq_zero fun x hx => by
                    have hne : u₅ (t.cast hd3'.symm) ≠ u₅ (x.cast hd3'.symm) := fun h =>
                      Finset.ne_of_mem_erase hx (Fin.cast_injective _ (hu₅_inj h).symm)
                    simp only [Pi.single_eq_of_ne hne, mul_zero]
                rwa [hrest, add_zero] at hat)
              (fun t => a (emb_m (t.cast hd3'.symm)))
              (fun t => b (emb_m (t.cast hd3'.symm)))
              (fun h => hab_sub (funext fun t => by
                have := congrFun h (t.cast hd3'); simpa using this))
            have hsum_eq :
                ((∏ t : Fin (d - 3), (fun y => bitVal (ZMod 2) (y (u₅ t)) + a (emb_m t))) +
                 (∏ t : Fin (d - 3), (fun y => bitVal (ZMod 2) (y (u₅ t)) + b (emb_m t)))) =
                ∏ j : Fin (d - 4), G5 j := by
              rw [← hsum5]
              funext y; simp only [Pi.add_apply, Finset.prod_apply, E5]
              congr 1
              · exact (Finset.prod_equiv (finCongr hd3'.symm) (fun _ => by simp)
                  (fun _ _ => rfl)).symm
              · exact (Finset.prod_equiv (finCongr hd3'.symm) (fun _ => by simp)
                  (fun _ _ => rfl)).symm
            rw [hsum_eq]
            exact (isAffineFlatIndicator_mem_lowDegree ⟨G5, hG5_aff, hG5_li, rfl⟩).1
        · have hD₁'' : D₁' ∈ lowDegree (ZMod 2) ι₄ ((d - 4) + 1) := by
            rwa [show (d - 4) + 1 = d - 3 by omega]
          exact coordDeriv_mem_lowDegree hD₁'' v₄
      by_cases hCv : coordDeriv T₁ v₄ ≠ 0
      · have hge := theorem_2_1 hCv_deg hCv
        have hhalf := gf2Weight_ge_half_coordDeriv T₁ v₄
        rw [show d - 3 = (d - 4) + 1 by omega, pow_succ]
        linarith
      · push Not at hCv
        have hT₁_indep : ∀ w, T₁ w = T₁ (Function.update w v₄ false) := fun w => by
          have h1 := congrFun hCv (fun j => w j.1)
          simp only [coordDeriv_apply, coordSlice_apply, Pi.zero_apply] at h1
          have hft : T₁ (insertCoord v₄ false fun j => w j.1) =
              T₁ (insertCoord v₄ true fun j => w j.1) := by
            have := congrArg (· + T₁ (insertCoord v₄ true fun j => w j.1)) h1
            simpa [add_assoc, zmod2_add_self_ii] using this
          have hw : w = insertCoord v₄ (w v₄) (fun j => w j.1) := by
            funext j; by_cases hj : j = v₄ <;> simp [hj]
          have hupd : Function.update w v₄ false = insertCoord v₄ false (fun j => w j.1) := by
            funext j; by_cases hj : j = v₄ <;> simp [hj]
          rw [hupd]; conv_lhs => rw [hw]
          cases w v₄
          · rfl
          · exact hft.symm
        have hT₁_deg : T₁ ∈ lowDegree (ZMod 2) ι₄ (d - 3) := by
          have heq : T₁ =
              a_star • (∏ t : Fin (d - 3), (fun w => bitVal (ZMod 2) (w (u₄ t)) + a (emb_m t))) +
              (1 + b_star) • (∏ t : Fin (d - 3), (fun w => bitVal (ZMod 2) (w (u₄ t)) +
                b (emb_m t))) +
              (1 + c₁) • (∏ t : Fin (d - 3), (fun w => bitVal (ZMod 2) (w (u₄ t)))) +
              (fun w => D₁' (Function.update w v₄ false)) := by
            funext w
            rw [hT₁_indep w, hT₁_eq (Function.update w v₄ false)]
            have hu_upd : ∀ t : Fin (d - 3), Function.update w v₄ false (u₄ t) = w (u₄ t) :=
              fun t => Function.update_of_ne (fun h =>
                Fin.castSucc_ne_last (emb_m t) (σ.injective (congrArg Subtype.val h))) _ _
            simp only [Function.update_self, hu_upd, bitVal_false, zero_add, add_zero,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply]
            ring
          rw [heq]
          have hprod_deg : ∀ (c' : Fin (d - 3) → ZMod 2),
              (∏ t : Fin (d - 3), (fun w : ι₄ → Bool => bitVal (ZMod 2) (w (u₄ t)) + c' t)) ∈
                lowDegree (ZMod 2) ι₄ (d - 3) := fun c' => by
            convert prod_mem_lowDegree (Finset.univ : Finset (Fin (d - 3))) fun t _ =>
              isAffine_add (isAffine_coord (u₄ t)) (isAffine_const (c' t)) using 1
            simp
          have hupd_aff : IsAffineMap (fun w : ι₄ → Bool => Function.update w v₄ false) := by
            intro j
            by_cases hj : j = v₄
            · subst hj; simpa [bitVal_false] using isAffine_const (0 : ZMod 2)
            · simpa [hj] using isAffine_coord j
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
          · exact Submodule.smul_mem _ _ (hprod_deg fun t => a (emb_m t))
          · exact Submodule.smul_mem _ _ (hprod_deg fun t => b (emb_m t))
          · simpa using Submodule.smul_mem _ (1 + c₁) (hprod_deg fun _ => 0)
          · exact comp_mem_lowDegree_of_isAffineMap hD₁'_deg hupd_aff
        by_cases hT₁_ne : T₁ ≠ 0
        · exact theorem_2_1 hT₁_deg hT₁_ne
        · push Not at hT₁_ne
          exfalso
          apply hno
          let A : (ι → Bool) → ZMod 2 := fun x =>
            1 + L_full x + bitVal (ZMod 2) (x x₀) + bitVal (ZMod 2) (x x₁.1)
          refine ⟨A, ⟨isAffine_add (isAffine_add (isAffine_add (isAffine_const 1) hLfull_aff)
              (isAffine_coord x₀)) (isAffine_coord x₁.1), fun hlin0 => ?_⟩, fun x hx => ?_⟩
          · have hAt := congrFun hlin0 uL.1.1.1
            have hne0 : uL.1.1.1 ≠ x₀ := uL.1.1.2
            have hne1 : uL.1.1.1 ≠ x₁.1 := fun h => uL.1.2 (Subtype.ext h)
            have hnez : uL.1.1.1 ≠ z.1.1 := fun h => uL.2 (Subtype.ext (Subtype.ext h))
            have hL_eq : ∀ x, L_full x = L_w (fun j => x j.1.1.1) +
                c₁ * (1 + bitVal (ZMod 2) (x z.1.1)) := fun x => by
              simp only [L_full, L_w]
              have hcc : c₁ + c₁ = 0 := zmod2_add_self_ii c₁
              calc _ = (∑ m, lam m * G m (fun j => x j.1.1.1)) +
                      c₁ * bitVal (ZMod 2) (x z.1.1) + (1 + c₀) + (c₁ + c₁) := by
                    rw [hcc, add_zero]
                _ = _ := by ring
            have hA_eq : A = (fun _ => 1) + (fun x => L_w (fun j => x j.1.1.1)) +
                c₁ • ((fun _ => 1) + fun x => bitVal (ZMod 2) (x z.1.1)) +
                (fun x => bitVal (ZMod 2) (x x₀)) +
                (fun x => bitVal (ZMod 2) (x x₁.1)) := by
              funext x; simp [A, hL_eq]; ring
            rw [hA_eq, linearPart_add, linearPart_add, linearPart_add, linearPart_add,
              linearPart_smul, linearPart_add, linearPart_const, linearPart_coord,
              linearPart_coord, linearPart_coord] at hAt
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add,
              Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hnez,
              mul_zero, add_zero] at hAt
            rw [linearPart_lift3] at hAt
            exact huL hAt
          · have hev := three_slice_eval x₀ x₁ z h00 h11_z x; rw [hx] at hev
            set w : ι₃ → Bool := fun j => x j.1.1.1
            cases h0 : x x₀ <;> cases h1 : x x₁.1 <;> cases hz : x z.1.1 <;>
              simp only [h0, h1, hz, ↓reduceIte, Bool.true_eq_false] at hev
            · exact absurd hev (by decide)
            · exact absurd hev (by decide)
            · have hL1 := hLfull_on_A0 w hev.symm
              simp only [A, L_full, h0, h1, hz, bitVal_false, bitVal_true, mul_zero, add_zero]
              rw [hL1]; decide
            · have hL1 := hLfull_on_A1 w hev.symm
              simp only [A, L_full, h0, h1, hz, bitVal_false, bitVal_true, mul_one]
              simp only [L_w] at hL1
              have hsum_eq : (∑ m, lam m * G m w) + c₁ + (1 + c₀) =
                  (∑ m, lam m * G m w) + (1 + c₀ + c₁) := by ring
              rw [hsum_eq, hL1]; decide
            · have hL1 := hLfull_on_B0 w hev.symm
              simp only [A, L_full, h0, h1, hz, bitVal_false, bitVal_true, mul_zero, add_zero]
              rw [hL1]; decide
            · have hL1 := hLfull_on_B1 w hev.symm
              simp only [A, L_full, h0, h1, hz, bitVal_false, bitVal_true, mul_one]
              simp only [L_w] at hL1
              have hsum_eq : (∑ m, lam m * G m w) + c₁ + (1 + c₀) =
                  (∑ m, lam m * G m w) + (1 + c₀ + c₁) := by ring
              rw [hsum_eq, hL1]; decide
            · exact absurd hev (by decide)
            · have hLw0 : L_w w = 0 := by
                rcases zmod2_cases_ii (L_w w) with hL0 | hL1
                · exact hL0
                · exfalso
                  let u := e₃'.symm w
                  have huiL : u iL = true := by
                    have h1' : L_w (e₃' u) = bitVal (ZMod 2) (u iL) := hLw_e₃' u
                    have heq' : e₃' u = w := Equiv.apply_symm_apply e₃' w
                    rw [heq', hL1] at h1'
                    cases hb : u iL
                    · rw [hb, bitVal_false] at h1'; exact absurd h1' (by decide)
                    · rfl
                  have hu_eq : u = insertCoord iL true (fun j => u j.1) := by
                    funext j; by_cases hj : j = iL
                    · subst hj; simp [huiL]
                    · simp [hj]
                  have hT1_at := congrFun hT₁_ne (fun j => u j.1)
                  simp only [T₁, T, coordSlice_apply, Function.comp_apply, Pi.zero_apply] at hT1_at
                  rw [← hu_eq, Equiv.apply_symm_apply] at hT1_at
                  exact absurd (hev.trans hT1_at) (by decide)
              simp only [A, L_full, h0, h1, hz, bitVal_true, mul_one]
              simp only [L_w] at hLw0
              have hsum_eq : (∑ m, lam m * G m w) + c₁ + (1 + c₀) =
                  (∑ m, lam m * G m w) + (1 + c₀ + c₁) := by ring
              rw [hsum_eq, hLw0]; decide

end Papers.toc_v009a027
