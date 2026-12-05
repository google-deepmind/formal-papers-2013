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

public import Papers.toc_v009a027.ThreeSliceCaseI
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Satisfaction Density Bound with Affine Factors (Theorem 2.2 / Appendix A)

This module proves Theorem 2.2 of Johan Håstad's paper
*"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"* (`doi:10.4086/toc.2013.v009a027`),
along with its sharp tightness witness $x^\alpha (x^\beta + x^\gamma)$ (Appendix A).

## Main results

* `Papers.toc_v009a027.gf2Weight_ge_satThreshold_of_noAffineFactor`: any nonzero degree-$\le d$
  polynomial ($d \ge 1$) over $\mathrm{GF}[2]$ with no non-constant affine factor takes value $1$
  on at least a $2^{1-d} - 2^{1-2d}$ fraction of inputs.
* `Papers.toc_v009a027.isAffineFlatIndicator_or_gf2Weight_ge`: any nonzero degree-$\le d$
  polynomial over $\mathrm{GF}[2]$ is either a codimension-$d$ affine flat indicator (weight
  $2^{-d}$) or takes value $1$ on at least $\frac{3}{2} 2^{-d}$ of inputs.
* `Papers.toc_v009a027.theorem_2_2`: if a nonzero degree-$\le d$ polynomial factors into a
  maximal collection of $r$ linearly independent affine forms and a degree-$(d - r)$ cofactor,
  its satisfaction fraction is at least $2^{-d}$ when $r = d$ and at least
  $2^{-r}(2^{1 - (d - r)} - 2^{1 - 2(d - r)})$ when $r < d$.
* `Papers.toc_v009a027.theorem_2_2_sharp`: exact attainment of the bound by
  $x^\alpha (x^\beta + x^\gamma)$.
-/

public section

namespace Papers.toc_v009a027

open Finset Cslib.BitString
open scoped BigOperators

private theorem zmod2_cases'' (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
private theorem zmod2_add_self'' (z : ZMod 2) : z + z = 0 := by decide +revert

private theorem zmodBit_mul (u v : ZMod 2) :
    bitVal ℝ (bitEquiv (u * v)) = bitVal ℝ (bitEquiv u) * bitVal ℝ (bitEquiv v) := by
  rcases zmod2_cases'' u with rfl | rfl <;> rcases zmod2_cases'' v with rfl | rfl <;>
    simp [bitEquiv, bitVal]

private theorem satThreshold_ge_three_halves {d : ℕ} (hd : 2 ≤ d) :
    (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d ≤ satThreshold d := by
  rw [satThreshold_eq_mul, one_div]
  have hle : (2 : ℝ)⁻¹ ^ d ≤ 1 / 4 := by
    calc (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = 1 / 4 := by norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d := by positivity
  nlinarith

private theorem satThreshold_recurrence {d : ℕ} (hd : 2 ≤ d) :
    ((2 : ℝ)⁻¹ ^ (d - 1) + (2 : ℝ)⁻¹ ^ (d - 1) + satThreshold (d - 1)) / 4 = satThreshold d := by
  cases d with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, satThreshold_eq, inv_pow]
      have h1 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
      have h2 : (2 : ℝ) ^ (2 * (m + 2)) = 4 * (2 : ℝ) ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, pow_add]; ring
      rw [h1, h2]
      field_simp
      ring

/-- Lifting a function from `{j : ι // j ≠ i₀} → Bool` back to `ι → Bool` preserves `lowDegree`. -/
private theorem liftCoord_mem_lowDegree {ι : Type*} {d : ℕ} (i₀ : ι)
    {g : ({j : ι // j ≠ i₀} → Bool) → ZMod 2} (hg : g ∈ lowDegree (ZMod 2) {j : ι // j ≠ i₀} d) :
    (fun x : ι → Bool => g (fun j => x j.1)) ∈ lowDegree (ZMod 2) ι d :=
  comp_mem_lowDegree_of_isAffineMap hg (fun j => isAffine_coord j.1)

/-- If `g` on `{j // j ≠ i₀}` is a codim-`k` flat indicator, then `x i₀ * g` is a codim-`(k + 1)`
flat indicator on `ι`. -/
private theorem mul_coord_isAffineFlatIndicator {ι : Type*} [DecidableEq ι] {k : ℕ}
    (i₀ : ι) {g : ({j : ι // j ≠ i₀} → Bool) → ZMod 2} (hg : IsAffineFlatIndicator k g) :
    IsAffineFlatIndicator (k + 1)
      (fun x : ι → Bool => bitVal (ZMod 2) (x i₀) * g (fun j => x j.1)) := by
  obtain ⟨A, hAff, hli, rfl⟩ := hg
  let Aext : Fin (k + 1) → (ι → Bool) → ZMod 2 :=
    Fin.snoc (fun j x => A j (fun u => x u.1)) (fun x => bitVal (ZMod 2) (x i₀))
  have hAext_aff : ∀ j, IsAffine (Aext j) := fun j =>
    Fin.lastCases (by dsimp only [Aext]; rw [Fin.snoc_last]; exact isAffine_coord i₀)
      (fun m => by
        dsimp only [Aext]; rw [Fin.snoc_castSucc]; exact liftCoord_mem_lowDegree i₀ (hAff m)) j
  have hlin_lift : ∀ (m : Fin k) (u : ι),
      linearPart (fun x : ι → Bool => A m (fun v => x v.1)) u =
        if h : u = i₀ then 0 else linearPart (A m) ⟨u, h⟩ := by
    intro m u
    by_cases hu : u = i₀
    · rw [hu]
      simp only [linearPart_apply, ↓reduceDIte]
      have hupd : (fun v : {j : ι // j ≠ i₀} =>
          Function.update (fun _ : ι => false) i₀ true v.1) = fun _ => false := by
        funext v; simp [v.2]
      rw [hupd, zmod2_add_self'']
    · simp only [linearPart_apply, hu, ↓reduceDIte]
      have hupd : (fun v : {j : ι // j ≠ i₀} =>
          Function.update (fun _ : ι => false) u true v.1) =
          Function.update (fun _ => false) ⟨u, hu⟩ true := by
        funext v
        by_cases hvu : v.1 = u
        · have hv : v = ⟨u, hu⟩ := Subtype.ext hvu
          subst hv; simp
        · have hv : v ≠ ⟨u, hu⟩ := fun h => hvu (congrArg Subtype.val h)
          simp [hvu, hv]
      rw [hupd]
  have hAext_li : LinearIndependent (ZMod 2) (fun j => linearPart (Aext j)) := by
    rw [linearIndependent_iff']
    intro s c hsum j hj
    have hlast_at := congrFun hsum i₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hlast_at
    by_cases hmem : Fin.last k ∈ s
    · have hc_last : c (Fin.last k) = 0 := by
        rw [← Finset.add_sum_erase _ _ hmem] at hlast_at
        simp only [Aext, Fin.snoc_last, linearPart_coord, Pi.single_eq_same, mul_one] at hlast_at
        have hrest : ∑ x ∈ s.erase (Fin.last k), c x * linearPart (Aext x) i₀ = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hx)
          simp [Aext, Fin.snoc_castSucc, hlin_lift]
        rwa [hrest, add_zero] at hlast_at
      by_cases hjl : j = Fin.last k
      · rwa [hjl]
      · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
        let s' : Finset (Fin k) := Finset.univ.filter fun u => u.castSucc ∈ s.erase (Fin.last k)
        have hsum' : ∑ u ∈ s', c u.castSucc • linearPart (A u) = 0 := by
          funext v
          have hv := congrFun hsum v.1
          rw [← Finset.add_sum_erase _ _ hmem] at hv
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Aext, Fin.snoc_last, hc_last, zero_mul, zero_add] at hv ⊢
          rw [← hv]
          refine Finset.sum_nbij Fin.castSucc
            (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun _ _ _ _ h => Fin.castSucc_injective k h)
            (fun x hx => ?_) (fun u _ => ?_)
          · obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hx)
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩, rfl⟩
          · simp [Fin.snoc_castSucc, hlin_lift, v.2]
        exact (linearIndependent_iff'.mp hli) s' (fun u => c u.castSucc) hsum' m
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m, Finset.mem_erase.mpr ⟨hjl, hj⟩⟩)
    · have hjl : j ≠ Fin.last k := fun h => hmem (h ▸ hj)
      obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
      let s' : Finset (Fin k) := Finset.univ.filter fun u => u.castSucc ∈ s
      have hsum' : ∑ u ∈ s', c u.castSucc • linearPart (A u) = 0 := by
        funext v
        have hv := congrFun hsum v.1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢
        rw [← hv]
        refine Finset.sum_nbij Fin.castSucc
          (fun u hu => (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h => Fin.castSucc_injective k h)
          (fun x hx => ?_) (fun u _ => ?_)
        · obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h => hmem (h ▸ hx))
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩, rfl⟩
        · simp [Aext, Fin.snoc_castSucc, hlin_lift, v.2]
      exact (linearIndependent_iff'.mp hli) s' (fun u => c u.castSucc) hsum' m
        (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hj⟩)
  refine ⟨Aext, hAext_aff, hAext_li, ?_⟩
  funext x
  simp only [Finset.prod_apply, Fin.prod_univ_castSucc, Aext, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Given the `NoAffineFactor` bound for all `1 ≤ k ≤ d` and the dichotomy for `< d`, deduce the
dichotomy (`IsAffineFlatIndicator d f ∨ 3/2 * 2^(-d) ≤ gf2Weight f`) for `d`. -/
private theorem factA_of_noAffineFactor_bound {d : ℕ}
    (hprev : ∀ k < d, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (g : (κ → Bool) → ZMod 2),
      g ∈ lowDegree (ZMod 2) κ k → g ≠ 0 →
      IsAffineFlatIndicator k g ∨ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ gf2Weight g)
    {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) ι d) (hne : f ≠ 0)
    (hnoaff : NoAffineFactor f → 1 ≤ d → satThreshold d ≤ gf2Weight f) :
    IsAffineFlatIndicator d f ∨ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d ≤ gf2Weight f := by
  cases d with
  | zero =>
    left
    refine ⟨Fin.elim0, fun j => j.elim0, linearIndependent_empty_type, ?_⟩
    funext x
    have hx : ∃ y, f y ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨y, hy⟩ := hx
    rw [eq_const_of_mem_lowDegree_zero hf x y, (zmod2_cases'' (f y)).resolve_left hy]
    simp
  | succ k =>
    by_cases hhas : HasAffineFactor f
    · obtain ⟨A, hA, himp⟩ := hhas
      have hex : ∃ i₀, linearPart A i₀ = 1 := by
        by_contra h; push Not at h
        exact hA.2 (funext fun i => (zmod2_cases'' (linearPart A i)).resolve_right (h i))
      obtain ⟨i₀, hi₀⟩ := hex
      let e := affineSwapEquiv A hA.1 i₀ hi₀
      have he := isAffineEquiv_affineSwapEquiv hA.1 hi₀
      let f' : (ι → Bool) → ZMod 2 := f ∘ e
      have hf' : f' ∈ lowDegree (ZMod 2) ι (k + 1) := comp_mem_lowDegree_of_isAffineMap hf he.1
      have hf'0 : coordSlice f' i₀ false = 0 := by
        funext y
        rcases zmod2_cases'' (coordSlice f' i₀ false y) with h0 | h1
        · exact h0
        · have hAe := himp (e (insertCoord i₀ false y)) h1
          rw [comp_affineSwapEquiv hA.1 hi₀] at hAe
          simp [bitVal_false] at hAe
      let g : ({j : ι // j ≠ i₀} → Bool) → ZMod 2 := coordSlice f' i₀ true
      have hg_eq : g = coordDeriv f' i₀ := by
        funext y; simp [g, coordDeriv_apply, hf'0]
      have hg_deg : g ∈ lowDegree (ZMod 2) {j : ι // j ≠ i₀} k :=
        hg_eq ▸ coordDeriv_mem_lowDegree hf' i₀
      have hg_ne : g ≠ 0 := by
        intro hg0; apply hne
        have hf'zero : f' = 0 := by
          funext x
          have hx : x = insertCoord i₀ (x i₀) (fun j => x j.1) := by
            funext u; by_cases hu : u = i₀ <;> simp [hu]
          conv_lhs => rw [hx]
          cases x i₀
          · exact congrFun hf'0 (fun j => x j.1)
          · exact congrFun hg0 (fun j => x j.1)
        funext x
        have := congrFun hf'zero (e.symm x)
        simpa [f'] using this
      have hwt_f : gf2Weight f = gf2Weight g / 2 := by
        rw [← gf2Weight_comp_equiv e f]
        change gf2Weight f' = gf2Weight g / 2
        rw [gf2Weight_eq_avg_coordSlice f' i₀, hf'0, gf2Weight_zero, zero_add]
      rcases hprev k (Nat.lt_succ_self k) {j : ι // j ≠ i₀} g hg_deg hg_ne with hflat | hge
      · left
        have hf'_eq : f' = fun x => bitVal (ZMod 2) (x i₀) * g (fun j => x j.1) := by
          funext x
          have hx : x = insertCoord i₀ (x i₀) (fun j => x j.1) := by
            funext u; by_cases hu : u = i₀ <;> simp [hu]
          conv_lhs => rw [hx]
          cases hx0 : x i₀
          · simp only [bitVal_false, zero_mul]; exact congrFun hf'0 (fun j => x j.1)
          · simp only [bitVal_true, one_mul]; rfl
        have hflat' : IsAffineFlatIndicator (k + 1) f' :=
          hf'_eq ▸ mul_coord_isAffineFlatIndicator i₀ hflat
        have heq : f = f' ∘ e.symm := by funext x; simp [f']
        rw [heq]
        exact isAffineFlatIndicator_comp_equiv (isAffineEquiv_symm he) hflat'
      · right
        rw [hwt_f, pow_succ]
        linarith
    · right
      cases k with
      | zero =>
        have hlin : linearPart f = 0 := by
          by_contra hne_lin
          exact hhas ⟨f, ⟨hf, hne_lin⟩, fun _ hx => hx⟩
        have hf1 : f = 1 := by
          have hc := eq_const_of_linearPart_eq_zero hf hlin
          rcases zmod2_cases'' (f (fun _ => false)) with h0 | h1
          · exfalso; exact hne (by rw [hc, h0]; rfl)
          · rw [hc, h1]; rfl
        rw [hf1, gf2Weight_one]; norm_num
      | succ m =>
        exact (satThreshold_ge_three_halves (by omega)).trans (hnoaff hhas (by omega))

/-- Joint strong-induction step for Theorem 2.2 (`r = 0`) and the minimum-weight dichotomy. -/
private theorem density_bound_aux (d : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ZMod 2),
      f ∈ lowDegree (ZMod 2) ι d → f ≠ 0 →
      (NoAffineFactor f → 1 ≤ d → satThreshold d ≤ gf2Weight f) ∧
      (IsAffineFlatIndicator d f ∨ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d ≤ gf2Weight f) := by
  induction d using Nat.strong_induction_on with
  | ind d hIH =>
    -- Inner strong induction on `n = Fintype.card ι`.
    have hinner : ∀ n : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
        ∀ (f : (ι → Bool) → ZMod 2), f ∈ lowDegree (ZMod 2) ι d → f ≠ 0 →
        (NoAffineFactor f → 1 ≤ d → satThreshold d ≤ gf2Weight f) ∧
        (IsAffineFlatIndicator d f ∨ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d ≤ gf2Weight f) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n hIH_n =>
        intro ι _ _ hcard f hf hne
        have hnoaff_main : NoAffineFactor f → 1 ≤ d → satThreshold d ≤ gf2Weight f := by
          intro hno hd1
          by_cases hd1_eq : d = 1
          · subst hd1_eq
            have hlin : linearPart f = 0 := by
              by_contra hne_lin
              exact hno ⟨f, ⟨hf, hne_lin⟩, fun _ hx => hx⟩
            have hf1 : f = 1 := by
              have hc := eq_const_of_linearPart_eq_zero hf hlin
              rcases zmod2_cases'' (f (fun _ => false)) with h0 | h1
              · exfalso; exact hne (by rw [hc, h0]; rfl)
              · rw [hc, h1]; rfl
            rw [hf1, gf2Weight_one, satThreshold_one]; norm_num
          · have hd2 : 2 ≤ d := by omega
            by_cases hEmpty : IsEmpty ι
            · have hf1 : f = 1 := by
                funext x
                have hx : ∃ y, f y ≠ 0 := by
                  by_contra hall; push Not at hall; exact hne (funext hall)
                obtain ⟨y, hy⟩ := hx
                have hxy : x = y := funext fun i => (IsEmpty.false i).elim
                rw [hxy, (zmod2_cases'' (f y)).resolve_left hy]; rfl
              rw [hf1, gf2Weight_one]
              exact (satThreshold_lt_one d).le
            · rw [not_isEmpty_iff] at hEmpty
              classical
              -- Pick a non-constant affine form `A₀` minimizing `gf2Weight (f * (1 + A₀))`.
              let S : Finset ((ι → Bool) → ZMod 2) :=
                Finset.univ.filter fun A => IsNonConstAffine A
              have hS_ne : S.Nonempty := by
                obtain ⟨i₀⟩ := hEmpty
                refine ⟨fun x => bitVal (ZMod 2) (x i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  isAffine_coord i₀, fun h0 => ?_⟩⟩
                have := congrFun h0 i₀
                simp [linearPart_coord] at this
              obtain ⟨A₀, hA₀S, hA₀_min⟩ :=
                Finset.exists_min_image S (fun A => gf2Weight (f * (1 + A))) hS_ne
              have hA₀ : IsNonConstAffine A₀ := (Finset.mem_filter.mp hA₀S).2
              obtain ⟨x₀, hx₀⟩ : ∃ i, linearPart A₀ i = 1 := by
                by_contra h; push Not at h
                exact hA₀.2 (funext fun i => (zmod2_cases'' (linearPart A₀ i)).resolve_right (h i))
              let e₀ := affineSwapEquiv A₀ hA₀.1 x₀ hx₀
              have he₀ := isAffineEquiv_affineSwapEquiv hA₀.1 hx₀
              let g : (ι → Bool) → ZMod 2 := f ∘ e₀
              have hg_deg : g ∈ lowDegree (ZMod 2) ι d :=
                comp_mem_lowDegree_of_isAffineMap hf he₀.1
              have hg_no : NoAffineFactor g := noAffineFactor_comp_equiv he₀ hno
              have hwt_gf : gf2Weight g = gf2Weight f := gf2Weight_comp_equiv e₀ f
              rw [← hwt_gf]
              -- Minimality transferred to `g`: for every `IsNonConstAffine A`,
              -- `gf2Weight (g * (1 + x₀)) ≤ gf2Weight (g * (1 + A))`.
              have hg_min : ∀ A : (ι → Bool) → ZMod 2, IsNonConstAffine A →
                  gf2Weight (coordSlice g x₀ false) / 2 ≤ gf2Weight (g * (1 + A)) := by
                intro A hA
                have h1 : gf2Weight (coordSlice g x₀ false) / 2 =
                    gf2Weight (f * (1 + A₀)) := by
                  rw [← gf2Weight_comp_equiv e₀ (f * (1 + A₀))]
                  have hcomp : ((f * (1 + A₀)) ∘ e₀) =
                      g * (1 + fun x => bitVal (ZMod 2) (x x₀)) := by
                    funext x
                    simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.one_apply, g]
                    rw [comp_affineSwapEquiv hA₀.1 hx₀]
                  rw [hcomp, gf2Weight_eq_avg_coordSlice _ x₀]
                  have h0 : coordSlice (g * (1 + fun x => bitVal (ZMod 2) (x x₀))) x₀ false =
                      coordSlice g x₀ false := by
                    funext y; simp [coordSlice_apply, bitVal_false]
                  have h1' : coordSlice (g * (1 + fun x => bitVal (ZMod 2) (x x₀))) x₀ true =
                    0 := by
                    funext y; simp [coordSlice_apply, bitVal_true, zmod2_add_self'']
                  rw [h0, h1', gf2Weight_zero, add_zero]
                rw [h1]
                have hA_orig : IsNonConstAffine (A ∘ e₀.symm) :=
                  isNonConstAffine_comp_equiv (isAffineEquiv_symm he₀) hA
                have h2 := hA₀_min (A ∘ e₀.symm) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  hA_orig⟩)
                have h3 : gf2Weight (f * (1 + A ∘ e₀.symm)) = gf2Weight (g * (1 + A)) := by
                  rw [← gf2Weight_comp_equiv e₀ (f * (1 + A ∘ e₀.symm))]
                  congr 1; funext x; simp [g]
                rwa [h3] at h2
              let ι₁ := {j : ι // j ≠ x₀}
              have hcard₁ : Fintype.card ι₁ < n := by
                rw [← hcard]; exact Fintype.card_subtype_lt (x := x₀) (by simp)
              let g₀ : (ι₁ → Bool) → ZMod 2 := coordSlice g x₀ false
              let g₁ : (ι₁ → Bool) → ZMod 2 := coordSlice g x₀ true
              have hg₀_deg : g₀ ∈ lowDegree (ZMod 2) ι₁ d :=
                coordSlice_mem_lowDegree hg_deg x₀ false
              have hg₀_ne : g₀ ≠ 0 := by
                intro h0; apply hg_no
                refine ⟨fun x => bitVal (ZMod 2) (x x₀), ⟨isAffine_coord x₀, fun h => by
                  have := congrFun h x₀; simp [linearPart_coord] at this⟩, fun x hx => ?_⟩
                cases hx0 : x x₀
                · have h_at := congrFun h0 (fun j => x j.1)
                  simp only [g₀, coordSlice_apply, Pi.zero_apply] at h_at
                  have hx_eq : x = insertCoord x₀ false (fun j => x j.1) := by
                    funext u; by_cases hu : u = x₀ <;> simp [hu, hx0]
                  rw [← hx_eq, hx] at h_at; exact absurd h_at (by decide)
                · simp [hx0, bitVal_true]
              have hwt_g0_le_g1 : gf2Weight g₀ ≤ gf2Weight g₁ := by
                have hA1 : IsNonConstAffine (fun x : ι → Bool => 1 + bitVal (ZMod 2) (x x₀)) := by
                  refine ⟨isAffine_add (isAffine_const 1) (isAffine_coord x₀), fun h0 => ?_⟩
                  have := congrFun h0 x₀
                  change linearPart ((fun _ => 1) + fun x => bitVal (ZMod 2) (x x₀)) x₀ = 0 at this
                  simp [linearPart_add, linearPart_const, linearPart_coord] at this
                have hle := hg_min _ hA1
                have heq : gf2Weight (g * (1 + fun x => 1 + bitVal (ZMod 2) (x x₀))) =
                    gf2Weight g₁ / 2 := by
                  rw [gf2Weight_eq_avg_coordSlice _ x₀]
                  have h0 : coordSlice (g * (1 + fun x => 1 + bitVal (ZMod 2) (x x₀))) x₀ false =
                    0 := by
                    funext y; simp [coordSlice_apply, bitVal_false, zmod2_add_self'']
                  have h1 : coordSlice (g * (1 + fun x => 1 + bitVal (ZMod 2) (x x₀))) x₀ true =
                    g₁ := by
                    funext y; simp [coordSlice_apply, bitVal_true, zmod2_add_self'', g₁]
                  rw [h0, h1, gf2Weight_zero, zero_add]
                linarith
              by_cases hg₀_no : NoAffineFactor g₀
              · have hge := (hIH_n (Fintype.card ι₁) hcard₁ ι₁ rfl g₀ hg₀_deg hg₀_ne).1 hg₀_no hd1
                rw [gf2Weight_eq_avg_coordSlice g x₀]
                linarith
              · -- `g₀` has a non-constant affine factor `B`!
                rw [not_noAffineFactor_iff] at hg₀_no
                obtain ⟨B, hB, hB_imp⟩ := hg₀_no
                -- Magic identity: `gf2Weight (g * (1 + B_ext)) + gf2Weight (g * (1 + (B_ext + x₀)))
                -- = gf2Weight g₁ / 2`!
                let B_ext : (ι → Bool) → ZMod 2 := fun x => B (fun j => x j.1)
                have hB_ext_aff : IsAffine B_ext := liftCoord_mem_lowDegree x₀ hB.1
                obtain ⟨x₁, hx₁⟩ : ∃ j : ι₁, linearPart B j = 1 := by
                  by_contra h; push Not at h
                  exact hB.2 (funext fun j => (zmod2_cases'' (linearPart B j)).resolve_right (h j))
                have hlin_Bext : ∀ j : ι₁, linearPart B_ext j.1 = linearPart B j := fun j => by
                  simp only [linearPart_apply, B_ext]
                  have hupd : (fun u : ι₁ => Function.update (fun _ : ι => false) j.1 true u.1) =
                      Function.update (fun _ => false) j true := by
                    funext u; by_cases hu : u = j
                    · subst hu; simp
                    · have hne : u.1 ≠ j.1 := fun h => hu (Subtype.ext h)
                      simp [hu, hne]
                  rw [hupd]
                have hB_ext_nc : IsNonConstAffine B_ext :=
                  ⟨hB_ext_aff, fun h0 => by
                    have := congrFun h0 x₁.1
                    rw [hlin_Bext, hx₁, Pi.zero_apply] at this
                    exact absurd this (by decide)⟩
                have hB_xor_nc : IsNonConstAffine (B_ext + fun x => bitVal (ZMod 2) (x x₀)) :=
                  ⟨isAffine_add hB_ext_aff (isAffine_coord x₀), fun h0 => by
                    have := congrFun h0 x₁.1
                    simp only [linearPart_add, linearPart_coord, Pi.add_apply, Pi.zero_apply,
                      hlin_Bext, hx₁, Pi.single_eq_of_ne x₁.2, add_zero] at this
                    exact absurd this (by decide)⟩
                have hg0_B : ∀ y, g₀ y * (1 + B y) = 0 := fun y => by
                  rcases zmod2_cases'' (g₀ y) with h0 | h1
                  · rw [h0, zero_mul]
                  · rw [h1, hB_imp y h1, zmod2_add_self'', mul_zero]
                have hsum_B : gf2Weight (g * (1 + B_ext)) +
                    gf2Weight (g * (1 + (B_ext + fun x => bitVal (ZMod 2) (x x₀)))) =
                    gf2Weight g₁ / 2 := by
                  have havg1 := gf2Weight_eq_avg_coordSlice (g * (1 + B_ext)) x₀
                  have havg2 := gf2Weight_eq_avg_coordSlice
                    (g * (1 + (B_ext + fun x => bitVal (ZMod 2) (x x₀)))) x₀
                  rw [havg1, havg2]
                  have h1_0 : coordSlice (g * (1 + B_ext)) x₀ false = 0 := by
                    funext y
                    have hproj : (fun j : ι₁ => insertCoord x₀ false y j.1) = y := by
                      funext j; simp
                    change g₀ y * (1 + B (fun j : ι₁ => insertCoord x₀ false y j.1)) = 0
                    rw [hproj]; exact hg0_B y
                  have h2_0 : coordSlice (g * (1 + (B_ext +
                    fun x => bitVal (ZMod 2) (x x₀)))) x₀ false = 0 := by
                    funext y
                    have hproj : (fun j : ι₁ => insertCoord x₀ false y j.1) = y := by
                      funext j; simp
                    change g₀ y * (1 + (B (fun j : ι₁ => insertCoord x₀ false y j.1) +
                      bitVal (ZMod 2) (insertCoord x₀ false y x₀))) = 0
                    rw [hproj]
                    simp only [insertCoord_self, bitVal_false, add_zero]
                    exact hg0_B y
                  have h1_1 : coordSlice (g * (1 + B_ext)) x₀ true = g₁ * (1 + B) := by
                    funext y
                    have hproj : (fun j : ι₁ => insertCoord x₀ true y j.1) = y := by
                      funext j; simp
                    change g₁ y * (1 + B (fun j : ι₁ => insertCoord x₀ true y j.1)) = _
                    rw [hproj]; rfl
                  have h2_1 : coordSlice (g * (1 + (B_ext +
                    fun x => bitVal (ZMod 2) (x x₀)))) x₀ true =
                      g₁ * B := by
                    funext y
                    have hproj : (fun j : ι₁ => insertCoord x₀ true y j.1) = y := by
                      funext j; simp
                    change g₁ y * (1 + (B (fun j : ι₁ => insertCoord x₀ true y j.1) +
                      bitVal (ZMod 2) (insertCoord x₀ true y x₀))) = _
                    rw [hproj]
                    simp only [insertCoord_self, bitVal_true]
                    have h11 : (1 : ZMod 2) + (B y + 1) = B y := by
                      rw [add_comm (B y) 1, ← add_assoc, zmod2_add_self'', zero_add]
                    rw [h11]; rfl
                  have hsplit_g1 : gf2Weight (g₁ * (1 + B)) + gf2Weight (g₁ * B) =
                    gf2Weight g₁ := by
                    have hadd := gf2Weight_add_eq (g₁ * (1 + B)) (g₁ * B)
                    have hsum_eq : g₁ * (1 + B) + g₁ * B = g₁ := by
                      funext y; simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply]
                      calc g₁ y * (1 + B y) + g₁ y * B y = g₁ y * (1 + (B y + B y)) := by ring
                        _ = g₁ y := by rw [zmod2_add_self'', add_zero, mul_one]
                    have hmul0 : (g₁ * (1 + B)) * (g₁ * B) = 0 := by
                      funext y; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
                      rcases zmod2_cases'' (B y) with hB0 | hB1
                      · simp [hB0]
                      · simp [hB1, zmod2_add_self'']
                    rw [hsum_eq, hmul0, gf2Weight_zero, mul_zero, sub_zero] at hadd
                    exact hadd.symm
                  rw [h1_0, h2_0, h1_1, h2_1, gf2Weight_zero, zero_add, zero_add]
                  linarith
                have hmin1 := hg_min B_ext hB_ext_nc
                have hmin2 := hg_min (B_ext + fun x => bitVal (ZMod 2) (x x₀)) hB_xor_nc
                have hg1_ge_2g0 : 2 * gf2Weight g₀ ≤ gf2Weight g₁ := by linarith
                have hg_ge_32g0 : (3 / 2 : ℝ) * gf2Weight g₀ ≤ gf2Weight g := by
                  rw [gf2Weight_eq_avg_coordSlice g x₀]; linarith
                by_cases hbig : (2 : ℝ)⁻¹ ^ (d - 1) ≤ gf2Weight g
                · exact (satThreshold_le_inv_two_pow_pred hd1).trans hbig
                · push Not at hbig
                  have hg0_lt : gf2Weight g₀ < (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d := by
                    have h2 : (2 : ℝ)⁻¹ ^ (d - 1) = 2 * (2 : ℝ)⁻¹ ^ d := by
                      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
                      ring
                    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d := by positivity
                    linarith
                  have hg0_flat : IsAffineFlatIndicator d g₀ := by
                    rcases (hIH_n (Fintype.card ι₁) hcard₁ ι₁ rfl g₀ hg₀_deg hg₀_ne).2 with
                      hf' | hge
                    · exact hf'
                    · linarith
                  -- Straighten `B_ext` to coordinate `x₁.1` on `ι` (preserving `x₀`!)
                  let e₁ := affineSwapEquiv B_ext hB_ext_aff x₁.1 (by rw [hlin_Bext, hx₁])
                  have he₁ := isAffineEquiv_affineSwapEquiv hB_ext_aff (by rw [hlin_Bext, hx₁])
                  let h : (ι → Bool) → ZMod 2 := g ∘ e₁
                  have hh_deg : h ∈ lowDegree (ZMod 2) ι d :=
                    comp_mem_lowDegree_of_isAffineMap hg_deg he₁.1
                  have hh_no : NoAffineFactor h := noAffineFactor_comp_equiv he₁ hg_no
                  have hwt_hg : gf2Weight h = gf2Weight g := gf2Weight_comp_equiv e₁ g
                  rw [← hwt_hg]
                  -- Notice `e₁` fixes `x₀` and induces `affineSwapEquiv B` on `ι₁`!
                  let eB₁ := affineSwapEquiv B hB.1 x₁ hx₁
                  have heB₁ := isAffineEquiv_affineSwapEquiv hB.1 hx₁
                  have hh0_eq : coordSlice h x₀ false = g₀ ∘ eB₁ := by
                    funext y
                    change g (affineSwap B_ext x₁.1 (insertCoord x₀ false y)) =
                      g (insertCoord x₀ false (affineSwap B x₁ y))
                    congr 1; funext u
                    by_cases hu0 : u = x₀
                    · subst hu0
                      simp [x₁.2.symm]
                    · by_cases hu1 : u = x₁.1
                      · subst hu1
                        have hproj : (fun j : ι₁ => insertCoord x₀ false y j.1) = y := by
                          funext j; simp
                        rw [affineSwap_self, insertCoord_of_ne hu0]
                        have hx1_eq : (⟨x₁.1, hu0⟩ : ι₁) = x₁ := Subtype.ext rfl
                        rw [hx1_eq, affineSwap_self]
                        dsimp only [B_ext]; rw [hproj]
                      · have hne1 : (⟨u, hu0⟩ : ι₁) ≠ x₁ := fun h => hu1 (congrArg Subtype.val h)
                        simp [hu0, hu1, hne1]
                  have hh00 : coordSlice (coordSlice h x₀ false) x₁ false = 0 := by
                    rw [hh0_eq]; funext y
                    change g₀ (eB₁ (insertCoord x₁ false y)) = 0
                    rcases zmod2_cases'' (g₀ (eB₁ (insertCoord x₁ false y))) with h0 | h1
                    · exact h0
                    · have hB1 := hB_imp _ h1
                      rw [comp_affineSwapEquiv hB.1 hx₁] at hB1
                      simp [bitVal_false] at hB1
                  have hh0_flat : IsAffineFlatIndicator d (coordSlice h x₀ false) :=
                    hh0_eq ▸ isAffineFlatIndicator_comp_equiv heB₁ hg0_flat
                  let ι₂ := {j : ι₁ // j ≠ x₁}
                  let S₀₁ := coordSlice (coordSlice h x₀ false) x₁ true
                  let S₁₀ := coordSlice (coordSlice h x₀ true) x₁ false
                  let S₁₁ := coordSlice (coordSlice h x₀ true) x₁ true
                  have hS01_flat : IsAffineFlatIndicator (d - 1) S₀₁ := by
                    have hd1' : d = (d - 1) + 1 := by omega
                    rcases isAffineFlatIndicator_slice_trichotomy (hd1' ▸ hh0_flat) x₁ with
                      ⟨_, hflat⟩ | ⟨h10', _⟩ | ⟨E, _, hE_aff, hE_li, h0', _⟩
                    · exact hflat
                    · exfalso
                      have h00' : coordSlice (coordSlice h x₀ false) x₁ false = 0 := hh00
                      have hzero : coordSlice h x₀ false = 0 := by
                        funext y
                        have hy : y = insertCoord x₁ (y x₁) (fun j => y j.1) := by
                          funext u; by_cases hu : u = x₁ <;> simp [hu]
                        conv_lhs => rw [hy]
                        cases y x₁
                        · exact congrFun h00' _
                        · exact congrFun h10' _
                      exact (isAffineFlatIndicator_mem_lowDegree hh0_flat).2 hzero
                    · exfalso
                      exact (isAffineFlatIndicator_mem_lowDegree ⟨E, hE_aff, hE_li, rfl⟩).2
                        (h0'.symm.trans hh00)
                  -- Show `S₁₀ ≠ 0`, `S₁₁ ≠ 0`, and both belong to `lowDegree (d - 1)`!
                  have hS10_ne : S₁₀ ≠ 0 := by
                    intro h0; apply hh_no
                    refine ⟨fun x => bitVal (ZMod 2) (x x₁.1), ⟨isAffine_coord x₁.1, fun hlin => by
                      have := congrFun hlin x₁.1; simp [linearPart_coord] at this⟩, fun x hx => ?_⟩
                    cases hx1 : x x₁.1
                    · exfalso
                      have hx_eq : x = insertCoord x₀ (x x₀)
                          (insertCoord x₁ false (fun j => x j.1.1)) := by
                        funext u
                        by_cases h0' : u = x₀
                        · subst h0'; simp
                        · by_cases h1' : (⟨u, h0'⟩ : ι₁) = x₁
                          · have := congrArg Subtype.val h1'; subst this; simp [h0',
                            hx1]
                          · simp [h0', h1']
                      rw [hx_eq] at hx
                      cases hx0 : x x₀
                      · rw [hx0] at hx
                        have h00 := congrFun hh00 (fun j => x j.1.1)
                        simp only [coordSlice_apply, Pi.zero_apply] at h00
                        exact absurd (hx.symm.trans h00) (by decide)
                      · rw [hx0] at hx
                        have h10 := congrFun h0 (fun j => x j.1.1)
                        simp only [S₁₀, coordSlice_apply, Pi.zero_apply] at h10
                        exact absurd (hx.symm.trans h10) (by decide)
                    · simp [hx1, bitVal_true]
                  have hS11_ne : S₁₁ ≠ 0 := by
                    intro h0; apply hh_no
                    refine ⟨fun x => bitVal (ZMod 2) (x x₀) + bitVal (ZMod 2) (x x₁.1),
                      ⟨isAffine_add (isAffine_coord x₀) (isAffine_coord x₁.1), fun hlin => by
                        have := congrFun hlin x₀
                        change linearPart ((fun x => bitVal (ZMod 2) (x x₀)) +
                          fun x => bitVal (ZMod 2) (x x₁.1)) x₀ = 0 at this
                        simp [linearPart_add, linearPart_coord, x₁.2.symm] at this⟩, fun x hx => ?_⟩
                    have hx_eq : x = insertCoord x₀ (x x₀)
                        (insertCoord x₁ (x x₁.1) (fun j => x j.1.1)) := by
                      funext u
                      by_cases h0' : u = x₀
                      · subst h0'; simp
                      · by_cases h1' : (⟨u, h0'⟩ : ι₁) = x₁
                        · have := congrArg Subtype.val h1'; subst this; simp [h0']
                        · simp [h0', h1']
                    rw [hx_eq] at hx
                    cases hx0 : x x₀ <;> cases hx1 : x x₁.1
                    · rw [hx0, hx1] at hx
                      have h00 := congrFun hh00 (fun j => x j.1.1)
                      simp only [coordSlice_apply, Pi.zero_apply] at h00
                      exact absurd (hx.symm.trans h00) (by decide)
                    · simp [hx0, hx1, bitVal_false, bitVal_true]
                    · simp [hx0, hx1, bitVal_false, bitVal_true]
                    · rw [hx0, hx1] at hx
                      have h11 := congrFun h0 (fun j => x j.1.1)
                      simp only [S₁₁, coordSlice_apply, Pi.zero_apply] at h11
                      exact absurd (hx.symm.trans h11) (by decide)
                  have hS10_deg : S₁₀ ∈ lowDegree (ZMod 2) ι₂ (d - 1) := by
                    let k0 : ({j : ι // j ≠ x₁.1} → Bool) → ZMod 2 := coordSlice h x₁.1 false
                    have hk0_deg : k0 ∈ lowDegree (ZMod 2) _ ((d - 1) + 1) := by
                      rw [Nat.sub_add_cancel hd1]; exact coordSlice_mem_lowDegree hh_deg x₁.1 false
                    let y0 : {j : ι // j ≠ x₁.1} := ⟨x₀, x₁.2.symm⟩
                    have hder := coordDeriv_mem_lowDegree hk0_deg y0
                    let emb : (ι₂ → Bool) → ({j : {j : ι // j ≠ x₁.1} // j ≠ y0} → Bool) :=
                      fun w u => w ⟨⟨u.1.1, fun h => u.2 (Subtype.ext h)⟩,
                        fun h => u.1.2 (congrArg Subtype.val h)⟩
                    have hS10_eq : S₁₀ = coordDeriv k0 y0 ∘ emb := by
                      funext w
                      have hpt (b : Bool) :
                          insertCoord x₁.1 false (insertCoord y0 b (emb w)) =
                          insertCoord x₀ b (insertCoord x₁ false w) := by
                        funext u
                        by_cases hu0 : u = x₀
                        · subst hu0; simp [y0, x₁.2.symm]
                        · by_cases hu1 : u = x₁.1
                          · subst hu1; simp [hu0]
                          · have hne1 : (⟨u, hu0⟩ : ι₁) ≠ x₁ :=
                            fun h => hu1 (congrArg Subtype.val h)
                            have hne0 : (⟨u, hu1⟩ : {j : ι // j ≠ x₁.1}) ≠ y0 :=
                              fun h => hu0 (congrArg Subtype.val h)
                            simp [hu0, hu1, hne1, hne0, emb]
                      simp only [Function.comp_apply, coordDeriv_apply, coordSlice_apply, k0, hpt]
                      have h00w := congrFun hh00 w
                      simp only [coordSlice_apply, Pi.zero_apply] at h00w
                      rw [h00w, zero_add]; rfl
                    rw [hS10_eq]
                    exact comp_mem_lowDegree_of_isAffineMap hder (fun u => isAffine_coord _)
                  -- Affine involution `eSwap`: `(x₀, x₁) ↦ (x₀, x₁ + x₀)` fixing `x₀ = 0` and
                  -- swapping `S₁₀ ↔ S₁₁`!
                  let A_sw : (ι → Bool) → ZMod 2 := fun x =>
                    bitVal (ZMod 2) (x x₁.1) + bitVal (ZMod 2) (x x₀)
                  have hAsw_aff : IsAffine A_sw :=
                    isAffine_add (isAffine_coord x₁.1) (isAffine_coord x₀)
                  have hAsw_lin : linearPart A_sw x₁.1 = 1 := by
                    change linearPart ((fun x => bitVal (ZMod 2) (x x₁.1)) +
                      fun x => bitVal (ZMod 2) (x x₀)) x₁.1 = 1
                    simp [linearPart_add, linearPart_coord, x₁.2]
                  let eSwap := affineSwapEquiv A_sw hAsw_aff x₁.1 hAsw_lin
                  have heSwap := isAffineEquiv_affineSwapEquiv hAsw_aff hAsw_lin
                  have hSwap_slices :
                      coordSlice (coordSlice (h ∘ eSwap) x₀ false) x₁ false = 0 ∧
                      coordSlice (coordSlice (h ∘ eSwap) x₀ false) x₁ true = S₀₁ ∧
                      coordSlice (coordSlice (h ∘ eSwap) x₀ true) x₁ false = S₁₁ ∧
                      coordSlice (coordSlice (h ∘ eSwap) x₀ true) x₁ true = S₁₀ := by
                    have hpt (b0 b1 : Bool) (w : ι₂ → Bool) :
                        eSwap (insertCoord x₀ b0 (insertCoord x₁ b1 w)) =
                        insertCoord x₀ b0 (insertCoord x₁ (b1 ^^ b0) w) := by
                      funext u
                      by_cases hu0 : u = x₀
                      · rw [hu0]
                        change affineSwap A_sw x₁.1 _ x₀ = _
                        simp [x₁.2.symm]
                      · by_cases hu1 : u = x₁.1
                        · rw [hu1]
                          change affineSwap A_sw x₁.1
                              (insertCoord x₀ b0 (insertCoord x₁ b1 w)) x₁.1 =
                            insertCoord x₀ b0 (insertCoord x₁ (b1 ^^ b0) w) x₁.1
                          simp only [affineSwap_self, A_sw, insertCoord_of_ne x₁.2,
                            insertCoord_self]
                          have hx1_eq : (⟨x₁.1, x₁.2⟩ : ι₁) = x₁ := Subtype.ext rfl
                          simp only [hx1_eq, insertCoord_self]
                          cases b0 <;> cases b1 <;> decide
                        · have hne1 : (⟨u, hu0⟩ : ι₁) ≠ x₁ := fun h => hu1 (congrArg Subtype.val h)
                          change affineSwap A_sw x₁.1 _ u = _
                          simp [hu1, hu0, hne1]
                    refine ⟨funext fun w => ?_, funext fun w => ?_, funext fun w => ?_,
                      funext fun w => ?_⟩
                    · change h (eSwap (insertCoord x₀ false (insertCoord x₁ false w))) = 0
                      rw [hpt]; exact congrFun hh00 w
                    · change h (eSwap (insertCoord x₀ false (insertCoord x₁ true w))) = S₀₁ w
                      rw [hpt]; rfl
                    · change h (eSwap (insertCoord x₀ true (insertCoord x₁ false w))) = S₁₁ w
                      rw [hpt]; rfl
                    · change h (eSwap (insertCoord x₀ true (insertCoord x₁ true w))) = S₁₀ w
                      rw [hpt]; rfl
                  have hS11_deg : S₁₁ ∈ lowDegree (ZMod 2) ι₂ (d - 1) := by
                    let h' := h ∘ eSwap
                    have hh'_deg : h' ∈ lowDegree (ZMod 2) ι d :=
                      comp_mem_lowDegree_of_isAffineMap hh_deg heSwap.1
                    let k0 : ({j : ι // j ≠ x₁.1} → Bool) → ZMod 2 := coordSlice h' x₁.1 false
                    have hk0_deg : k0 ∈ lowDegree (ZMod 2) _ ((d - 1) + 1) := by
                      rw [Nat.sub_add_cancel hd1]; exact coordSlice_mem_lowDegree hh'_deg x₁.1 false
                    let y0 : {j : ι // j ≠ x₁.1} := ⟨x₀, x₁.2.symm⟩
                    have hder := coordDeriv_mem_lowDegree hk0_deg y0
                    let emb : (ι₂ → Bool) → ({j : {j : ι // j ≠ x₁.1} // j ≠ y0} → Bool) :=
                      fun w u => w ⟨⟨u.1.1, fun h => u.2 (Subtype.ext h)⟩,
                        fun h => u.1.2 (congrArg Subtype.val h)⟩
                    have hS11_eq : S₁₁ = coordDeriv k0 y0 ∘ emb := by
                      funext w
                      have hpt (b : Bool) :
                          insertCoord x₁.1 false (insertCoord y0 b (emb w)) =
                          insertCoord x₀ b (insertCoord x₁ false w) := by
                        funext u
                        by_cases hu0 : u = x₀
                        · subst hu0; simp [y0, x₁.2.symm]
                        · by_cases hu1 : u = x₁.1
                          · subst hu1; simp [hu0]
                          · have hne1 : (⟨u, hu0⟩ : ι₁) ≠ x₁ :=
                            fun h => hu1 (congrArg Subtype.val h)
                            have hne0 : (⟨u, hu1⟩ : {j : ι // j ≠ x₁.1}) ≠ y0 :=
                              fun h => hu0 (congrArg Subtype.val h)
                            simp [hu0, hu1, hne1, hne0, emb]
                      simp only [Function.comp_apply, coordDeriv_apply, coordSlice_apply, k0, hpt,
                        h']
                      have h00w := congrFun hSwap_slices.1 w
                      have h10w := congrFun hSwap_slices.2.2.1 w
                      simp only [coordSlice_apply, Function.comp_apply, Pi.zero_apply] at h00w h10w
                      rw [h00w, zero_add, h10w]
                    rw [hS11_eq]
                    exact comp_mem_lowDegree_of_isAffineMap hder (fun u => isAffine_coord _)
                  have hwt_h : gf2Weight h =
                      ((2 : ℝ)⁻¹ ^ (d - 1) + gf2Weight S₁₀ + gf2Weight S₁₁) / 4 := by
                    rw [gf2Weight_eq_avg_coordSlice h x₀,
                      gf2Weight_eq_avg_coordSlice (coordSlice h x₀ false) x₁,
                      gf2Weight_eq_avg_coordSlice (coordSlice h x₀ true) x₁,
                      hh00, gf2Weight_zero, zero_add,
                      gf2Weight_of_isAffineFlatIndicator hS01_flat]
                    ring
                  by_cases hd2_eq : d = 2
                  · -- **Base case `d = 2`**: 5-line proof!
                    subst hd2_eq
                    have h10_ge := theorem_2_1 hS10_deg hS10_ne
                    have h11_ge := theorem_2_1 hS11_deg hS11_ne
                    rw [hwt_h, satThreshold_two]
                    norm_num at h10_ge h11_ge ⊢
                    linarith
                  · -- **`d ≥ 3`**: apply `Fact A` on `d - 1` to `S₁₀` and `S₁₁`!
                    have hd3 : 3 ≤ d := by omega
                    rcases (hIH (d - 1) (by omega) ι₂ S₁₀ hS10_deg hS10_ne).2 with
                      hS10_flat | hS10_ge
                    · -- `S₁₀` is a flat indicator!
                      by_cases hS11_no : NoAffineFactor S₁₁
                      · have hge := (hIH (d - 1) (by omega) ι₂ S₁₁ hS11_deg hS11_ne).1
                          hS11_no (by omega)
                        rw [hwt_h, gf2Weight_of_isAffineFlatIndicator hS10_flat,
                          ← satThreshold_recurrence hd2]
                        linarith
                      · rw [not_noAffineFactor_iff] at hS11_no
                        obtain ⟨C, hC, hC_imp⟩ := hS11_no
                        obtain ⟨z, hz⟩ : ∃ u : ι₂, linearPart C u = 1 := by
                          by_contra h'; push Not at h'
                          exact hC.2 (funext fun u =>
                            (zmod2_cases'' (linearPart C u)).resolve_right (h' u))
                        -- Straighten `C` on `ι₂` (fixing `x₀, x₁`) to coordinate `z`!
                        let C_ext : (ι → Bool) → ZMod 2 := fun x => C (fun j => x j.1.1)
                        have hCext_aff : IsAffine C_ext :=
                          comp_mem_lowDegree_of_isAffineMap hC.1 (fun j => isAffine_coord j.1.1)
                        have hCext_lin : linearPart C_ext z.1.1 = 1 := by
                          simp only [linearPart_apply, C_ext]
                          have hupd : (fun j : ι₂ =>
                              Function.update (fun _ : ι => false) z.1.1 true j.1.1) =
                              Function.update (fun _ => false) z true := by
                            funext j; by_cases hj : j = z
                            · subst hj; simp
                            · have hne : j.1.1 ≠ z.1.1 :=
                                fun h' => hj (Subtype.ext (Subtype.ext h'))
                              simp [hj, hne]
                          rw [hupd]; exact hz
                        let eC := affineSwapEquiv C_ext hCext_aff z.1.1 hCext_lin
                        have heC := isAffineEquiv_affineSwapEquiv hCext_aff hCext_lin
                        let eC₂ := affineSwapEquiv C hC.1 z hz
                        have heC₂ := isAffineEquiv_affineSwapEquiv hC.1 hz
                        have hC_slice (b0 b1 : Bool) :
                            coordSlice (coordSlice (h ∘ eC) x₀ b0) x₁ b1 =
                            coordSlice (coordSlice h x₀ b0) x₁ b1 ∘ eC₂ := by
                          funext y
                          change h (affineSwap C_ext z.1.1
                              (insertCoord x₀ b0 (insertCoord x₁ b1 y))) =
                            h (insertCoord x₀ b0 (insertCoord x₁ b1 (affineSwap C z y)))
                          congr 1; funext u
                          by_cases hu0 : u = x₀
                          · subst hu0; simp [z.1.2.symm]
                          · by_cases hu1 : u = x₁.1
                            · subst hu1
                              have hne : x₁.1 ≠ z.1.1 := fun h' => z.2 (Subtype.ext h'.symm)
                              simp [hne, hu0]
                            · by_cases huz : u = z.1.1
                              · subst huz
                                have hproj : (fun j : ι₂ =>
                                    insertCoord x₀ b0 (insertCoord x₁ b1 y) j.1.1) = y := by
                                  funext j; simp
                                rw [affineSwap_self, insertCoord_of_ne hu0]
                                have hz1_eq : (⟨z.1.1, hu0⟩ : ι₁) = z.1 := Subtype.ext rfl
                                rw [hz1_eq, insertCoord_of_ne z.2]
                                have hz_eq : (⟨z.1, z.2⟩ : ι₂) = z := Subtype.ext rfl
                                rw [hz_eq, affineSwap_self]
                                dsimp only [C_ext]; rw [hproj]
                              · have hne1 : (⟨u, hu0⟩ : ι₁) ≠ x₁ :=
                                  fun h' => hu1 (congrArg Subtype.val h')
                                have hnez : (⟨⟨u, hu0⟩, hne1⟩ : ι₂) ≠ z :=
                                  fun h' => huz (congrArg (fun t => t.1.1) h')
                                simp [hu0, huz, hne1, hnez]
                        rw [← gf2Weight_comp_equiv eC h]
                        refine three_slice_case hd3 hIH
                          (comp_mem_lowDegree_of_isAffineMap hh_deg heC.1)
                          (noAffineFactor_comp_equiv heC hh_no) x₀ x₁
                          (by rw [hC_slice, hh00]; rfl)
                          (by rw [hC_slice]; exact isAffineFlatIndicator_comp_equiv heC₂ hS01_flat)
                          (by rw [hC_slice]; exact isAffineFlatIndicator_comp_equiv heC₂ hS10_flat)
                          (by
                            rw [hC_slice]; intro h0; apply hS11_ne; funext y
                            have := congrFun h0 (eC₂.symm y); simpa using this)
                          z (by
                            rw [hC_slice]; funext w
                            change S₁₁ (eC₂ (insertCoord z false w)) = 0
                            rcases zmod2_cases'' (S₁₁ (eC₂ (insertCoord z false w))) with h0 | h1
                            · exact h0
                            · have hC1 := hC_imp _ h1
                              rw [comp_affineSwapEquiv hC.1 hz] at hC1
                              simp [bitVal_false] at hC1)
                    · -- `gf2Weight S₁₀ ≥ 3/2 * 2^(-(d-1))`: check `S₁₁`!
                      rcases (hIH (d - 1) (by omega) ι₂ S₁₁ hS11_deg hS11_ne).2 with
                        hS11_flat | hS11_ge
                      · -- Swap `S₁₀ ↔ S₁₁` via `eSwap`, then repeat the flat-indicator branch!
                        rw [← gf2Weight_comp_equiv eSwap h]
                        let h' := h ∘ eSwap
                        have hh'_deg : h' ∈ lowDegree (ZMod 2) ι d :=
                          comp_mem_lowDegree_of_isAffineMap hh_deg heSwap.1
                        have hh'_no : NoAffineFactor h' := noAffineFactor_comp_equiv heSwap hh_no
                        by_cases hS10_no : NoAffineFactor S₁₀
                        · have hge := (hIH (d - 1) (by omega) ι₂ S₁₀ hS10_deg hS10_ne).1
                            hS10_no (by omega)
                          rw [gf2Weight_comp_equiv eSwap h, hwt_h,
                            gf2Weight_of_isAffineFlatIndicator hS11_flat,
                            ← satThreshold_recurrence hd2]
                          linarith
                        · rw [not_noAffineFactor_iff] at hS10_no
                          obtain ⟨C, hC, hC_imp⟩ := hS10_no
                          obtain ⟨z, hz⟩ : ∃ u : ι₂, linearPart C u = 1 := by
                            by_contra h''; push Not at h''
                            exact hC.2 (funext fun u =>
                              (zmod2_cases'' (linearPart C u)).resolve_right (h'' u))
                          let C_ext : (ι → Bool) → ZMod 2 := fun x => C (fun j => x j.1.1)
                          have hCext_aff : IsAffine C_ext :=
                            comp_mem_lowDegree_of_isAffineMap hC.1 (fun j => isAffine_coord j.1.1)
                          have hCext_lin : linearPart C_ext z.1.1 = 1 := by
                            simp only [linearPart_apply, C_ext]
                            have hupd : (fun j : ι₂ =>
                                Function.update (fun _ : ι => false) z.1.1 true j.1.1) =
                                Function.update (fun _ => false) z true := by
                              funext j; by_cases hj : j = z
                              · subst hj; simp
                              · have hne : j.1.1 ≠ z.1.1 :=
                                  fun h'' => hj (Subtype.ext (Subtype.ext h''))
                                simp [hj, hne]
                            rw [hupd]; exact hz
                          let eC := affineSwapEquiv C_ext hCext_aff z.1.1 hCext_lin
                          have heC := isAffineEquiv_affineSwapEquiv hCext_aff hCext_lin
                          let eC₂ := affineSwapEquiv C hC.1 z hz
                          have heC₂ := isAffineEquiv_affineSwapEquiv hC.1 hz
                          have hC_slice (b0 b1 : Bool) :
                              coordSlice (coordSlice (h' ∘ eC) x₀ b0) x₁ b1 =
                              coordSlice (coordSlice h' x₀ b0) x₁ b1 ∘ eC₂ := by
                            funext y
                            change h' (affineSwap C_ext z.1.1
                                (insertCoord x₀ b0 (insertCoord x₁ b1 y))) =
                              h' (insertCoord x₀ b0 (insertCoord x₁ b1 (affineSwap C z y)))
                            congr 1; funext u
                            by_cases hu0 : u = x₀
                            · subst hu0; simp [z.1.2.symm]
                            · by_cases hu1 : u = x₁.1
                              · subst hu1
                                have hne : x₁.1 ≠ z.1.1 := fun h'' => z.2 (Subtype.ext h''.symm)
                                simp [hne, hu0]
                              · by_cases huz : u = z.1.1
                                · subst huz
                                  have hproj : (fun j : ι₂ =>
                                      insertCoord x₀ b0 (insertCoord x₁ b1 y) j.1.1) = y := by
                                    funext j; simp
                                  rw [affineSwap_self, insertCoord_of_ne hu0]
                                  have hz1_eq : (⟨z.1.1, hu0⟩ : ι₁) = z.1 := Subtype.ext rfl
                                  rw [hz1_eq, insertCoord_of_ne z.2]
                                  have hz_eq : (⟨z.1, z.2⟩ : ι₂) = z := Subtype.ext rfl
                                  rw [hz_eq, affineSwap_self]
                                  dsimp only [C_ext]; rw [hproj]
                                · have hne1 : (⟨u, hu0⟩ : ι₁) ≠ x₁ :=
                                    fun h'' => hu1 (congrArg Subtype.val h'')
                                  have hnez : (⟨⟨u, hu0⟩, hne1⟩ : ι₂) ≠ z :=
                                    fun h'' => huz (congrArg (fun t => t.1.1) h'')
                                  simp [hu0, huz, hne1, hnez]
                          rw [← gf2Weight_comp_equiv eC h']
                          refine three_slice_case hd3 hIH
                            (comp_mem_lowDegree_of_isAffineMap hh'_deg heC.1)
                            (noAffineFactor_comp_equiv heC hh'_no) x₀ x₁
                            (by rw [hC_slice, hSwap_slices.1]; rfl)
                            (by rw [hC_slice, hSwap_slices.2.1]
                                exact isAffineFlatIndicator_comp_equiv heC₂ hS01_flat)
                            (by rw [hC_slice, hSwap_slices.2.2.1]
                                exact isAffineFlatIndicator_comp_equiv heC₂ hS11_flat)
                            (by
                              rw [hC_slice, hSwap_slices.2.2.2]; intro h0; apply hS10_ne; funext y
                              have := congrFun h0 (eC₂.symm y); simpa using this)
                            z (by
                              rw [hC_slice, hSwap_slices.2.2.2]; funext w
                              change S₁₀ (eC₂ (insertCoord z false w)) = 0
                              rcases zmod2_cases'' (S₁₀ (eC₂ (insertCoord z false w))) with h0 | h1
                              · exact h0
                              · have hC1 := hC_imp _ h1
                                rw [comp_affineSwapEquiv hC.1 hz] at hC1
                                simp [bitVal_false] at hC1)
                      · -- Both `S₁₀` and `S₁₁` have weight `≥ 3/2 * 2^(-(d-1))`!
                        have hwf : (2 : ℝ)⁻¹ ^ (d - 1) ≤ gf2Weight h := by
                          rw [hwt_h]; linarith
                        exact (satThreshold_le_inv_two_pow_pred hd1).trans hwf
        exact ⟨hnoaff_main, factA_of_noAffineFactor_bound (fun k hk κ _ _ g hg hne' =>
          (hIH k hk κ g hg hne').2) hf hne hnoaff_main⟩
    intro ι _ _ f hf hne
    exact hinner (Fintype.card ι) ι rfl f hf hne

/-- **Theorem 2.2 ($r = 0$ case)**: any nonzero polynomial of degree at most $d \ge 1$ over
$\mathrm{GF}[2]$ with no non-constant affine factor takes value $1$ on at least a
$2^{1-d} - 2^{1-2d}$ fraction of inputs. -/
theorem gf2Weight_ge_satThreshold_of_noAffineFactor {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 1 ≤ d) {f : (ι → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) ι d) (hne : f ≠ 0) (hno : NoAffineFactor f) :
    satThreshold d ≤ gf2Weight f :=
  (density_bound_aux d ι f hf hne).1 hno hd

/-- **Minimum-weight dichotomy (Appendix A observation)**: any nonzero degree-$\le d$ polynomial
over $\mathrm{GF}[2]$ is either a codimension-$d$ affine flat indicator (weight $2^{-d}$) or takes
value $1$ on at least $\frac{3}{2} 2^{-d}$ of inputs. -/
theorem isAffineFlatIndicator_or_gf2Weight_ge {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {f : (ι → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) ι d) (hne : f ≠ 0) :
    IsAffineFlatIndicator d f ∨ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d ≤ gf2Weight f :=
  (density_bound_aux d ι f hf hne).2

/-- **Theorem 2.2 (Håstad, Section 2 & Appendix A)**: suppose a nonzero degree-$\le d$ polynomial
$f$ over $\mathrm{GF}[2]$ factors as $f = (\prod_{j=1}^r A_j) \cdot Q$ with $r \le d$ linearly
independent affine forms $A_1, \dots, A_r$, $\deg Q \le d - r$, and maximality of $r$ (no
non-constant affine form linearly independent of $A_1, \dots, A_r$ divides $f$). Then:
- if $r = d$, $\mathrm{wt}(f) \ge 2^{-d}$;
- if $r < d$, $\mathrm{wt}(f) \ge 2^{-r} (2^{1 - (d - r)} - 2^{1 - 2(d - r)})$. -/
theorem theorem_2_2 {ι : Type} [Fintype ι] [DecidableEq ι] {d r : ℕ} (hr : r ≤ d)
    {f Q : (ι → Bool) → ZMod 2} (hne : f ≠ 0)
    (A : Fin r → (ι → Bool) → ZMod 2) (hAff : ∀ j, IsAffine (A j))
    (hli : LinearIndependent (ZMod 2) (fun j => linearPart (A j)))
    (hQ : Q ∈ lowDegree (ZMod 2) ι (d - r))
    (hfac : f = (∏ j : Fin r, A j) * Q)
    (hmax : ∀ B : (ι → Bool) → ZMod 2, IsAffine B →
      LinearIndependent (ZMod 2) (Fin.snoc (fun j => linearPart (A j)) (linearPart B)) →
      ¬(∀ x, f x = 1 → B x = 1)) :
    (if r = d then (2 : ℝ)⁻¹ ^ d else (2 : ℝ)⁻¹ ^ r * satThreshold (d - r)) ≤ gf2Weight f := by
  by_cases hrd : r = d
  · subst hrd
    simp only [↓reduceIte]
    have hf_deg : f ∈ lowDegree (ZMod 2) ι r := by
      rw [hfac]
      rw [Nat.sub_self] at hQ
      have h1 : (∏ j : Fin r, A j) ∈ lowDegree (ZMod 2) ι r := by
        simpa using prod_mem_lowDegree (Finset.univ : Finset (Fin r)) fun j _ => hAff j
      simpa using mul_mem_lowDegree h1 hQ
    exact theorem_2_1 hf_deg hne
  · simp only [hrd, ↓reduceIte]
    obtain ⟨e, σ, he, hcoord⟩ := exists_affineEquiv_coords A hAff hli
    rw [← gf2Weight_comp_equiv e f]
    let ι' := {i : ι // i ∉ Set.range σ}
    let fill : (ι' → Bool) → (ι → Bool) := fun y i =>
      if h : i ∈ Set.range σ then true else y ⟨i, h⟩
    have hfill_aff : IsAffineMap fill := by
      intro i
      by_cases h : i ∈ Set.range σ
      · have heq : (fun x : ι' → Bool => bitVal (ZMod 2) (fill x i)) = fun _ => 1 := by
          funext x; simp only [fill, h, ↓reduceDIte, bitVal_true]
        rw [heq]; exact isAffine_const (1 : ZMod 2)
      · have heq : (fun x : ι' → Bool => bitVal (ZMod 2) (fill x i)) =
            fun x => bitVal (ZMod 2) (x (⟨i, h⟩ : ι')) := by
          funext x; simp only [fill, h, ↓reduceDIte]
        rw [heq]; exact isAffine_coord (⟨i, h⟩ : ι')
    let Q' : (ι' → Bool) → ZMod 2 := (Q ∘ e) ∘ fill
    have hQ'_deg : Q' ∈ lowDegree (ZMod 2) ι' (d - r) :=
      comp_mem_lowDegree_of_isAffineMap (comp_mem_lowDegree_of_isAffineMap hQ he.1) hfill_aff
    -- Split `ι → Bool` as `(Fin r → Bool) × (ι' → Bool)` via `σ`!
    let splitE : ((Fin r → Bool) × (ι' → Bool)) ≃ (ι → Bool) :=
      { toFun := fun p i => if h : ∃ j : Fin r, σ j = i then p.1 h.choose else p.2 ⟨i, h⟩
        invFun := fun x => (fun j => x (σ j), fun i => x i.1)
        left_inv := fun p => by
          refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
          · have hex : ∃ j' : Fin r, σ j' = σ j := ⟨j, rfl⟩
            simp only [hex, ↓reduceDIte]
            exact congrArg p.1 (σ.injective hex.choose_spec)
          · have hnot : ¬∃ j : Fin r, σ j = i.1 := fun h => i.2 h
            simp only [hnot, ↓reduceDIte]; rfl
        right_inv := fun x => by
          funext i
          by_cases h : ∃ j : Fin r, σ j = i
          · simp only [h, ↓reduceDIte, h.choose_spec]
          · simp [h] }
    have hcomp_split (p : (Fin r → Bool) × (ι' → Bool)) :
        (f ∘ e) (splitE p) = (∏ j : Fin r, bitVal (ZMod 2) (p.1 j)) * Q' p.2 := by
      simp only [Function.comp_apply, hfac, Pi.mul_apply, Finset.prod_apply, hcoord]
      have hprod_eq : ∏ j : Fin r, bitVal (ZMod 2) (splitE p (σ j)) =
          ∏ j : Fin r, bitVal (ZMod 2) (p.1 j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hex : ∃ j' : Fin r, σ j' = σ j := ⟨j, rfl⟩
        simp only [splitE, Equiv.coe_fn_mk, hex, ↓reduceDIte]
        rw [σ.injective hex.choose_spec]
      rw [hprod_eq]
      by_cases hall : ∀ j : Fin r, p.1 j = true
      · have hfill_eq : splitE p = fill p.2 := by
          funext i
          by_cases h : ∃ j : Fin r, σ j = i
          · have hmem : i ∈ Set.range σ := h
            simp only [splitE, Equiv.coe_fn_mk, h, ↓reduceDIte, fill, hmem, hall]
          · simp [splitE, fill, h]
        rw [hfill_eq]; rfl
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        have hjf : p.1 j = false := Bool.eq_false_iff.mpr hj
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjf, bitVal_false]),
          zero_mul, zero_mul]
    have hwt_fe : gf2Weight (f ∘ e) = (2 : ℝ)⁻¹ ^ r * gf2Weight Q' := by
      rw [gf2Weight_eq_sum_div (f ∘ e),
        ← Fintype.sum_equiv splitE _ _ (fun _ => rfl),
        ← Fintype.card_congr splitE, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
      have hterm : ∀ (a : Fin r → Bool) (b : ι' → Bool),
          bitVal ℝ (bitEquiv ((f ∘ e) (splitE (a, b)))) =
            bitVal ℝ (bitEquiv (∏ j : Fin r, bitVal (ZMod 2) (a j))) *
            bitVal ℝ (bitEquiv (Q' b)) := fun a b => by
        rw [hcomp_split (a, b), zmodBit_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← Finset.sum_mul, mul_div_mul_comm, ← gf2Weight_eq_sum_div, ← gf2Weight_eq_sum_div]
      congr 1
      exact gf2Weight_prod_coords (Function.Embedding.refl (Fin r))
    have hQ'_ne : Q' ≠ 0 := by
      intro h0
      rw [h0, gf2Weight_zero, mul_zero] at hwt_fe
      exact hne (gf2Weight_eq_zero_iff.mp (by rw [← gf2Weight_comp_equiv e f]; exact hwt_fe))
    have hQ'_no : NoAffineFactor Q' := by
      rintro ⟨B', hB', hB'_imp⟩
      let B_e : (ι → Bool) → ZMod 2 := fun x => B' (fun i => x i.1)
      have hBe_aff : IsAffine B_e :=
        comp_mem_lowDegree_of_isAffineMap hB'.1 (fun i => isAffine_coord i.1)
      let B : (ι → Bool) → ZMod 2 := B_e ∘ e.symm
      have hB_aff : IsAffine B := comp_mem_lowDegree_of_isAffineMap hBe_aff he.2
      have hli_e : LinearIndependent (ZMod 2)
          (Fin.snoc (α := fun _ => ι → ZMod 2) (fun j => linearPart (A j ∘ e))
            (linearPart B_e)) := by
        rw [linearIndependent_iff']
        intro s c hsum k hk
        have hlin_Ae : ∀ j : Fin r, linearPart (A j ∘ e) = Pi.single (σ j) 1 := fun j => by
          have : A j ∘ e = fun x => bitVal (ZMod 2) (x (σ j)) := funext (hcoord j)
          rw [this, linearPart_coord]
        have hlin_Be_in : ∀ j : Fin r, linearPart B_e (σ j) = 0 := fun j => by
          simp only [linearPart_apply, B_e]
          have hupd : (fun i : ι' => Function.update (fun _ : ι => false) (σ j) true i.1) =
              fun _ => false := by
            funext i; have hne : i.1 ≠ σ j := fun h => i.2 ⟨j, h.symm⟩
            simp [hne]
          rw [hupd, zmod2_add_self'']
        have hlin_Be_out : ∀ i : ι', linearPart B_e i.1 = linearPart B' i := fun i => by
          simp only [linearPart_apply, B_e]
          have hupd : (fun u : ι' => Function.update (fun _ : ι => false) i.1 true u.1) =
              Function.update (fun _ => false) i true := by
            funext u; by_cases hu : u = i
            · subst hu; simp
            · have hne : u.1 ≠ i.1 := fun h => hu (Subtype.ext h)
              simp [hu, hne]
          rw [hupd]
        obtain ⟨i₀, hi₀⟩ : ∃ i : ι', linearPart B' i = 1 := by
          by_contra h; push Not at h
          exact hB'.2 (funext fun i => (zmod2_cases'' (linearPart B' i)).resolve_right (h i))
        have hlast_zero : Fin.last r ∈ s → c (Fin.last r) = 0 := by
          intro hmem
          have hat := congrFun hsum i₀.1
          rw [← Finset.add_sum_erase _ _ hmem] at hat
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Fin.snoc_last, hlin_Be_out, hi₀, mul_one] at hat
          have hrest : ∑ x ∈ s.erase (Fin.last r),
              c x * Fin.snoc (α := fun _ => ι → ZMod 2) (fun j => linearPart (A j ∘ e))
                (linearPart B_e) x i₀.1 = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hx)
            have hne : i₀.1 ≠ σ j := fun h => i₀.2 ⟨j, h.symm⟩
            simp [Fin.snoc_castSucc, hlin_Ae, Pi.single_eq_of_ne hne]
          rwa [hrest, add_zero] at hat
        by_cases hkl : k = Fin.last r
        · exact hkl ▸ hlast_zero (hkl ▸ hk)
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hkl
          have hat := congrFun hsum (σ j)
          rw [← Finset.add_sum_erase _ _ hk] at hat
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Fin.snoc_castSucc] at hat
          rw [hlin_Ae j, Pi.single_eq_same, mul_one] at hat
          have hrest : ∑ x ∈ s.erase j.castSucc,
              c x * Fin.snoc (α := fun _ => ι → ZMod 2) (fun j => linearPart (A j ∘ e))
                (linearPart B_e) x (σ j) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            by_cases hxl : x = Fin.last r
            · subst hxl; simp [Fin.snoc_last, hlin_Be_in]
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
              have hne : σ j ≠ σ j' := fun h =>
                Finset.ne_of_mem_erase hx (congrArg Fin.castSucc (σ.injective h.symm))
              simp [Fin.snoc_castSucc, hlin_Ae, Pi.single_eq_of_ne hne]
          rwa [hrest, add_zero] at hat
      have hli_orig : LinearIndependent (ZMod 2)
          (Fin.snoc (fun j => linearPart (A j)) (linearPart B)) := by
        let G : Fin (r + 1) → (ι → Bool) → ZMod 2 :=
          Fin.snoc (α := fun _ => (ι → Bool) → ZMod 2) (fun j => A j ∘ e) B_e
        have hG_aff : ∀ k, IsAffine (G k) := fun k => by
          refine Fin.lastCases ?_ (fun j => ?_) k
          · dsimp only [G]; rw [Fin.snoc_last]; exact hBe_aff
          · dsimp only [G]; rw [Fin.snoc_castSucc]
            exact comp_mem_lowDegree_of_isAffineMap (hAff j) he.1
        have h1 := linearIndependent_linearPart_comp_equiv (isAffineEquiv_symm he)
          (A := G) hG_aff
          (by
            convert hli_e using 1
            funext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [G])
        convert h1 using 1
        funext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [G, B]
        · have heq : (A j ∘ e) ∘ e.symm = A j := by funext x; simp
          simp [G, heq]
      refine hmax B hB_aff hli_orig fun x hx => ?_
      let p := splitE.symm (e.symm x)
      have hfe1 : (f ∘ e) (splitE p) = 1 := by simpa [p] using hx
      rw [hcomp_split p] at hfe1
      have hQp : Q' p.2 = 1 := by
        rcases zmod2_cases'' (Q' p.2) with h0 | h1
        · rw [h0, mul_zero] at hfe1; exact absurd hfe1 (by decide)
        · exact h1
      have hBp := hB'_imp p.2 hQp
      simpa [B, B_e, p, splitE] using hBp
    rw [hwt_fe]
    have hge := gf2Weight_ge_satThreshold_of_noAffineFactor (by omega : 1 ≤
      d - r) hQ'_deg hQ'_ne hQ'_no
    exact mul_le_mul_of_nonneg_left hge (by positivity)

/-- **Sharpness of Theorem 2.2 (Appendix A, eq. 1)**: the degree-$d$ polynomial
$P(x) = x^\alpha (x^\beta + x^\gamma)$ on $2d - r$ variables (with $|\alpha| = r$,
$|\beta| = |\gamma| = d - r$) achieves satisfaction fraction exactly
$2^{-r} (2^{1 - (d - r)} - 2^{1 - 2(d - r)})$. -/
theorem theorem_2_2_sharp (d r : ℕ) (hr : r ≤ d) :
    let m := d - r
    let P : (Fin (r + m + m) → Bool) → ZMod 2 := fun x =>
      (∏ j : Fin r, bitVal (ZMod 2) (x ⟨j.1, by omega⟩)) *
      ((∏ j : Fin m, bitVal (ZMod 2) (x ⟨r + j.1, by omega⟩)) +
       (∏ j : Fin m, bitVal (ZMod 2) (x ⟨r + m + j.1, by omega⟩)))
    P ∈ lowDegree (ZMod 2) (Fin (r + m + m)) d ∧
      gf2Weight P = (2 : ℝ)⁻¹ ^ r * satThreshold (d - r) := by
  intro m P
  refine ⟨?_, ?_⟩
  · have hA : (fun x : Fin (r + m + m) → Bool =>
        ∏ j : Fin r, bitVal (ZMod 2) (x ⟨j.1, by omega⟩)) ∈ lowDegree (ZMod 2) _ r := by
      convert prod_mem_lowDegree (Finset.univ : Finset (Fin r))
        (fun j _ => isAffine_coord (⟨j.1, by omega⟩ : Fin (r + m + m))) using 1
      · simp
      · funext x; simp only [Finset.prod_apply]
    have hB : (fun x : Fin (r + m + m) → Bool =>
        ∏ j : Fin m, bitVal (ZMod 2) (x ⟨r + j.1, by omega⟩)) ∈ lowDegree (ZMod 2) _ m := by
      convert prod_mem_lowDegree (Finset.univ : Finset (Fin m))
        (fun j _ => isAffine_coord (⟨r + j.1, by omega⟩ : Fin (r + m + m))) using 1
      · simp
      · funext x; simp only [Finset.prod_apply]
    have hC : (fun x : Fin (r + m + m) → Bool =>
        ∏ j : Fin m, bitVal (ZMod 2) (x ⟨r + m + j.1, by omega⟩)) ∈ lowDegree (ZMod 2) _ m := by
      convert prod_mem_lowDegree (Finset.univ : Finset (Fin m))
        (fun j _ => isAffine_coord (⟨r + m + j.1, by omega⟩ : Fin (r + m + m))) using 1
      · simp
      · funext x; simp only [Finset.prod_apply]
    have hmul := mul_mem_lowDegree hA (Submodule.add_mem _ hB hC)
    convert hmul using 1
    congr 1; omega
  let e : ((Fin r → Bool) × ((Fin m → Bool) × (Fin m → Bool))) ≃ (Fin (r + m + m) → Bool) :=
    { toFun := fun p i =>
        if h1 : i.1 < r then p.1 ⟨i.1, h1⟩
        else if h2 : i.1 < r + m then p.2.1 ⟨i.1 - r, by omega⟩
        else p.2.2 ⟨i.1 - (r + m), by omega⟩
      invFun := fun x =>
        (fun j => x ⟨j.1, by omega⟩,
         (fun j => x ⟨r + j.1, by omega⟩, fun j => x ⟨r + m + j.1, by omega⟩))
      left_inv := fun ⟨a, b, c⟩ => by
        refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
        · simp [j.isLt]
        · have h1 : ¬(r + j.1 < r) := by omega
          have h2 : r + j.1 < r + m := by omega
          simp only [h1, ↓reduceDIte, h2]
          exact congrArg b (Fin.ext (by dsimp only; omega))
        · have h1 : ¬(r + m + j.1 < r) := by omega
          have h2 : ¬(r + m + j.1 < r + m) := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg c (Fin.ext (by dsimp only; omega))
      right_inv := fun x => by
        funext ⟨i, hi⟩
        dsimp only
        by_cases h1 : i < r
        · simp [h1]
        · by_cases h2 : i < r + m
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg x (Fin.ext (by dsimp only; omega))
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg x (Fin.ext (by dsimp only; omega)) }
  have hcomp (p : (Fin r → Bool) × ((Fin m → Bool) × (Fin m → Bool))) :
      P (e p) =
        (∏ j : Fin r, bitVal (ZMod 2) (p.1 j)) *
        ((∏ j : Fin m, bitVal (ZMod 2) (p.2.1 j)) +
         (∏ j : Fin m, bitVal (ZMod 2) (p.2.2 j))) := by
    simp only [P, e, Equiv.coe_fn_mk]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => by simp [j.isLt]
    · congr 1
      · refine Finset.prod_congr rfl fun j _ => by
          have h1 : ¬(r + j.1 < r) := by omega
          have h2 : r + j.1 < r + m := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1; exact congrArg p.2.1 (Fin.ext (by dsimp only; omega))
      · refine Finset.prod_congr rfl fun j _ => by
          have h1 : ¬(r + m + j.1 < r) := by omega
          have h2 : ¬(r + m + j.1 < r + m) := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1; exact congrArg p.2.2 (Fin.ext (by dsimp only; omega))
  have hfact : gf2Weight P =
      gf2Weight (fun a : Fin r → Bool => ∏ j : Fin r, bitVal (ZMod 2) (a j)) *
      𝔼 q : (Fin m → Bool) × (Fin m → Bool),
        bitVal ℝ (bitEquiv
          ((∏ j : Fin m, bitVal (ZMod 2) (q.1 j)) + (∏ j : Fin m, bitVal (ZMod 2) (q.2 j)))) := by
    rw [gf2Weight_eq_sum_div P,
      ← Fintype.sum_equiv e _ _ (fun _ => rfl),
      ← Fintype.card_congr e, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    have hterm : ∀ (a : Fin r → Bool) (q : (Fin m → Bool) × (Fin m → Bool)),
        bitVal ℝ (bitEquiv (P (e (a, q)))) =
          bitVal ℝ (bitEquiv (∏ j : Fin r, bitVal (ZMod 2) (a j))) *
          bitVal ℝ (bitEquiv
            ((∏ j : Fin m, bitVal (ZMod 2) (q.1 j)) + (∏ j : Fin m, bitVal (ZMod 2) (q.2 j)))) :=
      fun a q => by
        rw [hcomp (a, q), zmodBit_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Finset.sum_mul, mul_div_mul_comm, ← gf2Weight_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
  have hprod_r : gf2Weight (fun a : Fin r → Bool => ∏ j : Fin r, bitVal (ZMod 2) (a j)) =
      (2 : ℝ)⁻¹ ^ r := gf2Weight_prod_coords (Function.Embedding.refl (Fin r))
  rw [hfact, hprod_r]
  congr 1
  -- Compute the XOR-of-two-disjoint-monomials expectation directly.
  let M : (Fin m → Bool) → ZMod 2 := fun a => ∏ j : Fin m, bitVal (ZMod 2) (a j)
  have hM : (𝔼 a : Fin m → Bool, bitVal ℝ (bitEquiv (M a))) = (2 : ℝ)⁻¹ ^ m := by
    rw [Fintype.expect_eq_sum_div_card, ← gf2Weight_eq_sum_div M]
    exact gf2Weight_prod_coords (Function.Embedding.refl (Fin m))
  have hadd : ∀ a b : ZMod 2,
      bitVal ℝ (bitEquiv (a + b)) =
        bitVal ℝ (bitEquiv a) + bitVal ℝ (bitEquiv b) -
        2 * (bitVal ℝ (bitEquiv a) * bitVal ℝ (bitEquiv b)) := fun a b => by
    have hz0 : bitVal ℝ (bitEquiv (0 : ZMod 2)) = 0 := by simp [bitEquiv, bitVal]
    have hz1 : bitVal ℝ (bitEquiv (1 : ZMod 2)) = 1 := by simp [bitEquiv, bitVal]
    rcases zmod2_cases'' a with rfl | rfl <;> rcases zmod2_cases'' b with rfl | rfl <;>
      (simp only [zero_add, add_zero, zmod2_add_self'', hz0, hz1]; norm_num)
  have h1 : (𝔼 q : (Fin m → Bool) × (Fin m → Bool),
      bitVal ℝ (bitEquiv (M q.1 + M q.2))) =
      (𝔼 q : (Fin m → Bool) × (Fin m → Bool), bitVal ℝ (bitEquiv (M q.1))) +
      (𝔼 q : (Fin m → Bool) × (Fin m → Bool), bitVal ℝ (bitEquiv (M q.2))) -
      2 * (𝔼 q : (Fin m → Bool) × (Fin m → Bool),
        bitVal ℝ (bitEquiv (M q.1)) * bitVal ℝ (bitEquiv (M q.2))) := by
    simp_rw [hadd]
    rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect]
  have hM1 : (𝔼 q : (Fin m → Bool) × (Fin m → Bool), bitVal ℝ (bitEquiv (M q.1))) =
      (2 : ℝ)⁻¹ ^ m := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : (Fintype.card (Fin m → Bool) : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hcard, ← Fintype.expect_eq_sum_div_card]
    exact hM
  have hM2 : (𝔼 q : (Fin m → Bool) × (Fin m → Bool), bitVal ℝ (bitEquiv (M q.2))) =
      (2 : ℝ)⁻¹ ^ m := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
      Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : (Fintype.card (Fin m → Bool) : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hcard, ← Fintype.expect_eq_sum_div_card]
    exact hM
  have hM12 : (𝔼 q : (Fin m → Bool) × (Fin m → Bool),
      bitVal ℝ (bitEquiv (M q.1)) * bitVal ℝ (bitEquiv (M q.2))) =
      (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ m := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, mul_div_mul_comm, ← Fintype.expect_eq_sum_div_card, hM]
  change (𝔼 q : (Fin m → Bool) × (Fin m → Bool), bitVal ℝ (bitEquiv (M q.1 + M q.2))) =
    satThreshold m
  rw [h1, hM1, hM2, hM12, satThreshold_eq_mul, one_div]
  ring

end Papers.toc_v009a027
