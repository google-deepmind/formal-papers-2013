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

public import Papers.toc_v009a027.AffineFactors
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Flat Geometry over $\mathrm{GF}[2]$

Structural lemmas on indicators of affine flats (`IsAffineFlatIndicator`) over $\mathrm{GF}[2]$
used in the proof of Theorem 2.2 (Appendix A) of Johan Håstad's paper
*"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"* (`doi:10.4086/toc.2013.v009a027`).

## Main results

* `Papers.toc_v009a027.isAffineFlatIndicator_slice_trichotomy`: hyperplane restriction of a
  codimension-`(k + 1)` flat indicator is either empty on one side and codimension-`k` on the
  other, or transverse codimension-`(k + 1)` parallel translates.
* `Papers.toc_v009a027.parallel_flat_union`: the XOR (union) of two distinct parallel
  codimension-`(k + 1)` flats is a codimension-`k` flat indicator whose defining forms lie in the
  span of the original forms.
* `Papers.toc_v009a027.flat_subset_of_wt_add_lt`: if a codimension-`(k + 1)` flat and a
  codimension-`k` flat have symmetric difference of weight `< 2 ^ (-k)`, then the smaller flat
  is contained in the larger.
* `Papers.toc_v009a027.flat_subset_codim_one_pick`: if a codimension-`(k + 1)` flat is
  contained in a codimension-`k` flat, one of its defining affine forms cuts it out of the
  codimension-`k` flat.
* `Papers.toc_v009a027.exists_translate_of_flat_eq`: two defining systems for the same flat
  yield matching parallel translates.
-/

public section

namespace Papers.toc_v009a027

open Finset Cslib.BitString
open scoped BigOperators

private theorem zmod2_cases' (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
private theorem zmod2_add_self' (z : ZMod 2) : z + z = 0 := by decide +revert

/-- If `f = 1 → g = 1` and `gf2Weight f = gf2Weight g`, then `f = g`. -/
theorem eq_of_imp_of_gf2Weight_eq {ι : Type*} [Fintype ι]
    {f g : (ι → Bool) → ZMod 2} (himp : ∀ x, f x = 1 → g x = 1)
    (hw : gf2Weight f = gf2Weight g) : f = g := by
  have hmul : f * g = f := by
    funext x
    simp only [Pi.mul_apply]
    rcases zmod2_cases' (f x) with h0 | h1
    · rw [h0, zero_mul]
    · rw [h1, himp x h1, mul_one]
  have h0 : gf2Weight (f + g) = 0 := by
    rw [gf2Weight_add_eq, hmul, hw]; ring
  have hfg := gf2Weight_eq_zero_iff.mp h0
  funext x
  have hx := congrFun hfg x
  simp only [Pi.add_apply, Pi.zero_apply] at hx
  have := congrArg (· + g x) hx
  simpa [add_assoc, zmod2_add_self'] using this

/-- Hyperplane restriction trichotomy for a codimension-`(k + 1)` affine flat indicator. -/
theorem isAffineFlatIndicator_slice_trichotomy {ι : Type*} [Finite ι] [DecidableEq ι]
    {k : ℕ} {f : (ι → Bool) → ZMod 2} (hf : IsAffineFlatIndicator (k + 1) f) (z : ι) :
    (coordSlice f z false = 0 ∧ IsAffineFlatIndicator k (coordSlice f z true)) ∨
    (coordSlice f z true = 0 ∧ IsAffineFlatIndicator k (coordSlice f z false)) ∨
    (∃ (E : Fin (k + 1) → ({i : ι // i ≠ z} → Bool) → ZMod 2) (c : Fin (k + 1) → ZMod 2),
      (∀ j, IsAffine (E j)) ∧ LinearIndependent (ZMod 2) (fun j => linearPart (E j)) ∧
      coordSlice f z false = ∏ j, E j ∧
      coordSlice f z true = ∏ j, (E j + fun _ => c j)) := by
  have := Fintype.ofFinite ι
  obtain ⟨A, hAff, hli, rfl⟩ := hf
  let E : Fin (k + 1) → ({i : ι // i ≠ z} → Bool) → ZMod 2 := fun j => coordSlice (A j) z false
  let c : Fin (k + 1) → ZMod 2 := fun j => linearPart (A j) z
  have hE_aff : ∀ j, IsAffine (E j) := fun j => coordSlice_mem_lowDegree (hAff j) z false
  have hA_slice_true : ∀ j, coordSlice (A j) z true = E j + fun _ => c j := by
    intro j; funext y
    simp only [coordSlice_apply, E, c, Pi.add_apply]
    rw [eq_const_add_sum_linearPart (hAff j) (insertCoord z true y),
      eq_const_add_sum_linearPart (hAff j) (insertCoord z false y)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have hsum :
        ∑ i ∈ Finset.univ.erase z, linearPart (A j) i * bitVal (ZMod 2) (insertCoord z true y i) =
        ∑ i ∈ Finset.univ.erase z, linearPart (A j) i * bitVal (ZMod 2) (insertCoord z false y i) :=
      Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [hsum]
    simp only [insertCoord_self, bitVal_true, bitVal_false, mul_one, mul_zero, zero_add]
    ring
  have hE_lin : ∀ j (i : {i : ι // i ≠ z}), linearPart (E j) i = linearPart (A j) i.1 := by
    intro j i
    simp only [linearPart_apply, E, coordSlice_apply]
    have h0 : insertCoord z false (fun _ => false) = fun _ => false := by
      funext u; by_cases hu : u = z <;> simp [hu]
    have h1 : insertCoord z false (Function.update (fun _ => false) i true) =
        Function.update (fun _ => false) i.1 true := by
      funext u
      by_cases huz : u = z
      · subst huz; simp [Ne.symm i.2]
      · by_cases hui : u = i.1
        · subst hui; simp [huz]
        · have hne : (⟨u, huz⟩ : {i : ι // i ≠ z}) ≠ i := fun h => hui (congrArg Subtype.val h)
          simp [huz, hui, hne]
    rw [h0, h1]
  by_cases hliE : LinearIndependent (ZMod 2) (fun j => linearPart (E j))
  · right; right
    refine ⟨E, c, hE_aff, hliE, ?_, ?_⟩
    · funext y; simp [coordSlice_apply, E, Finset.prod_apply]
    · funext y; simp [coordSlice_apply, Finset.prod_apply, ← hA_slice_true]
  · rw [linearIndependent_iff'] at hliE
    push Not at hliE
    obtain ⟨s, lam, hlam_sum, j₀, hj₀s, hlam_j₀⟩ := hliE
    have hlam_j₀_one : lam j₀ = 1 := (zmod2_cases' (lam j₀)).resolve_left hlam_j₀
    let comb : (ι → Bool) → ZMod 2 := ∑ j ∈ s, lam j • (A j + 1)
    have hcomb_aff : IsAffine comb :=
      Submodule.sum_mem _ fun j _ => isAffine_smul _ (isAffine_add (hAff j) (isAffine_const 1))
    have hlin_sum : ∀ (t : Finset (Fin (k + 1))),
        linearPart (∑ j ∈ t, lam j • (A j + 1)) = ∑ j ∈ t, lam j • linearPart (A j) := by
      intro t
      induction t using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact linearPart_const (0 : ZMod 2)
      | cons a t ha ih =>
        have hlin1 : linearPart (1 : (ι → Bool) → ZMod 2) = 0 := linearPart_const 1
        rw [Finset.sum_cons, Finset.sum_cons, linearPart_add, linearPart_smul,
          linearPart_add, hlin1, add_zero, ih]
    have hcomb_lin_out : ∀ i : ι, i ≠ z → linearPart comb i = 0 := by
      intro i hi
      rw [hlin_sum s]
      have hE_at := congrFun hlam_sum ⟨i, hi⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hE_lin] at hE_at ⊢
      exact hE_at
    have hcomb_lin_z : linearPart comb z = 1 := by
      rcases zmod2_cases' (linearPart comb z) with h0 | h1
      · exfalso
        have hall0 : ∑ j ∈ s, lam j • linearPart (A j) = 0 := by
          rw [← hlin_sum s]
          funext i
          by_cases hiz : i = z
          · subst hiz; exact h0
          · exact hcomb_lin_out i hiz
        exact hlam_j₀ ((linearIndependent_iff'.mp hli) s lam hall0 j₀ hj₀s)
      · exact h1
    have hcomb_eq : ∀ x, comb x = comb (fun _ => false) + bitVal (ZMod 2) (x z) := by
      intro x
      rw [eq_const_add_sum_linearPart hcomb_aff x,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ z), hcomb_lin_z, one_mul]
      have h0 : ∑ i ∈ Finset.univ.erase z, linearPart comb i * bitVal (ZMod 2) (x i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hcomb_lin_out i (Finset.ne_of_mem_erase hi), zero_mul]
      rw [h0, add_zero]
    have hcomb_vanish : ∀ x, (∏ j : Fin (k + 1), A j) x = 1 → comb x = 0 := by
      intro x hx
      simp only [Finset.prod_apply] at hx
      have hall1 : ∀ j : Fin (k + 1), A j x = 1 := by
        intro j
        rcases zmod2_cases' (A j x) with h0 | h1
        · exfalso
          rw [Finset.prod_eq_zero (Finset.mem_univ j) h0] at hx
          exact absurd hx (by decide)
        · exact h1
      simp only [comb, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hall1 j, zmod2_add_self', mul_zero]
    let emb : Fin k ↪ Fin (k + 1) := Fin.succAboveEmb j₀
    have hE_li_sub : LinearIndependent (ZMod 2) (fun m : Fin k => linearPart (E (emb m))) := by
      rw [linearIndependent_iff']
      intro t μ hμ m hm
      let μ' : Fin (k + 1) → ZMod 2 := fun j =>
        if hj : j = j₀ then 0
        else if hmem : ∃ m' ∈ t, emb m' = j then μ hmem.choose else 0
      have hμ_at : ∀ m' ∈ t, μ' (emb m') = μ m' := by
        intro m' hm'
        have hne : emb m' ≠ j₀ := Fin.succAbove_ne j₀ m'
        have hex : ∃ m'' ∈ t, emb m'' = emb m' := ⟨m', hm', rfl⟩
        simp only [μ', hne, ↓reduceDIte, hex]
        exact congrArg μ (emb.injective hex.choose_spec.2)
      have hlin_comb : ∑ j : Fin (k + 1),
          (μ' j + (∑ i ∈ t, μ i * c (emb i)) * (if j ∈ s then lam j else 0)) •
            linearPart (A j) = 0 := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hiz : i = z
        · rw [hiz]
          have h1 : ∑ j : Fin (k + 1), μ' j * linearPart (A j) z =
              ∑ m' ∈ t, μ m' * c (emb m') := by
            rw [← Finset.sum_subset (Finset.subset_univ (t.image emb))]
            · rw [Finset.sum_image (fun a _ b _ h => emb.injective h)]
              exact Finset.sum_congr rfl fun m' hm' => by rw [hμ_at m' hm']
            · intro j _ hj
              have hnot : ¬∃ m' ∈ t, emb m' = j := by
                rintro ⟨m', hm', rfl⟩; exact hj (Finset.mem_image_of_mem emb hm')
              by_cases hj0 : j = j₀ <;> simp [μ', hj0, hnot]
          have h2 : ∑ j : Fin (k + 1), (if j ∈ s then lam j else 0) * linearPart (A j) z = 1 := by
            simp_rw [ite_mul, zero_mul]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            have hz_eq := congrFun (hlin_sum s) z
            dsimp only [comb] at hcomb_lin_z
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcomb_lin_z] using hz_eq.symm
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [h1, h2, mul_one, zmod2_add_self']
        · have h1 : ∑ j : Fin (k + 1), μ' j * linearPart (A j) i = 0 := by
            rw [← Finset.sum_subset (Finset.subset_univ (t.image emb))]
            · rw [Finset.sum_image (fun a _ b _ h => emb.injective h)]
              have := congrFun hμ ⟨i, hiz⟩
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
                hE_lin] at this
              rw [← this]
              exact Finset.sum_congr rfl fun m' hm' => by rw [hμ_at m' hm']
            · intro j _ hj
              have hnot : ¬∃ m' ∈ t, emb m' = j := by
                rintro ⟨m', hm', rfl⟩; exact hj (Finset.mem_image_of_mem emb hm')
              by_cases hj0 : j = j₀ <;> simp [μ', hj0, hnot]
          have h2 : ∑ j : Fin (k + 1), (if j ∈ s then lam j else 0) * linearPart (A j) i = 0 := by
            simp_rw [ite_mul, zero_mul]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            have := congrFun hlam_sum ⟨i, hiz⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              hE_lin] at this
            exact this
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [h1, h2, mul_zero, add_zero]
      have hcoeff_j₀ := (linearIndependent_iff'.mp hli) Finset.univ _ hlin_comb j₀
        (Finset.mem_univ j₀)
      have hμ'j₀ : μ' j₀ = 0 := by simp [μ']
      simp only [hμ'j₀, zero_add, hj₀s, ↓reduceIte, hlam_j₀_one, mul_one] at hcoeff_j₀
      have hcoeff_m := (linearIndependent_iff'.mp hli) Finset.univ _ hlin_comb (emb m)
        (Finset.mem_univ _)
      rw [hμ_at m hm, hcoeff_j₀, zero_mul, add_zero] at hcoeff_m
      exact hcoeff_m
    rcases zmod2_cases' (comb (fun _ => false)) with hc0 | hc1
    · right; left
      have htrue0 : coordSlice (∏ j : Fin (k + 1), A j) z true = 0 := by
        funext y
        rcases zmod2_cases' (coordSlice (∏ j : Fin (k + 1), A j) z true y) with h0 | h1
        · exact h0
        · have hv := hcomb_vanish (insertCoord z true y) h1
          rw [hcomb_eq, hc0, zero_add] at hv
          simp [bitVal_true] at hv
      have hfalse_eq : coordSlice (∏ j : Fin (k + 1), A j) z false = ∏ m : Fin k, E (emb m) := by
        funext y
        simp only [coordSlice_apply, Finset.prod_apply, E]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => A j (insertCoord z false y))
          (Finset.mem_univ j₀)]
        have herase : ∏ j ∈ Finset.univ.erase j₀, A j (insertCoord z false y) =
            ∏ m : Fin k, A (emb m) (insertCoord z false y) := by
          refine (Finset.prod_nbij emb (fun m _ => Finset.mem_erase.mpr
            ⟨Fin.succAbove_ne j₀ m, Finset.mem_univ _⟩)
            (fun a _ b _ h => emb.injective h)
            (fun j hj => ?_) (fun _ _ => rfl)).symm
          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
          exact ⟨m, Finset.mem_univ m, rfl⟩
        rw [herase]
        by_cases hall1 : ∀ m : Fin k, A (emb m) (insertCoord z false y) = 1
        · have hprod1 : ∏ m : Fin k, A (emb m) (insertCoord z false y) = 1 :=
            Finset.prod_eq_one fun m _ => hall1 m
          have hAj₀ : A j₀ (insertCoord z false y) = 1 := by
            have hce := hcomb_eq (insertCoord z false y)
            simp only [hc0, insertCoord_self, bitVal_false, add_zero] at hce
            simp only [comb, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply,
              smul_eq_mul] at hce
            rw [← Finset.add_sum_erase _ _ hj₀s, hlam_j₀_one, one_mul] at hce
            have hrest : ∑ j ∈ s.erase j₀,
                lam j * (A j (insertCoord z false y) + 1) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
              change lam (emb m) * (A (emb m) (insertCoord z false y) + 1) = 0
              rw [hall1 m, zmod2_add_self', mul_zero]
            rw [hrest, add_zero] at hce
            rcases zmod2_cases' (A j₀ (insertCoord z false y)) with h0 | h1
            · rw [h0, zero_add] at hce; exact absurd hce (by decide)
            · exact h1
          rw [hprod1, hAj₀, mul_one]
        · push Not at hall1
          obtain ⟨m, hm⟩ := hall1
          have hm0 : A (emb m) (insertCoord z false y) = 0 :=
            (zmod2_cases' _).resolve_right hm
          rw [Finset.prod_eq_zero (Finset.mem_univ m) hm0, mul_zero]
      exact ⟨htrue0, fun m => E (emb m), fun m => hE_aff (emb m), hE_li_sub, hfalse_eq⟩
    · left
      have hfalse0 : coordSlice (∏ j : Fin (k + 1), A j) z false = 0 := by
        funext y
        rcases zmod2_cases' (coordSlice (∏ j : Fin (k + 1), A j) z false y) with h0 | h1
        · exact h0
        · have hv := hcomb_vanish (insertCoord z false y) h1
          rw [hcomb_eq, hc1] at hv
          simp [bitVal_false] at hv
      let E' : Fin k → ({i : ι // i ≠ z} → Bool) → ZMod 2 := fun m => coordSlice (A (emb m)) z true
      have hE'_aff : ∀ m, IsAffine (E' m) := fun m => coordSlice_mem_lowDegree (hAff (emb m)) z true
      have hE'_lin : ∀ m, linearPart (E' m) = linearPart (E (emb m)) := by
        intro m
        rw [show E' m = E (emb m) + fun _ => c (emb m) from hA_slice_true (emb m),
          linearPart_add, linearPart_const, add_zero]
      have hE'_li : LinearIndependent (ZMod 2) (fun m => linearPart (E' m)) := by
        simpa only [hE'_lin] using hE_li_sub
      have htrue_eq : coordSlice (∏ j : Fin (k + 1), A j) z true = ∏ m : Fin k, E' m := by
        funext y
        simp only [coordSlice_apply, Finset.prod_apply, E']
        rw [← Finset.mul_prod_erase Finset.univ (fun j => A j (insertCoord z true y))
          (Finset.mem_univ j₀)]
        have herase : ∏ j ∈ Finset.univ.erase j₀, A j (insertCoord z true y) =
            ∏ m : Fin k, A (emb m) (insertCoord z true y) := by
          refine (Finset.prod_nbij emb (fun m _ => Finset.mem_erase.mpr
            ⟨Fin.succAbove_ne j₀ m, Finset.mem_univ _⟩)
            (fun a _ b _ h => emb.injective h)
            (fun j hj => ?_) (fun _ _ => rfl)).symm
          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
          exact ⟨m, Finset.mem_univ m, rfl⟩
        rw [herase]
        by_cases hall1 : ∀ m : Fin k, A (emb m) (insertCoord z true y) = 1
        · have hprod1 : ∏ m : Fin k, A (emb m) (insertCoord z true y) = 1 :=
            Finset.prod_eq_one fun m _ => hall1 m
          have hAj₀ : A j₀ (insertCoord z true y) = 1 := by
            have hce := hcomb_eq (insertCoord z true y)
            simp only [hc1, insertCoord_self, bitVal_true, zmod2_add_self'] at hce
            simp only [comb, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply,
              smul_eq_mul] at hce
            rw [← Finset.add_sum_erase _ _ hj₀s, hlam_j₀_one, one_mul] at hce
            have hrest : ∑ j ∈ s.erase j₀,
                lam j * (A j (insertCoord z true y) + 1) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
              change lam (emb m) * (A (emb m) (insertCoord z true y) + 1) = 0
              rw [hall1 m, zmod2_add_self', mul_zero]
            rw [hrest, add_zero] at hce
            rcases zmod2_cases' (A j₀ (insertCoord z true y)) with h0 | h1
            · rw [h0, zero_add] at hce; exact absurd hce (by decide)
            · exact h1
          rw [hprod1, hAj₀, mul_one]
        · push Not at hall1
          obtain ⟨m, hm⟩ := hall1
          have hm0 : A (emb m) (insertCoord z true y) = 0 :=
            (zmod2_cases' _).resolve_right hm
          rw [Finset.prod_eq_zero (Finset.mem_univ m) hm0, mul_zero]
      exact ⟨hfalse0, E', hE'_aff, hE'_li, htrue_eq⟩

/-- The XOR (union) of two distinct parallel codimension-`(k + 1)` flats is a codimension-`k`
flat indicator, explicitly cut out by affine forms `G m` each taking a constant value on any
translate of the common flat (in particular, constant on `{∀ j, E j x = 1}`). -/
theorem parallel_flat_union {ι : Type*} [Finite ι] [DecidableEq ι] {k : ℕ}
    (E : Fin (k + 1) → (ι → Bool) → ZMod 2) (hE : ∀ j, IsAffine (E j))
    (hli : LinearIndependent (ZMod 2) (fun j => linearPart (E j)))
    (a b : Fin (k + 1) → ZMod 2) (hab : a ≠ b) :
    ∃ G : Fin k → (ι → Bool) → ZMod 2,
      (∀ m, IsAffine (G m)) ∧
      LinearIndependent (ZMod 2) (fun m => linearPart (G m)) ∧
      ((∏ j, (E j + fun _ => a j)) + (∏ j, (E j + fun _ => b j)) = ∏ m, G m) ∧
      (∀ m, ∃ c₀ : ZMod 2, ∀ x, (∏ j, E j) x = 1 → G m x = c₀) := by
  have := Fintype.ofFinite ι
  let E' : Fin (k + 1) → (ι → Bool) → ZMod 2 := fun j => E j + fun _ => a j
  let c : Fin (k + 1) → ZMod 2 := fun j => a j + b j
  have hE'_aff : ∀ j, IsAffine (E' j) := fun j => isAffine_add (hE j) (isAffine_const _)
  have hE'_lin : ∀ j, linearPart (E' j) = linearPart (E j) := fun j => by
    rw [show E' j = E j + fun _ => a j from rfl, linearPart_add, linearPart_const, add_zero]
  have hE'_li : LinearIndependent (ZMod 2) (fun j => linearPart (E' j)) := by
    simpa only [hE'_lin] using hli
  have hc : c ≠ 0 := by
    intro h0; apply hab; funext j
    have hj := congrFun h0 j
    simp only [c, Pi.zero_apply] at hj
    have := congrArg (· + b j) hj
    simpa [add_assoc, zmod2_add_self'] using this
  have hex : ∃ j₀, c j₀ = 1 := by
    by_contra h; push Not at h
    exact hc (funext fun j => (zmod2_cases' (c j)).resolve_right (h j))
  obtain ⟨j₀, hj₀⟩ := hex
  let emb : Fin k ↪ Fin (k + 1) := Fin.succAboveEmb j₀
  let G : Fin k → (ι → Bool) → ZMod 2 := fun m =>
    if c (emb m) = 0 then E' (emb m) else E' (emb m) + E' j₀ + 1
  have hG_aff : ∀ m, IsAffine (G m) := fun m => by
    dsimp only [G]
    split_ifs
    · exact hE'_aff _
    · exact isAffine_add (isAffine_add (hE'_aff _) (hE'_aff _)) (isAffine_const 1)
  have hG_li : LinearIndependent (ZMod 2) (fun m => linearPart (G m)) := by
    rw [linearIndependent_iff']
    intro s μ hμ m hm
    have hlinG : ∀ m', linearPart (G m') =
        linearPart (E' (emb m')) + (if c (emb m') = 0 then 0 else linearPart (E' j₀)) := by
      intro m'; dsimp only [G]
      split_ifs
      · simp
      · have hlin1 : linearPart (1 : (ι → Bool) → ZMod 2) = 0 := linearPart_const 1
        rw [linearPart_add, linearPart_add, hlin1, add_zero]
    let μ' : Fin (k + 1) → ZMod 2 := fun j =>
      if h : j = j₀ then ∑ m' ∈ s, if c (emb m') = 0 then 0 else μ m'
      else if hmem : ∃ m' ∈ s, emb m' = j then μ hmem.choose else 0
    have hμ_at : ∀ m' ∈ s, μ' (emb m') = μ m' := by
      intro m' hm'
      have hne : emb m' ≠ j₀ := Fin.succAbove_ne j₀ m'
      have hex' : ∃ m'' ∈ s, emb m'' = emb m' := ⟨m', hm', rfl⟩
      simp only [μ', hne, ↓reduceDIte, hex']
      exact congrArg μ (emb.injective hex'.choose_spec.2)
    have hsum0 : ∑ j : Fin (k + 1), μ' j • linearPart (E' j) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have herase : ∑ j ∈ Finset.univ.erase j₀, μ' j • linearPart (E' j) =
          ∑ m' ∈ s, μ m' • linearPart (E' (emb m')) := by
        rw [← Finset.sum_subset (show s.image emb ⊆ Finset.univ.erase j₀ by
          intro j hj; obtain ⟨m', _, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ m', Finset.mem_univ _⟩)]
        · rw [Finset.sum_image (fun a _ b _ h => emb.injective h)]
          exact Finset.sum_congr rfl fun m' hm' => by rw [hμ_at m' hm']
        · intro j hj hnot
          have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          have hnot' : ¬∃ m' ∈ s, emb m' = j := by
            rintro ⟨m', hm', rfl⟩; exact hnot (Finset.mem_image_of_mem emb hm')
          simp [μ', hne, hnot']
      rw [herase]
      simp only [μ', ↓reduceDIte]
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      convert hμ using 2 with m'
      rw [hlinG m', smul_add]
      split_ifs <;> simp [add_comm]
    have hzero := (linearIndependent_iff'.mp hE'_li) Finset.univ μ' hsum0 (emb m)
      (Finset.mem_univ _)
    rwa [hμ_at m hm] at hzero
  have hprod_eq : (∏ j, (E j + fun _ => a j)) + (∏ j, (E j + fun _ => b j)) = ∏ m, G m := by
    have hEb : ∀ j, E j + (fun _ => b j) = E' j + (fun _ => c j) := fun j => by
      funext x; simp only [E', c, Pi.add_apply]
      have haa : a j + a j = 0 := zmod2_add_self' (a j)
      calc E j x + b j = E j x + ((a j + a j) + b j) := by rw [haa, zero_add]
        _ = E j x + a j + (a j + b j) := by ring
    simp_rw [hEb]
    funext x
    simp only [Pi.add_apply, Finset.prod_apply]
    change (∏ j, E' j x) + ∏ j, (E' j x + c j) = ∏ m, G m x
    rw [← Finset.mul_prod_erase Finset.univ (fun j => E' j x) (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j => E' j x + c j) (Finset.mem_univ j₀)]
    have herase1 : ∏ j ∈ Finset.univ.erase j₀, E' j x = ∏ m : Fin k, E' (emb m) x := by
      refine (Finset.prod_nbij emb (fun m _ => Finset.mem_erase.mpr
        ⟨Fin.succAbove_ne j₀ m, Finset.mem_univ _⟩)
        (fun u _ v _ h => emb.injective h) (fun j hj => ?_) (fun _ _ => rfl)).symm
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
      exact ⟨m, Finset.mem_univ m, rfl⟩
    have herase2 : ∏ j ∈ Finset.univ.erase j₀, (E' j x + c j) =
        ∏ m : Fin k, (E' (emb m) x + c (emb m)) := by
      refine (Finset.prod_nbij emb (fun m _ => Finset.mem_erase.mpr
        ⟨Fin.succAbove_ne j₀ m, Finset.mem_univ _⟩)
        (fun u _ v _ h => emb.injective h) (fun j hj => ?_) (fun _ _ => rfl)).symm
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
      exact ⟨m, Finset.mem_univ m, rfl⟩
    rw [herase1, herase2, hj₀]
    rcases zmod2_cases' (E' j₀ x) with h0 | h1
    · rw [h0, zero_mul, zero_add, zero_add, one_mul]
      refine Finset.prod_congr rfl fun m _ => ?_
      dsimp only [G]
      rcases zmod2_cases' (c (emb m)) with hc0 | hc1
      · simp [hc0]
      · simp [hc1, h0]
    · rw [h1, one_mul, zmod2_add_self', zero_mul, add_zero]
      refine Finset.prod_congr rfl fun m _ => ?_
      dsimp only [G]
      rcases zmod2_cases' (c (emb m)) with hc0 | hc1
      · simp [hc0]
      · simp only [hc1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Pi.add_apply, Pi.one_apply, h1]
        rw [add_assoc, zmod2_add_self', add_zero]
  refine ⟨G, hG_aff, hG_li, hprod_eq, fun m => ?_⟩
  refine ⟨if c (emb m) = 0 then 1 + a (emb m) else (1 + a (emb m)) + (1 + a j₀) + 1, fun x hx => ?_⟩
  have hall1 : ∀ j : Fin (k + 1), E j x = 1 := by
    intro j
    simp only [Finset.prod_apply] at hx
    rcases zmod2_cases' (E j x) with h0 | h1
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) h0] at hx; exact absurd hx (by decide)
    · exact h1
  dsimp only [G, E']
  split_ifs <;> simp [hall1]

/-- If `f` is a codimension-`(k + 1)` flat indicator and `g` is a codimension-`k` flat indicator
with `gf2Weight (f + g) < 2 ^ (-k)`, then `f = 1 → g = 1`. -/
theorem flat_subset_of_wt_add_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f g : (ι → Bool) → ZMod 2} (hf : IsAffineFlatIndicator (k + 1) f)
    (hg : IsAffineFlatIndicator k g) (hlt : gf2Weight (f + g) < (2 : ℝ)⁻¹ ^ k) :
    ∀ x, f x = 1 → g x = 1 := by
  obtain ⟨A, hAff, hli, rfl⟩ := hf
  obtain ⟨e, σ, he, hcoord⟩ := exists_affineEquiv_coords A hAff hli
  have hg' : IsAffineFlatIndicator k (g ∘ e) := isAffineFlatIndicator_comp_equiv he hg
  obtain ⟨B, hB_aff, _, hBg⟩ := hg'
  have hwt_fg : gf2Weight ((∏ j, A j) * g) > (2 : ℝ)⁻¹ ^ (k + 2) := by
    have hadd := gf2Weight_add_eq (∏ j, A j) g
    have hwf := gf2Weight_of_isAffineFlatIndicator ⟨A, hAff, hli, rfl⟩
    have hwg := gf2Weight_of_isAffineFlatIndicator hg
    rw [hwf, hwg] at hadd
    have hpow1 : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k / 2 := by rw [pow_succ]; ring
    have hpow2 : (2 : ℝ)⁻¹ ^ (k + 2) = (2 : ℝ)⁻¹ ^ k / 4 := by rw [pow_succ, pow_succ]; ring
    linarith
  suffices hall : ∀ j : Fin k, ∀ u : ι → Bool, (∀ m, u (σ m) = true) → B j u = 1 by
    intro x hx
    have hxe : (∏ j : Fin (k + 1), A j) (e (e.symm x)) = 1 := by simpa using hx
    have htrue : ∀ m : Fin (k + 1), (e.symm x) (σ m) = true := by
      intro m
      simp only [Finset.prod_apply, hcoord] at hxe
      cases hm : (e.symm x) (σ m)
      · rw [Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm, bitVal_false])] at hxe
        exact absurd hxe (by decide)
      · rfl
    have hg_at : (g ∘ e) (e.symm x) = 1 := by
      rw [hBg]; simp only [Finset.prod_apply]
      exact Finset.prod_eq_one fun j _ => hall j (e.symm x) htrue
    simpa using hg_at
  intro j₀
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀_true, hu₀_ne⟩ := hnot
  have hu₀_zero : B j₀ u₀ = 0 := (zmod2_cases' _).resolve_right hu₀_ne
  have hwt_le : gf2Weight ((∏ j : Fin (k + 1), A j) * g) ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
    rw [← gf2Weight_comp_equiv e]
    have hcomp : (((∏ j : Fin (k + 1), A j) * g) ∘ e) =
        (fun x => ∏ m : Fin (k + 1), bitVal (ZMod 2) (x (σ m))) * (g ∘ e) := by
      funext x; simp [Finset.prod_apply, hcoord]
    rw [hcomp, hBg]
    have hle1 : gf2Weight ((fun x => ∏ m : Fin (k + 1), bitVal (ZMod 2) (x (σ m))) *
          ∏ j : Fin k, B j) ≤
        gf2Weight ((fun x => ∏ m : Fin (k + 1), bitVal (ZMod 2) (x (σ m))) * B j₀) := by
      refine gf2Weight_le_of_imp fun x hx => ?_
      simp only [Pi.mul_apply, Finset.prod_apply] at hx ⊢
      rcases zmod2_cases' (∏ m, bitVal (ZMod 2) (x (σ m))) with h0 | h1
      · rw [h0, zero_mul] at hx; exact absurd hx (by decide)
      · rw [h1, one_mul] at hx ⊢
        rcases zmod2_cases' (B j₀ x) with hb0 | hb1
        · rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hb0] at hx; exact absurd hx (by decide)
        · exact hb1
    refine hle1.trans ?_
    by_cases hdep : ∃ i₀ : ι, i₀ ∉ Set.range σ ∧ linearPart (B j₀) i₀ = 1
    · obtain ⟨i₀, hi₀_not, hi₀_one⟩ := hdep
      let eB := affineSwapEquiv (B j₀) (hB_aff j₀) i₀ hi₀_one
      rw [← gf2Weight_comp_equiv eB]
      let σFun : Fin (k + 2) → ι := Fin.snoc σ i₀
      have hσ_inj : Function.Injective σFun := by
        intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' => ?_) a <;>
          refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · simp only [σFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact (hi₀_not ⟨b', hab.symm⟩).elim
        · simp only [σFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact (hi₀_not ⟨a', hab⟩).elim
        · simp only [σFun, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (σ.injective hab)
      let σ' : Fin (k + 2) ↪ ι := ⟨σFun, hσ_inj⟩
      have hcomp2 : (((fun x => ∏ m : Fin (k + 1), bitVal (ZMod 2) (x (σ m))) * B j₀) ∘ eB) =
          fun x => ∏ m : Fin (k + 2), bitVal (ZMod 2) (x (σ' m)) := by
        funext x
        simp only [Function.comp_apply, Pi.mul_apply]
        conv_rhs => rw [Fin.prod_univ_castSucc]
        simp only [Function.Embedding.coeFn_mk, σ', σFun, Fin.snoc_castSucc, Fin.snoc_last]
        congr 1
        · refine Finset.prod_congr rfl fun m _ => ?_
          have hne : σ m ≠ i₀ := fun heq => hi₀_not ⟨m, heq⟩
          change bitVal (ZMod 2) (affineSwap (B j₀) i₀ x (σ m)) = bitVal (ZMod 2) (x (σ m))
          simp [hne]
        · exact comp_affineSwapEquiv (hB_aff j₀) hi₀_one x
      rw [hcomp2, gf2Weight_prod_coords σ']
    · have h0prod : (fun x => ∏ m : Fin (k + 1), bitVal (ZMod 2) (x (σ m))) * B j₀ = 0 := by
        funext x
        simp only [Pi.mul_apply, Pi.zero_apply]
        by_cases htr : ∀ m : Fin (k + 1), x (σ m) = true
        · have hB_eq : B j₀ x = B j₀ u₀ := by
            rw [eq_const_add_sum_linearPart (hB_aff j₀) x,
              eq_const_add_sum_linearPart (hB_aff j₀) u₀]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ Set.range σ
            · obtain ⟨m, rfl⟩ := hi
              rw [htr m, hu₀_true m]
            · have hli0 : linearPart (B j₀) i = 0 := by
                rcases zmod2_cases' (linearPart (B j₀) i) with h0 | h1
                · exact h0
                · exact (hdep ⟨i, hi, h1⟩).elim
              rw [hli0, zero_mul, zero_mul]
          rw [hB_eq, hu₀_zero, mul_zero]
        · push Not at htr
          obtain ⟨m, hm⟩ := htr
          have hmf : x (σ m) = false := Bool.eq_false_iff.mpr hm
          rw [Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hmf, bitVal_false]), zero_mul]
      rw [h0prod, gf2Weight_zero]
      positivity
  linarith

/-- If a codimension-`(k + 1)` flat `∏ m, G m` is contained in a codimension-`k` flat `∏ t, H t`,
then some `G m₀` has linear part outside the span of `linearPart (H t)` and satisfies
`(∏ t, H t) * G m₀ = ∏ m, G m`. -/
theorem flat_subset_codim_one_pick {ι : Type*} [Finite ι] [DecidableEq ι] {k : ℕ}
    {G : Fin (k + 1) → (ι → Bool) → ZMod 2} (hG : ∀ m, IsAffine (G m))
    (hG_li : LinearIndependent (ZMod 2) (fun m => linearPart (G m)))
    {H : Fin k → (ι → Bool) → ZMod 2} (hH : ∀ t, IsAffine (H t))
    (hH_li : LinearIndependent (ZMod 2) (fun t => linearPart (H t)))
    (hsub : ∀ x, (∏ m, G m) x = 1 → (∏ t, H t) x = 1) :
    ∃ m₀ : Fin (k + 1),
      LinearIndependent (ZMod 2) (Fin.snoc (fun t => linearPart (H t)) (linearPart (G m₀))) ∧
      (∏ t, H t) * G m₀ = ∏ m, G m := by
  have := Fintype.ofFinite ι
  let S : Submodule (ZMod 2) (ι → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (fun t : Fin k => linearPart (H t)))
  have hex : ∃ m₀ : Fin (k + 1), linearPart (G m₀) ∉ S := by
    by_contra hall
    push Not at hall
    have hle : Submodule.span (ZMod 2) (Set.range (fun m => linearPart (G m))) ≤ S :=
      Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact hall m)
    have hdimG : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range (fun m => linearPart (G m)))) = k + 1 := by
      rw [finrank_span_eq_card hG_li, Fintype.card_fin]
    have hdimH : Module.finrank (ZMod 2) S = k := by
      rw [finrank_span_eq_card hH_li, Fintype.card_fin]
    have hrank_le := Submodule.finrank_mono hle
    omega
  obtain ⟨m₀, hm₀⟩ := hex
  let snocH : Fin (k + 1) → ι → ZMod 2 :=
    Fin.snoc (α := fun _ => ι → ZMod 2) (fun t => linearPart (H t)) (linearPart (G m₀))
  have hli_ext : LinearIndependent (ZMod 2) snocH := by
    rw [linearIndependent_iff']
    intro s c hsum j hj
    by_cases hmem : Fin.last k ∈ s
    · have hc_last : c (Fin.last k) = 0 := by
        rcases zmod2_cases' (c (Fin.last k)) with h0 | h1
        · exact h0
        · exfalso
          apply hm₀
          rw [← Finset.add_sum_erase _ _ hmem] at hsum
          simp only [snocH, Fin.snoc_last, h1, one_smul] at hsum
          change linearPart (G m₀) + ∑ u ∈ s.erase (Fin.last k), c u • snocH u = 0 at hsum
          have heq : linearPart (G m₀) =
              ∑ u ∈ s.erase (Fin.last k), c u • snocH u := by
            have := congrArg (· + ∑ u ∈ s.erase (Fin.last k), c u • snocH u) hsum
            have hadd2 : ∀ v : ι → ZMod 2, v + v = 0 := fun v => funext fun i => zmod2_add_self' _
            simpa only [add_assoc, hadd2, add_zero, zero_add] using this
          rw [heq]
          refine Submodule.sum_mem S fun u hu => Submodule.smul_mem S _ ?_
          obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hu)
          simp only [snocH, Fin.snoc_castSucc]
          exact Submodule.subset_span ⟨t, rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem] at hsum
      simp only [snocH, Fin.snoc_last, hc_last, zero_smul, zero_add] at hsum
      by_cases hjl : j = Fin.last k
      · rwa [hjl]
      · obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
        let s' : Finset (Fin k) := Finset.univ.filter fun u => u.castSucc ∈ s.erase (Fin.last k)
        have hsum' : ∑ u ∈ s', c u.castSucc • linearPart (H u) = 0 := by
          rw [← hsum]
          refine Finset.sum_nbij (s := s') (t := s.erase (Fin.last k))
            (f := fun u => c u.castSucc • linearPart (H u))
            (g := fun x => c x • snocH x)
            Fin.castSucc
            (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun _ _ _ _ h => Fin.castSucc_injective k h)
            (fun x hx => ?_) (fun u _ => by simp only [snocH, Fin.snoc_castSucc])
          obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hx)
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩, rfl⟩
        exact (linearIndependent_iff'.mp hH_li) s' (fun u => c u.castSucc) hsum' t
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Finset.mem_erase.mpr ⟨hjl, hj⟩⟩)
    · have hjl : j ≠ Fin.last k := fun h => hmem (h ▸ hj)
      obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
      let s' : Finset (Fin k) := Finset.univ.filter fun u => u.castSucc ∈ s
      have hsum' : ∑ u ∈ s', c u.castSucc • linearPart (H u) = 0 := by
        rw [← hsum]
        refine Finset.sum_nbij (s := s') (t := s)
          (f := fun u => c u.castSucc • linearPart (H u))
          (g := fun x => c x • snocH x)
          Fin.castSucc
          (fun u hu => (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h => Fin.castSucc_injective k h)
          (fun x hx => ?_) (fun u _ => by simp only [snocH, Fin.snoc_castSucc])
        obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h => hmem (h ▸ hx))
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩, rfl⟩
      exact (linearIndependent_iff'.mp hH_li) s' (fun u => c u.castSucc) hsum' t
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hj⟩)
  refine ⟨m₀, hli_ext, ?_⟩
  let H' : Fin (k + 1) → (ι → Bool) → ZMod 2 :=
    Fin.snoc (α := fun _ => (ι → Bool) → ZMod 2) H (G m₀)
  have hflat1 : IsAffineFlatIndicator (k + 1) ((∏ t, H t) * G m₀) := by
    refine ⟨H', fun j => ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun t => ?_) j
      · simpa only [H', Fin.snoc_last] using hG m₀
      · simpa only [H', Fin.snoc_castSucc] using hH t
    · have hfn : (fun j => linearPart (H' j)) = snocH := by
        funext j; refine Fin.lastCases ?_ (fun t => ?_) j <;> simp [H', snocH]
      rwa [hfn]
    · funext x; simp [H', Fin.prod_univ_castSucc]
  have himp : ∀ x, (∏ m, G m) x = 1 → ((∏ t, H t) * G m₀) x = 1 := by
    intro x hx
    simp only [Pi.mul_apply, hsub x hx, one_mul]
    simp only [Finset.prod_apply] at hx
    rcases zmod2_cases' (G m₀ x) with h0 | h1
    · rw [Finset.prod_eq_zero (Finset.mem_univ m₀) h0] at hx; exact absurd hx (by decide)
    · exact h1
  exact (eq_of_imp_of_gf2Weight_eq himp (by
    rw [gf2Weight_of_isAffineFlatIndicator ⟨G, hG, hG_li, rfl⟩,
      gf2Weight_of_isAffineFlatIndicator hflat1])).symm

/-- If two linearly independent affine systems define the same flat (`∏ j, E₁ j = ∏ j, E₂ j`),
then every parallel translate of `E₂` is also a parallel translate of `E₁`. -/
theorem exists_translate_of_flat_eq {ι : Type*} [Finite ι] [DecidableEq ι] {k : ℕ}
    {E₁ E₂ : Fin k → (ι → Bool) → ZMod 2}
    (hE₁ : ∀ j, IsAffine (E₁ j))
    (_hli₁ : LinearIndependent (ZMod 2) (fun j => linearPart (E₁ j)))
    (hE₂ : ∀ j, IsAffine (E₂ j))
    (hli₂ : LinearIndependent (ZMod 2) (fun j => linearPart (E₂ j)))
    (heq : (∏ j, E₁ j) = ∏ j, E₂ j) (c₂ : Fin k → ZMod 2) :
    ∃ c₁ : Fin k → ZMod 2, (∏ j, (E₂ j + fun _ => c₂ j)) = ∏ j, (E₁ j + fun _ => c₁ j) := by
  have := Fintype.ofFinite ι
  obtain ⟨e₂, σ₂, he₂, hcoord₂⟩ := exists_affineEquiv_coords E₂ hE₂ hli₂
  let u₀ : ι → Bool := fun i =>
    if h : ∃ j : Fin k, σ₂ j = i then bitEquiv (1 + c₂ h.choose) else false
  let x₀ : ι → Bool := e₂ u₀
  have hE₂_x₀ : ∀ j : Fin k, E₂ j x₀ = 1 + c₂ j := by
    intro j
    rw [show x₀ = e₂ u₀ from rfl, hcoord₂ j u₀]
    have hex : ∃ j' : Fin k, σ₂ j' = σ₂ j := ⟨j, rfl⟩
    simp only [u₀, hex, ↓reduceDIte]
    have hj : hex.choose = j := σ₂.injective hex.choose_spec
    have hbv : ∀ z : ZMod 2, bitVal (ZMod 2) (bitEquiv z) = z := by decide +revert
    rw [hj, hbv]
  -- Pick `y₀` in the original flat (`E₂ j y₀ = 1` for all `j`), then translate by `t = x₀ + y₀`.
  let v₀ : ι → Bool := fun i => if ∃ j : Fin k, σ₂ j = i then true else false
  let y₀ : ι → Bool := e₂ v₀
  have hE₂_y₀ : ∀ j : Fin k, E₂ j y₀ = 1 := by
    intro j
    rw [show y₀ = e₂ v₀ from rfl, hcoord₂ j v₀]
    simp [v₀, bitVal_true]
  let t : ι → Bool := x₀ + y₀
  have haff_shift (A : (ι → Bool) → ZMod 2) (hA : IsAffine A) (x : ι → Bool) :
      A (x + t) = A x + (A x₀ + A y₀) := by
    rw [eq_const_add_sum_linearPart hA (x + t), eq_const_add_sum_linearPart hA x,
      eq_const_add_sum_linearPart hA x₀, eq_const_add_sum_linearPart hA y₀]
    have hbit (a b : Bool) : bitVal (ZMod 2) (a + b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
      cases a <;> cases b <;> decide
    have hsum : ∑ i : ι, linearPart A i * bitVal (ZMod 2) ((x + t) i) =
        ∑ i : ι, linearPart A i * bitVal (ZMod 2) (x i) +
        ∑ i : ι, linearPart A i * bitVal (ZMod 2) (x₀ i) +
        ∑ i : ι, linearPart A i * bitVal (ZMod 2) (y₀ i) := by
      simp_rw [Pi.add_apply, t, Pi.add_apply, hbit, mul_add, Finset.sum_add_distrib]
      ring
    rw [hsum]
    set c0 := A (fun _ => false)
    have hc0 : c0 + c0 = 0 := zmod2_add_self' c0
    calc c0 + (∑ i, linearPart A i * bitVal (ZMod 2) (x i) +
            ∑ i, linearPart A i * bitVal (ZMod 2) (x₀ i) +
            ∑ i, linearPart A i * bitVal (ZMod 2) (y₀ i))
        = (c0 + c0) + c0 + ∑ i, linearPart A i * bitVal (ZMod 2) (x i) +
            ∑ i, linearPart A i * bitVal (ZMod 2) (x₀ i) +
            ∑ i, linearPart A i * bitVal (ZMod 2) (y₀ i) := by rw [hc0, zero_add]; ring
      _ = _ := by ring
  refine ⟨fun j => E₁ j x₀ + E₁ j y₀, ?_⟩
  funext x
  have hE₂_shift : ∀ j, E₂ j (x + t) = E₂ j x + c₂ j := by
    intro j
    rw [haff_shift (E₂ j) (hE₂ j) x, hE₂_x₀ j, hE₂_y₀ j]
    have h11 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self' 1
    calc E₂ j x + (1 + c₂ j + 1) = E₂ j x + ((1 + 1) + c₂ j) := by ring
      _ = E₂ j x + c₂ j := by rw [h11, zero_add]
  have hE₁_shift : ∀ j, E₁ j (x + t) = E₁ j x + (E₁ j x₀ + E₁ j y₀) :=
    fun j => haff_shift (E₁ j) (hE₁ j) x
  have hxt := congrFun heq (x + t)
  simp only [Finset.prod_apply, hE₁_shift, hE₂_shift] at hxt ⊢
  exact hxt.symm

end Papers.toc_v009a027
