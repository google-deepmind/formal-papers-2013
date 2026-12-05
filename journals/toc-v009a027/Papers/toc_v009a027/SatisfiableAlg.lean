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

public import Papers.toc_v009a027.AffineElim
public import Papers.toc_v009a027.DensityBound
public import Papers.toc_v009a027.ViolaPRG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Polynomial-Time Algorithm for Satisfiable `MAX-d-EQ` (Theorem 4.1)

This module combines the Section 4.1 affine elimination (`AffineElim`), the Theorem 2.2
satisfaction density bound (`DensityBound`), and Viola's polynomial-time pseudorandom generator
for low-degree $\mathrm{GF}[2]$ polynomials (`ViolaPRG`) to prove Theorem 4.1 of Johan Håstad's
paper *"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"*
(`doi:10.4086/toc.2013.v009a027`), together with the factored-degree extension used in
Theorem 5.3.

## Main definitions

* `Papers.toc_v009a027.maskToTrueVars`: converts a bit-mask over `vars` into a list of true
  variable indices.
* `Papers.toc_v009a027.bestMaskFor`: deterministic scan selecting a PRG mask maximizing the
  number of satisfied residual equations.
* `Papers.toc_v009a027.satPolySolver`: deterministic polynomial-time algorithm for Theorem 4.1
  (and Theorem 5.3).

## Main results

* `Papers.toc_v009a027.computableInPolyTime_backSubst`: `backSubst` runs in polynomial time.
* `Papers.toc_v009a027.elimAffineLoop_factored_lowDegree`: affine elimination strips all affine
  factors from every satisfiable equation, lowering its residual degree to `d - r`.
* `Papers.toc_v009a027.computableInPolyTime_satPolySolver`: `satPolySolver d` runs in
  polynomial time for every fixed degree `d`.
* `Papers.toc_v009a027.satPolySolver_countSat_ge_of_factored`: factored-degree guarantee
  (satisfies at least `(2^(1 - (d - r)) - 2^(1 - 2(d - r))) * m` equations when `r < d`, and all
  `m` equations when `r = d`).
* `Papers.toc_v009a027.theorem_4_1`: Theorem 4.1 — deterministic polynomial-time algorithm
  satisfying at least `(2^(1 - d) - 2^(1 - 2d)) * m` equations of any satisfiable degree-`≤ d`
  system ($d \ge 1$).
-/

public section

namespace Papers.toc_v009a027

open Finset Cslib Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Part 1: Polynomial-time evaluation and back-substitution -/

/-- Evaluating `PolyEq.eval (fun v => decide (v ∈ tv)) p` is polynomial-time. -/
theorem computableInPolyTime_polyEq_eval_mem :
    ComputableInPolyTime (fun q : List ℕ × PolyEq => PolyEq.eval (fun v => decide (v ∈ q.1)) q.2)
      (encPair (encList encNat) encPolyEq) encBool := by
  have hfold_eq : ∀ (tv : List ℕ) (p : PolyEq),
      PolyEq.eval (fun v => decide (v ∈ tv)) p =
        p.foldl (fun acc m => acc ^^ Monomial.eval (fun v => decide (v ∈ tv)) m) false := by
    intro tv p
    have hgen : ∀ (p : PolyEq) (init : Bool),
        p.foldl (fun acc m => acc ^^ Monomial.eval (fun v => decide (v ∈ tv)) m) init =
          (init ^^ PolyEq.eval (fun v => decide (v ∈ tv)) p) := by
      intro p
      induction p with
      | nil => intro init; simp
      | cons m ms ih =>
        intro init
        simp only [List.foldl_cons, PolyEq.eval_cons, ih, Bool.xor_assoc]
    simpa using (hgen p false).symm
  have hstep : ComputableInPolyTime
      (fun r : (List ℕ × Bool) × Monomial =>
        r.1.2 ^^ Monomial.eval (fun v => decide (v ∈ r.1.1)) r.2)
      (encPair (encPair (encList encNat) encBool) (encList encNat)) encBool := by
    let encR := encPair (encPair (encList encNat) encBool) (encList encNat)
    have htv : ComputableInPolyTime (fun r : (List ℕ × Bool) × Monomial => r.1.1)
        encR (encList encNat) :=
      ((fst (encList encNat) encBool).comp
        (fst (encPair (encList encNat) encBool) (encList encNat))).of_enc_eq fun _ => rfl
    have hacc : ComputableInPolyTime (fun r : (List ℕ × Bool) × Monomial => r.1.2)
        encR encBool :=
      ((snd (encList encNat) encBool).comp
        (fst (encPair (encList encNat) encBool) (encList encNat))).of_enc_eq fun _ => rfl
    have hm : ComputableInPolyTime (fun r : (List ℕ × Bool) × Monomial => r.2)
        encR (encList encNat) :=
      snd (encPair (encList encNat) encBool) (encList encNat)
    have hmon : ComputableInPolyTime
        (fun r : (List ℕ × Bool) × Monomial => Monomial.eval (fun v => decide (v ∈ r.1.1)) r.2)
        encR encBool := by
      refine allWithInput (test := fun r u => decide (u ∈ r.1.1)) hm ?_
      have h := anyWithInput (test := fun q w => decide (w = q.2))
        (htv.comp (fst encR encNat))
        (decide_eq' (snd (encPair encR encNat) encNat)
          ((snd encR encNat).comp (fst (encPair encR encNat) encNat)))
      exact h.of_enc_eq fun q => by
        congr 1
        have hiff : (q.2 ∈ q.1.1.1) ↔ (q.1.1.1.any fun w => decide (w = q.2)) = true := by
          simp only [List.any_eq_true, decide_eq_true_eq]
          exact ⟨fun h => ⟨q.2, h, rfl⟩, fun ⟨w, hw, heq⟩ => heq ▸ hw⟩
        by_cases hm : q.2 ∈ q.1.1.1
        · simp [hm, hiff.mp hm]
        · simp [hm, Bool.eq_false_iff.mpr (mt hiff.mpr hm)]
    have hxor : ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
        (encPair encBool encBool) encBool := .of_finite _
    exact (hxor.comp (hacc.prod hmon)).of_enc_eq fun _ => rfl
  have hfold := foldlWith (par := Prod.fst) (list := Prod.snd) (init := fun _ => false)
    (step := fun tv acc m => acc ^^ Monomial.eval (fun v => decide (v ∈ tv)) m)
    (fst (encList encNat) (encList (encList encNat)))
    (snd (encList encNat) (encList (encList encNat))) (const false) hstep
    (B := fun _ => 1) (PolyBounded.const 1) (fun _ _ _ => by simp)
  exact hfold.of_enc_eq fun q => by rw [hfold_eq]

/-- Back-substitution `backSubst` runs in polynomial time. -/
theorem computableInPolyTime_backSubst :
    ComputableInPolyTime (fun p : List (ℕ × PolyEq) × List ℕ => backSubst p.1 p.2)
      (encPair (encList (encPair encNat encPolyEq)) (encList encNat)) (encList encNat) := by
  simp_rw [backSubst_eq_foldl]
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := .of_finite _
  have hstep : ComputableInPolyTime
      (fun q : List ℕ × (ℕ × PolyEq) =>
        if PolyEq.eval (fun v => decide (v ∈ q.1)) q.2.2 then q.2.1 :: q.1
        else q.1.filter fun u => decide (u ≠ q.2.1))
      (encPair (encList encNat) (encPair encNat encPolyEq)) (encList encNat) := by
    let encQ := encPair (encList encNat) (encPair encNat encPolyEq)
    have htv := fst (encList encNat) (encPair encNat encPolyEq)
    have hv : ComputableInPolyTime (fun q : List ℕ × (ℕ × PolyEq) => q.2.1) encQ encNat :=
      ((fst encNat encPolyEq).comp
        (snd (encList encNat) (encPair encNat encPolyEq))).of_enc_eq fun _ => rfl
    have hrhs : ComputableInPolyTime (fun q : List ℕ × (ℕ × PolyEq) => q.2.2) encQ encPolyEq :=
      ((snd encNat encPolyEq).comp
        (snd (encList encNat) (encPair encNat encPolyEq))).of_enc_eq fun _ => rfl
    have hcond := (computableInPolyTime_polyEq_eval_mem.comp (htv.prod hrhs)).of_enc_eq fun _ => rfl
    have htrue := cons' hv htv
    have hfalse := filterWithInput (test := fun q u => decide (u ≠ q.2.1)) htv
      ((hnot.comp (decide_eq' (snd encQ encNat) (hv.comp (fst encQ encNat)))).of_enc_eq
        fun _ => by simp)
    exact ite hcond htrue hfalse
  have hlen_filter : ∀ (l : List ℕ) (p : ℕ → Bool),
      (encList encNat (l.filter p)).length ≤ (encList encNat l).length := by
    intro l p
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, encList_cons]
      split_ifs <;> simp only [encList_cons, List.length_append] <;> omega
  let encPr := encPair encNat encPolyEq
  let encIn := encPair (encList encPr) (encList encNat)
  have hstep' : ComputableInPolyTime
      (fun r : (Bool × List ℕ) × (ℕ × PolyEq) =>
        if PolyEq.eval (fun v => decide (v ∈ r.1.2)) r.2.2 then r.2.1 :: r.1.2
        else r.1.2.filter fun u => decide (u ≠ r.2.1))
      (encPair (encPair encBool (encList encNat)) encPr) (encList encNat) :=
    (hstep.comp (((snd encBool (encList encNat)).comp
      (fst (encPair encBool (encList encNat)) encPr)).prod
        (snd (encPair encBool (encList encNat)) encPr))).of_enc_eq fun _ => rfl
  refine (foldlWith_of_bounded_growth (par := fun _ => false) (list := Prod.fst) (init := Prod.snd)
    (step := fun (_ : Bool) tv pair =>
      if PolyEq.eval (fun v => decide (v ∈ tv)) pair.2 then pair.1 :: tv
      else tv.filter fun u => decide (u ≠ pair.1))
    (const false) (fst (encList encPr) (encList encNat)) (snd (encList encPr) (encList encNat))
    hstep'
    (growth := fun q => 2 * (encList encPr q.1).length + 2)
    (((PolyBounded.const 2).mul
      ((fst (encList encPr) (encList encNat)).polyBounded_length)).add (.const 2)) ?_)
  intro q tv pair hpair
  split_ifs
  · simp only [encList_cons, List.length_append, length_frame]
    have h1 : (encNat pair.1).length ≤ (encPr pair).length := by
      simp only [encPr, encPair_apply, List.length_append, length_frame]; omega
    have h2 : (encPr pair).length ≤ (encList encPr q.1).length :=
      length_elem_le_encList encPr hpair
    omega
  · exact (hlen_filter tv _).trans (Nat.le_add_right _ _)

/-! ### Part 2: Low-degree transfers and factored-degree preservation (Theorem 5.3) -/

/-- Transfer `lowDegree (ZMod 2) ι d` to `lowDegree Bool ι d` via `bitEquiv`. -/
theorem mem_lowDegree_bool_of_zmod2 {ι : Type*} {d : ℕ} {f : (ι → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) ι d) :
    (fun x => bitEquiv (f x)) ∈ lowDegree Bool ι d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    have heq : (fun x => bitEquiv (monomial (ZMod 2) S x)) = monomial Bool S := by
      funext x
      simp only [monomial_apply]
      split_ifs <;> rfl
    rw [heq]
    exact monomial_mem_lowDegree hS
  · have heq : (fun x : ι → Bool => bitEquiv ((0 : (ι → Bool) → ZMod 2) x)) = 0 := rfl
    rw [heq]; exact Submodule.zero_mem _
  · intro g₁ g₂ _ _ hg₁ hg₂
    have hadd : ∀ a b : ZMod 2, bitEquiv (a + b) = bitEquiv a + bitEquiv b := by decide
    have heq : (fun x => bitEquiv ((g₁ + g₂) x)) =
        (fun x => bitEquiv (g₁ x)) + (fun x => bitEquiv (g₂ x)) := by
      funext x; exact hadd (g₁ x) (g₂ x)
    rw [heq]; exact Submodule.add_mem _ hg₁ hg₂
  · intro c g _ hg
    have hmul : ∀ a b : ZMod 2, bitEquiv (a * b) = bitEquiv a * bitEquiv b := by decide
    have heq : (fun x => bitEquiv ((c • g) x)) = bitEquiv c • (fun x => bitEquiv (g x)) := by
      funext x; exact hmul c (g x)
    rw [heq]; exact Submodule.smul_mem _ _ hg

/-- Transfer `lowDegree Bool ι d` to `lowDegree (ZMod 2) ι d` via `bitVal (ZMod 2)`. -/
theorem mem_lowDegree_zmod2_of_bool {ι : Type*} {d : ℕ} {f : (ι → Bool) → Bool}
    (hf : f ∈ lowDegree Bool ι d) :
    (fun x => bitVal (ZMod 2) (f x)) ∈ lowDegree (ZMod 2) ι d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    have heq : (fun x => bitVal (ZMod 2) (monomial Bool S x)) = monomial (ZMod 2) S := by
      funext x; simp only [monomial_apply]; split_ifs <;> rfl
    rw [heq]; exact monomial_mem_lowDegree hS
  · have heq : (fun x : ι → Bool => bitVal (ZMod 2) ((0 : (ι → Bool) → Bool) x)) = 0 := rfl
    rw [heq]; exact Submodule.zero_mem _
  · intro g₁ g₂ _ _ hg₁ hg₂
    have heq : (fun x => bitVal (ZMod 2) ((g₁ + g₂) x)) =
        (fun x => bitVal (ZMod 2) (g₁ x)) + (fun x => bitVal (ZMod 2) (g₂ x)) := by
      funext x; simp only [Pi.add_apply]; cases g₁ x <;> cases g₂ x <;> decide
    rw [heq]; exact Submodule.add_mem _ hg₁ hg₂
  · intro c g _ hg
    have heq : (fun x => bitVal (ZMod 2) ((c • g) x)) =
        bitVal (ZMod 2) c • (fun x => bitVal (ZMod 2) (g x)) := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul]; cases c <;> cases g x <;> decide
    rw [heq]; exact Submodule.smul_mem _ _ hg

/-- The `ZMod 2`-valued function induced by a degree-`≤ d` polynomial equation `p` over a
duplicate-free variable list `vars` lies in `lowDegree (ZMod 2) (Fin vars.length) d`. -/
theorem eval_polyEq_mem_lowDegree_zmod2 {vars : List ℕ} (hnd : vars.Nodup) {d : ℕ} {p : PolyEq}
    (hdeg : p.HasDegreeLe d) (hvars : ∀ m ∈ p, ∀ u ∈ m, u ∈ vars) :
    (fun x : Fin vars.length → Bool =>
      bitVal (ZMod 2) (PolyEq.eval (fun v =>
        if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false) p)) ∈
      lowDegree (ZMod 2) (Fin vars.length) d := by
  induction p with
  | nil =>
    have heq : (fun x : Fin vars.length → Bool =>
        bitVal (ZMod 2) (PolyEq.eval (fun v =>
          if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false) [])) =
        0 := rfl
    rw [heq]; exact Submodule.zero_mem _
  | cons m ms ih =>
    have hm_deg : m.length ≤ d := hdeg m List.mem_cons_self
    have hm_vars : ∀ u ∈ m, u ∈ vars := hvars m List.mem_cons_self
    have hms := ih (fun m' hm' => hdeg m' (List.mem_cons_of_mem m hm'))
      (fun m' hm' => hvars m' (List.mem_cons_of_mem m hm'))
    have hsplit : (fun x : Fin vars.length → Bool =>
        bitVal (ZMod 2) (PolyEq.eval (fun v =>
          if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false)
          (m :: ms))) =
        (fun x => bitVal (ZMod 2) (Monomial.eval (fun v =>
          if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false) m)) +
        (fun x => bitVal (ZMod 2) (PolyEq.eval (fun v =>
          if h : v ∈ vars then x ⟨vars.idxOf v,
            List.idxOf_lt_length_iff.mpr h⟩ else false) ms)) := by
      funext x; simp only [PolyEq.eval_cons, Pi.add_apply]
      cases Monomial.eval _ m <;> cases PolyEq.eval _ ms <;> decide
    rw [hsplit]
    refine Submodule.add_mem _ ?_ hms
    let S : Finset (Fin vars.length) := Finset.univ.filter fun j => vars[j.1]'j.2 ∈ m
    have hS_card : #S ≤ d := by
      have hsub : S.image (fun j : Fin vars.length => vars[j.1]'j.2) ⊆ m.toFinset := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2
      have hinj : Function.Injective (fun j : Fin vars.length => vars[j.1]'j.2) :=
        fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
      calc #S = #(S.image fun j : Fin vars.length => vars[j.1]'j.2) :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ #m.toFinset := Finset.card_le_card hsub
        _ ≤ m.length := List.toFinset_card_le m
        _ ≤ d := hm_deg
    have hmon_eq : (fun x : Fin vars.length → Bool =>
        bitVal (ZMod 2) (Monomial.eval (fun v =>
          if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false) m)) =
        monomial (ZMod 2) S := by
      funext x
      rw [monomial_apply]
      have hiff : Monomial.eval (fun v =>
          if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false) m =
            true ↔
          ∀ j ∈ S, x j = true := by
        simp only [Monomial.eval_eq_all, List.all_eq_true, S, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro h j hj
          have hmem : vars[j.1]'j.2 ∈ vars := List.getElem_mem j.2
          have h1 := h (vars[j.1]'j.2) hj
          simpa [hmem, List.Nodup.idxOf_getElem hnd j.1 j.2] using h1
        · intro h v hv
          have hmem : v ∈ vars := hm_vars v hv
          simp only [hmem, ↓reduceDIte]
          exact h ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr hmem⟩ (by simpa using hv)
      split_ifs with h
      · rw [hiff.mpr h]; rfl
      · rw [Bool.eq_false_iff.mpr (fun ht => h (hiff.mp ht))]; rfl
    rw [hmon_eq]
    exact monomial_mem_lowDegree hS_card

/-- The Boolean function induced by evaluating a degree-`≤ 1` polynomial `rhs` over `vars` is
affine on `Fin vars.length → Bool`. -/
theorem isAffine_eval_of_hasDegreeLe_one {vars : List ℕ} {rhs : PolyEq}
    (hdeg : rhs.HasDegreeLe 1) (hvars : ∀ m ∈ rhs, ∀ u ∈ m, u ∈ vars) :
    IsAffine (fun x : Fin vars.length → Bool =>
      bitVal (ZMod 2) (PolyEq.eval (fun v =>
        if h : v ∈ vars then x ⟨vars.idxOf v,
          List.idxOf_lt_length_iff.mpr h⟩ else false) rhs)) := by
  induction rhs with
  | nil =>
    simpa [bitVal_false] using isAffine_const (ι := Fin vars.length) (0 : ZMod 2)
  | cons m ms ih =>
    have hm_deg : m.length ≤ 1 := hdeg m List.mem_cons_self
    have hm_vars : ∀ u ∈ m, u ∈ vars := hvars m List.mem_cons_self
    have hms_aff := ih (fun m' hm' => hdeg m' (List.mem_cons_of_mem m hm'))
      (fun m' hm' => hvars m' (List.mem_cons_of_mem m hm'))
    have hsplit : (fun x : Fin vars.length → Bool =>
        bitVal (ZMod 2) (PolyEq.eval (fun v =>
          if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false)
          (m :: ms))) =
        (fun x => bitVal (ZMod 2) (Monomial.eval (fun v =>
          if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false) m)) +
        (fun x => bitVal (ZMod 2) (PolyEq.eval (fun v =>
          if h : v ∈ vars then x ⟨vars.idxOf v,
            List.idxOf_lt_length_iff.mpr h⟩ else false) ms)) := by
      funext x; simp only [PolyEq.eval_cons, Pi.add_apply]
      cases Monomial.eval _ m <;> cases PolyEq.eval _ ms <;> decide
    rw [hsplit]
    refine isAffine_add ?_ hms_aff
    cases m with
    | nil =>
      simpa [Monomial.eval_nil, bitVal_true] using isAffine_const (ι :=
        Fin vars.length) (1 : ZMod 2)
    | cons u us =>
      cases us with
      | nil =>
        have hu : u ∈ vars := hm_vars u List.mem_cons_self
        simpa [Monomial.eval_cons, Monomial.eval_nil, hu] using
          isAffine_coord (ι := Fin vars.length) ⟨vars.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩
      | cons _ _ => simp at hm_deg

/-- **Factored-degree preservation for Theorem 5.3**: if `F` is a degree-`≤ d` system and
equation `i < F.length` factors on `sysVars F` as `(∏ j : Fin r, A j) * Q` with each `A j`
affine and `Q ∈ lowDegree (d - r)`, then after `elimAffineLoop F` (assuming the residual
polynomial `s.curr[i]` is nonzero, e.g. when `F` is satisfiable), the residual polynomial has
degree `≤ d - r` (`lowDegree (ZMod 2) (Fin s.remVars.length) (d - r)`) and `NoAffineFactor`. -/
theorem elimAffineLoop_factored_lowDegree {d r : ℕ} {F : PolySystem} (hdeg : F.HasDegreeLe d)
    (i : ℕ) (hi : i < F.length)
    (A : Fin r → (Fin (sysVars F).length → Bool) → ZMod 2)
    (Q : (Fin (sysVars F).length → Bool) → ZMod 2)
    (hA : ∀ j, IsAffine (A j))
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin (sysVars F).length) (d - r))
    (hfac : (fun x : Fin (sysVars F).length → Bool =>
      bitVal (ZMod 2) (PolyEq.eval (fun v =>
        if h : v ∈ sysVars F then x ⟨(sysVars F).idxOf v, List.idxOf_lt_length_iff.mpr h⟩
        else false) (F[i]'hi))) = (∏ j : Fin r, A j) * Q)
    (hne : (fun x : Fin (elimAffineLoop F).remVars.length → Bool =>
      bitVal (ZMod 2) (PolyEq.eval (fun v =>
        if h : v ∈ (elimAffineLoop F).remVars then
          x ⟨(elimAffineLoop F).remVars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩
        else false) ((elimAffineLoop F).curr[i]'(by
          have := (elimAffineLoop_spec hdeg).2.1; omega)))) ≠ 0) :
    (fun x : Fin (elimAffineLoop F).remVars.length → Bool =>
      bitVal (ZMod 2) (PolyEq.eval (fun v =>
        if h : v ∈ (elimAffineLoop F).remVars then
          x ⟨(elimAffineLoop F).remVars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩
        else false) ((elimAffineLoop F).curr[i]'(by
          have := (elimAffineLoop_spec hdeg).2.1; omega)))) ∈
      lowDegree (ZMod 2) (Fin (elimAffineLoop F).remVars.length) (d - r) ∧
    NoAffineFactor (fun x : Fin (elimAffineLoop F).remVars.length → Bool =>
      bitVal (ZMod 2) (PolyEq.eval (fun v =>
        if h : v ∈ (elimAffineLoop F).remVars then
          x ⟨(elimAffineLoop F).remVars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩
        else false) ((elimAffineLoop F).curr[i]'(by
          have := (elimAffineLoop_spec hdeg).2.1; omega)))) := by
  have hinv := elimStep_iterate_inv hdeg (sysVars F).length
  change ElimInv d F (sysVars F).length (elimAffineLoop F) at hinv
  obtain ⟨hsub, _, hcurr_len, hcurr, hsubsts, _, _, hback⟩ := hinv
  have hspec := elimAffineLoop_spec hdeg
  set s := elimAffineLoop F
  have hnd_rem : s.remVars.Nodup := hspec.1
  let f_q : (Fin s.remVars.length → Bool) → ZMod 2 := fun x =>
    bitVal (ZMod 2) (PolyEq.eval (fun v =>
      if h : v ∈ s.remVars then x ⟨s.remVars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩
      else false) (s.curr[i]'(by omega)))
  have hno_q : NoAffineFactor f_q := by
    have hnone_all : findImpliedAffine s.remVars s.curr = none := hspec.2.2.2.1
    have hnone_i : findImpliedForPoly s.remVars (s.curr[i]'(by omega)) = none := by
      rw [findImpliedAffine_eq] at hnone_all
      cases hf : s.curr.find? (fun p => (findImpliedForPoly s.remVars p).isSome) with
      | none =>
        have hfalse := List.find?_eq_none.mp hf (s.curr[i]'(by omega)) (List.getElem_mem _)
        cases hq : findImpliedForPoly s.remVars (s.curr[i]'(by omega)) with
        | none => rfl
        | some _ => simp [hq] at hfalse
      | some p =>
        have hsome := List.find?_some hf
        simp only [hf, Option.bind_some] at hnone_all
        simp [hnone_all] at hsome
    exact findImpliedForPoly_complete hnd_rem (hcurr _ (List.getElem_mem _)).1 hnone_i
  let toTrueVars (x : Fin s.remVars.length → Bool) : List ℕ :=
    s.remVars.filter fun v =>
      if h : v ∈ s.remVars then x ⟨s.remVars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false
  let Φ (x : Fin s.remVars.length → Bool) : Fin (sysVars F).length → Bool :=
    fun j => decide ((sysVars F)[j.1]'j.2 ∈ backSubst s.substs (toTrueVars x))
  have hΦ_aff : IsAffineMap Φ := by
    have hstep_aff : ∀ (l : List (ℕ × PolyEq)),
        (∀ pr ∈ l, pr.1 ∈ sysVars F ∧ pr.2.HasDegreeLe 1 ∧
          (∀ m ∈ pr.2, ∀ u ∈ m, u ∈ sysVars F)) →
        ∀ (Ψ : (Fin s.remVars.length → Bool) → List ℕ),
        IsAffineMap (fun x (j : Fin (sysVars F).length) => decide ((sysVars F)[j.1]'j.2 ∈ Ψ x)) →
        IsAffineMap (fun x (j : Fin (sysVars F).length) =>
          decide ((sysVars F)[j.1]'j.2 ∈ backSubst l (Ψ x))) := by
      intro l
      induction l with
      | nil => intro _ Ψ hΨ; exact hΨ
      | cons pr ps ih =>
        intro hpr Ψ hΨ
        simp only [backSubst_eq_foldl, List.foldl_cons]
        refine ih (fun q hq => hpr q (List.mem_cons_of_mem pr hq)) _ ?_
        obtain ⟨hv_mem, hrhs_deg, hrhs_vars⟩ := hpr pr List.mem_cons_self
        intro j
        by_cases hj : (sysVars F)[j.1]'j.2 = pr.1
        · have heq : (fun x => bitVal (ZMod 2) (decide ((sysVars F)[j.1]'j.2 ∈
              if PolyEq.eval (fun v => decide (v ∈ Ψ x)) pr.2 then pr.1 :: Ψ x
              else (Ψ x).filter fun u => decide (u ≠ pr.1)))) =
              fun x => bitVal (ZMod 2) (PolyEq.eval (fun v =>
                if h : v ∈ sysVars F then
                  decide ((sysVars F)[(sysVars F).idxOf v]'(List.idxOf_lt_length_iff.mpr h) ∈ Ψ x)
                else false) pr.2) := by
            funext x
            have heval_eq : PolyEq.eval (fun v => decide (v ∈ Ψ x)) pr.2 =
                PolyEq.eval (fun v =>
                  if h : v ∈ sysVars F then
                    decide ((sysVars F)[(sysVars F).idxOf v]'(List.idxOf_lt_length_iff.mpr h) ∈ Ψ x)
                  else false) pr.2 :=
              PolyEq.eval_congr fun m hm u hu => by
                have hu_v : u ∈ sysVars F := hrhs_vars m hm u hu
                simp [hu_v]
            rw [hj, ← heval_eq]
            cases PolyEq.eval (fun v => decide (v ∈ Ψ x)) pr.2 <;> simp
          rw [heq]
          exact comp_mem_lowDegree_of_isAffineMap
            (isAffine_eval_of_hasDegreeLe_one hrhs_deg hrhs_vars) hΨ
        · have heq : (fun x => bitVal (ZMod 2) (decide ((sysVars F)[j.1]'j.2 ∈
              if PolyEq.eval (fun v => decide (v ∈ Ψ x)) pr.2 then pr.1 :: Ψ x
              else (Ψ x).filter fun u => decide (u ≠ pr.1)))) =
              fun x => bitVal (ZMod 2) (decide ((sysVars F)[j.1]'j.2 ∈ Ψ x)) := by
            funext x
            cases PolyEq.eval (fun v => decide (v ∈ Ψ x)) pr.2 <;> simp [hj]
          rw [heq]
          exact hΨ j
    refine hstep_aff s.substs (fun pr hpr => ⟨(hsubsts pr hpr).1, (hsubsts pr hpr).2.1,
      (hsubsts pr hpr).2.2.2⟩) toTrueVars ?_
    intro j
    by_cases hj : (sysVars F)[j.1]'j.2 ∈ s.remVars
    · have heq : (fun x : Fin s.remVars.length → Bool =>
          bitVal (ZMod 2) (decide ((sysVars F)[j.1]'j.2 ∈ toTrueVars x))) =
          fun x => bitVal (ZMod 2) (x ⟨s.remVars.idxOf ((sysVars F)[j.1]'j.2),
            List.idxOf_lt_length_iff.mpr hj⟩) := by
        funext x; simp [toTrueVars, hj]
      rw [heq]; exact isAffine_coord _
    · have heq : (fun x : Fin s.remVars.length → Bool =>
          bitVal (ZMod 2) (decide ((sysVars F)[j.1]'j.2 ∈ toTrueVars x))) = fun _ => 0 := by
        funext x; simp [toTrueVars, hj, bitVal_false]
      rw [heq]; exact isAffine_const 0
  have hfq_eq : f_q = (∏ j : Fin r, (A j ∘ Φ)) * (Q ∘ Φ) := by
    funext x
    have h1 := hback (toTrueVars x) i hi (by omega)
    have h2 : PolyEq.eval (fun v => decide (v ∈ toTrueVars x)) (s.curr[i]'(by omega)) =
        PolyEq.eval (fun v =>
          if h : v ∈ s.remVars then x ⟨s.remVars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩
          else false) (s.curr[i]'(by omega)) :=
      PolyEq.eval_congr fun m hm v hv => by
        have hv_rem : v ∈ s.remVars := ((hcurr _ (List.getElem_mem _)).1.2 m hm).subset hv
        simp [toTrueVars, hv_rem]
    have h3 : PolyEq.eval (fun v => decide (v ∈ backSubst s.substs (toTrueVars x))) (F[i]'hi) =
        PolyEq.eval (fun v =>
          if h : v ∈ sysVars F then Φ x ⟨(sysVars F).idxOf v, List.idxOf_lt_length_iff.mpr h⟩
          else false) (F[i]'hi) :=
      PolyEq.eval_congr fun m hm v hv => by
        have hv_all : v ∈ sysVars F := mem_sysVars_of_mem (List.getElem_mem hi) hm hv
        simp [Φ, hv_all]
    have hfac_at := congrFun hfac (Φ x)
    simp only [f_q, ← h2, ← h1, h3]
    rw [hfac_at]
    simp [Finset.prod_apply]
  have hAj_one : ∀ j : Fin r, A j ∘ Φ = 1 := by
    intro j
    have haff_j : IsAffine (A j ∘ Φ) := comp_mem_lowDegree_of_isAffineMap (hA j) hΦ_aff
    have himp_j : ∀ x, f_q x = 1 → (A j ∘ Φ) x = 1 := by
      intro x hx
      rw [hfq_eq] at hx
      simp only [Pi.mul_apply, Finset.prod_apply] at hx
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) ((A j ∘ Φ) x) with h0 | h1
      · rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul] at hx
        exact absurd hx (by decide)
      · exact h1
    have hlin0 : linearPart (A j ∘ Φ) = 0 := by
      by_contra hnc
      exact hno_q ⟨A j ∘ Φ, ⟨haff_j, hnc⟩, himp_j⟩
    have hconst := eq_const_of_linearPart_eq_zero haff_j hlin0
    obtain ⟨x₀, hx₀⟩ : ∃ x, f_q x = 1 := by
      by_contra h; push Not at h
      exact hne (funext fun x =>
        ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f_q x)).resolve_right (h x))
    have hc1 : (A j ∘ Φ) (fun _ => false) = 1 := by
      have := himp_j x₀ hx₀
      rwa [hconst] at this
    funext x; rw [hconst, hc1]; rfl
  have hfq_Q : f_q = Q ∘ Φ := by rw [hfq_eq]; simp [hAj_one]
  change f_q ∈ lowDegree (ZMod 2) (Fin s.remVars.length) (d - r) ∧ NoAffineFactor f_q
  exact ⟨hfq_Q ▸ comp_mem_lowDegree_of_isAffineMap hQ hΦ_aff, hno_q⟩

/-! ### Part 3: PRG scan and `satPolySolver` (Theorem 4.1) -/

/-- Convert a Boolean mask aligned with `vars` into the list of variables assigned `true`. -/
@[expose] def maskToTrueVars (vars : List ℕ) (mask : List Bool) : List ℕ :=
  ((vars.zip mask).filter fun p => p.2).map Prod.fst

/-- Count equations in `F` satisfied by the assignment setting variables in `tv` to `true`. -/
@[expose] def countSatList (tv : List ℕ) (F : PolySystem) : ℕ :=
  F.countP fun p => PolyEq.eval (fun v => decide (v ∈ tv)) p

/-- Deterministically select a mask in `masks` maximizing
`countSatList (maskToTrueVars vars m) F`. -/
@[expose] def bestMaskFor (vars : List ℕ) (F : PolySystem) (masks : List (List Bool)) : List Bool :=
  (masks.foldl (fun best m =>
    let score := countSatList (maskToTrueVars vars m) F
    if best.2 < score then (m, score) else best) ([], countSatList [] F)).1

/-- Deterministic polynomial-time algorithm for satisfiable `MAX-d-EQ` (Theorem 4.1 / Section 4.1):
eliminates all implied affine conditions, searches Viola's polynomial-size degree-`d` PRG sample
space for the best residual assignment, and back-substitutes to obtain a full assignment. -/
@[expose] def satPolySolver (d : ℕ) (F : PolySystem) : List ℕ :=
  let s := elimAffineLoopD d F
  let n := s.remVars.length
  let m := s.curr.length
  let k := (2 * 2 ^ (2 * d) * max 1 m) ^ (2 ^ (d - 1)) + 1
  let masks := violaMasks d n k
  let best := bestMaskFor s.remVars s.curr masks
  backSubst s.substs (maskToTrueVars s.remVars best)

private theorem mem_maskToTrueVars_iff {vars : List ℕ} (hnd : vars.Nodup) {mask : List Bool}
    (hlen : mask.length = vars.length) {v : ℕ} (hv : v ∈ vars) :
    decide (v ∈ maskToTrueVars vars mask) =
      ofList vars.length mask ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ := by
  have hmem_iff : v ∈ maskToTrueVars vars mask ↔
      mask[vars.idxOf v]'(by rw [hlen]; exact List.idxOf_lt_length_iff.mpr hv) = true := by
    simp only [maskToTrueVars, List.mem_map, List.mem_filter, Prod.exists]
    constructor
    · rintro ⟨w, b, ⟨hzip, hb⟩, hw⟩
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hzip
      simp only [List.length_zip, hlen, min_self] at hi
      simp only [List.getElem_zip, Prod.mk.injEq] at hget
      have hi_eq : i = vars.idxOf v := by
        rw [← hw, ← hget.1, List.Nodup.idxOf_getElem hnd i hi]
      subst hi_eq
      simpa [hb] using hget.2.symm
    · intro hm
      refine ⟨v, true, ⟨?_, rfl⟩, rfl⟩
      refine List.mem_iff_getElem.mpr ⟨vars.idxOf v,
        by simp [hlen, List.idxOf_lt_length_iff.mpr hv], ?_⟩
      simp [List.getElem_zip, List.getElem_idxOf, hm]
  have hof : ofList vars.length mask ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ =
      mask[vars.idxOf v]'(by rw [hlen]; exact List.idxOf_lt_length_iff.mpr hv) := by
    change mask.getD (vars.idxOf v) false = _
    simp [List.getD_eq_getElem?_getD, hlen, List.idxOf_lt_length_iff.mpr hv]
  rw [hof]
  cases h : mask[vars.idxOf v]'(by rw [hlen]; exact List.idxOf_lt_length_iff.mpr hv)
  · simp [hmem_iff, h]
  · simp [hmem_iff, h]

private theorem countSatList_bestMaskFor_ge (vars : List ℕ) (F : PolySystem)
    (masks : List (List Bool)) :
    ∀ m ∈ masks,
      countSatList (maskToTrueVars vars m) F ≤
        countSatList (maskToTrueVars vars (bestMaskFor vars F masks)) F := by
  have hinv : ∀ (l : List (List Bool)) (acc : List Bool × ℕ),
      acc.2 = countSatList (maskToTrueVars vars acc.1) F →
      let out := l.foldl (fun best m =>
        let score := countSatList (maskToTrueVars vars m) F
        if best.2 < score then (m, score) else best) acc
      out.2 = countSatList (maskToTrueVars vars out.1) F ∧
      acc.2 ≤ out.2 ∧
      ∀ m ∈ l, countSatList (maskToTrueVars vars m) F ≤ out.2 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact ⟨hacc, le_rfl, fun _ h => by simp at h⟩
    | cons m ms ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      by_cases hlt : acc.2 < countSatList (maskToTrueVars vars m) F
      · simp only [hlt, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih (m, countSatList (maskToTrueVars vars m) F) rfl
        refine ⟨h1, (le_of_lt hlt).trans h2, fun m' hm' => ?_⟩
        rcases List.mem_cons.mp hm' with rfl | hms
        · exact h2
        · exact h3 m' hms
      · simp only [hlt, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih acc hacc
        refine ⟨h1, h2, fun m' hm' => ?_⟩
        rcases List.mem_cons.mp hm' with rfl | hms
        · exact (Nat.le_of_not_lt hlt).trans h2
        · exact h3 m' hms
  have hinit : countSatList [] F = countSatList (maskToTrueVars vars []) F := by
    simp [maskToTrueVars]
  obtain ⟨h1, _, h3⟩ := hinv masks ([], countSatList [] F) hinit
  intro m hm
  rw [bestMaskFor, ← h1]
  exact h3 m hm

/-- For every fixed degree `d`, `satPolySolver d` runs in polynomial time on a native multi-tape
Turing machine. -/
theorem computableInPolyTime_satPolySolver (d : ℕ) :
    ComputableInPolyTime (satPolySolver d) encPolySystem (encList encNat) := by
  have hmaskToTV : ComputableInPolyTime (fun p : List ℕ × List Bool => maskToTrueVars p.1 p.2)
      (encPair (encList encNat) encBits) (encList encNat) := by
    unfold maskToTrueVars
    let encP := encPair (encList encNat) encBits
    have hbits_list : ComputableInPolyTime (fun p : List ℕ × List Bool => p.2)
        encP (encList encBool) :=
      ((bits_encList_polyTime encBool).1.comp (snd (encList encNat) encBits)).of_enc_eq fun _ => rfl
    have hzip : ComputableInPolyTime (fun p : List ℕ × List Bool => p.1.zip p.2)
        encP (encList (encPair encNat encBool)) :=
      ((zip encNat encBool).comp ((fst (encList encNat) encBits).prod hbits_list)).of_enc_eq
        fun _ => rfl
    have hfilt := filterWithInput (test := fun _ (e : ℕ × Bool) => e.2) hzip
      (((snd encNat encBool).comp (snd encP (encPair encNat encBool))).of_enc_eq fun _ => rfl)
    exact mapWithInput (f := fun _ (e : ℕ × Bool) => e.1) hfilt
      (((fst encNat encBool).comp (snd encP (encPair encNat encBool))).of_enc_eq fun _ => rfl)
  have hcountSatList : ComputableInPolyTime (fun p : List ℕ × PolySystem => countSatList p.1 p.2)
      (encPair (encList encNat) encPolySystem) encUnary := by
    unfold countSatList
    let encP := encPair (encList encNat) encPolySystem
    exact countPWithInput (test := fun q e => PolyEq.eval (fun v => decide (v ∈ q.1)) e)
      (snd (encList encNat) encPolySystem)
      ((computableInPolyTime_polyEq_eval_mem.comp
        (((fst (encList encNat) encPolySystem).comp (fst encP encPolyEq)).prod
          (snd encP encPolyEq))).of_enc_eq fun _ => rfl)
  have hbest : ComputableInPolyTime
      (fun q : (List ℕ × PolySystem) × List (List Bool) => bestMaskFor q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) encPolySystem) (encList encBits)) encBits := by
    unfold bestMaskFor
    let encPar := encPair (encList encNat) encPolySystem
    let encQ := encPair encPar (encList encBits)
    have hpar := fst encPar (encList encBits)
    have hlist := snd encPar (encList encBits)
    have hinit : ComputableInPolyTime
        (fun q : (List ℕ × PolySystem) × List (List Bool) => ([], countSatList [] q.1.2))
        encQ (encPair encBits encUnary) :=
      ((const []).prod (hcountSatList.comp
        ((const []).prod ((snd (encList encNat) encPolySystem).comp hpar)))).of_enc_eq
        fun _ => rfl
    have hstep : ComputableInPolyTime
        (fun r : ((List ℕ × PolySystem) × (List Bool × ℕ)) × List Bool =>
          let score := countSatList (maskToTrueVars r.1.1.1 r.2) r.1.1.2
          if r.1.2.2 < score then (r.2, score) else r.1.2)
        (encPair (encPair encPar (encPair encBits encUnary)) encBits)
        (encPair encBits encUnary) := by
      let encAcc := encPair encBits encUnary
      let encR := encPair (encPair encPar encAcc) encBits
      have hvars : ComputableInPolyTime
          (fun r : ((List ℕ × PolySystem) × (List Bool × ℕ)) × List Bool => r.1.1.1)
          encR (encList encNat) :=
        ((fst (encList encNat) encPolySystem).comp
          ((fst encPar encAcc).comp (fst (encPair encPar encAcc) encBits))).of_enc_eq fun _ => rfl
      have hF : ComputableInPolyTime
          (fun r : ((List ℕ × PolySystem) × (List Bool × ℕ)) × List Bool => r.1.1.2)
          encR encPolySystem :=
        ((snd (encList encNat) encPolySystem).comp
          ((fst encPar encAcc).comp (fst (encPair encPar encAcc) encBits))).of_enc_eq fun _ => rfl
      have hbestPair : ComputableInPolyTime
          (fun r : ((List ℕ × PolySystem) × (List Bool × ℕ)) × List Bool => r.1.2)
          encR encAcc :=
        ((snd encPar encAcc).comp (fst (encPair encPar encAcc) encBits)).of_enc_eq fun _ => rfl
      have hbestScore := (snd encBits encUnary).comp hbestPair
      have hm := snd (encPair encPar encAcc) encBits
      have hscore := hcountSatList.comp ((hmaskToTV.comp (hvars.prod hm)).prod hF)
      have hcmp := unary_lt.comp (hbestScore.prod hscore)
      exact (ite hcmp (hm.prod hscore) hbestPair).of_enc_eq fun r => by
        simp only [Function.comp_apply, decide_eq_true_eq]
    let B : ((List ℕ × PolySystem) × List (List Bool)) → ℕ := fun q =>
      2 * (encList encBits q.2).length + 2 + (encPolySystem q.1.2).length
    have hB : PolyBounded
        (fun q : (List ℕ × PolySystem) × List (List Bool) => (encQ q).length) B :=
      (((PolyBounded.const 2).mul (hlist.polyBounded_length)).add (.const 2)).add
        (((snd (encList encNat) encPolySystem).comp hpar).polyBounded_length)
    have hfold := foldlWith (par := Prod.fst) (list := Prod.snd)
      (init := fun q : (List ℕ × PolySystem) × List (List Bool) => ([], countSatList [] q.1.2))
      (step := fun (p : List ℕ × PolySystem) (acc : List Bool × ℕ) (m : List Bool) =>
        let score := countSatList (maskToTrueVars p.1 m) p.2
        if acc.2 < score then (m, score) else acc)
      hpar hlist hinit hstep (B := B) hB ?_
    · exact (fst encBits encUnary).comp hfold
    · intro q i hi
      have hreach : ∀ (l : List (List Bool)) (acc : List Bool × ℕ),
          (acc.1 = [] ∨ acc.1 ∈ q.2) → acc.2 ≤ q.1.2.length →
          (∀ m ∈ l, m ∈ q.2) →
          let out := l.foldl (fun best m =>
            let score := countSatList (maskToTrueVars q.1.1 m) q.1.2
            if best.2 < score then (m, score) else best) acc
          (out.1 = [] ∨ out.1 ∈ q.2) ∧ out.2 ≤ q.1.2.length := by
        intro l
        induction l with
        | nil => intro acc h1 h2 _; exact ⟨h1, h2⟩
        | cons m ms ih =>
          intro acc h1 h2 hsub
          simp only [List.foldl_cons]
          split_ifs
          · exact ih _ (Or.inr (hsub m List.mem_cons_self)) (List.countP_le_length)
              (fun m' hm' => hsub m' (List.mem_cons_of_mem m hm'))
          · exact ih _ h1 h2 (fun m' hm' => hsub m' (List.mem_cons_of_mem m hm'))
      set out := (q.2.take i).foldl (fun best m =>
        let score := countSatList (maskToTrueVars q.1.1 m) q.1.2
        if best.2 < score then (m, score) else best) ([], countSatList [] q.1.2)
      obtain ⟨hm_in, hsc_le⟩ := hreach (q.2.take i) ([], countSatList [] q.1.2)
        (Or.inl rfl) List.countP_le_length (fun m hm => List.mem_of_mem_take hm)
      have hm_len : out.1.length ≤ (encList encBits q.2).length := by
        rcases hm_in with hnil | hmem
        · change out.1 = [] at hnil
          simp [hnil]
        · exact length_elem_le_encList encBits hmem
      have hF_len : q.1.2.length ≤ (encPolySystem q.1.2).length := by
        have : ∀ (l : PolySystem), l.length ≤ (encList encPolyEq l).length := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [encList_cons, List.length_append, length_frame, List.length_cons]
            omega
        exact this q.1.2
      change (encPair encBits encUnary out).length ≤ B q
      simp only [encPair_apply, List.length_append, length_frame, encBits_apply, encUnary_apply,
        List.length_replicate, B]
      change out.2 ≤ q.1.2.length at hsc_le
      omega
  unfold satPolySolver
  have hs := computableInPolyTime_elimAffineLoopD d
  have hrem := encElimState_remVars_polyTime hs
  have hcurr := encElimState_curr_polyTime hs
  have hsub := encElimState_substs_polyTime hs
  have hn : ComputableInPolyTime (fun F => (elimAffineLoopD d F).remVars.length)
      encPolySystem encUnary := (length_list encNat).comp hrem
  have hm : ComputableInPolyTime (fun F => (elimAffineLoopD d F).curr.length)
      encPolySystem encUnary := (length_list encPolyEq).comp hcurr
  have hk : ComputableInPolyTime
      (fun F => (2 * 2 ^ (2 * d) * max 1 (elimAffineLoopD d F).curr.length) ^ (2 ^ (d - 1)) + 1)
      encPolySystem encUnary :=
    unary_add' ((unary_pow (2 ^ (d - 1))).comp
      (unary_mul' (const (2 * 2 ^ (2 * d))) (unary_max.comp ((const 1).prod hm)))) (const 1)
  have hmasks := (violaMasks_polyTime d).comp (hn.prod hk)
  have hbestMask := hbest.comp ((hrem.prod hcurr).prod hmasks)
  exact computableInPolyTime_backSubst.comp (hsub.prod (hmaskToTV.comp (hrem.prod hbestMask)))

/-! ### Part 4: Main guarantee (Theorem 4.1 and Theorem 5.3 factored variant) -/

/-- Master guarantee for `satPolySolver d` on a satisfiable degree-`≤ d` system `F` (`d ≥ 1`)
whose equations each factor on `sysVars F` as a product of `r ≤ d` affine forms and a cofactor
of degree `≤ d - r`:
* if `r < d`, `satPolySolver d F` satisfies at least `F.length * satThreshold (d - r)` equations;
* if `r = d`, `satPolySolver d F` satisfies all `F.length` equations. -/
theorem satPolySolver_countSat_ge_of_factored {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {F : PolySystem} (hdeg : F.HasDegreeLe d)
    (hsat : ∃ σ : ℕ → Bool, ∀ p ∈ F, PolyEq.eval σ p = true)
    (hfac : ∀ (i : ℕ) (hi : i < F.length),
      ∃ (A : Fin r → (Fin (sysVars F).length → Bool) → ZMod 2)
        (Q : (Fin (sysVars F).length → Bool) → ZMod 2),
        (∀ j, IsAffine (A j)) ∧
        Q ∈ lowDegree (ZMod 2) (Fin (sysVars F).length) (d - r) ∧
        (fun x : Fin (sysVars F).length → Bool =>
          bitVal (ZMod 2) (PolyEq.eval (fun v =>
            if h : v ∈ sysVars F then x ⟨(sysVars F).idxOf v, List.idxOf_lt_length_iff.mpr h⟩
            else false) (F[i]'hi))) = (∏ j : Fin r, A j) * Q) :
    (r < d →
      (F.length : ℝ) * satThreshold (d - r) ≤
        (F.countSat (fun v => decide (v ∈ satPolySolver d F)) : ℝ)) ∧
    (r = d → F.countSat (fun v => decide (v ∈ satPolySolver d F)) = F.length) := by
  have hspec := elimAffineLoop_spec hdeg
  obtain ⟨hnd_rem, hcurr_len, hcurr_canon, hnone, hsat_pres, hback⟩ := hspec
  set s := elimAffineLoop F
  set n := s.remVars.length
  set m := s.curr.length
  set k := (2 * 2 ^ (2 * d) * max 1 m) ^ (2 ^ (d - 1)) + 1
  set masks := violaMasks d n k
  have hloop_eq : elimAffineLoopD d F = s := elimAffineLoopD_eq_of_hasDegreeLe hdeg
  -- Relate `F.countSat` under `satPolySolver d F` to `countSatList` on `s.curr`.
  have hcount_eq : ∀ tv : List ℕ,
      F.countSat (fun v => decide (v ∈ backSubst s.substs tv)) = countSatList tv s.curr := by
    intro tv
    simp only [PolySystem.countSat_eq_countP, countSatList]
    have hlen : F.length = s.curr.length := hcurr_len.symm
    have hcountP_fin : ∀ (l : PolySystem) (P : PolyEq → Bool),
        l.countP P = #(Finset.univ.filter fun i : Fin l.length => P (l[i.1]'i.2) = true) := by
      intro l P
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.countP_cons, ih]
        simp only [List.length_cons, Fin.card_filter_univ_succ]
        cases hPa : P a <;> simp [hPa, Nat.add_comm]
    rw [hcountP_fin, hcountP_fin]
    refine Finset.card_bij (fun (i : Fin F.length) _ => ⟨i.1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [← hback tv i.1 i.2 (by omega)]
    · intro a _ b _ h
      have hv : (⟨a.1, by omega⟩ : Fin s.curr.length).1 = (⟨b.1, by omega⟩ : Fin s.curr.length).1 :=
        congrArg Fin.val h
      exact Fin.ext hv
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [hback tv j.1 (by omega) j.2] using hj⟩, Fin.ext rfl⟩
  have hsolver_eq : F.countSat (fun v => decide (v ∈ satPolySolver d F)) =
      countSatList (maskToTrueVars s.remVars (bestMaskFor s.remVars s.curr masks)) s.curr := by
    simpa [satPolySolver, hloop_eq, s, n, m, k, masks] using
      hcount_eq (maskToTrueVars s.remVars (bestMaskFor s.remVars s.curr masks))
  set bestCount := F.countSat (fun v => decide (v ∈ satPolySolver d F))
  -- For every equation `i < F.length`, build the Boolean/ZMod 2 residual polynomial `f_i`.
  obtain ⟨σ₀, hσ₀⟩ := hsat
  let env (x : BitString n) (v : ℕ) : Bool :=
    if h : v ∈ s.remVars then x ⟨s.remVars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false
  let f_z (i : Fin m) : (BitString n → ZMod 2) := fun x =>
    bitVal (ZMod 2) (PolyEq.eval (env x) (s.curr[i.1]'i.2))
  let f_b (i : Fin m) : (BitString n → Bool) := fun x =>
    PolyEq.eval (env x) (s.curr[i.1]'i.2)
  have hf_ne : ∀ i : Fin m, f_z i ≠ 0 := by
    intro i h0
    let x₀ : BitString n := fun j => σ₀ (s.remVars[j.1]'j.2)
    have heval : PolyEq.eval (env x₀) (s.curr[i.1]'i.2) = PolyEq.eval σ₀ (s.curr[i.1]'i.2) :=
      PolyEq.eval_congr fun mon hmon v hv => by
        have hv_rem : v ∈ s.remVars :=
          ((hcurr_canon _ (List.getElem_mem i.2)).1.2 mon hmon).subset hv
        simp [env, x₀, hv_rem]
    have ht : PolyEq.eval σ₀ (s.curr[i.1]'i.2) = true := hsat_pres σ₀ hσ₀ _ (List.getElem_mem i.2)
    have hzero := congrFun h0 x₀
    simp only [f_z, heval, ht, bitVal_true, Pi.zero_apply] at hzero
    exact absurd hzero (by decide)
  have hf_factored : ∀ i : Fin m,
      f_z i ∈ lowDegree (ZMod 2) (Fin n) (d - r) ∧ NoAffineFactor (f_z i) := by
    intro i
    have hiF : i.1 < F.length := by omega
    obtain ⟨A, Q, hA, hQ, hfac_i⟩ := hfac i.1 hiF
    exact elimAffineLoop_factored_lowDegree hdeg i.1 hiF A Q hA hQ hfac_i (hf_ne i)
  -- For every mask `j : Fin masks.length`, `countSatList (maskToTrueVars s.remVars mask_j) s.curr`
  -- equals `∑ i : Fin m, bitVal ℝ (f_b i (ofList n mask_j))`.
  have hmask_count (j : Fin masks.length) :
      (countSatList (maskToTrueVars s.remVars (masks.getD j.1 [])) s.curr : ℝ) =
        ∑ i : Fin m, bitVal ℝ (f_b i (ofList n (masks.getD j.1 []))) := by
    have hmem_j : masks.getD j.1 [] ∈ masks := by
      have : masks.getD j.1 [] = masks[j.1]'j.2 := by simp [List.getD_eq_getElem?_getD, j.2]
      rw [this]; exact List.getElem_mem j.2
    have hlen_j : (masks.getD j.1 []).length = n := (violaMasks_spec d n k).2 _ hmem_j
    have hcountP_fin : ∀ (l : PolySystem) (P : PolyEq → Bool),
        (l.countP P : ℝ) = ∑ i : Fin l.length, bitVal ℝ (P (l[i.1]'i.2)) := by
      intro l P
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.countP_cons]
        simp only [List.length_cons, Fin.sum_univ_succ]
        cases hPa : P a
        · simp [hPa, ih, bitVal_false]
        · simp [hPa, ih, bitVal_true, Nat.cast_add, add_comm]
    rw [countSatList, hcountP_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine PolyEq.eval_congr fun mon hmon v hv => ?_
    have hv_rem : v ∈ s.remVars := ((hcurr_canon _ (List.getElem_mem i.2)).1.2 mon hmon).subset hv
    rw [mem_maskToTrueVars_iff hnd_rem hlen_j hv_rem]
    simp only [env, hv_rem, ↓reduceDIte]
    rfl
  have hbest_ge_mask (j : Fin masks.length) :
      ∑ i : Fin m, bitVal ℝ (f_b i (ofList n (masks.getD j.1 []))) ≤ (bestCount : ℝ) := by
    rw [← hmask_count j, show bestCount =
      countSatList (maskToTrueVars s.remVars (bestMaskFor s.remVars s.curr masks)) s.curr from
      hsolver_eq]
    have hmem_j : masks.getD j.1 [] ∈ masks := by
      have : masks.getD j.1 [] = masks[j.1]'j.2 := by simp [List.getD_eq_getElem?_getD, j.2]
      rw [this]; exact List.getElem_mem j.2
    exact_mod_cast countSatList_bestMaskFor_ge s.remVars s.curr masks _ hmem_j
  constructor
  · -- Case `r < d`: `1 ≤ d - r`.
    intro hlt
    by_cases hm0 : m = 0
    · have hF0 : F.length = 0 := by omega
      simp [hF0]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hm_pos_R : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have hdr1 : 1 ≤ d - r := by omega
      -- Step 1: Lower bound expectation of each `f_b i` over `masks`!
      have hmask_avg :
          ∑ i : Fin m, (satThreshold (d - r) - 2 * (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1))) ≤
            (bestCount : ℝ) := by
        have h1 : (𝔼 j : Fin masks.length,
            ∑ i : Fin m, bitVal ℝ (f_b i (ofList n (masks.getD j.1 [])))) ≤ (bestCount : ℝ) := by
          rw [Fintype.expect_eq_sum_div_card]
          have hcard_pos : (0 : ℝ) < Fintype.card (Fin masks.length) := by
            rw [Fintype.card_fin]
            have : masks.length = 2 ^ violaSeedLength d n k := (violaMasks_spec d n k).1
            rw [this]; positivity
          rw [div_le_iff₀ hcard_pos]
          calc ∑ j : Fin masks.length, ∑ i : Fin m, bitVal ℝ (f_b i (ofList n (masks.getD j.1 [])))
              ≤ ∑ _j : Fin masks.length, (bestCount : ℝ) :=
                Finset.sum_le_sum fun j _ => hbest_ge_mask j
            _ = (bestCount : ℝ) * Fintype.card (Fin masks.length) := by
                simp [mul_comm]
        refine le_trans ?_ h1
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_comm, Finset.sum_div]
        simp_rw [← Fintype.expect_eq_sum_div_card]
        refine Finset.sum_le_sum fun i _ => ?_
        have ⟨hdeg_i, hno_i⟩ := hf_factored i
        have hwt_i : satThreshold (d - r) ≤ gf2Weight (f_z i) :=
          gf2Weight_ge_satThreshold_of_noAffineFactor hdr1 hdeg_i (hf_ne i) hno_i
        have hfb_deg : f_b i ∈ lowDegree Bool (Fin n) d := by
          have h1' : f_z i ∈ lowDegree (ZMod 2) (Fin n) d :=
            lowDegree_mono (by omega) hdeg_i
          have h2' := mem_lowDegree_bool_of_zmod2 h1'
          have heq : (fun x => bitEquiv (f_z i x)) = f_b i := by
            funext x
            cases hb : f_b i x
            · change bitEquiv (bitVal (ZMod 2) (f_b i x)) = false; rw [hb]; rfl
            · change bitEquiv (bitVal (ZMod 2) (f_b i x)) = true; rw [hb]; rfl
          rwa [heq] at h2'
        have hfool := (violaMasks_fools_lowDegree hd n (by omega : 1 ≤ k) hfb_deg).2
        have hexp_eq : (𝔼 x : BitString n, bitVal ℝ (f_b i x)) = gf2Weight (f_z i) :=
          (gf2Weight_bitVal (f_b i)).symm
        rw [hexp_eq] at hfool
        have habs := (abs_le.mp hfool).2
        linarith
      -- Step 2: Strict PRG error bound `< 1 / (2 ^ (2 * d) * m)`.
      have herr_lt : 2 * (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1)) <
          1 / ((2 : ℝ) ^ (2 * (d - r)) * (m : ℝ)) := by
        have hk_gt : ((2 * 2 ^ (2 * d) * m : ℕ) : ℝ) ^ (2 ^ (d - 1)) < (k : ℝ) := by
          have hmax : max 1 m = m := max_eq_right (by omega)
          have hnat : (2 * 2 ^ (2 * d) * m) ^ (2 ^ (d - 1)) < k := by
            dsimp only [k]; rw [hmax]; omega
          exact_mod_cast hnat
        have hbase_pos : (0 : ℝ) < (2 * 2 ^ (2 * d) * m : ℕ) := by positivity
        have hk_pos : (0 : ℝ) < k := by positivity
        have hinv_lt : (1 / (k : ℝ)) < (1 / ((2 * 2 ^ (2 * d) * m : ℕ) : ℝ)) ^ (2 ^ (d - 1)) := by
          rw [one_div, one_div, inv_pow, inv_lt_inv₀ hk_pos (by positivity)]
          exact hk_gt
        have hrpow_lt : (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1)) <
            1 / ((2 * 2 ^ (2 * d) * m : ℕ) : ℝ) := by
          calc (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1))
              < ((1 / ((2 * 2 ^ (2 * d) * m : ℕ) : ℝ)) ^ (2 ^ (d - 1))) ^ ((1 / 2 : ℝ) ^ (d - 1)) :=
                Real.rpow_lt_rpow (by positivity) hinv_lt (by positivity)
            _ = (1 / ((2 * 2 ^ (2 * d) * m : ℕ) : ℝ)) ^
                  (((2 ^ (d - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (d - 1)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            _ = 1 / ((2 * 2 ^ (2 * d) * m : ℕ) : ℝ) := by
                rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
        have hpow_le : (2 : ℝ) ^ (2 * (d - r)) ≤ (2 : ℝ) ^ (2 * d) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hdenom_le : (2 : ℝ) ^ (2 * (d - r)) * m ≤ (2 : ℝ) ^ (2 * d) * m :=
          mul_le_mul_of_nonneg_right hpow_le hm_pos_R.le
        have h2mul : 2 * (1 / ((2 * 2 ^ (2 * d) * m : ℕ) : ℝ)) =
            1 / ((2 : ℝ) ^ (2 * d) * m) := by
          push_cast; field_simp
        have hdiv_le : 1 / ((2 : ℝ) ^ (2 * d) * m) ≤ 1 / ((2 : ℝ) ^ (2 * (d - r)) * m) :=
          one_div_le_one_div_of_le (by positivity) hdenom_le
        linarith
      -- Step 3: Integer ceiling via `2 ^ (2 * (d - r))`!
      have hstrict : (m : ℝ) * satThreshold (d - r) - 1 / (2 : ℝ) ^ (2 * (d - r)) <
          (bestCount : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmask_avg
        have hmul_lt : (m : ℝ) * (2 * (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1))) <
            1 / (2 : ℝ) ^ (2 * (d - r)) := by
          calc (m : ℝ) * (2 * (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1)))
              < (m : ℝ) * (1 / ((2 : ℝ) ^ (2 * (d - r)) * m)) :=
                mul_lt_mul_of_pos_left herr_lt hm_pos_R
            _ = 1 / (2 : ℝ) ^ (2 * (d - r)) := by field_simp
        linarith
      have hint_strict : ((2 * (2 ^ (d - r) - 1) * m : ℕ) : ℝ) - 1 <
          ((2 ^ (2 * (d - r)) * bestCount : ℕ) : ℝ) := by
        have hst : (2 : ℝ) ^ (2 * (d - r)) * satThreshold (d - r) =
            ((2 * (2 ^ (d - r) - 1) : ℕ) : ℝ) := by
          rw [satThreshold_eq]
          have h1 : (1 : ℕ) ≤ 2 ^ (d - r) := Nat.one_le_two_pow
          have hpow2 : (2 : ℝ) ^ (2 * (d - r)) = (2 : ℝ) ^ (d - r) * (2 : ℝ) ^ (d - r) := by
            rw [two_mul, pow_add]
          rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          rw [mul_sub, hpow2]
          field_simp
        have hmul := mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (d -
          r)))
        have hlhs : (2 : ℝ) ^ (2 * (d - r)) *
            ((m : ℝ) * satThreshold (d - r) - 1 / (2 : ℝ) ^ (2 * (d - r))) =
            ((2 * (2 ^ (d - r) - 1) * m : ℕ) : ℝ) - 1 := by
          rw [mul_sub, ← mul_assoc, mul_comm ((2 : ℝ) ^ (2 * (d - r))) (m : ℝ), mul_assoc, hst]
          have hne0 : (2 : ℝ) ^ (2 * (d - r)) ≠ 0 := by positivity
          rw [mul_one_div_cancel hne0]
          push_cast; ring
        have hrhs : (2 : ℝ) ^ (2 * (d - r)) * (bestCount : ℝ) =
            ((2 ^ (2 * (d - r)) * bestCount : ℕ) : ℝ) := by push_cast; ring
        linarith
      have hnat_ge : 2 * (2 ^ (d - r) - 1) * m ≤ 2 ^ (2 * (d - r)) * bestCount := by
        have hz : ((2 * (2 ^ (d - r) - 1) * m : ℕ) : ℤ) - 1 <
            ((2 ^ (2 * (d - r)) * bestCount : ℕ) : ℤ) := by
          exact_mod_cast hint_strict
        omega
      have hreal_ge : ((2 * (2 ^ (d - r) - 1) * m : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (2 * (d - r)) * (bestCount : ℝ) := by
        exact_mod_cast hnat_ge
      have hst : (m : ℝ) * satThreshold (d - r) =
          ((2 * (2 ^ (d - r) - 1) * m : ℕ) : ℝ) / (2 : ℝ) ^ (2 * (d - r)) := by
        rw [satThreshold_eq]
        have h1 : (1 : ℕ) ≤ 2 ^ (d - r) := Nat.one_le_two_pow
        have hpow2 : (2 : ℝ) ^ (2 * (d - r)) = (2 : ℝ) ^ (d - r) * (2 : ℝ) ^ (d - r) := by
          rw [two_mul, pow_add]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one, hpow2]
        field_simp
      rw [← hcurr_len, hst, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (d - r)))]
      linarith
  · -- Case `r = d`: `d - r = 0`, every residual polynomial is identically `1`!
    rintro rfl
    have hmask_all : ∀ i : Fin m, f_b i (ofList n (masks.getD 0 [])) = true := by
      intro i
      have ⟨hdeg_i, _⟩ := hf_factored i
      rw [Nat.sub_self] at hdeg_i
      obtain ⟨x₀, hx₀⟩ : ∃ x, f_z i x ≠ 0 := by
        by_contra h; push Not at h; exact hf_ne i (funext h)
      have h1 : f_z i (ofList n (masks.getD 0 [])) = 1 := by
        rw [eq_const_of_mem_lowDegree_zero hdeg_i _ x₀]
        exact ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f_z i x₀)).resolve_left hx₀
      cases hb : f_b i (ofList n (masks.getD 0 []))
      · change bitVal (ZMod 2) (f_b i (ofList n (masks.getD 0 []))) = 1 at h1
        rw [hb, bitVal_false] at h1
        exact absurd h1 (by decide)
      · rfl
    have h0_lt : 0 < masks.length := by
      rw [(violaMasks_spec r n k).1]; positivity
    have hge := hbest_ge_mask ⟨0, h0_lt⟩
    have hsum_m : ∑ i : Fin m, bitVal ℝ (f_b i (ofList n (masks.getD 0 []))) = (m : ℝ) := by
      simp_rw [hmask_all, bitVal_true]
      simp
    rw [hsum_m] at hge
    have hle : bestCount ≤ F.length := List.countP_le_length
    have hge_nat : m ≤ bestCount := by exact_mod_cast hge
    omega

/-- **Theorem 4.1 (Håstad 2013)**: For every fixed constant $d \ge 1$, there exists a
deterministic polynomial-time algorithm (`satPolySolver d`) that, given any satisfiable system
of $m$ degree-$\le d$ polynomial equations over $\mathrm{GF}[2]$, produces an assignment
satisfying at least $(2^{1 - d} - 2^{1 - 2 d}) \cdot m$ equations. -/
theorem theorem_4_1 {d : ℕ} (hd : 1 ≤ d) :
    ComputableInPolyTime (satPolySolver d) encPolySystem (encList encNat) ∧
    ∀ (F : PolySystem), F.HasDegreeLe d →
      (∃ σ : ℕ → Bool, ∀ p ∈ F, PolyEq.eval σ p = true) →
      (F.length : ℝ) * satThreshold d ≤
        (F.countSat (fun v => decide (v ∈ satPolySolver d F)) : ℝ) := by
  refine ⟨computableInPolyTime_satPolySolver d, fun F hdeg hsat => ?_⟩
  have hmain := satPolySolver_countSat_ge_of_factored (r := 0) hd (Nat.zero_le d) hdeg hsat
    fun i hi => by
      refine ⟨Fin.elim0, fun x => bitVal (ZMod 2) (PolyEq.eval (fun v =>
          if h : v ∈ sysVars F then x ⟨(sysVars F).idxOf v, List.idxOf_lt_length_iff.mpr h⟩
          else false) (F[i]'hi)),
        fun j => j.elim0, ?_, by simp⟩
      rw [Nat.sub_zero]
      exact eval_polyEq_mem_lowDegree_zmod2 (nodup_sysVars F) (hdeg _ (List.getElem_mem hi))
        (fun m hm u hu => mem_sysVars_of_mem (List.getElem_mem hi) hm hu)
  simpa using hmain.1 (by omega)

end Papers.toc_v009a027
