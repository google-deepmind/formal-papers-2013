module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Zeev Dvir, Elad Verbin,
   Amir Yehudayoff, "Pseudorandomness for Width-2 Branching Programs", toc-v009a007, DOI:
   https://doi.org/10.4086/toc.2013.v009a007. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v009a007.Width2BP
public import Papers.toc_v009a007.SubspaceDist
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses for `toc-v009a007`

Concrete, non-degenerate, intended-domain joint-hypothesis witnesses instantiating every headline
result of *Pseudorandomness for Width-2 Branching Programs* (Bogdanov–Dvir–Verbin–Yehudayoff,
*Theory of Computing* 9(7), 2013):

* **Theorem 2.1 & Expressiveness**: instantiates `theorem_2_1` on the non-constant 4-variable inner
  product function `innerProductFn 2 ∈ Width2BPClass 2 3 4` and on a concrete non-constant 2-DNF
  `sampleKDNF` with 2 terms on 4 variables.
* **Theorem 1.1**: instantiates `theorem_1_1` on (a) a concrete strictly stretching (`4 < 5`)
  non-uniform PRG `stretchPRG : BitString 4 → BitString 5` that is `(1 / 8)`-pseudorandom against
  `F2PolyClass 5 1`, yielding a `(3 / 8)`-PRG against `Width2BPClass 1 3 5`, and (b) the identity
  generator on `4` bits with `ε = 1 / 12` against `F2PolyClass 4 2`, yielding a `(1 / 4)`-PRG
  against `Width2BPClass 2 3 4`.
* **Claims 3.1, 3.2 & Theorem 1.2**: instantiates `claim_3_1`, `claim_3_2`, `theorem_1_2`, and
  `exists_fullRank_circuit` at `k = 2`, `ε = 1 / 2`, `r = 1`, `m = 3`, `n = 18`, and verifies that
  `bitsToMatrix 3 18` takes both full-rank and rank-deficient values.
-/

public section

namespace Papers.toc_v009a007

open Finset Matrix Cslib Cslib.BitString
open scoped BigOperators

/-! ### Non-vacuity witnesses for Theorem 2.1 and expressiveness -/

/-- Concrete non-constant 2-DNF on 4 bits: `(x₀ ∧ x₁) ∨ (¬x₂ ∧ x₃)`. -/
def sampleKDNF : KDNF 2 2 4 where
  vars := ![![0, 1], ![2, 3]]
  pol := ![![true, true], ![false, true]]

/-- `innerProductFn 2` is non-constant on `{0, 1}^4`, belongs to `Width2BPClass 2 3 4`, and
satisfies the full conclusion of Theorem 2.1 with `t = 3`. -/
theorem nonvacuity_theorem_2_1_innerProduct :
    innerProductFn 2 ∈ Width2BPClass 2 3 4 ∧
    innerProductFn 2 (fun _ => false) = false ∧
    innerProductFn 2 ![true, true, false, false] = true ∧
    ∃ (s : ℕ) (α : Fin s → ℝ) (g : Fin s → BooleanFunction 4),
      (∀ x, signVal (innerProductFn 2 x) = ∑ i, α i * signVal (g i x)) ∧
      (∀ i, g i ∈ F2PolyClass 4 2) ∧
      ∑ i, |α i| ≤ (3 : ℕ) := by
  refine ⟨innerProductFn_mem_width2BPClass 2, ?_, ?_,
    theorem_2_1 (by norm_num) (innerProductFn_mem_width2BPClass 2)⟩
  · rw [innerProductFn_apply]; decide
  · rw [innerProductFn_apply]; decide

/-- `sampleKDNF` is non-constant on `{0, 1}^4`, belongs to `Width2BPClass 2 3 4`, and satisfies
Theorem 2.1. -/
theorem nonvacuity_theorem_2_1_kdnf :
    sampleKDNF.eval ∈ Width2BPClass 2 3 4 ∧
    sampleKDNF.eval (fun _ => false) = false ∧
    sampleKDNF.eval ![true, true, false, false] = true ∧
    ∃ (s : ℕ) (α : Fin s → ℝ) (g : Fin s → BooleanFunction 4),
      (∀ x, signVal (sampleKDNF.eval x) = ∑ i, α i * signVal (g i x)) ∧
      (∀ i, g i ∈ F2PolyClass 4 2) ∧
      ∑ i, |α i| ≤ (3 : ℕ) := by
  refine ⟨kdnf_mem_width2BPClass sampleKDNF, ?_, ?_,
    theorem_2_1 (by norm_num) (kdnf_mem_width2BPClass sampleKDNF)⟩
  · rw [KDNF.eval_eq_decide]; decide
  · rw [KDNF.eval_eq_decide]; decide

/-! ### Non-vacuity witnesses for Theorem 1.1 -/

/-- A strictly stretching (`4 < 5`) generator `G(s₀, s₁, s₂, s₃) = (s₀, s₁, s₂, s₃, s₀s₁ ⊕ s₂s₃)`
that is `(1 / 8)`-pseudorandom against affine linear functions (`F2PolyClass 5 1`) and hence
`(3 / 8)`-pseudorandom against `(1, 3, 5)`-2BPs by Theorem 1.1. -/
def stretchPRG : BitString 4 → BitString 5 := fun s =>
  ![s 0, s 1, s 2, s 3, (s 0 && s 1) ^^ (s 2 && s 3)]

/-- Every function in `F2PolyClass n 1` is affine linear (`c ⊕ ⟨a, x⟩`). -/
private theorem mem_f2PolyClass_one_iff_affine {n : ℕ} {f : BooleanFunction n} :
    f ∈ F2PolyClass n 1 ↔ ∃ (c : Bool) (a : BitString n), ∀ x, f x = (c ^^ a ⬝ᵥ x) := by
  constructor
  · intro hf
    have hP : ∀ g : BitString n → ZMod 2, g ∈ lowDegree (ZMod 2) (Fin n) 1 →
        ∃ (c : ZMod 2) (a : Fin n → ZMod 2), ∀ x, g x = c + ∑ i, a i * bitVal (ZMod 2) (x i) := by
      intro g hg
      refine Submodule.span_induction (p := fun g _ =>
        ∃ (c : ZMod 2) (a : Fin n → ZMod 2), ∀ x, g x = c + ∑ i, a i * bitVal (ZMod 2) (x i))
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨S, hS, rfl⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
        · rw [Finset.card_eq_zero] at h0
          subst h0
          exact ⟨1, 0, fun x => by simp [monomial_apply]⟩
        · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
          refine ⟨0, fun i => if i = i₀ then 1 else 0, fun x => ?_⟩
          simp only [monomial_apply, Finset.mem_singleton, forall_eq, zero_add, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          cases x i₀ <;> rfl
      · exact ⟨0, 0, fun _ => by simp⟩
      · rintro _ _ _ _ ⟨c₁, a₁, h₁⟩ ⟨c₂, a₂, h₂⟩
        refine ⟨c₁ + c₂, a₁ + a₂, fun x => ?_⟩
        simp only [Pi.add_apply, h₁ x, h₂ x, add_mul, Finset.sum_add_distrib]
        ring
      · rintro r _ _ ⟨c, a, h⟩
        refine ⟨r * c, fun i => r * a i, fun x => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, h x, mul_add, Finset.mul_sum, mul_assoc]
    obtain ⟨c, a, hca⟩ := hP _ (mem_f2PolyClass_iff.mp hf)
    refine ⟨bitEquiv c, fun i => bitEquiv (a i), fun x => ?_⟩
    have hx := hca x
    have hrhs : bitVal (ZMod 2) (bitEquiv c ^^ (fun i => bitEquiv (a i)) ⬝ᵥ x) =
        c + ∑ i, a i * bitVal (ZMod 2) (x i) := by
      rw [← bitEquiv_symm_apply]
      change bitEquiv.symm (bitEquiv c + ∑ i, bitEquiv (a i) * x i) = _
      rw [map_add, RingEquiv.symm_apply_apply, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, RingEquiv.symm_apply_apply, bitEquiv_symm_apply]
    rw [← hrhs] at hx
    cases hfx : f x <;> cases hrx : (bitEquiv c ^^ (fun i => bitEquiv (a i)) ⬝ᵥ x) <;>
      simp_all [bitVal]
  · rintro ⟨c, a, hf⟩
    have heq : f = fun x => c ^^ (fun y => a ⬝ᵥ y) x := funext hf
    rw [heq]
    exact xor_mem_f2PolyClass (const_mem_f2PolyClass n 1 c)
      (linearClass_subset_f2PolyClass_one n (mem_linearClass_iff.mpr ⟨a, fun _ => rfl⟩))

/-- `stretchPRG` is `(1 / 4)`-biased (exact magnitude `0` or `1 / 4` on every nonempty mask). -/
private theorem isSmallBias_stretchPRG :
    IsSmallBias (1 / 4)
      ((Cslib.Probability.PMF.uniformOfFintype (BitString 4)).map stretchPRG) := by
  intro T hT
  rw [bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (BitString 4) : ℝ) = 16 := by
    have : Fintype.card (BitString 4) = 16 := by decide
    exact_mod_cast this
  rw [hcard, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), div_le_iff₀ (by norm_num)]
  let sumZ : ℤ :=
    ∑ s : BitString 4, if (∑ i ∈ T, (stretchPRG s i).toNat) % 2 = 0 then (1 : ℤ) else (-1 : ℤ)
  have hsum_int : ∑ s : BitString 4, chi ℝ T (stretchPRG s) = (sumZ : ℝ) := by
    simp only [sumZ, Int.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [chi_eq_prod_univ, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum]
    have hmod :
        ((-1 : ℝ) ^ (∑ i ∈ T, (stretchPRG s i).toNat)) =
          if (∑ i ∈ T, (stretchPRG s i).toNat) % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd (∑ i ∈ T, (stretchPRG s i).toNat) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul]
        norm_num
      · rw [hk, pow_add, pow_mul]
        simp
    rw [hmod]
    split_ifs <;> norm_num
  rw [hsum_int]
  have hint_all : ∀ U : Finset (Fin 5), U.Nonempty →
      |∑ s : BitString 4,
        if (∑ i ∈ U, (stretchPRG s i).toNat) % 2 = 0 then (1 : ℤ) else (-1 : ℤ)| ≤ 4 := by
    decide
  have hreal : |(sumZ : ℝ)| ≤ 4 := by
    rw [← Int.cast_abs]
    exact_mod_cast hint_all T hT
  linarith

/-- Non-vacuity witness for **Theorem 1.1** with a strictly stretching non-uniform generator
`stretchPRG : {0, 1}^4 → {0, 1}^5`: `stretchPRG` is a `(1 / 8)`-PRG against `F2PolyClass 5 1`,
not surjective onto `{0, 1}^5`, and by Theorem 1.1 a `(3 / 8)`-PRG against `Width2BPClass 1 3 5`. -/
theorem nonvacuity_theorem_1_1_stretching :
    (∃ y : BitString 5, ∀ s : BitString 4, stretchPRG s ≠ y) ∧
    IsEpsPRG stretchPRG (1 / 8) (F2PolyClass 5 1) ∧
    IsEpsPRG stretchPRG (3 * (1 / 8)) (Width2BPClass 1 3 5) := by
  have hnot_surj : ∃ y : BitString 5, ∀ s : BitString 4, stretchPRG s ≠ y := by
    refine ⟨![false, false, false, false, true], fun s h => ?_⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp only [stretchPRG, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3 h4
    simp [h0, h1, h2, h3] at h4
  have hprg : IsEpsPRG stretchPRG (1 / 8) (F2PolyClass 5 1) := by
    rw [isEpsPRG_iff, isEpsPseudorandom_iff]
    intro f hf
    obtain ⟨c, a, hca⟩ := mem_f2PolyClass_one_iff_affine.mp hf
    have hfeq : f = fun x => c ^^ a ⬝ᵥ x := funext hca
    subst hfeq
    rw [Fools]
    set D := (Cslib.Probability.PMF.uniformOfFintype (BitString 4)).map stretchPRG
    have h2 := two_mul_abs_bitVal_sub_eq_abs_signVal_sub D (fun x => c ^^ a ⬝ᵥ x)
    have hsign_c : ∀ x : BitString 5, signVal (c ^^ a ⬝ᵥ x) = signVal c * chi ℝ {i | a i} x :=
      fun x => by rw [signVal_xor, signVal_dotProduct]
    have hD_c : ∑ x, (D x).toReal * signVal (c ^^ a ⬝ᵥ x) = signVal c * bias D {i | a i} := by
      simp_rw [hsign_c, ← mul_assoc]
      rw [bias, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hU_c : 𝔼 x : BitString 5, signVal (c ^^ a ⬝ᵥ x) =
        signVal c * if ({i | a i} : Finset (Fin 5)) = ∅ then 1 else 0 := by
      simp_rw [hsign_c]
      rw [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_assoc,
        ← Fintype.expect_eq_sum_div_card, expect_chi]
    rw [hD_c, hU_c, ← mul_sub, abs_mul] at h2
    have hsc : |signVal c| = 1 := by cases c <;> simp [signVal]
    rw [hsc, one_mul] at h2
    by_cases hS : ({i | a i} : Finset (Fin 5)) = ∅
    · rw [ite_eq_left hS, hS, bias_empty, sub_self, abs_zero] at h2
      linarith
    · rw [ite_eq_right hS, sub_zero] at h2
      have hb : |bias D {i | a i}| ≤ 1 / 4 := isSmallBias_stretchPRG _ (nonempty_iff_ne_empty.2 hS)
      linarith
  exact ⟨hnot_surj, hprg, theorem_1_1 (t := 3) hprg⟩

/-- Non-vacuity witness for **Theorem 1.1** at degree `k = 2`, length `t = 3`, `n = 4` (matching
`innerProductFn 2 ∈ Width2BPClass 2 3 4`): `id : BitString 4 → BitString 4` is a `(1 / 12)`-PRG
against `F2PolyClass 4 2`, and by Theorem 1.1 a `(1 / 4)`-PRG against `Width2BPClass 2 3 4`. -/
theorem nonvacuity_theorem_1_1_deg2 :
    IsEpsPRG (id : BitString 4 → BitString 4) (1 / 12) (F2PolyClass 4 2) ∧
    IsEpsPRG (id : BitString 4 → BitString 4) (3 * (1 / 12)) (Width2BPClass 2 3 4) := by
  have hprg : IsEpsPRG (id : BitString 4 → BitString 4) (1 / 12) (F2PolyClass 4 2) := by
    rw [isEpsPRG_iff, isEpsPseudorandom_iff]
    intro f _
    rw [Fools, PMF.map_id, sum_uniformOfFintype_mul, sub_self, abs_zero]
    norm_num
  exact ⟨hprg, theorem_1_1 (t := 3) hprg⟩

/-! ### Non-vacuity witnesses for Claims 3.1, 3.2, and Theorem 1.2 -/

/-- Non-vacuity witness for **Theorem 1.2** (and **Claims 3.1 & 3.2**) at concrete intended-domain
parameters `k = 2`, `ε = 1 / 2`, `r = ⌈log₂(2)⌉ = 1`, `m = 3`, `n = 18`: produces a concrete
distribution `D` on `{0, 1}^18` that is `(1 / 2)`-pseudorandom against `LinearClass 18` while
`sumOfCopies D 2` fails to `(1 / 3)`-fool `BoundedFanInCircuitClass 18 d s`. -/
theorem nonvacuity_theorem_1_2 :
    ∃ D : PMF (BitString 18),
      IsEpsPseudorandom D (1 / 2) (LinearClass 18) ∧
      ¬ IsEpsPseudorandom (sumOfCopies D 2) (1 / 3)
          (BoundedFanInCircuitClass 18 (120 * (Nat.log 2 3 + 1) ^ 2)
            (500000 * (3 + 1) ^ 12)) := by
  have hceil : Nat.ceil (Real.logb 2 (1 / (1 / 2 : ℝ))) = 1 := by
    have h1 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [h1, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hthm := theorem_1_2 (k := 2) (by norm_num) (ε := 1 / 2) (by norm_num) (n := 18)
    (by simp only [hceil]; norm_num)
  simpa only [hceil] using hthm

/-- Non-degeneracy witness for `bitsToMatrix` and `exists_fullRank_circuit` at `m = 3, n = 18`:
the `3 × 6` full-rank predicate is non-constant (attaining both `rank = 3` and `rank < 3`) and is
computed by an explicit bounded fan-in circuit. -/
theorem nonvacuity_fullRank_circuit :
    (∃ x₀ : BitString 18, (bitsToMatrix 3 18 (by norm_num) x₀).rank < 3) ∧
    (∃ x₁ : BitString 18, (bitsToMatrix 3 18 (by norm_num) x₁).rank = 3) ∧
    (∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature 18 1,
      C.Computes Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single fun x : BitString 18 =>
          decide ((bitsToMatrix 3 18 (by norm_num) x).rank = 3)) ∧
      C.depth ≤ 120 * (Nat.log 2 3 + 1) ^ 2 ∧
      C.size ≤ 500000 * (3 + 1) ^ 12) := by
  refine ⟨?_, ?_, exists_fullRank_circuit (m := 3) (n := 18) (by norm_num) (by norm_num)⟩
  · refine ⟨fun _ => false, ?_⟩
    have h0 : bitsToMatrix 3 18 (by norm_num) (fun _ => false) = 0 := by
      ext r c; simp [bitsToMatrix_apply, bitEquiv_symm_false]
    rw [h0, Matrix.rank_zero]
    norm_num
  · let x₁ : BitString 18 := fun i => decide (i.val = 0 ∨ i.val = 4 ∨ i.val = 8)
    refine ⟨x₁, ?_⟩
    have hsurj : Function.Surjective (bitsToMatrix 3 18 (by norm_num) x₁).mulVecLin := by
      intro v
      refine ⟨fun c => if hc : c.val < 3 then v ⟨c.val, hc⟩ else 0, ?_⟩
      ext r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bitsToMatrix_apply]
      fin_cases r <;>
        simp [Fin.sum_univ_six, x₁, bitEquiv_symm_true, bitEquiv_symm_false]
    change Module.finrank (ZMod 2) (LinearMap.range _) = 3
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

end Papers.toc_v009a007
