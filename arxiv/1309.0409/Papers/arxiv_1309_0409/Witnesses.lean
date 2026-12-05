module

public import Papers.arxiv_1309_0409.Results

import PaperLib.Algebra.Module.BaerInjective
import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Intended-Domain and Formalization-Notes Counterexample Witnesses (`arXiv:1309.0409v1`)

This module supplies concrete intended-domain witnesses and compiling counterexamples accompanying
`Papers/arxiv_1309_0409/Results.lean` and `Papers/arxiv_1309_0409/README.md`
(`## Formalization Notes`):

1. **Intended-domain positive and negative witnesses**
   (`Papers.arxiv_1309_0409.intended_domain_witnesses`):
   * over `ℤ`, `ℚ` is an injective square-free right `ℤ`-module whose endomorphism ring is
     quasi-duo;
   * over `ℤ`, `ℚ × ℚ` is an injective non-square-free right `ℤ`-module whose endomorphism ring is
     neither left nor right quasi-duo;
   * over Hamilton's noncommutative division ring `Quaternion ℝ`, `Quaternion ℝ` is an injective
     square-free right `Quaternion ℝ`-module whose endomorphism ring is quasi-duo;
   * over `ℤ`, the mixed divisible group `(ℚ ⧸ ℤ) × ℚ` is an injective square-free right `ℤ`-module
     that is **not** indecomposable (`Papers.arxiv_1309_0409.decomposable_squareFree_witness`),
     exercising Bien's strict generalization beyond Matlis's indecomposable-module theorem.
2. **Compiling counterexamples for `## Formalization Notes`**:
   * `Papers.arxiv_1309_0409.counterexample_lemma27_jacobson_ring`: illustrates the statement
     typo `j ∈ J(R)` vs `j ∈ J(S)` in Lemma 2.7 (`main.tex` line 162) on the Prüfer `2`-group
     `ℤ(2^∞)` as an injective right `ℤ`-module, where `Ring.jacobson ℤ = ⊥` yet `g = 2 • id`,
     `f = 0` satisfy `ker f ⊓ A ≤ ker g` with `A = ker g` essential and `g ≠ h * f` for all `h`,
     requiring the nonzero radical endomorphism `j = g ∈ Ring.jacobson (Module.End ℤᵐᵒᵖ M)`.
   * `Papers.arxiv_1309_0409.counterexample_lemma23_inter_eq`: on the square-free injective right
     `ℤ`-module `M = (ℚ ⧸ ℤ) × ℚ`, exhibits `M = M₁ ⊕ M₂`, `N = ⊤`, injective envelope `A = M₁` of
     `N ⊓ M₁` in `N`, and direct-summand complement `B = {([q], q) | q ∈ ℚ}` satisfying every
     hypothesis of Lemma 2.3's proof setup while `N ⊓ M₂ ≠ B ⊓ M₂` (`main.tex` line 143).
   * `Papers.arxiv_1309_0409.counterexample_thm28_ker_phi`: on `M = ℚ` as a square-free injective
     right `ℤ`-module with `e = 0` (`N₁ = ker e = ⊤`, `N₂ = ⊥`) and `φ = 1`, `ker φ = ⊥` is not
     essential in `N₁`, whereas `ker (π_{N₂} ∘ φ ∘ ι_{N₁}) = ⊤` is essential in `N₁` (`main.tex`
     line 177).

## Main declarations

* `Papers.arxiv_1309_0409.intended_domain_witnesses`
* `Papers.arxiv_1309_0409.decomposable_squareFree_witness`
* `Papers.arxiv_1309_0409.counterexample_lemma27_jacobson_ring`
* `Papers.arxiv_1309_0409.counterexample_lemma23_inter_eq`
* `Papers.arxiv_1309_0409.counterexample_thm28_ker_phi`

## Source correspondence

* `main.tex`, Abstract (line 109), Section 1 (lines 112–116), and
  Section 2 (Lemma 2.3, Lemma 2.7, Theorem 2.8).

## Formalization Notes

Accompanies `Papers/arxiv_1309_0409/README.md` (`## Formalization Notes`) with compiling
counterexamples on genuine injective modules satisfying all standing assumptions of
`arXiv:1309.0409v1`.
-/

public section

namespace Papers.arxiv_1309_0409

section WitnessesAndErrata

private def intOpRingEquiv : ℤ ≃+* ℤᵐᵒᵖ :=
  { toFun := MulOpposite.op
    invFun := MulOpposite.unop
    left_inv := MulOpposite.unop_op
    right_inv := MulOpposite.op_unop
    map_mul' := fun x y ↦ by rw [mul_comm, MulOpposite.op_mul]
    map_add' := MulOpposite.op_add }

private lemma isSquareFree_op_int_iff {M : Type} [AddCommGroup M] :
    let mOp : Module ℤᵐᵒᵖ M := Module.compHom M intOpRingEquiv.symm.toRingHom
    @Module.IsSquareFree ℤᵐᵒᵖ M _ _ mOp ↔ Module.IsSquareFree ℤ M := by
  intro mOp
  let toZ : @Submodule ℤᵐᵒᵖ M _ _ mOp ≃o Submodule ℤ M :=
    { toFun := fun S ↦
        { carrier := S.carrier
          add_mem' := S.add_mem'
          zero_mem' := S.zero_mem'
          smul_mem' := fun r x hx ↦ S.smul_mem' (MulOpposite.op r) hx }
      invFun := fun S ↦
        { carrier := S.carrier
          add_mem' := S.add_mem'
          zero_mem' := S.zero_mem'
          smul_mem' := fun r x hx ↦ S.smul_mem' r.unop hx }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [Module.isSquareFree_iff, Module.isSquareFree_iff]
  constructor
  · intro h A B C hAB hABC ⟨eAB⟩
    have hAB' : toZ.symm A ⊓ toZ.symm B = ⊥ := by
      rw [← map_inf, hAB]; exact OrderIso.map_bot toZ.symm
    have hABC' : IsCompl (toZ.symm A ⊔ toZ.symm B) (toZ.symm C) := by
      rw [← map_sup]; exact toZ.symm.isCompl hABC
    let eAB' : @LinearEquiv ℤᵐᵒᵖ ℤᵐᵒᵖ _ _ (RingHom.id ℤᵐᵒᵖ) (RingHom.id ℤᵐᵒᵖ) _ _
        ↥(toZ.symm A) ↥(toZ.symm B) _ _ (@Submodule.module ℤᵐᵒᵖ M _ _ mOp (toZ.symm A))
        (@Submodule.module ℤᵐᵒᵖ M _ _ mOp (toZ.symm B)) :=
      { toFun := eAB.toFun, invFun := eAB.invFun, left_inv := eAB.left_inv,
        right_inv := eAB.right_inv, map_add' := eAB.map_add',
        map_smul' := fun r x ↦ eAB.map_smul' r.unop x }
    exact toZ.symm.injective ((h _ _ _ hAB' hABC' ⟨eAB'⟩).trans (OrderIso.map_bot toZ.symm).symm)
  · intro h A B C hAB hABC ⟨eAB⟩
    have hAB' : toZ A ⊓ toZ B = ⊥ := by rw [← map_inf, hAB]; exact OrderIso.map_bot toZ
    have hABC' : IsCompl (toZ A ⊔ toZ B) (toZ C) := by rw [← map_sup]; exact toZ.isCompl hABC
    let eAB' : ↥(toZ A) ≃ₗ[ℤ] ↥(toZ B) :=
      { toFun := eAB.toFun, invFun := eAB.invFun, left_inv := eAB.left_inv,
        right_inv := eAB.right_inv, map_add' := eAB.map_add',
        map_smul' := fun r x ↦ eAB.map_smul' (MulOpposite.op r) x }
    exact toZ.injective ((h _ _ _ hAB' hABC' ⟨eAB'⟩).trans (OrderIso.map_bot toZ).symm)

private lemma injective_op_int_of_injective {M : Type} [AddCommGroup M]
    (hM : Module.Injective ℤ M) :
    let mOp : Module ℤᵐᵒᵖ M := Module.compHom M intOpRingEquiv.symm.toRingHom
    @Module.Injective ℤᵐᵒᵖ _ M _ mOp := by
  intro mOp
  refine { out := fun X Y _ _ mX mY f hf g ↦ ?_ }
  let mXZ : Module ℤ X :=
    let _ : Module ℤᵐᵒᵖ X := mX
    Module.compHom X intOpRingEquiv.toRingHom
  let mYZ : Module ℤ Y :=
    let _ : Module ℤᵐᵒᵖ Y := mY
    Module.compHom Y intOpRingEquiv.toRingHom
  let fZ : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) X Y _ _ mXZ mYZ :=
    { toFun := f, map_add' := f.map_add',
      map_smul' := fun r x ↦ f.map_smul' (MulOpposite.op r) x }
  let gZ : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) X M _ _ mXZ _ :=
    { toFun := g, map_add' := g.map_add',
      map_smul' := fun r x ↦ g.map_smul' (MulOpposite.op r) x }
  obtain ⟨hZ, hhZ⟩ := @Module.Injective.out ℤ _ M _ _ hM X Y _ _ mXZ mYZ fZ hf gZ
  refine ⟨{ toFun := hZ, map_add' := hZ.map_add',
            map_smul' := fun r x ↦ hZ.map_smul' r.unop x }, hhZ⟩

/-- Intended-domain positive and negative witnesses for Bien's main equivalence over `ℤ` and over
the noncommutative division ring `Quaternion ℝ`:
1. `ℚ` is an injective square-free right `ℤ`-module whose endomorphism ring is quasi-duo;
2. `ℚ × ℚ` is an injective non-square-free right `ℤ`-module whose endomorphism ring is neither left
   nor right quasi-duo;
3. `Quaternion ℝ` is an injective square-free right `Quaternion ℝ`-module whose endomorphism ring
   is quasi-duo. -/
theorem intended_domain_witnesses :
    (∃ (m : Module ℤᵐᵒᵖ ℚ),
      @Module.Injective ℤᵐᵒᵖ _ ℚ _ m ∧ @Module.IsSquareFree ℤᵐᵒᵖ ℚ _ _ m ∧
        Ring.IsQuasiDuo (@Module.End ℤᵐᵒᵖ ℚ _ _ m)) ∧
    (∃ (m : Module ℤᵐᵒᵖ (ℚ × ℚ)),
      @Module.Injective ℤᵐᵒᵖ _ (ℚ × ℚ) _ m ∧ ¬ @Module.IsSquareFree ℤᵐᵒᵖ (ℚ × ℚ) _ _ m ∧
        ¬ Ring.IsLeftQuasiDuo (@Module.End ℤᵐᵒᵖ (ℚ × ℚ) _ _ m) ∧
        ¬ Ring.IsRightQuasiDuo (@Module.End ℤᵐᵒᵖ (ℚ × ℚ) _ _ m)) ∧
    (Module.Injective (Quaternion ℝ)ᵐᵒᵖ (Quaternion ℝ) ∧
      Module.IsSquareFree (Quaternion ℝ)ᵐᵒᵖ (Quaternion ℝ) ∧
      Ring.IsQuasiDuo (Module.End (Quaternion ℝ)ᵐᵒᵖ (Quaternion ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hQ_inj, hQ_sf⟩ := Module.isSquareFree_int_rat
    let mQ : Module ℤᵐᵒᵖ ℚ := Module.compHom ℚ intOpRingEquiv.symm.toRingHom
    have h_inj : @Module.Injective ℤᵐᵒᵖ _ ℚ _ mQ := injective_op_int_of_injective hQ_inj
    have h_sf : @Module.IsSquareFree ℤᵐᵒᵖ ℚ _ _ mQ := isSquareFree_op_int_iff.mpr hQ_sf
    exact ⟨mQ, h_inj, h_sf,
      (@isQuasiDuo_end_iff_isSquareFree ℤ ℚ _ _ mQ h_inj).mpr h_sf⟩
  · obtain ⟨hQQ_inj, hQQ_nsf⟩ := Module.not_isSquareFree_int_rat_prod
    let mQQ : Module ℤᵐᵒᵖ (ℚ × ℚ) := Module.compHom (ℚ × ℚ) intOpRingEquiv.symm.toRingHom
    have h_inj : @Module.Injective ℤᵐᵒᵖ _ (ℚ × ℚ) _ mQQ := injective_op_int_of_injective hQQ_inj
    have h_nsf : ¬ @Module.IsSquareFree ℤᵐᵒᵖ (ℚ × ℚ) _ _ mQQ := fun h ↦
      hQQ_nsf (isSquareFree_op_int_iff.mp h)
    exact ⟨mQQ, h_inj, h_nsf,
      fun hL ↦ h_nsf ((@isLeftQuasiDuo_end_iff_isSquareFree ℤ (ℚ × ℚ) _ _ mQQ h_inj).mp hL),
      fun hR ↦ h_nsf ((@isRightQuasiDuo_end_iff_isSquareFree ℤ (ℚ × ℚ) _ _ mQQ h_inj).mp hR)⟩
  · let eOp : (Quaternion ℝ)ᵐᵒᵖ ≃ₗ[(Quaternion ℝ)ᵐᵒᵖ] Quaternion ℝ :=
      { toFun := MulOpposite.unop
        invFun := MulOpposite.op
        left_inv := MulOpposite.op_unop
        right_inv := MulOpposite.unop_op
        map_add' := MulOpposite.unop_add
        map_smul' := fun r x ↦ MulOpposite.unop_mul r x }
    have hH_inj : Module.Injective (Quaternion ℝ)ᵐᵒᵖ (Quaternion ℝ) := inferInstance
    have hH_sf_op : Module.IsSquareFree (Quaternion ℝ)ᵐᵒᵖ (Quaternion ℝ)ᵐᵒᵖ :=
      Module.IsSquareFree.of_isIndecomposableModule
        (TauCeti.isIndecomposableModule_self (Quaternion ℝ)ᵐᵒᵖ)
    have hH_sf : Module.IsSquareFree (Quaternion ℝ)ᵐᵒᵖ (Quaternion ℝ) :=
      hH_sf_op.of_linearEquiv eOp
    exact ⟨hH_inj, hH_sf, isQuasiDuo_end_iff_isSquareFree.mpr hH_sf⟩

private def intRangeInRat : Submodule ℤ ℚ :=
  LinearMap.range (Algebra.linearMap ℤ ℚ)

private theorem isSquareFree_quotient_int_prod_rat :
    Module.Injective ℤ ((ℚ ⧸ intRangeInRat) × ℚ) ∧
      Module.IsSquareFree ℤ ((ℚ ⧸ intRangeInRat) × ℚ) := by
  let QZ := ℚ ⧸ intRangeInRat
  let M := QZ × ℚ
  have hQZ_div : DivisibleBy QZ ℤ :=
    { div := fun x n ↦ Submodule.Quotient.mk (DivisibleBy.div x.out n)
      div_zero := fun x ↦ by rw [DivisibleBy.div_zero, Submodule.Quotient.mk_zero]
      div_cancel := fun {n} x hn ↦ by
        rw [← Submodule.Quotient.mk_smul, DivisibleBy.div_cancel x.out hn]
        exact Quotient.out_eq x }
  have hQ_inj : Module.Injective ℤ ℚ := (Module.Baer.of_divisible ℚ).injective
  have hQZ_inj : Module.Injective ℤ QZ := (Module.Baer.of_divisible QZ).injective
  have hM_inj : Module.Injective ℤ M :=
    ⟨fun _ _ _ _ _ _ f hf g ↦ by
      obtain ⟨l₁, hl₁⟩ := hQZ_inj.out f hf ((LinearMap.fst ℤ QZ ℚ).comp g)
      obtain ⟨l₂, hl₂⟩ := hQ_inj.out f hf ((LinearMap.snd ℤ QZ ℚ).comp g)
      exact ⟨l₁.prod l₂, fun x ↦ Prod.ext (hl₁ x) (hl₂ x)⟩⟩
  refine ⟨hM_inj, ?_⟩
  have htor_QZ : ∀ z : QZ, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • z = 0 := fun z ↦ by
    induction z using Submodule.Quotient.induction_on with | _ r =>
    refine ⟨r.den, r.den_pos, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨r.num, ?_⟩
    change Algebra.linearMap ℤ ℚ r.num = (r.den : ℤ) • r
    rw [Algebra.linearMap_apply, eq_intCast, zsmul_eq_mul, Int.cast_natCast]
    exact (Rat.mul_den_eq_num r).symm.trans (mul_comm r _)
  have hp_socle_unique : ∀ {p : ℕ} (hp : Nat.Prime p) {z₁ z₂ : QZ},
      z₁ ≠ 0 → (p : ℤ) • z₁ = 0 → (p : ℤ) • z₂ = 0 → ∃ k : ℤ, z₂ = k • z₁ := by
    intro p hp z₁ z₂ hz₁0 hpz₁ hpz₂
    revert hz₁0 hpz₁ hpz₂
    refine Submodule.Quotient.induction_on _ z₁ fun q₁ ↦ ?_
    refine Submodule.Quotient.induction_on _ z₂ fun q₂ hz₁0 hpz₁ hpz₂ ↦ ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hpz₁ hpz₂
    obtain ⟨m₁, hm₁⟩ := hpz₁
    obtain ⟨m₂, hm₂⟩ := hpz₂
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hq₁ : q₁ = (m₁ : ℚ) / (p : ℚ) := by
      apply eq_div_of_mul_eq hp0
      have hm₁' : (m₁ : ℚ) = (p : ℤ) • q₁ := by simpa using hm₁
      simpa [zsmul_eq_mul, mul_comm] using hm₁'.symm
    have hq₂ : q₂ = (m₂ : ℚ) / (p : ℚ) := by
      apply eq_div_of_mul_eq hp0
      have hm₂_eq : (m₂ : ℚ) = (p : ℤ) • q₂ := by simpa using hm₂
      simpa [zsmul_eq_mul, mul_comm] using hm₂_eq.symm
    have hm₁_ndvd : ¬ (p : ℤ) ∣ m₁ := by
      rintro ⟨c, rfl⟩
      apply hz₁0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨c, ?_⟩
      change Algebra.linearMap ℤ ℚ c = q₁
      rw [Algebra.linearMap_apply, eq_intCast, hq₁, Int.cast_mul, Int.cast_natCast,
        mul_div_cancel_left₀ _ hp0]
    have hcop : IsCoprime m₁ (p : ℤ) :=
      ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hm₁_ndvd).symm
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨m₂ * u, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    refine ⟨m₂ * v, ?_⟩
    change Algebra.linearMap ℤ ℚ (m₂ * v) = q₂ - (m₂ * u : ℤ) • q₁
    rw [Algebra.linearMap_apply, eq_intCast, hq₁, hq₂, zsmul_eq_mul]
    push_cast
    field_simp [hp0]
    have huvQ : (u : ℚ) * (m₁ : ℚ) + (v : ℚ) * (p : ℚ) = 1 := by exact_mod_cast huv
    linear_combination (m₂ : ℚ) * huvQ
  rw [Module.isSquareFree_iff]
  intro A B C hAB hABC ⟨eAB⟩
  by_cases hA_tor : ∀ x ∈ A, (x : M).2 = 0
  · by_contra hA_ne
    obtain ⟨a₀, ha₀A, ha₀0⟩ := (Submodule.ne_bot_iff A).mp hA_ne
    have ha₀1_ne : a₀.1 ≠ 0 := fun h1 ↦ ha₀0 (Prod.ext h1 (hA_tor a₀ ha₀A))
    obtain ⟨n, hn_pos, hna₀⟩ := htor_QZ a₀.1
    let ordSet : Set ℕ := {m : ℕ | 0 < m ∧ (m : ℤ) • a₀.1 = 0}
    have hord_ne : ordSet.Nonempty := ⟨n, hn_pos, hna₀⟩
    classical
    let m₀ := Nat.find hord_ne
    have hm₀_spec : 0 < m₀ ∧ (m₀ : ℤ) • a₀.1 = 0 := Nat.find_spec hord_ne
    have hm₀_gt1 : 1 < m₀ := by
      by_contra hle1
      have hm1 : m₀ = 1 := by omega
      have h10 := hm₀_spec.2
      rw [hm1, Nat.cast_one, one_smul] at h10
      exact ha₀1_ne h10
    let p := m₀.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ m₀ := Nat.minFac_dvd m₀
    let q_ord := m₀ / p
    have hqp : p * q_ord = m₀ := Nat.mul_div_cancel' hp_dvd
    have hq_pos : 0 < q_ord := by
      rcases Nat.eq_zero_or_pos q_ord with hq0 | hpos
      · rw [hq0, mul_zero] at hqp; omega
      · exact hpos
    have hq_lt : q_ord < m₀ := Nat.div_lt_self hm₀_spec.1 hp_prime.one_lt
    have hqa₀_ne : (q_ord : ℤ) • a₀.1 ≠ 0 := fun h0 ↦
      Nat.find_min hord_ne hq_lt ⟨hq_pos, h0⟩
    let x₁ : M := (q_ord : ℤ) • a₀
    have hx₁A : x₁ ∈ A := A.smul_mem (q_ord : ℤ) ha₀A
    have hx₁2 : x₁.2 = 0 := hA_tor x₁ hx₁A
    have hpx₁ : (p : ℤ) • x₁ = 0 := by
      apply Prod.ext
      · change (p : ℤ) • ((q_ord : ℤ) • a₀.1) = 0
        rw [← mul_smul, ← Nat.cast_mul, hqp]
        exact hm₀_spec.2
      · change (p : ℤ) • x₁.2 = 0
        rw [hx₁2, smul_zero]
    let y₁_sub := eAB ⟨x₁, hx₁A⟩
    let y₁ : M := y₁_sub.1
    have hy₁B : y₁ ∈ B := y₁_sub.2
    have hpy₁ : (p : ℤ) • y₁ = 0 := by
      have hsub : (p : ℤ) • y₁_sub = 0 := by
        rw [← map_smul]
        have hx₁_sub : (p : ℤ) • (⟨x₁, hx₁A⟩ : A) = 0 := Subtype.ext hpx₁
        rw [hx₁_sub, map_zero]
      exact congrArg Subtype.val hsub
    have hy₁2 : y₁.2 = 0 := by
      have h2 : (p : ℤ) • y₁.2 = 0 := congrArg Prod.snd hpy₁
      rw [zsmul_eq_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left
        (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp_prime.ne_zero))
    obtain ⟨k, hk⟩ := hp_socle_unique hp_prime hqa₀_ne (congrArg Prod.fst hpx₁)
      (congrArg Prod.fst hpy₁)
    have hy₁_eq : y₁ = k • x₁ :=
      Prod.ext hk (by rw [hy₁2]; change 0 = k • x₁.2; rw [hx₁2, smul_zero])
    have hy₁_in_AB : y₁ ∈ A ⊓ B := ⟨hy₁_eq ▸ A.smul_mem k hx₁A, hy₁B⟩
    rw [hAB, Submodule.mem_bot] at hy₁_in_AB
    have hy₁_sub0 : y₁_sub = 0 := Subtype.ext hy₁_in_AB
    have hx₁_sub0 : (⟨x₁, hx₁A⟩ : A) = 0 :=
      eAB.injective (hy₁_sub0.trans (map_zero eAB).symm)
    exact hqa₀_ne (congrArg Prod.fst (congrArg Subtype.val hx₁_sub0))
  · push Not at hA_tor
    obtain ⟨a, haA, ha2_ne⟩ := hA_tor
    let b_sub := eAB ⟨a, haA⟩
    let b : M := b_sub.1
    have hbB : b ∈ B := b_sub.2
    have hb2_ne : b.2 ≠ 0 := by
      intro hb2_0
      obtain ⟨n, hn_pos, hnb1⟩ := htor_QZ b.1
      have hnb : (n : ℤ) • b = 0 :=
        Prod.ext hnb1 (by change (n : ℤ) • b.2 = 0; rw [hb2_0, smul_zero])
      have hnb_sub : (n : ℤ) • b_sub = 0 := Subtype.ext hnb
      have hna_sub : (n : ℤ) • (⟨a, haA⟩ : A) = 0 :=
        eAB.injective (by rw [map_smul, hnb_sub, map_zero])
      have hna2 : (n : ℤ) • a.2 = 0 := congrArg Prod.snd (congrArg Subtype.val hna_sub)
      rw [zsmul_eq_mul] at hna2
      exact ha2_ne ((mul_eq_zero.mp hna2).resolve_left
        (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hn_pos.ne')))
    obtain ⟨na, hna_pos, hna1⟩ := htor_QZ a.1
    obtain ⟨nb, hnb_pos, hnb1⟩ := htor_QZ b.1
    let a' : M := (na : ℤ) • a
    let b' : M := (nb : ℤ) • b
    have ha'A : a' ∈ A := A.smul_mem (na : ℤ) haA
    have hb'B : b' ∈ B := B.smul_mem (nb : ℤ) hbB
    have ha'1 : a'.1 = 0 := hna1
    have hb'1 : b'.1 = 0 := hnb1
    have ha'2_ne : a'.2 ≠ 0 := by
      change (na : ℤ) • a.2 ≠ 0
      rw [zsmul_eq_mul]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hna_pos.ne')) ha2_ne
    have hb'2_ne : b'.2 ≠ 0 := by
      change (nb : ℤ) • b.2 ≠ 0
      rw [zsmul_eq_mul]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hnb_pos.ne')) hb2_ne
    let ca : ℤ := (a'.2.den : ℤ) * b'.2.num
    let cb : ℤ := (b'.2.den : ℤ) * a'.2.num
    have hca_ne : ca ≠ 0 := mul_ne_zero
      (Nat.cast_ne_zero.mpr a'.2.den_pos.ne') (Rat.num_ne_zero.mpr hb'2_ne)
    have hcommon : ca • a' = cb • b' := by
      apply Prod.ext
      · change ca • a'.1 = cb • b'.1
        rw [ha'1, hb'1, smul_zero, smul_zero]
      · change ca • a'.2 = cb • b'.2
        rw [zsmul_eq_mul, zsmul_eq_mul]
        have h1 : ((a'.2.den : ℤ) : ℚ) * a'.2 = a'.2.num :=
          (mul_comm _ _).trans (Rat.mul_den_eq_num a'.2)
        have h2 : ((b'.2.den : ℤ) : ℚ) * b'.2 = b'.2.num :=
          (mul_comm _ _).trans (Rat.mul_den_eq_num b'.2)
        dsimp only [ca, cb]
        push_cast
        linear_combination (b'.2.num : ℚ) * h1 - (a'.2.num : ℚ) * h2
    have hmem : ca • a' ∈ A ⊓ B := ⟨A.smul_mem ca ha'A, hcommon ▸ B.smul_mem cb hb'B⟩
    rw [hAB, Submodule.mem_bot] at hmem
    have hprod0 : ca • a'.2 = 0 := congrArg Prod.snd hmem
    rw [zsmul_eq_mul] at hprod0
    exact False.elim (mul_ne_zero (Int.cast_ne_zero.mpr hca_ne) ha'2_ne hprod0)

/-- Strict-generalization witness beyond Matlis's theorem: `M = (ℚ ⧸ ℤ) × ℚ` is a square-free
injective right `ℤ`-module that is **decomposable** (`¬ TauCeti.IsIndecomposableModule ℤᵐᵒᵖ M`), so
its endomorphism ring is quasi-duo without being a local ring. -/
theorem decomposable_squareFree_witness :
    ∃ (M : Type) (_ : AddCommGroup M) (m : Module ℤᵐᵒᵖ M),
      @Module.Injective ℤᵐᵒᵖ _ M _ m ∧
      @Module.IsSquareFree ℤᵐᵒᵖ M _ _ m ∧
      ¬ @TauCeti.IsIndecomposableModule ℤᵐᵒᵖ M _ _ m ∧
      Ring.IsQuasiDuo (@Module.End ℤᵐᵒᵖ M _ _ m) ∧
      ¬ IsLocalRing (@Module.End ℤᵐᵒᵖ M _ _ m) := by
  let QZ := ℚ ⧸ intRangeInRat
  let M := QZ × ℚ
  obtain ⟨hM_inj_Z, hM_sf_Z⟩ := isSquareFree_quotient_int_prod_rat
  let mOp : Module ℤᵐᵒᵖ M := Module.compHom M intOpRingEquiv.symm.toRingHom
  have hM_inj : @Module.Injective ℤᵐᵒᵖ _ M _ mOp := injective_op_int_of_injective hM_inj_Z
  have hM_sf : @Module.IsSquareFree ℤᵐᵒᵖ M _ _ mOp := isSquareFree_op_int_iff.mpr hM_sf_Z
  let _ : Module ℤᵐᵒᵖ M := mOp
  have : Module.Injective ℤᵐᵒᵖ M := hM_inj
  have hn_ind : ¬ TauCeti.IsIndecomposableModule ℤᵐᵒᵖ M := by
    intro hind
    let M₁ : Submodule ℤᵐᵒᵖ M :=
      { carrier := {p : M | p.2 = 0}
        add_mem' := fun {x y} hx hy ↦ by change x.2 + y.2 = 0; rw [hx, hy, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r {x} hx ↦ by change r.unop • x.2 = 0; rw [hx, smul_zero] }
    let M₂ : Submodule ℤᵐᵒᵖ M :=
      { carrier := {p : M | p.1 = 0}
        add_mem' := fun {x y} hx hy ↦ by change x.1 + y.1 = 0; rw [hx, hy, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r {x} hx ↦ by change r.unop • x.1 = 0; rw [hx, smul_zero] }
    have hM₁₂ : IsCompl M₁ M₂ := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]; intro ⟨x, y⟩ hx hy; exact Prod.ext hy hx
      · rw [codisjoint_iff_le_sup, top_le_iff, eq_top_iff]
        rintro ⟨x, y⟩ _
        have heq : (x, y) = (x, (0 : ℚ)) + ((0 : QZ), y) := by simp
        exact heq ▸ Submodule.add_mem_sup rfl rfl
    rcases hind.eq_bot_or_eq_bot hM₁₂ with h₁ | h₂
    · have hmem : (Submodule.Quotient.mk (1 / 2 : ℚ), (0 : ℚ)) ∈ M₁ := rfl
      rw [h₁, Submodule.mem_bot] at hmem
      have h0 : (1 / 2 : ℚ) ∈ intRangeInRat :=
        (Submodule.Quotient.mk_eq_zero intRangeInRat).mp (congrArg Prod.fst hmem)
      obtain ⟨n, hn⟩ := h0
      have h' : (n : ℚ) = 1 / 2 := by simpa using hn
      have h2n : (2 : ℚ) * (n : ℚ) = 1 := by linarith
      have h_int : 2 * n = 1 := by exact_mod_cast h2n
      omega
    · have hmem : ((0 : QZ), (1 : ℚ)) ∈ M₂ := rfl
      rw [h₂, Submodule.mem_bot] at hmem
      exact one_ne_zero (congrArg Prod.snd hmem)
  exact ⟨M, inferInstance, mOp, hM_inj, hM_sf, hn_ind,
    isQuasiDuo_end_iff_isSquareFree.mpr hM_sf,
    fun hloc ↦ hn_ind (isIndecomposableModule_iff_isLocalRing_end.mpr hloc)⟩

private def pruferTwoSubmodule : Submodule ℤ (ℚ ⧸ intRangeInRat) where
  carrier := {z : ℚ ⧸ intRangeInRat | ∃ k : ℕ, (2 ^ k : ℤ) • z = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {x y} ⟨kx, hkx⟩ ⟨ky, hky⟩ ↦ by
    refine ⟨kx + ky, ?_⟩
    rw [pow_add, smul_add, mul_comm (2 ^ kx : ℤ), mul_smul, hkx, smul_zero, zero_add,
      mul_comm (2 ^ ky : ℤ), mul_smul, hky, smul_zero]
  smul_mem' := fun _ {x} ⟨k, hk⟩ ↦ ⟨k, by rw [smul_comm, hk, smul_zero]⟩

private lemma pruferTwo_injective : Module.Injective ℤ ↥pruferTwoSubmodule := by
  let QZ := ℚ ⧸ intRangeInRat
  have hP2_div_nat : ∀ (z : pruferTwoSubmodule) (n : ℕ), 0 < n →
      ∃ w : pruferTwoSubmodule, (n : ℤ) • w = z := by
    intro ⟨z, k, hk⟩ n hn_pos
    induction n using Nat.strong_induction_on generalizing z k with
    | ind n ih =>
      by_cases h1 : n = 1
      · exact ⟨⟨z, k, hk⟩, by subst h1; simp⟩
      · by_cases heven : 2 ∣ n
        · obtain ⟨n', rfl⟩ := heven
          have hn'_pos : 0 < n' := by omega
          have hn'_lt : n' < 2 * n' := by omega
          induction z using Submodule.Quotient.induction_on with | _ q =>
          let z_half : QZ := Submodule.Quotient.mk (q / 2)
          have h2_z : (2 : ℤ) • z_half = Submodule.Quotient.mk q := by
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
            refine ⟨0, ?_⟩
            change Algebra.linearMap ℤ ℚ 0 = (2 : ℤ) • (q / 2) - q
            rw [map_zero, zsmul_eq_mul]
            push_cast
            ring
          have hz_half : (2 ^ (k + 1) : ℤ) • z_half = 0 := by
            rw [pow_succ, mul_smul, h2_z]
            exact hk
          obtain ⟨w, hw⟩ := ih n' hn'_lt z_half (k + 1) hz_half hn'_pos
          refine ⟨w, Subtype.ext ?_⟩
          change ((2 * n' : ℕ) : ℤ) • (w : QZ) = Submodule.Quotient.mk q
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_smul]
          have hw' : (n' : ℤ) • (w : QZ) = z_half := congrArg Subtype.val hw
          rw [hw', h2_z]
        · have hcop : IsCoprime (n : ℤ) ((2 : ℤ) ^ k) := by
            apply IsCoprime.pow_right
            have hprime2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
            exact ((Prime.coprime_iff_not_dvd hprime2).mpr
              fun hdvd ↦ heven (by exact_mod_cast hdvd)).symm
          obtain ⟨u, v, huv⟩ := hcop
          refine ⟨⟨u • z, pruferTwoSubmodule.smul_mem u ⟨k, hk⟩⟩, Subtype.ext ?_⟩
          change (n : ℤ) • (u • z) = z
          calc
            (n : ℤ) • (u • z) = (u * (n : ℤ)) • z := by rw [← mul_smul, mul_comm]
            _ = (1 - v * (2 : ℤ) ^ k) • z := by
              have heq : u * (n : ℤ) = 1 - v * (2 : ℤ) ^ k := eq_sub_of_add_eq huv
              rw [heq]
            _ = z := by rw [sub_smul, one_smul, mul_smul, hk, smul_zero, sub_zero]
  have hP2_div_nat0 : ∀ (z : pruferTwoSubmodule) (n : ℕ),
      ∃ w : pruferTwoSubmodule, (n = 0 → w = 0) ∧ (0 < n → (n : ℤ) • w = z) := fun z n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, fun _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
    · obtain ⟨w, hw⟩ := hP2_div_nat z n hpos
      exact ⟨w, fun h0 ↦ absurd h0 hpos.ne', fun _ ↦ hw⟩
  have hP2_div : DivisibleBy ↥pruferTwoSubmodule ℤ :=
    { div := fun z n ↦
        let w := (hP2_div_nat0 z n.natAbs).choose
        if 0 ≤ n then w else -w
      div_zero := fun z ↦ by simp
      div_cancel := fun {n} z hn ↦ by
        have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
        let w := (hP2_div_nat0 z n.natAbs).choose
        have hw : (n.natAbs : ℤ) • w = z := (hP2_div_nat0 z n.natAbs).choose_spec.2 hpos
        change n • (if 0 ≤ n then w else -w) = z
        split_ifs with hnonneg
        · have hn_eq : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hnonneg
          exact hn_eq ▸ hw
        · rw [smul_neg]
          have hn_eq : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg)
          have hneg : (-n) • w = z := hn_eq ▸ hw
          rwa [neg_smul] at hneg }
  exact (Module.Baer.of_divisible ↥pruferTwoSubmodule).injective

private lemma pruferTwo_half_ne_zero :
    (Submodule.Quotient.mk (1 / 2 : ℚ) : ℚ ⧸ intRangeInRat) ≠ 0 := by
  intro h0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨c, hc⟩ := h0
  have hc' : (c : ℚ) = 1 / 2 := by simpa using hc
  have h2c : (2 : ℚ) * (c : ℚ) = 1 := by linarith
  have h_int : 2 * c = 1 := by exact_mod_cast h2c
  omega

private lemma pruferTwo_half_mem :
    (Submodule.Quotient.mk (1 / 2 : ℚ) : ℚ ⧸ intRangeInRat) ∈ pruferTwoSubmodule :=
  ⟨1, by
    rw [pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨1, by change Algebra.linearMap ℤ ℚ 1 = (2 : ℤ) • (1 / 2 : ℚ); norm_num⟩⟩

private lemma pruferTwo_exists_smul_half (x : ↥pruferTwoSubmodule) (hx0 : x ≠ 0) :
    ∃ r : ℤ, r • x = ⟨Submodule.Quotient.mk (1 / 2 : ℚ), pruferTwo_half_mem⟩ := by
  rcases x with ⟨z, k₀, hk₀⟩
  have hz0 : z ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  let ordS : Set ℕ := {k : ℕ | (2 ^ k : ℤ) • z = 0}
  have hne : ordS.Nonempty := ⟨k₀, hk₀⟩
  classical
  let k := Nat.find hne
  have hk_spec : (2 ^ k : ℤ) • z = 0 := Nat.find_spec hne
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · rw [hk0, pow_zero, one_smul] at hk_spec; exact absurd hk_spec hz0
    · exact hpos
  let z' : ℚ ⧸ intRangeInRat := (2 ^ (k - 1) : ℤ) • z
  have hz'_ne0 : z' ≠ 0 := fun h0 ↦ Nat.find_min hne (Nat.sub_lt hk_pos zero_lt_one) h0
  have h2z' : (2 : ℤ) • z' = 0 := by
    change (2 : ℤ) • ((2 ^ (k - 1) : ℤ) • z) = 0
    rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hk_pos]
    exact hk_spec
  have hz'_eq : z' = Submodule.Quotient.mk (1 / 2 : ℚ) := by
    revert hz'_ne0 h2z'
    refine Submodule.Quotient.induction_on _ z' fun q hz'_ne0 h2z' ↦ ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h2z'
    obtain ⟨m, hm⟩ := h2z'
    have hq : q = (m : ℚ) / 2 := by
      apply eq_div_of_mul_eq two_ne_zero
      have hm' : (m : ℚ) = (2 : ℤ) • q := by simpa using hm
      simpa [zsmul_eq_mul, mul_comm] using hm'.symm
    have hm_odd : ¬ (2 : ℤ) ∣ m := by
      rintro ⟨c, rfl⟩
      apply hz'_ne0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨c, ?_⟩
      change Algebra.linearMap ℤ ℚ c = q
      rw [Algebra.linearMap_apply, eq_intCast, hq, Int.cast_mul, Int.cast_ofNat,
        mul_div_cancel_left₀ _ two_ne_zero]
    have hmod : m % 2 = 1 := by omega
    rw [Submodule.Quotient.eq]
    refine ⟨(m - 1) / 2, ?_⟩
    change Algebra.linearMap ℤ ℚ ((m - 1) / 2) = q - 1 / 2
    rw [Algebra.linearMap_apply, eq_intCast]
    have hm_decomp : 2 * ((m - 1) / 2) + 1 = m := by omega
    have hmQ : (2 : ℚ) * (((m - 1) / 2 : ℤ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast hm_decomp
    rw [hq]
    linarith
  exact ⟨2 ^ (k - 1), Subtype.ext hz'_eq⟩

private lemma pruferTwo_isSquareFree : Module.IsSquareFree ℤ ↥pruferTwoSubmodule := by
  let half_P2 : ↥pruferTwoSubmodule :=
    ⟨Submodule.Quotient.mk (1 / 2 : ℚ), pruferTwo_half_mem⟩
  have hind : TauCeti.IsIndecomposableModule ℤ ↥pruferTwoSubmodule := by
    have : Nontrivial ↥pruferTwoSubmodule :=
      ⟨⟨half_P2, 0, fun h ↦ pruferTwo_half_ne_zero (congrArg Subtype.val h)⟩⟩
    refine TauCeti.isIndecomposableModule_of_forall_isCompl fun N Q hNQ ↦ ?_
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hnot.1
    obtain ⟨y, hyQ, hy0⟩ := (Submodule.ne_bot_iff Q).mp hnot.2
    obtain ⟨rx, hrx⟩ := pruferTwo_exists_smul_half x hx0
    obtain ⟨ry, hry⟩ := pruferTwo_exists_smul_half y hy0
    have hin : (⟨Submodule.Quotient.mk (1 / 2 : ℚ), pruferTwo_half_mem⟩ : ↥pruferTwoSubmodule) ∈
        N ⊓ Q := ⟨hrx ▸ N.smul_mem rx hxN, hry ▸ Q.smul_mem ry hyQ⟩
    rw [hNQ.inf_eq_bot, Submodule.mem_bot] at hin
    exact pruferTwo_half_ne_zero (congrArg Subtype.val hin)
  exact Module.IsSquareFree.of_isIndecomposableModule hind

/-- Separation witness for the Jacobson radical of the base ring versus the endomorphism ring:
`Ring.jacobson ℤ = ⊥`, whereas on the Prüfer `2`-group
`M = {z ∈ ℚ ⧸ ℤ | ∃ k : ℕ, (2 ^ k : ℤ) • z = 0}` (an injective square-free right `ℤ`-module),
taking `f = 0`, `g = 2 • id`, and `A = ker g` gives `ker f ⊓ A = A ≤ ker g` with `A = {0, [1/2]}`
essential in `M`, yet `g ≠ h * f = 0` for every `h ∈ S`, so the unique residual `j = g - h * f = g`
is nonzero and belongs to `Ring.jacobson (Module.End ℤᵐᵒᵖ M)`. -/
theorem counterexample_lemma27_jacobson_ring :
    Ring.jacobson ℤ = ⊥ ∧
    ∃ (M : Type) (_ : AddCommGroup M) (m : Module ℤᵐᵒᵖ M) (_ : @Module.Injective ℤᵐᵒᵖ _ M _ m)
      (f g : @Module.End ℤᵐᵒᵖ M _ _ m),
      @Module.IsSquareFree ℤᵐᵒᵖ M _ _ m ∧
      (∃ A : @Submodule ℤᵐᵒᵖ M _ _ m,
        @TauCeti.IsEssential ℤᵐᵒᵖ M _ _ m A ∧
        LinearMap.ker f ⊓ A ≤ LinearMap.ker g) ∧
      (∀ h : @Module.End ℤᵐᵒᵖ M _ _ m, g ≠ h * f) ∧
      (∃ h j : @Module.End ℤᵐᵒᵖ M _ _ m,
        j ∈ Ring.jacobson (@Module.End ℤᵐᵒᵖ M _ _ m) ∧ j ≠ 0 ∧ g = h * f + j) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro n hn
    by_contra hn0
    have hu1 : IsUnit ((1 : ℤ) + (-1) * n) :=
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hn) (-1)
    have hu2 : IsUnit ((1 : ℤ) + 1 * n) :=
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hn) 1
    rw [Int.isUnit_iff] at hu1 hu2
    omega
  · let QZ := ℚ ⧸ intRangeInRat
    let P2 := pruferTwoSubmodule
    let mOp : Module ℤᵐᵒᵖ ↥P2 := Module.compHom ↥P2 intOpRingEquiv.symm.toRingHom
    have hP2_inj : @Module.Injective ℤᵐᵒᵖ _ ↥P2 _ mOp :=
      injective_op_int_of_injective pruferTwo_injective
    have hP2_sf : @Module.IsSquareFree ℤᵐᵒᵖ ↥P2 _ _ mOp :=
      isSquareFree_op_int_iff.mpr pruferTwo_isSquareFree
    let _ : Module ℤᵐᵒᵖ ↥P2 := mOp
    have : Module.Injective ℤᵐᵒᵖ ↥P2 := hP2_inj
    let f : Module.End ℤᵐᵒᵖ ↥P2 := 0
    let g : Module.End ℤᵐᵒᵖ ↥P2 :=
      { toFun := fun x ↦ (2 : ℕ) • x
        map_add' := fun x y ↦ smul_add 2 x y
        map_smul' := fun r x ↦ smul_comm 2 r x }
    have hg_ne0 : g ≠ 0 := by
      intro hg0
      let q4 : ↥P2 := ⟨Submodule.Quotient.mk (1 / 4 : ℚ), 2, by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨1, by change Algebra.linearMap ℤ ℚ 1 = ((2 : ℤ) ^ 2) • (1 / 4 : ℚ); norm_num⟩⟩
      have hval := congrArg Subtype.val (LinearMap.congr_fun hg0 q4)
      change (2 : ℕ) • Submodule.Quotient.mk (1 / 4 : ℚ) = 0 at hval
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hval
      obtain ⟨c, hc⟩ := hval
      have hc' : (c : ℚ) = (2 : ℕ) • (1 / 4 : ℚ) := by simpa using hc
      rw [nsmul_eq_mul] at hc'
      have h2c : (2 : ℚ) * (c : ℚ) = 1 := by linarith
      have h_int : 2 * c = 1 := by exact_mod_cast h2c
      omega
    let half_P2 : ↥P2 := ⟨Submodule.Quotient.mk (1 / 2 : ℚ), pruferTwo_half_mem⟩
    have hkerg_ess : TauCeti.IsEssential (LinearMap.ker g) := by
      rw [TauCeti.isEssential_iff_forall_exists_smul]
      intro x hx0
      obtain ⟨r, hr⟩ := pruferTwo_exists_smul_half x hx0
      refine ⟨MulOpposite.op r, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        have hrx : MulOpposite.op r • x = half_P2 := hr
        rw [hrx]
        apply Subtype.ext
        change (2 : ℕ) • (Submodule.Quotient.mk (1 / 2 : ℚ) : QZ) = 0
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨1, by change Algebra.linearMap ℤ ℚ 1 = (2 : ℕ) • (1 / 2 : ℚ); norm_num⟩
      · intro h0
        have hrx : MulOpposite.op r • x = half_P2 := hr
        rw [hrx] at h0
        exact pruferTwo_half_ne_zero (congrArg Subtype.val h0)
    have hg_jac : g ∈ Ring.jacobson (Module.End ℤᵐᵒᵖ ↥P2) :=
      Module.End.mem_jacobson_iff_isEssential_ker.mpr hkerg_ess
    refine ⟨↥P2, inferInstance, mOp, hP2_inj, f, g, hP2_sf,
      ⟨LinearMap.ker g, hkerg_ess, inf_le_right⟩,
      fun h heq ↦ hg_ne0 (by simpa [f] using heq),
      ⟨0, g, hg_jac, hg_ne0, by simp [f]⟩⟩

/-- Counterexample to the equality `N ⊓ M₂ = B ⊓ M₂` for an arbitrary direct-summand complement `B`
to an injective envelope `A` of `N ⊓ M₁` in `N`: on the square-free injective right `ℤ`-module
`M = (ℚ ⧸ ℤ) × ℚ`, let `M₁ = (ℚ ⧸ ℤ) × {0}`, `M₂ = {0} × ℚ`, `N = ⊤`, `A = M₁`, and
`B = {([q], q) | q ∈ ℚ}`; then `M = M₁ ⊕ M₂`, `N = A ⊕ B`, and `A` is an injective envelope of
`N ⊓ M₁` in `N`, yet `N ⊓ M₂ ≠ B ⊓ M₂`. -/
theorem counterexample_lemma23_inter_eq :
    ∃ (M : Type) (_ : AddCommGroup M) (m : Module ℤᵐᵒᵖ M) (_ : @Module.Injective ℤᵐᵒᵖ _ M _ m),
      @Module.IsSquareFree ℤᵐᵒᵖ M _ _ m ∧
      ∃ (M₁ M₂ N K A B : @Submodule ℤᵐᵒᵖ M _ _ m) (hAN : N ⊓ M₁ ≤ A),
        IsCompl M₁ M₂ ∧ IsCompl N K ∧ A ⊔ B = N ∧ Disjoint A B ∧
        (let _ : Module ℤᵐᵒᵖ M := m
         TauCeti.IsInjectiveEnvelope ((N ⊓ M₁).subtype.codRestrict A fun x ↦ hAN x.2)) ∧
        N ⊓ M₂ ≠ B ⊓ M₂ := by
  let QZ := ℚ ⧸ intRangeInRat
  let M := QZ × ℚ
  obtain ⟨hM_inj_Z, hM_sf_Z⟩ := isSquareFree_quotient_int_prod_rat
  let mOp : Module ℤᵐᵒᵖ M := Module.compHom M intOpRingEquiv.symm.toRingHom
  have hM_inj : @Module.Injective ℤᵐᵒᵖ _ M _ mOp := injective_op_int_of_injective hM_inj_Z
  have hM_sf : @Module.IsSquareFree ℤᵐᵒᵖ M _ _ mOp := isSquareFree_op_int_iff.mpr hM_sf_Z
  refine ⟨M, inferInstance, mOp, hM_inj, hM_sf, ?_⟩
  let _ : Module ℤᵐᵒᵖ M := mOp
  have : Module.Injective ℤᵐᵒᵖ M := hM_inj
  let M₁ : Submodule ℤᵐᵒᵖ M :=
    { carrier := {p : M | p.2 = 0}
      add_mem' := fun {x y} hx hy ↦ by change x.2 + y.2 = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx ↦ by change r.unop • x.2 = 0; rw [hx, smul_zero] }
  let M₂ : Submodule ℤᵐᵒᵖ M :=
    { carrier := {p : M | p.1 = 0}
      add_mem' := fun {x y} hx hy ↦ by change x.1 + y.1 = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx ↦ by change r.unop • x.1 = 0; rw [hx, smul_zero] }
  let B : Submodule ℤᵐᵒᵖ M :=
    { carrier := {p : M | p.1 = Submodule.Quotient.mk p.2}
      add_mem' := fun {x y} hx hy ↦ by
        change x.1 + y.1 = Submodule.Quotient.mk (x.2 + y.2)
        rw [hx, hy, Submodule.Quotient.mk_add]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx ↦ by
        change r.unop • x.1 = Submodule.Quotient.mk (r.unop • x.2)
        rw [hx, Submodule.Quotient.mk_smul] }
  have hM₁₂ : IsCompl M₁ M₂ := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]; intro ⟨x, y⟩ hx hy; exact Prod.ext hy hx
    · rw [codisjoint_iff_le_sup, top_le_iff, eq_top_iff]
      rintro ⟨x, y⟩ _
      have heq : (x, y) = (x, (0 : ℚ)) + ((0 : QZ), y) := by simp
      exact heq ▸ Submodule.add_mem_sup rfl rfl
  have hM₁B_sup : M₁ ⊔ B = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have heq : (x, y) = (x - Submodule.Quotient.mk y, (0 : ℚ)) + (Submodule.Quotient.mk y, y) := by
      simp
    exact heq ▸ Submodule.add_mem_sup rfl rfl
  have hM₁B_disj : Disjoint M₁ B := by
    rw [Submodule.disjoint_def]
    intro ⟨x, y⟩ hy0 hxy
    change y = 0 at hy0
    change x = Submodule.Quotient.mk y at hxy
    subst hy0
    exact Prod.ext (by simpa using hxy) rfl
  have hAN : (⊤ : Submodule ℤᵐᵒᵖ M) ⊓ M₁ ≤ M₁ := inf_le_right
  have hM₁_inj : Module.Injective ℤᵐᵒᵖ M₁ := Module.Injective.of_isCompl hM₁₂
  have hEnv : TauCeti.IsInjectiveEnvelope
      (((⊤ : Submodule ℤᵐᵒᵖ M) ⊓ M₁).subtype.codRestrict M₁ fun x ↦ hAN x.2) :=
    { moduleInjective := hM₁_inj
      injective := fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val : ↥M₁ → M) hxy)
      isEssential_range := by
        have hrange_top : LinearMap.range
            (((⊤ : Submodule ℤᵐᵒᵖ M) ⊓ M₁).subtype.codRestrict M₁ fun x ↦ hAN x.2) = ⊤ := by
          rw [eq_top_iff]
          rintro ⟨x, hx⟩ _
          exact ⟨⟨x, trivial, hx⟩, rfl⟩
        rw [hrange_top]
        exact TauCeti.isEssential_iff.mpr fun K hK ↦ by rwa [top_inf_eq] at hK }
  have hne : (⊤ : Submodule ℤᵐᵒᵖ M) ⊓ M₂ ≠ B ⊓ M₂ := by
    intro heq
    have hmem_lhs : ((0 : QZ), (1 / 2 : ℚ)) ∈ (⊤ : Submodule ℤᵐᵒᵖ M) ⊓ M₂ := ⟨trivial, rfl⟩
    rw [heq] at hmem_lhs
    have hB_mem : (0 : QZ) = Submodule.Quotient.mk (1 / 2 : ℚ) := hmem_lhs.1
    have hzero : (1 / 2 : ℚ) ∈ intRangeInRat :=
      (Submodule.Quotient.mk_eq_zero intRangeInRat).mp hB_mem.symm
    obtain ⟨n, hn⟩ := hzero
    have h' : (n : ℚ) = 1 / 2 := by simpa using hn
    have hn2 : (2 : ℚ) * (n : ℚ) = 1 := by linarith
    have h_int : 2 * n = 1 := by exact_mod_cast hn2
    omega
  exact ⟨M₁, M₂, ⊤, ⊥, M₁, B, hAN, hM₁₂, isCompl_top_bot, hM₁B_sup, hM₁B_disj, hEnv, hne⟩

/-- Counterexample contrasting `(ker φ).comap N₁.subtype` with `ker (π_{N₂} ∘ φ ∘ ι_{N₁})` on a
square-free injective module: on `M = ℚ` over `ℤᵐᵒᵖ` with idempotent `e = 0` (`N₁ = ker e = ⊤`,
`N₂ = ⊥`) and `φ = 1`, the submodule `(ker φ).comap N₁.subtype` is `⊥` and not essential in `N₁`,
whereas `ker (π_{N₂} ∘ φ ∘ ι_{N₁}) = ⊤` is essential in `N₁`. -/
theorem counterexample_thm28_ker_phi :
    ∃ (M : Type) (_ : AddCommGroup M) (m : Module ℤᵐᵒᵖ M) (_ : @Module.Injective ℤᵐᵒᵖ _ M _ m),
      @Module.IsSquareFree ℤᵐᵒᵖ M _ _ m ∧
      ∃ (e φ : @Module.End ℤᵐᵒᵖ M _ _ m) (N₂ : @Submodule ℤᵐᵒᵖ M _ _ m)
        (hN₁₂ : IsCompl (LinearMap.ker e) N₂),
        IsIdempotentElem e ∧
        ¬ @TauCeti.IsEssential ℤᵐᵒᵖ ↥(LinearMap.ker e) _ _ _
          ((LinearMap.ker φ).comap (LinearMap.ker e).subtype) ∧
        @TauCeti.IsEssential ℤᵐᵒᵖ ↥(LinearMap.ker e) _ _ _
          (LinearMap.ker
            ((N₂.projectionOnto (LinearMap.ker e) hN₁₂.symm) ∘ₗ φ ∘ₗ
              (LinearMap.ker e).subtype)) := by
  obtain ⟨hQ_inj, hQ_sf⟩ := Module.isSquareFree_int_rat
  let mQ : Module ℤᵐᵒᵖ ℚ := Module.compHom ℚ intOpRingEquiv.symm.toRingHom
  have h_inj : @Module.Injective ℤᵐᵒᵖ _ ℚ _ mQ := injective_op_int_of_injective hQ_inj
  have h_sf : @Module.IsSquareFree ℤᵐᵒᵖ ℚ _ _ mQ := isSquareFree_op_int_iff.mpr hQ_sf
  refine ⟨ℚ, inferInstance, mQ, h_inj, h_sf, ?_⟩
  let _ : Module ℤᵐᵒᵖ ℚ := mQ
  have : Module.Injective ℤᵐᵒᵖ ℚ := h_inj
  let e : Module.End ℤᵐᵒᵖ ℚ := 0
  let φ : Module.End ℤᵐᵒᵖ ℚ := 1
  have hker_e : LinearMap.ker e = ⊤ := LinearMap.ker_zero
  have hN₁₂ : IsCompl (LinearMap.ker e) (⊥ : Submodule ℤᵐᵒᵖ ℚ) := hker_e ▸ isCompl_top_bot
  refine ⟨e, φ, ⊥, hN₁₂, IsIdempotentElem.zero, ?_, ?_⟩
  · intro hess
    have hker_φ : (LinearMap.ker φ).comap (LinearMap.ker e).subtype = ⊥ := by
      have h0 : LinearMap.ker φ = ⊥ := LinearMap.ker_id
      rw [h0, Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _)]
    have htop_bot : (⊤ : Submodule ℤᵐᵒᵖ ↥(LinearMap.ker e)) = ⊥ :=
      TauCeti.isEssential_iff.mp hess ⊤ (by rw [hker_φ, bot_inf_eq])
    have h1_mem : (⟨(1 : ℚ), by simp [e]⟩ : ↥(LinearMap.ker e)) ∈
        (⊤ : Submodule ℤᵐᵒᵖ ↥(LinearMap.ker e)) := trivial
    rw [htop_bot, Submodule.mem_bot] at h1_mem
    exact one_ne_zero (congrArg Subtype.val h1_mem)
  · have hker_ψ : LinearMap.ker
        (((⊥ : Submodule ℤᵐᵒᵖ ℚ).projectionOnto (LinearMap.ker e) hN₁₂.symm) ∘ₗ φ ∘ₗ
          (LinearMap.ker e).subtype) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [hker_ψ]
    exact TauCeti.isEssential_iff.mpr fun K hK ↦ by rwa [top_inf_eq] at hK

end WitnessesAndErrata

end Papers.arxiv_1309_0409
