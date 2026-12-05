module

public import PaperLib.Algebra.Module.InjectiveEnd
public import PaperLib.RingTheory.TwoSidedIdeal.QuasiDuo

import PaperLib.Algebra.Module.BaerInjective
import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Introduction: Right-Module Conventions, Indecomposable Injective Modules, and Quasi-Duo Rings

This module formalizes Section 1 of Mai Hoang Bien, *The endomorphism ring of a
square-free injective module* (`arXiv:1309.0409v1`):

1. **Right-module conventions and direct-summand projections**: right `R`-modules `M` are modeled on
   canonical `Mathlib` / `TauCeti` carriers via `[Module Rᵐᵒᵖ M]`, with endomorphism ring
   `S = Module.End Rᵐᵒᵖ M`, essential submodules `TauCeti.IsEssential`, injective envelopes
   `TauCeti.IsInjectiveEnvelope`, and direct-summand embeddings `N.subtype` and projections
   `N.projectionOnto K hNK`.
2. **Matlis's theorem for indecomposable injective modules** (cited in Section 1): an injective
   right `R`-module `M` is indecomposable (`TauCeti.IsIndecomposableModule Rᵐᵒᵖ M`) if and only if
   its endomorphism ring `Module.End Rᵐᵒᵖ M` is a local ring (`IsLocalRing (Module.End Rᵐᵒᵖ M)`)
   (`Papers.arxiv_1309_0409.isIndecomposableModule_iff_isLocalRing_end`).
3. **Square-free right modules and quasi-duo characterizations** (Section 1):
   * characterization of `Module.IsSquareFree Rᵐᵒᵖ M` in terms of direct summands `D ≃ₗ[Rᵐᵒᵖ] X × X`
     where `X` is itself a direct summand of `M`
     (`Papers.arxiv_1309_0409.isSquareFree_iff_forall_directSummand_prod`);
   * commutative rings, local rings, factor rings, Yu's Jacobson-radical quotient criterion
     (`S` is quasi-duo iff `S ⧸ J(S)` is quasi-duo), indexed direct products, and the matrix-ring
     dichotomy over a division ring `D`: `Matrix (Fin n) (Fin n) D` is quasi-duo if and only if
     `n = 1` (among nonzero degrees `n ≥ 1`, `Papers.arxiv_1309_0409.matrix_isQuasiDuo_fin_iff`),
     whence any direct product of division rings is quasi-duo
     (`Papers.arxiv_1309_0409.pi_divisionRing_isQuasiDuo`).

## Main declarations

* `Papers.arxiv_1309_0409.isIndecomposableModule_iff_isLocalRing_end`
* `Papers.arxiv_1309_0409.isSquareFree_iff_forall_directSummand_prod`
* `Papers.arxiv_1309_0409.matrix_isQuasiDuo_fin_one`
* `Papers.arxiv_1309_0409.matrix_not_isLeftQuasiDuo_of_two_le`
* `Papers.arxiv_1309_0409.matrix_not_isRightQuasiDuo_of_two_le`
* `Papers.arxiv_1309_0409.matrix_isQuasiDuo_fin_iff`
* `Papers.arxiv_1309_0409.pi_divisionRing_isQuasiDuo`
* `Papers.arxiv_1309_0409.op_isLeftQuasiDuo_and_not_isRightQuasiDuo`

## Source correspondence

* `main.tex`, Section 1 (lines 111–119):
  * Line 112 (Matlis's theorem, Matlis 1958):
    `Papers.arxiv_1309_0409.isIndecomposableModule_iff_isLocalRing_end`.
  * Line 114 (square-free injective right module definition):
    `Module.IsSquareFree`, `Papers.arxiv_1309_0409.isSquareFree_iff_forall_directSummand_prod`.
  * Line 114 (left/right/two-sided quasi-duo rings, commutative and local rings, quotients, Yu's
    theorem, direct products, `M_n(D)` iff `n = 1`, finite products of division rings, and opposite
    symmetry for one-sided counterexamples):
    `Ring.IsLeftQuasiDuo`, `Ring.IsRightQuasiDuo`, `Ring.IsQuasiDuo`,
    `Ring.instIsQuasiDuoOfCommSemiring`, `Ring.isQuasiDuo_of_isLocalRing`,
    `Ring.IsQuasiDuo.of_surjective`, `Ring.isQuasiDuo_quotient_jacobson_iff`,
    `Ring.isQuasiDuo_pi_iff`, `Papers.arxiv_1309_0409.matrix_isQuasiDuo_fin_iff`,
    `Papers.arxiv_1309_0409.pi_divisionRing_isQuasiDuo`,
    `Papers.arxiv_1309_0409.op_isLeftQuasiDuo_and_not_isRightQuasiDuo`.

## Formalization Notes

No statement discrepancies arise in Section 1 (note the implicit standard convention `n ≥ 1` in
"matrix ring `M_n(D)` of degree `n` over a division ring `D`", made explicit as `n ≠ 0` in
`Papers.arxiv_1309_0409.matrix_isQuasiDuo_fin_iff` because in Lean `Matrix (Fin 0) (Fin 0) D` is
the trivial subsingleton ring, which vacuously has no maximal ideals).
-/

public section

namespace Papers.arxiv_1309_0409

universe u v

/-! ### 1. Matlis's Local-Endomorphism Characterization & Square-Free Summand Formulation -/

section RightModules

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- **Matlis's theorem**: an injective right `R`-module `M` is indecomposable if and only if its
endomorphism ring `Module.End Rᵐᵒᵖ M` is a local ring. -/
theorem isIndecomposableModule_iff_isLocalRing_end [Module.Injective Rᵐᵒᵖ M] :
    TauCeti.IsIndecomposableModule Rᵐᵒᵖ M ↔ IsLocalRing (Module.End Rᵐᵒᵖ M) := by
  refine ⟨fun hM ↦ ?_, fun _ ↦ TauCeti.isIndecomposableModule_of_isLocalRing_end⟩
  have := hM.nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  by_cases hker : LinearMap.ker f = ⊥
  · have hf_inj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
    obtain ⟨r, hr⟩ := Module.Injective.out f hf_inj LinearMap.id
    let p : Module.End Rᵐᵒᵖ M := f ∘ₗ r
    have hp : IsIdempotentElem p := by
      ext x
      change f (r (f (r x))) = f (r x)
      rw [hr (r x), LinearMap.id_apply]
    rcases hM.eq_zero_or_eq_one_of_isIdempotentElem hp with hp0 | hp1
    · exfalso
      obtain ⟨x, hx0⟩ := exists_ne (0 : M)
      have hfx : f (r (f x)) = 0 := by
        change p (f x) = 0
        rw [hp0, LinearMap.zero_apply]
      rw [hr x, LinearMap.id_apply] at hfx
      exact hx0 (hf_inj (hfx.trans (map_zero f).symm))
    · have hsurj : Function.Surjective f := fun y ↦ ⟨r y, by
        change p y = y
        rw [hp1, one_apply_eq_self]⟩
      let e : M ≃ₗ[Rᵐᵒᵖ] M := LinearEquiv.ofBijective f ⟨hf_inj, hsurj⟩
      exact Or.inl ⟨⟨f, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
        LinearMap.ext e.symm_apply_apply⟩, rfl⟩
  · obtain ⟨E, K, hcompl, hker_le_E, hess_E⟩ :=
      Module.IsExtending.exists_isCompl_and_isEssential (LinearMap.ker f)
    rcases hM.eq_bot_or_eq_bot hcompl with hE_bot | hK_bot
    · exact absurd (le_bot_iff.mp (hker_le_E.trans hE_bot.le)) hker
    · have hE_top : E = ⊤ := by simpa [hK_bot] using hcompl.sup_eq_top
      have hess_top :
          TauCeti.IsEssential ((LinearMap.ker f).comap (⊤ : Submodule Rᵐᵒᵖ M).subtype) :=
        hE_top ▸ hess_E
      rw [TauCeti.isEssential_comap_subtype_iff] at hess_top
      have hess : TauCeti.IsEssential (LinearMap.ker f) :=
        TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx0 ↦ hess_top x trivial hx0
      have hfJ : f ∈ Ring.jacobson (Module.End Rᵐᵒᵖ M) :=
        Module.End.mem_jacobson_iff_isEssential_ker.mpr hess
      have hu : IsUnit ((1 : Module.End Rᵐᵒᵖ M) + (-1) * f) :=
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hfJ) (-1)
      exact Or.inr (by simpa [sub_eq_add_neg] using hu)

/-- Direct-summand characterization of square-freeness: a right `R`-module `M` is square-free
(`Module.IsSquareFree Rᵐᵒᵖ M`) if and only if it contains no direct summand `D` isomorphic to
`X × X` for a nonzero direct summand `X` of `M`. -/
theorem isSquareFree_iff_forall_directSummand_prod :
    Module.IsSquareFree Rᵐᵒᵖ M ↔
      ∀ D KD X KX : Submodule Rᵐᵒᵖ M,
        IsCompl D KD → IsCompl X KX → Nonempty (D ≃ₗ[Rᵐᵒᵖ] X × X) → X = ⊥ := by
  rw [Module.isSquareFree_iff_forall_isCompl]
  constructor
  · intro h D KD X _ hDK _ he
    exact h D KD X hDK he
  · intro h D KD X hDK ⟨e⟩
    let A : Submodule Rᵐᵒᵖ M :=
      ((LinearMap.inl Rᵐᵒᵖ X X).range.map e.symm.toLinearMap).map D.subtype
    let B : Submodule Rᵐᵒᵖ M :=
      ((LinearMap.inr Rᵐᵒᵖ X X).range.map e.symm.toLinearMap).map D.subtype
    have hAB_disj : Disjoint A B := by
      rw [Submodule.disjoint_def]
      rintro z ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, hzy⟩
      have hxy := e.symm.injective (D.injective_subtype hzy.symm)
      have hx0 : (x : X) = 0 := congrArg Prod.fst hxy
      simp [hx0]
    have hAB_sup : A ⊔ B = D := by
      refine le_antisymm (sup_le (Submodule.map_subtype_le D _) (Submodule.map_subtype_le D _))
        fun z hz ↦ ?_
      let xy := e ⟨z, hz⟩
      have hexy : e.symm (xy.1, xy.2) = ⟨z, hz⟩ := e.symm_apply_apply ⟨z, hz⟩
      have hsum : e.symm (xy.1, 0) + e.symm (0, xy.2) = ⟨z, hz⟩ := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, hexy]
      have hz_eq : D.subtype (e.symm (xy.1, 0)) + D.subtype (e.symm (0, xy.2)) = z :=
        congrArg Subtype.val hsum
      refine hz_eq ▸ Submodule.add_mem_sup ?_ ?_
      · exact ⟨e.symm (xy.1, 0), ⟨(xy.1, 0), ⟨xy.1, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨e.symm (0, xy.2), ⟨(0, xy.2), ⟨xy.2, rfl⟩, rfl⟩, rfl⟩
    have hA_compl : IsCompl A (B ⊔ KD) := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hxA hxBK
        obtain ⟨b, hbB, k, hkK, hbk⟩ := Submodule.mem_sup.mp hxBK
        have hkD : k ∈ D := by
          have hk_eq : k = x - b := eq_sub_of_add_eq' hbk
          rw [hk_eq]
          exact D.sub_mem ((Submodule.map_subtype_le D _) hxA) ((Submodule.map_subtype_le D _) hbB)
        have hk0 : k = 0 := Submodule.disjoint_def.mp hDK.disjoint k hkD hkK
        rw [hk0, add_zero] at hbk
        exact Submodule.disjoint_def.mp hAB_disj x hxA (hbk ▸ hbB)
      · rw [codisjoint_iff_le_sup, top_le_iff, eq_top_iff]
        intro x _
        have hx_top : x ∈ D ⊔ KD := hDK.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨d, hdD, k, hkK, rfl⟩ := Submodule.mem_sup.mp hx_top
        have hdAB : d ∈ A ⊔ B := hAB_sup.symm ▸ hdD
        obtain ⟨a, haA, b, hbB, rfl⟩ := Submodule.mem_sup.mp hdAB
        rw [add_assoc]
        exact Submodule.add_mem_sup haA (Submodule.add_mem_sup hbB hkK)
    let eXA : X ≃ₗ[Rᵐᵒᵖ] A :=
      (LinearEquiv.ofInjective (LinearMap.inl Rᵐᵒᵖ X X) LinearMap.inl_injective) ≪≫ₗ
        ((LinearMap.range (LinearMap.inl Rᵐᵒᵖ X X)).equivMapOfInjective
          e.symm.toLinearMap e.symm.injective) ≪≫ₗ
        (((LinearMap.range (LinearMap.inl Rᵐᵒᵖ X X)).map e.symm.toLinearMap).equivMapOfInjective
          D.subtype D.injective_subtype)
    have hDA : Nonempty (D ≃ₗ[Rᵐᵒᵖ] A × A) := ⟨e.trans (eXA.prodCongr eXA)⟩
    have hA0 : A = ⊥ := h D KD A (B ⊔ KD) hDK hA_compl hDA
    refine (Submodule.eq_bot_iff X).mpr fun x hx ↦ ?_
    let a := eXA ⟨x, hx⟩
    have hmem : (a : M) ∈ (⊥ : Submodule Rᵐᵒᵖ M) := hA0 ▸ a.2
    rw [Submodule.mem_bot] at hmem
    have ha0 : a = 0 := Subtype.ext hmem
    have hx0 : (⟨x, hx⟩ : X) = 0 := eXA.injective (ha0.trans (map_zero eXA).symm)
    exact congrArg Subtype.val hx0

end RightModules

/-! ### 2. Matrix Rings over Division Rings, Finite Products, and Opposite Symmetry -/

section MatrixAndProducts

/-- The `1 × 1` matrix ring over any division ring `D` is isomorphic to `D` (hence local and
quasi-duo). -/
theorem matrix_isQuasiDuo_fin_one (D : Type u) [DivisionRing D] :
    Ring.IsQuasiDuo (Matrix (Fin 1) (Fin 1) D) := by
  let e : D ≃+* Matrix (Fin 1) (Fin 1) D :=
    { toFun := fun d ↦ Matrix.of fun _ _ ↦ d
      invFun := fun M ↦ M 0 0
      left_inv := fun _ ↦ rfl
      right_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl
      map_mul' := fun a b ↦ by
        ext i j
        fin_cases i
        fin_cases j
        change a * b = ∑ k : Fin 1, a * b
        simp
      map_add' := fun _ _ ↦ by ext i j; fin_cases i; fin_cases j; rfl }
  exact (RingEquiv.isQuasiDuo_iff e).mp (Ring.isQuasiDuo_of_isLocalRing D)

/-- For `n ≥ 2` and any nontrivial ring `D`, the matrix ring `Matrix (Fin n) (Fin n) D` is **not**
left quasi-duo. -/
theorem matrix_not_isLeftQuasiDuo_of_two_le {n : ℕ} (hn : 2 ≤ n) (D : Type u) [Ring D]
    [Nontrivial D] : ¬ Ring.IsLeftQuasiDuo (Matrix (Fin n) (Fin n) D) := by
  rw [Ring.isLeftQuasiDuo_iff_forall_exists_mul_add_mul_one_sub_eq_one]
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h10 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨u, v, huv⟩ := h (Matrix.single i₀ i₁ (1 : D)) (Matrix.single i₁ i₀ (1 : D))
  have h00 := congr_fun (congr_fun huv i₀) i₀
  have hprod :
      Matrix.single i₀ i₁ (1 : D) * Matrix.single i₁ i₀ (1 : D) = Matrix.single i₀ i₀ (1 : D) := by
    simp [Matrix.single_mul_single_same]
  rw [hprod] at h00
  have hcol0 : ∀ k : Fin n, (Matrix.single i₀ i₁ (1 : D)) k i₀ = 0 := fun k ↦ by
    rw [Matrix.single_apply, ite_eq_right (fun h' ↦ h10 h'.2)]
  have hcol1 : ∀ k : Fin n,
      (1 - Matrix.single i₀ i₀ (1 : D) : Matrix (Fin n) (Fin n) D) k i₀ = 0 := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk; simp [Matrix.single]
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hk, Matrix.single_apply,
        ite_eq_right (fun h' ↦ hk h'.1.symm), sub_self]
  simp only [Matrix.add_apply, Matrix.mul_apply, hcol0, hcol1, mul_zero, Finset.sum_const_zero,
    add_zero, Matrix.one_apply_eq] at h00
  exact zero_ne_one h00

/-- For `n ≥ 2` and any nontrivial ring `D`, the matrix ring `Matrix (Fin n) (Fin n) D` is **not**
right quasi-duo. -/
theorem matrix_not_isRightQuasiDuo_of_two_le {n : ℕ} (hn : 2 ≤ n) (D : Type u) [Ring D]
    [Nontrivial D] : ¬ Ring.IsRightQuasiDuo (Matrix (Fin n) (Fin n) D) := by
  rw [Ring.isRightQuasiDuo_iff_forall_exists_mul_add_one_sub_mul_eq_one]
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h10 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨u, v, huv⟩ := h (Matrix.single i₁ i₀ (1 : D)) (Matrix.single i₀ i₁ (1 : D))
  have h00 := congr_fun (congr_fun huv i₀) i₀
  have hprod :
      Matrix.single i₀ i₁ (1 : D) * Matrix.single i₁ i₀ (1 : D) = Matrix.single i₀ i₀ (1 : D) := by
    simp [Matrix.single_mul_single_same]
  rw [hprod] at h00
  have hrow0 : ∀ k : Fin n, (Matrix.single i₁ i₀ (1 : D)) i₀ k = 0 := fun k ↦ by
    rw [Matrix.single_apply, ite_eq_right (fun h' ↦ h10 h'.1)]
  have hrow1 : ∀ k : Fin n,
      (1 - Matrix.single i₀ i₀ (1 : D) : Matrix (Fin n) (Fin n) D) i₀ k = 0 := fun k ↦ by
    by_cases hk : i₀ = k
    · subst hk; simp [Matrix.single]
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hk, Matrix.single_apply,
        ite_eq_right (fun h' ↦ hk h'.2), sub_self]
  simp only [Matrix.add_apply, Matrix.mul_apply, hrow0, hrow1, zero_mul, Finset.sum_const_zero,
    add_zero, Matrix.one_apply_eq] at h00
  exact zero_ne_one h00

/-- Matrix-ring dichotomy: for any division ring `D` and positive degree `n ≠ 0`, the matrix ring
`Matrix (Fin n) (Fin n) D` is quasi-duo if and only if `n = 1`. -/
theorem matrix_isQuasiDuo_fin_iff {n : ℕ} (hn : n ≠ 0) (D : Type u) [DivisionRing D] :
    Ring.IsQuasiDuo (Matrix (Fin n) (Fin n) D) ↔ n = 1 := by
  constructor
  · intro h
    by_contra hne1
    have hn2 : 2 ≤ n := by omega
    exact matrix_not_isLeftQuasiDuo_of_two_le hn2 D h.toIsLeftQuasiDuo
  · rintro rfl
    exact matrix_isQuasiDuo_fin_one D

/-- Any indexed direct product of division rings is quasi-duo. -/
theorem pi_divisionRing_isQuasiDuo {ι : Type v} (D : ι → Type u) [∀ i, DivisionRing (D i)] :
    Ring.IsQuasiDuo (∀ i, D i) :=
  (Ring.isQuasiDuo_pi_iff D).mpr fun i ↦ Ring.isQuasiDuo_of_isLocalRing (D i)

/-- Opposite-ring symmetry for one-sided quasi-duo rings: if a ring `R` is right quasi-duo and
not left quasi-duo, then `Rᵐᵒᵖ` is left quasi-duo and not right quasi-duo. -/
theorem op_isLeftQuasiDuo_and_not_isRightQuasiDuo {R : Type u} [Ring R]
    (hR : Ring.IsRightQuasiDuo R) (hnL : ¬ Ring.IsLeftQuasiDuo R) :
    Ring.IsLeftQuasiDuo Rᵐᵒᵖ ∧ ¬ Ring.IsRightQuasiDuo Rᵐᵒᵖ :=
  ⟨Ring.isLeftQuasiDuo_mop_iff.mpr hR, fun hRop ↦ hnL (Ring.isRightQuasiDuo_mop_iff.mp hRop)⟩

end MatrixAndProducts

end Papers.arxiv_1309_0409
