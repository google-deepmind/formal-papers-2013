module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorin Popescu, Andrei Zarojanu, "Depth of
   some special monomial ideals", arXiv:1301.5171, https://arxiv.org/abs/1301.5171. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RingTheory.GradedResolution.MonomialDepth
public import PaperLib.RingTheory.StanleyDepth.Basic
public import PaperLib.RingTheory.StanleyDepth.IntervalPartition

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import PaperLib.RingTheory.GradedResolution.SubquotientDepth
import PaperLib.RingTheory.GradedResolution.SubquotientHilbert
import PaperLib.RingTheory.StanleyDepth.DegreeTruncation
import Mathlib.Combinatorics.Hall.Finite
import Papers.arxiv_1301_5171.BipartiteMatching
import TauCeti.RingTheory.Depth.Basic

/-!
# Coordinate-Quotient Grade and Hall--Hilbert Stanley-Depth Descent

This module proves the coordinate-quotient grade formula and the three Hall--Hilbert poset-descent
lemmas used in the proof of the main theorem of Popescu--Zarojanu (*Depth of some special
monomial ideals*):

- `Papers.arxiv_1301_5171.depth_idealOfVars_quotient_coordVarIdeal_compl`: exact grade formula
  `depth_𝔪 (S ⧸ coordVarIdeal K {v | v ∉ u}) = u.card`.
- `Papers.arxiv_1301_5171.succ_le_stanleyDepth_of_succ_le_depth`: Hall--Hilbert Stanley-depth
  descent step from `(k + 1 : ℕ∞) ≤ depth_𝔪 (I / J)` to `(k + 1 : ℕ∞) ≤ stanleyDepth (I / J)`.
- `Papers.arxiv_1301_5171.depth_subquotient_Iu_sup_J_eq`: exact grade formula
  `depth_𝔪 (I / (I ⊓ (I_u ⊔ J))) = d + 1` for the poset-complement ideal `I_u`.
- `Papers.arxiv_1301_5171.exists_intervalPartition_of_hall_descent`: explicit interval partition
  of `P(I \ J)` of decomposition Stanley depth at least `d + 2` built from a Hall-descent
  diamond and matching.
-/

public section

namespace Papers.arxiv_1301_5171

open MvPolynomial

/-! ### 1. Coordinate-quotient grade formula and subquotient exact-sequence helpers -/

section Helpers

private lemma depth_map_ringHom_eq.{w} {A B M N : Type w} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (f : A →+* B) (I : Ideal A) (J : Ideal B) (hIJ : I.map f = J)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Module.Finite B N]
    (φ : M ≃+ N) (hsmul : ∀ (a : A) (m : M), φ (a • m) = f a • φ m) :
    Ideal.depth I (ModuleCat.of A M) = Ideal.depth J (ModuleCat.of B N) := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Module A N := Module.compHom N f
  let _ : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φL : M ≃ₗ[A] N := { φ with map_smul' := hsmul }
  subst hIJ
  exact (Ideal.depth_eq_of_linearEquiv I φL).trans (Ideal.depth_restrictScalars_eq_map I)

private lemma mem_span_squarefreeMonomial_iff {K V : Type*} [CommSemiring K] [Nontrivial K]
    (S : Set (Finset V)) (w : Finset V) :
    squarefreeMonomial K w ∈ Ideal.span ((squarefreeMonomial K) '' S) ↔
      ∃ w' ∈ S, w' ⊆ w := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨w', hw', hsub⟩ ↦ ?_⟩
  · have hsp : Ideal.span ((squarefreeMonomial K) '' S) =
        Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' (finsetExp '' S)) := by
      congr 1; ext p
      simp only [Set.mem_image, exists_exists_and_eq_and,
        squarefreeMonomial_eq_monomial_finsetExp]
    rw [hsp, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image] at h
    have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : K)).support := by
      rw [support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨α, ⟨w', hw', rfl⟩, hle⟩ := h (finsetExp w) hsupp
    have hsub := finsetExp_le_iff.mp hle
    rw [support_finsetExp, Finset.coe_subset] at hsub
    exact ⟨w', hw', hsub⟩
  · obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset K hsub
    rw [hq]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨w', hw', rfl⟩)

private lemma subquotient_exact_of_le {K V : Type*} [CommRing K]
    {I I' J : Ideal (MvPolynomial V K)} (hI'I : I' ≤ I) :
    let S := MvPolynomial V K
    let Jsub : Submodule S I := Submodule.comap I.subtype (J : Submodule S S)
    let Jsub' : Submodule S I' := Submodule.comap I'.subtype (J : Submodule S S)
    let IuJsub : Submodule S I :=
      Submodule.comap I.subtype ((I' ⊔ J : Ideal S) : Submodule S S)
    let first : (I' ⧸ Jsub') →ₗ[S] (I ⧸ Jsub) :=
      Submodule.liftQ Jsub' (Jsub.mkQ.comp (Submodule.inclusion hI'I)) fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hx
    let second : (I ⧸ Jsub) →ₗ[S] (I ⧸ IuJsub) :=
      Submodule.factor (Submodule.comap_mono (le_sup_right : J ≤ I' ⊔ J))
    Function.Exact first second ∧ Function.Injective first ∧ Function.Surjective second := by
  intro S Jsub Jsub' IuJsub first second
  refine ⟨fun x ↦ ?_, ?_, Submodule.factor_surjective _⟩
  · induction x using Submodule.Quotient.induction_on with | H a =>
    change IuJsub.mkQ a = 0 ↔ ∃ y, first y = Jsub.mkQ a
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_sup]
    refine ⟨fun ⟨u, huI', j, hjJ, huja⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · refine ⟨Submodule.Quotient.mk ⟨u, huI'⟩, ?_⟩
      change (Submodule.Quotient.mk ⟨u, hI'I huI'⟩ : I ⧸ Jsub) = Submodule.Quotient.mk a
      rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
      change u - a.1 ∈ J
      have heq : u - a.1 = -j := by rw [← huja]; ring
      rw [heq]; exact J.neg_mem hjJ
    · induction y using Submodule.Quotient.induction_on with | H u =>
      change (Submodule.Quotient.mk ⟨u.1, hI'I u.2⟩ : I ⧸ Jsub) = Submodule.Quotient.mk a at hy
      rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype] at hy
      change u.1 - a.1 ∈ J at hy
      exact ⟨u.1, u.2, a.1 - u.1, by simpa using J.neg_mem hy, by ring⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | H a =>
    change Jsub.mkQ ⟨a.1, hI'I a.2⟩ = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx

end Helpers

/-- Over any field `K` and finite variable type `V`, the grade of
`S ⧸ coordVarIdeal K {v | v ∉ u}` at the homogeneous maximal ideal `idealOfVars V K` equals
`u.card`. -/
theorem depth_idealOfVars_quotient_coordVarIdeal_compl {K V : Type*} [Field K] [Finite V]
    (u : Finset V) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ coordVarIdeal K {v : V | v ∉ u})) =
      (u.card : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := MvPolynomial V K
  let Vu := {v : V // v ∈ u}
  let Su := MvPolynomial Vu K
  let evAlg : S →ₐ[K] Su :=
    aeval fun v : V ↦ if hv : v ∈ u then (X ⟨v, hv⟩ : Su) else 0
  let ev : S →+* Su := evAlg.toRingHom
  let ιAlg : Su →ₐ[K] S := rename Subtype.val
  let ι : Su →+* S := ιAlg.toRingHom
  have hev_C (c : K) : ev (C c) = C c := by
    change evAlg (C c) = C c
    rw [aeval_C, MvPolynomial.algebraMap_eq]
  have hev_X_mem {v : V} (hv : v ∈ u) : ev (X v) = X ⟨v, hv⟩ := by
    change evAlg (X v) = X ⟨v, hv⟩
    rw [aeval_X]
    split_ifs
    rfl
  have hev_X_notMem {v : V} (hv : v ∉ u) : ev (X v) = 0 := by
    change evAlg (X v) = 0
    rw [aeval_X]
    split_ifs
    rfl
  have hι_C (c : K) : ι (C c) = C c := by
    change ιAlg (C c) = C c
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  have hι_X (w : Vu) : ι (X w) = X w.1 := rename_X _ w
  have hev_ι : ev.comp ι = RingHom.id Su :=
    MvPolynomial.ringHom_ext
      (fun c ↦ by rw [RingHom.comp_apply, RingHom.id_apply, hι_C, hev_C])
      fun ⟨v, hv⟩ ↦ by rw [RingHom.comp_apply, RingHom.id_apply, hι_X, hev_X_mem hv]
  have hev_surj : Function.Surjective ev := fun y ↦ ⟨ι y, RingHom.congr_fun hev_ι y⟩
  have hker : RingHom.ker ev = coordVarIdeal K {v : V | v ∉ u} := by
    have hsub : ∀ f : S, f - ι (ev f) ∈ coordVarIdeal K {v : V | v ∉ u} := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c =>
        rw [hev_C, hι_C, sub_self]
        exact Submodule.zero_mem _
      | add p q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]
        exact Submodule.add_mem _ hp hq
      | mul_X p v hp =>
        by_cases hv : v ∈ u
        · rw [map_mul, map_mul, hev_X_mem hv, hι_X, ← sub_mul]
          exact Ideal.mul_mem_right _ _ hp
        · rw [map_mul, hev_X_notMem hv, mul_zero, map_zero, sub_zero, coordVarIdeal_def]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, hv, rfl⟩)
    refine le_antisymm (fun f hf ↦ ?_) (by
      rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      exact hev_X_notMem hv)
    rw [RingHom.mem_ker] at hf
    simpa [hf] using hsub f
  let eRing : (S ⧸ coordVarIdeal K {v : V | v ∉ u}) ≃+* Su :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hev_surj)
  have hsmul : ∀ (a : S) (m : S ⧸ coordVarIdeal K {v : V | v ∉ u}),
      eRing.toAddEquiv (a • m) = ev a • eRing.toAddEquiv m := by
    intro a m
    induction m using Submodule.Quotient.induction_on with | H b =>
    change eRing (Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b) =
      ev a * eRing (Ideal.Quotient.mk _ b)
    rw [map_mul]
    congr 1
  have hmap : (idealOfVars V K).map ev = idealOfVars Vu K := by
    change (Ideal.span (Set.range (X : V → S))).map ev =
      Ideal.span (Set.range (X : Vu → Su))
    rw [Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      by_cases hv : v ∈ u
      · rw [hev_X_mem hv]
        exact Ideal.subset_span ⟨⟨v, hv⟩, rfl⟩
      · rw [hev_X_notMem hv]
        exact Ideal.zero_mem _
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      exact Ideal.subset_span ⟨X v, ⟨v, rfl⟩, hev_X_mem hv⟩
  rw [depth_map_ringHom_eq ev (idealOfVars V K) (idealOfVars Vu K) hmap eRing.toAddEquiv hsmul,
    depth_idealOfVars_self, Fintype.card_coe]

/-! ### 2. Hall-Hilbert Stanley-depth descent lemmas -/

/-- **Hall-Hilbert Stanley-depth descent step**: if `J ≤ I` are squarefree monomial ideals such
that every squarefree monomial in `I \ J` has degree at least `k` and
`(k + 1 : ℕ∞) ≤ depth_𝔪 (I / J)`, then `(k + 1 : ℕ∞) ≤ stanleyDepth (I / J)`. -/
theorem succ_le_stanleyDepth_of_succ_le_depth {K V : Type*} [Field K] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) (hJI : J ≤ I) {k : ℕ}
    (hk : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → k ≤ w.card)
    (hdepth : ((k + 1 : ℕ) : ℕ∞) ≤ (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
          Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
            (J : Submodule (MvPolynomial V K) (MvPolynomial V K))))) :
    ((k + 1 : ℕ) : ℕ∞) ≤ stanleyDepth (quotientMultigradedPiece
      (submoduleMultigradedPiece (multigradedPiece K V)
        (I : Submodule (MvPolynomial V K) (MvPolynomial V K)))
      (Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
        (J : Submodule (MvPolynomial V K) (MvPolynomial V K)))) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [succ_le_stanleyDepth_monomialSubquotient_iff hI hJ hk]
  let Pk : Finset (Finset V) := Finset.univ.filter fun w ↦
    squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = k
  let N : ↥Pk → Finset (Finset V) := fun b ↦ Finset.univ.filter fun c ↦
    squarefreeMonomial K c ∈ I ∧ squarefreeMonomial K c ∉ J ∧ b.1 ⊆ c ∧ c.card = k + 1
  have hhall : ∀ T : Finset ↥Pk, T.card ≤ (T.biUnion N).card := by
    intro T
    let Ts : Finset (Finset V) := T.image Subtype.val
    let I_T : Ideal (MvPolynomial V K) := Ideal.span ((squarefreeMonomial K) '' (Ts : Set _))
    have hI_T : IsSquarefreeMonomialIdeal I_T := isSquarefreeMonomialIdeal_span_image _
    have hI_T_le : I_T ≤ I := Ideal.span_le.mpr <| by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨⟨w', hw'⟩, _, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hw').2.1
    obtain ⟨hex, hinj, hsurj⟩ := subquotient_exact_of_le (J := J) hI_T_le
    have hdepth_quot : (k : ℕ∞) ≤ (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K)
        ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
          Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
            ((I_T ⊔ J : Ideal (MvPolynomial V K)) :
              Submodule (MvPolynomial V K) (MvPolynomial V K)))) :=
      depth_idealOfVars_subquotient_ge_of_squarefree_degree_ge k hI (hI_T.sup hJ)
        (sup_le hI_T_le hJI) fun w hwI hwIJ ↦ hk w hwI fun hwJ ↦ hwIJ (Ideal.mem_sup_right hwJ)
    have hdepth_T : ((k + 1 : ℕ) : ℕ∞) ≤ (idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          ((I_T : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
            Submodule.comap (I_T : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
              (J : Submodule (MvPolynomial V K) (MvPolynomial V K)))) := by
      refine le_trans (le_inf hdepth ?_)
        (Ideal.depth_min_snd_trd_add_one_le_fst_of_exact (idealOfVars V K) _ _ hex hinj hsurj)
      simpa [Nat.cast_add, Nat.cast_one] using add_le_add_right hdepth_quot 1
    have hcard_nc := ncard_card_eq_le_succ_of_succ_le_depth hI_T hJ
      (fun w hwT hwJ ↦ hk w (hI_T_le hwT) hwJ) hdepth_T
    have hleft_eq : {w : Finset V |
        squarefreeMonomial K w ∈ I_T ∧ squarefreeMonomial K w ∉ J ∧ w.card = k} =
        (Ts : Set (Finset V)) := by
      ext w
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, I_T, mem_span_squarefreeMonomial_iff]
      refine ⟨fun ⟨⟨b, hbTs, hbw⟩, _, hwc⟩ ↦ ?_, fun hwTs ↦ ?_⟩
      · obtain ⟨⟨b', hb'Pk⟩, _, rfl⟩ := Finset.mem_image.mp hbTs
        have hbc := (Finset.mem_filter.mp hb'Pk).2.2.2
        rwa [← Finset.eq_of_subset_of_card_le hbw (by rw [hbc, hwc])]
      · obtain ⟨⟨b', hb'Pk⟩, _, rfl⟩ := Finset.mem_image.mp hwTs
        have hb' := (Finset.mem_filter.mp hb'Pk).2
        exact ⟨⟨b', hwTs, Finset.Subset.rfl⟩, hb'.2.1, hb'.2.2⟩
    have hright_sub : {w : Finset V |
        squarefreeMonomial K w ∈ I_T ∧ squarefreeMonomial K w ∉ J ∧ w.card = k + 1} ⊆
        ((T.biUnion N : Finset (Finset V)) : Set (Finset V)) := by
      intro w ⟨hwT, hwJ, hwc⟩
      have hwT' := hwT
      rw [mem_span_squarefreeMonomial_iff] at hwT
      obtain ⟨b, hbTs, hbw⟩ := hwT
      obtain ⟨b', hb'T, rfl⟩ := Finset.mem_image.mp hbTs
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨b', hb'T, Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, hI_T_le hwT', hwJ, hbw, hwc⟩⟩
    rw [hleft_eq, Set.ncard_coe_finset] at hcard_nc
    have hle_bi := (Set.ncard_le_ncard hright_sub (T.biUnion N).finite_toSet).trans_eq
      (Set.ncard_coe_finset _)
    have hTs_card : Ts.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
    exact hTs_card ▸ hcard_nc.trans hle_bi
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hhall
  let φ : Finset V → Finset V := fun w ↦ if hw : w ∈ Pk then f ⟨w, hw⟩ else w
  have hφ_apply {w : Finset V} (hw : w ∈ Pk) : φ w = f ⟨w, hw⟩ := by
    dsimp only [φ]
    split_ifs
    rfl
  refine ⟨φ, ?_, fun w hwI hwJ hwk ↦ ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [Set.mem_ofPred_eq] at hw₁ hw₂
    have h1 : w₁ ∈ Pk := Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw₁⟩
    have h2 : w₂ ∈ Pk := Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, hw₂⟩
    rw [hφ_apply h1, hφ_apply h2] at heq
    exact congrArg Subtype.val (hfinj heq)
  · have hwPk : w ∈ Pk := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwI, hwJ, hwk⟩
    have hmem := Finset.mem_filter.mp (hf ⟨w, hwPk⟩)
    rw [hφ_apply hwPk]
    exact hmem.2

/-- **Poset-complement grade formula**: if `u_f ⊆ u` in `P(I \ J)` with `u_f` the unique
degree-`d` element of `P(I \ J)` and `u.card = d + 1`, and `I_u` is generated by all squarefree
monomials of `P(I \ J) \ {u_f, u}`, then `depth_𝔪 (I / (I ⊓ (I_u ⊔ J))) = d + 1`. -/
theorem depth_subquotient_Iu_sup_J_eq {K V : Type*} [Field K] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) {d : ℕ} {u_f u : Finset V}
    (hu_fI : squarefreeMonomial K u_f ∈ I)
    (huJ : squarefreeMonomial K u ∉ J) (huc : u.card = d + 1) (hu_sub : u_f ⊆ u)
    (hd : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → d ≤ w.card)
    (huniq : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J →
      w.card = d → w = u_f) :
    let S := MvPolynomial V K
    let Iu : Ideal S := Ideal.span ((squarefreeMonomial K) ''
      {w : Finset V | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧
        w ≠ u_f ∧ w ≠ u})
    (idealOfVars V K).depth (ModuleCat.of S ((I : Submodule S S) ⧸
        Submodule.comap (I : Submodule S S).subtype ((Iu ⊔ J : Ideal S) : Submodule S S))) =
      ((d + 1 : ℕ) : ℕ∞) := by
  classical
  intro S Iu
  let IuJ : Ideal S := Iu ⊔ J
  let IuJsub : Submodule S I := Submodule.comap I.subtype (IuJ : Submodule S S)
  have hIu : IsSquarefreeMonomialIdeal Iu := isSquarefreeMonomialIdeal_span_image _
  have hIuJ : IsSquarefreeMonomialIdeal IuJ := hIu.sup hJ
  let mulUf : S →ₗ[S] I :=
    { toFun := fun f ↦ ⟨f * squarefreeMonomial K u_f, I.mul_mem_left f hu_fI⟩
      map_add' := fun f g ↦ Subtype.ext (add_mul f g _)
      map_smul' := fun r f ↦ Subtype.ext (mul_assoc r f _) }
  let φ : S →ₗ[S] (I ⧸ IuJsub) := IuJsub.mkQ.comp mulUf
  have hsurj : Function.Surjective φ := by
    intro y
    induction y using Submodule.Quotient.induction_on with | H x =>
    have hxI : x.1 ∈ I := x.2
    have hmon : ∀ (α : V →₀ ℕ) (hα : α ∈ x.1.support),
        ∃ f : S, φ f = Submodule.Quotient.mk ⟨monomial α (1 : K),
          hI.isMonomialIdeal.mem_iff.mp hxI α hα⟩ := by
      intro α hα
      have hαI : monomial α (1 : K) ∈ I := hI.isMonomialIdeal.mem_iff.mp hxI α hα
      have hsuppI : squarefreeMonomial K α.support ∈ I :=
        hI.monomial_one_mem_iff_squarefreeMonomial_mem.mp hαI
      by_cases hsuppJ : squarefreeMonomial K α.support ∈ J
      · refine ⟨0, ?_⟩
        rw [map_zero]; symm
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        exact Ideal.mem_sup_right (hJ.monomial_one_mem_iff_squarefreeMonomial_mem.mpr hsuppJ)
      · by_cases huf : α.support = u_f
        · have hle : finsetExp u_f ≤ α := finsetExp_le_iff.mpr (by rw [huf])
          obtain ⟨δ, hδ⟩ := exists_add_of_le hle
          refine ⟨monomial δ (1 : K), ?_⟩
          change IuJsub.mkQ (mulUf (monomial δ (1 : K))) = _
          rw [Submodule.mkQ_apply]
          congr 1; apply Subtype.ext
          change monomial δ (1 : K) * squarefreeMonomial K u_f = monomial α (1 : K)
          rw [squarefreeMonomial_eq_monomial_finsetExp, monomial_mul_monomial, one_mul,
            add_comm, ← hδ]
        · by_cases hu_eq : α.support = u
          · have hle : finsetExp u_f ≤ α :=
              finsetExp_le_iff.mpr (Finset.coe_subset.mpr (hu_eq ▸ hu_sub))
            obtain ⟨δ, hδ⟩ := exists_add_of_le hle
            refine ⟨monomial δ (1 : K), ?_⟩
            change IuJsub.mkQ (mulUf (monomial δ (1 : K))) = _
            rw [Submodule.mkQ_apply]
            congr 1; apply Subtype.ext
            change monomial δ (1 : K) * squarefreeMonomial K u_f = monomial α (1 : K)
            rw [squarefreeMonomial_eq_monomial_finsetExp, monomial_mul_monomial, one_mul,
              add_comm, ← hδ]
          · have hmem_Iu : squarefreeMonomial K α.support ∈ Iu :=
              Ideal.subset_span ⟨α.support, ⟨hsuppI, hsuppJ, huf, hu_eq⟩, rfl⟩
            refine ⟨0, ?_⟩
            rw [map_zero]; symm
            rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
            exact Ideal.mem_sup_left
              (hIu.monomial_one_mem_iff_squarefreeMonomial_mem.mpr hmem_Iu)
    choose g hg using hmon
    refine ⟨∑ α ∈ x.1.support.attach, (C (x.1.coeff α.1) : S) • g α.1 α.2, ?_⟩
    rw [map_sum]
    have hsum' : x = ∑ α ∈ x.1.support.attach, (C (x.1.coeff α.1) : S) •
        (⟨monomial α.1 (1 : K), hI.isMonomialIdeal.mem_iff.mp hxI α.1 α.2⟩ : I) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [SetLike.val_smul, smul_eq_mul, C_mul_monomial, mul_one]
      conv_lhs => rw [x.1.as_sum]
      exact (Finset.sum_attach x.1.support fun α ↦ monomial α (x.1.coeff α)).symm
    conv_rhs =>
      rw [hsum']
      change IuJsub.mkQ _
      rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, map_smul, hg α.1 α.2]
    rfl
  have hker : LinearMap.ker φ = coordVarIdeal K {v : V | v ∉ u} := by
    refine le_antisymm ?_ ?_
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      change IuJsub.mkQ (mulUf f) = 0 at hf
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.coe_subtype] at hf
      change f * squarefreeMonomial K u_f ∈ IuJ at hf
      rw [mem_coordVarIdeal_iff]
      intro α hα
      have hc_ne : f.coeff α ≠ 0 := mem_support_iff.mp hα
      have hcoeff : (f * squarefreeMonomial K u_f).coeff (α + finsetExp u_f) = f.coeff α := by
        rw [squarefreeMonomial_eq_monomial_finsetExp, mul_comm, add_comm α, coeff_monomial_mul]
        simp
      have hsupp : α + finsetExp u_f ∈ (f * squarefreeMonomial K u_f).support := by
        rw [mem_support_iff, hcoeff]; exact hc_ne
      have hmon := hIuJ.isMonomialIdeal.mem_iff.mp hf _ hsupp
      rw [hIuJ.monomial_one_mem_iff_squarefreeMonomial_mem] at hmon
      by_contra! hsub
      have hsupp_sub : (α + finsetExp u_f).support ⊆ u := by
        intro v hv
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hv
        by_cases hvu : v ∈ u
        · exact hvu
        · have hv1 : α v = 0 := hsub v hvu
          have hv2 : finsetExp u_f v = 0 := by
            rw [finsetExp_apply, ite_eq_right_iff.mpr fun h ↦ absurd (hu_sub h) hvu]
          omega
      obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset K hsupp_sub
      have hu_mem : squarefreeMonomial K u ∈ IuJ := hq ▸ IuJ.mul_mem_right q hmon
      rw [squarefreeMonomial_eq_monomial_finsetExp] at hu_mem
      rcases (hIu.isMonomialIdeal.monomial_mem_sup_iff hJ.isMonomialIdeal).mp hu_mem with
        hu_Iu | hu_J
      · rw [← squarefreeMonomial_eq_monomial_finsetExp, mem_span_squarefreeMonomial_iff] at hu_Iu
        obtain ⟨w, ⟨hwI, hwJ, hwuf, hwu⟩, hwu_sub⟩ := hu_Iu
        have hdw : d ≤ w.card := hd w hwI hwJ
        have hne_d : w.card ≠ d := fun heq ↦ hwuf (huniq w hwI hwJ heq)
        have hle_u : u.card ≤ w.card := by omega
        exact hwu (Finset.eq_of_subset_of_card_le hwu_sub hle_u)
      · rw [← squarefreeMonomial_eq_monomial_finsetExp] at hu_J
        exact huJ hu_J
    · rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change IuJsub.mkQ (mulUf (X v)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.coe_subtype]
      change X v * squarefreeMonomial K u_f ∈ IuJ
      have hv_uf : v ∉ u_f := fun h ↦ hv (hu_sub h)
      rw [← squarefreeMonomial_insert (R := K) hv_uf]
      by_cases hJmem : squarefreeMonomial K (insert v u_f) ∈ J
      · exact Ideal.mem_sup_right hJmem
      · refine Ideal.mem_sup_left (Ideal.subset_span ⟨insert v u_f, ?_, rfl⟩)
        refine ⟨?_, hJmem, fun h ↦ hv_uf (h ▸ Finset.mem_insert_self v u_f),
          fun h ↦ hv (h ▸ Finset.mem_insert_self v u_f)⟩
        obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset K (Finset.subset_insert v u_f)
        exact hq ▸ I.mul_mem_right q hu_fI
  let e : (S ⧸ coordVarIdeal K {v : V | v ∉ u}) ≃ₗ[S] (I ⧸ IuJsub) :=
    (Submodule.quotEquivOfEq _ (LinearMap.ker φ) hker.symm).trans
      (φ.quotKerEquivOfSurjective hsurj)
  rw [← Ideal.depth_eq_of_linearEquiv (idealOfVars V K) e,
    depth_idealOfVars_quotient_coordVarIdeal_compl u, huc]

/-- **Interval partition from Hall-descent matching**: given the Hall-descent diamond
`{u_f, u, v, c} ⊆ P(I \ J)` of degrees `d, d + 1, d + 1, d + 2` and an injective matching `M'`
from `(B \ {u, v})` into `(C \ {c})`, constructs an interval partition of `P(I \ J)` with
decomposition Stanley depth at least `d + 2`. -/
theorem exists_intervalPartition_of_hall_descent {K V : Type*} [Field K] [Finite V]
    [DecidableEq V] {I J : Ideal (MvPolynomial V K)} {d : ℕ}
    (hd : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → d ≤ w.card)
    {u_f u v c : Finset V}
    (huniq : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J →
      w.card = d → w = u_f)
    (huf_I : squarefreeMonomial K u_f ∈ I) (hc_nJ : squarefreeMonomial K c ∉ J)
    (huf_c : u_f.card = d) (hu_c : u.card = d + 1) (hv_c : v.card = d + 1) (hc_c : c.card = d + 2)
    (huv : u ≠ v) (huc : u ⊆ c) (hvc : v ⊆ c) (huf_u : u_f ⊆ u) (huf_v : u_f ⊆ v)
    (B C : Finset (Finset V))
    (hB_def : ∀ w, w ∈ B ↔ squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧
      w.card = d + 1)
    (hC_def : ∀ w, w ∈ C ↔ squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧
      w.card = d + 2)
    {M' : Finset V → Finset V} (hM'_inj : Set.InjOn M' ↑((B.erase u).erase v))
    (hM'_mem : ∀ b ∈ (B.erase u).erase v, M' b ∈ C.erase c ∧ b ⊆ M' b) :
    ∃ (r : ℕ) (u_p v_p : Fin r → Finset V),
      IsIntervalPartition {w : Finset V | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J}
        u_p v_p ∧ ((d + 2 : ℕ) : ℕ∞) ≤ decompStanleyDepth v_p := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P : Set (Finset V) :=
    {w : Finset V | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J}
  let Pfin : Finset (Finset V) := Finset.univ.filter (· ∈ P)
  let B' : Finset (Finset V) := (B.erase u).erase v
  let S₀ : Finset (Finset V) := {u_f, u, v, c}
  let matched : Finset (Finset V) := B'.image M'
  let Prem : Finset (Finset V) := (Pfin \ S₀) \ (B' ∪ matched)
  have huf_sub_c : u_f ⊆ c := huf_u.trans huc
  have hinterval_S₀ : ∀ t : Finset V, u_f ⊆ t → t ⊆ c → t = u_f ∨ t = u ∨ t = v ∨ t = c := by
    intro t huft htc
    have hc1 : d ≤ t.card := huf_c ▸ Finset.card_le_card huft
    have hc2 : t.card ≤ d + 2 := hc_c ▸ Finset.card_le_card htc
    have hcases : t.card = d ∨ t.card = d + 1 ∨ t.card = d + 2 := by omega
    rcases hcases with htd | htd1 | htd2
    · exact Or.inl (Finset.eq_of_subset_of_card_le huft (by rw [huf_c, htd])).symm
    · right
      have hdiff_u : (u \ u_f).card = 1 := by
        rw [Finset.card_sdiff_of_subset huf_u, hu_c, huf_c]; omega
      have hdiff_v : (v \ u_f).card = 1 := by
        rw [Finset.card_sdiff_of_subset huf_v, hv_c, huf_c]; omega
      have hdiff_t : (t \ u_f).card = 1 := by
        rw [Finset.card_sdiff_of_subset huft, htd1, huf_c]; omega
      have hdiff_c : (c \ u_f).card = 2 := by
        rw [Finset.card_sdiff_of_subset huf_sub_c, hc_c, huf_c]; omega
      obtain ⟨xu, hxu⟩ := Finset.card_eq_one.mp hdiff_u
      obtain ⟨xv, hxv⟩ := Finset.card_eq_one.mp hdiff_v
      obtain ⟨xt, hxt⟩ := Finset.card_eq_one.mp hdiff_t
      have hxu_c : xu ∈ c \ u_f := Finset.sdiff_subset_sdiff huc Finset.Subset.rfl
        (hxu ▸ Finset.mem_singleton_self xu)
      have hxv_c : xv ∈ c \ u_f := Finset.sdiff_subset_sdiff hvc Finset.Subset.rfl
        (hxv ▸ Finset.mem_singleton_self xv)
      have hxt_c : xt ∈ c \ u_f := Finset.sdiff_subset_sdiff htc Finset.Subset.rfl
        (hxt ▸ Finset.mem_singleton_self xt)
      have hxuv : xu ≠ xv := fun heq ↦ huv <| by
        have h1 : u = u_f ∪ (u \ u_f) := (Finset.union_sdiff_of_subset huf_u).symm
        have h2 : v = u_f ∪ (v \ u_f) := (Finset.union_sdiff_of_subset huf_v).symm
        rw [h1, h2, hxu, hxv, heq]
      have hc_eq : c \ u_f = {xu, xv} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hxu_c, Finset.singleton_subset_iff.mpr hxv_c⟩)
        (by rw [Finset.card_pair hxuv, hdiff_c])).symm
      rw [hc_eq, Finset.mem_insert, Finset.mem_singleton] at hxt_c
      have htu : t = u_f ∪ {xt} := by rw [← hxt]; exact (Finset.union_sdiff_of_subset huft).symm
      have hu_eq : u = u_f ∪ {xu} := by
        rw [← hxu]; exact (Finset.union_sdiff_of_subset huf_u).symm
      have hv_eq : v = u_f ∪ {xv} := by
        rw [← hxv]; exact (Finset.union_sdiff_of_subset huf_v).symm
      rcases hxt_c with rfl | rfl
      · exact Or.inl (htu.trans hu_eq.symm)
      · exact Or.inr (Or.inl (htu.trans hv_eq.symm))
    · exact Or.inr (Or.inr (Or.inr (Finset.eq_of_subset_of_card_le htc (by rw [hc_c, htd2]))))
  have hinterval_pair : ∀ b ∈ B', ∀ t : Finset V, b ⊆ t → t ⊆ M' b → t = b ∨ t = M' b := by
    intro b hb t hbt htM
    have hbB : b ∈ B := Finset.erase_subset _ _ (Finset.erase_subset _ _ hb)
    have hbc := (hB_def b).mp hbB |>.2.2
    have hMC := Finset.erase_subset _ _ (hM'_mem b hb).1
    have hMc := (hC_def (M' b)).mp hMC |>.2.2
    have hc1 : d + 1 ≤ t.card := hbc ▸ Finset.card_le_card hbt
    have hc2 : t.card ≤ d + 2 := hMc ▸ Finset.card_le_card htM
    rcases Nat.le_or_eq_of_le_succ hc2 with hle | heq
    · exact Or.inl (Finset.eq_of_subset_of_card_le hbt (by rw [hbc]; exact hle)).symm
    · exact Or.inr (Finset.eq_of_subset_of_card_le htM (by rw [hMc, heq]))
  let sumEquiv : Fin (1 + (B'.card + Prem.card)) ≃ Fin 1 ⊕ (↥B' ⊕ ↥Prem) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin 1))
      (finSumFinEquiv.symm.trans (Equiv.sumCongr B'.equivFin.symm Prem.equivFin.symm)))
  let u_p : Fin (1 + (B'.card + Prem.card)) → Finset V := fun i ↦
    match sumEquiv i with
    | Sum.inl _ => u_f
    | Sum.inr (Sum.inl b) => b.1
    | Sum.inr (Sum.inr w) => w.1
  let v_p : Fin (1 + (B'.card + Prem.card)) → Finset V := fun i ↦
    match sumEquiv i with
    | Sum.inl _ => c
    | Sum.inr (Sum.inl b) => M' b.1
    | Sum.inr (Sum.inr w) => w.1
  have hB'_not_S₀ : ∀ b ∈ B', b ∉ S₀ := by
    intro b hb hS₀
    have hb_ne_v : b ≠ v := (Finset.mem_erase.mp hb).1
    have hb_ne_u : b ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hbB : b ∈ B := Finset.erase_subset _ _ (Finset.erase_subset _ _ hb)
    have hbc := (hB_def b).mp hbB |>.2.2
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hS₀
    rcases hS₀ with heq | heq | heq | heq
    · rw [heq, huf_c] at hbc; omega
    · exact absurd heq hb_ne_u
    · exact absurd heq hb_ne_v
    · rw [heq, hc_c] at hbc; omega
  have hM'_not_S₀ : ∀ b ∈ B', M' b ∉ S₀ := by
    intro b hb hS₀
    obtain ⟨hMC_er, _⟩ := hM'_mem b hb
    have hM_ne_c : M' b ≠ c := (Finset.mem_erase.mp hMC_er).1
    have hMC : M' b ∈ C := Finset.erase_subset _ _ hMC_er
    have hMc := (hC_def (M' b)).mp hMC |>.2.2
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hS₀
    rcases hS₀ with heq | heq | heq | heq
    · rw [heq, huf_c] at hMc; omega
    · rw [heq, hu_c] at hMc; omega
    · rw [heq, hv_c] at hMc; omega
    · exact hM_ne_c heq
  have hM'_not_B' : ∀ b ∈ B', ∀ b' ∈ B', M' b ≠ b' := by
    intro b hb b' hb' heq
    have hMC : M' b ∈ C := Finset.erase_subset _ _ (hM'_mem b hb).1
    have hb'B : b' ∈ B := Finset.erase_subset _ _ (Finset.erase_subset _ _ hb')
    have hMc := (hC_def (M' b)).mp hMC |>.2.2
    have hb'c := (hB_def b').mp hb'B |>.2.2
    rw [heq, hb'c] at hMc; omega
  refine ⟨1 + (B'.card + Prem.card), u_p, v_p, ?_, le_decompStanleyDepth_iff.mpr fun i ↦ ?_⟩
  · rw [isIntervalPartition_iff]
    refine ⟨fun i ↦ ?_, fun t htP ↦ ?_⟩
    · cases hs : sumEquiv i with
      | inl _ =>
        refine ⟨by simp [u_p, v_p, hs, huf_sub_c], fun t huft htc ↦ ?_⟩
        simp only [u_p, v_p, hs] at huft htc
        obtain ⟨q₁, hq₁⟩ := squarefreeMonomial_dvd_of_subset K huft
        obtain ⟨q₂, hq₂⟩ := squarefreeMonomial_dvd_of_subset K htc
        exact ⟨hq₁ ▸ I.mul_mem_right q₁ huf_I, fun htJ ↦ hc_nJ (hq₂ ▸ J.mul_mem_right q₂ htJ)⟩
      | inr s =>
        cases s with
        | inl b =>
          obtain ⟨hMC_er, hbM⟩ := hM'_mem b.1 b.2
          have hbB : b.1 ∈ B := Finset.erase_subset _ _ (Finset.erase_subset _ _ b.2)
          have hbI : squarefreeMonomial K b.1 ∈ I := (hB_def b.1).mp hbB |>.1
          have hMnJ : squarefreeMonomial K (M' b.1) ∉ J :=
            (hC_def (M' b.1)).mp (Finset.erase_subset _ _ hMC_er) |>.2.1
          refine ⟨by simp [u_p, v_p, hs, hbM], fun t hbt htM ↦ ?_⟩
          simp only [u_p, v_p, hs] at hbt htM
          obtain ⟨q₁, hq₁⟩ := squarefreeMonomial_dvd_of_subset K hbt
          obtain ⟨q₂, hq₂⟩ := squarefreeMonomial_dvd_of_subset K htM
          exact ⟨hq₁ ▸ I.mul_mem_right q₁ hbI, fun htJ ↦ hMnJ (hq₂ ▸ J.mul_mem_right q₂ htJ)⟩
        | inr w =>
          have hwP : w.1 ∈ P := by
            have hw := w.2
            simp only [Prem, Pfin, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
              true_and] at hw
            exact hw.1.1
          refine ⟨by simp [u_p, v_p, hs], fun t hwt htw ↦ ?_⟩
          simp only [u_p, v_p, hs] at hwt htw
          exact Finset.Subset.antisymm htw hwt ▸ hwP
    · have htfin : t ∈ Pfin := Finset.mem_filter.mpr ⟨Finset.mem_univ t, htP⟩
      by_cases htS₀ : t ∈ S₀
      · let i₀ : Fin (1 + (B'.card + Prem.card)) := sumEquiv.symm (Sum.inl 0)
        refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
        · simp only [i₀, u_p, v_p, Equiv.apply_symm_apply]
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at htS₀
          rcases htS₀ with rfl | rfl | rfl | rfl
          · exact ⟨Finset.Subset.rfl, huf_sub_c⟩
          · exact ⟨huf_u, huc⟩
          · exact ⟨huf_v, hvc⟩
          · exact ⟨huf_sub_c, Finset.Subset.rfl⟩
        · cases hs : sumEquiv i with
          | inl j =>
            have hj0 : j = 0 := Subsingleton.elim j 0
            exact sumEquiv.injective (hs.trans (by simp [i₀, hj0]))
          | inr s =>
            cases s with
            | inl b =>
              simp only [u_p, v_p, hs] at hi
              rcases hinterval_pair b.1 b.2 t hi.1 hi.2 with rfl | hteq
              · exact absurd htS₀ (hB'_not_S₀ b.1 b.2)
              · exact absurd (hteq ▸ htS₀) (hM'_not_S₀ b.1 b.2)
            | inr w =>
              simp only [u_p, v_p, hs] at hi
              have htw : t = w.1 := Finset.Subset.antisymm hi.2 hi.1
              have hw := w.2
              simp only [Prem, Finset.mem_sdiff] at hw
              exact absurd (htw ▸ htS₀) hw.1.2
      · by_cases htB' : t ∈ B'
        · let i₀ := sumEquiv.symm (Sum.inr (Sum.inl ⟨t, htB'⟩))
          refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
          · simp [i₀, u_p, v_p, (hM'_mem t htB').2]
          · cases hs : sumEquiv i with
            | inl _ =>
              simp only [u_p, v_p, hs] at hi
              rcases hinterval_S₀ t hi.1 hi.2 with rfl | rfl | rfl | rfl <;>
                simp [S₀] at htS₀
            | inr s =>
              cases s with
              | inl b =>
                simp only [u_p, v_p, hs] at hi
                rcases hinterval_pair b.1 b.2 t hi.1 hi.2 with htb | htM
                · refine sumEquiv.injective (hs.trans ?_)
                  dsimp only [i₀]
                  rw [Equiv.apply_symm_apply]
                  exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext htb.symm)
                · exact absurd htM.symm (hM'_not_B' b.1 b.2 t htB')
              | inr w =>
                simp only [u_p, v_p, hs] at hi
                have htw : t = w.1 := Finset.Subset.antisymm hi.2 hi.1
                have hw := w.2
                simp only [Prem, Finset.mem_sdiff, Finset.mem_union] at hw
                exact absurd (Or.inl (htw ▸ htB')) hw.2
        · by_cases htM : t ∈ matched
          · obtain ⟨b₀, hb₀B', hb₀eq⟩ := Finset.mem_image.mp htM
            let i₀ := sumEquiv.symm (Sum.inr (Sum.inl ⟨b₀, hb₀B'⟩))
            refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
            · simp only [i₀, u_p, v_p, Equiv.apply_symm_apply, ← hb₀eq]
              exact ⟨(hM'_mem b₀ hb₀B').2, Finset.Subset.rfl⟩
            · cases hs : sumEquiv i with
              | inl _ =>
                simp only [u_p, v_p, hs] at hi
                rcases hinterval_S₀ t hi.1 hi.2 with rfl | rfl | rfl | rfl <;>
                  simp [S₀] at htS₀
              | inr s =>
                cases s with
                | inl b =>
                  simp only [u_p, v_p, hs] at hi
                  rcases hinterval_pair b.1 b.2 t hi.1 hi.2 with rfl | hteq
                  · exact absurd b.2 htB'
                  · have hbeq : b.1 = b₀ :=
                      hM'_inj b.2 hb₀B' (hteq.symm.trans hb₀eq.symm)
                    refine sumEquiv.injective (hs.trans ?_)
                    dsimp only [i₀]
                    rw [Equiv.apply_symm_apply]
                    exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hbeq)
                | inr w =>
                  simp only [u_p, v_p, hs] at hi
                  have htw : t = w.1 := Finset.Subset.antisymm hi.2 hi.1
                  have hw := w.2
                  simp only [Prem, Finset.mem_sdiff, Finset.mem_union] at hw
                  exact absurd (Or.inr (htw ▸ htM)) hw.2
          · have htPrem : t ∈ Prem := by
              simp only [Prem, Finset.mem_sdiff, Finset.mem_union]
              exact ⟨⟨htfin, htS₀⟩, fun h ↦ h.elim htB' htM⟩
            let i₀ := sumEquiv.symm (Sum.inr (Sum.inr ⟨t, htPrem⟩))
            refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
            · simp [i₀, u_p, v_p]
            · cases hs : sumEquiv i with
              | inl _ =>
                simp only [u_p, v_p, hs] at hi
                rcases hinterval_S₀ t hi.1 hi.2 with rfl | rfl | rfl | rfl <;>
                  simp [S₀] at htS₀
              | inr s =>
                cases s with
                | inl b =>
                  simp only [u_p, v_p, hs] at hi
                  rcases hinterval_pair b.1 b.2 t hi.1 hi.2 with rfl | rfl
                  · exact absurd b.2 htB'
                  · exact absurd (Finset.mem_image_of_mem M' b.2) htM
                | inr w =>
                  simp only [u_p, v_p, hs] at hi
                  have htw : w.1 = t := Finset.Subset.antisymm hi.1 hi.2
                  refine sumEquiv.injective (hs.trans ?_)
                  dsimp only [i₀]
                  rw [Equiv.apply_symm_apply]
                  exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext htw)
  · cases hs : sumEquiv i with
    | inl _ => simp [v_p, hs, hc_c]
    | inr s =>
      cases s with
      | inl b =>
        have hMC : M' b.1 ∈ C := Finset.erase_subset _ _ (hM'_mem b.1 b.2).1
        have hMc := (hC_def (M' b.1)).mp hMC |>.2.2
        simp [v_p, hs, hMc]
      | inr w =>
        have hw := w.2
        simp only [Prem, Pfin, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, S₀, Finset.mem_insert, Finset.mem_singleton] at hw
        have hdw : d ≤ w.1.card := hd w.1 hw.1.1.1 hw.1.1.2
        have hne_d : w.1.card ≠ d := fun heq ↦
          hw.1.2 (Or.inl (huniq w.1 hw.1.1.1 hw.1.1.2 heq))
        have hne_d1 : w.1.card ≠ d + 1 := fun heq ↦ by
          have hwB : w.1 ∈ B := (hB_def w.1).mpr ⟨hw.1.1.1, hw.1.1.2, heq⟩
          have hne_u : w.1 ≠ u := fun h ↦ hw.1.2 (Or.inr (Or.inl h))
          have hne_v : w.1 ≠ v := fun h ↦ hw.1.2 (Or.inr (Or.inr (Or.inl h)))
          exact hw.2 (Or.inl (Finset.mem_erase.mpr ⟨hne_v, Finset.mem_erase.mpr ⟨hne_u, hwB⟩⟩))
        simp only [v_p, hs, Nat.cast_le]
        omega

end Papers.arxiv_1301_5171
