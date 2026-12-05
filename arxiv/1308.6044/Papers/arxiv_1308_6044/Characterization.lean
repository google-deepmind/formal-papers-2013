module

public import Papers.arxiv_1308_6044.ArtinianIrred

import Papers.arxiv_1308_6044.LocalTorsion
import Papers.arxiv_1308_6044.ReesHom
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Parameter-Ideal `Hom` Characterization of Cohen–Macaulay and Gorenstein Local Rings

Formalizes the main theorems and corollaries of Kamal Bahmanpour and Reza Naghipour, *A new
characterization of Cohen-Macaulay rings* (`arXiv:1308.6044v1`):

- **Main characterization (`Theorem 1.1` / `Theorem 2.3` and `Corollary 2.4`)**: a commutative
  Noetherian local ring `(R, 𝔪)` is Cohen–Macaulay if and only if for every pair of parameter ideals
  `b ≤ a` of `R`, `Hom_R(R ⧸ a, R ⧸ b) ≃ₗ[R] R ⧸ a`, equivalently if and only if
  `Hom_R(R ⧸ a, R ⧸ b)` is a cyclic `R`-module for every pair of parameter ideals `b ≤ a`.
- **Matsumura's criterion and Gorenstein characterizations (`Corollary 2.5`, `Corollary 2.6`, and
  the Northcott–Rees theorem)**: unconditionally over any Noetherian local ring `R`, `R` is
  Iwanaga–Gorenstein if and only if `R` is Cohen–Macaulay and admits an inf-irreducible parameter
  ideal (`[Mat, Theorem 18.1]`), if and only if every pair of nested parameter ideals satisfies the
  `Hom` isomorphism (or cyclicity) condition and an inf-irreducible parameter ideal exists, and if
  and only if every parameter ideal of `R` is inf-irreducible. As a direct corollary, if every
  parameter ideal of `R` is inf-irreducible, then `R` is Cohen–Macaulay (`[NR, Theorem 1]`).
- **Concrete intended-domain witnesses**: separating examples on
  `Localization.AtPrime (IsLocalRing.embeddedOriginIdeal ℚ)` (non-Cohen–Macaulay 1D),
  `TrivSqZeroExt ℚ (Fin 2 → ℚ)` (Cohen–Macaulay non-Gorenstein 0D),
  `Localization.AtPrime (IsLocalRing.nodalOriginIdeal ℚ)` (Cohen–Macaulay non-regular 1D),
  `ZMod 4` (Gorenstein non-reduced 0D), and `ℤ_(2)` (regular 1D).

## Main declarations

* `Papers.arxiv_1308_6044.cohenMacaulay_hom_tfae`,
  `Papers.arxiv_1308_6044.isCohenMacaulay_iff_forall_isParameterIdeal_nonempty_hom_linearEquiv`,
  `Papers.arxiv_1308_6044.isCohenMacaulay_iff_forall_isParameterIdeal_isPrincipal_hom`:
  the main theorem (`Theorem 1.1` / `Theorem 2.3`) and cyclic-`Hom` corollary (`Corollary 2.4`).
* `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_isCohenMacaulay_and_exists_param_infIrred`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_hom_tfae`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_forall_hom_linearEquiv_and_exists_infIrred`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_forall_hom_isPrincipal_and_exists_infIrred`:
  Matsumura's criterion (`[Mat, Theorem 18.1]`) and `Corollary 2.5`.
* `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred`,
  `Papers.arxiv_1308_6044.isCohenMacaulay_of_forall_isParameterIdeal_infIrred`:
  `Corollary 2.6` and the Northcott–Rees theorem (`[NR, Theorem 1]`).
* `Papers.arxiv_1308_6044.exists_isParameterIdeal_not_isPrincipal_hom_embeddedOriginIdeal`,
  `Papers.arxiv_1308_6044.exists_isParameterIdeal_isEmpty_hom_linearEquiv_embeddedOriginIdeal`,
  `Papers.arxiv_1308_6044.forall_parameterIdeal_hom_linearEquiv_rat_fin_two`,
  `Papers.arxiv_1308_6044.not_exists_isParameterIdeal_infIrred_rat_fin_two`,
  `Papers.arxiv_1308_6044.forall_parameterIdeal_hom_linearEquiv_nodalOriginIdeal`,
  `Papers.arxiv_1308_6044.forall_isParameterIdeal_infIrred_zmod4`,
  `Papers.arxiv_1308_6044.forall_isParameterIdeal_infIrred_two_int`:
  concrete intended-domain witnesses across dimensions `0` and `1`.

## Source correspondence

In `main.tex` (`arXiv:1308.6044v1`):
* Section 1 (`Theorem 1.1`, lines 102–108) and Section 2 (`Theorem 2.3`, lines 149–174):
  `Papers.arxiv_1308_6044.cohenMacaulay_hom_tfae`,
  `Papers.arxiv_1308_6044.isCohenMacaulay_iff_forall_isParameterIdeal_nonempty_hom_linearEquiv`.
* Section 2 (`Corollary 2.4`, lines 175–183):
  `Papers.arxiv_1308_6044.isCohenMacaulay_iff_forall_isParameterIdeal_isPrincipal_hom`.
* Section 1 (lines 94–96) and Section 2 (`Corollary 2.5`, lines 185–196):
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_isCohenMacaulay_and_exists_param_infIrred`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_hom_tfae`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_forall_hom_linearEquiv_and_exists_infIrred`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_forall_hom_isPrincipal_and_exists_infIrred`.
* Section 1 (lines 96–98) and Section 2 (`Corollary 2.6`, lines 198–209):
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred`,
  `Papers.arxiv_1308_6044.isCohenMacaulay_of_forall_isParameterIdeal_infIrred`.
-/

public section

namespace Papers.arxiv_1308_6044

open IsLocalRing

universe u

section Helpers

private lemma isPrincipal_quotient {R : Type u} [CommRing R] (a : Ideal R) :
    Module.IsPrincipal R (R ⧸ a) := by
  refine ⟨⟨1, (top_unique fun x _ ↦ ?_).symm⟩⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Submodule.mem_span_singleton.mpr ⟨r, by
    rw [← Ideal.Quotient.algebraMap_eq, Algebra.smul_def, mul_one]⟩

private lemma torsionBySet_quotient_eq_map_colon {R : Type u} [CommRing R] (I J : Ideal R) :
    Submodule.torsionBySet R (R ⧸ J) I = Submodule.map J.mkQ (J.colon I) := by
  ext q
  obtain ⟨x, rfl⟩ := J.mkQ_surjective q
  rw [Submodule.mem_torsionBySet_iff, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨x, Submodule.mem_colon.mpr fun a ha ↦ ?_, rfl⟩
    have ha0 := h ⟨a, ha⟩
    rw [← J.mkQ.map_smul, smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha0
    rwa [smul_eq_mul, mul_comm]
  · rintro ⟨y, hy, hyq⟩ ⟨a, ha⟩
    rw [← hyq, ← J.mkQ.map_smul, smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hya := Submodule.mem_colon.mp hy a ha
    rwa [smul_eq_mul, mul_comm] at hya

private noncomputable def prodLinearEquivSupOfDisjoint {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {P₁ P₂ : Submodule R M} (hdisj : Disjoint P₁ P₂) :
    (P₁ × P₂) ≃ₗ[R] ↥(P₁ ⊔ P₂) :=
  let f : (P₁ × P₂) →ₗ[R] ↥(P₁ ⊔ P₂) :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun p q ↦ Subtype.ext (add_add_add_comm p.1.1 q.1.1 p.2.1 q.2.1)
      map_smul' := fun r p ↦ Subtype.ext (by simp [smul_add]) }
  LinearEquiv.ofBijective f
    ⟨fun p q hpq ↦ by
      have hsum : (p.1.1 : M) + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
      have hdiff : (p.1.1 : M) - q.1.1 = q.2.1 - p.2.1 := by
        rw [sub_eq_sub_iff_add_eq_add]
        simpa [add_comm] using hsum
      have hmem₁ : (p.1.1 : M) - q.1.1 ∈ P₁ := P₁.sub_mem p.1.2 q.1.2
      have hmem₂ : (p.1.1 : M) - q.1.1 ∈ P₂ := hdiff ▸ P₂.sub_mem q.2.2 p.2.2
      have hzero₁ : (p.1.1 : M) - q.1.1 = 0 := Submodule.disjoint_def.mp hdisj _ hmem₁ hmem₂
      have hzero₂ : (q.2.1 : M) - p.2.1 = 0 := hdiff ▸ hzero₁
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero₁))
        (Subtype.ext (sub_eq_zero.mp hzero₂).symm),
     fun ⟨x, hx⟩ ↦ by
      obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), Subtype.ext hsum⟩⟩

private lemma isCohenMacaulay_of_dim_one {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hd : ringKrullDim R = 1)
    (hR : ∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
      b ≤ a → Module.IsPrincipal R ((R ⧸ a) →ₗ[R] (R ⧸ b))) :
    TauCeti.Ring.IsCohenMacaulay R := by
  obtain ⟨rs, hlen, hrs, -⟩ := exists_isListSystemOfParameters_of_ringKrullDim_eq hd
  obtain ⟨a, ha⟩ : ∃ a : R, rs = [a] := by
    match rs, hlen with
    | [a], _ => exact ⟨a, rfl⟩
  subst ha
  have ha_mem : a ∈ maximalIdeal R := hrs.mem_maximalIdeal List.mem_cons_self
  obtain ⟨n, hn_pos, hkill, hinf⟩ :=
    exists_pos_pow_mul_powerTorsion_eq_zero_and_inf_eq_bot ha_mem
  let b : R := a ^ n
  have hb_sys : IsListSystemOfParameters R [b] := by
    simpa [b] using hrs.map_pow (k := n) (by omega)
  have hb_param : IsParameterIdeal R (Ideal.span {b}) := by
    simpa [Ideal.ofList_singleton] using isParameterIdeal_ofList hb_sys
  have hb2_param : IsParameterIdeal R (Ideal.span {b ^ 2}) :=
    hb_param.pow_of_ringKrullDim_eq_one hd (by decide)
  have hb_le : Ideal.span {b ^ 2} ≤ Ideal.span {b} := by
    rw [← Ideal.span_singleton_pow]
    exact Ideal.pow_le_self (by decide)
  let I : Ideal R := Ideal.span {b}
  let J : Ideal R := Ideal.span {b ^ 2}
  let K : Ideal R := (maximalIdeal R).powerTorsion R
  have hcol : J.colon I = I ⊔ K := by
    rw [colon_span_singleton_pow_two b,
      bot_colon_span_singleton_eq_powerTorsion hb_param.isMaximalPrimary hkill]
  let P₁ : Submodule R (R ⧸ J) := Submodule.map J.mkQ I
  let P₂ : Submodule R (R ⧸ J) := Submodule.map J.mkQ K
  have hdisj : Disjoint P₁ P₂ := by
    rw [Submodule.disjoint_def]
    intro q hq₁ hq₂
    obtain ⟨u, huI, rfl⟩ := Submodule.mem_map.mp hq₁
    obtain ⟨v, hvK, huv⟩ := Submodule.mem_map.mp hq₂
    have hdiff : v - u ∈ J := by
      rw [← Submodule.ker_mkQ J, LinearMap.mem_ker, map_sub, huv, sub_self]
    have hvI : v ∈ I := by
      have hv_eq : v = (v - u) + u := by ring
      rw [hv_eq]
      exact I.add_mem (hb_le hdiff) huI
    have hv0 : v = 0 := by
      have hmem : v ∈ I ⊓ K := ⟨hvI, hvK⟩
      rwa [hinf, Submodule.mem_bot] at hmem
    rw [← huv, hv0, map_zero]
  have hmap_eq : Submodule.map J.mkQ (J.colon I) = P₁ ⊔ P₂ := by
    rw [hcol, Submodule.map_sup]
  let eHom : ((R ⧸ I) →ₗ[R] (R ⧸ J)) ≃ₗ[R] (P₁ × P₂) :=
    ((I.quotientLinearMapEquivTorsionBySet (R ⧸ J)).trans
      (LinearEquiv.ofEq _ _
        ((torsionBySet_quotient_eq_map_colon I J).trans hmap_eq))).trans
      (prodLinearEquivSupOfDisjoint hdisj).symm
  have hprin : Module.IsPrincipal R (P₁ × P₂) :=
    eHom.isPrincipal_iff.mp (hR I J hb_param hb2_param hb_le)
  rcases subsingleton_or_subsingleton_of_prod hprin with hsub₁ | hsub₂
  · have hb_mem_J : b ∈ J := by
      have hq0 : (⟨J.mkQ b, Submodule.mem_map_of_mem (Ideal.mem_span_singleton_self b)⟩ : P₁) = 0 :=
        Subsingleton.elim _ _
      exact (Submodule.Quotient.mk_eq_zero J).mp (congrArg Subtype.val hq0)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hb_mem_J
    have hmul : (1 - u * b) * b = 0 := by
      calc (1 - u * b) * b = b - b ^ 2 * u := by ring
        _ = 0 := by rw [← hu, sub_self]
    have hbm : b ∈ maximalIdeal R := hb_param.le_maximalIdeal (Ideal.mem_span_singleton_self b)
    have hunit : IsUnit (1 - u * b) := by
      refine notMem_maximalIdeal.mp fun hmem ↦ ?_
      have h1 : (1 : R) ∈ maximalIdeal R :=
        (sub_add_cancel (1 : R) (u * b)) ▸ (maximalIdeal R).add_mem hmem
          ((maximalIdeal R).mul_mem_left u hbm)
      exact (maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hb0 : b = 0 := hunit.mul_right_eq_zero.mp hmul
    have hIbot : I = ⊥ := by
      simp [I, hb0]
    have hdim0 : ringKrullDim R = 0 := by
      have hq0 : ringKrullDim (R ⧸ I) = 0 := hb_param.ringKrullDim_quotient_eq_zero
      have heq : ringKrullDim R = ringKrullDim (R ⧸ I) :=
        (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).symm.trans
          (ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hIbot.symm))
      exact heq.trans hq0
    exact absurd (hd.symm.trans hdim0) (by decide)
  · have hKbot : K = ⊥ := by
      refine (Submodule.eq_bot_iff K).mpr fun y hy ↦ ?_
      have hq0 : (⟨J.mkQ y, Submodule.mem_map_of_mem hy⟩ : P₂) = 0 := Subsingleton.elim _ _
      have hyJ : y ∈ J := (Submodule.Quotient.mk_eq_zero J).mp (congrArg Subtype.val hq0)
      exact (Submodule.mem_bot R).mp (hinf ▸ ⟨hb_le hyJ, hy⟩)
    have hm_not : maximalIdeal R ∉ associatedPrimes R R := by
      rwa [← powerTorsion_ne_bot_iff_maximalIdeal_mem_associatedPrimes, not_not]
    have hdepth_ne : depth (ModuleCat.of R R) ≠ 0 := by
      rwa [ne_eq, depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes]
    have hdepth_le : (1 : ℕ∞) ≤ depth (ModuleCat.of R R) :=
      Order.one_le_iff_ne_zero.mpr hdepth_ne
    have hCM_RR : Module.IsCohenMacaulay R R := by
      refine Module.isCohenMacaulay_iff_supportDim_le_depth.mpr ?_
      rw [Module.supportDim_self_eq_ringKrullDim, hd]
      exact_mod_cast hdepth_le
    exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hCM_RR

private lemma isCohenMacaulay_of_ringKrullDim_eq :
    ∀ (d : ℕ) {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      ringKrullDim R = d →
      (∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
        b ≤ a → Module.IsPrincipal R ((R ⧸ a) →ₗ[R] (R ⧸ b))) →
      TauCeti.Ring.IsCohenMacaulay R
  | 0, R, _, _, _, hd, _ => by
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hd.le
    exact TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  | 1, _, _, _, _, hd, hR => isCohenMacaulay_of_dim_one hd hR
  | d + 2, R, _, _, _, hd, hR => by
    have hm_not : maximalIdeal R ∉ associatedPrimes R R := by
      refine maximalIdeal_notMem_associatedPrimes_of_forall_dropLast_isSMulRegular
        hd (by omega) fun rs hrs ↦ ?_
      let ne_rs :=
        List.ne_nil_of_length_pos (isListSystemOfParameters_length_pos hrs hd (by omega))
      let xs := rs.dropLast
      let x := rs.getLast ne_rs
      have hrs' : IsListSystemOfParameters R (xs ++ [x]) :=
        (List.dropLast_append_getLast ne_rs).symm ▸ hrs
      have hxs : IsSubsystemOfParameters R xs :=
        hrs'.isSubsystemOfParameters.of_append_left
      let S := R ⧸ Ideal.ofList xs
      have _ : IsLocalRing S := hxs.isLocalRing_quotient
      have _ : IsNoetherianRing S :=
        isNoetherianRing_of_surjective R S _ Ideal.Quotient.mk_surjective
      have hlen_app : (xs ++ [x]).length = d + 2 :=
        isListSystemOfParameters_length_eq_of_ringKrullDim_eq hrs' hd
      have hlen_xs : xs.length = d + 1 := by simpa using hlen_app
      have hdS : ringKrullDim S = (1 : ℕ) := by
        have hdrop := hxs.ringKrullDim_quotient_add_length
        rw [hd, hlen_xs,
          show ((d + 2 : ℕ) : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) + ((d + 1 : ℕ) : WithBot ℕ∞)
            by norm_cast; omega] at hdrop
        exact ENat.WithBot.add_natCast_cancel.mp hdrop
      have _ : TauCeti.Ring.IsCohenMacaulay S :=
        isCohenMacaulay_of_dim_one hdS (forall_parameterIdeal_hom_isPrincipal_quotient hxs hR)
      have hx_sop :
          IsListSystemOfParameters S [Ideal.Quotient.mk (Ideal.ofList xs) x] := by
        simpa using (isListSystemOfParameters_append_iff hxs (ss := [x])).mp hrs'
      have hx_regS : IsSMulRegular S (Ideal.Quotient.mk (Ideal.ofList xs) x) :=
        ((RingTheory.Sequence.isRegular_cons_iff S _ []).mp hx_sop.isRegular).1
      intro s₁ s₂ hs
      apply hx_regS
      change Ideal.Quotient.mk (Ideal.ofList xs) x * s₁ =
        Ideal.Quotient.mk (Ideal.ofList xs) x * s₂
      simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hs
    have hη_ex : ∃ η₁ ∈ maximalIdeal R, IsSMulRegular R η₁ :=
      (maximalIdeal R).exists_mem_isSMulRegular_iff.mpr fun p hp hle ↦
        hm_not (le_antisymm (le_maximalIdeal hp.isPrime.ne_top) hle ▸ hp)
    obtain ⟨η₁, hη₁_mem, hη₁_reg⟩ := hη_ex
    let T := R ⧸ Ideal.ofList [η₁]
    have hT_nt : Nontrivial T :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
        (maximalIdeal.isMaximal R).ne_top
        (Ideal.span_le.mpr (by simpa using hη₁_mem)))
    have _ : IsLocalRing T := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have _ : IsNoetherianRing T :=
      isNoetherianRing_of_surjective R T _ Ideal.Quotient.mk_surjective
    have hdrop_T : ringKrullDim T + 1 = ringKrullDim R := by
      have hquot_dim : ringKrullDim T = ringKrullDim (R ⧸ Ideal.span {η₁}) :=
        ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq (Ideal.ofList_singleton η₁))
      rw [hquot_dim]
      exact _root_.ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hη₁_reg hη₁_mem
    have hdim_T : ringKrullDim T = (d + 1 : ℕ) := by
      rw [hd, show ((d + 2 : ℕ) : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) + 1
        by norm_cast] at hdrop_T
      exact ENat.WithBot.add_one_cancel.mp hdrop_T
    have hη₁_sub : IsSubsystemOfParameters R [η₁] :=
      ⟨inferInstance, by simpa using hη₁_mem, by simpa using hdrop_T⟩
    have hCM_T : TauCeti.Ring.IsCohenMacaulay T :=
      isCohenMacaulay_of_ringKrullDim_eq (d + 1) hdim_T
        (forall_parameterIdeal_hom_isPrincipal_quotient hη₁_sub hR)
    have hCM_ModT : Module.IsCohenMacaulay T T :=
      TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp hCM_T
    have hCM_RT : Module.IsCohenMacaulay R T :=
      (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective Ideal.Quotient.mk_surjective).mpr
        hCM_ModT
    let eQuot : QuotSMulTop η₁ R ≃ₗ[R] T :=
      ((QuotSMulTop.selfQuotientLinearEquiv η₁).restrictScalars R).trans
        (Submodule.quotEquivOfEq (Ideal.span {η₁}) (Ideal.ofList [η₁])
          (Ideal.ofList_singleton η₁).symm)
    have hCM_Quot : Module.IsCohenMacaulay R (QuotSMulTop η₁ R) :=
      eQuot.isCohenMacaulay_iff.mpr hCM_RT
    exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr
      ((Module.isCohenMacaulay_quotSMulTop_iff hη₁_reg hη₁_mem).mp hCM_Quot)

end Helpers

section MainTheorem

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **Bahmanpour–Naghipour characterization of Cohen–Macaulay local rings.** For a commutative
Noetherian local ring `R`, the following are equivalent:
1. `R` is a Cohen–Macaulay ring (`TauCeti.Ring.IsCohenMacaulay R`).
2. For all parameter ideals `b ≤ a` of `R`, `(R ⧸ a) →ₗ[R] (R ⧸ b)` is `R`-linearly equivalent to
   `R ⧸ a`.
3. For all parameter ideals `b ≤ a` of `R`, `(R ⧸ a) →ₗ[R] (R ⧸ b)` is a cyclic `R`-module. -/
theorem cohenMacaulay_hom_tfae :
    List.TFAE
      [TauCeti.Ring.IsCohenMacaulay R,
       ∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
         b ≤ a → Nonempty (((R ⧸ a) →ₗ[R] (R ⧸ b)) ≃ₗ[R] (R ⧸ a)),
       ∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
         b ≤ a → Module.IsPrincipal R ((R ⧸ a) →ₗ[R] (R ⧸ b))] := by
  tfae_have 1 → 2 := fun hCM a b ha hb hba ↦ by
    have _ : TauCeti.Ring.IsCohenMacaulay R := hCM
    obtain ⟨rs₁, hrs₁, rfl⟩ := ha.exists_isListSystemOfParameters
    obtain ⟨rs₂, hrs₂, rfl⟩ := hb.exists_isListSystemOfParameters
    exact nonempty_hom_quotient_linearEquiv_of_isListSystemOfParameters hrs₁ hrs₂ hba
  tfae_have 2 → 3 := fun hall a b ha hb hba ↦ by
    obtain ⟨e⟩ := hall a b ha hb hba
    exact e.isPrincipal_iff.mpr (isPrincipal_quotient a)
  tfae_have 3 → 1 := fun hall ↦ by
    obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (R := R)
    exact isCohenMacaulay_of_ringKrullDim_eq d hd hall
  tfae_finish

/-- Over a commutative Noetherian local ring `R`, `R` is Cohen–Macaulay if and only if for all
parameter ideals `b ≤ a` of `R`, `(R ⧸ a) →ₗ[R] (R ⧸ b)` is `R`-linearly equivalent to `R ⧸ a`. -/
theorem isCohenMacaulay_iff_forall_isParameterIdeal_nonempty_hom_linearEquiv :
    TauCeti.Ring.IsCohenMacaulay R ↔
      ∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
        b ≤ a → Nonempty (((R ⧸ a) →ₗ[R] (R ⧸ b)) ≃ₗ[R] (R ⧸ a)) :=
  cohenMacaulay_hom_tfae.out 1 2

/-- Over a commutative Noetherian local ring `R`, `R` is Cohen–Macaulay if and only if for all
parameter ideals `b ≤ a` of `R`, `(R ⧸ a) →ₗ[R] (R ⧸ b)` is a cyclic `R`-module. -/
theorem isCohenMacaulay_iff_forall_isParameterIdeal_isPrincipal_hom :
    TauCeti.Ring.IsCohenMacaulay R ↔
      ∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
        b ≤ a → Module.IsPrincipal R ((R ⧸ a) →ₗ[R] (R ⧸ b)) :=
  cohenMacaulay_hom_tfae.out 1 3

end MainTheorem

section GorensteinCorollaries

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **Matsumura's criterion.** A commutative Noetherian local ring `R` is Iwanaga–Gorenstein if and
only if `R` is Cohen–Macaulay and admits an inf-irreducible parameter ideal. -/
theorem isIwanagaGorenstein_iff_isCohenMacaulay_and_exists_param_infIrred :
    TauCeti.IsIwanagaGorenstein R ↔
      TauCeti.Ring.IsCohenMacaulay R ∧ ∃ q : Ideal R, IsParameterIdeal R q ∧ InfIrred q := by
  refine ⟨fun hIG ↦ ?_, fun ⟨hCM, hq⟩ ↦ ?_⟩
  · have hcm_mod : Module.IsCohenMacaulay R R :=
      (isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one.mp hIG).1
    have hCM : TauCeti.Ring.IsCohenMacaulay R :=
      TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hcm_mod
    have _ : TauCeti.Ring.IsCohenMacaulay R := hCM
    exact ⟨hCM, isIwanagaGorenstein_iff_exists_isParameterIdeal_infIrred_of_cm.mp hIG⟩
  · have _ : TauCeti.Ring.IsCohenMacaulay R := hCM
    exact isIwanagaGorenstein_iff_exists_isParameterIdeal_infIrred_of_cm.mpr hq

/-- **Characterization of Gorenstein local rings via parameter `Hom` modules.** Over a
commutative Noetherian local ring `R`, the following are equivalent:
1. `R` is Iwanaga–Gorenstein (`TauCeti.IsIwanagaGorenstein R`).
2. For all parameter ideals `b ≤ a`, `(R ⧸ a) →ₗ[R] (R ⧸ b)` is `R`-linearly equivalent to
   `R ⧸ a`, and `R` admits an inf-irreducible parameter ideal.
3. For all parameter ideals `b ≤ a`, `(R ⧸ a) →ₗ[R] (R ⧸ b)` is cyclic over `R`, and `R` admits an
   inf-irreducible parameter ideal. -/
theorem isIwanagaGorenstein_hom_tfae :
    List.TFAE
      [TauCeti.IsIwanagaGorenstein R,
       (∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
         b ≤ a → Nonempty (((R ⧸ a) →ₗ[R] (R ⧸ b)) ≃ₗ[R] (R ⧸ a))) ∧
         ∃ q : Ideal R, IsParameterIdeal R q ∧ InfIrred q,
       (∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
         b ≤ a → Module.IsPrincipal R ((R ⧸ a) →ₗ[R] (R ⧸ b))) ∧
         ∃ q : Ideal R, IsParameterIdeal R q ∧ InfIrred q] := by
  have hcm := cohenMacaulay_hom_tfae (R := R)
  tfae_have 1 → 2 := fun hIG ↦ by
    obtain ⟨hCM, hq⟩ := isIwanagaGorenstein_iff_isCohenMacaulay_and_exists_param_infIrred.mp hIG
    exact ⟨(hcm.out 1 2).mp hCM, hq⟩
  tfae_have 2 → 3 := fun ⟨hall, hq⟩ ↦ ⟨(hcm.out 2 3).mp hall, hq⟩
  tfae_have 3 → 1 := fun ⟨hall, hq⟩ ↦
    isIwanagaGorenstein_iff_isCohenMacaulay_and_exists_param_infIrred.mpr
      ⟨(hcm.out 3 1).mp hall, hq⟩
  tfae_finish

/-- A commutative Noetherian local ring `R` is Iwanaga–Gorenstein if and only if for all parameter
ideals `b ≤ a`, `(R ⧸ a) →ₗ[R] (R ⧸ b)` is `R`-linearly equivalent to `R ⧸ a` and there exists an
inf-irreducible parameter ideal of `R`. -/
theorem isIwanagaGorenstein_iff_forall_hom_linearEquiv_and_exists_infIrred :
    TauCeti.IsIwanagaGorenstein R ↔
      (∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
        b ≤ a → Nonempty (((R ⧸ a) →ₗ[R] (R ⧸ b)) ≃ₗ[R] (R ⧸ a))) ∧
        ∃ q : Ideal R, IsParameterIdeal R q ∧ InfIrred q :=
  isIwanagaGorenstein_hom_tfae.out 1 2

/-- A commutative Noetherian local ring `R` is Iwanaga–Gorenstein if and only if for all parameter
ideals `b ≤ a`, `(R ⧸ a) →ₗ[R] (R ⧸ b)` is a cyclic `R`-module and there exists an inf-irreducible
parameter ideal of `R`. -/
theorem isIwanagaGorenstein_iff_forall_hom_isPrincipal_and_exists_infIrred :
    TauCeti.IsIwanagaGorenstein R ↔
      (∀ a b : Ideal R, IsParameterIdeal R a → IsParameterIdeal R b →
        b ≤ a → Module.IsPrincipal R ((R ⧸ a) →ₗ[R] (R ⧸ b))) ∧
        ∃ q : Ideal R, IsParameterIdeal R q ∧ InfIrred q :=
  isIwanagaGorenstein_hom_tfae.out 1 3

/-- **Gorenstein characterization by parameter ideals.** A commutative Noetherian local ring `R` is
Iwanaga–Gorenstein if and only if every parameter ideal of `R` is inf-irreducible. -/
theorem isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred :
    TauCeti.IsIwanagaGorenstein R ↔
      ∀ q : Ideal R, IsParameterIdeal R q → InfIrred q := by
  refine ⟨fun hIG q hq ↦ ?_, fun hall ↦ ?_⟩
  · have hCM :=
      (isIwanagaGorenstein_iff_isCohenMacaulay_and_exists_param_infIrred.mp hIG).1
    have _ : TauCeti.Ring.IsCohenMacaulay R := hCM
    exact isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred_of_cm.mp hIG q hq
  · obtain ⟨q, hq⟩ := exists_isParameterIdeal R
    refine isIwanagaGorenstein_iff_forall_hom_linearEquiv_and_exists_infIrred.mpr
      ⟨?_, q, hq, hall q hq⟩
    intro a b ha hb hba
    exact nonempty_hom_quotient_linearEquiv_of_isParameterIdeal_infIrred
      ha hb hba (hall a ha) (hall b hb)

/-- **Northcott–Rees theorem.** If every parameter ideal of a commutative Noetherian local ring `R`
is inf-irreducible, then `R` is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_forall_isParameterIdeal_infIrred
    (hall : ∀ q : Ideal R, IsParameterIdeal R q → InfIrred q) :
    TauCeti.Ring.IsCohenMacaulay R :=
  (isIwanagaGorenstein_iff_isCohenMacaulay_and_exists_param_infIrred.mp
    (isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred.mpr hall)).1

end GorensteinCorollaries

/-! ### Concrete intended-domain witnesses across dimensions `0` and `1` -/

section Witnesses

/-- Over the non-Cohen–Macaulay 1D local ring
`R := Localization.AtPrime (IsLocalRing.embeddedOriginIdeal ℚ)`, there exist nested parameter
ideals `b ≤ a` for which `(R ⧸ a) →ₗ[R] (R ⧸ b)` is not cyclic. -/
theorem exists_isParameterIdeal_not_isPrincipal_hom_embeddedOriginIdeal :
    ∃ a b : Ideal (Localization.AtPrime (embeddedOriginIdeal ℚ)),
      IsParameterIdeal _ a ∧ IsParameterIdeal _ b ∧ b ≤ a ∧
        ¬ Module.IsPrincipal (Localization.AtPrime (embeddedOriginIdeal ℚ))
          ((Localization.AtPrime (embeddedOriginIdeal ℚ) ⧸ a) →ₗ[
            Localization.AtPrime (embeddedOriginIdeal ℚ)]
            (Localization.AtPrime (embeddedOriginIdeal ℚ) ⧸ b)) := by
  let R := Localization.AtPrime (embeddedOriginIdeal ℚ)
  have hnotCM : ¬ TauCeti.Ring.IsCohenMacaulay R :=
    not_isCohenMacaulay_localization_embeddedOriginIdeal ℚ
  rw [isCohenMacaulay_iff_forall_isParameterIdeal_isPrincipal_hom] at hnotCM
  push Not at hnotCM
  exact hnotCM

/-- Over `R := Localization.AtPrime (IsLocalRing.embeddedOriginIdeal ℚ)`, there exist nested
parameter ideals `b ≤ a` for which `(R ⧸ a) →ₗ[R] (R ⧸ b)` is not `R`-linearly equivalent to
`R ⧸ a`. -/
theorem exists_isParameterIdeal_isEmpty_hom_linearEquiv_embeddedOriginIdeal :
    ∃ a b : Ideal (Localization.AtPrime (embeddedOriginIdeal ℚ)),
      IsParameterIdeal _ a ∧ IsParameterIdeal _ b ∧ b ≤ a ∧
        IsEmpty (((Localization.AtPrime (embeddedOriginIdeal ℚ) ⧸ a) →ₗ[
          Localization.AtPrime (embeddedOriginIdeal ℚ)]
          (Localization.AtPrime (embeddedOriginIdeal ℚ) ⧸ b)) ≃ₗ[
            Localization.AtPrime (embeddedOriginIdeal ℚ)]
          (Localization.AtPrime (embeddedOriginIdeal ℚ) ⧸ a)) := by
  let R := Localization.AtPrime (embeddedOriginIdeal ℚ)
  have hnotCM : ¬ TauCeti.Ring.IsCohenMacaulay R :=
    not_isCohenMacaulay_localization_embeddedOriginIdeal ℚ
  rw [isCohenMacaulay_iff_forall_isParameterIdeal_nonempty_hom_linearEquiv] at hnotCM
  push Not at hnotCM
  exact hnotCM

/-- Over the zero-dimensional Cohen–Macaulay non-Gorenstein local ring
`S := TrivSqZeroExt ℚ (Fin 2 → ℚ)`, every pair of nested parameter ideals `b ≤ a` satisfies
`(S ⧸ a) →ₗ[S] (S ⧸ b) ≃ₗ[S] (S ⧸ a)`. -/
theorem forall_parameterIdeal_hom_linearEquiv_rat_fin_two
    (a b : Ideal (TrivSqZeroExt ℚ (Fin 2 → ℚ)))
    (ha : IsParameterIdeal _ a) (hb : IsParameterIdeal _ b)
    (hba : b ≤ a) :
    Nonempty (((TrivSqZeroExt ℚ (Fin 2 → ℚ) ⧸ a) →ₗ[TrivSqZeroExt ℚ (Fin 2 → ℚ)]
        (TrivSqZeroExt ℚ (Fin 2 → ℚ) ⧸ b)) ≃ₗ[TrivSqZeroExt ℚ (Fin 2 → ℚ)]
      (TrivSqZeroExt ℚ (Fin 2 → ℚ) ⧸ a)) := by
  have _ : TauCeti.Ring.IsCohenMacaulay (TrivSqZeroExt ℚ (Fin 2 → ℚ)) :=
    TrivSqZeroExt.isCohenMacaulay_ring_rat_fin_two
  exact (isCohenMacaulay_iff_forall_isParameterIdeal_nonempty_hom_linearEquiv.mp
    inferInstance) a b ha hb hba

/-- Yet `TrivSqZeroExt ℚ (Fin 2 → ℚ)` admits no inf-irreducible parameter ideal. -/
theorem not_exists_isParameterIdeal_infIrred_rat_fin_two :
    ¬ ∃ q : Ideal (TrivSqZeroExt ℚ (Fin 2 → ℚ)), IsParameterIdeal _ q ∧ InfIrred q := by
  have _ : TauCeti.Ring.IsCohenMacaulay (TrivSqZeroExt ℚ (Fin 2 → ℚ)) :=
    TrivSqZeroExt.isCohenMacaulay_ring_rat_fin_two
  intro hq
  exact TrivSqZeroExt.not_isIwanagaGorenstein_rat_fin_two
    (isIwanagaGorenstein_iff_isCohenMacaulay_and_exists_param_infIrred.mpr ⟨inferInstance, hq⟩)

/-- Over the 1-dimensional non-regular Cohen–Macaulay local ring
`R := Localization.AtPrime (IsLocalRing.nodalOriginIdeal ℚ)`, every pair of nested parameter
ideals `b ≤ a` satisfies `(R ⧸ a) →ₗ[R] (R ⧸ b) ≃ₗ[R] (R ⧸ a)` (while
`¬ IsRegularLocalRing R`). -/
theorem forall_parameterIdeal_hom_linearEquiv_nodalOriginIdeal
    (a b : Ideal (Localization.AtPrime (nodalOriginIdeal ℚ)))
    (ha : IsParameterIdeal _ a) (hb : IsParameterIdeal _ b)
    (hba : b ≤ a) :
    Nonempty (((Localization.AtPrime (nodalOriginIdeal ℚ) ⧸ a) →ₗ[
        Localization.AtPrime (nodalOriginIdeal ℚ)]
        (Localization.AtPrime (nodalOriginIdeal ℚ) ⧸ b)) ≃ₗ[
          Localization.AtPrime (nodalOriginIdeal ℚ)]
      (Localization.AtPrime (nodalOriginIdeal ℚ) ⧸ a)) := by
  have _ : TauCeti.Ring.IsCohenMacaulay (Localization.AtPrime (nodalOriginIdeal ℚ)) :=
    isCohenMacaulay_localization_nodalOriginIdeal ℚ
  exact (isCohenMacaulay_iff_forall_isParameterIdeal_nonempty_hom_linearEquiv.mp
    inferInstance) a b ha hb hba

/-- On the zero-dimensional Gorenstein non-reduced local ring `ZMod 4`, every parameter ideal is
inf-irreducible. -/
theorem forall_isParameterIdeal_infIrred_zmod4 :
    ∀ q : Ideal (ZMod 4), IsParameterIdeal (ZMod 4) q → InfIrred q := by
  have _ : IsLocalRing (ZMod 4) :=
    ZMod.isLocalRing_of_isPrimePow ⟨2, 2, Nat.prime_two.prime, by decide, rfl⟩
  exact isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred.mp
    ZMod.isIwanagaGorenstein_four

/-- On the one-dimensional discrete valuation ring `ℤ_(2)`, every parameter ideal is
inf-irreducible. -/
theorem forall_isParameterIdeal_infIrred_two_int :
    ∀ q : Ideal (Localization.AtPrime (Ideal.span {(2 : ℤ)})),
      IsParameterIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})) q → InfIrred q :=
  isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred.mp
    isIwanagaGorenstein_span_two_int

end Witnesses

end Papers.arxiv_1308_6044
