module

public import PaperLib.RingTheory.Artinian.GorensteinSocle
public import PaperLib.RingTheory.Depth.Gorenstein
public import Mathlib.Order.Irreducible
public import Papers.arxiv_1308_6044.ParameterIdeal

import PaperLib.RingTheory.Gorenstein.ColonDuality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Irreducible Parameter Ideals, Gorenstein Artinian Quotients, and `Hom` Self-Duality

An ideal `I` of a commutative ring `R` is *irreducible* (`InfIrred I`) if `I ≠ ⊤` and `I` cannot be
written as the intersection of two strictly larger ideals, equivalently if `⊥` is irreducible in the
quotient `R ⧸ I` (`Papers.arxiv_1308_6044.infIrred_iff_infIrred_bot_quotient`). Over an
Artinian local ring `(A, 𝔪)`, irreducibility of `⊥` is equivalent to `A` being Gorenstein Artinian,
i.e., having a simple maximal-ideal socle
(`Papers.arxiv_1308_6044.infIrred_bot_iff_isGorensteinArtin`).

Combining this Artinian criterion with regular-sequence quotient invariance of module type yields
Matsumura's characterization of Gorenstein local rings among Cohen–Macaulay local rings: over a
Cohen–Macaulay local ring `R`, `TauCeti.IsIwanagaGorenstein R` holds if and only if any given
parameter ideal `q` is irreducible
(`Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal`), hence if and
only if some (or every) parameter ideal of `R` is irreducible
(`Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_exists_isParameterIdeal_infIrred_of_cm`,
`Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred_of_cm`).

Finally, without assuming `R` is Cohen–Macaulay, if `b ≤ a` are ideals in `𝔪` with Artinian
Gorenstein local quotients `R ⧸ a` and `R ⧸ b` (in particular, if `b ≤ a` are irreducible parameter
ideals of `R`), injective-envelope socle duality over `R ⧸ b` produces a direct `R`-linear
equivalence `((R ⧸ a) →ₗ[R] (R ⧸ b)) ≃ₗ[R] (R ⧸ a)`
(`Papers.arxiv_1308_6044.nonempty_hom_quotient_linearEquiv_of_isGorensteinArtin`,
`Papers.arxiv_1308_6044.nonempty_hom_quotient_linearEquiv_of_isParameterIdeal_infIrred`).
Concrete witnesses on `ZMod 4`, `TrivSqZeroExt ℚ (Fin 2 → ℚ)`, and `ℤ_(2)` instantiate each regime
in dimensions `0` and `1`.

## Main declarations

* `Papers.arxiv_1308_6044.infIrred_iff_infIrred_bot_quotient`: quotient reduction of `InfIrred` to
  `⊥`.
* `Papers.arxiv_1308_6044.infIrred_bot_iff_isGorensteinArtin`: over an Artinian local ring `A`,
  `InfIrred (⊥ : Ideal A) ↔ IsLocalRing.IsGorensteinArtin A`.
* `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_exists_isParameterIdeal_infIrred_of_cm`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred_of_cm`:
  Matsumura's irreducible parameter-ideal characterization of Gorenstein local rings among
  Cohen–Macaulay local rings.
* `Papers.arxiv_1308_6044.nonempty_hom_quotient_linearEquiv_of_isGorensteinArtin`,
  `Papers.arxiv_1308_6044.nonempty_hom_quotient_linearEquiv_of_isParameterIdeal_infIrred`:
  `Hom_R(R ⧸ a, R ⧸ b) ≃ₗ[R] R ⧸ a` for nested Gorenstein Artinian quotients and nested irreducible
  parameter ideals.
* `Papers.arxiv_1308_6044.infIrred_bot_zmod4`,
  `Papers.arxiv_1308_6044.isParameterIdeal_bot_trivSqZeroExt_rat_fin_two`,
  `Papers.arxiv_1308_6044.not_infIrred_bot_trivSqZeroExt_rat_fin_two`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_span_two_int`,
  `Papers.arxiv_1308_6044.infIrred_two_localization_int`,
  `Papers.arxiv_1308_6044.infIrred_four_localization_int`: concrete witnesses on `ZMod 4`,
  `TrivSqZeroExt ℚ (Fin 2 → ℚ)`, and `ℤ_(2)`.

## Source correspondence

In `main.tex` (Kamal Bahmanpour and Reza Naghipour, *A new
characterization of Cohen-Macaulay rings*, `arXiv:1308.6044v1`):
* Section 1 (lines 94–99) and Section 2, Corollary 2.5 (`[Mat, Theorem 18.1]`, lines 185–196):
  `Papers.arxiv_1308_6044.infIrred_iff_infIrred_bot_quotient`,
  `Papers.arxiv_1308_6044.infIrred_bot_iff_isGorensteinArtin`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_exists_isParameterIdeal_infIrred_of_cm`,
  `Papers.arxiv_1308_6044.isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred_of_cm`.
* Section 2, Corollary 2.6 (`Hom_R(R ⧸ 𝔞, R ⧸ 𝔟) ≅ R ⧸ 𝔞` for irreducible parameter ideals
  `𝔟 ⊆ 𝔞`, lines 198–209):
  `Papers.arxiv_1308_6044.nonempty_hom_quotient_linearEquiv_of_isGorensteinArtin`,
  `Papers.arxiv_1308_6044.nonempty_hom_quotient_linearEquiv_of_isParameterIdeal_infIrred`.
-/

public section

namespace Papers.arxiv_1308_6044

open IsLocalRing

universe u

section IrreducibleIdeals

private lemma infIrred_iff_ne_top_and_forall_inf {R : Type*} [Semiring R] {I : Ideal R} :
    InfIrred I ↔ I ≠ ⊤ ∧ ∀ ⦃J K : Ideal R⦄, J ⊓ K = I → J = I ∨ K = I :=
  and_congr_left' (not_congr isMax_iff_eq_top)

variable {R : Type*} [CommRing R]

/-- An ideal `I` of a commutative ring `R` is inf-irreducible if and only if `(⊥ : Ideal (R ⧸ I))`
is inf-irreducible in the quotient ring `R ⧸ I`. -/
theorem infIrred_iff_infIrred_bot_quotient {I : Ideal R} :
    InfIrred I ↔ InfIrred (⊥ : Ideal (R ⧸ I)) := by
  rw [infIrred_iff_ne_top_and_forall_inf, infIrred_iff_ne_top_and_forall_inf]
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hcomap_bot : (⊥ : Ideal (R ⧸ I)).comap π = I := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  refine ⟨fun ⟨hne, hinf⟩ ↦ ?_, fun ⟨hbot_ne, hbot_inf⟩ ↦ ?_⟩
  · have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
    refine ⟨bot_ne_top, fun J' K' hJK' ↦ ?_⟩
    have hcomap : J'.comap π ⊓ K'.comap π = I := by
      rw [← Ideal.comap_inf, hJK', hcomap_bot]
    rcases hinf hcomap with hJ | hK
    · left
      rw [← Ideal.map_comap_of_surjective π hsurj J', hJ, Ideal.map_quotient_self]
    · right
      rw [← Ideal.map_comap_of_surjective π hsurj K', hK, Ideal.map_quotient_self]
  · have hne : I ≠ ⊤ := by
      rintro rfl
      have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
      exact hbot_ne (Subsingleton.elim _ _)
    refine ⟨hne, fun J K hJK ↦ ?_⟩
    have hIJ : I ≤ J := hJK ▸ inf_le_left
    have hIK : I ≤ K := hJK ▸ inf_le_right
    have hcomapJ : (J.map π).comap π = J := by
      rw [Ideal.comap_map_of_surjective π hsurj, hcomap_bot, sup_eq_left.mpr hIJ]
    have hcomapK : (K.map π).comap π = K := by
      rw [Ideal.comap_map_of_surjective π hsurj, hcomap_bot, sup_eq_left.mpr hIK]
    have hmap_inf : J.map π ⊓ K.map π = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
      obtain ⟨r, rfl⟩ := hsurj x
      have hrJ : r ∈ J := hcomapJ ▸ hx.1
      have hrK : r ∈ K := hcomapK ▸ hx.2
      have hrI : r ∈ I := hJK ▸ ⟨hrJ, hrK⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hrI
    rcases hbot_inf hmap_inf with hJ | hK
    · left
      rw [← hcomapJ, hJ, hcomap_bot]
    · right
      rw [← hcomapK, hK, hcomap_bot]

end IrreducibleIdeals

section ArtinianIrreducible

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]

/-- Over a commutative Artinian local ring `A`, the zero ideal `(⊥ : Ideal A)` is inf-irreducible if
and only if `A` is Gorenstein Artinian (`IsLocalRing.IsGorensteinArtin A`). -/
theorem infIrred_bot_iff_isGorensteinArtin :
    InfIrred (⊥ : Ideal A) ↔ IsGorensteinArtin A := by
  refine ⟨fun hirr ↦ ?_, fun hGA ↦ ?_⟩
  · rw [isGorensteinArtin_iff_isSimpleModule_tauCetiSocle]
    let S : Ideal A := TauCeti.socle A A
    have hS_ne : S ≠ ⊥ := by
      change TauCeti.socle A A ≠ ⊥
      rw [← socle_maximalIdeal_eq_socle A A, ne_eq,
        Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing]
      exact not_subsingleton A
    have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS_ne
    rw [_root_.isSimpleModule_iff]
    refine ⟨fun N ↦ or_iff_not_imp_left.mpr fun hNbot ↦ ?_⟩
    by_contra hNtop
    let Nκ : Submodule (ResidueField A) S :=
      { N with
        smul_mem' := fun c x hx ↦ by
          obtain ⟨r, rfl⟩ := residue_surjective c
          rw [TauCeti.residue_smul_socle]
          exact N.smul_mem r hx }
    obtain ⟨Mκ, hcompl⟩ := Submodule.exists_isCompl Nκ
    let M : Submodule A S := Mκ.restrictScalars A
    have hMbot : M ≠ ⊥ := fun hM0 ↦ hNtop <| by
      have hMκ0 : Mκ = ⊥ := Submodule.ext fun x ↦ by
        change x ∈ M ↔ x ∈ (⊥ : Submodule (ResidueField A) S)
        rw [hM0, Submodule.mem_bot, Submodule.mem_bot]
      have hNκ_top : Nκ = ⊤ := by
        simpa [hMκ0] using hcompl.codisjoint.eq_top
      exact Submodule.ext fun x ↦
        ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ show x ∈ Nκ from hNκ_top ▸ Submodule.mem_top⟩
    let N' : Ideal A := N.map S.subtype
    let M' : Ideal A := M.map S.subtype
    have hN'bot : N' ≠ ⊥ := by
      obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNbot
      intro h0
      have hx_mem : (x : A) ∈ (⊥ : Ideal A) := h0 ▸ Submodule.mem_map_of_mem hxN
      rw [Submodule.mem_bot] at hx_mem
      exact hx0 (Subtype.ext hx_mem)
    have hM'bot : M' ≠ ⊥ := by
      obtain ⟨y, hyM, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMbot
      intro h0
      have hy_mem : (y : A) ∈ (⊥ : Ideal A) := h0 ▸ Submodule.mem_map_of_mem hyM
      rw [Submodule.mem_bot] at hy_mem
      exact hy0 (Subtype.ext hy_mem)
    have hinf : N' ⊓ M' = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun a ⟨haN, haM⟩ ↦ ?_
      obtain ⟨x, hxN, rfl⟩ := Submodule.mem_map.mp haN
      obtain ⟨y, hyM, hyx⟩ := Submodule.mem_map.mp haM
      have hy_eq : y = x := Subtype.ext hyx
      have hx_inf : x ∈ Nκ ⊓ Mκ := ⟨hxN, hy_eq ▸ hyM⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hx_inf
      exact congrArg Subtype.val hx_inf
    rcases (infIrred_iff_ne_top_and_forall_inf.mp hirr).2 hinf with h0 | h0
    · exact hN'bot h0
    · exact hM'bot h0
  · refine infIrred_iff_ne_top_and_forall_inf.mpr ⟨bot_ne_top, fun J K hJK ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hJ, hK⟩ := hnot
    let S : Ideal A := (maximalIdeal A).socle A
    have hAtom : IsAtom S :=
      isSimpleModule_iff_isAtom.mp ((isGorensteinArtin_iff_isSimpleModule_socle A).mp hGA)
    have hJS_ne : J ⊓ S ≠ ⊥ := Submodule.inf_socle_maximalIdeal_ne_bot hJ
    have hKS_ne : K ⊓ S ≠ ⊥ := Submodule.inf_socle_maximalIdeal_ne_bot hK
    have hSJ : S ≤ J := inf_eq_right.mp ((hAtom.le_iff.mp inf_le_right).resolve_left hJS_ne)
    have hSK : S ≤ K := inf_eq_right.mp ((hAtom.le_iff.mp inf_le_right).resolve_left hKS_ne)
    have hS_bot : S = ⊥ := le_bot_iff.mp (hJK ▸ le_inf hSJ hSK)
    exact not_subsingleton A
      ((Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing (R := A) (M := A)).mp hS_bot)

end ArtinianIrreducible

section MatsumuraGorenstein

open CategoryTheory

private lemma length_socle_maximalIdeal_quotient_eq {R : Type u} [CommRing R] [IsLocalRing R]
    (q : Ideal R) [IsLocalRing (R ⧸ q)] :
    Module.length R ((maximalIdeal R).socle (R ⧸ q)) =
      Module.length (R ⧸ q) ((maximalIdeal (R ⧸ q)).socle (R ⧸ q)) := by
  let Q := R ⧸ q
  let π : R →+* Q := Ideal.Quotient.mk q
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : RingHomSurjective π := ⟨hsurj⟩
  have hcomap : (maximalIdeal Q).comap π = maximalIdeal R :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective π hsurj)
  let f : (maximalIdeal R).socle Q →ₛₗ[π] (maximalIdeal Q).socle Q :=
    { toFun := fun x ↦ ⟨x.1, fun b hb ↦ by
        obtain ⟨a, rfl⟩ := hsurj b
        have ha : a ∈ maximalIdeal R := hcomap ▸ hb
        exact x.2 a ha⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf_bij : Function.Bijective f :=
    ⟨fun x₁ x₂ h ↦ Subtype.ext (congrArg (fun z : (maximalIdeal Q).socle Q ↦ z.1) h),
     fun y ↦ ⟨⟨y.1, fun a ha ↦ y.2 (π a) (by rw [← hcomap] at ha; exact ha)⟩, rfl⟩⟩
  exact LinearMap.length_eq_of_bijective f hf_bij

variable {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]

/-- Over a Cohen–Macaulay local ring `R`, for any parameter ideal `q` of `R`, `R` is
Iwanaga–Gorenstein if and only if `q` is inf-irreducible. -/
theorem isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal
    {q : Ideal R} (hq : IsParameterIdeal R q) :
    TauCeti.IsIwanagaGorenstein R ↔ InfIrred q := by
  have hcm : Module.IsCohenMacaulay R R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  obtain ⟨rs, hrs, hq_eq⟩ := hq.exists_isListSystemOfParameters
  have hreg : RingTheory.Sequence.IsRegular R rs := hrs.isRegular
  have hmem : ∀ r ∈ rs, r ∈ maximalIdeal R := fun _ hr ↦ hrs.mem_maximalIdeal hr
  have hlen_depth : (rs.length : ℕ∞) = depth (ModuleCat.of R R) :=
    WithBot.coe_eq_coe.mp <|
      hrs.length_eq_ringKrullDim.trans <|
        (Module.supportDim_self_eq_ringKrullDim R).symm.trans hcm.depth_eq.symm
  have : IsLocalRing (R ⧸ q) := hq.isLocalRing_quotient
  have : IsArtinianRing (R ⧸ q) := hq.isArtinianRing_quotient
  rw [isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one,
    and_iff_right hcm,
    moduleType_eq_finrank_socle_quot_ofList (ModuleCat.of R R) rs
      hreg.toIsWeaklyRegular hmem hlen_depth,
    infIrred_iff_infIrred_bot_quotient, infIrred_bot_iff_isGorensteinArtin,
    isGorensteinArtin_iff]
  let M₀ := R ⧸ Ideal.ofList rs • (⊤ : Submodule R R)
  have hsmul : Ideal.ofList rs • (⊤ : Submodule R R) = q := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, hq_eq]
  let eQuot : M₀ ≃ₗ[R] (R ⧸ q) := Submodule.quotEquivOfEq _ _ hsmul
  have hlen_soc :
      (Module.finrank (ResidueField R) (TauCeti.socle R M₀) : ℕ∞) =
        Module.length (R ⧸ q) ((maximalIdeal (R ⧸ q)).socle (R ⧸ q)) := by
    have hsurj_res : Function.Surjective (algebraMap R (ResidueField R)) := residue_surjective
    have : RingHomSurjective (algebraMap R (ResidueField R)) := ⟨hsurj_res⟩
    let fRes : TauCeti.socle R M₀ →ₛₗ[algebraMap R (ResidueField R)] TauCeti.socle R M₀ :=
      { toFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r x ↦ (algebraMap_smul (ResidueField R) r x).symm }
    have h1 : Module.length R (TauCeti.socle R M₀) =
        Module.length (ResidueField R) (TauCeti.socle R M₀) :=
      LinearMap.length_eq_of_bijective fRes Function.bijective_id
    rw [← Module.length_eq_finrank, ← h1,
      ← socle_maximalIdeal_eq_socle R M₀,
      ((maximalIdeal R).socleEquiv eQuot).length_eq,
      length_socle_maximalIdeal_quotient_eq q]
  exact ⟨fun h ↦ by rw [← hlen_soc, h]; rfl,
    fun h ↦ Nat.cast_injective (R := ℕ∞) (hlen_soc.trans h)⟩

/-- Over a Cohen–Macaulay local ring `R`, `R` is Iwanaga–Gorenstein if and only if there exists an
inf-irreducible parameter ideal of `R`. -/
theorem isIwanagaGorenstein_iff_exists_isParameterIdeal_infIrred_of_cm :
    TauCeti.IsIwanagaGorenstein R ↔ ∃ q : Ideal R, IsParameterIdeal R q ∧ InfIrred q :=
  ⟨fun hIG ↦
    let ⟨q, hq⟩ := exists_isParameterIdeal R
    ⟨q, hq, (isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal hq).mp hIG⟩,
   fun ⟨_, hq, hqi⟩ ↦
    (isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal hq).mpr hqi⟩

/-- Over a Cohen–Macaulay local ring `R`, `R` is Iwanaga–Gorenstein if and only if every parameter
ideal of `R` is inf-irreducible. -/
theorem isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred_of_cm :
    TauCeti.IsIwanagaGorenstein R ↔ ∀ q : Ideal R, IsParameterIdeal R q → InfIrred q :=
  ⟨fun hIG _ hq ↦
    (isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal hq).mp hIG,
   fun hall ↦
    let ⟨q, hq⟩ := exists_isParameterIdeal R
    (isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal hq).mpr (hall q hq)⟩

end MatsumuraGorenstein

section GorensteinArtinHomEquiv

private local instance instModuleQuotientSocle {B : Type u} [CommRing B] (I : Ideal B) :
    Module (B ⧸ I) (I.socle B) :=
  (show Module.IsTorsionBySet B (I.socle B) I from fun x r ↦ Subtype.ext (x.2 r.1 r.2)).module

private local instance instIsScalarTowerQuotientSocle {B : Type u} [CommRing B] (I : Ideal B) :
    IsScalarTower B (B ⧸ I) (I.socle B) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private lemma baer_quotient_socle {B : Type u} [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    [hbG : IsGorensteinArtin B] (I : Ideal B) :
    Module.Baer (B ⧸ I) (I.socle B) := by
  let π : B →+* B ⧸ I := Ideal.Quotient.mk I
  intro J f
  let J' : Ideal B := J.comap π
  let f₀ : J' →ₗ[B] B :=
    { toFun := fun x ↦ (f ⟨π x.1, x.2⟩).1
      map_add' := fun x y ↦
        congrArg Subtype.val (f.map_add ⟨π x.1, x.2⟩ ⟨π y.1, y.2⟩)
      map_smul' := fun r x ↦ by
        have hsmul : (⟨π (r • x).1, (r • x).2⟩ : J) = π r • ⟨π x.1, x.2⟩ :=
          Subtype.ext (map_mul π r x.1)
        exact congrArg Subtype.val ((congrArg f hsmul).trans (f.map_smul (π r) ⟨π x.1, x.2⟩)) }
  obtain ⟨g₀, hg₀⟩ := hbG.baer J' f₀
  have hy₀ : g₀ 1 ∈ I.socle B := by
    rw [Ideal.mem_socle_iff]
    intro a ha
    have haJ' : a ∈ J' := by
      change π a ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact J.zero_mem
    have h1 : a • g₀ 1 = g₀ a := by simpa [smul_eq_mul] using (g₀.map_smul a 1).symm
    rw [h1, hg₀ a haJ']
    have h0 : (⟨π a, haJ'⟩ : J) = 0 := Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    change (f ⟨π a, haJ'⟩).1 = 0
    rw [h0, map_zero, ZeroMemClass.coe_zero]
  let y : I.socle B := ⟨g₀ 1, hy₀⟩
  refine ⟨LinearMap.toSpanSingleton (B ⧸ I) (I.socle B) y, fun q hq ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  apply Subtype.ext
  change (b • y : I.socle B).1 = (f ⟨π b, hq⟩).1
  have hb_smul : (b • y : I.socle B).1 = g₀ b := by
    simpa [y, smul_eq_mul] using (g₀.map_smul b 1).symm
  exact hb_smul.trans (hg₀ b hq)

private lemma nonempty_quotient_linearEquiv_socle {B : Type u} [CommRing B] [IsLocalRing B]
    [IsArtinianRing B] [hbG : IsGorensteinArtin B] {I : Ideal B} (hIm : I ≤ maximalIdeal B)
    [IsLocalRing (B ⧸ I)] [hIG : IsGorensteinArtin (B ⧸ I)] :
    Nonempty ((B ⧸ I) ≃ₗ[B ⧸ I] I.socle B) := by
  let Q := B ⧸ I
  let π : B →+* Q := Ideal.Quotient.mk I
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : RingHomSurjective π := ⟨hsurj⟩
  have : IsArtinianRing Q := isArtinian_of_tower B inferInstance
  have hBaer : Module.Baer Q (I.socle B) := baer_quotient_socle I
  have : Module.Injective Q (I.socle B) := hBaer.injective
  have hcomap : (maximalIdeal Q).comap π = maximalIdeal B :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective π hsurj)
  let φSoc : (maximalIdeal B).socle B →ₛₗ[π] (maximalIdeal Q).socle (I.socle B) :=
    { toFun := fun z ↦
        ⟨⟨z.1, Ideal.socle_antitone B hIm z.2⟩, fun m' hm' ↦ by
          obtain ⟨m, rfl⟩ := hsurj m'
          have hm : m ∈ maximalIdeal B := hcomap ▸ hm'
          exact Subtype.ext (z.2 m hm)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_bij : Function.Bijective φSoc :=
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun w : (maximalIdeal Q).socle (I.socle B) ↦ w.1.1) h),
     fun w ↦ ⟨⟨w.1.1, fun m hm ↦ by
       have hm' : π m ∈ maximalIdeal Q := by rwa [← hcomap] at hm
       exact congrArg Subtype.val (w.2 (π m) hm')⟩, rfl⟩⟩
  have hlen_soc : Module.length Q ((maximalIdeal Q).socle (I.socle B)) = 1 :=
    (LinearMap.length_eq_of_bijective φSoc hφ_bij).symm.trans hbG.length_socle_eq_one
  have : IsSimpleModule Q ((maximalIdeal Q).socle (I.socle B)) :=
    Module.length_eq_one_iff.mp hlen_soc
  have : IsSimpleModule Q ((maximalIdeal Q).socle Q) :=
    (isGorensteinArtin_iff_isSimpleModule_socle Q).mp hIG
  obtain ⟨eSoc⟩ :=
    nonempty_linearEquiv_of_isSimpleModule Q
      ((maximalIdeal Q).socle Q) ((maximalIdeal Q).socle (I.socle B))
  obtain ⟨ψ, hψ_ext⟩ :=
    Module.Injective.out ((maximalIdeal Q).socle Q).subtype
      (Submodule.injective_subtype _)
      (((maximalIdeal Q).socle (I.socle B)).subtype.comp eSoc.toLinearMap)
  have hsocMap : (maximalIdeal Q).socleMap ψ = eSoc.toLinearMap := by
    ext x
    exact congrArg Subtype.val (hψ_ext x)
  have hψ_inj : Function.Injective ψ :=
    (LinearMap.injective_iff_socleMap_maximalIdeal_injective ψ).mpr
      (hsocMap.symm ▸ eSoc.injective)
  let idSoc : I.socle B →ₛₗ[π] I.socle B :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let idQuot : Q →ₛₗ[π] Q :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hlen_eq : Module.length Q Q = Module.length Q (I.socle B) := by
    rw [← LinearMap.length_eq_of_bijective idQuot Function.bijective_id,
      ← LinearMap.length_eq_of_bijective idSoc Function.bijective_id,
      hbG.length_socle_eq_length_quotient I]
  have : Module.Finite B (I.socle B) := Module.Finite.of_fg (IsNoetherian.noetherian _)
  have : Module.Finite Q (I.socle B) := Module.Finite.of_restrictScalars_finite B Q (I.socle B)
  exact ⟨LinearEquiv.ofBijective ψ (LinearMap.bijective_of_injective_of_length_eq hψ_inj hlen_eq)⟩

/-- Over a commutative local ring `R`, if `b ≤ a` are ideals contained in `maximalIdeal R` such
that `R ⧸ b` is Artinian and both `R ⧸ a` and `R ⧸ b` are Gorenstein Artinian local rings, then
`(R ⧸ a) →ₗ[R] (R ⧸ b)` is `R`-linearly equivalent to `R ⧸ a`. -/
theorem nonempty_hom_quotient_linearEquiv_of_isGorensteinArtin
    {R : Type u} [CommRing R] [IsLocalRing R] {a b : Ideal R}
    (hba : b ≤ a) (ham : a ≤ maximalIdeal R) [IsArtinianRing (R ⧸ b)]
    [IsLocalRing (R ⧸ a)] [IsLocalRing (R ⧸ b)]
    (haG : IsGorensteinArtin (R ⧸ a)) (hbG : IsGorensteinArtin (R ⧸ b)) :
    Nonempty (((R ⧸ a) →ₗ[R] (R ⧸ b)) ≃ₗ[R] (R ⧸ a)) := by
  have : IsGorensteinArtin (R ⧸ b) := hbG
  let B := R ⧸ b
  let πb : R →+* B := Ideal.Quotient.mk b
  have hsurj_b : Function.Surjective (algebraMap R B) := Ideal.Quotient.mk_surjective
  let I : Ideal B := a.map πb
  have hIm : I ≤ maximalIdeal B :=
    (Ideal.map_mono ham).trans_eq
      (map_maximalIdeal_of_surjective πb Ideal.Quotient.mk_surjective)
  let eAlg : (B ⧸ I) ≃ₐ[R] (R ⧸ a) := DoubleQuot.quotQuotEquivQuotOfLEₐ R hba
  let eRing : (B ⧸ I) ≃+* (R ⧸ a) := eAlg.toRingEquiv
  have : Nontrivial (B ⧸ I) := eRing.toEquiv.nontrivial
  have : IsLocalRing (B ⧸ I) := .of_surjective' eRing.symm.toRingHom eRing.symm.surjective
  have : IsGorensteinArtin (B ⧸ I) := eRing.isGorensteinArtin_iff.mpr haG
  have : IsScalarTower R (B ⧸ I) (I.socle B) :=
    ⟨fun r q x ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact mul_smul (πb r) s x⟩
  obtain ⟨eSocQuot⟩ := nonempty_quotient_linearEquiv_socle hIm
  have hsoc_tor : I.socle B = Submodule.torsionBySet B B I :=
    (Ideal.socle_self_eq_bot_colon I).trans (Ideal.bot_colon_eq_torsionBySet I)
  let eHomB : ((B ⧸ I) →ₗ[B] B) ≃ₗ[R] I.socle B :=
    ((Ideal.quotientLinearMapEquivTorsionBySet I B).trans
      (LinearEquiv.ofEq _ _ hsoc_tor.symm)).restrictScalars R
  let eHomR : ((R ⧸ a) →ₗ[R] B) ≃ₗ[R] ((B ⧸ I) →ₗ[B] B) :=
    (LinearEquiv.arrowCongr eAlg.toLinearEquiv.symm (LinearEquiv.refl R B)).trans
      (restrictScalarsEquivOfSurjective hsurj_b).symm
  exact ⟨eHomR.trans (eHomB.trans ((eSocQuot.restrictScalars R).symm.trans eAlg.toLinearEquiv))⟩

/-- Over a commutative local ring `R`, if `a` and `b` are inf-irreducible parameter ideals of `R`
with `b ≤ a`, then `(R ⧸ a) →ₗ[R] (R ⧸ b)` is `R`-linearly equivalent to `R ⧸ a`. -/
theorem nonempty_hom_quotient_linearEquiv_of_isParameterIdeal_infIrred
    {R : Type u} [CommRing R] [IsLocalRing R] {a b : Ideal R}
    (ha : IsParameterIdeal R a) (hb : IsParameterIdeal R b) (hba : b ≤ a)
    (hai : InfIrred a) (hbi : InfIrred b) :
    Nonempty (((R ⧸ a) →ₗ[R] (R ⧸ b)) ≃ₗ[R] (R ⧸ a)) := by
  have : IsLocalRing (R ⧸ a) := ha.isLocalRing_quotient
  have : IsLocalRing (R ⧸ b) := hb.isLocalRing_quotient
  have : IsArtinianRing (R ⧸ a) := ha.isArtinianRing_quotient
  have : IsArtinianRing (R ⧸ b) := hb.isArtinianRing_quotient
  have haG : IsGorensteinArtin (R ⧸ a) :=
    infIrred_bot_iff_isGorensteinArtin.mp (infIrred_iff_infIrred_bot_quotient.mp hai)
  have hbG : IsGorensteinArtin (R ⧸ b) :=
    infIrred_bot_iff_isGorensteinArtin.mp (infIrred_iff_infIrred_bot_quotient.mp hbi)
  exact nonempty_hom_quotient_linearEquiv_of_isGorensteinArtin hba ha.le_maximalIdeal haG hbG

end GorensteinArtinHomEquiv

section Witnesses

/-- On the zero-dimensional Gorenstein Artinian local ring `ZMod 4`, the zero ideal `⊥` is
inf-irreducible. -/
theorem infIrred_bot_zmod4 : InfIrred (⊥ : Ideal (ZMod 4)) := by
  have : IsLocalRing (ZMod 4) := instIsLocalRingZMod4
  exact infIrred_bot_iff_isGorensteinArtin.mpr instIsGorensteinArtinZMod4

/-- On the zero-dimensional Cohen–Macaulay local ring `TrivSqZeroExt ℚ (Fin 2 → ℚ)`, the zero ideal
`⊥` is a parameter ideal. -/
theorem isParameterIdeal_bot_trivSqZeroExt_rat_fin_two :
    IsParameterIdeal (TrivSqZeroExt ℚ (Fin 2 → ℚ)) ⊥ := by
  have : TauCeti.Ring.IsCohenMacaulay (TrivSqZeroExt ℚ (Fin 2 → ℚ)) :=
    TrivSqZeroExt.isCohenMacaulay_ring_rat_fin_two
  have hdim : ringKrullDim (TrivSqZeroExt ℚ (Fin 2 → ℚ)) = 0 := by
    rw [TrivSqZeroExt.ringKrullDim_eq, ringKrullDim_eq_zero_of_field ℚ]
  exact (isParameterIdeal_iff_eq_bot_of_ringKrullDim_eq_zero hdim).mpr rfl

/-- On the zero-dimensional Cohen–Macaulay non-Gorenstein local ring
`TrivSqZeroExt ℚ (Fin 2 → ℚ)`, the parameter ideal `⊥` is not inf-irreducible. -/
theorem not_infIrred_bot_trivSqZeroExt_rat_fin_two :
    ¬ InfIrred (⊥ : Ideal (TrivSqZeroExt ℚ (Fin 2 → ℚ))) := by
  have : TauCeti.Ring.IsCohenMacaulay (TrivSqZeroExt ℚ (Fin 2 → ℚ)) :=
    TrivSqZeroExt.isCohenMacaulay_ring_rat_fin_two
  intro hirr
  exact TrivSqZeroExt.not_isIwanagaGorenstein_rat_fin_two <|
    (isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal
      isParameterIdeal_bot_trivSqZeroExt_rat_fin_two).mpr hirr

/-- The one-dimensional regular local ring `ℤ_(2)` is Iwanaga–Gorenstein. -/
theorem isIwanagaGorenstein_span_two_int :
    TauCeti.IsIwanagaGorenstein (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R₂ := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let x : R₂ := algebraMap ℤ R₂ 2
  have : IsRegularLocalRing R₂ := isRegularLocalRing_prime_localization 2
  have hmax : Ideal.span {x} = maximalIdeal R₂ :=
    (Ideal.ofList_singleton x).symm.trans (ofList_singleton_prime_localization_eq_maximalIdeal 2)
  have hx_max : x ∈ maximalIdeal R₂ := hmax ▸ Ideal.mem_span_singleton_self x
  have hreg : RingTheory.Sequence.IsRegular R₂ [x] := isRegular_singleton_prime_localization 2
  have hx_reg : IsSMulRegular R₂ x :=
    ((RingTheory.Sequence.isRegular_cons_iff R₂ x []).mp hreg).1
  have : (Ideal.span {x}).IsMaximal := hmax.symm ▸ maximalIdeal.isMaximal R₂
  let instField : Field (R₂ ⧸ Ideal.span {x}) := Ideal.Quotient.field (Ideal.span {x})
  have hid0 : CategoryTheory.injectiveDimension
      (ModuleCat.of (R₂ ⧸ Ideal.span {x}) (R₂ ⧸ Ideal.span {x})) = 0 :=
    (instIsGorensteinArtinOfField (R₂ ⧸ Ideal.span {x})).injectiveDimension_eq_zero.1
  have hid1 : CategoryTheory.injectiveDimension (ModuleCat.of R₂ R₂) = 1 := by
    rw [← injectiveDimension_quotient_span_singleton_add_one hx_max hx_reg, hid0, zero_add]
  rw [CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top, hid1]
  decide

/-- In the one-dimensional Gorenstein local ring `ℤ_(2)`, the parameter ideal
`Ideal.span {algebraMap ℤ _ 2}` is inf-irreducible. -/
theorem infIrred_two_localization_int :
    InfIrred (Ideal.span {algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R₂ := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  have : IsRegularLocalRing R₂ := isRegularLocalRing_prime_localization 2
  have : TauCeti.Ring.IsCohenMacaulay R₂ :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr TauCeti.IsRegularLocalRing.isCohenMacaulay
  exact (isIwanagaGorenstein_iff_infIrred_of_isParameterIdeal
    isParameterIdeal_two_localization_int).mp isIwanagaGorenstein_span_two_int

/-- In the one-dimensional Gorenstein local ring `ℤ_(2)`, the non-prime parameter ideal
`Ideal.span {(algebraMap ℤ _ 2) ^ 2}` is also inf-irreducible. -/
theorem infIrred_four_localization_int :
    InfIrred
      (Ideal.span {(algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2) ^ 2}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R₂ := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  have : IsRegularLocalRing R₂ := isRegularLocalRing_prime_localization 2
  have : TauCeti.Ring.IsCohenMacaulay R₂ :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hparam : IsParameterIdeal R₂ (Ideal.span {(algebraMap ℤ R₂ 2) ^ 2}) :=
    isParameterIdeal_two_localization_int.pow_of_ringKrullDim_eq_one
      (ringKrullDim_prime_localization 2) (by decide)
  exact (isIwanagaGorenstein_iff_forall_isParameterIdeal_infIrred_of_cm.mp
    isIwanagaGorenstein_span_two_int) _ hparam

end Witnesses

end Papers.arxiv_1308_6044
