module

public import PaperLib.RingTheory.Depth.LocalCohomology
public import PaperLib.RingTheory.KrullDimension.SystemOfParameters

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Filtration
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Local Maximal-Torsion Avoidance, Parameter Associated Primes, and Cyclic Splitting

Formalizes the local-torsion, system-of-parameters associated-prime persistence, and cyclic-product
and colon-ideal decomposition lemmas of Kamal Bahmanpour and Reza Naghipour, *A new
characterization of Cohen-Macaulay rings* (`arXiv:1308.6044v1`).

Over a commutative Noetherian local ring `(R, 𝔪)`:
- `Γ_𝔪(M) ≠ ⊥` holds if and only if `𝔪 ∈ Ass_R(M)` (for any `R`-module `M`, and in particular for
  `M = R`).
- For every `x ∈ 𝔪`, Artin–Rees on `(x)` and `I = Γ_𝔪(R)` produces an integer `n ≥ 1` with
  `(x ^ n) ⊓ Γ_𝔪(R) = ⊥` (and in fact one simultaneously killing `Γ_𝔪(R)` under multiplication by
  `x ^ n`).
- Whenever `dim R = d ≥ 1` and `𝔪 ∈ Ass_R(R)` (equivalently `Γ_𝔪(R) ≠ ⊥`), inductive quotient
  descent yields a system of parameters `rs` of `R` such that `𝔪 ∈ Ass_R(R ⧸ (rs.take i))` for
  every `1 ≤ i ≤ d`; consequently, if the final parameter of every system of parameters is regular
  modulo the preceding parameters, then `𝔪 ∉ Ass_R(R)`.
- Over any commutative local ring, a cyclic direct product `M × N` has at least one subsingleton
  factor; over any commutative ring, `((b ^ 2) :_R (b)) = (b) ⊔ (0 :_R (b))`; and over a Noetherian
  local ring, `(0 :_R (b)) = Γ_𝔪(R)` whenever `√(b) = 𝔪` and `b` annihilates `Γ_𝔪(R)`.
- Concrete intended-domain witnesses on `Localization.AtPrime (IsLocalRing.embeddedOriginIdeal ℚ)`
  verify every hypothesis and conclusion simultaneously in positive Krull dimension.

## Main declarations

- `Papers.arxiv_1308_6044.exists_pow_smul_powerTorsion_eq_bot`,
  `Papers.arxiv_1308_6044.powerTorsion_maximalIdeal_ne_bot_iff_mem_associatedPrimes`,
  `Papers.arxiv_1308_6044.powerTorsion_ne_bot_iff_maximalIdeal_mem_associatedPrimes`,
  `Papers.arxiv_1308_6044.colon_span_singleton_pow_two`
- `Papers.arxiv_1308_6044.subsingleton_or_subsingleton_of_prod`
- `Papers.arxiv_1308_6044.exists_pos_pow_span_singleton_inf_powerTorsion_eq_bot`,
  `Papers.arxiv_1308_6044.exists_pow_span_singleton_inf_powerTorsion_eq_bot`,
  `Papers.arxiv_1308_6044.exists_pos_pow_mul_powerTorsion_eq_zero_and_inf_eq_bot`,
  `Papers.arxiv_1308_6044.bot_colon_span_singleton_eq_powerTorsion`
- `Papers.arxiv_1308_6044.exists_isListSystemOfParameters_maximalIdeal_mem_associatedPrimes`,
  `Papers.arxiv_1308_6044.exists_sop_maximalIdeal_mem_associatedPrimes_of_powerTorsion_ne_bot`
- `Papers.arxiv_1308_6044.isListSystemOfParameters_length_eq_of_ringKrullDim_eq`,
  `Papers.arxiv_1308_6044.isListSystemOfParameters_length_pos`,
  `Papers.arxiv_1308_6044.maximalIdeal_notMem_associatedPrimes_of_forall_append_isSMulRegular`,
  `Papers.arxiv_1308_6044.maximalIdeal_notMem_associatedPrimes_of_forall_dropLast_isSMulRegular`
- `Papers.arxiv_1308_6044.X_zero_localization_embeddedOriginIdeal_sq_eq_zero`,
  `Papers.arxiv_1308_6044.X_one_mul_X_zero_localization_embeddedOriginIdeal_eq_zero`,
  `Papers.arxiv_1308_6044.X_zero_localization_embeddedOriginIdeal_ne_zero`,
  `Papers.arxiv_1308_6044.X_zero_mem_powerTorsion_localization_embeddedOriginIdeal`,
  `Papers.arxiv_1308_6044.powerTorsion_localization_embeddedOriginIdeal_ne_bot`,
  `Papers.arxiv_1308_6044.maximalIdeal_mem_associatedPrimes_localization_embeddedOriginIdeal`,
  `Papers.arxiv_1308_6044.span_X_one_pow_one_inf_powerTorsion_embeddedOriginIdeal_eq_bot`

## Source correspondence

In `main.tex` (`arXiv:1308.6044v1`):
- Section 1, Lemma 1.2(i) (line 117):
  `Papers.arxiv_1308_6044.exists_pow_span_singleton_inf_powerTorsion_eq_bot`.
- Section 1, Lemma 1.2(ii) (lines 119–120):
  `Papers.arxiv_1308_6044.exists_sop_maximalIdeal_mem_associatedPrimes_of_powerTorsion_ne_bot`.
- Section 2, Lemma 2.1(i) (lines 131–138):
  `Papers.arxiv_1308_6044.exists_pos_pow_span_singleton_inf_powerTorsion_eq_bot`.
- Section 2, Lemma 2.1(ii) (lines 134–140):
  `Papers.arxiv_1308_6044.powerTorsion_ne_bot_iff_maximalIdeal_mem_associatedPrimes`,
  `Papers.arxiv_1308_6044.exists_isListSystemOfParameters_maximalIdeal_mem_associatedPrimes`.
- Section 2, Corollary 2.2 (lines 142–145):
  `Papers.arxiv_1308_6044.maximalIdeal_notMem_associatedPrimes_of_forall_append_isSMulRegular`,
  `Papers.arxiv_1308_6044.maximalIdeal_notMem_associatedPrimes_of_forall_dropLast_isSMulRegular`.
- Section 2, Theorem 2.3 and Corollary 2.4 `d = 1` colon and cyclic-product helpers (lines 162–170,
  175–183): `Papers.arxiv_1308_6044.colon_span_singleton_pow_two`,
  `Papers.arxiv_1308_6044.exists_pos_pow_mul_powerTorsion_eq_zero_and_inf_eq_bot`,
  `Papers.arxiv_1308_6044.bot_colon_span_singleton_eq_powerTorsion`,
  `Papers.arxiv_1308_6044.subsingleton_or_subsingleton_of_prod`.
-/

public section

namespace Papers.arxiv_1308_6044

open IsLocalRing

section PowerTorsionAndColon

/-- Over a Noetherian commutative ring `R`, for any ideal `I` and finitely generated `R`-module `M`,
some power `I ^ m` annihilates the `I`-power torsion submodule `I.powerTorsion M`. -/
theorem exists_pow_smul_powerTorsion_eq_bot {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ m : ℕ, (I ^ m) • I.powerTorsion M = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.powerTorsion M)
  have hsub : (s : Set M) ⊆ I.powerTorsion M := hs ▸ Submodule.subset_span
  suffices ∀ t : Finset M, (t : Set M) ⊆ I.powerTorsion M →
      ∃ m : ℕ, (I ^ m) • Submodule.span R (t : Set M) = ⊥ by
    obtain ⟨m, hm⟩ := this s hsub
    exact ⟨m, hs ▸ hm⟩
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _
    exact ⟨0, by simp⟩
  | insert y t _ ih =>
    intro ht
    have hy : y ∈ I.powerTorsion M := ht (Finset.mem_coe.mpr (Finset.mem_insert_self y t))
    have ht' : (t : Set M) ⊆ I.powerTorsion M :=
      fun z hz ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hz)))
    obtain ⟨m₁, hm₁⟩ := I.mem_powerTorsion_iff.mp hy
    obtain ⟨m₂, hm₂⟩ := ih ht'
    refine ⟨m₁ + m₂, le_bot_iff.mp ?_⟩
    rw [Finset.coe_insert, Submodule.span_insert, Submodule.smul_sup]
    refine sup_le ?_ ?_
    · refine (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right m₁ m₂))).trans ?_
      rw [Submodule.smul_le]
      intro r hr z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [Submodule.mem_bot, smul_comm r c y, hm₁ r hr, smul_zero]
    · exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_left m₂ m₁))).trans_eq hm₂

/-- Over a commutative Noetherian local ring `(R, 𝔪)`, the `𝔪`-power torsion submodule of an
`R`-module `M` is nonzero if and only if `𝔪 ∈ associatedPrimes R M`. -/
theorem powerTorsion_maximalIdeal_ne_bot_iff_mem_associatedPrimes {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M] :
    (IsLocalRing.maximalIdeal R).powerTorsion M ≠ ⊥ ↔
      IsLocalRing.maximalIdeal R ∈ associatedPrimes R M := by
  refine ⟨fun hne ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨p, hp, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R y hy0
    obtain ⟨n, hn⟩ := (IsLocalRing.maximalIdeal R).mem_powerTorsion_iff.mp hy
    have hmp : IsLocalRing.maximalIdeal R ≤ p := fun a ha ↦
      hp.isPrime.mem_of_pow_mem n (hle ((Submodule.mem_colon_singleton).mpr
        ((Submodule.mem_bot R).mpr (hn (a ^ n) (Ideal.pow_mem_pow ha n)))))
    have hpm : p ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hp.isPrime.ne_top
    exact le_antisymm hmp hpm ▸ hp
  · obtain ⟨hm_prime, x, hcolon⟩ := isAssociatedPrime_iff.mp hm
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hm_prime.ne_top (hcolon.trans (by simp))
    refine (Submodule.ne_bot_iff _).mpr ⟨x, ?_, hx0⟩
    refine (IsLocalRing.maximalIdeal R).mem_powerTorsion_iff.mpr ⟨1, fun a ha ↦ ?_⟩
    rw [pow_one, hcolon, Submodule.mem_colon_singleton, Submodule.mem_bot] at ha
    exact ha

/-- Over a commutative Noetherian local ring `(R, 𝔪)`, `(maximalIdeal R).powerTorsion R ≠ ⊥` holds
if and only if `maximalIdeal R ∈ associatedPrimes R R`. -/
theorem powerTorsion_ne_bot_iff_maximalIdeal_mem_associatedPrimes {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] :
    (IsLocalRing.maximalIdeal R).powerTorsion R ≠ ⊥ ↔
      IsLocalRing.maximalIdeal R ∈ associatedPrimes R R :=
  powerTorsion_maximalIdeal_ne_bot_iff_mem_associatedPrimes

/-- Over any commutative ring `R` and element `b : R`, the colon ideal
`(Ideal.span {b ^ 2}).colon (Ideal.span {b})` decomposes as
`Ideal.span {b} ⊔ (⊥ : Ideal R).colon (Ideal.span {b})`. -/
theorem colon_span_singleton_pow_two {R : Type*} [CommRing R] (b : R) :
    (Ideal.span {b ^ 2}).colon (Ideal.span {b}) =
      Ideal.span {b} ⊔ (⊥ : Ideal R).colon (Ideal.span {b}) := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (fun x hx ↦ ?_) ?_)
  · have hxb : x * b ∈ Ideal.span {b ^ 2} :=
      Submodule.mem_colon.mp hx b (Ideal.mem_span_singleton_self b)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hxb
    refine Submodule.mem_sup.mpr ⟨b * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩, x - b * c, ?_,
      add_sub_cancel (b * c) x⟩
    rw [Submodule.mem_colon]
    intro s hs
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [Submodule.mem_bot, smul_eq_mul]
    calc
      (x - b * c) * (b * d) = (x * b - b ^ 2 * c) * d := by ring
      _ = 0 := by rw [hc, sub_self, zero_mul]
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [Submodule.mem_colon]
    intro s hs
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [smul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨c * d, by ring⟩
  · exact Submodule.colon_mono bot_le Set.Subset.rfl

end PowerTorsionAndColon

section CyclicProdSplitting

/-- Over a commutative local ring `R`, if the direct product `M × N` of two `R`-modules is cyclic
(`Module.IsPrincipal R (M × N)`), then `M` is subsingleton or `N` is subsingleton. -/
theorem subsingleton_or_subsingleton_of_prod {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : Module.IsPrincipal R (M × N)) : Subsingleton M ∨ Subsingleton N := by
  obtain ⟨⟨m₀, n₀⟩, htop⟩ := (Submodule.isPrincipal_iff _).mp (Module.isPrincipal_def.mp h)
  have hm₀ : (m₀, (0 : N)) ∈ Submodule.span R {(m₀, n₀)} := htop ▸ Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm₀
  have hr₁ : (1 - r) • m₀ = 0 := by
    rw [sub_smul, one_smul, (Prod.mk.inj hr).1, sub_self]
  have hr₂ : r • n₀ = 0 := (Prod.mk.inj hr).2
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with hu | hu
  · right
    have hn₀ : n₀ = 0 := hu.smul_eq_zero.mp hr₂
    refine subsingleton_of_forall_eq 0 fun n ↦ ?_
    have hn : ((0 : M), n) ∈ Submodule.span R {(m₀, n₀)} := htop ▸ Submodule.mem_top
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hn
    simpa [hn₀] using (Prod.mk.inj hs).2.symm
  · left
    have hm₀_zero : m₀ = 0 := hu.smul_eq_zero.mp hr₁
    refine subsingleton_of_forall_eq 0 fun m ↦ ?_
    have hm : (m, (0 : N)) ∈ Submodule.span R {(m₀, n₀)} := htop ▸ Submodule.mem_top
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hm
    simpa [hm₀_zero] using (Prod.mk.inj hs).1.symm

end CyclicProdSplitting

section LocalTorsionAvoidance

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Over a commutative Noetherian local ring `(R, 𝔪)`, for every `x ∈ 𝔪` there exists an integer
`n ≥ 1` such that `Ideal.span {x ^ n} ⊓ (maximalIdeal R).powerTorsion R = ⊥`. -/
theorem exists_pos_pow_span_singleton_inf_powerTorsion_eq_bot {x : R} (hx : x ∈ maximalIdeal R) :
    ∃ n : ℕ, 1 ≤ n ∧ Ideal.span {x ^ n} ⊓ (maximalIdeal R).powerTorsion R = ⊥ := by
  let I : Ideal R := (maximalIdeal R).powerTorsion R
  let J : Ideal R := Ideal.span {x}
  obtain ⟨m, hm⟩ := exists_pow_smul_powerTorsion_eq_bot (maximalIdeal R) R
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul J I
  refine ⟨k + m + 1, by omega, le_bot_iff.mp ?_⟩
  have hJn : Ideal.span {x ^ (k + m + 1)} = J ^ (k + m + 1) • (⊤ : Submodule R R) := by
    rw [← Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top]
  rw [hJn, hk (k + m + 1) (by omega), show k + m + 1 - k = m + 1 by omega]
  have hJm : J ^ (m + 1) ≤ maximalIdeal R ^ m :=
    (Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).mpr hx) (m + 1)).trans
      (Ideal.pow_le_pow_right (Nat.le_succ m))
  exact (Submodule.smul_mono hJm inf_le_right).trans_eq hm

/-- Over a commutative Noetherian local ring `(R, 𝔪)`, for every `x ∈ 𝔪` there exists `n : ℕ` such
that `Ideal.span {x ^ n} ⊓ (maximalIdeal R).powerTorsion R = ⊥`. -/
theorem exists_pow_span_singleton_inf_powerTorsion_eq_bot {x : R} (hx : x ∈ maximalIdeal R) :
    ∃ n : ℕ, Ideal.span {x ^ n} ⊓ (maximalIdeal R).powerTorsion R = ⊥ :=
  let ⟨n, _, hn⟩ := exists_pos_pow_span_singleton_inf_powerTorsion_eq_bot hx
  ⟨n, hn⟩

/-- Over a commutative Noetherian local ring `(R, 𝔪)`, for every `x ∈ 𝔪` there exists `n ≥ 1` such
that `x ^ n` annihilates `(maximalIdeal R).powerTorsion R` and
`Ideal.span {x ^ n} ⊓ (maximalIdeal R).powerTorsion R = ⊥`. -/
theorem exists_pos_pow_mul_powerTorsion_eq_zero_and_inf_eq_bot {x : R} (hx : x ∈ maximalIdeal R) :
    ∃ n : ℕ, 1 ≤ n ∧ (∀ y ∈ (maximalIdeal R).powerTorsion R, x ^ n * y = 0) ∧
      Ideal.span {x ^ n} ⊓ (maximalIdeal R).powerTorsion R = ⊥ := by
  obtain ⟨n₁, hn₁, hinf⟩ := exists_pos_pow_span_singleton_inf_powerTorsion_eq_bot hx
  obtain ⟨m, hm⟩ := exists_pow_smul_powerTorsion_eq_bot (maximalIdeal R) R
  refine ⟨max n₁ m, le_trans hn₁ (le_max_left n₁ m), fun y hy ↦ ?_, le_bot_iff.mp ?_⟩
  · have hxpow : x ^ max n₁ m ∈ maximalIdeal R ^ m :=
      Ideal.pow_le_pow_right (le_max_right n₁ m) (Ideal.pow_mem_pow hx _)
    have hmem : (x ^ max n₁ m) • y ∈ (maximalIdeal R ^ m) • (maximalIdeal R).powerTorsion R :=
      Submodule.smul_mem_smul hxpow hy
    rwa [hm, Submodule.mem_bot, smul_eq_mul] at hmem
  · have hspan : Ideal.span {x ^ max n₁ m} ≤ Ideal.span {x ^ n₁} := by
      rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
      exact Ideal.pow_le_pow_right (le_max_left n₁ m)
    exact (inf_le_inf_right _ hspan).trans_eq hinf

/-- Over a commutative Noetherian local ring `(R, 𝔪)`, if `(Ideal.span {b}).radical = 𝔪` and `b`
annihilates `(maximalIdeal R).powerTorsion R`, then
`(⊥ : Ideal R).colon (Ideal.span {b}) = (maximalIdeal R).powerTorsion R`. -/
theorem bot_colon_span_singleton_eq_powerTorsion {b : R}
    (hrad : (Ideal.span {b}).radical = maximalIdeal R)
    (hb : ∀ y ∈ (maximalIdeal R).powerTorsion R, b * y = 0) :
    (⊥ : Ideal R).colon (Ideal.span {b}) = (maximalIdeal R).powerTorsion R := by
  refine le_antisymm (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨n, hn⟩ :=
      Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge (IsNoetherian.noetherian (maximalIdeal R))
    refine (maximalIdeal R).mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ ?_⟩
    have hxa : x • a ∈ (⊥ : Ideal R) := Submodule.mem_colon.mp hx a (hn ha)
    rw [Submodule.mem_bot, smul_eq_mul] at hxa
    rw [smul_eq_mul, mul_comm, hxa]
  · rw [Submodule.mem_colon]
    intro s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [Submodule.mem_bot, smul_eq_mul, ← mul_assoc, mul_comm y b, hb y hy, zero_mul]

end LocalTorsionAvoidance

section QuotientHelpers

variable {R : Type*} [CommRing R] [IsLocalRing R]

private lemma isListSystemOfParameters_pow_cons {b : R} {bs : List R}
    (hbs : IsListSystemOfParameters R (b :: bs)) {n : ℕ} (hn : n ≠ 0) :
    IsListSystemOfParameters R (b ^ n :: bs) := by
  obtain ⟨hnoeth, hrad, hlen⟩ := (isListSystemOfParameters_iff_ofList (b :: bs)).mp hbs
  refine (isListSystemOfParameters_iff_ofList (b ^ n :: bs)).mpr ⟨hnoeth, ?_, ?_⟩
  · rw [← hrad]
    refine le_antisymm (Ideal.radical_mono (Ideal.span_le.mpr ?_))
      (Ideal.radical_le_radical_iff.mpr (Ideal.span_le.mpr fun x hx ↦ ?_))
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span List.mem_cons_self) n
          (Nat.pos_of_ne_zero hn)
      · exact Ideal.subset_span (List.mem_cons_of_mem b hx')
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨n, Ideal.subset_span List.mem_cons_self⟩
      · exact Ideal.le_radical (Ideal.subset_span (List.mem_cons_of_mem (b ^ n) hx'))
  · simpa using hlen

private lemma powerTorsion_quotient_singleton_ne_bot {a : R}
    (ha_sub : IsSubsystemOfParameters R [a])
    (hpt : (maximalIdeal R).powerTorsion R ≠ ⊥)
    (hinf : Ideal.span {a} ⊓ (maximalIdeal R).powerTorsion R = ⊥) :
    let _ : IsLocalRing (R ⧸ Ideal.ofList [a]) := ha_sub.isLocalRing_quotient
    (maximalIdeal (R ⧸ Ideal.ofList [a])).powerTorsion (R ⧸ Ideal.ofList [a]) ≠ ⊥ := by
  let _ : IsLocalRing (R ⧸ Ideal.ofList [a]) := ha_sub.isLocalRing_quotient
  let π := Ideal.Quotient.mk (Ideal.ofList [a])
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hpt
  obtain ⟨m, hm⟩ := (maximalIdeal R).mem_powerTorsion_iff.mp hy
  refine (Submodule.ne_bot_iff _).mpr ⟨π y, ?_, ?_⟩
  · refine (maximalIdeal (R ⧸ Ideal.ofList [a])).mem_powerTorsion_iff.mpr ⟨m, ?_⟩
    have hmap : maximalIdeal (R ⧸ Ideal.ofList [a]) ^ m = (maximalIdeal R ^ m).map π := by
      rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective, Ideal.map_pow]
    have hle :
        maximalIdeal (R ⧸ Ideal.ofList [a]) ^ m ≤
          (⊥ : Ideal (R ⧸ Ideal.ofList [a])).colon {π y} := by
      rw [hmap, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul,
        ← map_mul]
      have hry : r * y = 0 := hm r hr
      rw [hry, map_zero]
    intro z hz
    exact (Submodule.mem_bot _).mp (Submodule.mem_colon_singleton.mp (hle hz))
  · intro hπy
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.ofList_singleton] at hπy
    have hbot : y ∈ (⊥ : Ideal R) := hinf ▸ ⟨hπy, hy⟩
    exact hy0 ((Submodule.mem_bot R).mp hbot)

end QuotientHelpers

section ParameterAssociatedPrimes

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private lemma maximalIdeal_mem_associatedPrimes_of_quotient {a : R}
    (ha_sub : IsSubsystemOfParameters R [a]) (as : List R)
    (hm_quot :
      let _ : IsLocalRing (R ⧸ Ideal.ofList [a]) := ha_sub.isLocalRing_quotient
      maximalIdeal (R ⧸ Ideal.ofList [a]) ∈
        associatedPrimes (R ⧸ Ideal.ofList [a])
          ((R ⧸ Ideal.ofList [a]) ⧸
            Ideal.ofList (as.map (Ideal.Quotient.mk (Ideal.ofList [a]))))) :
    maximalIdeal R ∈ associatedPrimes R (R ⧸ Ideal.ofList (a :: as)) := by
  let _ : IsLocalRing (R ⧸ Ideal.ofList [a]) := ha_sub.isLocalRing_quotient
  let π := Ideal.Quotient.mk (Ideal.ofList [a])
  have : IsLocalHom π := .of_surjective π Ideal.Quotient.mk_surjective
  obtain ⟨_, z, hz⟩ := isAssociatedPrime_iff.mp hm_quot
  have hcons : Ideal.ofList [a] ⊔ Ideal.ofList as = Ideal.ofList (a :: as) := by
    rw [Ideal.ofList_singleton, Ideal.ofList_cons]
  let e : ((R ⧸ Ideal.ofList [a]) ⧸ Ideal.ofList (as.map π)) ≃+* (R ⧸ Ideal.ofList (a :: as)) :=
    (Ideal.quotEquivOfEq (Ideal.map_ofList π as).symm).trans
      ((DoubleQuot.quotQuotEquivQuotSup (Ideal.ofList [a]) (Ideal.ofList as)).trans
        (Ideal.quotEquivOfEq hcons))
  refine isAssociatedPrime_iff.mpr ⟨inferInstance, e z, ?_⟩
  ext r
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← maximalIdeal_comap π, Ideal.mem_comap,
    hz, Submodule.mem_colon_singleton, Submodule.mem_bot]
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (Ideal.ofList (as.map π)) (π (r * s)) = 0 ↔
    Ideal.Quotient.mk (Ideal.ofList (a :: as)) (r * s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_ofList, ← hcons,
    ← Ideal.mem_comap, Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]

/-- **System-of-parameters associated-prime persistence.** Over a commutative Noetherian local ring
`(R, 𝔪)` of Krull dimension `d ≥ 1` with `𝔪 ∈ associatedPrimes R R`, there exists a list system of
parameters `rs` of `R` such that `𝔪 ∈ associatedPrimes R (R ⧸ Ideal.ofList (rs.take i))` for every
`1 ≤ i ≤ d`. -/
theorem exists_isListSystemOfParameters_maximalIdeal_mem_associatedPrimes {d : ℕ}
    (hd : ringKrullDim R = d) (hd_pos : 1 ≤ d) (hm : maximalIdeal R ∈ associatedPrimes R R) :
    ∃ rs : List R, IsListSystemOfParameters R rs ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ d →
        maximalIdeal R ∈ associatedPrimes R (R ⧸ Ideal.ofList (rs.take i)) := by
  induction d generalizing R with
  | zero => exact absurd hd_pos (Nat.not_succ_le_zero 0)
  | succ k ih =>
    have hpt : (maximalIdeal R).powerTorsion R ≠ ⊥ :=
      powerTorsion_ne_bot_iff_maximalIdeal_mem_associatedPrimes.mpr hm
    obtain ⟨bs, hlen_bs, hbs, -⟩ := exists_isListSystemOfParameters_of_ringKrullDim_eq hd
    obtain ⟨b₁, bs', rfl⟩ : ∃ b₁ bs', bs = b₁ :: bs' := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by omega))
    have hb₁_mem : b₁ ∈ maximalIdeal R := hbs.mem_maximalIdeal List.mem_cons_self
    obtain ⟨n₁, hn₁_pos, hinf⟩ := exists_pos_pow_span_singleton_inf_powerTorsion_eq_bot hb₁_mem
    let a₁ : R := b₁ ^ n₁
    have hbs_a : IsListSystemOfParameters R ([a₁] ++ bs') :=
      isListSystemOfParameters_pow_cons hbs (by omega)
    have ha₁_sub : IsSubsystemOfParameters R [a₁] := hbs_a.isSubsystemOfParameters.of_append_left
    let _ : IsLocalRing (R ⧸ Ideal.ofList [a₁]) := ha₁_sub.isLocalRing_quotient
    let π := Ideal.Quotient.mk (Ideal.ofList [a₁])
    have hm₁ :
        maximalIdeal (R ⧸ Ideal.ofList [a₁]) ∈
          associatedPrimes (R ⧸ Ideal.ofList [a₁]) (R ⧸ Ideal.ofList [a₁]) :=
      powerTorsion_ne_bot_iff_maximalIdeal_mem_associatedPrimes.mp
        (powerTorsion_quotient_singleton_ne_bot ha₁_sub hpt hinf)
    have hm_one : maximalIdeal R ∈ associatedPrimes R (R ⧸ Ideal.ofList [a₁]) := by
      refine maximalIdeal_mem_associatedPrimes_of_quotient ha₁_sub [] ?_
      have heq : Ideal.ofList ([].map π) = (⊥ : Ideal (R ⧸ Ideal.ofList [a₁])) := by simp
      rw [heq]
      exact (LinearEquiv.AssociatedPrimes.eq
        (Submodule.quotEquivOfEqBot (⊥ : Ideal (R ⧸ Ideal.ofList [a₁])) rfl)).symm ▸ hm₁
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hbs'_nil : bs' = [] := List.length_eq_zero_iff.mp (by simpa using hlen_bs)
      subst hbs'_nil
      refine ⟨[a₁], hbs_a, fun i hi₁ hi₂ ↦ ?_⟩
      obtain rfl : i = 1 := by omega
      rw [List.take_succ_cons, List.take_zero]
      exact hm_one
    · have hd₁ : ringKrullDim (R ⧸ Ideal.ofList [a₁]) = (k : ℕ) := by
        have hdrop := ha₁_sub.ringKrullDim_quotient_add_length
        rw [List.length_singleton, Nat.cast_one, hd, Nat.cast_succ] at hdrop
        exact ENat.WithBot.add_one_cancel.mp hdrop
      obtain ⟨ts, hts, hts_ass⟩ := ih (R := R ⧸ Ideal.ofList [a₁]) hd₁ hk_pos hm₁
      let as' : List R :=
        ts.map (Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.ofList [a₁])))
      have hmap : as'.map π = ts := by
        simp [as', π, List.map_map, Function.comp_def,
          Function.surjInv_eq Ideal.Quotient.mk_surjective]
      have hrs : IsListSystemOfParameters R (a₁ :: as') := by
        refine (isListSystemOfParameters_append_iff ha₁_sub).mpr ?_
        change IsListSystemOfParameters (R ⧸ Ideal.ofList [a₁]) (as'.map π)
        rwa [hmap]
      refine ⟨a₁ :: as', hrs, fun i hi₁ hi₂ ↦ ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rw [List.take_succ_cons, List.take_zero]
        exact hm_one
      · rw [List.take_succ_cons]
        refine maximalIdeal_mem_associatedPrimes_of_quotient ha₁_sub (as'.take j) ?_
        change maximalIdeal (R ⧸ Ideal.ofList [a₁]) ∈
          associatedPrimes (R ⧸ Ideal.ofList [a₁])
            ((R ⧸ Ideal.ofList [a₁]) ⧸ Ideal.ofList ((as'.take j).map π))
        rw [List.map_take, hmap]
        exact hts_ass j hj_pos (by omega)

/-- Over a commutative Noetherian local ring `(R, 𝔪)` of Krull dimension `d ≥ 1` with
`(maximalIdeal R).powerTorsion R ≠ ⊥`, there exists a list system of parameters `rs` of `R` such
that `𝔪 ∈ associatedPrimes R (R ⧸ Ideal.ofList (rs.take i))` for every `1 ≤ i ≤ d`. -/
theorem exists_sop_maximalIdeal_mem_associatedPrimes_of_powerTorsion_ne_bot
    {d : ℕ} (hd : ringKrullDim R = d) (hd_pos : 1 ≤ d)
    (hpt : (maximalIdeal R).powerTorsion R ≠ ⊥) :
    ∃ rs : List R, IsListSystemOfParameters R rs ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ d →
        maximalIdeal R ∈ associatedPrimes R (R ⧸ Ideal.ofList (rs.take i)) :=
  exists_isListSystemOfParameters_maximalIdeal_mem_associatedPrimes hd hd_pos
    (powerTorsion_ne_bot_iff_maximalIdeal_mem_associatedPrimes.mp hpt)

end ParameterAssociatedPrimes

section CorollaryRegularLastParameter

/-- In a local ring `R` with `ringKrullDim R = d`, every list system of parameters has length
`d`. -/
theorem isListSystemOfParameters_length_eq_of_ringKrullDim_eq {R : Type*} [CommRing R]
    [IsLocalRing R] {rs : List R} (hrs : IsListSystemOfParameters R rs) {d : ℕ}
    (hd : ringKrullDim R = d) : rs.length = d := by
  have hcast : (rs.length : WithBot ℕ∞) = (d : WithBot ℕ∞) := hrs.length_eq_ringKrullDim.trans hd
  exact_mod_cast hcast

/-- In a local ring `R` of positive Krull dimension `d ≥ 1`, every list system of parameters has
positive length. -/
theorem isListSystemOfParameters_length_pos {R : Type*} [CommRing R] [IsLocalRing R]
    {rs : List R} (hrs : IsListSystemOfParameters R rs) {d : ℕ} (hd : ringKrullDim R = d)
    (hd_pos : 1 ≤ d) : 0 < rs.length := by
  have hlen := isListSystemOfParameters_length_eq_of_ringKrullDim_eq hrs hd
  omega

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Over a commutative Noetherian local ring `(R, 𝔪)` of Krull dimension `d ≥ 1`, if for every list
system of parameters `xs ++ [x]` of `R` the final element `x` is `(R ⧸ Ideal.ofList xs)`-regular,
then `𝔪 ∉ associatedPrimes R R`. -/
theorem maximalIdeal_notMem_associatedPrimes_of_forall_append_isSMulRegular
    {d : ℕ} (hd : ringKrullDim R = d) (hd_pos : 1 ≤ d)
    (hreg : ∀ (xs : List R) (x : R),
      IsListSystemOfParameters R (xs ++ [x]) → IsSMulRegular (R ⧸ Ideal.ofList xs) x) :
    maximalIdeal R ∉ associatedPrimes R R := by
  intro hm
  obtain ⟨rs, hrs, hass⟩ :=
    exists_isListSystemOfParameters_maximalIdeal_mem_associatedPrimes hd hd_pos hm
  have hlen : rs.length = d := isListSystemOfParameters_length_eq_of_ringKrullDim_eq hrs hd
  have hne : rs ≠ [] :=
    List.ne_nil_of_length_pos (isListSystemOfParameters_length_pos hrs hd hd_pos)
  let xs : List R := rs.dropLast
  let x : R := rs.getLast hne
  have happ : xs ++ [x] = rs := List.dropLast_append_getLast hne
  have hx_reg : IsSMulRegular (R ⧸ Ideal.ofList xs) x := hreg xs x (happ ▸ hrs)
  have hx_mem : x ∈ maximalIdeal R := hrs.mem_maximalIdeal (List.getLast_mem hne)
  have hm_xs : maximalIdeal R ∈ associatedPrimes R (R ⧸ Ideal.ofList xs) := by
    have htake : xs = rs.take (d - 1) := by
      change rs.dropLast = rs.take (d - 1)
      rw [List.dropLast_eq_take, hlen]
    rw [htake]
    rcases Nat.eq_or_lt_of_le hd_pos with rfl | hd_gt
    · rw [Nat.sub_self, List.take_zero, Ideal.ofList_nil]
      exact (LinearEquiv.AssociatedPrimes.eq (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl)).symm ▸
        hm
    · exact hass (d - 1) (by omega) (by omega)
  obtain ⟨hm_prime, z, hz⟩ := isAssociatedPrime_iff.mp hm_xs
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hm_prime.ne_top (hz.trans (by simp))
  have hxz : x • z = x • (0 : R ⧸ Ideal.ofList xs) := by
    rw [smul_zero]
    exact (Submodule.mem_bot R).mp (Submodule.mem_colon_singleton.mp (hz ▸ hx_mem))
  exact hz0 (hx_reg hxz)

/-- `dropLast`/`getLast` formulation: over a commutative Noetherian local ring `(R, 𝔪)` of Krull
dimension `d ≥ 1`, if for every list system of parameters `rs` of `R` the final entry `rs.getLast`
is regular on `R ⧸ Ideal.ofList rs.dropLast`, then `𝔪 ∉ associatedPrimes R R`. -/
theorem maximalIdeal_notMem_associatedPrimes_of_forall_dropLast_isSMulRegular
    {d : ℕ} (hd : ringKrullDim R = d) (hd_pos : 1 ≤ d)
    (hreg : ∀ (rs : List R) (hrs : IsListSystemOfParameters R rs),
      IsSMulRegular (R ⧸ Ideal.ofList rs.dropLast)
        (rs.getLast (List.ne_nil_of_length_pos
          (isListSystemOfParameters_length_pos hrs hd hd_pos)))) :
    maximalIdeal R ∉ associatedPrimes R R := by
  refine maximalIdeal_notMem_associatedPrimes_of_forall_append_isSMulRegular
    hd hd_pos fun xs x hrs ↦ ?_
  have h := hreg (xs ++ [x]) hrs
  have hdrop : (xs ++ [x]).dropLast = xs := by
    rw [List.dropLast_eq_take, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.take_left]
  rw [hdrop, List.getLast_append_singleton] at h
  exact h

end CorollaryRegularLastParameter

section EmbeddedOriginWitness

open MvPolynomial

private lemma X_zero_sq_eq_zero_field (k : Type*) [Field k] :
    (algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
      (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) k))) ^ 2 = 0 := by
  rw [← map_pow, ← map_pow]
  have hmem : (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ 2 ∈
      Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) k)) :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

private lemma X_one_mul_X_zero_eq_zero_field (k : Type*) [Field k] :
    algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
        (Ideal.Quotient.mk _ (X 1 : MvPolynomial (Fin 2) k)) *
      algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
        (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) k)) = 0 := by
  rw [← map_mul, ← map_mul, mul_comm (X (1 : Fin 2)) (X 0)]
  have hmem : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) k) ∈
      Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) k)) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

private lemma X_zero_ne_zero_field (k : Type*) [Field k] :
    algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
      (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) k)) ≠ 0 := by
  intro hy₀
  let I₀ := Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) k))
  let R := Localization.AtPrime (embeddedOriginIdeal k)
  obtain ⟨⟨s, hs⟩, hs0⟩ :=
    (IsLocalization.map_eq_zero_iff (embeddedOriginIdeal k).primeCompl R _).mp hy₀
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hf_notMem : constantCoeff f ≠ 0 := fun hf ↦
    hs (by rwa [SetLike.mem_coe, ← Ideal.mem_comap, comap_mk_embeddedOriginIdeal, RingHom.mem_ker])
  change Ideal.Quotient.mk I₀ f * Ideal.Quotient.mk I₀ (X 0) = 0 at hs0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at hs0
  obtain ⟨a, b, hab⟩ := hs0
  have hcancel : f = a * X 0 + b * X 1 :=
    mul_right_cancel₀ (X_ne_zero (R := k) (0 : Fin 2)) (by linear_combination -hab)
  exact hf_notMem (by simp [hcancel])

private lemma maximalIdeal_eq_colon_X_zero_field (k : Type*) [Field k] :
    maximalIdeal (Localization.AtPrime (embeddedOriginIdeal k)) =
      (⊥ : Ideal (Localization.AtPrime (embeddedOriginIdeal k))).colon
        {algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
          (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) k))} := by
  let R := Localization.AtPrime (embeddedOriginIdeal k)
  let y₀ : R := algebraMap (EmbeddedPlaneAlgebra k) R (Ideal.Quotient.mk _ (X 0))
  have hmax : maximalIdeal R =
      ((MvPolynomial.idealOfVars (Fin 2) k).map (Ideal.Quotient.mk _)).map
        (algebraMap (EmbeddedPlaneAlgebra k) R) := by
    rw [← MvPolynomial.ker_constantCoeff, ← embeddedOriginIdeal_def,
      Localization.AtPrime.map_eq_maximalIdeal]
  have hle : maximalIdeal R ≤ (⊥ : Ideal R).colon {y₀} := by
    rw [hmax, MvPolynomial.idealOfVars, Ideal.map_span, Ideal.map_span, Ideal.span_le]
    rintro z ⟨w, ⟨p, ⟨i, rfl⟩, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    fin_cases i
    · simpa [y₀, pow_two] using X_zero_sq_eq_zero_field k
    · exact X_one_mul_X_zero_eq_zero_field k
  have hne_top : (⊥ : Ideal R).colon {y₀} ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ (⊥ : Ideal R).colon {y₀} := htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul] at h1
    exact X_zero_ne_zero_field k h1
  exact (maximalIdeal.isMaximal R).eq_of_le hne_top hle

private lemma X_zero_mem_powerTorsion_field (k : Type*) [Field k] :
    algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
        (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) k)) ∈
      (maximalIdeal (Localization.AtPrime (embeddedOriginIdeal k))).powerTorsion
        (Localization.AtPrime (embeddedOriginIdeal k)) := by
  refine (maximalIdeal _).mem_powerTorsion_iff.mpr ⟨1, fun a ha ↦ ?_⟩
  rw [pow_one, maximalIdeal_eq_colon_X_zero_field k, Submodule.mem_colon_singleton,
    Submodule.mem_bot] at ha
  exact ha

private lemma maximalIdeal_mem_associatedPrimes_field (k : Type*) [Field k] :
    maximalIdeal (Localization.AtPrime (embeddedOriginIdeal k)) ∈
      associatedPrimes (Localization.AtPrime (embeddedOriginIdeal k))
        (Localization.AtPrime (embeddedOriginIdeal k)) := by
  let y₀ := algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
    (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) k))
  exact ⟨inferInstance, y₀,
    (maximalIdeal.isMaximal _).isPrime.radical.symm.trans
      (congrArg Ideal.radical (maximalIdeal_eq_colon_X_zero_field k))⟩

private lemma span_X_one_pow_one_inf_powerTorsion_eq_bot_field (k : Type*) [Field k] :
    Ideal.span
        {(algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
          (Ideal.Quotient.mk _ (X 1 : MvPolynomial (Fin 2) k))) ^ 1} ⊓
      (maximalIdeal (Localization.AtPrime (embeddedOriginIdeal k))).powerTorsion
        (Localization.AtPrime (embeddedOriginIdeal k)) = ⊥ := by
  let I₀ := Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) k))
  let R := Localization.AtPrime (embeddedOriginIdeal k)
  let y₁ : R := algebraMap (EmbeddedPlaneAlgebra k) R (Ideal.Quotient.mk I₀ (X 1))
  have hy₁_mem : y₁ ∈ maximalIdeal R :=
    (isListSystemOfParameters_X_one_localization_embeddedOriginIdeal k).mem_maximalIdeal
      (List.mem_singleton.mpr rfl)
  rw [eq_bot_iff]
  rintro z ⟨hz_span, hz_pt⟩
  rw [SetLike.mem_coe, pow_one, Ideal.mem_span_singleton] at hz_span
  obtain ⟨r, rfl⟩ := hz_span
  obtain ⟨n, hn⟩ := (maximalIdeal R).mem_powerTorsion_iff.mp hz_pt
  have hkill : (y₁ ^ n) * (y₁ * r) = 0 := hn (y₁ ^ n) (Ideal.pow_mem_pow hy₁_mem n)
  obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalization.surj (embeddedOriginIdeal k).primeCompl r
  dsimp only at hqs
  have hpow_zero :
      algebraMap (EmbeddedPlaneAlgebra k) R (q * Ideal.Quotient.mk I₀ (X 1 ^ (n + 1))) = 0 := by
    have hy₁_pow :
        algebraMap (EmbeddedPlaneAlgebra k) R (Ideal.Quotient.mk I₀ (X 1 ^ (n + 1))) =
          y₁ ^ (n + 1) := by
      rw [map_pow, map_pow]
    rw [map_mul, hy₁_pow, ← hqs]
    calc
      r * algebraMap (EmbeddedPlaneAlgebra k) R s * y₁ ^ (n + 1) =
          algebraMap (EmbeddedPlaneAlgebra k) R s * ((y₁ ^ n) * (y₁ * r)) := by ring
      _ = 0 := by rw [hkill, mul_zero]
  obtain ⟨t, ht0⟩ :=
    (IsLocalization.map_eq_zero_iff (embeddedOriginIdeal k).primeCompl R _).mp hpow_zero
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨h, hth⟩ := Ideal.Quotient.mk_surjective t.1
  change Ideal.Quotient.mk I₀ h = t.1 at hth
  change t.1 * (Ideal.Quotient.mk I₀ f * Ideal.Quotient.mk I₀ (X 1 ^ (n + 1))) = 0 at ht0
  have hmem_pow : h * f * X 1 ^ (n + 1) ∈ I₀ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, hth, mul_assoc]
    exact ht0
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem_pow
  have hdvd_prod : (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∣ (h * f) * X 1 ^ (n + 1) :=
    ⟨a * X 0 + b * X 1, by linear_combination -hab⟩
  have hnot_dvd_X1 : ¬ (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∣ X 1 ^ (n + 1) := by
    intro hdvd
    obtain ⟨c, hc⟩ := MvPolynomial.prime_X.dvd_of_dvd_pow hdvd
    have heval := congrArg (MvPolynomial.eval (![(0 : k), 1])) hc
    simp at heval
  have hdvd_hf : (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∣ h * f :=
    (MvPolynomial.prime_X.dvd_or_dvd hdvd_prod).resolve_right hnot_dvd_X1
  obtain ⟨c, hc⟩ := hdvd_hf
  have hprod_I₀ : h * f * X 1 ∈ I₀ := by
    have hX0X1 : X (0 : Fin 2) * X 1 ∈ I₀ :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hc, mul_right_comm]
    exact Ideal.mul_mem_right c I₀ hX0X1
  have hprod_quot : t.1 * (Ideal.Quotient.mk I₀ f * Ideal.Quotient.mk I₀ (X 1)) = 0 := by
    rw [← hth, ← map_mul, ← map_mul, ← mul_assoc]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hprod_I₀
  have hunit_mul :
      algebraMap (EmbeddedPlaneAlgebra k) R t.1 *
        (algebraMap (EmbeddedPlaneAlgebra k) R s * (y₁ * r)) = 0 := by
    have h1 :
        algebraMap (EmbeddedPlaneAlgebra k) R s * (y₁ * r) =
          algebraMap (EmbeddedPlaneAlgebra k) R
            (Ideal.Quotient.mk I₀ f * Ideal.Quotient.mk I₀ (X 1)) := by
      rw [map_mul, show algebraMap (EmbeddedPlaneAlgebra k) R (Ideal.Quotient.mk I₀ (X 1)) = y₁ from
        rfl, ← hqs]
      ring
    rw [h1, ← map_mul, hprod_quot, map_zero]
  have hs_zero : algebraMap (EmbeddedPlaneAlgebra k) R s * (y₁ * r) = 0 :=
    (IsLocalization.map_units R t).mul_right_eq_zero.mp hunit_mul
  have hz_zero : y₁ * r = 0 :=
    (IsLocalization.map_units R s).mul_right_eq_zero.mp hs_zero
  exact (Submodule.mem_bot R).mpr hz_zero

/-- In `Localization.AtPrime (embeddedOriginIdeal ℚ)`, the image `y₀` of `X 0` satisfies
`y₀ ^ 2 = 0`. -/
theorem X_zero_localization_embeddedOriginIdeal_sq_eq_zero :
    (algebraMap (EmbeddedPlaneAlgebra ℚ) (Localization.AtPrime (embeddedOriginIdeal ℚ))
      (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) ℚ))) ^ 2 = 0 :=
  X_zero_sq_eq_zero_field ℚ

/-- In `Localization.AtPrime (embeddedOriginIdeal ℚ)`, the images `y₁` of `X 1` and `y₀` of `X 0`
satisfy `y₁ * y₀ = 0`. -/
theorem X_one_mul_X_zero_localization_embeddedOriginIdeal_eq_zero :
    algebraMap (EmbeddedPlaneAlgebra ℚ) (Localization.AtPrime (embeddedOriginIdeal ℚ))
        (Ideal.Quotient.mk _ (X 1 : MvPolynomial (Fin 2) ℚ)) *
      algebraMap (EmbeddedPlaneAlgebra ℚ) (Localization.AtPrime (embeddedOriginIdeal ℚ))
        (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) ℚ)) = 0 :=
  X_one_mul_X_zero_eq_zero_field ℚ

/-- In `Localization.AtPrime (embeddedOriginIdeal ℚ)`, the image `y₀` of `X 0` is nonzero. -/
theorem X_zero_localization_embeddedOriginIdeal_ne_zero :
    algebraMap (EmbeddedPlaneAlgebra ℚ) (Localization.AtPrime (embeddedOriginIdeal ℚ))
      (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) ℚ)) ≠ 0 :=
  X_zero_ne_zero_field ℚ

/-- In `R := Localization.AtPrime (embeddedOriginIdeal ℚ)`, the image `y₀` of `X 0` belongs to
`(maximalIdeal R).powerTorsion R`. -/
theorem X_zero_mem_powerTorsion_localization_embeddedOriginIdeal :
    algebraMap (EmbeddedPlaneAlgebra ℚ) (Localization.AtPrime (embeddedOriginIdeal ℚ))
        (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) ℚ)) ∈
      (maximalIdeal (Localization.AtPrime (embeddedOriginIdeal ℚ))).powerTorsion
        (Localization.AtPrime (embeddedOriginIdeal ℚ)) :=
  X_zero_mem_powerTorsion_field ℚ

/-- For `R := Localization.AtPrime (embeddedOriginIdeal ℚ)`, `(maximalIdeal R).powerTorsion R ≠ ⊥`.
-/
theorem powerTorsion_localization_embeddedOriginIdeal_ne_bot :
    (maximalIdeal (Localization.AtPrime (embeddedOriginIdeal ℚ))).powerTorsion
      (Localization.AtPrime (embeddedOriginIdeal ℚ)) ≠ ⊥ :=
  (Submodule.ne_bot_iff _).mpr
    ⟨_, X_zero_mem_powerTorsion_localization_embeddedOriginIdeal,
      X_zero_localization_embeddedOriginIdeal_ne_zero⟩

/-- For `R := Localization.AtPrime (embeddedOriginIdeal ℚ)`,
`maximalIdeal R ∈ associatedPrimes R R`. -/
theorem maximalIdeal_mem_associatedPrimes_localization_embeddedOriginIdeal :
    maximalIdeal (Localization.AtPrime (embeddedOriginIdeal ℚ)) ∈
      associatedPrimes (Localization.AtPrime (embeddedOriginIdeal ℚ))
        (Localization.AtPrime (embeddedOriginIdeal ℚ)) :=
  maximalIdeal_mem_associatedPrimes_field ℚ

/-- Concrete torsion-avoidance witness on `R := Localization.AtPrime (embeddedOriginIdeal ℚ)`: for
the system-of-parameters generator `y₁` of
`isListSystemOfParameters_X_one_localization_embeddedOriginIdeal ℚ`,
`Ideal.span {y₁ ^ 1} ⊓ (maximalIdeal R).powerTorsion R = ⊥`. -/
theorem span_X_one_pow_one_inf_powerTorsion_embeddedOriginIdeal_eq_bot :
    Ideal.span
        {(algebraMap (EmbeddedPlaneAlgebra ℚ) (Localization.AtPrime (embeddedOriginIdeal ℚ))
          (Ideal.Quotient.mk _ (X 1 : MvPolynomial (Fin 2) ℚ))) ^ 1} ⊓
      (maximalIdeal (Localization.AtPrime (embeddedOriginIdeal ℚ))).powerTorsion
        (Localization.AtPrime (embeddedOriginIdeal ℚ)) = ⊥ :=
  span_X_one_pow_one_inf_powerTorsion_eq_bot_field ℚ

end EmbeddedOriginWitness

end Papers.arxiv_1308_6044

end
