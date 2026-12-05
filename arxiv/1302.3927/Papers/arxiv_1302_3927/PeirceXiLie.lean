module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofang Bai, Shuanping Du, and Yu Guo,
   "The automatic additivity of \xi-Lie derivations on von Neumann algebras", arXiv:1302.3927 (v1),
   https://arxiv.org/abs/1302.3927. Original paper copyright (c) 2013 the author(s), licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_1302_3927.CentralCore
public import Papers.arxiv_1302_3927.XiLieDerivation

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Peirce $\xi$-Lie Centralizers, Corner Centers, and Sharpness Counterexamples

This module formalizes the technical characterization of off-diagonal Peirce $\xi$-Lie centralizers
in concrete von Neumann algebras, the Kadison–Ringrose corner center lifting theorem for projections
of central carrier $1$, the trivial intersection of central Peirce multiples for $\xi \neq \pm 1$,
and sharpness counterexamples showing that neither $\xi \neq 1$ nor absence of central type
$\mathrm{I}_1$ summands can be omitted from the automatic additivity theorems, in Lean with standard
axioms.

## Main declarations

* `VonNeumannAlgebra.exists_mem_center_mul_eq_of_peirce_comm`: every element `A` in the corner
  `P * M * P` of a `$*$-projection` `P : M` with `M.centralSupport P = 1` commuting with every
  `P * m * P` lifts to `Z * P` for some `Z ∈ Subalgebra.center ℂ M`.
* `VonNeumannAlgebra.xiLie_peirce_eq_zero_of_eq_peirce_add_xi_central`,
  `VonNeumannAlgebra.exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero`,
  `VonNeumannAlgebra.exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero`,
  `VonNeumannAlgebra.exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero_symm`,
  `VonNeumannAlgebra.exists_peirce_add_xi_central_iff_forall_commutesUpToFactor_peirce`:
  characterization of elements `T : M` satisfying `[T, P_i * m * P_j]_ξ = 0` for all `m : M` as
  `M_{ij} + (ξ • P_i + P_j) * Z` with `Z ∈ Subalgebra.center ℂ M` whenever `ξ ≠ 0`.
* `VonNeumannAlgebra.eq_zero_of_xi_proj_mul_center_eq`: trivial intersection
  `(ξ • P₁ + P₂) * Z₁ = (P₁ + ξ • P₂) * Z₂ → Z₁ = 0 ∧ Z₂ = 0` for central `Z₁, Z₂` when
  `ξ ≠ 1` and `ξ ≠ -1`.
* `VonNeumannAlgebra.mul_sub_mul_ne_one`,
  `VonNeumannAlgebra.exists_isNonlinearLieDerivation_not_additive_of_one_ne_zero`,
  `VonNeumannAlgebra.exists_isNonlinearLieDerivation_not_additive_top_lp_two`,
  `VonNeumannAlgebra.exists_isNonlinearXiLieDerivation_one_not_additive_top_lp_two`,
  `VonNeumannAlgebra.exists_isNonlinearDerivation_not_additive_bot`: Wintner–Wielandt commutator
  bound and concrete non-additive counterexamples at `ξ = 1` on $\mathcal{B}(\ell^2(\mathbb{N}))$
  and on the type $\mathrm{I}_1$ scalar algebra `⊥ : VonNeumannAlgebra H`.

## Source correspondence

* Zhaofang Bai, Shuanping Du, and Yu Guo, *The automatic additivity of $\xi$-Lie derivations on
  von Neumann algebras*, `arXiv:1302.3927v1`:
  * Section 1, Remark on Lie derivations at $\xi = 1$ (lines 124–130) and sharpness of absence of
    type $\mathrm{I}_1$ summands in Theorems 1.1–1.2 (lines 98–111):
    `mul_sub_mul_ne_one`,
    `exists_isNonlinearLieDerivation_not_additive_of_one_ne_zero`,
    `exists_isNonlinearLieDerivation_not_additive_top_lp_two`,
    `exists_isNonlinearXiLieDerivation_one_not_additive_top_lp_two`,
    `exists_isNonlinearDerivation_not_additive_bot`.
  * Section 2, Kadison–Ringrose corner center identification $\mathcal{Z}_{P_i \mathcal{M} P_i} =
    \mathcal{Z}_{\mathcal{M}} P_i$ used in the proof of Lemma 2.2 (lines 213–216, citing `[Kad]`):
    `exists_mem_center_mul_eq_of_peirce_comm`.
  * Section 2, Lemma 2.2 (lines 199–220; proved under the weaker hypothesis `ξ ≠ 0`, subsuming
    `ξ ≠ 0, 1`):
    `xiLie_peirce_eq_zero_of_eq_peirce_add_xi_central`,
    `exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero`,
    `exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero`,
    `exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero_symm`,
    `exists_peirce_add_xi_central_iff_forall_commutesUpToFactor_peirce`.
  * Section 3, Proof of Theorem 1.2, Claim 9 central intersection $(\xi P_1 + P_2)\mathcal{Z} \cap
    (P_1 + \xi P_2)\mathcal{Z} = \{0\}$ for $\xi \neq \pm 1$ (line 588):
    `eq_zero_of_xi_proj_mul_center_eq`.
-/

@[expose] public section

open scoped ComplexOrder Topology
open Filter TauCeti VonNeumannAlgebra

namespace Papers.arxiv_1302_3927

namespace VonNeumannAlgebra

/-! ### Section 1: Kadison–Ringrose Corner Center Lifting -/

section CornerCenter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma compressOp_mem_corner_center {P : M} (hp' : IsStarProjection (P : H →L[ℂ] H))
    {z : H →L[ℂ] H} (hz : z ∈ M.center) :
    compressOp P.1 z ∈ (cornerVonNeumannAlgebra M P.2 hp').center := by
  have hzM : z ∈ M := M.center_le hz
  refine mem_center_iff.mpr ⟨compressOp_mem_cornerVonNeumannAlgebra P.2 hp' hzM, ?_⟩
  rw [mem_commutant_iff]
  intro S hS
  apply Function.LeftInverse.injective (compressOp_liftCornerOp P.1)
  have hSM : liftCornerOp P.1 S ∈ M := mem_cornerVonNeumannAlgebra_iff.mp hS
  have hpS := mul_liftCornerOp_eq hp' S
  have hzp : z * P.1 = P.1 * z := M.mul_comm_of_mem_center hz P.2
  have hzS : z * liftCornerOp P.1 S = liftCornerOp P.1 S * z := M.mul_comm_of_mem_center hz hSM
  rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp']
  calc liftCornerOp P.1 S * (P.1 * z * P.1)
      = (liftCornerOp P.1 S * P.1) * z * P.1 := by simp only [mul_assoc]
    _ = (liftCornerOp P.1 S * z) * P.1 := by rw [hpS.2]
    _ = z * (liftCornerOp P.1 S * P.1) := by rw [← hzS, mul_assoc]
    _ = z * liftCornerOp P.1 S := by rw [hpS.2]
    _ = z * (P.1 * liftCornerOp P.1 S) := by rw [hpS.1]
    _ = (z * P.1) * liftCornerOp P.1 S := (mul_assoc _ _ _).symm
    _ = P.1 * z * (P.1 * liftCornerOp P.1 S) := by rw [hzp, hpS.1]
    _ = (P.1 * z * P.1) * liftCornerOp P.1 S := by simp only [mul_assoc]

private noncomputable def centerToCornerCenterHom {P : M}
    (hp' : IsStarProjection (P : H →L[ℂ] H)) :
    M.center →⋆ₐ[ℂ] (cornerVonNeumannAlgebra M P.2 hp').center where
  toFun z := ⟨compressOp P.1 z.1, compressOp_mem_corner_center hp' z.2⟩
  map_one' := Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp P.1) <| by
    change liftCornerOp P.1 (compressOp P.1 1) = liftCornerOp P.1 1
    rw [liftCornerOp_compressOp hp', mul_one, hp'.isIdempotentElem.eq, liftCornerOp_one hp']
  map_mul' x y := Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp P.1) <| by
    change liftCornerOp P.1 (compressOp P.1 (x.1 * y.1)) =
      liftCornerOp P.1 (compressOp P.1 x.1 * compressOp P.1 y.1)
    have hxp : x.1 * P.1 = P.1 * x.1 := M.mul_comm_of_mem_center x.2 P.2
    rw [liftCornerOp_mul, liftCornerOp_compressOp hp', liftCornerOp_compressOp hp',
      liftCornerOp_compressOp hp']
    calc P.1 * (x.1 * y.1) * P.1
        = (P.1 * P.1) * (x.1 * y.1) * P.1 := by rw [hp'.isIdempotentElem.eq]
      _ = P.1 * (P.1 * x.1) * y.1 * P.1 := by simp only [mul_assoc]
      _ = P.1 * (x.1 * P.1) * y.1 * P.1 := by rw [hxp]
      _ = P.1 * x.1 * (P.1 * P.1) * y.1 * P.1 := by rw [hp'.isIdempotentElem.eq]; simp [mul_assoc]
      _ = (P.1 * x.1 * P.1) * (P.1 * y.1 * P.1) := by simp only [mul_assoc]
  map_zero' := Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp P.1) <| by
    change liftCornerOp P.1 (compressOp P.1 0) = liftCornerOp P.1 0
    rw [liftCornerOp_compressOp hp', mul_zero, zero_mul, liftCornerOp_zero]
  map_add' x y := Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp P.1) <| by
    change liftCornerOp P.1 (compressOp P.1 (x.1 + y.1)) =
      liftCornerOp P.1 (compressOp P.1 x.1 + compressOp P.1 y.1)
    rw [liftCornerOp_add, liftCornerOp_compressOp hp', liftCornerOp_compressOp hp',
      liftCornerOp_compressOp hp', mul_add, add_mul]
  commutes' c := Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp P.1) <| by
    change liftCornerOp P.1 (compressOp P.1 (algebraMap ℂ (H →L[ℂ] H) c)) =
      liftCornerOp P.1 (algebraMap ℂ (cornerSubspace P.1 →L[ℂ] cornerSubspace P.1) c)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, liftCornerOp_compressOp hp',
      mul_smul_comm, smul_mul_assoc, mul_one, hp'.isIdempotentElem.eq, liftCornerOp_smul,
      liftCornerOp_one hp']
  map_star' x := Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp P.1) <| by
    change liftCornerOp P.1 (compressOp P.1 (star x.1)) =
      liftCornerOp P.1 (star (compressOp P.1 x.1))
    rw [liftCornerOp_star, liftCornerOp_compressOp hp', liftCornerOp_compressOp hp', star_mul,
      star_mul, hp'.isSelfAdjoint.star_eq, mul_assoc]

private lemma centerToCornerCenterHom_injective {P : M}
    (hp' : IsStarProjection (P : H →L[ℂ] H)) (hc : M.centralSupport P = 1) :
    Function.Injective (centerToCornerCenterHom hp') := by
  rw [injective_iff_map_eq_zero]
  intro z hz0
  have hcomp0 : compressOp P.1 z.1 = 0 := congrArg Subtype.val hz0
  have hlift0 : P.1 * z.1 * P.1 = 0 := by
    rw [← liftCornerOp_compressOp hp', hcomp0, liftCornerOp_zero]
  let Z : M := ⟨z.1, M.center_le z.2⟩
  have hZc : Z ∈ Subalgebra.center ℂ M := mem_center_coe_iff_mem_subalgebra_center.mp z.2
  have hZP : Z * P = 0 := Subtype.ext <| by
    change z.1 * P.1 = 0
    calc z.1 * P.1 = z.1 * (P.1 * P.1) := by rw [hp'.isIdempotentElem.eq]
      _ = (z.1 * P.1) * P.1 := (mul_assoc _ _ _).symm
      _ = P.1 * z.1 * P.1 := by rw [M.mul_comm_of_mem_center z.2 P.2]
      _ = 0 := hlift0
  have hZ0 : Z = 0 := eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZc hc hZP
  have hval : z.1 = 0 := congrArg Subtype.val hZ0
  exact Subtype.ext hval

private lemma mem_range_centerToCornerCenterHom_of_isStarProjection {P : M}
    (hP : IsStarProjection P) (hp' : IsStarProjection (P : H →L[ℂ] H))
    {q : (cornerVonNeumannAlgebra M P.2 hp').center} (hq : IsStarProjection q) :
    q ∈ Set.range (centerToCornerCenterHom hp') := by
  let N := cornerVonNeumannAlgebra M P.2 hp'
  have hqN : q.1 ∈ N := N.center_le q.2
  let E : M := ⟨liftCornerOp P.1 q.1, mem_cornerVonNeumannAlgebra_iff.mp hqN⟩
  have hq_idem : q.1 * q.1 = q.1 := congrArg Subtype.val hq.isIdempotentElem.eq
  have hq_sa : star q.1 = q.1 := congrArg Subtype.val hq.isSelfAdjoint.star_eq
  have hE : IsStarProjection E :=
    ⟨Subtype.ext (by
        change liftCornerOp P.1 q.1 * liftCornerOp P.1 q.1 = liftCornerOp P.1 q.1
        rw [← liftCornerOp_mul, hq_idem]),
      Subtype.ext (by
        change star (liftCornerOp P.1 q.1) = liftCornerOp P.1 q.1
        rw [← liftCornerOp_star, hq_sa])⟩
  have hpq := mul_liftCornerOp_eq hp' q.1
  have hPE : P * E = E := Subtype.ext hpq.1
  have hEP : E * P = E := Subtype.ext hpq.2
  have hEP_le : StarProjection.ProjLe E P := StarProjection.projLe_iff.mpr hEP
  have hPsubE : IsStarProjection (P - E) := hEP_le.isStarProjection_sub hE hP
  have hPsubE_mul_E : (P - E) * E = 0 := by
    rw [sub_mul, hPE, hE.isIdempotentElem.eq, sub_self]
  have hEmP : ∀ m : M, E * m * P = P * m * E := fun m ↦ Subtype.ext <| by
    have hmN : compressOp P.1 m.1 ∈ N := compressOp_mem_cornerVonNeumannAlgebra P.2 hp' m.2
    have hcomm_q : q.1 * compressOp P.1 m.1 = compressOp P.1 m.1 * q.1 :=
      N.mul_comm_of_mem_center q.2 hmN
    have hlift := congrArg (liftCornerOp P.1) hcomm_q
    rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp'] at hlift
    change E.1 * m.1 * P.1 = P.1 * m.1 * E.1
    calc E.1 * m.1 * P.1 = (E.1 * P.1) * m.1 * P.1 := by rw [hpq.2]
      _ = E.1 * (P.1 * m.1 * P.1) := by simp only [mul_assoc]
      _ = (P.1 * m.1 * P.1) * E.1 := hlift
      _ = P.1 * m.1 * (P.1 * E.1) := by simp only [mul_assoc]
      _ = P.1 * m.1 * E.1 := by rw [hpq.1]
  have hann : ∀ m : M, (P - E) * m * E = 0 := fun m ↦ by
    have hswap : (P - E) * m * E = E * m * (P - E) := by
      rw [sub_mul, sub_mul, mul_sub, ← hEmP m]
    calc (P - E) * m * E
        = ((P - E) * (P - E)) * m * E := by rw [hPsubE.isIdempotentElem.eq]
      _ = (P - E) * ((P - E) * m * E) := by simp only [mul_assoc]
      _ = (P - E) * (E * m * (P - E)) := by rw [hswap]
      _ = ((P - E) * E) * m * (P - E) := by simp only [mul_assoc]
      _ = 0 := by rw [hPsubE_mul_E, zero_mul, zero_mul]
  have hcs0 : (P - E) * M.centralSupport E = 0 :=
    mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero' hann
  have hcsP : M.centralSupport E * P = E := by
    have h1 : P * M.centralSupport E = E * M.centralSupport E := by
      rwa [sub_mul, sub_eq_zero] at hcs0
    calc M.centralSupport E * P
        = P * M.centralSupport E := ((M.isCentralStarProjection_centralSupport E).mul_comm P).symm
      _ = E * M.centralSupport E := h1
      _ = M.centralSupport E * E := (M.isCentralStarProjection_centralSupport E).mul_comm E
      _ = E := M.mul_centralSupport_eq_self E
  have hcs_mem : (M.centralSupport E : H →L[ℂ] H) ∈ M.center :=
    (isCentralStarProjection_iff_mem_center_coe.mp
      (M.isCentralStarProjection_centralSupport E)).2
  refine ⟨⟨(M.centralSupport E).1, hcs_mem⟩, Subtype.ext <|
    Function.LeftInverse.injective (compressOp_liftCornerOp P.1) ?_⟩
  change liftCornerOp P.1 (compressOp P.1 (M.centralSupport E).1) = E.1
  rw [liftCornerOp_compressOp hp']
  calc P.1 * (M.centralSupport E).1 * P.1
      = (M.centralSupport E).1 * P.1 * P.1 := by rw [M.mul_comm_of_mem_center hcs_mem P.2]
    _ = (M.centralSupport E).1 * (P.1 * P.1) := mul_assoc _ _ _
    _ = (M.centralSupport E * P).1 := by rw [hp'.isIdempotentElem.eq]; rfl
    _ = E.1 := congrArg Subtype.val hcsP

private lemma algebraMap_real_eq_ofReal_smul_one {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {L : VonNeumannAlgebra K} (r : ℝ) :
    algebraMap ℝ L r = (r : ℂ) • (1 : L) := by
  rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

private lemma ofReal_smul_nonneg {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {L : VonNeumannAlgebra K} {r : ℝ} (hr : 0 ≤ r) {a : L} (ha : 0 ≤ a) :
    0 ≤ (r : ℂ) • a := by
  apply Subtype.coe_le_coe.mp
  change 0 ≤ (r : ℂ) • (a : K →L[ℂ] K)
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr ha)).smul_of_nonneg
    (Complex.zero_le_real.mpr hr)

private lemma range_eq_univ_of_isClosed_of_isStarProjection {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {L : VonNeumannAlgebra K} {A : Type*} [CStarAlgebra A]
    (φ : A →⋆ₐ[ℂ] L) (hclosed : IsClosed (Set.range φ))
    (hproj : ∀ q : L, IsStarProjection q → q ∈ Set.range φ) :
    ∀ a : L, a ∈ Set.range φ := by
  have hzero : (0 : L) ∈ Set.range φ := ⟨0, map_zero φ⟩
  have hone : (1 : L) ∈ Set.range φ := ⟨1, map_one φ⟩
  have hadd : ∀ {u v : L}, u ∈ Set.range φ → v ∈ Set.range φ → u + v ∈ Set.range φ := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add φ x y⟩
  have hsub : ∀ {u v : L}, u ∈ Set.range φ → v ∈ Set.range φ → u - v ∈ Set.range φ := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x - y, map_sub φ x y⟩
  have hsmul : ∀ (c : ℂ) {u : L}, u ∈ Set.range φ → c • u ∈ Set.range φ := by
    rintro c _ ⟨x, rfl⟩; exact ⟨c • x, map_smul φ c x⟩
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → L), (∀ k ∈ s, f k ∈ Set.range φ) →
      ∑ k ∈ s, f k ∈ Set.range φ := fun s f hf ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd (hf a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
  have hpos : ∀ x : L, 0 ≤ x → x ∈ Set.range φ := fun x hx ↦ by
    let C : ℝ := ‖x‖ + 1
    have hC : 0 < C := by positivity
    have hle : x ≤ (C : ℂ) • (1 : L) := by
      have h1 : x ≤ (‖x‖ : ℂ) • (1 : L) := by
        rw [← algebraMap_real_eq_ofReal_smul_one]
        exact hx.isSelfAdjoint.le_algebraMap_norm_self
      have hdiff : 0 ≤ (C : ℂ) • (1 : L) - (‖x‖ : ℂ) • (1 : L) := by
        change 0 ≤ ((‖x‖ + 1 : ℝ) : ℂ) • (1 : L) - (‖x‖ : ℂ) • (1 : L)
        rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, add_sub_cancel_left]
        exact zero_le_one
      exact h1.trans (sub_nonneg.mp hdiff)
    let s_lo : ℕ → L := fun n ↦
      ((C / (n + 1 : ℕ) : ℝ) : ℂ) •
        ∑ k ∈ Finset.Ico 1 (n + 1), spectralProjGt x hx ((k : ℝ) * C / (n + 1 : ℕ))
    have hs_mem : ∀ n : ℕ, s_lo n ∈ Set.range φ := fun n ↦
      hsmul _ (hsum _ _ fun k _ ↦ hproj _ (isStarProjection_spectralProjGt _ _ _))
    have hnorm_le : ∀ n : ℕ, ‖s_lo n - x‖ ≤ C / (n + 1 : ℕ) := fun n ↦ by
      obtain ⟨h_lo, h_hi⟩ := spectral_sandwich hx hC hle (Nat.succ_pos n)
      let p : ℕ → L := fun k ↦ spectralProjGt x hx ((k : ℝ) * C / (n + 1 : ℕ))
      let s_hi : L := ((C / (n + 1 : ℕ) : ℝ) : ℂ) • ∑ k ∈ Finset.range (n + 1), p k
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0not : (0 : ℕ) ∉ Finset.Ico 1 (n + 1) := by simp
      have hdiff_s : s_hi - s_lo n = ((C / (n + 1 : ℕ) : ℝ) : ℂ) • p 0 := by
        dsimp [s_hi, s_lo, p]
        rw [hrange, Finset.sum_insert h0not, smul_add, add_sub_cancel_right]
      have hp0_le : p 0 ≤ 1 :=
        sub_nonneg.mp (isStarProjection_spectralProjGt x hx _).one_sub.nonneg
      have hx_diff : x - s_lo n ≤ ((C / (n + 1 : ℕ) : ℝ) : ℂ) • (1 : L) := by
        calc x - s_lo n ≤ s_hi - s_lo n := sub_le_sub_right h_hi (s_lo n)
          _ = ((C / (n + 1 : ℕ) : ℝ) : ℂ) • p 0 := hdiff_s
          _ ≤ ((C / (n + 1 : ℕ) : ℝ) : ℂ) • (1 : L) := by
              rw [← sub_nonneg, ← smul_sub]
              exact ofReal_smul_nonneg (by positivity) (sub_nonneg.mpr hp0_le)
      rw [← algebraMap_real_eq_ofReal_smul_one] at hx_diff
      rw [norm_sub_rev]
      exact (CStarAlgebra.norm_le_iff_le_algebraMap (x - s_lo n) (by positivity)
        (sub_nonneg.mpr h_lo)).mpr hx_diff
    have htend_bound : Tendsto (fun n : ℕ ↦ C / (n + 1 : ℕ)) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ C / (n + 1 : ℕ)) = fun n : ℕ ↦ C * (1 / ((n : ℝ) + 1)) := by
        ext n; push_cast; ring
      rw [h1, ← mul_zero C]
      exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto s_lo atTop (𝓝 x) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun n ↦ norm_nonneg _) hnorm_le htend_bound)
    exact hclosed.mem_of_tendsto htend (Eventually.of_forall hs_mem)
  have hsa : ∀ s : L, IsSelfAdjoint s → s ∈ Set.range φ := fun s hs ↦ by
    have hX : 0 ≤ s + (‖s‖ : ℂ) • (1 : L) := by
      have h1 := hs.neg_algebraMap_norm_le_self
      rw [algebraMap_real_eq_ofReal_smul_one] at h1
      exact neg_le_iff_add_nonneg.mp h1
    have hmem := hsub (hpos _ hX) (hsmul (‖s‖ : ℂ) hone)
    rwa [add_sub_cancel_right] at hmem
  intro a
  let re_a : L := (2⁻¹ : ℂ) • (a + star a)
  let im_a : L := ((2⁻¹ : ℂ) * Complex.I) • (star a - a)
  have hre_sa : IsSelfAdjoint re_a :=
    (by simp [IsSelfAdjoint] : IsSelfAdjoint (2⁻¹ : ℂ)).smul (.add_star_self a)
  have him_sa : IsSelfAdjoint im_a := by
    have hsc : star ((2⁻¹ : ℂ) * Complex.I) = -((2⁻¹ : ℂ) * Complex.I) := by simp
    rw [IsSelfAdjoint, star_smul, hsc, star_sub, star_star, neg_smul, ← smul_neg, neg_sub]
  have ha_eq : a = re_a + Complex.I • im_a := by
    dsimp [re_a, im_a]
    rw [smul_smul, ← mul_assoc, mul_comm Complex.I (2⁻¹ : ℂ), mul_assoc, Complex.I_mul_I,
      mul_neg_one, neg_smul, ← smul_neg, neg_sub, ← smul_add]
    have hsum2 : a + star a + (a - star a) = (2 : ℂ) • a := by rw [two_smul]; abel
    rw [hsum2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [ha_eq]
  exact hadd (hsa re_a hre_sa) (hsmul Complex.I (hsa im_a him_sa))

/-- If `P : M` is a `$*$-projection` with central carrier `1` and an element `A : M` in the corner
`P * M * P` (`P * A * P = A`) commutes with `P * m * P` for every `m : M`, then `A = Z * P` for
some central element `Z ∈ Subalgebra.center ℂ M`. -/
theorem exists_mem_center_mul_eq_of_peirce_comm {P A : M}
    (hP : IsStarProjection P) (hc : M.centralSupport P = 1) (hA : P * A * P = A)
    (hcomm : ∀ m : M, A * (P * m * P) = (P * m * P) * A) :
    ∃ Z ∈ Subalgebra.center ℂ M, A = Z * P := by
  have hp' : IsStarProjection (P : H →L[ℂ] H) := isStarProjection_coe hP
  let N := cornerVonNeumannAlgebra M P.2 hp'
  let φ : M.center →⋆ₐ[ℂ] N.center := centerToCornerCenterHom hp'
  have hφ_inj : Function.Injective φ := centerToCornerCenterHom_injective hp' hc
  have hclosed : IsClosed (Set.range φ) :=
    (NonUnitalStarAlgHom.isometry φ hφ_inj).isClosedEmbedding.isClosed_range
  have hsurj : ∀ a : N.center, a ∈ Set.range φ :=
    range_eq_univ_of_isClosed_of_isStarProjection φ hclosed fun q hq ↦
      mem_range_centerToCornerCenterHom_of_isStarProjection hP hp' hq
  have ha_center : compressOp P.1 A.1 ∈ N.center := by
    refine mem_center_iff.mpr ⟨compressOp_mem_cornerVonNeumannAlgebra P.2 hp' A.2, ?_⟩
    rw [mem_commutant_iff]
    intro S hS
    apply Function.LeftInverse.injective (compressOp_liftCornerOp P.1)
    let m : M := ⟨liftCornerOp P.1 S, mem_cornerVonNeumannAlgebra_iff.mp hS⟩
    have hpS := mul_liftCornerOp_eq hp' S
    have hPmP : P * m * P = m := Subtype.ext (by
      change P.1 * liftCornerOp P.1 S * P.1 = liftCornerOp P.1 S
      rw [hpS.1, hpS.2])
    have hPAP : P.1 * A.1 * P.1 = A.1 := congrArg Subtype.val hA
    have hmA : m * A = A * m := by
      have h1 := (hcomm m).symm
      rwa [hPmP] at h1
    rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp', hPAP]
    exact congrArg Subtype.val hmA
  obtain ⟨z, hz⟩ := hsurj ⟨compressOp P.1 A.1, ha_center⟩
  have hlift : P.1 * z.1 * P.1 = P.1 * A.1 * P.1 := by
    rw [← liftCornerOp_compressOp hp', ← liftCornerOp_compressOp hp']
    exact congrArg (fun x : N.center ↦ liftCornerOp P.1 x.1) hz
  let Z : M := ⟨z.1, M.center_le z.2⟩
  refine ⟨Z, mem_center_coe_iff_mem_subalgebra_center.mp z.2, ?_⟩
  rw [← hA]
  apply Subtype.ext
  change P.1 * A.1 * P.1 = z.1 * P.1
  calc P.1 * A.1 * P.1 = P.1 * z.1 * P.1 := hlift.symm
    _ = z.1 * P.1 * P.1 := by rw [M.mul_comm_of_mem_center z.2 P.2]
    _ = z.1 * (P.1 * P.1) := mul_assoc _ _ _
    _ = z.1 * P.1 := by rw [hp'.isIdempotentElem.eq]

end CornerCenter

/-! ### Section 2: Characterization of Peirce $\xi$-Lie Centralizers -/

section PeirceXiLie

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma left_mul_of_peirce {P Q A : M} (hP : IsStarProjection P) (hA : P * A * Q = A) :
    P * A = A := by
  calc P * A = P * (P * A * Q) := by rw [hA]
    _ = (P * P) * A * Q := by simp only [mul_assoc]
    _ = P * A * Q := by rw [hP.isIdempotentElem.eq]
    _ = A := hA

private lemma mul_right_of_peirce {P Q A : M} (hQ : IsStarProjection Q) (hA : P * A * Q = A) :
    A * Q = A := by
  calc A * Q = (P * A * Q) * Q := by rw [hA]
    _ = P * A * (Q * Q) := by simp only [mul_assoc]
    _ = P * A * Q := by rw [hQ.isIdempotentElem.eq]
    _ = A := hA

private lemma peirce_corner_eq {P Q : M} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (m : M) :
    P * (P * m * Q) * Q = P * m * Q := by
  calc P * (P * m * Q) * Q = (P * P) * m * (Q * Q) := by simp only [mul_assoc]
    _ = P * m * Q := by rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]

private lemma peirce_four_sum {P₁ P₂ : M} (hsum : P₁ + P₂ = 1) (X : M) :
    P₁ * X * P₁ + P₁ * X * P₂ + P₂ * X * P₁ + P₂ * X * P₂ = X := by
  calc P₁ * X * P₁ + P₁ * X * P₂ + P₂ * X * P₁ + P₂ * X * P₂
      = (P₁ + P₂) * X * (P₁ + P₂) := by noncomm_ring
    _ = X := by rw [hsum, one_mul, mul_one]

/-- For orthogonal `$*$-projections` `P₁, P₂ : M` (`P₁ * P₂ = 0`), any scalar `ξ : ℂ`, any
`(P₁, P₂)`-Peirce element `M₁₂ : M` (`P₁ * M₁₂ * P₂ = M₁₂`), and any central element
`Z ∈ Subalgebra.center ℂ M`, `M₁₂ + (ξ • P₁ + P₂) * Z` has vanishing `ξ`-Lie product with
`P₁ * m * P₂` for every `m : M`. -/
theorem xiLie_peirce_eq_zero_of_eq_peirce_add_xi_central {P₁ P₂ : M}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂) (hP₁P₂ : P₁ * P₂ = 0)
    {ξ : ℂ} {M₁₂ Z : M} (hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂) (hZ : Z ∈ Subalgebra.center ℂ M)
    (m : M) :
    Ring.xiLie ξ (M₁₂ + (ξ • P₁ + P₂) * Z) (P₁ * m * P₂) = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  let N₁₂ : M := P₁ * m * P₂
  have hN₁₂ : P₁ * N₁₂ * P₂ = N₁₂ := peirce_corner_eq hP₁ hP₂ m
  have hMN : M₁₂ * N₁₂ = 0 := by
    calc M₁₂ * N₁₂ = (P₁ * M₁₂ * P₂) * (P₁ * N₁₂ * P₂) := by rw [hM₁₂, hN₁₂]
      _ = P₁ * M₁₂ * (P₂ * P₁) * N₁₂ * P₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hP₂P₁, mul_zero, zero_mul, zero_mul]
  have hNM : N₁₂ * M₁₂ = 0 := by
    calc N₁₂ * M₁₂ = (P₁ * N₁₂ * P₂) * (P₁ * M₁₂ * P₂) := by rw [hN₁₂, hM₁₂]
      _ = P₁ * N₁₂ * (P₂ * P₁) * M₁₂ * P₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hP₂P₁, mul_zero, zero_mul, zero_mul]
  have hP₂N : P₂ * N₁₂ = 0 := by
    calc P₂ * N₁₂ = (P₂ * P₁) * m * P₂ := by simp only [N₁₂, mul_assoc]
      _ = 0 := by rw [hP₂P₁, zero_mul, zero_mul]
  have hNP₁ : N₁₂ * P₁ = 0 := by
    calc N₁₂ * P₁ = P₁ * m * (P₂ * P₁) := by simp only [N₁₂, mul_assoc]
      _ = 0 := by rw [hP₂P₁, mul_zero]
  have hZN : Z * N₁₂ = N₁₂ * Z := (Subalgebra.mem_center_iff.mp hZ N₁₂).symm
  have hleft : ((ξ • P₁ + P₂) * Z) * N₁₂ = ξ • (N₁₂ * Z) := by
    calc ((ξ • P₁ + P₂) * Z) * N₁₂
        = (ξ • P₁ + P₂) * (Z * N₁₂) := mul_assoc _ _ _
      _ = (ξ • P₁ + P₂) * (N₁₂ * Z) := by rw [hZN]
      _ = ((ξ • P₁ + P₂) * N₁₂) * Z := (mul_assoc _ _ _).symm
      _ = (ξ • (P₁ * N₁₂) + P₂ * N₁₂) * Z := by rw [add_mul, smul_mul_assoc]
      _ = ξ • (N₁₂ * Z) := by rw [left_mul_of_peirce hP₁ hN₁₂, hP₂N, add_zero, smul_mul_assoc]
  have hright : N₁₂ * ((ξ • P₁ + P₂) * Z) = N₁₂ * Z := by
    calc N₁₂ * ((ξ • P₁ + P₂) * Z)
        = (N₁₂ * (ξ • P₁ + P₂)) * Z := (mul_assoc _ _ _).symm
      _ = (ξ • (N₁₂ * P₁) + N₁₂ * P₂) * Z := by rw [mul_add, mul_smul_comm]
      _ = N₁₂ * Z := by rw [hNP₁, smul_zero, zero_add, mul_right_of_peirce hP₂ hN₁₂]
  rw [Ring.xiLie_add_left, Ring.xiLie_def, hMN, hNM, smul_zero, sub_self, zero_add,
    Ring.xiLie_def, hleft, hright, sub_self]

/-- For complementary `$*$-projections` `P₁, P₂ : M` (`P₁ * P₂ = 0`, `P₁ + P₂ = 1`) with
`M.centralSupport P₁ = 1` and `M.centralSupport P₂ = 1`, any nonzero scalar `ξ : ℂ`, and any
`T : M` satisfying `Ring.xiLie ξ T (P₁ * m * P₂) = 0` for all `m : M`, the `(2, 1)`-Peirce corner
`P₂ * T * P₁` vanishes and `T = P₁ * T * P₂ + (ξ • P₁ + P₂) * Z` for some central element
`Z ∈ Subalgebra.center ℂ M`. -/
theorem exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero {P₁ P₂ : M}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) {T : M}
    (hT : ∀ m : M, Ring.xiLie ξ T (P₁ * m * P₂) = 0) :
    P₂ * T * P₁ = 0 ∧ ∃ Z ∈ Subalgebra.center ℂ M, T = P₁ * T * P₂ + (ξ • P₁ + P₂) * Z := by
  have hP₂P₁ : P₂ * P₁ = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have hcomm_ξ : ∀ m : M, T * (P₁ * m * P₂) = ξ • ((P₁ * m * P₂) * T) := fun m ↦
    sub_eq_zero.mp (by simpa only [Ring.xiLie_def] using hT m)
  let T₁₁ : M := P₁ * T * P₁
  let T₁₂ : M := P₁ * T * P₂
  let T₂₁ : M := P₂ * T * P₁
  let T₂₂ : M := P₂ * T * P₂
  have hT₂₁_zero : T₂₁ = 0 := by
    have hT₂₁P₁ : T₂₁ * P₁ = 0 := mul_proj_eq_zero_of_forall_peirce_mul_eq_zero hc₂ fun m ↦ by
      have h1 := congrArg (fun x ↦ P₂ * x * P₂) (hcomm_ξ m)
      have hlhs : P₂ * (T * (P₁ * m * P₂)) * P₂ = T₂₁ * (P₁ * m * P₂) := by
        dsimp [T₂₁]
        calc P₂ * (T * (P₁ * m * P₂)) * P₂
            = P₂ * T * P₁ * m * (P₂ * P₂) := by noncomm_ring
          _ = P₂ * T * (P₁ * P₁) * m * P₂ := by
                rw [hP₂.isIdempotentElem.eq, hP₁.isIdempotentElem.eq]
          _ = (P₂ * T * P₁) * (P₁ * m * P₂) := by noncomm_ring
      have hrhs : P₂ * (ξ • ((P₁ * m * P₂) * T)) * P₂ = 0 := by
        rw [mul_smul_comm, smul_mul_assoc]
        have h0 : P₂ * ((P₁ * m * P₂) * T) * P₂ = (P₂ * P₁) * m * P₂ * T * P₂ := by
          noncomm_ring
        rw [h0, hP₂P₁, zero_mul, zero_mul, zero_mul, zero_mul, smul_zero]
      rwa [hlhs, hrhs] at h1
    change P₂ * T * P₁ = 0
    rw [← mul_right_of_peirce hP₁ (peirce_corner_eq hP₂ hP₁ T)]
    exact hT₂₁P₁
  have heq1 : ∀ m : M, T₁₁ * (P₁ * m * P₂) = ξ • ((P₁ * m * P₂) * T₂₂) := fun m ↦ by
    have h1 := congrArg (fun x ↦ P₁ * x * P₂) (hcomm_ξ m)
    have hlhs : P₁ * (T * (P₁ * m * P₂)) * P₂ = T₁₁ * (P₁ * m * P₂) := by
      dsimp [T₁₁]
      calc P₁ * (T * (P₁ * m * P₂)) * P₂
          = P₁ * T * P₁ * m * (P₂ * P₂) := by noncomm_ring
        _ = P₁ * T * (P₁ * P₁) * m * P₂ := by
              rw [hP₂.isIdempotentElem.eq, hP₁.isIdempotentElem.eq]
        _ = (P₁ * T * P₁) * (P₁ * m * P₂) := by noncomm_ring
    have hrhs : P₁ * (ξ • ((P₁ * m * P₂) * T)) * P₂ = ξ • ((P₁ * m * P₂) * T₂₂) := by
      dsimp [T₂₂]
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      calc P₁ * ((P₁ * m * P₂) * T) * P₂
          = (P₁ * P₁) * m * P₂ * T * P₂ := by noncomm_ring
        _ = P₁ * m * (P₂ * P₂) * T * P₂ := by
              rw [hP₁.isIdempotentElem.eq, hP₂.isIdempotentElem.eq]
        _ = (P₁ * m * P₂) * (P₂ * T * P₂) := by noncomm_ring
    rwa [hlhs, hrhs] at h1
  have hT₁₁_comm : ∀ x : M, T₁₁ * (P₁ * x * P₁) = (P₁ * x * P₁) * T₁₁ := fun x ↦ by
    let M₁₁ : M := P₁ * x * P₁
    have hM₁₁ : P₁ * M₁₁ * P₁ = M₁₁ := peirce_corner_eq hP₁ hP₁ x
    have hann : (T * M₁₁ - M₁₁ * T) * P₁ = 0 :=
      mul_proj_eq_zero_of_forall_peirce_mul_eq_zero hc₂ fun m ↦ by
        let M₁₂ : M := P₁ * m * P₂
        have hprod : M₁₁ * M₁₂ = P₁ * (x * P₁ * m) * P₂ := by
          dsimp [M₁₁, M₁₂]
          calc (P₁ * x * P₁) * (P₁ * m * P₂)
              = P₁ * x * (P₁ * P₁) * m * P₂ := by noncomm_ring
            _ = P₁ * (x * P₁ * m) * P₂ := by
                rw [hP₁.isIdempotentElem.eq]; noncomm_ring
        have hstep1 : T * (M₁₁ * M₁₂) = M₁₁ * (T * M₁₂) := by
          calc T * (M₁₁ * M₁₂) = T * (P₁ * (x * P₁ * m) * P₂) := by rw [hprod]
            _ = ξ • ((P₁ * (x * P₁ * m) * P₂) * T) := hcomm_ξ (x * P₁ * m)
            _ = ξ • ((M₁₁ * M₁₂) * T) := by rw [← hprod]
            _ = M₁₁ * (ξ • (M₁₂ * T)) := by rw [mul_assoc, mul_smul_comm]
            _ = M₁₁ * (T * M₁₂) := by rw [← hcomm_ξ m]
        rw [sub_mul, mul_assoc T M₁₁ M₁₂, hstep1, mul_assoc M₁₁ T M₁₂, sub_self]
    have hcorner := congrArg (P₁ * ·) hann
    rw [mul_zero, sub_mul, mul_sub] at hcorner
    have hl : P₁ * (T * M₁₁ * P₁) = T₁₁ * M₁₁ := by
      dsimp [T₁₁]
      calc P₁ * (T * M₁₁ * P₁) = P₁ * T * (M₁₁ * P₁) := by noncomm_ring
        _ = P₁ * T * (P₁ * M₁₁) := by
            rw [mul_right_of_peirce hP₁ hM₁₁, left_mul_of_peirce hP₁ hM₁₁]
        _ = (P₁ * T * P₁) * M₁₁ := by noncomm_ring
    have hr : P₁ * (M₁₁ * T * P₁) = M₁₁ * T₁₁ := by
      dsimp [T₁₁]
      calc P₁ * (M₁₁ * T * P₁) = (P₁ * M₁₁) * T * P₁ := by noncomm_ring
        _ = M₁₁ * (P₁ * T * P₁) := by
            rw [left_mul_of_peirce hP₁ hM₁₁]
            nth_rw 1 [← mul_right_of_peirce hP₁ hM₁₁]
            noncomm_ring
    rw [hl, hr] at hcorner
    exact sub_eq_zero.mp hcorner
  have hT₂₂_comm : ∀ x : M, T₂₂ * (P₂ * x * P₂) = (P₂ * x * P₂) * T₂₂ := fun x ↦ by
    let M₂₂ : M := P₂ * x * P₂
    have hM₂₂ : P₂ * M₂₂ * P₂ = M₂₂ := peirce_corner_eq hP₂ hP₂ x
    have hann : P₂ * (T * M₂₂ - M₂₂ * T) = 0 :=
      proj_mul_eq_zero_of_forall_mul_peirce_eq_zero hc₁ hP₁.isSelfAdjoint hP₂.isSelfAdjoint
        fun m ↦ by
          let M₁₂ : M := P₁ * m * P₂
          have hprod : M₁₂ * M₂₂ = P₁ * (m * P₂ * x) * P₂ := by
            dsimp [M₁₂, M₂₂]
            calc (P₁ * m * P₂) * (P₂ * x * P₂)
                = P₁ * m * (P₂ * P₂) * x * P₂ := by noncomm_ring
              _ = P₁ * (m * P₂ * x) * P₂ := by
                  rw [hP₂.isIdempotentElem.eq]; noncomm_ring
          have hstep1 : ξ • (M₁₂ * (T * M₂₂)) = ξ • (M₁₂ * (M₂₂ * T)) := by
            calc ξ • (M₁₂ * (T * M₂₂))
                = (ξ • (M₁₂ * T)) * M₂₂ := by rw [← mul_assoc M₁₂ T M₂₂, smul_mul_assoc]
              _ = (T * M₁₂) * M₂₂ := by rw [← hcomm_ξ m]
              _ = T * (P₁ * (m * P₂ * x) * P₂) := by rw [mul_assoc, hprod]
              _ = ξ • ((P₁ * (m * P₂ * x) * P₂) * T) := hcomm_ξ (m * P₂ * x)
              _ = ξ • (M₁₂ * (M₂₂ * T)) := by rw [← hprod, mul_assoc]
          have hsub0 : ξ • (M₁₂ * (T * M₂₂ - M₂₂ * T)) = 0 := by
            rw [mul_sub, smul_sub, hstep1, sub_self]
          exact (smul_eq_zero.mp hsub0).resolve_left hξ0
    have hcorner := congrArg (· * P₂) hann
    rw [zero_mul, mul_sub, sub_mul] at hcorner
    have hl : P₂ * (T * M₂₂) * P₂ = T₂₂ * M₂₂ := by
      dsimp [T₂₂]
      calc P₂ * (T * M₂₂) * P₂ = P₂ * T * (M₂₂ * P₂) := by noncomm_ring
        _ = P₂ * T * (P₂ * M₂₂) := by
            rw [mul_right_of_peirce hP₂ hM₂₂, left_mul_of_peirce hP₂ hM₂₂]
        _ = (P₂ * T * P₂) * M₂₂ := by noncomm_ring
    have hr : P₂ * (M₂₂ * T) * P₂ = M₂₂ * T₂₂ := by
      dsimp [T₂₂]
      calc P₂ * (M₂₂ * T) * P₂ = (P₂ * M₂₂) * T * P₂ := by noncomm_ring
        _ = M₂₂ * (P₂ * T * P₂) := by
            rw [left_mul_of_peirce hP₂ hM₂₂]
            nth_rw 1 [← mul_right_of_peirce hP₂ hM₂₂]
            noncomm_ring
    rw [hl, hr] at hcorner
    exact sub_eq_zero.mp hcorner
  obtain ⟨Z₁, hZ₁, hT₁₁_eq⟩ := exists_mem_center_mul_eq_of_peirce_comm hP₁ hc₁
    (peirce_corner_eq hP₁ hP₁ T) hT₁₁_comm
  obtain ⟨Z₂, hZ₂, hT₂₂_eq⟩ := exists_mem_center_mul_eq_of_peirce_comm hP₂ hc₂
    (peirce_corner_eq hP₂ hP₂ T) hT₂₂_comm
  change T₁₁ = Z₁ * P₁ at hT₁₁_eq
  change T₂₂ = Z₂ * P₂ at hT₂₂_eq
  have hZ_rel : Z₁ = ξ • Z₂ := by
    have hZc : Z₁ - ξ • Z₂ ∈ Subalgebra.center ℂ M :=
      (Subalgebra.center ℂ M).sub_mem hZ₁ ((Subalgebra.center ℂ M).smul_mem hZ₂ ξ)
    have hZP₁ : (Z₁ - ξ • Z₂) * P₁ = 0 :=
      mul_proj_eq_zero_of_forall_peirce_mul_eq_zero hc₂ fun m ↦ by
        let M₁₂ : M := P₁ * m * P₂
        have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
        have h1 : T₁₁ * M₁₂ = ξ • (M₁₂ * T₂₂) := heq1 m
        rw [hT₁₁_eq, hT₂₂_eq] at h1
        have hl : (Z₁ * P₁) * M₁₂ = Z₁ * M₁₂ := by
          rw [mul_assoc, left_mul_of_peirce hP₁ hM₁₂]
        have hr : ξ • (M₁₂ * (Z₂ * P₂)) = (ξ • Z₂) * M₁₂ := by
          rw [← Subalgebra.mem_center_iff.mp hZ₂ P₂, ← mul_assoc M₁₂ P₂ Z₂,
            mul_right_of_peirce hP₂ hM₁₂, Subalgebra.mem_center_iff.mp hZ₂ M₁₂, smul_mul_assoc]
        rw [hl, hr] at h1
        rw [sub_mul, h1, sub_self]
    exact sub_eq_zero.mp
      (eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZc hc₁ hZP₁)
  refine ⟨hT₂₁_zero, Z₂, hZ₂, ?_⟩
  have hdecomp : T = T₁₁ + T₁₂ + T₂₁ + T₂₂ := (peirce_four_sum hsum T).symm
  conv_lhs => rw [hdecomp]
  change T₁₁ + P₁ * T * P₂ + T₂₁ + T₂₂ = P₁ * T * P₂ + (ξ • P₁ + P₂) * Z₂
  rw [hT₂₁_zero, add_zero, hT₁₁_eq, hT₂₂_eq, hZ_rel,
    smul_mul_assoc, ← Subalgebra.mem_center_iff.mp hZ₂ P₁, ← Subalgebra.mem_center_iff.mp hZ₂ P₂,
    ← smul_mul_assoc, add_mul]
  abel

/-- For complementary `$*$-projections` `P₁, P₂ : M` (`P₁ * P₂ = 0`, `P₁ + P₂ = 1`) with
`M.centralSupport P₁ = 1` and `M.centralSupport P₂ = 1` and any nonzero scalar `ξ : ℂ`, an element
`T : M` decomposes as `M₁₂ + (ξ • P₁ + P₂) * Z` with `P₁ * M₁₂ * P₂ = M₁₂` and
`Z ∈ Subalgebra.center ℂ M` if and only if `Ring.xiLie ξ T (P₁ * m * P₂) = 0` for all `m : M`. -/
theorem exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero {P₁ P₂ : M}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) {T : M} :
    (∃ M₁₂ Z : M, P₁ * M₁₂ * P₂ = M₁₂ ∧ Z ∈ Subalgebra.center ℂ M ∧
      T = M₁₂ + (ξ • P₁ + P₂) * Z) ↔
      ∀ m : M, Ring.xiLie ξ T (P₁ * m * P₂) = 0 := by
  refine ⟨?_, fun hT ↦ ?_⟩
  · rintro ⟨M₁₂, Z, hM₁₂, hZ, rfl⟩
    exact xiLie_peirce_eq_zero_of_eq_peirce_add_xi_central hP₁ hP₂ hP₁P₂ hM₁₂ hZ
  · obtain ⟨-, Z, hZ, hTeq⟩ :=
      exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero
        hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hT
    exact ⟨P₁ * T * P₂, Z, peirce_corner_eq hP₁ hP₂ T, hZ, hTeq⟩

/-- Symmetric `(i, j)` characterization of off-diagonal Peirce `ξ`-Lie centralizers: for
complementary `$*$-projections` `P₁, P₂ : M` with central carrier `1`, `(Pi, Pj)` equal to either
`(P₁, P₂)` or `(P₂, P₁)`, and `ξ ≠ 0`, an element `T : M` decomposes as `Mij + (ξ • Pi + Pj) * Z`
with `Pi * Mij * Pj = Mij` and `Z ∈ Subalgebra.center ℂ M` if and only if
`Ring.xiLie ξ T (Pi * m * Pj) = 0` for all `m : M`. -/
theorem exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero_symm {P₁ P₂ Pi Pj : M}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    (hPiPj : (Pi = P₁ ∧ Pj = P₂) ∨ (Pi = P₂ ∧ Pj = P₁))
    {ξ : ℂ} (hξ0 : ξ ≠ 0) {T : M} :
    (∃ Mij Z : M, Pi * Mij * Pj = Mij ∧ Z ∈ Subalgebra.center ℂ M ∧
      T = Mij + (ξ • Pi + Pj) * Z) ↔
      ∀ m : M, Ring.xiLie ξ T (Pi * m * Pj) = 0 := by
  rcases hPiPj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0
  · exact exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero
      hP₂ hP₁ (StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂)
      (by rw [add_comm]; exact hsum) hc₂ hc₁ hξ0

/-- Reformulation of `exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero_symm` in terms
of `Ring.CommutesUpToFactor`: for complementary `$*$-projections` `P₁, P₂ : M` with central
carrier `1`, `(Pi, Pj)` equal to `(P₁, P₂)` or `(P₂, P₁)`, and `ξ ≠ 0`, `T : M` decomposes as
`Mij + (ξ • Pi + Pj) * Z` with `Pi * Mij * Pj = Mij` and `Z ∈ Subalgebra.center ℂ M` if and only
if `T` commutes up to factor `ξ` with `Pi * m * Pj` for all `m : M`. -/
theorem exists_peirce_add_xi_central_iff_forall_commutesUpToFactor_peirce {P₁ P₂ Pi Pj : M}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    (hPiPj : (Pi = P₁ ∧ Pj = P₂) ∨ (Pi = P₂ ∧ Pj = P₁))
    {ξ : ℂ} (hξ0 : ξ ≠ 0) {T : M} :
    (∃ Mij Z : M, Pi * Mij * Pj = Mij ∧ Z ∈ Subalgebra.center ℂ M ∧
      T = Mij + (ξ • Pi + Pj) * Z) ↔
      ∀ m : M, Ring.CommutesUpToFactor ξ T (Pi * m * Pj) := by
  simp_rw [Ring.commutesUpToFactor_iff_xiLie_eq_zero]
  exact exists_peirce_add_xi_central_iff_forall_xiLie_peirce_eq_zero_symm
    hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hPiPj hξ0

end PeirceXiLie

/-! ### Section 3: Trivial Intersection of Central Peirce Multiples -/

section CentralIntersection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- For orthogonal `$*$-projections` `P₁, P₂ : M` (`P₁ * P₂ = 0`) with `M.centralSupport P₁ = 1`
and `M.centralSupport P₂ = 1`, any scalar `ξ : ℂ` with `ξ ≠ 1` and `ξ ≠ -1`, and any central
elements `Z₁, Z₂ ∈ Subalgebra.center ℂ M`, if `(ξ • P₁ + P₂) * Z₁ = (P₁ + ξ • P₂) * Z₂`, then
`Z₁ = 0` and `Z₂ = 0`. -/
theorem eq_zero_of_xi_proj_mul_center_eq {P₁ P₂ Z₁ Z₂ : M}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂) (hP₁P₂ : P₁ * P₂ = 0)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ1 : ξ ≠ 1) (hξ_neg1 : ξ ≠ -1)
    (hZ₁ : Z₁ ∈ Subalgebra.center ℂ M) (hZ₂ : Z₂ ∈ Subalgebra.center ℂ M)
    (heq : (ξ • P₁ + P₂) * Z₁ = (P₁ + ξ • P₂) * Z₂) :
    Z₁ = 0 ∧ Z₂ = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have hZ₂_eq : Z₂ = ξ • Z₁ := by
    have h1 := congrArg (P₁ * ·) heq
    have hl : P₁ * ((ξ • P₁ + P₂) * Z₁) = (ξ • Z₁) * P₁ := by
      rw [← mul_assoc, mul_add, mul_smul_comm, hP₁.isIdempotentElem.eq, hP₁P₂, add_zero,
        smul_mul_assoc, Subalgebra.mem_center_iff.mp hZ₁ P₁, ← smul_mul_assoc]
    have hr : P₁ * ((P₁ + ξ • P₂) * Z₂) = Z₂ * P₁ := by
      rw [← mul_assoc, mul_add, mul_smul_comm, hP₁.isIdempotentElem.eq, hP₁P₂, smul_zero, add_zero,
        Subalgebra.mem_center_iff.mp hZ₂ P₁]
    rw [hl, hr] at h1
    have hsub0 : (Z₂ - ξ • Z₁) * P₁ = 0 := by rw [sub_mul, h1, sub_self]
    have hZc : Z₂ - ξ • Z₁ ∈ Subalgebra.center ℂ M :=
      (Subalgebra.center ℂ M).sub_mem hZ₂ ((Subalgebra.center ℂ M).smul_mem hZ₁ ξ)
    exact sub_eq_zero.mp
      (eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZc hc₁ hsub0)
  have hZ₁_eq : Z₁ = ξ • Z₂ := by
    have h2 := congrArg (P₂ * ·) heq
    have hl : P₂ * ((ξ • P₁ + P₂) * Z₁) = Z₁ * P₂ := by
      rw [← mul_assoc, mul_add, mul_smul_comm, hP₂P₁, smul_zero, zero_add,
        hP₂.isIdempotentElem.eq, Subalgebra.mem_center_iff.mp hZ₁ P₂]
    have hr : P₂ * ((P₁ + ξ • P₂) * Z₂) = (ξ • Z₂) * P₂ := by
      rw [← mul_assoc, mul_add, mul_smul_comm, hP₂P₁, zero_add, hP₂.isIdempotentElem.eq,
        smul_mul_assoc, Subalgebra.mem_center_iff.mp hZ₂ P₂, ← smul_mul_assoc]
    rw [hl, hr] at h2
    have hsub0 : (Z₁ - ξ • Z₂) * P₂ = 0 := by rw [sub_mul, h2, sub_self]
    have hZc : Z₁ - ξ • Z₂ ∈ Subalgebra.center ℂ M :=
      (Subalgebra.center ℂ M).sub_mem hZ₁ ((Subalgebra.center ℂ M).smul_mem hZ₂ ξ)
    exact sub_eq_zero.mp
      (eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZc hc₂ hsub0)
  have hscalar_ne : (1 - ξ) * (1 + ξ) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hξ1.symm)
      (fun h ↦ hξ_neg1 (eq_neg_of_add_eq_zero_right h))
  have hsmul0 : ((1 - ξ) * (1 + ξ)) • Z₁ = 0 := by
    have hring : (1 - ξ) * (1 + ξ) = 1 - ξ * ξ := by ring
    rw [hring, sub_smul, one_smul, ← smul_smul, ← hZ₂_eq, ← hZ₁_eq, sub_self]
  have hZ₁0 : Z₁ = 0 := (smul_eq_zero.mp hsmul0).resolve_left hscalar_ne
  exact ⟨hZ₁0, by rw [hZ₂_eq, hZ₁0, smul_zero]⟩

end CentralIntersection

/-! ### Section 4: Sharpness Counterexamples -/

section Sharpness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Wintner–Wielandt commutator theorem for von Neumann algebras: if `(1 : M) ≠ 0`, then no
commutator `x * y - y * x` in `M` equals `1`. -/
theorem mul_sub_mul_ne_one {M : VonNeumannAlgebra H} (h1 : (1 : M) ≠ 0) (x y : M) :
    x * y - y * x ≠ 1 := by
  intro hxy
  have hpow : ∀ n : ℕ, x ^ (n + 1) * y - y * x ^ (n + 1) = ((n + 1 : ℕ) : ℂ) • x ^ n := by
    intro n
    induction n with
    | zero => simp [hxy]
    | succ n ih =>
      have hid : x ^ (n + 2) * y - y * x ^ (n + 2) =
          x * (x ^ (n + 1) * y - y * x ^ (n + 1)) + (x * y - y * x) * x ^ (n + 1) := by
        rw [pow_succ' x (n + 1)]
        noncomm_ring
      rw [hid, ih, hxy, one_mul, mul_smul_comm, ← pow_succ' x n]
      have hcast : ((n + 2 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
      rw [hcast, add_smul, one_smul]
  have hx_ne : ∀ n : ℕ, x ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      intro h0
      have hn := hpow n
      rw [h0, zero_mul, mul_zero, sub_self] at hn
      exact ih ((smul_eq_zero.mp hn.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  have hbound : ∀ n : ℕ, (n + 1 : ℝ) ≤ 2 * ‖y‖ * ‖x‖ := fun n ↦ by
    have hpos : 0 < ‖x ^ n‖ := norm_pos_iff.mpr (hx_ne n)
    have hnorm_eq : ‖((n + 1 : ℕ) : ℂ) • x ^ n‖ = (n + 1 : ℝ) * ‖x ^ n‖ := by
      rw [norm_smul, Complex.norm_natCast]
      push_cast
      rfl
    have hle : (n + 1 : ℝ) * ‖x ^ n‖ ≤ (2 * ‖y‖ * ‖x‖) * ‖x ^ n‖ := by
      rw [← hnorm_eq, ← hpow n]
      calc ‖x ^ (n + 1) * y - y * x ^ (n + 1)‖
          ≤ ‖x ^ (n + 1) * y‖ + ‖y * x ^ (n + 1)‖ := norm_sub_le _ _
        _ ≤ ‖x ^ (n + 1)‖ * ‖y‖ + ‖y‖ * ‖x ^ (n + 1)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖y‖ * ‖x ^ n * x‖ := by rw [pow_succ]; ring
        _ ≤ 2 * ‖y‖ * (‖x ^ n‖ * ‖x‖) := by
            gcongr
            exact norm_mul_le _ _
        _ = (2 * ‖y‖ * ‖x‖) * ‖x ^ n‖ := by ring
    exact le_of_mul_le_mul_right hle hpos
  let N : ℕ := Nat.ceil (2 * ‖y‖ * ‖x‖)
  have hceil : 2 * ‖y‖ * ‖x‖ ≤ (N : ℝ) := Nat.le_ceil _
  linarith [hbound N]

/-- On any concrete von Neumann algebra `M` with `(1 : M) ≠ 0`, there exists a nonlinear Lie
derivation `Φ : M → M` that is not additive. -/
theorem exists_isNonlinearLieDerivation_not_additive_of_one_ne_zero
    {M : VonNeumannAlgebra H} (h1 : (1 : M) ≠ 0) :
    ∃ Φ : M → M, Ring.IsNonlinearLieDerivation Φ ∧ ¬ ∀ x y : M, Φ (x + y) = Φ x + Φ y := by
  classical
  let τ : M → M := fun T ↦ if T = 1 then 1 else 0
  have h0_deriv : Ring.IsAdditiveDerivation (fun _ : M ↦ (0 : M)) :=
    ⟨fun _ _ ↦ (add_zero 0).symm, fun x y ↦ by simp⟩
  have hτ_center : ∀ x : M, τ x ∈ Set.center M := fun x ↦ by
    dsimp [τ]
    split_ifs
    · exact Set.one_mem_center
    · exact Set.zero_mem_center
  have hτ_comm : ∀ x y : M, τ (x * y - y * x) = 0 := fun x y ↦ by
    simp only [τ, mul_sub_mul_ne_one h1 x y, ↓reduceIte]
  have hLie0 := Ring.isNonlinearLieDerivation_add_of_range_subset_center
    h0_deriv hτ_center hτ_comm
  have hLie : Ring.IsNonlinearLieDerivation τ := by
    simpa only [zero_add] using hLie0
  refine ⟨τ, hLie, fun hadd ↦ ?_⟩
  have h2_ne_1 : (1 : M) + 1 ≠ 1 := fun h ↦ h1 (add_eq_right.mp h)
  have h11 := hadd 1 1
  simp only [τ, h2_ne_1, ↓reduceIte] at h11
  have htwo : (2 : ℂ) • (1 : M) = 0 := by
    rw [two_smul]
    exact h11.symm
  exact h1 ((smul_eq_zero.mp htwo).resolve_left two_ne_zero)

/-- Sharpness at `ξ = 1` on $\mathcal{B}(\ell^2(\mathbb{N}))$: although
`⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)` has no central summands of type $\mathrm{I}_1$, it
admits a nonlinear Lie derivation that is not additive. -/
theorem exists_isNonlinearLieDerivation_not_additive_top_lp_two :
    ∃ Φ : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) →
        (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)),
      Ring.IsNonlinearLieDerivation Φ ∧ ¬ ∀ x y, Φ (x + y) = Φ x + Φ y := by
  have h1_ne : (1 : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))) ≠ 0 := fun h0 ↦ by
    have h0' : (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = 0 :=
      congrArg Subtype.val h0
    exact ContinuousLinearMap.isInfiniteProjection_one_lp_two.not_isFiniteProjection
      (h0' ▸ StarProjection.isFiniteProjection_zero)
  exact exists_isNonlinearLieDerivation_not_additive_of_one_ne_zero h1_ne

/-- Sharpness of `ξ ≠ 1` for nonlinear `ξ`-Lie derivations on $\mathcal{B}(\ell^2(\mathbb{N}))$:
`⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)` admits a nonlinear `1`-Lie derivation that is not
additive. -/
theorem exists_isNonlinearXiLieDerivation_one_not_additive_top_lp_two :
    ∃ Φ : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) →
        (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)),
      Ring.IsNonlinearXiLieDerivation (1 : ℂ) Φ ∧ ¬ ∀ x y, Φ (x + y) = Φ x + Φ y := by
  obtain ⟨Φ, hLie, hnot_add⟩ := exists_isNonlinearLieDerivation_not_additive_top_lp_two
  exact ⟨Φ, Ring.isNonlinearXiLieDerivation_one_iff.mpr hLie, hnot_add⟩

/-- Sharpness of `HasNoTypeI1Summand`: on any nontrivial Hilbert space `H`, the type
$\mathrm{I}_1$ scalar von Neumann algebra `⊥ : VonNeumannAlgebra H` admits a nonlinear derivation
that is not an additive derivation. -/
theorem exists_isNonlinearDerivation_not_additive_bot [Nontrivial H] :
    ∃ Φ : (⊥ : VonNeumannAlgebra H) → (⊥ : VonNeumannAlgebra H),
      Ring.IsNonlinearDerivation Φ ∧ ¬ Ring.IsAdditiveDerivation Φ := by
  classical
  let B := (⊥ : VonNeumannAlgebra H)
  have _ : Nontrivial B := nontrivial_of_ne 1 0 one_ne_zero
  have hinj : Function.Injective (algebraMap ℂ B) := RingHom.injective (algebraMap ℂ B)
  have hsurj : Function.Surjective (algebraMap ℂ B) := fun x ↦ by
    obtain ⟨c, hc⟩ := _root_.VonNeumannAlgebra.mem_bot.mp x.2
    exact ⟨c, Subtype.ext hc⟩
  let e : ℂ ≃+* B := RingEquiv.ofBijective (algebraMap ℂ B) ⟨hinj, hsurj⟩
  let f : ℂ → ℂ := fun c ↦ if c = 0 then 0 else c * (Real.log ‖c‖ : ℂ)
  have hf_mul : ∀ a b : ℂ, f (a * b) = f a * b + a * f b := fun a b ↦ by
    by_cases ha : a = 0
    · subst ha; simp [f]
    · by_cases hb : b = 0
      · subst hb; simp [f]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
        simp only [f, ha, hb, hab, ↓reduceIte, norm_mul,
          Real.log_mul ha_pos.ne' hb_pos.ne', Complex.ofReal_add]
        ring
  let Φ : B → B := fun x ↦ e (f (e.symm x))
  have hΦ_deriv : Ring.IsNonlinearDerivation Φ := fun x y ↦ by
    dsimp [Φ]
    rw [map_mul, hf_mul, map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨Φ, hΦ_deriv, fun hadd ↦ ?_⟩
  have hf1 : f 1 = 0 := by simp [f]
  have hf2 : f (1 + 1) ≠ 0 := by
    have h11 : (1 : ℂ) + 1 = 2 := by ring
    rw [h11]
    simp only [f, (two_ne_zero : (2 : ℂ) ≠ 0), ↓reduceIte, Complex.norm_ofNat]
    exact mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne')
  have heq : Φ (e 1 + e 1) = Φ (e 1) + Φ (e 1) := hadd.1 (e 1) (e 1)
  dsimp [Φ] at heq
  rw [← map_add e 1 1, e.symm_apply_apply, e.symm_apply_apply, hf1, map_zero, add_zero] at heq
  exact hf2 (e.injective (heq.trans (map_zero e).symm))

end Sharpness

end VonNeumannAlgebra

end Papers.arxiv_1302_3927
