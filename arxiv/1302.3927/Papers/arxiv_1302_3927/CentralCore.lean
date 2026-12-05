module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofang Bai, Shuanping Du, and Yu Guo,
   "The automatic additivity of \xi-Lie derivations on von Neumann algebras", arXiv:1302.3927 (v1),
   https://arxiv.org/abs/1302.3927. Original paper copyright (c) 2013 the author(s), licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Central Core, Core-Free Projections, and Commutator Ideals in Von Neumann Algebras

This module formalizes the von Neumann algebra preliminaries on centers, central carriers, central
cores, core-free projections, central summands of type $\mathrm{I}_1$, commutator ideals, and
Peirce annihilation identities on a concrete von Neumann algebra `M : VonNeumannAlgebra H` under
standard Lean axioms.

## Main declarations

* `VonNeumannAlgebra.mem_center_coe_iff_mem_subalgebra_center`,
  `VonNeumannAlgebra.isCentralStarProjection_iff_mem_subalgebra_center`,
  `VonNeumannAlgebra.isLeast_centralSupport`,
  `VonNeumannAlgebra.centralSupport_eq_projInfFamily`: center membership bridges and intersection
  characterizations of the central carrier $\overline{A}$.
* `VonNeumannAlgebra.centralCoreSet`, `VonNeumannAlgebra.exists_isGreatest_centralCoreSet`,
  `VonNeumannAlgebra.centralCore`, `VonNeumannAlgebra.isGreatest_centralCore`,
  `VonNeumannAlgebra.isLUB_centralCore`,
  `VonNeumannAlgebra.eq_zero_of_mem_center_of_le_sub_centralCore`,
  `VonNeumannAlgebra.centralCore_eq_one_sub_centralSupport`,
  `VonNeumannAlgebra.isGreatest_centralProj_centralCore`,
  `VonNeumannAlgebra.IsCoreFreeProjection`,
  `VonNeumannAlgebra.isCoreFreeProjection_iff_centralSupport_one_sub_eq_one`,
  `VonNeumannAlgebra.isCoreFreeProjection_one_sub_of_centralSupport_eq_one`: the central core
  $\underline{A} = \sup \{S \in Z(M) : S = S^*, S \le A\}$, its greatest-element realization via
  spectral joins in $Z(M)$ and weak-operator compactness, and core-free projections.
* `VonNeumannAlgebra.HasNoTypeI1Summand`,
  `VonNeumannAlgebra.exists_trisection_of_hasNoTypeI1Summand`,
  `VonNeumannAlgebra.exists_isCoreFreeProjection_centralSupport_eq`,
  `VonNeumannAlgebra.exists_nontrivial_isCoreFreeProjection_centralSupport_eq_one`,
  `VonNeumannAlgebra.span_commutators_eq_top`: absence of central abelian projections, projection
  trisection $E + F_1 + F_2 = 1$ with $E \sim F_1$ and $F_2 \precsim E$, existence of core-free
  projections with prescribed central carrier, and generation of $M$ as a two-sided ideal by its
  commutators, together with positive and negative intended-domain benchmarks
  `VonNeumannAlgebra.hasNoTypeI1Summand_top_lp_two` and
  `VonNeumannAlgebra.not_hasNoTypeI1Summand_bot`.
* `VonNeumannAlgebra.eq_zero_of_forall_mul_mul_eq_zero_of_centralSupport_eq_one`,
  `VonNeumannAlgebra.mul_proj_eq_zero_of_forall_peirce_mul_eq_zero`,
  `VonNeumannAlgebra.proj_mul_eq_zero_of_forall_mul_peirce_eq_zero`,
  `VonNeumannAlgebra.eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one`: annihilation
  principles under central carrier equal to $1$.

## Source correspondence

* Zhaofang Bai, Shuanping Du, and Yu Guo, *The automatic additivity of $\xi$-Lie derivations on
  von Neumann algebras*, `arXiv:1302.3927v1`, Section 2 (`Notations and Preliminaries`,
  lines 138–195):
  * Center $\mathcal{Z}_{\mathcal{M}}$ and central carrier $\overline{A}$ (lines 141–148):
    `mem_center_coe_iff_mem_subalgebra_center`,
    `isCentralStarProjection_iff_mem_subalgebra_center`, `isLeast_centralSupport`,
    `centralSupport_eq_projInfFamily`.
  * Central core $\underline{A}$ and core-free projections (lines 148–158):
    `centralCoreSet`, `exists_isGreatest_centralCoreSet`, `centralCore`,
    `isGreatest_centralCore`, `isLUB_centralCore`, `sub_centralCore_nonneg`,
    `eq_zero_of_mem_center_of_le_sub_centralCore`, `centralCore_eq_one_sub_centralSupport`,
    `isCentralStarProjection_centralCore`, `isGreatest_centralProj_centralCore`,
    `IsCoreFreeProjection`, `isCoreFreeProjection_iff_centralSupport_one_sub_eq_one`.
  * Lemma 2.1(i) and fixed core-free Peirce projections $P_1, P_2 = I - P_1$ (lines 168–171,
    177–181): `HasNoTypeI1Summand`, `exists_trisection_of_hasNoTypeI1Summand`,
    `exists_isCoreFreeProjection_centralSupport_eq`,
    `isCoreFreeProjection_one_sub_of_centralSupport_eq_one`,
    `exists_nontrivial_isCoreFreeProjection_centralSupport_eq_one`.
  * Lemma 2.1(ii) (lines 173–175): `span_commutators_eq_top`.
  * Peirce annihilation consequences of $\overline{P_j} = I$ (lines 187–195):
    `eq_zero_of_forall_mul_mul_eq_zero_of_centralSupport_eq_one`,
    `mul_proj_eq_zero_of_forall_peirce_mul_eq_zero`,
    `proj_mul_eq_zero_of_forall_mul_peirce_eq_zero`,
    `eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Topology
open Filter TauCeti VonNeumannAlgebra

namespace Papers.arxiv_1302_3927

namespace VonNeumannAlgebra

/-! ### Section 1: Center and Central Carrier Characterizations -/

section CenterAndCentralCarrier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma coe_isStarProjection_iff' {N : VonNeumannAlgebra H} {p : N} :
    IsStarProjection (p : H →L[ℂ] H) ↔ IsStarProjection p :=
  ⟨fun ⟨hid, hsa⟩ ↦ ⟨Subtype.ext hid.eq, Subtype.ext hsa.star_eq⟩,
    fun ⟨hid, hsa⟩ ↦ ⟨congrArg Subtype.val hid.eq, congrArg Subtype.val hsa.star_eq⟩⟩

/-- For `z : M`, the underlying operator `(z : H →L[ℂ] H)` belongs to the spatial center
`M.center` if and only if `z` belongs to the algebraic center `Subalgebra.center ℂ M`. -/
@[grind =]
theorem mem_center_coe_iff_mem_subalgebra_center {z : M} :
    (z : H →L[ℂ] H) ∈ M.center ↔ z ∈ Subalgebra.center ℂ M := by
  rw [mem_center_iff, and_iff_right z.2, mem_commutant_iff, Subalgebra.mem_center_iff]
  exact ⟨fun h x ↦ Subtype.ext (h x.1 x.2), fun h y hy ↦ congrArg Subtype.val (h ⟨y, hy⟩)⟩

/-- An element `z : M` is a central `$*$-projection` if and only if `z` is a `$*$-projection` and
belongs to `Subalgebra.center ℂ M`. -/
theorem isCentralStarProjection_iff_mem_subalgebra_center {z : M} :
    StarProjection.IsCentralStarProjection z ↔ IsStarProjection z ∧ z ∈ Subalgebra.center ℂ M := by
  rw [StarProjection.isCentralStarProjection_iff, Subalgebra.mem_center_iff]

/-- An element `z : M` is a central `$*$-projection` if and only if `z` is a `$*$-projection` and
`(z : H →L[ℂ] H)` belongs to `M.center`. -/
theorem isCentralStarProjection_iff_mem_center_coe {z : M} :
    StarProjection.IsCentralStarProjection z ↔ IsStarProjection z ∧ (z : H →L[ℂ] H) ∈ M.center := by
  rw [isCentralStarProjection_iff_mem_subalgebra_center, mem_center_coe_iff_mem_subalgebra_center]

/-- On `$*$-projections` in a concrete von Neumann algebra, the algebraic range order
`StarProjection.ProjLe` coincides with the Loewner `$C^*$-algebra` order `≤`. -/
theorem projLe_iff_le {P Q : M} (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    StarProjection.ProjLe P Q ↔ P ≤ Q := by
  refine ⟨fun h ↦ sub_nonneg.mp (h.isStarProjection_sub hp hq).nonneg, fun hle ↦ ?_⟩
  have hconj : star (1 - Q) * P * (1 - Q) ≤ star (1 - Q) * Q * (1 - Q) :=
    star_left_conjugate_le_conjugate hle (1 - Q)
  have hrhs : star (1 - Q) * Q * (1 - Q) = 0 := by
    rw [hq.one_sub.isSelfAdjoint.star_eq, sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self,
      zero_mul]
  have hlhs : star (P * (1 - Q)) * (P * (1 - Q)) = star (1 - Q) * P * (1 - Q) := by
    rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc P P, hp.isIdempotentElem.eq,
      mul_assoc]
  rw [hrhs, ← hlhs] at hconj
  have h0 : star (P * (1 - Q)) * (P * (1 - Q)) = 0 :=
    le_antisymm hconj (star_mul_self_nonneg (P * (1 - Q)))
  have hpq : P * (1 - Q) = 0 := star_mul_self_eq_zero.mp h0
  rw [mul_sub, mul_one, sub_eq_zero] at hpq
  rw [StarProjection.projLe_iff]
  exact hpq.symm

/-- If `r` and all `q i` are `$*$-projections` in `M` with `r ≤_proj q i` for every `i`, then
`r ≤_proj projInfFamily q`. -/
theorem le_projInfFamily {ι : Type*} {q : ι → M} {r : M}
    (hq : ∀ i, IsStarProjection (q i)) (hr : IsStarProjection r)
    (hle : ∀ i, StarProjection.ProjLe r (q i)) :
    StarProjection.ProjLe r (projInfFamily q) := by
  have hsup : StarProjection.ProjLe (projSupFamily fun i ↦ 1 - q i) (1 - r) :=
    projSupFamily_projLe (fun i ↦ (hq i).one_sub) hr.one_sub fun i ↦ by
      rw [StarProjection.projLe_iff, sub_mul, one_mul, mul_sub, mul_one,
        (hle i).mul_eq_right hr (hq i)]
      abel
  rw [← one_sub_projInfFamily q hq, StarProjection.projLe_iff] at hsup
  have h1 : (1 - projInfFamily q) * r = 0 := by
    have hsub : (1 - projInfFamily q) - (1 - projInfFamily q) * r = 1 - projInfFamily q := by
      simpa [mul_sub, mul_one] using hsup
    exact sub_eq_self.mp hsub
  rw [sub_mul, one_mul, sub_eq_zero] at h1
  exact (StarProjection.projLe_iff_mul_eq_right hr (isStarProjection_projInfFamily q)).mpr h1.symm

/-- The central carrier `M.centralSupport A` is the least central `$*$-projection` `P : M`
satisfying `P * A = A` with respect to the `$C^*$-algebra` order `≤`. -/
theorem isLeast_centralSupport (A : M) :
    IsLeast {P : M | StarProjection.IsCentralStarProjection P ∧ P * A = A}
      (M.centralSupport A) := by
  refine ⟨⟨M.isCentralStarProjection_centralSupport A, M.mul_centralSupport_eq_self A⟩, ?_⟩
  rintro P ⟨hPc, hPA⟩
  exact (projLe_iff_le (M.isCentralStarProjection_centralSupport A).isStarProjection
    hPc.isStarProjection).mp (M.projLe_central_of_mul_eq_self hPc hPA)

/-- Range-order minimality of `M.centralSupport A`: a central `$*$-projection` `P : M` satisfies
`P * A = A` if and only if `M.centralSupport A ≤_proj P`. -/
theorem centralSupport_projLe_iff {A P : M} (hP : StarProjection.IsCentralStarProjection P) :
    StarProjection.ProjLe (M.centralSupport A) P ↔ P * A = A := by
  refine ⟨fun hle ↦ ?_, fun hPA ↦ M.projLe_central_of_mul_eq_self hP hPA⟩
  calc P * A = P * (M.centralSupport A * A) := by rw [M.mul_centralSupport_eq_self A]
    _ = (P * M.centralSupport A) * A := (mul_assoc _ _ _).symm
    _ = M.centralSupport A * A := by
        rw [hle.mul_eq_right (M.isCentralStarProjection_centralSupport A).isStarProjection
          hP.isStarProjection]
    _ = A := M.mul_centralSupport_eq_self A

/-- The central carrier `M.centralSupport A` equals the projection infimum over all central
`$*$-projections` `P : M` satisfying `P * A = A`. -/
theorem centralSupport_eq_projInfFamily (A : M) :
    M.centralSupport A =
      projInfFamily
        (fun P : {P : M // StarProjection.IsCentralStarProjection P ∧ P * A = A} ↦ P.1) := by
  let ι := {P : M // StarProjection.IsCentralStarProjection P ∧ P * A = A}
  let q : ι → M := Subtype.val
  have hq : ∀ i : ι, IsStarProjection (q i) := fun i ↦ i.2.1.isStarProjection
  let i₀ : ι := ⟨M.centralSupport A, M.isCentralStarProjection_centralSupport A,
    M.mul_centralSupport_eq_self A⟩
  have hle1 : StarProjection.ProjLe (M.centralSupport A) (projInfFamily q) :=
    le_projInfFamily hq (M.isCentralStarProjection_centralSupport A).isStarProjection
      fun i ↦ M.projLe_central_of_mul_eq_self i.2.1 i.2.2
  have hle2 : StarProjection.ProjLe (projInfFamily q) (M.centralSupport A) :=
    projLe_projInfFamily q hq i₀
  exact hle1.antisymm (M.isCentralStarProjection_centralSupport A).isStarProjection
    (isStarProjection_projInfFamily q) hle2

end CenterAndCentralCarrier

/-! ### Section 2: Central Core and Core-Free Projections -/

section PreHilbertPolarization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma inner_polarization_clm (T : H →L[ℂ] H) (x y : H) :
    ⟪y, T x⟫_ℂ = (4⁻¹ : ℂ) *
      ((⟪y + x, T (y + x)⟫_ℂ - ⟪y - x, T (y - x)⟫_ℂ) -
        Complex.I * (⟪y + Complex.I • x, T (y + Complex.I • x)⟫_ℂ -
          ⟪y - Complex.I • x, T (y - Complex.I • x)⟫_ℂ)) := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

end PreHilbertPolarization

section CentralCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The candidate set `{S ∈ Z(M) | IsSelfAdjoint S ∧ S ≤ A}` whose supremum defines the central
core $\underline{A}$ of an operator `A ∈ M`. -/
def centralCoreSet (M : VonNeumannAlgebra H) (A : M) : Set M :=
  {S : M | S ∈ Subalgebra.center ℂ M ∧ IsSelfAdjoint S ∧ S ≤ A}

/-- Definitional unfolding of `VonNeumannAlgebra.centralCoreSet`. -/
theorem centralCoreSet_def (M : VonNeumannAlgebra H) (A : M) :
    centralCoreSet M A = {S : M | S ∈ Subalgebra.center ℂ M ∧ IsSelfAdjoint S ∧ S ≤ A} := rfl

/-- Membership characterization for `VonNeumannAlgebra.centralCoreSet`. -/
@[simp, grind =]
theorem mem_centralCoreSet_iff {M : VonNeumannAlgebra H} {A S : M} :
    S ∈ centralCoreSet M A ↔ S ∈ Subalgebra.center ℂ M ∧ IsSelfAdjoint S ∧ S ≤ A := Iff.rfl

section CentralCoreHelpers

private lemma algebraMap_real_eq_ofReal_smul_one {N : VonNeumannAlgebra H} (r : ℝ) :
    algebraMap ℝ N r = (r : ℂ) • (1 : N) := by
  rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

private lemma ofReal_smul_nonneg {N : VonNeumannAlgebra H} {r : ℝ} (hr : 0 ≤ r) {a : N}
    (ha : 0 ≤ a) : 0 ≤ (r : ℂ) • a := by
  apply Subtype.coe_le_coe.mp
  change 0 ≤ (r : ℂ) • (a : H →L[ℂ] H)
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr ha)).smul_of_nonneg
    (Complex.zero_le_real.mpr hr)

private lemma exists_proj_split_of_comm {N : VonNeumannAlgebra H}
    (hcomm : ∀ x y : N, x * y = y * x) {D : N} (hD : IsSelfAdjoint D) :
    ∃ P : N, IsStarProjection P ∧ P * D ≤ 0 ∧ 0 ≤ (1 - P) * D := by
  let c : ℝ := ‖D‖
  let X : N := D + (c : ℂ) • (1 : N)
  have hX : 0 ≤ X := by
    have h1 := hD.neg_algebraMap_norm_le_self
    rw [algebraMap_real_eq_ofReal_smul_one] at h1
    exact neg_le_iff_add_nonneg.mp h1
  let Ple : N := spectralProjLe X hX c
  let Pgt : N := spectralProjGt X hX c
  have hPle_proj : IsStarProjection Ple := isStarProjection_spectralProjLe X hX c
  have hPgt_proj : IsStarProjection Pgt := isStarProjection_spectralProjGt X hX c
  have hPle_mul : Ple * X * Ple = Ple * D + (c : ℂ) • Ple := by
    rw [hcomm (Ple * X) Ple, ← mul_assoc, hPle_proj.isIdempotentElem.eq]
    simp [X, mul_add]
  have hPgt_mul : Pgt * X * Pgt = Pgt * D + (c : ℂ) • Pgt := by
    rw [hcomm (Pgt * X) Pgt, ← mul_assoc, hPgt_proj.isIdempotentElem.eq]
    simp [X, mul_add]
  have hPleD : Ple * D ≤ 0 := by
    have h := spectralProjLe_mul_le X hX c
    rw [hPle_mul] at h
    exact add_le_iff_nonpos_left.mp h
  have hPgtD : 0 ≤ Pgt * D := by
    have h := le_spectralProjGt_mul X hX c
    rw [hPgt_mul] at h
    exact (le_add_iff_nonneg_left ((c : ℂ) • Pgt)).mp h
  exact ⟨Ple, hPle_proj, hPleD, hPgtD⟩

private lemma exists_pos_proj_of_not_nonpos {N : VonNeumannAlgebra H}
    (hcomm : ∀ x y : N, x * y = y * x) {D : N} (hD : IsSelfAdjoint D) (hnot : ¬ D ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ E : N, IsStarProjection E ∧ E ≠ 0 ∧ (ε : ℂ) • E ≤ E * D := by
  let c : ℝ := ‖D‖
  let X : N := D + (c : ℂ) • (1 : N)
  have hX : 0 ≤ X := by
    have h1 := hD.neg_algebraMap_norm_le_self
    rw [algebraMap_real_eq_ofReal_smul_one] at h1
    exact neg_le_iff_add_nonneg.mp h1
  have hex : ∃ n : ℕ, spectralProjGt X hX (c + 1 / ((n : ℝ) + 1)) ≠ 0 := by
    by_contra! hall
    have hle_n : ∀ n : ℕ, D ≤ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (1 : N) := fun n ↦ by
      let r : ℝ := c + 1 / ((n : ℝ) + 1)
      have hPle1 : spectralProjLe X hX r = 1 := by
        have h0 : 1 - spectralProjLe X hX r = 0 := hall n
        exact (sub_eq_zero.mp h0).symm
      have hb := spectralProjLe_mul_le X hX r
      rw [hPle1, one_mul, mul_one] at hb
      change D + (c : ℂ) • (1 : N) ≤ ((c + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (1 : N) at hb
      rw [Complex.ofReal_add, add_smul, add_comm ((c : ℂ) • (1 : N))] at hb
      exact (add_le_add_iff_right ((c : ℂ) • (1 : N))).mp hb
    have hclm_tend : Tendsto (fun n : ℕ ↦
        ContinuousLinearMapWOT.ofCLM (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) - D.1))
        atTop (𝓝 (ContinuousLinearMapWOT.ofCLM (-D.1))) := by
      refine ContinuousLinearMapWOT.continuous_ofCLM.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        rw [← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h0.smul_const (1 : H →L[ℂ] H)).sub_const D.1
    have hmem_wot : ContinuousLinearMapWOT.ofCLM (-D.1) ∈
        ContinuousLinearMapWOT.ofCLM '' Set.Ici (0 : H →L[ℂ] H) :=
      ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici.mem_of_tendsto hclm_tend
        (Eventually.of_forall fun n ↦ by
          have hle_clm : D.1 ≤ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
            Subtype.coe_le_coe.mpr (hle_n n)
          exact ⟨_, sub_nonneg.mpr hle_clm, rfl⟩)
    have hD0 : 0 ≤ -D := Subtype.coe_le_coe.mp
      ((ContinuousLinearMapWOT.ofCLM_injective.mem_set_image).mp hmem_wot)
    exact hnot (neg_nonneg.mp hD0)
  obtain ⟨n, hn⟩ := hex
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let E : N := spectralProjGt X hX (c + ε)
  have hE : IsStarProjection E := isStarProjection_spectralProjGt X hX (c + ε)
  have hb := le_spectralProjGt_mul X hX (c + ε)
  have hEmul : E * X * E = E * D + (c : ℂ) • E := by
    rw [hcomm (E * X) E, ← mul_assoc, hE.isIdempotentElem.eq]
    simp [X, mul_add]
  rw [hEmul, Complex.ofReal_add, add_smul, add_comm (E * D) ((c : ℂ) • E)] at hb
  exact ⟨ε, hε, E, hE, hn, (add_le_add_iff_left ((c : ℂ) • E)).mp hb⟩

variable {M : VonNeumannAlgebra H}

private lemma neg_norm_smul_one_mem_centralCoreSet {A : M} (hA : IsSelfAdjoint A) :
    -((‖A‖ : ℂ) • (1 : M)) ∈ centralCoreSet M A := by
  rw [mem_centralCoreSet_iff]
  refine ⟨neg_mem (Subalgebra.smul_mem _ (one_mem _) _), ?_, ?_⟩
  · exact ((IsSelfAdjoint.all ‖A‖).smul (.one M)).neg
  · rw [← algebraMap_real_eq_ofReal_smul_one]
    exact hA.neg_algebraMap_norm_le_self

private lemma mul_comm_in_center (x y : M.center) : x * y = y * x :=
  Subtype.ext (M.mul_comm_of_mem_center x.2 (M.center_le y.2))

private lemma exists_central_proj_split {D : M} (hDc : D ∈ Subalgebra.center ℂ M)
    (hDsa : IsSelfAdjoint D) :
    ∃ P : M, StarProjection.IsCentralStarProjection P ∧ P * D ≤ 0 ∧ 0 ≤ (1 - P) * D := by
  have hDZ_sa :
      IsSelfAdjoint (⟨D.1, mem_center_coe_iff_mem_subalgebra_center.mpr hDc⟩ : M.center) :=
    Subtype.ext (show star D.1 = D.1 from congrArg Subtype.val hDsa.star_eq)
  obtain ⟨PZ, hPZ_proj, hPZ_le, hPZ_gt⟩ := exists_proj_split_of_comm mul_comm_in_center hDZ_sa
  have hPZ_clm : IsStarProjection (PZ : H →L[ℂ] H) := coe_isStarProjection_iff'.mpr hPZ_proj
  let P : M := ⟨PZ.1, M.center_le PZ.2⟩
  have hP_proj : IsStarProjection P := coe_isStarProjection_iff'.mp hPZ_clm
  have hP_cent : StarProjection.IsCentralStarProjection P :=
    isCentralStarProjection_iff_mem_center_coe.mpr ⟨hP_proj, PZ.2⟩
  have hle1 : P * D ≤ 0 := Subtype.coe_le_coe.mp (show (P * D : M).1 ≤ 0 from
    Subtype.coe_le_coe.mpr hPZ_le)
  have hle2 : 0 ≤ (1 - P) * D := Subtype.coe_le_coe.mp (show 0 ≤ ((1 - P) * D : M).1 from
    Subtype.coe_le_coe.mpr hPZ_gt)
  exact ⟨P, hP_cent, hle1, hle2⟩

private lemma exists_pos_central_proj_of_not_nonpos {D : M} (hDc : D ∈ Subalgebra.center ℂ M)
    (hDsa : IsSelfAdjoint D) (hnot : ¬ D ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ E : M, StarProjection.IsCentralStarProjection E ∧ E ≠ 0 ∧
      (ε : ℂ) • E ≤ E * D := by
  have hDZ_sa :
      IsSelfAdjoint (⟨D.1, mem_center_coe_iff_mem_subalgebra_center.mpr hDc⟩ : M.center) :=
    Subtype.ext (show star D.1 = D.1 from congrArg Subtype.val hDsa.star_eq)
  have hnotZ : ¬ (⟨D.1, mem_center_coe_iff_mem_subalgebra_center.mpr hDc⟩ : M.center) ≤ 0 :=
    fun hle ↦ hnot (Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hle))
  obtain ⟨ε, hε, EZ, hEZ_proj, hEZ_ne, hEZ_le⟩ :=
    exists_pos_proj_of_not_nonpos mul_comm_in_center hDZ_sa hnotZ
  have hEZ_clm : IsStarProjection (EZ : H →L[ℂ] H) := coe_isStarProjection_iff'.mpr hEZ_proj
  let E : M := ⟨EZ.1, M.center_le EZ.2⟩
  have hE_proj : IsStarProjection E := coe_isStarProjection_iff'.mp hEZ_clm
  have hE_cent : StarProjection.IsCentralStarProjection E :=
    isCentralStarProjection_iff_mem_center_coe.mpr ⟨hE_proj, EZ.2⟩
  have hE_ne : E ≠ 0 := fun h0 ↦ hEZ_ne (Subtype.ext (show EZ.1 = 0 from congrArg Subtype.val h0))
  have hE_le : (ε : ℂ) • E ≤ E * D := Subtype.coe_le_coe.mp
    (show ((ε : ℂ) • E : M).1 ≤ (E * D : M).1 from Subtype.coe_le_coe.mpr hEZ_le)
  exact ⟨ε, hε, E, hE_cent, hE_ne, hE_le⟩

private lemma central_mul_mono {P S₁ S₂ : M} (hP : StarProjection.IsCentralStarProjection P)
    (h : S₁ ≤ S₂) : P * S₁ ≤ P * S₂ := by
  have hc := star_left_conjugate_le_conjugate h P
  rwa [hP.isStarProjection.isSelfAdjoint.star_eq, mul_assoc P S₁ P, hP.mul_comm S₁,
    ← mul_assoc P P S₁, hP.isStarProjection.isIdempotentElem.eq, mul_assoc P S₂ P, hP.mul_comm S₂,
    ← mul_assoc P P S₂, hP.isStarProjection.isIdempotentElem.eq] at hc

private lemma upward_directed_centralCoreSet {A S₁ S₂ : M}
    (hS₁ : S₁ ∈ centralCoreSet M A) (hS₂ : S₂ ∈ centralCoreSet M A) :
    ∃ S₃ ∈ centralCoreSet M A, S₁ ≤ S₃ ∧ S₂ ≤ S₃ := by
  rcases hS₁ with ⟨hS₁c, hS₁sa, hS₁A⟩
  rcases hS₂ with ⟨hS₂c, hS₂sa, hS₂A⟩
  obtain ⟨Ple, hPle_cent, hPle_sub, hPgt_sub⟩ :=
    exists_central_proj_split (sub_mem hS₁c hS₂c) (hS₁sa.sub hS₂sa)
  let Pgt : M := 1 - Ple
  have hPgt_cent : StarProjection.IsCentralStarProjection Pgt :=
    ⟨hPle_cent.isStarProjection.one_sub, fun x ↦ by
      dsimp [Pgt]; rw [mul_sub, sub_mul, mul_one, one_mul, hPle_cent.mul_comm x]⟩
  have hsum1 : Pgt + Ple = 1 := sub_add_cancel 1 Ple
  have hPle_le : Ple * S₁ ≤ Ple * S₂ := by rwa [mul_sub, sub_nonpos] at hPle_sub
  have hPgt_le : Pgt * S₂ ≤ Pgt * S₁ := by
    change 0 ≤ Pgt * (S₁ - S₂) at hPgt_sub
    rwa [mul_sub, sub_nonneg] at hPgt_sub
  refine ⟨Pgt * S₁ + Ple * S₂, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact add_mem
      (mul_mem (isCentralStarProjection_iff_mem_subalgebra_center.mp hPgt_cent).2 hS₁c)
      (mul_mem (isCentralStarProjection_iff_mem_subalgebra_center.mp hPle_cent).2 hS₂c)
  · refine IsSelfAdjoint.add ?_ ?_
    · rw [IsSelfAdjoint, star_mul, hS₁sa.star_eq, hPgt_cent.isStarProjection.isSelfAdjoint.star_eq,
        hPgt_cent.mul_comm S₁]
    · rw [IsSelfAdjoint, star_mul, hS₂sa.star_eq, hPle_cent.isStarProjection.isSelfAdjoint.star_eq,
        hPle_cent.mul_comm S₂]
  · calc Pgt * S₁ + Ple * S₂
        ≤ Pgt * A + Ple * A := add_le_add (central_mul_mono hPgt_cent hS₁A)
            (central_mul_mono hPle_cent hS₂A)
      _ = (Pgt + Ple) * A := (add_mul Pgt Ple A).symm
      _ = A := by rw [hsum1, one_mul]
  · calc S₁ = (Pgt + Ple) * S₁ := by rw [hsum1, one_mul]
      _ = Pgt * S₁ + Ple * S₁ := add_mul Pgt Ple S₁
      _ ≤ Pgt * S₁ + Ple * S₂ := add_le_add le_rfl hPle_le
  · calc S₂ = (Pgt + Ple) * S₂ := by rw [hsum1, one_mul]
      _ = Pgt * S₂ + Ple * S₂ := add_mul Pgt Ple S₂
      _ ≤ Pgt * S₁ + Ple * S₂ := add_le_add hPgt_le le_rfl

end CentralCoreHelpers

/-- For every self-adjoint element `A : M`, the central-core set `M.centralCoreSet A` admits a
greatest element in the `$C^*$-algebra` order on `M`. -/
theorem exists_isGreatest_centralCoreSet {M : VonNeumannAlgebra H} {A : M}
    (hA : IsSelfAdjoint A) :
    ∃ L : M, IsGreatest (centralCoreSet M A) L := by
  let S₀ : M := -((‖A‖ : ℂ) • (1 : M))
  have hS₀ : S₀ ∈ centralCoreSet M A := neg_norm_smul_one_mem_centralCoreSet hA
  let I := {S : M // S ∈ centralCoreSet M A ∧ S₀ ≤ S}
  have hI_ne : Nonempty I := ⟨⟨S₀, hS₀, le_rfl⟩⟩
  have hI_dir : IsDirected I (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨S₃, hS₃, ha₃, hb₃⟩ := upward_directed_centralCoreSet a.2.1 b.2.1
    exact ⟨⟨S₃, hS₃, a.2.2.trans ha₃⟩, ha₃, hb₃⟩⟩
  have hA_upper : A ≤ (‖A‖ : ℂ) • (1 : M) := by
    rw [← algebraMap_real_eq_ofReal_smul_one]
    exact hA.le_algebraMap_norm_self
  have hnorm_bound : ∀ s : I, ‖s.1.1‖ ≤ 2 * ‖A‖ + ‖S₀‖ := fun s ↦ by
    have h0 : 0 ≤ s.1 - S₀ := sub_nonneg.mpr s.2.2
    have hle : s.1 - S₀ ≤ ((2 * ‖A‖ : ℝ) : ℂ) • (1 : M) := by
      calc s.1 - S₀ ≤ A - S₀ := sub_le_sub_right s.2.1.2.2 S₀
        _ ≤ (‖A‖ : ℂ) • (1 : M) - -((‖A‖ : ℂ) • (1 : M)) := sub_le_sub_right hA_upper S₀
        _ = ((2 * ‖A‖ : ℝ) : ℂ) • (1 : M) := by
            rw [sub_neg_eq_add, ← add_smul]; push_cast; ring_nf
    rw [← algebraMap_real_eq_ofReal_smul_one] at hle
    have hdiff : ‖s.1 - S₀‖ ≤ 2 * ‖A‖ :=
      (CStarAlgebra.norm_le_iff_le_algebraMap (s.1 - S₀) (by positivity) h0).mpr hle
    have htri : ‖s.1‖ ≤ ‖s.1 - S₀‖ + ‖S₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (s.1 - S₀) S₀
    change ‖s.1‖ ≤ 2 * ‖A‖ + ‖S₀‖
    linarith
  have hdiag_lim : ∀ z : H, ∃ c : ℂ, Tendsto (fun s : I ↦ ⟪z, s.1.1 z⟫_ℂ) atTop (𝓝 c) :=
    fun z ↦ by
      let g : I → ℝ := fun s ↦ RCLike.re ⟪z, s.1.1 z⟫_ℂ
      have hg_mono : Monotone g := fun s₁ s₂ hs ↦ by
        have hpos : (s₂.1.1 - s₁.1.1).IsPositive :=
          ContinuousLinearMap.nonneg_iff_isPositive.mp
            (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (Subtype.mk_le_mk.mp hs)))
        have hre := hpos.re_inner_nonneg_right z
        rw [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hre
        exact hre
      have hg_bdd : BddAbove (Set.range g) := ⟨RCLike.re ⟪z, A.1 z⟫_ℂ, by
        rintro _ ⟨s, rfl⟩
        have hpos : (A.1 - s.1.1).IsPositive :=
          ContinuousLinearMap.nonneg_iff_isPositive.mp
            (sub_nonneg.mpr (Subtype.coe_le_coe.mpr s.2.1.2.2))
        have hre := hpos.re_inner_nonneg_right z
        rw [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hre
        exact hre⟩
      have htend_re : Tendsto g atTop (𝓝 (⨆ s, g s)) := tendsto_atTop_ciSup hg_mono hg_bdd
      refine ⟨((⨆ s, g s : ℝ) : ℂ), (Complex.continuous_ofReal.tendsto _).comp htend_re |>.congr
        fun s ↦ ?_⟩
      have hstar_s : star s.1.1 = s.1.1 := congrArg Subtype.val s.2.1.2.1.star_eq
      have hsymm : ⟪s.1.1 z, z⟫_ℂ = ⟪z, s.1.1 z⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hstar_s]
      exact Complex.conj_eq_iff_re.mp (by rw [inner_conj_symm, hsymm])
  have hlim : ∀ x y : H, ∃ c : ℂ, Tendsto (fun s : I ↦ ⟪y, s.1.1 x⟫_ℂ) atTop (𝓝 c) :=
    fun x y ↦ by
      obtain ⟨c₁, hc₁⟩ := hdiag_lim (y + x)
      obtain ⟨c₂, hc₂⟩ := hdiag_lim (y - x)
      obtain ⟨c₃, hc₃⟩ := hdiag_lim (y + Complex.I • x)
      obtain ⟨c₄, hc₄⟩ := hdiag_lim (y - Complex.I • x)
      refine ⟨(4⁻¹ : ℂ) * ((c₁ - c₂) - Complex.I * (c₃ - c₄)), ?_⟩
      have ht := (((hc₁.sub hc₂).sub ((hc₃.sub hc₄).const_mul Complex.I)).const_mul (4⁻¹ : ℂ))
      exact ht.congr fun s ↦ (inner_polarization_clm s.1.1 x y).symm
  obtain ⟨T, -, hT_tend⟩ := ContinuousLinearMapWOT.exists_norm_le_tendsto_of_tendsto_inner
    (Eventually.of_forall hnorm_bound) hlim
  have hT_cent_wot : ContinuousLinearMapWOT.ofCLM T ∈
      ContinuousLinearMapWOT.ofCLM '' (M.center : Set (H →L[ℂ] H)) :=
    M.center.isClosed_image_ofCLM.mem_of_tendsto hT_tend (Eventually.of_forall fun s ↦
      ⟨s.1.1, mem_center_coe_iff_mem_subalgebra_center.mpr s.2.1.1, rfl⟩)
  have hT_cent : T ∈ M.center :=
    (ContinuousLinearMapWOT.ofCLM_injective.mem_set_image).mp hT_cent_wot
  let L : M := ⟨T, M.center_le hT_cent⟩
  have hLA_wot : ContinuousLinearMapWOT.ofCLM T ∈
      ContinuousLinearMapWOT.ofCLM '' Set.Iic A.1 :=
    ContinuousLinearMapWOT.isClosed_image_ofCLM_Iic.mem_of_tendsto hT_tend
      (Eventually.of_forall fun s ↦ ⟨s.1.1, Subtype.coe_le_coe.mpr s.2.1.2.2, rfl⟩)
  have hLA : L ≤ A := Subtype.coe_le_coe.mp
    ((ContinuousLinearMapWOT.ofCLM_injective.mem_set_image).mp hLA_wot)
  have hL_sa : IsSelfAdjoint L := by
    have hsub_sa : IsSelfAdjoint (A - L) := .of_nonneg (sub_nonneg.mpr hLA)
    simpa [sub_sub_cancel] using hA.sub hsub_sa
  refine ⟨L, ⟨mem_center_coe_iff_mem_subalgebra_center.mp hT_cent, hL_sa, hLA⟩, fun S hS ↦ ?_⟩
  obtain ⟨S₁, hS₁, hSS₁, hS₀S₁⟩ := upward_directed_centralCoreSet hS hS₀
  let s₁ : I := ⟨S₁, hS₁, hS₀S₁⟩
  have hS₁L_wot : ContinuousLinearMapWOT.ofCLM T ∈
      ContinuousLinearMapWOT.ofCLM '' Set.Ici S₁.1 :=
    ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici.mem_of_tendsto hT_tend
      ((eventually_ge_atTop s₁).mono fun s hs ↦
        ⟨s.1.1, Subtype.coe_le_coe.mpr (Subtype.mk_le_mk.mp hs), rfl⟩)
  have hS₁L : S₁ ≤ L := Subtype.coe_le_coe.mp
    ((ContinuousLinearMapWOT.ofCLM_injective.mem_set_image).mp hS₁L_wot)
  exact hSS₁.trans hS₁L

/-- The **central core** $\underline{A} \in Z(M)$ of `A ∈ M`: for self-adjoint `A`, the greatest
self-adjoint central element `S ≤ A` (and `0` outside self-adjoint elements). -/
noncomputable def centralCore (M : VonNeumannAlgebra H) (A : M) : M := by
  classical
  exact if h : ∃ L : M, IsGreatest (centralCoreSet M A) L then h.choose else 0

/-- Definitional unfolding of `VonNeumannAlgebra.centralCore`. -/
theorem centralCore_def (M : VonNeumannAlgebra H) (A : M) :
    centralCore M A =
      by classical exact if h : ∃ L : M, IsGreatest (centralCoreSet M A) L then h.choose else 0 :=
  rfl

section CentralCoreAPI

variable {M : VonNeumannAlgebra H}

/-- For self-adjoint `A : M`, `M.centralCore A` is the greatest element of `M.centralCoreSet A`. -/
theorem isGreatest_centralCore {A : M} (hA : IsSelfAdjoint A) :
    IsGreatest (centralCoreSet M A) (centralCore M A) := by
  rw [centralCore_def]
  split_ifs with h
  · exact h.choose_spec
  · exact (h (exists_isGreatest_centralCoreSet hA)).elim

/-- For self-adjoint `A : M`, `M.centralCore A` is the least upper bound of
`M.centralCoreSet A`. -/
theorem isLUB_centralCore {A : M} (hA : IsSelfAdjoint A) :
    IsLUB (centralCoreSet M A) (centralCore M A) :=
  (isGreatest_centralCore hA).isLUB

/-- For self-adjoint `A : M`, `M.centralCore A` belongs to `M.centralCoreSet A`. -/
theorem centralCore_mem_centralCoreSet {A : M} (hA : IsSelfAdjoint A) :
    centralCore M A ∈ centralCoreSet M A :=
  (isGreatest_centralCore hA).1

/-- For self-adjoint `A : M`, `M.centralCore A` belongs to `Subalgebra.center ℂ M`. -/
theorem centralCore_mem_center {A : M} (hA : IsSelfAdjoint A) :
    centralCore M A ∈ Subalgebra.center ℂ M :=
  (centralCore_mem_centralCoreSet hA).1

/-- For self-adjoint `A : M`, `M.centralCore A` is self-adjoint. -/
theorem isSelfAdjoint_centralCore {A : M} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (centralCore M A) :=
  (centralCore_mem_centralCoreSet hA).2.1

/-- For self-adjoint `A : M`, `M.centralCore A ≤ A`. -/
theorem centralCore_le {A : M} (hA : IsSelfAdjoint A) : centralCore M A ≤ A :=
  (centralCore_mem_centralCoreSet hA).2.2

/-- Every self-adjoint central element `S ≤ A` is bounded above by `M.centralCore A`. -/
theorem le_centralCore {A S : M} (hA : IsSelfAdjoint A) (hSc : S ∈ Subalgebra.center ℂ M)
    (hSsa : IsSelfAdjoint S) (hSA : S ≤ A) : S ≤ centralCore M A :=
  (isGreatest_centralCore hA).2 ⟨hSc, hSsa, hSA⟩

/-- For self-adjoint `A : M`, `0 ≤ A - M.centralCore A`. -/
theorem sub_centralCore_nonneg {A : M} (hA : IsSelfAdjoint A) : 0 ≤ A - centralCore M A :=
  sub_nonneg.mpr (centralCore_le hA)

/-- No nonzero positive central element lies below `A - M.centralCore A`: if `S ∈ Z(M)` satisfies
`0 ≤ S ≤ A - M.centralCore A` for self-adjoint `A`, then `S = 0`. -/
theorem eq_zero_of_mem_center_of_le_sub_centralCore {A S : M} (hA : IsSelfAdjoint A)
    (hSc : S ∈ Subalgebra.center ℂ M) (hS0 : 0 ≤ S) (hSle : S ≤ A - centralCore M A) : S = 0 := by
  have hsum_le : centralCore M A + S ≤ centralCore M A :=
    le_centralCore hA (add_mem (centralCore_mem_center hA) hSc)
      ((isSelfAdjoint_centralCore hA).add (.of_nonneg hS0)) (by
        calc centralCore M A + S ≤ centralCore M A + (A - centralCore M A) :=
              add_le_add le_rfl hSle
          _ = A := add_sub_cancel _ A)
  have hS_nonpos : S ≤ 0 :=
    (add_le_add_iff_left (centralCore M A)).mp (hsum_le.trans_eq (add_zero _).symm)
  exact le_antisymm hS_nonpos hS0

private lemma ofReal_smul_eq_zero_iff {r : ℝ} (hr : 0 < r) {x : M} :
    (r : ℂ) • x = 0 ↔ x = 0 :=
  smul_eq_zero_iff_right (Complex.ofReal_ne_zero.mpr hr.ne')

/-- For every `$*$-projection` `P : M`, the central core equals `1 - M.centralSupport (1 - P)`. -/
theorem centralCore_eq_one_sub_centralSupport {P : M} (hp : IsStarProjection P) :
    centralCore M P = 1 - M.centralSupport (1 - P) := by
  let C : M := M.centralSupport (1 - P)
  have hC : StarProjection.IsCentralStarProjection C :=
    M.isCentralStarProjection_centralSupport (1 - P)
  let Q₀ : M := 1 - C
  have hQ₀ : StarProjection.IsCentralStarProjection Q₀ :=
    ⟨hC.isStarProjection.one_sub, fun x ↦ by
      dsimp [Q₀]; rw [mul_sub, sub_mul, mul_one, one_mul, hC.mul_comm x]⟩
  have hQ₀_le_P : StarProjection.ProjLe Q₀ P := by
    rw [StarProjection.projLe_iff]
    have h0 : Q₀ * (1 - P) = 0 := by
      dsimp [Q₀]
      rw [sub_mul, one_mul, M.mul_centralSupport_eq_self (1 - P), sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  have hQ₀_mem : Q₀ ∈ centralCoreSet M P :=
    ⟨(isCentralStarProjection_iff_mem_subalgebra_center.mp hQ₀).2,
      hQ₀.isStarProjection.isSelfAdjoint,
      (projLe_iff_le hQ₀.isStarProjection hp).mp hQ₀_le_P⟩
  refine (isGreatest_centralCore hp.isSelfAdjoint).unique ⟨hQ₀_mem, fun S ⟨hSc, hSsa, hSP⟩ ↦ ?_⟩
  have hQ₀S : Q₀ * S ≤ Q₀ := by
    have h1 := central_mul_mono hQ₀ hSP
    rwa [hQ₀_le_P.mul_eq] at h1
  have hCS : C * S ≤ 0 := by
    by_contra hnot
    have hCS_cent : C * S ∈ Subalgebra.center ℂ M :=
      mul_mem (isCentralStarProjection_iff_mem_subalgebra_center.mp hC).2 hSc
    have hCS_sa : IsSelfAdjoint (C * S) := by
      rw [IsSelfAdjoint, star_mul, hSsa.star_eq, hC.isStarProjection.isSelfAdjoint.star_eq,
        hC.mul_comm S]
    obtain ⟨ε, hε, E, hE_cent, hE_ne, hE_le_ECS⟩ :=
      exists_pos_central_proj_of_not_nonpos hCS_cent hCS_sa hnot
    have hQ₀E : Q₀ * E = 0 := by
      have hm := central_mul_mono hQ₀ hE_le_ECS
      have hrhs : Q₀ * (E * (C * S)) = 0 := by
        have hQ₀C : Q₀ * C = 0 := by
          dsimp [Q₀]; rw [sub_mul, one_mul, hC.isStarProjection.isIdempotentElem.eq, sub_self]
        calc Q₀ * (E * (C * S)) = E * ((Q₀ * C) * S) := by
              rw [← mul_assoc Q₀ E, ← hQ₀.mul_comm E, mul_assoc E Q₀, mul_assoc Q₀ C S]
          _ = 0 := by rw [hQ₀C, zero_mul, mul_zero]
      rw [mul_smul_comm, hrhs] at hm
      have h0 := le_antisymm hm (ofReal_smul_nonneg hε.le
        (hQ₀.isStarProjection_mul hE_cent.isStarProjection).nonneg)
      exact (ofReal_smul_eq_zero_iff hε).mp h0
    have hEC : StarProjection.ProjLe E C := by
      rw [StarProjection.projLe_iff]
      have h1 : (1 - C) * E = 0 := hQ₀E
      rw [sub_mul, one_mul, sub_eq_zero, ← hC.mul_comm E] at h1
      exact h1.symm
    have hEP : (ε : ℂ) • E ≤ E * P := by
      calc (ε : ℂ) • E ≤ E * (C * S) := hE_le_ECS
        _ = E * S := by rw [← mul_assoc, hEC.mul_eq]
        _ ≤ E * P := central_mul_mono hE_cent hSP
    have hE1P : E * (1 - P) = 0 := by
      have hc := star_left_conjugate_le_conjugate hEP (1 - P)
      have hrhs : star (1 - P) * (E * P) * (1 - P) = 0 := by
        calc star (1 - P) * (E * P) * (1 - P)
            = ((1 - P) * E) * (P * (1 - P)) := by
                rw [hp.one_sub.isSelfAdjoint.star_eq]; simp only [mul_assoc]
          _ = 0 := by rw [mul_sub P 1 P, mul_one, hp.isIdempotentElem.eq, sub_self, mul_zero]
      have hlhs : star (1 - P) * ((ε : ℂ) • E) * (1 - P) = (ε : ℂ) • (E * (1 - P)) := by
        calc star (1 - P) * ((ε : ℂ) • E) * (1 - P)
            = (ε : ℂ) • (((1 - P) * E) * (1 - P)) := by
                rw [hp.one_sub.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc]
          _ = (ε : ℂ) • (E * ((1 - P) * (1 - P))) := by
                rw [hE_cent.mul_comm (1 - P), mul_assoc]
          _ = (ε : ℂ) • (E * (1 - P)) := by rw [hp.one_sub.isIdempotentElem.eq]
      rw [hrhs, hlhs] at hc
      have h0 := le_antisymm hc (ofReal_smul_nonneg hε.le
        (hE_cent.isStarProjection_mul hp.one_sub).nonneg)
      exact (ofReal_smul_eq_zero_iff hε).mp h0
    have hCE_cent : StarProjection.IsCentralStarProjection (C - E) :=
      ⟨hEC.isStarProjection_sub hE_cent.isStarProjection hC.isStarProjection, fun x ↦ by
        rw [mul_sub, sub_mul, hC.mul_comm x, hE_cent.mul_comm x]⟩
    have hCE_fix : (C - E) * (1 - P) = 1 - P := by
      rw [sub_mul, M.mul_centralSupport_eq_self (1 - P), hE1P, sub_zero]
    have hle_back : StarProjection.ProjLe C (C - E) :=
      M.projLe_central_of_mul_eq_self hCE_cent hCE_fix
    have hCE_eq : C * (C - E) = C := hle_back.mul_eq
    rw [mul_sub, hC.isStarProjection.isIdempotentElem.eq,
      hEC.mul_eq_right hE_cent.isStarProjection hC.isStarProjection, sub_eq_self] at hCE_eq
    exact hE_ne hCE_eq
  calc S = (Q₀ + C) * S := by dsimp [Q₀]; rw [sub_add_cancel, one_mul]
    _ = Q₀ * S + C * S := add_mul Q₀ C S
    _ ≤ Q₀ + 0 := add_le_add hQ₀S hCS
    _ = Q₀ := add_zero Q₀

/-- For every `$*$-projection` `P : M`, `M.centralCore P` is a central `$*$-projection`. -/
theorem isCentralStarProjection_centralCore {P : M} (hp : IsStarProjection P) :
    StarProjection.IsCentralStarProjection (centralCore M P) := by
  rw [centralCore_eq_one_sub_centralSupport hp]
  have hC := M.isCentralStarProjection_centralSupport (1 - P)
  exact ⟨hC.isStarProjection.one_sub, fun x ↦ by
    rw [mul_sub, sub_mul, mul_one, one_mul, hC.mul_comm x]⟩

/-- For every `$*$-projection` `P : M`, `M.centralCore P` is the greatest central `$*$-projection`
below `P`. -/
theorem isGreatest_centralProj_centralCore {P : M} (hp : IsStarProjection P) :
    IsGreatest {Q : M | StarProjection.IsCentralStarProjection Q ∧ StarProjection.ProjLe Q P}
      (centralCore M P) := by
  have hcore_cent := isCentralStarProjection_centralCore hp
  refine ⟨⟨hcore_cent, (projLe_iff_le hcore_cent.isStarProjection hp).mpr
    (centralCore_le hp.isSelfAdjoint)⟩, ?_⟩
  rintro Q ⟨hQc, hQP⟩
  exact le_centralCore hp.isSelfAdjoint
    (isCentralStarProjection_iff_mem_subalgebra_center.mp hQc).2
    hQc.isStarProjection.isSelfAdjoint
    ((projLe_iff_le hQc.isStarProjection hp).mp hQP)

end CentralCoreAPI

/-- A projection `P : M` is **core-free** if `P` is a `$*$-projection` and `M.centralCore P = 0`. -/
def IsCoreFreeProjection (M : VonNeumannAlgebra H) (P : M) : Prop :=
  IsStarProjection P ∧ centralCore M P = 0

/-- Definitional unfolding of `VonNeumannAlgebra.IsCoreFreeProjection`. -/
theorem isCoreFreeProjection_def (M : VonNeumannAlgebra H) (P : M) :
    IsCoreFreeProjection M P = (IsStarProjection P ∧ centralCore M P = 0) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.IsCoreFreeProjection`. -/
@[simp, grind =]
theorem isCoreFreeProjection_iff {M : VonNeumannAlgebra H} {P : M} :
    IsCoreFreeProjection M P ↔ IsStarProjection P ∧ centralCore M P = 0 := Iff.rfl

/-- Every core-free projection is a `$*$-projection`. -/
theorem IsCoreFreeProjection.isStarProjection {M : VonNeumannAlgebra H} {P : M}
    (h : IsCoreFreeProjection M P) : IsStarProjection P := h.1

/-- Every core-free projection has vanishing central core. -/
theorem IsCoreFreeProjection.centralCore_eq_zero {M : VonNeumannAlgebra H} {P : M}
    (h : IsCoreFreeProjection M P) : centralCore M P = 0 := h.2

/-- A `$*$-projection` `P : M` is core-free if and only if `M.centralSupport (1 - P) = 1`. -/
theorem isCoreFreeProjection_iff_centralSupport_one_sub_eq_one {M : VonNeumannAlgebra H} {P : M}
    (hp : IsStarProjection P) :
    IsCoreFreeProjection M P ↔ M.centralSupport (1 - P) = 1 := by
  rw [isCoreFreeProjection_iff, and_iff_right hp, centralCore_eq_one_sub_centralSupport hp,
    sub_eq_zero, eq_comm]

/-- If `P : M` is a `$*$-projection` with central carrier `1`, then `1 - P` is a core-free
projection. -/
theorem isCoreFreeProjection_one_sub_of_centralSupport_eq_one {M : VonNeumannAlgebra H} {P : M}
    (hp : IsStarProjection P) (hc : M.centralSupport P = 1) :
    IsCoreFreeProjection M (1 - P) := by
  rw [isCoreFreeProjection_iff_centralSupport_one_sub_eq_one hp.one_sub, sub_sub_cancel]
  exact hc

end CentralCore

/-! ### Section 3: No Central Summands of Type $\mathrm{I}_1$, Trisection, and Commutator Ideals -/

section TypeI1AndTrisection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra `M` has **no central summands of type $\mathrm{I}_1$** if every
central abelian `$*$-projection` in `M` is `0`. -/
def HasNoTypeI1Summand (M : VonNeumannAlgebra H) : Prop :=
  ∀ z : M, StarProjection.IsCentralStarProjection z → StarProjection.IsAbelianProjection z → z = 0

/-- Definitional unfolding of `VonNeumannAlgebra.HasNoTypeI1Summand`. -/
theorem hasNoTypeI1Summand_def (M : VonNeumannAlgebra H) :
    HasNoTypeI1Summand M =
      (∀ z : M, StarProjection.IsCentralStarProjection z →
        StarProjection.IsAbelianProjection z → z = 0) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.HasNoTypeI1Summand`. -/
@[grind =]
theorem hasNoTypeI1Summand_iff {M : VonNeumannAlgebra H} :
    HasNoTypeI1Summand M ↔
      ∀ z : M, StarProjection.IsCentralStarProjection z →
        StarProjection.IsAbelianProjection z → z = 0 := Iff.rfl

/-- `M.HasNoTypeI1Summand` holds if and only if `M` contains no nonzero central abelian
`$*$-projection`. -/
theorem hasNoTypeI1Summand_iff_not_exists {M : VonNeumannAlgebra H} :
    HasNoTypeI1Summand M ↔
      ¬ ∃ z : M, z ≠ 0 ∧ StarProjection.IsCentralStarProjection z ∧
        StarProjection.IsAbelianProjection z := by
  rw [hasNoTypeI1Summand_iff]
  push Not
  exact ⟨fun h z hne hzc hza ↦ hne (h z hzc hza),
    fun h z hzc hza ↦ by by_contra hne; exact h z hne hzc hza⟩

section TrisectionHelpers

private lemma comm_of_forall_isStarProjection_central {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N : VonNeumannAlgebra K}
    (h : ∀ q : N, IsStarProjection q → ∀ b : N, b * q = q * b) (a b : N) :
    a * b = b * a := by
  have hpos : ∀ x : N, 0 ≤ x → b * x = x * b := fun x hx ↦ by
    let C : ℝ := ‖x‖ + 1
    have hC : 0 < C := by positivity
    have hle : x ≤ (C : ℂ) • (1 : N) := by
      have h1 : x ≤ (‖x‖ : ℂ) • (1 : N) := by
        rw [← algebraMap_real_eq_ofReal_smul_one]
        exact hx.isSelfAdjoint.le_algebraMap_norm_self
      have hdiff : 0 ≤ (C : ℂ) • (1 : N) - (‖x‖ : ℂ) • (1 : N) := by
        change 0 ≤ ((‖x‖ + 1 : ℝ) : ℂ) • (1 : N) - (‖x‖ : ℂ) • (1 : N)
        rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, add_sub_cancel_left]
        exact zero_le_one
      exact h1.trans (sub_nonneg.mp hdiff)
    have hnorm_le : ∀ n : ℕ, ‖b * x - x * b‖ ≤ 2 * ‖b‖ * (C / (n + 1 : ℕ)) := fun n ↦ by
      obtain ⟨h_lo, h_hi⟩ := spectral_sandwich hx hC hle (Nat.succ_pos n)
      let p : ℕ → N := fun k ↦ spectralProjGt x hx ((k : ℝ) * C / (n + 1 : ℕ))
      let s_lo : N := ((C / (n + 1 : ℕ) : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 (n + 1), p k
      let s_hi : N := ((C / (n + 1 : ℕ) : ℝ) : ℂ) • ∑ k ∈ Finset.range (n + 1), p k
      have hcomm_slo : b * s_lo = s_lo * b := by
        dsimp [s_lo]
        rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ h (p k) (isStarProjection_spectralProjGt _ _ _) b
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0not : (0 : ℕ) ∉ Finset.Ico 1 (n + 1) := by simp
      have hdiff_s : s_hi - s_lo = ((C / (n + 1 : ℕ) : ℝ) : ℂ) • p 0 := by
        dsimp [s_hi, s_lo]
        rw [hrange, Finset.sum_insert h0not, smul_add, add_sub_cancel_right]
      have hp0_le : p 0 ≤ 1 :=
        sub_nonneg.mp (isStarProjection_spectralProjGt x hx _).one_sub.nonneg
      have hx_diff : x - s_lo ≤ ((C / (n + 1 : ℕ) : ℝ) : ℂ) • (1 : N) := by
        calc x - s_lo ≤ s_hi - s_lo := sub_le_sub_right h_hi s_lo
          _ = ((C / (n + 1 : ℕ) : ℝ) : ℂ) • p 0 := hdiff_s
          _ ≤ ((C / (n + 1 : ℕ) : ℝ) : ℂ) • (1 : N) := by
              rw [← sub_nonneg, ← smul_sub]
              exact ofReal_smul_nonneg (by positivity) (sub_nonneg.mpr hp0_le)
      rw [← algebraMap_real_eq_ofReal_smul_one] at hx_diff
      have hnorm_x : ‖x - s_lo‖ ≤ C / (n + 1 : ℕ) :=
        (CStarAlgebra.norm_le_iff_le_algebraMap (x - s_lo) (by positivity)
          (sub_nonneg.mpr h_lo)).mpr hx_diff
      have hrew : b * x - x * b = b * (x - s_lo) - (x - s_lo) * b := by
        rw [mul_sub, sub_mul, hcomm_slo]; abel
      rw [hrew]
      calc ‖b * (x - s_lo) - (x - s_lo) * b‖
          ≤ ‖b * (x - s_lo)‖ + ‖(x - s_lo) * b‖ := norm_sub_le _ _
        _ ≤ ‖b‖ * ‖x - s_lo‖ + ‖x - s_lo‖ * ‖b‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖b‖ * ‖x - s_lo‖ := by ring
        _ ≤ 2 * ‖b‖ * (C / (n + 1 : ℕ)) := by gcongr
    have htend : Tendsto (fun n : ℕ ↦ 2 * ‖b‖ * (C / (n + 1 : ℕ))) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ 2 * ‖b‖ * (C / (n + 1 : ℕ))) =
          fun n : ℕ ↦ (2 * ‖b‖ * C) * (1 / ((n : ℝ) + 1)) := by
        ext n; push_cast; ring
      rw [h1, ← mul_zero (2 * ‖b‖ * C)]
      exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : ‖b * x - x * b‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hnorm_le)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hsa : ∀ s : N, IsSelfAdjoint s → b * s = s * b := fun s hs ↦ by
    let c : ℝ := ‖s‖
    have hX : 0 ≤ s + (c : ℂ) • (1 : N) := by
      have h1 := hs.neg_algebraMap_norm_le_self
      rw [algebraMap_real_eq_ofReal_smul_one] at h1
      exact neg_le_iff_add_nonneg.mp h1
    have hc := hpos (s + (c : ℂ) • (1 : N)) hX
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at hc
    exact add_right_cancel hc
  let re_a : N := (2⁻¹ : ℂ) • (a + star a)
  let im_a : N := ((2⁻¹ : ℂ) * Complex.I) • (star a - a)
  have hre_sa : IsSelfAdjoint re_a :=
    (by simp [IsSelfAdjoint] : IsSelfAdjoint (2⁻¹ : ℂ)).smul (.add_star_self a)
  have him_sa : IsSelfAdjoint im_a := by
    have hsc : star ((2⁻¹ : ℂ) * Complex.I) = -((2⁻¹ : ℂ) * Complex.I) := by
      simp
    rw [IsSelfAdjoint, star_smul, hsc, star_sub, star_star, neg_smul, ← smul_neg, neg_sub]
  have ha_eq : a = re_a + Complex.I • im_a := by
    dsimp [re_a, im_a]
    rw [smul_smul, ← mul_assoc, mul_comm Complex.I (2⁻¹ : ℂ), mul_assoc, Complex.I_mul_I,
      mul_neg_one, neg_smul, ← smul_neg, neg_sub, ← smul_add]
    have hsum : a + star a + (a - star a) = (2 : ℂ) • a := by rw [two_smul]; abel
    rw [hsum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  calc a * b = (re_a + Complex.I • im_a) * b := by rw [ha_eq]
    _ = re_a * b + Complex.I • (im_a * b) := by rw [add_mul, smul_mul_assoc Complex.I im_a b]
    _ = b * re_a + Complex.I • (b * im_a) := by
        rw [(hsa re_a hre_sa).symm, (hsa im_a him_sa).symm]
    _ = b * (re_a + Complex.I • im_a) := by rw [mul_add, mul_smul_comm Complex.I b im_a]
    _ = b * a := by rw [← ha_eq]

private lemma exists_partialIsometry_of_mul_ne_zero {M : VonNeumannAlgebra H} {p qM rM aM : M}
    (hqM : IsStarProjection qM) (hrM : IsStarProjection rM)
    (hqM_le : StarProjection.ProjLe qM p) (hrM_le : StarProjection.ProjLe rM p)
    (hrq0 : rM * qM = 0) (hT_ne : qM * aM * rM ≠ 0) :
    ∃ u : M, u ≠ 0 ∧ IsPartialIsometry u ∧
      StarProjection.ProjLe (star u * u) p ∧ StarProjection.ProjLe (u * star u) p ∧
      (star u * u) * (u * star u) = 0 := by
  let T : M := qM * aM * rM
  let u : M := ⟨T.1.polarFactor, M.polarFactor_mem T.2⟩
  have hu_src_eq : (star u * u).1 = T.1.kerᗮ.starProjection := by
    change star T.1.polarFactor * T.1.polarFactor = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      T.1.adjoint_polarFactor_comp_polarFactor]
  have hu_rng_eq : (u * star u).1 = T.1.range.topologicalClosure.starProjection := by
    change T.1.polarFactor * star T.1.polarFactor = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      T.1.polarFactor_comp_adjoint_polarFactor]
  have hu_pi : IsPartialIsometry u :=
    isPartialIsometry_of_isStarProjection_star_mul_self
      (coe_isStarProjection_iff'.mp (hu_src_eq ▸ isStarProjection_starProjection))
  have hu_ne : u ≠ 0 := fun hu0 ↦ hT_ne <| Subtype.ext <| by
    have hu0' : T.1.polarFactor = 0 := congrArg Subtype.val hu0
    rw [T.1.polarFactor_comp_modulus.symm, hu0']; simp
  have hu_src : StarProjection.ProjLe (star u * u) rM := by
    rw [StarProjection.projLe_iff]; apply Subtype.ext
    rw [MulMemClass.coe_mul, hu_src_eq,
      ← starProjection_cornerSubspace_eq (coe_isStarProjection_iff'.mpr hrM)]
    refine T.1.kerᗮ.starProjection_comp_starProjection_of_le ?_
    have horth := Submodule.orthogonal_le (show (cornerSubspace rM.1)ᗮ ≤ T.1.ker from
      fun x hx ↦ by
        have hrMx : rM.1 x = 0 := by
          rw [← starProjection_cornerSubspace_eq (coe_isStarProjection_iff'.mpr hrM)]
          exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
            (cornerSubspace rM.1).zero_mem fun y hy ↦ by
              rw [sub_zero]; exact (Submodule.mem_orthogonal' _ _).mp hx y hy
        change (qM.1 * aM.1) (rM.1 x) = 0; rw [hrMx, map_zero])
    rwa [Submodule.orthogonal_orthogonal_eq_closure,
      (isClosed_cornerSubspace rM.1).submodule_topologicalClosure_eq] at horth
  have hu_rng : StarProjection.ProjLe (u * star u) qM := by
    rw [StarProjection.projLe_iff]; apply Subtype.ext
    rw [MulMemClass.coe_mul, hu_rng_eq,
      ← starProjection_cornerSubspace_eq (coe_isStarProjection_iff'.mpr hqM)]
    refine T.1.range.topologicalClosure.starProjection_comp_starProjection_of_le
      (closure_minimal ?_ (isClosed_cornerSubspace qM.1))
    rintro _ ⟨x, rfl⟩; change T.1 x ∈ cornerSubspace qM.1; rw [mem_cornerSubspace_iff]
    change (qM.1 * (qM.1 * aM.1 * rM.1)) x = (qM.1 * aM.1 * rM.1) x
    rw [← mul_assoc, ← mul_assoc, (coe_isStarProjection_iff'.mpr hqM).isIdempotentElem.eq]
  refine ⟨u, hu_ne, hu_pi, hu_src.trans hrM_le, hu_rng.trans hqM_le, ?_⟩
  calc (star u * u) * (u * star u)
      = ((star u * u) * rM) * (qM * (u * star u)) := by
          rw [hu_src.mul_eq, hu_rng.mul_eq_right hu_pi.isStarProjection_mul_star_self hqM]
    _ = (star u * u) * (rM * qM) * (u * star u) := by simp only [mul_assoc]
    _ = 0 := by rw [hrq0, mul_zero, zero_mul]

private lemma exists_off_diag_of_not_comm {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N' : VonNeumannAlgebra K}
    (hnot_comm : ¬ ∀ a b : N', a * b = b * a) :
    ∃ q' r' c' : N', IsStarProjection q' ∧ IsStarProjection r' ∧
      r' * q' = 0 ∧ q' * c' * r' ≠ 0 := by
  have hnot_proj_cent : ¬ ∀ q : N', IsStarProjection q → ∀ b : N', b * q = q * b :=
    fun hpc ↦ hnot_comm (comm_of_forall_isStarProjection_central hpc)
  push Not at hnot_proj_cent
  obtain ⟨q', hq', b', hb'⟩ := hnot_proj_cent
  have hex_off : ∃ c' : N', q' * c' * (1 - q') ≠ 0 := by
    by_cases h1 : q' * b' * (1 - q') ≠ 0
    · exact ⟨b', h1⟩
    · push Not at h1
      refine ⟨star b', fun h2 ↦ hb' ?_⟩
      have h2' : (1 - q') * b' * q' = 0 := by
        have hs := congrArg star h2
        simpa [star_mul, hq'.isSelfAdjoint.star_eq, hq'.one_sub.isSelfAdjoint.star_eq,
          mul_assoc] using hs
      have hqb : q' * b' = q' * b' * q' := by
        have hs : q' * b' - q' * b' * q' = 0 := by simpa [mul_sub, mul_one] using h1
        exact sub_eq_zero.mp hs
      have hbq : b' * q' = q' * b' * q' := by
        have hs : b' * q' - q' * b' * q' = 0 := by simpa [sub_mul, one_mul] using h2'
        exact sub_eq_zero.mp hs
      exact hbq.trans hqb.symm
  obtain ⟨c', hc'⟩ := hex_off
  refine ⟨q', 1 - q', c', hq', hq'.one_sub, ?_, hc'⟩
  rw [sub_mul, one_mul, hq'.isIdempotentElem.eq, sub_self]

private lemma exists_orthog_partialIsometry_of_not_abelian {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (hnot : ¬ StarProjection.IsAbelianProjection p) :
    ∃ u : M, u ≠ 0 ∧ IsPartialIsometry u ∧
      StarProjection.ProjLe (star u * u) p ∧ StarProjection.ProjLe (u * star u) p ∧
      (star u * u) * (u * star u) = 0 := by
  have hp' : IsStarProjection (p : H →L[ℂ] H) := coe_isStarProjection_iff'.mpr hp
  let ι := cornerEmbed M p.2 hp'
  have hι_inj : Function.Injective ι := cornerEmbed_injective M p.2 hp'
  have hnot_comm : ¬ ∀ a b : cornerVonNeumannAlgebra M p.2 hp', a * b = b * a :=
    fun hcomm ↦ hnot ⟨hp, fun x y ↦ by
      let cx : cornerVonNeumannAlgebra M p.2 hp' :=
        ⟨compressOp p.1 x.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp' x.2⟩
      let cy : cornerVonNeumannAlgebra M p.2 hp' :=
        ⟨compressOp p.1 y.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp' y.2⟩
      have hx_eq : ι cx = p * x * p := Subtype.ext (liftCornerOp_compressOp hp' x.1)
      have hy_eq : ι cy = p * y * p := Subtype.ext (liftCornerOp_compressOp hp' y.1)
      rw [← hx_eq, ← hy_eq, ← map_mul, ← map_mul, hcomm cx cy]⟩
  obtain ⟨q', r', c', hq', hr', hrq', hc'⟩ := exists_off_diag_of_not_comm hnot_comm
  have hqM_le : StarProjection.ProjLe (ι q') p := Subtype.ext (mul_liftCornerOp_eq hp' q'.1).2
  have hrM_le : StarProjection.ProjLe (ι r') p := Subtype.ext (mul_liftCornerOp_eq hp' r'.1).2
  have hrq0 : ι r' * ι q' = 0 := by rw [← map_mul, hrq', map_zero]
  have hT_ne : ι q' * ι c' * ι r' ≠ 0 := by
    rw [← map_mul, ← map_mul]
    exact fun h0 ↦ hc' (hι_inj (h0.trans (map_zero ι).symm))
  exact exists_partialIsometry_of_mul_ne_zero (hq'.map ι) (hr'.map ι) hqM_le hrM_le hrq0 hT_ne

private lemma mul_zero_of_projLe_of_mul_zero {M : VonNeumannAlgebra H} {a b p q : M}
    (hb : IsStarProjection b) (hq : IsStarProjection q)
    (hap : StarProjection.ProjLe a p) (hbq : StarProjection.ProjLe b q) (hpq : p * q = 0) :
    a * b = 0 := by
  calc a * b = (a * p) * (q * b) := by rw [hap.mul_eq, hbq.mul_eq_right hb hq]
    _ = a * (p * q) * b := by simp only [mul_assoc]
    _ = 0 := by rw [hpq, mul_zero, zero_mul]

private lemma murrayVonNeumannSubequiv_of_abelian_remainder {M : VonNeumannAlgebra H}
    (hM : HasNoTypeI1Summand M) {E F₁ F₂ : M} (hE : IsStarProjection E)
    (hF₂_ab : StarProjection.IsAbelianProjection F₂) (hsum1 : E + F₁ + F₂ = 1)
    (hEF₁_eq : StarProjection.MurrayVonNeumannEquiv E F₁) :
    StarProjection.MurrayVonNeumannSubequiv F₂ E := by
  have hF₂ : IsStarProjection F₂ := hF₂_ab.isStarProjection
  obtain ⟨Z, hZ, hZF₂_sub, h1ZE_sub⟩ := generalized_projection_comparison M hF₂ hE
  have h1Z : StarProjection.IsCentralStarProjection (1 - Z) :=
    ⟨hZ.isStarProjection.one_sub, fun x ↦ by
      rw [mul_sub, sub_mul, mul_one, one_mul, hZ.mul_comm x]⟩
  let c1ZE : M := M.centralSupport ((1 - Z) * E)
  have hc1ZE_cent : StarProjection.IsCentralStarProjection c1ZE :=
    M.isCentralStarProjection_centralSupport ((1 - Z) * E)
  have hc1ZE_le : StarProjection.ProjLe c1ZE (1 - Z) := by
    dsimp [c1ZE]
    rw [M.centralSupport_mul_central h1Z, StarProjection.projLe_iff, mul_assoc,
      h1Z.mul_comm (M.centralSupport E), ← mul_assoc, h1Z.isStarProjection.isIdempotentElem.eq]
  let W₀ : M := (1 - Z) - c1ZE
  have hW₀_cent : StarProjection.IsCentralStarProjection W₀ :=
    ⟨hc1ZE_le.isStarProjection_sub hc1ZE_cent.isStarProjection h1Z.isStarProjection, fun x ↦ by
      dsimp [W₀]; rw [mul_sub, sub_mul, h1Z.mul_comm x, hc1ZE_cent.mul_comm x]⟩
  have hW₀E : W₀ * E = 0 := by
    have hW₀1Z : W₀ = W₀ * (1 - Z) := by
      dsimp [W₀]; rw [sub_mul, h1Z.isStarProjection.isIdempotentElem.eq, hc1ZE_le.mul_eq]
    rw [hW₀1Z, mul_assoc]
    dsimp [W₀]
    rw [sub_mul, ← mul_assoc (1 - Z) (1 - Z) E, h1Z.isStarProjection.isIdempotentElem.eq,
      M.mul_centralSupport_eq_self ((1 - Z) * E), sub_self]
  have hW₀F₁ : W₀ * F₁ = 0 :=
    hW₀_cent.cstar_mul_eq_zero_of_murrayVonNeumannEquiv hEF₁_eq hW₀E
  have hW₀_le_F₂ : StarProjection.ProjLe W₀ F₂ := by
    rw [StarProjection.projLe_iff]
    have h1 := congrArg (W₀ * ·) hsum1
    rw [mul_one, mul_add, mul_add, hW₀E, hW₀F₁, add_zero, zero_add] at h1
    exact h1
  have hW₀_zero : W₀ = 0 :=
    hM W₀ hW₀_cent (isAbelianProjection_of_projLe hF₂_ab hW₀_cent.isStarProjection hW₀_le_F₂)
  have hc1ZE_eq : c1ZE = 1 - Z := (sub_eq_zero.mp hW₀_zero).symm
  have h1ZF₂_ab : StarProjection.IsAbelianProjection ((1 - Z) * F₂) :=
    isAbelianProjection_of_projLe hF₂_ab (h1Z.isStarProjection_mul hF₂) (by
      rw [StarProjection.projLe_iff, mul_assoc, hF₂.isIdempotentElem.eq])
  have h1ZE_ab : StarProjection.IsAbelianProjection ((1 - Z) * E) :=
    isAbelianProjection_of_murrayVonNeumannSubequiv h1ZF₂_ab (h1Z.isStarProjection_mul hE)
      h1ZE_sub
  have hcs_le : StarProjection.ProjLe (M.centralSupport ((1 - Z) * F₂))
      (M.centralSupport ((1 - Z) * E)) := by
    change StarProjection.ProjLe _ c1ZE
    rw [hc1ZE_eq, M.centralSupport_mul_central h1Z, StarProjection.projLe_iff, mul_assoc,
      h1Z.mul_comm (M.centralSupport F₂), ← mul_assoc, h1Z.isStarProjection.isIdempotentElem.eq]
  have h1ZF₂_eq := M.murrayVonNeumannEquiv_of_abelian_centralSupport h1ZE_ab h1ZF₂_ab hcs_le
  have h1ZF₂_sub : StarProjection.MurrayVonNeumannSubequiv ((1 - Z) * F₂) ((1 - Z) * E) :=
    ⟨M.centralSupport ((1 - Z) * F₂) * ((1 - Z) * E),
      (M.isCentralStarProjection_centralSupport _).isStarProjection_mul
        (h1Z.isStarProjection_mul hE),
      by rw [StarProjection.projLe_iff, mul_assoc,
           (h1Z.isStarProjection_mul hE).isIdempotentElem.eq],
      h1ZF₂_eq⟩
  have hZ1Z : Z * (1 - Z) = 0 := by
    rw [mul_sub, mul_one, hZ.isStarProjection.isIdempotentElem.eq, sub_self]
  have horth_F₂ : (Z * F₂) * ((1 - Z) * F₂) = 0 := by
    calc (Z * F₂) * ((1 - Z) * F₂)
        = Z * (F₂ * (1 - Z)) * F₂ := by simp only [mul_assoc]
      _ = (Z * (1 - Z)) * (F₂ * F₂) := by rw [h1Z.mul_comm F₂]; simp only [mul_assoc]
      _ = 0 := by rw [hZ1Z, zero_mul]
  have horth_E : (Z * E) * ((1 - Z) * E) = 0 := by
    calc (Z * E) * ((1 - Z) * E)
        = Z * (E * (1 - Z)) * E := by simp only [mul_assoc]
      _ = (Z * (1 - Z)) * (E * E) := by rw [h1Z.mul_comm E]; simp only [mul_assoc]
      _ = 0 := by rw [hZ1Z, zero_mul]
  have hadd := hZF₂_sub.add (hZ.isStarProjection_mul hF₂) (h1Z.isStarProjection_mul hF₂)
    (hZ.isStarProjection_mul hE) (h1Z.isStarProjection_mul hE) horth_F₂ horth_E h1ZF₂_sub
  have hs1 : Z * F₂ + (1 - Z) * F₂ = F₂ := by rw [← add_mul, add_sub_cancel, one_mul]
  have hs2 : Z * E + (1 - Z) * E = E := by rw [← add_mul, add_sub_cancel, one_mul]
  rwa [hs1, hs2] at hadd

end TrisectionHelpers

/-- **Projection trisection in von Neumann algebras without Type $\mathrm{I}_1$ summands**: if
`M.HasNoTypeI1Summand`, there exist pairwise orthogonal `$*$-projections` `E, F₁, F₂ : M` with
`E + F₁ + F₂ = 1`, `E ~ F₁`, and `F₂ ≾ E`. -/
theorem exists_trisection_of_hasNoTypeI1Summand {M : VonNeumannAlgebra H}
    (hM : HasNoTypeI1Summand M) :
    ∃ E F₁ F₂ : M, IsStarProjection E ∧ IsStarProjection F₁ ∧ IsStarProjection F₂ ∧
      E * F₁ = 0 ∧ E * F₂ = 0 ∧ F₁ * F₂ = 0 ∧ E + F₁ + F₂ = 1 ∧
      StarProjection.MurrayVonNeumannEquiv E F₁ ∧
      StarProjection.MurrayVonNeumannSubequiv F₂ E := by
  let P : Set (Set M) := {S |
    (∀ v ∈ S, v ≠ 0 ∧ IsPartialIsometry v ∧ (star v * v) * (v * star v) = 0) ∧
    S.Pairwise fun v w ↦ (star v * v + v * star v) * (star w * w + w * star w) = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v hvT,
      fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hv) hw hne) (fun h ↦ (hc hT₁).2 hv (h hw) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hpiS : ∀ v ∈ S, IsPartialIsometry v := fun v hv ↦ (hSP.1 v hv).2.1
  have hsum_proj : ∀ v ∈ S, IsStarProjection (star v * v + v * star v) := fun v hv ↦
    (hpiS v hv).isStarProjection_star_mul_self.add (hpiS v hv).isStarProjection_mul_star_self
      (hSP.1 v hv).2.2
  have hsrc_le_sum : ∀ v ∈ S, StarProjection.ProjLe (star v * v) (star v * v + v * star v) :=
    fun v hv ↦ by
      rw [StarProjection.projLe_iff, mul_add,
        (hpiS v hv).isStarProjection_star_mul_self.isIdempotentElem.eq, (hSP.1 v hv).2.2, add_zero]
  have hrng_le_sum : ∀ v ∈ S, StarProjection.ProjLe (v * star v) (star v * v + v * star v) :=
    fun v hv ↦ by
      rw [StarProjection.projLe_iff, mul_add,
        StarProjection.mul_eq_zero_symm_of_isStarProjection
          (hpiS v hv).isStarProjection_star_mul_self (hpiS v hv).isStarProjection_mul_star_self
          (hSP.1 v hv).2.2,
        (hpiS v hv).isStarProjection_mul_star_self.isIdempotentElem.eq, zero_add]
  have horthS : S.Pairwise fun v w ↦
      (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0 :=
    fun v hv w hw hne ↦
      ⟨mul_zero_of_projLe_of_mul_zero (hpiS w hw).isStarProjection_star_mul_self (hsum_proj w hw)
          (hsrc_le_sum v hv) (hsrc_le_sum w hw) (hSP.2 hv hw hne),
       mul_zero_of_projLe_of_mul_zero (hpiS w hw).isStarProjection_mul_star_self (hsum_proj w hw)
          (hrng_le_sum v hv) (hrng_le_sum w hw) (hSP.2 hv hw hne)⟩
  let W : M := sotSumPartialIsometry hpiS horthS
  obtain ⟨hW_pi, -, -, -, -, -, hE_sup, hF₁_sup⟩ := sotSumPartialIsometry_spec hpiS horthS
  let E : M := star W * W
  let F₁ : M := W * star W
  have hE : IsStarProjection E := hW_pi.isStarProjection_star_mul_self
  have hF₁ : IsStarProjection F₁ := hW_pi.isStarProjection_mul_star_self
  have hEF₁_eq : StarProjection.MurrayVonNeumannEquiv E F₁ := ⟨W, rfl, rfl⟩
  have hcross_vw : ∀ (v w : S), (star v.1 * v.1) * (w.1 * star w.1) = 0 := fun v w ↦ by
    by_cases hvw : v.1 = w.1
    · rw [hvw]; exact (hSP.1 w.1 w.2).2.2
    · exact mul_zero_of_projLe_of_mul_zero (hpiS w.1 w.2).isStarProjection_mul_star_self
        (hsum_proj w.1 w.2) (hsrc_le_sum v.1 v.2) (hrng_le_sum w.1 w.2) (hSP.2 v.2 w.2 hvw)
  have hEF₁ : E * F₁ = 0 := by
    have hEw : ∀ w : S, (w.1 * star w.1) * E = 0 := fun w ↦ by
      refine StarProjection.mul_eq_zero_symm_of_isStarProjection hE
        (hpiS w.1 w.2).isStarProjection_mul_star_self ?_
      dsimp [E, W]; rw [hE_sup]
      exact projSupFamily_mul_eq_zero (fun v : S ↦ (hpiS v.1 v.2).isStarProjection_star_mul_self)
        (hpiS w.1 w.2).isStarProjection_mul_star_self (fun v ↦ hcross_vw v w)
    refine StarProjection.mul_eq_zero_symm_of_isStarProjection hF₁ hE ?_
    dsimp [F₁, W]; rw [hF₁_sup]
    exact projSupFamily_mul_eq_zero (fun w : S ↦ (hpiS w.1 w.2).isStarProjection_mul_star_self) hE
      hEw
  have hEF₁_proj : IsStarProjection (E + F₁) := hE.add hF₁ hEF₁
  let F₂ : M := 1 - (E + F₁)
  have hF₂ : IsStarProjection F₂ := hEF₁_proj.one_sub
  have hEF₂ : E * F₂ = 0 := by
    dsimp [F₂]; rw [mul_sub, mul_one, mul_add, hE.isIdempotentElem.eq, hEF₁, add_zero, sub_self]
  have hF₁F₂ : F₁ * F₂ = 0 := by
    dsimp [F₂]
    rw [mul_sub, mul_one, mul_add,
      StarProjection.mul_eq_zero_symm_of_isStarProjection hE hF₁ hEF₁,
      hF₁.isIdempotentElem.eq, zero_add, sub_self]
  have hsum1 : E + F₁ + F₂ = 1 := add_sub_cancel (E + F₁) 1
  have hF₂_ab : StarProjection.IsAbelianProjection F₂ := by
    by_contra hnot_ab
    obtain ⟨u, hu_ne, hu_pi, hu_src, hu_rng, hu_orth⟩ :=
      exists_orthog_partialIsometry_of_not_abelian hF₂ hnot_ab
    have hu_sum_le : StarProjection.ProjLe (star u * u + u * star u) F₂ := by
      rw [StarProjection.projLe_iff, add_mul, hu_src.mul_eq, hu_rng.mul_eq]
    have hv_sum_le : ∀ v : S,
        StarProjection.ProjLe (star v.1 * v.1 + v.1 * star v.1) (E + F₁) := fun v ↦ by
      have h1 : StarProjection.ProjLe (star v.1 * v.1) E := by
        dsimp [E, W]; rw [hE_sup]
        exact projLe_projSupFamily (fun w : S ↦ star w.1 * w.1)
          (fun w ↦ (hpiS w.1 w.2).isStarProjection_star_mul_self) v
      have h2 : StarProjection.ProjLe (v.1 * star v.1) F₁ := by
        dsimp [F₁, W]; rw [hF₁_sup]
        exact projLe_projSupFamily (fun w : S ↦ w.1 * star w.1)
          (fun w ↦ (hpiS w.1 w.2).isStarProjection_mul_star_self) v
      rw [StarProjection.projLe_iff, add_mul, mul_add, mul_add, h1.mul_eq, h2.mul_eq]
      have hc1 : (star v.1 * v.1) * F₁ = 0 := by rw [← h1.mul_eq, mul_assoc, hEF₁, mul_zero]
      have hc2 : (v.1 * star v.1) * E = 0 := by
        rw [← h2.mul_eq, mul_assoc,
          StarProjection.mul_eq_zero_symm_of_isStarProjection hE hF₁ hEF₁, mul_zero]
      rw [hc1, hc2, add_zero, zero_add]
    have hF₂_orth_EF₁ : F₂ * (E + F₁) = 0 := by
      dsimp [F₂]; rw [sub_mul, one_mul, hEF₁_proj.isIdempotentElem.eq, sub_self]
    have horth_uS : ∀ v : S,
        (star u * u + u * star u) * (star v.1 * v.1 + v.1 * star v.1) = 0 := fun v ↦
      mul_zero_of_projLe_of_mul_zero (hsum_proj v.1 v.2) hEF₁_proj hu_sum_le (hv_sum_le v)
        hF₂_orth_EF₁
    have hu_sum_proj : IsStarProjection (star u * u + u * star u) :=
      hu_pi.isStarProjection_star_mul_self.add hu_pi.isStarProjection_mul_star_self hu_orth
    have hu_not_mem : u ∉ S := fun huS ↦ by
      have h0 := horth_uS ⟨u, huS⟩
      rw [hu_sum_proj.isIdempotentElem.eq] at h0
      have hsrc0 : star u * u = 0 := by
        have hle : StarProjection.ProjLe (star u * u) (star u * u + u * star u) := by
          rw [StarProjection.projLe_iff, mul_add,
            hu_pi.isStarProjection_star_mul_self.isIdempotentElem.eq, hu_orth, add_zero]
        rw [← hle.mul_eq, h0, mul_zero]
      exact hu_ne (star_mul_self_eq_zero.mp hsrc0)
    have hinsP : insert u S ∈ P := ⟨by
      rintro v (rfl | hvS)
      · exact ⟨hu_ne, hu_pi, hu_orth⟩
      · exact hSP.1 v hvS, by
      rintro v (rfl | hv) w (rfl | hw) hne
      · exact absurd rfl hne
      · exact horth_uS ⟨w, hw⟩
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection hu_sum_proj (hsum_proj v hv)
          (horth_uS ⟨v, hv⟩)
      · exact hSP.2 hv hw hne⟩
    exact hu_not_mem (hSmax hinsP (Set.subset_insert u S) (Set.mem_insert u S))
  exact ⟨E, F₁, F₂, hE, hF₁, hF₂, hEF₁, hEF₂, hF₁F₂, hsum1, hEF₁_eq,
    murrayVonNeumannSubequiv_of_abelian_remainder hM hE hF₂_ab hsum1 hEF₁_eq⟩

/-- If `M.HasNoTypeI1Summand`, every central `$*$-projection` `Z : M` is the central carrier of a
core-free projection `P : M`. -/
theorem exists_isCoreFreeProjection_centralSupport_eq' {M : VonNeumannAlgebra H}
    (hM : HasNoTypeI1Summand M) {Z : M} (hZ : StarProjection.IsCentralStarProjection Z) :
    ∃ P : M, IsCoreFreeProjection M P ∧ M.centralSupport P = Z := by
  obtain ⟨E, F₁, F₂, hE, hF₁, hF₂, hEF₁, hEF₂, hF₁F₂, hsum1, hEF₁_eq, hF₂E_sub⟩ :=
    exists_trisection_of_hasNoTypeI1Summand hM
  let cE : M := M.centralSupport E
  have hcE_cent : StarProjection.IsCentralStarProjection cE :=
    M.isCentralStarProjection_centralSupport E
  have hcF₁ : M.centralSupport F₁ = cE :=
    (M.centralSupport_eq_of_murrayVonNeumannEquiv hE hF₁ hEF₁_eq).symm
  have hcF₂_le : StarProjection.ProjLe (M.centralSupport F₂) cE := by
    rcases hF₂E_sub with ⟨R, hR, hRE, hF₂R⟩
    rw [M.centralSupport_eq_of_murrayVonNeumannEquiv hF₂ hR hF₂R]
    exact M.centralSupport_mono_projLe hR hE hRE
  have hcE_eq_one : cE = 1 := by
    have h1E : (1 - cE) * E = 0 := by
      dsimp [cE]; rw [sub_mul, one_mul, M.mul_centralSupport_eq_self E, sub_self]
    have h1F₁ : (1 - cE) * F₁ = 0 := by
      rw [← hcF₁, sub_mul, one_mul, M.mul_centralSupport_eq_self F₁, sub_self]
    have h1F₂ : (1 - cE) * F₂ = 0 := by
      rw [← M.mul_centralSupport_eq_self F₂, ← mul_assoc, sub_mul, one_mul,
        hcF₂_le.mul_eq_right (M.isCentralStarProjection_centralSupport F₂).isStarProjection
          hcE_cent.isStarProjection,
        sub_self, zero_mul]
    have h1 := congrArg ((1 - cE) * ·) hsum1
    rw [mul_one, mul_add, mul_add, h1E, h1F₁, h1F₂, add_zero, add_zero] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  let P : M := Z * E
  have hP : IsStarProjection P := hZ.isStarProjection_mul hE
  have hcE_eq_one' : M.centralSupport E = 1 := hcE_eq_one
  have hcsP : M.centralSupport P = Z := by
    dsimp [P]
    rw [M.centralSupport_mul_central hZ, hcE_eq_one', mul_one]
  refine ⟨P, (isCoreFreeProjection_iff_centralSupport_one_sub_eq_one hP).mpr ?_, hcsP⟩
  have hZF₁ : IsStarProjection (Z * F₁) := hZ.isStarProjection_mul hF₁
  have hZF₁_le : StarProjection.ProjLe (Z * F₁) (1 - P) := by
    dsimp [P]
    rw [StarProjection.projLe_iff, mul_sub, mul_one, mul_assoc Z F₁, ← mul_assoc F₁ Z E,
      hZ.mul_comm F₁, mul_assoc Z F₁ E,
      StarProjection.mul_eq_zero_symm_of_isStarProjection hE hF₁ hEF₁, mul_zero, mul_zero, sub_zero]
  have h1Z : StarProjection.IsCentralStarProjection (1 - Z) :=
    ⟨hZ.isStarProjection.one_sub, fun x ↦ by
      rw [mul_sub, sub_mul, mul_one, one_mul, hZ.mul_comm x]⟩
  have h1Z_le : StarProjection.ProjLe (1 - Z) (1 - P) := by
    dsimp [P]
    rw [StarProjection.projLe_iff, mul_sub, mul_one, ← mul_assoc, sub_mul, one_mul,
      hZ.isStarProjection.isIdempotentElem.eq, sub_self, zero_mul, sub_zero]
  have hZ_le_cs : StarProjection.ProjLe Z (M.centralSupport (1 - P)) := by
    have hcs_ZF₁ : M.centralSupport (Z * F₁) = Z := by
      rw [M.centralSupport_mul_central hZ, hcF₁, hcE_eq_one, mul_one]
    rw [← hcs_ZF₁]
    exact M.centralSupport_mono_projLe hZF₁ hP.one_sub hZF₁_le
  have h1Z_le_cs : StarProjection.ProjLe (1 - Z) (M.centralSupport (1 - P)) :=
    h1Z_le.trans (M.projLe_centralSupport hP.one_sub)
  calc M.centralSupport (1 - P)
      = (Z + (1 - Z)) * M.centralSupport (1 - P) := by rw [add_sub_cancel, one_mul]
    _ = Z * M.centralSupport (1 - P) + (1 - Z) * M.centralSupport (1 - P) := add_mul _ _ _
    _ = Z + (1 - Z) := by rw [hZ_le_cs.mul_eq, h1Z_le_cs.mul_eq]
    _ = 1 := add_sub_cancel Z 1

/-- If `M.HasNoTypeI1Summand`, every nonzero central `$*$-projection` `Z : M` is the central
carrier of a nonzero core-free projection `P : M`. -/
theorem exists_isCoreFreeProjection_centralSupport_eq {M : VonNeumannAlgebra H}
    (hM : HasNoTypeI1Summand M) {Z : M} (hZ : StarProjection.IsCentralStarProjection Z)
    (hZ0 : Z ≠ 0) :
    ∃ P : M, IsCoreFreeProjection M P ∧ P ≠ 0 ∧ M.centralSupport P = Z := by
  obtain ⟨P, hP_cf, hP_cs⟩ := exists_isCoreFreeProjection_centralSupport_eq' hM hZ
  refine ⟨P, hP_cf, fun hP0 ↦ hZ0 ?_, hP_cs⟩
  rw [← hP_cs, (M.centralSupport_eq_zero_iff P).mpr hP0]

/-- On a nontrivial Hilbert space `H`, every von Neumann algebra `M : VonNeumannAlgebra H` without
central summands of type $\mathrm{I}_1$ admits a nontrivial core-free projection `P₁ : M` (`P₁ ≠ 0`
and `P₁ ≠ 1`) whose complement `1 - P₁` is also core-free, with
`M.centralSupport P₁ = 1` and `M.centralSupport (1 - P₁) = 1`. -/
theorem exists_nontrivial_isCoreFreeProjection_centralSupport_eq_one [Nontrivial H]
    {M : VonNeumannAlgebra H} (hM : HasNoTypeI1Summand M) :
    ∃ P₁ : M, IsCoreFreeProjection M P₁ ∧ M.centralSupport P₁ = 1 ∧ P₁ ≠ 0 ∧ P₁ ≠ 1 ∧
      IsCoreFreeProjection M (1 - P₁) ∧ M.centralSupport (1 - P₁) = 1 := by
  have h1_ne : (1 : M) ≠ 0 := one_ne_zero
  obtain ⟨P₁, hP₁_cf, hP₁_ne0, hP₁_cs⟩ :=
    exists_isCoreFreeProjection_centralSupport_eq hM StarProjection.isCentralStarProjection_one
      h1_ne
  have hcs_sub : M.centralSupport (1 - P₁) = 1 :=
    (isCoreFreeProjection_iff_centralSupport_one_sub_eq_one hP₁_cf.isStarProjection).mp hP₁_cf
  have hP₁_ne1 : P₁ ≠ 1 := fun h1 ↦ by
    rw [h1, sub_self, (M.centralSupport_eq_zero_iff 0).mpr rfl] at hcs_sub
    exact h1_ne hcs_sub.symm
  exact ⟨P₁, hP₁_cf, hP₁_cs, hP₁_ne0, hP₁_ne1,
    isCoreFreeProjection_one_sub_of_centralSupport_eq_one hP₁_cf.isStarProjection hP₁_cs, hcs_sub⟩

private lemma mem_span_commutators_of_orthog_equiv {M : VonNeumannAlgebra H} {P Q : M}
    (hP : IsStarProjection P) (horth : P * Q = 0)
    (heq : StarProjection.MurrayVonNeumannEquiv P Q) :
    P ∈ TwoSidedIdeal.span {c : M | ∃ x y : M, x * y - y * x = c} ∧
      Q ∈ TwoSidedIdeal.span {c : M | ∃ x y : M, x * y - y * x = c} := by
  let I := TwoSidedIdeal.span {c : M | ∃ x y : M, x * y - y * x = c}
  rcases heq with ⟨v, hvP, hvQ⟩
  have hdiff_mem : P - Q ∈ I := TwoSidedIdeal.subset_span ⟨star v, v, by rw [hvP, hvQ]⟩
  have hP_mem : P ∈ I := by
    have hmul := I.mul_mem_left P (P - Q) hdiff_mem
    rwa [mul_sub, hP.isIdempotentElem.eq, horth, sub_zero] at hmul
  have hQ_mem : Q ∈ I := by
    have hsub := I.sub_mem hP_mem hdiff_mem
    rwa [sub_sub_cancel] at hsub
  exact ⟨hP_mem, hQ_mem⟩

/-- If `M.HasNoTypeI1Summand`, then `M` equals the two-sided ideal generated by all commutators
`x * y - y * x` in `M`. -/
theorem span_commutators_eq_top {M : VonNeumannAlgebra H} (hM : HasNoTypeI1Summand M) :
    TwoSidedIdeal.span {c : M | ∃ x y : M, x * y - y * x = c} = ⊤ := by
  let I := TwoSidedIdeal.span {c : M | ∃ x y : M, x * y - y * x = c}
  obtain ⟨E, F₁, F₂, hE, -, hF₂, hEF₁, hEF₂, -, hsum1, hEF₁_eq, hF₂E_sub⟩ :=
    exists_trisection_of_hasNoTypeI1Summand hM
  obtain ⟨hE_mem, hF₁_mem⟩ := mem_span_commutators_of_orthog_equiv hE hEF₁ hEF₁_eq
  have hF₂_mem : F₂ ∈ I := by
    rcases hF₂E_sub with ⟨R, hR, hRE, hF₂R⟩
    have hRF₂ : R * F₂ = 0 := by rw [← hRE.mul_eq, mul_assoc, hEF₂, mul_zero]
    have hF₂R0 : F₂ * R = 0 :=
      StarProjection.mul_eq_zero_symm_of_isStarProjection hR hF₂ hRF₂
    exact (mem_span_commutators_of_orthog_equiv hF₂ hF₂R0 hF₂R).1
  have h1_mem : (1 : M) ∈ I := by
    rw [← hsum1]
    exact I.add_mem (I.add_mem hE_mem hF₁_mem) hF₂_mem
  rw [eq_top_iff]
  intro x _
  simpa only [mul_one] using I.mul_mem_left x 1 h1_mem

/-- Positive intended-domain benchmark: the full operator algebra $\mathcal{B}(\ell^2(\mathbb{N}))$
has no central summands of type $\mathrm{I}_1$. -/
theorem hasNoTypeI1Summand_top_lp_two :
    HasNoTypeI1Summand (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro z hzc hza
  have h1_ne : (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0 := fun h0 ↦
    ContinuousLinearMap.isInfiniteProjection_one_lp_two.not_isFiniteProjection
      (h0 ▸ StarProjection.isFiniteProjection_zero)
  have hz_bot : z.1 ∈ (⊥ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [← center_top]
    exact (isCentralStarProjection_iff_mem_center_coe.mp hzc).2
  obtain ⟨c, hc⟩ := _root_.VonNeumannAlgebra.mem_bot.mp hz_bot
  have hidem : (c * c) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = c • 1 := by
    have h1 := congrArg Subtype.val hzc.isStarProjection.isIdempotentElem.eq
    change z.1 * z.1 = z.1 at h1
    rw [← hc, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, one_mul] at h1
    exact h1
  have hc_or : c = 0 ∨ c = 1 := by
    have hsub : (c * (c - 1)) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = 0 := by
      rw [mul_sub, mul_one, sub_smul, hidem, sub_self]
    rcases (smul_eq_zero.mp hsub).resolve_right h1_ne |> mul_eq_zero.mp with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc_or with rfl | rfl
  · exact Subtype.ext (hc.symm.trans (map_zero _))
  · exfalso
    have hz1 : z = 1 := Subtype.ext (hc.symm.trans (map_one _))
    rw [hz1] at hza
    let hCommLp : CommMagma (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
      ⟨fun a b ↦ by
        have h := congrArg Subtype.val (hza.corner_mul_comm ⟨a, mem_top⟩ ⟨b, mem_top⟩)
        simpa using h⟩
    exact ContinuousLinearMap.isInfiniteProjection_one_lp_two.not_isFiniteProjection
      (@StarProjection.isFiniteProjection_of_commMagma _ hCommLp _ _ (.one _))

/-- Negative benchmark: on any nontrivial Hilbert space `H`, the scalar algebra
`⊥ : VonNeumannAlgebra H` is of type $\mathrm{I}_1$ and does not satisfy `HasNoTypeI1Summand`. -/
theorem not_hasNoTypeI1Summand_bot [Nontrivial H] :
    ¬ HasNoTypeI1Summand (⊥ : VonNeumannAlgebra H) := by
  intro h
  have hab : StarProjection.IsAbelianProjection (1 : (⊥ : VonNeumannAlgebra H)) :=
    ⟨.one _, fun x y ↦ by
      obtain ⟨cx, hcx⟩ := _root_.VonNeumannAlgebra.mem_bot.mp x.2
      obtain ⟨cy, hcy⟩ := _root_.VonNeumannAlgebra.mem_bot.mp y.2
      apply Subtype.ext
      simp only [one_mul, mul_one, MulMemClass.coe_mul, ← hcx, ← hcy, ← map_mul, mul_comm cx cy]⟩
  exact one_ne_zero (h 1 StarProjection.isCentralStarProjection_one hab)

end TypeI1AndTrisection

/-! ### Section 4: Core-Free and Central-Carrier Annihilation Lemmas -/

section Annihilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- For arbitrary elements `B, Q : M`, if `B * m * Q = 0` for every `m : M`, then
`B * M.centralSupport Q = 0`. -/
theorem mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero' {B Q : M}
    (h : ∀ m : M, B * m * Q = 0) :
    B * M.centralSupport Q = 0 := by
  let u : M := ⟨B.1.polarFactor, M.polarFactor_mem B.2⟩
  let modB : M := ⟨B.1.modulus, M.modulus_mem B.2⟩
  have hB_eq : B = u * modB := Subtype.ext B.1.polarFactor_comp_modulus.symm
  let f : M := star u * u
  have hf_eq : f.1 = B.1.kerᗮ.starProjection := by
    change star B.1.polarFactor * B.1.polarFactor = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      B.1.adjoint_polarFactor_comp_polarFactor]
  have hf_proj : IsStarProjection f :=
    coe_isStarProjection_iff'.mp (hf_eq ▸ isStarProjection_starProjection)
  have hu_pi : IsPartialIsometry u := isPartialIsometry_of_isStarProjection_star_mul_self hf_proj
  have hf_zero : ∀ m : M, f * m * Q = 0 := fun m ↦ by
    apply Subtype.ext; ext x
    change f.1 ((m * Q).1 x) = 0
    rw [hf_eq]
    have hker : (m * Q).1 x ∈ B.1.ker := by
      change B.1 ((m * Q).1 x) = 0
      have hm := congrArg Subtype.val (h m)
      simpa [mul_assoc] using DFunLike.congr_fun hm x
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero B.1.kerᗮ.zero_mem fun y hy ↦ by
      rw [sub_zero]
      exact ((Submodule.mem_orthogonal' _ _).mp hy _ hker).symm ▸
        by rw [← inner_conj_symm, (Submodule.mem_orthogonal' _ _).mp hy _ hker, map_zero]
  have hfC : f * M.centralSupport Q = 0 :=
    M.mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero hf_proj hf_zero
  have huC : u * M.centralSupport Q = 0 := by
    calc u * M.centralSupport Q
        = ((u * star u) * u) * M.centralSupport Q := by rw [hu_pi.mul_star_mul_self]
      _ = u * (f * M.centralSupport Q) := by dsimp [f]; simp only [mul_assoc]
      _ = 0 := by rw [hfC, mul_zero]
  rw [hB_eq, mul_assoc, (M.isCentralStarProjection_centralSupport Q).mul_comm modB, ← mul_assoc,
    huC, zero_mul]

/-- If `M.centralSupport Q = 1` and `B * m * Q = 0` for all `m : M`, then `B = 0`. -/
theorem eq_zero_of_forall_mul_mul_eq_zero_of_centralSupport_eq_one {B Q : M}
    (hQ : M.centralSupport Q = 1) (h : ∀ m : M, B * m * Q = 0) : B = 0 := by
  rw [← mul_one B, ← hQ]
  exact mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero' h

/-- Right Peirce annihilation: if `M.centralSupport Q = 1` and `T * (P * m * Q) = 0` for all
`m : M`, then `T * P = 0`. -/
theorem mul_proj_eq_zero_of_forall_peirce_mul_eq_zero {P Q T : M}
    (hQ : M.centralSupport Q = 1) (h : ∀ m : M, T * (P * m * Q) = 0) : T * P = 0 :=
  eq_zero_of_forall_mul_mul_eq_zero_of_centralSupport_eq_one hQ fun m ↦ by
    simpa only [mul_assoc] using h m

/-- Left Peirce annihilation: if `M.centralSupport P = 1`, `P` and `Q` are self-adjoint, and
`(P * m * Q) * T = 0` for all `m : M`, then `Q * T = 0`. -/
theorem proj_mul_eq_zero_of_forall_mul_peirce_eq_zero {P Q T : M}
    (hP : M.centralSupport P = 1) (hP_sa : IsSelfAdjoint P) (hQ_sa : IsSelfAdjoint Q)
    (h : ∀ m : M, (P * m * Q) * T = 0) : Q * T = 0 := by
  have hstar : star T * Q = 0 :=
    mul_proj_eq_zero_of_forall_peirce_mul_eq_zero hP fun m ↦ by
      have hm := congrArg star (h (star m))
      simpa [star_mul, star_star, hP_sa.star_eq, hQ_sa.star_eq, mul_assoc] using hm
  have h0 := congrArg star hstar
  simpa [star_mul, star_star, hQ_sa.star_eq] using h0

/-- Central annihilation: if `Z ∈ Subalgebra.center ℂ M`, `M.centralSupport P = 1`, and
`Z * P = 0`, then `Z = 0`. -/
theorem eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one {Z P : M}
    (hZc : Z ∈ Subalgebra.center ℂ M) (hP : M.centralSupport P = 1) (h0 : Z * P = 0) :
    Z = 0 :=
  eq_zero_of_forall_mul_mul_eq_zero_of_centralSupport_eq_one hP fun m ↦ by
    rw [← Subalgebra.mem_center_iff.mp hZc m, mul_assoc, h0, mul_zero]

end Annihilation

end VonNeumannAlgebra

end Papers.arxiv_1302_3927
