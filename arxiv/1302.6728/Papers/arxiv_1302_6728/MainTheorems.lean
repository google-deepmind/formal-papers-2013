module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Niroomand, Francesco G. Russo,
   "Estimations of the low dimensional homology of Lie algebras with large abelian ideals",
   arXiv:1302.6728v2, https://arxiv.org/abs/1302.6728, DOI:
   https://doi.org/10.36045/bbms/1407765880. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Frattini
public import PaperLib.Algebra.Lie.Homology.CentralKernelBounds
public import PaperLib.Algebra.Lie.Homology.TripleSplitting
public import PaperLib.Algebra.Lie.SchurMultiplier.Heisenberg

import Mathlib.Algebra.Lie.Abelian

/-!
# Pair and Triple Schur Multiplier Theorems (Theorems 1.2, 1.3 & Section 2)

This module formalizes the remaining main theorems, lemmas, and corollaries of Niroomand and
Russo (`arXiv:1302.6728v2`, CC BY 3.0):

* Theorem 1.2 (`theorem_t4_upper`, `theorem_t4_lower`, `theorem_t4`):
  `(1/2) t(2s + t - 1) ≤ dim M(L, N) + dim [L, N] ≤ (1/2) n(2u + n - 1)` for a nilpotent Lie
  algebra `L` of dimension `n` and ideal `N` with `u = dim(L/N)`, `s = dim(L/(N + Φ(L)))`, and
  `t = dim(N/(N ∩ Φ(L)))` (plus the sharper upper bound with `dim N` in place of `n`, and a
  non-vacuity witness on `TauCeti.heisenberg ℚ`).
* Lemma 2.4 (`lemma_l5_exact_i`, `lemma_l5_exact_ii`, `lemma_l5_tfae`):
  exact Ganea--Stallings central sequences and epicenter TFAE characterizations.
* Corollary 2.5 (`corollary_c1`): central quotient inequalities and epicenter equality.
* Equation (2.3) (`general_complement_splitting`, `general_complement_splitting_finrank`):
  direct-sum decomposition `M(L) ≃ M(L, N) ⊕ M(L/N)` for a complemented ideal `N`.
* Corollary 2.6 (`corollary_c2`): central kernel bound and epicenter equality for a
  complemented ideal `N`.
* Theorem 1.3 (`theorem_t5_splitting`, `theorem_t5_bound`, `theorem_t5`):
  splitting `dim M(L, I, J) = dim M(L, J) - dim M(J)` and central kernel bound for a triple
  `(L, I, J)` with `L = I + J` and `I ∩ J = 0`.
* Corollary 2.7 (`final_corollary`, `final_corollary_add`): exactness when `K ≤ J ∩ Z*(L)`,
  together with a non-vacuity witness on `TauCeti.heisenberg ℚ × ℚ`.

## Source correspondence

In `main.tex` (`arXiv:1302.6728v2`):
* Theorem 1.2: `theorem_t4_upper_sharp`, `theorem_t4_upper`, `theorem_t4_lower`,
  `theorem_t4`, `theorem_t4_nonvacuous`.
* Lemma 2.4: `lemma_l5_exact_i`, `lemma_l5_exact_ii`, `lemma_l5_tfae`.
* Corollary 2.5: `corollary_c1_le`, `corollary_c1_eq`.
* Equation (2.3): `general_complement_splitting`, `general_complement_splitting_finrank`.
* Corollary 2.6: `corollary_c2_le`, `corollary_c2_eq`.
* Theorem 1.3: `theorem_t5_splitting`, `theorem_t5_bound`, `theorem_t5`.
* Corollary 2.7: `final_corollary`, `final_corollary_add`, `theorem_t5_nonvacuous`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_1302_6728/Errata.lean` for Equations (1.7),
(1.8), (2.1), and (2.2). In Lemma 2.4 (j), `M(L) ≃ M(L/Z)/(L^2 ∩ Z)` abuses quotient notation for
`M(L) ≃ M(L/Z) ⧸ W` with `W ≃ L^2 ∩ Z`, formalized faithfully via `lemma_l5_tfae`.
-/

public section

namespace Papers.arxiv_1302_6728

open LieAlgebra

section TheoremT4

private lemma pairChainDiff_two_eq_zero_of_isLieAbelian {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [IsLieAbelian L] (N : LieIdeal k L) :
    pairChainDiff k L N 2 = 0 := by
  have hce : ceChainDiff k L 2 = 0 := by
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
    rw [LinearMap.compAlternatingMap_apply, ceChainDiff_two_ιMulti, jacobiRelator_def,
      trivial_lie_zero, trivial_lie_zero, trivial_lie_zero]
    have hz : ∀ x : L, exteriorPower.ιMulti k 2 ![0, x] = 0 := fun x ↦
      (exteriorPower.ιMulti k 2).map_coord_zero 0 rfl
    rw [hz, hz, hz, add_zero, add_zero]
    rfl
  ext w
  simp [coe_pairChainDiff, hce]

private lemma finrank_pairMultiplier_of_isLieAbelian {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [IsLieAbelian L] (N : LieIdeal k L) :
    Module.finrank k (PairMultiplier k L N) +
        Module.finrank k (L ⧸ N) * (Module.finrank k (L ⧸ N) - 1) / 2 =
      Module.finrank k L * (Module.finrank k L - 1) / 2 := by
  have hbr0 : ⁅(⊤ : LieIdeal k L), N⁆ = ⊥ := by
    rw [eq_bot_iff, LieSubmodule.lie_le_iff]
    intro x _ y _
    rw [trivial_lie_zero]
    exact LieSubmodule.zero_mem _
  have hbr_dim : Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ = 0 := by
    rw [hbr0]
    exact Module.finrank_zero_of_subsingleton
  have hpair := finrank_pairExterior_eq k L N
  have hrange0 : LinearMap.range (pairChainDiff k L N 2) = ⊥ :=
    LinearMap.range_eq_bot.mpr (pairChainDiff_two_eq_zero_of_isLieAbelian N)
  have heq : pairExterior k L N ≃ₗ[k] pairChainSubmodule k L N 2 :=
    Submodule.quotEquivOfEqBot _ hrange0
  rw [heq.finrank_eq, hbr_dim, add_zero] at hpair
  rw [← hpair]
  exact finrank_pairChainSubmodule_two_add N

private noncomputable def quotMapEquivSupQuot {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (N I : LieIdeal k L) :
    ((L ⧸ I) ⧸ N.map I.mkQ) ≃ₗ[k] (L ⧸ (N ⊔ I).toSubmodule) := by
  let f : (L ⧸ I) →ₗ[k] (L ⧸ (N ⊔ I).toSubmodule) :=
    I.toSubmodule.liftQ (N ⊔ I).toSubmodule.mkQ fun x hx ↦ by
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LieSubmodule.mem_sup_right hx
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := (N ⊔ I).toSubmodule.mkQ_surjective y
    exact ⟨I.mkQ x, rfl⟩
  have hf_ker : LinearMap.ker f = (N.map I.mkQ).toSubmodule := by
    ext q
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q
    rw [LinearMap.mem_ker, LieIdeal.coe_map_of_surjective I.surjective_mkQ, Submodule.mem_map]
    change (N ⊔ I).toSubmodule.mkQ x = 0 ↔ ∃ n ∈ N.toSubmodule, I.mkQ n = I.mkQ x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LieSubmodule.mem_toSubmodule,
      LieSubmodule.mem_sup]
    constructor
    · rintro ⟨n, hn, i, hi, hni⟩
      refine ⟨n, hn, ?_⟩
      rw [← hni, map_add, I.mkQ_eq_zero.mpr hi, add_zero]
    · rintro ⟨n, hn, hnx⟩
      have hi : x - n ∈ I := by
        rw [← I.mkQ_eq_zero, map_sub, hnx, sub_self]
      exact ⟨n, hn, x - n, hi, by abel⟩
  exact (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans (f.quotKerEquivOfSurjective hf_surj)

private noncomputable def mapMkQEquivQuotComap {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (N I : LieIdeal k L) :
    (N.map I.mkQ).toSubmodule ≃ₗ[k]
      (↥N ⧸ I.toSubmodule.comap N.toSubmodule.subtype) := by
  let φ : ↥N →ₗ[k] (N.map I.mkQ).toSubmodule :=
    { toFun := fun n ↦ ⟨I.mkQ n.1, LieIdeal.mem_map n.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add I.mkQ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul I.mkQ r _) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [LieSubmodule.mem_toSubmodule, ← LieSubmodule.mem_toSubmodule,
      LieIdeal.coe_map_of_surjective I.surjective_mkQ, Submodule.mem_map] at hy
    obtain ⟨n, hn, hny⟩ := hy
    exact ⟨⟨n, hn⟩, Subtype.ext hny⟩
  have hker : LinearMap.ker φ = I.toSubmodule.comap N.toSubmodule.subtype := by
    ext ⟨n, hn⟩
    change (⟨I.mkQ n, _⟩ : (N.map I.mkQ).toSubmodule) = 0 ↔ n ∈ I
    rw [Subtype.ext_iff]
    change I.mkQ n = 0 ↔ n ∈ I
    rw [LieIdeal.mkQ_eq_zero]
  exact (φ.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)

private lemma nat_half_add_complement (u d n : ℕ) (h : u + d = n) :
    u * (u - 1) / 2 + d * (2 * u + d - 1) / 2 = n * (n - 1) / 2 := by
  subst h
  have heven_n : 2 ∣ (u + d) * (u + d - 1) := (Nat.even_mul_pred_self (u + d)).two_dvd
  have heven_u : 2 ∣ u * (u - 1) := (Nat.even_mul_pred_self u).two_dvd
  have heven_d : 2 ∣ d * (2 * u + d - 1) := by
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (2 * u + (m + m) - 1), by ring⟩
    · refine ⟨(2 * m + 1) * (u + m), ?_⟩
      have h1 : 2 * u + (2 * m + 1) - 1 = 2 * (u + m) := by omega
      rw [h1]
      ring
  have hmul : (u + d) * (u + d - 1) = u * (u - 1) + d * (2 * u + d - 1) := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · zify [hu, show 1 ≤ u + d by omega, show 1 ≤ 2 * u + d by omega]
        ring
  rcases heven_n with ⟨qn, hqn⟩
  rcases heven_u with ⟨qu, hqu⟩
  rcases heven_d with ⟨qd, hqd⟩
  have hq : qn = qu + qd := by omega
  rw [hqn, hqu, hqd, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos,
    Nat.mul_div_cancel_left _ two_pos]
  omega

/-- **Sharp upper bound in Theorem 1.2** (holding even without nilpotency and with `dim N`
in place of `dim L`): `dim M(L, N) + dim [L, N] ≤ (dim N)(2 * dim(L ⧸ N) + dim N - 1) / 2`. -/
theorem theorem_t4_upper_sharp {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (N : LieIdeal k L) :
    Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ ≤
      Module.finrank k N * (2 * Module.finrank k (L ⧸ N) + Module.finrank k N - 1) / 2 := by
  have hpair := finrank_pairExterior_add_le_dim_diff N
  rw [finrank_pairExterior_eq k L N] at hpair
  have hdim := Submodule.finrank_quotient_add_finrank N.toSubmodule
  have hsum := nat_half_add_complement (Module.finrank k (L ⧸ N)) (Module.finrank k N)
    (Module.finrank k L) hdim
  change Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ +
      Module.finrank k (L ⧸ N) * (Module.finrank k (L ⧸ N) - 1) / 2 ≤
    Module.finrank k L * (Module.finrank k L - 1) / 2 at hpair
  omega

/-- **Upper bound of Theorem 1.2**: for a finite-dimensional (in particular, nilpotent)
Lie algebra `L` of dimension `n = dim L` and an ideal `N` of codimension `u = dim(L ⧸ N)`,
`dim M(L, N) + dim [L, N] ≤ n(2u + n - 1) / 2`. -/
theorem theorem_t4_upper {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (N : LieIdeal k L) :
    Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ ≤
      Module.finrank k L * (2 * Module.finrank k (L ⧸ N) + Module.finrank k L - 1) / 2 := by
  have hsharp := theorem_t4_upper_sharp N
  have hd_le : Module.finrank k N ≤ Module.finrank k L := Submodule.finrank_le N.toSubmodule
  have hmul :
      Module.finrank k N * (2 * Module.finrank k (L ⧸ N) + Module.finrank k N - 1) ≤
        Module.finrank k L * (2 * Module.finrank k (L ⧸ N) + Module.finrank k L - 1) :=
    Nat.mul_le_mul hd_le (Nat.sub_le_sub_right (Nat.add_le_add_left hd_le _) 1)
  exact le_trans hsharp (Nat.div_le_div_right hmul)

/-- **Lower bound of Theorem 1.2**: for a finite-dimensional nilpotent Lie algebra `L` and
ideal `N`, setting `s = dim(L ⧸ (N + Φ(L)))` and `t = dim(N ⧸ (N ∩ Φ(L)))`,
`t(2s + t - 1) / 2 ≤ dim M(L, N) + dim [L, N]`. -/
theorem theorem_t4_lower {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] (N : LieIdeal k L) :
    Module.finrank k (↥N ⧸ ((frattiniIdeal k L).toSubmodule.comap N.toSubmodule.subtype)) *
        (2 * Module.finrank k (L ⧸ (N ⊔ frattiniIdeal k L).toSubmodule) +
          Module.finrank k (↥N ⧸ ((frattiniIdeal k L).toSubmodule.comap N.toSubmodule.subtype)) -
          1) / 2 ≤
      Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ := by
  let I := frattiniIdeal k L
  have hI_eq : I = derivedSeries k L 1 := frattiniIdeal_eq_derivedSeries_one k L
  let Q := L ⧸ I
  let NQ := N.map I.mkQ
  have hQ_ab : IsLieAbelian Q := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := I.surjective_mkQ u
    obtain ⟨y, rfl⟩ := I.surjective_mkQ v
    rw [← LieHom.map_lie, I.mkQ_eq_zero, hI_eq]
    exact bracket_mem_derivedSeries_one k L x y
  have hbr0 : ⁅(⊤ : LieIdeal k Q), NQ⁆ = ⊥ := by
    rw [eq_bot_iff, LieSubmodule.lie_le_iff]
    intro x _ y _
    rw [trivial_lie_zero]
    exact LieSubmodule.zero_mem _
  have hquot_le := finrank_pairExterior_quotient_le N I
  have hbr_dim : Module.finrank k ↥⁅(⊤ : LieIdeal k Q), NQ⁆ = 0 := by
    rw [hbr0]
    exact Module.finrank_zero_of_subsingleton
  have hs : Module.finrank k ((L ⧸ I) ⧸ NQ) =
      Module.finrank k (L ⧸ (N ⊔ frattiniIdeal k L).toSubmodule) :=
    (quotMapEquivSupQuot N I).finrank_eq
  have ht : Module.finrank k NQ.toSubmodule =
      Module.finrank k (↥N ⧸ (frattiniIdeal k L).toSubmodule.comap N.toSubmodule.subtype) :=
    (mapMkQEquivQuotComap N I).finrank_eq
  have hQ_sum : Module.finrank k ((L ⧸ I) ⧸ NQ) + Module.finrank k NQ.toSubmodule =
      Module.finrank k (L ⧸ I) := Submodule.finrank_quotient_add_finrank NQ.toSubmodule
  have hpair_ab := finrank_pairMultiplier_of_isLieAbelian NQ
  have hcomp := nat_half_add_complement (Module.finrank k ((L ⧸ I) ⧸ NQ))
    (Module.finrank k NQ.toSubmodule) (Module.finrank k (L ⧸ I)) hQ_sum
  change Module.finrank k (PairMultiplier k (L ⧸ I) NQ) +
      Module.finrank k ↥⁅(⊤ : LieIdeal k (L ⧸ I)), NQ⁆ ≤
    Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ at hquot_le
  rw [hbr_dim, add_zero] at hquot_le
  rw [hs, ht] at hcomp
  rw [hs] at hpair_ab
  omega

/-- Combined **Theorem 1.2**: upper and lower bounds for `dim M(L, N) + dim [L, N]` on a
finite-dimensional nilpotent Lie algebra `L` with ideal `N`. -/
theorem theorem_t4 {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] (N : LieIdeal k L) :
    Module.finrank k (↥N ⧸ ((frattiniIdeal k L).toSubmodule.comap N.toSubmodule.subtype)) *
        (2 * Module.finrank k (L ⧸ (N ⊔ frattiniIdeal k L).toSubmodule) +
          Module.finrank k (↥N ⧸ ((frattiniIdeal k L).toSubmodule.comap N.toSubmodule.subtype)) -
          1) / 2 ≤
      Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ ∧
    Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ ≤
      Module.finrank k L * (2 * Module.finrank k (L ⧸ N) + Module.finrank k L - 1) / 2 :=
  ⟨theorem_t4_lower N, theorem_t4_upper N⟩

/-- The `2`-dimensional ideal `ℚ X ⊕ ℚ Z` inside `TauCeti.heisenberg ℚ` used for the non-vacuity
witness of Theorem 1.2. -/
def heisenbergTwoDimIdealRat : LieIdeal ℚ (TauCeti.heisenberg ℚ) where
  __ := Submodule.span ℚ {TauCeti.heisenbergX ℚ, TauCeti.heisenbergZ ℚ}
  lie_mem {_ _} _ := by
    rw [TauCeti.lie_eq_smul_heisenbergZ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))

/-- Non-vacuity witness for Theorem 1.2 on the nonabelian nilpotent Lie algebra
`TauCeti.heisenberg ℚ` with the `2`-dimensional ideal `N = span {X, Z}` (`n = 3`, `u = 1`, `s = 1`,
`t = 1`, `[L, N] = span {Z}` nonzero). -/
theorem theorem_t4_nonvacuous :
    let L := TauCeti.heisenberg ℚ
    let N : LieIdeal ℚ L := heisenbergTwoDimIdealRat
    Module.finrank ℚ L = 3 ∧
      Module.finrank ℚ (L ⧸ N) = 1 ∧
      Module.finrank ℚ (L ⧸ (N ⊔ frattiniIdeal ℚ L).toSubmodule) = 1 ∧
      Module.finrank ℚ (↥N ⧸ ((frattiniIdeal ℚ L).toSubmodule.comap N.toSubmodule.subtype)) = 1 ∧
      1 ≤ Module.finrank ℚ (PairMultiplier ℚ L N) + Module.finrank ℚ ↥⁅(⊤ : LieIdeal ℚ L), N⁆ ∧
      Module.finrank ℚ (PairMultiplier ℚ L N) + Module.finrank ℚ ↥⁅(⊤ : LieIdeal ℚ L), N⁆ ≤ 6 := by
  let L := TauCeti.heisenberg ℚ
  let N : LieIdeal ℚ L := heisenbergTwoDimIdealRat
  have hn : Module.finrank ℚ L = 3 := TauCeti.finrank_heisenberg ℚ
  have hli : LinearIndependent ℚ ![TauCeti.heisenbergX ℚ, TauCeti.heisenbergZ ℚ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' := congrArg (fun A : TauCeti.heisenberg ℚ ↦
      ((A : Matrix (Fin 3) (Fin 3) ℚ) 0 1, (A : Matrix (Fin 3) (Fin 3) ℚ) 0 2)) hg
    fin_cases i
    · simpa [Fin.sum_univ_two] using congrArg Prod.fst hg'
    · simpa [Fin.sum_univ_two] using congrArg Prod.snd hg'
  have hsp : N.toSubmodule =
      Submodule.span ℚ (Set.range ![TauCeti.heisenbergX ℚ, TauCeti.heisenbergZ ℚ]) := by
    have hset : ({TauCeti.heisenbergX ℚ, TauCeti.heisenbergZ ℚ} : Set L) =
        Set.range ![TauCeti.heisenbergX ℚ, TauCeti.heisenbergZ ℚ] := by
      ext x
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
    change Submodule.span ℚ {TauCeti.heisenbergX ℚ, TauCeti.heisenbergZ ℚ} = _
    rw [hset]
  have hN_dim : Module.finrank ℚ N.toSubmodule = 2 := by
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hu : Module.finrank ℚ (L ⧸ N) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank N.toSubmodule
    change Module.finrank ℚ (L ⧸ N) + Module.finrank ℚ N.toSubmodule = Module.finrank ℚ L at hq
    omega
  have hΦ_le : frattiniIdeal ℚ L ≤ N := by
    rw [frattiniIdeal_heisenberg_eq_center]
    intro x hx
    rw [← LieSubmodule.mem_toSubmodule, TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]
      at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact N.smul_mem c (Submodule.subset_span (Or.inr rfl))
  have hsup : N ⊔ frattiniIdeal ℚ L = N := sup_of_le_left hΦ_le
  have hs : Module.finrank ℚ (L ⧸ (N ⊔ frattiniIdeal ℚ L).toSubmodule) = 1 := by
    change Module.finrank ℚ (L ⧸ (N ⊔ frattiniIdeal ℚ L)) = 1
    rw [hsup]
    exact hu
  have hΦ_dim : Module.finrank ℚ (frattiniIdeal ℚ L).toSubmodule = 1 := by
    rw [frattiniIdeal_heisenberg_eq_center]
    change Module.finrank ℚ (center ℚ L).toSubmodule = 1
    rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ,
      finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := ℚ))]
  have ht : Module.finrank ℚ
      (↥N ⧸ ((frattiniIdeal ℚ L).toSubmodule.comap N.toSubmodule.subtype)) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank
      ((frattiniIdeal ℚ L).toSubmodule.comap N.toSubmodule.subtype)
    have hcomap_dim : Module.finrank ℚ
        ((frattiniIdeal ℚ L).toSubmodule.comap N.toSubmodule.subtype) = 1 := by
      have e : ((frattiniIdeal ℚ L).toSubmodule.comap N.toSubmodule.subtype) ≃ₗ[ℚ]
          (frattiniIdeal ℚ L).toSubmodule :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun y ↦ ⟨⟨y.1, hΦ_le y.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact e.finrank_eq.trans hΦ_dim
    rw [hcomap_dim, hN_dim] at hq
    change Module.finrank ℚ
      (↥N ⧸ ((frattiniIdeal ℚ L).toSubmodule.comap N.toSubmodule.subtype)) + 1 = 2 at hq
    omega
  obtain ⟨hb_low, hb_high⟩ := theorem_t4 N
  rw [hs, ht] at hb_low
  rw [hn, hu] at hb_high
  norm_num at hb_low hb_high
  exact ⟨hn, hu, hs, ht, hb_low, hb_high⟩

end TheoremT4

section GaneaStallingsAndSplittings

/-- First exact sequence of Lemma 2.4:
`Z ⊗ (L/L^2) ⟶ M(L) ⟶ M(L/Z) ⟶ L^2 ∩ Z ⟶ 0`. -/
theorem lemma_l5_exact_i {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (Z : LieIdeal k L) (hZ : Z ≤ center k L) :
    Function.Exact (centralPairTensorToSecondHomology k L Z hZ) (secondHomologyMap Z.mkQ) ∧
      Function.Exact (secondHomologyMap Z.mkQ)
        (secondHomologyQuotMapToDerivedInfCenter k L Z hZ) ∧
      Function.Surjective (secondHomologyQuotMapToDerivedInfCenter k L Z hZ) :=
  ⟨exact_centralPairTensorToSecondHomology_secondHomologyMap k L Z hZ,
   exact_secondHomologyMap_secondHomologyQuotMapToDerivedInfCenter k L Z hZ,
   secondHomologyQuotMapToDerivedInfCenter_surjective k L Z hZ⟩

/-- Second exact sequence of Lemma 2.4:
`M(L) ⟶ M(L/Z) ⟶ Z ⟶ L/L^2 ⟶ (L/Z) / (L/Z)^2 ≃ L/(Z + L^2) ⟶ 0`. -/
theorem lemma_l5_exact_ii {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (Z : LieIdeal k L) (hZ : Z ≤ center k L) :
    Function.Exact (secondHomologyMap Z.mkQ) (secondHomologyToCenter k L Z hZ) ∧
      Function.Exact (secondHomologyToCenter k L Z hZ) (centerToAbelianization k L Z) ∧
      Function.Exact (centerToAbelianization k L Z) Z.mkQ.abelianizationMap.toLinearMap ∧
      Function.Surjective Z.mkQ.abelianizationMap.toLinearMap :=
  ⟨exact_secondHomologyMap_secondHomologyToCenter k L Z hZ,
   exact_secondHomologyToCenter_centerToAbelianization k L Z hZ,
   exact_centerToAbelianization_abelianizationMap k L Z,
   abelianizationMap_mkQ_surjective k L Z⟩

/-- Equivalence `(j) ↔ (jj) ↔ (jjj)` of Lemma 2.4 for finite-dimensional `L` and central
ideal `Z ≤ Z(L)`. -/
theorem lemma_l5_tfae {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (Z : LieIdeal k L) (hZ : Z ≤ center k L) :
    List.TFAE
      [ ∃ W : Submodule k (SecondHomology k (L ⧸ Z)),
          Nonempty (W ≃ₗ[k] ↥(derivedSeries k L 1 ⊓ Z)) ∧
            Nonempty (SecondHomology k L ≃ₗ[k] SecondHomology k (L ⧸ Z) ⧸ W),
        Function.Injective (secondHomologyMap Z.mkQ),
        Z ≤ epicenter k L ] := by
  rw [List.tfae_iff_pairwise]
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (secondHomology_epicenter_tfae k L Z hZ).out 1 3
    · exact (secondHomology_epicenter_tfae k L Z hZ).out 1 4
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp]
    exact (secondHomology_epicenter_tfae k L Z hZ).out 3 4
  · simp

/-- **Corollary 2.5** (inequality part): for a finite-dimensional Lie algebra `L` and
central ideal `Z ≤ Z(L)`,
`dim M(L/Z) ≤ dim M(L) + dim(L^2 ∩ Z) ≤ dim M(L/Z) + dim Z * dim(L/L^2)`. -/
theorem corollary_c1_le {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (Z : LieIdeal k L) (hZ : Z ≤ center k L) :
    Module.finrank k (SecondHomology k (L ⧸ Z)) ≤
        Module.finrank k (SecondHomology k L) + Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) ∧
      Module.finrank k (SecondHomology k L) + Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) ≤
        Module.finrank k (SecondHomology k (L ⧸ Z)) +
          Module.finrank k Z * Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) :=
  ⟨finrank_secondHomology_quot_le_add k L Z hZ,
   finrank_secondHomology_add_inf_le_quot_add_mul k L Z hZ⟩

/-- **Corollary 2.5** (epicenter equality part): if `Z ≤ Z*(L)`, then
`dim M(L) + dim(L^2 ∩ Z) = dim M(L/Z)`. -/
theorem corollary_c1_eq {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (Z : LieIdeal k L) (hZ : Z ≤ center k L) (hepi : Z ≤ epicenter k L) :
    Module.finrank k (SecondHomology k L) + Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) =
      Module.finrank k (SecondHomology k (L ⧸ Z)) :=
  finrank_secondHomology_add_inf_eq_quot_of_le_epicenter k L Z hZ hepi

/-- **Equation (2.3)** (isomorphism form): if an ideal `N` admits a Lie subalgebra complement
`S` in `L`, then `M(L) ≃ M(L, N) ⊕ M(L/N)`. -/
noncomputable def general_complement_splitting {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (N : LieIdeal R L) (S : LieSubalgebra R L)
    (hNS : IsCompl N.toSubmodule S.toSubmodule) :
    SecondHomology R L ≃ₗ[R] PairMultiplier R L N × SecondHomology R (L ⧸ N) :=
  secondHomologySplitEquivOfIsCompl R L N S hNS

/-- **Equation (2.3)** (dimension form): `dim M(L) = dim M(L, N) + dim M(L/N)`. -/
theorem general_complement_splitting_finrank {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] (N : LieIdeal k L) (S : LieSubalgebra k L)
    (hNS : IsCompl N.toSubmodule S.toSubmodule) :
    Module.finrank k (SecondHomology k L) =
      Module.finrank k (PairMultiplier k L N) + Module.finrank k (SecondHomology k (L ⧸ N)) :=
  finrank_secondHomology_eq_add_of_isCompl N S hNS

/-- **Corollary 2.6** (inequality part): if `N` admits a complement `S` in `L` and
`K ≤ N ∩ Z(L)`, then
`dim M(L, N) + dim(K ∩ [L, N]) ≤ dim M(L/K, N/K) + dim M(K) + dim(L/(L^2 + K)) * dim K`. -/
theorem corollary_c2_le {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (N : LieIdeal k L) (S : LieSubalgebra k L)
    (hNS : IsCompl N.toSubmodule S.toSubmodule) (K : LieIdeal k L) (hKN : K ≤ N)
    (hKZ : K ≤ center k L) :
    Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥(K ⊓ ⁅(⊤ : LieIdeal k L), N⁆) ≤
      Module.finrank k (PairMultiplier k (L ⧸ K) (N.map K.mkQ)) +
        Module.finrank k (SecondHomology k K) +
        Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ K).toSubmodule) * Module.finrank k K :=
  finrank_pairMultiplier_add_inf_le_of_isCompl N S hNS K hKN hKZ

/-- **Corollary 2.6** (epicenter equality part): if `K ≤ N ∩ Z*(L)`, then
`dim M(L, N) + dim(K ∩ [L, N]) = dim M(L/K, N/K)`. -/
theorem corollary_c2_eq {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (N : LieIdeal k L) (S : LieSubalgebra k L)
    (hNS : IsCompl N.toSubmodule S.toSubmodule) (K : LieIdeal k L) (hKN : K ≤ N)
    (hKepi : K ≤ epicenter k L) :
    Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥(K ⊓ ⁅(⊤ : LieIdeal k L), N⁆) =
      Module.finrank k (PairMultiplier k (L ⧸ K) (N.map K.mkQ)) :=
  finrank_pairMultiplier_add_inf_eq_of_isCompl_of_le_epicenter N S hNS K hKN hKepi

/-- **First part of Theorem 1.3**: if `L = I + J` and `I ∩ J = 0` for Lie ideals `I, J`,
then `dim M(L, I, J) = dim M(L, J) - dim M(J)`. -/
theorem theorem_t5_splitting {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (I J : LieIdeal k L) (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    Module.finrank k (TripleMultiplier k L I J) =
      Module.finrank k (PairMultiplier k L J) - Module.finrank k (SecondHomology k J) :=
  finrank_tripleMultiplier_eq_sub I J hIJ

/-- **Second part of Theorem 1.3**: if in addition `K ≤ J ∩ Z(L)`, then
`dim M(L, I, J) + dim M(J) + dim(K ∩ [L, J]) ≤
dim M(L/K, J/K) + dim M(K) + dim(L/(L^2 + K)) * dim K`. -/
theorem theorem_t5_bound {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (I J : LieIdeal k L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (K : LieIdeal k L) (hKJ : K ≤ J) (hKZ : K ≤ center k L) :
    Module.finrank k (TripleMultiplier k L I J) + Module.finrank k (SecondHomology k J) +
        Module.finrank k ↥(K ⊓ ⁅(⊤ : LieIdeal k L), J⁆) ≤
      Module.finrank k (PairMultiplier k (L ⧸ K) (J.map K.mkQ)) +
        Module.finrank k (SecondHomology k K) +
        Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ K).toSubmodule) * Module.finrank k K := by
  have hsplit := finrank_pairMultiplier_eq_add_of_isCompl I J hIJ
  have hc2 := corollary_c2_le J I.toLieSubalgebra hIJ.symm K hKJ hKZ
  omega

/-- Combined **Theorem 1.3**. -/
theorem theorem_t5 {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (I J : LieIdeal k L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (K : LieIdeal k L) (hKJ : K ≤ J) (hKZ : K ≤ center k L) :
    Module.finrank k (TripleMultiplier k L I J) =
        Module.finrank k (PairMultiplier k L J) - Module.finrank k (SecondHomology k J) ∧
      Module.finrank k (TripleMultiplier k L I J) + Module.finrank k (SecondHomology k J) +
          Module.finrank k ↥(K ⊓ ⁅(⊤ : LieIdeal k L), J⁆) ≤
        Module.finrank k (PairMultiplier k (L ⧸ K) (J.map K.mkQ)) +
          Module.finrank k (SecondHomology k K) +
          Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ K).toSubmodule) * Module.finrank k K :=
  ⟨theorem_t5_splitting I J hIJ, theorem_t5_bound I J hIJ K hKJ hKZ⟩

/-- **Corollary 2.7 (additive form)**: under Theorem 1.3 with `K ≤ J ∩ Z*(L)`,
`dim M(L, I, J) + dim M(J) + dim(K ∩ [L, J]) = dim M(L/K, J/K)`. -/
theorem final_corollary_add {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (I J : LieIdeal k L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (K : LieIdeal k L) (hKJ : K ≤ J) (hKepi : K ≤ epicenter k L) :
    Module.finrank k (TripleMultiplier k L I J) + Module.finrank k (SecondHomology k J) +
        Module.finrank k ↥(K ⊓ ⁅(⊤ : LieIdeal k L), J⁆) =
      Module.finrank k (PairMultiplier k (L ⧸ K) (J.map K.mkQ)) := by
  have hsplit := finrank_pairMultiplier_eq_add_of_isCompl I J hIJ
  have hc2 := corollary_c2_eq J I.toLieSubalgebra hIJ.symm K hKJ hKepi
  omega

/-- **Corollary 2.7**: under Theorem 1.3 with `K ≤ J ∩ Z*(L)`,
`dim M(L, I, J) = dim M(L/K, J/K) - dim(K ∩ [L, J]) - dim M(J)`. -/
theorem final_corollary {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (I J : LieIdeal k L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (K : LieIdeal k L) (hKJ : K ≤ J) (hKepi : K ≤ epicenter k L) :
    Module.finrank k (TripleMultiplier k L I J) =
      Module.finrank k (PairMultiplier k (L ⧸ K) (J.map K.mkQ)) -
        Module.finrank k ↥(K ⊓ ⁅(⊤ : LieIdeal k L), J⁆) -
        Module.finrank k (SecondHomology k J) := by
  have hadd := final_corollary_add I J hIJ K hKJ hKepi
  omega

/-- Left factor ideal `TauCeti.heisenberg ℚ × {0}` inside the product Lie algebra. -/
def heisenbergSqLeftIdeal :
    LieIdeal ℚ (TauCeti.heisenberg ℚ × TauCeti.heisenberg ℚ) where
  __ := (LinearMap.inl ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenberg ℚ)).range
  lie_mem {x y} hy := by
    obtain ⟨a, rfl⟩ := hy
    exact ⟨⁅x.1, a⁆, Prod.ext rfl (lie_zero x.2).symm⟩

/-- Right factor ideal `{0} × TauCeti.heisenberg ℚ` inside the product Lie algebra. -/
def heisenbergSqRightIdeal :
    LieIdeal ℚ (TauCeti.heisenberg ℚ × TauCeti.heisenberg ℚ) where
  __ := (LinearMap.inr ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenberg ℚ)).range
  lie_mem {x y} hy := by
    obtain ⟨b, rfl⟩ := hy
    exact ⟨⁅x.2, b⁆, Prod.ext (lie_zero x.1).symm rfl⟩

/-- Non-vacuity witness for Theorem 1.3 on `TauCeti.heisenberg ℚ × TauCeti.heisenberg ℚ`
with complementary ideals `I = H × 0`, `J = 0 × H`, and nonzero central ideal
`K = 0 × Z(H) ≤ J ∩ Z(L)`. -/
theorem theorem_t5_nonvacuous :
    let L := TauCeti.heisenberg ℚ × TauCeti.heisenberg ℚ
    let I := heisenbergSqLeftIdeal
    let J := heisenbergSqRightIdeal
    let K : LieIdeal ℚ L :=
      { Submodule.map (LinearMap.inr ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenberg ℚ))
          (center ℚ (TauCeti.heisenberg ℚ)).toSubmodule with
        lie_mem := fun {x y} hy ↦ by
          rcases hy with ⟨z, hz, rfl⟩
          refine ⟨0, (center ℚ (TauCeti.heisenberg ℚ)).zero_mem, ?_⟩
          change (0, (0 : TauCeti.heisenberg ℚ)) = ⁅x, (0, z)⁆
          exact Prod.ext (lie_zero x.1).symm
            ((LieModule.mem_maxTrivSubmodule ℚ _ _ _).mp hz x.2).symm }
    IsCompl I.toSubmodule J.toSubmodule ∧
      K ≤ J ∧ K ≤ center ℚ L ∧ K ≠ ⊥ ∧
      Module.finrank ℚ (TripleMultiplier ℚ L I J) = 4 := by
  let L := TauCeti.heisenberg ℚ × TauCeti.heisenberg ℚ
  let I := heisenbergSqLeftIdeal
  let J := heisenbergSqRightIdeal
  let K : LieIdeal ℚ L :=
    { Submodule.map (LinearMap.inr ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenberg ℚ))
        (center ℚ (TauCeti.heisenberg ℚ)).toSubmodule with
      lie_mem := fun {x y} hy ↦ by
        rcases hy with ⟨z, hz, rfl⟩
        refine ⟨0, (center ℚ (TauCeti.heisenberg ℚ)).zero_mem, ?_⟩
        change (0, (0 : TauCeti.heisenberg ℚ)) = ⁅x, (0, z)⁆
        exact Prod.ext (lie_zero x.1).symm
          ((LieModule.mem_maxTrivSubmodule ℚ _ _ _).mp hz x.2).symm }
  have hIJ : IsCompl I.toSubmodule J.toSubmodule := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨a, b⟩ ⟨⟨a', ha⟩, ⟨b', hb⟩⟩
      have ha' : b = 0 := congrArg Prod.snd ha.symm
      have hb' : a = 0 := congrArg Prod.fst hb.symm
      simp [ha', hb']
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨a, b⟩ _
      have ha : (a, (0 : TauCeti.heisenberg ℚ)) ∈ I.toSubmodule := ⟨a, rfl⟩
      have hb : ((0 : TauCeti.heisenberg ℚ), b) ∈ J.toSubmodule := ⟨b, rfl⟩
      have hsum : (a, (0 : TauCeti.heisenberg ℚ)) + ((0 : TauCeti.heisenberg ℚ), b) = (a, b) :=
        Prod.ext (add_zero a) (zero_add b)
      exact hsum ▸ Submodule.add_mem_sup ha hb
  have hKJ : K ≤ J := by
    rintro y ⟨z, _, rfl⟩
    exact ⟨z, rfl⟩
  have hKZ : K ≤ center ℚ L := by
    rintro y ⟨z, hz, rfl⟩
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    exact Prod.ext (lie_zero x.1) ((LieModule.mem_maxTrivSubmodule ℚ _ _ _).mp hz x.2)
  have hKne : K ≠ ⊥ := by
    intro hbot
    have hz : ((0 : TauCeti.heisenberg ℚ), TauCeti.heisenbergZ ℚ) ∈ K := by
      refine ⟨TauCeti.heisenbergZ ℚ, ?_, rfl⟩
      change TauCeti.heisenbergZ ℚ ∈ (center ℚ (TauCeti.heisenberg ℚ)).toSubmodule
      rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, LieSubmodule.mem_bot] at hz
    exact TauCeti.heisenbergZ_ne_zero (congrArg Prod.snd hz)
  have hmul : Module.finrank ℚ (TripleMultiplier ℚ L I J) = 4 := by
    let eI : ↥I ≃ₗ⁅ℚ⁆ TauCeti.heisenberg ℚ :=
      { toFun := fun x ↦ x.1.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl
        invFun := fun a ↦ ⟨(a, 0), ⟨a, rfl⟩⟩
        left_inv := by rintro ⟨_, a, rfl⟩; rfl
        right_inv := fun _ ↦ rfl }
    let eJ : ↥J ≃ₗ⁅ℚ⁆ TauCeti.heisenberg ℚ :=
      { toFun := fun x ↦ x.1.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl
        invFun := fun b ↦ ⟨(0, b), ⟨b, rfl⟩⟩
        left_inv := by rintro ⟨_, b, rfl⟩; rfl
        right_inv := fun _ ↦ rfl }
    have hab : Module.finrank ℚ
        (TauCeti.heisenberg ℚ ⧸ (derivedSeries ℚ (TauCeti.heisenberg ℚ) 1).toSubmodule) = 2 := by
      have hq := Submodule.finrank_quotient_add_finrank
        (derivedSeries ℚ (TauCeti.heisenberg ℚ) 1).toSubmodule
      have hder : Module.finrank ℚ
          (derivedSeries ℚ (TauCeti.heisenberg ℚ) 1).toSubmodule = 1 := by
        rw [TauCeti.derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
          finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := ℚ))]
      rw [hder, TauCeti.finrank_heisenberg] at hq
      change Module.finrank ℚ
        (TauCeti.heisenberg ℚ ⧸ (derivedSeries ℚ (TauCeti.heisenberg ℚ) 1).toSubmodule) + 1 = 3
        at hq
      omega
    have hI_ab : Module.finrank ℚ (↥I ⧸ (derivedSeries ℚ I 1).toSubmodule) = 2 :=
      (LieEquiv.abelianizationCongr eI).toLinearEquiv.finrank_eq.trans hab
    have hJ_ab : Module.finrank ℚ (↥J ⧸ (derivedSeries ℚ J 1).toSubmodule) = 2 :=
      (LieEquiv.abelianizationCongr eJ).toLinearEquiv.finrank_eq.trans hab
    erw [finrank_tripleMultiplier_eq_mul_of_isCompl I J hIJ, hI_ab, hJ_ab]
  exact ⟨hIJ, hKJ, hKZ, hKne, hmul⟩

end GaneaStallingsAndSplittings

end Papers.arxiv_1302_6728
