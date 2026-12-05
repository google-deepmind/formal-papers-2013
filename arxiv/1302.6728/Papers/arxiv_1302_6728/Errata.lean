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

public import PaperLib.Algebra.Lie.Homology.CentralKernelBounds
public import PaperLib.Algebra.Lie.Homology.PairGaneaStallings
public import PaperLib.Algebra.Lie.Homology.PairSplitting
public import PaperLib.Algebra.Lie.Homology.TripleExactSequence
public import Papers.arxiv_1302_6728.NilpotentBounds

import Mathlib.Algebra.Lie.Abelian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Source Discrepancies, Counterexamples, and Repaired Results (`arXiv:1302.6728v2`)

This module formalizes concrete counterexamples and exact mathematical repairs for the five
source discrepancies in `main.tex` (`arXiv:1302.6728v2`, CC BY 3.0),
all proved strictly under standard Lean axioms (`README.md#formalization-notes`):

1. **Equation (1.2) (`main.tex:121`)**: the quoted bound
   `dim M(L) ≤ (1 / 2) * (m - m^2 + 2mn - 2n)` evaluates to `0` when `m = 1`, failing on
   `TauCeti.heisenberg k` (`n = 3`, `m = 1`, `dim M(L) = 2`); proved via
   `yankosky_formula_disproved` and repaired via `yankosky_bound_repaired` /
   `yankosky_bound_repaired_rat` (`dim M(L) ≤ (n - m - 1)(n + m) / 2`).
2. **Equation (1.7) (`main.tex:182`)**: the 6th term of the Ganea--Stallings pair sequence is
   written `L / [L, N]` instead of `N / [L, N]`; disproved for all linear maps on
   `(Fin 2 → k, finTwoAxisIdeal k)` (`pairs_sequence_disproved`) and repaired via
   `pairs_sequence_repaired` and `pairs_sequence_repaired_witness`.
3. **Equation (1.8) (`main.tex:214,218`)**: the first two terms are written `H_3(L, I)` and
   `H_3(L / I, (I + J) / J)` instead of `H_3(L, J)` and `H_3(L / I, (I + J) / I)`; disproved on
   `(Fin 3 → k, ⊥, ⊤)` (`triples_sequence_disproved`) and repaired via
   `triples_sequence_repaired`.
4. **Equation (2.1) (`main.tex:306`)**: the right-hand surjection `M(L, N) ↠ M(L/C, N/C)`
   fails for `(TauCeti.heisenberg k, ⊤, center k L)` (`schurpairs_disproved`); repaired via the
   exact sequence continuing to `C ⧸ [L, C]` (`schurpairs_repaired_exact`) and the dimension
   inequality `dim M(L, N) ≤ dim M(L, C) + dim M(L/C, N/C)` (`schurpairs_dim_repaired`).
5. **Equation (2.2) (`main.tex:310`)**: the surjection `C ⊗ (L / (L^2 + C)) ↠ M(L, C)` fails
   when `dim C ≥ 2`, witnessed on `(Fin 2 → k, ⊤)` (`natural_surjection_disproved`); repaired for
   `dim C = 1` (`natural_surjection_repaired_dim_one`) and in general by including `dim M(C)`
   (`natural_surjection_repaired_general`).

## Source correspondence

* Equation (1.2) (`main.tex:121`): `yankosky_formula_disproved`, `yankosky_bound_repaired`,
  `yankosky_bound_repaired_rat`.
* Equation (1.7) (`main.tex:182`): `pairs_sequence_disproved`, `pairs_sequence_repaired`,
  `pairs_sequence_repaired_witness`.
* Equation (1.8) (`main.tex:214,218`): `triples_sequence_disproved`,
  `triples_sequence_repaired`.
* Equation (2.1) (`main.tex:306`): `schurpairs_disproved`, `schurpairs_repaired_exact`,
  `schurpairs_dim_repaired`.
* Equation (2.2) (`main.tex:310`): `natural_surjection_disproved`,
  `natural_surjection_repaired_dim_one`, `natural_surjection_repaired_general`.
-/

public section

namespace Papers.arxiv_1302_6728

open LieAlgebra CategoryTheory TensorProduct

private lemma finite_pairHomology {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (N : LieIdeal k L) (n : ℕ) :
    Module.Finite k (pairHomology k L N n) :=
  let _ : Module.Finite k ((pairChainComplex k L N).X n) :=
    inferInstanceAs (Module.Finite k (pairChainSubmodule k L N n))
  let _ : Module.Finite k ((pairChainComplex k L N).cycles n) :=
    Module.Finite.of_injective ((pairChainComplex k L N).iCycles n).hom
      ((ModuleCat.mono_iff_injective ((pairChainComplex k L N).iCycles n)).mp inferInstance)
  Module.Finite.of_surjective ((pairChainComplex k L N).homologyπ n).hom
    ((ModuleCat.epi_iff_surjective ((pairChainComplex k L N).homologyπ n)).mp inferInstance)

section YankoskyErratum

/-- Disproof of the formula Equation (1.2) (`main.tex:121`),
`dim M(L) ≤ (1 / 2) * (m - m^2 + 2mn - 2n)`, on the `3`-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg k` (`n = 3`, `m = 1`, `dim M(L) = 2`, whereas the right-hand side is `0`). -/
theorem yankosky_formula_disproved (k : Type*) [Field k] :
    let L := TauCeti.heisenberg k
    LieRing.IsNilpotent L ∧ ¬ IsLieAbelian L ∧
      Module.finrank k L = 3 ∧
      Module.finrank k ↥(derivedSeries k L 1) = 1 ∧
      Module.finrank k (SecondHomology k L) = 2 ∧
      ¬ ((Module.finrank k (SecondHomology k L) : ℚ) ≤
        (1 / 2 : ℚ) * ((Module.finrank k ↥(derivedSeries k L 1) : ℚ) -
          (Module.finrank k ↥(derivedSeries k L 1) : ℚ) ^ 2 +
          2 * (Module.finrank k ↥(derivedSeries k L 1) : ℚ) * (Module.finrank k L : ℚ) -
          2 * (Module.finrank k L : ℚ))) := by
  let L := TauCeti.heisenberg k
  have hnil : LieRing.IsNilpotent L := inferInstance
  have hn : Module.finrank k L = 3 := TauCeti.finrank_heisenberg k
  have hm : Module.finrank k ↥(derivedSeries k L 1) = 1 := by
    change Module.finrank k (derivedSeries k L 1).toSubmodule = 1
    rw [TauCeti.derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
      finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := k))]
  have hmult : Module.finrank k (SecondHomology k L) = 2 := finrank_secondHomology_heisenberg k
  have hnonab : ¬ IsLieAbelian L := by
    intro hab
    have hbot : derivedSeries k L 1 = ⊥ := by
      rw [derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
        lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv]
      exact hab
    have h0 : Module.finrank k ↥(derivedSeries k L 1) = 0 := by
      change Module.finrank k (derivedSeries k L 1).toSubmodule = 0
      rw [hbot, LieSubmodule.bot_toSubmodule, finrank_bot]
    omega
  refine ⟨hnil, hnonab, hn, hm, hmult, ?_⟩
  rw [hn, hm, hmult]
  norm_num

/-- Sharp repair of Equation (1.2) deduced from `niroomand_russo_bound` and
`two_le_finrank_quot_derivedSeries_of_isNilpotent`: for any finite-dimensional nonabelian nilpotent
Lie algebra `L` of dimension `n = dim L` and `m = dim L^2`,
`dim M(L) ≤ (n - m - 1)(n + m) / 2` (which attains equality `2 = 2` on `TauCeti.heisenberg k`). -/
theorem yankosky_bound_repaired {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] (hnonab : ¬ IsLieAbelian L) :
    Module.finrank k (SecondHomology k L) ≤
      (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1) - 1) *
        (Module.finrank k L + Module.finrank k ↥(derivedSeries k L 1)) / 2 := by
  set n := Module.finrank k L
  set m := Module.finrank k ↥(derivedSeries k L 1)
  have hnice := niroomand_russo_bound (k := k) (L := L) hnonab
  have hu2 : 2 ≤ Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) :=
    two_le_finrank_quot_derivedSeries_of_isNilpotent k L hnonab
  have hsum : Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) + m = n :=
    Submodule.finrank_quotient_add_finrank (derivedSeries k L 1).toSubmodule
  have hn_ge : m + 2 ≤ n := by omega
  have hev_l : 2 ∣ (n + m - 2) * (n - m - 1) := by
    rcases Nat.even_or_odd (n - m - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨(n + m - 2) * q, by rw [hq]; ring⟩
    · have hev : 2 ∣ n + m - 2 := by omega
      rcases hev with ⟨p, hp⟩
      exact ⟨p * (n - m - 1), by rw [hp]; ring⟩
  have hev_r : 2 ∣ (n - m - 1) * (n + m) := by
    rcases Nat.even_or_odd (n - m - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨q * (n + m), by rw [hq]; ring⟩
    · have hev : 2 ∣ n + m := by omega
      rcases hev with ⟨p, hp⟩
      exact ⟨(n - m - 1) * p, by rw [hp]; ring⟩
  rcases hev_l with ⟨ql, hql⟩
  rcases hev_r with ⟨qr, hqr⟩
  have hcmp : 2 * ql + 2 ≤ 2 * qr := by
    zify [show 2 ≤ n + m by omega, show m ≤ n by omega, show 1 ≤ n - m by omega,
      show 2 ≤ n by omega] at hql hqr ⊢
    nlinarith [show (2 : ℤ) ≤ (n : ℤ) - (m : ℤ) by omega]
  rw [hql, Nat.mul_div_cancel_left _ two_pos] at hnice
  rw [hqr, Nat.mul_div_cancel_left _ two_pos]
  omega

/-- Rational form of `yankosky_bound_repaired`:
`(dim M(L) : ℚ) ≤ (1 / 2) * (n - m - 1) * (n + m)`. -/
theorem yankosky_bound_repaired_rat {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] (hnonab : ¬ IsLieAbelian L) :
    (Module.finrank k (SecondHomology k L) : ℚ) ≤
      (1 / 2 : ℚ) * ((Module.finrank k L : ℚ) - (Module.finrank k ↥(derivedSeries k L 1) : ℚ) - 1) *
        ((Module.finrank k L : ℚ) + (Module.finrank k ↥(derivedSeries k L 1) : ℚ)) := by
  set n := Module.finrank k L
  set m := Module.finrank k ↥(derivedSeries k L 1)
  have hnat := yankosky_bound_repaired (k := k) (L := L) hnonab
  have hu2 : 2 ≤ Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) :=
    two_le_finrank_quot_derivedSeries_of_isNilpotent k L hnonab
  have hsum : Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) + m = n :=
    Submodule.finrank_quotient_add_finrank (derivedSeries k L 1).toSubmodule
  have hn_ge : m + 2 ≤ n := by omega
  have hev : 2 ∣ (n - m - 1) * (n + m) := by
    rcases Nat.even_or_odd (n - m - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨q * (n + m), by rw [hq]; ring⟩
    · have hev2 : 2 ∣ n + m := by omega
      rcases hev2 with ⟨p, hp⟩
      exact ⟨(n - m - 1) * p, by rw [hp]; ring⟩
  have hq : (((n - m - 1) * (n + m) / 2 : ℕ) : ℚ) =
      (1 / 2 : ℚ) * ((n : ℚ) - (m : ℚ) - 1) * ((n : ℚ) + (m : ℚ)) := by
    rw [Nat.cast_div hev (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n - m),
      Nat.cast_sub (by omega : m ≤ n), Nat.cast_add, Nat.cast_one]
    ring
  rw [← hq]
  exact_mod_cast hnat

end YankoskyErratum

section PairsErratum

section PairsWitness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Disproof of Equation (1.7) (`main.tex:182`) with `L ⧸ [L, N]` in place of `N ⧸ [L, N]`:
on `(Fin 2 → k, finTwoAxisIdeal k)`, no linear maps
`M(L ⧸ N) → L ⧸ [L, N] → L ⧸ L^2 → L ⧸ (L^2 + N) → 0` can make the sequence exact. -/
theorem pairs_sequence_disproved (k : Type*) [Field k] :
    let L := Fin 2 → k
    let N := finTwoAxisIdeal k
    IsLieAbelian L ∧ LieRing.IsNilpotent L ∧ FiniteDimensional k L ∧
      Module.finrank k L = 2 ∧
      Module.finrank k N = 1 ∧
      Module.finrank k (L ⧸ ⁅(⊤ : LieIdeal k L), N⁆.toSubmodule) = 2 ∧
      Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) = 2 ∧
      Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ N).toSubmodule) = 1 ∧
      ¬ ∃ (f₁ : SecondHomology k (L ⧸ N) →ₗ[k] (L ⧸ ⁅(⊤ : LieIdeal k L), N⁆.toSubmodule))
          (f₂ : (L ⧸ ⁅(⊤ : LieIdeal k L), N⁆.toSubmodule) →ₗ[k]
            (L ⧸ (derivedSeries k L 1).toSubmodule))
          (f₃ : (L ⧸ (derivedSeries k L 1).toSubmodule) →ₗ[k]
            (L ⧸ (derivedSeries k L 1 ⊔ N).toSubmodule)),
          Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧ Function.Surjective f₃ := by
  let L := Fin 2 → k
  let N := finTwoAxisIdeal k
  have hab : IsLieAbelian L := Ring.instIsLieAbelian
  have hnil : LieRing.IsNilpotent L := inferInstance
  have hfin : FiniteDimensional k L := inferInstance
  have hn : Module.finrank k L = 2 := Module.finrank_fin_fun k
  have hN : Module.finrank k N = 1 := finrank_finTwoAxisIdeal k
  have hbr : Module.finrank k (L ⧸ ⁅(⊤ : LieIdeal k L), N⁆.toSubmodule) = 2 :=
    finrank_quot_bracket_finTwoAxisIdeal k
  have hder : derivedSeries k L 1 = ⊥ := by
    rw [derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
      lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv]
    exact hab
  have hab_dim : Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) = 2 := by
    rw [hder, LieSubmodule.bot_toSubmodule, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, hn]
  have hsup_dim : Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ N).toSubmodule) = 1 := by
    rw [hder, bot_sup_eq]
    have hq := Submodule.finrank_quotient_add_finrank N.toSubmodule
    change Module.finrank k (L ⧸ (N : LieIdeal k L).toSubmodule) +
      Module.finrank k N.toSubmodule = Module.finrank k L at hq
    have hN' : Module.finrank k N.toSubmodule = 1 := hN
    rw [hn, hN'] at hq
    omega
  refine ⟨hab, hnil, hfin, hn, hN, hbr, hab_dim, hsup_dim, ?_⟩
  rintro ⟨f₁, f₂, f₃, h12, h23, h3_surj⟩
  have hq_dim : Module.finrank k (L ⧸ N) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank N.toSubmodule
    change Module.finrank k (L ⧸ N) + Module.finrank k N.toSubmodule = Module.finrank k L at hq
    have hN' : Module.finrank k N.toSubmodule = 1 := hN
    rw [hn, hN'] at hq
    omega
  have hM_dim : Module.finrank k (SecondHomology k (L ⧸ N)) = 0 := by
    have hle := finrank_secondHomology_le k (L ⧸ N)
    rw [hq_dim] at hle
    omega
  have hM_sub : Subsingleton (SecondHomology k (L ⧸ N)) :=
    (Module.finrank_zero_iff (R := k)).mp hM_dim
  have hf₁ : LinearMap.range f₁ = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  have hker₂ : LinearMap.ker f₂ = ⊥ := h12.linearMap_ker_eq.trans hf₁
  have hrange₂_dim : Module.finrank k (LinearMap.range f₂) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f₂
    rw [hker₂, finrank_bot, add_zero, hbr] at hrn
    exact hrn
  have hrange₂_top : LinearMap.range f₂ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrange₂_dim.trans hab_dim.symm)
  have hker₃ : LinearMap.ker f₃ = ⊤ := h23.linearMap_ker_eq.trans hrange₂_top
  have hrn₃ := LinearMap.finrank_range_add_finrank_ker f₃
  rw [LinearMap.range_eq_top.mpr h3_surj, hker₃, finrank_top, finrank_top, hab_dim, hsup_dim]
    at hrn₃
  omega

/-- Concrete dimension witness for the repaired sequence (`pairs_sequence_repaired`) on
`(Fin 2 → k, finTwoAxisIdeal k)`: `dim(N ⧸ [L, N]) = 1`, `dim(L ⧸ L^2) = 2`,
`dim(L ⧸ (L^2 + N)) = 1`. -/
theorem pairs_sequence_repaired_witness (k : Type*) [Field k] :
    let L := Fin 2 → k
    let N := finTwoAxisIdeal k
    Module.finrank k (pairHomology k L N 1) = 1 ∧
      Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) = 2 ∧
      Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ N).toSubmodule) = 1 := by
  let L := Fin 2 → k
  let N := finTwoAxisIdeal k
  have hab : IsLieAbelian L := Ring.instIsLieAbelian
  have hder : derivedSeries k L 1 = ⊥ := by
    rw [derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
      lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv]
    exact hab
  refine ⟨finrank_pairHomology_one_finTwoAxisIdeal k, ?_, ?_⟩
  · rw [hder, LieSubmodule.bot_toSubmodule, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq,
      Module.finrank_fin_fun]
  · rw [hder, bot_sup_eq]
    have hq := Submodule.finrank_quotient_add_finrank N.toSubmodule
    change Module.finrank k (L ⧸ N.toSubmodule) + Module.finrank k N.toSubmodule =
      Module.finrank k L at hq
    have hN : Module.finrank k N.toSubmodule = 1 := finrank_finTwoAxisIdeal k
    have hn : Module.finrank k L = 2 := Module.finrank_fin_fun k
    rw [hN, hn] at hq
    change Module.finrank k (L ⧸ N.toSubmodule) = 1
    omega

end PairsWitness

/-- Repair of Equation (1.7): the 8-term Ganea--Stallings long exact sequence
`H_3(L) → H_3(L/N) → M(L, N) → M(L) → M(L/N) → N/[L, N] → L/L^2 → L/(L^2 + N) → 0`
(with `N ⧸ [L, N]` in place of `L ⧸ [L, N]`). -/
theorem pairs_sequence_repaired {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (N : LieIdeal R L) :
    (pairLongExactSequence R L N).Exact ∧
      Function.Exact (secondHomologyMap N.mkQ) (secondHomologyToPairBracketQuot R L N) ∧
      Function.Exact (secondHomologyToPairBracketQuot R L N)
        (pairBracketQuotToAbelianization R L N) ∧
      Function.Exact (pairBracketQuotToAbelianization R L N)
        N.mkQ.abelianizationMap.toLinearMap ∧
      Function.Surjective N.mkQ.abelianizationMap.toLinearMap :=
  ⟨pairLongExactSequence_exact R L N,
   exact_secondHomologyMap_secondHomologyToPairBracketQuot R L N,
   exact_secondHomologyToPairBracketQuot_pairBracketQuotToAbelianization R L N,
   exact_pairBracketQuotToAbelianization_abelianizationMap R L N,
   abelianizationMap_mkQ_surjective R L N⟩

end PairsErratum

section TriplesErratum

section TriplesWitness

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma ceAdAction_eq_zero_of_isLieAbelian {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsLieAbelian L] (n : ℕ) (x : L) : ceAdAction R L n x = 0 := by
  refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
  rw [LinearMap.compAlternatingMap_apply, LinearMap.zero_compAlternatingMap, zero_apply,
    ceAdAction_ιMulti]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [trivial_lie_zero]
  exact (exteriorPower.ιMulti R n).map_coord_zero i (Function.update_self i 0 v)

private lemma ceChainDiff_eq_zero_of_isLieAbelian {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsLieAbelian L] : ∀ n : ℕ, ceChainDiff R L n = 0
  | 0 => ceChainDiff_zero
  | n + 1 => by
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
    rw [LinearMap.compAlternatingMap_apply, LinearMap.zero_compAlternatingMap, zero_apply,
      ceChainDiff_succ_ιMulti, ceAdAction_eq_zero_of_isLieAbelian (n + 1) (v 0),
      ceChainDiff_eq_zero_of_isLieAbelian n, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero, sub_zero]

/-- Disproof of Equation (1.8) (`main.tex:214,218`), where the first two terms are written
`H_3(L, I) → H_3(L/I, (I+J)/J) → M(L, I, J)` instead of
`H_3(L, J) → H_3(L/I, (I+J)/I) → M(L, I, J)`:
on `(Fin 3 → k, ⊥, ⊤)`, `H_3(L, I) = 0` and `M(L, I, J) = 0` while
`H_3(L/I, (I+J)/I) ≃ ⋀^3 k^3 ≠ 0`, so no linear maps `f₁ : H_3(L, I) → H_3(L/I, (I+J)/I)` and
`f₂ : H_3(L/I, (I+J)/I) → M(L, I, J)` can be exact at `H_3(L/I, (I+J)/I)`. -/
theorem triples_sequence_disproved (k : Type*) [Field k] :
    let L := Fin 3 → k
    let I : LieIdeal k L := ⊥
    let J : LieIdeal k L := ⊤
    IsLieAbelian L ∧ LieRing.IsNilpotent L ∧ FiniteDimensional k L ∧
      Subsingleton (pairHomology k L I 3) ∧
      Nontrivial (pairHomology k (L ⧸ I) (J.map I.mkQ) 3) ∧
      Subsingleton (TripleMultiplier k L I J) ∧
      ¬ ∃ (f₁ : pairHomology k L I 3 →ₗ[k] pairHomology k (L ⧸ I) (J.map I.mkQ) 3)
          (f₂ : pairHomology k (L ⧸ I) (J.map I.mkQ) 3 →ₗ[k] TripleMultiplier k L I J),
          Function.Exact f₁ f₂ := by
  let L := Fin 3 → k
  let I : LieIdeal k L := ⊥
  let J : LieIdeal k L := ⊤
  have hab : IsLieAbelian L := Ring.instIsLieAbelian
  have hnil : LieRing.IsNilpotent L := inferInstance
  have hfin : FiniteDimensional k L := inferInstance
  have hH3I : Subsingleton (pairHomology k L I 3) := by
    have hX : Subsingleton (pairChainSubmodule k L I 3) := by
      rw [pairChainSubmodule_bot]; infer_instance
    have hC : Subsingleton ((pairChainComplex k L I).cycles 3) :=
      ⟨fun a b ↦ ((ModuleCat.mono_iff_injective
        ((pairChainComplex k L I).iCycles 3)).mp inferInstance) (hX.elim _ _)⟩
    exact ((ModuleCat.epi_iff_surjective
      ((pairChainComplex k L I).homologyπ 3)).mp inferInstance).subsingleton
  have hTM : Subsingleton (TripleMultiplier k L I J) := by
    have hX : Subsingleton (tripleChainSubmodule k L I J 2) := by
      have hbot : tripleChainSubmodule k L I J 2 = ⊥ := by
        rw [tripleChainSubmodule_def, pairChainSubmodule_bot, bot_inf_eq]
      rw [hbot]; infer_instance
    have hC : Subsingleton ((tripleChainComplex k L I J).cycles 2) :=
      ⟨fun a b ↦ ((ModuleCat.mono_iff_injective
        ((tripleChainComplex k L I J).iCycles 2)).mp inferInstance) (hX.elim _ _)⟩
    exact ((ModuleCat.epi_iff_surjective
      ((tripleChainComplex k L I J).homologyπ 2)).mp inferInstance).subsingleton
  have hQ_ab : IsLieAbelian (L ⧸ I) := ⟨fun u v ↦ by
    obtain ⟨x, rfl⟩ := I.surjective_mkQ u
    obtain ⟨y, rfl⟩ := I.surjective_mkQ v
    rw [← LieHom.map_lie, trivial_lie_zero, map_zero]⟩
  have hH3_nontriv : Nontrivial (pairHomology k (L ⧸ I) (J.map I.mkQ) 3) := by
    let Q := L ⧸ I
    let N' := J.map I.mkQ
    have hN'_top : N' = ⊤ := eq_top_iff.mpr fun q _ ↦
      let ⟨x, hx⟩ := I.surjective_mkQ q; hx ▸ LieIdeal.mem_map trivial
    have hd_out : (pairChainComplex k Q N').d 3 2 = 0 := by
      rw [pairChainComplex_d]
      refine ModuleCat.hom_ext <| LinearMap.ext fun w ↦ Subtype.ext ?_
      change (pairChainDiff k Q N' 2 w).1 = 0
      rw [coe_pairChainDiff, ceChainDiff_eq_zero_of_isLieAbelian 2, LinearMap.zero_apply]
    have hd_in : ((pairChainComplex k Q N').sc' 4 3 2).f = 0 := by
      change (pairChainComplex k Q N').d 4 3 = 0
      rw [pairChainComplex_d]
      refine ModuleCat.hom_ext <| LinearMap.ext fun w ↦ Subtype.ext ?_
      change (pairChainDiff k Q N' 3 w).1 = 0
      rw [coe_pairChainDiff, ceChainDiff_eq_zero_of_isLieAbelian 3, LinearMap.zero_apply]
    let eH : pairHomology k Q N' 3 ≃ₗ[k] pairChainSubmodule k Q N' 3 :=
      ((pairChainComplex k Q N').isoHomologyι 3 2 (by simp) hd_out ≪≫
        (pairChainComplex k Q N').opcyclesIsoSc' 4 3 2 (by simp) (by simp) ≪≫
        ShortComplex.opcyclesIsoX₂ _ hd_in).toLinearEquiv
    let eBot : Q ≃ₗ[k] L :=
      { I.toSubmodule.liftQ LinearMap.id (fun x hx ↦ by
          rw [LinearMap.mem_ker, LinearMap.id_apply]
          exact (LieSubmodule.mem_bot (x := x)).mp hx) with
        invFun := I.mkQ
        left_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := I.surjective_mkQ q
          rfl
        right_inv := fun _ ↦ rfl }
    have hX_top : pairChainSubmodule k Q N' 3 = ⊤ := by
      rw [hN'_top]
      exact pairChainSubmodule_top_succ k Q 2
    let e3 : pairHomology k Q N' 3 ≃ₗ[k] ⋀[k]^3 Q :=
      eH.trans ((LinearEquiv.ofEq _ _ hX_top).trans Submodule.topEquiv)
    let detLin : ⋀[k]^3 Q →ₗ[k] k :=
      exteriorPower.alternatingMapLinearEquiv
        ((Matrix.detRowAlternating : L [⋀^Fin 3]→ₗ[k] k).compLinearMap eBot.toLinearMap)
    let w₀ : ⋀[k]^3 Q :=
      exteriorPower.ιMulti k 3 (fun i ↦ eBot.symm (Pi.single i (1 : k)))
    have hw₀ : w₀ ≠ 0 := by
      intro h0
      have h1 : detLin w₀ = (1 : k) := by
        change exteriorPower.alternatingMapLinearEquiv
          ((Matrix.detRowAlternating : L [⋀^Fin 3]→ₗ[k] k).compLinearMap eBot.toLinearMap)
          (exteriorPower.ιMulti k 3 (fun i ↦ eBot.symm (Pi.single i (1 : k)))) = 1
        rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
          AlternatingMap.compLinearMap_apply]
        have hfun : (fun i ↦ eBot.toLinearMap (eBot.symm (Pi.single i (1 : k)))) =
            (1 : Matrix (Fin 3) (Fin 3) k) := by
          ext i j
          simp [Matrix.one_apply, Pi.single_apply, eq_comm]
        change Matrix.detRowAlternating
          (fun i ↦ eBot.toLinearMap (eBot.symm (Pi.single i (1 : k)))) = 1
        rw [hfun]
        exact Matrix.det_one
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have _ : Nontrivial (⋀[k]^3 Q) := ⟨w₀, 0, hw₀⟩
    exact e3.symm.injective.nontrivial
  refine ⟨hab, hnil, hfin, hH3I, hH3_nontriv, hTM, ?_⟩
  rintro ⟨f₁, f₂, hex⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (pairHomology k (L ⧸ I) (J.map I.mkQ) 3)
  have hx0 : x = 0 := by
    have hf₂ : f₂ x = 0 := hTM.elim _ _
    obtain ⟨a, ha⟩ := (hex x).mp hf₂
    rw [hH3I.elim a 0, map_zero] at ha
    exact ha.symm
  have hy0 : y = 0 := by
    have hf₂ : f₂ y = 0 := hTM.elim _ _
    obtain ⟨b, hb⟩ := (hex y).mp hf₂
    rw [hH3I.elim b 0, map_zero] at hb
    exact hb.symm
  exact hxy (hx0.trans hy0.symm)

end TriplesWitness

/-- Repair of Equation (1.8) (`main.tex:214,218`): the 8-term exact sequence of a triple
`(L, I, J)` begins with `H_3(L, J) → H_3(L ⧸ I, (I + J) / I) → M(L, I, J) → ...` rather than
`H_3(L, I) → H_3(L ⧸ I, (I + J) / J) → M(L, I, J)`. -/
theorem triples_sequence_repaired {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (I J : LieIdeal k L) :
    (tripleLongExactSequence k L I J).Exact ∧
      Function.Exact (HomologicalComplex.homologyMap (tripleQuotMap k L I J) 3).hom
        (tripleDelta k L I J 2).hom ∧
      Function.Exact (tripleDelta k L I J 2).hom (tripleMultiplierToPairMultiplier k L I J) ∧
      Function.Exact (tripleMultiplierToPairMultiplier k L I J)
        (tripleQuotMultiplierMap k L I J) ∧
      Function.Exact (tripleQuotMultiplierMap k L I J)
        (triplePairMultiplierToBracketQuot k L I J) ∧
      Function.Exact (triplePairMultiplierToBracketQuot k L I J)
        (tripleBracketQuotToPairBracketQuot k L I J) ∧
      Function.Exact (tripleBracketQuotToPairBracketQuot k L I J)
        (pairBracketQuotToTripleQuotBracket k L I J) ∧
      Function.Surjective (pairBracketQuotToTripleQuotBracket k L I J) :=
  ⟨tripleLongExactSequence_exact k L I J,
   exact_tripleQuotMap_tripleDelta_three k L I J,
   exact_tripleDelta_tripleMultiplierToPairMultiplier k L I J,
   exact_tripleMultiplierToPairMultiplier_tripleQuotMultiplierMap k L I J,
   exact_tripleQuotMultiplierMap_triplePairMultiplierToBracketQuot k L I J,
   exact_triplePairMultiplierToBracketQuot_tripleBracketQuotToPairBracketQuot k L I J,
   exact_tripleBracketQuotToPairBracketQuot_pairBracketQuotToTripleQuotBracket k L I J,
   pairBracketQuotToTripleQuotBracket_surjective k L I J⟩

end TriplesErratum

section SchurPairsErratum

/-- Disproof of Equation (2.1) (`main.tex:306`),
`M(L, C) → M(L, N) → M(L/C, N/C) → 0` for `C ≤ Z(N)`:
on `(TauCeti.heisenberg k, ⊤, center k L)`, `C ≤ Z(N)` holds, `dim M(L, N) = 2`,
`dim M(L/C, N/C) = 1`, yet `tripleQuotMultiplierMap k L C N : M(L, N) → M(L/C, N/C)`
is zero and hence not surjective. -/
theorem schurpairs_disproved (k : Type*) [Field k] :
    let L := TauCeti.heisenberg k
    let N : LieIdeal k L := ⊤
    let C : LieIdeal k L := center k L
    LieRing.IsNilpotent L ∧ ¬ IsLieAbelian L ∧ C ≤ N ∧ C ≤ center k L ∧
      (∀ c ∈ C, ∀ n ∈ N, ⁅c, n⁆ = 0) ∧
      Module.finrank k (PairMultiplier k L N) = 2 ∧
      Module.finrank k (PairMultiplier k (L ⧸ C) (N.map C.mkQ)) = 1 ∧
      ¬ Function.Surjective (tripleQuotMultiplierMap k L C N) := by
  let L := TauCeti.heisenberg k
  let N : LieIdeal k L := ⊤
  let C : LieIdeal k L := center k L
  have hnil : LieRing.IsNilpotent L := inferInstance
  have hnonab : ¬ IsLieAbelian L := by
    intro hab
    have hbot : derivedSeries k L 1 = ⊥ := by
      rw [derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
        lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv]
      exact hab
    have hz : TauCeti.heisenbergZ k ∈ derivedSeries k L 1 := by
      rw [← LieSubmodule.mem_toSubmodule,
        TauCeti.derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, LieSubmodule.mem_bot] at hz
    exact TauCeti.heisenbergZ_ne_zero hz
  have hCN : C ≤ N := le_top
  have hCZ : C ≤ center k L := le_rfl
  have hcentN : ∀ c ∈ C, ∀ n ∈ N, ⁅c, n⁆ = 0 := fun c hc n _ ↦ by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L c).mp hc n, neg_zero]
  have hMN : Module.finrank k (PairMultiplier k L N) = 2 := by
    rw [(pairMultiplierTopEquiv k L).finrank_eq, finrank_secondHomology_heisenberg k]
  have hN_map : N.map C.mkQ = ⊤ := eq_top_iff.mpr fun q _ ↦
    let ⟨x, hx⟩ := C.surjective_mkQ q; hx ▸ LieIdeal.mem_map trivial
  have hC_dim : Module.finrank k C.toSubmodule = 1 := by
    rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ,
      finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := k))]
  have hQ_dim : Module.finrank k (L ⧸ C) = 2 := by
    have hq := Submodule.finrank_quotient_add_finrank C.toSubmodule
    rw [hC_dim, TauCeti.finrank_heisenberg] at hq
    change Module.finrank k (L ⧸ C) + 1 = 3 at hq
    omega
  have hder_eq_C : derivedSeries k L 1 = C := by
    apply LieSubmodule.toSubmodule_injective
    rw [TauCeti.derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
      TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]
  have hQ_ab : IsLieAbelian (L ⧸ C) := ⟨fun u v ↦ by
    obtain ⟨x, rfl⟩ := C.surjective_mkQ u
    obtain ⟨y, rfl⟩ := C.surjective_mkQ v
    rw [← LieHom.map_lie, C.mkQ_eq_zero, ← hder_eq_C]
    exact bracket_mem_derivedSeries_one k L x y⟩
  have hMQ : Module.finrank k (PairMultiplier k (L ⧸ C) (N.map C.mkQ)) = 1 := by
    rw [hN_map, (pairMultiplierTopEquiv k (L ⧸ C)).finrank_eq,
      (finrank_secondHomology_eq_iff_isLieAbelian k (L ⧸ C)).mpr hQ_ab, hQ_dim]
  refine ⟨hnil, hnonab, hCN, hCZ, hcentN, hMN, hMQ, ?_⟩
  intro hsurj
  let _ : Module.Finite k (pairHomology k (L ⧸ C) (N.map C.mkQ) 2) :=
    finite_pairHomology (N.map C.mkQ) 2
  let _ : Module.Finite k (pairHomology k L N 2) := finite_pairHomology N 2
  have hex1 := exact_tripleQuotMultiplierMap_triplePairMultiplierToBracketQuot k L C N
  have hex2 := exact_triplePairMultiplierToBracketQuot_tripleBracketQuotToPairBracketQuot k L C N
  let δ := triplePairMultiplierToBracketQuot k L C N
  let ι := tripleBracketQuotToPairBracketQuot k L C N
  have hι_zero : ι = 0 := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [tripleBracketQuotToPairBracketQuot_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule]
    have hbr_N : ⁅(⊤ : LieIdeal k L), N⁆ = derivedSeries k L 1 := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    rw [hbr_N, hder_eq_C]
    exact hz.1
  have hδ_surj : Function.Surjective δ := by
    intro y
    have hy : y ∈ LinearMap.ker ι := by rw [hι_zero, LinearMap.ker_zero]; trivial
    exact (hex2 y).mp hy
  have hδ_zero : δ = 0 := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨p, hp⟩ := hsurj q
    rw [← hp]
    exact (hex1 (tripleQuotMultiplierMap k L C N p)).mpr ⟨p, rfl⟩
  have hcod_dim : Module.finrank k
      (↥(C ⊓ N) ⧸
        ((⁅(⊤ : LieIdeal k L), C ⊓ N⁆ ⊔ ⁅C, N⁆).toSubmodule.comap
          (C ⊓ N).toSubmodule.subtype)) = 1 := by
    have hinf : C ⊓ N = C := inf_of_le_left hCN
    have hbot : ⁅(⊤ : LieIdeal k L), C ⊓ N⁆ ⊔ ⁅C, N⁆ = ⊥ := by
      rw [hinf, sup_eq_bot_iff]
      refine ⟨lie_top_center_heisenberg_eq_bot k, ?_⟩
      rw [LieSubmodule.lie_eq_bot_iff]
      intro c hc n hn
      exact hcentN c hc n hn
    rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.comap_bot, Submodule.ker_subtype,
      (Submodule.quotEquivOfEqBot _ rfl).finrank_eq]
    rw [hinf]
    exact hC_dim
  have hrange_zero : LinearMap.range δ = ⊥ := by rw [hδ_zero, LinearMap.range_zero]
  rw [LinearMap.range_eq_top.mpr hδ_surj] at hrange_zero
  have h0 : Module.finrank k
      (↥(C ⊓ N) ⧸
        ((⁅(⊤ : LieIdeal k L), C ⊓ N⁆ ⊔ ⁅C, N⁆).toSubmodule.comap
          (C ⊓ N).toSubmodule.subtype)) = 0 := by
    rw [← finrank_top (R := k), hrange_zero, finrank_bot]
  omega

/-- Canonical equivalence `TripleMultiplier R L C N ≃ₗ[R] PairMultiplier R L C` when `C ≤ N`. -/
noncomputable def tripleMultiplierEquivPairMultiplierOfLe {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {C N : LieIdeal R L} (hCN : C ≤ N) :
    TripleMultiplier R L C N ≃ₗ[R] PairMultiplier R L C := by
  have heq : ∀ n : ℕ, tripleChainSubmodule R L C N n = pairChainSubmodule R L C n := fun n ↦ by
    rw [tripleChainSubmodule_def, inf_eq_left]
    intro w hw
    rw [mem_pairChainSubmodule_iff] at hw ⊢
    let qMap : (L ⧸ C) →ₗ⁅R⁆ (L ⧸ N) := C.liftQ N.mkQ (fun x hx ↦ by
      rw [LieHom.mem_ker, N.mkQ_eq_zero]; exact hCN hx)
    have hcomp : qMap.toLinearMap.comp C.mkQ.toLinearMap = N.mkQ.toLinearMap := by
      ext x
      change C.liftQ N.mkQ _ (C.mkQ x) = N.mkQ x
      rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]
    rw [← hcomp, exteriorPower.map_comp, LinearMap.comp_apply, hw, map_zero]
  let φ : tripleChainComplex R L C N ≅ pairChainComplex R L C :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ LinearEquiv.toModuleIso (LinearEquiv.ofEq _ _ (heq n)))
      (fun i j hij ↦ by
        rcases eq_or_ne (j + 1) i with rfl | hne
        · rw [tripleChainComplex_d, pairChainComplex_d]
          exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
        · rw [(tripleChainComplex R L C N).shape i j hne, (pairChainComplex R L C).shape i j hne,
            Limits.zero_comp, Limits.comp_zero])
  exact ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) 2).mapIso
    φ).toLinearEquiv

/-- Canonical equivalence `(C ∩ N) ⧸ ([L, C ∩ N] + [C, N]) ≃ₗ[R] C ⧸ [L, C]` when `C ≤ N`. -/
noncomputable def tripleBracketQuotEquivPairBracketQuotOfLe {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {C N : LieIdeal R L} (hCN : C ≤ N) :
    (↥(C ⊓ N) ⧸
        ((⁅(⊤ : LieIdeal R L), C ⊓ N⁆ ⊔ ⁅C, N⁆).toSubmodule.comap (C ⊓ N).toSubmodule.subtype))
      ≃ₗ[R]
    (↥C ⧸ (⁅(⊤ : LieIdeal R L), C⁆.toSubmodule.comap C.toSubmodule.subtype)) := by
  have hinf : C ⊓ N = C := inf_of_le_left hCN
  have hbr : ⁅(⊤ : LieIdeal R L), C ⊓ N⁆ ⊔ ⁅C, N⁆ = ⁅(⊤ : LieIdeal R L), C⁆ := by
    rw [hinf, sup_eq_left, LieSubmodule.lie_le_iff]
    intro c hc n _
    rw [← lie_skew]
    exact (⁅(⊤ : LieIdeal R L), C⁆).neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top n) hc)
  let S₁ : Submodule R ↥(C ⊓ N) :=
    (⁅(⊤ : LieIdeal R L), C ⊓ N⁆ ⊔ ⁅C, N⁆).toSubmodule.comap (C ⊓ N).toSubmodule.subtype
  let S₂ : Submodule R ↥C :=
    ⁅(⊤ : LieIdeal R L), C⁆.toSubmodule.comap C.toSubmodule.subtype
  let fwd0 : ↥(C ⊓ N) →ₗ[R] ↥C :=
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bwd0 : ↥C →ₗ[R] ↥(C ⊓ N) :=
    { toFun := fun x ↦ ⟨x.1, x.2, hCN x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fwd : (↥(C ⊓ N) ⧸ S₁) →ₗ[R] (↥C ⧸ S₂) := Submodule.mapQ S₁ S₂ fwd0 fun x hx ↦ by
    change (fwd0 x).1 ∈ ⁅(⊤ : LieIdeal R L), C⁆
    change x.1 ∈ ⁅(⊤ : LieIdeal R L), C ⊓ N⁆ ⊔ ⁅C, N⁆ at hx
    rw [← hbr]
    exact hx
  let bwd : (↥C ⧸ S₂) →ₗ[R] (↥(C ⊓ N) ⧸ S₁) := Submodule.mapQ S₂ S₁ bwd0 fun x hx ↦ by
    change (bwd0 x).1 ∈ ⁅(⊤ : LieIdeal R L), C ⊓ N⁆ ⊔ ⁅C, N⁆
    change x.1 ∈ ⁅(⊤ : LieIdeal R L), C⁆ at hx
    rw [hbr]
    exact hx
  refine { fwd with invFun := bwd, left_inv := fun q ↦ ?_, right_inv := fun q ↦ ?_ }
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl

/-- Exact-sequence repair of Equation (2.1): for any ideals `C ≤ N` of a Lie algebra `L` over
a field `k`, there is a 5-term exact sequence
`M(L, C) → M(L, N) → M(L ⧸ C, N / C) → C ⧸ [L, C] → N ⧸ [L, N]` (with `M(L, C)` identified with
`TripleMultiplier k L C N` and `C ⧸ [L, C]` identified with `(C ∩ N) ⧸ ([L, C ∩ N] + [C, N])`). -/
theorem schurpairs_repaired_exact {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (C N : LieIdeal k L) (hCN : C ≤ N) :
    let α : PairMultiplier k L C →ₗ[k] PairMultiplier k L N :=
      (tripleMultiplierToPairMultiplier k L C N).comp
        (tripleMultiplierEquivPairMultiplierOfLe hCN).symm.toLinearMap
    let β : PairMultiplier k L N →ₗ[k] PairMultiplier k (L ⧸ C) (N.map C.mkQ) :=
      tripleQuotMultiplierMap k L C N
    let γ : PairMultiplier k (L ⧸ C) (N.map C.mkQ) →ₗ[k]
        (↥C ⧸ (⁅(⊤ : LieIdeal k L), C⁆.toSubmodule.comap C.toSubmodule.subtype)) :=
      (tripleBracketQuotEquivPairBracketQuotOfLe hCN).toLinearMap.comp
        (triplePairMultiplierToBracketQuot k L C N)
    let δ : (↥C ⧸ (⁅(⊤ : LieIdeal k L), C⁆.toSubmodule.comap C.toSubmodule.subtype)) →ₗ[k]
        (↥N ⧸ (⁅(⊤ : LieIdeal k L), N⁆.toSubmodule.comap N.toSubmodule.subtype)) :=
      (tripleBracketQuotToPairBracketQuot k L C N).comp
        (tripleBracketQuotEquivPairBracketQuotOfLe hCN).symm.toLinearMap
    Function.Exact α β ∧ Function.Exact β γ ∧ Function.Exact γ δ := by
  intro α β γ δ
  let e₁ := tripleMultiplierEquivPairMultiplierOfLe hCN
  let e₂ := tripleBracketQuotEquivPairBracketQuotOfLe hCN
  refine ⟨?_, ?_, ?_⟩
  · exact Function.Exact.of_ladder_linearEquiv_of_exact
      (e₁ := e₁) (e₂ := LinearEquiv.refl k _) (e₃ := LinearEquiv.refl k _)
      (by ext x; simp [α, e₁]) (by ext x; rfl)
      (exact_tripleMultiplierToPairMultiplier_tripleQuotMultiplierMap k L C N)
  · exact Function.Exact.of_ladder_linearEquiv_of_exact
      (e₁ := LinearEquiv.refl k _) (e₂ := LinearEquiv.refl k _) (e₃ := e₂)
      (by ext x; rfl) (by ext x; rfl)
      (exact_tripleQuotMultiplierMap_triplePairMultiplierToBracketQuot k L C N)
  · exact Function.Exact.of_ladder_linearEquiv_of_exact
      (e₁ := LinearEquiv.refl k _) (e₂ := e₂) (e₃ := LinearEquiv.refl k _)
      (by ext x; rfl) (by ext x; simp [δ, e₂])
      (exact_triplePairMultiplierToBracketQuot_tripleBracketQuotToPairBracketQuot k L C N)

/-- Dimension inequality repair of Equation (2.1): for any finite-dimensional Lie algebra `L`
and ideals `C ≤ N`, `dim M(L, N) ≤ dim M(L, C) + dim M(L ⧸ C, N / C)`. -/
theorem schurpairs_dim_repaired {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (C N : LieIdeal k L) (hCN : C ≤ N) :
    Module.finrank k (PairMultiplier k L N) ≤
      Module.finrank k (PairMultiplier k L C) +
        Module.finrank k (PairMultiplier k (L ⧸ C) (N.map C.mkQ)) := by
  let _ : Module.Finite k (PairMultiplier k L C) := finite_pairHomology C 2
  let _ : Module.Finite k (PairMultiplier k L N) := finite_pairHomology N 2
  let _ : Module.Finite k (PairMultiplier k (L ⧸ C) (N.map C.mkQ)) :=
    finite_pairHomology (N.map C.mkQ) 2
  have hex := (schurpairs_repaired_exact C N hCN).1
  have hrn := LinearMap.finrank_range_add_finrank_ker (tripleQuotMultiplierMap k L C N)
  rw [hex.linearMap_ker_eq] at hrn
  have h1 : Module.finrank k (LinearMap.range (tripleQuotMultiplierMap k L C N)) ≤
      Module.finrank k (PairMultiplier k (L ⧸ C) (N.map C.mkQ)) :=
    Submodule.finrank_le (LinearMap.range (tripleQuotMultiplierMap k L C N))
  have h2 : Module.finrank k (LinearMap.range ((tripleMultiplierToPairMultiplier k L C N).comp
      (tripleMultiplierEquivPairMultiplierOfLe hCN).symm.toLinearMap)) ≤
      Module.finrank k (PairMultiplier k L C) :=
    LinearMap.finrank_range_le ((tripleMultiplierToPairMultiplier k L C N).comp
      (tripleMultiplierEquivPairMultiplierOfLe hCN).symm.toLinearMap)
  omega

end SchurPairsErratum

section NaturalSurjectionErratum

section NaturalWitness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Disproof of Equation (2.2) (`main.tex:310`): `C ⊗ (L ⧸ (L^2 + C)) → M(L, C)` fails to be
surjective when `dim C ≥ 2`. On `(Fin 2 → k, ⊤)`, `C ≤ center k L`,
`dim (C ⊗ (L ⧸ (L^2 + C))) = 0`, yet `dim M(L, C) = 1`, so no linear surjection exists. -/
theorem natural_surjection_disproved (k : Type*) [Field k] :
    let L := Fin 2 → k
    let C : LieIdeal k L := ⊤
    IsLieAbelian L ∧ LieRing.IsNilpotent L ∧ FiniteDimensional k L ∧ C ≤ center k L ∧
      Module.finrank k (C ⊗[k] (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule)) = 0 ∧
      Module.finrank k (PairMultiplier k L C) = 1 ∧
      ¬ ∃ f : (C ⊗[k] (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule)) →ₗ[k]
          PairMultiplier k L C,
        Function.Surjective f := by
  let L := Fin 2 → k
  let C : LieIdeal k L := ⊤
  have hab : IsLieAbelian L := Ring.instIsLieAbelian
  have hnil : LieRing.IsNilpotent L := inferInstance
  have hfin : FiniteDimensional k L := inferInstance
  have hCZ : C ≤ center k L := fun x _ ↦ by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    exact trivial_lie_zero _ _ y x
  have hsup_top : (derivedSeries k L 1 ⊔ C).toSubmodule = ⊤ := by
    rw [sup_top_eq, LieSubmodule.top_toSubmodule]
  have hquot0 : Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule) = 0 := by
    rw [hsup_top]
    have : Subsingleton (L ⧸ (⊤ : Submodule k L)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  have htens0 :
      Module.finrank k (C ⊗[k] (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule)) = 0 := by
    rw [Module.finrank_tensorProduct, hquot0, mul_zero]
  have hMC : Module.finrank k (PairMultiplier k L C) = 1 := by
    rw [(pairMultiplierTopEquiv k L).finrank_eq, finrank_secondHomology_fin_two k]
  refine ⟨hab, hnil, hfin, hCZ, htens0, hMC, ?_⟩
  rintro ⟨f, hsurj⟩
  let _ : Module.Finite k (pairHomology k L C 2) := finite_pairHomology C 2
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  change Module.finrank k (PairMultiplier k L C) ≤
    Module.finrank k (C ⊗[k] (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule)) at hle
  rw [hMC, htens0] at hle
  omega

end NaturalWitness

/-- First repair of Equation (2.2) (`main.tex:310`): when `C ≤ center k L` has dimension `1`,
`centerTensorToPairMultiplier k L C hC hdim : C ⊗ (L ⧸ (L^2 + C)) →ₗ[k] M(L, C)` is surjective
and `M(L, C) ≃ₗ[k] L ⧸ (L^2 + C)`. -/
theorem natural_surjection_repaired_dim_one {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (C : LieIdeal k L) (hC : C ≤ center k L) (hdim : Module.finrank k C = 1) :
    Function.Surjective (centerTensorToPairMultiplier k L C hC hdim) ∧
      Nonempty (PairMultiplier k L C ≃ₗ[k] (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule)) :=
  ⟨centerTensorToPairMultiplier_surjective k L C hC hdim,
   ⟨pairMultiplierEquivQuotOfFinrankCenterOne k L C hC hdim⟩⟩

private noncomputable def centralSubmodulePairExt {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] (C : LieIdeal k L) (c : C) : L →ₗ[k] pairExterior k L C where
  toFun x := Submodule.Quotient.mk ⟨exteriorPower.ιMulti k 2 ![c.1, x], by
    rw [pairChainSubmodule_two_eq_span]; exact Submodule.subset_span ⟨c, x, rfl⟩⟩
  map_add' x₁ x₂ := by
    rw [← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (exteriorPower.ιMulti_two_add_right c.1 x₁ x₂))
  map_smul' r x := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (exteriorPower.ιMulti_two_smul_right c.1 x r))

private lemma centralSubmodulePairExt_add {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (C : LieIdeal k L) (c₁ c₂ : C) (x : L) :
    centralSubmodulePairExt C (c₁ + c₂) x =
      centralSubmodulePairExt C c₁ x + centralSubmodulePairExt C c₂ x := by
  dsimp only [centralSubmodulePairExt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Submodule.Quotient.mk_add]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  have h0 : ![(c₁ + c₂).1, x] = Function.update ![c₁.1, x] 0 (c₁.1 + c₂.1) := by
    ext i; fin_cases i <;> simp
  have h1 : Function.update ![c₁.1, x] 0 c₁.1 = ![c₁.1, x] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![c₁.1, x] 0 c₂.1 = ![c₂.1, x] := by ext i; fin_cases i <;> rfl
  change exteriorPower.ιMulti k 2 ![(c₁ + c₂).1, x] =
    exteriorPower.ιMulti k 2 ![c₁.1, x] + exteriorPower.ιMulti k 2 ![c₂.1, x]
  rw [h0, AlternatingMap.map_update_add, h1, h2]

private lemma centralSubmodulePairExt_smul {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (C : LieIdeal k L) (r : k) (c : C) (x : L) :
    centralSubmodulePairExt C (r • c) x = r • centralSubmodulePairExt C c x := by
  dsimp only [centralSubmodulePairExt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (exteriorPower.ιMulti_two_smul_left c.1 x r))

private lemma centralSubmodulePairExt_derived_eq_zero {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] (C : LieIdeal k L) (hC : C ≤ center k L) (c : C) :
    (derivedSeries k L 1).toSubmodule ≤ LinearMap.ker (centralSubmodulePairExt C c) := by
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
  rintro _ ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  dsimp only [centralSubmodulePairExt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Submodule.Quotient.mk_eq_zero]
  have hz : -exteriorPower.ιMulti k 3 ![a, b, c.1] ∈ pairChainSubmodule k L C 3 := by
    refine Submodule.neg_mem _ ?_
    rw [mem_pairChainSubmodule_iff, exteriorPower.map_apply_ιMulti]
    have hmk : C.mkQ.toLinearMap ∘ ![a, b, c.1] = ![C.mkQ a, C.mkQ b, 0] := by
      ext i; fin_cases i <;> simp [C.mkQ_eq_zero.mpr c.2]
    rw [hmk]
    exact (exteriorPower.ιMulti k 3).map_coord_zero 2 rfl
  refine ⟨⟨-exteriorPower.ιMulti k 3 ![a, b, c.1], hz⟩, Subtype.ext ?_⟩
  have hjac : ceChainDiff k L 2 (exteriorPower.ιMulti k 3 ![a, b, c.1]) =
      jacobiRelator k a b c.1 := ceChainDiff_two_ιMulti ![a, b, c.1]
  rw [coe_pairChainDiff, map_neg, hjac, jacobiRelator_def]
  have hc' : c.1 ∈ center k L := hC c.2
  rw [LieModule.mem_maxTrivSubmodule] at hc'
  have hbc : ⁅b, c.1⁆ = 0 := hc' b
  have hca : ⁅c.1, a⁆ = 0 := by rw [← lie_skew, hc' a, neg_zero]
  have hz1 : exteriorPower.ιMulti k 2 ![0, a] = 0 :=
    (exteriorPower.ιMulti k 2).map_coord_zero 0 rfl
  have hz2 : exteriorPower.ιMulti k 2 ![0, b] = 0 :=
    (exteriorPower.ιMulti k 2).map_coord_zero 0 rfl
  rw [hbc, hca, hz1, hz2, add_zero, add_zero]
  have hswap : exteriorPower.ιMulti k 2 ![⁅a, b⁆, c.1] =
      -exteriorPower.ιMulti k 2 ![c.1, ⁅a, b⁆] := by
    have hsw : (0 : Fin 2) ≠ 1 := by decide
    have hp : ![⁅a, b⁆, c.1] = ![c.1, ⁅a, b⁆] ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> rfl
    rw [hp, AlternatingMap.map_swap _ _ hsw]
  rw [hswap, neg_neg]

private noncomputable def centralSecondHomologyToPairExt {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] (C : LieIdeal k L) [IsLieAbelian C] :
    SecondHomology k C →ₗ[k] pairExterior k L C :=
  let φ₁₀ : ⋀[k]^2 C →ₗ[k] pairChainSubmodule k L C 2 :=
    (exteriorPower.map 2 C.incl.toLinearMap).codRestrict (pairChainSubmodule k L C 2) fun w ↦ by
      rw [mem_pairChainSubmodule_iff, ← LinearMap.comp_apply, ← exteriorPower.map_comp]
      have hmap0 : exteriorPower.map 2 (C.mkQ.toLinearMap.comp C.incl.toLinearMap) = 0 := by
        refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
        rw [LinearMap.compAlternatingMap_apply, LinearMap.zero_compAlternatingMap,
          exteriorPower.map_apply_ιMulti, zero_apply]
        have h0 : ((C.mkQ.toLinearMap.comp C.incl.toLinearMap) ∘ v) 0 = 0 :=
          C.mkQ_eq_zero.mpr (v 0).2
        exact (exteriorPower.ιMulti k 2).map_coord_zero 0 h0
      rw [hmap0, LinearMap.zero_apply]
  (LinearMap.range (pairChainDiff k L C 2)).mkQ.comp
    (φ₁₀.comp (secondHomologyEquivExteriorSquareOfIsLieAbelian k C).toLinearMap)

private lemma centralSecondHomologyToPairExt_apply_ιMulti {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] (C : LieIdeal k L) [IsLieAbelian C] (c₁ c₂ : C) :
    centralSecondHomologyToPairExt C
      ((secondHomologyEquivExteriorSquareOfIsLieAbelian k C).symm
        (exteriorPower.ιMulti k 2 ![c₁, c₂])) =
      centralSubmodulePairExt C c₁ c₂.1 := by
  dsimp only [centralSecondHomologyToPairExt, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(secondHomologyEquivExteriorSquareOfIsLieAbelian k C).apply_symm_apply]
  refine congrArg (LinearMap.range (pairChainDiff k L C 2)).mkQ (Subtype.ext ?_)
  change exteriorPower.map 2 C.incl.toLinearMap (exteriorPower.ιMulti k 2 ![c₁, c₂]) =
    exteriorPower.ιMulti k 2 ![c₁.1, c₂.1]
  rw [exteriorPower.map_apply_ιMulti]
  congr 1; ext i; fin_cases i <;> rfl

private noncomputable def centralSubmodulePairExtBilin {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] (C : LieIdeal k L) (W : Submodule k L) :
    C →ₗ[k] W →ₗ[k] pairExterior k L C where
  toFun c := (centralSubmodulePairExt C c).comp W.subtype
  map_add' c₁ c₂ := LinearMap.ext fun w ↦ centralSubmodulePairExt_add C c₁ c₂ w.1
  map_smul' r c := LinearMap.ext fun w ↦ centralSubmodulePairExt_smul C r c w.1

private lemma centralSubmodulePairExt_mem_range_coprod {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] (C : LieIdeal k L) (hC : C ≤ center k L) [IsLieAbelian C]
    (W : Submodule k L) (hW : IsCompl (derivedSeries k L 1 ⊔ C).toSubmodule W)
    (c : C) (x : L) :
    centralSubmodulePairExt C c x ∈
      LinearMap.range
        ((centralSecondHomologyToPairExt C).coprod
          (TensorProduct.lift (centralSubmodulePairExtBilin C W))) := by
  set Ψ := (centralSecondHomologyToPairExt C).coprod
    (TensorProduct.lift (centralSubmodulePairExtBilin C W))
  obtain ⟨u, hu, y, hy, huxy⟩ := Submodule.mem_sup.mp
    (hW.codisjoint.eq_top ▸ Submodule.mem_top (x := x))
  rw [LieSubmodule.mem_toSubmodule, LieSubmodule.mem_sup] at hu
  obtain ⟨d, hd, c', hc', rfl⟩ := hu
  have hd_zero : centralSubmodulePairExt C c d = 0 :=
    LinearMap.mem_ker.mp (centralSubmodulePairExt_derived_eq_zero C hC c hd)
  have hc'm : centralSubmodulePairExt C c c' ∈ LinearMap.range Ψ := by
    let uC : SecondHomology k C :=
      (secondHomologyEquivExteriorSquareOfIsLieAbelian k C).symm
        (exteriorPower.ιMulti k 2 ![c, ⟨c', hc'⟩])
    refine ⟨(uC, 0), ?_⟩
    rw [LinearMap.coprod_apply, map_zero, add_zero]
    exact centralSecondHomologyToPairExt_apply_ιMulti C c ⟨c', hc'⟩
  have hwm : centralSubmodulePairExt C c y ∈ LinearMap.range Ψ :=
    ⟨(0, c ⊗ₜ[k] ⟨y, hy⟩), by
      rw [LinearMap.coprod_apply, map_zero, zero_add, TensorProduct.lift.tmul]
      rfl⟩
  have hsum : centralSubmodulePairExt C c x =
      centralSubmodulePairExt C c d + centralSubmodulePairExt C c c' +
        centralSubmodulePairExt C c y := by
    rw [← map_add, ← map_add, huxy]
  rw [hsum, hd_zero, zero_add]
  exact Submodule.add_mem _ hc'm hwm

/-- General dimension repair of Equation (2.2) (`main.tex:310`): for any central ideal
`C ≤ center k L` of arbitrary finite dimension in a finite-dimensional Lie algebra `L`,
`dim M(L, C) ≤ dim M(C) + dim C * dim (L ⧸ (L^2 + C))` (adding `dim M(C)` which vanishes
when `dim C ≤ 1` and equals `1` on `(Fin 2 → k, ⊤)`). -/
theorem natural_surjection_repaired_general {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (C : LieIdeal k L) (hC : C ≤ center k L) :
    Module.finrank k (PairMultiplier k L C) ≤
      Module.finrank k (SecondHomology k C) +
        Module.finrank k C * Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule) := by
  let _ : IsLieAbelian C := ⟨fun x y ↦ Subtype.ext <| by
    change ⁅x.1, y.1⁆ = 0
    exact (LieModule.mem_maxTrivSubmodule k L L _).mp (hC y.2) x.1⟩
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (derivedSeries k L 1 ⊔ C).toSubmodule
  let Ψ := (centralSecondHomologyToPairExt C).coprod
    (TensorProduct.lift (centralSubmodulePairExtBilin C W))
  have hrange_top : LinearMap.range Ψ = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [pairChainSubmodule_two_eq_span] at hw
    have hgen : ∀ u ∈ ({w | ∃ (c : C) (x : L), w = exteriorPower.ιMulti k 2 ![c.1, x]} :
        Set (⋀[k]^2 L)),
        u ∈ Submodule.map (pairChainSubmodule k L C 2).subtype
          (Submodule.comap (LinearMap.range (pairChainDiff k L C 2)).mkQ
            (LinearMap.range Ψ)) := by
      rintro _ ⟨c, x, rfl⟩
      have hmem : exteriorPower.ιMulti k 2 ![c.1, x] ∈ pairChainSubmodule k L C 2 := by
        rw [pairChainSubmodule_two_eq_span]
        exact Submodule.subset_span ⟨c, x, rfl⟩
      refine ⟨⟨exteriorPower.ιMulti k 2 ![c.1, x], hmem⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mkQ_apply]
      exact centralSubmodulePairExt_mem_range_coprod C hC W hW c x
    obtain ⟨w', hw', hw_eq⟩ := (Submodule.span_le.mpr hgen) hw
    have hw_sub : w' = ⟨w, pairChainSubmodule_two_eq_span k L C ▸ hw⟩ := Subtype.ext hw_eq
    rw [hw_sub] at hw'
    exact hw'
  have hsurj : Function.Surjective Ψ := LinearMap.range_eq_top.mp hrange_top
  let _ : Module.Finite k (SecondHomology k C) :=
    Module.Finite.equiv (secondHomologyEquivExteriorSquareOfIsLieAbelian k C).symm
  let _ : Module.Finite k (PairMultiplier k L C) := finite_pairHomology C 2
  let _ : Module.Finite k (pairExterior k L C) :=
    Module.Finite.equiv (pairMultiplierEquivPairExteriorOfLeCenter k L C hC)
  have hW_dim : Module.finrank k W =
      Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule) :=
    (Submodule.quotientEquivOfIsCompl (derivedSeries k L 1 ⊔ C).toSubmodule W hW).symm.finrank_eq
  rw [(pairMultiplierEquivPairExteriorOfLeCenter k L C hC).finrank_eq]
  calc Module.finrank k (pairExterior k L C)
      ≤ Module.finrank k (SecondHomology k C × (C ⊗[k] W)) :=
          LinearMap.finrank_le_finrank_of_surjective hsurj
    _ = Module.finrank k (SecondHomology k C) + Module.finrank k C * Module.finrank k W := by
          rw [Module.finrank_prod, Module.finrank_tensorProduct]
    _ = Module.finrank k (SecondHomology k C) +
          Module.finrank k C * Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule) := by
          rw [hW_dim]

end NaturalSurjectionErratum

end Papers.arxiv_1302_6728
