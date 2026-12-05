module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogang Liu, Yuan Luo, "The weight
   distributions of some cyclic codes with three or four nonzeros over F3", arXiv:1302.0394
   (v1), https://arxiv.org/abs/1302.0394v1. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.TraceQuadraticForm
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import PaperLib.NumberTheory.Cyclotomic.PowerCoset
public import PaperLib.NumberTheory.GaussSum.QuadraticForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.InformationTheory.Coding.Weight.Enumerator
public import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.Data.Nat.GCD
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Preliminaries and Cyclic Evaluation Setup for Ternary Cyclic Codes

This module formalizes under standard Lean axioms the finite-field, cyclic-code, exponential-sum,
and quadratic-form preliminaries (`arXivcyclic.tex`, Sections 2.1–2.3
and the Section 3 equation-counting lemmas) for the ternary cyclic codes $\mathcal{C}_1$ and
$\mathcal{C}_2$ of length $l = 3^m - 1$ with nonzeros $\pi^{-2}, \pi^{-4}, \pi^{-10}$ and
$\pi^{-1}, \pi^{-2}, \pi^{-4}, \pi^{-10}$:

1. **Multi-nonzero cyclic evaluation codes and codeword weight identity**: `tupleCyclicEvalMap`,
   `tupleCyclicEvalCode`, `expSumTuple`, `puncturedExpSumTuple`, and the weight-to-exponential-sum
   formula `hammingNorm_tupleCyclicEvalMap_eq`.
2. **Canonical codes `codeC1` and `codeC2`**: definitions, cyclicity, injectivity and exact
   $\mathbb{F}_3$-dimensions ($3m$ and $4m$) for $m \ge 5$, and identification of
   `Set.weightDistribution` with coefficient-filter counts.
3. **Trace quadratic forms and Gauss sums**: `traceQuadPoly`, `expSumQuadPoly`, shifted sums
   `expSumShiftedQuadPoly` / `puncturedExpSumShiftedQuadPoly`, identification with
   `FiniteField.traceQuadMatrix`, and both parts of the quadratic Gauss-sum lemma (`FL002`).
4. **Exponential sum identities (`ES02`, `RO01`, `R0022`)**: even/odd rank punctured sums, odd-rank
   sign symmetry for quadratic-form families, and all four punctured shifted exponential sum cases.
5. **Cyclotomic cosets and quadratic-form rank bounds (`GCD002`, `RQ002`, repaired `RQ02`)**:
   coset cardinality wrappers, the general rank lower bound $m - 2d$, and the repaired five-rank
   range theorem together with sharpness counterexamples.
6. **Nondegenerate quadratic equation counts (`upsilon`, `SE01`, `SE02`)**: matrix and diagonal
   point counts over finite fields of odd characteristic.

## Main declarations

* `tupleCyclicEvalMap`, `tupleCyclicEvalCode`, `expSumTuple`, `puncturedExpSumTuple`,
  `hammingNorm_tupleCyclicEvalMap_eq`.
* `codeC1Map`, `codeC1`, `codeC2Map`, `codeC2`, `isCyclicCode_codeC1`, `isCyclicCode_codeC2`,
  `codeC1Map_injective`, `codeC2Map_injective`, `finrank_codeC1`, `finrank_codeC2`,
  `weightDistribution_codeC1_eq_card_filter`, `weightDistribution_codeC2_eq_card_filter`.
* `traceQuadPoly`, `expSumQuadPoly`, `traceShiftVec`, `expSumShiftedQuadPoly`,
  `puncturedExpSumShiftedQuadPoly`, `pStar`, `sqrtPStar`, `fl002_part_i_mod_four_eq_one`,
  `fl002_part_i_mod_four_eq_three`, `fl002_part_ii_solvable`, `fl002_part_ii_unsolvable`.
* `es02_even_rank`, `es02_odd_rank`, `ro01_card_rank_eq_neg`, `ro01_card_eq_neg`,
  `r0022_even_zero`, `r0022_even_ne_zero`, `r0022_odd_zero`, `r0022_odd_ne_zero`.
* `gcd002_odd`, `gcd002_even_of_le`, `gcd002_even_half`, `rq002_rank_ge`,
  `rq02_rank_mem`, `rq02_zero_counterexample`, `rq02_small_m_counterexample`.
* `upsilon`, `se01_matrix`, `se01_diagonal`, `se02_matrix`, `se02_diagonal`.

## Source correspondence

* `arXivcyclic.tex`: Sections 2.1 (`CW001`, `C01`), 2.2 (`QF01`,
  `QF02`, `FL002`, `ES02`, `RO01`, `R0022`), 2.3 (`GCD002`, `RQ002`, `RQ02`), and Section 3
  (`upsilon`, `SE01`, `SE02`).

## Formalization Notes

* Corollary `RQ02` in Section 2.3 of `arXiv:1302.0394v1` omits the standing nonzero-coefficient
  hypothesis `c ≠ 0` and dimension bound `4 ≤ m` (ensuring all five listed ranks
  `m, m - 1, m - 2, m - 3, m - 4` are nonnegative and distinct). Both conditions are included in
  `rq02_rank_mem`, and negative witnesses `rq02_zero_counterexample` and
  `rq02_small_m_counterexample` record their necessity.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace Papers.arxiv_1302_0394

/-- Canonical `Invertible (2 : ZMod p)` instance from `p ≠ 2` for odd prime `p`. -/
@[instance_reducible] noncomputable def invertibleTwoZMod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Invertible (2 : ZMod p) :=
  invertibleOfNonzero fun h ↦ by
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)

/-! ### 1. Multi-nonzero cyclic evaluation maps, codes, and exponential-sum weight identity -/

section TupleCyclicEval

/-- The `ZMod p`-linear cyclic evaluation map on `ι`-tuples over a finite extension `F / 𝔽_p`,
sending `α : Fin ι → F` to `i ↦ ∑ j, Tr_{F/𝔽_p}(α j * (π ^ s j) ^ i)`. -/
noncomputable def tupleCyclicEvalMap (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (π : F) (s : Fin ι → ℕ) :
    (Fin ι → F) →ₗ[ZMod p] (Fin (Fintype.card F - 1) → ZMod p) where
  toFun α := ∑ j : Fin ι,
    TauCeti.cyclicEvalMap (Fintype.card F - 1) (π ^ s j) (Algebra.trace (ZMod p) F) (α j)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

/-- Defining equation for `tupleCyclicEvalMap`. -/
theorem tupleCyclicEvalMap_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (π : F) (s : Fin ι → ℕ) (α : Fin ι → F) :
    tupleCyclicEvalMap p F π s α = ∑ j : Fin ι,
      TauCeti.cyclicEvalMap (Fintype.card F - 1) (π ^ s j) (Algebra.trace (ZMod p) F) (α j) := rfl

/-- Coordinate evaluation formula for `tupleCyclicEvalMap`. -/
@[simp, grind =]
theorem tupleCyclicEvalMap_apply (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (π : F) (s : Fin ι → ℕ) (α : Fin ι → F)
    (i : Fin (Fintype.card F - 1)) :
    tupleCyclicEvalMap p F π s α i =
      ∑ j : Fin ι, Algebra.trace (ZMod p) F (α j * (π ^ s j) ^ (i : ℕ)) := by
  simp [tupleCyclicEvalMap_def]

/-- Trace-pulled-out coordinate formula for `tupleCyclicEvalMap`. -/
theorem tupleCyclicEvalMap_apply_eq_trace (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (π : F) (s : Fin ι → ℕ) (α : Fin ι → F)
    (i : Fin (Fintype.card F - 1)) :
    tupleCyclicEvalMap p F π s α i =
      Algebra.trace (ZMod p) F (∑ j : Fin ι, α j * (π ^ (i : ℕ)) ^ s j) := by
  rw [tupleCyclicEvalMap_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm (s j) (i : ℕ), pow_mul]

/-- The multi-nonzero cyclic evaluation code `⨆ j, cyclicEvalCode (|F| - 1) (π ^ s j) Tr`. -/
noncomputable def tupleCyclicEvalCode (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (π : F) (s : Fin ι → ℕ) :
    TauCeti.LinearCode (ZMod p) (Fin (Fintype.card F - 1)) :=
  ⨆ j : Fin ι,
    TauCeti.cyclicEvalCode (Fintype.card F - 1) (π ^ s j) (Algebra.trace (ZMod p) F)

/-- Defining equation for `tupleCyclicEvalCode`. -/
theorem tupleCyclicEvalCode_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (π : F) (s : Fin ι → ℕ) :
    tupleCyclicEvalCode p F π s = ⨆ j : Fin ι,
      TauCeti.cyclicEvalCode (Fintype.card F - 1) (π ^ s j) (Algebra.trace (ZMod p) F) := rfl

/-- `tupleCyclicEvalCode` equals the range of `tupleCyclicEvalMap`. -/
theorem tupleCyclicEvalCode_eq_range (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (π : F) (s : Fin ι → ℕ) :
    tupleCyclicEvalCode p F π s = LinearMap.range (tupleCyclicEvalMap p F π s) := by
  apply le_antisymm
  · refine iSup_le fun j v hv ↦ ?_
    obtain ⟨c, rfl⟩ := TauCeti.mem_cyclicEvalCode_iff.mp hv
    refine ⟨Pi.single j c, ?_⟩
    rw [tupleCyclicEvalMap_def, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · simp
  · rintro _ ⟨α, rfl⟩
    rw [tupleCyclicEvalMap_def]
    exact Submodule.sum_mem _ fun j _ ↦ le_iSup (fun k : Fin ι ↦
      TauCeti.cyclicEvalCode (Fintype.card F - 1) (π ^ s k) (Algebra.trace (ZMod p) F))
      j (TauCeti.cyclicEvalMap_mem_cyclicEvalCode _ _ _ _)

/-- Membership characterization for `tupleCyclicEvalCode`. -/
@[simp, grind =]
theorem mem_tupleCyclicEvalCode_iff (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (π : F) (s : Fin ι → ℕ)
    (v : Fin (Fintype.card F - 1) → ZMod p) :
    v ∈ tupleCyclicEvalCode p F π s ↔ ∃ α : Fin ι → F, tupleCyclicEvalMap p F π s α = v := by
  rw [tupleCyclicEvalCode_eq_range, LinearMap.mem_range]

/-- Whenever `π` is a primitive `(|F| - 1)`-th root of unity in `F`, `tupleCyclicEvalCode` is a
cyclic linear code. -/
theorem isCyclicCode_tupleCyclicEvalCode (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} {π : F} (hπ : IsPrimitiveRoot π (Fintype.card F - 1))
    (s : Fin ι → ℕ) :
    TauCeti.IsCyclicCode (tupleCyclicEvalCode p F π s) := by
  let _ : NeZero (Fintype.card F - 1) := ⟨Nat.sub_ne_zero_of_lt Fintype.one_lt_card⟩
  rw [TauCeti.isCyclicCode_iff_map_le, tupleCyclicEvalCode_def, Submodule.map_iSup]
  refine iSup_le fun j ↦ ?_
  have hpow : (π ^ s j) ^ (Fintype.card F - 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hπ.pow_eq_one, one_pow]
  have hcyc : TauCeti.IsCyclicCode
      (TauCeti.cyclicEvalCode (Fintype.card F - 1) (π ^ s j) (Algebra.trace (ZMod p) F)) :=
    TauCeti.isCyclicCode_cyclicEvalCode hpow _
  exact (TauCeti.isCyclicCode_iff_map_le.mp hcyc).trans (le_iSup (fun k : Fin ι ↦
    TauCeti.cyclicEvalCode (Fintype.card F - 1) (π ^ s k) (Algebra.trace (ZMod p) F)) j)

/-- Exponential sum associated to `s : Fin ι → ℕ` and `α`:
`S(α) = ∑ x : F, ζ_p ^ Tr(∑ j, α j * x ^ s j)`. -/
noncomputable def expSumTuple (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (s : Fin ι → ℕ) (α : Fin ι → F) : ℂ :=
  ∑ x : F, ZMod.stdAddChar (Algebra.trace (ZMod p) F (∑ j : Fin ι, α j * x ^ s j))

/-- Defining equation for `expSumTuple`. -/
theorem expSumTuple_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (s : Fin ι → ℕ) (α : Fin ι → F) :
    expSumTuple p F s α =
      ∑ x : F, ZMod.stdAddChar (Algebra.trace (ZMod p) F (∑ j : Fin ι, α j * x ^ s j)) := rfl

/-- Punctured exponential sum `R(α) = ∑ a ∈ 𝔽_p^*, S(a • α)`. -/
noncomputable def puncturedExpSumTuple (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (s : Fin ι → ℕ) (α : Fin ι → F) : ℂ :=
  ∑ a ∈ Finset.univ.erase (0 : ZMod p), expSumTuple p F s (fun j ↦ algebraMap (ZMod p) F a * α j)

/-- Defining equation for `puncturedExpSumTuple`. -/
theorem puncturedExpSumTuple_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} (s : Fin ι → ℕ) (α : Fin ι → F) :
    puncturedExpSumTuple p F s α = ∑ a ∈ Finset.univ.erase (0 : ZMod p),
      expSumTuple p F s (fun j ↦ algebraMap (ZMod p) F a * α j) := rfl

private lemma equiv_pow_nonzero_of_isPrimitiveRoot {F : Type*} [Field F] [Fintype F]
    {π : F} (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    ∃ e : Fin (Fintype.card F - 1) ≃ {x : F // x ≠ 0}, ∀ i, (e i : F) = π ^ (i : ℕ) := by
  classical
  have hinj : Function.Injective (fun i : Fin (Fintype.card F - 1) ↦
      (⟨π ^ (i : ℕ), pow_ne_zero _ (hπ.ne_zero (Nat.sub_ne_zero_of_lt Fintype.one_lt_card))⟩ :
        {x : F // x ≠ 0})) := fun i j h ↦
    Fin.ext (hπ.pow_inj i.isLt j.isLt (congrArg Subtype.val h))
  have hcard : Fintype.card (Fin (Fintype.card F - 1)) = Fintype.card {x : F // x ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl (fun x : F ↦ x = 0),
      Fintype.card_unique (α := {x : F // x = 0})]
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩),
    fun _ ↦ rfl⟩

/-- **Codeword Hamming weight identity**: when `|F| = p ^ m` (`1 ≤ m`), `π` is a primitive
`(|F| - 1)`-th root of unity, and every `s j > 0`, the Hamming weight of
`tupleCyclicEvalMap p F π s α` equals `p ^ (m - 1) * (p - 1) - p⁻¹ * R(α)`. -/
theorem hammingNorm_tupleCyclicEvalMap_eq (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ι : ℕ} {π : F} {m : ℕ} (hm : 1 ≤ m) (hF : Fintype.card F = p ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) (s : Fin ι → ℕ) (hs : ∀ j, 0 < s j)
    (α : Fin ι → F) :
    (hammingNorm (tupleCyclicEvalMap p F π s α) : ℂ) =
      (p : ℂ) ^ (m - 1) * ((p : ℂ) - 1) - (p : ℂ)⁻¹ * puncturedExpSumTuple p F s α := by
  classical
  let l := Fintype.card F - 1
  let v := tupleCyclicEvalMap p F π s α
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have h1pm : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
  have hort (u : ZMod p) :
      ∑ a : ZMod p, ZMod.stdAddChar (a * u) = if u = 0 then (p : ℂ) else 0 := by
    have h := AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar p)
    rwa [ZMod.card, apply_ite Nat.cast, Nat.cast_zero] at h
  have hzero_count : (p : ℂ) * (#{i : Fin l | v i = 0} : ℂ) =
      (l : ℂ) + ∑ a ∈ Finset.univ.erase (0 : ZMod p), ∑ i : Fin l, ZMod.stdAddChar (a * v i) := by
    have hsum1 : ∑ i : Fin l, ∑ a : ZMod p, ZMod.stdAddChar (a * v i) =
        (p : ℂ) * (#{i : Fin l | v i = 0} : ℂ) := by
      simp_rw [hort, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hsum1, Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp [Finset.card_univ, Fintype.card_fin]
  obtain ⟨e, he⟩ := equiv_pow_nonzero_of_isPrimitiveRoot hπ
  have hinner (a : ZMod p) : ∑ i : Fin l, ZMod.stdAddChar (a * v i) =
      expSumTuple p F s (fun j ↦ algebraMap (ZMod p) F a * α j) - 1 := by
    have hterm (i : Fin l) : ZMod.stdAddChar (a * v i) =
        ZMod.stdAddChar (Algebra.trace (ZMod p) F
          (∑ j : Fin ι, (algebraMap (ZMod p) F a * α j) * (e i : F) ^ s j)) := by
      congr 1
      change a * tupleCyclicEvalMap p F π s α i = _
      rw [tupleCyclicEvalMap_apply_eq_trace, ← smul_eq_mul, ← map_smul, Finset.smul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, he i, mul_assoc])
    simp_rw [hterm]
    rw [Fintype.sum_equiv e _ (fun x : {x : F // x ≠ 0} ↦ ZMod.stdAddChar (Algebra.trace (ZMod p) F
      (∑ j : Fin ι, (algebraMap (ZMod p) F a * α j) * x.1 ^ s j))) (fun _ ↦ rfl)]
    have hfull : expSumTuple p F s (fun j ↦ algebraMap (ZMod p) F a * α j) =
        1 + ∑ x : {x : F // x ≠ 0}, ZMod.stdAddChar (Algebra.trace (ZMod p) F
          (∑ j : Fin ι, (algebraMap (ZMod p) F a * α j) * x.1 ^ s j)) := by
      rw [expSumTuple_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      have h0 : ∑ j : Fin ι, (algebraMap (ZMod p) F a * α j) * (0 : F) ^ s j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (hs j).ne', mul_zero]
      rw [h0, map_zero, AddChar.map_zero_eq_one]
      congr 1; rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : F))]
      let e0 : {x : F // x ≠ 0} ≃ ↥(Finset.univ.erase (0 : F)) :=
        Equiv.subtypeEquivRight fun _ ↦ by simp
      exact (Fintype.sum_equiv e0 _ _ (fun _ ↦ rfl)).symm
    linear_combination -hfull
  have hsum_er : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ∑ i : Fin l, ZMod.stdAddChar (a * v i) =
      puncturedExpSumTuple p F s α - ((p : ℂ) - 1) := by
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, Nat.cast_sub hp_pos, Nat.cast_one, puncturedExpSumTuple_def]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin l)))
    (p := fun i ↦ v i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hwt : (hammingNorm v : ℂ) + (#{i : Fin l | v i = 0} : ℂ) = (l : ℂ) := by
    exact_mod_cast (by simpa [hammingNorm, ne_eq, not_not] using hpart :
      hammingNorm v + #{i : Fin l | v i = 0} = l)
  have hmul : (p : ℂ) * (hammingNorm v : ℂ) =
      (p : ℂ) * (p : ℂ) ^ (m - 1) * ((p : ℂ) - 1) - puncturedExpSumTuple p F s α := by
    have hp_pow : (p : ℂ) * (p : ℂ) ^ (m - 1) = (p : ℂ) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have hlC : (l : ℂ) = (p : ℂ) ^ m - 1 := by
      rw [show l = p ^ m - 1 by simp [l, hF], Nat.cast_sub h1pm, Nat.cast_pow, Nat.cast_one]
    rw [hp_pow]
    linear_combination (p : ℂ) * hwt - hzero_count - hsum_er + ((p : ℂ) - 1) * hlC
  calc
    (hammingNorm v : ℂ) = (p : ℂ)⁻¹ * ((p : ℂ) * (hammingNorm v : ℂ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpC, one_mul]
    _ = (p : ℂ)⁻¹ * ((p : ℂ) * (p : ℂ) ^ (m - 1) * ((p : ℂ) - 1) -
          puncturedExpSumTuple p F s α) := by rw [hmul]
    _ = (p : ℂ) ^ (m - 1) * ((p : ℂ) - 1) - (p : ℂ)⁻¹ * puncturedExpSumTuple p F s α := by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpC, one_mul]

end TupleCyclicEval

/-! ### 2. Canonical ternary cyclic codes `C₁` and `C₂` -/

section CanonicalCodes

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Encoding map `𝔽_q^3 →ₗ[𝔽_3] 𝔽_3^{q - 1}` for the ternary cyclic code with nonzeros
`π⁻², π⁻⁴, π⁻¹⁰`. -/
noncomputable def codeC1Map (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    (Fin 3 → F) →ₗ[ZMod 3] (Fin (Fintype.card F - 1) → ZMod 3) :=
  tupleCyclicEvalMap 3 F π ![2, 4, 10]

/-- Defining equation for `codeC1Map`. -/
theorem codeC1Map_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    codeC1Map F π = tupleCyclicEvalMap 3 F π ![2, 4, 10] := rfl

/-- Ternary cyclic code with nonzeros `π⁻², π⁻⁴, π⁻¹⁰`. -/
noncomputable def codeC1 (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    TauCeti.LinearCode (ZMod 3) (Fin (Fintype.card F - 1)) :=
  tupleCyclicEvalCode 3 F π ![2, 4, 10]

/-- Defining equation for `codeC1`. -/
theorem codeC1_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    codeC1 F π = tupleCyclicEvalCode 3 F π ![2, 4, 10] := rfl

/-- `codeC1` equals `LinearMap.range (codeC1Map F π)`. -/
theorem codeC1_eq_range (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    codeC1 F π = LinearMap.range (codeC1Map F π) :=
  tupleCyclicEvalCode_eq_range 3 F π ![2, 4, 10]

/-- Encoding map `𝔽_q^4 →ₗ[𝔽_3] 𝔽_3^{q - 1}` for the ternary cyclic code with nonzeros
`π⁻¹, π⁻², π⁻⁴, π⁻¹⁰`. -/
noncomputable def codeC2Map (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    (Fin 4 → F) →ₗ[ZMod 3] (Fin (Fintype.card F - 1) → ZMod 3) :=
  tupleCyclicEvalMap 3 F π ![1, 2, 4, 10]

/-- Defining equation for `codeC2Map`. -/
theorem codeC2Map_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    codeC2Map F π = tupleCyclicEvalMap 3 F π ![1, 2, 4, 10] := rfl

/-- Ternary cyclic code with nonzeros `π⁻¹, π⁻², π⁻⁴, π⁻¹⁰`. -/
noncomputable def codeC2 (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    TauCeti.LinearCode (ZMod 3) (Fin (Fintype.card F - 1)) :=
  tupleCyclicEvalCode 3 F π ![1, 2, 4, 10]

/-- Defining equation for `codeC2`. -/
theorem codeC2_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    codeC2 F π = tupleCyclicEvalCode 3 F π ![1, 2, 4, 10] := rfl

/-- `codeC2` equals `LinearMap.range (codeC2Map F π)`. -/
theorem codeC2_eq_range (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] (π : F) :
    codeC2 F π = LinearMap.range (codeC2Map F π) :=
  tupleCyclicEvalCode_eq_range 3 F π ![1, 2, 4, 10]

/-- `codeC1 F π` is a cyclic code whenever `π` is a primitive `(|F| - 1)`-th root of unity. -/
theorem isCyclicCode_codeC1 (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] {π : F}
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    TauCeti.IsCyclicCode (codeC1 F π) :=
  isCyclicCode_tupleCyclicEvalCode 3 F hπ ![2, 4, 10]

/-- `codeC2 F π` is a cyclic code whenever `π` is a primitive `(|F| - 1)`-th root of unity. -/
theorem isCyclicCode_codeC2 (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] {π : F}
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    TauCeti.IsCyclicCode (codeC2 F π) :=
  isCyclicCode_tupleCyclicEvalCode 3 F hπ ![1, 2, 4, 10]

private lemma tupleCyclicEvalMap_injective_of_pairwise_ne (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] {ι : ℕ} {π : F}
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) (s : Fin ι → ℕ)
    (hdeg : ∀ j : Fin ι, (minpoly (ZMod p) (π ^ s j)).natDegree = Module.finrank (ZMod p) F)
    (hne : Pairwise fun j₁ j₂ : Fin ι ↦ minpoly (ZMod p) (π ^ s j₁) ≠ minpoly (ZMod p) (π ^ s j₂))
    (hbound : ι * Module.finrank (ZMod p) F ≤ Fintype.card F - 1) :
    Function.Injective (tupleCyclicEvalMap p F π s) := by
  classical
  cases ι with
  | zero => intro α β _; exact Subsingleton.elim α β
  | succ ι' =>
    rw [injective_iff_map_eq_zero]
    intro α hα
    ext j
    let l := Fintype.card F - 1
    let m := Module.finrank (ZMod p) F
    have hm_pos : 0 < m := Module.finrank_pos
    have hl_pos : 0 < l := Nat.sub_pos_of_lt Fintype.one_lt_card
    let z : Fin (ι' + 1) → F := fun μ ↦ π ^ s μ
    have hz_pow (μ : Fin (ι' + 1)) : z μ ^ l = 1 := by
      dsimp only [z]; rw [← pow_mul, mul_comm, pow_mul, hπ.pow_eq_one, one_pow]
    have hz_int (μ : Fin (ι' + 1)) : IsIntegral (ZMod p) (z μ) :=
      ⟨X ^ l - 1, monic_X_pow_sub_C 1 hl_pos.ne', by simp [hz_pow μ]⟩
    let Q : (ZMod p)[X] := ∏ μ ∈ Finset.univ.erase j, minpoly (ZMod p) (z μ)
    have hQ_deg : Q.natDegree ≤ ι' * m := by
      refine (Polynomial.natDegree_prod_le _ _).trans (le_of_eq ?_)
      have hcard_er : (Finset.univ.erase j).card = ι' := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]
      calc
        ∑ μ ∈ Finset.univ.erase j, (minpoly (ZMod p) (z μ)).natDegree
            = ∑ _μ ∈ Finset.univ.erase j, m := Finset.sum_congr rfl fun μ _ ↦ hdeg μ
        _ = ι' * m := by rw [Finset.sum_const, hcard_er, smul_eq_mul]
    have hQ_aeval_ne : aeval (z j) Q ≠ 0 := by
      dsimp only [Q]; rw [map_prod, Finset.prod_ne_zero_iff]
      exact fun μ hμ hroot ↦ hne (Finset.mem_erase.mp hμ).1
        (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hz_int μ)) hroot
          (minpoly.monic (hz_int μ)))
    have htr_pow (k : Fin m) :
        Algebra.trace (ZMod p) F ((α j * aeval (z j) Q) * z j ^ (k : ℕ)) = 0 := by
      let P : (ZMod p)[X] := X ^ (k : ℕ) * Q
      have hP_deg : P.natDegree < l := calc
        P.natDegree ≤ (X ^ (k : ℕ) : (ZMod p)[X]).natDegree + Q.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ (k : ℕ) + ι' * m := Nat.add_le_add (Polynomial.natDegree_X_pow_le _) hQ_deg
        _ < m + ι' * m := by omega
        _ = (ι' + 1) * m := by ring
        _ ≤ l := hbound
      have hP_deg_lt : P.degree < (l : WithBot ℕ) := by
        by_cases hP0 : P = 0
        · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe l
        · exact (Polynomial.natDegree_lt_iff_degree_lt hP0).mp hP_deg
      let v : Fin l → ZMod p := TauCeti.polyToCodeword l P
      have hv_poly : TauCeti.codewordToPoly v = P :=
        TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hP_deg_lt
      have hdot0 : v ⬝ᵥ tupleCyclicEvalMap p F π s α = 0 := by rw [hα, dotProduct_zero]
      rw [tupleCyclicEvalMap_def, dotProduct_sum] at hdot0
      have hterm (μ : Fin (ι' + 1)) :
          v ⬝ᵥ TauCeti.cyclicEvalMap l (z μ) (Algebra.trace (ZMod p) F) (α μ) =
            if μ = j then Algebra.trace (ZMod p) F ((α j * aeval (z j) Q) * z j ^ (k : ℕ))
            else 0 := by
        rw [TauCeti.dotProduct_cyclicEvalMap_eq, hv_poly]
        dsimp only [P]
        rw [map_mul (aeval (z μ)), map_pow (aeval (z μ)), aeval_X]
        split_ifs with hμ
        · subst hμ; ring_nf
        · have hroot : aeval (z μ) Q = 0 := by
            dsimp only [Q]; rw [map_prod]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hμ, Finset.mem_univ μ⟩)
              (minpoly.aeval (ZMod p) (z μ))
          rw [hroot, mul_zero, mul_zero, map_zero]
      rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h] at hdot0
      exact hdot0
    have hE_top : IntermediateField.adjoin (ZMod p) ({z j} : Set F) = ⊤ := by
      have hfin_adjoin :
          Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({z j} : Set F)) = m := by
        rw [IntermediateField.adjoin.finrank (hz_int j), hdeg j]
      have hsub_top : (IntermediateField.adjoin (ZMod p) ({z j} : Set F)).toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq hfin_adjoin
      exact eq_top_iff.mpr fun y _ ↦ (SetLike.ext_iff.mp hsub_top y).mpr Submodule.mem_top
    have htr_all (y : F) : Algebra.trace (ZMod p) F ((α j * aeval (z j) Q) * y) = 0 := by
      let pb := IntermediateField.adjoin.powerBasis (hz_int j)
      have hy_mem : y ∈ IntermediateField.adjoin (ZMod p) ({z j} : Set F) := by rw [hE_top]; trivial
      have hy_span : y ∈ Submodule.span (ZMod p) (Set.range fun k : Fin m ↦ z j ^ (k : ℕ)) := by
        have hrepr : (⟨y, hy_mem⟩ : IntermediateField.adjoin (ZMod p) ({z j} : Set F)) ∈
            Submodule.span (ZMod p) (Set.range pb.basis) := by rw [pb.basis.span_eq]; trivial
        have hspan : ∀ u : IntermediateField.adjoin (ZMod p) ({z j} : Set F),
            u ∈ Submodule.span (ZMod p) (Set.range pb.basis) →
              (u : F) ∈ Submodule.span (ZMod p) (Set.range fun k : Fin m ↦ z j ^ (k : ℕ)) := by
          intro u hu
          refine Submodule.span_induction ?_
            (by rw [ZeroMemClass.coe_zero]; exact Submodule.zero_mem _)
            (fun u₁ u₂ _ _ hu₁ hu₂ ↦ by rw [AddMemClass.coe_add]; exact Submodule.add_mem _ hu₁ hu₂)
            (fun a u₁ _ hu₁ ↦ by rw [SetLike.val_smul]; exact Submodule.smul_mem _ a hu₁) hu
          rintro _ ⟨i, rfl⟩
          have hdim : pb.dim = m := by rw [IntermediateField.adjoin.powerBasis_dim, hdeg j]
          have hpow : ((pb.basis i : IntermediateField.adjoin (ZMod p) ({z j} : Set F)) : F) =
              z j ^ (i : ℕ) := by
            rw [pb.basis_eq_pow, IntermediateField.coe_pow]; rfl
          rw [hpow]
          exact Submodule.subset_span ⟨⟨i.1, hdim ▸ i.isLt⟩, rfl⟩
        exact hspan ⟨y, hy_mem⟩ hrepr
      refine Submodule.span_induction ?_ (by rw [mul_zero, map_zero])
        (fun u v _ _ hu hv ↦ by rw [mul_add, map_add, hu, hv, add_zero])
        (fun a u _ hu ↦ by rw [mul_smul_comm, map_smul, hu, smul_zero]) hy_span
      rintro _ ⟨k, rfl⟩; exact htr_pow k
    have hnondeg := (traceForm_nondegenerate (ZMod p) F).1 (α j * aeval (z j) Q)
    exact (mul_eq_zero.mp (hnondeg fun y ↦ by
      simpa [Algebra.traceForm_apply] using htr_all y)).resolve_right hQ_aeval_ne

private lemma finrank_zmod_three_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hF : Fintype.card F = 3 ^ m) : Module.finrank (ZMod 3) F = m := by
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := F)
  rw [Nat.card_eq_fintype_card, Nat.card_zmod, hF] at hpow
  exact (Nat.pow_right_injective (by decide : 1 < 3) hpow).symm

private lemma four_mul_le_three_pow_sub_one {m : ℕ} (hm : 5 ≤ m) : 4 * m ≤ 3 ^ m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h3 : 3 * (3 ^ k - 1) ≤ 3 ^ (k + 1) - 1 := by
      zify [Nat.one_le_pow k 3 (by decide), Nat.one_le_pow (k + 1) 3 (by decide)]
      rw [pow_succ']; omega
    exact (by omega : 4 * (k + 1) ≤ 3 * (4 * k)).trans ((Nat.mul_le_mul_left 3 ih).trans h3)

/-- When `|F| = 3 ^ m` (`m ≥ 5`) and `π` is a primitive `(|F| - 1)`-th root of unity, `codeC2Map`
is injective. -/
theorem codeC2Map_injective (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] {π : F}
    {m : ℕ} (hm : 5 ≤ m) (hF : Fintype.card F = 3 ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    Function.Injective (codeC2Map F π) := by
  have hm1 : 1 ≤ m := by omega
  have hfin : Module.finrank (ZMod 3) F = m := finrank_zmod_three_eq hF
  have hπ' : IsPrimitiveRoot π (3 ^ m - 1) := by rwa [← hF]
  have : NeZero (3 ^ m - 1) := Nat.neZero_pow_sub_one (by decide) hm1
  have hdeg_one : (minpoly (ZMod 3) (π ^ 1)).natDegree = m := by
    have hcop : (3 : ℕ).Coprime (3 ^ m - 1) := Nat.coprime_pow_sub_one (by decide) (by omega)
    rw [← hπ'.pow_val_natCast 1, Nat.cast_one,
      ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset (ZMod 3) hπ' 1, ZMod.card,
      ZMod.card_cyclotomicCoset_one hcop, ZMod.orderOf_natCast_pow_sub_one (by decide) hm1]
  have hdeg_pow (i : ℕ) (hi : i ≤ 2) :
      (minpoly (ZMod 3) (π ^ (1 + 3 ^ i))).natDegree = m := by
    rw [← hπ'.pow_val_natCast (1 + 3 ^ i),
      ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset (ZMod 3) hπ'
        ((1 + 3 ^ i : ℕ) : ZMod (3 ^ m - 1)), ZMod.card,
      ZMod.card_cyclotomicCoset_one_add_pow (by decide) hm1 (by omega),
      ite_eq_right_iff.mpr fun hm2 ↦ absurd hm2 (by omega)]
  have hne_one (i : ℕ) (hi : i ≤ 2) :
      minpoly (ZMod 3) (π ^ (1 + 3 ^ i)) ≠ minpoly (ZMod 3) (π ^ 1) := by
    rw [← hπ'.pow_val_natCast (1 + 3 ^ i), ← hπ'.pow_val_natCast 1, Nat.cast_one, ne_eq,
      ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset (ZMod 3) hπ', ZMod.card]
    exact ZMod.one_add_pow_notMem_cyclotomicCoset_one_of_three_le (by decide) (by omega)
  have hne_pow (i₁ i₂ : ℕ) (h12 : i₁ < i₂) (hi₂ : i₂ ≤ 2) :
      minpoly (ZMod 3) (π ^ (1 + 3 ^ i₁)) ≠ minpoly (ZMod 3) (π ^ (1 + 3 ^ i₂)) := by
    rw [← hπ'.pow_val_natCast (1 + 3 ^ i₁), ← hπ'.pow_val_natCast (1 + 3 ^ i₂), ne_eq,
      ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset (ZMod 3) hπ', ZMod.card]
    intro hmem
    exact Finset.disjoint_left.mp
      (ZMod.disjoint_cyclotomicCoset_one_add_pow (p := 3) (m := m) (by decide) h12 (by omega))
      (ZMod.self_mem_cyclotomicCoset (3 ^ m - 1) 3 ((1 + 3 ^ i₁ : ℕ) : ZMod (3 ^ m - 1))) hmem
  refine tupleCyclicEvalMap_injective_of_pairwise_ne 3 F hπ ![1, 2, 4, 10] ?_ ?_ ?_
  · intro j; rw [hfin]; fin_cases j
    · exact hdeg_one
    · simpa using hdeg_pow 0 (by decide)
    · simpa using hdeg_pow 1 (by decide)
    · simpa using hdeg_pow 2 (by decide)
  · suffices hlt : ∀ a b : Fin 4, a < b →
        minpoly (ZMod 3) (π ^ (![1, 2, 4, 10] : Fin 4 → ℕ) a) ≠
          minpoly (ZMod 3) (π ^ (![1, 2, 4, 10] : Fin 4 → ℕ) b) by
      intro j₁ j₂ hj; rcases lt_trichotomy j₁ j₂ with h | rfl | h
      · exact hlt j₁ j₂ h
      · exact absurd rfl hj
      · exact (hlt j₂ j₁ h).symm
    intro a b hab
    fin_cases a <;> fin_cases b <;> try contradiction
    · exact (hne_one 0 (by decide)).symm
    · exact (hne_one 1 (by decide)).symm
    · exact (hne_one 2 (by decide)).symm
    · simpa using hne_pow 0 1 (by decide) (by decide)
    · simpa using hne_pow 0 2 (by decide) (by decide)
    · simpa using hne_pow 1 2 (by decide) (by decide)
  · rw [hfin, hF]; exact four_mul_le_three_pow_sub_one hm

/-- When `|F| = 3 ^ m` (`m ≥ 5`) and `π` is a primitive `(|F| - 1)`-th root of unity, `codeC1Map`
is injective. -/
theorem codeC1Map_injective (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] {π : F}
    {m : ℕ} (hm : 5 ≤ m) (hF : Fintype.card F = 3 ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    Function.Injective (codeC1Map F π) := by
  have hinj2 := codeC2Map_injective F hm hF hπ
  intro α β hαβ
  have hcons : codeC2Map F π (Fin.cons 0 α) = codeC2Map F π (Fin.cons 0 β) := by
    ext i
    have hi := congrFun hαβ i
    simp only [codeC1Map_def, codeC2Map_def, tupleCyclicEvalMap_apply, Fin.sum_univ_four,
      Fin.sum_univ_three, Fin.cons_zero, zero_mul, map_zero, zero_add] at hi ⊢
    exact hi
  have hfeq := hinj2 hcons
  ext j; simpa using congrFun hfeq j.succ

/-- Exact `ZMod 3`-dimension of `codeC1 F π`: `3 * m` when `|F| = 3 ^ m` (`m ≥ 5`). -/
theorem finrank_codeC1 (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] {π : F}
    {m : ℕ} (hm : 5 ≤ m) (hF : Fintype.card F = 3 ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    Module.finrank (ZMod 3) (codeC1 F π) = 3 * m := by
  let e : (Fin 3 → F) ≃ₗ[ZMod 3] LinearMap.range (codeC1Map F π) :=
    LinearEquiv.ofInjective (codeC1Map F π) (codeC1Map_injective F hm hF hπ)
  rw [codeC1_eq_range, ← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_zmod_three_eq hF]

/-- Exact `ZMod 3`-dimension of `codeC2 F π`: `4 * m` when `|F| = 3 ^ m` (`m ≥ 5`). -/
theorem finrank_codeC2 (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F] {π : F}
    {m : ℕ} (hm : 5 ≤ m) (hF : Fintype.card F = 3 ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) :
    Module.finrank (ZMod 3) (codeC2 F π) = 4 * m := by
  let e : (Fin 4 → F) ≃ₗ[ZMod 3] LinearMap.range (codeC2Map F π) :=
    LinearEquiv.ofInjective (codeC2Map F π) (codeC2Map_injective F hm hF hπ)
  rw [codeC2_eq_range, ← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_zmod_three_eq hF]

private lemma weightDistribution_range_eq_card_filter {ι : ℕ} {R V : Type*}
    [Zero V] [DecidableEq V] [Fintype R] (f : R → Fin ι → V)
    (hf : Function.Injective f) (w : ℕ) :
    Set.weightDistribution (Set.range f) w = #{r : R | hammingNorm (f r) = w} := by
  classical
  rw [Set.weightDistribution_def]
  let e : {r : R // hammingNorm (f r) = w} ≃
      {v : Fin ι → V // v ∈ Set.range f ∧ hammingNorm v = w} :=
    { toFun := fun ⟨r, hr⟩ ↦ ⟨f r, ⟨r, rfl⟩, hr⟩
      invFun := fun ⟨v, hv, hw⟩ ↦ ⟨hv.choose, by rw [hv.choose_spec]; exact hw⟩
      left_inv := fun ⟨r, hr⟩ ↦ Subtype.ext (hf (Set.mem_range.mp ⟨r, rfl⟩).choose_spec)
      right_inv := fun ⟨v, hv, hw⟩ ↦ Subtype.ext hv.choose_spec }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Weight distribution of `codeC1 F π` equals the coefficient-filter count over `Fin 3 → F`. -/
theorem weightDistribution_codeC1_eq_card_filter (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {π : F} {m : ℕ} (hm : 5 ≤ m) (hF : Fintype.card F = 3 ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) (w : ℕ) :
    (codeC1 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution w =
      #{α : Fin 3 → F | hammingNorm (codeC1Map F π α) = w} := by
  have hset : (codeC1 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)) =
      Set.range (codeC1Map F π) := by rw [codeC1_eq_range]; rfl
  rw [hset]
  exact weightDistribution_range_eq_card_filter (codeC1Map F π) (codeC1Map_injective F hm hF hπ) w

/-- Weight distribution of `codeC2 F π` equals the coefficient-filter count over `Fin 4 → F`. -/
theorem weightDistribution_codeC2_eq_card_filter (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 3) F] {π : F} {m : ℕ} (hm : 5 ≤ m) (hF : Fintype.card F = 3 ^ m)
    (hπ : IsPrimitiveRoot π (Fintype.card F - 1)) (w : ℕ) :
    (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)).weightDistribution w =
      #{α : Fin 4 → F | hammingNorm (codeC2Map F π α) = w} := by
  have hset : (codeC2 F π : Set (Fin (Fintype.card F - 1) → ZMod 3)) =
      Set.range (codeC2Map F π) := by rw [codeC2_eq_range]; rfl
  rw [hset]
  exact weightDistribution_range_eq_card_filter (codeC2Map F π) (codeC2Map_injective F hm hF hπ) w

/-- Concrete `[Nontrivial]` non-vacuity witness for `codeC1` and `codeC2` over `𝔽_{3^5}`. -/
theorem exists_codeC1_codeC2_galoisField_three_five :
    let _ : Fintype (GaloisField 3 5) := Fintype.ofFinite (GaloisField 3 5)
    ∃ π : GaloisField 3 5,
      IsPrimitiveRoot π (Fintype.card (GaloisField 3 5) - 1) ∧
      TauCeti.IsCyclicCode (codeC1 (GaloisField 3 5) π) ∧
      TauCeti.IsCyclicCode (codeC2 (GaloisField 3 5) π) ∧
      Module.finrank (ZMod 3) (codeC1 (GaloisField 3 5) π) = 15 ∧
      Module.finrank (ZMod 3) (codeC2 (GaloisField 3 5) π) = 20 := by
  intro _
  classical
  have hcard : Fintype.card (GaloisField 3 5) = 3 ^ 5 := by
    rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card 3 (n := 5) (by decide)
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 3 5)ˣ)
  have hord : orderOf (u : GaloisField 3 5) = Fintype.card (GaloisField 3 5) - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units]
  have hπ : IsPrimitiveRoot (u : GaloisField 3 5) (Fintype.card (GaloisField 3 5) - 1) := by
    rw [IsPrimitiveRoot.iff_def, ← hord]
    exact ⟨pow_orderOf_eq_one _, fun _ h ↦ orderOf_dvd_of_pow_eq_one h⟩
  refine ⟨u, hπ, isCyclicCode_codeC1 _ hπ, isCyclicCode_codeC2 _ hπ, ?_, ?_⟩
  · simpa using finrank_codeC1 (GaloisField 3 5) (by decide) hcard hπ
  · simpa using finrank_codeC2 (GaloisField 3 5) (by decide) hcard hπ

end CanonicalCodes

/-! ### 3. Trace quadratic polynomials, Gram matrices, and quadratic Gauss sums (`FL002`) -/

section TraceQuadraticAndFL002

/-- The quadratic-type polynomial `∑ i : Fin (d + 1), c i * x ^ (p ^ i + 1)` over `F`. -/
def traceQuadPoly (p : ℕ) {F : Type*} [Field F] (d : ℕ) (c : Fin (d + 1) → F) (x : F) : F :=
  ∑ i : Fin (d + 1), c i * x ^ (p ^ i.val + 1)

/-- Defining equation for `traceQuadPoly`. -/
theorem traceQuadPoly_def (p : ℕ) {F : Type*} [Field F] (d : ℕ) (c : Fin (d + 1) → F) (x : F) :
    traceQuadPoly p d c x = ∑ i : Fin (d + 1), c i * x ^ (p ^ i.val + 1) := rfl

/-- Exponential sum `∑ x : F, ζ_p ^ Tr(traceQuadPoly p d c x)`. -/
noncomputable def expSumQuadPoly (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) : ℂ :=
  ∑ x : F, ZMod.stdAddChar (Algebra.trace (ZMod p) F (traceQuadPoly p d c x))

/-- Defining equation for `expSumQuadPoly`. -/
theorem expSumQuadPoly_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) :
    expSumQuadPoly p F d c =
      ∑ x : F, ZMod.stdAddChar (Algebra.trace (ZMod p) F (traceQuadPoly p d c x)) := rfl

/-- `expSumQuadPoly` coincides with `expSumTuple` for exponents `i ↦ p ^ i + 1`. -/
theorem expSumQuadPoly_eq_expSumTuple (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) :
    expSumQuadPoly p F d c = expSumTuple p F (fun i : Fin (d + 1) ↦ p ^ i.val + 1) c := rfl

/-- At `d = 2`, `expSumQuadPoly p F 2 α` coincides with `expSumTuple p F ![2, p + 1, p ^ 2 + 1] α`.
-/
theorem expSumQuadPoly_two_eq_expSumTuple (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (α : Fin 3 → F) :
    expSumQuadPoly p F 2 α = expSumTuple p F ![2, p + 1, p ^ 2 + 1] α := by
  rw [expSumQuadPoly_def, expSumTuple_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 2
  rw [traceQuadPoly_def, Fin.sum_univ_three, Fin.sum_univ_three]
  have hs0 : (![2, p + 1, p ^ 2 + 1] : Fin 3 → ℕ) 0 = 2 := rfl
  have hs1 : (![2, p + 1, p ^ 2 + 1] : Fin 3 → ℕ) 1 = p + 1 := rfl
  have hs2 : (![2, p + 1, p ^ 2 + 1] : Fin 3 → ℕ) 2 = p ^ 2 + 1 := rfl
  rw [hs0, hs1, hs2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]

/-- Coordinate representation of `traceQuadPoly` via `FiniteField.traceQuadMatrix` when `p ≠ 2`. -/
theorem dotProduct_traceQuadMatrix_equivFun_symm {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*}
    [Field F] [Algebra (ZMod p) F] {m : ℕ} (d : ℕ) (c : Fin (d + 1) → F)
    (b : Module.Basis (Fin m) (ZMod p) F) (X : Fin m → ZMod p) :
    X ⬝ᵥ FiniteField.traceQuadMatrix p d c b *ᵥ X =
      Algebra.trace (ZMod p) F (traceQuadPoly p d c (b.equivFun.symm X)) := by
  have hrepr : ⇑(b.repr (b.equivFun.symm X)) = X := by
    ext i; change b.equivFun (b.equivFun.symm X) i = X i; rw [b.equivFun.apply_symm_apply]
  simpa only [hrepr, traceQuadPoly_def] using
    FiniteField.dotProduct_traceQuadMatrix_mulVec hp d c b (b.equivFun.symm X)

/-- Matrix quadratic-form representation of `expSumQuadPoly` when `p ≠ 2`. -/
theorem expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (d : ℕ)
    (c : Fin (d + 1) → F) (b : Module.Basis (Fin m) (ZMod p) F) :
    expSumQuadPoly p F d c =
      ∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ FiniteField.traceQuadMatrix p d c b *ᵥ X) := by
  rw [expSumQuadPoly_def, ← b.equivFun.symm.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun X _ ↦ by
    rw [LinearEquiv.coe_toEquiv, dotProduct_traceQuadMatrix_equivFun_symm hp d c b X]

/-- Coordinate shift vector `A_i = Tr(δ * b_i)` representing `Tr(δ * x)` in basis `b`. -/
noncomputable def traceShiftVec (p : ℕ) {F : Type*} [Field F] [Algebra (ZMod p) F] {m : ℕ}
    (b : Module.Basis (Fin m) (ZMod p) F) (δ : F) : Fin m → ZMod p :=
  fun i ↦ Algebra.trace (ZMod p) F (δ * b i)

/-- Defining equation for `traceShiftVec`. -/
theorem traceShiftVec_def (p : ℕ) {F : Type*} [Field F] [Algebra (ZMod p) F] {m : ℕ}
    (b : Module.Basis (Fin m) (ZMod p) F) (δ : F) (i : Fin m) :
    traceShiftVec p b δ i = Algebra.trace (ZMod p) F (δ * b i) := rfl

/-- Dot-product identity `traceShiftVec p b δ ⬝ᵥ X = Tr(δ * b.equivFun.symm X)`. -/
theorem traceShiftVec_dotProduct (p : ℕ) {F : Type*} [Field F] [Algebra (ZMod p) F] {m : ℕ}
    (b : Module.Basis (Fin m) (ZMod p) F) (δ : F) (X : Fin m → ZMod p) :
    traceShiftVec p b δ ⬝ᵥ X = Algebra.trace (ZMod p) F (δ * b.equivFun.symm X) := by
  rw [b.equivFun_symm_apply, Finset.mul_sum, map_sum]
  simp only [dotProduct, traceShiftVec_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

/-- Shifted quadratic exponential sum `∑ x : F, ζ_p ^ Tr(traceQuadPoly p d c x + δ * x)`. -/
noncomputable def expSumShiftedQuadPoly (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) (δ : F) : ℂ :=
  ∑ x : F, ZMod.stdAddChar (Algebra.trace (ZMod p) F (traceQuadPoly p d c x + δ * x))

/-- Defining equation for `expSumShiftedQuadPoly`. -/
theorem expSumShiftedQuadPoly_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) (δ : F) :
    expSumShiftedQuadPoly p F d c δ =
      ∑ x : F, ZMod.stdAddChar (Algebra.trace (ZMod p) F (traceQuadPoly p d c x + δ * x)) := rfl

/-- Punctured shifted quadratic exponential sum
`∑ a ∈ 𝔽_p^*, S'(a • c, a • δ)`. -/
noncomputable def puncturedExpSumShiftedQuadPoly (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Fintype F] [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) (δ : F) : ℂ :=
  ∑ a ∈ Finset.univ.erase (0 : ZMod p),
    expSumShiftedQuadPoly p F d (fun i ↦ algebraMap (ZMod p) F a * c i)
      (algebraMap (ZMod p) F a * δ)

/-- Defining equation for `puncturedExpSumShiftedQuadPoly`. -/
theorem puncturedExpSumShiftedQuadPoly_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) (δ : F) :
    puncturedExpSumShiftedQuadPoly p F d c δ = ∑ a ∈ Finset.univ.erase (0 : ZMod p),
      expSumShiftedQuadPoly p F d (fun i ↦ algebraMap (ZMod p) F a * c i)
        (algebraMap (ZMod p) F a * δ) := rfl

/-- Matrix quadratic-form representation of `expSumShiftedQuadPoly` when `p ≠ 2`. -/
theorem expSumShiftedQuadPoly_eq_sum_stdAddChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (d : ℕ) (c : Fin (d + 1) → F) (δ : F)
    (b : Module.Basis (Fin m) (ZMod p) F) :
    expSumShiftedQuadPoly p F d c δ =
      ∑ X : Fin m → ZMod p,
        ZMod.stdAddChar
          (X ⬝ᵥ FiniteField.traceQuadMatrix p d c b *ᵥ X + traceShiftVec p b δ ⬝ᵥ X) := by
  rw [expSumShiftedQuadPoly_def, ← b.equivFun.symm.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun X _ ↦ by
    rw [LinearEquiv.coe_toEquiv, map_add, dotProduct_traceQuadMatrix_equivFun_symm hp d c b X,
      traceShiftVec_dotProduct]

/-- Identification of `puncturedExpSumShiftedQuadPoly` with `Matrix.puncturedQuadGaussSum`. -/
theorem puncturedExpSumShiftedQuadPoly_eq_puncturedQuadGaussSum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (d : ℕ)
    (c : Fin (d + 1) → F) (δ : F) (b : Module.Basis (Fin m) (ZMod p) F) :
    puncturedExpSumShiftedQuadPoly p F d c δ =
      Matrix.puncturedQuadGaussSum (FiniteField.traceQuadMatrix p d c b) (traceShiftVec p b δ) := by
  rw [puncturedExpSumShiftedQuadPoly_def, Matrix.puncturedQuadGaussSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [expSumShiftedQuadPoly_def, ← b.equivFun.symm.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  congr 1; rw [LinearEquiv.coe_toEquiv]
  have hpoly :
      traceQuadPoly p d (fun i ↦ algebraMap (ZMod p) F a * c i) (b.equivFun.symm X) +
          (algebraMap (ZMod p) F a * δ) * b.equivFun.symm X =
        a • (traceQuadPoly p d c (b.equivFun.symm X) + δ * b.equivFun.symm X) := by
    rw [traceQuadPoly_def, traceQuadPoly_def, Algebra.smul_def, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · ring
  rw [hpoly, map_smul, smul_eq_mul, map_add,
    dotProduct_traceQuadMatrix_equivFun_symm hp d c b X, traceShiftVec_dotProduct]

/-- At `p = 3` and `d = 2`, `expSumShiftedQuadPoly 3 F 2 ![α, β, γ] δ` equals
`expSumTuple 3 F ![1, 2, 4, 10] ![δ, α, β, γ]`. -/
theorem expSumShiftedQuadPoly_two_eq_expSumTuple (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 3) F] (α β γ δ : F) :
    expSumShiftedQuadPoly 3 F 2 ![α, β, γ] δ =
      expSumTuple 3 F ![1, 2, 4, 10] ![δ, α, β, γ] := by
  rw [expSumShiftedQuadPoly_def, expSumTuple_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 2
  rw [traceQuadPoly_def, Fin.sum_univ_three, Fin.sum_univ_four]
  have hc0 : (![α, β, γ] : Fin 3 → F) 0 = α := rfl
  have hc1 : (![α, β, γ] : Fin 3 → F) 1 = β := rfl
  have hc2 : (![α, β, γ] : Fin 3 → F) 2 = γ := rfl
  have hd0 : (![δ, α, β, γ] : Fin 4 → F) 0 = δ := rfl
  have hd1 : (![δ, α, β, γ] : Fin 4 → F) 1 = α := rfl
  have hd2 : (![δ, α, β, γ] : Fin 4 → F) 2 = β := rfl
  have hd3 : (![δ, α, β, γ] : Fin 4 → F) 3 = γ := rfl
  have hs0 : (![1, 2, 4, 10] : Fin 4 → ℕ) 0 = 1 := rfl
  have hs1 : (![1, 2, 4, 10] : Fin 4 → ℕ) 1 = 2 := rfl
  have hs2 : (![1, 2, 4, 10] : Fin 4 → ℕ) 2 = 4 := rfl
  have hs3 : (![1, 2, 4, 10] : Fin 4 → ℕ) 3 = 10 := rfl
  rw [hc0, hc1, hc2, hd0, hd1, hd2, hd3, hs0, hs1, hs2, hs3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

/-- At `p = 3` and `d = 2`, `puncturedExpSumShiftedQuadPoly 3 F 2 ![α, β, γ] δ` equals
`puncturedExpSumTuple 3 F ![1, 2, 4, 10] ![δ, α, β, γ]`. -/
theorem puncturedExpSumShiftedQuadPoly_two_eq_puncturedExpSumTuple (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 3) F] (α β γ δ : F) :
    puncturedExpSumShiftedQuadPoly 3 F 2 ![α, β, γ] δ =
      puncturedExpSumTuple 3 F ![1, 2, 4, 10] ![δ, α, β, γ] := by
  rw [puncturedExpSumShiftedQuadPoly_def, puncturedExpSumTuple_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : (fun i : Fin 3 ↦ algebraMap (ZMod 3) F a * ![α, β, γ] i) =
      ![algebraMap (ZMod 3) F a * α, algebraMap (ZMod 3) F a * β,
        algebraMap (ZMod 3) F a * γ] := by ext i; fin_cases i <;> rfl
  have h2 : (fun j : Fin 4 ↦ algebraMap (ZMod 3) F a * ![δ, α, β, γ] j) =
      ![algebraMap (ZMod 3) F a * δ, algebraMap (ZMod 3) F a * α,
        algebraMap (ZMod 3) F a * β, algebraMap (ZMod 3) F a * γ] := by
    ext j; fin_cases j <;> rfl
  rw [h1, h2, expSumShiftedQuadPoly_two_eq_expSumTuple]

/-- Signed prime `p^* = (-1 / p) * p`. -/
def pStar (p : ℕ) [Fact p.Prime] : ℤ := legendreSym p (-1) * (p : ℤ)

/-- Defining equation for `pStar`. -/
theorem pStar_def (p : ℕ) [Fact p.Prime] : pStar p = legendreSym p (-1) * (p : ℤ) := rfl

/-- Canonical complex square root `(p^* : ℂ) ^ (1 / 2)`. -/
noncomputable def sqrtPStar (p : ℕ) [Fact p.Prime] : ℂ := ((pStar p : ℤ) : ℂ) ^ ((1 : ℂ) / 2)

/-- Defining equation for `sqrtPStar`. -/
theorem sqrtPStar_def (p : ℕ) [Fact p.Prime] :
    sqrtPStar p = ((pStar p : ℤ) : ℂ) ^ ((1 : ℂ) / 2) := rfl

/-- For an odd prime `p`, `sqrtPStar p` equals `ZMod.quadGaussSum 1 p`. -/
theorem sqrtPStar_eq_quadGaussSum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    sqrtPStar p = ZMod.quadGaussSum 1 p := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hneg : legendreSym p (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
    rw [legendreSym.at_neg_one hp, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hodd)]
    obtain ⟨k, rfl⟩ := hodd; congr 1; omega
  rw [sqrtPStar_def, pStar_def, hneg, ZMod.quadGaussSum_one_of_odd hodd]; push_cast; rfl

/-- For an odd prime `p`, `sqrtPStar p = Complex.I ^ ((p - 1) / 2 % 2) * Real.sqrt p`. -/
theorem sqrtPStar_eq_I_pow_mul_sqrt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    sqrtPStar p = Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ) := by
  rw [sqrtPStar_eq_quadGaussSum hp,
    ZMod.quadGaussSum_one_of_odd_eq_I_pow ((Fact.out : p.Prime).odd_of_ne_two hp)]

/-- For an odd prime `p`, `(sqrtPStar p) ^ 2 = (pStar p : ℂ)`. -/
theorem sqrtPStar_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    sqrtPStar p ^ 2 = (pStar p : ℂ) := by
  rw [sqrtPStar_eq_quadGaussSum hp, ZMod.quadGaussSum_one_sq hp, pStar_def, Int.cast_mul,
    Int.cast_natCast]

private lemma rpow_sub_half_eq_pow_mul_sqrt_pow_of_pos {p : ℕ} (hp : 0 < p) {m r : ℕ} (hr : r ≤ m) :
    (((p : ℝ) ^ ((m : ℝ) - (r : ℝ) / 2) : ℝ) : ℂ) =
      (p : ℂ) ^ (m - r) * (Real.sqrt p : ℂ) ^ r := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hreal : (p : ℝ) ^ ((m : ℝ) - (r : ℝ) / 2) = (p : ℝ) ^ (m - r) * (Real.sqrt p) ^ r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) (m - r),
      ← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 2)) r, ← Real.rpow_mul hp0.le,
      ← Real.rpow_add hp0, Nat.cast_sub hr]
    congr 1; ring
  rw [hreal]; push_cast; rfl

/-- **Quadratic Gauss sum evaluation for `p ≡ 1 (mod 4)`**:
for symmetric `H : Matrix (Fin m) (Fin m) (ZMod p)`,
`∑ X, ζ_p ^ (X H Xᵀ) = hH.diagQuadChar * p ^ (m - r / 2)`. -/
theorem fl002_part_i_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) :
    let _ : Invertible (2 : ZMod p) := invertibleTwoZMod (by omega)
    ∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X) =
      (hH.diagQuadChar : ℂ) * (((p : ℝ) ^ ((m : ℝ) - (H.rank : ℝ) / 2) : ℝ) : ℂ) := by
  intro _
  have h1 := hH.sum_stdAddChar_dotProduct_mulVec_of_mod_four_eq_one hp4 (a := 1) one_ne_zero
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp only [one_mul, ZMod.val_one, Nat.cast_one, legendreSym.at_one, Int.cast_one, one_pow,
    Fintype.card_fin] at h1
  rw [h1, rpow_sub_half_eq_pow_mul_sqrt_pow_of_pos (Fact.out : p.Prime).pos
    (by simpa using H.rank_le_card_height)]; ring

/-- **Quadratic Gauss sum evaluation for `p ≡ 3 (mod 4)`**:
for symmetric `H : Matrix (Fin m) (Fin m) (ZMod p)`,
`∑ X, ζ_p ^ (X H Xᵀ) = I ^ r * hH.diagQuadChar * p ^ (m - r / 2)`. -/
theorem fl002_part_i_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) :
    let _ : Invertible (2 : ZMod p) := invertibleTwoZMod (by omega)
    ∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X) =
      Complex.I ^ H.rank * (hH.diagQuadChar : ℂ) *
        (((p : ℝ) ^ ((m : ℝ) - (H.rank : ℝ) / 2) : ℝ) : ℂ) := by
  intro _
  have h3 := hH.sum_stdAddChar_dotProduct_mulVec_of_mod_four_eq_three hp4 (a := 1) one_ne_zero
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp only [one_mul, ZMod.val_one, Nat.cast_one, legendreSym.at_one, Int.cast_one, one_pow,
    Fintype.card_fin] at h3
  rw [h3, rpow_sub_half_eq_pow_mul_sqrt_pow_of_pos (Fact.out : p.Prime).pos
    (by simpa using H.rank_le_card_height)]; ring

/-- Explicit-diagonalization `legendreSym` form of the quadratic Gauss sum when `p ≡ 1 (mod 4)`. -/
theorem fl002_part_i_mod_four_eq_one_of_diagonal {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {m : ℕ}
    {H M : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) {d : Fin m → ZMod p} (hM : IsUnit M)
    (hdiag : M * H * Mᵀ = Matrix.diagonal d) :
    ∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X) =
      (legendreSym p ((∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i).val : ℤ) : ℂ) *
        (((p : ℝ) ^ ((m : ℝ) - (H.rank : ℝ) / 2) : ℝ) : ℂ) := by
  have h := hH.sum_stdAddChar_dotProduct_mulVec_eq_of_mul_mul_transpose_eq_diagonal (by omega)
    hM hdiag (a := 1) one_ne_zero
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp only [one_mul, ZMod.val_one, Nat.cast_one, legendreSym.at_one, Int.cast_one, one_pow,
    show (p - 1) / 2 % 2 = 0 by omega, mul_zero, pow_zero, mul_one, Fintype.card_fin,
    ZMod.quadraticChar_val_eq_legendreSym] at h
  rw [h, rpow_sub_half_eq_pow_mul_sqrt_pow_of_pos (Fact.out : p.Prime).pos
    (by simpa using H.rank_le_card_height)]; ring

/-- Explicit-diagonalization `legendreSym` form of the quadratic Gauss sum when `p ≡ 3 (mod 4)`. -/
theorem fl002_part_i_mod_four_eq_three_of_diagonal {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {m : ℕ} {H M : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) {d : Fin m → ZMod p}
    (hM : IsUnit M) (hdiag : M * H * Mᵀ = Matrix.diagonal d) :
    ∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X) =
      Complex.I ^ H.rank *
        (legendreSym p ((∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i).val : ℤ) : ℂ) *
        (((p : ℝ) ^ ((m : ℝ) - (H.rank : ℝ) / 2) : ℝ) : ℂ) := by
  have h := hH.sum_stdAddChar_dotProduct_mulVec_eq_of_mul_mul_transpose_eq_diagonal (by omega)
    hM hdiag (a := 1) one_ne_zero
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp only [one_mul, ZMod.val_one, Nat.cast_one, legendreSym.at_one, Int.cast_one, one_pow,
    show (p - 1) / 2 % 2 = 1 by omega, mul_one, Fintype.card_fin,
    ZMod.quadraticChar_val_eq_legendreSym] at h
  rw [h, rpow_sub_half_eq_pow_mul_sqrt_pow_of_pos (Fact.out : p.Prime).pos
    (by simpa using H.rank_le_card_height)]; ring

/-- **Affine-shifted quadratic Gauss sum, solvable case**:
when `2 • (H *ᵥ B) + A = 0`,
`∑ X, ζ_p ^ (X H Xᵀ + A Xᵀ) = ζ_p ^ ((2 : ZMod p)⁻¹ * (A ⬝ᵥ B)) * ∑ X, ζ_p ^ (X H Xᵀ)`. -/
theorem fl002_part_ii_solvable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) {A B : Fin m → ZMod p}
    (hB : (2 : ZMod p) • (H *ᵥ B) + A = 0) :
    ∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X + A ⬝ᵥ X) =
      ZMod.stdAddChar ((2 : ZMod p)⁻¹ * (A ⬝ᵥ B)) *
        ∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X) :=
  hH.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_mul (by rwa [ZMod.ringChar_zmod_n]) hB
    ZMod.stdAddChar

/-- **Affine-shifted quadratic Gauss sum, unsolvable case**:
when `2 • (H *ᵥ Y) + A = 0` has no solution `Y`, `∑ X, ζ_p ^ (X H Xᵀ + A Xᵀ) = 0`. -/
theorem fl002_part_ii_unsolvable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) {A : Fin m → ZMod p}
    (hnot : ¬ ∃ Y : Fin m → ZMod p, (2 : ZMod p) • (H *ᵥ Y) + A = 0) :
    ∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X + A ⬝ᵥ X) = 0 :=
  hH.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_zero_complex (by rwa [ZMod.ringChar_zmod_n])
    hnot (ZMod.isPrimitive_stdAddChar p)

end TraceQuadraticAndFL002

/-! ### 4. Section 2.2: `ES02`, `RO01`, and `R0022` -/

section Section22

private lemma diagQuadChar_mul_legendreSym_mem {p : ℕ} [Fact p.Prime] [Invertible (2 : ZMod p)]
    {m : ℕ} {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) (k : ℕ) :
    hH.diagQuadChar * legendreSym p (-1) ^ k = 1 ∨
      hH.diagQuadChar * legendreSym p (-1) ^ k = -1 := by
  have hneg1 : legendreSym p (-1) = 1 ∨ legendreSym p (-1) = -1 :=
    legendreSym.eq_one_or_neg_one p (by simp)
  rcases hH.diagQuadChar_eq_one_or_neg_one with h1 | h1 <;>
    rcases hneg1 with h2 | h2 <;> rcases Nat.even_or_odd k with hk' | hk' <;>
    simp [h1, h2, hk'.neg_one_pow]

/-- **Even-rank punctured exponential sum** (matrix form):
if `H.rank` is even, there exists `ε ∈ {1, -1}` such that
`∑ X, ζ_p^(X H Xᵀ) = ε * p^(m - r / 2)` and
`puncturedQuadGaussSum H 0 = ε * (p - 1) * p^(m - r / 2)`. -/
theorem es02_even_rank {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) (heven : Even H.rank) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X) =
        (ε : ℂ) * (p : ℂ) ^ (m - H.rank / 2)) ∧
      (Matrix.puncturedQuadGaussSum H 0 =
        (ε : ℂ) * ((p : ℂ) - 1) * (p : ℂ) ^ (m - H.rank / 2)) := by
  let _ : Invertible (2 : ZMod p) := invertibleTwoZMod hp
  obtain ⟨k, hk⟩ := heven
  have hr : H.rank = 2 * k := by omega
  refine ⟨hH.diagQuadChar * legendreSym p (-1) ^ k, diagQuadChar_mul_legendreSym_mem hH k, ?_, ?_⟩
  · have hS := hH.sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul hr (a := 1) one_ne_zero
    simp only [one_mul, Fintype.card_fin] at hS
    rw [hr, Nat.mul_div_right k (by decide), hS]; push_cast; rfl
  · have hR := hH.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_of_even_rank hp ⟨k, by omega⟩
    have hS := hH.sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul hr (a := 1) one_ne_zero
    simp only [one_mul, Fintype.card_fin] at hS
    simp only [Matrix.puncturedQuadGaussSum_def]
    simp_rw [zero_dotProduct, add_zero]
    rw [hR, hS, hr, Nat.mul_div_right k (by decide)]; push_cast; ring

/-- **Odd-rank punctured exponential sum** (matrix form):
if `H.rank` is odd, there exists `ε ∈ {1, -1}` such that
`∑ X, ζ_p^(X H Xᵀ) = ε * sqrtPStar p * p^(m - (r + 1) / 2)` and
`puncturedQuadGaussSum H 0 = 0`. -/
theorem es02_odd_rank {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) (hodd : Odd H.rank) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X) =
        (ε : ℂ) * sqrtPStar p * (p : ℂ) ^ (m - (H.rank + 1) / 2)) ∧
      (Matrix.puncturedQuadGaussSum H 0 = 0) := by
  let _ : Invertible (2 : ZMod p) := invertibleTwoZMod hp
  obtain ⟨k, hr⟩ := hodd
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  refine ⟨hH.diagQuadChar * legendreSym p (-1) ^ k, diagQuadChar_mul_legendreSym_mem hH k, ?_, ?_⟩
  · have hS :=
      hH.sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul_add_one hr (a := 1) one_ne_zero
    simp only [one_mul, ZMod.val_one, Nat.cast_one, legendreSym.at_one, Int.cast_one,
      Fintype.card_fin] at hS
    rw [hS, ← sqrtPStar_eq_quadGaussSum hp, show (H.rank + 1) / 2 = k + 1 by rw [hr]; omega,
      show m - (k + 1) = m - k - 1 by omega]
    push_cast; ring
  · simp only [Matrix.puncturedQuadGaussSum_def]
    simp_rw [zero_dotProduct, add_zero]
    exact hH.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_of_odd_rank hp ⟨k, hr⟩

private lemma puncturedExpSumTuple_eq_puncturedQuadGaussSum_zero {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ}
    (b : Module.Basis (Fin m) (ZMod p) F) (d : ℕ) (c : Fin (d + 1) → F) :
    puncturedExpSumTuple p F (fun i : Fin (d + 1) ↦ p ^ i.val + 1) c =
      Matrix.puncturedQuadGaussSum (FiniteField.traceQuadMatrix p d c b) 0 := by
  have hp0 := puncturedExpSumShiftedQuadPoly_eq_puncturedQuadGaussSum hp d c 0 b
  have hvec : traceShiftVec p b (0 : F) = 0 := by ext; simp [traceShiftVec_def]
  rw [hvec] at hp0
  rw [← hp0, puncturedExpSumTuple_def, puncturedExpSumShiftedQuadPoly_def]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp [expSumTuple_def, expSumShiftedQuadPoly_def, traceQuadPoly_def]

/-- Trace-polynomial / `puncturedExpSumTuple` specialization for even rank. -/
theorem es02_quadPoly_even_rank {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) (d : ℕ)
    (c : Fin (d + 1) → F) (heven : Even (FiniteField.traceQuadMatrix p d c b).rank) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (expSumQuadPoly p F d c =
        (ε : ℂ) * (p : ℂ) ^ (m - (FiniteField.traceQuadMatrix p d c b).rank / 2)) ∧
      (puncturedExpSumTuple p F (fun i : Fin (d + 1) ↦ p ^ i.val + 1) c =
        (ε : ℂ) * ((p : ℂ) - 1) *
          (p : ℂ) ^ (m - (FiniteField.traceQuadMatrix p d c b).rank / 2)) := by
  obtain ⟨ε, hε, hS, hR⟩ := es02_even_rank hp (FiniteField.traceQuadMatrix_isSymm p d c b) heven
  refine ⟨ε, hε, ?_, ?_⟩
  · rwa [expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix hp d c b]
  · rwa [puncturedExpSumTuple_eq_puncturedQuadGaussSum_zero hp b d c]

/-- Trace-polynomial / `puncturedExpSumTuple` specialization for odd rank. -/
theorem es02_quadPoly_odd_rank {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) (d : ℕ)
    (c : Fin (d + 1) → F) (hodd : Odd (FiniteField.traceQuadMatrix p d c b).rank) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (expSumQuadPoly p F d c =
        (ε : ℂ) * sqrtPStar p *
          (p : ℂ) ^ (m - ((FiniteField.traceQuadMatrix p d c b).rank + 1) / 2)) ∧
      (puncturedExpSumTuple p F (fun i : Fin (d + 1) ↦ p ^ i.val + 1) c = 0) := by
  obtain ⟨ε, hε, hS, hR⟩ := es02_odd_rank hp (FiniteField.traceQuadMatrix_isSymm p d c b) hodd
  refine ⟨ε, hε, ?_, ?_⟩
  · rwa [expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix hp d c b]
  · rwa [puncturedExpSumTuple_eq_puncturedQuadGaussSum_zero hp b d c]

/-- **Odd-rank sign symmetry (rank-filtered form)**:
for fixed odd rank `r`, the number of tuples `c : Fin (d + 1) → F` whose trace quadratic form
has rank `r` and exponential sum `sqrtPStar p * p ^ (m - (r + 1) / 2)` equals the number with
exponential sum `-sqrtPStar p * p ^ (m - (r + 1) / 2)`. -/
theorem ro01_card_rank_eq_neg {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) (d : ℕ) {r : ℕ}
    (hr : Odd r) :
    #{c : Fin (d + 1) → F | (FiniteField.traceQuadMatrix p d c b).rank = r ∧
        expSumQuadPoly p F d c = sqrtPStar p * (p : ℂ) ^ (m - (r + 1) / 2)} =
      #{c : Fin (d + 1) → F | (FiniteField.traceQuadMatrix p d c b).rank = r ∧
        expSumQuadPoly p F d c = -(sqrtPStar p * (p : ℂ) ^ (m - (r + 1) / 2))} := by
  classical
  have h := Matrix.IsSymm.card_rank_eq_and_sum_stdAddChar_eq_neg hp
    (FiniteField.traceQuadMatrixLinearMap p b d)
    (fun c ↦ FiniteField.traceQuadMatrix_isSymm p d c b) hr
    (sqrtPStar p * (p : ℂ) ^ (m - (r + 1) / 2))
  simp_rw [FiniteField.traceQuadMatrixLinearMap_apply,
    ← expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix hp d _ b] at h
  exact h

/-- **Odd-rank sign symmetry (unfiltered power form)**:
for any `s : ℕ`, the number of tuples `c : Fin (d + 1) → F` with
`expSumQuadPoly p F d c = sqrtPStar p * p ^ s` equals the number with `-sqrtPStar p * p ^ s`. -/
theorem ro01_card_eq_neg {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) (d s : ℕ) :
    #{c : Fin (d + 1) → F | expSumQuadPoly p F d c = sqrtPStar p * (p : ℂ) ^ s} =
      #{c : Fin (d + 1) → F | expSumQuadPoly p F d c = -(sqrtPStar p * (p : ℂ) ^ s)} := by
  classical
  have h := Matrix.IsSymm.card_sum_stdAddChar_eq_of_odd_power hp
    (FiniteField.traceQuadMatrixLinearMap p b d)
    (fun c ↦ FiniteField.traceQuadMatrix_isSymm p d c b) (ε := 1) (Or.inl rfl) s
  simp_rw [FiniteField.traceQuadMatrixLinearMap_apply,
    ← expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix hp d _ b, Int.cast_one, one_mul,
    ← sqrtPStar_eq_quadGaussSum hp] at h
  exact h

/-- **Punctured shifted exponential sum (even rank, `c = 0`)**, matrix form. -/
theorem r0022_even_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) (heven : Even H.rank)
    {A B : Fin m → ZMod p} (hB : (2 : ZMod p) • (H *ᵥ B) + A = 0)
    (hc : (2 : ZMod p)⁻¹ * (A ⬝ᵥ B) = 0) :
    Matrix.puncturedQuadGaussSum H A =
      ((p : ℂ) - 1) * ∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X) :=
  hH.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_even_zero hp heven hB hc

/-- **Punctured shifted exponential sum (even rank, `c ≠ 0`)**, matrix form. -/
theorem r0022_even_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) (heven : Even H.rank)
    {A B : Fin m → ZMod p} (hB : (2 : ZMod p) • (H *ᵥ B) + A = 0)
    (hc : (2 : ZMod p)⁻¹ * (A ⬝ᵥ B) ≠ 0) :
    Matrix.puncturedQuadGaussSum H A =
      -∑ X : Fin m → ZMod p, ZMod.stdAddChar (X ⬝ᵥ H *ᵥ X) :=
  hH.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_even_ne_zero hp heven hB hc

/-- **Punctured shifted exponential sum (odd rank, `c = 0`)**, matrix form. -/
theorem r0022_odd_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) (hodd : Odd H.rank)
    {A B : Fin m → ZMod p} (hB : (2 : ZMod p) • (H *ᵥ B) + A = 0)
    (hc : (2 : ZMod p)⁻¹ * (A ⬝ᵥ B) = 0) :
    Matrix.puncturedQuadGaussSum H A = 0 :=
  hH.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_odd_zero hp hodd hB hc

/-- **Punctured shifted exponential sum (odd rank, `c ≠ 0`)**, matrix form. -/
theorem r0022_odd_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) {k : ℕ} (hr : H.rank = 2 * k + 1)
    {A B : Fin m → ZMod p} (hB : (2 : ZMod p) • (H *ᵥ B) + A = 0)
    (hc : (2 : ZMod p)⁻¹ * (A ⬝ᵥ B) ≠ 0) :
    let _ : Invertible (2 : ZMod p) := invertibleTwoZMod hp
    Matrix.puncturedQuadGaussSum H A =
      (hH.diagQuadChar : ℂ) * (legendreSym p (-1) : ℂ) ^ k *
        (legendreSym p (-(((2 : ZMod p)⁻¹ * (A ⬝ᵥ B)).val : ℤ)) : ℂ) * (p : ℂ) ^ (m - k) := by
  intro _
  rw [Matrix.puncturedQuadGaussSum_def]
  have h := hH.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_odd_ne_zero_eq hr hB hc
  rwa [Fintype.card_fin] at h

/-- **Punctured shifted exponential sum (unsolvable shift)**, matrix form. -/
theorem r0022_unsolvable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (ZMod p)} (hH : H.IsSymm) {A : Fin m → ZMod p}
    (hnot : ¬ ∃ Y : Fin m → ZMod p, (2 : ZMod p) • (H *ᵥ Y) + A = 0) :
    Matrix.puncturedQuadGaussSum H A = 0 := by
  rw [Matrix.puncturedQuadGaussSum_def]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have hnot_a : ¬ ∃ Y : Fin m → ZMod p, (2 : ZMod p) • ((a • H) *ᵥ Y) + (a • A) = 0 := by
    rintro ⟨Y, hY⟩; apply hnot; refine ⟨Y, ?_⟩
    have hfac : a • ((2 : ZMod p) • (H *ᵥ Y) + A) = 0 := by
      simpa only [smul_add, smul_comm a (2 : ZMod p), smul_mulVec] using hY
    exact (smul_eq_zero.mp hfac).resolve_left ha0
  have h0 := fl002_part_ii_unsolvable hp (hH.smul a) hnot_a
  have hterm (X : Fin m → ZMod p) :
      a * (X ⬝ᵥ H *ᵥ X + A ⬝ᵥ X) = X ⬝ᵥ (a • H) *ᵥ X + (a • A) ⬝ᵥ X := by
    rw [smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  simpa only [hterm] using h0

/-- Punctured shifted exponential sum for `traceQuadPoly p d c x + δ * x` (even rank, `κ = 0`). -/
theorem r0022_quadPoly_even_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) (d : ℕ)
    (c : Fin (d + 1) → F) (δ : F)
    (heven : Even (FiniteField.traceQuadMatrix p d c b).rank) {B : Fin m → ZMod p}
    (hB : (2 : ZMod p) • (FiniteField.traceQuadMatrix p d c b *ᵥ B) + traceShiftVec p b δ = 0)
    (hκ : (2 : ZMod p)⁻¹ * (traceShiftVec p b δ ⬝ᵥ B) = 0) :
    puncturedExpSumShiftedQuadPoly p F d c δ = ((p : ℂ) - 1) * expSumQuadPoly p F d c := by
  rw [puncturedExpSumShiftedQuadPoly_eq_puncturedQuadGaussSum hp d c δ b,
    expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix hp d c b]
  exact r0022_even_zero hp (FiniteField.traceQuadMatrix_isSymm p d c b) heven hB hκ

/-- Punctured shifted exponential sum for `traceQuadPoly p d c x + δ * x` (even rank, `κ ≠ 0`). -/
theorem r0022_quadPoly_even_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) (d : ℕ)
    (c : Fin (d + 1) → F) (δ : F)
    (heven : Even (FiniteField.traceQuadMatrix p d c b).rank) {B : Fin m → ZMod p}
    (hB : (2 : ZMod p) • (FiniteField.traceQuadMatrix p d c b *ᵥ B) + traceShiftVec p b δ = 0)
    (hκ : (2 : ZMod p)⁻¹ * (traceShiftVec p b δ ⬝ᵥ B) ≠ 0) :
    puncturedExpSumShiftedQuadPoly p F d c δ = -expSumQuadPoly p F d c := by
  rw [puncturedExpSumShiftedQuadPoly_eq_puncturedQuadGaussSum hp d c δ b,
    expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix hp d c b]
  exact r0022_even_ne_zero hp (FiniteField.traceQuadMatrix_isSymm p d c b) heven hB hκ

/-- Punctured shifted exponential sum for `traceQuadPoly p d c x + δ * x` (odd rank, `κ = 0`). -/
theorem r0022_quadPoly_odd_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) (d : ℕ)
    (c : Fin (d + 1) → F) (δ : F)
    (hodd : Odd (FiniteField.traceQuadMatrix p d c b).rank) {B : Fin m → ZMod p}
    (hB : (2 : ZMod p) • (FiniteField.traceQuadMatrix p d c b *ᵥ B) + traceShiftVec p b δ = 0)
    (hκ : (2 : ZMod p)⁻¹ * (traceShiftVec p b δ ⬝ᵥ B) = 0) :
    puncturedExpSumShiftedQuadPoly p F d c δ = 0 := by
  rw [puncturedExpSumShiftedQuadPoly_eq_puncturedQuadGaussSum hp d c δ b]
  exact r0022_odd_zero hp (FiniteField.traceQuadMatrix_isSymm p d c b) hodd hB hκ

/-- Punctured shifted exponential sum for `traceQuadPoly p d c x + δ * x` (odd rank, `κ ≠ 0`). -/
theorem r0022_quadPoly_odd_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) (d : ℕ)
    (c : Fin (d + 1) → F) (δ : F) {k : ℕ}
    (hr : (FiniteField.traceQuadMatrix p d c b).rank = 2 * k + 1) {B : Fin m → ZMod p}
    (hB : (2 : ZMod p) • (FiniteField.traceQuadMatrix p d c b *ᵥ B) + traceShiftVec p b δ = 0)
    (hκ : (2 : ZMod p)⁻¹ * (traceShiftVec p b δ ⬝ᵥ B) ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      expSumQuadPoly p F d c = (ε : ℂ) * sqrtPStar p * (p : ℂ) ^ (m - k - 1) ∧
      puncturedExpSumShiftedQuadPoly p F d c δ =
        (ε : ℂ) * (legendreSym p (-(((2 : ZMod p)⁻¹ * (traceShiftVec p b δ ⬝ᵥ B)).val : ℤ)) : ℂ) *
          (p : ℂ) ^ ((m - k - 1) + 1) := by
  let _ : Invertible (2 : ZMod p) := invertibleTwoZMod hp
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have hH := FiniteField.traceQuadMatrix_isSymm p d c b
  have hr_le : 2 * k + 1 ≤ m := by
    have hle := (FiniteField.traceQuadMatrix p d c b).rank_le_card_height
    rwa [Fintype.card_fin, hr] at hle
  obtain ⟨ε, hε, hS, _⟩ := es02_odd_rank hp hH ⟨k, hr⟩
  have hS' : expSumQuadPoly p F d c = (ε : ℂ) * sqrtPStar p * (p : ℂ) ^ (m - k - 1) := by
    rw [expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix hp d c b, hS, hr]; congr 2; omega
  refine ⟨ε, hε, hS', ?_⟩
  rw [puncturedExpSumShiftedQuadPoly_eq_puncturedQuadGaussSum hp d c δ b,
    r0022_odd_ne_zero hp hH hr hB hκ, show (m - k - 1) + 1 = m - k by omega]
  have h1 := hH.sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul_add_one hr (a := 1) one_ne_zero
  simp only [one_mul, ZMod.val_one, Nat.cast_one, legendreSym.at_one, Int.cast_one,
    Fintype.card_fin] at h1
  rw [expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix hp d c b, h1, ← sqrtPStar_eq_quadGaussSum hp]
    at hS'
  have hpstar : (pStar p : ℂ) ≠ 0 := by
    rw [pStar_def, Int.cast_mul, Int.cast_natCast]
    refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    rcases legendreSym.eq_one_or_neg_one p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0) with h | h <;>
      · rw [h]; simp
  have hne : sqrtPStar p * (p : ℂ) ^ (m - k - 1) ≠ 0 :=
    mul_ne_zero (fun h0 ↦ hpstar (by
      have hsq := sqrtPStar_sq hp; rwa [h0, zero_pow two_ne_zero, eq_comm] at hsq))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have hε_eq : (ε : ℂ) = (hH.diagQuadChar : ℂ) * (legendreSym p (-1) : ℂ) ^ k := by
    have hS'' : ((hH.diagQuadChar : ℂ) * (legendreSym p (-1) : ℂ) ^ k) *
        (sqrtPStar p * (p : ℂ) ^ (m - k - 1)) =
        (ε : ℂ) * (sqrtPStar p * (p : ℂ) ^ (m - k - 1)) := by
      linear_combination hS'
    exact (mul_right_cancel₀ hne hS'').symm
  rw [hε_eq]

/-- Punctured shifted exponential sum for `traceQuadPoly p d c x + δ * x` (unsolvable shift). -/
theorem r0022_quadPoly_unsolvable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) (d : ℕ)
    (c : Fin (d + 1) → F) (δ : F)
    (hnot : ¬ ∃ Y : Fin m → ZMod p,
      (2 : ZMod p) • (FiniteField.traceQuadMatrix p d c b *ᵥ Y) + traceShiftVec p b δ = 0) :
    puncturedExpSumShiftedQuadPoly p F d c δ = 0 := by
  rw [puncturedExpSumShiftedQuadPoly_eq_puncturedQuadGaussSum hp d c δ b]
  exact r0022_unsolvable hp (FiniteField.traceQuadMatrix_isSymm p d c b) hnot

end Section22

/-! ### 5. Section 2.3: Cyclotomic coset sizes (`GCD002`) and rank bounds (`RQ002`, `RQ02`) -/

section Section23

/-- Cyclotomic coset size for `1 + p ^ i` modulo `p ^ (2 * t + 1) - 1` when `i ≤ t`. -/
theorem gcd002_odd {p t i : ℕ} (hp : 2 ≤ p) (hi : i ≤ t) :
    #(ZMod.cyclotomicCoset (p ^ (2 * t + 1) - 1) p
      ((1 + p ^ i : ℕ) : ZMod (p ^ (2 * t + 1) - 1))) = 2 * t + 1 :=
  ZMod.card_cyclotomicCoset_one_add_pow_odd hp hi

/-- Cyclotomic coset size for `1 + p ^ i` modulo `p ^ (2 * t + 2) - 1` when `i ≤ t`. -/
theorem gcd002_even_of_le {p t i : ℕ} (hp : 2 ≤ p) (hi : i ≤ t) :
    #(ZMod.cyclotomicCoset (p ^ (2 * t + 2) - 1) p
      ((1 + p ^ i : ℕ) : ZMod (p ^ (2 * t + 2) - 1))) = 2 * t + 2 :=
  ZMod.card_cyclotomicCoset_one_add_pow_even_of_le hp hi

/-- Cyclotomic coset size for `1 + p ^ (t + 1)` modulo `p ^ (2 * t + 2) - 1`. -/
theorem gcd002_even_half {p t : ℕ} (hp : 2 ≤ p) :
    #(ZMod.cyclotomicCoset (p ^ (2 * t + 2) - 1) p
      ((1 + p ^ (t + 1) : ℕ) : ZMod (p ^ (2 * t + 2) - 1))) = t + 1 :=
  ZMod.card_cyclotomicCoset_one_add_pow_even_half hp

/-- Quadratic-form rank lower bound: for `p ≠ 2` and `c ≠ 0`,
`m - 2 * d ≤ (FiniteField.traceQuadMatrix p d c b).rank`. -/
theorem rq002_rank_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] {m d : ℕ} (b : Module.Basis (Fin m) (ZMod p) F)
    {c : Fin (d + 1) → F} (hc : c ≠ 0) :
    m - 2 * d ≤ (FiniteField.traceQuadMatrix p d c b).rank := by
  have hfin : Module.finrank (ZMod p) F = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  simpa only [hfin] using FiniteField.sub_le_rank_traceQuadMatrix hp hc b

/-- Integer form of the quadratic-form rank lower bound: for `p ≠ 2` and `c ≠ 0`,
`(m : ℤ) - 2 * d ≤ ((traceQuadMatrix p d c b).rank : ℤ)`. -/
theorem rq002_int_rank_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] {m d : ℕ} (b : Module.Basis (Fin m) (ZMod p) F)
    {c : Fin (d + 1) → F} (hc : c ≠ 0) :
    (m : ℤ) - 2 * (d : ℤ) ≤ ((FiniteField.traceQuadMatrix p d c b).rank : ℤ) := by
  have hle := rq002_rank_ge hp b hc
  omega

/-- Repaired five-rank membership: for `p ≠ 2`, `4 ≤ m`, and `(α₀, α₁, α₂) ≠ (0, 0, 0)`,
`(FiniteField.traceQuadMatrix p 2 ![α₀, α₁, α₂] b).rank ∈ {m, m - 1, m - 2, m - 3, m - 4}`. -/
theorem rq02_rank_mem {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 4 ≤ m) (b : Module.Basis (Fin m) (ZMod p) F)
    {α₀ α₁ α₂ : F} (hα : (α₀, α₁, α₂) ≠ (0, 0, 0)) :
    (FiniteField.traceQuadMatrix p 2 ![α₀, α₁, α₂] b).rank ∈
      ({m, m - 1, m - 2, m - 3, m - 4} : Set ℕ) := by
  have hc : (![α₀, α₁, α₂] : Fin 3 → F) ≠ 0 := fun h0 ↦ hα (by
    have h0' := congrFun h0 0; have h1' := congrFun h0 1; have h2' := congrFun h0 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0' h1' h2'
    exact Prod.ext h0' (Prod.ext h1' h2'))
  have hfin : Module.finrank (ZMod p) F = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hlow : m - 4 ≤ (FiniteField.traceQuadMatrix p 2 ![α₀, α₁, α₂] b).rank := by
    simpa only [hfin] using FiniteField.sub_four_le_rank_traceQuadMatrix hp hc b
  have hhigh : (FiniteField.traceQuadMatrix p 2 ![α₀, α₁, α₂] b).rank ≤ m := by
    simpa only [hfin] using FiniteField.rank_traceQuadMatrix_le_finrank p 2 ![α₀, α₁, α₂] b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Integer rank bounds for the three-term trace quadratic form:
`0 ≤ (m : ℤ) - 4 ≤ rank ≤ m`. -/
theorem rq02_int_bounds {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 4 ≤ m) (b : Module.Basis (Fin m) (ZMod p) F)
    {α₀ α₁ α₂ : F} (hα : (α₀, α₁, α₂) ≠ (0, 0, 0)) :
    (0 : ℤ) ≤ (m : ℤ) - 4 ∧
      (m : ℤ) - 4 ≤ ((FiniteField.traceQuadMatrix p 2 ![α₀, α₁, α₂] b).rank : ℤ) ∧
      ((FiniteField.traceQuadMatrix p 2 ![α₀, α₁, α₂] b).rank : ℤ) ≤ (m : ℤ) := by
  have hmem := rq02_rank_mem hp hm b hα
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega

/-- Sharpness witness for `c ≠ 0`: over `GaloisField 3 5` (`m = 5`), `![0, 0, 0]` has rank
`0 ∉ {5, 4, 3, 2, 1}`. -/
theorem rq02_zero_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let b : Module.Basis (Fin 5) (ZMod 3) (GaloisField 3 5) :=
      Module.finBasisOfFinrankEq (ZMod 3) (GaloisField 3 5)
        (GaloisField.finrank 3 (n := 5) (by decide))
    (FiniteField.traceQuadMatrix 3 2 ![0, 0, 0] b).rank = 0 ∧
      (FiniteField.traceQuadMatrix 3 2 ![0, 0, 0] b).rank ∉ ({5, 4, 3, 2, 1} : Set ℕ) := by
  intro _ b
  have hc0 : (![0, 0, 0] : Fin 3 → GaloisField 3 5) = 0 := by ext i; fin_cases i <;> rfl
  rw [hc0, FiniteField.traceQuadMatrix_zero, Matrix.rank_zero]; simp

/-- Sharpness witness for `4 ≤ m`: over `GaloisField 3 3` (`m = 3`), the nonzero tuple
`![0, 1, -1]` has rank `0`, while `(3 : ℤ) - 4 < 0` cannot equal any matrix rank and at most four
distinct ranks occur over `Fin 3 → GaloisField 3 3`. -/
theorem rq02_small_m_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let b : Module.Basis (Fin 3) (ZMod 3) (GaloisField 3 3) :=
      Module.finBasisOfFinrankEq (ZMod 3) (GaloisField 3 3)
        (GaloisField.finrank 3 (n := 3) (by decide))
    ((0 : GaloisField 3 3), (1 : GaloisField 3 3), (-1 : GaloisField 3 3)) ≠ (0, 0, 0) ∧
      (FiniteField.traceQuadMatrix 3 2 ![0, 1, -1] b).rank = 0 ∧
      ((3 : ℤ) - 4 < 0) ∧
      (∀ α : Fin 3 → GaloisField 3 3,
        ((FiniteField.traceQuadMatrix 3 2 α b).rank : ℤ) ≠ (3 : ℤ) - 4) ∧
      ({r : ℕ | ∃ α : Fin 3 → GaloisField 3 3,
        α ≠ 0 ∧ (FiniteField.traceQuadMatrix 3 2 α b).rank = r}.ncard ≤ 4) := by
  intro _ b
  refine ⟨by simp, ?_, by decide, fun _ ↦ by omega, ?_⟩
  · have hB : FiniteField.traceQuadBilin 3 2 (![0, 1, -1] : Fin 3 → GaloisField 3 3) = 0 := by
      refine LinearMap.ext₂ fun x y ↦ ?_
      rw [FiniteField.traceQuadBilin_apply, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, zero_add]
      have hc2 : (![0, 1, -1] : Fin 3 → GaloisField 3 3) 2 = -1 := rfl
      rw [hc2, neg_one_mul, one_mul, map_add, map_neg, show 3 ^ 1 = 3 by norm_num,
        show 3 ^ 2 = 9 by norm_num]
      let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
      have hcard : Fintype.card (GaloisField 3 3) = 27 := by
        rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card 3 (n := 3) (by decide)
      have hfrobenius : Algebra.trace (ZMod 3) (GaloisField 3 3) (x ^ 9 * y + x * y ^ 9) =
          Algebra.trace (ZMod 3) (GaloisField 3 3) (x ^ 3 * y + x * y ^ 3) := by
        rw [← FiniteField.trace_pow_prime_eq (p := 3) (x ^ 9 * y + x * y ^ 9)]
        congr 1
        have : CharP (GaloisField 3 3) 3 :=
          (Algebra.charP_iff (ZMod 3) (GaloisField 3 3) 3).mp inferInstance
        have hx27 : x ^ 27 = x := by simpa [hcard] using FiniteField.pow_card x
        have hy27 : y ^ 27 = y := by simpa [hcard] using FiniteField.pow_card y
        rw [add_pow_char, mul_pow, mul_pow, ← pow_mul, ← pow_mul, hx27, hy27]; ring
      simp [hfrobenius]
    rw [FiniteField.traceQuadMatrix_def, hB, map_zero, Matrix.rank_zero]
  · refine (Set.ncard_le_ncard (t := (Finset.Iic 3 : Set ℕ)) ?_ (Finset.finite_toSet _)).trans ?_
    · rintro _ ⟨α, _, rfl⟩
      simpa using (FiniteField.traceQuadMatrix 3 2 α b).rank_le_width
    · rw [Set.ncard_coe_finset]; decide

end Section23

/-! ### 6. Section 3: Nondegenerate quadratic equation counts (`upsilon`, `SE01`, `SE02`) -/

section Section3Quadrics

/-- The integer-valued indicator `upsilon b = |F| - 1` if `b = 0`, and `-1` if `b ≠ 0`. -/
def upsilon {F : Type*} [Field F] [Fintype F] [DecidableEq F] (b : F) : ℤ :=
  if b = 0 then (Fintype.card F : ℤ) - 1 else -1

/-- Defining equation for `upsilon`. -/
theorem upsilon_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (b : F) :
    upsilon b = if b = 0 then (Fintype.card F : ℤ) - 1 else -1 := rfl

/-- Evaluation of `upsilon` at `0`. -/
@[simp, grind =]
theorem upsilon_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    upsilon (0 : F) = (Fintype.card F : ℤ) - 1 := by simp [upsilon_def]

/-- Evaluation of `upsilon` at any nonzero `b`. -/
@[simp, grind =]
theorem upsilon_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {b : F}
    (hb : b ≠ 0) : upsilon b = -1 := by simp [upsilon_def, hb]

/-- **Points on a nondegenerate even-variable quadric** (matrix form):
over a finite field `F` of odd characteristic, for a nondegenerate symmetric matrix `A` indexed by
`ι` of positive even cardinality `n`,
`#{x | x ⬝ᵥ A *ᵥ x = b} = q^(n-1) + upsilon b * q^((n-2)/2) * χ((-1)^(n/2) * det A)`. -/
theorem se01_matrix {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n)
    (hι : Fintype.card ι = n) {A : Matrix ι ι F} (hA : A.IsSymm) (hdet : A.det ≠ 0) (b : F) :
    (#{x : ι → F | x ⬝ᵥ A *ᵥ x = b} : ℤ) = (Fintype.card F : ℤ) ^ (n - 1) +
      upsilon b * (Fintype.card F : ℤ) ^ ((n - 2) / 2) *
        quadraticChar F ((-1) ^ (n / 2) * A.det) := by
  obtain ⟨k, hk⟩ := hn_even
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hι' : Fintype.card ι = 2 * m + 2 := by rw [hι]; omega
  rw [hA.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_two hF hdet hι' b, upsilon_def,
    show n - 1 = 2 * m + 1 by omega, show (n - 2) / 2 = m by omega, show n / 2 = m + 1 by omega]
  ring

/-- **Points on a nondegenerate even-variable quadric** (diagonal form). -/
theorem se01_diagonal {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n)
    (hι : Fintype.card ι = n) {d : ι → F} (hd : ∀ i, d i ≠ 0) (b : F) :
    (#{x : ι → F | ∑ i, d i * x i ^ 2 = b} : ℤ) = (Fintype.card F : ℤ) ^ (n - 1) +
      upsilon b * (Fintype.card F : ℤ) ^ ((n - 2) / 2) *
        quadraticChar F ((-1) ^ (n / 2) * ∏ i, d i) := by
  obtain ⟨k, hk⟩ := hn_even
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hι' : Fintype.card ι = 2 * m + 2 := by rw [hι]; omega
  rw [TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two hF hι' hd b, upsilon_def,
    show n - 1 = 2 * m + 1 by omega, show (n - 2) / 2 = m by omega, show n / 2 = m + 1 by omega]
  ring

/-- **Points on a nondegenerate odd-variable quadric** (matrix form):
over a finite field `F` of odd characteristic, for a nondegenerate symmetric matrix `A` indexed by
`ι` of odd cardinality `n`,
`#{x | x ⬝ᵥ A *ᵥ x = b} = q^(n-1) + q^((n-1)/2) * χ((-1)^((n-1)/2) * b * det A)`. -/
theorem se02_matrix {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn_odd : Odd n)
    (hι : Fintype.card ι = n) {A : Matrix ι ι F} (hA : A.IsSymm) (hdet : A.det ≠ 0) (b : F) :
    (#{x : ι → F | x ⬝ᵥ A *ᵥ x = b} : ℤ) = (Fintype.card F : ℤ) ^ (n - 1) +
      (Fintype.card F : ℤ) ^ ((n - 1) / 2) *
        quadraticChar F ((-1) ^ ((n - 1) / 2) * b * A.det) := by
  obtain ⟨m, hm⟩ := hn_odd
  have hι' : Fintype.card ι = 2 * m + 1 := by rw [hι, hm]
  rw [hA.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_one hF hdet hι' b]
  have hn1 : n - 1 = 2 * m := by omega
  have hnhalf : (n - 1) / 2 = m := by omega
  rw [hnhalf, hn1, show (-1 : F) ^ m * b * A.det = (-1 : F) ^ m * A.det * b by ring]; ring

/-- **Points on a nondegenerate odd-variable quadric** (diagonal form). -/
theorem se02_diagonal {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn_odd : Odd n)
    (hι : Fintype.card ι = n) {d : ι → F} (hd : ∀ i, d i ≠ 0) (b : F) :
    (#{x : ι → F | ∑ i, d i * x i ^ 2 = b} : ℤ) = (Fintype.card F : ℤ) ^ (n - 1) +
      (Fintype.card F : ℤ) ^ ((n - 1) / 2) *
        quadraticChar F ((-1) ^ ((n - 1) / 2) * b * ∏ i, d i) := by
  obtain ⟨m, hm⟩ := hn_odd
  have hι' : Fintype.card ι = 2 * m + 1 := by rw [hι, hm]
  rw [TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_one hF hι' hd b]
  have hn1 : n - 1 = 2 * m := by omega
  have hnhalf : (n - 1) / 2 = m := by omega
  rw [hnhalf, hn1, show (-1 : F) ^ m * b * ∏ i, d i = (-1 : F) ^ m * (∏ i, d i) * b by ring]; ring

end Section3Quadrics

end Papers.arxiv_1302_0394
