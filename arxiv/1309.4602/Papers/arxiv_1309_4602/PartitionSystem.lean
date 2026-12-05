module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Parinya Chalermsook,
   Kurt Mehlhorn, Adrian Neumann, "New Approximability Results for the Robust k-Median Problem",
   arXiv:1309.4602, https://arxiv.org/abs/1309.4602. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_4602.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition Systems: Hypercube, Probabilistic Lemma 5, and Deterministic Polynomial Construction

This module formalizes all partition system constructions from Section 2 (`def:partition`,
`lm:partition`, `alg:partition`) of `arXiv:1309.4602`, strictly under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1309_4602.hypercubePartitionSystem`: the explicit `r`-hypercube `(r, C)`-partition
  system of size `r ^ |C|` (`main.tex` L230).
* `Papers.arxiv_1309_4602.alg1FailureFrac`: exact failure probability of Algorithm 1
  (`alg:partition`) over the uniform distribution on `(Fin M → C → Fin r)`.
* `Papers.arxiv_1309_4602.polyPartNat`, `Papers.arxiv_1309_4602.polyPartitionSystem`: explicit
  deterministic polynomial/Lagrange `(r, Fin (2 ^ d))`-partition system of size `p ^ (r + 1)` over
  `ZMod p` for prime `p ≥ max r (d * r ^ 2 + 1)`.
* `Papers.arxiv_1309_4602.findPrimeGe`: deterministic prime finder returning a prime in
  `[max n 2, 2 * max n 2]` via Bertrand's postulate.

## Main results

* `Papers.arxiv_1309_4602.card_hypercubePartitionSystem`: ground-set cardinality `r ^ |C|` of
  the explicit `r`-hypercube partition system.
* `Papers.arxiv_1309_4602.alg1FailureFrac_le_exp`: exact union bound
  `alg1FailureFrac r C M ≤ (|C| * r) ^ r * exp (-M / r ^ r)` (`main.tex` L258-261).
* `Papers.arxiv_1309_4602.alg1_high_prob`: Algorithm 1 succeeds with probability `≥ 1 - δ`
  when `M ≥ r ^ r * (r * log (|C| * r) + log (1 / δ))`.
* `Papers.arxiv_1309_4602.exists_partitionSystem_small`: Lemma 5 (`lm:partition`), existence of
  an `(r, C)`-partition system of size `r ^ O(r) * log |C|`.
* `Papers.arxiv_1309_4602.polyPartNat_rIntersecting`: correctness of the explicit deterministic
  polynomial `(r, Fin (2 ^ d))`-partition system.
-/

public section

namespace Papers.arxiv_1309_4602

open Finset

/-! ### Explicit r-Hypercube Partition System (`main.tex` L230) -/

/-- The explicit `r`-hypercube `(r, C)`-partition system on `Z = C → Fin r` (`main.tex` L230),
where `A_c^j` consists of all tuples whose `c`-th coordinate equals `j`. -/
def hypercubePartitionSystem (r : ℕ) (C : Type*) : PartitionSystem r C (C → Fin r) where
  part z c := z c
  rIntersecting _ _ j := ⟨j, fun _ _ => rfl⟩

/-- The ground set of `hypercubePartitionSystem r C` has cardinality `r ^ |C|`. -/
theorem card_hypercubePartitionSystem (r : ℕ) (C : Type*) [Fintype C] [DecidableEq C] :
    Fintype.card (C → Fin r) = r ^ Fintype.card C := by
  simp

/-! ### Algorithm 1 (`alg:partition`) and Lemma 5 (`lm:partition`) -/

section ProbabilisticPartition

variable (r : ℕ) (C : Type*) [Fintype C] [DecidableEq C]

/-- A candidate `(r, C)`-partition assignment on `M` ground elements is a map `Fin M → C → Fin r`,
corresponding to one run of Algorithm 1 (`alg:partition`). -/
abbrev PartAssign (M : ℕ) : Type _ := Fin M → C → Fin r

/-- Predicate that a candidate assignment `f : PartAssign r C M` satisfies the `r`-intersecting
property of Definition 4 (`def:partition`). -/
def IsGoodPartAssign {M : ℕ} (f : PartAssign r C M) : Prop :=
  ∀ (S : Finset C), S.card ≤ r → ∀ (j : C → Fin r), ∃ e : Fin M, ∀ c ∈ S, f e c = j c

/-- Exact failure probability of Algorithm 1 (`alg:partition`) under the uniform distribution
over `Fin M → C → Fin r`. -/
noncomputable def alg1FailureFrac (M : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun f : PartAssign r C M => ¬ IsGoodPartAssign r C f)).card : ℝ) /
    (Fintype.card (PartAssign r C M) : ℝ)

/-- Exact success probability of Algorithm 1 (`alg:partition`). -/
noncomputable def alg1SuccessFrac (M : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun f : PartAssign r C M => IsGoodPartAssign r C f)).card : ℝ) /
    (Fintype.card (PartAssign r C M) : ℝ)

/-- Success and failure probabilities of Algorithm 1 sum to `1` when `0 < r`. -/
theorem alg1SuccessFrac_add_failureFrac {M : ℕ} (hr : 0 < r) :
    alg1SuccessFrac r C M + alg1FailureFrac r C M = 1 := by
  classical
  have hpos : (0 : ℝ) < Fintype.card (PartAssign r C M) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact_mod_cast Fintype.card_pos (α := PartAssign r C M)
  unfold alg1SuccessFrac alg1FailureFrac
  rw [← add_div, div_eq_one_iff_eq hpos.ne']
  exact_mod_cast (Finset.card_filter_add_card_filter_not (IsGoodPartAssign r C)).trans
    (Finset.card_univ)

/-- Number of single-element colorings `g : C → Fin r` agreeing with `j` on `S`. -/
private theorem card_single_hit (S : Finset C) (j : S → Fin r) :
    Fintype.card {g : C → Fin r // ∀ c : S, g c.1 = j c} = r ^ (Fintype.card C - S.card) := by
  classical
  let e : {g : C → Fin r // ∀ c : S, g c.1 = j c} ≃ ({c : C // c ∉ S} → Fin r) :=
    { toFun := fun g c => g.1 c.1
      invFun := fun h => ⟨fun c => if hc : c ∈ S then j ⟨c, hc⟩ else h ⟨c, hc⟩,
        fun c => by simp [c.2]⟩
      left_inv := fun g => by
        ext c
        by_cases hc : c ∈ S
        · simp [hc, g.2 ⟨c, hc⟩]
        · simp [hc]
      right_inv := fun h => by
        ext c
        simp [c.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  have hcomp : Fintype.card {c : C // c ∉ S} = Sᶜ.card := by
    simp only [← Finset.mem_compl, Fintype.card_coe]
  rw [hcomp, Finset.card_compl]

/-- Exact probability that a fixed obligation `(S, j)` (`S.card = s`) is missed by all `M`
independent random elements in Algorithm 1. -/
private theorem card_bad_obligation (hr : 0 < r) (M : ℕ) (S : Finset C) (j : S → Fin r) :
    ((Finset.univ.filter (fun f : PartAssign r C M =>
        ∀ e : Fin M, ¬ ∀ c : S, f e c.1 = j c)).card : ℝ) /
      (Fintype.card (PartAssign r C M) : ℝ) =
      (1 - 1 / (r : ℝ) ^ S.card) ^ M := by
  classical
  let badSingle := Finset.univ.filter (fun g : C → Fin r => ¬ ∀ c : S, g c.1 = j c)
  have hgood_card : (Finset.univ.filter (fun g : C → Fin r => ∀ c : S, g c.1 = j c)).card =
      r ^ (Fintype.card C - S.card) := by
    rw [← Fintype.card_subtype]
    exact card_single_hit r C S j
  have hbad_single : badSingle.card + r ^ (Fintype.card C - S.card) = r ^ Fintype.card C := by
    rw [← hgood_card, add_comm]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (C → Fin r)))
      (fun g : C → Fin r => ∀ c : S, g c.1 = j c)
    simpa [badSingle, Fintype.card_fun] using this
  have hprod_equiv :
      {f : PartAssign r C M // ∀ e : Fin M, ¬ ∀ c : S, f e c.1 = j c} ≃
        (Fin M → {g : C → Fin r // g ∈ badSingle}) :=
    { toFun := fun f e => ⟨f.1 e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2 e⟩⟩
      invFun := fun h => ⟨fun e => (h e).1, fun e => (Finset.mem_filter.mp (h e).2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_bad : (Finset.univ.filter (fun f : PartAssign r C M =>
      ∀ e : Fin M, ¬ ∀ c : S, f e c.1 = j c)).card = badSingle.card ^ M := by
    rw [← Fintype.card_subtype, Fintype.card_congr hprod_equiv, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
  have hcard_total : Fintype.card (PartAssign r C M) = (r ^ Fintype.card C) ^ M := by
    simp [PartAssign]
  rw [hcard_bad, hcard_total]
  push_cast
  rw [← div_pow]
  congr 1
  have hrpos : (0 : ℝ) < (r : ℝ) ^ Fintype.card C := by positivity
  have hle : S.card ≤ Fintype.card C := Finset.card_le_univ S
  have hsplit : (r : ℝ) ^ (Fintype.card C - S.card) * (r : ℝ) ^ S.card =
      (r : ℝ) ^ Fintype.card C := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hbad_real : (badSingle.card : ℝ) =
      (r : ℝ) ^ Fintype.card C - (r : ℝ) ^ (Fintype.card C - S.card) := by
    have : (badSingle.card : ℝ) + (r : ℝ) ^ (Fintype.card C - S.card) =
        (r : ℝ) ^ Fintype.card C := by exact_mod_cast hbad_single
    linarith
  rw [hbad_real, sub_div, div_self hrpos.ne']
  congr 1
  have hrs : (0 : ℝ) < (r : ℝ) ^ S.card := by positivity
  rw [div_eq_div_iff hrpos.ne' hrs.ne', one_mul, hsplit]

/-- Exact union bound for Algorithm 1 (`main.tex` L261): the failure probability is at most
`(|C|.choose s) * r ^ s * (1 - 1 / r ^ r) ^ M`, where `s = min r |C|`. -/
theorem alg1FailureFrac_le_choose_pow (hr : 0 < r) (M : ℕ) :
    alg1FailureFrac r C M ≤
      (Nat.choose (Fintype.card C) (min r (Fintype.card C)) : ℝ) *
        (r : ℝ) ^ (min r (Fintype.card C)) * (1 - 1 / (r : ℝ) ^ r) ^ M := by
  classical
  set s := min r (Fintype.card C) with hs_def
  have hs_le_r : s ≤ r := Nat.min_le_left _ _
  have hs_le_C : s ≤ Fintype.card C := Nat.min_le_right _ _
  let Obl := Σ S : {S : Finset C // S.card = s}, (S.1 → Fin r)
  let bad (o : Obl) : Finset (PartAssign r C M) :=
    Finset.univ.filter fun f => ∀ e : Fin M, ¬ ∀ c : o.1.1, f e c.1 = o.2 c
  have hsub : Finset.univ.filter (fun f : PartAssign r C M => ¬ IsGoodPartAssign r C f) ⊆
      Finset.univ.biUnion bad := by
    intro f hf
    have hnot := (Finset.mem_filter.mp hf).2
    unfold IsGoodPartAssign at hnot
    push Not at hnot
    obtain ⟨S, hSr, j, hj⟩ := hnot
    have hS_le : S.card ≤ s := le_min hSr (Finset.card_le_univ S)
    obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS_le hs_le_C
    refine Finset.mem_biUnion.mpr ⟨⟨⟨T, hTcard⟩, fun c => j c.1⟩, Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e hhit => ?_⟩
    obtain ⟨c, hcS, hcne⟩ := hj e
    exact hcne (hhit ⟨c, hST hcS⟩)
  have hcard_le : (Finset.univ.filter (fun f : PartAssign r C M => ¬ IsGoodPartAssign r C f)).card ≤
      ∑ o : Obl, (bad o).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpos : (0 : ℝ) < Fintype.card (PartAssign r C M) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact_mod_cast Fintype.card_pos (α := PartAssign r C M)
  have hbase_le : (1 - 1 / (r : ℝ) ^ s) ^ M ≤ (1 - 1 / (r : ℝ) ^ r) ^ M := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpow_le : (r : ℝ) ^ s ≤ (r : ℝ) ^ r := pow_le_pow_right₀ hr1 hs_le_r
    have h1 : 1 / (r : ℝ) ^ r ≤ 1 / (r : ℝ) ^ s :=
      one_div_le_one_div_of_le (by positivity) hpow_le
    have hnonneg : 0 ≤ 1 - 1 / (r : ℝ) ^ s := by
      have : (1 : ℝ) ≤ (r : ℝ) ^ s := one_le_pow₀ hr1
      have : 1 / (r : ℝ) ^ s ≤ 1 := (div_le_one (by positivity)).mpr this
      linarith
    exact pow_le_pow_left₀ hnonneg (by linarith) M
  have hcard_obl : Fintype.card Obl = Nat.choose (Fintype.card C) s * r ^ s := by
    rw [Fintype.card_sigma]
    have hterm : ∀ S : {S : Finset C // S.card = s}, Fintype.card (S.1 → Fin r) = r ^ s := by
      intro S
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, S.2]
    simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    have hfilt : (Finset.univ.filter fun S : Finset C => S.card = s) =
        (Finset.univ : Finset C).powersetCard s := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [Fintype.card_subtype, hfilt, Finset.card_powersetCard, Finset.card_univ]
  calc alg1FailureFrac r C M
      ≤ (∑ o : Obl, ((bad o).card : ℝ)) / (Fintype.card (PartAssign r C M) : ℝ) := by
        unfold alg1FailureFrac
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hpos.le
    _ = ∑ o : Obl, ((bad o).card : ℝ) / (Fintype.card (PartAssign r C M) : ℝ) := by
        rw [Finset.sum_div]
    _ = ∑ o : Obl, (1 - 1 / (r : ℝ) ^ o.1.1.card) ^ M := by
        refine Finset.sum_congr rfl fun o _ => card_bad_obligation r C hr M o.1.1 o.2
    _ = ∑ _o : Obl, (1 - 1 / (r : ℝ) ^ s) ^ M := by
        refine Finset.sum_congr rfl fun o _ => by rw [o.1.2]
    _ = (Fintype.card Obl : ℝ) * (1 - 1 / (r : ℝ) ^ s) ^ M := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card Obl : ℝ) * (1 - 1 / (r : ℝ) ^ r) ^ M := by
        exact mul_le_mul_of_nonneg_left hbase_le (Nat.cast_nonneg _)
    _ = (Nat.choose (Fintype.card C) s : ℝ) * (r : ℝ) ^ s * (1 - 1 / (r : ℝ) ^ r) ^ M := by
        rw [hcard_obl]
        push_cast
        rfl

/-- Exponential union bound for Algorithm 1 (`main.tex` L261):
`alg1FailureFrac r C M ≤ (|C| * r) ^ r * exp (-M / r ^ r)`. -/
theorem alg1FailureFrac_le_exp (hr : 0 < r) (hC : 1 ≤ Fintype.card C) (M : ℕ) :
    alg1FailureFrac r C M ≤
      ((Fintype.card C : ℝ) * r) ^ r * Real.exp (-(M : ℝ) / (r : ℝ) ^ r) := by
  set s := min r (Fintype.card C)
  have hs_le_r : s ≤ r := Nat.min_le_left _ _
  have hchoose : (Nat.choose (Fintype.card C) s : ℝ) ≤ (Fintype.card C : ℝ) ^ s := by
    refine (Nat.choose_le_pow_div s (Fintype.card C)).trans ?_
    exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos s)
  have hcr_ge1 : (1 : ℝ) ≤ (Fintype.card C : ℝ) * r := by
    have h1 : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast hC
    have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have hpre : (Nat.choose (Fintype.card C) s : ℝ) * (r : ℝ) ^ s ≤
      ((Fintype.card C : ℝ) * r) ^ r := by
    calc (Nat.choose (Fintype.card C) s : ℝ) * (r : ℝ) ^ s
        ≤ (Fintype.card C : ℝ) ^ s * (r : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = ((Fintype.card C : ℝ) * r) ^ s := by rw [mul_pow]
      _ ≤ ((Fintype.card C : ℝ) * r) ^ r := pow_le_pow_right₀ hcr_ge1 hs_le_r
  have hexp : (1 - 1 / (r : ℝ) ^ r) ^ M ≤ Real.exp (-(M : ℝ) / (r : ℝ) ^ r) := by
    have h1 : 1 - 1 / (r : ℝ) ^ r ≤ Real.exp (-(1 / (r : ℝ) ^ r)) := by
      have := Real.add_one_le_exp (-(1 / (r : ℝ) ^ r))
      linarith
    have hnonneg : 0 ≤ 1 - 1 / (r : ℝ) ^ r := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hr)
      have : 1 / (r : ℝ) ^ r ≤ 1 := (div_le_one (by positivity)).mpr hr1
      linarith
    calc (1 - 1 / (r : ℝ) ^ r) ^ M
        ≤ (Real.exp (-(1 / (r : ℝ) ^ r))) ^ M := pow_le_pow_left₀ hnonneg h1 M
      _ = Real.exp ((M : ℝ) * -(1 / (r : ℝ) ^ r)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(M : ℝ) / (r : ℝ) ^ r) := by ring_nf
  have hpow_nonneg : 0 ≤ (1 - 1 / (r : ℝ) ^ r) ^ M := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hr)
    have : 1 / (r : ℝ) ^ r ≤ 1 := (div_le_one (by positivity)).mpr hr1
    exact pow_nonneg (by linarith) M
  calc alg1FailureFrac r C M
      ≤ (Nat.choose (Fintype.card C) s : ℝ) * (r : ℝ) ^ s * (1 - 1 / (r : ℝ) ^ r) ^ M :=
        alg1FailureFrac_le_choose_pow r C hr M
    _ ≤ ((Fintype.card C : ℝ) * r) ^ r * (1 - 1 / (r : ℝ) ^ r) ^ M :=
        mul_le_mul_of_nonneg_right hpre hpow_nonneg
    _ ≤ ((Fintype.card C : ℝ) * r) ^ r * Real.exp (-(M : ℝ) / (r : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- High-probability success of Algorithm 1 (`lm:partition`): for any `δ ∈ (0, 1)`, once
`M ≥ r ^ r * (r * log (|C| * r) + log (1 / δ))`, Algorithm 1 returns a valid `(r, C)`-partition
system with probability at least `1 - δ`. -/
theorem alg1_high_prob (hr : 0 < r) (hC : 1 ≤ Fintype.card C) {δ : ℝ} (hδ : 0 < δ) {M : ℕ}
    (hM : (r : ℝ) ^ r * (r * Real.log ((Fintype.card C : ℝ) * r) + Real.log (1 / δ)) ≤ M) :
    1 - δ ≤ alg1SuccessFrac r C M := by
  have hrr : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  have hcr : (0 : ℝ) < (Fintype.card C : ℝ) * r := by positivity
  have hdiv : r * Real.log ((Fintype.card C : ℝ) * r) + Real.log (1 / δ) ≤ (M : ℝ) / (r : ℝ) ^ r :=
    (le_div_iff₀ hrr).mpr (by linarith)
  have hfail : alg1FailureFrac r C M ≤ δ := by
    calc alg1FailureFrac r C M
        ≤ ((Fintype.card C : ℝ) * r) ^ r * Real.exp (-(M : ℝ) / (r : ℝ) ^ r) :=
          alg1FailureFrac_le_exp r C hr hC M
      _ = Real.exp (r * Real.log ((Fintype.card C : ℝ) * r)) *
            Real.exp (-(M : ℝ) / (r : ℝ) ^ r) := by
          rw [Real.exp_nat_mul, Real.exp_log hcr]
      _ = Real.exp (r * Real.log ((Fintype.card C : ℝ) * r) - (M : ℝ) / (r : ℝ) ^ r) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-(Real.log (1 / δ))) := by
          exact Real.exp_le_exp.mpr (by linarith)
      _ = δ := by
          rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  linarith [alg1SuccessFrac_add_failureFrac r C hr (M := M)]

/-- **Lemma 5 (`lm:partition`)**: For every `r ≥ 2` and finite set `C` with `|C| ≥ 2`, there exists
an `(r, C)`-partition system of size `M ≤ 4 * r ^ (2 * r) * log |C| + 1 = r ^ O(r) * log |C|`, and
Algorithm 1 constructs one with probability at least `1 - 1 / |C| ≥ 1 / 2`. -/
theorem exists_partitionSystem_small (hr : 2 ≤ r) (hC : 2 ≤ Fintype.card C) :
    ∃ (M : ℕ), (M : ℝ) ≤ 4 * (r : ℝ) ^ (2 * r) * Real.log (Fintype.card C) + 1 ∧
      1 - 1 / (Fintype.card C : ℝ) ≤ alg1SuccessFrac r C M ∧
      Nonempty (PartitionSystem r C (Fin M)) := by
  classical
  have hr_pos : 0 < r := by omega
  have hC_pos : 1 ≤ Fintype.card C := by omega
  have hC2 : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast hC
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlogC_pos : 0 < Real.log (Fintype.card C) := Real.log_pos (by linarith)
  have hlogr_le : Real.log (r : ℝ) ≤ r :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log (Fintype.card C) := by
    have hexp : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hlog := Real.log_le_log (by norm_num) hexp
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    calc (1 : ℝ) / 2 ≤ Real.log 2 := by linarith
      _ ≤ Real.log (Fintype.card C) := Real.log_le_log (by norm_num) hC2
  let target : ℝ := (r : ℝ) ^ r *
    (r * Real.log ((Fintype.card C : ℝ) * r) + Real.log (Fintype.card C))
  have htarget_nonneg : 0 ≤ target := by
    refine mul_nonneg (by positivity) (add_nonneg ?_ hlogC_pos.le)
    exact mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  let M : ℕ := Nat.ceil target
  have hM_ge : (r : ℝ) ^ r *
      (r * Real.log ((Fintype.card C : ℝ) * r) +
        Real.log (1 / (1 / (Fintype.card C : ℝ)))) ≤ M := by
    rw [one_div_one_div]
    exact Nat.le_ceil target
  have hsucc := alg1_high_prob r C hr_pos hC_pos
    (δ := 1 / (Fintype.card C : ℝ)) (by positivity) hM_ge
  have hM_le : (M : ℝ) ≤ 4 * (r : ℝ) ^ (2 * r) * Real.log (Fintype.card C) + 1 := by
    have hceil : (M : ℝ) ≤ target + 1 := (Nat.ceil_lt_add_one htarget_nonneg).le
    have hlog_prod : Real.log ((Fintype.card C : ℝ) * r) =
        Real.log (Fintype.card C) + Real.log r :=
      Real.log_mul (by positivity) (by positivity)
    have hrr : (r : ℝ) ^ r * (r : ℝ) ^ r = (r : ℝ) ^ (2 * r) := by
      rw [← pow_add, two_mul]
    have hsq_le : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ r := pow_le_pow_right₀ (by linarith) hr
    have hinner : r * Real.log ((Fintype.card C : ℝ) * r) + Real.log (Fintype.card C) ≤
        4 * (r : ℝ) ^ r * Real.log (Fintype.card C) := by
      rw [hlog_prod]
      have h1 : (r : ℝ) * Real.log r ≤ (r : ℝ) ^ 2 := by nlinarith
      have h2 : (r : ℝ) ^ 2 ≤ 2 * (r : ℝ) ^ r * Real.log (Fintype.card C) := by nlinarith
      have h3 : ((r : ℝ) + 1) ≤ 2 * (r : ℝ) ^ r := by
        have : (r : ℝ) ≤ (r : ℝ) ^ r := by
          calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (r : ℝ) ^ r := pow_le_pow_right₀ (by linarith) (by omega)
        nlinarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ r)
    linarith [show (r : ℝ) ^ r * (4 * (r : ℝ) ^ r * Real.log (Fintype.card C)) =
      4 * (r : ℝ) ^ (2 * r) * Real.log (Fintype.card C) by rw [← hrr]; ring]
  have hsucc_pos : 0 < alg1SuccessFrac r C M := by
    have : (1 : ℝ) / (Fintype.card C : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hC2
    linarith
  have hnonempty : Nonempty (PartitionSystem r C (Fin M)) := by
    unfold alg1SuccessFrac at hsucc_pos
    have hcard_pos : 0 < (Finset.univ.filter (fun f : PartAssign r C M =>
        IsGoodPartAssign r C f)).card := by
      by_contra h0
      have hzero : (Finset.univ.filter (fun f : PartAssign r C M =>
          IsGoodPartAssign r C f)).card = 0 := Nat.eq_zero_of_not_pos h0
      simp [hzero] at hsucc_pos
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨⟨f, (Finset.mem_filter.mp hf).2⟩⟩
  exact ⟨M, hM_le, hsucc, hnonempty⟩

end ProbabilisticPartition

/-! ### Explicit Deterministic Polynomial Partition System over `ZMod p` -/

/-- Boolean primality test via trial division up to `k - 1`. -/
@[expose] def isPrimeBool (k : ℕ) : Bool :=
  if k < 2 then false
  else (List.range k).all fun d => if d < 2 then true else decide (k % d ≠ 0)

/-- Characterization of `isPrimeBool k` by trial division. -/
theorem isPrimeBool_eq_ite (k : ℕ) :
    isPrimeBool k =
      if k < 2 then false
      else (List.range k).all fun d => if d < 2 then true else decide (k % d ≠ 0) := by rfl

/-- `isPrimeBool k = true` iff `Nat.Prime k`. -/
theorem isPrimeBool_eq_true_iff (k : ℕ) : isPrimeBool k = true ↔ Nat.Prime k := by
  unfold isPrimeBool
  by_cases hk : k < 2
  · simp only [hk, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact fun hp => by have := hp.two_le; omega
  · simp only [hk, ↓reduceIte, List.all_eq_true, List.mem_range]
    rw [Nat.prime_def_lt']
    constructor
    · intro h
      refine ⟨by omega, fun m hm2 hmk hdvd => ?_⟩
      have hm := h m hmk
      have hnot : ¬ m < 2 := by omega
      simp only [hnot, ↓reduceIte, decide_eq_true_eq] at hm
      exact hm (Nat.mod_eq_zero_of_dvd hdvd)
    · rintro ⟨_, h⟩ d hdk
      by_cases hd2 : d < 2
      · simp [hd2]
      · simp only [hd2, ↓reduceIte, decide_eq_true_eq]
        intro hmod
        exact h d (by omega) hdk (Nat.dvd_of_mod_eq_zero hmod)

/-- Deterministically find the smallest prime `p ≥ max n 2` (guaranteed to lie in
`[max n 2, 2 * max n 2]` by Bertrand's postulate). -/
@[expose] def findPrimeGe (n : ℕ) : ℕ :=
  let m := max n 2
  ((List.range (2 * m + 1)).find? fun k => decide (m ≤ k) && isPrimeBool k).getD 2

/-- Characterization of `findPrimeGe n` via `List.find?`. -/
theorem findPrimeGe_eq_find (n : ℕ) :
    findPrimeGe n =
      ((List.range (2 * max n 2 + 1)).find? fun k =>
        decide (max n 2 ≤ k) && isPrimeBool k).getD 2 := by rfl

/-- `findPrimeGe n` is prime and satisfies `max n 2 ≤ findPrimeGe n ≤ 2 * max n 2`. -/
theorem findPrimeGe_spec (n : ℕ) :
    Nat.Prime (findPrimeGe n) ∧ max n 2 ≤ findPrimeGe n ∧ findPrimeGe n ≤ 2 * max n 2 := by
  set m := max n 2 with hm_def
  have hm_pos : m ≠ 0 := by omega
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_pos
  let pred : ℕ → Bool := fun k => decide (m ≤ k) && isPrimeBool k
  have hex : ∃ k ∈ List.range (2 * m + 1), pred k = true := by
    refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
    simp [pred, (isPrimeBool_eq_true_iff q).mpr hq_prime, le_of_lt hq_gt]
  change Nat.Prime (((List.range (2 * m + 1)).find? pred).getD 2) ∧
    m ≤ (((List.range (2 * m + 1)).find? pred).getD 2) ∧
    (((List.range (2 * m + 1)).find? pred).getD 2) ≤ 2 * m
  cases hfind : (List.range (2 * m + 1)).find? pred with
  | none =>
    obtain ⟨k, hk_mem, hk_sat⟩ := hex
    exact absurd hk_sat (by simp [List.find?_eq_none.mp hfind k hk_mem])
  | some p =>
    simp only [Option.getD_some]
    have hp_mem : p ∈ List.range (2 * m + 1) := List.mem_of_find?_eq_some hfind
    have hp_sat : pred p = true := List.find?_some hfind
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_eq_true_iff] at hp_sat
    exact ⟨hp_sat.2, hp_sat.1, Nat.lt_succ_iff.mp (List.mem_range.mp hp_mem)⟩

/-- Evaluate the binary-bit polynomial `∑_{s < d} bit_s(c) * x^s mod p`. -/
@[expose] def evalBitPolyMod (p d c x : ℕ) : ℕ :=
  ((List.range d).foldl
    (fun (st : ℕ × ℕ) (s : ℕ) =>
      let b := if c.testBit s then 1 else 0
      ((st.1 + b * st.2) % p, (st.2 * x) % p))
    (0, 1 % p)).1

/-- Evaluate the degree-`< r` polynomial `∑_{k < r} ((q / p^k) % p) * y^k mod p`. -/
@[expose] def evalCoeffPolyMod (p r q y : ℕ) : ℕ :=
  ((List.range r).foldl
    (fun (st : ℕ × ℕ × ℕ) (_ : ℕ) =>
      let a := st.2.2 % p
      ((st.1 + a * st.2.1) % p, (st.2.1 * y) % p, st.2.2 / p))
    (0, 1 % p, q)).1

/-- Explicit deterministic partition assignment `polyPartNat r d p z c ∈ {0, …, r - 1}`:
splits `z` into `(x, q) = (z % p, z / p)`, hashes `c` to `y = P_c(x) mod p`, evaluates
`Q_q(y) mod p`, and reduces modulo `r`. -/
@[expose] def polyPartNat (r d p z c : ℕ) : ℕ :=
  let x := z % p
  let y := evalBitPolyMod p d c x
  let v := evalCoeffPolyMod p r (z / p) y
  v % r

/-- Helper: `evalBitPolyMod` equals the polynomial evaluation in `ZMod p`. -/
private theorem evalBitPolyMod_cast (p d c x : ℕ) :
    ((evalBitPolyMod p d c x : ℕ) : ZMod p) =
      ∑ s ∈ Finset.range d, (if c.testBit s then (1 : ZMod p) else 0) *
        ((x : ZMod p) ^ s) := by
  let step : ℕ × ℕ → ℕ → ℕ × ℕ := fun st s =>
    let b := if c.testBit s then 1 else 0
    ((st.1 + b * st.2) % p, (st.2 * x) % p)
  have hinv : ∀ n : ℕ,
      let st := (List.range n).foldl step (0, 1 % p)
      ((st.1 : ℕ) : ZMod p) =
        (∑ s ∈ Finset.range n, (if c.testBit s then (1 : ZMod p) else 0) *
          ((x : ZMod p) ^ s)) ∧
      ((st.2 : ℕ) : ZMod p) = (x : ZMod p) ^ n := by
    intro n
    induction n with
    | zero => simp [ZMod.natCast_mod]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Finset.sum_range_succ]
      push_cast
      rw [ih.1, ih.2, pow_succ]
      exact ⟨rfl, rfl⟩
  exact (hinv d).1

/-- Helper: `evalCoeffPolyMod` equals the polynomial evaluation in `ZMod p`. -/
private theorem evalCoeffPolyMod_cast (p r q y : ℕ) :
    ((evalCoeffPolyMod p r q y : ℕ) : ZMod p) =
      ∑ k ∈ Finset.range r, (((q / p ^ k) % p : ℕ) : ZMod p) * ((y : ZMod p) ^ k) := by
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun st _ =>
    let a := st.2.2 % p
    ((st.1 + a * st.2.1) % p, (st.2.1 * y) % p, st.2.2 / p)
  have hinv : ∀ n : ℕ,
      let st := (List.range n).foldl step (0, 1 % p, q)
      ((st.1 : ℕ) : ZMod p) =
        (∑ k ∈ Finset.range n, (((q / p ^ k) % p : ℕ) : ZMod p) * ((y : ZMod p) ^ k)) ∧
      ((st.2.1 : ℕ) : ZMod p) = (y : ZMod p) ^ n ∧
      st.2.2 = q / p ^ n := by
    intro n
    induction n with
    | zero => simp [ZMod.natCast_mod]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Finset.sum_range_succ, ih.2.2]
      push_cast
      rw [ih.1, ih.2.1, pow_succ, Nat.div_div_eq_div_mul]
      exact ⟨rfl, rfl, rfl⟩
  exact (hinv r).1

/-- Binary polynomial `P_c(X) ∈ (ZMod p)[X]` associated to `c < 2 ^ d`. -/
private noncomputable def bitPoly (p d c : ℕ) : Polynomial (ZMod p) :=
  ∑ s ∈ Finset.range d, Polynomial.C (if c.testBit s then (1 : ZMod p) else 0) *
    Polynomial.X ^ s

private theorem eval_bitPoly (p d c x : ℕ) :
    (bitPoly p d c).eval (x : ZMod p) = ((evalBitPolyMod p d c x : ℕ) : ZMod p) := by
  rw [evalBitPolyMod_cast, bitPoly]
  change Polynomial.evalRingHom (x : ZMod p) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : c.testBit s = true <;> simp [hs]

private theorem coeff_bitPoly (p d c s : ℕ) :
    (bitPoly p d c).coeff s =
      if s < d then (if c.testBit s then (1 : ZMod p) else 0) else 0 := by
  rw [bitPoly]
  change Polynomial.lcoeff (ZMod p) s _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hs : s < d
  · rw [ite_eq_left hs, Finset.sum_eq_single s]
    · simp
    · intro b _ hbs; simp [Ne.symm hbs]
    · intro hns; exact absurd (Finset.mem_range.mpr hs) hns
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbd : b < d := Finset.mem_range.mp hb
    have hne : s ≠ b := by omega
    simp [hne]

private theorem bitPoly_ne_of_ne {p d c₁ c₂ : ℕ} (hp : Nat.Prime p)
    (hc₁ : c₁ < 2 ^ d) (hc₂ : c₂ < 2 ^ d) (hne : c₁ ≠ c₂) :
    bitPoly p d c₁ ≠ bitPoly p d c₂ := by
  have : Fact p.Prime := ⟨hp⟩
  intro heq
  apply hne
  apply Nat.eq_of_testBit_eq
  intro s
  by_cases hs : s < d
  · have hcoeff := congrArg (fun P : Polynomial (ZMod p) => P.coeff s) heq
    rw [coeff_bitPoly, coeff_bitPoly, ite_eq_left hs, ite_eq_left hs] at hcoeff
    cases hb1 : c₁.testBit s <;> cases hb2 : c₂.testBit s
    · rfl
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hcoeff
      exact absurd hcoeff zero_ne_one
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hcoeff
      exact absurd hcoeff one_ne_zero
    · rfl
  · rw [Nat.testBit_lt_two_pow (hc₁.trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (hc₂.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem natDegree_bitPoly_sub_lt {p d c₁ c₂ : ℕ} (hd : 0 < d) :
    (bitPoly p d c₁ - bitPoly p d c₂).natDegree < d := by
  by_cases h0 : bitPoly p d c₁ - bitPoly p d c₂ = 0
  · simp [h0, hd]
  · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun s hs => ?_
    rw [Polynomial.coeff_sub, coeff_bitPoly, coeff_bitPoly,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self]

/-- Mixed-radix base-`p` encoding of `r` digits `a : Fin r → ℕ` (each `< p`). -/
private def basePEncode (p : ℕ) : ∀ r : ℕ, (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r + 1, a => a 0 + p * basePEncode p r (fun k => a k.succ)

private theorem basePEncode_lt {p : ℕ} (hp : 0 < p) :
    ∀ (r : ℕ) (a : Fin r → ℕ), (∀ k, a k < p) → basePEncode p r a < p ^ r
  | 0, _, _ => by simp [basePEncode]
  | r + 1, a, ha => by
    have ih := basePEncode_lt hp r (fun k => a k.succ) (fun k => ha k.succ)
    unfold basePEncode
    rw [pow_succ']
    have h0 := ha 0
    nlinarith

private theorem basePEncode_div_mod {p : ℕ} (hp : 0 < p) :
    ∀ (r : ℕ) (a : Fin r → ℕ), (∀ k, a k < p) →
      ∀ (k : Fin r), (basePEncode p r a / p ^ k.1) % p = a k
  | 0, _, _, k => k.elim0
  | r + 1, a, ha, k => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp only [basePEncode, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ha 0)]
    · simp only [basePEncode, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ha 0),
        zero_add]
      exact basePEncode_div_mod hp r (fun i => a i.succ) (fun i => ha i.succ) k'

/-- Correctness of the explicit polynomial/Lagrange partition assignment `polyPartNat`:
for any `r ≥ 1`, bit-width `d`, and prime `p ≥ max r (d * r ^ 2 + 1)`, every `≤ r` distinct
colors `c ∈ Fin (2 ^ d)` and arbitrary target parts `j` are simultaneously hit by some
`z < p ^ (r + 1)`. -/
theorem polyPartNat_rIntersecting {r d p : ℕ} (hr : 1 ≤ r) (hp : Nat.Prime p)
    (hpr : r ≤ p) (hpd : d * r ^ 2 < p) :
    ∀ (S : Finset (Fin (2 ^ d))), S.card ≤ r → ∀ (j : Fin (2 ^ d) → Fin r),
      ∃ z : Fin (p ^ (r + 1)), ∀ c ∈ S, polyPartNat r d p z.1 c.1 = (j c).1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  intro S hS j
  -- Step 1: find a hash point `x : ZMod p` separating `bitPoly p d c` for all `c ∈ S`.
  have hx_exists : ∃ x : ZMod p, Set.InjOn (fun c : Fin (2 ^ d) => (bitPoly p d c.1).eval x) S := by
    by_cases hd : d = 0
    · refine ⟨0, fun c₁ _ c₂ _ _ => ?_⟩
      subst hd
      exact Fin.ext (by have := c₁.2; have := c₂.2; omega)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let badX : Finset (ZMod p) :=
      S.offDiag.biUnion fun pq => (bitPoly p d pq.1.1 - bitPoly p d pq.2.1).roots.toFinset
    have hbad_lt : badX.card < (Finset.univ : Finset (ZMod p)).card := by
      have hle : badX.card ≤ S.offDiag.card * d := by
        calc badX.card
            ≤ ∑ pq ∈ S.offDiag, (bitPoly p d pq.1.1 - bitPoly p d pq.2.1).roots.toFinset.card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _pq ∈ S.offDiag, d := Finset.sum_le_sum fun pq _ => by
              have h1 := Multiset.toFinset_card_le
                (bitPoly p d pq.1.1 - bitPoly p d pq.2.1).roots
              have h2 := Polynomial.card_roots' (bitPoly p d pq.1.1 - bitPoly p d pq.2.1)
              have h3 := natDegree_bitPoly_sub_lt (p := p) (c₁ := pq.1.1) (c₂ := pq.2.1) hd_pos
              omega
          _ = S.offDiag.card * d := by rw [Finset.sum_const, smul_eq_mul]
      have hoff : S.offDiag.card ≤ r ^ 2 := by
        rw [Finset.offDiag_card]
        calc S.card * S.card - S.card ≤ S.card * S.card := Nat.sub_le _ _
          _ ≤ r * r := Nat.mul_le_mul hS hS
          _ = r ^ 2 := (sq r).symm
      rw [Finset.card_univ, ZMod.card p]
      calc badX.card ≤ S.offDiag.card * d := hle
        _ ≤ r ^ 2 * d := Nat.mul_le_mul_right d hoff
        _ = d * r ^ 2 := Nat.mul_comm _ _
        _ < p := hpd
    obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    refine ⟨x, fun c₁ hc₁ c₂ hc₂ heval => ?_⟩
    by_contra hne
    have hne_val : c₁.1 ≠ c₂.1 := fun h => hne (Fin.ext h)
    have hsub_ne : bitPoly p d c₁.1 - bitPoly p d c₂.1 ≠ 0 :=
      sub_ne_zero.mpr (bitPoly_ne_of_ne hp c₁.2 c₂.2 hne_val)
    have hroot : x ∈ (bitPoly p d c₁.1 - bitPoly p d c₂.1).roots := by
      dsimp only at heval
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, heval, sub_self]
    exact hx_not (Finset.mem_biUnion.mpr ⟨(c₁, c₂),
      Finset.mem_offDiag.mpr ⟨hc₁, hc₂, hne⟩, Multiset.mem_toFinset.mpr hroot⟩)
  obtain ⟨x, hx_inj⟩ := hx_exists
  -- Step 2: Lagrange interpolation over `ZMod p` gives `Q` of degree `< r`.
  let v : Fin (2 ^ d) → ZMod p := fun c => (bitPoly p d c.1).eval x
  let target : Fin (2 ^ d) → ZMod p := fun c => ((j c).1 : ZMod p)
  let Q : Polynomial (ZMod p) := Lagrange.interpolate S v target
  have hQ_deg : Q.degree < r := by
    calc Q.degree < S.card := Lagrange.degree_interpolate_lt target hx_inj
      _ ≤ r := by exact_mod_cast hS
  -- Step 3: pack `x.val` and `Q`'s `r` coefficients into `z < p ^ (r + 1)`.
  let coeffs : Fin r → ℕ := fun k => (Q.coeff k.1).val
  have hcoeffs_lt : ∀ k, coeffs k < p := fun k => ZMod.val_lt _
  let q : ℕ := basePEncode p r coeffs
  have hq_lt : q < p ^ r := basePEncode_lt hp_pos r coeffs hcoeffs_lt
  have hx_lt : x.val < p := ZMod.val_lt x
  let zNat : ℕ := x.val + p * q
  have hz_lt : zNat < p ^ (r + 1) := by
    dsimp only [zNat]
    rw [pow_succ']
    have hq_le : q + 1 ≤ p ^ r := hq_lt
    nlinarith
  refine ⟨⟨zNat, hz_lt⟩, fun c hc => ?_⟩
  have hz_mod : zNat % p = x.val := by
    simp [zNat, Nat.mod_eq_of_lt hx_lt]
  have hz_div : zNat / p = q := by
    rw [show zNat = x.val + p * q from rfl, Nat.add_mul_div_left _ _ hp_pos,
      Nat.div_eq_of_lt hx_lt, zero_add]
  have hy_cast : ((evalBitPolyMod p d c.1 (zNat % p) : ℕ) : ZMod p) = v c := by
    rw [hz_mod, ← eval_bitPoly, ZMod.natCast_zmod_val]
  have hv_cast : ((evalCoeffPolyMod p r (zNat / p) (evalBitPolyMod p d c.1 (zNat % p)) : ℕ) :
      ZMod p) = ((j c).1 : ZMod p) := by
    rw [evalCoeffPolyMod_cast, hz_div, hy_cast]
    have hsum_eq : ∑ k ∈ Finset.range r, (((q / p ^ k) % p : ℕ) : ZMod p) * (v c) ^ k =
        Q.eval (v c) := by
      rw [Polynomial.eval_eq_sum_range' (n := r) (by
        by_cases hQ0 : Q = 0
        · simp [hQ0]; omega
        · exact (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr hQ_deg)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k < r := Finset.mem_range.mp hk
      have hdm := basePEncode_div_mod hp_pos r coeffs hcoeffs_lt ⟨k, hkr⟩
      simp only [q, hdm, coeffs, ZMod.natCast_zmod_val]
    rw [hsum_eq, Lagrange.eval_interpolate_at_node target hx_inj hc]
  have hv_lt : evalCoeffPolyMod p r (zNat / p) (evalBitPolyMod p d c.1 (zNat % p)) < p := by
    unfold evalCoeffPolyMod
    cases r with
    | zero => omega
    | succ r' =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Nat.mod_lt _ hp_pos
  have hv_eq : evalCoeffPolyMod p r (zNat / p) (evalBitPolyMod p d c.1 (zNat % p)) = (j c).1 := by
    have hjc_lt : (j c).1 < p := lt_of_lt_of_le (j c).2 hpr
    have h1 := congrArg ZMod.val hv_cast
    rw [ZMod.val_natCast_of_lt hv_lt, ZMod.val_natCast_of_lt hjc_lt] at h1
    exact h1
  unfold polyPartNat
  dsimp only
  rw [hv_eq, Nat.mod_eq_of_lt (j c).2]

/-- The explicit deterministic polynomial `(r, Fin (2 ^ d))`-partition system of size
`p ^ (r + 1)` over `ZMod p`. -/
def polyPartitionSystem {r d p : ℕ} (hr : 1 ≤ r) (hp : Nat.Prime p)
    (hpr : r ≤ p) (hpd : d * r ^ 2 < p) :
    PartitionSystem r (Fin (2 ^ d)) (Fin (p ^ (r + 1))) where
  part z c := ⟨polyPartNat r d p z.1 c.1, Nat.mod_lt _ hr⟩
  rIntersecting S hS j := by
    obtain ⟨z, hz⟩ := polyPartNat_rIntersecting hr hp hpr hpd S hS j
    exact ⟨z, fun c hc => Fin.ext (hz c hc)⟩

/-- Value formula for `polyPartitionSystem.part`. -/
theorem polyPartitionSystem_part_val {r d p : ℕ} (hr : 1 ≤ r) (hp : Nat.Prime p)
    (hpr : r ≤ p) (hpd : d * r ^ 2 < p) (z : Fin (p ^ (r + 1))) (c : Fin (2 ^ d)) :
    ((polyPartitionSystem hr hp hpr hpd).part z c).1 = polyPartNat r d p z.1 c.1 := by rfl

end Papers.arxiv_1309_4602
