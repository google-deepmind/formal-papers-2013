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
public import Papers.arxiv_1309_4602.HypergraphLabelCoverHardness
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_1309_4602.HardnessBuilders
import Papers.arxiv_1309_4602.HardnessReduction
import Papers.arxiv_1309_4602.PartitionSystem
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subexponential Hardness of Approximation for Robust `k`-Median (Theorems 11 & 14)

This module proves the main inapproximability theorems of S. Bhattacharya, P. Chalermsook,
K. Mehlhorn, and A. Neumann, *"New Approximability Results for the Robust k-Median Problem"*
(`arXiv:1309.4602`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with concrete non-degenerate joint non-vacuity witnesses.

## Main results

* `Papers.arxiv_1309_4602.theorem11_hardness_uniform` (**Theorem 11**, `th:hard:uniform`):
  any polynomial-time `o(log m / log log m)`-approximation algorithm for Robust `k`-Median on
  uniform metrics (where `m = |S|` is the number of client sets) implies
  `NP ⊆ ⋂_{δ > 0} DTIME(2^{n^δ})`.
* `Papers.arxiv_1309_4602.corollary_hardness_mcsp`: any polynomial-time
  `o(log |U| / log log |U|)`-approximation algorithm for Minimum Congestion Set Packing implies
  `NP ⊆ ⋂_{δ > 0} DTIME(2^{n^δ})`.
* `Papers.arxiv_1309_4602.theorem14_hardness_line` (**Theorem 14**, `th:hard:line`):
  any polynomial-time `o(log m / log log m)`-approximation algorithm for Robust `k`-Median on
  line metrics (where `m = |S|`) implies `NP ⊆ ⋂_{δ > 0} DTIME(2^{n^δ})`.
-/

public section

namespace Papers.arxiv_1309_4602

open Asymptotics Filter Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

/-! ### Section 1: Parameter Schedule and Subexponential `DTIME` Engine -/

/-- Choice of `r = 2 ^ (⌊log₂ (|encCNF φ| + 2)⌋ / q)` for the subexponential reduction. -/
private def rParam (q : ℕ) (φ : CNF ℕ) : ℕ :=
  2 ^ (Nat.log 2 ((encCNF φ).length + 2) / q)

/-- Exponent `e(φ) = C_exp * rParam q φ * (2 * ⌊log₂ (|encCNF φ| + 2)⌋ + 2)`. -/
private def expParam (C_exp q : ℕ) (φ : CNF ℕ) : ℕ :=
  C_exp * rParam q φ * (2 * Nat.log 2 ((encCNF φ).length + 2) + 2)

/-- Unary budget `B(φ) = 2 ^ expParam C_exp q φ` supplied to the polytime instance builders. -/
private def budgetParam (C_exp q : ℕ) (φ : CNF ℕ) : ℕ :=
  2 ^ expParam C_exp q φ

private theorem rParam_le_add_two (q : ℕ) (φ : CNF ℕ) :
    rParam q φ ≤ (encCNF φ).length + 2 := by
  unfold rParam
  have hdiv : Nat.log 2 ((encCNF φ).length + 2) / q ≤ Nat.log 2 ((encCNF φ).length + 2) :=
    Nat.div_le_self _ _
  exact (Nat.pow_le_pow_right (by norm_num) hdiv).trans
    (Nat.pow_log_le_self 2 (by omega))

private theorem one_le_rParam (q : ℕ) (φ : CNF ℕ) : 1 ≤ rParam q φ :=
  Nat.one_le_pow _ _ (by norm_num)

private theorem computableInPolyTime_encCNF_len :
    ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ).length) encCNF encUnary :=
  (ComputableInPolyTime.length encBool).comp
    (ComputableInPolyTime.of_eq (encIn := encCNF) (encOut := encBits) fun _ => rfl)

private theorem computableInPolyTime_rParam (q : ℕ) :
    ComputableInPolyTime (rParam q) encCNF encUnary := by
  have hN2 : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ).length + 2) encCNF encUnary :=
    ComputableInPolyTime.unary_add.comp
      (computableInPolyTime_encCNF_len.prod (ComputableInPolyTime.const 2))
  have hdiv : ComputableInPolyTime (fun φ : CNF ℕ => Nat.log 2 ((encCNF φ).length + 2) / q)
      encCNF encUnary :=
    (ComputableInPolyTime.unary_div_const q).comp (ComputableInPolyTime.unary_log_two.comp hN2)
  have hbin : ComputableInPolyTime (fun φ : CNF ℕ => 2 ^ (Nat.log 2 ((encCNF φ).length + 2) / q))
      encCNF encNat :=
    ComputableInPolyTime.binary_two_pow.comp hdiv
  have hmin := ComputableInPolyTime.binary_min_unary' hN2 hbin
  convert hmin using 1
  funext φ
  exact (Nat.min_eq_right (rParam_le_add_two q φ)).symm

private theorem computableInPolyTime_expParam (C_exp q : ℕ) :
    ComputableInPolyTime (expParam C_exp q) encCNF encNat := by
  have hN2 : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ).length + 2) encCNF encUnary :=
    ComputableInPolyTime.unary_add.comp
      (computableInPolyTime_encCNF_len.prod (ComputableInPolyTime.const 2))
  have hlogB : ComputableInPolyTime (fun φ : CNF ℕ => Nat.log 2 ((encCNF φ).length + 2))
      encCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_log_two.comp hN2)
  have hrB : ComputableInPolyTime (rParam q) encCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_rParam q)
  have hfac := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hlogB)
    (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const C_exp) hrB) hfac

private theorem double_iterate (k : ℕ) : (fun u : ℕ => u + u)^[k] 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, Nat.mul_two]

private theorem computableInO_budgetParam (C_exp q : ℕ) :
    ∃ d_e d_s : ℕ,
      ComputableInO (budgetParam C_exp q) encCNF encUnary
        (fun φ =>
          ((encCNF φ).length + 1) ^ d_e + (encCNF φ).length +
            (expParam C_exp q φ + 1) *
              ((2 ^ expParam C_exp q φ + 1) ^ d_s + 2 ^ expParam C_exp q φ +
                ((encNat (expParam C_exp q φ)).length + 1) ^ 2))
        (fun φ =>
          ((encCNF φ).length + 1) ^ d_e + (encCNF φ).length +
            (2 ^ expParam C_exp q φ + 1) ^ d_s + 2 ^ expParam C_exp q φ +
              (encNat (expParam C_exp q φ)).length) := by
  obtain ⟨d_e, _, hde⟩ := (computableInPolyTime_expParam C_exp q).exists_degree
  have hstep_poly : ComputableInPolyTime (fun u : ℕ => u + u) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod ComputableInPolyTime.id')
  obtain ⟨d_s, _, hds⟩ := hstep_poly.exists_degree
  have hstep_O := hds.inO
  have hinit_O : ComputableInO (fun _ : CNF ℕ => (1 : ℕ)) encCNF encUnary
      (fun φ => (encCNF φ).length) (fun φ => (encCNF φ).length) :=
    ComputableInO.const 1
  have hiter := ComputableInO.iterate (encIn := encCNF) (encB := encUnary)
    (n := expParam C_exp q) (init := fun _ => 1) (step := fun u => u + u)
    (R := fun φ => (2 ^ expParam C_exp q φ + 1) ^ d_s)
    (Q := fun φ => (2 ^ expParam C_exp q φ + 1) ^ d_s)
    (B := fun φ => 2 ^ expParam C_exp q φ)
    hde.inO hinit_O hstep_O
    (fun φ k hk => by
      simp only [double_iterate, encUnary_apply, List.length_replicate]
      exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) hk) 1) _)
    (fun φ k hk => by
      simp only [double_iterate, encUnary_apply, List.length_replicate]
      exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) hk) 1) _)
    (fun φ k hk => by
      simp only [double_iterate, encUnary_apply, List.length_replicate]
      exact Nat.pow_le_pow_right (by norm_num) hk)
  refine ⟨d_e, d_s, ?_⟩
  convert hiter using 1
  funext φ
  exact (double_iterate (expParam C_exp q φ)).symm

/-- Finite lookup list of encodings of satisfiable CNFs of encoded length `< N₀`. -/
private noncomputable def smallSatList (N₀ : ℕ) : List (List Bool) :=
  ((Set.Finite.biUnion (Set.finite_lt_nat N₀)
      (fun k _ => List.finite_length_eq Bool k)).subset
    (show {w : List Bool | w.length < N₀ ∧ ∃ φ : CNF ℕ, encCNF φ = w ∧ φ.Satisfiable} ⊆
      ⋃ k ∈ {k : ℕ | k < N₀}, {w : List Bool | w.length = k} from
      fun _ hw => Set.mem_biUnion hw.1 rfl)).toFinset.toList

private theorem mem_smallSatList_iff {N₀ : ℕ} {φ : CNF ℕ} (hN : (encCNF φ).length < N₀) :
    encCNF φ ∈ smallSatList N₀ ↔ φ.Satisfiable := by
  unfold smallSatList
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, ψ, hψ, hsat⟩
    exact (encCNF.injective hψ) ▸ hsat
  · intro hsat
    exact ⟨hN, φ, rfl, hsat⟩

private theorem computableInPolyTime_smallSat (N₀ : ℕ) :
    ComputableInPolyTime (fun φ : CNF ℕ => decide (encCNF φ ∈ smallSatList N₀)) encCNF encBool :=
  ComputableInPolyTime.decide_mem (encA := encBits)
    (ComputableInPolyTime.const (smallSatList N₀))
    (ComputableInPolyTime.of_eq fun _ => rfl)

private theorem len_add_one_le_two_pow_exp {C_exp q : ℕ} (hC : 1 ≤ C_exp) (φ : CNF ℕ) :
    (encCNF φ).length + 1 ≤ 2 ^ expParam C_exp q φ := by
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ((encCNF φ).length + 2)
  have hr : 1 ≤ rParam q φ := one_le_rParam q φ
  have hexp : Nat.log 2 ((encCNF φ).length + 2) + 1 ≤ expParam C_exp q φ := by
    unfold expParam
    have h1 : 1 ≤ C_exp * rParam q φ := Nat.mul_pos hC hr
    have h2 : Nat.log 2 ((encCNF φ).length + 2) + 1 ≤
        2 * Nat.log 2 ((encCNF φ).length + 2) + 2 := by omega
    calc Nat.log 2 ((encCNF φ).length + 2) + 1
        ≤ 1 * (2 * Nat.log 2 ((encCNF φ).length + 2) + 2) := by omega
      _ ≤ C_exp * rParam q φ * (2 * Nat.log 2 ((encCNF φ).length + 2) + 2) :=
          Nat.mul_le_mul_right _ h1
  have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
  omega

/-- Auxiliary exponent function of input length `n` matching `expParam C_exp q φ`. -/
private def expOfLen (C_exp q n : ℕ) : ℕ :=
  C_exp * 2 ^ (Nat.log 2 (n + 2) / q) * (2 * Nat.log 2 (n + 2) + 2)

private theorem expOfLen_eq (C_exp q : ℕ) (φ : CNF ℕ) :
    expOfLen C_exp q (encCNF φ).length = expParam C_exp q φ := rfl

/-- Given a polytime decider `decInst ((φ, r), B)` that agrees with `SAT` whenever
`(encCNF φ).length ≥ N₀`, `SAT` lies in `DTIME(fun n => 2 ^ (D * expOfLen C_exp q n))`. -/
private theorem sat_mem_dtime_of_inst_decider {C_exp q N₀ : ℕ} (hC : 1 ≤ C_exp)
    (decInst : (CNF ℕ × ℕ) × ℕ → Bool)
    (hdec_poly : ComputableInPolyTime decInst (encPair (encPair encCNF encUnary) encUnary) encBool)
    (hdec_spec : ∀ φ : CNF ℕ, N₀ ≤ (encCNF φ).length →
      (decInst ((φ, rParam q φ), budgetParam C_exp q φ) = true ↔ φ.Satisfiable)) :
    ∃ C_t D_t : ℕ, SAT ∈ DTIME encCNF (fun n => C_t * 2 ^ (D_t * expOfLen C_exp q n)) := by
  obtain ⟨d_e, d_s, hB_O⟩ := computableInO_budgetParam C_exp q
  obtain ⟨d_r, _, hdr⟩ := (computableInPolyTime_rParam q).exists_degree
  obtain ⟨d_dec, _, hdd⟩ := hdec_poly.exists_degree
  obtain ⟨d_lt, _, hdlt⟩ := (ComputableInPolyTime.unary_lt' computableInPolyTime_encCNF_len
    (ComputableInPolyTime.const N₀)).exists_degree
  obtain ⟨d_sm, _, hdsm⟩ := (computableInPolyTime_smallSat N₀).exists_degree
  have hphi_O : ComputableInO (fun φ : CNF ℕ => φ) encCNF encCNF
      (fun φ => (encCNF φ).length) (fun φ => (encCNF φ).length) :=
    ComputableInO.of_eq fun _ => rfl
  have hpair_O := (hphi_O.prod hdr.inO).prod hB_O
  have hbranch_O := hdd.inO.comp hpair_O
  let fullDec : CNF ℕ → Bool := fun φ =>
    if decide ((encCNF φ).length < N₀) then
      decide (encCNF φ ∈ smallSatList N₀)
    else
      decInst ((φ, rParam q φ), budgetParam C_exp q φ)
  have hfull_O := hdlt.inO.ite hdsm.inO hbranch_O
  have hsat_eq : SAT = {φ | fullDec φ = true} := by
    ext φ
    rw [mem_SAT, Set.mem_ofPred_eq]
    dsimp only [fullDec]
    by_cases hlt : (encCNF φ).length < N₀
    · rw [decide_eq_true hlt, ite_eq_left rfl, decide_eq_true_eq, mem_smallSatList_iff hlt]
    · rw [decide_eq_false hlt, ite_eq_right Bool.false_ne_true, hdec_spec φ (by omega)]
  -- Bound the concrete `ComputableInO` time function of `hfull_O` by `C_t * 2 ^ (D_t * e)`.
  let D_t : ℕ := max 3 (max d_lt (max d_sm (max d_e (max d_r (max (d_s + 2) (d_dec + 1))))))
  have hDt_ge3 : 3 ≤ D_t := le_max_left _ _
  have hDt_pos : 1 ≤ D_t := by omega
  have hD_lt : d_lt ≤ D_t := (le_max_left _ _).trans (le_max_right _ _)
  have hD_sm : d_sm ≤ D_t := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD_e : d_e ≤ D_t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hD_r : d_r ≤ D_t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hD_s : d_s + 2 ≤ D_t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
  have hD_dec : d_dec + 1 ≤ D_t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
  let C_t : ℕ := 2 ^ (4 * D_t + 6)
  refine ⟨C_t, D_t, ?_⟩
  rw [hsat_eq]
  refine setOf_mem_DTIME_of_computableInO hfull_O fun φ => ?_
  set N := (encCNF φ).length
  set e := expParam C_exp q φ
  set E := 2 ^ e
  have hE_pos : 1 ≤ E := Nat.one_le_pow _ _ (by norm_num)
  have hN1_le_E : N + 1 ≤ E := len_add_one_le_two_pow_exp hC φ
  have hE_pow_le : ∀ k ≤ D_t, E ^ k ≤ 2 ^ (D_t * e) := fun k hk => by
    calc E ^ k = (2 ^ e) ^ k := rfl
      _ = 2 ^ (e * k) := (pow_mul 2 e k).symm
      _ ≤ 2 ^ (D_t * e) := Nat.pow_le_pow_right (by norm_num) (by
          rw [Nat.mul_comm D_t e]; exact Nat.mul_le_mul_left e hk)
  have hE_le_big : E ≤ 2 ^ (D_t * e) := by
    simpa only [pow_one] using hE_pow_le 1 hDt_pos
  have hpowN : ∀ k ≤ D_t, (N + 1) ^ k ≤ 2 ^ (D_t * e) := fun k hk =>
    (Nat.pow_le_pow_left hN1_le_E k).trans (hE_pow_le k hk)
  have he_le_E : e ≤ E := Nat.lt_two_pow_self.le
  have hbits_e : (encNat e).length ≤ E := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans he_le_E
  have hr_le_2E : rParam q φ ≤ 2 * E := by
    have := rParam_le_add_two q φ
    omega
  -- Bound the encoded length of `((φ, rParam q φ), budgetParam C_exp q φ)`.
  have hpair_len :
      (encPair (encPair encCNF encUnary) encUnary
        ((φ, rParam q φ), budgetParam C_exp q φ)).length + 1 ≤ 16 * E := by
    simp only [length_encPair, encUnary_apply, List.length_replicate, budgetParam]
    change 2 * (2 * N + 1 + rParam q φ) + 1 + E + 1 ≤ 16 * E
    omega
  have hdec_le : ((encPair (encPair encCNF encUnary) encUnary
      ((φ, rParam q φ), budgetParam C_exp q φ)).length + 1) ^ d_dec ≤
      2 ^ (4 * D_t) * 2 ^ (D_t * e) := by
    calc ((encPair (encPair encCNF encUnary) encUnary
            ((φ, rParam q φ), budgetParam C_exp q φ)).length + 1) ^ d_dec
        ≤ (16 * E) ^ d_dec := Nat.pow_le_pow_left hpair_len d_dec
      _ = 16 ^ d_dec * E ^ d_dec := Nat.mul_pow 16 E d_dec
      _ = (2 ^ 4) ^ d_dec * E ^ d_dec := by norm_num
      _ = 2 ^ (4 * d_dec) * E ^ d_dec := by rw [← pow_mul]
      _ ≤ 2 ^ (4 * D_t) * 2 ^ (D_t * e) := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) (by omega))
          (hE_pow_le d_dec (by omega))
  have hiter_le :
      (e + 1) * ((E + 1) ^ d_s + E + ((encNat e).length + 1) ^ 2) ≤
        2 ^ (D_t + 3) * 2 ^ (D_t * e) := by
    have h1 : (E + 1) ^ d_s ≤ (2 * E) ^ d_s := Nat.pow_le_pow_left (by omega) d_s
    have h2 : ((encNat e).length + 1) ^ 2 ≤ (2 * E) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hsum : (E + 1) ^ d_s + E + ((encNat e).length + 1) ^ 2 ≤
        2 ^ (D_t + 2) * E ^ (max d_s 2) := by
      have hm1 : (2 * E) ^ d_s ≤ 2 ^ D_t * E ^ (max d_s 2) := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right hE_pos (le_max_left _ _))
      have hm2 : E ≤ 2 ^ D_t * E ^ (max d_s 2) := by
        calc E = 1 * E ^ 1 := by ring
          _ ≤ 2 ^ D_t * E ^ (max d_s 2) := Nat.mul_le_mul (Nat.one_le_pow _ _ (by norm_num))
              (Nat.pow_le_pow_right hE_pos (by omega))
      have hm3 : (2 * E) ^ 2 ≤ 2 ^ D_t * E ^ (max d_s 2) := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right hE_pos (le_max_right _ _))
      have h4 : 3 * 2 ^ D_t ≤ 2 ^ (D_t + 2) := by
        rw [pow_add]; norm_num; omega
      calc (E + 1) ^ d_s + E + ((encNat e).length + 1) ^ 2
          ≤ (2 * E) ^ d_s + E + (2 * E) ^ 2 := by omega
        _ ≤ 2 ^ D_t * E ^ (max d_s 2) + 2 ^ D_t * E ^ (max d_s 2) +
            2 ^ D_t * E ^ (max d_s 2) := by omega
        _ = (3 * 2 ^ D_t) * E ^ (max d_s 2) := by ring
        _ ≤ 2 ^ (D_t + 2) * E ^ (max d_s 2) := Nat.mul_le_mul_right _ h4
    calc (e + 1) * ((E + 1) ^ d_s + E + ((encNat e).length + 1) ^ 2)
        ≤ (2 * E) * (2 ^ (D_t + 2) * E ^ (max d_s 2)) :=
          Nat.mul_le_mul (by omega) hsum
      _ = (2 * 2 ^ (D_t + 2)) * (E * E ^ (max d_s 2)) := by ring
      _ = 2 ^ (D_t + 3) * E ^ (max d_s 2 + 1) := by rw [← pow_succ', ← pow_succ']
      _ ≤ 2 ^ (D_t + 3) * 2 ^ (D_t * e) :=
          Nat.mul_le_mul_left _ (hE_pow_le (max d_s 2 + 1) (by omega))
  -- Combine all branches.
  have hBig : 2 ^ (4 * D_t) + 2 ^ (D_t + 3) + 5 ≤ C_t := by
    have h1 : 2 ^ (D_t + 3) ≤ 2 ^ (4 * D_t + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (4 * D_t) ≤ 2 ^ (4 * D_t + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 5 ≤ 2 ^ (4 * D_t + 3) :=
      (by norm_num : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : 2 ^ (4 * D_t + 6) = 8 * 2 ^ (4 * D_t + 3) := by
      rw [show 4 * D_t + 6 = (4 * D_t + 3) + 3 by omega, pow_add]; ring
    dsimp only [C_t]
    omega
  rw [expOfLen_eq]
  change (N + 1) ^ d_lt +
      (if decide (N < N₀) then (N + 1) ^ d_sm
       else N + (N + 1) ^ d_r +
         ((N + 1) ^ d_e + N + (e + 1) * ((E + 1) ^ d_s + E + ((encNat e).length + 1) ^ 2)) +
         ((encPair (encPair encCNF encUnary) encUnary
           ((φ, rParam q φ), budgetParam C_exp q φ)).length + 1) ^ d_dec) ≤
      C_t * 2 ^ (D_t * e)
  have hlt_le := hpowN d_lt hD_lt
  have hsm_le := hpowN d_sm hD_sm
  have hr_le := hpowN d_r hD_r
  have he_le := hpowN d_e hD_e
  have hN_le : N ≤ 2 ^ (D_t * e) := (by omega : N ≤ E).trans hE_le_big
  have hfin : (2 ^ (4 * D_t) + 2 ^ (D_t + 3) + 5) * 2 ^ (D_t * e) ≤ C_t * 2 ^ (D_t * e) :=
    Nat.mul_le_mul_right _ hBig
  split_ifs
  · calc (N + 1) ^ d_lt + (N + 1) ^ d_sm
        ≤ 2 ^ (D_t * e) + 2 ^ (D_t * e) := Nat.add_le_add hlt_le hsm_le
      _ = 2 * 2 ^ (D_t * e) := by ring
      _ ≤ (2 ^ (4 * D_t) + 2 ^ (D_t + 3) + 5) * 2 ^ (D_t * e) :=
          Nat.mul_le_mul_right _ (le_trans (by norm_num : 2 ≤ 5) (Nat.le_add_left _ _))
      _ ≤ C_t * 2 ^ (D_t * e) := hfin
  · have hsum_all : (N + 1) ^ d_lt +
        (N + (N + 1) ^ d_r +
          ((N + 1) ^ d_e + N + (e + 1) * ((E + 1) ^ d_s + E + ((encNat e).length + 1) ^ 2)) +
          ((encPair (encPair encCNF encUnary) encUnary
            ((φ, rParam q φ), budgetParam C_exp q φ)).length + 1) ^ d_dec) ≤
        (2 ^ (4 * D_t) + 2 ^ (D_t + 3) + 5) * 2 ^ (D_t * e) := by
      have hmul : (2 ^ (4 * D_t) + 2 ^ (D_t + 3) + 5) * 2 ^ (D_t * e) =
          2 ^ (4 * D_t) * 2 ^ (D_t * e) + 2 ^ (D_t + 3) * 2 ^ (D_t * e) +
            5 * 2 ^ (D_t * e) := by ring
      omega
    exact hsum_all.trans hfin

/-! ### Section 2: Asymptotic Bounds (`o(log m / log log m)` and Subexponential Time) -/

/-- For any `ρ =o(log m / log log m)` and constants `C_exp, q ≥ 1`, there is a cutoff `N₀` such
that for every `N ≥ N₀`, letting `r = 2 ^ (⌊log₂ (N + 2)⌋ / q)` and `e = expOfLen C_exp q N`,
we have `37 ≤ r` and `|ρ m| < r` for every `m` with `2 ^ r ≤ m ≤ 2 ^ e`. -/
private theorem exists_cutoff_of_isLittleO_log_div_log_log {ρ : ℕ → ℝ}
    (hρ : ρ =o[atTop] fun m : ℕ => Real.log m / Real.log (Real.log m))
    {C_exp q : ℕ} (hC : 1 ≤ C_exp) (hq : 1 ≤ q) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let r : ℕ := 2 ^ (Nat.log 2 (N + 2) / q)
      37 ≤ r ∧ ∀ m : ℕ, 2 ^ r ≤ m → m ≤ 2 ^ expOfLen C_exp q N → |ρ m| < (r : ℝ) := by
  let C' : ℝ := 2 * (C_exp : ℝ) * (4 * (q : ℝ) + 2)
  have hC'_pos : 0 < C' := by
    have : (1 : ℝ) ≤ C_exp := by exact_mod_cast hC
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    dsimp only [C']
    positivity
  have hbound := hρ.bound (show (0 : ℝ) < 1 / (2 * C') by positivity)
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨M₀, hM₀⟩ := hbound
  let K₀ : ℕ := max 6 (Nat.log 2 M₀ + 1)
  refine ⟨2 ^ (q * K₀), fun N hN => ?_⟩
  set k := Nat.log 2 (N + 2) / q
  set r := 2 ^ k
  have hlog_ge : q * K₀ ≤ Nat.log 2 (N + 2) := by
    have h1 : 2 ^ (q * K₀) ≤ N + 2 := by omega
    exact (Nat.le_log_of_pow_le (by norm_num) h1)
  have hk_ge : K₀ ≤ k := by
    dsimp only [k]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hlog_ge)
  have hk6 : 6 ≤ k := (le_max_left _ _).trans hk_ge
  have hr37 : 37 ≤ r := by
    have h64 : 64 ≤ 2 ^ k := (by norm_num : 64 ≤ 2 ^ 6).trans
      (Nat.pow_le_pow_right (by norm_num) hk6)
    omega
  refine ⟨hr37, fun m hm_lo hm_hi => ?_⟩
  have hM0_lt : M₀ < r := by
    have h1 : Nat.log 2 M₀ + 1 ≤ k := (le_max_right _ _).trans hk_ge
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M₀).trans_le
      (Nat.pow_le_pow_right (by norm_num) h1)
  have hm_ge_M0 : M₀ ≤ m := by
    have hr_le_pow : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := (Nat.one_le_pow _ _ (by norm_num)).trans hm_lo
    exact_mod_cast this
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  -- Lower bound `Real.log m ≥ 2 ^ (k - 1)` and `Real.log (Real.log m) ≥ (k / 2) * Real.log 2`.
  have hlog_m_ge : (2 : ℝ) ^ (k - 1) ≤ Real.log (m : ℝ) := by
    have hmR : ((2 ^ r : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    have h1 := Real.log_le_log (by positivity) hmR
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have hr_half : (2 : ℝ) ^ (k - 1) ≤ (r : ℝ) * (1 / 2) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hrR : (r : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast rfl
      have h2 : (r : ℝ) = (2 : ℝ) ^ (k - 1) * 2 := by
        rw [hrR]; conv_lhs => rw [hk_eq, pow_succ]
      linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    calc (2 : ℝ) ^ (k - 1) ≤ (r : ℝ) * (1 / 2) := hr_half
      _ ≤ (r : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_gt.le hr_pos.le
      _ ≤ Real.log (m : ℝ) := h1
  have hlog_m_pos : (0 : ℝ) < Real.log (m : ℝ) := lt_of_lt_of_le (by positivity) hlog_m_ge
  have hloglog_ge : ((k : ℝ) / 2) * Real.log 2 ≤ Real.log (Real.log (m : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hlog_m_ge
    rw [Real.log_pow] at h1
    have hk_half : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      have hk1 : k ≤ 2 * (k - 1) := by omega
      have hk1R : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
      linarith
    exact (mul_le_mul_of_nonneg_right hk_half hlog2_pos.le).trans h1
  have hloglog_pos : (0 : ℝ) < Real.log (Real.log (m : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact lt_of_lt_of_le (by positivity) hloglog_ge
  -- Upper bound `expOfLen C_exp q N ≤ C_exp * (4 * q + 2) * r * k`.
  have hlogN_le : Nat.log 2 (N + 2) ≤ q * k + q := by
    have hdm := Nat.div_add_mod (Nat.log 2 (N + 2)) q
    have hmod := Nat.mod_lt (Nat.log 2 (N + 2)) (by omega : 0 < q)
    change q * k + Nat.log 2 (N + 2) % q = Nat.log 2 (N + 2) at hdm
    omega
  have hexp_le : expOfLen C_exp q N ≤ C_exp * (4 * q + 2) * r * k := by
    unfold expOfLen
    change C_exp * r * (2 * Nat.log 2 (N + 2) + 2) ≤ C_exp * (4 * q + 2) * r * k
    have hlin : 2 * Nat.log 2 (N + 2) + 2 ≤ (4 * q + 2) * k := by
      have hqk : q ≤ q * k := Nat.le_mul_of_pos_right q (by omega)
      have hk1 : 1 ≤ k := by omega
      nlinarith
    calc C_exp * r * (2 * Nat.log 2 (N + 2) + 2)
        ≤ C_exp * r * ((4 * q + 2) * k) := Nat.mul_le_mul_left _ hlin
      _ = C_exp * (4 * q + 2) * r * k := by ring
  have hlog_m_le : Real.log (m : ℝ) ≤
      (C_exp : ℝ) * (4 * (q : ℝ) + 2) * (r : ℝ) * ((k : ℝ) * Real.log 2) := by
    have hmR : (m : ℝ) ≤ ((2 ^ expOfLen C_exp q N : ℕ) : ℝ) := by exact_mod_cast hm_hi
    have h1 := Real.log_le_log hm_pos hmR
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have heR : (expOfLen C_exp q N : ℝ) ≤ (C_exp : ℝ) * (4 * (q : ℝ) + 2) * (r : ℝ) * (k : ℝ) := by
      exact_mod_cast hexp_le
    calc Real.log (m : ℝ) ≤ (expOfLen C_exp q N : ℝ) * Real.log 2 := h1
      _ ≤ ((C_exp : ℝ) * (4 * (q : ℝ) + 2) * (r : ℝ) * (k : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right heR hlog2_pos.le
      _ = (C_exp : ℝ) * (4 * (q : ℝ) + 2) * (r : ℝ) * ((k : ℝ) * Real.log 2) := by ring
  -- Combine into `Real.log m / Real.log (Real.log m) ≤ C' * r`.
  have hquot_le : Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) ≤ C' * (r : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hden_pos : (0 : ℝ) < ((k : ℝ) / 2) * Real.log 2 := by positivity
    calc Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))
        ≤ Real.log (m : ℝ) / (((k : ℝ) / 2) * Real.log 2) :=
          div_le_div_of_nonneg_left hlog_m_pos.le hden_pos hloglog_ge
      _ ≤ ((C_exp : ℝ) * (4 * (q : ℝ) + 2) * (r : ℝ) * ((k : ℝ) * Real.log 2)) /
            (((k : ℝ) / 2) * Real.log 2) :=
          div_le_div_of_nonneg_right hlog_m_le hden_pos.le
      _ = C' * (r : ℝ) := by
          dsimp only [C']
          field_simp [hk_pos.ne', hlog2_pos.ne']
  have hquot_nonneg : 0 ≤ Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) :=
    div_nonneg hlog_m_pos.le hloglog_pos.le
  have hnorm := hM₀ m hm_ge_M0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hquot_nonneg] at hnorm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  calc |ρ m| ≤ (1 / (2 * C')) * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := hnorm
    _ ≤ (1 / (2 * C')) * (C' * (r : ℝ)) := mul_le_mul_of_nonneg_left hquot_le (by positivity)
    _ = (r : ℝ) / 2 := by field_simp [hC'_pos.ne']
    _ < (r : ℝ) := by linarith

/-- Subexponential time dominance: for any `δ > 0`, choosing `q = ⌈2 / δ⌉ + 2` gives
`C_t * 2 ^ (D_t * expOfLen C_exp q n) ≤ 2 ^ ⌈n ^ δ⌉` eventually as `n → ∞`. -/
private theorem eventually_subexp_bound {δ : ℝ} (hδ : 0 < δ) (C_exp C_t D_t : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C_t * 2 ^ (D_t * expOfLen C_exp (Nat.ceil (2 / δ) + 2) n) ≤
        2 ^ Nat.ceil ((n : ℝ) ^ δ) := by
  set q : ℕ := Nat.ceil (2 / δ) + 2
  have hq_ge2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hinv_lt : (1 : ℝ) / (q : ℝ) < δ / 2 := by
    have hceil : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have hq_gt : 2 / δ < (q : ℝ) := by
      have : (Nat.ceil (2 / δ) : ℝ) + 2 = (q : ℝ) := by exact_mod_cast rfl
      linarith
    rw [div_lt_div_iff₀ hq_pos (by norm_num)]
    have h1 := (div_lt_iff₀ hδ).mp hq_gt
    linarith
  set ε : ℝ := δ / 4
  have hε_pos : 0 < ε := by positivity
  -- `Real.log (n + 2) =o (n + 2)^ε` and `K * (n + 2)^(1/q + ε) ≤ n^δ` eventually.
  have hlog_ev : ∀ᶠ n : ℕ in atTop, Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ ε := by
    have h0 := (isLittleO_log_rpow_atTop hε_pos).bound (by norm_num : (0 : ℝ) < 1)
    rw [Filter.eventually_atTop] at h0 ⊢
    obtain ⟨B, hB⟩ := h0
    refine ⟨Nat.ceil (max B 1), fun n hn => ?_⟩
    have hx_ge_B : B ≤ ((n + 2 : ℕ) : ℝ) := by
      have h1 : B ≤ (Nat.ceil (max B 1) : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      have h2 : (Nat.ceil (max B 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    have hx_ge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h := hB ((n + 2 : ℕ) : ℝ) hx_ge_B
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx_ge1),
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at h
    exact h
  let K : ℝ := ((C_t + 1 : ℕ) : ℝ) +
    ((D_t * C_exp : ℕ) : ℝ) * (2 / Real.log 2 + 2) * (2 : ℝ) ^ (1 / (q : ℝ) + ε)
  have hK_pos : 0 < K := by
    have hlog2 : 0 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    dsimp only [K]
    positivity
  have hexp_gap : 0 < δ - (1 / (q : ℝ) + ε) := by dsimp only [ε]; linarith
  have hpow_ev : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ K ≤ (n : ℝ) ^ (δ - (1 / (q : ℝ) + ε)) := by
    have ht := (tendsto_rpow_atTop hexp_gap).eventually_ge_atTop K
    rw [Filter.eventually_atTop] at ht ⊢
    obtain ⟨B, hB⟩ := ht
    refine ⟨max 2 (Nat.ceil B), fun n hn => ⟨(le_max_left _ _).trans hn, ?_⟩⟩
    exact hB (n : ℝ) ((Nat.le_ceil B).trans (by exact_mod_cast (le_max_right _ _).trans hn))
  filter_upwards [hlog_ev, hpow_ev] with n hlog_le ⟨hn2, hK_le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  -- Bound `2 ^ (Nat.log 2 (n + 2) / q) ≤ (n + 2) ^ (1 / q)`.
  have hr_rpow : ((2 ^ (Nat.log 2 (n + 2) / q) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / (q : ℝ)) := by
    have hpow_q : ((2 ^ (Nat.log 2 (n + 2) / q) : ℕ) : ℝ) ^ (q : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat : (2 ^ (Nat.log 2 (n + 2) / q)) ^ q ≤ n + 2 := by
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)).trans
          (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast hnat
    have h1 := Real.rpow_le_rpow (by positivity) hpow_q (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h1
  -- Bound `Nat.log 2 (n + 2) ≤ Real.log (n + 2) / Real.log 2`.
  have hlog_nat : (Nat.log 2 (n + 2) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hnat : ((2 ^ Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 := Real.log_le_log (by positivity) hnat
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  -- Bound `C_t + D_t * expOfLen C_exp q n ≤ (n : ℝ) ^ δ`.
  have h1_le_eps : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ ε :=
    Real.one_le_rpow (by push_cast; linarith) hε_pos.le
  have hfac_le : (2 * (Nat.log 2 (n + 2) : ℝ) + 2) ≤
      (2 / Real.log 2 + 2) * ((n + 2 : ℕ) : ℝ) ^ ε := by
    have hstep1 : 2 * (Nat.log 2 (n + 2) : ℝ) ≤ (2 / Real.log 2) * ((n + 2 : ℕ) : ℝ) ^ ε := by
      calc 2 * (Nat.log 2 (n + 2) : ℝ)
          ≤ 2 * (Real.log ((n + 2 : ℕ) : ℝ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_nat (by norm_num)
        _ = (2 / Real.log 2) * Real.log ((n + 2 : ℕ) : ℝ) := by ring
        _ ≤ (2 / Real.log 2) * ((n + 2 : ℕ) : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith
  have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : n + 2 ≤ 2 * n := by omega
    exact_mod_cast this
  have hn2_rpow : ((n + 2 : ℕ) : ℝ) ^ (1 / (q : ℝ) + ε) ≤
      (2 : ℝ) ^ (1 / (q : ℝ) + ε) * (n : ℝ) ^ (1 / (q : ℝ) + ε) := by
    calc ((n + 2 : ℕ) : ℝ) ^ (1 / (q : ℝ) + ε)
        ≤ (2 * (n : ℝ)) ^ (1 / (q : ℝ) + ε) :=
          Real.rpow_le_rpow (by positivity) hn2_le (by positivity)
      _ = (2 : ℝ) ^ (1 / (q : ℝ) + ε) * (n : ℝ) ^ (1 / (q : ℝ) + ε) :=
          Real.mul_rpow (by positivity) hn_pos.le
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (q : ℝ) + ε) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  have hexp_real : ((C_t + D_t * expOfLen C_exp q n : ℕ) : ℝ) ≤ (n : ℝ) ^ δ := by
    have hterm : ((D_t * expOfLen C_exp q n : ℕ) : ℝ) ≤
        ((D_t * C_exp : ℕ) : ℝ) * (2 / Real.log 2 + 2) * (2 : ℝ) ^ (1 / (q : ℝ) + ε) *
          (n : ℝ) ^ (1 / (q : ℝ) + ε) := by
      unfold expOfLen
      push_cast
      calc (D_t : ℝ) * ((C_exp : ℝ) * (2 : ℝ) ^ (Nat.log 2 (n + 2) / q) *
              (2 * (Nat.log 2 (n + 2) : ℝ) + 2))
          = ((D_t : ℝ) * (C_exp : ℝ)) *
              (((2 ^ (Nat.log 2 (n + 2) / q) : ℕ) : ℝ) * (2 * (Nat.log 2 (n + 2) : ℝ) + 2)) := by
              push_cast; ring
        _ ≤ ((D_t : ℝ) * (C_exp : ℝ)) *
              (((n + 2 : ℕ) : ℝ) ^ (1 / (q : ℝ)) *
                ((2 / Real.log 2 + 2) * ((n + 2 : ℕ) : ℝ) ^ ε)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hr_rpow hfac_le (by positivity) (by positivity)
        _ = ((D_t : ℝ) * (C_exp : ℝ)) * (2 / Real.log 2 + 2) *
              (((n + 2 : ℕ) : ℝ) ^ (1 / (q : ℝ)) * ((n + 2 : ℕ) : ℝ) ^ ε) := by ring
        _ = ((D_t : ℝ) * (C_exp : ℝ)) * (2 / Real.log 2 + 2) *
              ((n + 2 : ℕ) : ℝ) ^ (1 / (q : ℝ) + ε) := by
              rw [← Real.rpow_add (by positivity)]
        _ ≤ ((D_t : ℝ) * (C_exp : ℝ)) * (2 / Real.log 2 + 2) *
              ((2 : ℝ) ^ (1 / (q : ℝ) + ε) * (n : ℝ) ^ (1 / (q : ℝ) + ε)) :=
              mul_le_mul_of_nonneg_left hn2_rpow (by positivity)
        _ = (D_t : ℝ) * (C_exp : ℝ) * (2 / Real.log 2 + 2) * (2 : ℝ) ^ (1 / (q : ℝ) + ε) *
              (n : ℝ) ^ (1 / (q : ℝ) + ε) := by ring
    have hCt_le : (C_t : ℝ) ≤ ((C_t + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 / (q : ℝ) + ε) := by
      have h1 : (C_t : ℝ) ≤ ((C_t + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc (C_t : ℝ) ≤ ((C_t + 1 : ℕ) : ℝ) * 1 := by linarith
        _ ≤ ((C_t + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 / (q : ℝ) + ε) :=
            mul_le_mul_of_nonneg_left h1_le_n (by positivity)
    calc ((C_t + D_t * expOfLen C_exp q n : ℕ) : ℝ)
        = (C_t : ℝ) + ((D_t * expOfLen C_exp q n : ℕ) : ℝ) := by push_cast; ring
      _ ≤ K * (n : ℝ) ^ (1 / (q : ℝ) + ε) := by dsimp only [K]; linarith
      _ ≤ (n : ℝ) ^ (δ - (1 / (q : ℝ) + ε)) * (n : ℝ) ^ (1 / (q : ℝ) + ε) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (n : ℝ) ^ ((δ - (1 / (q : ℝ) + ε)) + (1 / (q : ℝ) + ε)) :=
          (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ δ := by ring_nf
  have hexp_nat : C_t + D_t * expOfLen C_exp q n ≤ Nat.ceil ((n : ℝ) ^ δ) := by
    exact_mod_cast hexp_real.trans (Nat.le_ceil _)
  calc C_t * 2 ^ (D_t * expOfLen C_exp q n)
      ≤ 2 ^ C_t * 2 ^ (D_t * expOfLen C_exp q n) :=
        Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (C_t + D_t * expOfLen C_exp q n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Nat.ceil ((n : ℝ) ^ δ) := Nat.pow_le_pow_right (by norm_num) hexp_nat

/-- Lifting `SAT ∈ ⋂_{δ > 0} DTIME(2^{⌈n^δ⌉})` to all of `NP` via Cook–Levin (`SAT_npHard`). -/
private theorem np_subset_subexp_dtime_of_sat
    (hSAT : ∀ δ' : ℝ, 0 < δ' → SAT ∈ DTIME encCNF (fun n => 2 ^ Nat.ceil ((n : ℝ) ^ δ'))) :
    ∀ (α : Type) (enc : α ↪ List Bool) (L : Set α), L ∈ NP enc →
      ∀ δ : ℝ, 0 < δ → L ∈ DTIME enc (fun n => 2 ^ Nat.ceil ((n : ℝ) ^ δ)) := by
  intro α enc L hL δ hδ
  obtain ⟨g, hg_poly, hred⟩ := CookLevin.SAT_npHard enc L hL
  obtain ⟨d_g, _, hdg⟩ := hg_poly.exists_degree
  have hg_O := hdg.inO
  obtain ⟨c_g, hc_g⟩ := hg_O.length_le_time
  set δ' : ℝ := δ / (2 * ((d_g : ℝ) + 1))
  have hδ'_pos : 0 < δ' := by positivity
  have hB : SAT ∈ DTIME encCNF (fun m => 2 ^ Nat.ceil ((m : ℝ) ^ δ')) := hSAT δ' hδ'_pos
  let t₁ : ℕ → ℕ := fun n =>
    (n + 1) ^ d_g + 2 ^ Nat.ceil (((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ')
  have hL_eq : L = g ⁻¹' SAT := Set.ext hred
  have hL_t1 : L ∈ DTIME enc t₁ := by
    rw [hL_eq]
    refine preimage_mem_DTIME (C := 1) hB hg_O fun a => ?_
    have hlen : (encCNF (g a)).length ≤ c_g * (((enc a).length + 1) ^ d_g + 1) := hc_g a
    have hpow_le : (((encCNF (g a)).length : ℝ) ^ δ') ≤
        (((c_g * (((enc a).length + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ') :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlen) hδ'_pos.le
    have hceil_le : Nat.ceil (((encCNF (g a)).length : ℝ) ^ δ') ≤
        Nat.ceil (((c_g * (((enc a).length + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ') :=
      Nat.ceil_le.mpr (hpow_le.trans (Nat.le_ceil _))
    have h2_le := Nat.pow_le_pow_right (by norm_num : 0 < 2) hceil_le
    dsimp only [t₁]
    omega
  refine DTIME_mono_of_eventually_le ?_ hL_t1
  -- Show `t₁ n ≤ 2 ^ Nat.ceil (n ^ δ)` eventually.
  have hdeg_lt : (d_g : ℝ) * δ' < δ / 2 := by
    dsimp only [δ']
    have hpos : (0 : ℝ) < (d_g : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hgap1 : 0 < δ / 2 := by positivity
  let K1 : ℝ := ((c_g + 1 : ℕ) : ℝ) ^ δ' * (2 : ℝ) ^ ((d_g : ℝ) * δ' + δ') + 2
  have hpow1_ev : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ K1 ≤ (n : ℝ) ^ (δ / 2) / 2 := by
    have ht := (tendsto_rpow_atTop hgap1).eventually_ge_atTop (2 * K1)
    rw [Filter.eventually_atTop] at ht ⊢
    obtain ⟨B, hB⟩ := ht
    refine ⟨max 2 (Nat.ceil B), fun n hn => ⟨(le_max_left _ _).trans hn, ?_⟩⟩
    have h := hB (n : ℝ) ((Nat.le_ceil B).trans (by exact_mod_cast (le_max_right _ _).trans hn))
    linarith
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      ((d_g : ℝ) * (Real.log (2 * (n : ℝ)) / Real.log 2) + 2) ≤ (n : ℝ) ^ δ / 2 := by
    have h0 := (isLittleO_log_rpow_atTop hδ).bound
      (show (0 : ℝ) < Real.log 2 / (4 * ((d_g : ℝ) + 1) * (2 : ℝ) ^ δ) by
        have := Real.log_two_gt_d9; positivity)
    have ht := (tendsto_rpow_atTop hδ).eventually_ge_atTop 8
    rw [Filter.eventually_atTop] at h0 ht ⊢
    obtain ⟨B1, hB1⟩ := h0
    obtain ⟨B2, hB2⟩ := ht
    refine ⟨max 2 (max (Nat.ceil B1) (Nat.ceil B2)), fun n hn => ?_⟩
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hlog2_pos : 0 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hn_ge_B1 : B1 ≤ 2 * (n : ℝ) := by
      have h1 : B1 ≤ (Nat.ceil B1 : ℝ) := Nat.le_ceil B1
      have h2 : (Nat.ceil B1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      linarith
    have hn_ge_B2 : B2 ≤ (n : ℝ) :=
      (Nat.le_ceil B2).trans (by
        exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have h8 := hB2 (n : ℝ) hn_ge_B2
    have hlog := hB1 (2 * (n : ℝ)) hn_ge_B1
    have h2n_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h2n_ge1),
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.mul_rpow (by positivity) (by positivity)] at hlog
    have hdiv_log : (d_g : ℝ) * (Real.log (2 * (n : ℝ)) / Real.log 2) ≤ (n : ℝ) ^ δ / 4 := by
      have hdg_le : (d_g : ℝ) ≤ (d_g : ℝ) + 1 := by linarith
      calc (d_g : ℝ) * (Real.log (2 * (n : ℝ)) / Real.log 2)
          ≤ ((d_g : ℝ) + 1) * (Real.log (2 * (n : ℝ)) / Real.log 2) :=
            mul_le_mul_of_nonneg_right hdg_le (div_nonneg (Real.log_nonneg h2n_ge1) hlog2_pos.le)
        _ ≤ ((d_g : ℝ) + 1) *
              ((Real.log 2 / (4 * ((d_g : ℝ) + 1) * (2 : ℝ) ^ δ) *
                ((2 : ℝ) ^ δ * (n : ℝ) ^ δ)) / Real.log 2) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hlog2_pos.le)
              (by positivity)
        _ = (n : ℝ) ^ δ / 4 := by
            have h2d : (2 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
            have hd1 : (d_g : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hlog2_pos.ne', h2d, hd1]
    linarith
  filter_upwards [hpow1_ev, hlog_ev] with n ⟨hn2, hK1⟩ hlog_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hceil_ge2 : 2 ≤ Nat.ceil ((n : ℝ) ^ δ) := by
    have h2 : ((2 : ℕ) : ℝ) ≤ (n : ℝ) ^ δ := by
      have hlog2 : 0 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have h0 : 0 ≤ (d_g : ℝ) * (Real.log (2 * (n : ℝ)) / Real.log 2) :=
        mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)
      norm_num; linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  -- First term: `(n + 1) ^ d_g ≤ 2 ^ (Nat.ceil (n ^ δ) - 1)`.
  have hterm1 : (n + 1) ^ d_g ≤ 2 ^ (Nat.ceil ((n : ℝ) ^ δ) - 1) := by
    have hlog2_pos : 0 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have h1 : (((n + 1) ^ d_g : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Nat.ceil ((n : ℝ) ^ δ) - 1 : ℕ) : ℝ) := by
      calc (((n + 1) ^ d_g : ℕ) : ℝ)
          = ((n + 1 : ℕ) : ℝ) ^ d_g := by push_cast; rfl
        _ ≤ (2 * (n : ℝ)) ^ d_g := pow_le_pow_left₀ (by positivity) hn1_le d_g
        _ = Real.exp ((d_g : ℝ) * Real.log (2 * (n : ℝ))) := by
            rw [mul_comm (d_g : ℝ), Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
        _ = (2 : ℝ) ^ ((d_g : ℝ) * (Real.log (2 * (n : ℝ)) / Real.log 2)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; field_simp [hlog2_pos.ne']
        _ ≤ (2 : ℝ) ^ ((Nat.ceil ((n : ℝ) ^ δ) - 1 : ℕ) : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hceil_ge : (n : ℝ) ^ δ ≤ (Nat.ceil ((n : ℝ) ^ δ) : ℝ) := Nat.le_ceil _
            have hsub : ((Nat.ceil ((n : ℝ) ^ δ) - 1 : ℕ) : ℝ) =
                (Nat.ceil ((n : ℝ) ^ δ) : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil ((n : ℝ) ^ δ)), Nat.cast_one]
            rw [hsub]
            have hhalf : 0 ≤ (n : ℝ) ^ δ / 2 := by positivity
            linarith
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  -- Second term: `Nat.ceil ((c_g * ((n + 1) ^ d_g + 1)) ^ δ') ≤ Nat.ceil (n ^ δ) - 1`.
  have hterm2_exp : Nat.ceil (((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ') ≤
      Nat.ceil ((n : ℝ) ^ δ) - 1 := by
    have hbase : ((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ≤
        ((c_g + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d_g + 1) * (n : ℝ) ^ d_g := by
      have h1 : (n + 1) ^ d_g + 1 ≤ 2 * (2 * n) ^ d_g := by
        have hle : (n + 1) ^ d_g ≤ (2 * n) ^ d_g := Nat.pow_le_pow_left (by omega) d_g
        have hpos : 1 ≤ (2 * n) ^ d_g := Nat.one_le_pow _ _ (by omega)
        omega
      have h2 : c_g * ((n + 1) ^ d_g + 1) ≤ (c_g + 1) * (2 ^ (d_g + 1) * n ^ d_g) := by
        have hmul : 2 * (2 * n) ^ d_g = 2 ^ (d_g + 1) * n ^ d_g := by
          rw [Nat.mul_pow, pow_succ', mul_assoc]
        calc c_g * ((n + 1) ^ d_g + 1) ≤ c_g * (2 * (2 * n) ^ d_g) :=
              Nat.mul_le_mul_left _ h1
          _ = c_g * (2 ^ (d_g + 1) * n ^ d_g) := by rw [hmul]
          _ ≤ (c_g + 1) * (2 ^ (d_g + 1) * n ^ d_g) := Nat.mul_le_mul_right _ (by omega)
      have h2R : ((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ≤
          (((c_g + 1) * (2 ^ (d_g + 1) * n ^ d_g) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h2R ⊢
      linarith
    have hrpow_le : (((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ') ≤
        (K1 - 2) * (n : ℝ) ^ (δ / 2) := by
      calc (((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ')
          ≤ (((c_g + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d_g + 1) * (n : ℝ) ^ d_g) ^ δ' :=
            Real.rpow_le_rpow (by positivity) hbase hδ'_pos.le
        _ = ((c_g + 1 : ℕ) : ℝ) ^ δ' * ((2 : ℝ) ^ (d_g + 1)) ^ δ' * ((n : ℝ) ^ d_g) ^ δ' := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = ((c_g + 1 : ℕ) : ℝ) ^ δ' * (2 : ℝ) ^ ((d_g : ℝ) * δ' + δ') *
              (n : ℝ) ^ ((d_g : ℝ) * δ') := by
            rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn_pos.le]
            push_cast; ring_nf
        _ ≤ ((c_g + 1 : ℕ) : ℝ) ^ δ' * (2 : ℝ) ^ ((d_g : ℝ) * δ' + δ') *
              (n : ℝ) ^ (δ / 2) := by
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le h1_le_n hdeg_lt.le) (by positivity)
        _ = (K1 - 2) * (n : ℝ) ^ (δ / 2) := by dsimp only [K1]; ring
    have hstep : (((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ') + 2 ≤ (n : ℝ) ^ δ := by
      have hhalf_sq : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ δ := by
        rw [← Real.rpow_add hn_pos]; ring_nf
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := Real.one_le_rpow h1_le_n hgap1.le
      have hK_prod : K1 * (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ δ / 2 := by
        calc K1 * (n : ℝ) ^ (δ / 2)
            ≤ ((n : ℝ) ^ (δ / 2) / 2) * (n : ℝ) ^ (δ / 2) :=
              mul_le_mul_of_nonneg_right hK1 (by positivity)
          _ = ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2)) / 2 := by ring
          _ = (n : ℝ) ^ δ / 2 := by rw [hhalf_sq]
      have h0 : 0 ≤ (n : ℝ) ^ δ / 2 := by positivity
      have h2_le : 2 ≤ 2 * (n : ℝ) ^ (δ / 2) := by linarith
      nlinarith
    have hceil_lt : (Nat.ceil (((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ') : ℝ) <
        (n : ℝ) ^ δ - 1 := by
      have hlt1 := Nat.ceil_lt_add_one (by positivity :
        (0 : ℝ) ≤ ((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ')
      linarith
    have hceil_le : Nat.ceil (((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ') + 1 ≤
        Nat.ceil ((n : ℝ) ^ δ) := by
      have hnc := Nat.le_ceil ((n : ℝ) ^ δ)
      have hlt2 : (Nat.ceil (((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ') : ℝ) + 1 ≤
          (Nat.ceil ((n : ℝ) ^ δ) : ℝ) := by linarith
      exact_mod_cast hlt2
    omega
  have hterm2 : 2 ^ Nat.ceil (((c_g * ((n + 1) ^ d_g + 1) : ℕ) : ℝ) ^ δ') ≤
      2 ^ (Nat.ceil ((n : ℝ) ^ δ) - 1) :=
    Nat.pow_le_pow_right (by norm_num) hterm2_exp
  dsimp only [t₁]
  have hsplit : 2 ^ (Nat.ceil ((n : ℝ) ^ δ) - 1) + 2 ^ (Nat.ceil ((n : ℝ) ^ δ) - 1) =
      2 ^ Nat.ceil ((n : ℝ) ^ δ) := by
    have hk : Nat.ceil ((n : ℝ) ^ δ) = (Nat.ceil ((n : ℝ) ^ δ) - 1) + 1 := by omega
    conv_rhs => rw [hk, pow_succ, Nat.mul_two]
  omega

/-- Helper: `2 ^ r ≤ hcNumE (baseGameDataOfCNF φ) r` for all `φ : CNF ℕ` and `r ≥ 2`. -/
private theorem two_pow_le_hcNumE (φ : CNF ℕ) {r : ℕ} (hr : 2 ≤ r) :
    2 ^ r ≤ hcNumE (baseGameDataOfCNF φ) r := by
  rw [hcNumE_eq]
  have hm : 2 ≤ (baseGameDataOfCNF φ).edges.length := by
    rw [(baseGameDataOfCNF_spec φ).2.2.1]
    exact two_le_baseGameOfCNF_m φ
  have hr_le_L : r ≤ hadamardLen hadamardBlockMult r := by
    rw [hadamardLen_eq_mul]
    have h1 := hadamardBlockMult_pos
    have h2 := r_lt_two_pow_hadamardBits r
    nlinarith
  exact (Nat.pow_le_pow_right (by norm_num) hr_le_L).trans (Nat.pow_le_pow_left hm _)

/-- Helper: `2 ^ r ≤ hcNumU (baseGameDataOfCNF φ) r` for all `φ : CNF ℕ` and `r ≥ 2`. -/
private theorem two_pow_le_hcNumU (φ : CNF ℕ) {r : ℕ} (hr : 2 ≤ r) :
    2 ^ r ≤ hcNumU (baseGameDataOfCNF φ) r := by
  rw [hcNumU_eq]
  have hZ : 1 ≤ hcNumZ r := Nat.one_le_pow _ _ (hcPrime_spec r).1.pos
  calc 2 ^ r ≤ hcNumE (baseGameDataOfCNF φ) r := two_pow_le_hcNumE φ hr
    _ = hcNumE (baseGameDataOfCNF φ) r * 1 := (Nat.mul_one _).symm
    _ ≤ hcNumE (baseGameDataOfCNF φ) r * hcNumZ r := Nat.mul_le_mul_left _ hZ

/-- Helper: for `C_exp ≥ 1`, `q : ℕ`, and `r = rParam q φ ≥ 2`, `budgetParam C_exp q φ` covers
both `hcNumU` and `hcNumX`. -/
private theorem budgetParam_covers {C_exp q : ℕ}
    (hspec : ∀ (φ : CNF ℕ) {r : ℕ}, 2 ≤ r →
      hcNumU (baseGameDataOfCNF φ) r ≤
        2 ^ (C_exp * r * (Nat.log 2 ((encCNF φ).length + 2) + Nat.log 2 (r + 2) + 1)) ∧
      hcNumX (baseGameDataOfCNF φ) r ≤
        2 ^ (C_exp * r * (Nat.log 2 ((encCNF φ).length + 2) + Nat.log 2 (r + 2) + 1)))
    (φ : CNF ℕ) (hr : 2 ≤ rParam q φ) :
    hcNumU (baseGameDataOfCNF φ) (rParam q φ) ≤ budgetParam C_exp q φ ∧
    hcNumX (baseGameDataOfCNF φ) (rParam q φ) ≤ budgetParam C_exp q φ := by
  obtain ⟨hU, hX⟩ := hspec φ hr
  have hr_le := rParam_le_add_two q φ
  have hlog_r : Nat.log 2 (rParam q φ + 2) ≤ Nat.log 2 ((encCNF φ).length + 2) + 1 := by
    have h1 : rParam q φ + 2 ≤ ((encCNF φ).length + 2) * 2 := by omega
    have h2 : Nat.log 2 (rParam q φ + 2) ≤ Nat.log 2 (((encCNF φ).length + 2) * 2) :=
      Nat.log_mono_right h1
    rw [Nat.log_mul_base (by norm_num) (by omega)] at h2
    exact h2
  have hexp_le : C_exp * rParam q φ *
      (Nat.log 2 ((encCNF φ).length + 2) + Nat.log 2 (rParam q φ + 2) + 1) ≤
      expParam C_exp q φ := by
    unfold expParam
    exact Nat.mul_le_mul_left _ (by omega)
  have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp_le
  exact ⟨hU.trans hpow, hX.trans hpow⟩

/-- Helper: `ρ m * opt ≤ |ρ m|` whenever `0 ≤ opt ≤ 1`. -/
private theorem mul_opt_le_abs {x opt : ℝ} (h0 : 0 ≤ opt) (h1 : opt ≤ 1) : x * opt ≤ |x| := by
  rcases le_or_gt 0 x with hx | hx
  · calc x * opt ≤ x * 1 := mul_le_mul_of_nonneg_left h1 hx
      _ = x := mul_one x
      _ ≤ |x| := le_abs_self x
  · calc x * opt ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le h0
      _ ≤ |x| := abs_nonneg x

/-! ### Section 3: Main Inapproximability Theorems (Theorems 11 & 14 and MCSP Corollary) -/

/-- Shared subexponential hardness driver: given any polytime instance decider
`decInst ((φ, r), B)` that agrees with `φ.Satisfiable` whenever `37 ≤ r`, `B` covers `hcNumU` and
`hcNumX`, and `|ρ m| < r` holds on `[2 ^ r, B]`, conclude `NP ⊆ ⋂_{δ > 0} DTIME(2^{⌈n^δ⌉})`. -/
private theorem subexp_hardness_of_gap_decider {ρ : ℕ → ℝ}
    (hρ : ρ =o[atTop] fun m : ℕ => Real.log m / Real.log (Real.log m))
    (decInst : (CNF ℕ × ℕ) × ℕ → Bool)
    (hdec_poly : ComputableInPolyTime decInst (encPair (encPair encCNF encUnary) encUnary) encBool)
    (hdec_sound : ∀ (φ : CNF ℕ) {r B : ℕ}, 37 ≤ r →
      hcNumU (baseGameDataOfCNF φ) r ≤ B → hcNumX (baseGameDataOfCNF φ) r ≤ B →
      (∀ m : ℕ, 2 ^ r ≤ m → m ≤ B → |ρ m| < (r : ℝ)) →
      (decInst ((φ, r), B) = true ↔ φ.Satisfiable)) :
    ∀ (α : Type) (enc : α ↪ List Bool) (L : Set α), L ∈ NP enc →
      ∀ δ : ℝ, 0 < δ → L ∈ DTIME enc (fun n => 2 ^ Nat.ceil ((n : ℝ) ^ δ)) := by
  obtain ⟨C_exp, hC_exp, hC_spec⟩ := exists_budget_exponent_const
  apply np_subset_subexp_dtime_of_sat
  intro δ hδ
  set q : ℕ := Nat.ceil (2 / δ) + 2
  have hq : 1 ≤ q := by omega
  obtain ⟨N₀, hN₀⟩ := exists_cutoff_of_isLittleO_log_div_log_log hρ hC_exp hq
  have hdec_spec : ∀ φ : CNF ℕ, N₀ ≤ (encCNF φ).length →
      (decInst ((φ, rParam q φ), budgetParam C_exp q φ) = true ↔ φ.Satisfiable) := by
    intro φ hN
    obtain ⟨hr37, hgap⟩ := hN₀ (encCNF φ).length hN
    change 37 ≤ rParam q φ at hr37
    obtain ⟨hBU, hBX⟩ := budgetParam_covers (q := q) hC_spec φ (by omega)
    exact hdec_sound φ hr37 hBU hBX fun m hm_lo hm_hi =>
      hgap m hm_lo (by rwa [expOfLen_eq])
  obtain ⟨C_t, D_t, hDT⟩ := sat_mem_dtime_of_inst_decider hC_exp decInst hdec_poly hdec_spec
  exact DTIME_mono_of_eventually_le (eventually_subexp_bound hδ C_exp C_t D_t) hDT

/-- Shared soundness helper for Robust `k`-Median builders (both uniform and line metrics). -/
private theorem median_decider_sound {ρ : ℕ → ℝ}
    (A : RobustKMedianInst → List ℕ)
    (I : RobustKMedianInst) {r B : ℕ} {φ : CNF ℕ}
    (hvalid : I.IsValidMetric)
    (hF_feas : I.Feasible (A I))
    (hF_cost : (I.objRat (A I) : ℝ) ≤ ρ I.clientSets.length * I.opt)
    (hmlen : I.clientSets.length = hcNumU (baseGameDataOfCNF φ) r)
    (hint : ∀ u v : ℕ, ∃ d : ℕ, I.distAt u v = (d : ℚ))
    (hyes : φ.Satisfiable → I.opt ≤ 1)
    (hno : ¬ φ.Satisfiable → 37 ≤ r → (r : ℝ) ≤ I.opt)
    (hr37 : 37 ≤ r) (hBU : hcNumU (baseGameDataOfCNF φ) r ≤ B)
    (hgap : ∀ m : ℕ, 2 ^ r ≤ m → m ≤ B → |ρ m| < (r : ℝ)) :
    decide (I.objNat (A I) < r) = true ↔ φ.Satisfiable := by
  have hF_ne : A I ≠ [] := by
    intro hnil
    have hlen := hF_feas.length_eq
    rw [hnil, List.length_nil] at hlen
    have hk := hvalid.k_pos
    omega
  have hcast := RobustKMedianInst.objNat_cast_eq_objRat hint hF_ne
  have hm_lo : 2 ^ r ≤ I.clientSets.length := by
    rw [hmlen]; exact two_pow_le_hcNumU φ (by omega)
  have hm_hi : I.clientSets.length ≤ B := by rw [hmlen]; exact hBU
  have hρ_lt : |ρ I.clientSets.length| < (r : ℝ) := hgap I.clientSets.length hm_lo hm_hi
  have hopt_nonneg : (0 : ℝ) ≤ I.opt := by
    obtain ⟨Fopt, -, hFopt⟩ := RobustKMedianInst.exists_opt hvalid
    rw [← hFopt, RobustKMedianInst.objRat_eq_foldl]
    exact_mod_cast (RobustKMedianInst.le_foldl_max_rat _ 0).1
  rw [decide_eq_true_eq]
  constructor
  · intro hlt
    by_contra hunsat
    have hge := hno hunsat hr37
    have hopt_le : I.opt ≤ (I.objRat (A I) : ℝ) := RobustKMedianInst.opt_le hvalid hF_feas
    have hobjR : (I.objRat (A I) : ℝ) = (I.objNat (A I) : ℝ) := by exact_mod_cast hcast.symm
    have hltR : (I.objNat (A I) : ℝ) < (r : ℝ) := by exact_mod_cast hlt
    linarith
  · intro hsat
    have h1 := hyes hsat
    have hobjR : (I.objRat (A I) : ℝ) = (I.objNat (A I) : ℝ) := by exact_mod_cast hcast.symm
    have hltR : (I.objNat (A I) : ℝ) < (r : ℝ) :=
      lt_of_le_of_lt (hobjR ▸ hF_cost.trans (mul_opt_le_abs hopt_nonneg h1)) hρ_lt
    exact_mod_cast hltR

/-- **Theorem 11 (`th:hard:uniform`)**: Robust `k`-Median on **uniform metrics** is
`Ω(log m / log log m)` hard to approximate (where `m = |S|` is the number of client sets), unless
`NP ⊆ ⋂_{δ > 0} DTIME(2^{⌈n^δ⌉})`. -/
theorem theorem11_hardness_uniform {ρ : ℕ → ℝ}
    (hρ : ρ =o[atTop] fun m : ℕ => Real.log m / Real.log (Real.log m))
    (A : RobustKMedianInst → List ℕ)
    (hA_poly : ComputableInPolyTime A encRobustKMedianInst (encList encNat))
    (hA_approx : minRobustKMedianUniform.IsApprox (fun I => ρ I.clientSets.length) A) :
    ∀ (α : Type) (enc : α ↪ List Bool) (L : Set α), L ∈ NP enc →
      ∀ δ : ℝ, 0 < δ → L ∈ DTIME enc (fun n => 2 ^ Nat.ceil ((n : ℝ) ^ δ)) := by
  refine subexp_hardness_of_gap_decider hρ
    (fun x => decide ((buildUniformMedianInst x).objNat (A (buildUniformMedianInst x)) < x.1.2))
    ?_ ?_
  · have hI := computableInPolyTime_buildUniformMedianInst
    have hobj := RobustKMedianInst.computableInPolyTime_objNat.comp (hI.prod (hA_poly.comp hI))
    have hr := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encCNF encUnary).comp
        (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary))
    exact ComputableInPolyTime.binary_lt' hobj hr
  · intro φ r B hr37 hBU hBX hgap
    obtain ⟨hU, hmlen, hint, hyes, hno⟩ := buildUniformMedianInst_spec φ (by omega) hBU hBX
    obtain ⟨hF_feas, hF_cost⟩ := hA_approx _ hU
    exact median_decider_sound A _ hU.valid hF_feas hF_cost hmlen hint hyes hno hr37 hBU hgap

/-- **MCSP Hardness Corollary**: Minimum Congestion Set Packing (`def:newproblem`) is
`Ω(log |U| / log log |U|)` hard to approximate, unless `NP ⊆ ⋂_{δ > 0} DTIME(2^{⌈n^δ⌉})`. -/
theorem corollary_hardness_mcsp {ρ : ℕ → ℝ}
    (hρ : ρ =o[atTop] fun m : ℕ => Real.log m / Real.log (Real.log m))
    (A : MCSPInst → List ℕ)
    (hA_poly : ComputableInPolyTime A encMCSPInst (encList encNat))
    (hA_approx : minMCSP.IsApprox (fun M => ρ M.univSize) A) :
    ∀ (α : Type) (enc : α ↪ List Bool) (L : Set α), L ∈ NP enc →
      ∀ δ : ℝ, 0 < δ → L ∈ DTIME enc (fun n => 2 ^ Nat.ceil ((n : ℝ) ^ δ)) := by
  refine subexp_hardness_of_gap_decider hρ
    (fun x => decide ((buildValidMCSPInst x).congestion (A (buildValidMCSPInst x)) < x.1.2))
    ?_ ?_
  · have hM := computableInPolyTime_buildValidMCSPInst
    have hcong := MCSPInst.computableInPolyTime_congestion.comp (hM.prod (hA_poly.comp hM))
    have hr := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encCNF encUnary).comp
        (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary))
    exact ComputableInPolyTime.binary_lt' hcong hr
  · intro φ r B hr37 hBU hBX hgap
    obtain ⟨hvalid, hm_ge_E, hm_le_U, hyes, hno⟩ := buildValidMCSPInst_spec φ (by omega) hBU hBX
    set M := buildValidMCSPInst ((φ, r), B)
    obtain ⟨hF_feas, hF_cost⟩ := hA_approx M hvalid
    have hm_lo : 2 ^ r ≤ M.univSize := (two_pow_le_hcNumE φ (by omega)).trans hm_ge_E
    have hρ_lt : |ρ M.univSize| < (r : ℝ) := hgap M.univSize hm_lo (hm_le_U.trans hBU)
    rw [decide_eq_true_eq]
    constructor
    · intro hlt
      by_contra hunsat
      have hge := hno hunsat hr37
      have hopt_le : M.opt ≤ M.congestion (A M) := M.opt_le hvalid.ht hF_feas
      change M.congestion (A M) < r at hlt
      omega
    · intro hsat
      have h1 : (M.opt : ℝ) ≤ 1 := by exact_mod_cast hyes hsat
      have hcost : (M.congestion (A M) : ℝ) ≤ ρ M.univSize * (M.opt : ℝ) := hF_cost
      have hltR : (M.congestion (A M) : ℝ) < (r : ℝ) :=
        lt_of_le_of_lt (hcost.trans (mul_opt_le_abs (Nat.cast_nonneg _) h1)) hρ_lt
      exact_mod_cast hltR

/-- **Theorem 14 (`th:hard:line`)**: Robust `k`-Median on **line metrics** is
`Ω(log m / log log m)` hard to approximate (where `m = |S|` is the number of client sets), unless
`NP ⊆ ⋂_{δ > 0} DTIME(2^{⌈n^δ⌉})`. -/
theorem theorem14_hardness_line {ρ : ℕ → ℝ}
    (hρ : ρ =o[atTop] fun m : ℕ => Real.log m / Real.log (Real.log m))
    (A : RobustKMedianInst → List ℕ)
    (hA_poly : ComputableInPolyTime A encRobustKMedianInst (encList encNat))
    (hA_approx : minRobustKMedianLine.IsApprox (fun I => ρ I.clientSets.length) A) :
    ∀ (α : Type) (enc : α ↪ List Bool) (L : Set α), L ∈ NP enc →
      ∀ δ : ℝ, 0 < δ → L ∈ DTIME enc (fun n => 2 ^ Nat.ceil ((n : ℝ) ^ δ)) := by
  refine subexp_hardness_of_gap_decider hρ
    (fun x => decide ((buildLineMedianInst x).objNat (A (buildLineMedianInst x)) < x.1.2))
    ?_ ?_
  · have hI := computableInPolyTime_buildLineMedianInst
    have hobj := RobustKMedianInst.computableInPolyTime_objNat.comp (hI.prod (hA_poly.comp hI))
    have hr := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encCNF encUnary).comp
        (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary))
    exact ComputableInPolyTime.binary_lt' hobj hr
  · intro φ r B hr37 hBU hBX hgap
    obtain ⟨hL, hmlen, hint, hyes, hno⟩ := buildLineMedianInst_spec φ (by omega) hBU hBX
    obtain ⟨hF_feas, hF_cost⟩ := hA_approx _ hL
    exact median_decider_sound A _ hL.valid hF_feas hF_cost hmlen hint hyes hno hr37 hBU hgap

/-! ### Section 4: Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate intended-domain witness for `MCSPInst.IsValid` and `minMCSP`:
`U = {0, 1, 2}`, three 2-element sets `[[0, 1], [1, 2], [0, 2]]`, `t = 2`, optimal value `2`. -/
theorem witness_mcspInst_nondegenerate :
    ∃ M : MCSPInst, 2 < M.univSize ∧ 1 < M.t ∧ M.IsValid ∧ M.opt = 2 := by
  let M : MCSPInst := ⟨3, [[0, 1], [1, 2], [0, 2]], 2⟩
  have hvalid : M.IsValid := by
    refine ⟨by decide, by decide, by decide, fun e he => ?_⟩
    interval_cases e
    · exact ⟨[0, 1], by decide, by decide⟩
    · exact ⟨[0, 1], by decide, by decide⟩
    · exact ⟨[1, 2], by decide, by decide⟩
  have hfeas : M.Feasible [0, 1] := ⟨by decide, by decide, by decide⟩
  have hopt_le : M.opt ≤ 2 := (M.opt_le hvalid.ht hfeas).trans (by
    rw [MCSPInst.congestion_eq_foldl]
    have hmap : (List.range M.univSize).map (M.congestionAt [0, 1]) = [1, 2, 1] := by
      simp [M, List.range_succ, MCSPInst.congestionAt_eq_countP]
    rw [hmap]
    decide)
  have hopt_ge : 2 ≤ M.opt := by
    obtain ⟨I, hI, hIopt⟩ := M.exists_opt hvalid.ht
    rw [← hIopt]
    have h012 : ∀ a ∈ I, a = 0 ∨ a = 1 ∨ a = 2 := fun a ha => by
      have := hI.mem_lt a ha; simp [M] at this; omega
    have hcard : I.toFinset.card = 2 := by
      rw [List.toFinset_card_of_nodup hI.nodup, hI.length_eq]
    have hmem2 : (0 ∈ I ∧ 1 ∈ I) ∨ (1 ∈ I ∧ 2 ∈ I) ∨ (0 ∈ I ∧ 2 ∈ I) := by
      by_cases h0 : 0 ∈ I <;> by_cases h1 : 1 ∈ I <;> by_cases h2 : 2 ∈ I
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr (Or.inr ⟨h0, h2⟩)
      · exfalso
        have : I.toFinset ⊆ ({0} : Finset ℕ) := fun a ha => by
          rcases h012 a (List.mem_toFinset.mp ha) with rfl | rfl | rfl
          · simp
          · exact absurd (List.mem_toFinset.mp ha) h1
          · exact absurd (List.mem_toFinset.mp ha) h2
        have := Finset.card_le_card this; simp at this; omega
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exfalso
        have : I.toFinset ⊆ ({1} : Finset ℕ) := fun a ha => by
          rcases h012 a (List.mem_toFinset.mp ha) with rfl | rfl | rfl
          · exact absurd (List.mem_toFinset.mp ha) h0
          · simp
          · exact absurd (List.mem_toFinset.mp ha) h2
        have := Finset.card_le_card this; simp at this; omega
      · exfalso
        have : I.toFinset ⊆ ({2} : Finset ℕ) := fun a ha => by
          rcases h012 a (List.mem_toFinset.mp ha) with rfl | rfl | rfl
          · exact absurd (List.mem_toFinset.mp ha) h0
          · exact absurd (List.mem_toFinset.mp ha) h1
          · simp
        have := Finset.card_le_card this; simp at this; omega
      · exfalso
        have : I.toFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
          rcases h012 a (List.mem_toFinset.mp ha) with rfl | rfl | rfl
          · exact h0 (List.mem_toFinset.mp ha)
          · exact h1 (List.mem_toFinset.mp ha)
          · exact h2 (List.mem_toFinset.mp ha)
        simp [this] at hcard
    have hcount_ge2 : ∀ (e a b : ℕ), e < 3 → a ≠ b → a ∈ I → b ∈ I →
        e ∈ M.sets.getD a [] → e ∈ M.sets.getD b [] → 2 ≤ M.congestion I := by
      intro e a b he hab ha hb hea heb
      rw [MCSPInst.congestion_eq_sup]
      refine le_trans ?_ (Finset.le_sup (f := fun u : Fin M.univSize => M.congestionAt I u.1)
        (Finset.mem_univ ⟨e, he⟩))
      rw [MCSPInst.congestionAt_eq_countP, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hI.nodup.filter _)]
      have hpair : ({a, b} : Finset ℕ) ⊆
          (I.filter fun i => decide (e ∈ M.sets.getD i [])).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rcases hx with rfl | rfl
        · exact ⟨ha, hea⟩
        · exact ⟨hb, heb⟩
      calc 2 = ({a, b} : Finset ℕ).card := (Finset.card_pair hab).symm
        _ ≤ _ := Finset.card_le_card hpair
    rcases hmem2 with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩
    · exact hcount_ge2 1 0 1 (by omega) (by omega) h0 h1 (by decide) (by decide)
    · exact hcount_ge2 2 1 2 (by omega) (by omega) h1 h2 (by decide) (by decide)
    · exact hcount_ge2 0 0 2 (by omega) (by omega) h0 h2 (by decide) (by decide)
  exact ⟨M, by decide, by decide, hvalid, le_antisymm hopt_le hopt_ge⟩

/-- Non-degenerate intended-domain witness for `RobustKMedianInst.IsUniformInst` and
`RobustKMedianInst.IsLineInst` (3 locations, `k = 2`, 3 client sets, strictly positive opt). -/
theorem witness_robustKMedian_uniform_and_line :
    (∃ I : RobustKMedianInst, 2 < I.numLocs ∧ 1 < I.k ∧ 2 < I.clientSets.length ∧
      I.IsUniformInst ∧ 0 < I.opt) ∧
    (∃ J : RobustKMedianInst, 2 < J.numLocs ∧ 1 < J.k ∧ 1 < J.clientSets.length ∧
      J.IsLineInst ∧ 0 < J.opt) := by
  let I : RobustKMedianInst :=
    ⟨3, [[0, 1], [1, 2], [0, 2]], [[0, 1, 1], [1, 0, 1], [1, 1, 0]], 2⟩
  have hI_valid : I.IsValidMetric := by
    refine ⟨by decide, by decide, by decide, by decide, fun u hu => ?_, fun u hu => ?_,
      fun u hu v hv h0 => ?_, fun u hu v hv => ?_, fun u hu v hv => ?_,
      fun u hu v hv w hw => ?_, by decide, by decide⟩
    · interval_cases u <;> decide
    · simp only [RobustKMedianInst.distAt_eq]; interval_cases u <;> simp [I]
    · simp only [RobustKMedianInst.distAt_eq] at h0
      interval_cases u <;> interval_cases v <;> simp_all [I]
    · simp only [RobustKMedianInst.distAt_eq]
      interval_cases u <;> interval_cases v <;> norm_num [I]
    · simp only [RobustKMedianInst.distAt_eq]
      interval_cases u <;> interval_cases v <;> norm_num [I]
    · simp only [RobustKMedianInst.distAt_eq]
      interval_cases u <;> interval_cases v <;> interval_cases w <;> norm_num [I]
  have hI_unif : I.IsUniformInst := ⟨hI_valid, fun u hu v hv => by
    rw [RobustKMedianInst.distAt_eq]; interval_cases u <;> interval_cases v <;> norm_num [I]⟩
  have hI_opt_pos : 0 < I.opt := by
    obtain ⟨F, hF, hFopt⟩ := RobustKMedianInst.exists_opt hI_valid
    rw [← hFopt]
    have hex : ∃ u < 3, u ∉ F := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.range 3) ⊆ F.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hall x (Finset.mem_range.mp hx))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range, List.toFinset_card_of_nodup hF.nodup, hF.length_eq] at hcard
      simp [I] at hcard
    obtain ⟨u, hu, huF⟩ := hex
    have hF_ne : F ≠ [] := by
      intro h; have := hF.length_eq; simp [I, h] at this
    have hcd : (1 : ℚ) ≤ I.clientDist F u := by
      rw [RobustKMedianInst.le_clientDist_iff hF_ne]
      intro w hw
      have hne : u ≠ w := fun h => huF (h ▸ hw)
      have hw_lt : w < 3 := hF.mem_lt w hw
      rw [hI_unif.uniform u hu w hw_lt, ite_eq_right hne]
    have hS : ∃ S ∈ I.clientSets, u ∈ S := by
      interval_cases u
      · exact ⟨[0, 1], by decide, by decide⟩
      · exact ⟨[0, 1], by decide, by decide⟩
      · exact ⟨[1, 2], by decide, by decide⟩
    obtain ⟨S, hS_mem, huS⟩ := hS
    have hcost_ge : (1 : ℚ) ≤ I.clientSetCost F S := by
      rw [RobustKMedianInst.clientSetCost_eq_sum]
      have hnonneg : ∀ x ∈ S.map (I.clientDist F), (0 : ℚ) ≤ x := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        rw [RobustKMedianInst.le_clientDist_iff hF_ne]
        intro w hw
        exact hI_valid.dist_nonneg v (hI_valid.client_lt S hS_mem v hv) w (hF.mem_lt w hw)
      have hmem : I.clientDist F u ∈ S.map (I.clientDist F) := List.mem_map_of_mem huS
      exact hcd.trans (List.single_le_sum hnonneg _ hmem)
    have hobj_ge : (1 : ℚ) ≤ I.objRat F := hcost_ge.trans (I.clientSetCost_le_objRat F hS_mem)
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast hobj_ge)
  -- Non-degenerate line-metric witness `J` on `{0, 1, 3} ⊂ ℝ`.
  let J : RobustKMedianInst :=
    ⟨3, [[0, 1], [1, 2], [0, 2]], [[0, 1, 3], [1, 0, 2], [3, 2, 0]], 2⟩
  have hJ_valid : J.IsValidMetric := by
    refine ⟨by decide, by decide, by decide, by decide, fun u hu => ?_, fun u hu => ?_,
      fun u hu v hv h0 => ?_, fun u hu v hv => ?_, fun u hu v hv => ?_,
      fun u hu v hv w hw => ?_, by decide, by decide⟩
    · interval_cases u <;> decide
    · simp only [RobustKMedianInst.distAt_eq]; interval_cases u <;> simp [J]
    · simp only [RobustKMedianInst.distAt_eq] at h0
      interval_cases u <;> interval_cases v <;> simp_all [J]
    · simp only [RobustKMedianInst.distAt_eq]
      interval_cases u <;> interval_cases v <;> norm_num [J]
    · simp only [RobustKMedianInst.distAt_eq]
      interval_cases u <;> interval_cases v <;> norm_num [J]
    · simp only [RobustKMedianInst.distAt_eq]
      interval_cases u <;> interval_cases v <;> interval_cases w <;> norm_num [J]
  have hJ_line : J.IsLineInst := by
    refine ⟨hJ_valid, ?_⟩
    let _ : MetricSpace (Fin J.numLocs) := J.toMetricSpace hJ_valid
    refine ⟨fun u => if u.1 = 0 then (0 : ℝ) else if u.1 = 1 then 1 else 3, fun u v => ?_⟩
    rw [RobustKMedianInst.distAt_eq]
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    dsimp only [J] at hu hv ⊢
    interval_cases u <;> interval_cases v <;> norm_num
  have hJ_opt_pos : 0 < J.opt := by
    obtain ⟨F, hF, hFopt⟩ := RobustKMedianInst.exists_opt hJ_valid
    rw [← hFopt]
    have hex : ∃ u < 3, u ∉ F := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.range 3) ⊆ F.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hall x (Finset.mem_range.mp hx))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range, List.toFinset_card_of_nodup hF.nodup, hF.length_eq] at hcard
      simp [J] at hcard
    obtain ⟨u, hu, huF⟩ := hex
    have hF_ne : F ≠ [] := by
      intro h; have := hF.length_eq; simp [J, h] at this
    have hcd : (1 : ℚ) ≤ J.clientDist F u := by
      rw [RobustKMedianInst.le_clientDist_iff hF_ne]
      intro w hw
      have hne : u ≠ w := fun h => huF (h ▸ hw)
      have hw_lt : w < 3 := hF.mem_lt w hw
      rw [RobustKMedianInst.distAt_eq]
      interval_cases u <;> interval_cases w <;> simp_all [J]
    have hS : ∃ S ∈ J.clientSets, u ∈ S := by
      interval_cases u
      · exact ⟨[0, 1], by decide, by decide⟩
      · exact ⟨[0, 1], by decide, by decide⟩
      · exact ⟨[1, 2], by decide, by decide⟩
    obtain ⟨S, hS_mem, huS⟩ := hS
    have hcost_ge : (1 : ℚ) ≤ J.clientSetCost F S := by
      rw [RobustKMedianInst.clientSetCost_eq_sum]
      have hnonneg : ∀ x ∈ S.map (J.clientDist F), (0 : ℚ) ≤ x := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        rw [RobustKMedianInst.le_clientDist_iff hF_ne]
        intro w hw
        exact hJ_valid.dist_nonneg v (hJ_valid.client_lt S hS_mem v hv) w (hF.mem_lt w hw)
      exact hcd.trans (List.single_le_sum hnonneg _ (List.mem_map_of_mem huS))
    have hobj_ge : (1 : ℚ) ≤ J.objRat F := hcost_ge.trans (J.clientSetCost_le_objRat F hS_mem)
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast hobj_ge)
  exact ⟨⟨I, by decide, by decide, by decide, hI_unif, hI_opt_pos⟩,
    ⟨J, by decide, by decide, by decide, hJ_line, hJ_opt_pos⟩⟩

/-- Non-degenerate intended-domain witness for **Theorem 3 (`th:labelcover`)** on both a
satisfiable 2-variable CNF and an unsatisfiable CNF at `r = 2`. -/
theorem witness_theorem3_sat_and_unsat :
    let φ_sat : CNF ℕ := [[(0, true), (1, false)], [(0, false), (1, true)]]
    let φ_unsat : CNF ℕ := [[(0, true)], [(0, false)]]
    (∃ σ : (hypergraphLabelCoverOfCNF φ_sat 2).Labeling,
      (hypergraphLabelCoverOfCNF φ_sat 2).StronglySatisfiesAll σ) ∧
    (∀ σ : (hypergraphLabelCoverOfCNF φ_unsat 2).Labeling,
      (hypergraphLabelCoverOfCNF φ_unsat 2).weaklySatisfiedFrac σ ≤ (1 / 2 : ℝ) ^ 2) := by
  intro φ_sat φ_unsat
  refine ⟨?_, ?_⟩
  · have hsat : CNF.Satisfiable φ_sat := ⟨fun _ => true, by decide⟩
    exact (theorem3_hypergraphLabelCover φ_sat (by omega : 2 ≤ 2)).2.2.2.2.2.2.2.2.1 hsat
  · have hunsat : ¬ CNF.Satisfiable φ_unsat := by
      rintro ⟨τ, hτ⟩
      simp [φ_unsat, CNF.eval, Clause.eval, Literal.eval] at hτ
    exact (theorem3_hypergraphLabelCover φ_unsat (by omega : 2 ≤ 2)).2.2.2.2.2.2.2.2.2 hunsat

end Papers.arxiv_1309_4602
