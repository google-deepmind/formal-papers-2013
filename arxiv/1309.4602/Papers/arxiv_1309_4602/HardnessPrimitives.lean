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

public import Papers.arxiv_1309_4602.HypergraphLabelCoverHardness
public import Papers.arxiv_1309_4602.PartitionSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Primitives and Mixed-Radix Encodings for Hardness Reductions

This module certifies `ComputableInPolyTime` for the Walsh-Hadamard, primality, polynomial
partition-system, and 2-prover projection primitives, and constructs canonical mixed-radix
bijections (`equivSym128`, `equivPair16384`, `equivDigits`, `equivBoolChoiceCode`) used by the
executable padded reductions in `HardnessBuilders` and `HardnessReduction`.

## Main definitions

* `Papers.arxiv_1309_4602.equivSym128`, `Papers.arxiv_1309_4602.equivPair16384`: explicit
  7-bit and 14-bit encodings of `SelectedAlphabet` and `SelectedAlphabet × SelectedAlphabet`.
* `Papers.arxiv_1309_4602.equivDigits`, `Papers.arxiv_1309_4602.equivBoolChoiceCode`:
  mixed-radix bijections for hyperedges, colors, and balanced `BoolChoice` tuples.

## Main results

* `Papers.arxiv_1309_4602.computableInPolyTime_bitInnerProd`,
  `Papers.arxiv_1309_4602.computableInPolyTime_findPrimeGe`,
  `Papers.arxiv_1309_4602.computableInPolyTime_polyPartNat`,
  `Papers.arxiv_1309_4602.computableInPolyTime_evalBaseProj`: polynomial-time certificates.
-/

public section

namespace Papers.arxiv_1309_4602

open Finset Cslib Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Polynomial-Time Certificates for Walsh-Hadamard & Partition Primitives -/

/-- Helper: polynomial-time certificate for `bitInnerProd`. -/
theorem computableInPolyTime_bitInnerProd :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => bitInnerProd p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encNat) encBool := by
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encUnary encNat) encNat) encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encUnary encNat) encNat) encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encNat) encNat) encNat :=
    ComputableInPolyTime.snd _ _
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Bool) × ℕ =>
        xor q.1.2 (q.1.1.1.testBit q.2 && q.1.1.2.testBit q.2))
      (encPair (encPair (encPair encNat encNat) encBool) encUnary) encBool := by
    have hq1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × Bool) × ℕ => q.1.1.1)
        (encPair (encPair (encPair encNat encNat) encBool) encUnary) encNat :=
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hq2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × Bool) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encNat encNat) encBool) encUnary) encNat :=
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hacc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × Bool) × ℕ => q.1.2)
        (encPair (encPair (encPair encNat encNat) encBool) encUnary) encBool :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × Bool) × ℕ => q.2)
        (encPair (encPair (encPair encNat encNat) encBool) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hb1 := ComputableInPolyTime.binary_testBit hq1 hi
    have hb2 := ComputableInPolyTime.binary_testBit hq2 hi
    have hfin : ComputableInPolyTime (fun t : Bool × (Bool × Bool) => xor t.1 (t.2.1 && t.2.2))
        (encPair encBool (encPair encBool encBool)) encBool := .of_finite _
    exact hfin.comp (hacc.prod (hb1.prod hb2))
  have hfold := ComputableInPolyTime.foldlWith
    (encIn := encPair (encPair encUnary encNat) encNat)
    (encA := encUnary) (encB := encBool) (encL := encList encUnary)
    (encP := encPair encNat encNat)
    (par := fun p => (p.1.2, p.2)) (list := fun p => List.range p.1.1)
    (init := fun _ => false)
    (step := fun ax acc i => xor acc (ax.1.testBit i && ax.2.testBit i))
    (ha.prod hx) (ComputableInPolyTime.range.comp hk) (ComputableInPolyTime.const false)
    hstep (B := fun _ => 1) (PolyBounded.const 1)
    (fun _ _ _ => by simp [encBool_apply])
  exact hfold

/-- Polynomial-time certificate for `hadamardBits`. -/
theorem computableInPolyTime_hadamardBits :
    ComputableInPolyTime hadamardBits encUnary encUnary := by
  have h := (ComputableInPolyTime.unary_clog_const 2).comp
    (ComputableInPolyTime.unary_add.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1)))
  convert h using 1
  funext r
  exact hadamardBits_eq_clog r

/-- Polynomial-time certificate for `r ↦ 2 ^ hadamardBits r`. -/
theorem computableInPolyTime_two_pow_hadamardBits :
    ComputableInPolyTime (fun r => 2 ^ hadamardBits r) encUnary encUnary := by
  have h := ComputableInPolyTime.unary_pow_clog_const
    (ComputableInPolyTime.unary_add.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))) 2 2
  convert h using 1
  funext r
  rw [hadamardBits_eq_clog]
  rfl

/-- Polynomial-time certificate for `hadamardHalfLen hadamardBlockMult`. -/
theorem computableInPolyTime_hadamardHalfLen :
    ComputableInPolyTime (hadamardHalfLen hadamardBlockMult) encUnary encUnary := by
  have h := ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const (2 * hadamardBlockMult)).prod
      computableInPolyTime_two_pow_hadamardBits)
  convert h using 1
  funext r
  exact hadamardHalfLen_eq_mul hadamardBlockMult r

/-- Polynomial-time certificate for `hadamardLen hadamardBlockMult`. -/
theorem computableInPolyTime_hadamardLen :
    ComputableInPolyTime (hadamardLen hadamardBlockMult) encUnary encUnary := by
  have h := ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const (4 * hadamardBlockMult)).prod
      computableInPolyTime_two_pow_hadamardBits)
  convert h using 1
  funext r
  exact hadamardLen_eq_mul hadamardBlockMult r

/-- Polynomial-time certificate for `isPrimeBool` on unary inputs. -/
theorem computableInPolyTime_isPrimeBool :
    ComputableInPolyTime isPrimeBool encUnary encBool := by
  have hlt2 : ComputableInPolyTime (fun k : ℕ => decide (k < 2)) encUnary encBool := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 < 2 then true else decide (p.1 % p.2 ≠ 0))
      (encPair encUnary encUnary) encBool := by
    have hd2 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2))
        (encPair encUnary encUnary) encBool := by fun_prop
    have hmod : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
        (encPair encUnary encUnary) encUnary := ComputableInPolyTime.unary_mod
    have hne : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 % p.2 ≠ 0))
        (encPair encUnary encUnary) encBool := by
      have heq := ComputableInPolyTime.decide_eq' hmod (ComputableInPolyTime.const 0)
      have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := .of_finite _
      convert hnot.comp heq using 1
      funext p
      simp
    have hite := hd2.ite (ComputableInPolyTime.const true) hne
    convert hite using 1
    funext p; simp
  have hall : ComputableInPolyTime
      (fun k : ℕ => (List.range k).all fun d => if d < 2 then true else decide (k % d ≠ 0))
      encUnary encBool :=
    ComputableInPolyTime.allWithInput ComputableInPolyTime.range htest
  have hite := hlt2.ite (ComputableInPolyTime.const false) hall
  convert hite using 1
  funext k; rw [isPrimeBool_eq_ite]; simp

/-- Polynomial-time certificate for `findPrimeGe` on unary inputs. -/
theorem computableInPolyTime_findPrimeGe :
    ComputableInPolyTime findPrimeGe encUnary encUnary := by
  have hm : ComputableInPolyTime (fun n : ℕ => max n 2) encUnary encUnary :=
    ComputableInPolyTime.unary_max' ComputableInPolyTime.id' (ComputableInPolyTime.const 2)
  have hlim : ComputableInPolyTime (fun n : ℕ => 2 * max n 2 + 1) encUnary encUnary := by
    have h2m := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hm)
    exact ComputableInPolyTime.unary_add.comp (h2m.prod (ComputableInPolyTime.const 1))
  have hpred : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (max p.1 2 ≤ p.2) && isPrimeBool p.2)
      (encPair encUnary encUnary) encBool := by
    have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (max p.1 2 ≤ p.2))
        (encPair encUnary encUnary) encBool := by
      have hm1 := hm.comp (ComputableInPolyTime.fst encUnary encUnary)
      have hp2 := ComputableInPolyTime.snd encUnary encUnary
      have hsub := ComputableInPolyTime.unary_sub.comp (hm1.prod hp2)
      have h0 := ComputableInPolyTime.decide_eq' hsub (ComputableInPolyTime.const 0)
      convert h0 using 1
      funext p
      simp [Nat.sub_eq_zero_iff_le]
    have hpr := computableInPolyTime_isPrimeBool.comp (ComputableInPolyTime.snd encUnary encUnary)
    have hand : ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
        (encPair encBool encBool) encBool := .of_finite _
    exact hand.comp (hle.prod hpr)
  have hfind : ComputableInPolyTime
      (fun n : ℕ => (List.range (2 * max n 2 + 1)).find?
        (fun k => decide (max n 2 ≤ k) && isPrimeBool k))
      encUnary (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hlim) hpred
  have hgetD := hfind.optionGetDWithInput (ComputableInPolyTime.const 2)
  convert hgetD using 1
  funext a; exact findPrimeGe_eq_find a

/-- Helper: binary size bound `n.size ≤ k + 1` from `n < 2 ^ (k + 1)`. -/
private theorem encNat_length_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encNat n).length ≤ k := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

/-- Helper: `n % p ≤ n` implies `(encNat (n % p)).length ≤ (encNat n).length`. -/
private theorem encNat_length_mod_le (n p : ℕ) : (encNat (n % p)).length ≤ (encNat n).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size (Nat.mod_le n p)

/-- Helper: `n / p ≤ n` implies `(encNat (n / p)).length ≤ (encNat n).length`. -/
private theorem encNat_length_div_le (n p : ℕ) : (encNat (n / p)).length ≤ (encNat n).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size (Nat.div_le_self n p)

/-- Polynomial-time certificate for `evalBitPolyMod`. -/
theorem computableInPolyTime_evalBitPolyMod :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => evalBitPolyMod q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encNat encUnary) encNat) encNat) encNat := by
  let encIn := encPair (encPair (encPair encNat encUnary) encNat) encNat
  let encP := encPair (encPair encNat encNat) encNat
  let encB := encPair encNat encNat
  let step : ((ℕ × ℕ) × ℕ) → (ℕ × ℕ) → ℕ → ℕ × ℕ := fun px st s =>
    let b := if px.1.2.testBit s then 1 else 0
    ((st.1 + b * st.2) % px.1.1, (st.2 * px.2) % px.1.1)
  have hstep : ComputableInPolyTime
      (fun w : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => step w.1.1 w.1.2 w.2)
      (encPair (encPair encP encB) encUnary) encB := by
    have hp : ComputableInPolyTime (fun w : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => w.1.1.1.1)
        (encPair (encPair encP encB) encUnary) encNat :=
      (((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
    have hc : ComputableInPolyTime (fun w : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => w.1.1.1.2)
        (encPair (encPair encP encB) encUnary) encNat :=
      (((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolyTime (fun w : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => w.1.1.2)
        (encPair (encPair encP encB) encUnary) encNat :=
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hs1 : ComputableInPolyTime (fun w : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => w.1.2.1)
        (encPair (encPair encP encB) encUnary) encNat :=
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hs2 : ComputableInPolyTime (fun w : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => w.1.2.2)
        (encPair (encPair encP encB) encUnary) encNat :=
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun w : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => w.2)
        (encPair (encPair encP encB) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hbit := ComputableInPolyTime.binary_testBit hc hi
    have hb : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => if w.1.1.1.2.testBit w.2 then 1 else 0)
        (encPair (encPair encP encB) encUnary) encNat :=
      hbit.ite (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
    have hfst := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' hs1 (ComputableInPolyTime.binary_mul' hb hs2)) hp
    have hsnd := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hs2 hx) hp
    exact hfst.prod hsnd
  have hp_in : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) encIn encNat :=
    ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hd_in : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2) encIn encUnary :=
    ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hc_in : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hx_in : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) encIn encNat :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (0, 1 % q.1.1.1)) encIn encB :=
    (ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hp_in)
  -- Reachable prefix bound: after `i` steps, `st.2 ≤ max 1 (x ^ i)` and `st.1 ≤ i * max 1 (x ^ i)`.
  have hinv : ∀ (q : ((ℕ × ℕ) × ℕ) × ℕ) (i : ℕ),
      let st := ((List.range q.1.1.2).take i).foldl (step ((q.1.1.1, q.1.2), q.2)) (0, 1 % q.1.1.1)
      st.2 ≤ (q.2 + 1) ^ i ∧ st.1 ≤ (i + 1) * (q.2 + 1) ^ i := by
    intro q i
    induction i with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, pow_zero]
      exact ⟨Nat.mod_le 1 _, Nat.zero_le _⟩
    | succ i ih =>
      by_cases hi : i < q.1.1.2
      · have htake : (List.range q.1.1.2).take (i + 1) = (List.range q.1.1.2).take i ++ [i] := by
          rw [List.take_succ_eq_append_getElem (by simpa using hi)]
          simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [step]
        have hb1 : (if q.1.2.testBit i then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have hst2 : (((List.range q.1.1.2).take i).foldl (step ((q.1.1.1, q.1.2), q.2))
            (0, 1 % q.1.1.1)).2 * q.2 % q.1.1.1 ≤ (q.2 + 1) ^ (i + 1) := by
          calc _ ≤ _ * q.2 := Nat.mod_le _ _
            _ ≤ (q.2 + 1) ^ i * (q.2 + 1) := Nat.mul_le_mul ih.1 (Nat.le_succ _)
            _ = (q.2 + 1) ^ (i + 1) := (pow_succ _ _).symm
        have hst1 : ((((List.range q.1.1.2).take i).foldl (step ((q.1.1.1, q.1.2), q.2))
            (0, 1 % q.1.1.1)).1 + (if q.1.2.testBit i then 1 else 0) *
            (((List.range q.1.1.2).take i).foldl (step ((q.1.1.1, q.1.2), q.2))
            (0, 1 % q.1.1.1)).2) % q.1.1.1 ≤ (i + 1 + 1) * (q.2 + 1) ^ (i + 1) := by
          calc _ ≤ _ + (if q.1.2.testBit i then 1 else 0) * _ := Nat.mod_le _ _
            _ ≤ (i + 1) * (q.2 + 1) ^ i + 1 * (q.2 + 1) ^ i :=
                Nat.add_le_add ih.2 (Nat.mul_le_mul hb1 ih.1)
            _ = (i + 1 + 1) * (q.2 + 1) ^ i := by ring
            _ ≤ (i + 1 + 1) * (q.2 + 1) ^ (i + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))
        exact ⟨hst2, hst1⟩
      · have htake : (List.range q.1.1.2).take (i + 1) = (List.range q.1.1.2).take i := by
          rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
        rw [htake]
        refine ⟨ih.1.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)),
          ih.2.trans (Nat.mul_le_mul (Nat.le_succ _)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))⟩
  have hB : PolyBounded (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (encIn q).length)
      (fun q => 6 * (q.1.1.2 + 1) * ((encNat q.2).length + 2) + 4) := by
    have h1 := hd_in.polyBounded
    have h2 := hx_in.polyBounded_length
    exact (((PolyBounded.const 6).mul (h1.add (.const 1))).mul (h2.add (.const 2))).add (.const 4)
  have hfold := ComputableInPolyTime.foldlWith (encIn := encIn) (encA := encUnary) (encB := encB)
    (encL := encList encUnary) (encP := encP)
    (par := fun q => ((q.1.1.1, q.1.2), q.2)) (list := fun q => List.range q.1.1.2)
    (init := fun q => (0, 1 % q.1.1.1)) (step := step)
    ((hp_in.prod hc_in).prod hx_in) (ComputableInPolyTime.range.comp hd_in) hinit hstep hB
    (fun q i hi => by
      simp only [List.length_range] at hi
      obtain ⟨h2, h1⟩ := hinv q i
      have hx_lt : q.2 + 1 ≤ 2 ^ ((encNat q.2).length + 1) := by
        have hlt : q.2 < 2 ^ (encNat q.2).length := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self q.2
        have hpow : 2 ^ (encNat q.2).length ≤ 2 ^ ((encNat q.2).length + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        omega
      have hpow_le : (q.2 + 1) ^ i ≤ 2 ^ (i * ((encNat q.2).length + 1)) := by
        calc (q.2 + 1) ^ i ≤ (2 ^ ((encNat q.2).length + 1)) ^ i := Nat.pow_le_pow_left hx_lt i
          _ = 2 ^ (((encNat q.2).length + 1) * i) := (pow_mul _ _ _).symm
          _ = 2 ^ (i * ((encNat q.2).length + 1)) := by rw [Nat.mul_comm]
      have hlt2 : (((List.range q.1.1.2).take i).foldl (step ((q.1.1.1, q.1.2), q.2))
          (0, 1 % q.1.1.1)).2 < 2 ^ (i * ((encNat q.2).length + 1) + 1) := by
        have hle := h2.trans hpow_le
        have hpos : 0 < 2 ^ (i * ((encNat q.2).length + 1)) := by positivity
        rw [pow_succ]; omega
      have hi1_lt : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
      have hlt1 : (((List.range q.1.1.2).take i).foldl (step ((q.1.1.1, q.1.2), q.2))
          (0, 1 % q.1.1.1)).1 < 2 ^ (i + 1 + i * ((encNat q.2).length + 1)) := by
        rw [pow_add]
        exact (h1.trans (Nat.mul_le_mul_left _ hpow_le)).trans_lt
          (Nat.mul_lt_mul_of_pos_right hi1_lt (by positivity))
      have hl1 := encNat_length_le_of_lt_pow hlt1
      have hl2 := encNat_length_le_of_lt_pow hlt2
      simp only [encB, length_encPair]
      have himul : i * ((encNat q.2).length + 1) ≤ q.1.1.2 * ((encNat q.2).length + 1) :=
        Nat.mul_le_mul_right _ hi
      nlinarith)
  exact hfold.fst'

/-- Polynomial-time certificate for `evalCoeffPolyMod`. -/
theorem computableInPolyTime_evalCoeffPolyMod :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => evalCoeffPolyMod q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encNat encUnary) encNat) encNat) encNat := by
  let encIn := encPair (encPair (encPair encNat encUnary) encNat) encNat
  let encP := encPair encNat encNat
  let encB := encPair encNat (encPair encNat encNat)
  let step : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℕ → ℕ × ℕ × ℕ := fun py st _ =>
    let a := st.2.2 % py.1
    ((st.1 + a * st.2.1) % py.1, (st.2.1 * py.2) % py.1, st.2.2 / py.1)
  have hstep : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => step w.1.1 w.1.2 w.2)
      (encPair (encPair encP encB) encUnary) encB := by
    have hp : ComputableInPolyTime (fun w : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => w.1.1.1)
        (encPair (encPair encP encB) encUnary) encNat :=
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hy : ComputableInPolyTime (fun w : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => w.1.1.2)
        (encPair (encPair encP encB) encUnary) encNat :=
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hs1 : ComputableInPolyTime (fun w : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => w.1.2.1)
        (encPair (encPair encP encB) encUnary) encNat :=
      ((ComputableInPolyTime.fst encNat _).comp (ComputableInPolyTime.snd _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hs21 : ComputableInPolyTime (fun w : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => w.1.2.2.1)
        (encPair (encPair encP encB) encUnary) encNat :=
      (((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)).comp
        (ComputableInPolyTime.snd _ _)).comp (ComputableInPolyTime.fst _ _)
    have hs22 : ComputableInPolyTime (fun w : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => w.1.2.2.2)
        (encPair (encPair encP encB) encUnary) encNat :=
      (((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)).comp
        (ComputableInPolyTime.snd _ _)).comp (ComputableInPolyTime.fst _ _)
    have ha := ComputableInPolyTime.binary_mod' hs22 hp
    have h1 := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' hs1 (ComputableInPolyTime.binary_mul' ha hs21)) hp
    have h2 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hs21 hy) hp
    have h3 := ComputableInPolyTime.binary_div' hs22 hp
    exact h1.prod (h2.prod h3)
  have hp_in : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) encIn encNat :=
    ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hr_in : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2) encIn encUnary :=
    ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hq_in : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hy_in : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) encIn encNat :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (0, 1 % q.1.1.1, q.1.2)) encIn encB :=
    (ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hp_in).prod hq_in)
  have hinv : ∀ (q : ((ℕ × ℕ) × ℕ) × ℕ) (i : ℕ),
      let st := ((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2)) (0, 1 % q.1.1.1, q.1.2)
      st.2.2 ≤ q.1.2 ∧ st.2.1 ≤ (q.2 + 1) ^ i ∧ st.1 ≤ (i + 1) * (q.1.2 + 1) * (q.2 + 1) ^ i := by
    intro q i
    induction i with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, pow_zero, mul_one]
      exact ⟨le_rfl, Nat.mod_le 1 _, Nat.zero_le _⟩
    | succ i ih =>
      by_cases hi : i < q.1.1.2
      · have htake : (List.range q.1.1.2).take (i + 1) = (List.range q.1.1.2).take i ++ [i] := by
          rw [List.take_succ_eq_append_getElem (by simpa using hi)]
          simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [step]
        have hst3 : (((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2))
            (0, 1 % q.1.1.1, q.1.2)).2.2 / q.1.1.1 ≤ q.1.2 :=
          (Nat.div_le_self _ _).trans ih.1
        have hst2 : (((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2))
            (0, 1 % q.1.1.1, q.1.2)).2.1 * q.2 % q.1.1.1 ≤ (q.2 + 1) ^ (i + 1) := by
          calc _ ≤ _ * q.2 := Nat.mod_le _ _
            _ ≤ (q.2 + 1) ^ i * (q.2 + 1) := Nat.mul_le_mul ih.2.1 (Nat.le_succ _)
            _ = (q.2 + 1) ^ (i + 1) := (pow_succ _ _).symm
        have ha_le : (((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2))
            (0, 1 % q.1.1.1, q.1.2)).2.2 % q.1.1.1 ≤ q.1.2 + 1 :=
          (Nat.mod_le _ _).trans (ih.1.trans (Nat.le_succ _))
        have hst1 : ((((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2))
            (0, 1 % q.1.1.1, q.1.2)).1 +
            ((((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2))
              (0, 1 % q.1.1.1, q.1.2)).2.2 % q.1.1.1) *
            (((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2))
              (0, 1 % q.1.1.1, q.1.2)).2.1) % q.1.1.1 ≤
            (i + 1 + 1) * (q.1.2 + 1) * (q.2 + 1) ^ (i + 1) := by
          calc _ ≤ _ + _ := Nat.mod_le _ _
            _ ≤ (i + 1) * (q.1.2 + 1) * (q.2 + 1) ^ i + (q.1.2 + 1) * (q.2 + 1) ^ i :=
                Nat.add_le_add ih.2.2 (Nat.mul_le_mul ha_le ih.2.1)
            _ = (i + 1 + 1) * (q.1.2 + 1) * (q.2 + 1) ^ i := by ring
            _ ≤ (i + 1 + 1) * (q.1.2 + 1) * (q.2 + 1) ^ (i + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))
        exact ⟨hst3, hst2, hst1⟩
      · have htake : (List.range q.1.1.2).take (i + 1) = (List.range q.1.1.2).take i := by
          rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
        rw [htake]
        exact ⟨ih.1, ih.2.1.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)),
          ih.2.2.trans (Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.le_succ _))
            (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))⟩
  have hB : PolyBounded (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (encIn q).length)
      (fun q => 10 * (q.1.1.2 + 1) * ((encNat q.2).length + 2) +
        6 * (encNat q.1.2).length + 12) := by
    have h1 := hr_in.polyBounded
    have h2 := hy_in.polyBounded_length
    have h3 := hq_in.polyBounded_length
    exact ((((PolyBounded.const 10).mul (h1.add (.const 1))).mul (h2.add (.const 2))).add
      ((PolyBounded.const 6).mul h3)).add (.const 12)
  have hfold := ComputableInPolyTime.foldlWith (encIn := encIn) (encA := encUnary) (encB := encB)
    (encL := encList encUnary) (encP := encP)
    (par := fun q => (q.1.1.1, q.2)) (list := fun q => List.range q.1.1.2)
    (init := fun q => (0, 1 % q.1.1.1, q.1.2)) (step := step)
    (hp_in.prod hy_in) (ComputableInPolyTime.range.comp hr_in) hinit hstep hB
    (fun q i hi => by
      simp only [List.length_range] at hi
      obtain ⟨h3, h2, h1⟩ := hinv q i
      have hy_lt : q.2 + 1 ≤ 2 ^ ((encNat q.2).length + 1) := by
        have hlt : q.2 < 2 ^ (encNat q.2).length := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self q.2
        have hpow : 2 ^ (encNat q.2).length ≤ 2 ^ ((encNat q.2).length + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        omega
      have hq_lt : q.1.2 + 1 ≤ 2 ^ ((encNat q.1.2).length + 1) := by
        have hlt : q.1.2 < 2 ^ (encNat q.1.2).length := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self q.1.2
        have hpow : 2 ^ (encNat q.1.2).length ≤ 2 ^ ((encNat q.1.2).length + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        omega
      have hpow_le : (q.2 + 1) ^ i ≤ 2 ^ (i * ((encNat q.2).length + 1)) := by
        calc (q.2 + 1) ^ i ≤ (2 ^ ((encNat q.2).length + 1)) ^ i := Nat.pow_le_pow_left hy_lt i
          _ = 2 ^ (((encNat q.2).length + 1) * i) := (pow_mul _ _ _).symm
          _ = 2 ^ (i * ((encNat q.2).length + 1)) := by rw [Nat.mul_comm]
      have hlt3 : (((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2))
          (0, 1 % q.1.1.1, q.1.2)).2.2 < 2 ^ ((encNat q.1.2).length + 1) := by omega
      have hlt2 : (((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2))
          (0, 1 % q.1.1.1, q.1.2)).2.1 < 2 ^ (i * ((encNat q.2).length + 1) + 1) := by
        have hle := h2.trans hpow_le
        have hpos : 0 < 2 ^ (i * ((encNat q.2).length + 1)) := by positivity
        rw [pow_succ]; omega
      have hi1_lt : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
      have hlt1 : (((List.range q.1.1.2).take i).foldl (step (q.1.1.1, q.2))
          (0, 1 % q.1.1.1, q.1.2)).1 <
          2 ^ (i + 1 + ((encNat q.1.2).length + 1) + i * ((encNat q.2).length + 1)) := by
        rw [pow_add, pow_add]
        have hm1 : (i + 1) * (q.1.2 + 1) < 2 ^ (i + 1) * 2 ^ ((encNat q.1.2).length + 1) :=
          Nat.mul_lt_mul_of_lt_of_le' hi1_lt hq_lt (by positivity)
        exact (h1.trans (Nat.mul_le_mul_left _ hpow_le)).trans_lt
          (Nat.mul_lt_mul_of_pos_right hm1 (by positivity))
      have hl1 := encNat_length_le_of_lt_pow hlt1
      have hl2 := encNat_length_le_of_lt_pow hlt2
      have hl3 := encNat_length_le_of_lt_pow hlt3
      simp only [encB, length_encPair]
      have himul : i * ((encNat q.2).length + 1) ≤ q.1.1.2 * ((encNat q.2).length + 1) :=
        Nat.mul_le_mul_right _ hi
      nlinarith)
  exact hfold.fst'

/-- Polynomial-time certificate for `polyPartNat`. -/
theorem computableInPolyTime_polyPartNat :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => polyPartNat q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encNat) encNat) encNat) encNat := by
  let encIn := encPair (encPair (encPair (encPair encUnary encUnary) encNat) encNat) encNat
  have hrU : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) encIn encUnary :=
    (((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
  have hdU : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) encIn encUnary :=
    (((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) encIn encNat :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hz : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.2) encIn encNat :=
    ComputableInPolyTime.snd _ _
  have hx := ComputableInPolyTime.binary_mod' hz hp
  have hq := ComputableInPolyTime.binary_div' hz hp
  have hy := computableInPolyTime_evalBitPolyMod.comp (((hp.prod hdU).prod hc).prod hx)
  have hv := computableInPolyTime_evalCoeffPolyMod.comp (((hp.prod hrU).prod hq).prod hy)
  exact ComputableInPolyTime.binary_mod' hv (unary_to_binary.comp hrU)

/-! ### Section 2: Symbol Encoding `SelectedAlphabet ≃ Fin 128` and Mixed-Radix Bijections -/

/-- Canonical 7-bit encoding of `SelectedAlphabet = Bool × (Fin 6 → Bool)` into `{0, …, 127}`. -/
@[expose] def encodeSym (a : SelectedAlphabet) : ℕ :=
  a.1.toNat + 2 * (a.2 0).toNat + 4 * (a.2 1).toNat + 8 * (a.2 2).toNat +
    16 * (a.2 3).toNat + 32 * (a.2 4).toNat + 64 * (a.2 5).toNat

/-- Canonical 7-bit decoding from `ℕ` to `SelectedAlphabet`. -/
@[expose] def decodeSym (n : ℕ) : SelectedAlphabet :=
  (n.testBit 0, fun k : Fin 6 => n.testBit (k.1 + 1))

theorem encodeSym_lt (a : SelectedAlphabet) : encodeSym a < 128 := by
  unfold encodeSym
  have h0 := Bool.toNat_le a.1
  have h1 := Bool.toNat_le (a.2 0)
  have h2 := Bool.toNat_le (a.2 1)
  have h3 := Bool.toNat_le (a.2 2)
  have h4 := Bool.toNat_le (a.2 3)
  have h5 := Bool.toNat_le (a.2 4)
  have h6 := Bool.toNat_le (a.2 5)
  omega

private theorem testBit_eq_decide_div_mod (n k : ℕ) :
    n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]

theorem decodeSym_encodeSym (a : SelectedAlphabet) : decodeSym (encodeSym a) = a := by
  rcases a with ⟨b, w⟩
  have hb := Bool.toNat_le b
  have h0 := Bool.toNat_le (w 0)
  have h1 := Bool.toNat_le (w 1)
  have h2 := Bool.toNat_le (w 2)
  have h3 := Bool.toNat_le (w 3)
  have h4 := Bool.toNat_le (w 4)
  have h5 := Bool.toNat_le (w 5)
  have hbit : ∀ (x : Bool) (m : ℕ), m = x.toNat → decide (m = 1) = x := by
    intro x m hm; subst hm; cases x <;> rfl
  ext
  · change (encodeSym (b, w)).testBit 0 = b
    rw [testBit_eq_decide_div_mod]
    unfold encodeSym
    dsimp only
    exact hbit b _ (by omega)
  · rename_i k
    change (encodeSym (b, w)).testBit (k.1 + 1) = w k
    rw [testBit_eq_decide_div_mod]
    unfold encodeSym
    fin_cases k
    · exact hbit (w 0) _ (by dsimp only; omega)
    · exact hbit (w 1) _ (by dsimp only; omega)
    · exact hbit (w 2) _ (by dsimp only; omega)
    · exact hbit (w 3) _ (by dsimp only; omega)
    · exact hbit (w 4) _ (by dsimp only; omega)
    · exact hbit (w 5) _ (by dsimp only; omega)

theorem encodeSym_decodeSym {n : ℕ} (hn : n < 128) : encodeSym (decodeSym n) = n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have hdec := decodeSym_encodeSym (decodeSym n)
    cases k with
    | zero => exact congrArg Prod.fst hdec
    | succ k' =>
      have hk6 : k' < 6 := by omega
      exact congrFun (congrArg Prod.snd hdec) ⟨k', hk6⟩
  · have hpow : 128 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 7 ≤ k)
      omega
    rw [Nat.testBit_lt_two_pow ((encodeSym_lt _).trans_le hpow),
      Nat.testBit_lt_two_pow (hn.trans_le hpow)]

/-- Explicit bijection `SelectedAlphabet ≃ Fin 128`. -/
@[expose] def equivSym128 : SelectedAlphabet ≃ Fin 128 where
  toFun a := ⟨encodeSym a, encodeSym_lt a⟩
  invFun n := decodeSym n.1
  left_inv a := decodeSym_encodeSym a
  right_inv n := Fin.ext (encodeSym_decodeSym n.2)

/-- Pair encoding `SelectedAlphabet × SelectedAlphabet → {0, …, 16383}`. -/
@[expose] def encodePairSym (p : SelectedAlphabet × SelectedAlphabet) : ℕ :=
  encodeSym p.1 + 128 * encodeSym p.2

/-- Pair decoding `ℕ → SelectedAlphabet × SelectedAlphabet`. -/
@[expose] def decodePairSym (n : ℕ) : SelectedAlphabet × SelectedAlphabet :=
  (decodeSym (n % 128), decodeSym (n / 128))

theorem encodePairSym_lt (p : SelectedAlphabet × SelectedAlphabet) : encodePairSym p < 16384 := by
  have h1 := encodeSym_lt p.1
  have h2 := encodeSym_lt p.2
  unfold encodePairSym
  omega

theorem decodePairSym_encodePairSym (p : SelectedAlphabet × SelectedAlphabet) :
    decodePairSym (encodePairSym p) = p := by
  unfold decodePairSym encodePairSym
  have h1 := encodeSym_lt p.1
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 128), Nat.div_eq_of_lt h1, zero_add,
    decodeSym_encodeSym, decodeSym_encodeSym]

theorem encodePairSym_decodePairSym {n : ℕ} (hn : n < 16384) :
    encodePairSym (decodePairSym n) = n := by
  unfold encodePairSym decodePairSym
  rw [encodeSym_decodeSym (Nat.mod_lt n (by norm_num)),
    encodeSym_decodeSym (by omega)]
  have := Nat.div_add_mod n 128
  omega

/-- Explicit bijection `SelectedAlphabet × SelectedAlphabet ≃ Fin 16384`. -/
@[expose] def equivPair16384 : SelectedAlphabet × SelectedAlphabet ≃ Fin 16384 where
  toFun p := ⟨encodePairSym p, encodePairSym_lt p⟩
  invFun n := decodePairSym n.1
  left_inv p := decodePairSym_encodePairSym p
  right_inv n := Fin.ext (encodePairSym_decodePairSym n.2)

/-- Polynomial-time certificate for evaluating a `BaseProj` on an integer-coded pair. -/
theorem computableInPolyTime_evalBaseProj :
    ComputableInPolyTime (fun p : BaseProj × ℕ => encodeSym (p.1 (decodePairSym p.2)))
      (encPair encBaseProj encNat) encNat := by
  let encSym : SelectedAlphabet ↪ List Bool := encPair encBool (encPi encBool)
  have hdecSym : ComputableInPolyTime decodeSym encNat encSym := by
    unfold decodeSym
    have hb0 := ComputableInPolyTime.binary_testBit ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0)
    have hvec : ComputableInPolyTime (fun n : ℕ => fun k : Fin 6 => n.testBit (k.1 + 1))
        encNat (encPi encBool) :=
      ComputableInPolyTime.pi fun k =>
        ComputableInPolyTime.binary_testBit ComputableInPolyTime.id'
          (ComputableInPolyTime.const (k.1 + 1))
    exact hb0.prod hvec
  have hdecPair : ComputableInPolyTime decodePairSym encNat (encPair encSym encSym) := by
    unfold decodePairSym
    have hm := ComputableInPolyTime.binary_mod' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 128)
    have hd := ComputableInPolyTime.binary_div' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 128)
    exact (hdecSym.comp hm).prod (hdecSym.comp hd)
  have hval : ComputableInPolyTime (fun p : BaseProj × ℕ => p.1)
      (encPair encBaseProj encNat) (encPi encSym) :=
    ComputableInPolyTime.fst encBaseProj encNat
  have hidx : ComputableInPolyTime (fun p : BaseProj × ℕ => decodePairSym p.2)
      (encPair encBaseProj encNat) (encPair encSym encSym) :=
    hdecPair.comp (ComputableInPolyTime.snd encBaseProj encNat)
  have heval : ComputableInPolyTime (fun p : BaseProj × ℕ => p.1 (decodePairSym p.2))
      (encPair encBaseProj encNat) encSym :=
    ComputableInPolyTime.pi_apply' hval hidx
  have hbitNat : ComputableInPolyTime (fun b : Bool => b.toNat) encBool encNat := .of_finite _
  have hencSym : ComputableInPolyTime encodeSym encSym encNat := by
    have hb0 : ComputableInPolyTime (fun a : SelectedAlphabet => a.1.toNat) encSym encNat :=
      hbitNat.comp (ComputableInPolyTime.fst encBool (encPi (Index := Fin 6) encBool))
    have hwk (k : Fin 6) : ComputableInPolyTime (fun a : SelectedAlphabet => (a.2 k).toNat)
        encSym encNat :=
      hbitNat.comp ((ComputableInPolyTime.pi_apply (Index := Fin 6) encBool k).comp
        (ComputableInPolyTime.snd encBool (encPi (Index := Fin 6) encBool)))
    have h1 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) (hwk 0)
    have h2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) (hwk 1)
    have h3 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 8) (hwk 2)
    have h4 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 16) (hwk 3)
    have h5 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 32) (hwk 4)
    have h6 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 64) (hwk 5)
    have hs1 := ComputableInPolyTime.binary_add' hb0 h1
    have hs2 := ComputableInPolyTime.binary_add' hs1 h2
    have hs3 := ComputableInPolyTime.binary_add' hs2 h3
    have hs4 := ComputableInPolyTime.binary_add' hs3 h4
    have hs5 := ComputableInPolyTime.binary_add' hs4 h5
    exact ComputableInPolyTime.binary_add' hs5 h6
  exact hencSym.comp heval

/-- Base-`b` encoding of `f : Fin L → Fin b` (least-significant digit at index `0`). -/
@[expose] def digitsEncode (b : ℕ) : ∀ L : ℕ, (Fin L → Fin b) → ℕ
  | 0, _ => 0
  | L + 1, f => (f 0).1 + b * digitsEncode b L (fun k => f k.succ)

theorem digitsEncode_lt {b : ℕ} (hb : 0 < b) :
    ∀ (L : ℕ) (f : Fin L → Fin b), digitsEncode b L f < b ^ L
  | 0, _ => by simp [digitsEncode]
  | L + 1, f => by
    have ih := digitsEncode_lt hb L (fun k => f k.succ)
    unfold digitsEncode
    rw [pow_succ']
    have h0 : (f 0).1 < b := (f 0).2
    nlinarith

theorem digitsEncode_div_mod {b : ℕ} (hb : 0 < b) :
    ∀ (L : ℕ) (f : Fin L → Fin b) (t : Fin L),
      (digitsEncode b L f / b ^ t.1) % b = (f t).1
  | 0, _, t => t.elim0
  | L + 1, f, t => by
    refine Fin.cases ?_ (fun t' => ?_) t
    · simp [digitsEncode, Nat.mod_eq_of_lt (f 0).2]
    · simp only [digitsEncode, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (f 0).2, zero_add]
      exact digitsEncode_div_mod hb L (fun k => f k.succ) t'

theorem digitsEncode_sum (b : ℕ) :
    ∀ (L : ℕ) (f : Fin L → Fin b),
      digitsEncode b L f = ∑ t : Fin L, (f t).1 * b ^ t.1
  | 0, _ => by simp [digitsEncode]
  | L + 1, f => by
    rw [digitsEncode, Fin.sum_univ_succ, digitsEncode_sum b L (fun k => f k.succ),
      Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring

/-- Base-`b` decoding `Fin (b ^ L) → (Fin L → Fin b)`. -/
@[expose] def digitsDecode (b L : ℕ) (hb : 0 < b) (n : Fin (b ^ L)) (t : Fin L) : Fin b :=
  ⟨(n.1 / b ^ t.1) % b, Nat.mod_lt _ hb⟩

theorem digitsEncode_digitsDecode {b : ℕ} (hb : 0 < b) :
    ∀ (L : ℕ) (n : Fin (b ^ L)), digitsEncode b L (digitsDecode b L hb n) = n.1
  | 0, n => by
    have hn : n.1 < 1 := by simpa [pow_zero] using n.2
    simp [digitsEncode]
    omega
  | L + 1, n => by
    have hdiv_lt : n.1 / b < b ^ L := by
      have hn : n.1 < b * b ^ L := by simpa [pow_succ'] using n.2
      exact Nat.div_lt_of_lt_mul hn
    have ih := digitsEncode_digitsDecode hb L ⟨n.1 / b, hdiv_lt⟩
    unfold digitsEncode
    have h0 : (digitsDecode b (L + 1) hb n 0).1 = n.1 % b := by simp [digitsDecode]
    have htail : (fun k : Fin L => digitsDecode b (L + 1) hb n k.succ) =
        digitsDecode b L hb ⟨n.1 / b, hdiv_lt⟩ := by
      funext k
      ext
      simp only [digitsDecode, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [h0, htail, ih]
    dsimp only
    rw [add_comm]
    exact Nat.div_add_mod n.1 b

/-- Explicit bijection `(Fin L → Fin b) ≃ Fin (b ^ L)` for any `b > 0`. -/
@[expose] def equivDigits (b L : ℕ) (hb : 0 < b) : (Fin L → Fin b) ≃ Fin (b ^ L) where
  toFun f := ⟨digitsEncode b L f, digitsEncode_lt hb L f⟩
  invFun n := digitsDecode b L hb n
  left_inv f := funext fun t => Fin.ext (digitsEncode_div_mod hb L f t)
  right_inv n := Fin.ext (digitsEncode_digitsDecode hb L n)

/-- Underlying natural number of `equivDigits b L hb f`. -/
theorem equivDigits_val (b L : ℕ) (hb : 0 < b) (f : Fin L → Fin b) :
    (equivDigits b L hb f).1 = digitsEncode b L f := by rfl

/-- Count of positions `s < m` where `w s = b`. -/
@[expose] def countBitBefore {L : ℕ} (w : Fin L → Bool) (b : Bool) (m : ℕ) : ℕ :=
  ((List.range m).filter fun s => if h : s < L then w ⟨s, h⟩ == b else false).length

theorem countBitBefore_zero {L : ℕ} (w : Fin L → Bool) (b : Bool) :
    countBitBefore w b 0 = 0 := by
  simp [countBitBefore]

theorem countBitBefore_succ {L : ℕ} (w : Fin L → Bool) (b : Bool) {m : ℕ} (hm : m < L) :
    countBitBefore w b (m + 1) = countBitBefore w b m + if w ⟨m, hm⟩ = b then 1 else 0 := by
  unfold countBitBefore
  rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  simp only [dite_eq_left hm]
  by_cases h : w ⟨m, hm⟩ = b <;> simp [h]

theorem countBitBefore_full {L : ℕ} (w : Fin L → Bool) (b : Bool) :
    countBitBefore w b L = (Finset.univ.filter fun t : Fin L => w t = b).card := by
  unfold countBitBefore
  have hnodup : ((List.range L).filter fun s => if h : s < L then w ⟨s, h⟩ == b else false).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hmap : (Finset.univ.filter fun t : Fin L => w t = b).image Fin.val =
      ((List.range L).filter fun s => if h : s < L then w ⟨s, h⟩ == b else false).toFinset := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.2, by simp [ht]⟩
    · rintro ⟨hs, hcond⟩
      refine ⟨⟨s, hs⟩, ?_, rfl⟩
      simpa [dite_eq_left hs] using hcond
  rw [← hmap, Finset.card_image_of_injective _ Fin.val_injective]

theorem countBitBefore_lt_of_eq {L : ℕ} (w : Fin L → Bool) (b : Bool) {t : Fin L}
    (ht : w t = b) :
    countBitBefore w b t.1 < (Finset.univ.filter fun s : Fin L => w s = b).card := by
  rw [← countBitBefore_full]
  have hmono : ∀ m₁ m₂, m₁ ≤ m₂ → countBitBefore w b m₁ ≤ countBitBefore w b m₂ := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step k _ ih =>
      unfold countBitBefore
      rw [List.range_succ, List.filter_append, List.length_append]
      exact ih.trans (Nat.le_add_right _ _)
  have hsucc := countBitBefore_succ w b t.2
  rw [ite_eq_left ht] at hsucc
  have hle := hmono (t.1 + 1) L t.2
  omega

/-- Strict monotonicity of `countBitBefore w b` on positions where `w t = b`. -/
theorem countBitBefore_injOn {L : ℕ} (w : Fin L → Bool) (b : Bool)
    {t₁ t₂ : Fin L} (h₁ : w t₁ = b) (h₂ : w t₂ = b)
    (heq : countBitBefore w b t₁.1 = countBitBefore w b t₂.1) : t₁ = t₂ := by
  have hmono : ∀ m₁ m₂, m₁ ≤ m₂ → countBitBefore w b m₁ ≤ countBitBefore w b m₂ := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step k _ ih =>
      unfold countBitBefore
      rw [List.range_succ, List.filter_append, List.length_append]
      exact ih.trans (Nat.le_add_right _ _)
  rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq' | hgt
  · have hsucc := countBitBefore_succ w b t₁.2
    rw [ite_eq_left h₁] at hsucc
    have hle := hmono (t₁.1 + 1) t₂.1 hlt
    omega
  · exact Fin.ext heq'
  · have hsucc := countBitBefore_succ w b t₂.2
    rw [ite_eq_left h₂] at hsucc
    have hle := hmono (t₂.1 + 1) t₁.1 hgt
    omega

/-- Explicit bijection between `t : Fin L ↦ BoolChoice (w t) (Fin a) (Fin b)` and
`Fin (a ^ Lh * b ^ Lh)` whenever `w` has exactly `Lh` `false` and `Lh` `true` entries,
matching the sequential mixed-radix extraction of `hcFold`. -/
noncomputable def equivBoolChoiceCode {L Lh a b : ℕ} (w : Fin L → Bool)
    (ha : 0 < a) (hb : 0 < b)
    (hF : (Finset.univ.filter fun t : Fin L => w t = false).card = Lh)
    (hT : (Finset.univ.filter fun t : Fin L => w t = true).card = Lh) :
    ((t : Fin L) → BoolChoice (w t) (Fin a) (Fin b)) ≃ Fin (a ^ Lh * b ^ Lh) := by
  classical
  let eF : {t : Fin L // w t = false} ≃ Fin Lh :=
    Equiv.ofBijective
      (fun t => ⟨countBitBefore w false t.1.1, hF ▸ countBitBefore_lt_of_eq w false t.2⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun t₁ t₂ h => Subtype.ext (countBitBefore_injOn w false t₁.2 t₂.2 (congrArg Fin.val h)),
          by simp [Fintype.card_subtype, hF]⟩)
  let eT : {t : Fin L // w t = true} ≃ Fin Lh :=
    Equiv.ofBijective
      (fun t => ⟨countBitBefore w true t.1.1, hT ▸ countBitBefore_lt_of_eq w true t.2⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun t₁ t₂ h => Subtype.ext (countBitBefore_injOn w true t₁.2 t₂.2 (congrArg Fin.val h)),
          by simp [Fintype.card_subtype, hT]⟩)
  let eSplit : ((t : Fin L) → BoolChoice (w t) (Fin a) (Fin b)) ≃
      (Fin Lh → Fin a) × (Fin Lh → Fin b) :=
    { toFun := fun f =>
        (fun k => (f (eF.symm k).1).toLeft (eF.symm k).2,
         fun k => (f (eT.symm k).1).toRight (eT.symm k).2)
      invFun := fun p t =>
        if h : w t = false then
          BoolChoice.ofLeft h (p.1 (eF ⟨t, h⟩))
        else
          BoolChoice.ofRight (Bool.eq_true_of_not_eq_false h)
            (p.2 (eT ⟨t, Bool.eq_true_of_not_eq_false h⟩))
      left_inv := fun f => by
        have hofL : ∀ {c : Bool} (hc : c = false) (x : BoolChoice c (Fin a) (Fin b)),
            BoolChoice.ofLeft hc (x.toLeft hc) = x := by rintro _ rfl x; rfl
        have hofR : ∀ {c : Bool} (hc : c = true) (x : BoolChoice c (Fin a) (Fin b)),
            BoolChoice.ofRight hc (x.toRight hc) = x := by rintro _ rfl x; rfl
        funext t
        dsimp only
        by_cases h : w t = false
        · rw [dite_eq_left h]
          have hsymm : eF.symm (eF ⟨t, h⟩) = ⟨t, h⟩ := eF.symm_apply_apply _
          rw [hsymm]
          exact hofL h (f t)
        · rw [dite_eq_right h]
          have ht : w t = true := Bool.eq_true_of_not_eq_false h
          have hsymm : eT.symm (eT ⟨t, ht⟩) = ⟨t, ht⟩ := eT.symm_apply_apply _
          rw [hsymm]
          exact hofR ht (f t)
      right_inv := fun ⟨pL, pR⟩ => by
        have htoL : ∀ {c : Bool} (hc : c = false) (x : Fin a),
            (BoolChoice.ofLeft (β := Fin b) hc x).toLeft hc = x := by rintro _ rfl x; rfl
        have htoR : ∀ {c : Bool} (hc : c = true) (y : Fin b),
            (BoolChoice.ofRight (α := Fin a) hc y).toRight hc = y := by rintro _ rfl y; rfl
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
        · have h := (eF.symm k).2
          dsimp only
          rw [dite_eq_left h, htoL, eF.apply_symm_apply]
        · have h := (eT.symm k).2
          have hnf : ¬ w (eT.symm k).1 = false := by rw [h]; decide
          dsimp only
          rw [dite_eq_right hnf, htoR, eT.apply_symm_apply] }
  let ePair : Fin (a ^ Lh) × Fin (b ^ Lh) ≃ Fin (a ^ Lh * b ^ Lh) :=
    { toFun := fun p => ⟨p.1.1 + a ^ Lh * p.2.1, by
        have h1 := p.1.2
        have h2 : p.2.1 + 1 ≤ b ^ Lh := p.2.2
        have ha_pos : 0 < a ^ Lh := Nat.pow_pos ha
        nlinarith⟩
      invFun := fun n =>
        (⟨n.1 % a ^ Lh, Nat.mod_lt _ (Nat.pow_pos ha)⟩,
         ⟨n.1 / a ^ Lh, Nat.div_lt_of_lt_mul n.2⟩)
      left_inv := fun ⟨x, y⟩ => by
        have ha_pos : 0 < a ^ Lh := Nat.pow_pos ha
        ext
        · simp [Nat.mod_eq_of_lt x.2]
        · simp [Nat.add_mul_div_left _ _ ha_pos, Nat.div_eq_of_lt x.2]
      right_inv := fun n => by
        ext
        dsimp only
        rw [add_comm]
        exact Nat.div_add_mod n.1 (a ^ Lh) }
  exact eSplit.trans ((Equiv.prodCongr (equivDigits a Lh ha) (equivDigits b Lh hb)).trans ePair)

/-- Characterization of `equivBoolChoiceCode` on `false` and `true` coordinates. -/
theorem equivBoolChoiceCode_coord {L Lh a b : ℕ} (w : Fin L → Bool)
    (ha : 0 < a) (hb : 0 < b)
    (hF : (Finset.univ.filter fun t : Fin L => w t = false).card = Lh)
    (hT : (Finset.univ.filter fun t : Fin L => w t = true).card = Lh)
    (f : (t : Fin L) → BoolChoice (w t) (Fin a) (Fin b)) (t : Fin L) :
    let code := (equivBoolChoiceCode w ha hb hF hT f).1
    let cL := code % a ^ Lh
    let cR := code / a ^ Lh
    (∀ ht : w t = false, (cL / a ^ countBitBefore w false t.1) % a = ((f t).toLeft ht).1) ∧
    (∀ ht : w t = true, (cR / b ^ countBitBefore w true t.1) % b = ((f t).toRight ht).1) := by
  classical
  dsimp only [equivBoolChoiceCode, Equiv.trans_apply, equivDigits]
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk]
  have ha_pos : 0 < a ^ Lh := Nat.pow_pos ha
  set fL : Fin Lh → Fin a := fun k => (f ((Equiv.ofBijective
    (fun t : {t : Fin L // w t = false} =>
      (⟨countBitBefore w false t.1.1, hF ▸ countBitBefore_lt_of_eq w false t.2⟩ : Fin Lh))
    _).symm k).1).toLeft _
  set fR : Fin Lh → Fin b := fun k => (f ((Equiv.ofBijective
    (fun t : {t : Fin L // w t = true} =>
      (⟨countBitBefore w true t.1.1, hT ▸ countBitBefore_lt_of_eq w true t.2⟩ : Fin Lh))
    _).symm k).1).toRight _
  have hltL : digitsEncode a Lh fL < a ^ Lh := digitsEncode_lt ha Lh fL
  have hcL : (digitsEncode a Lh fL + a ^ Lh * digitsEncode b Lh fR) % a ^ Lh =
      digitsEncode a Lh fL := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltL]
  have hcR : (digitsEncode a Lh fL + a ^ Lh * digitsEncode b Lh fR) / a ^ Lh =
      digitsEncode b Lh fR := by
    rw [Nat.add_mul_div_left _ _ ha_pos, Nat.div_eq_of_lt hltL, zero_add]
  have hbijF : Function.Bijective (fun s : {s : Fin L // w s = false} =>
      (⟨countBitBefore w false s.1.1, hF ▸ countBitBefore_lt_of_eq w false s.2⟩ : Fin Lh)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun t₁ t₂ h => Subtype.ext (countBitBefore_injOn w false t₁.2 t₂.2 (congrArg Fin.val h)),
        by simp [Fintype.card_subtype, hF]⟩
  have hbijT : Function.Bijective (fun s : {s : Fin L // w s = true} =>
      (⟨countBitBefore w true s.1.1, hT ▸ countBitBefore_lt_of_eq w true s.2⟩ : Fin Lh)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun t₁ t₂ h => Subtype.ext (countBitBefore_injOn w true t₁.2 t₂.2 (congrArg Fin.val h)),
        by simp [Fintype.card_subtype, hT]⟩
  constructor
  · intro ht
    rw [hcL]
    let k : Fin Lh := ⟨countBitBefore w false t.1, hF ▸ countBitBefore_lt_of_eq w false ht⟩
    have hd := digitsEncode_div_mod ha Lh fL k
    change (digitsEncode a Lh fL / a ^ k.1) % a = _
    rw [hd]
    dsimp only [fL]
    have hsymm : (Equiv.ofBijective _ hbijF).symm k = ⟨t, ht⟩ := by
      apply (Equiv.ofBijective _ hbijF).injective
      rw [Equiv.apply_symm_apply]
      rfl
    have hcongr : ∀ (p q : {s : Fin L // w s = false}),
        p = q → ((f p.1).toLeft p.2).1 = ((f q.1).toLeft q.2).1 := by rintro p _ rfl; rfl
    exact hcongr _ ⟨t, ht⟩ hsymm
  · intro ht
    rw [hcR]
    let k : Fin Lh := ⟨countBitBefore w true t.1, hT ▸ countBitBefore_lt_of_eq w true ht⟩
    have hd := digitsEncode_div_mod hb Lh fR k
    change (digitsEncode b Lh fR / b ^ k.1) % b = _
    rw [hd]
    dsimp only [fR]
    have hsymm : (Equiv.ofBijective _ hbijT).symm k = ⟨t, ht⟩ := by
      apply (Equiv.ofBijective _ hbijT).injective
      rw [Equiv.apply_symm_apply]
      rfl
    have hcongr : ∀ (p q : {s : Fin L // w s = true}),
        p = q → ((f p.1).toRight p.2).1 = ((f q.1).toRight q.2).1 := by rintro p _ rfl; rfl
    exact hcongr _ ⟨t, ht⟩ hsymm


end Papers.arxiv_1309_4602
