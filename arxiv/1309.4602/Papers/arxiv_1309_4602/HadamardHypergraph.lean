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
public import CslibFrontier.Computability.PCP.ParallelRepetition
public import Mathlib.Data.Nat.Log
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Event
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh-Hadamard `r`-Prover Hypergraph Game (Appendix A)

This module formalizes **Appendix A** (`sec:labelcover`, Feige's `r`-prover Walsh-Hadamard game,
Lemma 2.3.1 analog) of `arXiv:1309.4602` for any biregular 2-prover projection game.

## Main definitions

* `Papers.arxiv_1309_4602.bitInnerProd`, `Papers.arxiv_1309_4602.hadamardBlockMult`,
  `Papers.arxiv_1309_4602.hadamardBits`, `Papers.arxiv_1309_4602.hadamardHalfLen`,
  `Papers.arxiv_1309_4602.hadamardLen`, `Papers.arxiv_1309_4602.codewordBit`: balanced
  Walsh-Hadamard `r`-prover codewords of length `L = O(r)` with exact `L / 2` zeros/ones and
  exact `L / 4` `(false, true)` disagreements per distinct pair.
* `Papers.arxiv_1309_4602.BiregularProjGame`,
  `Papers.arxiv_1309_4602.BiregularProjGame.hadamardHypergraph`: general biregular 2-prover
  projection game and its `r`-prover Walsh-Hadamard `HypergraphLabelCover r`.

## Main results

* `Papers.arxiv_1309_4602.card_codewordBit_eq`,
  `Papers.arxiv_1309_4602.card_codewordBit_disagree`: exact Hadamard balance & disagreement.
* `Papers.arxiv_1309_4602.BiregularProjGame.hadamardHypergraph_isRegular`,
  `Papers.arxiv_1309_4602.BiregularProjGame.hadamardHypergraph_completeness`,
  `Papers.arxiv_1309_4602.BiregularProjGame.hadamardHypergraph_soundness`: Appendix A
  regularity, completeness, and weak soundness reduction to parallel repetition of the base game.
-/

public section

namespace Papers.arxiv_1309_4602

open Finset Cslib Cslib.PCP

/-! ### Section 1: Walsh-Hadamard `r`-Prover Code -/

/-- Binary inner product `⟨a, x⟩ mod 2` over the lowest `k` bits. -/
@[expose] def bitInnerProd (k a x : ℕ) : Bool :=
  (List.range k).foldl (fun acc i => xor acc (a.testBit i && x.testBit i)) false

private theorem bitInnerProd_succ (k a x : ℕ) :
    bitInnerProd (k + 1) a x = xor (bitInnerProd k a x) (a.testBit k && x.testBit k) := by
  simp [bitInnerProd, List.range_succ, List.foldl_append]

private theorem bitInnerProd_zero_right (k a : ℕ) : bitInnerProd k a 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bitInnerProd_succ, ih]

/-- Linearity of `bitInnerProd` with respect to bitwise XOR. -/
theorem bitInnerProd_xor (k a x y : ℕ) :
    bitInnerProd k a (x ^^^ y) = xor (bitInnerProd k a x) (bitInnerProd k a y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bitInnerProd_succ, bitInnerProd_succ, bitInnerProd_succ, ih, Nat.testBit_xor]
    cases bitInnerProd k a x <;> cases bitInnerProd k a y <;>
      cases a.testBit k <;> cases x.testBit k <;> cases y.testBit k <;> rfl

/-- Evaluating `bitInnerProd k a` on the single-bit mask `2 ^ i` reads bit `i` of `a`. -/
theorem bitInnerProd_two_pow (k a i : ℕ) (hi : i < k) :
    bitInnerProd k a (2 ^ i) = a.testBit i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bitInnerProd_succ]
    by_cases hlt : i < k
    · rw [ih hlt, Nat.testBit_two_pow, decide_eq_false (by omega : i ≠ k)]
      simp
    · have heq : i = k := by omega
      subst heq
      have hlow : bitInnerProd i a (2 ^ i) = false := by
        have hzero : ∀ m ≤ i, bitInnerProd m a (2 ^ i) = false := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [bitInnerProd_succ, ihm (by omega), Nat.testBit_two_pow,
              decide_eq_false (by omega : i ≠ m)]
            simp
        exact hzero i le_rfl
      rw [hlow, Nat.testBit_two_pow, decide_eq_true rfl]
      cases a.testBit i <;> rfl

/-- Any nonzero `a < 2 ^ k` has some bit index `i < k` set to `true`. -/
private theorem exists_testBit_lt {k a : ℕ} (ha0 : a ≠ 0) (ha : a < 2 ^ k) :
    ∃ i < k, a.testBit i = true := by
  by_contra hnone
  push Not at hnone
  apply ha0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < k
  · exact Bool.eq_false_iff.mpr (hnone i hi)
  · exact Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- For any nonzero `a < 2 ^ k`, `bitInnerProd k a` is balanced on `Fin (2 ^ k)`. -/
theorem card_bitInnerProd_eq {k a : ℕ} (ha0 : a ≠ 0) (ha : a < 2 ^ k) (hk : 1 ≤ k) (b : Bool) :
    (Finset.univ.filter fun x : Fin (2 ^ k) => bitInnerProd k a x.1 = b).card = 2 ^ (k - 1) := by
  obtain ⟨i₀, hi₀, hbit⟩ := exists_testBit_lt ha0 ha
  have h2lt : 2 ^ i₀ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hi₀
  let flip : Fin (2 ^ k) → Fin (2 ^ k) := fun x => ⟨x.1 ^^^ 2 ^ i₀, Nat.xor_lt_two_pow x.2 h2lt⟩
  have hflip_inv : ∀ x, flip (flip x) = x := fun x =>
    Fin.ext (by simp [flip, Nat.xor_assoc, Nat.xor_self])
  have hflip_val : ∀ x, bitInnerProd k a (flip x).1 = !(bitInnerProd k a x.1) := fun x => by
    dsimp only [flip]
    rw [bitInnerProd_xor, bitInnerProd_two_pow k a i₀ hi₀, hbit]
    cases bitInnerProd k a x.1 <;> rfl
  have hcard_eq :
      (Finset.univ.filter fun x : Fin (2 ^ k) => bitInnerProd k a x.1 = false).card =
      (Finset.univ.filter fun x : Fin (2 ^ k) => bitInnerProd k a x.1 = true).card := by
    refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hflip_val, hx]; rfl
    · intro x _ y _ hxy
      simpa [hflip_inv] using congrArg flip hxy
    · intro y hy
      refine ⟨flip y, ?_, hflip_inv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hflip_val, hy]; rfl
  have hsum : (Finset.univ.filter fun x : Fin (2 ^ k) => bitInnerProd k a x.1 = false).card +
      (Finset.univ.filter fun x : Fin (2 ^ k) => bitInnerProd k a x.1 = true).card = 2 ^ k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ k))))
      (fun x => bitInnerProd k a x.1 = false)
    have hnot : (Finset.univ.filter fun x : Fin (2 ^ k) => ¬ bitInnerProd k a x.1 = false) =
        Finset.univ.filter fun x : Fin (2 ^ k) => bitInnerProd k a x.1 = true := by
      ext x; simp
    rw [hnot, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk' : k = k - 1 + 1 := by omega
    conv_lhs => rw [hk', pow_succ, Nat.mul_comm]
  cases b <;> omega

/-- For any distinct nonzero `a, b < 2 ^ k`, each pair `(ba, bb)` occurs on exactly `2 ^ (k - 2)`
inputs `x : Fin (2 ^ k)`. -/
theorem card_bitInnerProd_pair {k a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hk : 2 ≤ k) (ba bb : Bool) :
    (Finset.univ.filter fun x : Fin (2 ^ k) =>
      bitInnerProd k a x.1 = ba ∧ bitInnerProd k b x.1 = bb).card = 2 ^ (k - 2) := by
  have hxor_ne : a ^^^ b ≠ 0 := by
    intro h
    apply hab
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (·.testBit i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha_i : a.testBit i <;> cases hb_i : b.testBit i <;> simp_all
  obtain ⟨i₁, hi₁, hdiff⟩ := exists_testBit_lt hxor_ne (Nat.xor_lt_two_pow ha hb)
  obtain ⟨i₂, hi₂, ha2⟩ := exists_testBit_lt ha0 ha
  obtain ⟨i₃, hi₃, hb3⟩ := exists_testBit_lt hb0 hb
  have hm₁ : 2 ^ i₁ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hi₁
  have hm₂ : 2 ^ i₂ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hi₂
  have hm₃ : 2 ^ i₃ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hi₃
  have hmasks : ∃ ma mb, ma < 2 ^ k ∧ mb < 2 ^ k ∧
      bitInnerProd k a ma = true ∧ bitInnerProd k b ma = false ∧
      bitInnerProd k a mb = false ∧ bitInnerProd k b mb = true := by
    rw [Nat.testBit_xor] at hdiff
    cases ha1 : a.testBit i₁ <;> cases hb1 : b.testBit i₁
    · simp [ha1, hb1] at hdiff
    · cases hb2 : b.testBit i₂
      · refine ⟨2 ^ i₂, 2 ^ i₁, hm₂, hm₁, ?_, ?_, ?_, ?_⟩ <;>
          simp [bitInnerProd_two_pow, hi₁, hi₂, ha1, hb1, ha2, hb2]
      · refine ⟨2 ^ i₂ ^^^ 2 ^ i₁, 2 ^ i₁, Nat.xor_lt_two_pow hm₂ hm₁, hm₁, ?_, ?_, ?_, ?_⟩ <;>
          simp [bitInnerProd_xor, bitInnerProd_two_pow, hi₁, hi₂, ha1, hb1, ha2, hb2]
    · cases ha3 : a.testBit i₃
      · refine ⟨2 ^ i₁, 2 ^ i₃, hm₁, hm₃, ?_, ?_, ?_, ?_⟩ <;>
          simp [bitInnerProd_two_pow, hi₁, hi₃, ha1, hb1, ha3, hb3]
      · refine ⟨2 ^ i₁, 2 ^ i₃ ^^^ 2 ^ i₁, hm₁, Nat.xor_lt_two_pow hm₃ hm₁, ?_, ?_, ?_, ?_⟩ <;>
          simp [bitInnerProd_xor, bitInnerProd_two_pow, hi₁, hi₃, ha1, hb1, ha3, hb3]
    · simp [ha1, hb1] at hdiff
  obtain ⟨ma, mb, hma_lt, hmb_lt, hama, hbma, hamb, hbmb⟩ := hmasks
  let Q (u v : Bool) : Finset (Fin (2 ^ k)) :=
    Finset.univ.filter fun x => bitInnerProd k a x.1 = u ∧ bitInnerProd k b x.1 = v
  have hbij_a : ∀ v : Bool, (Q false v).card = (Q true v).card := by
    intro v
    let f : Fin (2 ^ k) → Fin (2 ^ k) := fun x => ⟨x.1 ^^^ ma, Nat.xor_lt_two_pow x.2 hma_lt⟩
    have hinv : ∀ x, f (f x) = x := fun x => Fin.ext (by simp [f, Nat.xor_assoc, Nat.xor_self])
    refine Finset.card_bij (fun x _ => f x) ?_ (fun x _ y _ h => by simpa [hinv] using congrArg f h)
      ?_
    · intro x hx
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [f, bitInnerProd_xor, hama, hbma, hx.1, hx.2]
    · intro y hy
      refine ⟨f y, ?_, hinv y⟩
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp [f, bitInnerProd_xor, hama, hbma, hy.1, hy.2]
  have hbij_b : ∀ u : Bool, (Q u false).card = (Q u true).card := by
    intro u
    let g : Fin (2 ^ k) → Fin (2 ^ k) := fun x => ⟨x.1 ^^^ mb, Nat.xor_lt_two_pow x.2 hmb_lt⟩
    have hinv : ∀ x, g (g x) = x := fun x => Fin.ext (by simp [g, Nat.xor_assoc, Nat.xor_self])
    refine Finset.card_bij (fun x _ => g x) ?_ (fun x _ y _ h => by simpa [hinv] using congrArg g h)
      ?_
    · intro x hx
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [g, bitInnerProd_xor, hamb, hbmb, hx.1, hx.2]
    · intro y hy
      refine ⟨g y, ?_, hinv y⟩
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp [g, bitInnerProd_xor, hamb, hbmb, hy.1, hy.2]
  have hsum_false : (Q false false).card + (Q false true).card = 2 ^ (k - 1) := by
    have h1 := card_bitInnerProd_eq ha0 ha (by omega) false
    have hdisj : Disjoint (Q false false) (Q false true) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Q, Finset.mem_filter] at h1 h2
      rw [h1.2.2] at h2
      exact Bool.false_ne_true h2.2.2
    have hunion : Q false false ∪ Q false true =
        Finset.univ.filter fun x : Fin (2 ^ k) => bitInnerProd k a x.1 = false := by
      ext x
      simp only [Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases bitInnerProd k b x.1 <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, h1]
  have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have hk' : k - 1 = k - 2 + 1 := by omega
    conv_lhs => rw [hk', pow_succ, Nat.mul_comm]
  have hqff : (Q false false).card = 2 ^ (k - 2) := by
    have := hbij_b false
    omega
  have hqft : (Q false true).card = 2 ^ (k - 2) := by rw [← hbij_b false, hqff]
  have hqtf : (Q true false).card = 2 ^ (k - 2) := by rw [← hbij_a false, hqff]
  have hqtt : (Q true true).card = 2 ^ (k - 2) := by rw [← hbij_a true, hqft]
  cases ba <;> cases bb <;> assumption

/-- Fixed positive repetition multiplier `M₁ = 63 * 2^664` chosen so that Holenstein's parallel
repetition bound on `M₁` rounds of our base PCP game is at most `1 / 8 = 2 ^ (-3)`. Kept
irreducible so elaboration never unfolds `2 ^ 664`. -/
irreducible_def hadamardBlockMult : ℕ := 63 * 2 ^ 664

theorem hadamardBlockMult_pos : 0 < hadamardBlockMult := by
  rw [hadamardBlockMult_def]
  positivity

/-- Number of bits `k = ⌈log₂ (r + 1)⌉` for the Walsh-Hadamard block of `r` provers. -/
@[expose] def hadamardBits (r : ℕ) : ℕ := Nat.clog 2 (r + 1)

/-- Formula for `hadamardBits r`. -/
theorem hadamardBits_eq_clog (r : ℕ) : hadamardBits r = Nat.clog 2 (r + 1) := by rfl

theorem r_lt_two_pow_hadamardBits (r : ℕ) : r + 1 ≤ 2 ^ hadamardBits r :=
  Nat.le_pow_clog (by norm_num) (r + 1)

theorem two_le_hadamardBits {r : ℕ} (hr : 2 ≤ r) : 2 ≤ hadamardBits r := by
  by_contra h
  have hle : hadamardBits r ≤ 1 := by omega
  have hpow := (r_lt_two_pow_hadamardBits r).trans (Nat.pow_le_pow_right (by norm_num) hle)
  omega

theorem two_pow_hadamardBits_le {r : ℕ} (hr : 2 ≤ r) : 2 ^ hadamardBits r ≤ 2 * r := by
  have hk := two_le_hadamardBits hr
  have hlt : 2 ^ (hadamardBits r - 1) < r + 1 := by
    by_contra h
    have hle : hadamardBits r ≤ hadamardBits r - 1 := by
      have h' : r + 1 ≤ 2 ^ (Nat.clog 2 (r + 1) - 1) := by
        change r + 1 ≤ 2 ^ (hadamardBits r - 1)
        omega
      exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr h'
    omega
  have hpow : 2 ^ hadamardBits r = 2 * 2 ^ (hadamardBits r - 1) := by
    have h1 : hadamardBits r = hadamardBits r - 1 + 1 := by omega
    conv_lhs => rw [h1, pow_succ, Nat.mul_comm]
  omega

/-- Half-length `2 * M₁ * 2^k` and full codeword length `L = 4 * M₁ * 2^k` (for any repetition
multiplier `M₁`). -/
@[expose] def hadamardHalfLen (M₁ r : ℕ) : ℕ := 2 * M₁ * 2 ^ hadamardBits r

/-- Formula for `hadamardHalfLen M₁ r`. -/
theorem hadamardHalfLen_eq_mul (M₁ r : ℕ) :
    hadamardHalfLen M₁ r = 2 * M₁ * 2 ^ hadamardBits r := by rfl

/-- Full codeword length `L = 4 * M₁ * 2^k = 2 * hadamardHalfLen M₁ r`. -/
@[expose] def hadamardLen (M₁ r : ℕ) : ℕ := 4 * M₁ * 2 ^ hadamardBits r

/-- Formula for `hadamardLen M₁ r`. -/
theorem hadamardLen_eq_mul (M₁ r : ℕ) :
    hadamardLen M₁ r = 4 * M₁ * 2 ^ hadamardBits r := by rfl

/-- Exact relation `2 * hadamardHalfLen M₁ r = hadamardLen M₁ r`. -/
theorem two_mul_hadamardHalfLen (M₁ r : ℕ) :
    2 * hadamardHalfLen M₁ r = hadamardLen M₁ r := by
  unfold hadamardHalfLen hadamardLen; ring

theorem hadamardLen_le (M₁ : ℕ) {r : ℕ} (hr : 2 ≤ r) : hadamardLen M₁ r ≤ 8 * M₁ * r := by
  have hpow := two_pow_hadamardBits_le hr
  unfold hadamardLen
  calc 4 * M₁ * 2 ^ hadamardBits r
      ≤ 4 * M₁ * (2 * r) := Nat.mul_le_mul_left _ hpow
    _ = 8 * M₁ * r := by ring

/-- The `t`-th bit of prover `j`'s Walsh-Hadamard codeword (`M₀ = 4 * M₁` repeated blocks). -/
@[expose] def codewordBit (M₁ r : ℕ) (j : Fin r) (t : Fin (hadamardLen M₁ r)) : Bool :=
  bitInnerProd (hadamardBits r) (j.1 + 1) (t.1 % 2 ^ hadamardBits r)

private def divModEquiv (a b : ℕ) (hb : 0 < b) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.1 * b + p.2.1, by
    have h1 : p.1.1 + 1 ≤ a := p.1.2
    have h2 : p.2.1 < b := p.2.2
    nlinarith⟩
  invFun t := (⟨t.1 / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_le t.2 (Nat.mul_comm a b).le)⟩,
    ⟨t.1 % b, Nat.mod_lt _ hb⟩)
  left_inv p := by
    ext
    · change (p.1.1 * b + p.2.1) / b = p.1.1
      rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.2, Nat.add_zero]
    · change (p.1.1 * b + p.2.1) % b = p.2.1
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv t := by
    ext
    change t.1 / b * b + t.1 % b = t.1
    rw [Nat.mul_comm]
    exact Nat.div_add_mod t.1 b

/-- Exact balance: each prover's codeword has `hadamardHalfLen M₁ r` zeros and `hadamardHalfLen`
ones. -/
theorem card_codewordBit_eq (M₁ : ℕ) {r : ℕ} (hr : 2 ≤ r) (j : Fin r) (b : Bool) :
    (Finset.univ.filter fun t : Fin (hadamardLen M₁ r) => codewordBit M₁ r j t = b).card =
      hadamardHalfLen M₁ r := by
  set B := 2 ^ hadamardBits r
  have hB_pos : 0 < B := Nat.pow_pos (by norm_num)
  let e : Fin (4 * M₁) × Fin B ≃ Fin (hadamardLen M₁ r) := divModEquiv (4 * M₁) B hB_pos
  have hbij :
      (Finset.univ.filter fun t : Fin (hadamardLen M₁ r) => codewordBit M₁ r j t = b).card =
      (Finset.univ.filter fun p : Fin (4 * M₁) × Fin B =>
        bitInnerProd (hadamardBits r) (j.1 + 1) p.2.1 = b).card := by
    refine Finset.card_bij (fun t _ => e.symm t) ?_
      (fun _ _ _ _ h => e.symm.injective h) ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      unfold codewordBit
      have hmod : (e p).1 % B = p.2.1 := by
        change (p.1.1 * B + p.2.1) % B = p.2.1
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
      rw [hmod]
      exact hp
  rw [hbij]
  have hprod : (Finset.univ.filter fun p : Fin (4 * M₁) × Fin B =>
      bitInnerProd (hadamardBits r) (j.1 + 1) p.2.1 = b) =
      (Finset.univ : Finset (Fin (4 * M₁))) ×ˢ
        (Finset.univ.filter fun x : Fin B => bitInnerProd (hadamardBits r) (j.1 + 1) x.1 = b) := by
    ext p
    simp
  have hj_lt : j.1 + 1 < B := lt_of_le_of_lt (Nat.succ_le_of_lt j.2) (by
    have := r_lt_two_pow_hadamardBits r; omega)
  have hk := two_le_hadamardBits hr
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_bitInnerProd_eq (by omega) hj_lt (by omega) b]
  unfold hadamardHalfLen
  have hpow : B = 2 * 2 ^ (hadamardBits r - 1) := by
    have hk' : hadamardBits r = hadamardBits r - 1 + 1 := by omega
    dsimp only [B]
    conv_lhs => rw [hk', pow_succ, Nat.mul_comm]
  calc 4 * M₁ * 2 ^ (hadamardBits r - 1)
      = 2 * M₁ * (2 * 2 ^ (hadamardBits r - 1)) := by ring
    _ = 2 * M₁ * B := by rw [← hpow]

/-- Exact pairwise `(false, true)` disagreement count: `M₁ * 2 ^ hadamardBits r` positions. -/
theorem card_codewordBit_disagree (M₁ : ℕ) {r : ℕ} (hr : 2 ≤ r) {j j' : Fin r} (hne : j ≠ j') :
    (Finset.univ.filter fun t : Fin (hadamardLen M₁ r) =>
      codewordBit M₁ r j t = false ∧ codewordBit M₁ r j' t = true).card =
      M₁ * 2 ^ hadamardBits r := by
  set B := 2 ^ hadamardBits r
  have hB_pos : 0 < B := Nat.pow_pos (by norm_num)
  let e : Fin (4 * M₁) × Fin B ≃ Fin (hadamardLen M₁ r) := divModEquiv (4 * M₁) B hB_pos
  have hbij : (Finset.univ.filter fun t : Fin (hadamardLen M₁ r) =>
      codewordBit M₁ r j t = false ∧ codewordBit M₁ r j' t = true).card =
      (Finset.univ.filter fun p : Fin (4 * M₁) × Fin B =>
        bitInnerProd (hadamardBits r) (j.1 + 1) p.2.1 = false ∧
        bitInnerProd (hadamardBits r) (j'.1 + 1) p.2.1 = true).card := by
    refine Finset.card_bij (fun t _ => e.symm t) ?_
      (fun _ _ _ _ h => e.symm.injective h) ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      unfold codewordBit
      have hmod : (e p).1 % B = p.2.1 := by
        change (p.1.1 * B + p.2.1) % B = p.2.1
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
      rw [hmod]
      exact hp
  rw [hbij]
  have hprod : (Finset.univ.filter fun p : Fin (4 * M₁) × Fin B =>
      bitInnerProd (hadamardBits r) (j.1 + 1) p.2.1 = false ∧
      bitInnerProd (hadamardBits r) (j'.1 + 1) p.2.1 = true) =
      (Finset.univ : Finset (Fin (4 * M₁))) ×ˢ
        (Finset.univ.filter fun x : Fin B =>
          bitInnerProd (hadamardBits r) (j.1 + 1) x.1 = false ∧
          bitInnerProd (hadamardBits r) (j'.1 + 1) x.1 = true) := by
    ext p
    simp
  have hj_lt : j.1 + 1 < B := by have := r_lt_two_pow_hadamardBits r; omega
  have hj'_lt : j'.1 + 1 < B := by have := r_lt_two_pow_hadamardBits r; omega
  have hne' : j.1 + 1 ≠ j'.1 + 1 := fun h => hne (Fin.ext (by omega))
  have hk := two_le_hadamardBits hr
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_bitInnerProd_pair (by omega) (by omega) hne' hj_lt hj'_lt hk false true]
  have hpow : B = 4 * 2 ^ (hadamardBits r - 2) := by
    have hk' : hadamardBits r = hadamardBits r - 2 + 2 := by omega
    dsimp only [B]
    conv_lhs => rw [hk', pow_add]
    ring
  calc 4 * M₁ * 2 ^ (hadamardBits r - 2)
      = M₁ * (4 * 2 ^ (hadamardBits r - 2)) := by ring
    _ = M₁ * B := by rw [← hpow]

/-! ### Section 2: Biregular 2-Prover Projection Game & Appendix A (`hadamardHypergraph`) -/

/-- Branch type choosing `α` on `false` and `β` on `true` without dependent equality casts. -/
@[expose]
def BoolChoice (b : Bool) (α β : Type) : Type :=
  match b with
  | false => α
  | true => β

instance instFintypeBoolChoice (b : Bool) (α β : Type) [hα : Fintype α] [hβ : Fintype β] :
    Fintype (BoolChoice b α β) :=
  match b with
  | false => hα
  | true => hβ

instance instDecidableEqBoolChoice (b : Bool) (α β : Type) [hα : DecidableEq α]
    [hβ : DecidableEq β] : DecidableEq (BoolChoice b α β) :=
  match b with
  | false => hα
  | true => hβ

theorem card_boolChoice (b : Bool) (α β : Type) [Fintype α] [Fintype β] :
    Fintype.card (BoolChoice b α β) = if b then Fintype.card β else Fintype.card α := by
  cases b <;> rfl

/-- Construct a `BoolChoice b α β` from a pair of branch values. -/
@[expose]
def BoolChoice.mk {α β : Type} (b : Bool) (x : α) (y : β) : BoolChoice b α β :=
  match b with
  | false => x
  | true => y

/-- Eliminate a `BoolChoice b α β` into a non-dependent target `γ`. -/
@[expose]
def BoolChoice.elim {α β γ : Type} (f : α → γ) (g : β → γ) : ∀ {b : Bool}, BoolChoice b α β → γ
  | false, x => f x
  | true, y => g y

/-- Map both branches of a `BoolChoice b α β`. -/
@[expose]
def BoolChoice.map {α β α' β' : Type} (f : α → α') (g : β → β') :
    ∀ {b : Bool}, BoolChoice b α β → BoolChoice b α' β'
  | false, x => f x
  | true, y => g y

/-- Project `BoolChoice b α β` to `α` given `b = false`. -/
@[expose]
def BoolChoice.toLeft {α β : Type} : ∀ {b : Bool}, b = false → BoolChoice b α β → α
  | false, _, x => x

/-- Project `BoolChoice b α β` to `β` given `b = true`. -/
@[expose]
def BoolChoice.toRight {α β : Type} : ∀ {b : Bool}, b = true → BoolChoice b α β → β
  | true, _, y => y

/-- Embed `α` into `BoolChoice b α β` given `b = false`. -/
@[expose]
def BoolChoice.ofLeft {α β : Type} : ∀ {b : Bool}, b = false → α → BoolChoice b α β
  | false, _, x => x

/-- Embed `β` into `BoolChoice b α β` given `b = true`. -/
@[expose]
def BoolChoice.ofRight {α β : Type} : ∀ {b : Bool}, b = true → β → BoolChoice b α β
  | true, _, y => y

private theorem BoolChoice.mk_eq_ofLeft {α β : Type} {b : Bool} (hb : b = false) (x : α) (y : β) :
    BoolChoice.mk b x y = BoolChoice.ofLeft hb x := by
  subst hb; rfl

private theorem BoolChoice.mk_eq_ofRight {α β : Type} {b : Bool} (hb : b = true) (x : α) (y : β) :
    BoolChoice.mk b x y = BoolChoice.ofRight hb y := by
  subst hb; rfl

private theorem BoolChoice.elim_eq_left {α β γ : Type} (f : α → γ) (g : β → γ) {b : Bool}
    (hb : b = false) (z : BoolChoice b α β) :
    BoolChoice.elim f g z = f (BoolChoice.toLeft hb z) := by
  subst hb; rfl

private theorem BoolChoice.elim_eq_right {α β γ : Type} (f : α → γ) (g : β → γ) {b : Bool}
    (hb : b = true) (z : BoolChoice b α β) :
    BoolChoice.elim f g z = g (BoolChoice.toRight hb z) := by
  subst hb; rfl

/-- Real probability of an event under the uniform `PMF` on a nonempty finite type. -/
theorem uniformOfFintype_event_toReal {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [DecidablePred (· ∈ s)] :
    ((Probability.PMF.uniformOfFintype α).toOuterMeasure s).toReal =
      ((Finset.univ.filter fun a : α => a ∈ s).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Probability.PMF.toOuterMeasure_apply_toReal]
  have hmass : ∀ a : α, ((Probability.PMF.uniformOfFintype α) a).toReal =
      1 / (Fintype.card α : ℝ) := fun a => by
    simp [Probability.PMF.uniformOfFintype]
  simp_rw [hmass]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- A biregular 2-prover projection game with unique projection per question pair `(u, v)`. -/
structure BiregularProjGame (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] where
  /-- Number of left vertices. -/
  nL : ℕ
  /-- Number of right vertices. -/
  nR : ℕ
  /-- Uniform left degree. -/
  dL : ℕ
  /-- Uniform right degree. -/
  dR : ℕ
  /-- Number of edges (question occurrences). -/
  m : ℕ
  /-- Nonempty left side. -/
  hnL : 0 < nL
  /-- Nonempty right side. -/
  hnR : 0 < nR
  /-- Nonempty edge set. -/
  hm : 0 < m
  /-- Left endpoint of edge `e`. -/
  edgeL : Fin m → Fin nL
  /-- Right endpoint of edge `e`. -/
  edgeR : Fin m → Fin nR
  /-- Every left vertex has degree `dL`. -/
  degL : ∀ u : Fin nL, (Finset.univ.filter fun e : Fin m => edgeL e = u).card = dL
  /-- Every right vertex has degree `dR`. -/
  degR : ∀ v : Fin nR, (Finset.univ.filter fun e : Fin m => edgeR e = v).card = dR
  /-- Projection map `π_e : A → B`. -/
  proj : Fin m → A → B
  /-- Parallel edges between the same endpoints carry identical projections. -/
  proj_unique : ∀ e₁ e₂ : Fin m, edgeL e₁ = edgeL e₂ → edgeR e₁ = edgeR e₂ → proj e₁ = proj e₂

namespace BiregularProjGame

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Nonempty A] [Nonempty B]

/-- The `Cslib.PCP.TwoProverGame` induced by a `BiregularProjGame`. -/
noncomputable def toTwoProverGame (G : BiregularProjGame A B) :
    TwoProverGame (Fin G.nL) (Fin G.nR) A B :=
  let _ : Nonempty (Fin G.m) := ⟨⟨0, G.hm⟩⟩
  { questions := (Probability.PMF.uniformOfFintype (Fin G.m)).map fun e => (G.edgeL e, G.edgeR e)
    accepts := fun u v a b => ∀ e : Fin G.m, G.edgeL e = u → G.edgeR e = v → G.proj e a = b }

/-- On any edge `e`, acceptance reduces to `G.proj e a = b`. -/
theorem accepts_edge_iff (G : BiregularProjGame A B) (e : Fin G.m) (a : A) (b : B) :
    G.toTwoProverGame.accepts (G.edgeL e) (G.edgeR e) a b ↔ G.proj e a = b := by
  constructor
  · intro h; exact h e rfl rfl
  · intro h e' hL hR
    rw [G.proj_unique e' e hL hR]
    exact h

/-- Explicit edge-counting formula for `winProb` of `G.toTwoProverGame`. -/
theorem winProb_toTwoProverGame (G : BiregularProjGame A B)
    (ha : Fin G.nL → A) (hb : Fin G.nR → B) :
    G.toTwoProverGame.winProb ha hb =
      ((Finset.univ.filter fun e : Fin G.m =>
        G.proj e (ha (G.edgeL e)) = hb (G.edgeR e)).card : ℝ) / (G.m : ℝ) := by
  classical
  let _ : Nonempty (Fin G.m) := ⟨⟨0, G.hm⟩⟩
  rw [TwoProverGame.winProb, toTwoProverGame, PMF.toOuterMeasure_map_apply,
    uniformOfFintype_event_toReal, Fintype.card_fin]
  congr 1
  exact_mod_cast congrArg Finset.card (by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq]
    exact G.accepts_edge_iff e _ _)

/-- A `BiregularProjGame` is satisfiable if some pair of labelings satisfies every edge. -/
def Satisfiable (G : BiregularProjGame A B) : Prop :=
  ∃ (ha : Fin G.nL → A) (hb : Fin G.nR → B),
    ∀ e : Fin G.m, G.proj e (ha (G.edgeL e)) = hb (G.edgeR e)

theorem satisfiable_iff (G : BiregularProjGame A B) :
    G.Satisfiable ↔ ∃ (ha : Fin G.nL → A) (hb : Fin G.nR → B),
      ∀ e : Fin G.m, G.proj e (ha (G.edgeL e)) = hb (G.edgeR e) := by rfl

/-- The `r`-prover Walsh-Hadamard `HypergraphLabelCover r` constructed from `G` (Appendix A). -/
@[expose] def hadamardHypergraph (G : BiregularProjGame A B) (M₁ r : ℕ) :
    HypergraphLabelCover r where
  V j := ∀ t : Fin (hadamardLen M₁ r), BoolChoice (codewordBit M₁ r j t) (Fin G.nL) (Fin G.nR)
  E := Fin (hadamardLen M₁ r) → Fin G.m
  edgeVertex h j t := BoolChoice.mk (codewordBit M₁ r j t) (G.edgeL (h t)) (G.edgeR (h t))
  L j := ∀ t : Fin (hadamardLen M₁ r), BoolChoice (codewordBit M₁ r j t) A B
  C := Fin (hadamardLen M₁ r) → B
  proj h _ ℓ t := BoolChoice.elim (G.proj (h t)) id (ℓ t)

/-- Exact hyperedge count of `hadamardHypergraph G M₁ r`: `|E| = m ^ L`. -/
theorem card_hadamardHypergraph_E (G : BiregularProjGame A B) (M₁ r : ℕ) :
    Fintype.card (G.hadamardHypergraph M₁ r).E = G.m ^ hadamardLen M₁ r := by
  change Fintype.card (Fin (hadamardLen M₁ r) → Fin G.m) = G.m ^ hadamardLen M₁ r
  simp

/-- Exact common-alphabet size of `hadamardHypergraph G M₁ r`: `|C| = |B| ^ L`. -/
theorem card_hadamardHypergraph_C (G : BiregularProjGame A B) (M₁ r : ℕ) :
    Fintype.card (G.hadamardHypergraph M₁ r).C = Fintype.card B ^ hadamardLen M₁ r := by
  change Fintype.card (Fin (hadamardLen M₁ r) → B) = Fintype.card B ^ hadamardLen M₁ r
  simp

/-- Product of `if b then cR else cL` over balanced codewords equals `cL^(L/2) * cR^(L/2)`. -/
private theorem prod_codewordBit_ite (M₁ : ℕ) {r : ℕ} (hr : 2 ≤ r) (j : Fin r) (cL cR : ℕ) :
    ∏ t : Fin (hadamardLen M₁ r), (if codewordBit M₁ r j t then cR else cL) =
      cL ^ hadamardHalfLen M₁ r * cR ^ hadamardHalfLen M₁ r := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset (Fin (hadamardLen M₁ r))))
    (p := fun t => codewordBit M₁ r j t = false)
    (f := fun t => if codewordBit M₁ r j t then cR else cL)
  rw [← hsplit]
  have h0 : ∏ t ∈ Finset.univ.filter (fun t => codewordBit M₁ r j t = false),
      (if codewordBit M₁ r j t then cR else cL) = cL ^ hadamardHalfLen M₁ r := by
    have hcongr : ∀ t ∈ Finset.univ.filter (fun t => codewordBit M₁ r j t = false),
        (if codewordBit M₁ r j t then cR else cL) = cL := by
      intro t ht
      have hb : codewordBit M₁ r j t = false := (Finset.mem_filter.mp ht).2
      simp [hb]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, card_codewordBit_eq M₁ hr j false]
  have h1 : ∏ t ∈ Finset.univ.filter (fun t => ¬ codewordBit M₁ r j t = false),
      (if codewordBit M₁ r j t then cR else cL) = cR ^ hadamardHalfLen M₁ r := by
    have hfilt : (Finset.univ.filter fun t => ¬ codewordBit M₁ r j t = false) =
        Finset.univ.filter fun t => codewordBit M₁ r j t = true := by
      ext t; simp
    rw [hfilt]
    have hcongr : ∀ t ∈ Finset.univ.filter (fun t => codewordBit M₁ r j t = true),
        (if codewordBit M₁ r j t then cR else cL) = cR := by
      intro t ht
      have hb : codewordBit M₁ r j t = true := (Finset.mem_filter.mp ht).2
      simp [hb]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, card_codewordBit_eq M₁ hr j true]
  rw [h0, h1]

/-- Exact part sizes of `hadamardHypergraph G M₁ r`: `|V_j| = nL^(L/2) * nR^(L/2)`. -/
theorem card_hadamardHypergraph_V (G : BiregularProjGame A B) (M₁ : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (j : Fin r) :
    Fintype.card ((G.hadamardHypergraph M₁ r).V j) =
      G.nL ^ hadamardHalfLen M₁ r * G.nR ^ hadamardHalfLen M₁ r := by
  change Fintype.card (∀ t : Fin (hadamardLen M₁ r),
    BoolChoice (codewordBit M₁ r j t) (Fin G.nL) (Fin G.nR)) = _
  rw [Fintype.card_pi]
  have hterm : ∀ t : Fin (hadamardLen M₁ r),
      Fintype.card (BoolChoice (codewordBit M₁ r j t) (Fin G.nL) (Fin G.nR)) =
        if codewordBit M₁ r j t then G.nR else G.nL := fun t => by
    rw [card_boolChoice, Fintype.card_fin, Fintype.card_fin]
  simp_rw [hterm]
  exact prod_codewordBit_ite M₁ hr j G.nL G.nR

/-- Exact label-set sizes of `hadamardHypergraph G M₁ r`: `|L_j| = |A|^(L/2) * |B|^(L/2)`. -/
theorem card_hadamardHypergraph_L (G : BiregularProjGame A B) (M₁ : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (j : Fin r) :
    Fintype.card ((G.hadamardHypergraph M₁ r).L j) =
      Fintype.card A ^ hadamardHalfLen M₁ r * Fintype.card B ^ hadamardHalfLen M₁ r := by
  change Fintype.card (∀ t : Fin (hadamardLen M₁ r),
    BoolChoice (codewordBit M₁ r j t) A B) = _
  rw [Fintype.card_pi]
  simp_rw [card_boolChoice]
  exact prod_codewordBit_ite M₁ hr j (Fintype.card A) (Fintype.card B)

/-- Exact regularity of `hadamardHypergraph G M₁ r` with uniform vertex degree
`dL^(L/2) * dR^(L/2)`. -/
theorem hadamardHypergraph_isRegular (G : BiregularProjGame A B) (M₁ : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    (G.hadamardHypergraph M₁ r).IsRegular
      (G.dL ^ hadamardHalfLen M₁ r * G.dR ^ hadamardHalfLen M₁ r) := by
  refine ⟨fun j j' => by
      rw [card_hadamardHypergraph_V G M₁ hr j, card_hadamardHypergraph_V G M₁ hr j'],
    fun ⟨j, v⟩ => ?_⟩
  rw [(G.hadamardHypergraph M₁ r).vertexDegree_eq ⟨j, v⟩]
  let fib : Fin (hadamardLen M₁ r) → Finset (Fin G.m) := fun t =>
    Finset.univ.filter fun e : Fin G.m =>
      BoolChoice.mk (codewordBit M₁ r j t) (G.edgeL e) (G.edgeR e) = v t
  have hcard : (Finset.univ.filter fun h : (G.hadamardHypergraph M₁ r).E =>
      (G.hadamardHypergraph M₁ r).edgeVertex h j = v).card = (Fintype.piFinset fib).card := by
    refine Finset.card_bij (fun h _ => (h : Fin (hadamardLen M₁ r) → Fin G.m))
      (fun h hh => Fintype.mem_piFinset.mpr fun t =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.mp hh).2 t⟩)
      (fun _ _ _ _ heq => heq)
      (fun h hh => ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun t =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hh t)).2⟩, rfl⟩)
  rw [hcard, Fintype.card_piFinset]
  have hcard_t : ∀ t : Fin (hadamardLen M₁ r),
      (fib t).card = if codewordBit M₁ r j t then G.dR else G.dL := by
    intro t
    dsimp only [fib]
    have hgen : ∀ (b : Bool) (w : BoolChoice b (Fin G.nL) (Fin G.nR)),
        (Finset.univ.filter fun e : Fin G.m =>
          BoolChoice.mk b (G.edgeL e) (G.edgeR e) = w).card =
          if b then G.dR else G.dL := by
      intro b w
      cases b
      · exact G.degL w
      · exact G.degR w
    exact hgen (codewordBit M₁ r j t) (v t)
  simp_rw [hcard_t]
  exact prod_codewordBit_ite M₁ hr j G.dL G.dR

/-- **Appendix A (completeness)**: if `G` is satisfiable, then `hadamardHypergraph G M₁ r` admits
a labeling that strongly satisfies every hyperedge. -/
theorem hadamardHypergraph_completeness (G : BiregularProjGame A B) (M₁ r : ℕ)
    (hsat : G.Satisfiable) :
    ∃ σ : (G.hadamardHypergraph M₁ r).Labeling,
      (G.hadamardHypergraph M₁ r).StronglySatisfiesAll σ := by
  obtain ⟨ha, hb, hsat⟩ := hsat
  let σ : (G.hadamardHypergraph M₁ r).Labeling := fun j v t => BoolChoice.map ha hb (v t)
  refine ⟨σ, ?_⟩
  rw [(G.hadamardHypergraph M₁ r).stronglySatisfiesAll_iff]
  intro h
  rw [(G.hadamardHypergraph M₁ r).stronglySatisfies_iff]
  intro j j'
  funext t
  have hval : ∀ (b : Bool),
      BoolChoice.elim (G.proj (h t)) id
        (BoolChoice.map ha hb (BoolChoice.mk b (G.edgeL (h t)) (G.edgeR (h t)))) =
        hb (G.edgeR (h t)) := by
    intro b
    cases b
    · exact hsat (h t)
    · rfl
  change BoolChoice.elim (G.proj (h t)) id (BoolChoice.map ha hb
      (BoolChoice.mk (codewordBit M₁ r j t) (G.edgeL (h t)) (G.edgeR (h t)))) =
    BoolChoice.elim (G.proj (h t)) id (BoolChoice.map ha hb
      (BoolChoice.mk (codewordBit M₁ r j' t) (G.edgeL (h t)) (G.edgeR (h t))))
  rw [hval, hval]

/-- **Appendix A (Feige Lemma 2.3.1 analog)**: every labeling of `hadamardHypergraph G M₁ r`
weakly satisfies at most `r² * (G.toTwoProverGame.pow (M₁ * 2 ^ hadamardBits r)).value` fraction
of hyperedges. -/
theorem hadamardHypergraph_soundness (G : BiregularProjGame A B) (M₁ : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (σ : (G.hadamardHypergraph M₁ r).Labeling) :
    (G.hadamardHypergraph M₁ r).weaklySatisfiedFrac σ ≤
      (r : ℝ) ^ 2 * (G.toTwoProverGame.pow (M₁ * 2 ^ hadamardBits r)).value := by
  classical
  set L := hadamardLen M₁ r
  set n := M₁ * 2 ^ hadamardBits r
  let H := G.hadamardHypergraph M₁ r
  have hm_pos : (0 : ℝ) < G.m := by exact_mod_cast G.hm
  have hE_card : Fintype.card H.E = G.m ^ L := by
    change Fintype.card (Fin L → Fin G.m) = G.m ^ L
    simp
  have hpair_bound : ∀ j j' : Fin r, j ≠ j' →
      ((Finset.univ.filter fun h : H.E =>
        H.proj h j (σ j (H.edgeVertex h j)) = H.proj h j' (σ j' (H.edgeVertex h j'))).card : ℝ) ≤
        (G.m ^ L : ℝ) * (G.toTwoProverGame.pow n).value := by
    intro j j' hne
    let S : Finset (Fin L) := Finset.univ.filter fun t =>
      codewordBit M₁ r j t = false ∧ codewordBit M₁ r j' t = true
    have hScard : S.card = n := card_codewordBit_disagree M₁ hr hne
    let eS : Fin n ≃ {t : Fin L // t ∈ S} :=
      (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let merge : (Fin n → Fin G.m) × ({t : Fin L // t ∉ S} → Fin G.m) → (Fin L → Fin G.m) :=
      fun ⟨hIn, hOut⟩ t => if ht : t ∈ S then hIn (eS.symm ⟨t, ht⟩) else hOut ⟨t, ht⟩
    let split : (Fin L → Fin G.m) → (Fin n → Fin G.m) × ({t : Fin L // t ∉ S} → Fin G.m) :=
      fun h => (fun i => h (eS i).1, fun t => h t.1)
    have hmerge_split : Function.RightInverse split merge := by
      intro h; funext t; dsimp only [merge, split]
      by_cases ht : t ∈ S
      · rw [dite_eq_left ht]; simp
      · rw [dite_eq_right ht]
    have hsplit_merge : Function.LeftInverse split merge := by
      rintro ⟨hIn, hOut⟩
      ext i
      · dsimp only [merge, split]
        rw [dite_eq_left (eS i).2]
        simp
      · dsimp only [merge, split]
        rw [dite_eq_right i.2]
    let eSplit : (Fin n → Fin G.m) × ({t : Fin L // t ∉ S} → Fin G.m) ≃ H.E :=
      ⟨merge, split, hsplit_merge, hmerge_split⟩
    have hfiber : ∀ hOut : {t : Fin L // t ∉ S} → Fin G.m,
        ((Finset.univ.filter fun hIn : Fin n → Fin G.m =>
          H.proj (merge (hIn, hOut)) j (σ j (H.edgeVertex (merge (hIn, hOut)) j)) =
          H.proj (merge (hIn, hOut)) j' (σ j' (H.edgeVertex (merge (hIn, hOut)) j'))).card : ℝ) ≤
          (G.m ^ n : ℝ) * (G.toTwoProverGame.pow n).value := by
      intro hOut
      let mkVL (x : Fin n → Fin G.nL) : H.V j := fun t =>
        if ht : t ∈ S then
          BoolChoice.ofLeft (Finset.mem_filter.mp ht).2.1 (x (eS.symm ⟨t, ht⟩))
        else
          BoolChoice.mk (codewordBit M₁ r j t) (G.edgeL (hOut ⟨t, ht⟩)) (G.edgeR (hOut ⟨t, ht⟩))
      let mkVR (y : Fin n → Fin G.nR) : H.V j' := fun t =>
        if ht : t ∈ S then
          BoolChoice.ofRight (Finset.mem_filter.mp ht).2.2 (y (eS.symm ⟨t, ht⟩))
        else
          BoolChoice.mk (codewordBit M₁ r j' t) (G.edgeL (hOut ⟨t, ht⟩)) (G.edgeR (hOut ⟨t, ht⟩))
      have hVL : ∀ hIn : Fin n → Fin G.m,
          H.edgeVertex (merge (hIn, hOut)) j = mkVL (fun i => G.edgeL (hIn i)) := by
        intro hIn; funext t
        dsimp only [H, hadamardHypergraph, mkVL, merge]
        by_cases ht : t ∈ S
        · rw [dite_eq_left ht, dite_eq_left ht]
          exact BoolChoice.mk_eq_ofLeft (Finset.mem_filter.mp ht).2.1 _ _
        · rw [dite_eq_right ht, dite_eq_right ht]
      have hVR : ∀ hIn : Fin n → Fin G.m,
          H.edgeVertex (merge (hIn, hOut)) j' = mkVR (fun i => G.edgeR (hIn i)) := by
        intro hIn; funext t
        dsimp only [H, hadamardHypergraph, mkVR, merge]
        by_cases ht : t ∈ S
        · rw [dite_eq_left ht, dite_eq_left ht]
          exact BoolChoice.mk_eq_ofRight (Finset.mem_filter.mp ht).2.2 _ _
        · rw [dite_eq_right ht, dite_eq_right ht]
      let ha (x : Fin n → Fin G.nL) (i : Fin n) : A :=
        BoolChoice.toLeft (Finset.mem_filter.mp (eS i).2).2.1 (σ j (mkVL x) (eS i).1)
      let hb_strat (y : Fin n → Fin G.nR) (i : Fin n) : B :=
        BoolChoice.toRight (Finset.mem_filter.mp (eS i).2).2.2 (σ j' (mkVR y) (eS i).1)
      have hwin_le := (G.toTwoProverGame.pow n).winProb_le_value ha hb_strat
      let _ : Nonempty (Fin G.m) := ⟨⟨0, G.hm⟩⟩
      have hq : (G.toTwoProverGame.pow n).questions =
          (Probability.PMF.uniformOfFintype (Fin n → Fin G.m)).map fun t =>
            (fun i => G.edgeL (t i), fun i => G.edgeR (t i)) := by
        simp only [TwoProverGame.pow, toTwoProverGame]
        rw [Probability.PMF.pi_map, Probability.PMF.pi_uniformOfFintype, PMF.map_comp]
        rfl
      have hwp_eq : (G.toTwoProverGame.pow n).winProb ha hb_strat =
          ((Finset.univ.filter fun hIn : Fin n → Fin G.m =>
            ∀ i : Fin n, G.proj (hIn i) (ha (fun k => G.edgeL (hIn k)) i) =
              hb_strat (fun k => G.edgeR (hIn k)) i).card : ℝ) / (G.m ^ n : ℝ) := by
        rw [TwoProverGame.winProb, hq, PMF.toOuterMeasure_map_apply,
          uniformOfFintype_event_toReal, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
        push_cast
        congr 1
        exact_mod_cast congrArg Finset.card (by
          ext hIn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
            Set.mem_ofPred_eq, TwoProverGame.pow, G.accepts_edge_iff])
      have hsub : (Finset.univ.filter fun hIn : Fin n → Fin G.m =>
          H.proj (merge (hIn, hOut)) j (σ j (H.edgeVertex (merge (hIn, hOut)) j)) =
          H.proj (merge (hIn, hOut)) j' (σ j' (H.edgeVertex (merge (hIn, hOut)) j'))) ⊆
          (Finset.univ.filter fun hIn : Fin n → Fin G.m =>
            ∀ i : Fin n, G.proj (hIn i) (ha (fun k => G.edgeL (hIn k)) i) =
              hb_strat (fun k => G.edgeR (hIn k)) i) := by
        intro hIn hhIn
        have heq := (Finset.mem_filter.mp hhIn).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        have hti := congrFun heq (eS i).1
        rw [hVL hIn, hVR hIn] at hti
        have hbj : codewordBit M₁ r j (eS i).1 = false := (Finset.mem_filter.mp (eS i).2).2.1
        have hbj' : codewordBit M₁ r j' (eS i).1 = true := (Finset.mem_filter.mp (eS i).2).2.2
        have hmerge_i : merge (hIn, hOut) (eS i).1 = hIn i := by
          dsimp only [merge]
          rw [dite_eq_left (eS i).2]
          simp
        dsimp only [H, hadamardHypergraph] at hti
        rw [hmerge_i, BoolChoice.elim_eq_left (G.proj (hIn i)) id hbj,
          BoolChoice.elim_eq_right (G.proj (hIn i)) id hbj'] at hti
        exact hti
      have hmn_pos : (0 : ℝ) < G.m ^ n := by positivity
      have hcard_le : ((Finset.univ.filter fun hIn : Fin n → Fin G.m =>
          H.proj (merge (hIn, hOut)) j (σ j (H.edgeVertex (merge (hIn, hOut)) j)) =
          H.proj (merge (hIn, hOut)) j' (σ j' (H.edgeVertex (merge (hIn, hOut)) j'))).card : ℝ) /
          (G.m ^ n : ℝ) ≤ (G.toTwoProverGame.pow n).value := by
        calc _ ≤ ((Finset.univ.filter fun hIn : Fin n → Fin G.m =>
              ∀ i : Fin n, G.proj (hIn i) (ha (fun k => G.edgeL (hIn k)) i) =
                hb_strat (fun k => G.edgeR (hIn k)) i).card : ℝ) / (G.m ^ n : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hmn_pos.le
          _ = (G.toTwoProverGame.pow n).winProb ha hb_strat := hwp_eq.symm
          _ ≤ (G.toTwoProverGame.pow n).value := hwin_le
      have hmul_le := (div_le_iff₀ hmn_pos).mp hcard_le
      linarith
    have hsum_eq : (Finset.univ.filter fun h : H.E =>
        H.proj h j (σ j (H.edgeVertex h j)) = H.proj h j' (σ j' (H.edgeVertex h j'))).card =
        ∑ hOut : {t : Fin L // t ∉ S} → Fin G.m,
          (Finset.univ.filter fun hIn : Fin n → Fin G.m =>
            H.proj (merge (hIn, hOut)) j (σ j (H.edgeVertex (merge (hIn, hOut)) j)) =
            H.proj (merge (hIn, hOut)) j' (σ j' (H.edgeVertex (merge (hIn, hOut)) j'))).card := by
      have h1 : (Finset.univ.filter fun h : H.E =>
          H.proj h j (σ j (H.edgeVertex h j)) = H.proj h j' (σ j' (H.edgeVertex h j'))).card =
          (Finset.univ.filter fun p : (Fin n → Fin G.m) × ({t : Fin L // t ∉ S} → Fin G.m) =>
            H.proj (eSplit p) j (σ j (H.edgeVertex (eSplit p) j)) =
            H.proj (eSplit p) j' (σ j' (H.edgeVertex (eSplit p) j'))).card := by
        refine Finset.card_bij (fun h _ => eSplit.symm h)
          (fun h hh => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            eSplit.apply_symm_apply] at hh ⊢; exact hh)
          (fun _ _ _ _ h => eSplit.symm.injective h)
          (fun p hp => ⟨eSplit p, by simpa using hp, eSplit.symm_apply_apply p⟩)
      rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun hOut _ => ?_
      rw [Finset.card_filter]
      rfl
    have hOut_card : Fintype.card ({t : Fin L // t ∉ S} → Fin G.m) = G.m ^ (L - n) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_coe, hScard]
    have hn_le_L : n ≤ L := by
      have := card_le_univ S
      rw [hScard, Fintype.card_fin] at this
      exact this
    calc ((Finset.univ.filter fun h : H.E =>
            H.proj h j (σ j (H.edgeVertex h j)) =
            H.proj h j' (σ j' (H.edgeVertex h j'))).card : ℝ)
        = ∑ hOut : {t : Fin L // t ∉ S} → Fin G.m,
            ((Finset.univ.filter fun hIn : Fin n → Fin G.m =>
              H.proj (merge (hIn, hOut)) j (σ j (H.edgeVertex (merge (hIn, hOut)) j)) =
              H.proj (merge (hIn, hOut)) j'
                (σ j' (H.edgeVertex (merge (hIn, hOut)) j'))).card : ℝ) := by
          rw [hsum_eq, Nat.cast_sum]
      _ ≤ ∑ _hOut : {t : Fin L // t ∉ S} → Fin G.m,
            (G.m ^ n : ℝ) * (G.toTwoProverGame.pow n).value :=
          Finset.sum_le_sum fun hOut _ => hfiber hOut
      _ = (G.m ^ (L - n) : ℝ) * ((G.m ^ n : ℝ) * (G.toTwoProverGame.pow n).value) := by
          rw [Finset.sum_const, Finset.card_univ, hOut_card, nsmul_eq_mul]
          push_cast
          rfl
      _ = (G.m ^ L : ℝ) * (G.toTwoProverGame.pow n).value := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn_le_L]
  have hunion : (Finset.univ.filter fun h : H.E => H.WeaklySatisfies σ h) ⊆
      ((Finset.univ : Finset (Fin r × Fin r)).filter fun p => p.1 ≠ p.2).biUnion fun p =>
        Finset.univ.filter fun h : H.E =>
          H.proj h p.1 (σ p.1 (H.edgeVertex h p.1)) =
            H.proj h p.2 (σ p.2 (H.edgeVertex h p.2)) := by
    intro h hh
    have hw := (H.weaklySatisfies_iff σ h).mp (Finset.mem_filter.mp hh).2
    obtain ⟨j, j', hne, hpeq⟩ := hw
    exact Finset.mem_biUnion.mpr ⟨(j, j'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq⟩⟩
  have hcount_le : (H.weaklySatisfiedCount σ : ℝ) ≤
      (r : ℝ) ^ 2 * ((G.m ^ L : ℝ) * (G.toTwoProverGame.pow n).value) := by
    rw [H.weaklySatisfiedCount_eq σ]
    have h1 : ((Finset.univ.filter fun h : H.E => H.WeaklySatisfies σ h).card : ℝ) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter fun p => p.1 ≠ p.2,
          ((Finset.univ.filter fun h : H.E =>
            H.proj h p.1 (σ p.1 (H.edgeVertex h p.1)) =
            H.proj h p.2 (σ p.2 (H.edgeVertex h p.2))).card : ℝ) := by
      have hnat := (Finset.card_le_card hunion).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have h2 : ∑ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter fun p => p.1 ≠ p.2,
          ((Finset.univ.filter fun h : H.E =>
            H.proj h p.1 (σ p.1 (H.edgeVertex h p.1)) =
            H.proj h p.2 (σ p.2 (H.edgeVertex h p.2))).card : ℝ) ≤
        ∑ _p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter fun p => p.1 ≠ p.2,
          ((G.m ^ L : ℝ) * (G.toTwoProverGame.pow n).value) :=
      Finset.sum_le_sum fun p hp => hpair_bound p.1 p.2 (Finset.mem_filter.mp hp).2
    have hpair_card :
        (((Finset.univ : Finset (Fin r × Fin r)).filter fun p => p.1 ≠ p.2).card : ℝ) ≤
        (r : ℝ) ^ 2 := by
      have hle :
          ((Finset.univ : Finset (Fin r × Fin r)).filter fun p => p.1 ≠ p.2).card ≤ r ^ 2 := by
        calc _ ≤ Fintype.card (Fin r × Fin r) := Finset.card_le_univ _
          _ = r ^ 2 := by simp [sq]
      exact_mod_cast hle
    have hnonneg : 0 ≤ (G.m ^ L : ℝ) * (G.toTwoProverGame.pow n).value :=
      mul_nonneg (by positivity) (G.toTwoProverGame.pow n).value_nonneg
    calc ((Finset.univ.filter fun h : H.E => H.WeaklySatisfies σ h).card : ℝ)
        ≤ _ := h1.trans h2
      _ = (((Finset.univ : Finset (Fin r × Fin r)).filter fun p => p.1 ≠ p.2).card : ℝ) *
            ((G.m ^ L : ℝ) * (G.toTwoProverGame.pow n).value) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) ^ 2 * ((G.m ^ L : ℝ) * (G.toTwoProverGame.pow n).value) :=
          mul_le_mul_of_nonneg_right hpair_card hnonneg
  rw [H.weaklySatisfiedFrac_eq σ, hE_card]
  have hmL_pos : (0 : ℝ) < G.m ^ L := by positivity
  rw [div_le_iff₀ (by exact_mod_cast hmL_pos)]
  push_cast
  linarith

end BiregularProjGame

end Papers.arxiv_1309_4602
