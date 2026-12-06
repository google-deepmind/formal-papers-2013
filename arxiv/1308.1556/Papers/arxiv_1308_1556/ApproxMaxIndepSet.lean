module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglei Song, "On the Independent Set and
   Common Subgraph Problems in Random Graphs", arXiv:1308.1556, https://arxiv.org/abs/1308.1556.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1308_1556.CommonSubgraph
public import Papers.arxiv_1308_1556.ParameterizedIndepSet

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1308_1556.ThresholdAlgs

/-!
# Partition-Based Approximation Algorithm for Maximum Independent Set (Theorem 5.1)

Formalizes Section 5 of `arXiv:1308.1556` (`main.tex:599-647`), together with unconditional
non-degenerate concrete witnesses on `Fin 4` graphs exercising all main algorithms:

- `approxBlockSize`: block size $k(n) = \max(1, \lfloor 2^{\sqrt{\log_2 n}} \rfloor)$.
- `numBlocks`, `blockSize`, `blockEmb`: partition of `Fin n` into `⌈n / max 1 k⌉` consecutive
  disjoint vertex blocks of sizes at most `max 1 k`.
- `partitionApproxMaxIndepSet` and `partitionApproxAlg`: computable `TimeM ℕ` algorithms computing
  the block size via `approxBlockSizeM`, solving Maximum Independent Set exactly on each induced
  block via `branchingMaxIndepSet a b`, and returning the largest independent set found.
- `partitionApproxAlg_ratio`: deterministic validity and approximation ratio
  `G.indepNum / ret.card ≤ 2 * n / 2 ^ √(log₂ n)` for every `n ≥ 1` and every graph `G` on `Fin n`.
- `theorem_5_1` (`main.tex:599-647`): for any constant `0 < p < 1`, there exist rational parameters
  `(a, b)` such that `partitionApproxAlg a b` deterministically achieves approximation ratio
  `2 * n / 2 ^ √(log₂ n)` on every graph `G` on `Fin n` (`n ≥ 1`) and runs in expected polynomial
  time `O(n ^ d)` on `G(Fin n, p)`.
- Concrete non-degenerate witnesses on the 4-cycle `cycle4Graph` and 4-path `path4Graph`.
-/

public section

namespace Papers.arxiv_1308_1556

open Cslib.Algorithms.Lean Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal

/-! ### 1. Consecutive Vertex-Block Partition and Approximation Algorithm -/

/-- Number of consecutive blocks of size at most `max 1 k` covering `Fin n`:
`⌈n / max 1 k⌉`. -/
def numBlocks (n k : ℕ) : ℕ :=
  (n + max 1 k - 1) / max 1 k

/-- Number of vertices in the `j`-th block of `Fin n` under block size `max 1 k`. -/
def blockSize (n k j : ℕ) : ℕ :=
  min (max 1 k) (n - j * max 1 k)

/-- Order-preserving embedding of the `j`-th block `Fin (blockSize n k j)` into `Fin n`. -/
def blockEmb (n k j : ℕ) : Fin (blockSize n k j) ↪ Fin n where
  toFun i := ⟨j * max 1 k + i.1, by
    have hi := i.2
    dsimp only [blockSize] at hi
    omega⟩
  inj' a b h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega)

/-- Partition block size $k(n) = \max(1, \lfloor 2^{\sqrt{\log_2 n}} \rfloor)$ from Section 5 of
`arXiv:1308.1556` (`main.tex:606-607`). -/
noncomputable def approxBlockSize (n : ℕ) : ℕ :=
  max 1 (Nat.floor ((2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ))))

/-- Computable `DecidableRel` instance for the `j`-th block induced subgraph
`G.comap (blockEmb n k j)`. -/
@[instance_reducible]
def comapBlockDecRel {n : ℕ} (k j : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (G.comap (blockEmb n k j)).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj (blockEmb n k j u) (blockEmb n k j v)))

/-- Recursive loop over blocks `0, ..., j - 1`: runs `branchingMaxIndepSet a b` on the induced
subgraph of each block, lifts the result back to `Fin n`, and retains the largest independent
set found. -/
def partitionApproxAux {n : ℕ} (a b k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → TimeM ℕ (Finset (Fin n))
  | 0 => do ✓ return ∅
  | j + 1 => do
    let prev ← partitionApproxAux a b k G j
    let subRes ← @branchingMaxIndepSet (blockSize n k j) a b (G.comap (blockEmb n k j))
      (comapBlockDecRel k j G)
    let lifted : Finset (Fin n) := subRes.map (blockEmb n k j)
    ✓[blockSize n k j + 1]
    return (if lifted.card ≥ prev.card then lifted else prev)

/-- Partition-based approximation algorithm for Maximum Independent Set (Section 5 of
`arXiv:1308.1556`, `main.tex:606-614`). -/
def partitionApproxMaxIndepSet {n : ℕ} (a b k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : TimeM ℕ (Finset (Fin n)) :=
  partitionApproxAux a b k G (numBlocks n k)

/-- Self-contained computable partition-based approximation algorithm for Maximum Independent Set
(Theorem 5.1, `main.tex:599-647`), computing the block size via `approxBlockSizeM` in `TimeM ℕ`. -/
@[nospecialize]
def partitionApproxAlg {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : TimeM ℕ (Finset (Fin n)) := do
  let k ← approxBlockSizeM n
  partitionApproxMaxIndepSet a b k G

/-! ### 2. Deterministic Validity and Approximation Ratio Guarantee -/

/-- `partitionApproxAux` always returns an independent set in `G`. -/
theorem partitionApproxAux_isIndepSet {n : ℕ} (a b k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (j : ℕ) :
    G.IsIndepSet ((partitionApproxAux a b k G j).ret : Set (Fin n)) := by
  induction j with
  | zero => simp [partitionApproxAux, SimpleGraph.isIndepSet_iff]
  | succ j ih =>
    simp only [partitionApproxAux, TimeM.ret_bind, TimeM.ret_pure]
    have hsub := (@branchingMaxIndepSet_correct _ a b (G.comap (blockEmb n k j))
      (comapBlockDecRel k j G)).1
    have hlifted : G.IsIndepSet
        (((@branchingMaxIndepSet _ a b (G.comap (blockEmb n k j))
            (comapBlockDecRel k j G)).ret.map (blockEmb n k j) :
          Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy hadj
      simp only [Finset.mem_coe, Finset.mem_map] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hxy (congrArg _ h)
      exact hsub hu hv huv hadj
    split_ifs
    · exact hlifted
    · exact ih

/-- `partitionApproxMaxIndepSet` always returns an independent set in `G`. -/
theorem partitionApproxMaxIndepSet_isIndepSet {n : ℕ} (a b k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.IsIndepSet ((partitionApproxMaxIndepSet a b k G).ret : Set (Fin n)) :=
  partitionApproxAux_isIndepSet a b k G (numBlocks n k)

/-- `partitionApproxAlg` always returns an independent set in `G`. -/
theorem partitionApproxAlg_isIndepSet {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.IsIndepSet ((partitionApproxAlg a b G).ret : Set (Fin n)) :=
  partitionApproxMaxIndepSet_isIndepSet a b (approxBlockSizeM n).ret G

private lemma partitionApproxAux_block_le {n : ℕ} (a b k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) (j : ℕ) :
    ∀ r < j,
      (I.filter fun v : Fin n ↦ r * max 1 k ≤ v.1 ∧ v.1 < (r + 1) * max 1 k).card ≤
        (partitionApproxAux a b k G j).ret.card := by
  induction j with
  | zero => intro r hr; omega
  | succ j ih =>
    intro r hr
    simp only [partitionApproxAux, TimeM.ret_bind, TimeM.ret_pure]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · have hprev := ih r hlt
      split_ifs with hge <;> omega
    · let T : Finset (Fin (blockSize n k r)) :=
        Finset.univ.filter fun i ↦ blockEmb n k r i ∈ I
      have hT_ind : (G.comap (blockEmb n k r)).IsIndepSet (T : Set (Fin (blockSize n k r))) := by
        intro u hu v hv huv hadj
        have huI : blockEmb n k r u ∈ I := (Finset.mem_filter.mp hu).2
        have hvI : blockEmb n k r v ∈ I := (Finset.mem_filter.mp hv).2
        exact hI huI hvI ((blockEmb n k r).injective.ne huv) hadj
      have hopt := (@branchingMaxIndepSet_correct _ a b (G.comap (blockEmb n k r))
        (comapBlockDecRel k r G)).2 T hT_ind
      have hcard_eq : (I.filter fun v : Fin n ↦ r * max 1 k ≤ v.1 ∧ v.1 < (r + 1) * max 1 k).card =
          T.card := by
        refine Finset.card_bij
          (fun v hv ↦ ⟨v.1 - r * max 1 k, by
            have hv' := (Finset.mem_filter.mp hv).2
            have hvn := v.2
            dsimp only [blockSize]
            have hmul : (r + 1) * max 1 k = r * max 1 k + max 1 k := by ring
            omega⟩) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hvn := v.2
          have hmul : (r + 1) * max 1 k = r * max 1 k + max 1 k := by ring
          have hlt_bs : v.1 - r * max 1 k < blockSize n k r := by
            dsimp only [blockSize]; omega
          have heq : blockEmb n k r ⟨v.1 - r * max 1 k, hlt_bs⟩ = v := by
            apply Fin.ext
            change r * max 1 k + (v.1 - r * max 1 k) = v.1
            omega
          rw [heq]
          exact hv.1
        · intro v₁ hv₁ v₂ hv₂ h
          have h1 := (Finset.mem_filter.mp hv₁).2
          have h2 := (Finset.mem_filter.mp hv₂).2
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro i hi
          rw [Finset.mem_filter] at hi
          refine ⟨blockEmb n k r i, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨hi.2, ?_⟩
            have hi2 := i.2
            dsimp only [blockSize] at hi2
            change r * max 1 k ≤ r * max 1 k + i.1 ∧ r * max 1 k + i.1 < (r + 1) * max 1 k
            have hmul : (r + 1) * max 1 k = r * max 1 k + max 1 k := by ring
            omega
          · apply Fin.ext
            change r * max 1 k + i.1 - r * max 1 k = i.1
            omega
      have hlifted_card :
          ((@branchingMaxIndepSet _ a b (G.comap (blockEmb n k r))
              (comapBlockDecRel k r G)).ret.map (blockEmb n k r)).card =
          (@branchingMaxIndepSet _ a b (G.comap (blockEmb n k r))
              (comapBlockDecRel k r G)).ret.card :=
        Finset.card_map _
      rw [hcard_eq]
      split_ifs with hge <;> omega

/-- Pigeonhole bound (`main.tex:632`): `G.indepNum ≤ numBlocks n k * ret.card`. -/
theorem indepNum_le_numBlocks_mul_partitionApprox {n : ℕ} (a b k : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.indepNum ≤ numBlocks n k * (partitionApproxMaxIndepSet a b k G).ret.card := by
  obtain ⟨I, hI_ind, hI_card⟩ := G.exists_isNIndepSet_indepNum
  have hcov : I ⊆ (Finset.range (numBlocks n k)).biUnion
      (fun r ↦ I.filter fun v : Fin n ↦ r * max 1 k ≤ v.1 ∧ v.1 < (r + 1) * max 1 k) := by
    intro v hv
    rw [Finset.mem_biUnion]
    set m := max 1 k
    have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 k)
    refine ⟨v.1 / m, ?_, ?_⟩
    · rw [Finset.mem_range]
      dsimp only [numBlocks]
      have hv_lt : v.1 < n := v.2
      have h1 : v.1 + 1 ≤ n := hv_lt
      have hdiv_le : v.1 / m < (n + m - 1) / m := by
        have hlt : v.1 / m * m + m ≤ n + m - 1 := by
          have := Nat.div_mul_le_self v.1 m
          omega
        have hq : (v.1 / m + 1) * m ≤ n + m - 1 := by
          have : (v.1 / m + 1) * m = v.1 / m * m + m := by ring
          omega
        exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hm).mpr hq)
      exact hdiv_le
    · rw [Finset.mem_filter]
      refine ⟨hv, ?_, ?_⟩
      · exact Nat.div_mul_le_self v.1 m
      · have hmod := Nat.mod_lt v.1 hm
        have hdm := Nat.div_add_mod v.1 m
        have hmul : (v.1 / m + 1) * m = m * (v.1 / m) + m := by ring
        omega
  calc
    G.indepNum = I.card := hI_card.symm
    _ ≤ ((Finset.range (numBlocks n k)).biUnion
          (fun r ↦ I.filter fun v : Fin n ↦
            r * max 1 k ≤ v.1 ∧ v.1 < (r + 1) * max 1 k)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ r ∈ Finset.range (numBlocks n k),
          (I.filter fun v : Fin n ↦ r * max 1 k ≤ v.1 ∧ v.1 < (r + 1) * max 1 k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Finset.range (numBlocks n k),
          (partitionApproxMaxIndepSet a b k G).ret.card := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        exact partitionApproxAux_block_le a b k G hI_ind (numBlocks n k) r
          (Finset.mem_range.mp hr)
    _ = numBlocks n k * (partitionApproxMaxIndepSet a b k G).ret.card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma numBlocks_mul_rpow_le {n : ℕ} (hn1 : 1 ≤ n) :
    (numBlocks n (approxBlockSize n) : ℝ) *
        (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) ≤ 2 * (n : ℝ) := by
  set x : ℝ := (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ))
  have hx_pos : 0 < x := by positivity
  by_cases hn1_eq : n = 1
  · subst hn1_eq
    have hx1 : x = 1 := by simp [x]
    have hk1 : approxBlockSize 1 = 1 := by simp [approxBlockSize]
    rw [hx1, hk1]
    norm_num [numBlocks]
  have hn2 : 2 ≤ n := by omega
  by_cases hn2_eq : n = 2
  · subst hn2_eq
    have hx2 : x = 2 := by simp [x]
    have hk2 : approxBlockSize 2 = 2 := by
      unfold approxBlockSize
      have h : (2 : ℝ) ^ Real.sqrt (Real.logb 2 ((2 : ℕ) : ℝ)) = 2 := by simp
      rw [h]
      norm_num
    rw [hx2, hk2]
    norm_num [numBlocks]
  have hn3 : 3 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hnR
    simpa using this
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hx2 : (2 : ℝ) ≤ x := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt1
  have hk_eq : approxBlockSize n = Nat.floor x := by
    unfold approxBlockSize
    have hge2 : 2 ≤ Nat.floor x := Nat.le_floor (by simpa using hx2)
    have hge1 : 1 ≤ Nat.floor ((2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ))) := by
      simpa [x] using le_trans (by norm_num : 1 ≤ 2) hge2
    exact max_eq_right hge1
  have hk_ge2 : 2 ≤ approxBlockSize n := by
    rw [hk_eq]
    exact Nat.le_floor (by simpa using hx2)
  have hmaxk : max 1 (approxBlockSize n) = approxBlockSize n := max_eq_right (by omega)
  by_cases h16 : n < 16
  · have hlog4 : Real.logb 2 (n : ℝ) < 4 := by
      have hn16 : (n : ℝ) < (2 : ℝ) ^ (4 : ℝ) := by
        have h1 : (n : ℝ) < 16 := by exact_mod_cast h16
        have h2 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
        linarith
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) hn16
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
    have hsqrt2 : Real.sqrt (Real.logb 2 (n : ℝ)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hx4 : x < 4 := by
      calc
        x = (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) := rfl
        _ < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hsqrt2
        _ = 4 := by norm_num
    have hk_lt4 : approxBlockSize n < 4 := by
      rw [hk_eq]
      exact (Nat.floor_lt (by positivity)).mpr (by simpa using hx4)
    have hk_cases : approxBlockSize n = 2 ∨ approxBlockSize n = 3 := by omega
    rcases hk_cases with hk2 | hk3
    · have hx3 : x < 3 := by
        have hlt := Nat.lt_floor_add_one x
        have hfl : Nat.floor x = 2 := by omega
        rw [hfl] at hlt
        norm_num at hlt
        exact hlt
      have hnb : 3 * numBlocks n (approxBlockSize n) ≤ 2 * n := by
        rw [numBlocks, hmaxk, hk2]
        omega
      have hnbR : 3 * (numBlocks n (approxBlockSize n) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast hnb
      have hnb_nn : (0 : ℝ) ≤ (numBlocks n (approxBlockSize n) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hn4 : 4 ≤ n := by
        by_contra hlt4
        have hn3_eq : n = 3 := by omega
        subst hn3_eq
        have hlog3 : Real.logb 2 (3 : ℝ) < (9 : ℝ) / 4 := by
          have h1 : (3 : ℝ) < (2 : ℝ) ^ (2 : ℝ) := by norm_num
          have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h1
          rw [Real.logb_rpow (by norm_num) (by norm_num)] at h2
          linarith
        have hsqrt32 : Real.sqrt (Real.logb 2 (3 : ℝ)) < (3 : ℝ) / 2 := by
          rw [Real.sqrt_lt' (by norm_num)]
          linarith
        have hx_lt : x < (2 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hsqrt32
        have h232_lt3 : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3 := by
          by_contra hge
          push Not at hge
          have hsq := pow_le_pow_left₀ (by norm_num) hge 2
          have hlhs : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          linarith
        have hfl_lt : Nat.floor x < 3 :=
          (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
        omega
      have hnb : 4 * numBlocks n (approxBlockSize n) ≤ 2 * n := by
        rw [numBlocks, hmaxk, hk3]
        omega
      have hnbR : 4 * (numBlocks n (approxBlockSize n) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast hnb
      have hnb_nn : (0 : ℝ) ≤ (numBlocks n (approxBlockSize n) : ℝ) := Nat.cast_nonneg _
      nlinarith
  · push Not at h16
    have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h16
    have hlog4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by
        calc
          (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
          _ ≤ (n : ℝ) := hn16R
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hx4 : (4 : ℝ) ≤ x := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt2
    have hk4 : 4 ≤ approxBlockSize n := by
      rw [hk_eq]
      exact Nat.le_floor (by simpa using hx4)
    have hsqrt_half : Real.sqrt (Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (n : ℝ) / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith
    have hx_le_sqrt : x ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      calc
        x = (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) := rfl
        _ ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt_half
        _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * ((1 : ℝ) / 2)) := by ring_nf
        _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 2) := Real.rpow_mul (by norm_num) _ _
        _ = (n : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    have hsqrt_n_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) / 4 := by
      have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ ((n : ℝ) / 4) ^ 2 := by
        have hlhs : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
        rw [hlhs]
        nlinarith
      by_contra hlt
      push Not at hlt
      have hlt_sq : ((n : ℝ) / 4) ^ 2 < ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
        pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
      linarith
    have hx_le_n4 : x ≤ (n : ℝ) / 4 := hx_le_sqrt.trans hsqrt_n_le
    set k := approxBlockSize n
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hnb_le : (numBlocks n k : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
      have h1 : numBlocks n k * k ≤ n + k := by
        dsimp only [numBlocks]
        rw [hmaxk]
        have hle := Nat.div_mul_le_self (n + k - 1) k
        omega
      have h1R : (numBlocks n k : ℝ) * (k : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast h1
      have hdiv : (numBlocks n k : ℝ) ≤ ((n : ℝ) + (k : ℝ)) / (k : ℝ) :=
        (le_div_iff₀ hk_pos).mpr h1R
      have hsplit : ((n : ℝ) + (k : ℝ)) / (k : ℝ) = (n : ℝ) / (k : ℝ) + 1 := by
        rw [add_div, div_self (ne_of_gt hk_pos)]
      linarith
    have hx_lt_k1 : x < (k : ℝ) + 1 := by
      have hlt := Nat.lt_floor_add_one x
      rw [← hk_eq] at hlt
      exact hlt
    have hxk : x / (k : ℝ) ≤ 5 / 4 := by
      rw [div_le_iff₀ hk_pos]
      linarith
    calc
      (numBlocks n k : ℝ) * x ≤ ((n : ℝ) / (k : ℝ) + 1) * x :=
        mul_le_mul_of_nonneg_right hnb_le (le_of_lt hx_pos)
      _ = (n : ℝ) * (x / (k : ℝ)) + x := by ring
      _ ≤ (n : ℝ) * (5 / 4) + (n : ℝ) / 4 := by
          have h1 : (n : ℝ) * (x / (k : ℝ)) ≤ (n : ℝ) * (5 / 4) :=
            mul_le_mul_of_nonneg_left hxk (by linarith)
          linarith
      _ ≤ 2 * (n : ℝ) := by linarith

/-- Deterministic approximation ratio guarantee (`main.tex:635-640`): for every `n ≥ 1` and every
graph `G` on `Fin n`, `partitionApproxMaxIndepSet a b (approxBlockSize n) G` returns a nonempty
independent set achieving approximation ratio at most `2 * n / 2 ^ √(log₂ n)`. -/
theorem partitionApproxMaxIndepSet_ratio {n : ℕ} (hn1 : 1 ≤ n) (a b : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    1 ≤ (partitionApproxMaxIndepSet a b (approxBlockSize n) G).ret.card ∧
      (G.indepNum : ℝ) /
          ((partitionApproxMaxIndepSet a b (approxBlockSize n) G).ret.card : ℝ) ≤
        (2 * (n : ℝ)) / (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) := by
  have hind1 : 1 ≤ G.indepNum := by
    let s : Finset (Fin n) := {⟨0, hn1⟩}
    have hs : G.IsIndepSet (s : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [s, Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    have hle := hs.card_le_indepNum
    simpa [s] using hle
  have hpig := indepNum_le_numBlocks_mul_partitionApprox a b (approxBlockSize n) G
  have hcard1 : 1 ≤ (partitionApproxMaxIndepSet a b (approxBlockSize n) G).ret.card := by
    by_contra h0
    have hc0 : (partitionApproxMaxIndepSet a b (approxBlockSize n) G).ret.card = 0 := by omega
    rw [hc0, mul_zero] at hpig
    omega
  refine ⟨hcard1, ?_⟩
  have hcard_pos : (0 : ℝ) <
      ((partitionApproxMaxIndepSet a b (approxBlockSize n) G).ret.card : ℝ) := by
    exact_mod_cast hcard1
  have hpigR : (G.indepNum : ℝ) ≤
      (numBlocks n (approxBlockSize n) : ℝ) *
        ((partitionApproxMaxIndepSet a b (approxBlockSize n) G).ret.card : ℝ) := by
    exact_mod_cast hpig
  have h1 : (G.indepNum : ℝ) /
      ((partitionApproxMaxIndepSet a b (approxBlockSize n) G).ret.card : ℝ) ≤
      (numBlocks n (approxBlockSize n) : ℝ) :=
    (div_le_iff₀ hcard_pos).mpr hpigR
  have h2 : (numBlocks n (approxBlockSize n) : ℝ) ≤
      (2 * (n : ℝ)) / (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (numBlocks_mul_rpow_le hn1)
  exact h1.trans h2

private lemma rpow_sqrt_logb_le_self {n : ℕ} (hn1 : 1 ≤ n) :
    (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (n : ℝ) := by
  by_cases hn2 : n < 2
  · have : n = 1 := by omega
    subst this
    simp
  · push Not at hn2
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      simpa using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hnR
    have hsqrt_le : Real.sqrt (Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (n : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith
    calc
      (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ))
          ≤ (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt_le
      _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)

private lemma numBlocks_approxBlockSizeM_mul_rpow_le {n : ℕ} (hn1 : 1 ≤ n) :
    (numBlocks n (approxBlockSizeM n).ret : ℝ) *
        (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) ≤ 2 * (n : ℝ) := by
  set k := (approxBlockSizeM n).ret
  set x : ℝ := (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ))
  have hx_le_k : x ≤ (k : ℝ) := rpow_sqrt_logb_le_approxBlockSizeM hn1
  have hx_le_n : x ≤ (n : ℝ) := rpow_sqrt_logb_le_self hn1
  have hx_pos : 0 < x := by positivity
  have hk1 : 1 ≤ k := by
    rw [show k = 2 ^ (Nat.sqrt (Nat.log2 n) + 1) from ret_approxBlockSizeM n]
    exact Nat.one_le_pow _ _ (by norm_num)
  have hmaxk : max 1 k = k := max_eq_right hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hnb_le : (numBlocks n k : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
    have h1 : numBlocks n k * k ≤ n + k := by
      dsimp only [numBlocks]
      rw [hmaxk]
      have hle := Nat.div_mul_le_self (n + k - 1) k
      omega
    have h1R : (numBlocks n k : ℝ) * (k : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast h1
    have hdiv : (numBlocks n k : ℝ) ≤ ((n : ℝ) + (k : ℝ)) / (k : ℝ) :=
      (le_div_iff₀ hk_pos).mpr h1R
    rw [add_div, div_self (ne_of_gt hk_pos)] at hdiv
    exact hdiv
  have hxk : x / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hx_le_k
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    (numBlocks n k : ℝ) * x ≤ ((n : ℝ) / (k : ℝ) + 1) * x :=
      mul_le_mul_of_nonneg_right hnb_le (le_of_lt hx_pos)
    _ = (n : ℝ) * (x / (k : ℝ)) + x := by ring
    _ ≤ (n : ℝ) * 1 + (n : ℝ) := by
        have h1 : (n : ℝ) * (x / (k : ℝ)) ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hxk hn_nn
        linarith
    _ = 2 * (n : ℝ) := by ring

/-- Deterministic approximation ratio guarantee for `partitionApproxAlg` (`main.tex:635-640`):
for every `n ≥ 1` and every graph `G` on `Fin n`, `partitionApproxAlg a b G` returns a nonempty
independent set achieving approximation ratio at most `2 * n / 2 ^ √(log₂ n)`. -/
theorem partitionApproxAlg_ratio {n : ℕ} (hn1 : 1 ≤ n) (a b : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    1 ≤ (partitionApproxAlg a b G).ret.card ∧
      (G.indepNum : ℝ) / ((partitionApproxAlg a b G).ret.card : ℝ) ≤
        (2 * (n : ℝ)) / (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) := by
  have hind1 : 1 ≤ G.indepNum := by
    let s : Finset (Fin n) := {⟨0, hn1⟩}
    have hs : G.IsIndepSet (s : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [s, Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    simpa [s] using hs.card_le_indepNum
  have hret_eq : (partitionApproxAlg a b G).ret =
      (partitionApproxMaxIndepSet a b (approxBlockSizeM n).ret G).ret := by
    simp [partitionApproxAlg]
  have hpig := indepNum_le_numBlocks_mul_partitionApprox a b (approxBlockSizeM n).ret G
  rw [← hret_eq] at hpig
  have hcard1 : 1 ≤ (partitionApproxAlg a b G).ret.card := by
    by_contra h0
    have hc0 : (partitionApproxAlg a b G).ret.card = 0 := by omega
    rw [hc0, mul_zero] at hpig
    omega
  refine ⟨hcard1, ?_⟩
  have hcard_pos : (0 : ℝ) < ((partitionApproxAlg a b G).ret.card : ℝ) := by
    exact_mod_cast hcard1
  have hpigR : (G.indepNum : ℝ) ≤
      (numBlocks n (approxBlockSizeM n).ret : ℝ) * ((partitionApproxAlg a b G).ret.card : ℝ) := by
    exact_mod_cast hpig
  exact ((div_le_iff₀ hcard_pos).mpr hpigR).trans
    ((le_div_iff₀ (by positivity)).mpr (numBlocks_approxBlockSizeM_mul_rpow_le hn1))

/-! ### 3. Expected Polynomial Running Time (Theorem 5.1, `main.tex:599-647`) -/

private lemma expectedNat_add {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    (c₁ c₂ : SimpleGraph V → ℕ) :
    expectedNat p (fun G ↦ c₁ G + c₂ G) = expectedNat p c₁ + expectedNat p c₂ := by
  rw [expectedNat_eq_sum_edgePMF, expectedNat_eq_sum_edgePMF, expectedNat_eq_sum_edgePMF,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  push_cast
  ring

private lemma expectedNat_const {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    (c : ℕ) : expectedNat p (fun _ : SimpleGraph V ↦ c) = (c : ℝ) := by
  rw [expectedNat_eq_sum_edgePMF, ← Finset.sum_mul, sum_toReal, one_mul]

private lemma expectedNat_partitionApproxAux {n : ℕ} (p : unitInterval)
    (a b k j : ℕ) :
    expectedNat p (fun G : SimpleGraph (Fin n) ↦
        (@partitionApproxAux n a b k G (Classical.decRel G.Adj) j).time) =
      1 + ∑ r ∈ Finset.range j,
        (expectedTime (n := blockSize n k r) p (branchingMaxIndepSet a b) +
          ((blockSize n k r : ℝ) + 1)) := by
  induction j with
  | zero =>
    have hfun : (fun G : SimpleGraph (Fin n) ↦
        (@partitionApproxAux n a b k G (Classical.decRel G.Adj) 0).time) =
        (fun _ ↦ 1) := by
      funext G
      simp [partitionApproxAux]
    rw [hfun, expectedNat_const]
    simp
  | succ j ih =>
    have hsplit : (fun G : SimpleGraph (Fin n) ↦
        (@partitionApproxAux n a b k G (Classical.decRel G.Adj) (j + 1)).time) =
        (fun G : SimpleGraph (Fin n) ↦
          (@partitionApproxAux n a b k G (Classical.decRel G.Adj) j).time +
            ((@branchingMaxIndepSet (blockSize n k j) a b (G.comap (blockEmb n k j))
                (Classical.decRel (G.comap (blockEmb n k j)).Adj)).time +
              (blockSize n k j + 1))) := by
      funext G
      simp only [partitionApproxAux, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have hdec : @comapBlockDecRel n k j G (Classical.decRel G.Adj) =
          Classical.decRel (G.comap (blockEmb n k j)).Adj :=
        Subsingleton.elim _ _
      rw [hdec]
    rw [hsplit, expectedNat_add, expectedNat_add, ih,
      expectedNat_comap (cost := fun H ↦
        (@branchingMaxIndepSet (blockSize n k j) a b H (Classical.decRel H.Adj)).time),
      expectedNat_const, ← expectedTime_eq_expectedNat, Finset.sum_range_succ]
    push_cast
    ring

/-- **Theorem 5.1** (`main.tex:599-647`): Given a constant $p \in (0, 1)$, there exists a
computable `TimeM ℕ` algorithm (`partitionApproxAlg a b`) that computes `approxBlockSizeM n` in
`TimeM ℕ`, deterministically finds a nonempty independent set in every graph $G$ on
$\mathrm{Fin}\, n$ ($n \ge 1$) within approximation ratio $\frac{2n}{2^{\sqrt{\log_2 n}}}$, and
runs in expected polynomial time on $G(\mathrm{Fin}\, n, p)$. -/
theorem theorem_5_1 {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ (a b : ℕ), 0 < a ∧ a < b ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsIndepSet ((partitionApproxAlg a b G).ret : Set (Fin n))) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ (partitionApproxAlg a b G).ret.card ∧
        (G.indepNum : ℝ) / ((partitionApproxAlg a b G).ret.card : ℝ) ≤
          (2 * (n : ℝ)) / (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ))) ∧
      ∃ C > (0 : ℝ), ∃ d : ℕ, ∀ n : ℕ, 1 ≤ n →
        expectedTime (n := n) p
          (fun G _ ↦ partitionApproxAlg a b G) ≤
          C * (n : ℝ) ^ d := by
  obtain ⟨a, b, ha, hab, _, c, hc_pos, hth1⟩ := theorem_2_1 hp0 hp1
  refine ⟨a, b, ha, hab,
    fun n G _ ↦ partitionApproxAlg_isIndepSet a b G,
    fun n hn1 G _ ↦ partitionApproxAlg_ratio hn1 a b G,
    46, by norm_num, 4 * Nat.ceil c + 2, ?_⟩
  intro n hn1
  set k := (approxBlockSizeM n).ret
  set d₀ : ℕ := Nat.ceil c
  have hc_le_d0 : c ≤ (d₀ : ℝ) := Nat.le_ceil c
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hterm : ∀ r ∈ Finset.range (numBlocks n k),
      expectedTime (n := blockSize n k r) p (branchingMaxIndepSet a b) +
        ((blockSize n k r : ℝ) + 1) ≤ 35 * (n : ℝ) ^ (4 * d₀ + 1) := by
    intro r _
    set s := blockSize n k r
    have hs_le_n : s ≤ n := by
      dsimp only [s, blockSize]
      exact le_trans (min_le_right _ _) (Nat.sub_le _ _)
    have hs_le_k : s ≤ k := by
      have hk1 : 1 ≤ k := by
        rw [show k = 2 ^ (Nat.sqrt (Nat.log2 n) + 1) from ret_approxBlockSizeM n]
        exact Nat.one_le_pow _ _ (by norm_num)
      dsimp only [s, blockSize]
      exact le_trans (min_le_left _ _) (by rw [max_eq_right hk1])
    have hs_exp : expectedTime (n := s) p (branchingMaxIndepSet a b) ≤
        32 * (n : ℝ) ^ (4 * d₀) := by
      by_cases hs2 : s < 2
      · rw [expectedTime_eq_expectedNat]
        refine expectedNat_le_const p _ _ fun G ↦ ?_
        have hw := @time_branchingMaxIndepSet_worst_le s a b G (Classical.decRel G.Adj)
        have h4s : 8 * 4 ^ s ≤ 32 := by
          have : 4 ^ s ≤ 4 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hwR : ((@branchingMaxIndepSet s a b G (Classical.decRel G.Adj)).time : ℝ) ≤ 32 := by
          exact_mod_cast le_trans hw h4s
        have hnd0 : (1 : ℝ) ≤ (n : ℝ) ^ (4 * d₀) := one_le_pow₀ hn1R
        nlinarith
      · push Not at hs2
        have h2 := hth1 s hs2
        have hn2 : 2 ≤ n := le_trans hs2 hs_le_n
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
          simpa using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hnR
        have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) := by linarith
        have hk_le_x : (k : ℝ) ≤ 2 * (2 : ℝ) ^ Real.sqrt (Real.logb 2 (n : ℝ)) :=
          approxBlockSizeM_le_two_mul_rpow hn1
        have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ (1 + Real.sqrt (Real.logb 2 (n : ℝ))) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
          exact hk_le_x
        have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
        have hs_le_pow : (s : ℝ) ≤ (2 : ℝ) ^ (1 + Real.sqrt (Real.logb 2 (n : ℝ))) :=
          le_trans (by exact_mod_cast hs_le_k) hk_le_pow
        have hlogs_le : Real.logb 2 (s : ℝ) ≤ 1 + Real.sqrt (Real.logb 2 (n : ℝ)) := by
          have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hs_le_pow
          rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
        have hlogs_nn : 0 ≤ Real.logb 2 (s : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
        have hlogsq : (Real.logb 2 (s : ℝ)) ^ 2 ≤ 4 * Real.logb 2 (n : ℝ) := by
          have hsq1 : (Real.logb 2 (s : ℝ)) ^ 2 ≤ (1 + Real.sqrt (Real.logb 2 (n : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hlogs_nn hlogs_le 2
          have hsq2 : (1 + Real.sqrt (Real.logb 2 (n : ℝ))) ^ 2 ≤
              2 + 2 * (Real.sqrt (Real.logb 2 (n : ℝ))) ^ 2 := by
            nlinarith [sq_nonneg (1 - Real.sqrt (Real.logb 2 (n : ℝ)))]
          rw [Real.sq_sqrt hlogn_nn] at hsq2
          linarith
        have hbound_n : (2 : ℝ) ^ (c * (Real.logb 2 (s : ℝ)) ^ 2) ≤ (n : ℝ) ^ (4 * d₀) := by
          calc
            (2 : ℝ) ^ (c * (Real.logb 2 (s : ℝ)) ^ 2)
                ≤ (2 : ℝ) ^ (c * (4 * Real.logb 2 (n : ℝ))) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (mul_le_mul_of_nonneg_left hlogsq (le_of_lt hc_pos))
            _ ≤ (2 : ℝ) ^ ((4 * d₀ : ℕ) * Real.logb 2 (n : ℝ)) := by
                  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                  push_cast
                  have hmul : 4 * c ≤ 4 * (d₀ : ℝ) := by linarith
                  nlinarith [mul_le_mul_of_nonneg_right hmul hlogn_nn]
            _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * ((4 * d₀ : ℕ) : ℝ)) := by ring_nf
            _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ ((4 * d₀ : ℕ) : ℝ) :=
                  Real.rpow_mul (by norm_num) _ _
            _ = (n : ℝ) ^ ((4 * d₀ : ℕ) : ℝ) := by
                  rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
            _ = (n : ℝ) ^ (4 * d₀) := Real.rpow_natCast _ _
        have hnd0_nn : (0 : ℝ) ≤ (n : ℝ) ^ (4 * d₀) := by positivity
        linarith
    have hpow_step : (n : ℝ) ^ (4 * d₀) ≤ (n : ℝ) ^ (4 * d₀ + 1) :=
      pow_le_pow_right₀ hn1R (Nat.le_succ _)
    have hs_le_pow : (s : ℝ) ≤ (n : ℝ) ^ (4 * d₀ + 1) := by
      have hsR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
      have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (4 * d₀ + 1) := by
        simpa using pow_le_pow_right₀ hn1R (show 1 ≤ 4 * d₀ + 1 by omega)
      linarith
    have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (4 * d₀ + 1) := one_le_pow₀ hn1R
    linarith
  have hnb_le_n : numBlocks n k ≤ n := by
    dsimp only [numBlocks]
    have hk1 : 1 ≤ max 1 k := le_max_left 1 k
    have hmul : n + max 1 k ≤ max 1 k * n + 1 := by nlinarith
    exact Nat.div_le_of_le_mul (by omega)
  rw [expectedTime_eq_expectedNat]
  have halg_time : (fun G : SimpleGraph (Fin n) ↦
      (@partitionApproxAlg n a b G (Classical.decRel G.Adj)).time) =
      fun G ↦ (approxBlockSizeM n).time +
        (@partitionApproxAux n a b k G (Classical.decRel G.Adj) (numBlocks n k)).time := by
    funext G
    simp [partitionApproxAlg, partitionApproxMaxIndepSet, k]
  rw [halg_time, expectedNat_add, expectedNat_const, expectedNat_partitionApproxAux]
  have hsum_le : ∑ r ∈ Finset.range (numBlocks n k),
      (expectedTime (n := blockSize n k r) p (branchingMaxIndepSet a b) +
        ((blockSize n k r : ℝ) + 1)) ≤ 35 * (n : ℝ) ^ (4 * d₀ + 2) := by
    calc
      ∑ r ∈ Finset.range (numBlocks n k),
          (expectedTime (n := blockSize n k r) p (branchingMaxIndepSet a b) +
            ((blockSize n k r : ℝ) + 1))
          ≤ ∑ _r ∈ Finset.range (numBlocks n k), (35 * (n : ℝ) ^ (4 * d₀ + 1)) :=
            Finset.sum_le_sum hterm
      _ = (numBlocks n k : ℝ) * (35 * (n : ℝ) ^ (4 * d₀ + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (35 * (n : ℝ) ^ (4 * d₀ + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnb_le_n) (by positivity)
      _ = 35 * (n : ℝ) ^ (4 * d₀ + 2) := by rw [pow_succ]; ring
  have hthr_le : ((approxBlockSizeM n).time : ℝ) ≤ 10 * (n : ℝ) ^ (4 * d₀ + 2) := by
    have h1 : ((approxBlockSizeM n).time : ℝ) ≤ 4 * (n : ℝ) + 6 := by
      exact_mod_cast time_approxBlockSizeM_le n
    have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (4 * d₀ + 2) := by
      simpa using pow_le_pow_right₀ hn1R (show 1 ≤ 4 * d₀ + 2 by omega)
    nlinarith
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (4 * d₀ + 2) := one_le_pow₀ hn1R
  linarith

/-! ### 4. Concrete Non-Degenerate Witnesses -/

/-- The 4-cycle graph $C_4$ on `Fin 4`, with edges `0-1`, `1-2`, `2-3`, `3-0`. -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by omega⟩

/-- Decidable adjacency instance for `cycle4Graph`. -/
local instance instDecidableRelCycle4GraphAdj : DecidableRel cycle4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1))

/-- The 4-vertex path graph $P_4$ on `Fin 4`, with edges `0-1`, `1-2`, `2-3`. -/
def path4Graph : SimpleGraph (Fin 4) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by omega⟩

/-- Decidable adjacency instance for `path4Graph`. -/
local instance instDecidableRelPath4GraphAdj : DecidableRel path4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))

/-- Non-degenerate concrete witness for `branchingMaxIndepSet`, `paramIndepSetAlg`, and
`partitionApproxAlg` on `cycle4Graph`: `C₄` has independence number `2`, `branchingMaxIndepSet`
finds a maximum independent set of size `2`, `paramIndepSetAlg` accepts `k = 2` and rejects `k = 3`,
and `partitionApproxAlg` returns a valid nonempty independent set. -/
theorem witness_indepSet_cycle4 :
    cycle4Graph.indepNum = 2 ∧
      (branchingMaxIndepSet 1 2 cycle4Graph).ret.card = 2 ∧
      (paramIndepSetAlg 1 2 cycle4Graph 2).ret = true ∧
      (paramIndepSetAlg 1 2 cycle4Graph 3).ret = false ∧
      cycle4Graph.IsIndepSet ((partitionApproxAlg 1 2 cycle4Graph).ret : Set (Fin 4)) ∧
      1 ≤ (partitionApproxAlg 1 2 cycle4Graph).ret.card := by
  have hmax := branchingMaxIndepSet_correct 1 2 cycle4Graph
  have hcard_eq : (branchingMaxIndepSet 1 2 cycle4Graph).ret.card = cycle4Graph.indepNum :=
    cycle4Graph.maximumIndepSet_card_eq_indepNum _ hmax
  have hpair : cycle4Graph.IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · simp [cycle4Graph] at hadj
    · simp [cycle4Graph] at hadj
    · exact hxy rfl
  have hge2 : 2 ≤ cycle4Graph.indepNum := by
    have h := hpair.card_le_indepNum
    have hc : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    omega
  have hle2 : cycle4Graph.indepNum ≤ 2 := by
    obtain ⟨I, hI_ind, hI_card⟩ := cycle4Graph.exists_isNIndepSet_indepNum
    by_contra hgt
    have hge3 : 3 ≤ I.card := by omega
    have hnot01 : ¬ ((0 : Fin 4) ∈ I ∧ (1 : Fin 4) ∈ I) := by
      rintro ⟨h0, h1⟩; exact hI_ind h0 h1 (by decide) (by simp [cycle4Graph])
    have hnot23 : ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I) := by
      rintro ⟨h2, h3⟩; exact hI_ind h2 h3 (by decide) (by simp [cycle4Graph])
    have hsub : I ⊆ ({0, 1} : Finset (Fin 4)) ∪ ({2, 3} : Finset (Fin 4)) := by
      intro x _
      fin_cases x <;> simp
    have hcard_le : I.card ≤ (I ∩ {0, 1}).card + (I ∩ {2, 3}).card := by
      have hunion : I ⊆ (I ∩ {0, 1}) ∪ (I ∩ {2, 3}) := by
        intro x hx
        have hx' := hsub hx
        simp only [Finset.mem_union, Finset.mem_inter] at hx' ⊢
        rcases hx' with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    have h1 : (I ∩ {0, 1}).card ≤ 1 := by
      by_contra hgt1
      have hge2' : 2 ≤ (I ∩ {0, 1}).card := by omega
      have heq : I ∩ {0, 1} = {0, 1} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by simpa using hge2')
      have h0 : (0 : Fin 4) ∈ I := (Finset.mem_inter.mp (by rw [heq]; decide)).1
      have h1' : (1 : Fin 4) ∈ I := (Finset.mem_inter.mp (by rw [heq]; decide)).1
      exact hnot01 ⟨h0, h1'⟩
    have h2 : (I ∩ {2, 3}).card ≤ 1 := by
      by_contra hgt1
      have hge2' : 2 ≤ (I ∩ {2, 3}).card := by omega
      have heq : I ∩ {2, 3} = {2, 3} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by simpa using hge2')
      have h2' : (2 : Fin 4) ∈ I := (Finset.mem_inter.mp (by rw [heq]; decide)).1
      have h3 : (3 : Fin 4) ∈ I := (Finset.mem_inter.mp (by rw [heq]; decide)).1
      exact hnot23 ⟨h2', h3⟩
    omega
  have hind2 : cycle4Graph.indepNum = 2 := by omega
  have hpar2 : (paramIndepSetAlg 1 2 cycle4Graph 2).ret = true :=
    (paramIndepSetAlg_correct 1 2 cycle4Graph 2).mpr ⟨{0, 2}, hpair, by decide⟩
  have hpar3 : (paramIndepSetAlg 1 2 cycle4Graph 3).ret = false := by
    cases h : (paramIndepSetAlg 1 2 cycle4Graph 3).ret with
    | false => rfl
    | true =>
      obtain ⟨s, hs_ind, hs_card⟩ := (paramIndepSetAlg_correct 1 2 cycle4Graph 3).mp h
      have hle := hs_ind.card_le_indepNum
      omega
  refine ⟨hind2, by omega, hpar2, hpar3,
    partitionApproxAlg_isIndepSet 1 2 cycle4Graph,
    (partitionApproxAlg_ratio (by norm_num) 1 2 cycle4Graph).1⟩

/-- Non-degenerate concrete witness for `HasCommonSubgraph`, `bruteForceLCS`, `thresholdLCS`, and
`thresholdLCSComp` on `cycle4Graph` and `path4Graph`: `C₄` and `P₄` share a common induced `P₃`
(size `3`), are not isomorphic (no common induced subgraph of size `4`), and `bruteForceLCS`,
`thresholdLCS`, and `thresholdLCSComp` all return a largest common induced subgraph witness of
length `3`. -/
theorem witness_commonSubgraph_cycle4_path4 :
    HasCommonSubgraph cycle4Graph path4Graph 3 ∧
      ¬ HasCommonSubgraph cycle4Graph path4Graph 4 ∧
      (bruteForceLCS cycle4Graph path4Graph).ret.length = 3 ∧
      (thresholdLCS 3 cycle4Graph path4Graph).ret.length = 3 ∧
      (thresholdLCSComp cycle4Graph path4Graph).ret.length = 3 := by
  have hiso3 : IsCommonSubgraphIso cycle4Graph path4Graph [(0, 0), (1, 1), (2, 2)] := by
    refine ⟨by decide, by decide, ?_⟩
    intro p₁ hp₁ p₂ hp₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
    rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;>
      simp [cycle4Graph, path4Graph]
  have hhas3 : HasCommonSubgraph cycle4Graph path4Graph 3 := hiso3.hasCommonSubgraph
  have hnot4 : ¬ HasCommonSubgraph cycle4Graph path4Graph 4 := by
    rintro ⟨S₁, S₂, h₁, h₂, ⟨φ⟩⟩
    have hS₁ : S₁ = Finset.univ := Finset.eq_univ_of_card S₁ (by simpa using h₁)
    have hS₂ : S₂ = Finset.univ := Finset.eq_univ_of_card S₂ (by simpa using h₂)
    -- Every vertex of `C₄` has 2 neighbors in `S₁`, while vertex `0` of `P₄` has only 1 neighbor.
    let v0 : S₂ := ⟨0, hS₂ ▸ Finset.mem_univ 0⟩
    let u0 : S₁ := φ.symm v0
    have htwo : ∃ a b : S₁, a ≠ b ∧
        (cycle4Graph.induce (S₁ : Set (Fin 4))).Adj u0 a ∧
        (cycle4Graph.induce (S₁ : Set (Fin 4))).Adj u0 b := by
      rcases u0 with ⟨u, hu⟩
      fin_cases u
      · exact ⟨⟨1, hS₁ ▸ Finset.mem_univ 1⟩, ⟨3, hS₁ ▸ Finset.mem_univ 3⟩,
          fun h ↦ by have := congrArg Subtype.val h; simp at this,
          by simp [cycle4Graph], by simp [cycle4Graph]⟩
      · exact ⟨⟨0, hS₁ ▸ Finset.mem_univ 0⟩, ⟨2, hS₁ ▸ Finset.mem_univ 2⟩,
          fun h ↦ by have := congrArg Subtype.val h; simp at this,
          by simp [cycle4Graph], by simp [cycle4Graph]⟩
      · exact ⟨⟨1, hS₁ ▸ Finset.mem_univ 1⟩, ⟨3, hS₁ ▸ Finset.mem_univ 3⟩,
          fun h ↦ by have := congrArg Subtype.val h; simp at this,
          by simp [cycle4Graph], by simp [cycle4Graph]⟩
      · exact ⟨⟨0, hS₁ ▸ Finset.mem_univ 0⟩, ⟨2, hS₁ ▸ Finset.mem_univ 2⟩,
          fun h ↦ by have := congrArg Subtype.val h; simp at this,
          by simp [cycle4Graph], by simp [cycle4Graph]⟩
    rcases htwo with ⟨a, b, hab, ha, hb⟩
    have hfa : (path4Graph.induce (S₂ : Set (Fin 4))).Adj v0 (φ a) := by
      have := (φ.map_rel_iff' (a := u0) (b := a)).mpr ha
      simpa [u0] using this
    have hfb : (path4Graph.induce (S₂ : Set (Fin 4))).Adj v0 (φ b) := by
      have := (φ.map_rel_iff' (a := u0) (b := b)).mpr hb
      simpa [u0] using this
    have hfa1 : (φ a).1 = 1 := by
      change path4Graph.Adj 0 (φ a).1 at hfa
      have h := (φ a).1.2
      simp only [path4Graph] at hfa
      apply Fin.ext
      omega
    have hfb1 : (φ b).1 = 1 := by
      change path4Graph.Adj 0 (φ b).1 at hfb
      have h := (φ b).1.2
      simp only [path4Graph] at hfb
      apply Fin.ext
      omega
    exact hab (φ.injective (Subtype.ext (hfa1.trans hfb1.symm)))
  have hbf := bruteForceLCS_correct cycle4Graph path4Graph
  have hth := thresholdLCS_correct 3 cycle4Graph path4Graph
  have hcomp := thresholdLCSComp_correct cycle4Graph path4Graph
  have hbf_le : (bruteForceLCS cycle4Graph path4Graph).ret.length ≤ 3 := by
    by_contra hgt
    exact hnot4 (hbf.1.hasCommonSubgraph.of_le (by omega))
  have hth_le : (thresholdLCS 3 cycle4Graph path4Graph).ret.length ≤ 3 := by
    by_contra hgt
    exact hnot4 (hth.1.hasCommonSubgraph.of_le (by omega))
  have hcomp_le : (thresholdLCSComp cycle4Graph path4Graph).ret.length ≤ 3 := by
    by_contra hgt
    exact hnot4 (hcomp.1.hasCommonSubgraph.of_le (by omega))
  exact ⟨hhas3, hnot4, le_antisymm hbf_le (hbf.2 3 hhas3), le_antisymm hth_le (hth.2 3 hhas3),
    le_antisymm hcomp_le (hcomp.2 3 hhas3)⟩

end Papers.arxiv_1308_1556
