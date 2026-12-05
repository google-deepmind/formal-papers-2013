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

public import Papers.arxiv_1308_1556.MaxIndepSet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized Algorithm for Independent Set in Random Graphs (Theorem 3.1)

Formalizes Section 3 of `arXiv:1308.1556` (`\label{th2}`, `main.tex:360-411`):

- `paramIndepSetAlg`: computable `TimeM ℕ Bool` algorithm deciding whether a graph `G` on `Fin n`
  contains an independent set of size `k`. Using rational threshold `a / b ∈ (p, 1)`:
  1. When `k > L(n) = (1 / 3) log_{b / (b - a)} n` (tested in exact integer arithmetic via
     `n * (b - a) ^ (3 * k) < b ^ (3 * k)`), it enumerates all `k`-element vertex subsets via
     `chooseListsM` and tests each for independence via `isIndepListM`.
  2. When `k ≤ L(n)`, it runs the greedy minimum-degree loop `greedyMinDegAux` (repeatedly picking
     a minimum-degree vertex and deleting its closed neighborhood while `|S| ^ 3 > n ^ 2`),
     returning `true` if the resulting independent set has size at least `k`, and otherwise falling
     back to `bruteForceIndepSetM`.
- `paramIndepSetAlg_correct`: deterministic correctness for all `a, b, n, k` and all `G`.
- `theorem_3_1`: for any constant `0 < p < 1`, there exist rational parameters `(a, b)` and
  constants `c₁ > 0`, `C₂ > 0` depending only on `p` such that `paramIndepSetAlg a b` decides
  `k`-Independent Set on every `G` and runs in expected time at most
  `2 ^ (c₁ * k ^ 2) + C₂ * n ^ 3` on `G(Fin n, p)` for all `n, k : ℕ`.
-/

public section

namespace Papers.arxiv_1308_1556

open Cslib.Algorithms.Lean Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal

/-! ### 1. Computable Threshold, Subset Enumeration, and Greedy Minimum-Degree Routines -/

/-- Compute `(b ^ t, d ^ t)` iteratively, charging `t + 1` ticks. -/
def powPairM (b d : ℕ) : ℕ → TimeM ℕ (ℕ × ℕ)
  | 0 => do ✓ return (1, 1)
  | t + 1 => do
    ✓
    let p ← powPairM b d t
    return (b * p.1, d * p.2)

/-- Result of `powPairM`. -/
@[simp]
theorem ret_powPairM (b d t : ℕ) : (powPairM b d t).ret = (b ^ t, d ^ t) := by
  induction t with
  | zero => simp [powPairM]
  | succ t ih =>
    simp [powPairM, ih, pow_succ, mul_comm]

/-- Time cost of `powPairM`. -/
@[simp]
theorem time_powPairM (b d t : ℕ) : (powPairM b d t).time = t + 1 := by
  induction t with
  | zero => simp [powPairM]
  | succ t ih =>
    simp [powPairM, ih]
    omega

/-- Exact integer test for `k > (1 / 3) * log_{b / d} n`, i.e. `n * d ^ (3 * k) < b ^ (3 * k)`. -/
def exceedsLogThresholdM (b d n k : ℕ) : TimeM ℕ Bool := do
  let p ← powPairM b d (3 * k)
  ✓ return decide (n * p.2 < p.1)

/-- Result of `exceedsLogThresholdM`. -/
@[simp]
theorem ret_exceedsLogThresholdM (b d n k : ℕ) :
    (exceedsLogThresholdM b d n k).ret = decide (n * d ^ (3 * k) < b ^ (3 * k)) := by
  simp [exceedsLogThresholdM]

/-- Time cost of `exceedsLogThresholdM`. -/
@[simp]
theorem time_exceedsLogThresholdM (b d n k : ℕ) :
    (exceedsLogThresholdM b d n k).time = 3 * k + 2 := by
  simp [exceedsLogThresholdM]

/-- Scan a list of candidate vertex lists, returning `true` iff any is an independent set in `G`. -/
def anyIndepListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (List (Fin n)) → TimeM ℕ Bool
  | [] => pure false
  | L :: Ls => do
    ✓
    let ok ← isIndepListM G L
    if ok then return true else anyIndepListM G Ls

/-- Soundness and completeness of `anyIndepListM`. -/
theorem ret_anyIndepListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : List (List (Fin n))) :
    (anyIndepListM G Ls).ret = true ↔
      ∃ L ∈ Ls, G.IsIndepSet (L.toFinset : Set (Fin n)) := by
  induction Ls with
  | nil => simp [anyIndepListM]
  | cons L Ls ih =>
    simp only [anyIndepListM, TimeM.ret_bind]
    by_cases hok : (isIndepListM G L).ret = true
    · rw [ite_eq_left hok]
      simp only [TimeM.ret_pure, true_iff]
      exact ⟨L, List.mem_cons_self, (ret_isIndepListM G L).mp hok⟩
    · rw [ite_eq_right hok, ih]
      constructor
      · rintro ⟨M, hM, hInd⟩
        exact ⟨M, List.mem_cons_of_mem L hM, hInd⟩
      · rintro ⟨M, hM, hInd⟩
        simp only [List.mem_cons] at hM
        rcases hM with rfl | hM
        · exact absurd ((ret_isIndepListM G M).mpr hInd) hok
        · exact ⟨M, hM, hInd⟩

/-- Time bound for `anyIndepListM` when all candidate lists have length `k`. -/
theorem time_anyIndepListM_le {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : List (List (Fin n))) (hlen : ∀ L ∈ Ls, L.length = k) :
    (anyIndepListM G Ls).time ≤ Ls.length * (k * k + 2) := by
  induction Ls with
  | nil => simp [anyIndepListM]
  | cons L Ls ih =>
    simp only [anyIndepListM, TimeM.time_bind, TimeM.time_tick, time_isIndepListM, List.length_cons]
    have hL : L.length = k := hlen L List.mem_cons_self
    have hLs : (anyIndepListM G Ls).time ≤ Ls.length * (k * k + 2) :=
      ih fun M hM ↦ hlen M (List.mem_cons_of_mem L hM)
    rw [hL]
    split_ifs
    · simp only [TimeM.time_pure, add_zero]
      nlinarith
    · nlinarith

/-- Enumerate all `k`-element vertex subsets of `Fin n` and decide whether any is independent. -/
def hasKIndepSetEnumM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    TimeM ℕ Bool := do
  let subs ← chooseListsM k (List.finRange n)
  anyIndepListM G subs

/-- Exact correctness of `hasKIndepSetEnumM`. -/
theorem ret_hasKIndepSetEnumM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    (hasKIndepSetEnumM G k).ret = true ↔ ∃ s : Finset (Fin n), G.IsNIndepSet k s := by
  simp only [hasKIndepSetEnumM, TimeM.ret_bind, ret_anyIndepListM]
  constructor
  · rintro ⟨L, hLmem, hLind⟩
    have hsub : L.Sublist (List.finRange n) := sublist_mem_chooseListsM k _ L hLmem
    have hnd : L.Nodup := (List.nodup_finRange n).sublist hsub
    have hlen : L.length = k := length_mem_chooseListsM k _ L hLmem
    refine ⟨L.toFinset, hLind, ?_⟩
    rw [List.toFinset_card_of_nodup hnd, hlen]
  · rintro ⟨s, hsind, hscard⟩
    let L : List (Fin n) := (List.finRange n).filter (fun v ↦ decide (v ∈ s))
    have hsub : L.Sublist (List.finRange n) := List.filter_sublist
    have hnd : L.Nodup := (List.nodup_finRange n).filter _
    have hto : L.toFinset = s := by
      ext v
      simp [L]
    have hlen : L.length = k := by
      rw [← List.toFinset_card_of_nodup hnd, hto, hscard]
    refine ⟨L, mem_chooseListsM_of_sublist hsub hlen, ?_⟩
    rw [hto]
    exact hsind

/-- Time bound for `hasKIndepSetEnumM`. -/
theorem time_hasKIndepSetEnumM_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    (hasKIndepSetEnumM G k).time ≤ (k ^ 2 + k + 5) * n.choose k + 1 := by
  simp only [hasKIndepSetEnumM, TimeM.time_bind]
  have h1 := time_chooseListsM_le k (List.finRange n)
  rw [List.length_finRange] at h1
  have h2 := time_anyIndepListM_le G (chooseListsM k (List.finRange n)).ret
    (length_mem_chooseListsM k (List.finRange n))
  rw [length_chooseListsM, List.length_finRange] at h2
  have hsq : k * k = k ^ 2 := (pow_two k).symm
  rw [hsq] at h2
  nlinarith

/-- Scan `cur` maintaining a vertex of minimum degree inside `all`. -/
def findMinDegAuxM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all : List (Fin n)) (bestV : Fin n) (bestD : ℕ) : List (Fin n) → TimeM ℕ (Fin n × ℕ)
  | [] => pure (bestV, bestD)
  | v :: vs => do
    ✓
    let d ← degInListM G v all
    if d < bestD then
      findMinDegAuxM G all v d vs
    else
      findMinDegAuxM G all bestV bestD vs

/-- Specification of `findMinDegAuxM`. -/
theorem findMinDegAuxM_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all : List (Fin n)) (bestV : Fin n) (bestD : ℕ) (cur : List (Fin n))
    (hbest : bestD = (all.filter fun w ↦ decide (G.Adj bestV w)).length) :
    (findMinDegAuxM G all bestV bestD cur).ret.1 ∈ bestV :: cur ∧
      (findMinDegAuxM G all bestV bestD cur).ret.2 =
        (all.filter fun w ↦ decide (G.Adj (findMinDegAuxM G all bestV bestD cur).ret.1 w)).length ∧
      ∀ v ∈ bestV :: cur,
        (findMinDegAuxM G all bestV bestD cur).ret.2 ≤
          (all.filter fun w ↦ decide (G.Adj v w)).length := by
  induction cur generalizing bestV bestD with
  | nil =>
    simp only [findMinDegAuxM, TimeM.ret_pure, List.mem_singleton, true_and, forall_eq]
    exact ⟨hbest, le_of_eq hbest⟩
  | cons v vs ih =>
    simp only [findMinDegAuxM, TimeM.ret_bind, ret_degInListM]
    split_ifs with hlt
    · rcases ih v _ rfl with ⟨hmem, hdeg, hmin⟩
      refine ⟨?_, hdeg, ?_⟩
      · simp only [List.mem_cons] at hmem ⊢
        rcases hmem with hEq | hmem
        · exact Or.inr (Or.inl hEq)
        · exact Or.inr (Or.inr hmem)
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with hwEq | hwEq | hw
        · rw [hwEq]
          have hv := hmin v List.mem_cons_self
          omega
        · rw [hwEq]
          exact hmin v List.mem_cons_self
        · exact hmin w (List.mem_cons_of_mem v hw)
    · rcases ih bestV bestD hbest with ⟨hmem, hdeg, hmin⟩
      refine ⟨?_, hdeg, ?_⟩
      · simp only [List.mem_cons] at hmem ⊢
        rcases hmem with hEq | hmem
        · exact Or.inl hEq
        · exact Or.inr (Or.inr hmem)
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with hwEq | hwEq | hw
        · rw [hwEq]
          exact hmin bestV List.mem_cons_self
        · rw [hwEq]
          have hb := hmin bestV List.mem_cons_self
          omega
        · exact hmin w (List.mem_cons_of_mem bestV hw)

/-- Time of `findMinDegAuxM`. -/
theorem time_findMinDegAuxM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all : List (Fin n)) (bestV : Fin n) (bestD : ℕ) (cur : List (Fin n)) :
    (findMinDegAuxM G all bestV bestD cur).time = cur.length * (all.length + 1) := by
  induction cur generalizing bestV bestD with
  | nil => simp [findMinDegAuxM]
  | cons v vs ih =>
    simp only [findMinDegAuxM, TimeM.time_bind, TimeM.time_tick, time_degInListM, List.length_cons]
    split_ifs <;> rw [ih] <;> ring

/-- Find a minimum-degree vertex in a nonempty vertex list `u :: us`. -/
def findMinDegM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) (us : List (Fin n)) : TimeM ℕ (Fin n × ℕ) := do
  ✓
  let d0 ← degInListM G u (u :: us)
  findMinDegAuxM G (u :: us) u d0 us

/-- Specification of `findMinDegM`. -/
theorem findMinDegM_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) (us : List (Fin n)) :
    (findMinDegM G u us).ret.1 ∈ u :: us ∧
      (findMinDegM G u us).ret.2 =
        ((u :: us).filter fun w ↦ decide (G.Adj (findMinDegM G u us).ret.1 w)).length ∧
      ∀ v ∈ u :: us,
        (findMinDegM G u us).ret.2 ≤ ((u :: us).filter fun w ↦ decide (G.Adj v w)).length := by
  simp only [findMinDegM, TimeM.ret_bind, ret_degInListM]
  exact findMinDegAuxM_spec G (u :: us) u _ us rfl

/-- Time of `findMinDegM`. -/
theorem time_findMinDegM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) (us : List (Fin n)) :
    (findMinDegM G u us).time = (u :: us).length * ((u :: us).length + 1) := by
  simp only [findMinDegM, TimeM.time_bind, TimeM.time_tick, time_degInListM, time_findMinDegAuxM,
    List.length_cons]
  ring

private lemma length_filter_nonNbr_lt' {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : List (Fin n)} {v : Fin n} (hv : v ∈ S) :
    (S.filter (fun w ↦ !(w == v) && !decide (G.Adj v w))).length < S.length := by
  have h1 : (S.filter (fun w ↦ !(w == v) && !decide (G.Adj v w))).length ≤
      (S.filter (fun w ↦ !(w == v))).length := by
    clear hv
    induction S with
    | nil => simp
    | cons w ws ih =>
      simp only [List.filter_cons]
      cases (w == v) <;> cases decide (G.Adj v w) <;>
        simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  have h2 : (S.filter (fun w ↦ !(w == v))).length < S.length := by
    clear h1
    induction S with
    | nil => simp at hv
    | cons w ws ih =>
      simp only [List.filter_cons, List.length_cons]
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hws
      · simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · by_cases hEq : (w == v) = true
        · simp only [hEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)
        · have hne : (w == v) = false := Bool.eq_false_iff.mpr hEq
          simp only [hne, Bool.not_false, ↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ (ih hws)
  exact lt_of_le_of_lt h1 h2

private lemma length_partition_closedNbrs' {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : List (Fin n)} (hnd : S.Nodup) {v : Fin n} (hv : v ∈ S) :
    (S.filter (fun w ↦ !(w == v) && !decide (G.Adj v w))).length +
      (S.filter (fun w ↦ decide (G.Adj v w))).length + 1 = S.length := by
  induction S with
  | nil => simp at hv
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons, List.length_cons]
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hws
    · have hnot : ¬ G.Adj v v := G.loopless.irrefl v
      have hno_v : ∀ x ∈ ws, (x == v) = false := fun x hx ↦ by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hnd.1 hx
      have hsum : (ws.filter (fun x ↦ !(x == v) && !decide (G.Adj v x))).length +
          (ws.filter (fun x ↦ decide (G.Adj v x))).length = ws.length := by
        clear ih hnd
        induction ws with
        | nil => simp
        | cons u us ihu =>
          have hu : (u == v) = false := hno_v u List.mem_cons_self
          have hus : ∀ x ∈ us, (x == v) = false := fun x hx ↦ hno_v x (List.mem_cons_of_mem u hx)
          simp only [List.filter_cons, hu, Bool.not_false, Bool.true_and, List.length_cons]
          cases decide (G.Adj v u) <;> simp <;> have := ihu hus <;> omega
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_and, decide_eq_false hnot,
        Bool.false_eq_true, ↓reduceIte]
      omega
    · have hne : w ≠ v := by rintro rfl; exact hnd.1 hws
      have hbeq : (w == v) = false := beq_eq_false_iff_ne.mpr hne
      have hih := ih hnd.2 hws
      simp only [hbeq, Bool.not_false, Bool.true_and]
      cases decide (G.Adj v w) <;> simp <;> omega

/-- Greedy minimum-degree independent-set loop (Section 3 of `arXiv:1308.1556`): while
`|S| > n_orig ^ (2 / 3)` (equivalently `n_orig ^ 2 < |S| ^ 3`), pick a minimum-degree vertex `u`
in `S`, add `u` to the independent set, and delete `u` and its neighbors from `S`. -/
def greedyMinDegAux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (n_orig : ℕ) (S : List (Fin n)) : TimeM ℕ (Finset (Fin n)) :=
  match S with
  | [] => do ✓ return ∅
  | u :: us =>
    if n_orig ^ 2 < (u :: us).length ^ 3 then
      let udM := findMinDegM G u us
      let s1M := removeClosedNbrsM G udM.ret.1 (u :: us)
      let restM := greedyMinDegAux G n_orig s1M.ret
      ⟨insert udM.ret.1 restM.ret, udM.time + s1M.time + restM.time + 1⟩
    else
      do ✓ return ∅
termination_by S.length
decreasing_by
  rw [ret_removeClosedNbrsM]
  exact length_filter_nonNbr_lt' G (findMinDegM_spec G u us).1

/-- `greedyMinDegAux` always returns an independent set contained in `S.toFinset`. -/
theorem greedyMinDegAux_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (n_orig : ℕ) (S : List (Fin n)) :
    G.IsIndepSet ((greedyMinDegAux G n_orig S).ret : Set (Fin n)) ∧
      (greedyMinDegAux G n_orig S).ret ⊆ S.toFinset := by
  induction hlen : S.length using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    cases S with
    | nil =>
      rw [greedyMinDegAux]
      exact ⟨by simp [SimpleGraph.isIndepSet_iff], by simp⟩
    | cons u us =>
      rw [greedyMinDegAux]
      dsimp only
      split_ifs with hcond
      · set v := (findMinDegM G u us).ret.1
        have hv : v ∈ u :: us := (findMinDegM_spec G u us).1
        set S₁ := (removeClosedNbrsM G v (u :: us)).ret
        have hS₁_eq : S₁ = (u :: us).filter (fun w ↦ !(w == v) && !decide (G.Adj v w)) :=
          ret_removeClosedNbrsM G v (u :: us)
        have hlt : S₁.length < m := by
          rw [← hlen, hS₁_eq]
          exact length_filter_nonNbr_lt' G hv
        rcases ih S₁.length hlt S₁ rfl with ⟨hI_ind, hI_sub⟩
        set I := (greedyMinDegAux G n_orig S₁).ret
        have hS₁_sub : S₁.toFinset ⊆ (u :: us).toFinset := by
          intro x hx
          rw [List.mem_toFinset, hS₁_eq, List.mem_filter] at hx
          exact List.mem_toFinset.mpr hx.1
        have hnoAdj : ∀ w ∈ I, ¬ G.Adj v w := by
          intro w hw
          have := hI_sub hw
          rw [List.mem_toFinset, hS₁_eq, List.mem_filter] at this
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
          exact this.2.2
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.isIndepSet_iff]
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact hnoAdj y hy
          · exact fun hadj ↦ hnoAdj x hx hadj.symm
          · exact hI_ind hx hy hxy
        · intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact List.mem_toFinset.mpr hv
          · exact hS₁_sub (hI_sub hx)
      · exact ⟨by simp [SimpleGraph.isIndepSet_iff], by simp⟩

/-- Cubic deterministic time bound for `greedyMinDegAux`:
`(greedyMinDegAux G n_orig S).time ≤ 3 * S.length ^ 3 + S.length + 1`. -/
theorem time_greedyMinDegAux_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (n_orig : ℕ) (S : List (Fin n)) :
    (greedyMinDegAux G n_orig S).time ≤ 3 * S.length ^ 3 + S.length + 1 := by
  induction hlen : S.length using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    cases S with
    | nil =>
      subst hlen
      rw [greedyMinDegAux]
      simp
    | cons u us =>
      rw [greedyMinDegAux]
      dsimp only
      split_ifs with hcond
      · dsimp only
        set v := (findMinDegM G u us).ret.1
        have hv : v ∈ u :: us := (findMinDegM_spec G u us).1
        set S₁ := (removeClosedNbrsM G v (u :: us)).ret
        have hS₁_eq : S₁ = (u :: us).filter (fun w ↦ !(w == v) && !decide (G.Adj v w)) :=
          ret_removeClosedNbrsM G v (u :: us)
        have hlt : S₁.length < m := by
          rw [← hlen, hS₁_eq]
          exact length_filter_nonNbr_lt' G hv
        have hrest := ih S₁.length hlt S₁ rfl
        rw [time_findMinDegM, time_removeClosedNbrsM, hlen]
        cases m with
        | zero => simp at hlen
        | succ k =>
          have hS₁_le : S₁.length ≤ k := by omega
          have hcub_le : S₁.length ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hS₁_le 3
          have hcub : 3 * k ^ 3 + (k + 1) * (k + 1 + 1) + (k + 1) + k + 2 ≤
              3 * (k + 1) ^ 3 + (k + 1) + 1 := by
            nlinarith
          omega
      · simp

/-- Purely integer size-growth invariant for `greedyMinDegAux`: if every subset `T` of size
`> n ^ (2 / 3)` contains a vertex with `b * (deg_T(v) + 1) ≤ a * |T|`, then the independent set
`I = (greedyMinDegAux G n S).ret` satisfies
`((b - a) ^ I.card * S.length) ^ 3 ≤ (b ^ I.card) ^ 3 * n ^ 2`. -/
theorem greedyMinDegAux_card_bound {n a b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hgood : ∀ T : Finset (Fin n), n ^ 2 < T.card ^ 3 →
      ∃ u ∈ T, b * ((T.filter fun w ↦ @decide (G.Adj u w) (Classical.propDecidable _)).card + 1) ≤
        a * T.card)
    {S : List (Fin n)} (hnd : S.Nodup) :
    ((b - a) ^ (greedyMinDegAux G n S).ret.card * S.length) ^ 3 ≤
      (b ^ (greedyMinDegAux G n S).ret.card) ^ 3 * n ^ 2 := by
  induction hlen : S.length using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    cases S with
    | nil =>
      subst hlen
      rw [greedyMinDegAux]
      simp
    | cons u us =>
      rw [greedyMinDegAux]
      dsimp only
      split_ifs with hcond
      · dsimp only
        set v := (findMinDegM G u us).ret.1
        set d := (findMinDegM G u us).ret.2
        rcases findMinDegM_spec G u us with ⟨hv, hd_eq, hd_min⟩
        set S₁ := (removeClosedNbrsM G v (u :: us)).ret
        have hS₁_eq : S₁ = (u :: us).filter (fun w ↦ !(w == v) && !decide (G.Adj v w)) :=
          ret_removeClosedNbrsM G v (u :: us)
        have hnd1 : S₁.Nodup := by rw [hS₁_eq]; exact hnd.filter _
        have hlt : S₁.length < m := by
          rw [← hlen, hS₁_eq]
          exact length_filter_nonNbr_lt' G hv
        have hih := ih S₁.length hlt hnd1 rfl
        have hI_sub := (greedyMinDegAux_correct G n S₁).2
        have hv_not : v ∉ (greedyMinDegAux G n S₁).ret := by
          intro hmem
          have := hI_sub hmem
          rw [List.mem_toFinset, hS₁_eq, List.mem_filter] at this
          simp at this
        have hcard_ins : (insert v (greedyMinDegAux G n S₁).ret).card =
            (greedyMinDegAux G n S₁).ret.card + 1 :=
          Finset.card_insert_of_notMem hv_not
        rw [hcard_ins]
        have hcard_T : (u :: us).toFinset.card = (u :: us).length :=
          List.toFinset_card_of_nodup hnd
        obtain ⟨w₀, hw₀mem, hw₀deg⟩ := hgood (u :: us).toFinset (by rw [hcard_T]; exact hcond)
        have hw₀_list : w₀ ∈ u :: us := List.mem_toFinset.mp hw₀mem
        have hflt_eq : ((u :: us).toFinset.filter fun w ↦
            @decide (G.Adj w₀ w) (Classical.propDecidable _)).card =
            ((u :: us).filter fun w ↦ decide (G.Adj w₀ w)).length := by
          rw [← List.toFinset_card_of_nodup (hnd.filter _)]
          congr 1
          ext w
          simp [List.mem_toFinset]
        have hd_le : d ≤ ((u :: us).filter fun w ↦ decide (G.Adj w₀ w)).length := hd_min w₀ hw₀_list
        have hbd_le : b * (d + 1) ≤ a * (u :: us).length := by
          rw [hflt_eq, hcard_T] at hw₀deg
          exact (Nat.mul_le_mul_left b (Nat.succ_le_succ hd_le)).trans hw₀deg
        have hpart := length_partition_closedNbrs' G hnd hv
        rw [← hS₁_eq, ← hd_eq] at hpart
        have hshrink : (b - a) * (u :: us).length ≤ b * S₁.length := by
          have hmul : b * S₁.length + b * (d + 1) = b * (u :: us).length := by
            have : S₁.length + (d + 1) = (u :: us).length := by omega
            rw [← mul_add, this]
          rw [Nat.sub_mul]
          omega
        set r := (greedyMinDegAux G n S₁).ret.card
        have hstep1 : (b - a) ^ (r + 1) * (u :: us).length ≤
            b * ((b - a) ^ r * S₁.length) := by
          calc
            (b - a) ^ (r + 1) * (u :: us).length
                = (b - a) ^ r * ((b - a) * (u :: us).length) := by ring
            _ ≤ (b - a) ^ r * (b * S₁.length) := Nat.mul_le_mul_left _ hshrink
            _ = b * ((b - a) ^ r * S₁.length) := by ring
        rw [← hlen]
        calc
          ((b - a) ^ (r + 1) * (u :: us).length) ^ 3
              ≤ (b * ((b - a) ^ r * S₁.length)) ^ 3 := Nat.pow_le_pow_left hstep1 3
          _ = b ^ 3 * ((b - a) ^ r * S₁.length) ^ 3 := by ring
          _ ≤ b ^ 3 * ((b ^ r) ^ 3 * n ^ 2) := Nat.mul_le_mul_left _ hih
          _ = (b ^ (r + 1)) ^ 3 * n ^ 2 := by ring
      · simp only [TimeM.ret_bind, TimeM.ret_pure, Finset.card_empty, pow_zero, one_mul]
        rw [← hlen]
        omega

/-- Top-level computable parameterized Independent Set algorithm (Section 3 of `arXiv:1308.1556`):
decides whether `G` on `Fin n` contains an independent set of size `k`, using rational upper
degree-threshold `a / b ∈ (p, 1)`. -/
def paramIndepSetAlg {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    TimeM ℕ Bool :=
  if k = 0 then
    do ✓ return true
  else if n < k then
    do ✓ return false
  else
    let exM := exceedsLogThresholdM b (b - a) n k
    if exM.ret then
      let enumM := hasKIndepSetEnumM G k
      ⟨enumM.ret, exM.time + enumM.time⟩
    else
      let gM := greedyMinDegAux G n (List.finRange n)
      if k ≤ gM.ret.card then
        ⟨true, exM.time + gM.time + 1⟩
      else
        let bfM := bruteForceIndepSetM G (List.finRange n)
        ⟨decide (k ≤ bfM.ret.card), exM.time + gM.time + bfM.time + 1⟩

/-! ### 2. Exact Deterministic Correctness of `paramIndepSetAlg` -/

/-- Deterministic correctness: for every `a, b, n, k` and every graph `G` on `Fin n`,
`paramIndepSetAlg a b G k` returns `true` iff `G` contains an independent set of size `k`. -/
theorem paramIndepSetAlg_correct {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) :
    (paramIndepSetAlg a b G k).ret = true ↔ ∃ s : Finset (Fin n), G.IsNIndepSet k s := by
  unfold paramIndepSetAlg
  dsimp only
  split_ifs with hk0 hnk hex hgreedy
  · subst hk0
    simp only [TimeM.ret_bind, TimeM.ret_pure, true_iff]
    exact ⟨∅, by simp [SimpleGraph.isIndepSet_iff], rfl⟩
  · simp only [TimeM.ret_bind, TimeM.ret_pure, Bool.false_eq_true, false_iff, not_exists]
    intro s hs
    have hcard : s.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ s
    have hEq := hs.card_eq
    omega
  · exact ret_hasKIndepSetEnumM G k
  · simp only [true_iff]
    have hInd := (greedyMinDegAux_correct G n (List.finRange n)).1
    obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq hgreedy
    refine ⟨s, fun x hx y hy hxy ↦ hInd (hsub hx) (hsub hy) hxy, hcard⟩
  · simp only [decide_eq_true_eq]
    rcases bruteForceIndepSetM_correct G (List.finRange n) with ⟨hInd, _, hOpt⟩
    constructor
    · intro hle
      obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨s, fun x hx y hy hxy ↦ hInd (hsub hx) (hsub hy) hxy, hcard⟩
    · rintro ⟨s, hsind, hscard⟩
      have hsub : s ⊆ (List.finRange n).toFinset := by intro x _; simp
      have hle := hOpt s hsind hsub
      omega

/-! ### 3. Arithmetic Helpers and Branch Time Bounds -/

private lemma choose_le_pow_self' (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n k
  have h2 := Nat.descFactorial_le_pow n k
  have h3 := Nat.factorial_pos k
  nlinarith

private lemma quad_add_two_le_four_pow_two (n : ℕ) : n ^ 2 + 2 ≤ 4 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · rcases Nat.eq_or_lt_of_le hj with rfl | hj2
      · norm_num
      · have hsq : (j + 1) ^ 2 + 2 ≤ 2 * (j ^ 2 + 2) := by nlinarith
        have hpow : 4 * 2 ^ (j + 1) = 2 * (4 * 2 ^ j) := by ring
        omega

private lemma cube_le_pow_four (n : ℕ) : n ^ 3 ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · rcases Nat.eq_or_lt_of_le hj with rfl | hj2
      · norm_num
      · have h2 : 2 ≤ j := by omega
        have hsq : 2 * j ≤ j ^ 2 := by nlinarith
        have hcu : 2 * j ^ 2 ≤ j ^ 3 := by nlinarith
        have h3 : (j + 1) ^ 3 ≤ 4 * j ^ 3 := by nlinarith
        have h4 : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
        omega

private lemma sixteen_mul_le_two_pow_five (m : ℕ) (hm : 1 ≤ m) : 16 * m ≤ 2 ^ (5 * m) := by
  induction m with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have hih := ih hj
      have hpow : 2 ^ (5 * (j + 1)) = 32 * 2 ^ (5 * j) := by
        rw [mul_add, pow_add]
        norm_num
        ring
      omega

private lemma nat_rpow_four_thirds_le_sq {n m : ℕ} (h : n ^ 2 < m ^ 3) :
    (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (m : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hR : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by exact_mod_cast le_of_lt h
  have hpow : ((n : ℝ) ^ 2) ^ ((2 : ℝ) / 3) ≤ ((m : ℝ) ^ 3) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) hR (by positivity)
  have hlhs : ((n : ℝ) ^ 2) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hrhs : ((m : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
    norm_num
  linarith

/-- Branch 1 deterministic time bound (`k > L(n)`): `≤ 2 ^ ((5 + 3 log₂(b / (b - a))) * k ^ 2)`. -/
private lemma time_paramIndepSetAlg_branch1 {n k a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hex : n * (b - a) ^ (3 * k) < b ^ (3 * k))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((paramIndepSetAlg a b G k).time : ℝ) ≤
      (2 : ℝ) ^ ((5 + 3 * Real.logb 2 ((b : ℝ) / ((b - a : ℕ) : ℝ))) * (k : ℝ) ^ 2) := by
  have hk0 : k ≠ 0 := by omega
  have hnk : ¬ n < k := by omega
  have hba_pos : 0 < b - a := by omega
  set ratio : ℝ := (b : ℝ) / ((b - a : ℕ) : ℝ)
  have hratio_gt1 : 1 < ratio := by
    dsimp only [ratio]
    have hden_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr hba_pos
    rw [one_lt_div hden_pos]
    have : b - a < b := by omega
    exact_mod_cast this
  have htime : (paramIndepSetAlg a b G k).time ≤
      (3 * k + 2) + ((k ^ 2 + k + 5) * n.choose k + 1) := by
    unfold paramIndepSetAlg
    dsimp only
    rw [ite_eq_right hk0, ite_eq_right hnk, ret_exceedsLogThresholdM,
      ite_eq_left (decide_eq_true hex), time_exceedsLogThresholdM]
    dsimp only
    have h := time_hasKIndepSetEnumM_le G k
    omega
  have hn_lt : (n : ℝ) ≤ ratio ^ (3 * k) := by
    have hR : (n : ℝ) * ((b - a : ℕ) : ℝ) ^ (3 * k) ≤ (b : ℝ) ^ (3 * k) := by
      exact_mod_cast le_of_lt hex
    have hden : (0 : ℝ) < ((b - a : ℕ) : ℝ) ^ (3 * k) :=
      pow_pos (Nat.cast_pos.mpr hba_pos) _
    dsimp only [ratio]
    rw [div_pow, le_div_iff₀ hden]
    exact hR
  have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast choose_le_pow_self' n k
  have hnk_pow : (n : ℝ) ^ k ≤ ratio ^ (3 * k ^ 2) := by
    calc
      (n : ℝ) ^ k ≤ (ratio ^ (3 * k)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hn_lt k
      _ = ratio ^ (3 * k ^ 2) := by rw [← pow_mul]; congr 1; ring
  have hpoly : ((3 * k + 2) + 1 : ℝ) + ((k : ℝ) ^ 2 + (k : ℝ) + 5) ≤
      (2 : ℝ) ^ (5 * (k : ℝ) ^ 2) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h1 : ((3 * k + 2) + 1 : ℝ) + ((k : ℝ) ^ 2 + (k : ℝ) + 5) ≤ 16 * (k : ℝ) ^ 2 := by
      nlinarith
    have h2 : (16 : ℝ) * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (5 * k ^ 2) := by
      exact_mod_cast sixteen_mul_le_two_pow_five (k ^ 2) (by nlinarith)
    have hcast : (2 : ℝ) ^ (5 * k ^ 2) = (2 : ℝ) ^ (5 * (k : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    linarith
  have hratio_pow : ratio ^ (3 * k ^ 2) = (2 : ℝ) ^ (3 * Real.logb 2 ratio * (k : ℝ) ^ 2) := by
    have hr : ratio = (2 : ℝ) ^ (Real.logb 2 ratio) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    conv_lhs => rw [hr]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have h1_le_nk : (1 : ℝ) ≤ ratio ^ (3 * k ^ 2) := one_le_pow₀ (le_of_lt hratio_gt1)
  have hcast_t : ((paramIndepSetAlg a b G k).time : ℝ) ≤
      ((3 * k + 2) + 1 : ℝ) + ((k : ℝ) ^ 2 + (k : ℝ) + 5) * (n.choose k : ℝ) := by
    have hR : ((paramIndepSetAlg a b G k).time : ℝ) ≤
        (((3 * k + 2) + ((k ^ 2 + k + 5) * n.choose k + 1) : ℕ) : ℝ) := by
      exact_mod_cast htime
    push_cast at hR
    linarith
  calc
    ((paramIndepSetAlg a b G k).time : ℝ)
        ≤ ((3 * k + 2) + 1 : ℝ) + ((k : ℝ) ^ 2 + (k : ℝ) + 5) * (n.choose k : ℝ) := hcast_t
    _ ≤ (((3 * k + 2) + 1 : ℝ) + ((k : ℝ) ^ 2 + (k : ℝ) + 5)) * ratio ^ (3 * k ^ 2) := by
        have hcoeff_pos : (0 : ℝ) ≤ (k : ℝ) ^ 2 + (k : ℝ) + 5 := by positivity
        have h3k_pos : (0 : ℝ) ≤ ((3 * k + 2) + 1 : ℝ) := by positivity
        nlinarith
    _ ≤ (2 : ℝ) ^ (5 * (k : ℝ) ^ 2) * (2 : ℝ) ^ (3 * Real.logb 2 ratio * (k : ℝ) ^ 2) := by
        rw [← hratio_pow]
        exact mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = (2 : ℝ) ^ ((5 + 3 * Real.logb 2 ratio) * (k : ℝ) ^ 2) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring

/-- Uniform worst-case time bound in Branch 2 (`k ≤ L(n)`): `≤ 12 * n ^ 3 + 4 * 4 ^ n`. -/
private lemma time_paramIndepSetAlg_branch2_worst {n k a b : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hex : ¬ n * (b - a) ^ (3 * k) < b ^ (3 * k))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((paramIndepSetAlg a b G k).time : ℝ) ≤ 12 * (n : ℝ) ^ 3 + 4 * (4 : ℝ) ^ n := by
  have hk0 : k ≠ 0 := by omega
  have hnk : ¬ n < k := by omega
  have ht : (paramIndepSetAlg a b G k).time ≤
      (3 * k + 2) + (3 * n ^ 3 + n + 1) + (n ^ 2 + 2) * 2 ^ n + 1 := by
    unfold paramIndepSetAlg
    dsimp only
    rw [ite_eq_right hk0, ite_eq_right hnk, ret_exceedsLogThresholdM,
      ite_eq_right (by simp [hex]), time_exceedsLogThresholdM]
    have hg := time_greedyMinDegAux_le G n (List.finRange n)
    have hbf := time_bruteForceIndepSetM_le G (List.finRange n)
    rw [List.length_finRange] at hg hbf
    split_ifs <;> dsimp only <;> omega
  have hpoly := quad_add_two_le_four_pow_two n
  have hpow4 : (n ^ 2 + 2) * 2 ^ n ≤ 4 * 4 ^ n := by
    have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h4]
    nlinarith [Nat.one_le_two_pow (n := n)]
  have hcub : (3 * k + 2) + (3 * n ^ 3 + n + 1) + 1 ≤ 12 * n ^ 3 := by
    have hn1 : 1 ≤ n := by omega
    have h1 : n ≤ n ^ 3 := by nlinarith
    nlinarith
  have htot : (paramIndepSetAlg a b G k).time ≤ 12 * n ^ 3 + 4 * 4 ^ n := by omega
  exact_mod_cast htot

/-- Fast-path bound in Branch 2 when the greedy loop produces an independent set of size `≥ k`. -/
private lemma time_paramIndepSetAlg_branch2_fast {n k a b : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hex : ¬ n * (b - a) ^ (3 * k) < b ^ (3 * k))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hkr : k ≤ (greedyMinDegAux G n (List.finRange n)).ret.card) :
    ((paramIndepSetAlg a b G k).time : ℝ) ≤ 12 * (n : ℝ) ^ 3 := by
  have hk0 : k ≠ 0 := by omega
  have hnk : ¬ n < k := by omega
  have ht_fast : (paramIndepSetAlg a b G k).time ≤
      (3 * k + 2) + (3 * n ^ 3 + n + 1) + 1 := by
    unfold paramIndepSetAlg
    dsimp only
    rw [ite_eq_right hk0, ite_eq_right hnk, ret_exceedsLogThresholdM,
      ite_eq_right (by simp [hex]), time_exceedsLogThresholdM, ite_eq_left hkr]
    dsimp only
    have hg := time_greedyMinDegAux_le G n (List.finRange n)
    rw [List.length_finRange] at hg
    omega
  have hcub : (3 * k + 2) + (3 * n ^ 3 + n + 1) + 1 ≤ 12 * n ^ 3 := by
    have hn1 : 1 ≤ n := by omega
    have hsq : n ≤ n ^ 2 := by nlinarith
    have h1 : n ≤ n ^ 3 := by nlinarith
    nlinarith
  exact_mod_cast le_trans ht_fast hcub

/-! ### 4. Expected Computation Time `2 ^ O(k ^ 2) + O(n ^ 3)` (Theorem 3.1) -/

/-- **Theorem 3.1** (`\label{th2}`, `main.tex:360-411`): Given a constant $p \in (0, 1)$, there
exists a computable `TimeM ℕ Bool` algorithm (`paramIndepSetAlg a b`) that decides whether any
graph $G$ on $\mathrm{Fin}\, n$ contains an independent set of size $k$, and runs in expected
time $2^{O(k^2)} + O(n^3)$ on $G(\mathrm{Fin}\, n, p)$, i.e., there exist constants $c_1 > 0$ and
$C_2 > 0$ depending only on $p$ such that for all $n, k \in \mathbb{N}$, the expected computation
time is at most $2^{c_1 k^2} + C_2 n^3$. -/
theorem theorem_3_1 {p : ℝ≥0} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ (a b : ℕ), 0 < a ∧ a < b ∧
      (∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (paramIndepSetAlg a b G k).ret = true ↔ ∃ s : Finset (Fin n), G.IsNIndepSet k s) ∧
      ∃ c₁ > 0, ∃ C₂ > 0, ∀ (n k : ℕ),
        expectedTime (n := n) p (by exact_mod_cast le_of_lt hp1)
          (fun G _ ↦ paramIndepSetAlg a b G k) ≤
          (2 : ℝ) ^ (c₁ * (k : ℝ) ^ 2) + C₂ * (n : ℝ) ^ 3 := by
  have hp_le : p ≤ 1 := by exact_mod_cast le_of_lt hp1
  obtain ⟨q, hpq, hq1⟩ := exists_rat_btwn hp1
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_trans hp0 hpq
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq0
  set a : ℕ := q.num.natAbs
  set b : ℕ := q.den
  have hb_pos : 0 < b := q.pos
  have ha_cast : (a : ℝ) = (q.num : ℝ) := by
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hint : (a : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    exact_mod_cast hint
  have hq_eq : (a : ℝ) / (b : ℝ) = (q : ℝ) := by
    rw [ha_cast, Rat.cast_def]
  have ha_pos : 0 < a := by
    have : (0 : ℝ) < (a : ℝ) := by
      rw [ha_cast]; exact_mod_cast Rat.num_pos.mpr hq_pos
    exact_mod_cast this
  have hab : a < b := by
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have h1 : (a : ℝ) / (b : ℝ) < 1 := hq_eq.symm ▸ hq1
    have : (a : ℝ) < (b : ℝ) := (div_lt_one hbR).mp h1
    exact_mod_cast this
  have hba_pos : 0 < b - a := by omega
  set ratio : ℝ := (b : ℝ) / ((b - a : ℕ) : ℝ)
  have hratio_gt1 : 1 < ratio := by
    dsimp only [ratio]
    have hden_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr hba_pos
    rw [one_lt_div hden_pos]
    have : b - a < b := by omega
    exact_mod_cast this
  set c₁ : ℝ := 5 + 3 * Real.logb 2 ratio
  have hlogr_pos : 0 < Real.logb 2 ratio := Real.logb_pos (by norm_num) hratio_gt1
  have hc₁_pos : 0 < c₁ := by positivity
  set ε' : ℝ := ((a : ℝ) / (b : ℝ) - (p : ℝ)) / 2
  have hε'_pos : 0 < ε' := by dsimp only [ε']; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set μ' : ℝ := ε' ^ 2 / Real.log 2
  have hμ'_pos : 0 < μ' := by positivity
  set N₀ : ℕ := max 2 (max (Nat.ceil ((1 / ε') ^ 3)) (Nat.ceil ((3 / μ') ^ 3)))
  set C₂ : ℝ := 30 + (12 * (N₀ : ℝ) ^ 3 + 4 * (4 : ℝ) ^ N₀)
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨a, b, ha_pos, hab, fun _ k G _ ↦ paramIndepSetAlg_correct a b G k, c₁, hc₁_pos,
    C₂, hC₂_pos, ?_⟩
  intro n k
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have hpt : ∀ G : SimpleGraph (Fin n),
        ((@paramIndepSetAlg n a b G (Classical.decRel G.Adj) 0).time : ℝ) ≤ 1 := by
      intro G; simp [paramIndepSetAlg]
    rw [expectedTime_eq_expectedNat]
    have h1 := expectedNat_le_const p hp_le _ 1 hpt
    have hnonneg : (0 : ℝ) ≤ C₂ * (n : ℝ) ^ 3 := by positivity
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.rpow_zero]
    linarith
  by_cases hnk : n < k
  · have hpt : ∀ G : SimpleGraph (Fin n),
        ((@paramIndepSetAlg n a b G (Classical.decRel G.Adj) k).time : ℝ) ≤ 1 := by
      intro G; simp [paramIndepSetAlg, hk0, hnk]
    rw [expectedTime_eq_expectedNat]
    have h1 := expectedNat_le_const p hp_le _ 1 hpt
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c₁ * (k : ℝ) ^ 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hnonneg : (0 : ℝ) ≤ C₂ * (n : ℝ) ^ 3 := by positivity
    linarith
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkn : k ≤ n := Nat.le_of_not_lt hnk
  have hn1 : 1 ≤ n := le_trans hk1 hkn
  by_cases hex : n * (b - a) ^ (3 * k) < b ^ (3 * k)
  · rw [expectedTime_eq_expectedNat]
    have h1 := expectedNat_le_const p hp_le _ ((2 : ℝ) ^ (c₁ * (k : ℝ) ^ 2))
      (fun G ↦ time_paramIndepSetAlg_branch1 ha_pos hab hk1 hkn hex G)
    have hnonneg : (0 : ℝ) ≤ C₂ * (n : ℝ) ^ 3 := by positivity
    linarith
  · have hex_le : b ^ (3 * k) ≤ n * (b - a) ^ (3 * k) := Nat.le_of_not_lt hex
    have hworst : ∀ G : SimpleGraph (Fin n),
        ((@paramIndepSetAlg n a b G (Classical.decRel G.Adj) k).time : ℝ) ≤
          12 * (n : ℝ) ^ 3 + 4 * (4 : ℝ) ^ n :=
      fun G ↦ time_paramIndepSetAlg_branch2_worst hk1 hkn hex G
    by_cases hsmall : n < N₀
    · have hpt : ∀ G : SimpleGraph (Fin n),
          ((@paramIndepSetAlg n a b G (Classical.decRel G.Adj) k).time : ℝ) ≤
            C₂ * (n : ℝ) ^ 3 := by
        intro G
        have hw := hworst G
        have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hsmall
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h1 : 12 * (n : ℝ) ^ 3 ≤ 12 * (N₀ : ℝ) ^ 3 := by gcongr
        have h2 : 4 * (4 : ℝ) ^ n ≤ 4 * (4 : ℝ) ^ N₀ :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (le_of_lt hsmall)) (by norm_num)
        have h3 : 12 * (N₀ : ℝ) ^ 3 + 4 * (4 : ℝ) ^ N₀ ≤ C₂ := by dsimp only [C₂]; linarith
        have hcub1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1R
        nlinarith
      rw [expectedTime_eq_expectedNat]
      have h1 := expectedNat_le_const p hp_le _ _ hpt
      have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (c₁ * (k : ℝ) ^ 2) := by positivity
      linarith
    have hn_large : N₀ ≤ n := Nat.le_of_not_lt hsmall
    set bad : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) |
        ∃ T : Finset (Fin n), n ^ 2 < T.card ^ 3 ∧
          ∀ u ∈ T, ((p : ℝ) + ε') * (T.card : ℝ) <
            ((T.filter fun w ↦ @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ)}
    have hgood_time : ∀ G : SimpleGraph (Fin n), G ∉ bad →
        ((@paramIndepSetAlg n a b G (Classical.decRel G.Adj) k).time : ℝ) ≤ 12 * (n : ℝ) ^ 3 := by
      intro G hGnot
      have hgood_deg : ∀ T : Finset (Fin n), n ^ 2 < T.card ^ 3 →
          ∃ u ∈ T,
            b * ((T.filter fun w ↦ @decide (G.Adj u w) (Classical.propDecidable _)).card + 1) ≤
              a * T.card := by
        intro T hT
        have hnot : ¬ ∀ u ∈ T, ((p : ℝ) + ε') * (T.card : ℝ) <
            ((T.filter fun w ↦ @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ) :=
          fun hall ↦ hGnot ⟨T, hT, hall⟩
        push Not at hnot
        rcases hnot with ⟨u, huT, hudeg⟩
        refine ⟨u, huT, ?_⟩
        have h1_le_εT : (1 : ℝ) ≤ ε' * (T.card : ℝ) := by
          have hceil : Nat.ceil ((1 / ε') ^ 3) ≤ n :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_large
          have hn_ge : (1 / ε') ^ 3 ≤ (n : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
          have hTcub : (n : ℝ) ^ 2 ≤ (T.card : ℝ) ^ 3 := by exact_mod_cast le_of_lt hT
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have h1 : (1 / ε') ^ 3 ≤ (T.card : ℝ) ^ 3 := le_trans hn_ge (le_trans hn_sq hTcub)
          have hle : 1 / ε' ≤ (T.card : ℝ) := by
            by_contra hlt
            push Not at hlt
            have hlt3 : (T.card : ℝ) ^ 3 < (1 / ε') ^ 3 :=
              pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num)
            linarith
          linarith [(div_le_iff₀ hε'_pos).mp hle]
        have hsum_le : ((T.filter fun w ↦
            @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ) + 1 ≤
            ((a : ℝ) / (b : ℝ)) * (T.card : ℝ) := by
          have hpe2 : (p : ℝ) + ε' + ε' = (a : ℝ) / (b : ℝ) := by dsimp only [ε']; ring
          nlinarith
        have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
        have hmul : (b : ℝ) * (((T.filter fun w ↦
            @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ) + 1) ≤
            (a : ℝ) * (T.card : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hbR] at hsum_le
          linarith
        exact_mod_cast hmul
      have hinv := greedyMinDegAux_card_bound G hgood_deg (List.nodup_finRange n)
      rw [List.length_finRange] at hinv
      set r := (greedyMinDegAux G n (List.finRange n)).ret.card
      have hnr : n * (b - a) ^ (3 * r) ≤ b ^ (3 * r) := by
        have hpow_l : ((b - a) ^ r * n) ^ 3 = (b - a) ^ (3 * r) * n * n ^ 2 := by ring
        have hpow_r : (b ^ r) ^ 3 * n ^ 2 = b ^ (3 * r) * n ^ 2 := by ring
        rw [hpow_l, hpow_r] at hinv
        have hn2_pos : 0 < n ^ 2 := by positivity
        have h1 : (b - a) ^ (3 * r) * n ≤ b ^ (3 * r) := Nat.le_of_mul_le_mul_right hinv hn2_pos
        linarith
      have hkr : k ≤ r := by
        by_contra hlt
        push Not at hlt
        have hlt3 : 3 * r < 3 * k := by omega
        have hd_pos : 0 < 3 * k - 3 * r := by omega
        have hcross : b ^ (3 * k) * (b - a) ^ (3 * r) ≤ b ^ (3 * r) * (b - a) ^ (3 * k) := by
          have h1 : b ^ (3 * k) * (n * (b - a) ^ (3 * r)) ≤
              (n * (b - a) ^ (3 * k)) * b ^ (3 * r) :=
            Nat.mul_le_mul hex_le hnr
          have h2 : n * (b ^ (3 * k) * (b - a) ^ (3 * r)) ≤
              n * (b ^ (3 * r) * (b - a) ^ (3 * k)) := by linarith
          exact Nat.le_of_mul_le_mul_left h2 hn1
        have hsplit_b : b ^ (3 * k) = b ^ (3 * k - 3 * r) * b ^ (3 * r) := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt3)]
        have hsplit_ba : (b - a) ^ (3 * k) = (b - a) ^ (3 * k - 3 * r) * (b - a) ^ (3 * r) := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt3)]
        rw [hsplit_b, hsplit_ba] at hcross
        have hcommon_pos : 0 < b ^ (3 * r) * (b - a) ^ (3 * r) :=
          Nat.mul_pos (pow_pos hb_pos _) (pow_pos hba_pos _)
        have hcross' : b ^ (3 * k - 3 * r) * (b ^ (3 * r) * (b - a) ^ (3 * r)) ≤
            (b - a) ^ (3 * k - 3 * r) * (b ^ (3 * r) * (b - a) ^ (3 * r)) := by
          linarith
        have hble : b ^ (3 * k - 3 * r) ≤ (b - a) ^ (3 * k - 3 * r) :=
          Nat.le_of_mul_le_mul_right hcross' hcommon_pos
        have hblt : (b - a) ^ (3 * k - 3 * r) < b ^ (3 * k - 3 * r) :=
          Nat.pow_lt_pow_left (by omega) (Nat.ne_of_gt hd_pos)
        omega
      exact time_paramIndepSetAlg_branch2_fast hk1 hkn hex G hkr
    have hprob_bad : ((erdosRenyiPMF (Fin n) p hp_le).toOuterMeasure bad).toReal ≤
        (2 : ℝ) ^ n * (2 : ℝ) ^ (-(μ' * (n : ℝ) ^ ((4 : ℝ) / 3))) := by
      set bigSets : Finset (Finset (Fin n)) :=
        Finset.univ.filter fun T : Finset (Fin n) ↦ n ^ 2 < T.card ^ 3
      have hsub : bad ⊆ ⋃ T ∈ bigSets,
          {G : SimpleGraph (Fin n) |
            ∀ u ∈ T, ((p : ℝ) + ε') * (T.card : ℝ) <
              ((T.filter fun w ↦ @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ)} := by
        intro G hG
        rcases hG with ⟨T, hT, hall⟩
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) hall
      have hunion : ((erdosRenyiPMF (Fin n) p hp_le).toOuterMeasure bad).toReal ≤
          ∑ T ∈ bigSets, ((erdosRenyiPMF (Fin n) p hp_le).toOuterMeasure
            {G : SimpleGraph (Fin n) |
              ∀ u ∈ T, ((p : ℝ) + ε') * (T.card : ℝ) <
                ((T.filter fun w ↦
                  @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ)}).toReal := by
        have h1 := MeasureTheory.measure_mono
          (μ := (erdosRenyiPMF (Fin n) p hp_le).toOuterMeasure) hsub
        have h2 := MeasureTheory.measure_biUnion_finset_le
          (μ := (erdosRenyiPMF (Fin n) p hp_le).toOuterMeasure) bigSets
          (fun T ↦ {G : SimpleGraph (Fin n) |
            ∀ u ∈ T, ((p : ℝ) + ε') * (T.card : ℝ) <
              ((T.filter fun w ↦ @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ)})
        have h3 := ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _) (h1.trans h2)
        rwa [ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top _ _)] at h3
      have hterm : ∀ T ∈ bigSets,
          ((erdosRenyiPMF (Fin n) p hp_le).toOuterMeasure
            {G : SimpleGraph (Fin n) |
              ∀ u ∈ T, ((p : ℝ) + ε') * (T.card : ℝ) <
                ((T.filter fun w ↦
                  @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ)}).toReal ≤
            (2 : ℝ) ^ (-(μ' * (n : ℝ) ^ ((4 : ℝ) / 3))) := by
        intro T hT
        have hTbig : n ^ 2 < T.card ^ 3 := (Finset.mem_filter.mp hT).2
        have hT1 : 1 ≤ T.card := by
          by_contra h0
          have hc0 : T.card = 0 := by omega
          rw [hc0] at hTbig
          simp at hTbig
        have h1 := prob_induce_no_low_deg_le hp_le hε'_pos T rfl hT1
        have h2 := nat_rpow_four_thirds_le_sq hTbig
        refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        dsimp only [μ']
        nlinarith
      have hcard_le : (bigSets.card : ℝ) ≤ (2 : ℝ) ^ n := by
        have h1 : bigSets.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
        exact_mod_cast h1
      calc
        _ ≤ ∑ T ∈ bigSets, ((erdosRenyiPMF (Fin n) p hp_le).toOuterMeasure _).toReal := hunion
        _ ≤ ∑ _T ∈ bigSets, (2 : ℝ) ^ (-(μ' * (n : ℝ) ^ ((4 : ℝ) / 3))) :=
            Finset.sum_le_sum hterm
        _ = (bigSets.card : ℝ) * (2 : ℝ) ^ (-(μ' * (n : ℝ) ^ ((4 : ℝ) / 3))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-(μ' * (n : ℝ) ^ ((4 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have hfallback_le : (12 * (n : ℝ) ^ 3 + 4 * (4 : ℝ) ^ n) *
        ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(μ' * (n : ℝ) ^ ((4 : ℝ) / 3)))) ≤ 16 := by
      have hn_cub_le : (n : ℝ) ^ 3 ≤ (4 : ℝ) ^ n := by exact_mod_cast cube_le_pow_four n
      have hfactor : 12 * (n : ℝ) ^ 3 + 4 * (4 : ℝ) ^ n ≤ 16 * (4 : ℝ) ^ n := by linarith
      have h8n : (4 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (3 * (n : ℝ)) := by
        calc
          (4 : ℝ) ^ n * (2 : ℝ) ^ n = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          _ = ((2 : ℝ) ^ (3 : ℝ)) ^ (n : ℝ) := by rw [Real.rpow_natCast]; norm_num
          _ = (2 : ℝ) ^ (3 * (n : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
      have hexp_nonpos : 3 * (n : ℝ) - μ' * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ 0 := by
        have hceil : Nat.ceil ((3 / μ') ^ 3) ≤ n :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_large
        have hn_ge : (3 / μ') ^ 3 ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
        have h13 : 3 / μ' ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
          have hpow := Real.rpow_le_rpow (by positivity) hn_ge (by positivity : (0 : ℝ) ≤ 1 / 3)
          have hlhs : ((3 / μ') ^ 3) ^ ((1 : ℝ) / 3) = 3 / μ' := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          linarith
        have h3le : 3 ≤ μ' * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          linarith [(div_le_iff₀ hμ'_pos).mp h13]
        have hsplit : (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          calc
            (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 3) := by norm_num
            _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_add hn0 1 _
            _ = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
        rw [hsplit]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      calc
        (12 * (n : ℝ) ^ 3 + 4 * (4 : ℝ) ^ n) *
            ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(μ' * (n : ℝ) ^ ((4 : ℝ) / 3))))
            ≤ (16 * (4 : ℝ) ^ n) *
                ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(μ' * (n : ℝ) ^ ((4 : ℝ) / 3)))) :=
            mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ = 16 * ((4 : ℝ) ^ n * (2 : ℝ) ^ n *
              (2 : ℝ) ^ (-(μ' * (n : ℝ) ^ ((4 : ℝ) / 3)))) := by ring
        _ = 16 * (2 : ℝ) ^ (3 * (n : ℝ) - μ' * (n : ℝ) ^ ((4 : ℝ) / 3)) := by
            rw [h8n, ← Real.rpow_add (by norm_num), sub_eq_add_neg]
        _ ≤ 16 * (2 : ℝ) ^ (0 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_nonpos) (by norm_num)
        _ = 16 := by simp
    rw [expectedTime_eq_expectedNat]
    have hadd := expectedNat_le_add_mul_prob p hp_le
      (fun G ↦ (@paramIndepSetAlg n a b G (Classical.decRel G.Adj) k).time) bad
      (by positivity : (0 : ℝ) ≤ 12 * (n : ℝ) ^ 3) hgood_time hworst
    have hmul_le : (12 * (n : ℝ) ^ 3 + 4 * (4 : ℝ) ^ n) *
        ((erdosRenyiPMF (Fin n) p hp_le).toOuterMeasure bad).toReal ≤ 16 :=
      (mul_le_mul_of_nonneg_left hprob_bad (by positivity)).trans hfallback_le
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hcub1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1R
    have hC2_ge : 28 ≤ C₂ := by
      dsimp only [C₂]
      have hpos : (0 : ℝ) ≤ 12 * (N₀ : ℝ) ^ 3 + 4 * (4 : ℝ) ^ N₀ := by positivity
      linarith
    have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (c₁ * (k : ℝ) ^ 2) := by positivity
    nlinarith

end Papers.arxiv_1308_1556
