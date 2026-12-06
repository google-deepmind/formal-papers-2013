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
public import Papers.arxiv_1308_1556.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1308_1556.DegreeConcentration
import Papers.arxiv_1308_1556.ThresholdAlgs

/-!
# Largest Common Induced Subgraph in Random Graphs (Lemmas 4.1–4.2 and Theorem 4.1)

Formalizes Section 4 of `arXiv:1308.1556` (`main.tex:429-581`):

- `isIsoZipM`, `findCommonSubgraphOfSizeM`, `searchUpToM`, `bruteForceLCS`: computable
  `TimeM ℕ` enumeration algorithms for testing common induced subgraphs of fixed size `l` and
  computing a largest common induced subgraph of `G` (on `Fin n`) and `H` (on `Fin m`).
- `lemma_4_1` (`main.tex:429-461`): `bruteForceLCS` computes a largest common
  induced subgraph in time `O(m ^ 2 * 2 ^ m * n ^ m) ≤ 2 ^ (h * m * log₂ n)` for all `n ≥ 2` and
  `1 ≤ m ≤ n`.
- `lcsThreshold`: common-subgraph size threshold `⌈n ^ (1 / 2) * (log₂ n) ^ (2 / 3)⌉`.
- `lemma_4_2` (`main.tex:463-509`): for independent Erdős–Rényi random graphs
  `G(Fin n, p)` and `H(Fin m, q)` (`0 < p, q < 1`, `m ≤ n`), the probability of sharing a common
  induced subgraph of size `lcsThreshold n` is at most `2 ^ (-μ * n * (log₂ n) ^ (4 / 3))` for a
  constant `μ > 0` depending only on `p` and `q`.
- `thresholdLCS`, `thresholdLCSComp`, and `theorem_4_1` (`main.tex:515-581`): computable
  thresholded enumeration algorithm finding a largest common induced subgraph of `G(Fin n, p)` and
  `H(Fin m, q)` (`m ≤ n`) in expected time `2 ^ (O(n ^ (1 / 2) * (log₂ n) ^ (5 / 3)))`.
-/

public section

namespace Papers.arxiv_1308_1556

open Cslib.Algorithms.Lean Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### 1. Computable Common-Subgraph Isomorphism Testing and Enumeration -/

/-- Test whether pair `p = (u, v)` has matching adjacencies in `G` and `H` against every pair in
`L`, charging `2` ticks per element of `L`. -/
def isIsoPairAuxM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (p : Fin n × Fin m) : List (Fin n × Fin m) → TimeM ℕ Bool
  | [] => pure true
  | q :: qs => do
    let b1 ← queryAdjM G p.1 q.1
    let b2 ← queryAdjM H p.2 q.2
    let rest ← isIsoPairAuxM G H p qs
    return ((b1 == b2) && rest)

/-- Result characterization of `isIsoPairAuxM`. -/
theorem ret_isIsoPairAuxM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (p : Fin n × Fin m) (L : List (Fin n × Fin m)) :
    (isIsoPairAuxM G H p L).ret = true ↔ ∀ q ∈ L, (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2) := by
  induction L with
  | nil => simp [isIsoPairAuxM]
  | cons q qs ih =>
    simp [isIsoPairAuxM, ih, beq_iff_eq]

/-- Exact time cost of `isIsoPairAuxM`. -/
@[simp]
theorem time_isIsoPairAuxM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (p : Fin n × Fin m) (L : List (Fin n × Fin m)) :
    (isIsoPairAuxM G H p L).time = 2 * L.length := by
  induction L with
  | nil => simp [isIsoPairAuxM]
  | cons q qs ih =>
    simp [isIsoPairAuxM, ih]
    omega

/-- Auxiliary pairwise adjacency check over `cur × all`. -/
def isIsoZipAuxM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (all : List (Fin n × Fin m)) : List (Fin n × Fin m) → TimeM ℕ Bool
  | [] => pure true
  | p :: ps => do
    let ok ← isIsoPairAuxM G H p all
    let rest ← isIsoZipAuxM G H all ps
    return (ok && rest)

/-- Result characterization of `isIsoZipAuxM`. -/
theorem ret_isIsoZipAuxM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (all cur : List (Fin n × Fin m)) :
    (isIsoZipAuxM G H all cur).ret = true ↔
      ∀ p ∈ cur, ∀ q ∈ all, (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2) := by
  induction cur with
  | nil => simp [isIsoZipAuxM]
  | cons p ps ih =>
    simp [isIsoZipAuxM, ret_isIsoPairAuxM, ih]

/-- Exact time cost of `isIsoZipAuxM`. -/
theorem time_isIsoZipAuxM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (all cur : List (Fin n × Fin m)) :
    (isIsoZipAuxM G H all cur).time = 2 * cur.length * all.length := by
  induction cur with
  | nil => simp [isIsoZipAuxM]
  | cons p ps ih =>
    simp [isIsoZipAuxM, ih, Nat.succ_mul]
    ring

/-- Test whether a zipped pairing `pairs` preserves all pairwise adjacencies between `G` and `H`. -/
def isIsoZipM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (pairs : List (Fin n × Fin m)) : TimeM ℕ Bool := do
  ✓ isIsoZipAuxM G H pairs pairs

/-- Result characterization of `isIsoZipM`. -/
theorem ret_isIsoZipM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (pairs : List (Fin n × Fin m)) :
    (isIsoZipM G H pairs).ret = true ↔
      ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, (G.Adj p₁.1 p₂.1 ↔ H.Adj p₁.2 p₂.2) := by
  simp [isIsoZipM, ret_isIsoZipAuxM]

/-- Exact time cost of `isIsoZipM`. -/
@[simp]
theorem time_isIsoZipM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (pairs : List (Fin n × Fin m)) :
    (isIsoZipM G H pairs).time = 1 + 2 * pairs.length * pairs.length := by
  simp [isIsoZipM, time_isIsoZipAuxM]

/-- Sequential timed search returning the first `some` output across a list. -/
def findFirstM {α β : Type*} (f : α → TimeM ℕ (Option β)) : List α → TimeM ℕ (Option β)
  | [] => pure none
  | a :: as => do
    let r ← f a
    match r with
    | some b => return some b
    | none => findFirstM f as

/-- Soundness of `findFirstM`: any `some b` returned came from some element `a ∈ xs`. -/
theorem findFirstM_eq_some {α β : Type*} {f : α → TimeM ℕ (Option β)} {xs : List α} {b : β}
    (h : (findFirstM f xs).ret = some b) :
    ∃ a ∈ xs, (f a).ret = some b := by
  induction xs with
  | nil => simp [findFirstM] at h
  | cons a as ih =>
    simp only [findFirstM, TimeM.ret_bind] at h
    cases hr : (f a).ret with
    | some b' =>
      rw [hr] at h
      simp only [TimeM.ret_pure, Option.some.injEq] at h
      subst h
      exact ⟨a, List.mem_cons_self, hr⟩
    | none =>
      rw [hr] at h
      rcases ih h with ⟨x, hx, hfx⟩
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- Completeness of `findFirstM`: returns `isSome` iff some `a ∈ xs` returns `isSome`. -/
theorem findFirstM_isSome {α β : Type*} (f : α → TimeM ℕ (Option β)) (xs : List α) :
    (findFirstM f xs).ret.isSome = true ↔ ∃ a ∈ xs, (f a).ret.isSome = true := by
  induction xs with
  | nil => simp [findFirstM]
  | cons a as ih =>
    simp only [findFirstM, TimeM.ret_bind]
    cases hr : (f a).ret with
    | some b =>
      simp only [TimeM.ret_pure, Option.isSome_some, true_iff]
      exact ⟨a, List.mem_cons_self, by simp [hr]⟩
    | none =>
      rw [ih]
      constructor
      · rintro ⟨x, hx, hfx⟩
        exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
      · rintro ⟨x, hx, hfx⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [hr] at hfx
        · exact ⟨x, hx, hfx⟩

/-- Time upper bound for `findFirstM` when every element takes at most `B` ticks. -/
theorem time_findFirstM_le {α β : Type*} (f : α → TimeM ℕ (Option β)) (xs : List α) (B : ℕ)
    (hB : ∀ a ∈ xs, (f a).time ≤ B) :
    (findFirstM f xs).time ≤ xs.length * B := by
  induction xs with
  | nil => simp [findFirstM]
  | cons a as ih =>
    simp only [findFirstM, TimeM.time_bind, List.length_cons, Nat.succ_mul]
    have ha : (f a).time ≤ B := hB a List.mem_cons_self
    cases hr : (f a).ret with
    | some b =>
      simp only [TimeM.time_pure, add_zero]
      omega
    | none =>
      dsimp only
      have hrest := ih (fun x hx ↦ hB x (List.mem_cons_of_mem a hx))
      omega

/-- Enumerate all `l`-subsets `S₁` of `G`, `l`-subsets `S₂` of `H`, and permutations `P` of `S₂`,
returning the first isomorphism witness `S₁.zip P` of size `l`, if one exists. -/
def findCommonSubgraphOfSizeM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (l : ℕ) :
    TimeM ℕ (Option (List (Fin n × Fin m))) := do
  let subs1 ← chooseListsM l (List.finRange n)
  let subs2 ← chooseListsM l (List.finRange m)
  findFirstM (fun S₁ ↦
    findFirstM (fun S₂ ↦ do
      let ps ← permsM S₂
      findFirstM (fun P ↦ do
        let ok ← isIsoZipM G H (S₁.zip P)
        return if ok then some (S₁.zip P) else none) ps) subs2) subs1

/-- Soundness of `findCommonSubgraphOfSizeM`: any returned list `pairs` has length `l` and is a
valid common induced subgraph isomorphism witness between `G` and `H`. -/
theorem findCommonSubgraphOfSizeM_sound {n m : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin m)) [DecidableRel G.Adj] [DecidableRel H.Adj] {l : ℕ}
    {pairs : List (Fin n × Fin m)}
    (h : (findCommonSubgraphOfSizeM G H l).ret = some pairs) :
    pairs.length = l ∧ IsCommonSubgraphIso G H pairs := by
  simp only [findCommonSubgraphOfSizeM, TimeM.ret_bind] at h
  rcases findFirstM_eq_some h with ⟨S₁, hS₁, h2⟩
  rcases findFirstM_eq_some h2 with ⟨S₂, hS₂, h3⟩
  simp only [TimeM.ret_bind] at h3
  rcases findFirstM_eq_some h3 with ⟨P, hP, h4⟩
  simp only [TimeM.ret_bind, TimeM.ret_pure] at h4
  have hS₁_len : S₁.length = l := length_mem_chooseListsM l (List.finRange n) S₁ hS₁
  have hS₂_len : S₂.length = l := length_mem_chooseListsM l (List.finRange m) S₂ hS₂
  have hS₁_nd : S₁.Nodup :=
    (List.nodup_finRange n).sublist (sublist_mem_chooseListsM l (List.finRange n) S₁ hS₁)
  have hS₂_nd : S₂.Nodup :=
    (List.nodup_finRange m).sublist (sublist_mem_chooseListsM l (List.finRange m) S₂ hS₂)
  have hP_perm : P.Perm S₂ := perm_of_mem_permsM hP
  have hP_len : P.length = l := hP_perm.length_eq.trans hS₂_len
  have hP_nd : P.Nodup := hP_perm.nodup_iff.mpr hS₂_nd
  by_cases hok : (isIsoZipM G H (S₁.zip P)).ret = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h4
    subst h4
    refine ⟨by simp [List.length_zip, hS₁_len, hP_len], ?_, ?_, (ret_isIsoZipM G H _).mp hok⟩
    · rw [List.map_fst_zip (by omega)]
      exact hS₁_nd
    · rw [List.map_snd_zip (by omega)]
      exact hP_nd
  · simp [hok] at h4

/-- Completeness of `findCommonSubgraphOfSizeM`: returns `isSome` iff `HasCommonSubgraph G H l`. -/
theorem findCommonSubgraphOfSizeM_isSome_iff {n m : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin m)) [DecidableRel G.Adj] [DecidableRel H.Adj] (l : ℕ) :
    (findCommonSubgraphOfSizeM G H l).ret.isSome = true ↔ HasCommonSubgraph G H l := by
  constructor
  · intro h
    cases hret : (findCommonSubgraphOfSizeM G H l).ret with
    | none => simp [hret] at h
    | some pairs =>
      obtain ⟨hlen, hiso⟩ := findCommonSubgraphOfSizeM_sound G H hret
      exact hlen ▸ hiso.hasCommonSubgraph
  · rintro ⟨S₁, S₂, h₁, h₂, ⟨φ⟩⟩
    classical
    let L₁ : List (Fin n) := (List.finRange n).filter (fun u ↦ decide (u ∈ S₁))
    let L₂ : List (Fin m) := (List.finRange m).filter (fun v ↦ decide (v ∈ S₂))
    have hL₁_sub : L₁.Sublist (List.finRange n) := List.filter_sublist
    have hL₂_sub : L₂.Sublist (List.finRange m) := List.filter_sublist
    have hL₁_nd : L₁.Nodup := (List.nodup_finRange n).sublist hL₁_sub
    have hL₂_nd : L₂.Nodup := (List.nodup_finRange m).sublist hL₂_sub
    have hL₁_mem : ∀ u, u ∈ L₁ ↔ u ∈ S₁ := fun u ↦ by simp [L₁]
    have hL₂_mem : ∀ v, v ∈ L₂ ↔ v ∈ S₂ := fun v ↦ by simp [L₂]
    have hL₁_fin : L₁.toFinset = S₁ := by ext u; simp [hL₁_mem]
    have hL₂_fin : L₂.toFinset = S₂ := by ext v; simp [hL₂_mem]
    have hL₁_len : L₁.length = l := by rw [← List.toFinset_card_of_nodup hL₁_nd, hL₁_fin, h₁]
    have hL₂_len : L₂.length = l := by rw [← List.toFinset_card_of_nodup hL₂_nd, hL₂_fin, h₂]
    let P : List (Fin m) := L₁.attach.map fun ⟨u, hu⟩ ↦ (φ ⟨u, (hL₁_mem u).mp hu⟩).1
    have hP_nd : P.Nodup := by
      refine List.nodup_map_iff_inj_on (List.nodup_attach.mpr hL₁_nd) |>.mpr ?_
      rintro ⟨u₁, hu₁⟩ _ ⟨u₂, hu₂⟩ _ heq
      exact Subtype.ext (congrArg (fun x : S₁ ↦ x.1) (φ.injective (Subtype.ext heq)))
    have hP_mem : ∀ v, v ∈ P ↔ v ∈ L₂ := by
      intro v
      rw [hL₂_mem]
      constructor
      · intro hv
        rcases List.mem_map.mp hv with ⟨⟨u, hu⟩, _, rfl⟩
        exact (φ ⟨u, (hL₁_mem u).mp hu⟩).2
      · intro hv
        refine List.mem_map.mpr ⟨⟨(φ.symm ⟨v, hv⟩).1, (hL₁_mem _).mpr (φ.symm ⟨v, hv⟩).2⟩,
          List.mem_attach _ _, ?_⟩
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)
    have hP_perm : P.Perm L₂ := (List.perm_ext_iff_of_nodup hP_nd hL₂_nd).mpr hP_mem
    have hok : (isIsoZipM G H (L₁.zip P)).ret = true := by
      rw [ret_isIsoZipM]
      intro p₁ hp₁ p₂ hp₂
      have hp_eq : ∀ p ∈ L₁.zip P, ∃ hu : p.1 ∈ S₁, p.2 = (φ ⟨p.1, hu⟩).1 := by
        intro p hp
        obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
        have hiL : i < L₁.length := by
          simp only [List.length_zip, P, List.length_map, List.length_attach, min_self] at hi
          exact hi
        have h1 : p.1 = L₁[i] := by rw [← hpi]; simp [List.getElem_zip]
        have h2 : p.2 = P[i]'(by simp [P, hiL]) := by rw [← hpi]; simp [List.getElem_zip]
        have hu : p.1 ∈ S₁ := (hL₁_mem _).mp (h1 ▸ List.getElem_mem hiL)
        refine ⟨hu, ?_⟩
        rw [h2]
        simp only [P, List.getElem_map, List.getElem_attach]
        exact congrArg (fun x : S₁ ↦ (φ x).1) (Subtype.ext h1.symm)
      rcases hp_eq p₁ hp₁ with ⟨hu₁, hv₁⟩
      rcases hp_eq p₂ hp₂ with ⟨hu₂, hv₂⟩
      rw [hv₁, hv₂]
      exact (φ.map_rel_iff' (a := ⟨p₁.1, hu₁⟩) (b := ⟨p₂.1, hu₂⟩)).symm
    simp only [findCommonSubgraphOfSizeM, TimeM.ret_bind]
    rw [findFirstM_isSome]
    refine ⟨L₁, mem_chooseListsM_of_sublist hL₁_sub hL₁_len, ?_⟩
    rw [findFirstM_isSome]
    refine ⟨L₂, mem_chooseListsM_of_sublist hL₂_sub hL₂_len, ?_⟩
    simp only [TimeM.ret_bind]
    rw [findFirstM_isSome]
    refine ⟨P, mem_permsM_of_perm hP_perm, ?_⟩
    simp [hok]

/-- Exact time upper bound for `findCommonSubgraphOfSizeM G H l` when `1 ≤ l ≤ m ≤ n`. -/
theorem time_findCommonSubgraphOfSizeM_le {n m l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (findCommonSubgraphOfSizeM G H l).time ≤
      27 * n.choose l * m.choose l * l.factorial * l ^ 2 := by
  simp only [findCommonSubgraphOfSizeM, TimeM.time_bind]
  have hch1 := time_chooseListsM_le l (List.finRange n)
  have hch2 := time_chooseListsM_le l (List.finRange m)
  rw [List.length_finRange] at hch1 hch2
  have hlen1 : (chooseListsM l (List.finRange n)).ret.length = n.choose l := by
    rw [length_chooseListsM, List.length_finRange]
  have hlen2 : (chooseListsM l (List.finRange m)).ret.length = m.choose l := by
    rw [length_chooseListsM, List.length_finRange]
  have houter : (findFirstM (fun S₁ ↦
      findFirstM (fun S₂ ↦ do
        let ps ← permsM S₂
        findFirstM (fun P ↦ do
          let ok ← isIsoZipM G H (S₁.zip P)
          return if ok then some (S₁.zip P) else none) ps)
        (chooseListsM l (List.finRange m)).ret)
      (chooseListsM l (List.finRange n)).ret).time ≤
      n.choose l * (m.choose l * (15 * l.factorial * l ^ 2)) := by
    rw [← hlen1]
    refine time_findFirstM_le _ _ _ fun S₁ hS₁ ↦ ?_
    have hS₁_len : S₁.length = l := length_mem_chooseListsM l (List.finRange n) S₁ hS₁
    rw [← hlen2]
    refine time_findFirstM_le _ _ _ fun S₂ hS₂ ↦ ?_
    have hS₂_len : S₂.length = l := length_mem_chooseListsM l (List.finRange m) S₂ hS₂
    simp only [TimeM.time_bind]
    have hp := time_permsM_le S₂
    rw [hS₂_len] at hp
    have hplen : (permsM S₂).ret.length = l.factorial := by rw [length_permsM, hS₂_len]
    have hinner : (findFirstM (fun P ↦ do
        let ok ← isIsoZipM G H (S₁.zip P)
        return if ok then some (S₁.zip P) else none) (permsM S₂).ret).time ≤
        l.factorial * (1 + 2 * l ^ 2) := by
      rw [← hplen]
      refine time_findFirstM_le _ _ _ fun P hP ↦ ?_
      have hP_len : P.length = l := (perm_of_mem_permsM hP).length_eq.trans hS₂_len
      simp only [TimeM.time_bind, time_isIsoZipM, TimeM.time_pure, add_zero, List.length_zip,
        hS₁_len, hP_len, min_self, pow_two]
      linarith
    have hfac_pos : 1 ≤ l.factorial := Nat.factorial_pos l
    have hsq : 3 * (l + 1) ^ 2 + (1 + 2 * l ^ 2) ≤ 15 * l ^ 2 := by nlinarith
    have hmul : 3 * (l + 1) ^ 2 * l.factorial + l.factorial * (1 + 2 * l ^ 2) ≤
        15 * l.factorial * l ^ 2 := by
      have : 3 * (l + 1) ^ 2 * l.factorial + l.factorial * (1 + 2 * l ^ 2) =
          l.factorial * (3 * (l + 1) ^ 2 + (1 + 2 * l ^ 2)) := by ring
      rw [this]
      calc
        l.factorial * (3 * (l + 1) ^ 2 + (1 + 2 * l ^ 2)) ≤ l.factorial * (15 * l ^ 2) :=
          Nat.mul_le_mul_left _ hsq
        _ = 15 * l.factorial * l ^ 2 := by ring
    omega
  have hc1_pos : 1 ≤ n.choose l := Nat.choose_pos (le_trans hlm hmn)
  have hc2_pos : 1 ≤ m.choose l := Nat.choose_pos hlm
  have hfac_pos : 1 ≤ l.factorial := Nat.factorial_pos l
  have hl_sq : 1 ≤ l ^ 2 := by nlinarith
  have hprod1 : n.choose l ≤ n.choose l * m.choose l * l.factorial := by
    calc
      n.choose l = n.choose l * 1 * 1 := by ring
      _ ≤ n.choose l * m.choose l * l.factorial :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hc2_pos) hfac_pos
  have hprod2 : m.choose l ≤ n.choose l * m.choose l * l.factorial := by
    calc
      m.choose l = 1 * m.choose l * 1 := by ring
      _ ≤ n.choose l * m.choose l * l.factorial :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hc1_pos) hfac_pos
  have hprod_pos : 1 ≤ n.choose l * m.choose l * l.factorial := le_trans hc1_pos hprod1
  have hl3 : 2 * l + 3 ≤ 5 * l ^ 2 := by nlinarith
  have hpre : ((2 * l + 3) * n.choose l + 1) + ((2 * l + 3) * m.choose l + 1) ≤
      12 * n.choose l * m.choose l * l.factorial * l ^ 2 := by
    have h1 : (2 * l + 3) * n.choose l ≤ 5 * (n.choose l * m.choose l * l.factorial) * l ^ 2 := by
      calc
        (2 * l + 3) * n.choose l ≤ (5 * l ^ 2) * (n.choose l * m.choose l * l.factorial) :=
          Nat.mul_le_mul hl3 hprod1
        _ = 5 * (n.choose l * m.choose l * l.factorial) * l ^ 2 := by ring
    have h2 : (2 * l + 3) * m.choose l ≤ 5 * (n.choose l * m.choose l * l.factorial) * l ^ 2 := by
      calc
        (2 * l + 3) * m.choose l ≤ (5 * l ^ 2) * (n.choose l * m.choose l * l.factorial) :=
          Nat.mul_le_mul hl3 hprod2
        _ = 5 * (n.choose l * m.choose l * l.factorial) * l ^ 2 := by ring
    have h3 : 2 ≤ 2 * (n.choose l * m.choose l * l.factorial) * l ^ 2 := by
      have hpos : 1 ≤ n.choose l * m.choose l * l.factorial * l ^ 2 :=
        Nat.mul_pos hprod_pos hl_sq
      nlinarith
    linarith
  have houter' : n.choose l * (m.choose l * (15 * l.factorial * l ^ 2)) =
      15 * n.choose l * m.choose l * l.factorial * l ^ 2 := by ring
  linarith

/-- Search common induced subgraphs of sizes `1, ..., k` in increasing order and return the
largest isomorphism witness found (or `[]` for size `0`). -/
def searchUpToM {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : ℕ → TimeM ℕ (List (Fin n × Fin m))
  | 0 => do ✓ return []
  | l + 1 => do
    let prev ← searchUpToM G H l
    let cur ← findCommonSubgraphOfSizeM G H (l + 1)
    match cur with
    | some pairs => return pairs
    | none => return prev

/-- Soundness and bounded maximality of `searchUpToM G H k`. -/
theorem searchUpToM_correct {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (k : ℕ) :
    IsCommonSubgraphIso G H (searchUpToM G H k).ret ∧
      ∀ l ≤ k, HasCommonSubgraph G H l → l ≤ (searchUpToM G H k).ret.length := by
  induction k with
  | zero =>
    refine ⟨?_, fun l hl _ ↦ by simp [searchUpToM]; omega⟩
    simpa [searchUpToM] using isCommonSubgraphIso_nil G H
  | succ k ih =>
    simp only [searchUpToM, TimeM.ret_bind]
    cases hcur : (findCommonSubgraphOfSizeM G H (k + 1)).ret with
    | some pairs =>
      simp only [TimeM.ret_pure]
      obtain ⟨hlen, hiso⟩ := findCommonSubgraphOfSizeM_sound G H hcur
      exact ⟨hiso, fun l hl _ ↦ by omega⟩
    | none =>
      simp only [TimeM.ret_pure]
      refine ⟨ih.1, fun l hl hhas ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hl with rfl | hlt
      · have hsome := (findCommonSubgraphOfSizeM_isSome_iff G H (k + 1)).mpr hhas
        simp [hcur] at hsome
      · exact ih.2 l (Nat.lt_succ_iff.mp hlt) hhas

/-- Exact summation time bound for `searchUpToM G H k` when `k ≤ m ≤ n`. -/
theorem time_searchUpToM_le {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (searchUpToM G H k).time ≤
      1 + ∑ l ∈ Finset.Icc 1 k, 27 * n.choose l * m.choose l * l.factorial * l ^ 2 := by
  induction k with
  | zero => simp [searchUpToM]
  | succ k ih =>
    have hprev := ih (le_trans (Nat.le_succ k) hkm)
    have hcur := time_findCommonSubgraphOfSizeM_le (show 1 ≤ k + 1 by omega) hkm hmn G H
    have hsum : ∑ l ∈ Finset.Icc 1 (k + 1), 27 * n.choose l * m.choose l * l.factorial * l ^ 2 =
        (∑ l ∈ Finset.Icc 1 k, 27 * n.choose l * m.choose l * l.factorial * l ^ 2) +
          27 * n.choose (k + 1) * m.choose (k + 1) * (k + 1).factorial * (k + 1) ^ 2 := by
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
    simp only [searchUpToM, TimeM.time_bind]
    cases (findCommonSubgraphOfSizeM G H (k + 1)).ret <;> simp only [TimeM.time_pure, add_zero] <;>
      omega

/-! ### 2. Brute-Force Largest Common Subgraph Algorithm (Lemma 4.1) -/

/-- Brute-force algorithm for the Largest Common Subgraph problem (Lemma 4.1, `main.tex:436-442`),
testing all sizes `1 ≤ l ≤ m` and returning the largest common induced subgraph isomorphism. -/
def bruteForceLCS {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : TimeM ℕ (List (Fin n × Fin m)) :=
  searchUpToM G H m

/-- Deterministic correctness of `bruteForceLCS`. -/
theorem bruteForceLCS_correct {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    IsLargestCommonSubgraph G H (bruteForceLCS G H).ret := by
  rcases searchUpToM_correct G H m with ⟨hiso, hmax⟩
  refine ⟨hiso, fun k hk ↦ ?_⟩
  have hkm : k ≤ m := by
    rcases hk with ⟨_, S₂, _, h₂, _⟩
    rw [← h₂]
    simpa using S₂.card_le_univ
  exact hmax k hkm hk

private lemma choose_mul_factorial_le_pow (n l : ℕ) : n.choose l * l.factorial ≤ n ^ l := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n l

/-- Explicit deterministic time bound for `bruteForceLCS` when `1 ≤ m ≤ n`. -/
theorem time_bruteForceLCS_le {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (bruteForceLCS G H).time ≤ 28 * m ^ 2 * 2 ^ m * n ^ m := by
  have hsum := time_searchUpToM_le (le_refl m) hmn G H
  have hterm : ∀ l ∈ Finset.Icc 1 m,
      27 * n.choose l * m.choose l * l.factorial * l ^ 2 ≤
        27 * m ^ 2 * n ^ m * m.choose l := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hcf : n.choose l * l.factorial ≤ n ^ m :=
      (choose_mul_factorial_le_pow n l).trans
        (Nat.pow_le_pow_right (le_trans hm1 hmn) hl.2)
    have hsq : l ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hl.2 2
    calc
      27 * n.choose l * m.choose l * l.factorial * l ^ 2
          = 27 * l ^ 2 * (n.choose l * l.factorial) * m.choose l := by ring
      _ ≤ 27 * m ^ 2 * n ^ m * m.choose l :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) hcf)
  have hch_sum : ∑ l ∈ Finset.Icc 1 m, m.choose l ≤ 2 ^ m := by
    calc
      ∑ l ∈ Finset.Icc 1 m, m.choose l
          ≤ ∑ l ∈ Finset.range (m + 1), m.choose l := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
            intro x hx
            rw [Finset.mem_Icc] at hx
            rw [Finset.mem_range]
            omega
      _ = 2 ^ m := Nat.sum_range_choose m
  have hbound : ∑ l ∈ Finset.Icc 1 m, 27 * n.choose l * m.choose l * l.factorial * l ^ 2 ≤
      27 * m ^ 2 * 2 ^ m * n ^ m := by
    calc
      ∑ l ∈ Finset.Icc 1 m, 27 * n.choose l * m.choose l * l.factorial * l ^ 2
          ≤ ∑ l ∈ Finset.Icc 1 m, 27 * m ^ 2 * n ^ m * m.choose l := Finset.sum_le_sum hterm
      _ = 27 * m ^ 2 * n ^ m * ∑ l ∈ Finset.Icc 1 m, m.choose l := (Finset.mul_sum _ _ _).symm
      _ ≤ 27 * m ^ 2 * n ^ m * 2 ^ m := Nat.mul_le_mul_left _ hch_sum
      _ = 27 * m ^ 2 * 2 ^ m * n ^ m := by ring
  have h1 : 1 ≤ m ^ 2 * 2 ^ m * n ^ m := by
    have hm2 : 1 ≤ m ^ 2 := by nlinarith
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hnm : 1 ≤ n ^ m := Nat.one_le_pow _ _ (le_trans hm1 hmn)
    exact Nat.mul_pos (Nat.mul_pos hm2 h2m) hnm
  change (searchUpToM G H m).time ≤ _
  linarith

private lemma bruteForce_poly_le_rpow {n m : ℕ} (hn2 : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    28 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m * (n : ℝ) ^ m ≤
      (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hmR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have h28 : (28 : ℝ) ≤ (n : ℝ) ^ (5 * m) := by
    have h1 : (28 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
    have h2 : (2 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hnR 5
    have h3 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ (5 * m) := pow_le_pow_right₀ hn1R (by omega)
    linarith
  have hm2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * m) := by
    have h1 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmR 2
    have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * m) := pow_le_pow_right₀ hn1R (by omega)
    linarith
  have h2m : (2 : ℝ) ^ m ≤ (n : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hnR m
  have hprod : 28 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m * (n : ℝ) ^ m ≤ (n : ℝ) ^ (9 * m) := by
    have hpow : (n : ℝ) ^ (5 * m) * (n : ℝ) ^ (2 * m) * (n : ℝ) ^ m * (n : ℝ) ^ m =
        (n : ℝ) ^ (9 * m) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [← hpow]
    gcongr
  have hlog_eq : (n : ℝ) ^ (9 * m) = (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hnr : (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    conv_lhs => rw [hnr]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  linarith

/-- **Lemma 4.1** (`main.tex:429-461`): The largest common induced subgraph problem
can be solved deterministically by `bruteForceLCS` in computation time
`O(m ^ 2 * 2 ^ m * n ^ m) ≤ 2 ^ (h * m * log₂ n)`, where `C > 0` and `h > 0` are universal
constants independent of `n` and `m` (valid for all `n ≥ 2` and `1 ≤ m ≤ n`). -/
theorem lemma_4_1 :
    ∃ C > (0 : ℝ), ∃ h > (0 : ℝ),
      (∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
        [DecidableRel G.Adj] [DecidableRel H.Adj],
        IsLargestCommonSubgraph G H (bruteForceLCS G H).ret) ∧
      ∀ (n m : ℕ), 2 ≤ n → 1 ≤ m → m ≤ n →
        ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
          [DecidableRel G.Adj] [DecidableRel H.Adj],
          ((bruteForceLCS G H).time : ℝ) ≤ C * (m : ℝ) ^ 2 * (2 : ℝ) ^ m * (n : ℝ) ^ m ∧
          C * (m : ℝ) ^ 2 * (2 : ℝ) ^ m * (n : ℝ) ^ m ≤
            (2 : ℝ) ^ (h * (m : ℝ) * Real.logb 2 (n : ℝ)) := by
  refine ⟨28, by norm_num, 9, by norm_num, fun _ _ G H _ _ ↦ bruteForceLCS_correct G H, ?_⟩
  intro n m hn2 hm1 hmn G H _ _
  exact ⟨by exact_mod_cast time_bruteForceLCS_le hm1 hmn G H, bruteForce_poly_le_rpow hn2 hm1 hmn⟩

/-! ### 3. Upper Bound on Common Subgraph Probability (Lemma 4.2) -/

/-- Exact probability that two independent Erdős–Rényi random graphs on `Fin k` are equal:
`(p * q + (1 - p) * (1 - q)) ^ (k.choose 2)`. -/
theorem prob_eq_erdosRenyiProd {k : ℕ} (p q : unitInterval) :
    ((erdosRenyiProdPMF (Fin k) (Fin k) p q).toOuterMeasure
      {GH : SimpleGraph (Fin k) × SimpleGraph (Fin k) | GH.1 = GH.2}).toReal =
      ((p : ℝ) * (q : ℝ) + (1 - (p : ℝ)) * (1 - (q : ℝ))) ^ (k.choose 2) := by
  classical
  let e := Equiv.prodCongr (SimpleGraph.edgeBoolEquiv (Fin k)) (SimpleGraph.edgeBoolEquiv (Fin k))
  have hs_nn : 0 ≤ (p : ℝ) * (q : ℝ) + (1 - (p : ℝ)) * (1 - (q : ℝ)) := by
    have := p.2.1; have := p.2.2; have := q.2.1; have := q.2.2; positivity
  have henn : (erdosRenyiProdPMF (Fin k) (Fin k) p q).toOuterMeasure
      {GH : SimpleGraph (Fin k) × SimpleGraph (Fin k) | GH.1 = GH.2} =
      (ENNReal.ofReal ((p : ℝ) * (q : ℝ) + (1 - (p : ℝ)) * (1 - (q : ℝ)))) ^ (k.choose 2) := by
    rw [PMF.toOuterMeasure_apply, ← e.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
    have hterm : ∀ ω₁ ω₂ : {e : Sym2 (Fin k) // ¬ e.IsDiag} → Bool,
        Set.indicator {GH : SimpleGraph (Fin k) × SimpleGraph (Fin k) | GH.1 = GH.2}
          (erdosRenyiProdPMF (Fin k) (Fin k) p q) (e (ω₁, ω₂)) =
          if ω₁ = ω₂ then edgePMF (Fin k) p ω₁ * edgePMF (Fin k) q ω₂ else 0 := by
      intro ω₁ ω₂
      have heq : (e (ω₁, ω₂)).1 = (e (ω₁, ω₂)).2 ↔ ω₁ = ω₂ :=
        (SimpleGraph.edgeBoolEquiv (Fin k)).injective.eq_iff
      by_cases h : ω₁ = ω₂
      · rw [Set.indicator_of_mem (show (e (ω₁, ω₂)).1 = (e (ω₁, ω₂)).2 from heq.mpr h),
          ite_eq_left h, erdosRenyiProdPMF_apply]
        exact congrArg₂ (· * ·) (erdosRenyiPMF_apply_edgeBoolEquiv p ω₁)
          (erdosRenyiPMF_apply_edgeBoolEquiv q ω₂)
      · rw [Set.indicator_of_notMem (show ¬ (e (ω₁, ω₂)).1 = (e (ω₁, ω₂)).2 from mt heq.mp h),
          ite_eq_right h]
    simp_rw [hterm]
    have hdiag : (∑ ω₁ : {e : Sym2 (Fin k) // ¬ e.IsDiag} → Bool,
        ∑ ω₂ : {e : Sym2 (Fin k) // ¬ e.IsDiag} → Bool,
          if ω₁ = ω₂ then edgePMF (Fin k) p ω₁ * edgePMF (Fin k) q ω₂ else 0) =
        ∑ ω₁ : {e : Sym2 (Fin k) // ¬ e.IsDiag} → Bool,
          edgePMF (Fin k) p ω₁ * edgePMF (Fin k) q ω₁ := by
      refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ ω₁
        (fun ω₂ ↦ edgePMF (Fin k) p ω₁ * edgePMF (Fin k) q ω₂)]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hdiag]
    have hfactor : ∀ ω : {e : Sym2 (Fin k) // ¬ e.IsDiag} → Bool,
        edgePMF (Fin k) p ω * edgePMF (Fin k) q ω =
          ∏ x : {e : Sym2 (Fin k) // ¬ e.IsDiag},
            (bernoulliPMF p (ω x) * bernoulliPMF q (ω x)) := by
      intro ω
      rw [edgePMF_eq_pi, edgePMF_eq_pi, pi_apply, pi_apply, ← Finset.prod_mul_distrib]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum
      (fun (_ : {e : Sym2 (Fin k) // ¬ e.IsDiag}) (b : Bool) ↦
        bernoulliPMF p b * bernoulliPMF q b)]
    have hbool : ∀ _ : {e : Sym2 (Fin k) // ¬ e.IsDiag},
        (∑ b : Bool, bernoulliPMF p b * bernoulliPMF q b) =
          ENNReal.ofReal ((p : ℝ) * (q : ℝ) + (1 - (p : ℝ)) * (1 - (q : ℝ))) := by
      intro _
      rw [Fintype.sum_bool, bernoulliPMF_true, bernoulliPMF_true,
        bernoulliPMF_false, bernoulliPMF_false,
        ← ENNReal.ofReal_mul p.2.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2),
        ← ENNReal.ofReal_add (mul_nonneg p.2.1 q.2.1)
          (mul_nonneg (sub_nonneg.mpr p.2.2) (sub_nonneg.mpr q.2.2))]
    trans (∏ _ : {e : Sym2 (Fin k) // ¬ e.IsDiag},
        ENNReal.ofReal ((p : ℝ) * (q : ℝ) + (1 - (p : ℝ)) * (1 - (q : ℝ))))
    · exact Finset.prod_congr rfl fun x _ ↦ hbool x
    rw [Finset.prod_const, Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin]
  rw [henn, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs_nn]

/-- Exact probability that two fixed `k`-vertex induced subgraphs of independent random graphs
`G(Fin n, p)` and `H(Fin m, q)` coincide under given embeddings `f : Fin k ↪ Fin n` and
`g : Fin k ↪ Fin m`. -/
theorem prob_comap_eq_erdosRenyiProd {n m k : ℕ} (p q : unitInterval)
    (f : Fin k ↪ Fin n) (g : Fin k ↪ Fin m) :
    ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure
      {GH : SimpleGraph (Fin n) × SimpleGraph (Fin m) | GH.1.comap f = GH.2.comap g}).toReal =
      ((p : ℝ) * (q : ℝ) + (1 - (p : ℝ)) * (1 - (q : ℝ))) ^ (k.choose 2) := by
  have hpre : {GH : SimpleGraph (Fin n) × SimpleGraph (Fin m) | GH.1.comap f = GH.2.comap g} =
      (fun GH : SimpleGraph (Fin n) × SimpleGraph (Fin m) ↦ (GH.1.comap f, GH.2.comap g)) ⁻¹'
        {GH : SimpleGraph (Fin k) × SimpleGraph (Fin k) | GH.1 = GH.2} := rfl
  rw [hpre, ← toOuterMeasure_map_preimage, erdosRenyiProdPMF_map_comap p q f g]
  exact prob_eq_erdosRenyiProd p q

/-- Union-bound probability estimate for `HasCommonSubgraph G H k` (`main.tex:489-490`). -/
theorem prob_hasCommonSubgraph_le {n m k : ℕ} (p q : unitInterval) :
    ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure
      {GH : SimpleGraph (Fin n) × SimpleGraph (Fin m) | HasCommonSubgraph GH.1 GH.2 k}).toReal ≤
      (n.choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ) *
        ((p : ℝ) * (q : ℝ) + (1 - (p : ℝ)) * (1 - (q : ℝ))) ^ (k.choose 2) := by
  classical
  let s : ℝ := (p : ℝ) * (q : ℝ) + (1 - (p : ℝ)) * (1 - (q : ℝ))
  let C₁ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let C₂ : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard k
  let idx := C₁.attach ×ˢ (C₂.attach ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))))
  let emb1 : {S // S ∈ C₁} → (Fin k ↪ Fin n) := fun S ↦
    (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2).toEmbedding
  let emb2 : {S // S ∈ C₂} → Equiv.Perm (Fin k) → (Fin k ↪ Fin m) := fun S π ↦
    π.toEmbedding.trans (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2).toEmbedding
  let ev : {S // S ∈ C₁} × ({S // S ∈ C₂} × Equiv.Perm (Fin k)) →
      Set (SimpleGraph (Fin n) × SimpleGraph (Fin m)) :=
    fun t ↦ {GH | GH.1.comap (emb1 t.1) = GH.2.comap (emb2 t.2.1 t.2.2)}
  have hsub : {GH : SimpleGraph (Fin n) × SimpleGraph (Fin m) | HasCommonSubgraph GH.1 GH.2 k} ⊆
      ⋃ t ∈ idx, ev t := by
    rintro ⟨G, H⟩ ⟨S₁, S₂, h₁, h₂, ⟨φ⟩⟩
    have hS₁ : S₁ ∈ C₁ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h₁⟩
    have hS₂ : S₂ ∈ C₂ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h₂⟩
    let e₁ : Fin k ≃ S₁ := (S₁.orderIsoOfFin h₁).toEquiv
    let e₂ : Fin k ≃ S₂ := (S₂.orderIsoOfFin h₂).toEquiv
    let π : Equiv.Perm (Fin k) := (e₁.trans φ.toEquiv).trans e₂.symm
    refine Set.mem_biUnion (x := (⟨S₁, hS₁⟩, (⟨S₂, hS₂⟩, π))) ?_ ?_
    · exact Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩⟩
    · ext i j
      change G.Adj (S₁.orderEmbOfFin h₁ i) (S₁.orderEmbOfFin h₁ j) ↔
        H.Adj (S₂.orderEmbOfFin h₂ (π i)) (S₂.orderEmbOfFin h₂ (π j))
      have h1i : S₁.orderEmbOfFin h₁ i = (e₁ i).1 := rfl
      have h1j : S₁.orderEmbOfFin h₁ j = (e₁ j).1 := rfl
      have h2i : S₂.orderEmbOfFin h₂ (π i) = (φ (e₁ i)).1 := by
        change (e₂ (π i)).1 = (φ (e₁ i)).1
        simp [π]
      have h2j : S₂.orderEmbOfFin h₂ (π j) = (φ (e₁ j)).1 := by
        change (e₂ (π j)).1 = (φ (e₁ j)).1
        simp [π]
      rw [h1i, h1j, h2i, h2j]
      exact (φ.map_rel_iff' (a := e₁ i) (b := e₁ j)).symm
  have hunion : ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure
      {GH | HasCommonSubgraph GH.1 GH.2 k}).toReal ≤
      ∑ t ∈ idx, ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure (ev t)).toReal := by
    have h1 := MeasureTheory.measure_mono
      (μ := (erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure) hsub
    have h2 := MeasureTheory.measure_biUnion_finset_le
      (μ := (erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure) idx ev
    have h3 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _) (h1.trans h2)
    rwa [ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top _ _)] at h3
  have hterm : ∀ t ∈ idx,
      ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure (ev t)).toReal =
        s ^ (k.choose 2) := fun t _ ↦ prob_comap_eq_erdosRenyiProd p q _ _
  have hcard : idx.card = n.choose k * m.choose k * k.factorial := by
    simp only [idx, Finset.card_product, Finset.card_attach, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, C₁, C₂, Finset.card_powersetCard]
    ring
  calc
    ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure
        {GH | HasCommonSubgraph GH.1 GH.2 k}).toReal
        ≤ ∑ t ∈ idx, ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure (ev t)).toReal :=
          hunion
    _ = ∑ _t ∈ idx, s ^ (k.choose 2) := Finset.sum_congr rfl hterm
    _ = (idx.card : ℝ) * s ^ (k.choose 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n.choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ) * s ^ (k.choose 2) := by
          rw [hcard]; push_cast; ring

/-- Common-subgraph size threshold $k(n) = \lceil n^{1/2} \log_2^{2/3} n \rceil$ from Lemma 4.2
and Theorem 4.1 (`main.tex:468, 528`). -/
@[expose]
noncomputable def lcsThreshold (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3))

private lemma one_le_logb_two {n : ℕ} (hn2 : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  simpa using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
    (by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ))

/-- For `n ≥ 2`, `lcsThreshold n` is at least `2`. -/
theorem two_le_lcsThreshold {n : ℕ} (hn2 : 2 ≤ n) : 2 ≤ lcsThreshold n := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog23 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (one_le_logb_two hn2) (by positivity)
  have hsqrt : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hceil_gt : (1 : ℕ) < lcsThreshold n :=
    (Nat.lt_ceil).mpr (by simpa using (by nlinarith : (1 : ℝ) < _))
  omega

/-- For `n ≥ 2`, `lcsThreshold n` is at most `2 * n ^ (1 / 2) * (log₂ n) ^ (2 / 3)`. -/
theorem lcsThreshold_le_two_mul {n : ℕ} (hn2 : 2 ≤ n) :
    (lcsThreshold n : ℝ) ≤
      2 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog23 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (one_le_logb_two hn2) (by positivity)
  have hsqrt : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlt := Nat.ceil_lt_add_one
    (by nlinarith : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3))
  change (lcsThreshold n : ℝ) < _ + 1 at hlt
  nlinarith

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 : ℝ) / 2) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 2)]
  rw [neg_div, Real.exp_neg] at h1
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr
    (by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1)

private lemma logb_two_le_eight_rpow_quarter {n : ℕ} (hn2 : 2 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pow : Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 4))]
  rw [Real.log_rpow hn_pos] at hlog_pow
  rw [Real.logb]
  have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) / ((1 : ℝ) / 2) :=
    div_le_div₀ (by positivity) (by linarith) (by norm_num) half_le_log_two
  linarith

private lemma choose_two_ge_quarter_sq {k : ℕ} (hk2 : 2 ≤ k) :
    (k : ℝ) ^ 2 / 4 ≤ (k.choose 2 : ℝ) := by
  have hnat : k ^ 2 ≤ 4 * k.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hprod : k * k ≤ k * (2 * (k - 1)) := Nat.mul_le_mul_left k (by omega)
    nlinarith [show k ^ 2 = k * k by ring]
  have hR : (k : ℝ) ^ 2 ≤ 4 * (k.choose 2 : ℝ) := by exact_mod_cast hnat
  linarith

private lemma choose_le_pow_self_cs (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h := choose_mul_factorial_le_pow n k
  have hle : n.choose k * 1 ≤ n.choose k * k.factorial :=
    Nat.mul_le_mul_left _ (Nat.factorial_pos k)
  omega

private lemma prob_hasCommonSubgraph_lt_one_uniform {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {N₀ : ℕ} (hN0 : 2 ≤ N₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (n m : ℕ), 2 ≤ n → n < N₀ → m ≤ n →
        ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure
          {GH : SimpleGraph (Fin n) × SimpleGraph (Fin m) |
            HasCommonSubgraph GH.1 GH.2 (lcsThreshold n)}).toReal ≤ 1 - δ := by
  set δ : ℝ := (p : ℝ) ^ (N₀ ^ 2) * (1 - (q : ℝ)) ^ (N₀ ^ 2)
  have hδ_pos : 0 < δ := by
    have h1q : 0 < 1 - (q : ℝ) := by linarith
    positivity
  have hδ_lt1 : δ < 1 := by
    have h1q_le : 1 - (q : ℝ) ≤ 1 := by linarith [q.2.1]
    have hp_pow_lt : (p : ℝ) ^ (N₀ ^ 2) < 1 :=
      pow_lt_one₀ (le_of_lt hp0) hp1 (by nlinarith)
    have hq_pow_le : (1 - (q : ℝ)) ^ (N₀ ^ 2) ≤ 1 := pow_le_one₀ (by linarith) h1q_le
    nlinarith [pow_pos (show (0 : ℝ) < 1 - (q : ℝ) by linarith) (N₀ ^ 2)]
  refine ⟨δ, hδ_pos, hδ_lt1, ?_⟩
  intro n m hn2 hnN hmn
  have hk2 : 2 ≤ lcsThreshold n := two_le_lcsThreshold hn2
  have htop_bot : ¬ HasCommonSubgraph (⊤ : SimpleGraph (Fin n)) (⊥ : SimpleGraph (Fin m))
      (lcsThreshold n) := by
    rintro ⟨S₁, S₂, h₁, _, ⟨φ⟩⟩
    have hgt1 : 1 < S₁.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    have hadj : ((⊤ : SimpleGraph (Fin n)).induce (S₁ : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
      huv
    have hbot := (φ.map_rel_iff' (a := ⟨u, hu⟩) (b := ⟨v, hv⟩)).mpr hadj
    exact hbot
  let μ := erdosRenyiProdPMF (Fin n) (Fin m) p q
  let A : Set (SimpleGraph (Fin n) × SimpleGraph (Fin m)) :=
    {GH | HasCommonSubgraph GH.1 GH.2 (lcsThreshold n)}
  let pt : SimpleGraph (Fin n) × SimpleGraph (Fin m) := (⊤, ⊥)
  have hpt_not : pt ∉ A := htop_bot
  have hdisj : Disjoint A {pt} := Set.disjoint_singleton_right.mpr hpt_not
  have hadd : μ.toOuterMeasure A + μ.toOuterMeasure {pt} ≤ 1 := by
    have h1 : μ.toOuterMeasure A + μ.toOuterMeasure {pt} = μ.toOuterMeasure (A ∪ {pt}) := by
      classical
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        ← tsum_add]
      refine tsum_congr fun GH ↦ ?_
      by_cases hA : GH ∈ A
      · have hne : GH ≠ pt := fun h ↦ hpt_not (h ▸ hA)
        simp [hA, hne]
      · by_cases hP : GH = pt
        · subst hP; simp [hpt_not]
        · simp [hA, hP]
    rw [h1]
    exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans
      (le_of_eq (by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, μ.tsum_coe]))
  have htoReal : (μ.toOuterMeasure A).toReal + (μ.toOuterMeasure {pt}).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hadd
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _),
      ENNReal.toReal_one] at h
    exact h
  have hpt_eq : (μ.toOuterMeasure {pt}).toReal =
      (p : ℝ) ^ (n.choose 2) * (1 - (q : ℝ)) ^ (m.choose 2) := by
    rw [PMF.toOuterMeasure_apply_singleton]
    have h1 : μ pt = SimpleGraph.erdosRenyiPMF (Fin n) p ⊤ *
        SimpleGraph.erdosRenyiPMF (Fin m) q ⊥ :=
      erdosRenyiProdPMF_apply p q pt
    have htop_eq : (⊤ : SimpleGraph (Fin n)) =
        SimpleGraph.edgeBoolEquiv (Fin n) (fun _ ↦ true) := by
      ext u v; simp [SimpleGraph.edgeBoolEquiv_adj]
    have hbot_eq : (⊥ : SimpleGraph (Fin m)) =
        SimpleGraph.edgeBoolEquiv (Fin m) (fun _ ↦ false) := by
      ext u v; simp [SimpleGraph.edgeBoolEquiv_adj]
    rw [h1, htop_eq, hbot_eq, erdosRenyiPMF_apply_edgeBoolEquiv, erdosRenyiPMF_apply_edgeBoolEquiv,
      edgePMF_eq_pi, edgePMF_eq_pi, pi_apply, pi_apply]
    simp only [bernoulliPMF_true, bernoulliPMF_false, Finset.prod_const, Finset.card_univ,
      Sym2.card_subtype_not_diag, Fintype.card_fin]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr q.2.2)]
  have hch_n : n.choose 2 ≤ N₀ ^ 2 := by
    have : n.choose 2 ≤ n ^ 2 := choose_le_pow_self_cs n 2
    exact this.trans (Nat.pow_le_pow_left (le_of_lt hnN) 2)
  have hch_m : m.choose 2 ≤ N₀ ^ 2 := by
    have : m.choose 2 ≤ m ^ 2 := choose_le_pow_self_cs m 2
    exact this.trans (Nat.pow_le_pow_left (le_trans hmn (le_of_lt hnN)) 2)
  have hδ_le : δ ≤ (μ.toOuterMeasure {pt}).toReal := by
    rw [hpt_eq]
    dsimp only [δ]
    have h1 : (p : ℝ) ^ (N₀ ^ 2) ≤ (p : ℝ) ^ (n.choose 2) :=
      pow_le_pow_of_le_one (le_of_lt hp0) (le_of_lt hp1) hch_n
    have h2 : (1 - (q : ℝ)) ^ (N₀ ^ 2) ≤ (1 - (q : ℝ)) ^ (m.choose 2) :=
      pow_le_pow_of_le_one (by linarith) (by linarith [q.2.1]) hch_m
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

/-- **Lemma 4.2** (`main.tex:463-509`): Given two independent Erdős–Rényi random
graphs $G(\mathrm{Fin}\, n, p)$ and $H(\mathrm{Fin}\, m, q)$ with constants $p, q \in (0, 1)$ and
$m \le n$, the probability that $G$ and $H$ share a common induced subgraph of size
$k = \lceil n^{1/2} \log_2^{2/3} n \rceil$ is at most $2^{-\mu n \log_2^{4/3} n}$, where $\mu > 0$
depends only on $p$ and $q$. -/
theorem lemma_4_2 {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∃ μ > (0 : ℝ), ∀ (n m : ℕ), m ≤ n →
      ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure
        {GH : SimpleGraph (Fin n) × SimpleGraph (Fin m) |
          HasCommonSubgraph GH.1 GH.2 (lcsThreshold n)}).toReal ≤
        (2 : ℝ) ^ (-(μ * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((4 : ℝ) / 3))) := by
  set s : ℝ := (p : ℝ) * (q : ℝ) + (1 - (p : ℝ)) * (1 - (q : ℝ))
  have hs_pos : 0 < s := by
    have h1p : 0 < 1 - (p : ℝ) := by linarith
    have h1q : 0 < 1 - (q : ℝ) := by linarith
    dsimp only [s]; positivity
  have hs_lt1 : s < 1 := by
    have hdiff : 1 - s = (p : ℝ) * (1 - (q : ℝ)) + (1 - (p : ℝ)) * (q : ℝ) := by
      dsimp only [s]; ring
    have h1p : 0 < 1 - (p : ℝ) := by linarith
    have h1q : 0 < 1 - (q : ℝ) := by linarith
    have hpos : 0 < 1 - s := by rw [hdiff]; positivity
    linarith
  set α : ℝ := Real.logb 2 (1 / s)
  have hα_pos : 0 < α := by
    dsimp only [α]
    exact Real.logb_pos (by norm_num) ((one_lt_div hs_pos).mpr hs_lt1)
  set N₀ : ℕ := max 2 (Nat.ceil ((256 / α) ^ 4))
  have hN0_ge2 : 2 ≤ N₀ := le_max_left _ _
  obtain ⟨δ, hδ_pos, hδ_lt1, hsmall⟩ :=
    prob_hasCommonSubgraph_lt_one_uniform hp0 hp1 hq0 hq1 hN0_ge2
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt1 : 1 - δ < 1 := by linarith
  have hlog_neg : Real.logb 2 (1 - δ) < 0 := Real.logb_neg (by norm_num) h1δ_pos h1δ_lt1
  set μ_small : ℝ := (-Real.logb 2 (1 - δ)) / ((N₀ : ℝ) ^ 3)
  have hμs_pos : 0 < μ_small := by
    have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by
      have : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN0_ge2
      linarith
    dsimp only [μ_small]
    exact div_pos (by linarith) (pow_pos hN0_pos 3)
  set μ : ℝ := min (α / 8) μ_small
  have hμ_pos : 0 < μ := lt_min (by positivity) hμs_pos
  refine ⟨μ, hμ_pos, ?_⟩
  intro n m hmn
  by_cases hn2 : n < 2
  · have hzero : (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((4 : ℝ) / 3) = 0 := by
      interval_cases n
      · simp
      · simp [Real.zero_rpow (by norm_num : ((4 : ℝ) / 3) ≠ 0)]
    rw [mul_assoc, hzero, mul_zero, neg_zero, Real.rpow_zero]
    have hle1 : (erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure
        {GH | HasCommonSubgraph GH.1 GH.2 (lcsThreshold n)} ≤ 1 :=
      (MeasureTheory.measure_mono (Set.subset_univ _)).trans
        (le_of_eq (by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]))
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
  push Not at hn2
  by_cases hlt : n < N₀
  · have h1 := hsmall n m hn2 hlt hmn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
      have hlt_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
      have hlog_pow := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hlt_pow
      rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at hlog_pow
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn2
    have h43_le : (Real.logb 2 (n : ℝ)) ^ ((4 : ℝ) / 3) ≤ (n : ℝ) ^ 2 := by
      calc
        (Real.logb 2 (n : ℝ)) ^ ((4 : ℝ) / 3)
            ≤ (Real.logb 2 (n : ℝ)) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
        _ = (Real.logb 2 (n : ℝ)) ^ 2 := Real.rpow_two _
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hlog_le_n 2
    have hprod_le : (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((4 : ℝ) / 3) ≤ (N₀ : ℝ) ^ 3 := by
      have hnN : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hlt
      calc
        (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((4 : ℝ) / 3)
            ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h43_le (by linarith)
        _ = (n : ℝ) ^ 3 := by ring
        _ ≤ (N₀ : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hnN 3
    have hexp : Real.logb 2 (1 - δ) ≤ -(μ * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((4 : ℝ) / 3)) := by
      have hμle : μ ≤ μ_small := min_le_right _ _
      have hN0_pos : (0 : ℝ) < (N₀ : ℝ) ^ 3 := by
        have : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN0_ge2
        positivity
      have hmul : μ_small * (N₀ : ℝ) ^ 3 = -Real.logb 2 (1 - δ) := by
        dsimp only [μ_small]
        exact div_mul_cancel₀ _ (ne_of_gt hN0_pos)
      have hstep : μ * ((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((4 : ℝ) / 3)) ≤
          μ_small * (N₀ : ℝ) ^ 3 :=
        mul_le_mul hμle hprod_le (by positivity) (le_of_lt hμs_pos)
      linarith
    calc
      ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure _).toReal
          ≤ 1 - δ := h1
      _ = (2 : ℝ) ^ (Real.logb 2 (1 - δ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) h1δ_pos).symm
      _ ≤ (2 : ℝ) ^ (-(μ * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((4 : ℝ) / 3))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  · push Not at hlt
    set k := lcsThreshold n
    have hk2 : 2 ≤ k := two_le_lcsThreshold hn2
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    set L : ℝ := Real.logb 2 (n : ℝ)
    have hL1 : 1 ≤ L := one_le_logb_two hn2
    have hL_pos : 0 < L := by linarith
    have hub := prob_hasCommonSubgraph_le (n := n) (m := m) (k := k) p q
    have hpre_nat : n.choose k * m.choose k * k.factorial ≤ n ^ (2 * k) := by
      have h1 : n.choose k ≤ n ^ k := choose_le_pow_self_cs n k
      have h2 : m.choose k * k.factorial ≤ m ^ k := choose_mul_factorial_le_pow m k
      have h3 : m ^ k ≤ n ^ k := Nat.pow_le_pow_left hmn k
      calc
        n.choose k * m.choose k * k.factorial = n.choose k * (m.choose k * k.factorial) := by ring
        _ ≤ n ^ k * n ^ k := Nat.mul_le_mul h1 (h2.trans h3)
        _ = n ^ (2 * k) := by rw [← pow_add]; congr 1; ring
    have hpre_rpow : ((n.choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ)) ≤
        (2 : ℝ) ^ (4 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) := by
      have h1 : (n.choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ (2 * k) := by
        exact_mod_cast hpre_nat
      have hn_eq : (n : ℝ) ^ (2 * k) = (2 : ℝ) ^ (2 * (k : ℝ) * L) := by
        have hnr : (n : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
        conv_lhs => rw [hnr]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
      have hk_le := lcsThreshold_le_two_mul hn2
      have hLpow : L ^ ((2 : ℝ) / 3) * L = L ^ ((5 : ℝ) / 3) := by
        calc
          L ^ ((2 : ℝ) / 3) * L = L ^ ((2 : ℝ) / 3) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = L ^ (((2 : ℝ) / 3) + 1) := (Real.rpow_add hL_pos _ _).symm
          _ = L ^ ((5 : ℝ) / 3) := by norm_num
      have hexp : 2 * (k : ℝ) * L ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3) := by
        calc
          2 * (k : ℝ) * L
              ≤ 2 * (2 * ((n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((2 : ℝ) / 3))) * L := by
                have h2L : 0 ≤ 2 * L := by positivity
                nlinarith
          _ = 4 * (n : ℝ) ^ ((1 : ℝ) / 2) * (L ^ ((2 : ℝ) / 3) * L) := by ring
          _ = 4 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3) := by rw [hLpow]
      exact h1.trans (hn_eq ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
    have hs_rpow : s ^ (k.choose 2) ≤
        (2 : ℝ) ^ (-(α / 4 * (n : ℝ) * L ^ ((4 : ℝ) / 3))) := by
      have hs_eq : s = (2 : ℝ) ^ (-α) := by
        have h1s : 1 / s = (2 : ℝ) ^ α := (Real.rpow_logb (by norm_num) (by norm_num)
          (div_pos one_pos hs_pos)).symm
        rw [Real.rpow_neg (by norm_num), ← h1s, one_div, inv_inv]
      have hpow_eq : s ^ (k.choose 2) = (2 : ℝ) ^ (-α * (k.choose 2 : ℝ)) := by
        conv_lhs => rw [hs_eq]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [hpow_eq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hch := choose_two_ge_quarter_sq hk2
      have hk_ge : (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((2 : ℝ) / 3) ≤ (k : ℝ) := Nat.le_ceil _
      have hksq_ge : (n : ℝ) * L ^ ((4 : ℝ) / 3) ≤ (k : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hk_ge 2
        have hlhs : ((n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((2 : ℝ) / 3)) ^ 2 =
            (n : ℝ) * L ^ ((4 : ℝ) / 3) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_mul (le_of_lt hL_pos)]
          norm_num
        linarith
      nlinarith
    have hdom : 4 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3) ≤
        α / 8 * (n : ℝ) * L ^ ((4 : ℝ) / 3) := by
      have hceil : Nat.ceil ((256 / α) ^ 4) ≤ n := le_trans (le_max_right _ _) hlt
      have hn_ge : (256 / α) ^ 4 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
      have h14 : 256 / α ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have hpow := Real.rpow_le_rpow (by positivity) hn_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hlhs : ((256 / α) ^ 4) ^ ((1 : ℝ) / 4) = 256 / α := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        linarith
      have h32 : 32 ≤ (α / 8) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have := (div_le_iff₀ hα_pos).mp h14
        linarith
      have hL13 : L ^ ((1 : ℝ) / 3) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        calc
          L ^ ((1 : ℝ) / 3) ≤ L ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          _ = L := Real.rpow_one L
          _ ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 4) := logb_two_le_eight_rpow_quarter hn2
      have hqsq : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hssq : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hLsplit : L ^ ((5 : ℝ) / 3) = L ^ ((1 : ℝ) / 3) * L ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hstep1 : 4 * L ^ ((1 : ℝ) / 3) ≤ (α / 8) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        calc
          4 * L ^ ((1 : ℝ) / 3) ≤ 32 * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
          _ ≤ ((α / 8) * (n : ℝ) ^ ((1 : ℝ) / 4)) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right h32 (by positivity)
          _ = (α / 8) * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
          _ = (α / 8) * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [hqsq]
      rw [hLsplit]
      calc
        4 * (n : ℝ) ^ ((1 : ℝ) / 2) * (L ^ ((1 : ℝ) / 3) * L ^ ((4 : ℝ) / 3))
            = (4 * L ^ ((1 : ℝ) / 3)) * ((n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((4 : ℝ) / 3)) := by ring
        _ ≤ ((α / 8) * (n : ℝ) ^ ((1 : ℝ) / 2)) *
              ((n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right hstep1 (by positivity)
        _ = (α / 8) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) * L ^ ((4 : ℝ) / 3) := by
            ring
        _ = (α / 8) * (n : ℝ) * L ^ ((4 : ℝ) / 3) := by rw [hssq]
    have hμ_le : μ ≤ α / 8 := min_le_left _ _
    calc
      ((erdosRenyiProdPMF (Fin n) (Fin m) p q).toOuterMeasure _).toReal
          ≤ (n.choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ) * s ^ (k.choose 2) := hub
      _ ≤ (2 : ℝ) ^ (4 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) *
            (2 : ℝ) ^ (-(α / 4 * (n : ℝ) * L ^ ((4 : ℝ) / 3))) :=
          mul_le_mul hpre_rpow hs_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (4 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3) -
            α / 4 * (n : ℝ) * L ^ ((4 : ℝ) / 3)) := by
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-(μ * (n : ℝ) * L ^ ((4 : ℝ) / 3))) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hpos : 0 ≤ (n : ℝ) * L ^ ((4 : ℝ) / 3) := by positivity
          nlinarith

/-! ### 4. Thresholded Enumeration Algorithm (Theorem 4.1) -/

/-- Thresholded enumeration algorithm for the Largest Common Induced Subgraph problem
(Theorem 4.1, `main.tex:523-545`): if `m ≤ k`, run `bruteForceLCS`; otherwise test whether `G` and
`H` share a common induced subgraph of size `k` via `findCommonSubgraphOfSizeM`, calling
`bruteForceLCS` if found and otherwise enumerating sizes `1, ..., k - 1` via `searchUpToM`. -/
def thresholdLCS {n m : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : TimeM ℕ (List (Fin n × Fin m)) :=
  if m ≤ k then
    bruteForceLCS G H
  else do
    let check ← findCommonSubgraphOfSizeM G H k
    match check with
    | some _ => bruteForceLCS G H
    | none => searchUpToM G H (k - 1)

/-- Deterministic correctness of `thresholdLCS`: returns a largest common induced subgraph witness
for every pair of graphs `G`, `H` and every threshold `k`. -/
theorem thresholdLCS_correct {n m : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    IsLargestCommonSubgraph G H (thresholdLCS k G H).ret := by
  unfold thresholdLCS
  split_ifs with hmk
  · exact bruteForceLCS_correct G H
  · simp only [TimeM.ret_bind]
    cases hchk : (findCommonSubgraphOfSizeM G H k).ret with
    | some _ => exact bruteForceLCS_correct G H
    | none =>
      dsimp only
      rcases searchUpToM_correct G H (k - 1) with ⟨hiso, hmax⟩
      refine ⟨hiso, fun j hj ↦ ?_⟩
      have hnotk : ¬ HasCommonSubgraph G H k := by
        intro hk
        have hsome := (findCommonSubgraphOfSizeM_isSome_iff G H k).mpr hk
        simp [hchk] at hsome
      have hj_lt : j < k := by
        by_contra hge
        exact hnotk (hj.of_le (Nat.le_of_not_lt hge))
      exact hmax j (by omega) hj

private lemma time_searchUpToM_le_pow {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((searchUpToM G H k).time : ℝ) ≤ (2 : ℝ) ^ (6 * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hn2 : 2 ≤ n := le_trans hk2 (le_trans hkm hmn)
  have hkn : k ≤ n := le_trans hkm hmn
  have hsum := time_searchUpToM_le hkm hmn G H
  have hterm : ∀ l ∈ Finset.Icc 1 k,
      27 * n.choose l * m.choose l * l.factorial * l ^ 2 ≤ 27 * k ^ 2 * n ^ (2 * k) := by
    intro l hl; rw [Finset.mem_Icc] at hl
    have h1 : n.choose l ≤ n ^ k :=
      (choose_le_pow_self_cs n l).trans (Nat.pow_le_pow_right (by omega) hl.2)
    have h2 : m.choose l * l.factorial ≤ n ^ k := (choose_mul_factorial_le_pow m l).trans
      ((Nat.pow_le_pow_left hmn l).trans (Nat.pow_le_pow_right (by omega) hl.2))
    have h3 : l ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hl.2 2
    rw [show 27 * n.choose l * m.choose l * l.factorial * l ^ 2 =
      27 * l ^ 2 * (n.choose l * (m.choose l * l.factorial)) by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h3) (Nat.mul_le_mul h1 h2)).trans_eq
      (by rw [← pow_add]; ring_nf)
  have hnat : (searchUpToM G H k).time ≤ 28 * k ^ 3 * n ^ (2 * k) := by
    have h1 : ∑ l ∈ Finset.Icc 1 k, 27 * n.choose l * m.choose l * l.factorial * l ^ 2 ≤
        27 * k ^ 3 * n ^ (2 * k) :=
      (Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, show (Finset.Icc 1 k).card = k by simp, smul_eq_mul]; ring_nf; rfl)
    have hpos : 1 ≤ k ^ 3 * n ^ (2 * k) :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    linarith
  have h28k3 : 28 * k ^ 3 ≤ n ^ (4 * k) := by
    have h28 : 28 ≤ n ^ 5 := le_trans (by norm_num : 28 ≤ 2 ^ 5) (Nat.pow_le_pow_left hn2 5)
    have hk3 : k ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hkn 3
    have h4k : n ^ 8 ≤ n ^ (4 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.mul_le_mul h28 hk3).trans (by rw [← pow_add]; exact h4k)
  have htot_nat : (searchUpToM G H k).time ≤ n ^ (6 * k) := by
    have hpow : n ^ (4 * k) * n ^ (2 * k) = n ^ (6 * k) := by rw [← pow_add]; congr 1; omega
    exact hnat.trans ((Nat.mul_le_mul_right _ h28k3).trans_eq hpow)
  have hR : ((searchUpToM G H k).time : ℝ) ≤ (n : ℝ) ^ (6 * k) := by exact_mod_cast htot_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : (n : ℝ) ^ (6 * k) = (2 : ℝ) ^ (6 * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hnr : (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
    conv_lhs => rw [hnr]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  linarith

private lemma time_thresholdLCS_good {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hnot : ¬ HasCommonSubgraph G H k) :
    ((thresholdLCS k G H).time : ℝ) ≤ (2 : ℝ) ^ (6 * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hnone : (findCommonSubgraphOfSizeM G H k).ret = none := by
    cases h : (findCommonSubgraphOfSizeM G H k).ret with
    | none => rfl
    | some _ => exact absurd ((findCommonSubgraphOfSizeM_isSome_iff G H k).mp (by simp [h])) hnot
  have htime_eq : (thresholdLCS k G H).time = (searchUpToM G H k).time := by
    have hnotle : ¬ m ≤ k := by omega
    unfold thresholdLCS; rw [ite_eq_right hnotle]; simp only [TimeM.time_bind, hnone]
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq]; simp only [searchUpToM, TimeM.time_bind]
    have hnone' : (findCommonSubgraphOfSizeM G H (k - 1 + 1)).ret = none := by
      simpa [← hk_eq] using hnone
    rw [hnone', TimeM.time_pure, add_zero, ← hk_eq]; omega
  rw [htime_eq]
  exact time_searchUpToM_le_pow hk2 (le_of_lt hkm) hmn G H

private lemma time_thresholdLCS_worst {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((thresholdLCS k G H).time : ℝ) ≤ (2 : ℝ) ^ (13 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hn2 : 2 ≤ n := le_trans hk2 (le_trans (le_of_lt hkm) hmn)
  have hm1 : 1 ≤ m := by omega
  have hnotle : ¬ m ≤ k := by omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hfind_le : ((findCommonSubgraphOfSizeM G H k).time : ℝ) ≤
      (2 : ℝ) ^ (6 * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hstep : (findCommonSubgraphOfSizeM G H k).time ≤ (searchUpToM G H k).time := by
      conv_rhs => rw [hk_eq]; simp only [searchUpToM, TimeM.time_bind]
      cases (findCommonSubgraphOfSizeM G H (k - 1 + 1)).ret <;>
        simp only [TimeM.time_pure, add_zero, ← hk_eq] <;> omega
    exact le_trans (by exact_mod_cast hstep) (time_searchUpToM_le_pow hk2 (le_of_lt hkm) hmn G H)
  have hbf_le : ((bruteForceLCS G H).time : ℝ) ≤ (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (n : ℝ)) :=
    le_trans (by exact_mod_cast time_bruteForceLCS_le hm1 hmn G H)
      (bruteForce_poly_le_rpow hn2 hm1 hmn)
  have hsub_le : ((searchUpToM G H (k - 1)).time : ℝ) ≤
      (2 : ℝ) ^ (6 * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hstep : (searchUpToM G H (k - 1)).time ≤ (searchUpToM G H k).time := by
      conv_rhs => rw [hk_eq]; simp only [searchUpToM, TimeM.time_bind]
      cases (findCommonSubgraphOfSizeM G H (k - 1 + 1)).ret <;>
        simp only [TimeM.time_pure, add_zero] <;> omega
    exact le_trans (by exact_mod_cast hstep) (time_searchUpToM_le_pow hk2 (le_of_lt hkm) hmn G H)
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn2
  have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_of_lt hkm) hmn
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hsum_le : ((thresholdLCS k G H).time : ℝ) ≤
      (2 : ℝ) ^ (12 * (n : ℝ) * Real.logb 2 (n : ℝ)) +
        (2 : ℝ) ^ (12 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    unfold thresholdLCS; rw [ite_eq_right hnotle]; simp only [TimeM.time_bind]
    have h6 : (2 : ℝ) ^ (6 * (k : ℝ) * Real.logb 2 (n : ℝ)) ≤
        (2 : ℝ) ^ (12 * (n : ℝ) * Real.logb 2 (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h9 : (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (n : ℝ)) ≤
        (2 : ℝ) ^ (12 * (n : ℝ) * Real.logb 2 (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    cases (findCommonSubgraphOfSizeM G H k).ret <;> push_cast <;> linarith
  have htwo : (2 : ℝ) ^ (12 * (n : ℝ) * Real.logb 2 (n : ℝ)) +
      (2 : ℝ) ^ (12 * (n : ℝ) * Real.logb 2 (n : ℝ)) =
      (2 : ℝ) ^ (1 + 12 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    rw [← two_mul, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [htwo] at hsum_le
  refine hsum_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  nlinarith

/-- Self-contained computable thresholded algorithm for Largest Common Induced Subgraph
(Theorem 4.1, `main.tex:523-545`), computing the threshold via `lcsThresholdM` in `TimeM ℕ`. -/
@[nospecialize]
def thresholdLCSComp {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : TimeM ℕ (List (Fin n × Fin m)) := do
  let k ← lcsThresholdM n
  thresholdLCS k G H

/-- Deterministic correctness of `thresholdLCSComp`. -/
theorem thresholdLCSComp_correct {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    IsLargestCommonSubgraph G H (thresholdLCSComp G H).ret :=
  thresholdLCS_correct (lcsThresholdM n).ret G H

private lemma two_rpow_add_le {a b x : ℝ} (ha : a ≤ (2 : ℝ) ^ x) (hb : b ≤ (2 : ℝ) ^ x) :
    a + b ≤ (2 : ℝ) ^ (1 + x) := by
  have htwo : (2 : ℝ) ^ x + (2 : ℝ) ^ x = (2 : ℝ) ^ (1 + x) := by
    rw [← two_mul, Real.rpow_add (by norm_num), Real.rpow_one]
  linarith

/-- **Theorem 4.1** (`main.tex:515-581`): Given two independent Erdős–Rényi random graphs
$G(\mathrm{Fin}\, n, p)$ and $H(\mathrm{Fin}\, m, q)$ with constants $p, q \in (0, 1)$ and
$m \le n$, the computable `TimeM ℕ` algorithm `thresholdLCSComp` finds a largest common induced
subgraph of $G$ and $H$ in expected time $2^{O(n^{1/2} \log_2^{5/3} n)}$ for all $n \ge 2$ and
$m \le n$. -/
theorem theorem_4_1 {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      [DecidableRel G.Adj] [DecidableRel H.Adj],
      IsLargestCommonSubgraph G H (thresholdLCSComp G H).ret) ∧
    ∃ c > (0 : ℝ), ∀ (n m : ℕ), 2 ≤ n → m ≤ n →
      expectedTimeProd (n := n) (m := m) p q thresholdLCSComp ≤
        (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.logb 2 (n : ℝ)) ^ ((5 : ℝ) / 3)) := by
  obtain ⟨μ, hμ_pos, hlm4⟩ := lemma_4_2 hp0 hp1 hq0 hq1
  set N₁ : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ ((14 / μ) ^ 3)))
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by
    have : 2 ≤ N₁ := le_max_left _ _; exact_mod_cast (by omega : 0 < N₁)
  set c : ℝ := max 56 (14 * (N₁ : ℝ) * Real.logb 2 (N₁ : ℝ))
  refine ⟨fun n _ G H _ _ ↦ thresholdLCSComp_correct G H, c,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro n m hn2 hmn
  set k := (lcsThresholdM n).ret
  have hge_lcs : lcsThreshold n ≤ k := ceil_le_ret_lcsThresholdM hn2
  have hk2 : 2 ≤ k := le_trans (two_le_lcsThreshold hn2) hge_lcs
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL1 : 1 ≤ L := one_le_logb_two hn2
  have hL_pos : 0 < L := by linarith
  have hbase_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num))
      (Real.one_le_rpow hL1 (by norm_num))
  have hkL : (k : ℝ) * L ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3) := by
    have hk_le := ret_lcsThresholdM_le_six_mul hn2
    have hLpow : L ^ ((2 : ℝ) / 3) * L = L ^ ((5 : ℝ) / 3) := by
      calc L ^ ((2 : ℝ) / 3) * L = L ^ ((2 : ℝ) / 3) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (((2 : ℝ) / 3) + 1) := (Real.rpow_add hL_pos _ _).symm
        _ = L ^ ((5 : ℝ) / 3) := by norm_num
    calc (k : ℝ) * L ≤ (6 * ((n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((2 : ℝ) / 3))) * L :=
          mul_le_mul_of_nonneg_right hk_le (le_of_lt hL_pos)
      _ = 6 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3) := by
          rw [mul_assoc, mul_assoc, hLpow]; ring
  have hthr_time : ((lcsThresholdM n).time : ℝ) ≤ (2 : ℝ) ^ (5 * L) :=
    time_lcsThresholdM_le_rpow5L hn2
  have hL_le_base : L ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : L ≤ L ^ ((5 : ℝ) / 3) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ ((5 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    nlinarith
  have hc56 : (56 : ℝ) ≤ c := le_max_left _ _
  have hcomp_worst : ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      [DecidableRel G.Adj] [DecidableRel H.Adj], k < m →
      ((thresholdLCSComp G H).time : ℝ) ≤ (2 : ℝ) ^ (14 * (n : ℝ) * L) := by
    intro G H _ _ hkm
    have htime : ((thresholdLCSComp G H).time : ℝ) =
        ((lcsThresholdM n).time : ℝ) + ((thresholdLCS k G H).time : ℝ) := by
      simp [thresholdLCSComp, k]
    have h5L13 : ((lcsThresholdM n).time : ℝ) ≤ (2 : ℝ) ^ (13 * (n : ℝ) * L) :=
      hthr_time.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hsum := two_rpow_add_le h5L13 (time_thresholdLCS_worst hk2 hkm hmn G H)
    have hle14 : (2 : ℝ) ^ (1 + 13 * (n : ℝ) * L) ≤ (2 : ℝ) ^ (14 * (n : ℝ) * L) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    linarith only [htime, hsum, hle14]
  by_cases hm0 : m = 0
  · subst hm0
    refine expectedTimeProd_le_const p q _ _ fun G H _ _ ↦ ?_
    have ht : ((thresholdLCSComp G H).time : ℝ) = ((lcsThresholdM n).time : ℝ) + 1 := by
      simp [thresholdLCSComp, thresholdLCS, bruteForceLCS, searchUpToM]
    have h5L := hthr_time.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith) :
      (2 : ℝ) ^ (5 * L) ≤ (2 : ℝ) ^ (36 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)))
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (36 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hsum := two_rpow_add_le h5L h1
    have hfin : (2 : ℝ) ^ (1 + 36 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) ≤
        (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    linarith only [ht, hsum, hfin]
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  by_cases hmk : m ≤ k
  · refine expectedTimeProd_le_const p q _ _ fun G H _ _ ↦ ?_
    have hbf_eq : thresholdLCS k G H = bruteForceLCS G H := by
      unfold thresholdLCS; rw [ite_eq_left hmk]
    have htime : ((thresholdLCSComp G H).time : ℝ) =
        ((lcsThresholdM n).time : ℝ) + ((bruteForceLCS G H).time : ℝ) := by
      simp only [thresholdLCSComp, TimeM.time_bind, Nat.cast_add]
      rw [show thresholdLCS (lcsThresholdM n).ret G H = bruteForceLCS G H from hbf_eq]
    have hcast : ((bruteForceLCS G H).time : ℝ) ≤ (2 : ℝ) ^ (9 * (m : ℝ) * L) :=
      le_trans (by exact_mod_cast time_bruteForceLCS_le hm1 hmn G H)
        (bruteForce_poly_le_rpow hn2 hm1 hmn)
    have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    have h9_le : ((bruteForceLCS G H).time : ℝ) ≤
        (2 : ℝ) ^ (54 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
      hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have h5_le : ((lcsThresholdM n).time : ℝ) ≤
        (2 : ℝ) ^ (54 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
      hthr_time.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hsum := two_rpow_add_le h5_le h9_le
    have hfin : (2 : ℝ) ^ (1 + 54 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) ≤
        (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    linarith only [htime, hsum, hfin]
  have hkm : k < m := Nat.lt_of_not_le hmk
  by_cases hsmall : n < N₁
  · refine expectedTimeProd_le_const p q _ _ fun G H _ _ ↦ ?_
    refine (hcomp_worst G H hkm).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hnN : (n : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast le_of_lt hsmall
    have hLN : L ≤ Real.logb 2 (N₁ : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hnN
    have hcN : 14 * (N₁ : ℝ) * Real.logb 2 (N₁ : ℝ) ≤ c := le_max_right _ _
    have hL0 : 0 ≤ L := le_of_lt hL_pos
    have hN0 : 0 ≤ (N₁ : ℝ) := le_of_lt hN1_pos
    nlinarith
  · push Not at hsmall
    let bad : Set (SimpleGraph (Fin n) × SimpleGraph (Fin m)) :=
      {GH | HasCommonSubgraph GH.1 GH.2 k}
    have hadd := expectedTimeProd_le_add_mul_prob p q thresholdLCSComp bad
      (A := (2 : ℝ) ^ (37 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)))
      (B := (2 : ℝ) ^ (14 * (n : ℝ) * L))
      (by positivity)
      (fun G H _ _ hnot ↦ by
        have hg : ((thresholdLCS k G H).time : ℝ) ≤
            (2 : ℝ) ^ (36 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
          (time_thresholdLCS_good hk2 hkm hmn G H hnot).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
        have h5L : ((lcsThresholdM n).time : ℝ) ≤
            (2 : ℝ) ^ (36 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
          hthr_time.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
        have htime : ((thresholdLCSComp G H).time : ℝ) =
            ((lcsThresholdM n).time : ℝ) + ((thresholdLCS k G H).time : ℝ) := by
          simp [thresholdLCSComp, k]
        have hsum := two_rpow_add_le h5L hg
        have hle37 : (2 : ℝ) ^ (1 + 36 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) ≤
            (2 : ℝ) ^ (37 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        linarith only [htime, hsum, hle37])
      (fun G H _ _ ↦ hcomp_worst G H hkm)
    let μp := erdosRenyiProdPMF (Fin n) (Fin m) p q
    have hsub : bad ⊆ {GH : SimpleGraph (Fin n) × SimpleGraph (Fin m) |
        HasCommonSubgraph GH.1 GH.2 (lcsThreshold n)} :=
      fun _ hGH ↦ hGH.of_le hge_lcs
    have hprob : (μp.toOuterMeasure bad).toReal ≤
        (2 : ℝ) ^ (-(μ * (n : ℝ) * L ^ ((4 : ℝ) / 3))) :=
      (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono (μ := μp.toOuterMeasure) hsub)).trans (hlm4 n m hmn)
    have hexp_nonpos : 14 * (n : ℝ) * L - μ * (n : ℝ) * L ^ ((4 : ℝ) / 3) ≤ 0 := by
      have hn_ge : (2 : ℝ) ^ ((14 / μ) ^ 3) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hsmall)
      have hL_ge : (14 / μ) ^ 3 ≤ L := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn_ge
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
      have hL14 : 14 / μ ≤ L ^ ((1 : ℝ) / 3) := by
        have hpow := Real.rpow_le_rpow (by positivity) hL_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have hlhs : ((14 / μ) ^ 3) ^ ((1 : ℝ) / 3) = 14 / μ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        linarith
      have h14_le : 14 ≤ μ * L ^ ((1 : ℝ) / 3) := by
        rw [mul_comm]; exact (div_le_iff₀ hμ_pos).mp hL14
      have hLsplit : L ^ ((4 : ℝ) / 3) = L * L ^ ((1 : ℝ) / 3) := by
        calc L ^ ((4 : ℝ) / 3) = L ^ ((1 : ℝ) + (1 : ℝ) / 3) := by norm_num
          _ = L ^ (1 : ℝ) * L ^ ((1 : ℝ) / 3) := Real.rpow_add hL_pos 1 _
          _ = L * L ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
      rw [hLsplit]
      have hnL_pos : 0 ≤ (n : ℝ) * L := by positivity
      nlinarith
    have hsecond : (2 : ℝ) ^ (14 * (n : ℝ) * L) * (μp.toOuterMeasure bad).toReal ≤ 1 := by
      calc (2 : ℝ) ^ (14 * (n : ℝ) * L) * (μp.toOuterMeasure bad).toReal
            ≤ (2 : ℝ) ^ (14 * (n : ℝ) * L) * (2 : ℝ) ^ (-(μ * (n : ℝ) * L ^ ((4 : ℝ) / 3))) :=
              mul_le_mul_of_nonneg_left hprob (by positivity)
        _ = (2 : ℝ) ^ (14 * (n : ℝ) * L - μ * (n : ℝ) * L ^ ((4 : ℝ) / 3)) := by
              rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
        _ ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_nonpos
        _ = 1 := Real.rpow_zero 2
    have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ (37 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc expectedTimeProd (n := n) (m := m) p q thresholdLCSComp
          ≤ (2 : ℝ) ^ (37 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) +
              (2 : ℝ) ^ (14 * (n : ℝ) * L) * (μp.toOuterMeasure bad).toReal := hadd
      _ ≤ (2 : ℝ) ^ (37 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) + 1 :=
            add_le_add le_rfl hsecond
      _ ≤ (2 : ℝ) ^ (1 + 37 * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
            two_rpow_add_le le_rfl hone_le
      _ ≤ (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 2) * L ^ ((5 : ℝ) / 3)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hc56, hbase_ge1])

end Papers.arxiv_1308_1556
