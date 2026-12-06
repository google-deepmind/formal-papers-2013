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

public import Papers.arxiv_1308_1556.DegreeConcentration
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Independent Set in Random Graphs (Theorem 2.1)

Formalizes the exact recursive branching algorithm and expected-time analysis of Section 2 of
`arXiv:1308.1556` (Theorem 2.1, `main.tex:205-326`):

- `branchingMaxIndepSet`: computable `TimeM ℕ (Finset (Fin n))` implementation of the paper's
  branching algorithm. On vertex list `S`, it scans for a vertex `v ∈ S` with induced degree at
  least `(a / b) * |S|`; if found, it branches on `v ∈ I` (removing `v` and its neighbors) vs.
  `v ∉ I` (removing `v`), and otherwise runs `bruteForceIndepSetM`.
- `branchingMaxIndepSet_correct`: deterministic correctness proving
  `G.IsMaximumIndepSet (branchingMaxIndepSet a b G).ret` for every graph `G`.
- `theorem_2_1`: for any constant `0 < p < 1`, there exist rational threshold parameters `(a, b)`
  and a constant `c > 0` such that `branchingMaxIndepSet a b` computes a maximum independent set
  on every graph `G` and runs in expected time at most `2 ^ (c * (log₂ n) ^ 2)` on `G(Fin n, p)`
  for all `n ≥ 2` (plus an all-`n` variant `expectedTime_branchingMaxIndepSet_le` used in
  Section 5).

To make the probabilistic analysis completely rigorous without assuming that recursive subproblems
are unconditioned Erdős–Rényi graphs, we combine the paper's deterministic recurrence for
`g(m) = 2 ^ (c * (log₂ m) ^ 2)` with a deterministic bound `T(G, S) ≤ K(M(G)) * g(|S|)` indexed
by the largest size `M(G)` of a non-good induced subgraph of `G`, and then apply Lemma 2.1
(`prob_induce_no_high_deg_le`) via a union bound over fixed subsets of size `M`.
-/

public section

namespace Papers.arxiv_1308_1556

open Cslib.Algorithms.Lean Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### 1. Computable Branching Algorithm in `TimeM ℕ` -/

/-- Scan `cur` for a vertex `v` whose degree inside `all` satisfies `b * deg ≥ a * all.length`. -/
def findHighDegM {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all : List (Fin n)) : List (Fin n) → TimeM ℕ (Option (Fin n))
  | [] => do ✓ return none
  | v :: vs => do
    ✓
    let d ← degInListM G v all
    if a * all.length ≤ b * d then
      return some v
    else
      findHighDegM a b G all vs

/-- Soundness of `findHighDegM` when it returns `some v`. -/
theorem findHighDegM_eq_some {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all cur : List (Fin n)) {v : Fin n} (hv : (findHighDegM a b G all cur).ret = some v) :
    v ∈ cur ∧ a * all.length ≤ b * (all.filter fun w ↦ decide (G.Adj v w)).length := by
  induction cur with
  | nil => simp [findHighDegM] at hv
  | cons u us ih =>
    simp only [findHighDegM, TimeM.ret_bind, ret_degInListM] at hv
    split_ifs at hv with hdeg
    · simp only [TimeM.ret_pure, Option.some.injEq] at hv
      subst hv
      exact ⟨List.mem_cons_self, hdeg⟩
    · rcases ih hv with ⟨hmem, hle⟩
      exact ⟨List.mem_cons_of_mem u hmem, hle⟩

/-- Completeness of `findHighDegM` when it returns `none`. -/
theorem findHighDegM_eq_none {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all cur : List (Fin n)) (hnone : (findHighDegM a b G all cur).ret = none) :
    ∀ v ∈ cur, b * (all.filter fun w ↦ decide (G.Adj v w)).length < a * all.length := by
  induction cur with
  | nil => intro v hv; simp at hv
  | cons u us ih =>
    simp only [findHighDegM, TimeM.ret_bind, ret_degInListM] at hnone
    split_ifs at hnone with hdeg
    · simp at hnone
    · intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · omega
      · exact ih hnone v hv

/-- Time bound for `findHighDegM`. -/
theorem time_findHighDegM_le {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all cur : List (Fin n)) :
    (findHighDegM a b G all cur).time ≤ cur.length * (all.length + 1) + 1 := by
  induction cur with
  | nil => simp [findHighDegM]
  | cons u us ih =>
    simp only [findHighDegM, TimeM.time_bind, TimeM.time_tick, time_degInListM, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure, add_zero]
      nlinarith
    · nlinarith

/-- Remove `v` and all neighbors of `v` from vertex list `S`, charging `1` tick per vertex. -/
def removeClosedNbrsM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : List (Fin n) → TimeM ℕ (List (Fin n))
  | [] => pure []
  | w :: ws => do
    let adj ← queryAdjM G v w
    let rest ← removeClosedNbrsM G v ws
    if w == v || adj then return rest else return (w :: rest)

/-- Result of `removeClosedNbrsM`. -/
theorem ret_removeClosedNbrsM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (S : List (Fin n)) :
    (removeClosedNbrsM G v S).ret =
      S.filter (fun w ↦ !(w == v) && !decide (G.Adj v w)) := by
  induction S with
  | nil => simp [removeClosedNbrsM]
  | cons w ws ih =>
    simp only [removeClosedNbrsM, TimeM.ret_bind, ret_queryAdjM, ih, List.filter_cons]
    cases h1 : (w == v) <;> cases h2 : decide (G.Adj v w) <;> simp

/-- Time of `removeClosedNbrsM`. -/
@[simp]
theorem time_removeClosedNbrsM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (S : List (Fin n)) :
    (removeClosedNbrsM G v S).time = S.length := by
  induction S with
  | nil => simp [removeClosedNbrsM]
  | cons w ws ih =>
    simp only [removeClosedNbrsM, TimeM.time_bind, time_queryAdjM, ih, List.length_cons]
    split_ifs <;> simp <;> omega

/-- Remove all occurrences of `v` from `S`, charging `1` tick per vertex. -/
def eraseVertexM {n : ℕ} (v : Fin n) : List (Fin n) → TimeM ℕ (List (Fin n))
  | [] => pure []
  | w :: ws => do
    ✓
    let rest ← eraseVertexM v ws
    if w == v then return rest else return (w :: rest)

/-- Result of `eraseVertexM`. -/
theorem ret_eraseVertexM {n : ℕ} (v : Fin n) (S : List (Fin n)) :
    (eraseVertexM v S).ret = S.filter (fun w ↦ !(w == v)) := by
  induction S with
  | nil => simp [eraseVertexM]
  | cons w ws ih =>
    simp only [eraseVertexM, TimeM.ret_bind, ih, List.filter_cons]
    cases h : (w == v) <;> simp

/-- Time of `eraseVertexM`. -/
@[simp]
theorem time_eraseVertexM {n : ℕ} (v : Fin n) (S : List (Fin n)) :
    (eraseVertexM v S).time = S.length := by
  induction S with
  | nil => simp [eraseVertexM]
  | cons w ws ih =>
    simp only [eraseVertexM, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    split_ifs <;> simp <;> omega

private lemma length_filter_ne_lt {α : Type*} [BEq α] [LawfulBEq α] {S : List α} {v : α}
    (hv : v ∈ S) : (S.filter (fun w ↦ !(w == v))).length < S.length := by
  induction S with
  | nil => simp at hv
  | cons w ws ih =>
    simp only [List.filter_cons, List.length_cons]
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hws
    · simp only [beq_self_eq_true, Bool.not_true]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · by_cases hEq : (w == v) = true
      · simp only [hEq, Bool.not_true]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · have hne : (w == v) = false := Bool.eq_false_iff.mpr hEq
        simp only [hne, Bool.not_false, ↓reduceIte, List.length_cons]
        exact Nat.succ_lt_succ (ih hws)

private lemma length_filter_nonNbr_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : List (Fin n)} {v : Fin n} (hv : v ∈ S) :
    (S.filter (fun w ↦ !(w == v) && !decide (G.Adj v w))).length < S.length := by
  have hle : (S.filter (fun w ↦ !(w == v) && !decide (G.Adj v w))).length ≤
      (S.filter (fun w ↦ !(w == v))).length := by
    clear hv
    induction S with
    | nil => simp
    | cons w ws ih =>
      simp only [List.filter_cons]
      cases (w == v) <;> cases decide (G.Adj v w) <;>
        simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  exact lt_of_le_of_lt hle (length_filter_ne_lt hv)

private lemma length_partition_closedNbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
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

private lemma length_filter_ne_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {S : List α}
    (hnd : S.Nodup) {v : α} (hv : v ∈ S) :
    (S.filter (fun w ↦ !(w == v))).length + 1 = S.length := by
  induction S with
  | nil => simp at hv
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons, List.length_cons]
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hws
    · have hflt : ws.filter (fun x ↦ !(x == v)) = ws := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        rintro rfl
        exact hnd.1 hx
      simp [hflt]
    · have hne : w ≠ v := by rintro rfl; exact hnd.1 hws
      have hbeq : (w == v) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hbeq, Bool.not_false, ↓reduceIte, List.length_cons]
      have := ih hnd.2 hws
      omega

/-- Recursive branching algorithm for Maximum Independent Set on a vertex list `S` (Section 2 of
`arXiv:1308.1556`), parametrized by rational degree threshold `a / b`. -/
def branchingMISAux {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : List (Fin n)) : TimeM ℕ (Finset (Fin n)) :=
  match S with
  | [] => do ✓ return ∅
  | u :: us =>
    let mvM := findHighDegM a b G (u :: us) (u :: us)
    match mvM.ret with
    | none =>
      let bfM := bruteForceIndepSetM G (u :: us)
      ⟨bfM.ret, mvM.time + bfM.time⟩
    | some v =>
      if hv : v ∈ (u :: us) then
        let s1M := removeClosedNbrsM G v (u :: us)
        let s2M := eraseVertexM v (u :: us)
        let i1M := branchingMISAux a b G s1M.ret
        let i2M := branchingMISAux a b G s2M.ret
        ⟨if i2M.ret.card ≥ i1M.ret.card + 1 then i2M.ret else insert v i1M.ret,
          mvM.time + s1M.time + s2M.time + i1M.time + i2M.time + 1⟩
      else
        let bfM := bruteForceIndepSetM G (u :: us)
        ⟨bfM.ret, mvM.time + bfM.time⟩
termination_by S.length
decreasing_by
  · rw [ret_removeClosedNbrsM]
    exact length_filter_nonNbr_lt G hv
  · rw [ret_eraseVertexM]
    exact length_filter_ne_lt hv

/-- Top-level computable branching Maximum Independent Set algorithm on `G`. -/
def branchingMaxIndepSet {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    TimeM ℕ (Finset (Fin n)) :=
  branchingMISAux a b G (List.finRange n)

/-! ### 2. Exact Deterministic Correctness of `branchingMaxIndepSet` -/

private lemma branching_children_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : List (Fin n)} {v : Fin n} (hv : v ∈ S) :
    (removeClosedNbrsM G v S).ret = S.filter (fun w ↦ !(w == v) && !decide (G.Adj v w)) ∧
      (eraseVertexM v S).ret = S.filter (fun w ↦ !(w == v)) ∧
      (removeClosedNbrsM G v S).ret.length < S.length ∧
      (eraseVertexM v S).ret.length < S.length :=
  ⟨ret_removeClosedNbrsM G v S, ret_eraseVertexM v S,
    by rw [ret_removeClosedNbrsM]; exact length_filter_nonNbr_lt G hv,
    by rw [ret_eraseVertexM]; exact length_filter_ne_lt hv⟩

/-- Correctness of `branchingMISAux` on any vertex list `S`: returns an independent subset of `S`
of maximum cardinality among all independent subsets of `S`. -/
theorem branchingMISAux_correct {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : List (Fin n)) :
    G.IsIndepSet ((branchingMISAux a b G S).ret : Set (Fin n)) ∧
      (branchingMISAux a b G S).ret ⊆ S.toFinset ∧
      ∀ T : Finset (Fin n), G.IsIndepSet (T : Set (Fin n)) → T ⊆ S.toFinset →
        T.card ≤ (branchingMISAux a b G S).ret.card := by
  induction hlen : S.length using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    cases S with
    | nil =>
      unfold branchingMISAux
      refine ⟨by simp [SimpleGraph.isIndepSet_iff], by simp, ?_⟩
      intro T _ hsub
      have hT0 : T = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      subst hT0
      simp
    | cons u us =>
      rw [branchingMISAux]
      dsimp only
      cases hmv : (findHighDegM a b G (u :: us) (u :: us)).ret with
      | none =>
        exact bruteForceIndepSetM_correct G (u :: us)
      | some v =>
        have hv : v ∈ u :: us := (findHighDegM_eq_some a b G (u :: us) (u :: us) hmv).1
        simp only [hv, ↓reduceDIte]
        obtain ⟨hS₁_eq, hS₂_eq, hlt1', hlt2'⟩ := branching_children_spec G hv
        set S₁ := (removeClosedNbrsM G v (u :: us)).ret
        set S₂ := (eraseVertexM v (u :: us)).ret
        have hlt1 : S₁.length < m := hlen ▸ hlt1'
        have hlt2 : S₂.length < m := hlen ▸ hlt2'
        rcases ih S₁.length hlt1 S₁ rfl with ⟨hI1_ind, hI1_sub, hI1_opt⟩
        rcases ih S₂.length hlt2 S₂ rfl with ⟨hI2_ind, hI2_sub, hI2_opt⟩
        set I₁ := (branchingMISAux a b G S₁).ret
        set I₂ := (branchingMISAux a b G S₂).ret
        have hS₁_sub : S₁.toFinset ⊆ (u :: us).toFinset := by
          intro x hx
          rw [List.mem_toFinset, hS₁_eq, List.mem_filter] at hx
          exact List.mem_toFinset.mpr hx.1
        have hS₂_sub : S₂.toFinset ⊆ (u :: us).toFinset := by
          intro x hx
          rw [List.mem_toFinset, hS₂_eq, List.mem_filter] at hx
          exact List.mem_toFinset.mpr hx.1
        have hv_not_I1 : v ∉ I₁ := by
          intro hmem
          have := hI1_sub hmem
          rw [List.mem_toFinset, hS₁_eq, List.mem_filter] at this
          simp at this
        have hI1_noAdj : ∀ w ∈ I₁, ¬ G.Adj v w := by
          intro w hw
          have := hI1_sub hw
          rw [List.mem_toFinset, hS₁_eq, List.mem_filter] at this
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
          exact this.2.2
        have hins_ind : G.IsIndepSet ((insert v I₁ : Finset (Fin n)) : Set (Fin n)) := by
          rw [SimpleGraph.isIndepSet_iff]
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact hI1_noAdj y hy
          · exact fun hadj ↦ hI1_noAdj x hx hadj.symm
          · exact hI1_ind hx hy hxy
        have hins_sub : insert v I₁ ⊆ (u :: us).toFinset := by
          intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact List.mem_toFinset.mpr hv
          · exact hS₁_sub (hI1_sub hx)
        have hopt_both : ∀ T : Finset (Fin n), G.IsIndepSet (T : Set (Fin n)) →
            T ⊆ (u :: us).toFinset → T.card ≤ max I₂.card (insert v I₁).card := by
          intro T hT hTsub
          by_cases hvT : v ∈ T
          · have hTe : T.erase v ⊆ S₁.toFinset := by
              intro w hw
              rw [Finset.mem_erase] at hw
              rw [List.mem_toFinset, hS₁_eq, List.mem_filter]
              refine ⟨List.mem_toFinset.mp (hTsub hw.2), ?_⟩
              have hna : ¬ G.Adj v w := hT hvT hw.2 hw.1.symm
              simp [hw.1, hna]
            have hTind : G.IsIndepSet ((T.erase v : Finset (Fin n)) : Set (Fin n)) := by
              intro x hx y hy hxy
              exact hT (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
            have hcard1 := hI1_opt (T.erase v) hTind hTe
            have hTc : T.card = (T.erase v).card + 1 := (Finset.card_erase_add_one hvT).symm
            have hIc : (insert v I₁).card = I₁.card + 1 := Finset.card_insert_of_notMem hv_not_I1
            omega
          · have hTs2 : T ⊆ S₂.toFinset := by
              intro w hw
              rw [List.mem_toFinset, hS₂_eq, List.mem_filter]
              refine ⟨List.mem_toFinset.mp (hTsub hw), ?_⟩
              have hne : w ≠ v := fun h ↦ hvT (h ▸ hw)
              simp [hne]
            have hcard2 := hI2_opt T hT hTs2
            omega
        split_ifs with hge
        · refine ⟨hI2_ind, hI2_sub.trans hS₂_sub, fun T hT hTsub ↦ ?_⟩
          have h := hopt_both T hT hTsub
          have hIc : (insert v I₁).card = I₁.card + 1 := Finset.card_insert_of_notMem hv_not_I1
          omega
        · refine ⟨hins_ind, hins_sub, fun T hT hTsub ↦ ?_⟩
          have h := hopt_both T hT hTsub
          have hIc : (insert v I₁).card = I₁.card + 1 := Finset.card_insert_of_notMem hv_not_I1
          omega

/-- Deterministic correctness of `branchingMaxIndepSet`: for every graph `G` on `Fin n` and every
threshold `(a, b)`, `branchingMaxIndepSet a b G` returns a maximum independent set of `G`. -/
theorem branchingMaxIndepSet_correct {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.IsMaximumIndepSet (branchingMaxIndepSet a b G).ret := by
  rcases branchingMISAux_correct a b G (List.finRange n) with ⟨hind, _, hopt⟩
  refine ⟨hind, fun T hT ↦ hopt T hT ?_⟩
  intro x _
  simp

/-! ### 3. Deterministic Worst-Case Bound and Subexponential Recurrence -/

private lemma poly_le_pow_two (m : ℕ) : m ^ 2 + 2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · rcases Nat.eq_or_lt_of_le hk with rfl | hk2
      · norm_num
      · have hsq : (k + 1) ^ 2 + 2 ≤ 2 * (k ^ 2 + 2) := by nlinarith
        have hpow : 4 * 2 ^ (k + 1) = 2 * (4 * 2 ^ k) := by ring
        omega

private lemma quad_le_pow_four (m : ℕ) (hm : 1 ≤ m) : m ^ 2 + 3 * m + 4 ≤ 16 * 4 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => norm_num
    | succ j ih =>
      have hih := ih (by omega)
      have hpow : 16 * 4 ^ (j + 1) = 4 * (16 * 4 ^ j) := by ring
      nlinarith

/-- Uniform deterministic worst-case time bound for `branchingMISAux` on duplicate-free vertex
lists: `(branchingMISAux a b G S).time ≤ 8 * 4 ^ S.length`. -/
theorem time_branchingMISAux_worst_le {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {S : List (Fin n)} (hnd : S.Nodup) :
    (branchingMISAux a b G S).time ≤ 8 * 4 ^ S.length := by
  induction hlen : S.length using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    cases S with
    | nil =>
      subst hlen
      unfold branchingMISAux
      simp
    | cons u us =>
      have hm1 : 1 ≤ m := by rw [← hlen]; simp
      rw [branchingMISAux]
      dsimp only
      have hfind := time_findHighDegM_le a b G (u :: us) (u :: us)
      rw [hlen] at hfind
      cases hmv : (findHighDegM a b G (u :: us) (u :: us)).ret with
      | none =>
        dsimp only
        have hbf := time_bruteForceIndepSetM_le G (u :: us)
        rw [hlen] at hbf
        have hpoly := poly_le_pow_two m
        have hpow4 : 4 ^ m = 2 ^ m * 2 ^ m := by
          rw [← mul_pow]; norm_num
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hbound1 : m * (m + 1) + 1 + (m ^ 2 + 2) * 2 ^ m ≤ 2 * (m ^ 2 + 2) * 2 ^ m := by
          nlinarith
        have hbound2 : 2 * (m ^ 2 + 2) * 2 ^ m ≤ 8 * 4 ^ m := by
          rw [hpow4]
          nlinarith
        omega
      | some v =>
        have hv : v ∈ u :: us := (findHighDegM_eq_some a b G (u :: us) (u :: us) hmv).1
        simp only [hv, ↓reduceDIte, time_removeClosedNbrsM, time_eraseVertexM, hlen]
        obtain ⟨hS₁_eq, hS₂_eq, hlt1', hlt2'⟩ := branching_children_spec G hv
        set S₁ := (removeClosedNbrsM G v (u :: us)).ret
        set S₂ := (eraseVertexM v (u :: us)).ret
        have hnd1 : S₁.Nodup := by rw [hS₁_eq]; exact hnd.filter _
        have hnd2 : S₂.Nodup := by rw [hS₂_eq]; exact hnd.filter _
        have hlt1 : S₁.length < m := hlen ▸ hlt1'
        have hlt2 : S₂.length < m := hlen ▸ hlt2'
        have ht1 := ih S₁.length hlt1 hnd1 rfl
        have ht2 := ih S₂.length hlt2 hnd2 rfl
        have h4le1 : 4 ^ S₁.length ≤ 4 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4le2 : 4 ^ S₂.length ≤ 4 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hq := quad_le_pow_four m hm1
        have h4m : 4 ^ m = 4 * 4 ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ k => simp [pow_succ, mul_comm]
        nlinarith

/-- Uniform deterministic worst-case time bound for `branchingMaxIndepSet`. -/
theorem time_branchingMaxIndepSet_worst_le {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (branchingMaxIndepSet a b G).time ≤ 8 * 4 ^ n := by
  have h := time_branchingMISAux_worst_le a b G (List.nodup_finRange n)
  rwa [List.length_finRange] at h

/-- Quasipolynomial comparison function `g(c, m) = 2 ^ (c * (log₂ (max m 2)) ^ 2)`. -/
noncomputable def quasiBound (c : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (c * (Real.logb 2 (max (m : ℝ) 2)) ^ 2)

/-- `quasiBound c m` is at least `1` whenever `0 ≤ c`. -/
theorem one_le_quasiBound {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : 1 ≤ quasiBound c m := by
  unfold quasiBound
  have hmax : (1 : ℝ) ≤ max (m : ℝ) 2 := le_trans (by norm_num) (le_max_right _ _)
  have hlog : 0 ≤ Real.logb 2 (max (m : ℝ) 2) := Real.logb_nonneg (by norm_num) hmax
  exact Real.one_le_rpow (by norm_num) (by positivity)

/-- `quasiBound c` is monotone in `m` whenever `0 ≤ c`. -/
theorem quasiBound_mono {c : ℝ} (hc : 0 ≤ c) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    quasiBound c m₁ ≤ quasiBound c m₂ := by
  unfold quasiBound
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
  have h1 : (1 : ℝ) ≤ max (m₁ : ℝ) 2 := le_trans (by norm_num) (le_max_right _ _)
  have hle : max (m₁ : ℝ) 2 ≤ max (m₂ : ℝ) 2 := max_le_max_right 2 (by exact_mod_cast h)
  have hlog_nonneg : 0 ≤ Real.logb 2 (max (m₁ : ℝ) 2) := Real.logb_nonneg (by norm_num) h1
  have hlog_le : Real.logb 2 (max (m₁ : ℝ) 2) ≤ Real.logb 2 (max (m₂ : ℝ) 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hle
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nonneg hlog_le 2) hc

private lemma exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  have h2 : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h3 : (1 + u)⁻¹ ≤ 1 - u / 2 := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  exact h2.trans h3

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h

private lemma log_sixteen_ge_two : (2 : ℝ) ≤ Real.log 16 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
    simpa using h2
  have hexp1 : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp2 : Real.exp 2 ≤ 16 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp2

/-- Core recurrence inequality (lines 255–324 of `main.tex`): for any shrinking factor
`0 < α < 1`, taking `c = max 1 (2 / log₂(1 / α))`, there exists an explicit threshold `m₀ ≥ 256`
such that `g(m₁) + g(m - 1) + 10 * m^2 ≤ g(m)` for all `m > m₀` and `m₁ ≤ α * m`. -/
theorem quasiBound_recurrence {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c ≥ 1, ∃ m₀ : ℕ, 256 ≤ m₀ ∧ ∀ m : ℕ, m₀ < m → ∀ m₁ : ℕ, (m₁ : ℝ) ≤ α * (m : ℝ) →
      quasiBound c m₁ + quasiBound c (m - 1) + 10 * (m : ℝ) ^ 2 ≤ quasiBound c m := by
  have hinv_gt : (1 : ℝ) < 1 / α := by
    rw [one_lt_div hα0]; exact hα1
  set δ : ℝ := Real.logb 2 (1 / α)
  have hδ_pos : 0 < δ := Real.logb_pos (by norm_num) hinv_gt
  set c : ℝ := max 1 (2 / δ)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hcδ : 4 ≤ 2 * c * δ := by
    have h1 : 2 / δ ≤ c := le_max_right _ _
    have h2 : 2 ≤ c * δ := (div_le_iff₀ hδ_pos).mp h1
    linarith
  set S_const : ℝ := (2 : ℝ) ^ (c * δ ^ 2)
  set m₀ : ℕ := max 256 (max (Nat.ceil (2 / α)) (Nat.ceil (2 * S_const)))
  refine ⟨c, hc1, m₀, le_max_left _ _, ?_⟩
  intro m hm m₁ hm₁
  have hm256 : 256 ≤ m := le_trans (le_max_left _ _) (le_of_lt hm)
  have hm16 : 16 ≤ m := by omega
  have hmR : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm256
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := log_two_lt_one
  have hmax_m : max (m : ℝ) 2 = (m : ℝ) := max_eq_left (by linarith)
  have hmax_m1 : max ((m - 1 : ℕ) : ℝ) 2 = (m : ℝ) - 1 := by
    have hm1 : 1 ≤ m := by omega
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub hm1
    rw [hcast]
    exact max_eq_left (by linarith)
  -- Step 1: bound `quasiBound c (m - 1) ≤ (1 - 1 / m) * quasiBound c m`
  have hterm2 : quasiBound c (m - 1) ≤ (1 - 1 / (m : ℝ)) * quasiBound c m := by
    have hdiv_pos : 0 < 1 - 1 / (m : ℝ) := by
      have : 1 / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by linarith)
      linarith
    have hlog_sub : Real.logb 2 ((m : ℝ) - 1) - Real.logb 2 (m : ℝ) ≤ -(1 / (m : ℝ)) := by
      have hquot : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by field_simp
      rw [← Real.logb_div (by linarith) (ne_of_gt hm_pos), hquot, Real.logb]
      have hln : Real.log (1 - 1 / (m : ℝ)) ≤ -(1 / (m : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos hdiv_pos]
      have hdiv : Real.log (1 - 1 / (m : ℝ)) / Real.log 2 ≤ -(1 / (m : ℝ)) / Real.log 2 :=
        div_le_div_of_nonneg_right hln (le_of_lt hlog2_pos)
      have h2 : -(1 / (m : ℝ)) / Real.log 2 ≤ -(1 / (m : ℝ)) := by
        have hpos1 : 0 < 1 / (m : ℝ) := by positivity
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hlog2_pos]
        nlinarith
      exact hdiv.trans h2
    have hlog_m1_nonneg : 0 ≤ Real.logb 2 ((m : ℝ) - 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hlog_m_pos : 0 < Real.logb 2 (m : ℝ) :=
      Real.logb_pos (by norm_num) (by linarith)
    have hsq_diff : (Real.logb 2 ((m : ℝ) - 1)) ^ 2 - (Real.logb 2 (m : ℝ)) ^ 2 ≤
        -(Real.logb 2 (m : ℝ) / (m : ℝ)) := by
      have hfac : (Real.logb 2 ((m : ℝ) - 1)) ^ 2 - (Real.logb 2 (m : ℝ)) ^ 2 =
          (Real.logb 2 ((m : ℝ) - 1) - Real.logb 2 (m : ℝ)) *
            (Real.logb 2 ((m : ℝ) - 1) + Real.logb 2 (m : ℝ)) := by ring
      have hneg : Real.logb 2 ((m : ℝ) - 1) - Real.logb 2 (m : ℝ) ≤ 0 := by
        have hpos1 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
        linarith
      have hprod1 : (Real.logb 2 ((m : ℝ) - 1) - Real.logb 2 (m : ℝ)) *
          (Real.logb 2 ((m : ℝ) - 1) + Real.logb 2 (m : ℝ)) ≤
          (-(1 / (m : ℝ))) * Real.logb 2 (m : ℝ) := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hlog_m1_nonneg]
      rw [hfac]
      linarith [show (-(1 / (m : ℝ))) * Real.logb 2 (m : ℝ) = -(Real.logb 2 (m : ℝ) / (m : ℝ)) by
        ring]
    have hc_diff : c * (Real.logb 2 ((m : ℝ) - 1)) ^ 2 - c * (Real.logb 2 (m : ℝ)) ^ 2 ≤
        -(Real.logb 2 (m : ℝ) / (m : ℝ)) := by
      have hpos : 0 ≤ Real.logb 2 (m : ℝ) / (m : ℝ) := by positivity
      nlinarith
    set u : ℝ := Real.log (m : ℝ) / (m : ℝ)
    have hu0 : 0 ≤ u := div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hm_pos)
    have hu1 : u ≤ 1 := by
      rw [div_le_one hm_pos]
      linarith [Real.log_le_sub_one_of_pos hm_pos]
    have hratio : (2 : ℝ) ^ (c * (Real.logb 2 ((m : ℝ) - 1)) ^ 2 - c * (Real.logb 2 (m : ℝ)) ^ 2) ≤
        1 - 1 / (m : ℝ) := by
      have hstep1 : (2 : ℝ) ^ (c * (Real.logb 2 ((m : ℝ) - 1)) ^ 2 -
          c * (Real.logb 2 (m : ℝ)) ^ 2) ≤ (2 : ℝ) ^ (-(Real.logb 2 (m : ℝ) / (m : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_diff
      have hstep2 : (2 : ℝ) ^ (-(Real.logb 2 (m : ℝ) / (m : ℝ))) = Real.exp (-u) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        congr 1
        dsimp only [u]
        rw [Real.logb]
        have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
        field_simp
      have hstep3 : Real.exp (-u) ≤ 1 - u / 2 := exp_neg_le_one_sub_half hu0 hu1
      have hlog_ge2 : (2 : ℝ) ≤ Real.log (m : ℝ) :=
        log_sixteen_ge_two.trans (Real.log_le_log (by norm_num) (by linarith))
      have hu_ge : 1 / (m : ℝ) ≤ u / 2 := by
        dsimp only [u]
        rw [div_div, div_le_div_iff₀ hm_pos (by positivity)]
        nlinarith
      linarith
    unfold quasiBound
    rw [hmax_m, hmax_m1]
    have hsplit : (2 : ℝ) ^ (c * (Real.logb 2 ((m : ℝ) - 1)) ^ 2) =
        (2 : ℝ) ^ (c * (Real.logb 2 (m : ℝ)) ^ 2) *
          (2 : ℝ) ^ (c * (Real.logb 2 ((m : ℝ) - 1)) ^ 2 - c * (Real.logb 2 (m : ℝ)) ^ 2) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [hsplit, mul_comm (1 - 1 / (m : ℝ))]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  -- Step 2: bound `quasiBound c m₁ ≤ (1 / (2 * m)) * quasiBound c m`
  have hterm1 : quasiBound c m₁ ≤ (1 / (2 * (m : ℝ))) * quasiBound c m := by
    have hαm_ge2 : (2 : ℝ) ≤ α * (m : ℝ) := by
      have hceil : Nat.ceil (2 / α) ≤ m :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hm)
      have h1 : 2 / α ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
      linarith [(div_le_iff₀ hα0).mp h1]
    have hmax_m1' : max (m₁ : ℝ) 2 ≤ α * (m : ℝ) := max_le hm₁ hαm_ge2
    have hlog_le : Real.logb 2 (max (m₁ : ℝ) 2) ≤ Real.logb 2 (m : ℝ) - δ := by
      have h1 : Real.logb 2 (max (m₁ : ℝ) 2) ≤ Real.logb 2 (α * (m : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
          hmax_m1'
      have h2 : Real.logb 2 (α * (m : ℝ)) = Real.logb 2 (m : ℝ) - δ := by
        dsimp only [δ]
        rw [Real.logb_mul (ne_of_gt hα0) (ne_of_gt hm_pos), one_div, Real.logb_inv]
        ring
      linarith
    have hlog_nonneg : 0 ≤ Real.logb 2 (max (m₁ : ℝ) 2) :=
      Real.logb_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _))
    have hsq_le : (Real.logb 2 (max (m₁ : ℝ) 2)) ^ 2 ≤ (Real.logb 2 (m : ℝ) - δ) ^ 2 := by
      nlinarith
    have hexp_diff : c * (Real.logb 2 (max (m₁ : ℝ) 2)) ^ 2 - c * (Real.logb 2 (m : ℝ)) ^ 2 ≤
        c * δ ^ 2 - 4 * Real.logb 2 (m : ℝ) := by
      have hlogm_pos : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
      nlinarith
    have h2log : (2 : ℝ) ^ (Real.logb 2 (m : ℝ)) = (m : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hm_pos
    have hm4_eq : (2 : ℝ) ^ (-(4 * Real.logb 2 (m : ℝ))) = ((m : ℝ) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), mul_comm 4, Real.rpow_mul (by norm_num), h2log]
      norm_cast
    have hS_le : 2 * S_const ≤ (m : ℝ) := by
      have hceil : Nat.ceil (2 * S_const) ≤ m :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hm)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hratio1 : (2 : ℝ) ^ (c * (Real.logb 2 (max (m₁ : ℝ) 2)) ^ 2 -
        c * (Real.logb 2 (m : ℝ)) ^ 2) ≤ 1 / (2 * (m : ℝ)) := by
      calc
        _ ≤ (2 : ℝ) ^ (c * δ ^ 2 - 4 * Real.logb 2 (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_diff
        _ = S_const * ((m : ℝ) ^ 4)⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), hm4_eq]
        _ = S_const / (m : ℝ) ^ 4 := div_eq_mul_inv _ _
        _ ≤ 1 / (2 * (m : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by
            have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by linarith)
            nlinarith [show (m : ℝ) ^ 4 = (m : ℝ) ^ 2 * (m : ℝ) ^ 2 by ring]
          nlinarith
    unfold quasiBound
    rw [hmax_m]
    have hsplit : (2 : ℝ) ^ (c * (Real.logb 2 (max (m₁ : ℝ) 2)) ^ 2) =
        (2 : ℝ) ^ (c * (Real.logb 2 (m : ℝ)) ^ 2) *
          (2 : ℝ) ^ (c * (Real.logb 2 (max (m₁ : ℝ) 2)) ^ 2 - c * (Real.logb 2 (m : ℝ)) ^ 2) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [hsplit, mul_comm (1 / (2 * (m : ℝ)))]
    exact mul_le_mul_of_nonneg_left hratio1 (by positivity)
  -- Step 3: bound `10 * m^2 ≤ (1 / (2 * m)) * quasiBound c m`
  have hterm3 : 10 * (m : ℝ) ^ 2 ≤ (1 / (2 * (m : ℝ))) * quasiBound c m := by
    have hlog8 : (8 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have h256 : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
      have h1 : Real.logb 2 256 ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) hmR
      rw [← h256, Real.logb_rpow (by norm_num) (by norm_num)] at h1
      exact h1
    have hgm_ge : (m : ℝ) ^ 8 ≤ quasiBound c m := by
      unfold quasiBound
      rw [hmax_m]
      have h2log : (2 : ℝ) ^ (Real.logb 2 (m : ℝ)) = (m : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) hm_pos
      have hm8 : (m : ℝ) ^ 8 = (2 : ℝ) ^ (8 * Real.logb 2 (m : ℝ)) := by
        rw [mul_comm 8, Real.rpow_mul (by norm_num), h2log]
        norm_cast
      rw [hm8]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      nlinarith
    have hpoly : 20 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 8 := by
      have h1 : (20 : ℝ) ≤ (m : ℝ) ^ 5 :=
        (by norm_num : (20 : ℝ) ≤ 256 ^ 5).trans (pow_le_pow_left₀ (by norm_num) hmR 5)
      have h8 : (m : ℝ) ^ 8 = (m : ℝ) ^ 5 * (m : ℝ) ^ 3 := by ring
      rw [h8]
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hm_pos) 3)
    have hle : 20 * (m : ℝ) ^ 3 ≤ quasiBound c m := hpoly.trans hgm_ge
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hsum : (1 / (2 * (m : ℝ))) * quasiBound c m + (1 - 1 / (m : ℝ)) * quasiBound c m +
      (1 / (2 * (m : ℝ))) * quasiBound c m = quasiBound c m := by
    field_simp
    ring
  linarith

/-! ### 4. Deterministic Subgraph-Decomposition Bound -/

/-- A subset `S : Finset (Fin n)` is `(a, b)`-bad for `G` if every vertex in `S` has induced
degree strictly below `(a / b) * |S|`. -/
def IsBadSubset {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, b * (S.filter fun w ↦ @decide (G.Adj v w) (Classical.propDecidable _)).card <
    a * S.card

/-- Maximum size of an `(a, b)`-bad vertex subset of `G` (or `0` if none exists). -/
noncomputable def maxBadSize {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) ↦
    @decide (IsBadSubset a b G S) (Classical.propDecidable _)).sup Finset.card

/-- Any `(a, b)`-bad subset has cardinality at most `maxBadSize a b G`. -/
theorem card_le_maxBadSize {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (hbad : IsBadSubset a b G S) : S.card ≤ maxBadSize a b G := by
  classical
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, decide_eq_true hbad⟩

/-- Deterministic factorized time bound: for any duplicate-free list `S`, the running time of
`branchingMISAux` is bounded by `8 * 4 ^ max m₀ (maxBadSize a b G) * quasiBound c S.length`. -/
theorem time_branchingMISAux_le_factor {n : ℕ} {a b : ℕ} (hb : 0 < b)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {c : ℝ} (hc1 : 1 ≤ c) {m₀ : ℕ}
    (hrec : ∀ m : ℕ, m₀ < m → ∀ m₁ : ℕ, (m₁ : ℝ) ≤ (1 - (a : ℝ) / (b : ℝ)) * (m : ℝ) →
      quasiBound c m₁ + quasiBound c (m - 1) + 10 * (m : ℝ) ^ 2 ≤ quasiBound c m)
    {S : List (Fin n)} (hnd : S.Nodup) :
    ((branchingMISAux a b G S).time : ℝ) ≤
      (8 * (4 : ℝ) ^ (max m₀ (maxBadSize a b G))) * quasiBound c S.length := by
  have hc0 : 0 ≤ c := by linarith
  set K : ℝ := 8 * (4 : ℝ) ^ (max m₀ (maxBadSize a b G))
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (max m₀ (maxBadSize a b G)) :=
      one_le_pow₀ (by norm_num)
    linarith
  induction hlen : S.length using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    by_cases hm_le : m ≤ m₀
    · have hworst := time_branchingMISAux_worst_le a b G hnd
      rw [hlen] at hworst
      have h4le : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (max m₀ (maxBadSize a b G)) :=
        pow_le_pow_right₀ (by norm_num) (le_trans hm_le (le_max_left _ _))
      have hg1 : 1 ≤ quasiBound c m := one_le_quasiBound hc0 m
      have hcast : ((branchingMISAux a b G S).time : ℝ) ≤ 8 * (4 : ℝ) ^ m := by
        exact_mod_cast hworst
      have hleK : 8 * (4 : ℝ) ^ m ≤ K := by
        dsimp only [K]
        linarith
      nlinarith
    · push Not at hm_le
      cases S with
      | nil =>
        simp at hlen
        omega
      | cons u us =>
        rw [branchingMISAux]
        dsimp only
        have hfind := time_findHighDegM_le a b G (u :: us) (u :: us)
        rw [hlen] at hfind
        cases hmv : (findHighDegM a b G (u :: us) (u :: us)).ret with
        | none =>
          dsimp only
          have hnone := findHighDegM_eq_none a b G (u :: us) (u :: us) hmv
          have hbad : IsBadSubset a b G (u :: us).toFinset := by
            intro v hv
            rw [List.mem_toFinset] at hv
            have hlt := hnone v hv
            have hcard_eq : (u :: us).toFinset.card = (u :: us).length :=
              List.toFinset_card_of_nodup hnd
            have hflt_eq : ((u :: us).toFinset.filter fun w ↦
                @decide (G.Adj v w) (Classical.propDecidable _)).card =
                ((u :: us).filter fun w ↦ decide (G.Adj v w)).length := by
              rw [← List.toFinset_card_of_nodup (hnd.filter _)]
              congr 1
              ext w
              simp [List.mem_toFinset]
            rw [hcard_eq, hflt_eq]
            exact hlt
          have hm_bad : m ≤ maxBadSize a b G := by
            have := card_le_maxBadSize a b G hbad
            rw [List.toFinset_card_of_nodup hnd, hlen] at this
            exact this
          have hbf := time_bruteForceIndepSetM_le G (u :: us)
          rw [hlen] at hbf
          have hpoly := poly_le_pow_two m
          have hpow4 : 4 ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
          have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          have htot : (findHighDegM a b G (u :: us) (u :: us)).time +
              (bruteForceIndepSetM G (u :: us)).time ≤ 8 * 4 ^ m := by
            have h1 : m * (m + 1) + 1 + (m ^ 2 + 2) * 2 ^ m ≤ 2 * (m ^ 2 + 2) * 2 ^ m := by
              nlinarith
            have h2 : 2 * (m ^ 2 + 2) * 2 ^ m ≤ 8 * 4 ^ m := by
              rw [hpow4]
              nlinarith
            omega
          have hcast : (((findHighDegM a b G (u :: us) (u :: us)).time +
              (bruteForceIndepSetM G (u :: us)).time : ℕ) : ℝ) ≤ 8 * (4 : ℝ) ^ m := by
            exact_mod_cast htot
          have h4le : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (max m₀ (maxBadSize a b G)) :=
            pow_le_pow_right₀ (by norm_num) (le_trans hm_bad (le_max_right _ _))
          have hg1 : 1 ≤ quasiBound c m := one_le_quasiBound hc0 m
          have hleK : 8 * (4 : ℝ) ^ m ≤ K := by dsimp only [K]; linarith
          push_cast at hcast ⊢
          nlinarith
        | some v =>
          have ⟨hv, hdeg⟩ := findHighDegM_eq_some a b G (u :: us) (u :: us) hmv
          simp only [hv, ↓reduceDIte, time_removeClosedNbrsM, time_eraseVertexM, hlen]
          obtain ⟨hS₁_eq, hS₂_eq, _, _⟩ := branching_children_spec G hv
          set S₁ := (removeClosedNbrsM G v (u :: us)).ret
          set S₂ := (eraseVertexM v (u :: us)).ret
          have hnd1 : S₁.Nodup := by rw [hS₁_eq]; exact hnd.filter _
          have hnd2 : S₂.Nodup := by rw [hS₂_eq]; exact hnd.filter _
          have hpart := length_partition_closedNbrs G hnd hv
          rw [← hS₁_eq, hlen] at hpart
          have hS₂_len : S₂.length + 1 = m := by
            rw [hS₂_eq, ← hlen]
            exact length_filter_ne_of_nodup hnd hv
          have hlt1 : S₁.length < m := by omega
          have hlt2 : S₂.length < m := by omega
          have ht1 := ih S₁.length hlt1 hnd1 rfl
          have ht2 := ih S₂.length hlt2 hnd2 rfl
          have hS₂_eq_m : S₂.length = m - 1 := by omega
          rw [hS₂_eq_m] at ht2
          have hS₁_shrink : (S₁.length : ℝ) ≤ (1 - (a : ℝ) / (b : ℝ)) * (m : ℝ) := by
            have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
            have hdegR : (a : ℝ) * (m : ℝ) ≤
                (b : ℝ) * (((u :: us).filter fun w ↦ decide (G.Adj v w)).length : ℝ) := by
              rw [← hlen]
              exact_mod_cast hdeg
            have hpartR : (S₁.length : ℝ) +
                (((u :: us).filter fun w ↦ decide (G.Adj v w)).length : ℝ) + 1 = (m : ℝ) := by
              exact_mod_cast hpart
            have hdiv : (a : ℝ) / (b : ℝ) * (m : ℝ) ≤
                (((u :: us).filter fun w ↦ decide (G.Adj v w)).length : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hbR]
              linarith
            linarith
          have hoverhead : ((findHighDegM a b G (u :: us) (u :: us)).time : ℝ) +
              (m : ℝ) + (m : ℝ) + 1 ≤ 10 * (m : ℝ) ^ 2 := by
            have h1 : ((findHighDegM a b G (u :: us) (u :: us)).time : ℝ) ≤
                (m : ℝ) * ((m : ℝ) + 1) + 1 := by exact_mod_cast hfind
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
              have : 1 ≤ m := by omega
              exact_mod_cast this
            nlinarith
          have hstep := hrec m hm_le S₁.length hS₁_shrink
          have hK_over : 10 * (m : ℝ) ^ 2 ≤ K * (10 * (m : ℝ) ^ 2) := by
            have hsq : 0 ≤ 10 * (m : ℝ) ^ 2 := by positivity
            nlinarith
          have hK_step : K * quasiBound c S₁.length + K * quasiBound c (m - 1) +
              K * (10 * (m : ℝ) ^ 2) ≤ K * quasiBound c m := by
            have hK0 : 0 ≤ K := by linarith
            nlinarith
          push_cast
          linarith

/-! ### 5. Expected Computation Time (Theorem 2.1) -/

private lemma sum_two_pow_neg_le_two (n : ℕ) :
    (∑ k ∈ Finset.range n, (2 : ℝ) ^ (-(k : ℝ))) ≤ 2 := by
  have hgeom : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℝ)) = ((1 : ℝ) / 2) ^ k := fun k ↦ by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  simp_rw [hgeom]
  have hsum := geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1) n
  rw [hsum]
  have hnonneg : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
  have heq : (((1 : ℝ) / 2) ^ n - 1) / ((1 : ℝ) / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ n := by ring
  linarith

/-- All-`n` expected-time bound for `branchingMaxIndepSet`: for every `0 < p < 1`, there exist
rational threshold parameters `(a, b)` (`0 < a < b`) and constants `C > 0`, `c ≥ 1` depending only
on `p` such that `branchingMaxIndepSet a b` computes a maximum independent set on every `G` and
has expected time at most `C * 2 ^ (c * (log₂ (max n 2)) ^ 2)` on `G(Fin n, p)` for ALL `n : ℕ`. -/
theorem expectedTime_branchingMaxIndepSet_le {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ (a b : ℕ), 0 < a ∧ a < b ∧
      ∃ C > 0, ∃ c ≥ 1, ∀ n : ℕ,
        expectedTime (n := n) p (branchingMaxIndepSet a b) ≤
          C * quasiBound c n := by
  -- Pick a rational `a / b ∈ (0, p)` (so `0 < a < b` and `ε = p - a / b > 0`).
  obtain ⟨q, hq0, hqp⟩ := exists_rat_btwn hp0
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq0
  have hq_lt1 : (q : ℝ) < 1 := lt_trans hqp hp1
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
      rw [ha_cast]
      exact_mod_cast Rat.num_pos.mpr hq_pos
    exact_mod_cast this
  have hab : a < b := by
    have : (a : ℝ) < (b : ℝ) := by
      have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
      have h1 : (a : ℝ) / (b : ℝ) < 1 := hq_eq.symm ▸ hq_lt1
      exact (div_lt_one hbR).mp h1
    exact_mod_cast this
  set ε : ℝ := (p : ℝ) - (a : ℝ) / (b : ℝ)
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hα0 : 0 < 1 - (a : ℝ) / (b : ℝ) := by
    have : (a : ℝ) / (b : ℝ) < 1 := hq_eq.symm ▸ hq_lt1
    linarith
  have hα1 : 1 - (a : ℝ) / (b : ℝ) < 1 := by
    have : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by positivity
    linarith
  obtain ⟨c_rec, hc_rec1, m₀, hm₀256, hrec⟩ := quasiBound_recurrence hα0 hα1
  set μ : ℝ := ε ^ 2 / (4 * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hμ_pos : 0 < μ := by positivity
  set N_conc : ℕ := max 2 (Nat.ceil (2 * (p : ℝ) / ε))
  -- Absorbing `O(log₂ n)` into `2 ^ (c * (log₂ n)^2)`:
  -- `K(m_star) ≤ 8 * 4 ^ (max m₀ (N_conc + ⌈(3 + log₂(max n 2)) / μ⌉))`
  -- `= C₀ * 2 ^ (2 * log₂(max n 2) / μ) ≤ C₀ * 2 ^ ((2 / μ) * (log₂(max n 2))^2)`.
  set c : ℝ := c_rec + 2 / μ
  have hc1 : 1 ≤ c := by linarith [show 0 < 2 / μ by positivity]
  set M_base : ℕ := max m₀ (N_conc + Nat.ceil (3 / μ) + 2)
  set C : ℝ := 96 * (4 : ℝ) ^ M_base
  have hC_pos : 0 < C := by positivity
  refine ⟨a, b, ha_pos, hab, C, hC_pos, c, hc1, ?_⟩
  intro n
  classical
  -- Use the factorized bound `time ≤ 8 * 4^(max m₀ (maxBadSize a b G)) * quasiBound c_rec n`.
  have hfac : ∀ G : SimpleGraph (Fin n),
      ((@branchingMaxIndepSet n a b G (Classical.decRel G.Adj)).time : ℝ) ≤
        (8 * (4 : ℝ) ^ (max m₀ (maxBadSize a b G))) * quasiBound c_rec n := by
    intro G
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    have h := time_branchingMISAux_le_factor hb_pos G hc_rec1 hrec hnd
    simpa only [branchingMaxIndepSet, List.length_finRange] using h
  -- Split `maxBadSize a b G` at threshold `m_star = M_base + ⌈log₂(max n 2) / μ⌉`.
  set L : ℝ := Real.logb 2 (max (n : ℝ) 2)
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    have h2 : (2 : ℝ) ≤ max (n : ℝ) 2 := le_max_right _ _
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    simpa using this
  set m_star : ℕ := M_base + Nat.ceil (L / μ)
  -- For any `M > m_star` with `M ≤ n`, bound `P(maxBadSize = M) ≤ n^M * 2^(-μ M^2)`.
  have hprob_bad : ∀ M : ℕ, m_star < M → M ≤ n →
      ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure
        {G : SimpleGraph (Fin n) | maxBadSize a b G = M}).toReal ≤
        (2 : ℝ) ^ (M * L - μ * (M : ℝ) ^ 2) := by
    intro M hMgt hMn
    have hM_Nconc : N_conc ≤ M := by
      have h1 : N_conc ≤ M_base := le_trans (by omega) (le_max_right _ _)
      omega
    have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM_Nconc
    have hMp : 2 * (p : ℝ) ≤ ε * (M : ℝ) := by
      have hceil : Nat.ceil (2 * (p : ℝ) / ε) ≤ M := le_trans (le_max_right _ _) hM_Nconc
      have h1 : 2 * (p : ℝ) / ε ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
      linarith [(div_le_iff₀ hε0).mp h1]
    -- If `maxBadSize a b G = M > 0`, there exists a bad subset `S` of size `M`.
    have hsubset :
        {G : SimpleGraph (Fin n) | maxBadSize a b G = M} ⊆
          ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard M,
            {G : SimpleGraph (Fin n) | IsBadSubset a b G S} := by
      intro G hG
      change maxBadSize a b G = M at hG
      have hMpos : 0 < M := by omega
      have hnonempty : (Finset.univ.filter fun S : Finset (Fin n) ↦
          @decide (IsBadSubset a b G S) (Classical.propDecidable _)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : maxBadSize a b G = 0 := by
          unfold maxBadSize
          rw [hempty, Finset.sup_empty]
          rfl
        omega
      obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_sup _ hnonempty Finset.card
      have hSeq : S.card = M := by
        rw [← hG]
        exact hScard.symm
      rw [Finset.mem_filter] at hSmem
      have hSbad : IsBadSubset a b G S := of_decide_eq_true hSmem.2
      exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSeq⟩) hSbad
    have hbad_eq : ∀ S : Finset (Fin n), S.card = M →
        {G : SimpleGraph (Fin n) | IsBadSubset a b G S} =
          {G : SimpleGraph (Fin n) |
            ∀ v ∈ S, ((S.filter fun w ↦
              @decide (G.Adj v w) (Classical.propDecidable _)).card : ℝ) <
                ((p : ℝ) - ε) * (M : ℝ)} := by
      intro S hSc
      ext G
      simp only [Set.mem_ofPred_eq, IsBadSubset, hSc]
      have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
      have hpe : (p : ℝ) - ε = (a : ℝ) / (b : ℝ) := by dsimp only [ε]; ring
      rw [hpe]
      constructor <;> intro h v hv
      · have hlt : (b : ℝ) * ((S.filter fun w ↦
            @decide (G.Adj v w) (Classical.propDecidable _)).card : ℝ) < (a : ℝ) * (M : ℝ) := by
          exact_mod_cast h v hv
        rw [div_mul_eq_mul_div, lt_div_iff₀ hbR]
        linarith
      · have hlt := h v hv
        rw [div_mul_eq_mul_div, lt_div_iff₀ hbR] at hlt
        have hlt' : (b : ℝ) * ((S.filter fun w ↦
            @decide (G.Adj v w) (Classical.propDecidable _)).card : ℝ) < (a : ℝ) * (M : ℝ) := by
          linarith
        exact_mod_cast hlt'
    have hunion : ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure
        {G : SimpleGraph (Fin n) | maxBadSize a b G = M}).toReal ≤
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard M,
          ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure
            {G : SimpleGraph (Fin n) | IsBadSubset a b G S}).toReal := by
      have h1 := MeasureTheory.measure_mono
        (μ := (SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure) hsubset
      have h2 := MeasureTheory.measure_biUnion_finset_le
        (μ := (SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure)
        ((Finset.univ : Finset (Fin n)).powersetCard M)
        (fun S ↦ {G : SimpleGraph (Fin n) | IsBadSubset a b G S})
      have h3 := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _) (h1.trans h2)
      rwa [ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top _ _)] at h3
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard M,
        ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure
          {G : SimpleGraph (Fin n) | IsBadSubset a b G S}).toReal ≤
          (2 : ℝ) ^ (-(μ * (M : ℝ) ^ 2)) := by
      intro S hS
      have hSc : S.card = M := (Finset.mem_powersetCard.mp hS).2
      rw [hbad_eq S hSc]
      exact prob_induce_no_high_deg_le hε0 S hSc hM2 hMp
    have hcard_pow : ((Finset.univ : Finset (Fin n)).powersetCard M).card = n.choose M := by
      simp
    have hchoose_le : (n.choose M : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * L) := by
      have hnat : n.choose M ≤ n ^ M := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose n M
        have h2 := Nat.descFactorial_le_pow n M
        have h3 := Nat.factorial_pos M
        nlinarith
      have h1 : (n.choose M : ℝ) ≤ (n : ℝ) ^ M := by exact_mod_cast hnat
      have h2 : (n : ℝ) ≤ max (n : ℝ) 2 := le_max_left _ _
      have h3 : (n : ℝ) ^ M ≤ (max (n : ℝ) 2) ^ M := pow_le_pow_left₀ (Nat.cast_nonneg n) h2 M
      have h4 : (max (n : ℝ) 2) ^ M = (2 : ℝ) ^ ((M : ℝ) * L) := by
        dsimp only [L]
        have hpos : (0 : ℝ) < max (n : ℝ) 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
        rw [mul_comm (M : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast]
      exact (h1.trans h3).trans_eq h4
    calc
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard M,
            ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure
              {G : SimpleGraph (Fin n) | IsBadSubset a b G S}).toReal := hunion
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard M,
            (2 : ℝ) ^ (-(μ * (M : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (n.choose M : ℝ) * (2 : ℝ) ^ (-(μ * (M : ℝ) ^ 2)) := by
          rw [Finset.sum_const, hcard_pow, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ((M : ℝ) * L) * (2 : ℝ) ^ (-(μ * (M : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hchoose_le (by positivity)
      _ = (2 : ℝ) ^ ((M : ℝ) * L - μ * (M : ℝ) ^ 2) := by
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
  -- Bound the expectation of `8 * 4 ^ (max m₀ (maxBadSize a b G))` by `24 * 4 ^ m_star`.
  have hmax_le_n : ∀ G : SimpleGraph (Fin n), maxBadSize a b G ≤ n := by
    intro G
    unfold maxBadSize
    refine Finset.sup_le fun S _ ↦ ?_
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hexp_K :
      (∑ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool,
        (edgePMF (Fin n) p ω).toReal *
          (8 * (4 : ℝ) ^ (max m₀ (maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω))))) ≤
        24 * (4 : ℝ) ^ m_star := by
    have hsplit_pt : ∀ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool,
        8 * (4 : ℝ) ^ (max m₀ (maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω))) ≤
          8 * (4 : ℝ) ^ m_star +
            ∑ M ∈ Finset.range (n + 1),
              if m_star < M ∧ maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω) = M then
                8 * (4 : ℝ) ^ M
              else 0 := by
      intro ω
      set M₀ := maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω)
      by_cases hle : M₀ ≤ m_star
      · have hm0_le : m₀ ≤ m_star := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
        have h4 : (4 : ℝ) ^ (max m₀ M₀) ≤ (4 : ℝ) ^ m_star :=
          pow_le_pow_right₀ (by norm_num) (max_le hm0_le hle)
        have hsum_nonneg : 0 ≤ ∑ M ∈ Finset.range (n + 1),
            if m_star < M ∧ M₀ = M then 8 * (4 : ℝ) ^ M else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        linarith
      · push Not at hle
        have hM₀_mem : M₀ ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax_le_n _))
        have hm0_le : m₀ ≤ M₀ := by
          have : m₀ ≤ m_star := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
          omega
        have hmax_eq : max m₀ M₀ = M₀ := max_eq_right hm0_le
        have hge : 8 * (4 : ℝ) ^ M₀ ≤ ∑ M ∈ Finset.range (n + 1),
            if m_star < M ∧ M₀ = M then 8 * (4 : ℝ) ^ M else 0 := by
          have hsingle := Finset.single_le_sum (f := fun M ↦
              if m_star < M ∧ M₀ = M then 8 * (4 : ℝ) ^ M else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) hM₀_mem
          simpa [hle] using hsingle
        rw [hmax_eq]
        have hpos : (0 : ℝ) ≤ 8 * (4 : ℝ) ^ m_star := by positivity
        linarith
    have hsum1 :
        (∑ ω, (edgePMF (Fin n) p ω).toReal *
          (8 * (4 : ℝ) ^ (max m₀ (maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω))))) ≤
          8 * (4 : ℝ) ^ m_star +
            ∑ M ∈ Finset.range (n + 1),
              if m_star < M then
                8 * (4 : ℝ) ^ M *
                  ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure
                    {G : SimpleGraph (Fin n) | maxBadSize a b G = M}).toReal
              else 0 := by
      calc
        _ ≤ ∑ ω, (edgePMF (Fin n) p ω).toReal *
              (8 * (4 : ℝ) ^ m_star +
                ∑ M ∈ Finset.range (n + 1),
                  if m_star < M ∧
                      maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω) = M then
                    8 * (4 : ℝ) ^ M
                  else 0) :=
            Finset.sum_le_sum fun ω _ ↦
              mul_le_mul_of_nonneg_left (hsplit_pt ω) ENNReal.toReal_nonneg
        _ = (∑ ω, (edgePMF (Fin n) p ω).toReal) * (8 * (4 : ℝ) ^ m_star) +
              ∑ M ∈ Finset.range (n + 1),
                ∑ ω, (edgePMF (Fin n) p ω).toReal *
                  (if m_star < M ∧
                      maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω) = M then
                    8 * (4 : ℝ) ^ M else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
        _ = 8 * (4 : ℝ) ^ m_star +
              ∑ M ∈ Finset.range (n + 1),
                if m_star < M then
                  8 * (4 : ℝ) ^ M *
                    ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure
                      {G : SimpleGraph (Fin n) | maxBadSize a b G = M}).toReal
                else 0 := by
            rw [sum_toReal, one_mul]
            congr 1
            refine Finset.sum_congr rfl fun M _ ↦ ?_
            by_cases hM : m_star < M
            · rw [ite_eq_left hM, erdosRenyiPMF_toOuterMeasure, toOuterMeasure_apply_toReal,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              by_cases heq : maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω) = M
              · simp [hM, heq, mul_comm]
              · simp [hM, heq]
            · rw [ite_eq_right hM]
              exact Finset.sum_eq_zero fun ω _ ↦ by simp [hM]
    -- Bound each tail term `M > m_star` by `8 * 2 ^ (-M)`.
    have htail : ∀ M ∈ Finset.range (n + 1),
        (if m_star < M then
          8 * (4 : ℝ) ^ M *
            ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure
              {G : SimpleGraph (Fin n) | maxBadSize a b G = M}).toReal
        else 0) ≤ 8 * (2 : ℝ) ^ (-(M : ℝ)) := by
      intro M hMmem
      by_cases hM : m_star < M
      · rw [ite_eq_left hM]
        have hMn : M ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hMmem)
        have hpr := hprob_bad M hM hMn
        have h4M : (4 : ℝ) ^ M = (2 : ℝ) ^ (2 * (M : ℝ)) := by
          calc
            (4 : ℝ) ^ M = ((2 : ℝ) ^ (2 : ℝ)) ^ (M : ℝ) := by
              rw [Real.rpow_natCast]; norm_num
            _ = (2 : ℝ) ^ (2 * (M : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
        -- Since `M > m_star ≥ ⌈3 / μ⌉ + ⌈L / μ⌉`, we have `μ * M ≥ 3 + L`,
        -- so `2 * M + M * L - μ * M^2 ≤ -M`.
        have hμM : 3 + L ≤ μ * (M : ℝ) := by
          have h3 : 3 / μ ≤ (Nat.ceil (3 / μ) : ℝ) := Nat.le_ceil _
          have hL' : L / μ ≤ (Nat.ceil (L / μ) : ℝ) := Nat.le_ceil _
          have hsum_nat : Nat.ceil (3 / μ) + Nat.ceil (L / μ) ≤ M := by
            have h1 : Nat.ceil (3 / μ) ≤ M_base := by
              have : N_conc + Nat.ceil (3 / μ) + 2 ≤ M_base := le_max_right _ _
              omega
            omega
          have hsumR : (3 / μ) + (L / μ) ≤ (M : ℝ) := by
            have : ((Nat.ceil (3 / μ) + Nat.ceil (L / μ) : ℕ) : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast hsum_nat
            push_cast at this
            linarith
          have hdiv : (3 + L) / μ ≤ (M : ℝ) := by linarith [add_div 3 L μ]
          linarith [(div_le_iff₀ hμ_pos).mp hdiv]
        have hexp : 2 * (M : ℝ) + ((M : ℝ) * L - μ * (M : ℝ) ^ 2) ≤ -(M : ℝ) := by
          have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          nlinarith
        calc
          8 * (4 : ℝ) ^ M *
              ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure _).toReal
              ≤ 8 * (4 : ℝ) ^ M * (2 : ℝ) ^ ((M : ℝ) * L - μ * (M : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hpr (by positivity)
          _ = 8 * (2 : ℝ) ^ (2 * (M : ℝ) + ((M : ℝ) * L - μ * (M : ℝ) ^ 2)) := by
              rw [h4M, mul_assoc, ← Real.rpow_add (by norm_num)]
          _ ≤ 8 * (2 : ℝ) ^ (-(M : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by norm_num)
      · rw [ite_eq_right hM]
        positivity
    have hsum_tail :
        (∑ M ∈ Finset.range (n + 1),
          if m_star < M then
            8 * (4 : ℝ) ^ M *
              ((SimpleGraph.erdosRenyiPMF (Fin n) p).toOuterMeasure
                {G : SimpleGraph (Fin n) | maxBadSize a b G = M}).toReal
          else 0) ≤ 16 := by
      calc
        _ ≤ ∑ M ∈ Finset.range (n + 1), 8 * (2 : ℝ) ^ (-(M : ℝ)) := Finset.sum_le_sum htail
        _ = 8 * ∑ M ∈ Finset.range (n + 1), (2 : ℝ) ^ (-(M : ℝ)) := (Finset.mul_sum ..).symm
        _ ≤ 8 * 2 := mul_le_mul_of_nonneg_left (sum_two_pow_neg_le_two (n + 1)) (by norm_num)
        _ = 16 := by norm_num
    have h4ms : (1 : ℝ) ≤ (4 : ℝ) ^ m_star := one_le_pow₀ (by norm_num)
    linarith
  -- Combine `hexp_K` with `quasiBound c_rec n` and fold `4 ^ ⌈L / μ⌉` into `quasiBound c n`.
  have h4ceil : (4 : ℝ) ^ (Nat.ceil (L / μ)) ≤ 4 * (2 : ℝ) ^ ((2 / μ) * L ^ 2) := by
    have hceil_lt : (Nat.ceil (L / μ) : ℝ) ≤ L / μ + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hpow_eq : (4 : ℝ) ^ (Nat.ceil (L / μ)) =
        (2 : ℝ) ^ (2 * (Nat.ceil (L / μ) : ℝ)) := by
      calc
        (4 : ℝ) ^ (Nat.ceil (L / μ)) = ((2 : ℝ) ^ (2 : ℝ)) ^ (Nat.ceil (L / μ) : ℝ) := by
          rw [Real.rpow_natCast]; norm_num
        _ = (2 : ℝ) ^ (2 * (Nat.ceil (L / μ) : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
    rw [hpow_eq]
    have hLsq : L ≤ L ^ 2 := by nlinarith
    have hexp : 2 * (Nat.ceil (L / μ) : ℝ) ≤ 2 + (2 / μ) * L ^ 2 := by
      have : 2 * (L / μ) ≤ (2 / μ) * L ^ 2 := by
        have hpos : 0 ≤ 2 / μ := by positivity
        nlinarith [show 2 * (L / μ) = (2 / μ) * L by ring]
      linarith
    calc
      (2 : ℝ) ^ (2 * (Nat.ceil (L / μ) : ℝ)) ≤ (2 : ℝ) ^ (2 + (2 / μ) * L ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 4 * (2 : ℝ) ^ ((2 / μ) * L ^ 2) := by
        rw [Real.rpow_add (by norm_num)]
        norm_num
  have hC_bound : 24 * (4 : ℝ) ^ m_star * quasiBound c_rec n ≤ C * quasiBound c n := by
    have hsplit4 : (4 : ℝ) ^ m_star = (4 : ℝ) ^ M_base * (4 : ℝ) ^ (Nat.ceil (L / μ)) := by
      dsimp only [m_star]
      exact pow_add 4 M_base _
    have hq_eq' : (2 : ℝ) ^ ((2 / μ) * L ^ 2) * quasiBound c_rec n = quasiBound c n := by
      unfold quasiBound
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      dsimp only [c, L]
      ring
    have hq_nonneg : 0 ≤ quasiBound c_rec n := by unfold quasiBound; positivity
    calc
      24 * (4 : ℝ) ^ m_star * quasiBound c_rec n
          = (24 * (4 : ℝ) ^ M_base) * (4 : ℝ) ^ (Nat.ceil (L / μ)) * quasiBound c_rec n := by
            rw [hsplit4]; ring
      _ ≤ (24 * (4 : ℝ) ^ M_base) * (4 * (2 : ℝ) ^ ((2 / μ) * L ^ 2)) * quasiBound c_rec n := by
            gcongr
      _ = C * ((2 : ℝ) ^ ((2 / μ) * L ^ 2) * quasiBound c_rec n) := by dsimp only [C]; ring
      _ = C * quasiBound c n := by rw [hq_eq']
  have hq_nonneg : 0 ≤ quasiBound c_rec n := by unfold quasiBound; positivity
  calc
    expectedTime (n := n) p (branchingMaxIndepSet a b)
        = expectedNat p (fun G ↦ (@branchingMaxIndepSet n a b G
            (Classical.decRel G.Adj)).time) := expectedTime_eq_expectedNat _ _
    _ ≤ ∑ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool,
            (edgePMF (Fin n) p ω).toReal *
              ((8 * (4 : ℝ) ^ (max m₀ (maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω)))) *
                quasiBound c_rec n) :=
          expectedNat_le_sum_real p _ _ hfac
    _ = (∑ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool,
            (edgePMF (Fin n) p ω).toReal *
              (8 * (4 : ℝ) ^ (max m₀ (maxBadSize a b (SimpleGraph.edgeBoolEquiv (Fin n) ω))))) *
          quasiBound c_rec n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ ↦ by ring
    _ ≤ (24 * (4 : ℝ) ^ m_star) * quasiBound c_rec n :=
          mul_le_mul_of_nonneg_right hexp_K hq_nonneg
    _ ≤ C * quasiBound c n := hC_bound

/-- **Theorem 2.1** (`main.tex:217-326`): Given a constant $p \in (0, 1)$, there
exists a computable `TimeM ℕ` algorithm (`branchingMaxIndepSet a b`) that computes a maximum
independent set in every graph $G$ on $\mathrm{Fin}\, n$ vertices and runs in expected time
$2^{O(\log_2^2 n)}$ on $G(\mathrm{Fin}\, n, p)$, i.e., there exists $c > 0$ depending only on $p$
such that for all $n \ge 2$, the expected computation time is at most $2^{c \log_2^2 n}$. -/
theorem theorem_2_1 {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ (a b : ℕ), 0 < a ∧ a < b ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsMaximumIndepSet (branchingMaxIndepSet a b G).ret) ∧
      ∃ c > 0, ∀ n : ℕ, 2 ≤ n →
        expectedTime (n := n) p (branchingMaxIndepSet a b) ≤
          (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ)) ^ 2) := by
  obtain ⟨a, b, ha, hab, C, hC, c₀, hc₀, hbound⟩ := expectedTime_branchingMaxIndepSet_le hp0 hp1
  set c : ℝ := c₀ + max 0 (Real.logb 2 C)
  have hc_pos : 0 < c := by linarith [le_max_left (0 : ℝ) (Real.logb 2 C)]
  refine ⟨a, b, ha, hab, fun _ G _ ↦ branchingMaxIndepSet_correct a b G, c, hc_pos, ?_⟩
  intro n hn2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hmax : max (n : ℝ) 2 = (n : ℝ) := max_eq_left hnR
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hnR
    simpa using this
  have hlogsq : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
  have hC_le : C ≤ (2 : ℝ) ^ (max 0 (Real.logb 2 C)) := by
    calc
      C = (2 : ℝ) ^ (Real.logb 2 C) := (Real.rpow_logb (by norm_num) (by norm_num) hC).symm
      _ ≤ (2 : ℝ) ^ (max 0 (Real.logb 2 C)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
  calc
    expectedTime (n := n) p (branchingMaxIndepSet a b)
        ≤ C * quasiBound c₀ n := hbound n
    _ = C * (2 : ℝ) ^ (c₀ * (Real.logb 2 (n : ℝ)) ^ 2) := by unfold quasiBound; rw [hmax]
    _ ≤ (2 : ℝ) ^ (max 0 (Real.logb 2 C)) * (2 : ℝ) ^ (c₀ * (Real.logb 2 (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = (2 : ℝ) ^ (max 0 (Real.logb 2 C) + c₀ * (Real.logb 2 (n : ℝ)) ^ 2) :=
        (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ)) ^ 2) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hpos : 0 ≤ max 0 (Real.logb 2 C) := le_max_left _ _
        dsimp only [c]
        nlinarith

end Papers.arxiv_1308_1556
