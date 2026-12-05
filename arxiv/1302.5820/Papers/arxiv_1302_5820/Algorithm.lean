module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songjian Lu, Xinghua Lu, "An exact
   algorithm with the time complexity of $O^*(1.299^m)$ for the weighed mutually exclusive set
   cover problem", arXiv:1302.5820, https://arxiv.org/abs/1302.5820. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1302_5820.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Algorithm-1 (`WMES-Cover`), Exactness, and Pseudocode Repairs (Section 3)

Formalizes Algorithm-1 (`WMES-Cover`, Figure 2, `main.tex:275-346`) of Lu and Lu
(`arXiv:1302.5820`), proves its exactness (soundness and minimum-weight optimality) for arbitrary
valid tie-breaking choices and nonnegative real weights `w : Finset α → ℝ≥0`, and records
compiling counterexamples documenting two literal pseudocode repairs:

1. **Step 4 (`main.tex:292-294`)**: When $d = \mathrm{degree}(x) = 1$ with
   $\mathrm{neighbor}(x) = \{S\}$, the literal pseudocode recurses on
   $(X \setminus \{x\}, \mathcal{F} \setminus \mathrm{neighbor}(x))$ rather than
   $(X \setminus S, \mathcal{F} \setminus \bigcup_{u \in S} \mathrm{neighbor}(u))$, which fails
   when $|S| \ge 2$ (`literal_step4_fails_noSolution`, `literal_step4_fails_overlap`).
2. **Step 6.3.2.2 (`main.tex:319-321`)**: When $d > 2$, $\mathrm{degree}_{\mathrm{out}}(y) = 1$
   with $\mathrm{neighbor}_{\mathrm{out}}(y) = \{W'\}$, and
   $W \in \mathrm{neighbor}(x) \setminus \mathrm{neighbor}(y)$, the literal pseudocode includes
   $\{W', W\}$ unconditionally without checking $W \cap W' = \emptyset$, which produces an
   overlapping cover on `step6322Counterexample` regardless of tie-breaking
   (`literal_step6322_fails_all_choices`). Checking `Disjoint W W'` repairs correctness while
   preserving all search-tree leaf bounds.

## Main definitions

* `Papers.arxiv_1302_5820.SearchTree`: explicit search tree produced by Algorithm-1, with
  `leaves`, `nodes`, `depth`, `MaxBranchDegLe`, and `bestCover`.
* `Papers.arxiv_1302_5820.IsAlg1Tree`: inductive relation capturing all valid executions of
  (repaired) Algorithm-1 under arbitrary tie-breaking choices.

## Main results

* `Papers.arxiv_1302_5820.exists_isAlg1Tree`: every well-formed instance `(X, F)` admits a
  terminating Algorithm-1 search tree.
* `Papers.arxiv_1302_5820.isAlg1Tree_correct`: every Algorithm-1 search tree computes a
  minimum-weight mutually exclusive set cover iff one exists.
* `Papers.arxiv_1302_5820.literal_step4_fails_noSolution`,
  `Papers.arxiv_1302_5820.literal_step4_fails_overlap`,
  `Papers.arxiv_1302_5820.literal_step6322_fails_all_choices`: compiling counterexamples to the
  two literal pseudocode steps, paired with `repaired_step6322Counterexample_exact`.
-/

public section

namespace Papers.arxiv_1302_5820

open scoped NNReal

/-! ### Explicit Search Trees of Algorithm-1 -/

/-- Explicit search tree explored by Algorithm-1 (`WMES-Cover`, Figure 2, `main.tex:275-346`). -/
inductive SearchTree (α : Type*)
  /-- Step 1: ground set `X = ∅`, recording a complete cover leaf. -/
  | emptyGround : SearchTree α
  /-- Step 3 (`d = 0`), Step 5.1.2, or pruned overlapping branch in Step 6.3.2.2:
  infeasible leaf. -/
  | noSolution : SearchTree α
  /-- Non-branching reduction (Step 4 or Step 5.1.1) including `chosen` and recursing once. -/
  | unary (chosen : Finset (Finset α)) (child : SearchTree α) : SearchTree α
  /-- A `branchDeg`-branch (Step 6 or Step 6.3) splitting into two recursive subtrees. -/
  | branch (branchDeg : ℕ) (chosen₁ : Finset (Finset α)) (left : SearchTree α)
      (chosen₂ : Finset (Finset α)) (right : SearchTree α) : SearchTree α

namespace SearchTree

variable {α : Type*}

/-- Number of leaves in a search tree. -/
@[expose] def leaves : SearchTree α → ℕ
  | .emptyGround => 1
  | .noSolution => 1
  | .unary _ child => child.leaves
  | .branch _ _ left _ right => left.leaves + right.leaves

/-- Total number of nodes in a search tree. -/
@[expose] def nodes : SearchTree α → ℕ
  | .emptyGround => 1
  | .noSolution => 1
  | .unary _ child => 1 + child.nodes
  | .branch _ _ left _ right => 1 + left.nodes + right.nodes

/-- Maximum recursion depth (number of edges on a longest root-to-leaf path). -/
@[expose] def depth : SearchTree α → ℕ
  | .emptyGround => 0
  | .noSolution => 0
  | .unary _ child => 1 + child.depth
  | .branch _ _ left _ right => 1 + max left.depth right.depth

/-- Every branching node in the search tree is a `d`-branch with `d ≤ k`. -/
@[expose] def MaxBranchDegLe (k : ℕ) : SearchTree α → Prop
  | .emptyGround => True
  | .noSolution => True
  | .unary _ child => child.MaxBranchDegLe k
  | .branch d _ left _ right => d ≤ k ∧ left.MaxBranchDegLe k ∧ right.MaxBranchDegLe k

@[simp] theorem leaves_emptyGround : (emptyGround : SearchTree α).leaves = 1 := rfl
@[simp] theorem leaves_noSolution : (noSolution : SearchTree α).leaves = 1 := rfl
@[simp] theorem leaves_unary (c : Finset (Finset α)) (t : SearchTree α) :
    (unary c t).leaves = t.leaves := rfl
@[simp] theorem leaves_branch (d : ℕ) (c₁ : Finset (Finset α)) (l : SearchTree α)
    (c₂ : Finset (Finset α)) (r : SearchTree α) :
    (branch d c₁ l c₂ r).leaves = l.leaves + r.leaves := rfl

@[simp] theorem nodes_emptyGround : (emptyGround : SearchTree α).nodes = 1 := rfl
@[simp] theorem nodes_noSolution : (noSolution : SearchTree α).nodes = 1 := rfl
@[simp] theorem nodes_unary (c : Finset (Finset α)) (t : SearchTree α) :
    (unary c t).nodes = 1 + t.nodes := rfl
@[simp] theorem nodes_branch (d : ℕ) (c₁ : Finset (Finset α)) (l : SearchTree α)
    (c₂ : Finset (Finset α)) (r : SearchTree α) :
    (branch d c₁ l c₂ r).nodes = 1 + l.nodes + r.nodes := rfl

@[simp] theorem depth_emptyGround : (emptyGround : SearchTree α).depth = 0 := rfl
@[simp] theorem depth_noSolution : (noSolution : SearchTree α).depth = 0 := rfl
@[simp] theorem depth_unary (c : Finset (Finset α)) (t : SearchTree α) :
    (unary c t).depth = 1 + t.depth := rfl
@[simp] theorem depth_branch (d : ℕ) (c₁ : Finset (Finset α)) (l : SearchTree α)
    (c₂ : Finset (Finset α)) (r : SearchTree α) :
    (branch d c₁ l c₂ r).depth = 1 + max l.depth r.depth := rfl

@[simp] theorem maxBranchDegLe_emptyGround (k : ℕ) :
    (emptyGround : SearchTree α).MaxBranchDegLe k := trivial
@[simp] theorem maxBranchDegLe_noSolution (k : ℕ) :
    (noSolution : SearchTree α).MaxBranchDegLe k := trivial
@[simp] theorem maxBranchDegLe_unary (k : ℕ) (c : Finset (Finset α)) (t : SearchTree α) :
    (unary c t).MaxBranchDegLe k ↔ t.MaxBranchDegLe k := Iff.rfl
theorem maxBranchDegLe_branch (k d : ℕ) (c₁ : Finset (Finset α)) (l : SearchTree α)
    (c₂ : Finset (Finset α)) (r : SearchTree α) :
    (branch d c₁ l c₂ r).MaxBranchDegLe k ↔
      d ≤ k ∧ l.MaxBranchDegLe k ∧ r.MaxBranchDegLe k := Iff.rfl

theorem one_le_leaves (t : SearchTree α) : 1 ≤ t.leaves := by
  induction t with
  | emptyGround => exact le_rfl
  | noSolution => exact le_rfl
  | unary _ _ ih => exact ih
  | branch _ _ _ _ _ ih₁ ih₂ => simp only [leaves]; omega

theorem leaves_le_nodes (t : SearchTree α) : t.leaves ≤ t.nodes := by
  induction t with
  | emptyGround => exact le_rfl
  | noSolution => exact le_rfl
  | unary _ _ ih => simp only [leaves, nodes]; omega
  | branch _ _ _ _ _ ih₁ ih₂ => simp only [leaves, nodes]; omega

theorem maxBranchDegLe_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {t : SearchTree α}
    (ht : t.MaxBranchDegLe k₁) : t.MaxBranchDegLe k₂ := by
  induction t with
  | emptyGround => trivial
  | noSolution => trivial
  | unary _ _ ih => exact ih ht
  | branch _ _ _ _ _ ih₁ ih₂ => exact ⟨ht.1.trans hk, ih₁ ht.2.1, ih₂ ht.2.2⟩

/-- Choose the minimum-weight cover among two optional covers (Step 1.1 comparison). -/
@[expose] noncomputable def minOptionCover (w : Finset α → ℝ≥0) :
    Option (Finset (Finset α)) → Option (Finset (Finset α)) → Option (Finset (Finset α))
  | none, b => b
  | some C₁, none => some C₁
  | some C₁, some C₂ => if coverWeight w C₁ ≤ coverWeight w C₂ then some C₁ else some C₂

/-- Minimum-weight cover found by traversing the search tree (modeling `Solution_final`). -/
@[expose] noncomputable def bestCover [DecidableEq α] (w : Finset α → ℝ≥0) :
    SearchTree α → Option (Finset (Finset α))
  | .emptyGround => some ∅
  | .noSolution => none
  | .unary chosen child => (child.bestCover w).map (chosen ∪ ·)
  | .branch _ chosen₁ left chosen₂ right =>
      minOptionCover w ((left.bestCover w).map (chosen₁ ∪ ·))
        ((right.bestCover w).map (chosen₂ ∪ ·))

@[simp] theorem minOptionCover_none_left (w : Finset α → ℝ≥0)
    (b : Option (Finset (Finset α))) : minOptionCover w none b = b := rfl
@[simp] theorem minOptionCover_none_right (w : Finset α → ℝ≥0)
    (C₁ : Finset (Finset α)) : minOptionCover w (some C₁) none = some C₁ := rfl
theorem minOptionCover_some_some (w : Finset α → ℝ≥0)
    (C₁ C₂ : Finset (Finset α)) :
    minOptionCover w (some C₁) (some C₂) =
      if coverWeight w C₁ ≤ coverWeight w C₂ then some C₁ else some C₂ := rfl

@[simp] theorem bestCover_emptyGround [DecidableEq α] (w : Finset α → ℝ≥0) :
    (emptyGround : SearchTree α).bestCover w = some ∅ := rfl
@[simp] theorem bestCover_noSolution [DecidableEq α] (w : Finset α → ℝ≥0) :
    (noSolution : SearchTree α).bestCover w = none := rfl
@[simp] theorem bestCover_unary [DecidableEq α] (w : Finset α → ℝ≥0)
    (c : Finset (Finset α)) (t : SearchTree α) :
    (unary c t).bestCover w = (t.bestCover w).map (c ∪ ·) := rfl
@[simp] theorem bestCover_branch [DecidableEq α] (w : Finset α → ℝ≥0) (d : ℕ)
    (c₁ : Finset (Finset α)) (l : SearchTree α) (c₂ : Finset (Finset α)) (r : SearchTree α) :
    (branch d c₁ l c₂ r).bestCover w =
      minOptionCover w ((l.bestCover w).map (c₁ ∪ ·)) ((r.bestCover w).map (c₂ ∪ ·)) := rfl

end SearchTree

/-! ### Valid Algorithm-1 Executions (`IsAlg1Tree`) -/

section Alg1Relation

variable {α : Type*} [DecidableEq α]

/-- Inductive specification of all valid Algorithm-1 (`WMES-Cover`, Figure 2, `main.tex:275-346`)
search trees on `(X, F)`, incorporating the repaired Step 4 (`X \ S`, `removeSetFamily F S`) and
repaired Step 6.3.2.2 (`Disjoint W W'` guard). -/
inductive IsAlg1Tree : Finset α → Finset (Finset α) → SearchTree α → Prop
  /-- Step 1: ground set is empty. -/
  | step1 {F : Finset (Finset α)} : IsAlg1Tree ∅ F .emptyGround
  /-- Step 3: minimum-degree element `x ∈ X` has degree `0`. -/
  | step3 {X : Finset α} {F : Finset (Finset α)} {x : α} :
      x ∈ X → (∀ u ∈ X, degree F x ≤ degree F u) → degree F x = 0 →
      IsAlg1Tree X F .noSolution
  /-- Step 4 (repaired): minimum-degree element `x ∈ X` has `neighbor F x = {S}`; include `S`
  and reduce to `(X \ S, removeSetFamily F S)`. -/
  | step4 {X : Finset α} {F : Finset (Finset α)} {x : α} {S : Finset α} {c : SearchTree α} :
      x ∈ X → (∀ u ∈ X, degree F x ≤ degree F u) → neighbor F x = {S} →
      IsAlg1Tree (X \ S) (removeSetFamily F S) c →
      IsAlg1Tree X F (.unary {S} c)
  /-- Step 5.1.1: `degree F x ≥ 2`, `degreeOut F x y = 0` for all `y ∈ partner F x`, and
  `S ∈ neighbor F x` satisfies `S = partner F x`. -/
  | step5_some {X : Finset α} {F : Finset (Finset α)} {x : α} {S : Finset α} {c : SearchTree α} :
      x ∈ X → (∀ u ∈ X, degree F x ≤ degree F u) → 2 ≤ degree F x →
      (∀ y ∈ partner F x, degreeOut F x y = 0) →
      S ∈ neighbor F x → S = partner F x →
      IsAlg1Tree (X \ S) (F \ neighbor F x) c →
      IsAlg1Tree X F (.unary {S} c)
  /-- Step 5.1.2: `degree F x ≥ 2`, `degreeOut F x y = 0` for all `y ∈ partner F x`, and no
  `S ∈ neighbor F x` equals `partner F x`. -/
  | step5_none {X : Finset α} {F : Finset (Finset α)} {x : α} :
      x ∈ X → (∀ u ∈ X, degree F x ≤ degree F u) → 2 ≤ degree F x →
      (∀ y ∈ partner F x, degreeOut F x y = 0) →
      (∀ S ∈ neighbor F x, S ≠ partner F x) →
      IsAlg1Tree X F .noSolution
  /-- Steps 6.1–6.2: `degree F x = 2`, `neighbor F x = {S₁, S₂}`, and some `y ∈ partner F x` has
  `degreeOut F x y > 0`. -/
  | step6_deg2 {X : Finset α} {F : Finset (Finset α)} {x : α} {S₁ S₂ : Finset α}
      {l r : SearchTree α} :
      x ∈ X → (∀ u ∈ X, degree F x ≤ degree F u) →
      neighbor F x = {S₁, S₂} → S₁ ≠ S₂ →
      (∃ y ∈ partner F x, 0 < degreeOut F x y) →
      IsAlg1Tree (X \ S₁) (removeSetFamily F S₁) l →
      IsAlg1Tree (X \ S₂) (removeSetFamily F S₂) r →
      IsAlg1Tree X F (.branch 2 {S₁} l {S₂} r)
  /-- Steps 6.3.2.2–6.3.2.3 (disjoint case): `d > 2`, `degreeOut F x y = 1` with unique
  `W' ∈ neighborOut F x y`, `W ∈ neighbor F x \ neighbor F y`, and `Disjoint W W'`. -/
  | step6_3_2_disj {X : Finset α} {F : Finset (Finset α)} {x y : α} {W W' : Finset α}
      {l r : SearchTree α} :
      x ∈ X → (∀ u ∈ X, degree F x ≤ degree F u) → 2 < degree F x →
      y ∈ partner F x → neighborOut F x y = {W'} →
      W ∈ neighbor F x \ neighbor F y → Disjoint W W' →
      IsAlg1Tree (X \ (W' ∪ W)) (removeSetFamily F (W' ∪ W)) l →
      IsAlg1Tree X (F \ {W', W}) r →
      IsAlg1Tree X F (.branch (degree F x) {W', W} l ∅ r)
  /-- Steps 6.3.2.2–6.3.2.3 (repaired overlap case): `W` and `W'` intersect, so the branch
  including `W` (which forces `W'`) is infeasible and pruned immediately. -/
  | step6_3_2_overlap {X : Finset α} {F : Finset (Finset α)} {x y : α} {W W' : Finset α}
      {r : SearchTree α} :
      x ∈ X → (∀ u ∈ X, degree F x ≤ degree F u) → 2 < degree F x →
      y ∈ partner F x → neighborOut F x y = {W'} →
      W ∈ neighbor F x \ neighbor F y → ¬ Disjoint W W' →
      IsAlg1Tree X (F \ {W', W}) r →
      IsAlg1Tree X F (.branch (degree F x) ∅ .noSolution ∅ r)
  /-- Steps 6.3.2.4–6.3.2.6: `d > 2`, `degreeOut F x y = 1` with `neighborOut F x y = {W'}`, and
  `neighbor F x ⊆ neighbor F y` (every neighbor of `x` covers `y`), branching on any
  `W ∈ neighbor F x`. -/
  | step6_3_2_all {X : Finset α} {F : Finset (Finset α)} {x y : α} {W W' : Finset α}
      {l r : SearchTree α} :
      x ∈ X → (∀ u ∈ X, degree F x ≤ degree F u) → 2 < degree F x →
      y ∈ partner F x → neighborOut F x y = {W'} →
      neighbor F x \ neighbor F y = ∅ → W ∈ neighbor F x →
      IsAlg1Tree (X \ W) (removeSetFamily F W) l →
      IsAlg1Tree X (F \ {W', W}) r →
      IsAlg1Tree X F (.branch (degree F x) {W} l ∅ r)
  /-- Steps 6.3.3–6.3.6: `d > 2`, some `y₀ ∈ partner F x` has `degreeOut > 0`, no
  `y' ∈ partner F x` has `degreeOut = 1`, `y` maximizes `degreeOut` over `partner F x`, and
  `Z ∈ neighborIn F x y`. -/
  | step6_3_3 {X : Finset α} {F : Finset (Finset α)} {x y : α} {Z : Finset α}
      {l r : SearchTree α} :
      x ∈ X → (∀ u ∈ X, degree F x ≤ degree F u) → 2 < degree F x →
      (∃ y₀ ∈ partner F x, 0 < degreeOut F x y₀) →
      (∀ y' ∈ partner F x, degreeOut F x y' ≠ 1) →
      y ∈ partner F x → (∀ y' ∈ partner F x, degreeOut F x y' ≤ degreeOut F x y) →
      Z ∈ neighborIn F x y →
      IsAlg1Tree (X \ Z) (removeSetFamily F Z) l →
      IsAlg1Tree X (F.erase Z) r →
      IsAlg1Tree X F (.branch (degree F x) {Z} l ∅ r)

/-! ### Existence and Termination of Algorithm-1 Search Trees -/

/-- Every finite instance `(X, F)` admits a terminating Algorithm-1 search tree. -/
theorem exists_isAlg1Tree (X : Finset α) (F : Finset (Finset α)) :
    ∃ t : SearchTree α, IsAlg1Tree X F t := by
  induction hn : F.card using Nat.strong_induction_on generalizing X F with
  | ind k ih =>
    subst hn
    by_cases hX : X = ∅
    · subst hX; exact ⟨.emptyGround, .step1⟩
    · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
      obtain ⟨x, hxX, hmin⟩ := Finset.exists_min_image X (degree F) hXne
      by_cases hd0 : degree F x = 0
      · exact ⟨.noSolution, .step3 hxX hmin hd0⟩
      · by_cases hd1 : degree F x = 1
        · obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hd1
          have hSF : S ∈ F := (mem_neighbor.mp (hS ▸ Finset.mem_singleton_self S)).1
          have hxS : x ∈ S := (mem_neighbor.mp (hS ▸ Finset.mem_singleton_self S)).2
          have hlt : (removeSetFamily F S).card < F.card :=
            card_removeSetFamily_lt_of_mem_nonempty hSF ⟨x, hxS⟩
          obtain ⟨c, hc⟩ := ih _ hlt (X \ S) (removeSetFamily F S) rfl
          exact ⟨.unary {S} c, .step4 hxX hmin hS hc⟩
        · have hd2 : 2 ≤ degree F x := by omega
          by_cases hout0 : ∀ y ∈ partner F x, degreeOut F x y = 0
          · by_cases hexS : ∃ S ∈ neighbor F x, S = partner F x
            · obtain ⟨S, hSN, hSeq⟩ := hexS
              have hlt : (F \ neighbor F x).card < F.card := by
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.sdiff_subset, fun heq => ?_⟩)
                have hSF : S ∈ F := (mem_neighbor.mp hSN).1
                have hmem : S ∈ F \ neighbor F x := heq.symm ▸ hSF
                exact (Finset.mem_sdiff.mp hmem).2 hSN
              obtain ⟨c, hc⟩ := ih _ hlt (X \ S) (F \ neighbor F x) rfl
              exact ⟨.unary {S} c, .step5_some hxX hmin hd2 hout0 hSN hSeq hc⟩
            · push Not at hexS
              exact ⟨.noSolution, .step5_none hxX hmin hd2 hout0 hexS⟩
          · push Not at hout0
            obtain ⟨y₀, hy₀P, hy₀pos⟩ := hout0
            have hy₀gt : 0 < degreeOut F x y₀ := Nat.pos_of_ne_zero hy₀pos
            by_cases hdeq2 : degree F x = 2
            · obtain ⟨S₁, S₂, hne, hpair⟩ := Finset.card_eq_two.mp hdeq2
              have hS₁ : S₁ ∈ neighbor F x := hpair ▸ Finset.mem_insert_self S₁ {S₂}
              have hS₂ : S₂ ∈ neighbor F x :=
                hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂)
              have hlt₁ : (removeSetFamily F S₁).card < F.card :=
                card_removeSetFamily_lt_of_mem_nonempty (mem_neighbor.mp hS₁).1
                  ⟨x, (mem_neighbor.mp hS₁).2⟩
              have hlt₂ : (removeSetFamily F S₂).card < F.card :=
                card_removeSetFamily_lt_of_mem_nonempty (mem_neighbor.mp hS₂).1
                  ⟨x, (mem_neighbor.mp hS₂).2⟩
              obtain ⟨l, hl⟩ := ih _ hlt₁ (X \ S₁) (removeSetFamily F S₁) rfl
              obtain ⟨r, hr⟩ := ih _ hlt₂ (X \ S₂) (removeSetFamily F S₂) rfl
              exact ⟨.branch 2 {S₁} l {S₂} r,
                .step6_deg2 hxX hmin hpair hne ⟨y₀, hy₀P, hy₀gt⟩ hl hr⟩
            · have hdgt2 : 2 < degree F x := by omega
              by_cases hex1 : ∃ y ∈ partner F x, degreeOut F x y = 1
              · obtain ⟨y, hyP, hdy1⟩ := hex1
                obtain ⟨W', hW'⟩ := Finset.card_eq_one.mp hdy1
                have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
                have hW'F : W' ∈ F := (mem_neighborOut.mp hW'out).1
                have hyW' : y ∈ W' := (mem_neighborOut.mp hW'out).2.1
                by_cases hdiff : (neighbor F x \ neighbor F y).Nonempty
                · obtain ⟨W, hWdiff⟩ := hdiff
                  have hWN : W ∈ neighbor F x := (Finset.mem_sdiff.mp hWdiff).1
                  have hWF : W ∈ F := (mem_neighbor.mp hWN).1
                  have hlt_r : (F \ {W', W}).card < F.card := by
                    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                      ⟨Finset.sdiff_subset, fun heq => ?_⟩)
                    have : W' ∈ F \ {W', W} := heq.symm ▸ hW'F
                    exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self W' {W})
                  obtain ⟨r, hr⟩ := ih _ hlt_r X (F \ {W', W}) rfl
                  by_cases hdisj : Disjoint W W'
                  · have hlt_l : (removeSetFamily F (W' ∪ W)).card < F.card := by
                      have hsub : removeSetFamily F (W' ∪ W) ⊆ removeSetFamily F W' := by
                        rw [removeSetFamily_union]; exact removeSetFamily_subset _ _
                      exact (Finset.card_le_card hsub).trans_lt
                        (card_removeSetFamily_lt_of_mem_nonempty hW'F ⟨y, hyW'⟩)
                    obtain ⟨l, hl⟩ := ih _ hlt_l (X \ (W' ∪ W)) (removeSetFamily F (W' ∪ W)) rfl
                    exact ⟨.branch (degree F x) {W', W} l ∅ r,
                      .step6_3_2_disj hxX hmin hdgt2 hyP hW' hWdiff hdisj hl hr⟩
                  · exact ⟨.branch (degree F x) ∅ .noSolution ∅ r,
                      .step6_3_2_overlap hxX hmin hdgt2 hyP hW' hWdiff hdisj hr⟩
                · rw [Finset.not_nonempty_iff_eq_empty] at hdiff
                  have hNxne : (neighbor F x).Nonempty :=
                    Finset.card_pos.mp (by unfold degree at hdgt2; omega)
                  obtain ⟨W, hWN⟩ := hNxne
                  have hWF : W ∈ F := (mem_neighbor.mp hWN).1
                  have hlt_l : (removeSetFamily F W).card < F.card :=
                    card_removeSetFamily_lt_of_mem_nonempty hWF ⟨x, (mem_neighbor.mp hWN).2⟩
                  have hlt_r : (F \ {W', W}).card < F.card := by
                    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                      ⟨Finset.sdiff_subset, fun heq => ?_⟩)
                    have : W' ∈ F \ {W', W} := heq.symm ▸ hW'F
                    exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self W' {W})
                  obtain ⟨l, hl⟩ := ih _ hlt_l (X \ W) (removeSetFamily F W) rfl
                  obtain ⟨r, hr⟩ := ih _ hlt_r X (F \ {W', W}) rfl
                  exact ⟨.branch (degree F x) {W} l ∅ r,
                    .step6_3_2_all hxX hmin hdgt2 hyP hW' hdiff hWN hl hr⟩
              · push Not at hex1
                obtain ⟨y, hyP, hymax⟩ :=
                  Finset.exists_max_image (partner F x) (degreeOut F x) ⟨y₀, hy₀P⟩
                obtain ⟨Z, hZin⟩ := neighborIn_nonempty_of_mem_partner hyP
                have hZF : Z ∈ F := (mem_neighborIn.mp hZin).1
                have hxZ : x ∈ Z := (mem_neighborIn.mp hZin).2.1
                have hlt_l : (removeSetFamily F Z).card < F.card :=
                  card_removeSetFamily_lt_of_mem_nonempty hZF ⟨x, hxZ⟩
                have hlt_r : (F.erase Z).card < F.card := Finset.card_erase_lt_of_mem hZF
                obtain ⟨l, hl⟩ := ih _ hlt_l (X \ Z) (removeSetFamily F Z) rfl
                obtain ⟨r, hr⟩ := ih _ hlt_r X (F.erase Z) rfl
                exact ⟨.branch (degree F x) {Z} l ∅ r,
                  .step6_3_3 hxX hmin hdgt2 ⟨y₀, hy₀P, hy₀gt⟩ hex1 hyP hymax hZin hl hr⟩

/-! ### Exactness (Soundness and Minimum-Weight Optimality) of Algorithm-1 -/

/-- Exactness predicate for an optional cover returned on `(X, F, w)`:
`some C` holds iff `(X, F)` is coverable, in which case `C` is a minimum-weight mutually exclusive
set cover. -/
@[expose] def IsExactCoverResult (X : Finset α) (F : Finset (Finset α)) (w : Finset α → ℝ≥0) :
    Option (Finset (Finset α)) → Prop
  | none => ¬ HasMutuallyExclusiveCover X F
  | some C => IsMinWeightCover X F w C

private theorem isExactCoverResult_minOptionCover {X : Finset α} {F : Finset (Finset α)}
    {w : Finset α → ℝ≥0} {P₁ P₂ : Finset (Finset α) → Prop}
    {r₁ r₂ : Option (Finset (Finset α))}
    (hpart : ∀ C, IsMutuallyExclusiveCover X F C → P₁ C ∨ P₂ C)
    (h1 : match r₁ with
      | none => ∀ C, IsMutuallyExclusiveCover X F C → ¬ P₁ C
      | some C₁ => IsMutuallyExclusiveCover X F C₁ ∧
          ∀ C, IsMutuallyExclusiveCover X F C → P₁ C → coverWeight w C₁ ≤ coverWeight w C)
    (h2 : match r₂ with
      | none => ∀ C, IsMutuallyExclusiveCover X F C → ¬ P₂ C
      | some C₂ => IsMutuallyExclusiveCover X F C₂ ∧
          ∀ C, IsMutuallyExclusiveCover X F C → P₂ C → coverWeight w C₂ ≤ coverWeight w C) :
    IsExactCoverResult X F w (SearchTree.minOptionCover w r₁ r₂) := by
  cases r₁ with
  | none =>
    cases r₂ with
    | none =>
      rintro ⟨C, hC⟩
      rcases hpart C hC with hp1 | hp2
      · exact h1 C hC hp1
      · exact h2 C hC hp2
    | some C₂ =>
      refine ⟨h2.1, fun C hC => ?_⟩
      rcases hpart C hC with hp1 | hp2
      · exact absurd hp1 (h1 C hC)
      · exact h2.2 C hC hp2
  | some C₁ =>
    cases r₂ with
    | none =>
      refine ⟨h1.1, fun C hC => ?_⟩
      rcases hpart C hC with hp1 | hp2
      · exact h1.2 C hC hp1
      · exact absurd hp2 (h2 C hC)
    | some C₂ =>
      simp only [SearchTree.minOptionCover]
      split_ifs with hle
      · refine ⟨h1.1, fun C hC => ?_⟩
        rcases hpart C hC with hp1 | hp2
        · exact h1.2 C hC hp1
        · exact hle.trans (h2.2 C hC hp2)
      · have hle' : coverWeight w C₂ ≤ coverWeight w C₁ := le_of_not_ge hle
        refine ⟨h2.1, fun C hC => ?_⟩
        rcases hpart C hC with hp1 | hp2
        · exact hle'.trans (h1.2 C hC hp1)
        · exact h2.2 C hC hp2

private theorem lift_singleton_branch {X : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ T ∈ F, T ⊆ X) {w : Finset α → ℝ≥0} {S : Finset α} (hSF : S ∈ F) (hSne : S.Nonempty)
    {r : Option (Finset (Finset α))}
    (hr : IsExactCoverResult (X \ S) (removeSetFamily F S) w r) :
    match r.map ({S} ∪ ·) with
    | none => ∀ C, IsMutuallyExclusiveCover X F C → S ∉ C
    | some C₁ => IsMutuallyExclusiveCover X F C₁ ∧
        ∀ C, IsMutuallyExclusiveCover X F C → S ∈ C → coverWeight w C₁ ≤ coverWeight w C := by
  cases r with
  | none =>
    intro C hC hSC
    exact hr ⟨C.erase S, isMutuallyExclusiveCover_erase_of_mem hsub hC hSC⟩
  | some C' =>
    have hSnC' : S ∉ C' := by
      intro hmem
      have hrem : S ∈ removeSetFamily F S := hr.1.1 hmem
      obtain ⟨x, hxS⟩ := hSne
      exact Finset.disjoint_left.mp (mem_removeSetFamily.mp hrem).2 hxS hxS
    have hcov : IsMutuallyExclusiveCover X F (insert S C') :=
      (isMutuallyExclusiveCover_insert_iff hsub hSF hSnC').mpr hr.1
    refine ⟨by simpa [Finset.singleton_union] using hcov, fun C hC hSC => ?_⟩
    have hC' := isMutuallyExclusiveCover_erase_of_mem hsub hC hSC
    have hle := hr.2 (C.erase S) hC'
    have hsum1 : coverWeight w ({S} ∪ C') = w S + coverWeight w C' := by
      rw [Finset.singleton_union, coverWeight_insert w hSnC']
    have hsum2 : coverWeight w C = w S + coverWeight w (C.erase S) := by
      nth_rw 1 [← Finset.insert_erase hSC]
      exact coverWeight_insert w (Finset.notMem_erase S C)
    rw [hsum1, hsum2]
    exact add_le_add le_rfl hle

private theorem lift_pair_branch {X : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ T ∈ F, T ⊆ X) {w : Finset α → ℝ≥0} {W W' : Finset α}
    (hWF : W ∈ F) (hWne : W.Nonempty) (hW'F : W' ∈ F) (hW'ne : W'.Nonempty)
    (hdisj : Disjoint W W')
    {r : Option (Finset (Finset α))}
    (hr : IsExactCoverResult (X \ (W' ∪ W)) (removeSetFamily F (W' ∪ W)) w r) :
    match r.map ({W', W} ∪ ·) with
    | none => ∀ C, IsMutuallyExclusiveCover X F C → ¬ (W ∈ C ∧ W' ∈ C)
    | some C₁ => IsMutuallyExclusiveCover X F C₁ ∧
        ∀ C, IsMutuallyExclusiveCover X F C → (W ∈ C ∧ W' ∈ C) →
          coverWeight w C₁ ≤ coverWeight w C := by
  have hneWW' : W' ≠ W := by
    rintro rfl
    obtain ⟨u, hu⟩ := hWne
    exact Finset.disjoint_left.mp hdisj hu hu
  have hW'sub : ∀ T ∈ removeSetFamily F W', T ⊆ X \ W' := removeSetFamily_subset_ground hsub W'
  have hWrem : W ∈ removeSetFamily F W' := mem_removeSetFamily.mpr ⟨hWF, hdisj.symm⟩
  have hstep1 : X \ (W' ∪ W) = (X \ W') \ W := by
    ext u; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hstep2 : removeSetFamily F (W' ∪ W) = removeSetFamily (removeSetFamily F W') W :=
    removeSetFamily_union F W' W
  rw [hstep1, hstep2] at hr
  cases r with
  | none =>
    rintro C hC ⟨hWC, hW'C⟩
    have hC1 : IsMutuallyExclusiveCover (X \ W') (removeSetFamily F W') (C.erase W') :=
      isMutuallyExclusiveCover_erase_of_mem hsub hC hW'C
    have hW1 : W ∈ C.erase W' := Finset.mem_erase.mpr ⟨hneWW'.symm, hWC⟩
    have hC2 := isMutuallyExclusiveCover_erase_of_mem hW'sub hC1 hW1
    exact hr ⟨(C.erase W').erase W, hC2⟩
  | some C' =>
    have hWnC' : W ∉ C' := by
      intro hmem
      obtain ⟨u, hu⟩ := hWne
      exact Finset.disjoint_left.mp (mem_removeSetFamily.mp (hr.1.1 hmem)).2 hu hu
    have hW'nC' : W' ∉ C' := by
      intro hmem
      have h1 : W' ∈ removeSetFamily F W' := removeSetFamily_subset _ _ (hr.1.1 hmem)
      obtain ⟨u, hu⟩ := hW'ne
      exact Finset.disjoint_left.mp (mem_removeSetFamily.mp h1).2 hu hu
    have hW'nIns : W' ∉ insert W C' := by
      simp [hneWW', hW'nC']
    have hcov1 : IsMutuallyExclusiveCover (X \ W') (removeSetFamily F W') (insert W C') :=
      (isMutuallyExclusiveCover_insert_iff hW'sub hWrem hWnC').mpr hr.1
    have hcov : IsMutuallyExclusiveCover X F (insert W' (insert W C')) :=
      (isMutuallyExclusiveCover_insert_iff hsub hW'F hW'nIns).mpr hcov1
    have hpair_eq : ({W', W} ∪ C' : Finset (Finset α)) = insert W' (insert W C') := by
      ext T; simp
    refine ⟨by simpa [hpair_eq] using hcov, fun C hC ⟨hWC, hW'C⟩ => ?_⟩
    have hC1 := isMutuallyExclusiveCover_erase_of_mem hsub hC hW'C
    have hW1 : W ∈ C.erase W' := Finset.mem_erase.mpr ⟨hneWW'.symm, hWC⟩
    have hC2 := isMutuallyExclusiveCover_erase_of_mem hW'sub hC1 hW1
    have hle := hr.2 ((C.erase W').erase W) hC2
    have hsum1 : coverWeight w ({W', W} ∪ C') = w W' + (w W + coverWeight w C') := by
      rw [hpair_eq, coverWeight_insert w hW'nIns, coverWeight_insert w hWnC']
    have hsum2 : coverWeight w C = w W' + (w W + coverWeight w ((C.erase W').erase W)) := by
      nth_rw 1 [← Finset.insert_erase hW'C]
      rw [coverWeight_insert w (Finset.notMem_erase W' C)]
      nth_rw 1 [← Finset.insert_erase hW1]
      rw [coverWeight_insert w (Finset.notMem_erase W (C.erase W'))]
    rw [hsum1, hsum2]
    exact add_le_add le_rfl (add_le_add le_rfl hle)

/-- **Exactness (Correctness) of Algorithm-1 (`arXiv:1302.5820`, Section 3, `main.tex:534-565`)**:
for any well-formed instance `(X, F)` (`∀ S ∈ F, S ⊆ X`), any nonnegative weight function
`w : Finset α → ℝ≥0`, and any valid Algorithm-1 search tree `t`, `t.bestCover w` returns a
minimum-weight mutually exclusive set cover of `(X, F)` if one exists, and `none` otherwise. -/
theorem isAlg1Tree_correct {X : Finset α} {F : Finset (Finset α)} {t : SearchTree α}
    (ht : IsAlg1Tree X F t) (hsub : ∀ S ∈ F, S ⊆ X) (w : Finset α → ℝ≥0) :
    IsExactCoverResult X F w (t.bestCover w) := by
  induction ht with
  | step1 =>
    refine ⟨isMutuallyExclusiveCover_empty_ground _, fun C' _ => ?_⟩
    simp
  | @step3 X F x hxX _ hd0 =>
    rintro ⟨C, hC⟩
    obtain ⟨S, ⟨hSC, hxS⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hxX
    have hSN : S ∈ neighbor F x := mem_neighbor.mpr ⟨hC.1 hSC, hxS⟩
    have : 0 < degree F x := Finset.card_pos.mpr ⟨S, hSN⟩
    omega
  | @step4 X F x S c hxX _ hNx hc ih =>
    have hSN : S ∈ neighbor F x := hNx ▸ Finset.mem_singleton_self S
    have hSF : S ∈ F := (mem_neighbor.mp hSN).1
    have hxS : x ∈ S := (mem_neighbor.mp hSN).2
    have hih := ih (removeSetFamily_subset_ground hsub S)
    have hmust : ∀ C, IsMutuallyExclusiveCover X F C → S ∈ C := by
      intro C hC
      obtain ⟨T, ⟨hTC, hxT⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hxX
      have hTN : T ∈ neighbor F x := mem_neighbor.mpr ⟨hC.1 hTC, hxT⟩
      rw [hNx, Finset.mem_singleton] at hTN
      rwa [← hTN]
    have hlift := lift_singleton_branch hsub hSF ⟨x, hxS⟩ hih
    simp only [SearchTree.bestCover]
    cases hres : c.bestCover w with
    | none =>
      rw [hres] at hlift
      rintro ⟨C, hC⟩
      exact hlift C hC (hmust C hC)
    | some C' =>
      rw [hres] at hlift
      exact ⟨hlift.1, fun C hC => hlift.2 C hC (hmust C hC)⟩
  | @step5_some X F x S c hxX _ _ hout0 hSN hSeq hc ih =>
    have hSF : S ∈ F := (mem_neighbor.mp hSN).1
    have hxS : x ∈ S := (mem_neighbor.mp hSN).2
    -- Since degreeOut y = 0 for all y ∈ partner x = S, removeSetFamily F S = F \ neighbor F x!
    have hremEq : F \ neighbor F x = removeSetFamily F S := by
      ext T
      rw [Finset.mem_sdiff, mem_removeSetFamily, mem_neighbor]
      constructor
      · rintro ⟨hTF, hnN⟩
        refine ⟨hTF, Finset.disjoint_left.mpr fun u huS huT => ?_⟩
        rw [hSeq] at huS
        have hzero : degreeOut F x u = 0 := hout0 u huS
        have hTN : T ∈ neighbor F u := mem_neighbor.mpr ⟨hTF, huT⟩
        by_cases hxT : x ∈ T
        · exact hnN ⟨hTF, hxT⟩
        · have hTout : T ∈ neighborOut F x u := mem_neighborOut.mpr ⟨hTF, huT, hxT⟩
          have : 0 < degreeOut F x u := Finset.card_pos.mpr ⟨T, hTout⟩
          omega
      · rintro ⟨hTF, hdisj⟩
        exact ⟨hTF, fun ⟨_, hxT⟩ => Finset.disjoint_left.mp hdisj hxS hxT⟩
    have hih : IsExactCoverResult (X \ S) (removeSetFamily F S) w (c.bestCover w) :=
      hremEq ▸ ih (by rw [hremEq]; exact removeSetFamily_subset_ground hsub S)
    have hmust : ∀ C, IsMutuallyExclusiveCover X F C → S ∈ C := by
      intro C hC
      obtain ⟨T, ⟨hTC, hxT⟩, huniq⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hxX
      have hTN : T ∈ neighbor F x := mem_neighbor.mpr ⟨hC.1 hTC, hxT⟩
      have hT_eq : T = S := by
        rw [hSeq]
        apply Finset.Subset.antisymm
        · intro u huT
          exact mem_partner.mpr ⟨T, hC.1 hTC, hxT, huT⟩
        · intro y hyP
          have hyX : y ∈ X := partner_subset_of_subset hsub x hyP
          obtain ⟨U, ⟨hUC, hyU⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hyX
          have hUN : U ∈ neighbor F x := by
            by_contra hnN
            have hUout : U ∈ neighborOut F x y :=
              mem_neighborOut.mpr ⟨hC.1 hUC, hyU, fun hxU => hnN (mem_neighbor.mpr ⟨hC.1 hUC, hxU⟩)⟩
            have : 0 < degreeOut F x y := Finset.card_pos.mpr ⟨U, hUout⟩
            have := hout0 y hyP
            omega
          have hUT : U = T := huniq U ⟨hUC, (mem_neighbor.mp hUN).2⟩
          rwa [← hUT]
      rwa [← hT_eq]
    have hlift := lift_singleton_branch hsub hSF ⟨x, hxS⟩ hih
    simp only [SearchTree.bestCover]
    cases hres : c.bestCover w with
    | none =>
      rw [hres] at hlift
      rintro ⟨C, hC⟩
      exact hlift C hC (hmust C hC)
    | some C' =>
      rw [hres] at hlift
      exact ⟨hlift.1, fun C hC => hlift.2 C hC (hmust C hC)⟩
  | @step5_none X F x hxX _ _ hout0 hnoEq =>
    rintro ⟨C, hC⟩
    obtain ⟨T, ⟨hTC, hxT⟩, huniq⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hxX
    have hTN : T ∈ neighbor F x := mem_neighbor.mpr ⟨hC.1 hTC, hxT⟩
    apply hnoEq T hTN
    apply Finset.Subset.antisymm
    · intro u huT
      exact mem_partner.mpr ⟨T, hC.1 hTC, hxT, huT⟩
    · intro y hyP
      have hyX : y ∈ X := partner_subset_of_subset hsub x hyP
      obtain ⟨U, ⟨hUC, hyU⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hyX
      have hUN : U ∈ neighbor F x := by
        by_contra hnN
        have hUout : U ∈ neighborOut F x y :=
          mem_neighborOut.mpr ⟨hC.1 hUC, hyU, fun hxU => hnN (mem_neighbor.mpr ⟨hC.1 hUC, hxU⟩)⟩
        have : 0 < degreeOut F x y := Finset.card_pos.mpr ⟨U, hUout⟩
        have := hout0 y hyP
        omega
      have hUT : U = T := huniq U ⟨hUC, (mem_neighbor.mp hUN).2⟩
      rwa [← hUT]
  | @step6_deg2 X F x S₁ S₂ l r hxX _ hNx _ _ hl hr ihl ihr =>
    have hS₁N : S₁ ∈ neighbor F x := hNx ▸ Finset.mem_insert_self S₁ {S₂}
    have hS₂N : S₂ ∈ neighbor F x :=
      hNx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂)
    have hpart : ∀ C, IsMutuallyExclusiveCover X F C → S₁ ∈ C ∨ S₂ ∈ C := by
      intro C hC
      obtain ⟨T, ⟨hTC, hxT⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hxX
      have hTN : T ∈ neighbor F x := mem_neighbor.mpr ⟨hC.1 hTC, hxT⟩
      rw [hNx, Finset.mem_insert, Finset.mem_singleton] at hTN
      rcases hTN with rfl | rfl
      · exact Or.inl hTC
      · exact Or.inr hTC
    exact isExactCoverResult_minOptionCover hpart
      (lift_singleton_branch hsub (mem_neighbor.mp hS₁N).1 ⟨x, (mem_neighbor.mp hS₁N).2⟩
        (ihl (removeSetFamily_subset_ground hsub S₁)))
      (lift_singleton_branch hsub (mem_neighbor.mp hS₂N).1 ⟨x, (mem_neighbor.mp hS₂N).2⟩
        (ihr (removeSetFamily_subset_ground hsub S₂)))
  | @step6_3_2_disj X F x y W W' l r hxX hmin _ hyP hW' hWdiff hdisj hl hr ihl ihr =>
    have hWN : W ∈ neighbor F x := (Finset.mem_sdiff.mp hWdiff).1
    have hWnNy : W ∉ neighbor F y := (Finset.mem_sdiff.mp hWdiff).2
    have hWF : W ∈ F := (mem_neighbor.mp hWN).1
    have hxW : x ∈ W := (mem_neighbor.mp hWN).2
    have hyNotW : y ∉ W := fun hyW => hWnNy (mem_neighbor.mpr ⟨hWF, hyW⟩)
    have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
    have hW'F : W' ∈ F := (mem_neighborOut.mp hW'out).1
    have hyW' : y ∈ W' := (mem_neighborOut.mp hW'out).2.1
    have hxNotW' : x ∉ W' := (mem_neighborOut.mp hW'out).2.2
    have hyX : y ∈ X := partner_subset_of_subset hsub x hyP
    -- Key structural fact: since degree F x ≤ degree F y and degreeOut F x y = 1,
    -- neighbor F x \ neighbor F y = {W}!
    have hcard_out : degreeOut F x y = 1 := by rw [← card_neighborOut, hW', Finset.card_singleton]
    have hdiff_le : (neighbor F x \ neighbor F y).card ≤ 1 := by
      have h1 := hmin y hyX
      have h2 := degree_eq_degreeIn_add_degreeOut F x y
      have h3 := card_neighbor_sdiff_eq F x y
      omega
    have hdiff_eq : neighbor F x \ neighbor F y = {W} := by
      have hge : 1 ≤ (neighbor F x \ neighbor F y).card := Finset.card_pos.mpr ⟨W, hWdiff⟩
      obtain ⟨T, hT⟩ := Finset.card_eq_one.mp (le_antisymm hdiff_le hge)
      have : W = T := Finset.mem_singleton.mp (hT ▸ hWdiff)
      exact this ▸ hT
    -- Partition covers into: (W ∈ C ∧ W' ∈ C) vs (W ∉ C ∧ W' ∉ C)
    have hpart : ∀ C, IsMutuallyExclusiveCover X F C →
        (W ∈ C ∧ W' ∈ C) ∨ (W ∉ C ∧ W' ∉ C) := by
      intro C hC
      by_cases hWC : W ∈ C
      · left
        refine ⟨hWC, ?_⟩
        obtain ⟨U, ⟨hUC, hyU⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hyX
        have hUF : U ∈ F := hC.1 hUC
        by_cases hxU : x ∈ U
        · have hUW : U = W := by
            by_contra hne
            exact Finset.disjoint_left.mp (hC.2.2 hUC hWC hne) hxU hxW
          exact absurd (hUW ▸ hyU) hyNotW
        · have hUout : U ∈ neighborOut F x y := mem_neighborOut.mpr ⟨hUF, hyU, hxU⟩
          rw [hW', Finset.mem_singleton] at hUout
          rwa [← hUout]
      · right
        refine ⟨hWC, fun hW'C => ?_⟩
        obtain ⟨U, ⟨hUC, hxU⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hxX
        have hUN : U ∈ neighbor F x := mem_neighbor.mpr ⟨hC.1 hUC, hxU⟩
        have hyU : y ∈ U := by
          by_contra hnyU
          have hUdiff : U ∈ neighbor F x \ neighbor F y :=
            Finset.mem_sdiff.mpr ⟨hUN, fun h => hnyU (mem_neighbor.mp h).2⟩
          rw [hdiff_eq, Finset.mem_singleton] at hUdiff
          exact hWC (hUdiff ▸ hUC)
        have hne : U ≠ W' := fun h => hxNotW' (h ▸ hxU)
        exact Finset.disjoint_left.mp (hC.2.2 hUC hW'C hne) hyU hyW'
    have hright : IsExactCoverResult X (F \ {W', W}) w (r.bestCover w) :=
      ihr (fun T hT => hsub T (Finset.sdiff_subset hT))
    have hlift_r : match (r.bestCover w).map (∅ ∪ ·) with
        | none => ∀ C, IsMutuallyExclusiveCover X F C → ¬ (W ∉ C ∧ W' ∉ C)
        | some C₂ => IsMutuallyExclusiveCover X F C₂ ∧
            ∀ C, IsMutuallyExclusiveCover X F C → (W ∉ C ∧ W' ∉ C) →
              coverWeight w C₂ ≤ coverWeight w C := by
      cases hres : r.bestCover w with
      | none =>
        rw [hres] at hright
        rintro C hC ⟨hnW, hnW'⟩
        apply hright
        refine ⟨C, isMutuallyExclusiveCover_sdiff_iff.mpr ⟨hC, ?_⟩⟩
        rw [Finset.disjoint_right]
        intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl <;> assumption
      | some C₂ =>
        rw [hres] at hright
        simp only [Option.map_some, Finset.empty_union]
        refine ⟨isMutuallyExclusiveCover_mono_family Finset.sdiff_subset hright.1,
          fun C hC ⟨hnW, hnW'⟩ => hright.2 C (isMutuallyExclusiveCover_sdiff_iff.mpr ⟨hC, ?_⟩)⟩
        rw [Finset.disjoint_right]
        intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl <;> assumption
    exact isExactCoverResult_minOptionCover hpart
      (lift_pair_branch hsub hWF ⟨x, hxW⟩ hW'F ⟨y, hyW'⟩ hdisj
        (ihl (removeSetFamily_subset_ground hsub (W' ∪ W))))
      hlift_r
  | @step6_3_2_overlap X F x y W W' r hxX hmin _ hyP hW' hWdiff hndisj hr ihr =>
    have hWN : W ∈ neighbor F x := (Finset.mem_sdiff.mp hWdiff).1
    have hWnNy : W ∉ neighbor F y := (Finset.mem_sdiff.mp hWdiff).2
    have hWF : W ∈ F := (mem_neighbor.mp hWN).1
    have hxW : x ∈ W := (mem_neighbor.mp hWN).2
    have hyNotW : y ∉ W := fun hyW => hWnNy (mem_neighbor.mpr ⟨hWF, hyW⟩)
    have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
    have hyW' : y ∈ W' := (mem_neighborOut.mp hW'out).2.1
    have hxNotW' : x ∉ W' := (mem_neighborOut.mp hW'out).2.2
    have hyX : y ∈ X := partner_subset_of_subset hsub x hyP
    have hcard_out : degreeOut F x y = 1 := by rw [← card_neighborOut, hW', Finset.card_singleton]
    have hdiff_le : (neighbor F x \ neighbor F y).card ≤ 1 := by
      have h1 := hmin y hyX
      have h2 := degree_eq_degreeIn_add_degreeOut F x y
      have h3 := card_neighbor_sdiff_eq F x y
      omega
    have hdiff_eq : neighbor F x \ neighbor F y = {W} := by
      have hge : 1 ≤ (neighbor F x \ neighbor F y).card := Finset.card_pos.mpr ⟨W, hWdiff⟩
      obtain ⟨T, hT⟩ := Finset.card_eq_one.mp (le_antisymm hdiff_le hge)
      have : W = T := Finset.mem_singleton.mp (hT ▸ hWdiff)
      exact this ▸ hT
    -- No valid cover can contain W or W' when ¬ Disjoint W W'
    have hforbid : ∀ C, IsMutuallyExclusiveCover X F C → W ∉ C ∧ W' ∉ C := by
      intro C hC
      have hnW : W ∉ C := by
        intro hWC
        obtain ⟨U, ⟨hUC, hyU⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hyX
        by_cases hxU : x ∈ U
        · have hUW : U = W := by
            by_contra hne
            exact Finset.disjoint_left.mp (hC.2.2 hUC hWC hne) hxU hxW
          exact hyNotW (hUW ▸ hyU)
        · have hUout : U ∈ neighborOut F x y := mem_neighborOut.mpr ⟨hC.1 hUC, hyU, hxU⟩
          rw [hW', Finset.mem_singleton] at hUout
          subst hUout
          have hne : W ≠ U := fun h => hxNotW' (h ▸ hxW)
          exact hndisj (hC.2.2 hWC hUC hne)
      refine ⟨hnW, fun hW'C => ?_⟩
      obtain ⟨U, ⟨hUC, hxU⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hxX
      have hUN : U ∈ neighbor F x := mem_neighbor.mpr ⟨hC.1 hUC, hxU⟩
      have hyU : y ∈ U := by
        by_contra hnyU
        have hUdiff : U ∈ neighbor F x \ neighbor F y :=
          Finset.mem_sdiff.mpr ⟨hUN, fun h => hnyU (mem_neighbor.mp h).2⟩
        rw [hdiff_eq, Finset.mem_singleton] at hUdiff
        exact hnW (hUdiff ▸ hUC)
      have hne : U ≠ W' := fun h => hxNotW' (h ▸ hxU)
      exact Finset.disjoint_left.mp (hC.2.2 hUC hW'C hne) hyU hyW'
    have hright : IsExactCoverResult X (F \ {W', W}) w (r.bestCover w) :=
      ihr (fun T hT => hsub T (Finset.sdiff_subset hT))
    simp only [SearchTree.bestCover, Option.map_none, SearchTree.minOptionCover]
    cases hres : r.bestCover w with
    | none =>
      rw [hres] at hright
      rintro ⟨C, hC⟩
      obtain ⟨hnW, hnW'⟩ := hforbid C hC
      apply hright
      refine ⟨C, isMutuallyExclusiveCover_sdiff_iff.mpr ⟨hC, ?_⟩⟩
      rw [Finset.disjoint_right]
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl <;> assumption
    | some C₂ =>
      rw [hres] at hright
      simp only [Option.map_some, Finset.empty_union]
      refine ⟨isMutuallyExclusiveCover_mono_family Finset.sdiff_subset hright.1, fun C hC => ?_⟩
      obtain ⟨hnW, hnW'⟩ := hforbid C hC
      refine hright.2 C (isMutuallyExclusiveCover_sdiff_iff.mpr ⟨hC, ?_⟩)
      rw [Finset.disjoint_right]
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl <;> assumption
  | @step6_3_2_all X F x y W W' l r hxX _ _ _ hW' hdiff hWN hl hr ihl ihr =>
    have hWF : W ∈ F := (mem_neighbor.mp hWN).1
    have hxW : x ∈ W := (mem_neighbor.mp hWN).2
    have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
    have hyW' : y ∈ W' := (mem_neighborOut.mp hW'out).2.1
    have hxNotW' : x ∉ W' := (mem_neighborOut.mp hW'out).2.2
    -- Every neighbor of x contains y, so W' can never appear in any mutually exclusive cover
    have hnW' : ∀ C, IsMutuallyExclusiveCover X F C → W' ∉ C := by
      intro C hC hW'C
      obtain ⟨U, ⟨hUC, hxU⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hxX
      have hUN : U ∈ neighbor F x := mem_neighbor.mpr ⟨hC.1 hUC, hxU⟩
      have hUNy : U ∈ neighbor F y := by
        by_contra hn
        have : U ∈ neighbor F x \ neighbor F y := Finset.mem_sdiff.mpr ⟨hUN, hn⟩
        rw [hdiff] at this
        exact Finset.notMem_empty U this
      have hne : U ≠ W' := fun h => hxNotW' (h ▸ hxU)
      exact Finset.disjoint_left.mp (hC.2.2 hUC hW'C hne) (mem_neighbor.mp hUNy).2 hyW'
    have hpart : ∀ C, IsMutuallyExclusiveCover X F C → W ∈ C ∨ (W ∉ C ∧ W' ∉ C) := by
      intro C hC
      by_cases hWC : W ∈ C
      · exact Or.inl hWC
      · exact Or.inr ⟨hWC, hnW' C hC⟩
    have hright : IsExactCoverResult X (F \ {W', W}) w (r.bestCover w) :=
      ihr (fun T hT => hsub T (Finset.sdiff_subset hT))
    have hlift_r : match (r.bestCover w).map (∅ ∪ ·) with
        | none => ∀ C, IsMutuallyExclusiveCover X F C → ¬ (W ∉ C ∧ W' ∉ C)
        | some C₂ => IsMutuallyExclusiveCover X F C₂ ∧
            ∀ C, IsMutuallyExclusiveCover X F C → (W ∉ C ∧ W' ∉ C) →
              coverWeight w C₂ ≤ coverWeight w C := by
      cases hres : r.bestCover w with
      | none =>
        rw [hres] at hright
        rintro C hC ⟨hnW, hnw'⟩
        apply hright
        refine ⟨C, isMutuallyExclusiveCover_sdiff_iff.mpr ⟨hC, ?_⟩⟩
        rw [Finset.disjoint_right]
        intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl <;> assumption
      | some C₂ =>
        rw [hres] at hright
        simp only [Option.map_some, Finset.empty_union]
        refine ⟨isMutuallyExclusiveCover_mono_family Finset.sdiff_subset hright.1,
          fun C hC ⟨hnW, hnw'⟩ => hright.2 C (isMutuallyExclusiveCover_sdiff_iff.mpr ⟨hC, ?_⟩)⟩
        rw [Finset.disjoint_right]
        intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl <;> assumption
    exact isExactCoverResult_minOptionCover hpart
      (lift_singleton_branch hsub hWF ⟨x, hxW⟩ (ihl (removeSetFamily_subset_ground hsub W)))
      hlift_r
  | @step6_3_3 X F x y Z l r _ _ _ _ _ _ _ hZin hl hr ihl ihr =>
    have hZF : Z ∈ F := (mem_neighborIn.mp hZin).1
    have hxZ : x ∈ Z := (mem_neighborIn.mp hZin).2.1
    have hpart : ∀ C, IsMutuallyExclusiveCover X F C → Z ∈ C ∨ Z ∉ C :=
      fun C _ => em (Z ∈ C)
    have hright : IsExactCoverResult X (F.erase Z) w (r.bestCover w) :=
      ihr (fun T hT => hsub T (Finset.erase_subset Z F hT))
    have hlift_r : match (r.bestCover w).map (∅ ∪ ·) with
        | none => ∀ C, IsMutuallyExclusiveCover X F C → ¬ (Z ∉ C)
        | some C₂ => IsMutuallyExclusiveCover X F C₂ ∧
            ∀ C, IsMutuallyExclusiveCover X F C → Z ∉ C → coverWeight w C₂ ≤ coverWeight w C := by
      cases hres : r.bestCover w with
      | none =>
        rw [hres] at hright
        intro C hC hZnC
        apply hright
        exact ⟨C, ⟨fun T hTC => Finset.mem_erase.mpr ⟨fun h => hZnC (h ▸ hTC), hC.1 hTC⟩,
          hC.2.1, hC.2.2⟩⟩
      | some C₂ =>
        rw [hres] at hright
        simp only [Option.map_some, Finset.empty_union]
        refine ⟨isMutuallyExclusiveCover_mono_family (Finset.erase_subset Z F) hright.1,
          fun C hC hZnC => hright.2 C
            ⟨fun T hTC => Finset.mem_erase.mpr ⟨fun h => hZnC (h ▸ hTC), hC.1 hTC⟩,
              hC.2.1, hC.2.2⟩⟩
    exact isExactCoverResult_minOptionCover hpart
      (lift_singleton_branch hsub hZF ⟨x, hxZ⟩ (ihl (removeSetFamily_subset_ground hsub Z)))
      hlift_r

end Alg1Relation

/-! ### Formalization Notes: Counterexamples to Literal Steps 4 and 6.3.2.2 -/

section PseudocodeCounterexamples

/-- Literal Step 4 recursive subproblem as printed in Figure 2 (`main.tex:292-294`):
`(X - {x}, F - neighbor(x))`. -/
@[expose] def literalStep4Subproblem {α : Type*} [DecidableEq α] (X : Finset α)
    (F : Finset (Finset α)) (x : α) : Finset α × Finset (Finset α) :=
  (X.erase x, F \ neighbor F x)

/-- Counterexample 1 to literal Step 4 (`main.tex:292-294`):
on $X = \{0, 1\}$, $\mathcal{F} = \{\{0, 1\}\}$, element $0$ has degree $1$ and the instance has
the unique valid cover $\{\{0, 1\}\}$, yet literal Step 4 passes $(\{1\}, \emptyset)$, where
$\mathrm{degree}(1) = 0$ and Step 3 falsely reports `"No Solution"`. -/
theorem literal_step4_fails_noSolution :
    let X : Finset ℕ := {0, 1}
    let F : Finset (Finset ℕ) := {{0, 1}}
    (∀ S ∈ F, S ⊆ X) ∧
      degree F 0 = 1 ∧
      IsMutuallyExclusiveCover X F {{0, 1}} ∧
      1 ∈ (literalStep4Subproblem X F 0).1 ∧
      degree (literalStep4Subproblem X F 0).2 1 = 0 := by
  dsimp only
  rw [isMutuallyExclusiveCover_iff_forall]
  decide

/-- Counterexample 2 to literal Step 4 (`main.tex:292-294`):
on $X = \{0, 1\}$, $\mathcal{F} = \{\{0, 1\}, \{1\}\}$, element $0$ is the unique minimum-degree
element ($\mathrm{degree}(0) = 1 < 2 = \mathrm{degree}(1)$), yet literal Step 4 recurses on
$(\{1\}, \{\{1\}\})$ and adds $\{1\}$ to $\{\{0, 1\}\}$, yielding the non-disjoint collection
$\{\{0, 1\}, \{1\}\}$. -/
theorem literal_step4_fails_overlap :
    let X : Finset ℕ := {0, 1}
    let F : Finset (Finset ℕ) := {{0, 1}, {1}}
    (∀ S ∈ F, S ⊆ X) ∧
      degree F 0 = 1 ∧ degree F 1 = 2 ∧
      IsMutuallyExclusiveCover (literalStep4Subproblem X F 0).1
        (literalStep4Subproblem X F 0).2 {{1}} ∧
      ¬ IsMutuallyExclusiveCover X F ({{0, 1}} ∪ {{1}}) := by
  dsimp only
  rw [isMutuallyExclusiveCover_iff_forall, isMutuallyExclusiveCover_iff_forall]
  decide

/-- Ground set $X = \{0, 1, 2\}$ of the symmetric counterexample to literal Step 6.3.2.2
(`main.tex:319-321`). -/
@[expose] def step6322X : Finset (Fin 3) := Finset.univ

/-- Subset family $\mathcal{F} = \{\{0, 2\}, \{0, 1\}, \{0, 1, 2\}, \{1, 2\}\}$ of the
counterexample to literal Step 6.3.2.2 (`main.tex:319-321`). -/
@[expose] def step6322F : Finset (Finset (Fin 3)) :=
  {{0, 2}, {0, 1}, {0, 1, 2}, {1, 2}}

/-- Nonnegative weight function on `step6322F` assigning weight `1` to `{0, 2}` and `{1, 2}` and
weight `10` to `{0, 1}` and `{0, 1, 2}`. -/
@[expose] def step6322W (S : Finset (Fin 3)) : ℝ≥0 :=
  if S = {0, 2} ∨ S = {1, 2} then 1 else 10

/-- **Counterexample to literal Step 6.3.2.2 (`main.tex:319-321`)**:
on `(step6322X, step6322F)`, every element has minimum degree $3$, and for **every** choice of
minimum-degree element $x \in X$, every $y \in \mathrm{partner}(x)$ with
$\mathrm{degree}_{\mathrm{out}}(y) = 1$, every $W' \in \mathrm{neighbor}_{\mathrm{out}}(y)$, and
every $W \in \mathrm{neighbor}(x) \setminus \mathrm{neighbor}(y)$:
1. $W \cup W' = X$, so literal Step 6.3.2.2 reaches Step 1 with
   $X \setminus (W' \cup W) = \emptyset$ and records `{W', W}`;
2. `¬ Disjoint W W'`, so `{W', W}` is NOT a mutually exclusive set cover;
3. the unique valid mutually exclusive set cover of `(step6322X, step6322F)` is `{{0, 1, 2}}`
   (of weight `10`), while `{0, 2}` and `{1, 2}` have combined weight `2 < 10`. -/
theorem literal_step6322_fails_all_choices :
    (∀ S ∈ step6322F, S ⊆ step6322X) ∧
    (∀ x ∈ step6322X, degree step6322F x = 3) ∧
    (∀ x ∈ step6322X, ∃ y ∈ partner step6322F x, degreeOut step6322F x y = 1) ∧
    (∀ x ∈ step6322X, ∀ y ∈ partner step6322F x, degreeOut step6322F x y = 1 →
      ∀ W' ∈ neighborOut step6322F x y,
        ∀ W ∈ neighbor step6322F x \ neighbor step6322F y,
        W' ∪ W = step6322X ∧ ¬ Disjoint W W' ∧
          ¬ IsMutuallyExclusiveCover step6322X step6322F {W', W}) ∧
    (∀ C, IsMutuallyExclusiveCover step6322X step6322F C ↔ C = {{0, 1, 2}}) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · simp only [isMutuallyExclusiveCover_iff_forall]
    decide
  · intro C
    constructor
    · intro hC
      have hge2 : ∀ S ∈ step6322F, 2 ≤ S.card := by decide
      have hle1 : C.card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨S, hSC, T, hTC, hne⟩ := Finset.one_lt_card.mp hgt
        have hdisj : Disjoint S T := hC.2.2 hSC hTC hne
        have hcard := Finset.card_union_of_disjoint hdisj
        have hle3 : (S ∪ T).card ≤ 3 := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ T)
        have hS2 := hge2 S (hC.1 hSC)
        have hT2 := hge2 T (hC.1 hTC)
        omega
      have hne0 : C.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hcov := hC.2.1
        rw [hemp, Finset.biUnion_empty] at hcov
        exact absurd (congrArg Finset.card hcov) (by decide)
      obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hle1 (Finset.card_pos.mpr hne0))
      have hcov := hC.2.1
      rw [Finset.singleton_biUnion, id_eq] at hcov
      have hXeq : step6322X = ({0, 1, 2} : Finset (Fin 3)) := by decide
      rw [hcov, hXeq]
    · rintro rfl
      rw [isMutuallyExclusiveCover_iff_forall]
      decide

/-- The overlapping pair `{{0, 2}, {1, 2}}` produced by literal Step 6.3.2.2 (for `x = 0, y = 1`)
has strictly smaller weight (`2`) than the unique valid cover `{{0, 1, 2}}` (`10`), so literal
Step 6.3.2.2 overwrites `Solution_final` with an invalid cover. -/
theorem literal_step6322_weight_beats_optimum :
    coverWeight step6322W {{0, 2}, {1, 2}} < coverWeight step6322W {{0, 1, 2}} := by
  have hne : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
  rw [coverWeight_pair _ hne, coverWeight_singleton]
  have h1 : step6322W {0, 2} = 1 := by simp [step6322W]
  have h2 : step6322W {1, 2} = 1 := by simp [step6322W]
  have h3 : step6322W {0, 1, 2} = 10 := by
    have ha : ({0, 1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
    have hb : ({0, 1, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
    simp [step6322W, ha, hb]
  rw [h1, h2, h3]
  norm_num

/-- On `step6322X` and `step6322F`, every search tree of the repaired Algorithm-1 (`IsAlg1Tree`)
recovers the exact unique optimal cover `{{0, 1, 2}}`. -/
theorem repaired_step6322Counterexample_exact {t : SearchTree (Fin 3)}
    (ht : IsAlg1Tree step6322X step6322F t) :
    t.bestCover step6322W = some {{0, 1, 2}} := by
  have hcorr := isAlg1Tree_correct ht literal_step6322_fails_all_choices.1 step6322W
  have hcov : IsMutuallyExclusiveCover step6322X step6322F {{0, 1, 2}} :=
    (literal_step6322_fails_all_choices.2.2.2.2 {{0, 1, 2}}).mpr rfl
  cases hres : t.bestCover step6322W with
  | none =>
    rw [hres] at hcorr
    exact absurd ⟨{{0, 1, 2}}, hcov⟩ hcorr
  | some C =>
    rw [hres] at hcorr
    congr 1
    exact (literal_step6322_fails_all_choices.2.2.2.2 C).mp hcorr.1

end PseudocodeCounterexamples

end Papers.arxiv_1302_5820
