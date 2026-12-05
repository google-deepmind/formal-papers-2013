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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1302_5820.Algorithm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Search-Tree Leaf and Node Bounds (Section 3, Propositions 3.1–3.3)

Formalizes the branching-recurrence analysis of Algorithm-1 in Section 3 of Lu and Lu
(`arXiv:1302.5820`, `main.tex:366-520`):

* Footnote $\ddag$ (`main.tex:387-393`): general linear branching recurrence bound via the
  characteristic polynomial (`recurrence_le_pow`).
* Characteristic-polynomial inequalities for recurrences (1)–(9) (`main.tex:384-516`).
* **Proposition 3.1 (`main_PR_2`, `leaves_le_of_only_two_branches`)**: when only $2$-branches are
  applied, the search tree has at most $1.273^m$ leaves (`main.tex:366-414`).
* **Proposition 3.2 (`main_PR_3`, `leaves_le_of_branches_le_three`)**: when only $d$-branches with
  $d \le 3$ are applied, the search tree has at most $1.299^m$ leaves (`main.tex:420-472`).
* **Proposition 3.3 (`main_PR_4`, `leaves_le`)**: in general, the search tree of Algorithm-1 has
  at most $1.299^m$ leaves (`main.tex:476-520`).
* Depth and total node bounds (`depth_le`, `nodes_le_mul_leaves`, `nodes_le`,
  `leaves_le_nat_bound`, `nodes_le_nat_bound`) feeding the multi-tape Turing machine complexity
  analysis of Theorem 3.4 (`main_TH_2`).
-/

public section

namespace Papers.arxiv_1302_5820

/-! ### Branching Recurrences and Characteristic Polynomial Bounds -/

/-- **General linear branching recurrence bound (`arXiv:1302.5820`, footnote $\ddag$,
`main.tex:387-393`)**: if $T(0) \le 1$, and at every $k \ge 1$ there exist nonnegative
coefficients $c_i \ge 0$ ($i < k$) with $T(k) \le \sum_{i < k} c_i T(i)$ and
$\sum_{i < k} c_i r^i \le r^k$, then $T(k) \le r^k$ for all $k$. -/
theorem recurrence_le_pow {T : ℕ → ℝ} {r : ℝ} (h0 : T 0 ≤ 1)
    (hstep : ∀ k, 1 ≤ k → ∃ c : ℕ → ℝ, (∀ i < k, 0 ≤ c i) ∧
      T k ≤ ∑ i ∈ Finset.range k, c i * T i ∧
      ∑ i ∈ Finset.range k, c i * r ^ i ≤ r ^ k) :
    ∀ k, T k ≤ r ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h0
    · obtain ⟨c, hc0, hrec, hchar⟩ := hstep k hk
      calc T k ≤ ∑ i ∈ Finset.range k, c i * T i := hrec
        _ ≤ ∑ i ∈ Finset.range k, c i * r ^ i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i < k := Finset.mem_range.mp hi
          exact mul_le_mul_of_nonneg_left (ih i hik) (hc0 i hik)
        _ ≤ r ^ k := hchar

/-- Characteristic-polynomial bound for recurrence (1): $2 \le 1.260^3$ (`main.tex:384-393`). -/
theorem charPoly_rec1 : (2 : ℝ) ≤ (1.260 : ℝ) ^ 3 := by norm_num

/-- Characteristic-polynomial bound for recurrences (2), (4), (5):
$1.273^2 + 1 \le 1.273^4$ (`main.tex:404, 443, 456`). -/
theorem charPoly_rec2 : (1.273 : ℝ) ^ 2 + 1 ≤ (1.273 : ℝ) ^ 4 := by norm_num

/-- Characteristic-polynomial bound for recurrence (3): $2 \le 1.190^4$ (`main.tex:411`). -/
theorem charPoly_rec3 : (2 : ℝ) ≤ (1.190 : ℝ) ^ 4 := by norm_num

/-- Characteristic-polynomial bound for recurrence (6):
$2 + 1.299^2 \le 1.299^5$ (`main.tex:467-468`). -/
theorem charPoly_rec6 : (2 : ℝ) + (1.299 : ℝ) ^ 2 ≤ (1.299 : ℝ) ^ 5 := by norm_num

/-- Companion bound for the $d = 3$ followed by $2$-branch ($\mathrm{degree}_{\mathrm{out}} = 1$)
case: $1 + 2 \cdot 1.299 \le 1.299^5$. -/
theorem charPoly_rec6_out1 : (1 : ℝ) + 2 * (1.299 : ℝ) ≤ (1.299 : ℝ) ^ 5 := by norm_num

/-- Characteristic-polynomial bound for recurrences (7) and (8):
$1 + 1.237^3 \le 1.237^5$ (`main.tex:498-499, 505-506`). -/
theorem charPoly_rec7 : (1 : ℝ) + (1.237 : ℝ) ^ 3 ≤ (1.237 : ℝ) ^ 5 := by norm_num

/-- Characteristic-polynomial bound for recurrence (9):
$1 + 1.286^5 \le 1.286^6$ (`main.tex:515-516`). -/
theorem charPoly_rec9 : (1 : ℝ) + (1.286 : ℝ) ^ 5 ≤ (1.286 : ℝ) ^ 6 := by norm_num

/-! ### Helper Power Inequalities -/

private theorem pow_le_pow_of_le_base {r : ℝ} (hr : 1 ≤ r) {a b : ℕ} (h : a ≤ b) :
    r ^ a ≤ r ^ b :=
  pow_le_pow_right₀ hr h

private theorem one_le_pow_real {r : ℝ} (hr : 1 ≤ r) (k : ℕ) : (1 : ℝ) ≤ r ^ k :=
  one_le_pow₀ hr

private theorem add_pow_le_pow {r : ℝ} (hr : 1 ≤ r) {m a b : ℕ} (ha : a ≤ m) (hba : b ≤ a)
    (hchar : (1 : ℝ) + r ^ (a - b) ≤ r ^ a) :
    r ^ (m - a) + r ^ (m - b) ≤ r ^ m := by
  have hr0 : (0 : ℝ) ≤ r ^ (m - a) := pow_nonneg (by linarith) _
  have heq1 : m - b = (m - a) + (a - b) := by omega
  have heq2 : m = (m - a) + a := by omega
  calc r ^ (m - a) + r ^ (m - b)
      = r ^ (m - a) * (1 + r ^ (a - b)) := by rw [heq1, pow_add]; ring
    _ ≤ r ^ (m - a) * r ^ a := mul_le_mul_of_nonneg_left hchar hr0
    _ = r ^ m := by rw [← pow_add, ← heq2]

private theorem two_mul_pow_le_pow {r : ℝ} (hr : 1 ≤ r) {m a : ℕ} (ha : a ≤ m)
    (hchar : (2 : ℝ) ≤ r ^ a) :
    2 * r ^ (m - a) ≤ r ^ m := by
  have hr0 : (0 : ℝ) ≤ r ^ (m - a) := pow_nonneg (by linarith) _
  have heq : m = (m - a) + a := by omega
  calc 2 * r ^ (m - a) = r ^ (m - a) * 2 := by ring
    _ ≤ r ^ (m - a) * r ^ a := mul_le_mul_of_nonneg_left hchar hr0
    _ = r ^ m := by rw [← pow_add, ← heq]

/-! ### Structural Cardinality Drops and Reusable $2$-Branch Analysis -/

section TreeBounds

variable {α : Type*} [DecidableEq α]

private theorem card_removeSetFamily_add_degree_le {F : Finset (Finset α)} {x : α} {S : Finset α}
    (hxS : x ∈ S) :
    (removeSetFamily F S).card + degree F x ≤ F.card := by
  refine card_removeSetFamily_add_le (neighbor_subset F x) ?_
  rw [Finset.disjoint_left]
  intro T hTN hTrem
  exact Finset.disjoint_left.mp (mem_removeSetFamily.mp hTrem).2 hxS (mem_neighbor.mp hTN).2

private theorem card_removeSetFamily_add_degree_add_degreeOut_le {F : Finset (Finset α)}
    {x y : α} {S : Finset α} (hxS : x ∈ S) (hyS : y ∈ S) :
    (removeSetFamily F S).card + (degree F x + degreeOut F x y) ≤ F.card := by
  have hdisj_no : Disjoint (neighbor F x) (neighborOut F x y) :=
    disjoint_neighbor_neighborOut F x y
  have hcard : (neighbor F x ∪ neighborOut F x y).card = degree F x + degreeOut F x y := by
    rw [Finset.card_union_of_disjoint hdisj_no]; rfl
  rw [← hcard]
  refine card_removeSetFamily_add_le
    (Finset.union_subset (neighbor_subset F x)
      ((neighborOut_subset_neighbor F x y).trans (neighbor_subset F y))) ?_
  rw [Finset.disjoint_left]
  intro T hTU hTrem
  have hdisjST := (mem_removeSetFamily.mp hTrem).2
  rw [Finset.mem_union] at hTU
  rcases hTU with hNx | hOut
  · exact Finset.disjoint_left.mp hdisjST hxS (mem_neighbor.mp hNx).2
  · exact Finset.disjoint_left.mp hdisjST hyS (mem_neighborOut.mp hOut).2.1

private theorem degree_add_degreeOut_le_card {F : Finset (Finset α)} (x y : α) :
    degree F x + degreeOut F x y ≤ F.card := by
  have hdisj := disjoint_neighbor_neighborOut F x y
  have hsub := Finset.union_subset (neighbor_subset F x)
    ((neighborOut_subset_neighbor F x y).trans (neighbor_subset F y))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at h1
  exact h1

private theorem sdiff_neighbor_subset_ground_sdiff {X : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ T ∈ F, T ⊆ X) {x : α} {S : Finset α}
    (hout0 : ∀ y ∈ partner F x, degreeOut F x y = 0) (hSeq : S = partner F x) :
    ∀ T ∈ F \ neighbor F x, T ⊆ X \ S := by
  intro T hT u huT
  rw [Finset.mem_sdiff] at hT ⊢
  refine ⟨hsub T hT.1 huT, fun huS => ?_⟩
  rw [hSeq] at huS
  have hzero := hout0 u huS
  by_cases hxT : x ∈ T
  · exact hT.2 (mem_neighbor.mpr ⟨hT.1, hxT⟩)
  · have hpos : 0 < degreeOut F x u :=
      Finset.card_pos.mpr ⟨T, mem_neighborOut.mpr ⟨hT.1, huT, hxT⟩⟩
    omega

/-- If `y ∈ X'` has `degree F' y ≤ 1`, then any Algorithm-1 tree `t` on `(X', F')` either is a
single leaf (`t.leaves = 1`) or reduces via Step 4 to a child tree `c` on a well-formed family of
size at most `F'.card - 1` with `t.leaves = c.leaves`. -/
private theorem deg_le_one_step {X' : Finset α} {F' : Finset (Finset α)} {t : SearchTree α}
    (ht : IsAlg1Tree X' F' t) (hsub : ∀ T ∈ F', T ⊆ X') {y : α} (hy : y ∈ X')
    (hdy : degree F' y ≤ 1) :
    t.leaves = 1 ∨
      ∃ X'' F'' c, IsAlg1Tree X'' F'' c ∧ (∀ T ∈ F'', T ⊆ X'') ∧
        F''.card + 1 ≤ F'.card ∧ t.leaves = c.leaves ∧
        (∀ P : SearchTree α → Prop,
          (∀ ch c', P (.unary ch c') → P c') → P t → P c) := by
  cases ht with
  | step1 => exact absurd hy (Finset.notMem_empty y)
  | step3 => exact Or.inl rfl
  | @step4 _ _ x S c _ _ hNx hc =>
    right
    have hSN : S ∈ neighbor F' x := hNx ▸ Finset.mem_singleton_self S
    have hlt := card_removeSetFamily_lt_of_mem_nonempty (mem_neighbor.mp hSN).1
      ⟨x, (mem_neighbor.mp hSN).2⟩
    exact ⟨X' \ S, removeSetFamily F' S, c, hc, removeSetFamily_subset_ground hsub S,
      hlt, rfl, fun P hPu hPt => hPu {S} c hPt⟩
  | step5_some _ hmin hd2 => have := hmin y hy; omega
  | step5_none _ hmin hd2 => have := hmin y hy; omega
  | @step6_deg2 _ _ x' _ _ _ _ _ hmin hNx hne =>
    have hdeg2 : degree F' x' = 2 := by rw [degree, hNx, Finset.card_pair hne]
    have := hmin y hy; omega
  | step6_3_2_disj _ hmin hd2 => have := hmin y hy; omega
  | step6_3_2_overlap _ hmin hd2 => have := hmin y hy; omega
  | step6_3_2_all _ hmin hd2 => have := hmin y hy; omega
  | step6_3_3 _ hmin hd2 => have := hmin y hy; omega

/-- Reusable $2$-branch recurrence bound (`main.tex:369-413`):
at a `step6_deg2` node with `F.card = m`, given an inductive leaf bound `r ^ m'` for strictly
smaller families preserving a subtree-hereditary predicate `P`, establishes one of the three exact
$2$-branch recurrences:
- (1) `3 ≤ m` and `leaves ≤ 2 * r ^ (m - 3)`,
- (2) `4 ≤ m` and `leaves ≤ r ^ (m - 2) + r ^ (m - 4)`, or
- (3) `4 ≤ m` and `leaves ≤ 2 * r ^ (m - 4)`. -/
private theorem step6_deg2_recurrence {X : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ T ∈ F, T ⊆ X) {x : α} {S₁ S₂ : Finset α} {l r_tree : SearchTree α}
    {P : SearchTree α → Prop} (hPu : ∀ ch c, P (.unary ch c) → P c)
    (hPl : P l) (hPr : P r_tree) {r : ℝ} (hr : 1 ≤ r)
    (hNx : neighbor F x = {S₁, S₂}) (hne : S₁ ≠ S₂)
    (hy_ex : ∃ y ∈ partner F x, 0 < degreeOut F x y)
    (hl : IsAlg1Tree (X \ S₁) (removeSetFamily F S₁) l)
    (hr_tree : IsAlg1Tree (X \ S₂) (removeSetFamily F S₂) r_tree)
    (ih : ∀ X' F' t', IsAlg1Tree X' F' t' → (∀ T ∈ F', T ⊆ X') → P t' →
      F'.card < F.card → (t'.leaves : ℝ) ≤ r ^ F'.card) :
    (3 ≤ F.card ∧ ((l.leaves + r_tree.leaves : ℕ) : ℝ) ≤ 2 * r ^ (F.card - 3)) ∨
    (4 ≤ F.card ∧ ((l.leaves + r_tree.leaves : ℕ) : ℝ) ≤
      r ^ (F.card - 2) + r ^ (F.card - 4)) ∨
    (4 ≤ F.card ∧ ((l.leaves + r_tree.leaves : ℕ) : ℝ) ≤ 2 * r ^ (F.card - 4)) := by
  obtain ⟨y, hyP, hypos⟩ := hy_ex
  have hyX : y ∈ X := partner_subset_of_subset hsub x hyP
  have hS₁N : S₁ ∈ neighbor F x := hNx ▸ Finset.mem_insert_self S₁ {S₂}
  have hS₂N : S₂ ∈ neighbor F x :=
    hNx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂)
  have hxS₁ : x ∈ S₁ := (mem_neighbor.mp hS₁N).2
  have hxS₂ : x ∈ S₂ := (mem_neighbor.mp hS₂N).2
  have hdegx : degree F x = 2 := by rw [degree, hNx, Finset.card_pair hne]
  have hcard1 : (removeSetFamily F S₁).card + 2 ≤ F.card := by
    rw [← hdegx]; exact card_removeSetFamily_add_degree_le hxS₁
  have hcard2 : (removeSetFamily F S₂).card + 2 ≤ F.card := by
    rw [← hdegx]; exact card_removeSetFamily_add_degree_le hxS₂
  have hcard_total : 2 + degreeOut F x y ≤ F.card := by
    have := degree_add_degreeOut_le_card (F := F) x y; omega
  -- Case 1: degreeOut F x y = 1 (recurrence (1): T(k) ≤ 2 T(k - 3))
  by_cases hout1 : degreeOut F x y = 1
  · left
    have hm3 : 3 ≤ F.card := by omega
    have hbranch : ∀ (S : Finset α) (t : SearchTree α),
        S ∈ neighbor F x → IsAlg1Tree (X \ S) (removeSetFamily F S) t → P t →
        (t.leaves : ℝ) ≤ r ^ (F.card - 3) := by
      intro S t hSN ht hPt
      have hxS : x ∈ S := (mem_neighbor.mp hSN).2
      have hcardS : (removeSetFamily F S).card + 2 ≤ F.card := by
        rw [← hdegx]; exact card_removeSetFamily_add_degree_le hxS
      by_cases hyS : y ∈ S
      · have hdrop : (removeSetFamily F S).card + 3 ≤ F.card := by
          have := card_removeSetFamily_add_degree_add_degreeOut_le (F := F) hxS hyS
          omega
        exact (ih _ _ t ht (removeSetFamily_subset_ground hsub S) hPt (by omega)).trans
          (pow_le_pow_of_le_base hr (by omega))
      · have hyXs : y ∈ X \ S := Finset.mem_sdiff.mpr ⟨hyX, hyS⟩
        have hdy1 : degree (removeSetFamily F S) y ≤ 1 := by
          have hsubN : neighbor (removeSetFamily F S) y ⊆ neighborOut F x y := by
            intro T hT
            rw [mem_neighbor, mem_removeSetFamily] at hT
            refine mem_neighborOut.mpr ⟨hT.1.1, hT.2, fun hxT => ?_⟩
            exact Finset.disjoint_left.mp hT.1.2 hxS hxT
          exact (Finset.card_le_card hsubN).trans (by rw [card_neighborOut]; omega)
        rcases deg_le_one_step ht (removeSetFamily_subset_ground hsub S) hyXs hdy1 with
          hleaf1 | ⟨X'', F'', c, hc, hsub'', hF''le, hcleaves, hPc⟩
        · rw [hleaf1]; simp only [Nat.cast_one]; exact one_le_pow_real hr _
        · rw [hcleaves]
          exact (ih X'' F'' c hc hsub'' (hPc P hPu hPt) (by omega)).trans
            (pow_le_pow_of_le_base hr (by omega))
    have h1 := hbranch S₁ l hS₁N hl hPl
    have h2 := hbranch S₂ r_tree hS₂N hr_tree hPr
    refine ⟨hm3, ?_⟩
    push_cast
    linarith
  -- Case 2: degreeOut F x y ≥ 2
  · have hout2 : 2 ≤ degreeOut F x y := by omega
    have hm4 : 4 ≤ F.card := by omega
    have hyMem : y ∈ S₁ ∨ y ∈ S₂ := by
      obtain ⟨T, hTF, hxT, hyT⟩ := mem_partner.mp hyP
      have hTN : T ∈ neighbor F x := mem_neighbor.mpr ⟨hTF, hxT⟩
      rw [hNx, Finset.mem_insert, Finset.mem_singleton] at hTN
      rcases hTN with rfl | rfl
      · exact Or.inl hyT
      · exact Or.inr hyT
    by_cases hy1 : y ∈ S₁
    · by_cases hy2 : y ∈ S₂
      · -- Sub-case 2: degreeIn F x y = 2 (recurrence (3): T(k) ≤ 2 T(k - 4))
        right; right
        have hdrop1 : (removeSetFamily F S₁).card + 4 ≤ F.card := by
          have := card_removeSetFamily_add_degree_add_degreeOut_le (F := F) hxS₁ hy1; omega
        have hdrop2 : (removeSetFamily F S₂).card + 4 ≤ F.card := by
          have := card_removeSetFamily_add_degree_add_degreeOut_le (F := F) hxS₂ hy2; omega
        have h1 := (ih _ _ l hl (removeSetFamily_subset_ground hsub S₁) hPl (by omega)).trans
          (pow_le_pow_of_le_base hr (b := F.card - 4) (by omega))
        have h2 := (ih _ _ r_tree hr_tree (removeSetFamily_subset_ground hsub S₂) hPr
          (by omega)).trans (pow_le_pow_of_le_base hr (b := F.card - 4) (by omega))
        refine ⟨hm4, ?_⟩
        push_cast
        linarith
      · -- Sub-case 1 (y ∈ S₁, y ∉ S₂): recurrence (2): T(k) ≤ T(k - 2) + T(k - 4)
        right; left
        have hdrop1 : (removeSetFamily F S₁).card + 4 ≤ F.card := by
          have := card_removeSetFamily_add_degree_add_degreeOut_le (F := F) hxS₁ hy1; omega
        have h1 := (ih _ _ l hl (removeSetFamily_subset_ground hsub S₁) hPl (by omega)).trans
          (pow_le_pow_of_le_base hr (b := F.card - 4) (by omega))
        have h2 := (ih _ _ r_tree hr_tree (removeSetFamily_subset_ground hsub S₂) hPr
          (by omega)).trans (pow_le_pow_of_le_base hr (b := F.card - 2) (by omega))
        refine ⟨hm4, ?_⟩
        push_cast
        linarith
    · -- Sub-case 1 (y ∉ S₁, y ∈ S₂): recurrence (2): T(k) ≤ T(k - 2) + T(k - 4)
      have hy2 : y ∈ S₂ := hyMem.resolve_left hy1
      right; left
      have hdrop2 : (removeSetFamily F S₂).card + 4 ≤ F.card := by
        have := card_removeSetFamily_add_degree_add_degreeOut_le (F := F) hxS₂ hy2; omega
      have h1 := (ih _ _ l hl (removeSetFamily_subset_ground hsub S₁) hPl (by omega)).trans
        (pow_le_pow_of_le_base hr (b := F.card - 2) (by omega))
      have h2 := (ih _ _ r_tree hr_tree (removeSetFamily_subset_ground hsub S₂) hPr
        (by omega)).trans (pow_le_pow_of_le_base hr (b := F.card - 4) (by omega))
      refine ⟨hm4, ?_⟩
      push_cast
      linarith

/-! ### Proposition 3.1 (`main_PR_2`): Only $2$-Branches Applied -/

/-- **Proposition 3.1 (`arXiv:1302.5820`, `main_PR_2`, `main.tex:366-414`)**:
If only $2$-branches are applied in Algorithm-1 (`t.MaxBranchDegLe 2`), then the search tree has
at most $1.273^m$ leaves, where $m = |\mathcal{F}|$. -/
theorem leaves_le_of_only_two_branches {X : Finset α} {F : Finset (Finset α)}
    {t : SearchTree α} (ht : IsAlg1Tree X F t) (hsub : ∀ T ∈ F, T ⊆ X)
    (h2 : t.MaxBranchDegLe 2) :
    (t.leaves : ℝ) ≤ (1.273 : ℝ) ^ F.card := by
  have hr : (1 : ℝ) ≤ 1.273 := by norm_num
  induction hn : F.card using Nat.strong_induction_on generalizing X F t with
  | ind m ih =>
    subst hn
    cases ht with
    | step1 => simp only [SearchTree.leaves_emptyGround, Nat.cast_one]; exact one_le_pow_real hr _
    | step3 => simp only [SearchTree.leaves_noSolution, Nat.cast_one]; exact one_le_pow_real hr _
    | @step4 _ _ x S c _ _ hNx hc =>
      have hSN : S ∈ neighbor F x := hNx ▸ Finset.mem_singleton_self S
      have hlt := card_removeSetFamily_lt_of_mem_nonempty (mem_neighbor.mp hSN).1
        ⟨x, (mem_neighbor.mp hSN).2⟩
      exact (ih _ hlt hc (removeSetFamily_subset_ground hsub S) h2 rfl).trans
        (pow_le_pow_of_le_base hr (le_of_lt hlt))
    | @step5_some _ _ x S c _ _ hd2 hout0 hSN hSeq hc =>
      have hSF : S ∈ F := (mem_neighbor.mp hSN).1
      have hlt : (F \ neighbor F x).card < F.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => ?_⟩)
        have : S ∈ F \ neighbor F x := heq.symm ▸ hSF
        exact (Finset.mem_sdiff.mp this).2 hSN
      exact (ih _ hlt hc (sdiff_neighbor_subset_ground_sdiff hsub hout0 hSeq) h2 rfl).trans
        (pow_le_pow_of_le_base hr (le_of_lt hlt))
    | step5_none =>
      simp only [SearchTree.leaves_noSolution, Nat.cast_one]; exact one_le_pow_real hr _
    | @step6_deg2 _ _ x S₁ S₂ l r_tree _ _ hNx hne hy_ex hl hr_tree =>
      have hrec := step6_deg2_recurrence hsub (P := SearchTree.MaxBranchDegLe 2)
        (fun _ _ h => h) h2.2.1 h2.2.2 hr hNx hne hy_ex hl hr_tree
        (fun X' F' t' ht' hsub' hPt' hlt => ih _ hlt ht' hsub' hPt' rfl)
      rw [SearchTree.leaves_branch]
      rcases hrec with ⟨hm3, hle⟩ | ⟨hm4, hle⟩ | ⟨hm4, hle⟩
      · exact hle.trans (two_mul_pow_le_pow hr hm3 (by norm_num))
      · refine hle.trans ?_
        have hsum := add_pow_le_pow hr hm4 (b := 2) (by omega) (by norm_num)
        linarith
      · exact hle.trans (two_mul_pow_le_pow hr hm4 (by norm_num))
    | step6_3_2_disj _ _ hdgt2 => rw [SearchTree.maxBranchDegLe_branch] at h2; omega
    | step6_3_2_overlap _ _ hdgt2 => rw [SearchTree.maxBranchDegLe_branch] at h2; omega
    | step6_3_2_all _ _ hdgt2 => rw [SearchTree.maxBranchDegLe_branch] at h2; omega
    | step6_3_3 _ _ hdgt2 => rw [SearchTree.maxBranchDegLe_branch] at h2; omega

/-! ### Master Inductive Theorem Covering Propositions 3.2 and 3.3 -/

/-- Cardinality drop for `F \ {W', W}` when `W' ∈ F`, `W ∈ F`, and `W' ≠ W`. -/
private theorem card_sdiff_pair_add_two_le {F : Finset (Finset α)} {W W' : Finset α}
    (hWF : W ∈ F) (hW'F : W' ∈ F) (hne : W' ≠ W) :
    (F \ {W', W}).card + 2 ≤ F.card := by
  have hsub : ({W', W} : Finset (Finset α)) ⊆ F := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> assumption
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_pair hne] at hcard
  omega

/-- Master leaf bound for Algorithm-1 (`1.299^m`), parameterized by a subtree-hereditary predicate
`P` so both Proposition 3.2 (`MaxBranchDegLe 3`) and Proposition 3.3 (`True`) follow directly. -/
private theorem leaves_le_master {X : Finset α} {F : Finset (Finset α)} {t : SearchTree α}
    {P : SearchTree α → Prop}
    (hPu : ∀ ch c, P (.unary ch c) → P c)
    (hPb : ∀ d c₁ l c₂ r, P (.branch d c₁ l c₂ r) → P l ∧ P r)
    (ht : IsAlg1Tree X F t) (hsub : ∀ T ∈ F, T ⊆ X) (hP : P t) :
    (t.leaves : ℝ) ≤ (1.299 : ℝ) ^ F.card := by
  have hr : (1 : ℝ) ≤ 1.299 := by norm_num
  induction hn : F.card using Nat.strong_induction_on generalizing X F t with
  | ind m ih =>
    subst hn
    cases ht with
    | step1 => simp only [SearchTree.leaves_emptyGround, Nat.cast_one]; exact one_le_pow_real hr _
    | step3 => simp only [SearchTree.leaves_noSolution, Nat.cast_one]; exact one_le_pow_real hr _
    | @step4 _ _ x S c _ _ hNx hc =>
      have hSN : S ∈ neighbor F x := hNx ▸ Finset.mem_singleton_self S
      have hlt := card_removeSetFamily_lt_of_mem_nonempty (mem_neighbor.mp hSN).1
        ⟨x, (mem_neighbor.mp hSN).2⟩
      exact (ih _ hlt hc (removeSetFamily_subset_ground hsub S) (hPu _ _ hP) rfl).trans
        (pow_le_pow_of_le_base hr (le_of_lt hlt))
    | @step5_some _ _ x S c _ _ _ hout0 hSN hSeq hc =>
      have hSF : S ∈ F := (mem_neighbor.mp hSN).1
      have hlt : (F \ neighbor F x).card < F.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => ?_⟩)
        have : S ∈ F \ neighbor F x := heq.symm ▸ hSF
        exact (Finset.mem_sdiff.mp this).2 hSN
      exact (ih _ hlt hc (sdiff_neighbor_subset_ground_sdiff hsub hout0 hSeq)
        (hPu _ _ hP) rfl).trans (pow_le_pow_of_le_base hr (le_of_lt hlt))
    | step5_none =>
      simp only [SearchTree.leaves_noSolution, Nat.cast_one]; exact one_le_pow_real hr _
    | @step6_deg2 _ _ x S₁ S₂ l r_tree _ _ hNx hne hy_ex hl hr_tree =>
      have ⟨hPl, hPr⟩ := hPb _ _ _ _ _ hP
      have hrec := step6_deg2_recurrence hsub hPu hPl hPr hr hNx hne hy_ex hl hr_tree
        (fun X' F' t' ht' hsub' hPt' hlt => ih _ hlt ht' hsub' hPt' rfl)
      rw [SearchTree.leaves_branch]
      rcases hrec with ⟨hm3, hle⟩ | ⟨hm4, hle⟩ | ⟨hm4, hle⟩
      · exact hle.trans (two_mul_pow_le_pow hr hm3 (by norm_num))
      · refine hle.trans ?_
        have hsum := add_pow_le_pow hr hm4 (b := 2) (by omega) (by norm_num)
        linarith
      · exact hle.trans (two_mul_pow_le_pow hr hm4 (by norm_num))
    | @step6_3_2_disj _ _ x y W W' l r_tree _ _ hdgt2 _ hW' hWdiff _ hl hr_tree =>
      have ⟨hPl, hPr⟩ := hPb _ _ _ _ _ hP
      have hWN : W ∈ neighbor F x := (Finset.mem_sdiff.mp hWdiff).1
      have hWF : W ∈ F := (mem_neighbor.mp hWN).1
      have hxW : x ∈ W := (mem_neighbor.mp hWN).2
      have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
      have hW'F : W' ∈ F := (mem_neighborOut.mp hW'out).1
      have hyW' : y ∈ W' := (mem_neighborOut.mp hW'out).2.1
      have hneWW' : W' ≠ W := fun h => (mem_neighborOut.mp hW'out).2.2 (h ▸ hxW)
      have hout1 : degreeOut F x y = 1 := by rw [← card_neighborOut, hW', Finset.card_singleton]
      have hdrop_l : (removeSetFamily F (W' ∪ W)).card + (degree F x + 1) ≤ F.card := by
        have h1 := card_removeSetFamily_add_degree_add_degreeOut_le (F := F)
          (S := W' ∪ W) (Finset.mem_union_right _ hxW) (Finset.mem_union_left _ hyW')
        omega
      have hdrop_r : (F \ {W', W}).card + 2 ≤ F.card :=
        card_sdiff_pair_add_two_le hWF hW'F hneWW'
      have h1 := (ih _ (by omega) hl (removeSetFamily_subset_ground hsub _) hPl rfl).trans
        (pow_le_pow_of_le_base hr (by omega : (removeSetFamily F (W' ∪ W)).card ≤ F.card - 4))
      have h2 := (ih _ (by omega) hr_tree (fun T hT => hsub T (Finset.sdiff_subset hT))
        hPr rfl).trans (pow_le_pow_of_le_base hr (by omega : (F \ {W', W}).card ≤ F.card - 2))
      have hm4 : 4 ≤ F.card := by omega
      simp only [SearchTree.leaves_branch, Nat.cast_add]
      have hsum := add_pow_le_pow hr hm4 (b := 2) (by omega) (by norm_num)
      linarith
    | @step6_3_2_overlap _ _ x y W W' r_tree _ _ hdgt2 _ hW' hWdiff _ hr_tree =>
      have ⟨_, hPr⟩ := hPb _ _ _ _ _ hP
      have hWN : W ∈ neighbor F x := (Finset.mem_sdiff.mp hWdiff).1
      have hWF : W ∈ F := (mem_neighbor.mp hWN).1
      have hxW : x ∈ W := (mem_neighbor.mp hWN).2
      have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
      have hW'F : W' ∈ F := (mem_neighborOut.mp hW'out).1
      have hneWW' : W' ≠ W := fun h => (mem_neighborOut.mp hW'out).2.2 (h ▸ hxW)
      have hout1 : degreeOut F x y = 1 := by rw [← card_neighborOut, hW', Finset.card_singleton]
      have hm4 : 4 ≤ F.card := by
        have := degree_add_degreeOut_le_card (F := F) x y; omega
      have hdrop_r : (F \ {W', W}).card + 2 ≤ F.card :=
        card_sdiff_pair_add_two_le hWF hW'F hneWW'
      have h1 : (1 : ℝ) ≤ (1.299 : ℝ) ^ (F.card - 4) := one_le_pow_real hr _
      have h2 := (ih _ (by omega) hr_tree (fun T hT => hsub T (Finset.sdiff_subset hT))
        hPr rfl).trans (pow_le_pow_of_le_base hr (by omega : (F \ {W', W}).card ≤ F.card - 2))
      simp only [SearchTree.leaves_branch, SearchTree.leaves_noSolution, Nat.cast_add, Nat.cast_one]
      have hsum := add_pow_le_pow hr hm4 (b := 2) (by omega) (by norm_num)
      linarith
    | @step6_3_2_all _ _ x y W W' l r_tree _ _ hdgt2 _ hW' hdiff hWN hl hr_tree =>
      have ⟨hPl, hPr⟩ := hPb _ _ _ _ _ hP
      have hWF : W ∈ F := (mem_neighbor.mp hWN).1
      have hxW : x ∈ W := (mem_neighbor.mp hWN).2
      have hyW : y ∈ W := by
        by_contra hny
        have : W ∈ neighbor F x \ neighbor F y :=
          Finset.mem_sdiff.mpr ⟨hWN, fun h => hny (mem_neighbor.mp h).2⟩
        rw [hdiff] at this
        exact Finset.notMem_empty W this
      have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
      have hW'F : W' ∈ F := (mem_neighborOut.mp hW'out).1
      have hneWW' : W' ≠ W := fun h => (mem_neighborOut.mp hW'out).2.2 (h ▸ hxW)
      have hout1 : degreeOut F x y = 1 := by rw [← card_neighborOut, hW', Finset.card_singleton]
      have hdrop_l : (removeSetFamily F W).card + (degree F x + 1) ≤ F.card := by
        have h1 := card_removeSetFamily_add_degree_add_degreeOut_le (F := F) hxW hyW
        omega
      have hdrop_r : (F \ {W', W}).card + 2 ≤ F.card :=
        card_sdiff_pair_add_two_le hWF hW'F hneWW'
      have h1 := (ih _ (by omega) hl (removeSetFamily_subset_ground hsub W) hPl rfl).trans
        (pow_le_pow_of_le_base hr (by omega : (removeSetFamily F W).card ≤ F.card - 4))
      have h2 := (ih _ (by omega) hr_tree (fun T hT => hsub T (Finset.sdiff_subset hT))
        hPr rfl).trans (pow_le_pow_of_le_base hr (by omega : (F \ {W', W}).card ≤ F.card - 2))
      have hm4 : 4 ≤ F.card := by omega
      simp only [SearchTree.leaves_branch, Nat.cast_add]
      have hsum := add_pow_le_pow hr hm4 (b := 2) (by omega) (by norm_num)
      linarith
    | @step6_3_3 _ _ x y Z l r_tree hxX hmin hdgt2 hy₀_ex hno1 hyP hymax hZin hl hr_tree =>
      have ⟨hPl, hPr⟩ := hPb _ _ _ _ _ hP
      have hZF : Z ∈ F := (mem_neighborIn.mp hZin).1
      have hxZ : x ∈ Z := (mem_neighborIn.mp hZin).2.1
      have hyZ : y ∈ Z := (mem_neighborIn.mp hZin).2.2
      obtain ⟨y₀, hy₀P, hy₀pos⟩ := hy₀_ex
      have hout_ge1 : 1 ≤ degreeOut F x y := by have := hymax y₀ hy₀P; omega
      have hout_ne1 : degreeOut F x y ≠ 1 := hno1 y hyP
      have hout_ge2 : 2 ≤ degreeOut F x y := by omega
      have hdrop_l : (removeSetFamily F Z).card + (degree F x + 2) ≤ F.card := by
        have := card_removeSetFamily_add_degree_add_degreeOut_le (F := F) hxZ hyZ; omega
      have herase_card : (F.erase Z).card = F.card - 1 := Finset.card_erase_of_mem hZF
      have hsub_r : ∀ T ∈ F.erase Z, T ⊆ X := fun T hT => hsub T (Finset.erase_subset Z F hT)
      by_cases hd3 : degree F x = 3
      · -- Case d = 3, degreeOut ≥ 2 (`main_PR_3`, recurrence (6)):
        -- Removing Z leaves every element in X with degree ≥ 2 and degree(x) = 2,
        -- forcing Step 5 or a 2-branch on (X, F.erase Z)!
        have hm5 : 5 ≤ F.card := by omega
        have hl_bound : (l.leaves : ℝ) ≤ (1.299 : ℝ) ^ (F.card - 5) :=
          (ih _ (by omega) hl (removeSetFamily_subset_ground hsub Z) hPl rfl).trans
            (pow_le_pow_of_le_base hr (by omega))
        have hdeg_r_x : degree (F.erase Z) x = 2 := by
          rw [degree_erase_of_mem hZF hxZ, hd3]
        have hdeg_r_ge2 : ∀ u ∈ X, 2 ≤ degree (F.erase Z) u := by
          intro u hu
          have h1 := hmin u hu
          have h2 := degree_erase_ge F Z u
          omega
        -- Invert the right branch tree `hr_tree : IsAlg1Tree X (F.erase Z) r_tree`
        cases hr_tree with
        | step1 => exact absurd hxX (Finset.notMem_empty x)
        | @step3 _ _ x' hx' _ hd0 =>
          have := hdeg_r_ge2 x' hx'; omega
        | @step4 _ _ x' S' _ hx' _ hNx' =>
          have hd1 : degree (F.erase Z) x' = 1 := by
            rw [← card_neighbor, hNx', Finset.card_singleton]
          have := hdeg_r_ge2 x' hx'; omega
        | @step5_some _ _ x' S' c' hx' hmin' hd2' hout0' hSN' hSeq' hc' =>
          have hcard_c : (F.erase Z \ neighbor (F.erase Z) x').card + 2 ≤ (F.erase Z).card := by
            have hsubN : neighbor (F.erase Z) x' ⊆ F.erase Z := neighbor_subset _ _
            have h1 := Finset.card_sdiff_add_card_eq_card hsubN
            change (F.erase Z \ neighbor (F.erase Z) x').card + degree (F.erase Z) x' =
              (F.erase Z).card at h1
            omega
          have hr_bound : (c'.leaves : ℝ) ≤ (1.299 : ℝ) ^ (F.card - 3) :=
            (ih _ (by omega) hc' (sdiff_neighbor_subset_ground_sdiff hsub_r hout0' hSeq')
              (hPu _ _ hPr) rfl).trans (pow_le_pow_of_le_base hr (by omega))
          simp only [SearchTree.leaves_branch, SearchTree.leaves_unary, Nat.cast_add]
          have hsum := add_pow_le_pow hr hm5 (b := 3) (by omega) (by norm_num)
          linarith
        | step5_none =>
          have hr_bound : (1 : ℝ) ≤ (1.299 : ℝ) ^ (F.card - 3) := one_le_pow_real hr _
          simp only [SearchTree.leaves_branch, SearchTree.leaves_noSolution, Nat.cast_add,
            Nat.cast_one]
          have hsum := add_pow_le_pow hr hm5 (b := 3) (by omega) (by norm_num)
          linarith
        | @step6_deg2 _ _ x' S₁' S₂' l' r' _ _ hNx' hne' hy_ex' hl' hr' =>
          have ⟨hPl', hPr'⟩ := hPb _ _ _ _ _ hPr
          have hrec2 := step6_deg2_recurrence hsub_r hPu hPl' hPr' hr hNx' hne' hy_ex' hl' hr'
            (fun X' F' t' ht' hsub' hPt' hlt => ih _ (by omega) ht' hsub' hPt' rfl)
          simp only [SearchTree.leaves_branch, Nat.cast_add]
          have hr0 : (0 : ℝ) ≤ (1.299 : ℝ) ^ (F.card - 5) := pow_nonneg (by norm_num) _
          have heq5 : F.card = (F.card - 5) + 5 := by omega
          rcases hrec2 with ⟨_, hle2⟩ | ⟨_, hle2⟩ | ⟨_, hle2⟩
          · -- T(m) ≤ T(m - 5) + 2 T(m - 4)
            have hsub4 : (F.erase Z).card - 3 = F.card - 4 := by omega
            have heq4 : F.card - 4 = (F.card - 5) + 1 := by omega
            rw [hsub4, heq4, pow_succ] at hle2
            push_cast at hle2
            calc (l.leaves : ℝ) + ((l'.leaves : ℝ) + (r'.leaves : ℝ))
                ≤ (1.299 : ℝ) ^ (F.card - 5) + 2 * ((1.299 : ℝ) ^ (F.card - 5) * 1.299) := by
                  linarith
              _ = (1.299 : ℝ) ^ (F.card - 5) * (1 + 2 * 1.299) := by ring
              _ ≤ (1.299 : ℝ) ^ (F.card - 5) * (1.299 : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left charPoly_rec6_out1 hr0
              _ = (1.299 : ℝ) ^ F.card := by rw [← pow_add, ← heq5]
          · -- T(m) ≤ 2 T(m - 5) + T(m - 3) (Recurrence (6))
            have hsub3 : (F.erase Z).card - 2 = F.card - 3 := by omega
            have hsub5 : (F.erase Z).card - 4 = F.card - 5 := by omega
            have heq3 : F.card - 3 = (F.card - 5) + 2 := by omega
            rw [hsub3, hsub5, heq3, pow_add] at hle2
            push_cast at hle2
            calc (l.leaves : ℝ) + ((l'.leaves : ℝ) + (r'.leaves : ℝ))
                ≤ (1.299 : ℝ) ^ (F.card - 5) +
                    ((1.299 : ℝ) ^ (F.card - 5) * (1.299 : ℝ) ^ 2 +
                      (1.299 : ℝ) ^ (F.card - 5)) := by linarith
              _ = (1.299 : ℝ) ^ (F.card - 5) * (2 + (1.299 : ℝ) ^ 2) := by ring
              _ ≤ (1.299 : ℝ) ^ (F.card - 5) * (1.299 : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left charPoly_rec6 hr0
              _ = (1.299 : ℝ) ^ F.card := by rw [← pow_add, ← heq5]
          · -- T(m) ≤ 3 T(m - 5)
            have hsub5 : (F.erase Z).card - 4 = F.card - 5 := by omega
            rw [hsub5] at hle2
            push_cast at hle2
            calc (l.leaves : ℝ) + ((l'.leaves : ℝ) + (r'.leaves : ℝ))
                ≤ (1.299 : ℝ) ^ (F.card - 5) + 2 * (1.299 : ℝ) ^ (F.card - 5) := by linarith
              _ = (1.299 : ℝ) ^ (F.card - 5) * 3 := by ring
              _ ≤ (1.299 : ℝ) ^ (F.card - 5) * (1.299 : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left (by norm_num) hr0
              _ = (1.299 : ℝ) ^ F.card := by rw [← pow_add, ← heq5]
        | step6_3_2_disj _ hmin' hdgt2' => have := hmin' x hxX; omega
        | step6_3_2_overlap _ hmin' hdgt2' => have := hmin' x hxX; omega
        | step6_3_2_all _ hmin' hdgt2' => have := hmin' x hxX; omega
        | step6_3_3 _ hmin' hdgt2' => have := hmin' x hxX; omega
      · -- Case d ≥ 4, degreeOut ≥ 2 (`main_PR_4`, recurrence (9): T(k) ≤ T(k - 6) + T(k - 1))
        have hd4 : 4 ≤ degree F x := by omega
        have hm6 : 6 ≤ F.card := by omega
        have h1 := (ih _ (by omega) hl (removeSetFamily_subset_ground hsub Z) hPl rfl).trans
          (pow_le_pow_of_le_base hr (by omega : (removeSetFamily F Z).card ≤ F.card - 6))
        have h2 := (ih _ (by omega) hr_tree hsub_r hPr rfl).trans
          (pow_le_pow_of_le_base hr (by omega : (F.erase Z).card ≤ F.card - 1))
        simp only [SearchTree.leaves_branch, Nat.cast_add]
        have hsum := add_pow_le_pow hr hm6 (b := 1) (by omega) (by norm_num)
        linarith

/-! ### Propositions 3.2 and 3.3 (`main_PR_3`, `main_PR_4`) -/

/-- **Proposition 3.2 (`arXiv:1302.5820`, `main_PR_3`, `main.tex:420-472`)**:
If only $d$-branches with $d \le 3$ are applied in Algorithm-1 (`t.MaxBranchDegLe 3`), then the
search tree has at most $1.299^m$ leaves, where $m = |\mathcal{F}|$. -/
theorem leaves_le_of_branches_le_three {X : Finset α} {F : Finset (Finset α)}
    {t : SearchTree α} (ht : IsAlg1Tree X F t) (hsub : ∀ T ∈ F, T ⊆ X)
    (h3 : t.MaxBranchDegLe 3) :
    (t.leaves : ℝ) ≤ (1.299 : ℝ) ^ F.card :=
  leaves_le_master (P := SearchTree.MaxBranchDegLe 3) (fun _ _ h => h)
    (fun _ _ _ _ _ h => ⟨h.2.1, h.2.2⟩) ht hsub h3

/-- **Proposition 3.3 (`arXiv:1302.5820`, `main_PR_4`, `main.tex:476-520`)**:
For every valid Algorithm-1 search tree `t` on a well-formed instance `(X, F)`, the number of
leaves in `t` is at most $1.299^m$, where $m = |\mathcal{F}|$. -/
theorem leaves_le {X : Finset α} {F : Finset (Finset α)} {t : SearchTree α}
    (ht : IsAlg1Tree X F t) (hsub : ∀ T ∈ F, T ⊆ X) :
    (t.leaves : ℝ) ≤ (1.299 : ℝ) ^ F.card :=
  leaves_le_master (P := fun _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) ht hsub trivial

/-! ### Depth, Node Count, and Exact Integer Bounds -/

/-- Every valid Algorithm-1 search tree has depth at most $|\mathcal{F}|$. -/
theorem depth_le {X : Finset α} {F : Finset (Finset α)} {t : SearchTree α}
    (ht : IsAlg1Tree X F t) :
    t.depth ≤ F.card := by
  induction ht with
  | step1 => exact Nat.zero_le _
  | step3 => exact Nat.zero_le _
  | @step4 X F x S c _ _ hNx _ ih =>
    have hSN : S ∈ neighbor F x := hNx ▸ Finset.mem_singleton_self S
    have hlt := card_removeSetFamily_lt_of_mem_nonempty (mem_neighbor.mp hSN).1
      ⟨x, (mem_neighbor.mp hSN).2⟩
    rw [SearchTree.depth_unary]; omega
  | @step5_some X F x S c _ _ _ _ hSN _ _ ih =>
    have hlt : (F \ neighbor F x).card < F.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq => ?_⟩)
      have : S ∈ F \ neighbor F x := heq.symm ▸ (mem_neighbor.mp hSN).1
      exact (Finset.mem_sdiff.mp this).2 hSN
    rw [SearchTree.depth_unary]; omega
  | step5_none => exact Nat.zero_le _
  | @step6_deg2 X F x S₁ S₂ l r _ _ hNx _ _ _ _ ihl ihr =>
    have hS₁ : S₁ ∈ neighbor F x := hNx ▸ Finset.mem_insert_self S₁ {S₂}
    have hS₂ : S₂ ∈ neighbor F x :=
      hNx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂)
    have hlt1 := card_removeSetFamily_lt_of_mem_nonempty (mem_neighbor.mp hS₁).1
      ⟨x, (mem_neighbor.mp hS₁).2⟩
    have hlt2 := card_removeSetFamily_lt_of_mem_nonempty (mem_neighbor.mp hS₂).1
      ⟨x, (mem_neighbor.mp hS₂).2⟩
    rw [SearchTree.depth_branch]; omega
  | @step6_3_2_disj X F x y W W' l r _ _ _ _ hW' _ _ _ _ ihl ihr =>
    have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
    have hW'F : W' ∈ F := (mem_neighborOut.mp hW'out).1
    have hlt1 : (removeSetFamily F (W' ∪ W)).card < F.card := by
      have hsub : removeSetFamily F (W' ∪ W) ⊆ removeSetFamily F W' := by
        rw [removeSetFamily_union]; exact removeSetFamily_subset _ _
      exact (Finset.card_le_card hsub).trans_lt
        (card_removeSetFamily_lt_of_mem_nonempty hW'F ⟨y, (mem_neighborOut.mp hW'out).2.1⟩)
    have hlt2 : (F \ {W', W}).card < F.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq => ?_⟩)
      have : W' ∈ F \ {W', W} := heq.symm ▸ hW'F
      exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self W' {W})
    rw [SearchTree.depth_branch]; omega
  | @step6_3_2_overlap X F x y W W' r _ _ _ _ hW' _ _ _ ihr =>
    have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
    have hW'F : W' ∈ F := (mem_neighborOut.mp hW'out).1
    have hlt2 : (F \ {W', W}).card < F.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq => ?_⟩)
      have : W' ∈ F \ {W', W} := heq.symm ▸ hW'F
      exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self W' {W})
    rw [SearchTree.depth_branch, SearchTree.depth_noSolution]; omega
  | @step6_3_2_all X F x y W W' l r _ _ _ _ hW' _ hWN _ _ ihl ihr =>
    have hW'out : W' ∈ neighborOut F x y := hW' ▸ Finset.mem_singleton_self W'
    have hW'F : W' ∈ F := (mem_neighborOut.mp hW'out).1
    have hlt1 := card_removeSetFamily_lt_of_mem_nonempty (mem_neighbor.mp hWN).1
      ⟨x, (mem_neighbor.mp hWN).2⟩
    have hlt2 : (F \ {W', W}).card < F.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq => ?_⟩)
      have : W' ∈ F \ {W', W} := heq.symm ▸ hW'F
      exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self W' {W})
    rw [SearchTree.depth_branch]; omega
  | @step6_3_3 X F x y Z l r _ _ _ _ _ _ _ hZin _ _ ihl ihr =>
    have hZF : Z ∈ F := (mem_neighborIn.mp hZin).1
    have hlt1 := card_removeSetFamily_lt_of_mem_nonempty hZF ⟨x, (mem_neighborIn.mp hZin).2.1⟩
    have hlt2 : (F.erase Z).card < F.card := Finset.card_erase_lt_of_mem hZF
    rw [SearchTree.depth_branch]; omega

omit [DecidableEq α] in
/-- Any search tree of depth `d` has at most `(d + 1) * leaves` total nodes. -/
theorem nodes_le_depth_succ_mul_leaves (t : SearchTree α) :
    t.nodes ≤ (t.depth + 1) * t.leaves := by
  induction t with
  | emptyGround => simp
  | noSolution => simp
  | unary _ child ih =>
    have h1 := child.one_le_leaves
    rw [SearchTree.nodes_unary, SearchTree.depth_unary, SearchTree.leaves_unary]
    nlinarith
  | branch _ _ left _ right ihl ihr =>
    have hl1 := left.one_le_leaves
    have hr1 := right.one_le_leaves
    have hdl : left.depth ≤ max left.depth right.depth := le_max_left _ _
    have hdr : right.depth ≤ max left.depth right.depth := le_max_right _ _
    rw [SearchTree.nodes_branch, SearchTree.depth_branch, SearchTree.leaves_branch]
    nlinarith

/-- Total node count of an Algorithm-1 search tree is at most `(m + 1) * t.leaves`. -/
theorem nodes_le_mul_leaves {X : Finset α} {F : Finset (Finset α)} {t : SearchTree α}
    (ht : IsAlg1Tree X F t) :
    t.nodes ≤ (F.card + 1) * t.leaves :=
  (nodes_le_depth_succ_mul_leaves t).trans
    (Nat.mul_le_mul_right t.leaves (Nat.add_le_add_right (depth_le ht) 1))

/-- Exact natural-number leaf bound: `t.leaves ≤ 1299 ^ m / 1000 ^ m`. -/
theorem leaves_le_nat_bound {X : Finset α} {F : Finset (Finset α)} {t : SearchTree α}
    (ht : IsAlg1Tree X F t) (hsub : ∀ T ∈ F, T ⊆ X) :
    t.leaves ≤ 1299 ^ F.card / 1000 ^ F.card := by
  have hreal : (t.leaves : ℝ) ≤ ((1299 : ℝ) / 1000) ^ F.card := by
    have h1 := leaves_le ht hsub
    norm_num at h1 ⊢
    exact h1
  rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (1000 : ℝ) ^ F.card)] at hreal
  have hnat : t.leaves * 1000 ^ F.card ≤ 1299 ^ F.card := by
    exact_mod_cast hreal
  exact Nat.le_div_iff_mul_le (by positivity) |>.mpr hnat

/-- Real-valued total node bound: `(t.nodes : ℝ) ≤ (m + 1) * 1.299 ^ m`. -/
theorem nodes_le {X : Finset α} {F : Finset (Finset α)} {t : SearchTree α}
    (ht : IsAlg1Tree X F t) (hsub : ∀ T ∈ F, T ⊆ X) :
    (t.nodes : ℝ) ≤ (F.card + 1 : ℝ) * (1.299 : ℝ) ^ F.card := by
  have h1 : (t.nodes : ℝ) ≤ ((F.card + 1 : ℕ) : ℝ) * (t.leaves : ℝ) := by
    exact_mod_cast nodes_le_mul_leaves ht
  have h2 := leaves_le ht hsub
  push_cast at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Exact natural-number total node bound:
`t.nodes ≤ (m + 1) * (1299 ^ m / 1000 ^ m)`. -/
theorem nodes_le_nat_bound {X : Finset α} {F : Finset (Finset α)} {t : SearchTree α}
    (ht : IsAlg1Tree X F t) (hsub : ∀ T ∈ F, T ⊆ X) :
    t.nodes ≤ (F.card + 1) * (1299 ^ F.card / 1000 ^ F.card) :=
  (nodes_le_mul_leaves ht).trans (Nat.mul_le_mul_left _ (leaves_le_nat_bound ht hsub))

end TreeBounds

end Papers.arxiv_1302_5820
