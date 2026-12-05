module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1303_1039.SubcubicCase2Surgery

/-!
# Case 2 Interval Edge Colorings for Subcubic Outerplanar Graphs

Formalizes the two Case 2 coloring steps in the proof of Theorem 1 in
Section 2 of Petros A. Petrosyan's *On interval edge-colorings of outerplanar graphs*
(`arXiv:1303.1039`, 2013-03-05):

- `case2_oddCycle_coloring`: when the `(3, 2, 3)`-triangle contraction `case2ContractGraph` is
  an odd cycle, `G` admits a normalized interval `4`-coloring.
- `case2_extend_coloring`: any normalized interval `t`-coloring (`2 ≤ t ≤ 4`) of
  `case2ContractGraph` extends to a normalized interval `t'`-coloring of `G` with `1 ≤ t' ≤ 4`.

## Main declarations

- `case2_oddCycle_coloring`, `case2_extend_coloring`.

## Source correspondence

- `article.tex` (Section 2, proof of Theorem 1 `\label{mytheorem1}`,
  Case 2, lines 288–312).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Shared Case-2 Neighborhood and Order-Connected Helpers -/

section Case2Helpers

private lemma ordConnected_pair_of_succ (a : ℕ) : ({a, a + 1} : Set ℕ).OrdConnected := by
  rw [show ({a, a + 1} : Set ℕ) = Set.Icc a (a + 1) by ext k; simp; omega]
  exact Set.ordConnected_Icc

private lemma ordConnected_triple_of_succ (a : ℕ) :
    ({a, a + 1, a + 2} : Set ℕ).OrdConnected := by
  rw [show ({a, a + 1, a + 2} : Set ℕ) = Set.Icc a (a + 2) by ext k; simp; omega]
  exact Set.ordConnected_Icc

private lemma ordConnected_pair_swap {c₀ cx cy : ℕ}
    (h : (cx = c₀ ∧ cy = c₀ + 1) ∨ (cx = c₀ + 1 ∧ cy = c₀)) :
    ({cx, cy} : Set ℕ).OrdConnected := by
  have heq : ({cx, cy} : Set ℕ) = Set.Icc c₀ (c₀ + 1) := by
    ext k; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rw [heq]; exact Set.ordConnected_Icc

private lemma ordConnected_extend_triple {c₀ cx cy : ℕ} (hc₀ : 1 ≤ c₀)
    (h : (cx = c₀ ∧ cy = c₀ + 1) ∨ (cx = c₀ + 1 ∧ cy = c₀)) :
    ({cx, cy, if c₀ = 1 then 3 else c₀ - 1} : Set ℕ).OrdConnected := by
  by_cases hc1 : c₀ = 1
  · have heq : ({cx, cy, if c₀ = 1 then 3 else c₀ - 1} : Set ℕ) = Set.Icc 1 3 := by
      ext k; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [hc1, ↓reduceIte] <;> omega
    rw [heq]; exact Set.ordConnected_Icc
  · have heq : ({cx, cy, if c₀ = 1 then 3 else c₀ - 1} : Set ℕ) =
        Set.Icc (c₀ - 1) (c₀ + 1) := by
      ext k; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [hc1, ↓reduceIte] <;> omega
    rw [heq]; exact Set.ordConnected_Icc

private lemma mem_compl_triple_iff {V : Type*} {u v w z : V} :
    z ∈ ({u, v, w}ᶜ : Set V) ↔ z ≠ u ∧ z ≠ v ∧ z ≠ w := by
  simp [not_or]

private lemma notMem_triple_finset_iff {V : Type*} [DecidableEq V] {u v w z : V} :
    z ∉ ({u, v, w} : Finset V) ↔ z ≠ u ∧ z ≠ v ∧ z ≠ w := by
  simp [Finset.mem_insert, Finset.mem_singleton, not_or]

private lemma adj_u_x_of_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w x : V}
    (hnu : G.neighborFinset u = {v, w, x}) : G.Adj u x :=
  (G.mem_neighborFinset u x).mp (by rw [hnu]; simp)

private lemma adj_w_y_of_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w y : V}
    (hnw : G.neighborFinset w = {u, v, y}) : G.Adj w y :=
  (G.mem_neighborFinset w y).mp (by rw [hnw]; simp)

private lemma adj_u_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w x z : V} (hnu : G.neighborFinset u = {v, w, x}) :
    G.Adj u z ↔ z = v ∨ z = w ∨ z = x := by
  rw [← G.mem_neighborFinset, hnu, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

private lemma adj_v_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w z : V} (hnv : G.neighborFinset v = {u, w}) :
    G.Adj v z ↔ z = u ∨ z = w := by
  rw [← G.mem_neighborFinset, hnv, Finset.mem_insert, Finset.mem_singleton]

private lemma adj_w_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w y z : V} (hnw : G.neighborFinset w = {u, v, y}) :
    G.Adj w z ↔ z = u ∨ z = v ∨ z = y := by
  rw [← G.mem_neighborFinset, hnw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

private lemma adj_compl_cases {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w x y : V}
    (hnv : G.neighborFinset v = {u, w})
    (hnu : G.neighborFinset u = {v, w, x})
    (hnw : G.neighborFinset w = {u, v, y})
    {p : ({u, v, w}ᶜ : Set V)} {z : V} (hz : G.Adj p.1 z) :
    (z = u ∧ p.1 = x) ∨ (z = w ∧ p.1 = y) ∨
      ∃ hz' : z ∈ ({u, v, w}ᶜ : Set V),
        (case2ContractGraph G u v w x y).Adj (some p) (some ⟨z, hz'⟩) := by
  have hp := mem_compl_triple_iff.mp p.2
  by_cases hzu : z = u
  · subst z
    rcases (adj_u_iff hnu).mp hz.symm with h | h | h
    · exact absurd h hp.2.1
    · exact absurd h hp.2.2
    · exact Or.inl ⟨rfl, h⟩
  · by_cases hzv : z = v
    · subst z
      rcases (adj_v_iff hnv).mp hz.symm with h | h
      · exact absurd h hp.1
      · exact absurd h hp.2.2
    · by_cases hzw : z = w
      · subst z
        rcases (adj_w_iff hnw).mp hz.symm with h | h | h
        · exact absurd h hp.1
        · exact absurd h hp.2.1
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · have hzc : z ∈ ({u, v, w}ᶜ : Set V) := mem_compl_triple_iff.mpr ⟨hzu, hzv, hzw⟩
        exact Or.inr (Or.inr ⟨hzc, case2ContractGraph_adj_some_some.mpr hz⟩)

private lemma adj_cases_all {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w x y : V}
    (hnv : G.neighborFinset v = {u, w})
    (hnu : G.neighborFinset u = {v, w, x})
    (hnw : G.neighborFinset w = {u, v, y})
    {a b : V} (hab : G.Adj a b) :
    ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∨
    ((a = v ∧ b = w) ∨ (a = w ∧ b = v)) ∨
    ((a = u ∧ b = w) ∨ (a = w ∧ b = u)) ∨
    ((a = u ∧ b = x) ∨ (a = x ∧ b = u)) ∨
    ((a = w ∧ b = y) ∨ (a = y ∧ b = w)) ∨
    (a ∈ ({u, v, w}ᶜ : Set V) ∧ b ∈ ({u, v, w}ᶜ : Set V)) := by
  by_cases ha : a ∈ ({u, v, w}ᶜ : Set V)
  · rcases adj_compl_cases hnv hnu hnw (p := ⟨a, ha⟩) hab with
      ⟨hbu, hax⟩ | ⟨hbw, hay⟩ | ⟨hb, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hax, hbu⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hay, hbw⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))))
  · rw [mem_compl_triple_iff] at ha
    push Not at ha
    by_cases hau : a = u
    · rcases (adj_u_iff hnu).mp (hau ▸ hab) with h | h | h
      · exact Or.inl (Or.inl ⟨hau, h⟩)
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hau, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hau, h⟩))))
    · by_cases hav : a = v
      · rcases (adj_v_iff hnv).mp (hav ▸ hab) with h | h
        · exact Or.inl (Or.inr ⟨hav, h⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨hav, h⟩))
      · have haw : a = w := ha hau hav
        rcases (adj_w_iff hnw).mp (haw ▸ hab) with h | h | h
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨haw, h⟩)))
        · exact Or.inr (Or.inl (Or.inr ⟨haw, h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨haw, h⟩)))))

private lemma eqPair_comm {V : Type*} (a b p q : V) :
    ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) ↔ ((b = p ∧ a = q) ∨ (b = q ∧ a = p)) := by
  tauto

private lemma ite_pair_neg {α V : Type*} [DecidableEq V] {a b : V} (p q : V) {x y : α}
    (h1 : a ≠ p ∨ b ≠ q) (h2 : a ≠ q ∨ b ≠ p) :
    (if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then x else y) = y := by
  refine ite_eq_right_iff.mpr fun hp ↦ ?_
  rcases hp with ⟨hap, hbq⟩ | ⟨haq, hbp⟩
  · exact absurd ⟨hap, hbq⟩ (not_and_or.mpr h1)
  · exact absurd ⟨haq, hbp⟩ (not_and_or.mpr h2)

private lemma ite_pair_pos {α V : Type*} [DecidableEq V] {a b : V} {x y : α} :
    (if (a = a ∧ b = b) ∨ (a = b ∧ b = a) then x else y) = x :=
  ite_eq_left_iff.mpr fun hp ↦ absurd (Or.inl ⟨rfl, rfl⟩) hp

private lemma get_congr_eq {α K : Type*} {H : SimpleGraph α} {c : H.EdgeLabeling K}
    {a₁ a₂ b₁ b₂ : α} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : H.Adj a₁ b₁) (h₂ : H.Adj a₂ b₂) :
    c.get a₁ b₁ h₁ = c.get a₂ b₂ h₂ := by
  subst ha hb; rfl

end Case2Helpers

/-! ### 2. Odd-Cycle Alignment and `cycleGraph` Arithmetic -/

section CycleAlignment

private def cycleGraphShift (n : ℕ) [NeZero n] (a : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun i := i - a
  invFun i := i + a
  left_inv i := sub_add_cancel i a
  right_inv i := add_sub_cancel_right i a
  map_rel_iff' {i j} := by
    simp only [cycleGraph_adj', Equiv.coe_fn_mk, sub_sub_sub_cancel_right]

private def cycleGraphNeg (n : ℕ) [NeZero n] : cycleGraph n ≃g cycleGraph n where
  toFun i := -i
  invFun i := -i
  left_inv := neg_neg
  right_inv := neg_neg
  map_rel_iff' {i j} := by
    simp only [cycleGraph_adj', Equiv.coe_fn_mk, neg_sub_neg]
    exact or_comm

private lemma fin_one_val_odd {k : ℕ} (hk : 1 ≤ k) : (1 : Fin (2 * k + 1)).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_neg_one_val_odd {k : ℕ} (hk : 1 ≤ k) : (-1 : Fin (2 * k + 1)).val = 2 * k := by
  rw [Fin.val_neg]
  split_ifs with h
  · have hv := congrArg Fin.val h
    rw [fin_one_val_odd hk, Fin.val_zero] at hv
    omega
  · rw [fin_one_val_odd hk]
    omega

private lemma cycleGraph_adj_zero_iff {k : ℕ} (hk : 1 ≤ k) {z : Fin (2 * k + 1)} :
    (cycleGraph (2 * k + 1)).Adj 0 z ↔ z = 1 ∨ z = -1 := by
  rw [cycleGraph_adj']
  have h1val : (1 : Fin (2 * k + 1)).val = 1 := fin_one_val_odd hk
  constructor
  · rintro (h | h)
    · right
      rw [zero_sub] at h
      have hneg : -z = 1 := Fin.ext (h.trans h1val.symm)
      exact neg_eq_iff_eq_neg.mp hneg
    · left
      rw [sub_zero] at h
      exact Fin.ext (h.trans h1val.symm)
  · rintro (rfl | rfl)
    · right; rw [sub_zero, h1val]
    · left; rw [zero_sub, neg_neg, h1val]

private lemma align_oddCycle_iso {α : Type*} {H : SimpleGraph α} {k : ℕ} (hk : 1 ≤ k)
    (e : H ≃g cycleGraph (2 * k + 1)) {v₀ v₁ v₂ : α}
    (h01 : H.Adj v₀ v₁) (h02 : H.Adj v₀ v₂) (h12 : v₁ ≠ v₂) :
    ∃ φ : H ≃g cycleGraph (2 * k + 1), φ v₀ = 0 ∧ φ v₁ = 1 ∧ φ v₂ = -1 := by
  let e₁ : H ≃g cycleGraph (2 * k + 1) := e.trans (cycleGraphShift (2 * k + 1) (e v₀))
  have he1_0 : e₁ v₀ = 0 := sub_self (e v₀)
  have hadj1 : (cycleGraph (2 * k + 1)).Adj 0 (e₁ v₁) := by
    rw [← he1_0, e₁.map_adj_iff]
    exact h01
  rcases (cycleGraph_adj_zero_iff hk).mp hadj1 with h1 | hneg1
  · refine ⟨e₁, he1_0, h1, ?_⟩
    have hadj2 : (cycleGraph (2 * k + 1)).Adj 0 (e₁ v₂) := by
      rw [← he1_0, e₁.map_adj_iff]
      exact h02
    rcases (cycleGraph_adj_zero_iff hk).mp hadj2 with h2 | h2
    · exact absurd (e₁.injective (h2.trans h1.symm)) h12.symm
    · exact h2
  · let φ : H ≃g cycleGraph (2 * k + 1) := e₁.trans (cycleGraphNeg (2 * k + 1))
    have hφ0 : φ v₀ = 0 := by simp [φ, cycleGraphNeg, he1_0]
    have hφ1 : φ v₁ = 1 := by simp [φ, cycleGraphNeg, hneg1]
    refine ⟨φ, hφ0, hφ1, ?_⟩
    have hadj2 : (cycleGraph (2 * k + 1)).Adj 0 (φ v₂) := by
      rw [← hφ0, φ.map_adj_iff]
      exact h02
    rcases (cycleGraph_adj_zero_iff hk).mp hadj2 with h2 | h2
    · exact absurd (φ.injective (h2.trans hφ1.symm)) h12.symm
    · exact h2

private lemma val_add_one_of_eq_add_one {k : ℕ} (hk : 1 ≤ k) {p q : Fin (2 * k + 1)}
    (hq0 : q ≠ 0) (heq : q = p + 1) : p.1 + 1 = q.1 := by
  have h1val : (1 : Fin (2 * k + 1)).val = 1 := fin_one_val_odd hk
  have hqval : q.1 = (p.1 + 1) % (2 * k + 1) := by
    rw [heq, Fin.val_add, h1val]
  by_cases htop : p.1 + 1 < 2 * k + 1
  · rw [hqval, Nat.mod_eq_of_lt htop]
  · have htop' : p.1 + 1 = 2 * k + 1 := by omega
    exfalso
    apply hq0
    apply Fin.ext
    rw [hqval, htop', Nat.mod_self, Fin.val_zero]

private lemma cycleGraph_adj_ne_zero {k : ℕ} (hk : 1 ≤ k) {a b : Fin (2 * k + 1)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hadj : (cycleGraph (2 * k + 1)).Adj a b) :
    a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  rw [cycleGraph_adj'] at hadj
  have h1val := fin_one_val_odd hk
  rcases hadj with h | h
  · right
    have heq : a - b = 1 := Fin.ext (h.trans h1val.symm)
    exact val_add_one_of_eq_add_one hk ha (sub_eq_iff_eq_add'.mp heq)
  · left
    have heq : b - a = 1 := Fin.ext (h.trans h1val.symm)
    exact val_add_one_of_eq_add_one hk hb (sub_eq_iff_eq_add'.mp heq)

private lemma cycleGraph_adj_of_val_succ {k : ℕ} {a b : Fin (2 * k + 1)}
    (h : a.1 + 1 = b.1) : (cycleGraph (2 * k + 1)).Adj a b := by
  rw [cycleGraph_adj']
  right
  have hle : a ≤ b := Fin.le_def.mpr (by omega)
  rw [Fin.sub_val_of_le hle]
  omega

end CycleAlignment

/-! ### 3. Case 2a: Odd Cycle Contraction Coloring (`case2_oddCycle_coloring`) -/

section Case2OddCycle

private noncomputable def case2OddFun {V : Type*} [DecidableEq V]
    (u v w x y : V) (idx : V → ℕ) (a b : V) : ℕ :=
  if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 2
  else if (a = v ∧ b = w) ∨ (a = w ∧ b = v) then 1
  else if (a = u ∧ b = w) ∨ (a = w ∧ b = u) then 3
  else if (a = u ∧ b = x) ∨ (a = x ∧ b = u) then 4
  else if (a = w ∧ b = y) ∨ (a = y ∧ b = w) then 2
  else if min (idx a) (idx b) % 2 = 1 then 3 else 2

private lemma case2OddFun_symm {V : Type*} [DecidableEq V]
    (u v w x y : V) (idx : V → ℕ) (a b : V) :
    case2OddFun u v w x y idx a b = case2OddFun u v w x y idx b a := by
  dsimp only [case2OddFun]
  simp only [eqPair_comm _ _ u v, eqPair_comm _ _ v w, eqPair_comm _ _ u w,
    eqPair_comm _ _ u x, eqPair_comm _ _ w y, min_comm (idx a) (idx b)]

private noncomputable def case2OddSym2Color {V : Type*} [DecidableEq V]
    (u v w x y : V) (idx : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨case2OddFun u v w x y idx, case2OddFun_symm u v w x y idx⟩

private lemma case2OddSym2Color_apply {V : Type*} [DecidableEq V]
    (u v w x y : V) (idx : V → ℕ) (a b : V) :
    case2OddSym2Color u v w x y idx s(a, b) = case2OddFun u v w x y idx a b :=
  rfl

private lemma case2OddSym2Color_uv {V : Type*} [DecidableEq V]
    (u v w x y : V) (idx : V → ℕ) :
    case2OddSym2Color u v w x y idx s(u, v) = 2 := by
  rw [case2OddSym2Color_apply]; dsimp only [case2OddFun]
  exact ite_pair_pos

private lemma case2OddSym2Color_vw {V : Type*} [DecidableEq V]
    {u v w x y : V} (idx : V → ℕ) (huv : u ≠ v) (huw : u ≠ w) :
    case2OddSym2Color u v w x y idx s(v, w) = 1 := by
  rw [case2OddSym2Color_apply]; dsimp only [case2OddFun]
  rw [ite_pair_neg u v (Or.inl huv.symm) (Or.inr huw.symm)]
  exact ite_pair_pos

private lemma case2OddSym2Color_uw {V : Type*} [DecidableEq V]
    {u v w x y : V} (idx : V → ℕ) (huv : u ≠ v) (hvw : v ≠ w) :
    case2OddSym2Color u v w x y idx s(u, w) = 3 := by
  rw [case2OddSym2Color_apply]; dsimp only [case2OddFun]
  rw [ite_pair_neg u v (Or.inr hvw.symm) (Or.inl huv)]
  rw [ite_pair_neg v w (Or.inl huv) (Or.inr hvw.symm)]
  exact ite_pair_pos

private lemma case2OddSym2Color_ux {V : Type*} [DecidableEq V]
    {u v w x y : V} (idx : V → ℕ) (huv : u ≠ v) (huw : u ≠ w)
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) :
    case2OddSym2Color u v w x y idx s(u, x) = 4 := by
  rw [case2OddSym2Color_apply]; dsimp only [case2OddFun]
  rw [ite_pair_neg u v (Or.inr hxv) (Or.inr hxu)]
  rw [ite_pair_neg v w (Or.inl huv) (Or.inl huw)]
  rw [ite_pair_neg u w (Or.inr hxw) (Or.inr hxu)]
  exact ite_pair_pos

private lemma case2OddSym2Color_wy {V : Type*} [DecidableEq V]
    {u v w x y : V} (idx : V → ℕ) (huw : u ≠ w)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w) :
    case2OddSym2Color u v w x y idx s(w, y) = 2 := by
  rw [case2OddSym2Color_apply]; dsimp only [case2OddFun]
  rw [ite_pair_neg u v (Or.inl huw.symm) (Or.inr hyu)]
  rw [ite_pair_neg v w (Or.inr hyw) (Or.inr hyv)]
  rw [ite_pair_neg u w (Or.inl huw.symm) (Or.inr hyu)]
  rw [ite_pair_neg u x (Or.inl huw.symm) (Or.inr hyu)]
  exact ite_pair_pos

private lemma case2OddSym2Color_compl {V : Type*} [DecidableEq V]
    {u v w x y a b : V} (idx : V → ℕ)
    (ha : a ∈ ({u, v, w}ᶜ : Set V)) (hb : b ∈ ({u, v, w}ᶜ : Set V)) :
    case2OddSym2Color u v w x y idx s(a, b) =
      if min (idx a) (idx b) % 2 = 1 then 3 else 2 := by
  have ha' := mem_compl_triple_iff.mp ha
  have hb' := mem_compl_triple_iff.mp hb
  rw [case2OddSym2Color_apply]; dsimp only [case2OddFun]
  rw [ite_pair_neg u v (Or.inl ha'.1) (Or.inl ha'.2.1)]
  rw [ite_pair_neg v w (Or.inl ha'.2.1) (Or.inl ha'.2.2)]
  rw [ite_pair_neg u w (Or.inl ha'.1) (Or.inl ha'.2.2)]
  rw [ite_pair_neg u x (Or.inl ha'.1) (Or.inr hb'.1)]
  exact ite_pair_neg w y (Or.inl ha'.2.2) (Or.inr hb'.2.2)

private lemma oddCycle_fin_preimage_some {V : Type*} {G : SimpleGraph V} {u v w x y : V}
    {k : ℕ} (φ : case2ContractGraph G u v w x y ≃g cycleGraph (2 * k + 1))
    (hφ0 : φ none = 0) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * k) :
    ∃ q : ({u, v, w}ᶜ : Set V), φ (some q) = ⟨i, by omega⟩ := by
  let t : Fin (2 * k + 1) := ⟨i, by omega⟩
  have ht0 : t ≠ 0 := by
    intro h
    have hv : (t : Fin (2 * k + 1)).val = (0 : Fin (2 * k + 1)).val := congrArg Fin.val h
    change i = 0 at hv
    omega
  cases hpre : φ.symm t with
  | none =>
    exfalso
    apply ht0
    calc t = φ (φ.symm t) := (φ.apply_symm_apply t).symm
      _ = φ none := by rw [hpre]
      _ = 0 := hφ0
  | some q =>
    refine ⟨q, ?_⟩
    calc φ (some q) = φ (φ.symm t) := by rw [hpre]
      _ = t := φ.apply_symm_apply t

/-- **Case 2a (odd cycle base).** Under the Case 2 `(3, 2, 3)`-triangle hypotheses, if the
contracted graph `case2ContractGraph G u v w x y` is an odd cycle, then `G` admits a normalized
interval `4`-coloring. -/
theorem case2_oddCycle_coloring
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w x y : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hx_not : x ∉ ({u, v, w} : Finset V)) (hy_not : y ∉ ({u, v, w} : Finset V))
    (hxy_ne : x ≠ y)
    (hnv : G.neighborFinset v = {u, w})
    (hnu : G.neighborFinset u = {v, w, x})
    (hnw : G.neighborFinset w = {u, v, y})
    (hodd : IsOddCycle (case2ContractGraph G u v w x y)) :
    ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring 4 c := by
  let H := case2ContractGraph G u v w x y
  have huv_ne : u ≠ v := huv.ne
  have hvw_ne : v ≠ w := hvw.ne
  have huw_ne : u ≠ w := huw.ne
  have hx'ne : x ≠ u ∧ x ≠ v ∧ x ≠ w := notMem_triple_finset_iff.mp hx_not
  have hy'ne : y ≠ u ∧ y ≠ v ∧ y ≠ w := notMem_triple_finset_iff.mp hy_not
  have hx_mem : x ∈ ({u, v, w}ᶜ : Set V) := mem_compl_triple_iff.mpr hx'ne
  have hy_mem : y ∈ ({u, v, w}ᶜ : Set V) := mem_compl_triple_iff.mpr hy'ne
  let x' : ({u, v, w}ᶜ : Set V) := ⟨x, hx_mem⟩
  let y' : ({u, v, w}ᶜ : Set V) := ⟨y, hy_mem⟩
  have hx'y'_ne : (some x' : Option ({u, v, w}ᶜ : Set V)) ≠ some y' := by
    intro h; exact hxy_ne (congrArg Subtype.val (Option.some.inj h))
  have hux : G.Adj u x := adj_u_x_of_neighborFinset hnu
  have hwy : G.Adj w y := adj_w_y_of_neighborFinset hnw
  obtain ⟨k, hk, ⟨e⟩⟩ := isOddCycle_iff.mp hodd
  obtain ⟨φ, hφ0, hφ1, hφneg1⟩ := align_oddCycle_iso hk e
    (case2ContractGraph_adj_none_some.mpr (Or.inl rfl))
    (case2ContractGraph_adj_none_some.mpr (Or.inr rfl))
    hx'y'_ne
  let idx : V → ℕ := fun z ↦
    if hz : z ∈ ({u, v, w}ᶜ : Set V) then (φ (some ⟨z, hz⟩)).1 else 0
  have hidx_val : ∀ (p : ({u, v, w}ᶜ : Set V)), idx p.1 = (φ (some p)).1 := fun p ↦ by
    dsimp only [idx]
    split_ifs with hp
    · rfl
    · exact absurd p.2 hp
  have hidx_bounds : ∀ (p : ({u, v, w}ᶜ : Set V)),
      1 ≤ (φ (some p)).1 ∧ (φ (some p)).1 ≤ 2 * k := fun p ↦ by
    have hlt := (φ (some p)).isLt
    have hne0 : φ (some p) ≠ 0 := by
      intro h; exact Option.some_ne_none p (φ.injective (h.trans hφ0.symm))
    have hpos : 0 < (φ (some p)).1 := Nat.pos_of_ne_zero fun hz ↦ hne0 (Fin.ext hz)
    exact ⟨hpos, by omega⟩
  have hidx_x : (φ (some x')).1 = 1 := by rw [hφ1, fin_one_val_odd hk]
  have hidx_y : (φ (some y')).1 = 2 * k := by rw [hφneg1, fin_neg_one_val_odd hk]
  let f : Sym2 V → ℕ := case2OddSym2Color u v w x y idx
  have hf_uv : f s(u, v) = 2 := case2OddSym2Color_uv u v w x y idx
  have hf_vw : f s(v, w) = 1 := case2OddSym2Color_vw idx huv_ne huw_ne
  have hf_uw : f s(u, w) = 3 := case2OddSym2Color_uw idx huv_ne hvw_ne
  have hf_ux : f s(u, x) = 4 :=
    case2OddSym2Color_ux idx huv_ne huw_ne hx'ne.1 hx'ne.2.1 hx'ne.2.2
  have hf_wy : f s(w, y) = 2 :=
    case2OddSym2Color_wy idx huw_ne hy'ne.1 hy'ne.2.1 hy'ne.2.2
  have hcomp_nbr : ∀ (p : ({u, v, w}ᶜ : Set V)),
      (∃ (a₁ a₂ : V), a₁ ≠ a₂ ∧ G.Adj p.1 a₁ ∧ G.Adj p.1 a₂ ∧
        f s(p.1, a₁) ≠ f s(p.1, a₂) ∧
        (∀ a : V, G.Adj p.1 a → a = a₁ ∨ a = a₂) ∧
        ({f s(p.1, a₁), f s(p.1, a₂)} : Set ℕ).OrdConnected) := fun p ↦ by
    obtain ⟨hp1, hp2k⟩ := hidx_bounds p
    by_cases hp_one : (φ (some p)).1 = 1
    · have hpx' : p = x' := by
        apply Option.some.inj
        apply φ.injective
        apply Fin.ext
        rw [hp_one, hidx_x]
      have hpx : p.1 = x := congrArg Subtype.val hpx'
      obtain ⟨q, hq⟩ := oddCycle_fin_preimage_some φ hφ0 (i := 2) (by omega) (by omega)
      have hxq_H : H.Adj (some x') (some q) := by
        rw [← φ.map_adj_iff, hφ1, hq]
        exact cycleGraph_adj_of_val_succ (by rw [fin_one_val_odd hk])
      have hxq : G.Adj x q.1 := case2ContractGraph_adj_some_some.mp hxq_H
      have hq_ne_u : u ≠ q.1 := (mem_compl_triple_iff.mp q.2).1.symm
      have hf_xq : f s(x, q.1) = 3 := by
        dsimp only [f]
        rw [case2OddSym2Color_compl idx hx_mem q.2, hidx_val x', hidx_x, hidx_val q, hq]
        simp
      refine ⟨u, q.1, hq_ne_u, hpx ▸ hux.symm, hpx ▸ hxq, ?_, ?_, ?_⟩
      · rw [hpx, Sym2.eq_swap, hf_ux, hf_xq]; decide
      · intro a ha
        rw [hpx] at ha
        rcases adj_compl_cases hnv hnu hnw (p := x') ha with
          ⟨hau, _⟩ | ⟨haw, hxy⟩ | ⟨ha_c, ha_H⟩
        · exact Or.inl hau
        · exact absurd hxy hxy_ne
        · right
          have hφa : (cycleGraph (2 * k + 1)).Adj 1 (φ (some ⟨a, ha_c⟩)) := by
            rw [← hφ1, φ.map_adj_iff]
            exact ha_H
          have ha0 : φ (some ⟨a, ha_c⟩) ≠ 0 := by
            intro h; exact Option.some_ne_none ⟨a, ha_c⟩ (φ.injective (h.trans hφ0.symm))
          have h10 : (1 : Fin (2 * k + 1)) ≠ 0 := by
            rw [← hφ1]; intro h; exact Option.some_ne_none x' (φ.injective (h.trans hφ0.symm))
          have ha_val : (φ (some ⟨a, ha_c⟩)).1 = 2 := by
            rcases cycleGraph_adj_ne_zero hk h10 ha0 hφa with h | h
            · rw [fin_one_val_odd hk] at h; omega
            · rw [fin_one_val_odd hk] at h
              have := (hidx_bounds ⟨a, ha_c⟩).1; omega
          have heq_opt : (some ⟨a, ha_c⟩ : Option ({u, v, w}ᶜ : Set V)) = some q :=
            φ.injective (Fin.ext (by rw [ha_val, hq]))
          exact congrArg Subtype.val (Option.some.inj heq_opt)
      · rw [hpx, Sym2.eq_swap, hf_ux, hf_xq]
        simpa [Set.pair_comm] using ordConnected_pair_of_succ 3
    · by_cases hp_last : (φ (some p)).1 = 2 * k
      · have hpy' : p = y' := by
          apply Option.some.inj
          apply φ.injective
          apply Fin.ext
          rw [hp_last, hidx_y]
        have hpy : p.1 = y := congrArg Subtype.val hpy'
        obtain ⟨q, hq⟩ := oddCycle_fin_preimage_some φ hφ0 (i := 2 * k - 1)
          (by omega) (by omega)
        have hyq_H : H.Adj (some y') (some q) := by
          rw [← φ.map_adj_iff, hφneg1, hq]
          exact (cycleGraph_adj_of_val_succ
            (by rw [fin_neg_one_val_odd hk]; dsimp; omega)).symm
        have hyq : G.Adj y q.1 := case2ContractGraph_adj_some_some.mp hyq_H
        have hq_ne_w : w ≠ q.1 := (mem_compl_triple_iff.mp q.2).2.2.symm
        have hf_yq : f s(y, q.1) = 3 := by
          dsimp only [f]
          rw [case2OddSym2Color_compl idx hy_mem q.2, hidx_val y', hidx_y, hidx_val q, hq]
          have hmin : min (2 * k) (2 * k - 1) = 2 * k - 1 := by omega
          dsimp
          rw [hmin]
          have hmod : (2 * k - 1) % 2 = 1 := by omega
          simp [hmod]
        refine ⟨w, q.1, hq_ne_w, hpy ▸ hwy.symm, hpy ▸ hyq, ?_, ?_, ?_⟩
        · rw [hpy, Sym2.eq_swap, hf_wy, hf_yq]; decide
        · intro a ha
          rw [hpy] at ha
          rcases adj_compl_cases hnv hnu hnw (p := y') ha with
            ⟨_, hyx⟩ | ⟨haw, _⟩ | ⟨ha_c, ha_H⟩
          · exact absurd hyx.symm hxy_ne
          · exact Or.inl haw
          · right
            have hφa : (cycleGraph (2 * k + 1)).Adj (-1) (φ (some ⟨a, ha_c⟩)) := by
              rw [← hφneg1, φ.map_adj_iff]
              exact ha_H
            have ha0 : φ (some ⟨a, ha_c⟩) ≠ 0 := by
              intro h; exact Option.some_ne_none ⟨a, ha_c⟩ (φ.injective (h.trans hφ0.symm))
            have hneg0 : (-1 : Fin (2 * k + 1)) ≠ 0 := by
              rw [← hφneg1]
              intro h; exact Option.some_ne_none y' (φ.injective (h.trans hφ0.symm))
            have ha_val : (φ (some ⟨a, ha_c⟩)).1 = 2 * k - 1 := by
              rcases cycleGraph_adj_ne_zero hk hneg0 ha0 hφa with h | h
              · rw [fin_neg_one_val_odd hk] at h
                have := (hidx_bounds ⟨a, ha_c⟩).2; omega
              · rw [fin_neg_one_val_odd hk] at h; omega
            have heq_opt : (some ⟨a, ha_c⟩ : Option ({u, v, w}ᶜ : Set V)) = some q :=
              φ.injective (Fin.ext (by rw [ha_val, hq]))
            exact congrArg Subtype.val (Option.some.inj heq_opt)
        · rw [hpy, Sym2.eq_swap, hf_wy, hf_yq]
          exact ordConnected_pair_of_succ 2
      · have hp_mid : 2 ≤ (φ (some p)).1 ∧ (φ (some p)).1 ≤ 2 * k - 1 := by omega
        have hp_ne_x : p.1 ≠ x := fun h ↦ by
          have hp_eq : p = x' := Subtype.ext h
          apply hp_one; rw [hp_eq, hidx_x]
        have hp_ne_y : p.1 ≠ y := fun h ↦ by
          have hp_eq : p = y' := Subtype.ext h
          apply hp_last; rw [hp_eq, hidx_y]
        obtain ⟨q₁, hq₁⟩ := oddCycle_fin_preimage_some φ hφ0 (i := (φ (some p)).1 - 1)
          (by omega) (by omega)
        obtain ⟨q₂, hq₂⟩ := oddCycle_fin_preimage_some φ hφ0 (i := (φ (some p)).1 + 1)
          (by omega) (by omega)
        have hq₁_ne_q₂ : q₁.1 ≠ q₂.1 := fun h ↦ by
          have hsq : (some q₁ : Option ({u, v, w}ᶜ : Set V)) = some q₂ :=
            congrArg some (Subtype.ext h)
          have hv : (φ (some q₁)).1 = (φ (some q₂)).1 := congrArg (fun z ↦ (φ z).1) hsq
          rw [hq₁, hq₂] at hv; dsimp at hv; omega
        have hpq₁ : G.Adj p.1 q₁.1 := by
          apply case2ContractGraph_adj_some_some.mp
          rw [← φ.map_adj_iff, hq₁]
          exact (cycleGraph_adj_of_val_succ (by dsimp; omega)).symm
        have hpq₂ : G.Adj p.1 q₂.1 := by
          apply case2ContractGraph_adj_some_some.mp
          rw [← φ.map_adj_iff, hq₂]
          exact cycleGraph_adj_of_val_succ rfl
        have hf_pq₁ : f s(p.1, q₁.1) = if ((φ (some p)).1 - 1) % 2 = 1 then 3 else 2 := by
          dsimp only [f]
          rw [case2OddSym2Color_compl idx p.2 q₁.2, hidx_val p, hidx_val q₁, hq₁]
          have hmin : min (φ (some p)).1 ((φ (some p)).1 - 1) = (φ (some p)).1 - 1 := by
            omega
          dsimp; rw [hmin]
        have hf_pq₂ : f s(p.1, q₂.1) = if (φ (some p)).1 % 2 = 1 then 3 else 2 := by
          dsimp only [f]
          rw [case2OddSym2Color_compl idx p.2 q₂.2, hidx_val p, hidx_val q₂, hq₂]
          have hmin : min (φ (some p)).1 ((φ (some p)).1 + 1) = (φ (some p)).1 := by
            omega
          dsimp; rw [hmin]
        have hf_ne : f s(p.1, q₁.1) ≠ f s(p.1, q₂.1) := by
          rw [hf_pq₁, hf_pq₂]
          split_ifs <;> omega
        have hset_pair : ({f s(p.1, q₁.1), f s(p.1, q₂.1)} : Set ℕ) = {2, 3} := by
          rw [hf_pq₁, hf_pq₂]
          by_cases hmod : (φ (some p)).1 % 2 = 1
          · have hmod' : ((φ (some p)).1 - 1) % 2 = 0 := by omega
            simp [hmod, hmod']
          · have hmod' : ((φ (some p)).1 - 1) % 2 = 1 := by omega
            simp [hmod, hmod', Set.pair_comm]
        refine ⟨q₁.1, q₂.1, hq₁_ne_q₂, hpq₁, hpq₂, hf_ne, ?_, ?_⟩
        · intro a ha
          rcases adj_compl_cases hnv hnu hnw (p := p) ha with
            ⟨_, hpx⟩ | ⟨_, hpy⟩ | ⟨ha_c, ha_H⟩
          · exact absurd hpx hp_ne_x
          · exact absurd hpy hp_ne_y
          · have hp0 : φ (some p) ≠ 0 := by
              intro h; exact Option.some_ne_none p (φ.injective (h.trans hφ0.symm))
            have ha0 : φ (some ⟨a, ha_c⟩) ≠ 0 := by
              intro h; exact Option.some_ne_none ⟨a, ha_c⟩ (φ.injective (h.trans hφ0.symm))
            have hφa : (cycleGraph (2 * k + 1)).Adj (φ (some p)) (φ (some ⟨a, ha_c⟩)) :=
              φ.map_adj_iff.mpr ha_H
            rcases cycleGraph_adj_ne_zero hk hp0 ha0 hφa with h | h
            · right
              have heq_opt : (some ⟨a, ha_c⟩ : Option ({u, v, w}ᶜ : Set V)) = some q₂ :=
                φ.injective (Fin.ext (by rw [hq₂]; exact h.symm))
              exact congrArg Subtype.val (Option.some.inj heq_opt)
            · left
              have heq_opt : (some ⟨a, ha_c⟩ : Option ({u, v, w}ᶜ : Set V)) = some q₁ :=
                φ.injective (Fin.ext (by rw [hq₁]; dsimp; omega))
              exact congrArg Subtype.val (Option.some.inj heq_opt)
        · rw [hset_pair]; exact ordConnected_pair_of_succ 2
  refine ⟨EdgeLabeling.ofSym2 G f, IsNormalizedIntervalEdgeColoring.ofSym2 ?_ ?_ ?_ ?_⟩
  · intro z w₁ w₂ h₁ h₂ heq
    by_cases hz : z ∈ ({u, v, w}ᶜ : Set V)
    · obtain ⟨a₁, a₂, _, _, _, hne, hnbrs, _⟩ := hcomp_nbr ⟨z, hz⟩
      rcases hnbrs w₁ h₁ with rfl | rfl <;> rcases hnbrs w₂ h₂ with rfl | rfl
      · rfl
      · exact absurd heq hne
      · exact absurd heq.symm hne
      · rfl
    · rw [mem_compl_triple_iff] at hz
      push Not at hz
      by_cases hzu : z = u
      · subst z
        rcases (adj_u_iff hnu).mp h₁ with hw1 | hw1 | hw1 <;>
          rcases (adj_u_iff hnu).mp h₂ with hw2 | hw2 | hw2 <;>
          rw [hw1, hw2] at heq ⊢ <;>
          simp only [hf_uv, hf_uw, hf_ux] at heq
        all_goals omega
      · by_cases hzv : z = v
        · subst z
          rcases (adj_v_iff hnv).mp h₁ with hw1 | hw1 <;>
            rcases (adj_v_iff hnv).mp h₂ with hw2 | hw2 <;>
            rw [hw1, hw2] at heq ⊢ <;>
            simp only [Sym2.eq_swap, hf_uv, hf_vw] at heq
          all_goals omega
        · have hzw : z = w := hz hzu hzv
          subst z
          rcases (adj_w_iff hnw).mp h₁ with hw1 | hw1 | hw1 <;>
            rcases (adj_w_iff hnw).mp h₂ with hw2 | hw2 | hw2 <;>
            rw [hw1, hw2] at heq ⊢ <;>
            simp only [Sym2.eq_swap, hf_uw, hf_vw, hf_wy] at heq
          all_goals omega
  · intro a b _
    dsimp only [f]
    rw [case2OddSym2Color_apply]
    dsimp only [case2OddFun]
    rw [Set.mem_Icc]
    split_ifs <;> omega
  · intro c hc
    rw [Set.mem_Icc] at hc
    rcases (show c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨v, w, hvw, hf_vw⟩
    · exact ⟨u, v, huv, hf_uv⟩
    · exact ⟨u, w, huw, hf_uw⟩
    · exact ⟨u, x, hux, hf_ux⟩
  · intro z
    by_cases hz : z ∈ ({u, v, w}ᶜ : Set V)
    · obtain ⟨a₁, a₂, _, ha₁, ha₂, _, hnbrs, hord⟩ := hcomp_nbr ⟨z, hz⟩
      have hset : {k : ℕ | ∃ a : V, G.Adj z a ∧ f s(z, a) = k} =
          {f s(z, a₁), f s(z, a₂)} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨a, ha, hk⟩ ↦ ?_, ?_⟩
        · rcases hnbrs a ha with rfl | rfl <;> [exact Or.inl hk.symm; exact Or.inr hk.symm]
        · rintro (rfl | rfl) <;> [exact ⟨a₁, ha₁, rfl⟩; exact ⟨a₂, ha₂, rfl⟩]
      rw [hset]
      exact hord
    · rw [mem_compl_triple_iff] at hz
      push Not at hz
      by_cases hzu : z = u
      · subst z
        have hset : {k : ℕ | ∃ a : V, G.Adj u a ∧ f s(u, a) = k} = {2, 3, 4} := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨a, ha, hk⟩ ↦ ?_, ?_⟩
          · rcases (adj_u_iff hnu).mp ha with ha1 | ha1 | ha1
            · left; rw [ha1] at hk; exact hk.symm.trans hf_uv
            · right; left; rw [ha1] at hk; exact hk.symm.trans hf_uw
            · right; right; rw [ha1] at hk; exact hk.symm.trans hf_ux
          · rintro (rfl | rfl | rfl)
            · exact ⟨v, huv, hf_uv⟩
            · exact ⟨w, huw, hf_uw⟩
            · exact ⟨x, hux, hf_ux⟩
        rw [hset]
        exact ordConnected_triple_of_succ 2
      · by_cases hzv : z = v
        · subst z
          have hset : {k : ℕ | ∃ a : V, G.Adj v a ∧ f s(v, a) = k} = {1, 2} := by
            ext k
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨a, ha, hk⟩ ↦ ?_, ?_⟩
            · rcases (adj_v_iff hnv).mp ha with ha1 | ha1
              · right; rw [ha1, Sym2.eq_swap] at hk; exact hk.symm.trans hf_uv
              · left; rw [ha1] at hk; exact hk.symm.trans hf_vw
            · rintro (rfl | rfl)
              · exact ⟨w, hvw, hf_vw⟩
              · exact ⟨u, huv.symm, by rw [Sym2.eq_swap, hf_uv]⟩
          rw [hset]
          exact ordConnected_pair_of_succ 1
        · have hzw : z = w := hz hzu hzv
          subst z
          have hset : {k : ℕ | ∃ a : V, G.Adj w a ∧ f s(w, a) = k} = {1, 2, 3} := by
            ext k
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨a, ha, hk⟩ ↦ ?_, ?_⟩
            · rcases (adj_w_iff hnw).mp ha with ha1 | ha1 | ha1
              · right; right; rw [ha1, Sym2.eq_swap] at hk; exact hk.symm.trans hf_uw
              · left; rw [ha1, Sym2.eq_swap] at hk; exact hk.symm.trans hf_vw
              · right; left; rw [ha1] at hk; exact hk.symm.trans hf_wy
            · rintro (rfl | rfl | rfl)
              · exact ⟨v, hvw.symm, by rw [Sym2.eq_swap, hf_vw]⟩
              · exact ⟨y, hwy, hf_wy⟩
              · exact ⟨u, huw.symm, by rw [Sym2.eq_swap, hf_uw]⟩
          rw [hset]
          exact ordConnected_triple_of_succ 1

end Case2OddCycle

/-! ### 4. Case 2b: Coloring Extension from Contracted Graph (`case2_extend_coloring`) -/

section Case2Extend

private noncomputable def case2ExtendInner {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v w x y : V) (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ) (a b : V) : ℕ :=
  if ha : a ∈ ({u, v, w}ᶜ : Set V) then
    if hb : b ∈ ({u, v, w}ᶜ : Set V) then
      if hadj : G.Adj a b then
        c'.get (some ⟨a, ha⟩) (some ⟨b, hb⟩) (case2ContractGraph_adj_some_some.mpr hadj)
      else 1
    else 1
  else 1

private lemma case2ExtendInner_symm {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v w x y : V) (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ) (a b : V) :
    case2ExtendInner u v w x y c' a b = case2ExtendInner u v w x y c' b a := by
  dsimp only [case2ExtendInner]
  by_cases ha : a ∈ ({u, v, w}ᶜ : Set V) <;> by_cases hb : b ∈ ({u, v, w}ᶜ : Set V)
  · by_cases hab : G.Adj a b
    · have hba : G.Adj b a := hab.symm
      simp only [ha, hb, hab, hba, ↓reduceDIte]
      exact (EdgeLabeling.get_comm (some ⟨b, hb⟩) (some ⟨a, ha⟩)
        (case2ContractGraph_adj_some_some.mpr hab)).trans (get_congr_eq rfl rfl _ _)
    · have hba : ¬ G.Adj b a := fun h ↦ hab h.symm
      simp [ha, hb, hab, hba]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

private noncomputable def case2ExtendFun {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v w x y : V) (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ) (a b : V) : ℕ :=
  if (a = u ∧ b = x) ∨ (a = x ∧ b = u) then cx
  else if (a = w ∧ b = y) ∨ (a = y ∧ b = w) then cy
  else if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then cy
  else if (a = v ∧ b = w) ∨ (a = w ∧ b = v) then cx
  else if (a = u ∧ b = w) ∨ (a = w ∧ b = u) then mid
  else case2ExtendInner u v w x y c' a b

private lemma case2ExtendFun_symm {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v w x y : V) (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ) (a b : V) :
    case2ExtendFun u v w x y cx cy mid c' a b =
      case2ExtendFun u v w x y cx cy mid c' b a := by
  dsimp only [case2ExtendFun]
  simp only [eqPair_comm _ _ u x, eqPair_comm _ _ w y, eqPair_comm _ _ u v,
    eqPair_comm _ _ v w, eqPair_comm _ _ u w, case2ExtendInner_symm]

private noncomputable def case2ExtendSym2Color {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v w x y : V) (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨case2ExtendFun u v w x y cx cy mid c',
    case2ExtendFun_symm u v w x y cx cy mid c'⟩

private lemma case2ExtendSym2Color_apply {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v w x y : V) (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ) (a b : V) :
    case2ExtendSym2Color u v w x y cx cy mid c' s(a, b) =
      case2ExtendFun u v w x y cx cy mid c' a b :=
  rfl

private lemma case2ExtendSym2Color_ux {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v w x y : V) (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ) :
    case2ExtendSym2Color u v w x y cx cy mid c' s(u, x) = cx := by
  rw [case2ExtendSym2Color_apply]; dsimp only [case2ExtendFun]
  exact ite_pair_pos

private lemma case2ExtendSym2Color_wy {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w x y : V} (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ)
    (huw : u ≠ w) (hyu : y ≠ u) :
    case2ExtendSym2Color u v w x y cx cy mid c' s(w, y) = cy := by
  rw [case2ExtendSym2Color_apply]; dsimp only [case2ExtendFun]
  rw [ite_pair_neg u x (Or.inl huw.symm) (Or.inr hyu)]
  exact ite_pair_pos

private lemma case2ExtendSym2Color_uv {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w x y : V} (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ)
    (huv : u ≠ v) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    case2ExtendSym2Color u v w x y cx cy mid c' s(u, v) = cy := by
  rw [case2ExtendSym2Color_apply]; dsimp only [case2ExtendFun]
  rw [ite_pair_neg u x (Or.inr hxv.symm) (Or.inr huv.symm)]
  rw [ite_pair_neg w y (Or.inr hyv.symm) (Or.inl hyu.symm)]
  exact ite_pair_pos

private lemma case2ExtendSym2Color_vw {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w x y : V} (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hyv : y ≠ v) :
    case2ExtendSym2Color u v w x y cx cy mid c' s(v, w) = cx := by
  rw [case2ExtendSym2Color_apply]; dsimp only [case2ExtendFun]
  rw [ite_pair_neg u x (Or.inl huv.symm) (Or.inr huw.symm)]
  rw [ite_pair_neg w y (Or.inl hvw) (Or.inl hyv.symm)]
  rw [ite_pair_neg u v (Or.inl huv.symm) (Or.inr huw.symm)]
  exact ite_pair_pos

private lemma case2ExtendSym2Color_uw {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w x y : V} (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxw : x ≠ w) (hyu : y ≠ u) :
    case2ExtendSym2Color u v w x y cx cy mid c' s(u, w) = mid := by
  rw [case2ExtendSym2Color_apply]; dsimp only [case2ExtendFun]
  rw [ite_pair_neg u x (Or.inr hxw.symm) (Or.inr huw.symm)]
  rw [ite_pair_neg w y (Or.inl huw) (Or.inl hyu.symm)]
  rw [ite_pair_neg u v (Or.inr hvw.symm) (Or.inl huv)]
  rw [ite_pair_neg v w (Or.inl huv) (Or.inr hvw.symm)]
  exact ite_pair_pos

private lemma case2ExtendSym2Color_compl {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w x y : V} (cx cy mid : ℕ)
    (c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ)
    {p q : ({u, v, w}ᶜ : Set V)} (hpq : G.Adj p.1 q.1) :
    case2ExtendSym2Color u v w x y cx cy mid c' s(p.1, q.1) =
      c'.get (some p) (some q) (case2ContractGraph_adj_some_some.mpr hpq) := by
  have hp := mem_compl_triple_iff.mp p.2
  have hq := mem_compl_triple_iff.mp q.2
  rw [case2ExtendSym2Color_apply]; dsimp only [case2ExtendFun]
  rw [ite_pair_neg u x (Or.inl hp.1) (Or.inr hq.1)]
  rw [ite_pair_neg w y (Or.inl hp.2.2) (Or.inr hq.2.2)]
  rw [ite_pair_neg u v (Or.inl hp.1) (Or.inl hp.2.1)]
  rw [ite_pair_neg v w (Or.inl hp.2.1) (Or.inl hp.2.2)]
  rw [ite_pair_neg u w (Or.inl hp.1) (Or.inl hp.2.2)]
  dsimp only [case2ExtendInner]
  simp [p.2, q.2, hpq]

/-- **Case 2b (coloring extension).** Under the Case 2 `(3, 2, 3)`-triangle hypotheses, any
normalized interval `t`-coloring (`2 ≤ t ≤ 4`) of `case2ContractGraph G u v w x y` extends to a
normalized interval `t'`-coloring of `G` with `1 ≤ t' ≤ 4`. -/
theorem case2_extend_coloring
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w x y : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hx_not : x ∉ ({u, v, w} : Finset V)) (hy_not : y ∉ ({u, v, w} : Finset V))
    (hxy_ne : x ≠ y)
    (hnv : G.neighborFinset v = {u, w})
    (hnu : G.neighborFinset u = {v, w, x})
    (hnw : G.neighborFinset w = {u, v, y})
    {t : ℕ} (ht2 : 2 ≤ t) (ht4 : t ≤ 4)
    {c' : (case2ContractGraph G u v w x y).EdgeLabeling ℕ}
    (hc' : (case2ContractGraph G u v w x y).IsNormalizedIntervalEdgeColoring t c') :
    ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ 4 ∧
      ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring t' c := by
  let H := case2ContractGraph G u v w x y
  have huv_ne : u ≠ v := huv.ne
  have hvw_ne : v ≠ w := hvw.ne
  have huw_ne : u ≠ w := huw.ne
  have hx'ne : x ≠ u ∧ x ≠ v ∧ x ≠ w := notMem_triple_finset_iff.mp hx_not
  have hy'ne : y ≠ u ∧ y ≠ v ∧ y ≠ w := notMem_triple_finset_iff.mp hy_not
  have hx_mem : x ∈ ({u, v, w}ᶜ : Set V) := mem_compl_triple_iff.mpr hx'ne
  have hy_mem : y ∈ ({u, v, w}ᶜ : Set V) := mem_compl_triple_iff.mpr hy'ne
  let x' : ({u, v, w}ᶜ : Set V) := ⟨x, hx_mem⟩
  let y' : ({u, v, w}ᶜ : Set V) := ⟨y, hy_mem⟩
  have hux : G.Adj u x := adj_u_x_of_neighborFinset hnu
  have hwy : G.Adj w y := adj_w_y_of_neighborFinset hnw
  have hdeg_none : H.degree none = 2 := case2ContractGraph_degree_none hx_not hy_not hxy_ne
  obtain ⟨c₀, hc₀1, hc₀t, hinc_none⟩ :=
    hc'.exists_incidentColorSet_eq_pair_of_degree_eq_two hdeg_none
  have hnone_x : H.Adj none (some x') := case2ContractGraph_adj_none_some.mpr (Or.inl rfl)
  have hnone_y : H.Adj none (some y') := case2ContractGraph_adj_none_some.mpr (Or.inr rfl)
  let cx : ℕ := c'.get none (some x') hnone_x
  let cy : ℕ := c'.get none (some y') hnone_y
  have hcx_mem : cx = c₀ ∨ cx = c₀ + 1 := by
    have hm : cx ∈ c'.incidentColorSet none := EdgeLabeling.mem_incidentColorSet_of_adj hnone_x
    rwa [hinc_none, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  have hcy_mem : cy = c₀ ∨ cy = c₀ + 1 := by
    have hm : cy ∈ c'.incidentColorSet none := EdgeLabeling.mem_incidentColorSet_of_adj hnone_y
    rwa [hinc_none, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  have hcx_ne_cy : cx ≠ cy := by
    intro heq
    have hx_eq_y : (some x' : Option ({u, v, w}ᶜ : Set V)) = some y' :=
      isProperEdgeColoring_iff_forall_adj.mp hc'.1 none (some x') (some y') hnone_x hnone_y heq
    exact hxy_ne (congrArg Subtype.val (Option.some.inj hx_eq_y))
  have hcxcy_cases : (cx = c₀ ∧ cy = c₀ + 1) ∨ (cx = c₀ + 1 ∧ cy = c₀) := by
    rcases hcx_mem with h1 | h1 <;> rcases hcy_mem with h2 | h2
    · exact absurd (h1.trans h2.symm) hcx_ne_cy
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hcx_ne_cy
  let mid : ℕ := if c₀ = 1 then 3 else c₀ - 1
  let t' : ℕ := if c₀ = 1 then max t 3 else t
  have ht'_bounds : 1 ≤ t' ∧ t' ≤ 4 := by
    dsimp only [t']; split_ifs <;> omega
  have ht_le_t' : t ≤ t' := by
    dsimp only [t']; split_ifs <;> omega
  have hcx_Icc : cx ∈ Set.Icc 1 t' := by
    rw [Set.mem_Icc]; rcases hcx_mem with h | h <;> rw [h] <;> omega
  have hcy_Icc : cy ∈ Set.Icc 1 t' := by
    rw [Set.mem_Icc]; rcases hcy_mem with h | h <;> rw [h] <;> omega
  have hmid_Icc : mid ∈ Set.Icc 1 t' := by
    rw [Set.mem_Icc]; dsimp only [mid, t']; split_ifs <;> omega
  have hord_pair : ({cx, cy} : Set ℕ).OrdConnected := ordConnected_pair_swap hcxcy_cases
  have hord_triple : ({cx, cy, mid} : Set ℕ).OrdConnected :=
    ordConnected_extend_triple hc₀1 hcxcy_cases
  have hmid_ne_cx : mid ≠ cx := by
    dsimp only [mid]; rcases hcx_mem with h | h <;> rw [h] <;> split_ifs <;> omega
  have hmid_ne_cy : mid ≠ cy := by
    dsimp only [mid]; rcases hcy_mem with h | h <;> rw [h] <;> split_ifs <;> omega
  let f : Sym2 V → ℕ := case2ExtendSym2Color u v w x y cx cy mid c'
  have hf_ux : f s(u, x) = cx := case2ExtendSym2Color_ux u v w x y cx cy mid c'
  have hf_wy : f s(w, y) = cy :=
    case2ExtendSym2Color_wy cx cy mid c' huw_ne hy'ne.1
  have hf_uv : f s(u, v) = cy :=
    case2ExtendSym2Color_uv cx cy mid c' huv_ne hx'ne.2.1 hy'ne.1 hy'ne.2.1
  have hf_vw : f s(v, w) = cx :=
    case2ExtendSym2Color_vw cx cy mid c' huv_ne huw_ne hvw_ne hy'ne.2.1
  have hf_uw : f s(u, w) = mid :=
    case2ExtendSym2Color_uw cx cy mid c' huv_ne huw_ne hvw_ne hx'ne.2.2 hy'ne.1
  let toH : V → Option ({u, v, w}ᶜ : Set V) := fun a ↦
    if ha : a ∈ ({u, v, w}ᶜ : Set V) then some ⟨a, ha⟩ else none
  have htoH_adj_and_col : ∀ (p : ({u, v, w}ᶜ : Set V)) {a : V} (ha : G.Adj p.1 a),
      ∃ hH : H.Adj (some p) (toH a), c'.get (some p) (toH a) hH = f s(p.1, a) := by
    intro p a ha
    rcases adj_compl_cases hnv hnu hnw (p := p) ha with
      ⟨hau, hpx⟩ | ⟨haw, hpy⟩ | ⟨ha_c, ha_H⟩
    · have hp_eq : p = x' := Subtype.ext hpx
      have hto : toH a = none := by rw [hau]; simp [toH]
      have hH : H.Adj (some p) (toH a) := by rw [hp_eq, hto]; exact hnone_x.symm
      refine ⟨hH, ?_⟩
      calc c'.get (some p) (toH a) hH
          = c'.get (some x') none hnone_x.symm :=
            get_congr_eq (congrArg some hp_eq) hto hH hnone_x.symm
        _ = cx := (EdgeLabeling.get_comm (some x') none hnone_x).symm
        _ = f s(p.1, a) := by rw [hpx, hau, Sym2.eq_swap, hf_ux]
    · have hp_eq : p = y' := Subtype.ext hpy
      have hto : toH a = none := by rw [haw]; simp [toH]
      have hH : H.Adj (some p) (toH a) := by rw [hp_eq, hto]; exact hnone_y.symm
      refine ⟨hH, ?_⟩
      calc c'.get (some p) (toH a) hH
          = c'.get (some y') none hnone_y.symm :=
            get_congr_eq (congrArg some hp_eq) hto hH hnone_y.symm
        _ = cy := (EdgeLabeling.get_comm (some y') none hnone_y).symm
        _ = f s(p.1, a) := by rw [hpy, haw, Sym2.eq_swap, hf_wy]
    · have hto : toH a = some ⟨a, ha_c⟩ := by
        dsimp only [toH]; split_ifs; rfl
      have hH : H.Adj (some p) (toH a) := by rw [hto]; exact ha_H
      refine ⟨hH, ?_⟩
      dsimp only [f]
      rw [case2ExtendSym2Color_compl cx cy mid c' (q := ⟨a, ha_c⟩) ha]
      exact get_congr_eq rfl hto hH (case2ContractGraph_adj_some_some.mpr ha)
  have htoH_inj_on_nbr : ∀ (p : ({u, v, w}ᶜ : Set V)) {a₁ a₂ : V},
      G.Adj p.1 a₁ → G.Adj p.1 a₂ → toH a₁ = toH a₂ → a₁ = a₂ := by
    intro p a₁ a₂ ha₁ ha₂ heq
    by_cases h1 : a₁ ∈ ({u, v, w}ᶜ : Set V) <;> by_cases h2 : a₂ ∈ ({u, v, w}ᶜ : Set V)
    · simp only [toH, h1, ↓reduceDIte, h2, Option.some.injEq, Subtype.mk.injEq] at heq
      exact heq
    · dsimp only [toH] at heq; split_ifs at heq
    · dsimp only [toH] at heq; split_ifs at heq
    · rcases adj_compl_cases hnv hnu hnw (p := p) ha₁ with ⟨ha1u, hx1⟩ | ⟨ha1w, hy1⟩ | ⟨hc1, _⟩
      · rcases adj_compl_cases hnv hnu hnw (p := p) ha₂ with ⟨ha2u, _⟩ | ⟨_, hy2⟩ | ⟨hc2, _⟩
        · exact ha1u.trans ha2u.symm
        · exact absurd (hx1.symm.trans hy2) hxy_ne
        · exact absurd hc2 h2
      · rcases adj_compl_cases hnv hnu hnw (p := p) ha₂ with ⟨_, hx2⟩ | ⟨ha2w, _⟩ | ⟨hc2, _⟩
        · exact absurd (hx2.symm.trans hy1) hxy_ne
        · exact ha1w.trans ha2w.symm
        · exact absurd hc2 h2
      · exact absurd hc1 h1
  refine ⟨t', ht'_bounds.1, ht'_bounds.2, EdgeLabeling.ofSym2 G f,
    IsNormalizedIntervalEdgeColoring.ofSym2 ?_ ?_ ?_ ?_⟩
  · intro z w₁ w₂ h₁ h₂ heq
    by_cases hz : z ∈ ({u, v, w}ᶜ : Set V)
    · let p : ({u, v, w}ᶜ : Set V) := ⟨z, hz⟩
      obtain ⟨hH₁, hcol₁⟩ := htoH_adj_and_col p h₁
      obtain ⟨hH₂, hcol₂⟩ := htoH_adj_and_col p h₂
      have heq_c' : c'.get (some p) (toH w₁) hH₁ = c'.get (some p) (toH w₂) hH₂ :=
        hcol₁.trans (heq.trans hcol₂.symm)
      have hto_eq : toH w₁ = toH w₂ :=
        isProperEdgeColoring_iff_forall_adj.mp hc'.1 (some p) (toH w₁) (toH w₂) hH₁ hH₂ heq_c'
      exact htoH_inj_on_nbr p h₁ h₂ hto_eq
    · rw [mem_compl_triple_iff] at hz
      push Not at hz
      by_cases hzu : z = u
      · subst z
        rcases (adj_u_iff hnu).mp h₁ with hw1 | hw1 | hw1 <;>
          rcases (adj_u_iff hnu).mp h₂ with hw2 | hw2 | hw2 <;>
          rw [hw1, hw2] at heq ⊢ <;>
          simp only [hf_uv, hf_uw, hf_ux] at heq
        all_goals first
          | exact absurd heq hcx_ne_cy.symm
          | exact absurd heq hcx_ne_cy
          | exact absurd heq hmid_ne_cy.symm
          | exact absurd heq hmid_ne_cy
          | exact absurd heq hmid_ne_cx
          | exact absurd heq hmid_ne_cx.symm
      · by_cases hzv : z = v
        · subst z
          rcases (adj_v_iff hnv).mp h₁ with hw1 | hw1 <;>
            rcases (adj_v_iff hnv).mp h₂ with hw2 | hw2 <;>
            rw [hw1, hw2] at heq ⊢ <;>
            simp only [Sym2.eq_swap, hf_uv, hf_vw] at heq
          all_goals first
            | exact absurd heq hcx_ne_cy.symm
            | exact absurd heq hcx_ne_cy
        · have hzw : z = w := hz hzu hzv
          subst z
          rcases (adj_w_iff hnw).mp h₁ with hw1 | hw1 | hw1 <;>
            rcases (adj_w_iff hnw).mp h₂ with hw2 | hw2 | hw2 <;>
            rw [hw1, hw2] at heq ⊢ <;>
            simp only [Sym2.eq_swap, hf_uw, hf_vw, hf_wy] at heq
          all_goals first
            | exact absurd heq hcx_ne_cy.symm
            | exact absurd heq hcx_ne_cy
            | exact absurd heq hmid_ne_cy.symm
            | exact absurd heq hmid_ne_cy
            | exact absurd heq hmid_ne_cx
            | exact absurd heq hmid_ne_cx.symm
  · intro a b hab
    rcases adj_cases_all hnv hnu hnw hab with
      (⟨ha1, hb1⟩ | ⟨ha1, hb1⟩) | (⟨ha1, hb1⟩ | ⟨ha1, hb1⟩) | (⟨ha1, hb1⟩ | ⟨ha1, hb1⟩) |
        (⟨ha1, hb1⟩ | ⟨ha1, hb1⟩) | (⟨ha1, hb1⟩ | ⟨ha1, hb1⟩) | ⟨ha, hb⟩
    · rw [ha1, hb1, hf_uv]; exact hcy_Icc
    · rw [ha1, hb1, Sym2.eq_swap, hf_uv]; exact hcy_Icc
    · rw [ha1, hb1, hf_vw]; exact hcx_Icc
    · rw [ha1, hb1, Sym2.eq_swap, hf_vw]; exact hcx_Icc
    · rw [ha1, hb1, hf_uw]; exact hmid_Icc
    · rw [ha1, hb1, Sym2.eq_swap, hf_uw]; exact hmid_Icc
    · rw [ha1, hb1, hf_ux]; exact hcx_Icc
    · rw [ha1, hb1, Sym2.eq_swap, hf_ux]; exact hcx_Icc
    · rw [ha1, hb1, hf_wy]; exact hcy_Icc
    · rw [ha1, hb1, Sym2.eq_swap, hf_wy]; exact hcy_Icc
    · dsimp only [f]
      rw [case2ExtendSym2Color_compl cx cy mid c' (p := ⟨a, ha⟩) (q := ⟨b, hb⟩) hab]
      have hm := hc'.get_mem_Icc (u := some ⟨a, ha⟩) (v := some ⟨b, hb⟩)
        (case2ContractGraph_adj_some_some.mpr hab)
      exact ⟨hm.1, hm.2.trans ht_le_t'⟩
  · intro k hk
    rw [Set.mem_Icc] at hk
    by_cases hk3 : c₀ = 1 ∧ k = 3
    · exact ⟨u, w, huw, by rw [hf_uw]; simp [mid, hk3.1, hk3.2]⟩
    · have hk_t : k ∈ Set.Icc 1 t := by
        dsimp only [t'] at hk
        split_ifs at hk with hc1
        · exact ⟨hk.1, by omega⟩
        · exact hk
      obtain ⟨a', b', hab', hget⟩ := hc'.exists_get_eq_of_mem_Icc hk_t
      cases a' with
      | none =>
        cases b' with
        | none => exact absurd hab' (case2ContractGraph_not_adj_none_none)
        | some q =>
          rcases case2ContractGraph_adj_none_some.mp hab' with hqx | hqy
          · have hq_eq : q = x' := Subtype.ext hqx
            refine ⟨u, x, hux, ?_⟩
            rw [hf_ux, ← hget]
            exact get_congr_eq rfl (congrArg some hq_eq.symm) hnone_x hab'
          · have hq_eq : q = y' := Subtype.ext hqy
            refine ⟨w, y, hwy, ?_⟩
            rw [hf_wy, ← hget]
            exact get_congr_eq rfl (congrArg some hq_eq.symm) hnone_y hab'
      | some p =>
        cases b' with
        | none =>
          have hget' : c'.get none (some p) hab'.symm = k := by
            rw [EdgeLabeling.get_comm]; exact hget
          rcases case2ContractGraph_adj_some_none.mp hab' with hpx | hpy
          · have hp_eq : p = x' := Subtype.ext hpx
            refine ⟨u, x, hux, ?_⟩
            rw [hf_ux, ← hget']
            exact get_congr_eq rfl (congrArg some hp_eq.symm) hnone_x hab'.symm
          · have hp_eq : p = y' := Subtype.ext hpy
            refine ⟨w, y, hwy, ?_⟩
            rw [hf_wy, ← hget']
            exact get_congr_eq rfl (congrArg some hp_eq.symm) hnone_y hab'.symm
        | some q =>
          have hpq : G.Adj p.1 q.1 := case2ContractGraph_adj_some_some.mp hab'
          refine ⟨p.1, q.1, hpq, ?_⟩
          dsimp only [f]
          rw [case2ExtendSym2Color_compl cx cy mid c' hpq]
          exact hget
  · intro z
    by_cases hz : z ∈ ({u, v, w}ᶜ : Set V)
    · let p : ({u, v, w}ᶜ : Set V) := ⟨z, hz⟩
      have hset : {k : ℕ | ∃ a : V, G.Adj z a ∧ f s(z, a) = k} =
          c'.incidentColorSet (some p) := by
        ext k
        simp only [Set.mem_ofPred_eq, EdgeLabeling.mem_incidentColorSet_iff]
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨hH, hcol⟩ := htoH_adj_and_col p ha
          exact ⟨toH a, hH, hcol⟩
        · rintro ⟨b, hb, rfl⟩
          cases b with
          | none =>
            rcases case2ContractGraph_adj_some_none.mp hb with hpx | hpy
            · have hzx : z = x := hpx
              have hp_eq : p = x' := Subtype.ext hpx
              refine ⟨u, hzx ▸ hux.symm, ?_⟩
              rw [hzx, Sym2.eq_swap, hf_ux]
              exact (EdgeLabeling.get_comm (some x') none hnone_x).trans
                (get_congr_eq (congrArg some hp_eq.symm) rfl hnone_x.symm hb)
            · have hzy : z = y := hpy
              have hp_eq : p = y' := Subtype.ext hpy
              refine ⟨w, hzy ▸ hwy.symm, ?_⟩
              rw [hzy, Sym2.eq_swap, hf_wy]
              exact (EdgeLabeling.get_comm (some y') none hnone_y).trans
                (get_congr_eq (congrArg some hp_eq.symm) rfl hnone_y.symm hb)
          | some q =>
            have hpq : G.Adj p.1 q.1 := case2ContractGraph_adj_some_some.mp hb
            refine ⟨q.1, hpq, ?_⟩
            dsimp only [f]
            rw [case2ExtendSym2Color_compl cx cy mid c' (p := p) hpq]
      rw [hset]
      exact hc'.2.2 (some p)
    · rw [mem_compl_triple_iff] at hz
      push Not at hz
      by_cases hzu : z = u
      · subst z
        have hset : {k : ℕ | ∃ a : V, G.Adj u a ∧ f s(u, a) = k} = {cx, cy, mid} := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨a, ha, hk⟩ ↦ ?_, ?_⟩
          · rcases (adj_u_iff hnu).mp ha with ha1 | ha1 | ha1
            · right; left; rw [ha1] at hk; exact hk.symm.trans hf_uv
            · right; right; rw [ha1] at hk; exact hk.symm.trans hf_uw
            · left; rw [ha1] at hk; exact hk.symm.trans hf_ux
          · rintro (rfl | rfl | rfl)
            · exact ⟨x, hux, hf_ux⟩
            · exact ⟨v, huv, hf_uv⟩
            · exact ⟨w, huw, hf_uw⟩
        rw [hset]
        exact hord_triple
      · by_cases hzv : z = v
        · subst z
          have hset : {k : ℕ | ∃ a : V, G.Adj v a ∧ f s(v, a) = k} = {cx, cy} := by
            ext k
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨a, ha, hk⟩ ↦ ?_, ?_⟩
            · rcases (adj_v_iff hnv).mp ha with ha1 | ha1
              · right; rw [ha1, Sym2.eq_swap] at hk; exact hk.symm.trans hf_uv
              · left; rw [ha1] at hk; exact hk.symm.trans hf_vw
            · rintro (rfl | rfl)
              · exact ⟨w, hvw, hf_vw⟩
              · exact ⟨u, huv.symm, by rw [Sym2.eq_swap, hf_uv]⟩
          rw [hset]
          exact hord_pair
        · have hzw : z = w := hz hzu hzv
          subst z
          have hset : {k : ℕ | ∃ a : V, G.Adj w a ∧ f s(w, a) = k} = {cx, cy, mid} := by
            ext k
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨a, ha, hk⟩ ↦ ?_, ?_⟩
            · rcases (adj_w_iff hnw).mp ha with ha1 | ha1 | ha1
              · right; right; rw [ha1, Sym2.eq_swap] at hk; exact hk.symm.trans hf_uw
              · left; rw [ha1, Sym2.eq_swap] at hk; exact hk.symm.trans hf_vw
              · right; left; rw [ha1] at hk; exact hk.symm.trans hf_wy
            · rintro (rfl | rfl | rfl)
              · exact ⟨v, hvw.symm, by rw [Sym2.eq_swap, hf_vw]⟩
              · exact ⟨y, hwy, hf_wy⟩
              · exact ⟨u, huw.symm, by rw [Sym2.eq_swap, hf_uw]⟩
          rw [hset]
          exact hord_triple

end Case2Extend

end Papers.arxiv_1303_1039
