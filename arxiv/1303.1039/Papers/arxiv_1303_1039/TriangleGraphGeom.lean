module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1303_1039.Defs
public import Papers.arxiv_1303_1039.LaminarCircle

/-!
# Geometry, Connectivity, and Outerplanarity of $T_{k,l,m}$

Proves `2`-vertex-connectivity (`triangleGraph_isVertexConnected_two`) and outerplanarity
(`triangleGraph_isOuterplanar`) for the triangle graph family `triangleGraph k l m` (`1 ≤ k, l, m`)
from Section 2 of Petros A. Petrosyan's *On interval edge-colorings of outerplanar graphs*
(`arXiv:1303.1039`, 2013-03-05).

## Main declarations

- `triangleGraph_isVertexConnected_two`: `2`-vertex-connectivity of `triangleGraph k l m`.
- `triangleGraph_isOuterplanar`: outerplanarity of `triangleGraph k l m`.

## Source correspondence

- `article.tex` (Section 2, Figure 1 `pic1.eps`):
  `triangleGraph_isVertexConnected_two`, `triangleGraph_isOuterplanar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. `2`-Vertex-Connectivity of $T_{k,l,m}$ -/

section Connectivity

private lemma adj_of_induce_ne {V : Type*} {G : SimpleGraph V} {d a b : V} (ha : a ≠ d) (hb : b ≠ d)
    (h : G.Adj a b) : (G.induce ({d}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
  h

private lemma reach_triangle_compl {k l m : ℕ} {d a b : TriangleVert k l m}
    (ha : a ≠ d) (hb : b ≠ d)
    (ha_tri : a = .x ∨ a = .y ∨ a = .z) (hb_tri : b = .x ∨ b = .y ∨ b = .z) :
    ((triangleGraph k l m).induce ({d}ᶜ : Set (TriangleVert k l m))).Reachable
      ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases ha_tri with rfl | rfl | rfl <;> rcases hb_tri with rfl | rfl | rfl
  · exact .refl _
  · exact (adj_of_induce_ne ha hb (triangleGraph_adj_x_iff.mpr (Or.inl rfl))).reachable
  · exact (adj_of_induce_ne ha hb (triangleGraph_adj_x_iff.mpr (Or.inr (Or.inl rfl)))).reachable
  · exact (adj_of_induce_ne ha hb (triangleGraph_adj_y_iff.mpr (Or.inl rfl))).reachable
  · exact .refl _
  · exact (adj_of_induce_ne ha hb (triangleGraph_adj_y_iff.mpr (Or.inr (Or.inl rfl)))).reachable
  · exact (adj_of_induce_ne ha hb (triangleGraph_adj_z_iff.mpr (Or.inl rfl))).reachable
  · exact (adj_of_induce_ne ha hb (triangleGraph_adj_z_iff.mpr (Or.inr (Or.inl rfl)))).reachable
  · exact .refl _

private lemma reach_u_down {k l m : ℕ} {d : TriangleVert k l m} (hx : TriangleVert.x ≠ d) :
    ∀ (r : ℕ) (hr : r < 2 * k - 1)
      (hno : ∀ (s : ℕ) (hs : s < 2 * k - 1), s ≤ r → d ≠ .u ⟨s, hs⟩),
      ((triangleGraph k l m).induce ({d}ᶜ : Set (TriangleVert k l m))).Reachable
        ⟨.x, hx⟩ ⟨.u ⟨r, hr⟩, (hno r hr le_rfl).symm⟩ := by
  intro r
  induction r with
  | zero =>
    intro hr hno
    exact (adj_of_induce_ne hx _
      (triangleGraph_adj_x_iff.mpr (Or.inr (Or.inr (Or.inl ⟨⟨0, hr⟩, rfl, rfl⟩))))).reachable
  | succ r ih =>
    intro hr hno
    have hprev := ih (by omega) fun s hs hsr ↦ hno s hs (by omega)
    refine hprev.trans ?_
    exact (adj_of_induce_ne _ _ (triangleGraph_adj_u_iff.mpr
      (Or.inr (Or.inr ⟨⟨r + 1, hr⟩, rfl, Or.inl rfl⟩)))).reachable

private lemma reach_u_up {k l m : ℕ} {d : TriangleVert k l m} (hy : TriangleVert.y ≠ d) :
    ∀ (t r : ℕ) (hr : r < 2 * k - 1), r + t = 2 * k - 2 →
      ∀ (hno : ∀ (s : ℕ) (hs : s < 2 * k - 1), r ≤ s → d ≠ .u ⟨s, hs⟩),
      ((triangleGraph k l m).induce ({d}ᶜ : Set (TriangleVert k l m))).Reachable
        ⟨.y, hy⟩ ⟨.u ⟨r, hr⟩, (hno r hr le_rfl).symm⟩ := by
  intro t
  induction t with
  | zero =>
    intro r hr hsum hno
    simp only [Nat.add_zero] at hsum
    exact (adj_of_induce_ne hy _ (triangleGraph_adj_y_iff.mpr
      (Or.inr (Or.inr (Or.inl ⟨⟨r, hr⟩, rfl, by dsimp; omega⟩))))).reachable
  | succ t ih =>
    intro r hr hsum hno
    have hr1 : r + 1 < 2 * k - 1 := by omega
    have hnext := ih (r + 1) hr1 (by omega) fun s hs hsr ↦ hno s hs (by omega)
    refine hnext.trans ?_
    exact (adj_of_induce_ne _ _ (triangleGraph_adj_u_iff.mpr
      (Or.inr (Or.inr ⟨⟨r, hr⟩, rfl, Or.inr rfl⟩)))).reachable

private lemma reach_v_down {k l m : ℕ} {d : TriangleVert k l m} (hy : TriangleVert.y ≠ d) :
    ∀ (r : ℕ) (hr : r < 2 * l - 1)
      (hno : ∀ (s : ℕ) (hs : s < 2 * l - 1), s ≤ r → d ≠ .v ⟨s, hs⟩),
      ((triangleGraph k l m).induce ({d}ᶜ : Set (TriangleVert k l m))).Reachable
        ⟨.y, hy⟩ ⟨.v ⟨r, hr⟩, (hno r hr le_rfl).symm⟩ := by
  intro r
  induction r with
  | zero =>
    intro hr hno
    exact (adj_of_induce_ne hy _
      (triangleGraph_adj_y_iff.mpr (Or.inr (Or.inr (Or.inr ⟨⟨0, hr⟩, rfl, rfl⟩))))).reachable
  | succ r ih =>
    intro hr hno
    have hprev := ih (by omega) fun s hs hsr ↦ hno s hs (by omega)
    refine hprev.trans ?_
    exact (adj_of_induce_ne _ _ (triangleGraph_adj_v_iff.mpr
      (Or.inr (Or.inr ⟨⟨r + 1, hr⟩, rfl, Or.inl rfl⟩)))).reachable

private lemma reach_v_up {k l m : ℕ} {d : TriangleVert k l m} (hz : TriangleVert.z ≠ d) :
    ∀ (t r : ℕ) (hr : r < 2 * l - 1), r + t = 2 * l - 2 →
      ∀ (hno : ∀ (s : ℕ) (hs : s < 2 * l - 1), r ≤ s → d ≠ .v ⟨s, hs⟩),
      ((triangleGraph k l m).induce ({d}ᶜ : Set (TriangleVert k l m))).Reachable
        ⟨.z, hz⟩ ⟨.v ⟨r, hr⟩, (hno r hr le_rfl).symm⟩ := by
  intro t
  induction t with
  | zero =>
    intro r hr hsum hno
    simp only [Nat.add_zero] at hsum
    exact (adj_of_induce_ne hz _ (triangleGraph_adj_z_iff.mpr
      (Or.inr (Or.inr (Or.inl ⟨⟨r, hr⟩, rfl, by dsimp; omega⟩))))).reachable
  | succ t ih =>
    intro r hr hsum hno
    have hr1 : r + 1 < 2 * l - 1 := by omega
    have hnext := ih (r + 1) hr1 (by omega) fun s hs hsr ↦ hno s hs (by omega)
    refine hnext.trans ?_
    exact (adj_of_induce_ne _ _ (triangleGraph_adj_v_iff.mpr
      (Or.inr (Or.inr ⟨⟨r, hr⟩, rfl, Or.inr rfl⟩)))).reachable

private lemma reach_w_down {k l m : ℕ} {d : TriangleVert k l m} (hx : TriangleVert.x ≠ d) :
    ∀ (r : ℕ) (hr : r < 2 * m - 1)
      (hno : ∀ (s : ℕ) (hs : s < 2 * m - 1), s ≤ r → d ≠ .w ⟨s, hs⟩),
      ((triangleGraph k l m).induce ({d}ᶜ : Set (TriangleVert k l m))).Reachable
        ⟨.x, hx⟩ ⟨.w ⟨r, hr⟩, (hno r hr le_rfl).symm⟩ := by
  intro r
  induction r with
  | zero =>
    intro hr hno
    exact (adj_of_induce_ne hx _
      (triangleGraph_adj_x_iff.mpr (Or.inr (Or.inr (Or.inr ⟨⟨0, hr⟩, rfl, rfl⟩))))).reachable
  | succ r ih =>
    intro hr hno
    have hprev := ih (by omega) fun s hs hsr ↦ hno s hs (by omega)
    refine hprev.trans ?_
    exact (adj_of_induce_ne _ _ (triangleGraph_adj_w_iff.mpr
      (Or.inr (Or.inr ⟨⟨r + 1, hr⟩, rfl, Or.inl rfl⟩)))).reachable

private lemma reach_w_up {k l m : ℕ} {d : TriangleVert k l m} (hz : TriangleVert.z ≠ d) :
    ∀ (t r : ℕ) (hr : r < 2 * m - 1), r + t = 2 * m - 2 →
      ∀ (hno : ∀ (s : ℕ) (hs : s < 2 * m - 1), r ≤ s → d ≠ .w ⟨s, hs⟩),
      ((triangleGraph k l m).induce ({d}ᶜ : Set (TriangleVert k l m))).Reachable
        ⟨.z, hz⟩ ⟨.w ⟨r, hr⟩, (hno r hr le_rfl).symm⟩ := by
  intro t
  induction t with
  | zero =>
    intro r hr hsum hno
    simp only [Nat.add_zero] at hsum
    exact (adj_of_induce_ne hz _ (triangleGraph_adj_z_iff.mpr
      (Or.inr (Or.inr (Or.inr ⟨⟨r, hr⟩, rfl, by dsimp; omega⟩))))).reachable
  | succ t ih =>
    intro r hr hsum hno
    have hr1 : r + 1 < 2 * m - 1 := by omega
    have hnext := ih (r + 1) hr1 (by omega) fun s hs hsr ↦ hno s hs (by omega)
    refine hnext.trans ?_
    exact (adj_of_induce_ne _ _ (triangleGraph_adj_w_iff.mpr
      (Or.inr (Or.inr ⟨⟨r, hr⟩, rfl, Or.inr rfl⟩)))).reachable

/-- The triangle graph `triangleGraph k l m` (`1 ≤ k, l, m`) is `2`-vertex-connected. -/
theorem triangleGraph_isVertexConnected_two {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (triangleGraph k l m).IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff_card]
  refine ⟨by rw [card_triangleVert hk hl hm]; omega, fun d ↦ ?_⟩
  let base : TriangleVert k l m := if d = .x then .y else .x
  have hbase_ne : base ≠ d := by
    dsimp [base]
    split_ifs with h
    · intro h'; rw [h] at h'; cases h'
    · exact Ne.symm h
  have hbase_tri : base = .x ∨ base = .y ∨ base = .z := by
    dsimp [base]; split_ifs <;> simp
  have hreach_base : ∀ v : ({d}ᶜ : Set (TriangleVert k l m)),
      ((triangleGraph k l m).induce ({d}ᶜ : Set (TriangleVert k l m))).Reachable
        ⟨base, hbase_ne⟩ v := by
    rintro ⟨a, ha⟩
    cases a with
    | x => exact reach_triangle_compl hbase_ne ha hbase_tri (Or.inl rfl)
    | y => exact reach_triangle_compl hbase_ne ha hbase_tri (Or.inr (Or.inl rfl))
    | z => exact reach_triangle_compl hbase_ne ha hbase_tri (Or.inr (Or.inr rfl))
    | u i =>
      by_cases hlow : ∃ (s : ℕ) (hs : s < 2 * k - 1), s ≤ i.1 ∧ d = .u ⟨s, hs⟩
      · obtain ⟨s, hs, hsi, rfl⟩ := hlow
        have hy : (TriangleVert.y : TriangleVert k l m) ≠ .u ⟨s, hs⟩ := by simp
        have h1 := reach_triangle_compl hbase_ne hy hbase_tri (Or.inr (Or.inl rfl))
        have h2 := reach_u_up hy (2 * k - 2 - i.1) i.1 i.2 (by omega)
          fun t ht hti heq ↦ by
            have := congrArg Fin.val (TriangleVert.u.inj heq.symm)
            dsimp at this
            have : i.1 ≠ s := fun heq' ↦ ha (congrArg TriangleVert.u (Fin.ext heq'))
            omega
        exact h1.trans h2
      · push Not at hlow
        by_cases hdx : d = .x
        · have hy : TriangleVert.y ≠ d := by rw [hdx]; simp
          have h1 := reach_triangle_compl hbase_ne hy hbase_tri (Or.inr (Or.inl rfl))
          have h2 := reach_u_up hy (2 * k - 2 - i.1) i.1 i.2 (by omega)
            fun t _ _ heq ↦ by rw [hdx] at heq; cases heq
          exact h1.trans h2
        · have hx : TriangleVert.x ≠ d := Ne.symm hdx
          exact (reach_triangle_compl hbase_ne hx hbase_tri (Or.inl rfl)).trans
            (reach_u_down hx i.1 i.2 hlow)
    | v j =>
      by_cases hlow : ∃ (s : ℕ) (hs : s < 2 * l - 1), s ≤ j.1 ∧ d = .v ⟨s, hs⟩
      · obtain ⟨s, hs, hsj, rfl⟩ := hlow
        have hz : (TriangleVert.z : TriangleVert k l m) ≠ .v ⟨s, hs⟩ := by simp
        have h1 := reach_triangle_compl hbase_ne hz hbase_tri (Or.inr (Or.inr rfl))
        have h2 := reach_v_up hz (2 * l - 2 - j.1) j.1 j.2 (by omega)
          fun t ht htj heq ↦ by
            have := congrArg Fin.val (TriangleVert.v.inj heq.symm)
            dsimp at this
            have : j.1 ≠ s := fun heq' ↦ ha (congrArg TriangleVert.v (Fin.ext heq'))
            omega
        exact h1.trans h2
      · push Not at hlow
        by_cases hdy : d = .y
        · have hz : TriangleVert.z ≠ d := by rw [hdy]; simp
          have h1 := reach_triangle_compl hbase_ne hz hbase_tri (Or.inr (Or.inr rfl))
          have h2 := reach_v_up hz (2 * l - 2 - j.1) j.1 j.2 (by omega)
            fun t _ _ heq ↦ by rw [hdy] at heq; cases heq
          exact h1.trans h2
        · have hy : TriangleVert.y ≠ d := Ne.symm hdy
          exact (reach_triangle_compl hbase_ne hy hbase_tri (Or.inr (Or.inl rfl))).trans
            (reach_v_down hy j.1 j.2 hlow)
    | w p =>
      by_cases hlow : ∃ (s : ℕ) (hs : s < 2 * m - 1), s ≤ p.1 ∧ d = .w ⟨s, hs⟩
      · obtain ⟨s, hs, hsp, rfl⟩ := hlow
        have hz : (TriangleVert.z : TriangleVert k l m) ≠ .w ⟨s, hs⟩ := by simp
        have h1 := reach_triangle_compl hbase_ne hz hbase_tri (Or.inr (Or.inr rfl))
        have h2 := reach_w_up hz (2 * m - 2 - p.1) p.1 p.2 (by omega)
          fun t ht htp heq ↦ by
            have := congrArg Fin.val (TriangleVert.w.inj heq.symm)
            dsimp at this
            have : p.1 ≠ s := fun heq' ↦ ha (congrArg TriangleVert.w (Fin.ext heq'))
            omega
        exact h1.trans h2
      · push Not at hlow
        by_cases hdx : d = .x
        · have hz : TriangleVert.z ≠ d := by rw [hdx]; simp
          have h1 := reach_triangle_compl hbase_ne hz hbase_tri (Or.inr (Or.inr rfl))
          have h2 := reach_w_up hz (2 * m - 2 - p.1) p.1 p.2 (by omega)
            fun t _ _ heq ↦ by rw [hdx] at heq; cases heq
          exact h1.trans h2
        · have hx : TriangleVert.x ≠ d := Ne.symm hdx
          exact (reach_triangle_compl hbase_ne hx hbase_tri (Or.inl rfl)).trans
            (reach_w_down hx p.1 p.2 hlow)
  exact (connected_iff _).mpr
    ⟨fun a b ↦ (hreach_base a).symm.trans (hreach_base b), ⟨⟨base, hbase_ne⟩⟩⟩

end Connectivity

/-! ### 2. Outerplanarity of $T_{k,l,m}$ -/

section Outerplanarity

private def tIdx {k l m : ℕ} : TriangleVert k l m → ℕ
  | .x => 0
  | .u i => i.1 + 1
  | .y => 2 * k
  | .v j => 2 * k + 1 + j.1
  | .z => 2 * k + 2 * l
  | .w p => 2 * k + 2 * l + (2 * m - 1 - p.1)

private lemma tIdx_lt {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (a : TriangleVert k l m) : tIdx a < 2 * (k + l + m) := by
  cases a with
  | x => dsimp [tIdx]; omega
  | u i => dsimp [tIdx]; have := i.isLt; omega
  | y => dsimp [tIdx]; omega
  | v j => dsimp [tIdx]; have := j.isLt; omega
  | z => dsimp [tIdx]; omega
  | w p => dsimp [tIdx]; have := p.isLt; omega

private lemma tIdx_injective {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    Function.Injective (@tIdx k l m) := by
  intro a b hab
  cases a <;> cases b <;> dsimp [tIdx] at hab
  all_goals first
    | rfl
    | exact (by omega)
    | exact congrArg TriangleVert.u (Fin.ext (by omega))
    | exact congrArg TriangleVert.v (Fin.ext (by omega))
    | exact congrArg TriangleVert.w (Fin.ext (by omega))

private lemma triangleGraph_chord_bounds {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    {a b : TriangleVert k l m} (hab : (triangleGraph k l m).Adj a b)
    (hncs : ¬ IsCycleStep (2 * (k + l + m)) (tIdx a) (tIdx b)) :
    (min (tIdx a) (tIdx b) = 0 ∧ max (tIdx a) (tIdx b) = 2 * k) ∨
      (min (tIdx a) (tIdx b) = 2 * k ∧ max (tIdx a) (tIdx b) = 2 * k + 2 * l) ∨
      (min (tIdx a) (tIdx b) = 0 ∧ max (tIdx a) (tIdx b) = 2 * k + 2 * l) := by
  cases a with
  | x =>
    rcases triangleGraph_adj_x_iff.mp hab with rfl | rfl | ⟨i, rfl, hi⟩ | ⟨p, rfl, hp⟩
    · exact Or.inl ⟨by simp [tIdx], by simp [tIdx]⟩
    · exact Or.inr (Or.inr ⟨by simp [tIdx], by simp [tIdx]⟩)
    · exfalso; apply hncs; left; dsimp [tIdx]; omega
    · exfalso; apply hncs; right; right; right; dsimp [tIdx]; exact ⟨by omega, rfl⟩
  | y =>
    rcases triangleGraph_adj_y_iff.mp hab with rfl | rfl | ⟨i, rfl, hi⟩ | ⟨j, rfl, hj⟩
    · exact Or.inl ⟨by simp [tIdx], by simp [tIdx]⟩
    · exact Or.inr (Or.inl ⟨by simp [tIdx], by simp [tIdx]⟩)
    · exfalso; apply hncs; right; left; dsimp [tIdx]; omega
    · exfalso; apply hncs; left; dsimp [tIdx]; omega
  | z =>
    rcases triangleGraph_adj_z_iff.mp hab with rfl | rfl | ⟨j, rfl, hj⟩ | ⟨p, rfl, hp⟩
    · exact Or.inr (Or.inr ⟨by simp [tIdx], by simp [tIdx]⟩)
    · exact Or.inr (Or.inl ⟨by simp [tIdx], by simp [tIdx]⟩)
    · exfalso; apply hncs; right; left; dsimp [tIdx]; omega
    · exfalso; apply hncs; left; dsimp [tIdx]; have := p.isLt; omega
  | u i =>
    rcases triangleGraph_adj_u_iff.mp hab with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨j, rfl, h⟩
    · exfalso; apply hncs; right; left; dsimp [tIdx]; omega
    · exfalso; apply hncs; left; dsimp [tIdx]; omega
    · exfalso; apply hncs; dsimp [tIdx]
      rcases h with h | h
      · left; omega
      · right; left; omega
  | v j =>
    rcases triangleGraph_adj_v_iff.mp hab with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨q, rfl, h⟩
    · exfalso; apply hncs; right; left; dsimp [tIdx]; omega
    · exfalso; apply hncs; left; dsimp [tIdx]; omega
    · exfalso; apply hncs; dsimp [tIdx]
      rcases h with h | h
      · left; omega
      · right; left; omega
  | w p =>
    rcases triangleGraph_adj_w_iff.mp hab with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨q, rfl, h⟩
    · exfalso; apply hncs; right; right; left; dsimp [tIdx]; exact ⟨by omega, rfl⟩
    · exfalso; apply hncs; right; left; dsimp [tIdx]; have := p.isLt; omega
    · exfalso; apply hncs; dsimp [tIdx]
      have := p.isLt; have := q.isLt
      rcases h with h | h
      · right; left; omega
      · left; omega

/-- Every triangle graph `triangleGraph k l m` (`1 ≤ k, l, m`) is outerplanar. -/
theorem triangleGraph_isOuterplanar {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (triangleGraph k l m).IsOuterplanar := by
  refine isOuterplanar_of_laminarCircle (N := 2 * (k + l + m)) (by omega) tIdx
    (tIdx_lt hk hl hm) (tIdx_injective hk hl hm) ?_
  intro a₁ b₁ a₂ b₂ h₁ h₂ _ hncs₁ hncs₂
  rcases triangleGraph_chord_bounds hk hl hm h₁ hncs₁ with
      ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases triangleGraph_chord_bounds hk hl hm h₂ hncs₂ with
      ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
    rw [h1a, h1b, h2a, h2b]
  · right; right; left; exact ⟨le_rfl, le_rfl⟩
  · left; exact le_rfl
  · right; right; right; exact ⟨le_rfl, by omega⟩
  · right; left; exact le_rfl
  · right; right; left; exact ⟨le_rfl, le_rfl⟩
  · right; right; right; exact ⟨by omega, le_rfl⟩
  · right; right; left; exact ⟨le_rfl, by omega⟩
  · right; right; left; exact ⟨by omega, le_rfl⟩
  · right; right; left; exact ⟨le_rfl, le_rfl⟩

end Outerplanarity

end Papers.arxiv_1303_1039
