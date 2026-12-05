module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. R. Kamalian, "Examples of
   cyclically-interval non-colorable bipartite graphs", arXiv:1305.6866,
   https://arxiv.org/abs/1305.6866v1. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Order.Interval.Set.OrdConnectedLinear

/-!
# Cyclic Intervals and Cyclically-Interval Edge Colorings

Formalization under standard Lean axioms of the foundational definitions and structural lemmas
from Section 1 (Introduction) of R. R. Kamalian, "Examples of cyclically-interval non-colorable
bipartite graphs" (arXiv:1305.6866).

## Main declarations

- `Papers.arxiv_1305_6866.IsIntInterval`: nonempty consecutive integer intervals `[p, q] ⊆ ℕ`,
  equivalence with nonempty finite order-connected sets, `ℤ`-cast equivalence, and intersection and
  union closure under nonempty overlap.
- `Papers.arxiv_1305_6866.intcycClosedOne`, `Papers.arxiv_1305_6866.intcycOpenOne`,
  `Papers.arxiv_1305_6866.intcycOpenTwo`, `Papers.arxiv_1305_6866.intcycClosedTwo`,
  `Papers.arxiv_1305_6866.IsTCyclicInterval`: Kamalian's four cyclic interval sets and `t`-cyclic
  intervals, equivalence with `IsIntInterval Q ∨ IsIntInterval (Set.Icc 1 t \ Q)`, overlapping
  union closure (`IsTCyclicInterval.union_of_inter_nonempty`, `IsTCyclicInterval.union_three`),
  and bounded-cardinality containment
  (`IsTCyclicInterval.subset_intcycClosedTwo_of_one_mem_of_ncard_le`).
- `Papers.arxiv_1305_6866.IsProperEdgeTColoring`,
  `Papers.arxiv_1305_6866.properEdgeTColoringSet`,
  `Papers.arxiv_1305_6866.properEdgeColoringSet`,
  `Papers.arxiv_1305_6866.IsCyclicallyIntervalColoring`,
  `Papers.arxiv_1305_6866.IsCyclicallyIntervalTColorable`,
  `Papers.arxiv_1305_6866.IsCyclicallyIntervalColorable`: proper edge `t`-colorings `α(G, t)`
  and `α(G)`, cyclically-interval `t`-colorings, graph classes `M_t` and `M`, and cyclic color
  shift normalization (`cyclicColorShift`,
  `IsCyclicallyIntervalColoring.exists_incidentColorSet_eq_Icc`).
- `Papers.arxiv_1305_6866.isCyclicallyIntervalColorable_of_isIntervalColorable`,
  `Papers.arxiv_1305_6866.isCyclicallyIntervalTColorable_cycleGraph`,
  `Papers.arxiv_1305_6866.isCyclicallyIntervalTColorable_top_fin_three`,
  `Papers.arxiv_1305_6866.isCyclicallyIntervalColorable_of_isTree`: interval-colorability
  embedding, simple cycles (`3 ≤ n`), separation witness on `K₃`, and finite nontrivial trees.

## Source correspondence

Corresponds to Section 1 (Introduction) of R. R. Kamalian, "Examples of cyclically-interval
non-colorable bipartite graphs" (`arXiv:1305.6866v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1305_6866

/-! ### Consecutive integer intervals -/

section IntInterval

/-- A subset `S : Set ℕ` is a consecutive integer **interval** if `S = Set.Icc p q` for some
`p ≤ q` in `ℕ` (matching Kamalian's nonempty consecutive integer intervals `[p, q]`). -/
def IsIntInterval (S : Set ℕ) : Prop :=
  ∃ p q : ℕ, p ≤ q ∧ S = Set.Icc p q

/-- Definitional expansion of `IsIntInterval`. -/
lemma isIntInterval_def (S : Set ℕ) :
    IsIntInterval S = (∃ p q : ℕ, p ≤ q ∧ S = Set.Icc p q) := rfl

/-- Characterization of `IsIntInterval`. -/
@[simp, grind =]
theorem isIntInterval_iff {S : Set ℕ} :
    IsIntInterval S ↔ ∃ p q : ℕ, p ≤ q ∧ S = Set.Icc p q := Iff.rfl

/-- Every consecutive integer interval is nonempty. -/
theorem IsIntInterval.nonempty {S : Set ℕ} (hS : IsIntInterval S) : S.Nonempty := by
  obtain ⟨p, q, hpq, rfl⟩ := hS; exact ⟨p, le_rfl, hpq⟩

/-- Every consecutive integer interval is finite. -/
theorem IsIntInterval.finite {S : Set ℕ} (hS : IsIntInterval S) : S.Finite := by
  obtain ⟨p, q, _, rfl⟩ := hS; exact Set.finite_Icc p q

/-- Every consecutive integer interval is order-connected. -/
theorem IsIntInterval.ordConnected {S : Set ℕ} (hS : IsIntInterval S) : S.OrdConnected := by
  obtain ⟨p, q, _, rfl⟩ := hS; exact Set.ordConnected_Icc

/-- A subset `S : Set ℕ` is a consecutive integer interval if and only if it is nonempty, finite,
and order-connected. -/
theorem isIntInterval_iff_nonempty_finite_ordConnected {S : Set ℕ} :
    IsIntInterval S ↔ S.Nonempty ∧ S.Finite ∧ S.OrdConnected := by
  refine ⟨fun h ↦ ⟨h.nonempty, h.finite, h.ordConnected⟩, ?_⟩
  rintro ⟨hne, hfin, hord⟩
  refine ⟨sInf S, sSup S, le_csSup hfin.bddAbove (Nat.sInf_mem hne), ?_⟩
  exact (hne.ordConnected_iff_of_bdd (OrderBot.bddBelow _) hfin.bddAbove).mp hord

/-- A subset `S : Set ℕ` is a consecutive integer interval if and only if its image in `ℤ` is a
nonempty closed integer interval `Set.Icc p q`. -/
theorem isIntInterval_iff_int_image {S : Set ℕ} :
    IsIntInterval S ↔ ∃ p q : ℤ, p ≤ q ∧ ((↑) '' S : Set ℤ) = Set.Icc p q := by
  constructor
  · rintro ⟨p, q, hpq, rfl⟩
    refine ⟨(p : ℤ), (q : ℤ), Int.ofNat_le.mpr hpq, ?_⟩
    ext z; constructor
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩; exact ⟨Int.ofNat_le.mpr hn1, Int.ofNat_le.mpr hn2⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨z.toNat, ?_, Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg p) hz1)⟩
      constructor <;> omega
  · rintro ⟨p, q, hpq, him⟩
    obtain ⟨p₀, hp₀, rfl⟩ := (him.symm ▸ ⟨le_rfl, hpq⟩ : p ∈ ((↑) '' S : Set ℤ))
    obtain ⟨q₀, hq₀, rfl⟩ := (him.symm ▸ ⟨hpq, le_rfl⟩ : q ∈ ((↑) '' S : Set ℤ))
    refine ⟨p₀, q₀, Int.ofNat_le.mp hpq, ?_⟩
    ext x; constructor
    · intro hx
      have hmem : (x : ℤ) ∈ Set.Icc (p₀ : ℤ) (q₀ : ℤ) := him ▸ ⟨x, hx, rfl⟩
      exact ⟨Int.ofNat_le.mp hmem.1, Int.ofNat_le.mp hmem.2⟩
    · rintro ⟨hx1, hx2⟩
      obtain ⟨y, hy, hyx⟩ := (him.symm ▸ ⟨Int.ofNat_le.mpr hx1, Int.ofNat_le.mpr hx2⟩ :
        (x : ℤ) ∈ ((↑) '' S : Set ℤ))
      exact (Int.ofNat_inj.mp hyx) ▸ hy

/-- The intersection of two overlapping consecutive integer intervals is a consecutive integer
interval. -/
theorem IsIntInterval.inter_nonempty {S₁ S₂ : Set ℕ} (h₁ : IsIntInterval S₁)
    (h₂ : IsIntInterval S₂) (hne : (S₁ ∩ S₂).Nonempty) : IsIntInterval (S₁ ∩ S₂) :=
  isIntInterval_iff_nonempty_finite_ordConnected.mpr
    ⟨hne, h₁.finite.inter_of_left S₂, h₁.ordConnected.inter h₂.ordConnected⟩

/-- The union of two overlapping consecutive integer intervals is a consecutive integer interval. -/
theorem IsIntInterval.union_of_inter_nonempty {S₁ S₂ : Set ℕ} (h₁ : IsIntInterval S₁)
    (h₂ : IsIntInterval S₂) (hne : (S₁ ∩ S₂).Nonempty) : IsIntInterval (S₁ ∪ S₂) := by
  obtain ⟨p₁, q₁, hpq₁, rfl⟩ := h₁
  obtain ⟨p₂, q₂, hpq₂, rfl⟩ := h₂
  obtain ⟨c, hc₁, hc₂⟩ := hne
  refine ⟨min p₁ p₂, max q₁ q₂, by omega, ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_Icc] at hc₁ hc₂ ⊢; omega

end IntInterval

/-! ### Kamalian's four cyclic interval sets and `t`-cyclic intervals -/

section TCyclicInterval

/-- Closed cyclic interval of the first kind `intcyc₁[(i₁, i₂), t] = [min i₁ i₂, max i₁ i₂]`. -/
def intcycClosedOne (i₁ i₂ _t : ℕ) : Set ℕ := Set.Icc (min i₁ i₂) (max i₁ i₂)

/-- Open cyclic interval of the first kind
`intcyc₁((i₁, i₂), t) = intcyc₁[(i₁, i₂), t] \ ({i₁} ∪ {i₂})`. -/
def intcycOpenOne (i₁ i₂ _t : ℕ) : Set ℕ := intcycClosedOne i₁ i₂ _t \ ({i₁} ∪ {i₂})

/-- Open cyclic interval of the second kind
`intcyc₂((i₁, i₂), t) = [1, t] \ intcyc₁[(i₁, i₂), t]`. -/
def intcycOpenTwo (i₁ i₂ t : ℕ) : Set ℕ := Set.Icc 1 t \ intcycClosedOne i₁ i₂ t

/-- Closed cyclic interval of the second kind
`intcyc₂[(i₁, i₂), t] = [1, t] \ intcyc₁((i₁, i₂), t)`. -/
def intcycClosedTwo (i₁ i₂ t : ℕ) : Set ℕ := Set.Icc 1 t \ intcycOpenOne i₁ i₂ t

/-- Definitional expansion of `intcycClosedOne`. -/
lemma intcycClosedOne_def (i₁ i₂ t : ℕ) :
    intcycClosedOne i₁ i₂ t = Set.Icc (min i₁ i₂) (max i₁ i₂) := rfl

/-- Definitional expansion of `intcycOpenOne`. -/
lemma intcycOpenOne_def (i₁ i₂ t : ℕ) :
    intcycOpenOne i₁ i₂ t = intcycClosedOne i₁ i₂ t \ ({i₁} ∪ {i₂}) := rfl

/-- Definitional expansion of `intcycOpenTwo`. -/
lemma intcycOpenTwo_def (i₁ i₂ t : ℕ) :
    intcycOpenTwo i₁ i₂ t = Set.Icc 1 t \ intcycClosedOne i₁ i₂ t := rfl

/-- Definitional expansion of `intcycClosedTwo`. -/
lemma intcycClosedTwo_def (i₁ i₂ t : ℕ) :
    intcycClosedTwo i₁ i₂ t = Set.Icc 1 t \ intcycOpenOne i₁ i₂ t := rfl

/-- Membership characterization for `intcycClosedOne`. -/
@[simp, grind =]
theorem mem_intcycClosedOne_iff {i₁ i₂ t c : ℕ} :
    c ∈ intcycClosedOne i₁ i₂ t ↔ min i₁ i₂ ≤ c ∧ c ≤ max i₁ i₂ := Iff.rfl

/-- Membership characterization for `intcycOpenOne`. -/
@[simp, grind =]
theorem mem_intcycOpenOne_iff {i₁ i₂ t c : ℕ} :
    c ∈ intcycOpenOne i₁ i₂ t ↔ min i₁ i₂ < c ∧ c < max i₁ i₂ := by
  simp only [intcycOpenOne_def, Set.mem_sdiff, mem_intcycClosedOne_iff, Set.mem_union,
    Set.mem_singleton_iff]
  omega

/-- Membership characterization for `intcycOpenTwo`. -/
@[simp, grind =]
theorem mem_intcycOpenTwo_iff {i₁ i₂ t c : ℕ} :
    c ∈ intcycOpenTwo i₁ i₂ t ↔ 1 ≤ c ∧ c ≤ t ∧ (c < i₁ ∧ c < i₂ ∨ i₁ < c ∧ i₂ < c) := by
  simp only [intcycOpenTwo_def, Set.mem_sdiff, Set.mem_Icc, mem_intcycClosedOne_iff]; omega

/-- Membership characterization for `intcycClosedTwo`. -/
@[simp, grind =]
theorem mem_intcycClosedTwo_iff {i₁ i₂ t c : ℕ} :
    c ∈ intcycClosedTwo i₁ i₂ t ↔ 1 ≤ c ∧ c ≤ t ∧ (c ≤ i₁ ∧ c ≤ i₂ ∨ i₁ ≤ c ∧ i₂ ≤ c) := by
  simp only [intcycClosedTwo_def, Set.mem_sdiff, Set.mem_Icc, mem_intcycOpenOne_iff]; omega

/-- The open cyclic interval of the first kind `intcycOpenOne i₁ i₂ t` equals the open interval
`Set.Ioo (min i₁ i₂) (max i₁ i₂)`. -/
theorem intcycOpenOne_eq_Ioo (i₁ i₂ t : ℕ) :
    intcycOpenOne i₁ i₂ t = Set.Ioo (min i₁ i₂) (max i₁ i₂) := by
  ext c; exact mem_intcycOpenOne_iff

/-- `intcycOpenOne i₁ i₂ t` and `intcycClosedTwo i₁ i₂ t` are disjoint. -/
theorem disjoint_intcycOpenOne_intcycClosedTwo (i₁ i₂ t : ℕ) :
    Disjoint (intcycOpenOne i₁ i₂ t) (intcycClosedTwo i₁ i₂ t) :=
  Set.disjoint_left.mpr fun _ hc₁ hc₂ ↦ hc₂.2 hc₁

/-- A nonempty subset `Q : Set ℕ` is a **`t`-cyclic interval** if `1 ≤ t`, every element of `Q`
is positive, and `Q` equals `intcycClosedOne i₁ i₂ t` or `intcycClosedTwo i₁ i₂ t` for some
`i₁, i₂ ∈ Set.Icc 1 t`. -/
def IsTCyclicInterval (t : ℕ) (Q : Set ℕ) : Prop :=
  1 ≤ t ∧ Q.Nonempty ∧ (∀ c ∈ Q, 1 ≤ c) ∧
    ∃ i₁ ∈ Set.Icc 1 t, ∃ i₂ ∈ Set.Icc 1 t,
      Q = intcycClosedOne i₁ i₂ t ∨ Q = intcycClosedTwo i₁ i₂ t

/-- Definitional expansion of `IsTCyclicInterval`. -/
lemma isTCyclicInterval_def (t : ℕ) (Q : Set ℕ) :
    IsTCyclicInterval t Q =
      (1 ≤ t ∧ Q.Nonempty ∧ (∀ c ∈ Q, 1 ≤ c) ∧
        ∃ i₁ ∈ Set.Icc 1 t, ∃ i₂ ∈ Set.Icc 1 t,
          Q = intcycClosedOne i₁ i₂ t ∨ Q = intcycClosedTwo i₁ i₂ t) := rfl

/-- Characterization of `IsTCyclicInterval` omitting the redundant positivity and nonemptiness
clauses implied by `i₁, i₂ ∈ Set.Icc 1 t`. -/
@[simp, grind =]
theorem isTCyclicInterval_iff {t : ℕ} {Q : Set ℕ} :
    IsTCyclicInterval t Q ↔
      ∃ i₁ i₂ : ℕ, 1 ≤ i₁ ∧ i₁ ≤ t ∧ 1 ≤ i₂ ∧ i₂ ≤ t ∧
        (Q = intcycClosedOne i₁ i₂ t ∨ Q = intcycClosedTwo i₁ i₂ t) := by
  constructor
  · rintro ⟨_, _, _, i₁, hi₁, i₂, hi₂, hQ⟩
    exact ⟨i₁, i₂, hi₁.1, hi₁.2, hi₂.1, hi₂.2, hQ⟩
  · rintro ⟨i₁, i₂, hi₁1, hi₁t, hi₂1, hi₂t, hQ⟩
    have ht : 1 ≤ t := le_trans hi₁1 hi₁t
    have hne : Q.Nonempty := by
      rcases hQ with rfl | rfl
      · exact ⟨i₁, mem_intcycClosedOne_iff.mpr ⟨min_le_left i₁ i₂, le_max_left i₁ i₂⟩⟩
      · exact ⟨i₁, mem_intcycClosedTwo_iff.mpr ⟨hi₁1, hi₁t, by omega⟩⟩
    have hpos : ∀ c ∈ Q, 1 ≤ c := by
      intro c hc; rcases hQ with rfl | rfl
      · rw [mem_intcycClosedOne_iff] at hc; omega
      · exact (mem_intcycClosedTwo_iff.mp hc).1
    exact ⟨ht, hne, hpos, i₁, ⟨hi₁1, hi₁t⟩, i₂, ⟨hi₂1, hi₂t⟩, hQ⟩

/-- Every `t`-cyclic interval has `1 ≤ t`. -/
theorem IsTCyclicInterval.pos {t : ℕ} {Q : Set ℕ} (hQ : IsTCyclicInterval t Q) : 1 ≤ t := hQ.1

/-- Every `t`-cyclic interval is nonempty. -/
theorem IsTCyclicInterval.nonempty {t : ℕ} {Q : Set ℕ} (hQ : IsTCyclicInterval t Q) :
    Q.Nonempty := hQ.2.1

/-- Every `t`-cyclic interval is contained in `Set.Icc 1 t`. -/
theorem IsTCyclicInterval.subset_Icc {t : ℕ} {Q : Set ℕ} (hQ : IsTCyclicInterval t Q) :
    Q ⊆ Set.Icc 1 t := by
  obtain ⟨_, _, _, i₁, hi₁, i₂, hi₂, h⟩ := hQ
  have hi1 := hi₁.1; have hit1 := hi₁.2; have hi2 := hi₂.1; have hit2 := hi₂.2
  intro c hc; rcases h with rfl | rfl
  · rw [mem_intcycClosedOne_iff] at hc; exact ⟨by omega, by omega⟩
  · have hc' := mem_intcycClosedTwo_iff.mp hc; exact ⟨hc'.1, hc'.2.1⟩

/-- Every `t`-cyclic interval is finite. -/
theorem IsTCyclicInterval.finite {t : ℕ} {Q : Set ℕ} (hQ : IsTCyclicInterval t Q) : Q.Finite :=
  (Set.finite_Icc 1 t).subset hQ.subset_Icc

/-- For `1 ≤ t`, a nonempty subset `Q ⊆ Set.Icc 1 t` is a `t`-cyclic interval if and only if
either `Q` or `[1, t] \ Q` is a consecutive integer interval. -/
theorem isTCyclicInterval_iff_isIntInterval_or_sdiff {t : ℕ} {Q : Set ℕ} (ht : 1 ≤ t)
    (hne : Q.Nonempty) (hsub : Q ⊆ Set.Icc 1 t) :
    IsTCyclicInterval t Q ↔ IsIntInterval Q ∨ IsIntInterval (Set.Icc 1 t \ Q) := by
  constructor
  · rintro ⟨_, _, _, i₁, hi₁, i₂, hi₂, hQ | hQ⟩
    · exact Or.inl ⟨min i₁ i₂, max i₁ i₂, min_le_max, hQ⟩
    · have hi1 := hi₁.1; have hit1 := hi₁.2; have hi2 := hi₂.1; have hit2 := hi₂.2
      by_cases hgap : min i₁ i₂ + 2 ≤ max i₁ i₂
      · refine Or.inr ⟨min i₁ i₂ + 1, max i₁ i₂ - 1, by omega, ?_⟩
        ext c; simp only [Set.mem_sdiff, Set.mem_Icc, hQ, mem_intcycClosedTwo_iff]; omega
      · refine Or.inl ⟨1, t, ht, ?_⟩
        ext c; simp only [hQ, mem_intcycClosedTwo_iff, Set.mem_Icc]; omega
  · rintro (hint | hcomp)
    · obtain ⟨p, q, hpq, rfl⟩ := hint
      have hp1 : 1 ≤ p := (hsub ⟨le_rfl, hpq⟩).1
      have hqt : q ≤ t := (hsub ⟨hpq, le_rfl⟩).2
      refine ⟨ht, hne, fun c hc ↦ (hsub hc).1, p, ⟨hp1, by omega⟩, q, ⟨by omega, hqt⟩,
        Or.inl ?_⟩
      ext c; simp only [mem_intcycClosedOne_iff, Set.mem_Icc]; omega
    · obtain ⟨a, b, hab, hdiff⟩ := hcomp
      have ha1 : 1 ≤ a := (hdiff ▸ ⟨le_rfl, hab⟩ : a ∈ Set.Icc 1 t \ Q).1.1
      have hbt : b ≤ t := (hdiff ▸ ⟨hab, le_rfl⟩ : b ∈ Set.Icc 1 t \ Q).1.2
      have hnot_all : ¬ (a = 1 ∧ b = t) := by
        rintro ⟨ha_eq, hb_eq⟩
        obtain ⟨c, hc⟩ := hne
        have hcab : c ∈ Set.Icc a b := by
          have := hsub hc; simp only [Set.mem_Icc] at this ⊢; omega
        exact (hdiff ▸ hcab : c ∈ Set.Icc 1 t \ Q).2 hc
      have hQ_eq : ∀ c, c ∈ Q ↔ (1 ≤ c ∧ c ≤ t) ∧ ¬ (a ≤ c ∧ c ≤ b) := fun c ↦
        ⟨fun hc ↦ ⟨hsub hc, fun hcab ↦ (hdiff ▸ hcab : c ∈ Set.Icc 1 t \ Q).2 hc⟩,
          fun ⟨hcI, hncab⟩ ↦ by_contra fun hcQ ↦ by
            have hmem : c ∈ Set.Icc 1 t \ Q := ⟨hcI, hcQ⟩
            rw [hdiff] at hmem; exact hncab hmem⟩
      by_cases ha : a = 1
      · refine ⟨ht, hne, fun c hc ↦ (hsub hc).1, b + 1, ⟨by omega, by omega⟩, t,
          ⟨ht, le_rfl⟩, Or.inl ?_⟩
        ext c; rw [hQ_eq, mem_intcycClosedOne_iff]; omega
      · by_cases hb : b = t
        · refine ⟨ht, hne, fun c hc ↦ (hsub hc).1, 1, ⟨le_rfl, ht⟩, a - 1,
            ⟨by omega, by omega⟩, Or.inl ?_⟩
          ext c; rw [hQ_eq, mem_intcycClosedOne_iff]; omega
        · refine ⟨ht, hne, fun c hc ↦ (hsub hc).1, a - 1, ⟨by omega, by omega⟩, b + 1,
            ⟨by omega, by omega⟩, Or.inr ?_⟩
          ext c; rw [hQ_eq, mem_intcycClosedTwo_iff]; omega

private lemma isTCyclicInterval_union_mixed {t : ℕ} {Q₁ Q₂ : Set ℕ} (ht : 1 ≤ t)
    (hsub₁ : Q₁ ⊆ Set.Icc 1 t) (hsub₂ : Q₂ ⊆ Set.Icc 1 t)
    (hne : (Q₁ ∩ Q₂).Nonempty) (h₁ : IsIntInterval Q₁) (h₂ : IsIntInterval (Set.Icc 1 t \ Q₂)) :
    IsTCyclicInterval t (Q₁ ∪ Q₂) := by
  have hne_u : (Q₁ ∪ Q₂).Nonempty := ⟨h₁.nonempty.some, Or.inl h₁.nonempty.some_mem⟩
  have hsub_u : Q₁ ∪ Q₂ ⊆ Set.Icc 1 t := Set.union_subset hsub₁ hsub₂
  rw [isTCyclicInterval_iff_isIntInterval_or_sdiff ht hne_u hsub_u]
  obtain ⟨p, q, hpq, rfl⟩ := h₁
  obtain ⟨a, b, hab, hdiff₂⟩ := h₂
  obtain ⟨c, hc₁, hc₂⟩ := hne
  have hc_not : c ∉ Set.Icc a b := fun hcab ↦ (hdiff₂ ▸ hcab : c ∈ Set.Icc 1 t \ Q₂).2 hc₂
  have hdiff_u : Set.Icc 1 t \ (Set.Icc p q ∪ Q₂) = Set.Icc a b \ Set.Icc p q := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, not_or]; constructor
    · rintro ⟨hxI, hxnpq, hxn2⟩; exact ⟨hdiff₂ ▸ ⟨hxI, hxn2⟩, hxnpq⟩
    · rintro ⟨hxab, hxnpq⟩
      have hx2 : x ∈ Set.Icc 1 t \ Q₂ := hdiff₂ ▸ hxab
      exact ⟨hx2.1, hxnpq, hx2.2⟩
  have ha1 : 1 ≤ a := (hdiff₂ ▸ ⟨le_rfl, hab⟩ : a ∈ Set.Icc 1 t \ Q₂).1.1
  simp only [Set.mem_Icc] at hc₁ hc_not
  rcases Nat.lt_or_ge c a with hca | hac
  · by_cases hle : max a (q + 1) ≤ b
    · refine Or.inr ⟨max a (q + 1), b, hle, ?_⟩
      rw [hdiff_u]; ext x; simp only [Set.mem_sdiff, Set.mem_Icc]; omega
    · refine Or.inl ⟨1, t, ht, ?_⟩
      ext x; simp only [Set.mem_union, Set.mem_Icc]
      refine ⟨fun hx ↦ hsub_u hx, fun hxI ↦ by_contra fun hxn ↦ ?_⟩
      have hx2 : x ∈ Set.Icc a b := hdiff₂ ▸ ⟨hxI, fun h ↦ hxn (Or.inr h)⟩
      simp only [Set.mem_Icc] at hx2
      have hxp : p ≤ x := by omega
      have hxq : q < x := by_contra fun hle_q ↦ hxn (Or.inl ⟨hxp, Nat.le_of_not_lt hle_q⟩)
      omega
  · by_cases hle : a ≤ min b (p - 1)
    · refine Or.inr ⟨a, min b (p - 1), hle, ?_⟩
      rw [hdiff_u]; ext x; simp only [Set.mem_sdiff, Set.mem_Icc]; omega
    · refine Or.inl ⟨1, t, ht, ?_⟩
      ext x; simp only [Set.mem_union, Set.mem_Icc]
      refine ⟨fun hx ↦ hsub_u hx, fun hxI ↦ by_contra fun hxn ↦ ?_⟩
      have hx2 : x ∈ Set.Icc a b := hdiff₂ ▸ ⟨hxI, fun h ↦ hxn (Or.inr h)⟩
      simp only [Set.mem_Icc] at hx2
      have hxq : x ≤ q := by omega
      have hxp : x < p := by_contra fun hge_p ↦ hxn (Or.inl ⟨Nat.le_of_not_lt hge_p, hxq⟩)
      omega

/-- The union of two overlapping `t`-cyclic intervals is a `t`-cyclic interval. -/
theorem IsTCyclicInterval.union_of_inter_nonempty {t : ℕ} {Q₁ Q₂ : Set ℕ}
    (h₁ : IsTCyclicInterval t Q₁) (h₂ : IsTCyclicInterval t Q₂) (hne : (Q₁ ∩ Q₂).Nonempty) :
    IsTCyclicInterval t (Q₁ ∪ Q₂) := by
  have ht : 1 ≤ t := h₁.pos
  have hsub₁ := h₁.subset_Icc; have hsub₂ := h₂.subset_Icc
  have hne_u : (Q₁ ∪ Q₂).Nonempty := ⟨h₁.nonempty.some, Or.inl h₁.nonempty.some_mem⟩
  have hsub_u : Q₁ ∪ Q₂ ⊆ Set.Icc 1 t := Set.union_subset hsub₁ hsub₂
  rcases (isTCyclicInterval_iff_isIntInterval_or_sdiff ht h₁.nonempty hsub₁).mp h₁ with
    h₁int | h₁comp <;>
    rcases (isTCyclicInterval_iff_isIntInterval_or_sdiff ht h₂.nonempty hsub₂).mp h₂ with
      h₂int | h₂comp
  · exact (isTCyclicInterval_iff_isIntInterval_or_sdiff ht hne_u hsub_u).mpr
      (Or.inl (h₁int.union_of_inter_nonempty h₂int hne))
  · exact isTCyclicInterval_union_mixed ht hsub₁ hsub₂ hne h₁int h₂comp
  · rw [Set.union_comm]
    exact isTCyclicInterval_union_mixed ht hsub₂ hsub₁ (Set.inter_comm Q₁ Q₂ ▸ hne) h₂int h₁comp
  · rw [isTCyclicInterval_iff_isIntInterval_or_sdiff ht hne_u hsub_u]
    have hdiff : Set.Icc 1 t \ (Q₁ ∪ Q₂) = (Set.Icc 1 t \ Q₁) ∩ (Set.Icc 1 t \ Q₂) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]; tauto
    rw [hdiff]
    by_cases hne_d : ((Set.Icc 1 t \ Q₁) ∩ (Set.Icc 1 t \ Q₂)).Nonempty
    · exact Or.inr (h₁comp.inter_nonempty h₂comp hne_d)
    · rw [Set.not_nonempty_iff_eq_empty, ← hdiff] at hne_d
      refine Or.inl ⟨1, t, ht, ?_⟩
      ext x
      refine ⟨fun hx ↦ hsub_u hx, fun hx ↦ by_contra fun hxn ↦ ?_⟩
      have : x ∈ Set.Icc 1 t \ (Q₁ ∪ Q₂) := ⟨hx, hxn⟩
      rw [hne_d] at this; exact this

/-- Chain union of three `t`-cyclic intervals `Q₁, Q₂, Q₃` with `Q₁ ∩ Q₂` and `Q₂ ∩ Q₃`
nonempty. -/
theorem IsTCyclicInterval.union_three {t : ℕ} {Q₁ Q₂ Q₃ : Set ℕ}
    (h₁ : IsTCyclicInterval t Q₁) (h₂ : IsTCyclicInterval t Q₂) (h₃ : IsTCyclicInterval t Q₃)
    (h₁₂ : (Q₁ ∩ Q₂).Nonempty) (h₂₃ : (Q₂ ∩ Q₃).Nonempty) :
    IsTCyclicInterval t (Q₁ ∪ Q₂ ∪ Q₃) := by
  have h12 : IsTCyclicInterval t (Q₁ ∪ Q₂) := h₁.union_of_inter_nonempty h₂ h₁₂
  obtain ⟨c, hc₂, hc₃⟩ := h₂₃
  exact h12.union_of_inter_nonempty h₃ ⟨c, Or.inr hc₂, hc₃⟩

/-- If a `t`-cyclic interval `Q` contains `1` and has cardinality at most `L` with
`2 * L < t + 2`, then `Q ⊆ intcycClosedTwo L (t - L + 2) t`. -/
theorem IsTCyclicInterval.subset_intcycClosedTwo_of_one_mem_of_ncard_le {t L : ℕ} {Q : Set ℕ}
    (hQ : IsTCyclicInterval t Q) (h1 : 1 ∈ Q) (hcard : Q.ncard ≤ L) (hlt : 2 * L < t + 2) :
    Q ⊆ intcycClosedTwo L (t - L + 2) t := by
  have ht : 1 ≤ t := hQ.pos
  have hsub : Q ⊆ Set.Icc 1 t := hQ.subset_Icc
  rcases (isTCyclicInterval_iff_isIntInterval_or_sdiff ht ⟨1, h1⟩ hsub).mp hQ with
    ⟨p, q, hpq, rfl⟩ | ⟨a, b, hab, hdiff⟩
  · have hp1 : 1 ≤ p := (hsub ⟨le_rfl, hpq⟩).1
    have hp : p = 1 := le_antisymm h1.1 hp1
    subst hp
    have hq_card : (Set.Icc 1 q).ncard = q := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    have hqL : q ≤ L := hq_card ▸ hcard
    have hq1 : 1 ≤ q := h1.2
    intro c hc
    have hcI := hsub hc
    have hcL : c ≤ L := le_trans hc.2 hqL
    have hc1 : 1 ≤ c := hcI.1
    have hct : c ≤ t := hcI.2
    rw [mem_intcycClosedTwo_iff]
    exact ⟨hc1, hct, Or.inl ⟨hcL, by omega⟩⟩
  · have ha1 : 1 ≤ a := (hdiff ▸ ⟨le_rfl, hab⟩ : a ∈ Set.Icc 1 t \ Q).1.1
    have hbt : b ≤ t := (hdiff ▸ ⟨hab, le_rfl⟩ : b ∈ Set.Icc 1 t \ Q).1.2
    have ha_ne1 : a ≠ 1 := fun h ↦ (hdiff ▸ ⟨le_rfl, hab⟩ : a ∈ Set.Icc 1 t \ Q).2 (h ▸ h1)
    have hsum : (Set.Icc 1 t \ Q).ncard + Q.ncard = (Set.Icc 1 t).ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hsub (Set.finite_Icc 1 t)
    have hIcc_t : (Set.Icc 1 t).ncard = t := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    have hIcc_ab : (Set.Icc 1 t \ Q).ncard = b + 1 - a := by
      rw [hdiff, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    have hQpos : 1 ≤ Q.ncard := (Set.ncard_pos hQ.finite).mpr ⟨1, h1⟩
    have hsum' : b + 1 - a + Q.ncard = t := by omega
    have ha_le : a ≤ L + 1 := by omega
    have hb_ge : t - L + 1 ≤ b := by omega
    intro c hc
    have ⟨hc1, hct⟩ := hsub hc
    have hc_not : c < a ∨ b < c := by
      by_contra hcon
      exact (hdiff ▸ ⟨by omega, by omega⟩ : c ∈ Set.Icc 1 t \ Q).2 hc
    rw [mem_intcycClosedTwo_iff]; omega

end TCyclicInterval

/-! ### Proper edge `t`-colorings, cyclically-interval colorings, and cyclic shifts -/

section CyclicallyIntervalColoring

/-- A **proper edge `t`-coloring** of `G` is a proper edge coloring whose image equals
`Set.Icc 1 t` with `1 ≤ t`. -/
def IsProperEdgeTColoring {V : Type*} (G : SimpleGraph V) (t : ℕ) (φ : G.EdgeLabeling ℕ) :
    Prop :=
  1 ≤ t ∧ G.IsProperEdgeColoring φ ∧ Set.range φ = Set.Icc 1 t

/-- Definitional expansion of `IsProperEdgeTColoring`. -/
lemma isProperEdgeTColoring_def {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (φ : G.EdgeLabeling ℕ) :
    IsProperEdgeTColoring G t φ =
      (1 ≤ t ∧ G.IsProperEdgeColoring φ ∧ Set.range φ = Set.Icc 1 t) := rfl

/-- Characterization of `IsProperEdgeTColoring`. -/
@[simp, grind =]
theorem isProperEdgeTColoring_iff {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {φ : G.EdgeLabeling ℕ} :
    IsProperEdgeTColoring G t φ ↔
      1 ≤ t ∧ G.IsProperEdgeColoring φ ∧ Set.range φ = Set.Icc 1 t := Iff.rfl

/-- The set `α(G, t)` of all proper edge `t`-colorings of `G`. -/
def properEdgeTColoringSet {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    Set (G.EdgeLabeling ℕ) :=
  {φ | IsProperEdgeTColoring G t φ}

/-- Definitional expansion of `properEdgeTColoringSet`. -/
lemma properEdgeTColoringSet_def {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    properEdgeTColoringSet G t = {φ | IsProperEdgeTColoring G t φ} := rfl

/-- Membership characterization for `properEdgeTColoringSet`. -/
@[simp, grind =]
theorem mem_properEdgeTColoringSet_iff {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {φ : G.EdgeLabeling ℕ} :
    φ ∈ properEdgeTColoringSet G t ↔ IsProperEdgeTColoring G t φ := Iff.rfl

/-- Positivity of the color count `t` in a proper edge `t`-coloring. -/
theorem IsProperEdgeTColoring.pos {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {φ : G.EdgeLabeling ℕ} (hφ : IsProperEdgeTColoring G t φ) : 1 ≤ t := hφ.1

/-- Underlying proper edge coloring from a proper edge `t`-coloring. -/
theorem IsProperEdgeTColoring.isProperEdgeColoring {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {φ : G.EdgeLabeling ℕ} (hφ : IsProperEdgeTColoring G t φ) : G.IsProperEdgeColoring φ :=
  hφ.2.1

/-- Palette equality `Set.range φ = Set.Icc 1 t` for a proper edge `t`-coloring. -/
theorem IsProperEdgeTColoring.range_eq_Icc {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {φ : G.EdgeLabeling ℕ} (hφ : IsProperEdgeTColoring G t φ) : Set.range φ = Set.Icc 1 t :=
  hφ.2.2

/-- Every edge receives a color in `Set.Icc 1 t` under a proper edge `t`-coloring. -/
theorem IsProperEdgeTColoring.mem_Icc_apply {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {φ : G.EdgeLabeling ℕ} (hφ : IsProperEdgeTColoring G t φ) (e : G.edgeSet) :
    φ e ∈ Set.Icc 1 t :=
  hφ.range_eq_Icc ▸ Set.mem_range_self e

/-- A proper edge `t`-coloring certifies `G.lineGraph.chromaticNumber ≤ t`. -/
theorem IsProperEdgeTColoring.chromaticNumber_lineGraph_le {V : Type*} {G : SimpleGraph V}
    {t : ℕ} {φ : G.EdgeLabeling ℕ} (hφ : IsProperEdgeTColoring G t φ) :
    G.lineGraph.chromaticNumber ≤ t := by
  let ψ : G.EdgeLabeling (Fin t) := fun e ↦
    ⟨φ e - 1, by have ⟨h1, h2⟩ := hφ.mem_Icc_apply e; omega⟩
  have hψ : G.IsProperEdgeColoring ψ := by
    intro e₁ e₂ hadj hcol
    have hval := congrArg Fin.val hcol
    have ⟨h₁1, _⟩ := hφ.mem_Icc_apply e₁
    have ⟨h₂1, _⟩ := hφ.mem_Icc_apply e₂
    exact hφ.isProperEdgeColoring hadj (by dsimp only [ψ] at hval; omega)
  exact (SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
    ⟨ψ, hψ⟩).chromaticNumber_le

/-- On a graph with a finite vertex type, every proper edge `t`-coloring satisfies
`t ≤ G.edgeSet.ncard`. -/
theorem IsProperEdgeTColoring.le_ncard_edgeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {t : ℕ} {φ : G.EdgeLabeling ℕ} (hφ : IsProperEdgeTColoring G t φ) :
    t ≤ G.edgeSet.ncard := by
  have hcard_range : (Set.range φ).ncard = t := by
    rw [hφ.range_eq_Icc, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  let g : G.edgeSet → ℕ := fun e ↦ φ e
  have hle : (Set.range g).ncard ≤ (Set.univ : Set G.edgeSet).ncard := by
    rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
  change (Set.range φ).ncard ≤ (Set.univ : Set G.edgeSet).ncard at hle
  rwa [hcard_range, Set.ncard_univ, Nat.card_coe_set_eq] at hle

/-- The union `α(G)` of `properEdgeTColoringSet G t` over `χ'(G) ≤ t ≤ |E(G)|`. -/
noncomputable def properEdgeColoringSet {V : Type*} (G : SimpleGraph V) :
    Set (G.EdgeLabeling ℕ) :=
  ⋃ t ∈ Set.Icc G.lineGraph.chromaticNumber.toNat G.edgeSet.ncard,
    properEdgeTColoringSet G t

/-- Definitional expansion of `properEdgeColoringSet`. -/
lemma properEdgeColoringSet_def {V : Type*} (G : SimpleGraph V) :
    properEdgeColoringSet G =
      ⋃ t ∈ Set.Icc G.lineGraph.chromaticNumber.toNat G.edgeSet.ncard,
        properEdgeTColoringSet G t := rfl

/-- Unconditional membership characterization for `properEdgeColoringSet`. -/
theorem mem_properEdgeColoringSet_iff_exists_between {V : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling ℕ} :
    φ ∈ properEdgeColoringSet G ↔
      ∃ t : ℕ, G.lineGraph.chromaticNumber.toNat ≤ t ∧ t ≤ G.edgeSet.ncard ∧
        IsProperEdgeTColoring G t φ := by
  simp only [properEdgeColoringSet_def, Set.mem_iUnion, Set.mem_Icc,
    mem_properEdgeTColoringSet_iff, exists_prop, and_assoc]

/-- On a graph with a finite vertex type, `φ ∈ properEdgeColoringSet G` if and only if `φ` is a
proper edge `t`-coloring for some `t`. -/
@[simp, grind =]
theorem mem_properEdgeColoringSet_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {φ : G.EdgeLabeling ℕ} :
    φ ∈ properEdgeColoringSet G ↔ ∃ t : ℕ, IsProperEdgeTColoring G t φ := by
  rw [mem_properEdgeColoringSet_iff_exists_between]
  refine ⟨fun ⟨t, _, _, hφ⟩ ↦ ⟨t, hφ⟩, fun ⟨t, hφ⟩ ↦ ?_⟩
  exact ⟨t, ENat.toNat_le_of_le_natCast hφ.chromaticNumber_lineGraph_le,
    hφ.le_ncard_edgeSet, hφ⟩

/-- Edge-incidence characterization of `SimpleGraph.EdgeLabeling.incidentColorSet`, matching
Kamalian's `S_G(x, φ)`. -/
theorem mem_incidentColorSet_iff_exists_edgeSet {V : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling ℕ} {x : V} {c : ℕ} :
    c ∈ φ.incidentColorSet x ↔ ∃ e : G.edgeSet, x ∈ (e : Sym2 V) ∧ φ e = c := by
  rw [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨s(x, u), hu⟩, Sym2.mem_mk_left x u, rfl⟩
  · rintro ⟨⟨e, he⟩, hx, rfl⟩
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hx; exact ⟨u, he, rfl⟩

/-- A proper edge `t`-coloring `φ` of `G` is a **cyclically-interval `t`-coloring** if at every
vertex `x : V`, either `φ.incidentColorSet x` or `Set.Icc 1 t \ φ.incidentColorSet x` is a
consecutive integer interval. -/
def IsCyclicallyIntervalColoring {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (φ : G.EdgeLabeling ℕ) : Prop :=
  IsProperEdgeTColoring G t φ ∧
    ∀ x : V, IsIntInterval (φ.incidentColorSet x) ∨
      IsIntInterval (Set.Icc 1 t \ φ.incidentColorSet x)

/-- Definitional expansion of `IsCyclicallyIntervalColoring`. -/
lemma isCyclicallyIntervalColoring_def {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (φ : G.EdgeLabeling ℕ) :
    IsCyclicallyIntervalColoring G t φ =
      (IsProperEdgeTColoring G t φ ∧
        ∀ x : V, IsIntInterval (φ.incidentColorSet x) ∨
          IsIntInterval (Set.Icc 1 t \ φ.incidentColorSet x)) := rfl

/-- Characterization of `IsCyclicallyIntervalColoring`. -/
@[simp, grind =]
theorem isCyclicallyIntervalColoring_iff {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {φ : G.EdgeLabeling ℕ} :
    IsCyclicallyIntervalColoring G t φ ↔
      IsProperEdgeTColoring G t φ ∧
        ∀ x : V, IsIntInterval (φ.incidentColorSet x) ∨
          IsIntInterval (Set.Icc 1 t \ φ.incidentColorSet x) := Iff.rfl

/-- Underlying proper edge `t`-coloring from a cyclically-interval `t`-coloring. -/
theorem IsCyclicallyIntervalColoring.isProperEdgeTColoring {V : Type*} {G : SimpleGraph V}
    {t : ℕ} {φ : G.EdgeLabeling ℕ} (hφ : IsCyclicallyIntervalColoring G t φ) :
    IsProperEdgeTColoring G t φ := hφ.1

/-- Under a cyclically-interval `t`-coloring, the incident color set at every non-isolated vertex
is a `t`-cyclic interval. -/
theorem IsCyclicallyIntervalColoring.isTCyclicInterval_incidentColorSet {V : Type*}
    {G : SimpleGraph V} {t : ℕ} {φ : G.EdgeLabeling ℕ} (hφ : IsCyclicallyIntervalColoring G t φ)
    {x : V} (hx : ¬ G.IsIsolated x) :
    IsTCyclicInterval t (φ.incidentColorSet x) := by
  have hne : (φ.incidentColorSet x).Nonempty := (φ.incidentColorSet_nonempty_iff x).mpr hx
  have hsub : φ.incidentColorSet x ⊆ Set.Icc 1 t := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hc
    exact hφ.1.mem_Icc_apply ⟨s(x, u), hu⟩
  exact (isTCyclicInterval_iff_isIntInterval_or_sdiff hφ.1.pos hne hsub).mpr (hφ.2 x)

/-- Membership in Kamalian's class `M_t`: `G` admits a cyclically-interval `t`-coloring (with
`1 ≤ t`). -/
def IsCyclicallyIntervalTColorable {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  1 ≤ t ∧ ∃ φ : G.EdgeLabeling ℕ, IsCyclicallyIntervalColoring G t φ

/-- Definitional expansion of `IsCyclicallyIntervalTColorable`. -/
lemma isCyclicallyIntervalTColorable_def {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    IsCyclicallyIntervalTColorable G t =
      (1 ≤ t ∧ ∃ φ : G.EdgeLabeling ℕ, IsCyclicallyIntervalColoring G t φ) := rfl

/-- Characterization of `IsCyclicallyIntervalTColorable`. -/
@[simp, grind =]
theorem isCyclicallyIntervalTColorable_iff {V : Type*} {G : SimpleGraph V} {t : ℕ} :
    IsCyclicallyIntervalTColorable G t ↔
      1 ≤ t ∧ ∃ φ : G.EdgeLabeling ℕ, IsCyclicallyIntervalColoring G t φ := Iff.rfl

/-- Membership in Kamalian's class `M`: `G` admits a cyclically-interval `t`-coloring for some
`t ≥ 1`. -/
def IsCyclicallyIntervalColorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ IsCyclicallyIntervalTColorable G t

/-- Definitional expansion of `IsCyclicallyIntervalColorable`. -/
lemma isCyclicallyIntervalColorable_def {V : Type*} (G : SimpleGraph V) :
    IsCyclicallyIntervalColorable G =
      (∃ t : ℕ, 1 ≤ t ∧ IsCyclicallyIntervalTColorable G t) := rfl

/-- Characterization of `IsCyclicallyIntervalColorable`. -/
@[simp, grind =]
theorem isCyclicallyIntervalColorable_iff {V : Type*} {G : SimpleGraph V} :
    IsCyclicallyIntervalColorable G ↔ ∃ t : ℕ, IsCyclicallyIntervalTColorable G t :=
  ⟨fun ⟨t, _, h⟩ ↦ ⟨t, h⟩, fun ⟨t, h⟩ ↦ ⟨t, h.1, h⟩⟩

/-- Every graph in `M_t` belongs to `M`. -/
theorem IsCyclicallyIntervalTColorable.isCyclicallyIntervalColorable {V : Type*}
    {G : SimpleGraph V} {t : ℕ} (h : IsCyclicallyIntervalTColorable G t) :
    IsCyclicallyIntervalColorable G := ⟨t, h.1, h⟩

/-- Cyclic shift on `{1, ..., t}` sending `c < t` to `c + 1` and `t` (or `c ≥ t`) to `1`. -/
def cyclicColorShift (t c : ℕ) : ℕ := if c < t then c + 1 else 1

/-- Definitional expansion of `cyclicColorShift`. -/
lemma cyclicColorShift_def (t c : ℕ) :
    cyclicColorShift t c = if c < t then c + 1 else 1 := rfl

/-- Evaluation of `cyclicColorShift t c` when `c < t`. -/
@[simp, grind =]
theorem cyclicColorShift_of_lt {t c : ℕ} (hc : c < t) :
    cyclicColorShift t c = c + 1 := by simp [cyclicColorShift_def, hc]

/-- Evaluation of `cyclicColorShift t c` when `t ≤ c`. -/
@[simp, grind =]
theorem cyclicColorShift_of_le {t c : ℕ} (hc : t ≤ c) :
    cyclicColorShift t c = 1 := by simp [cyclicColorShift_def]; omega

private lemma cyclicColorShift_mem_Icc {t c : ℕ} (ht : 1 ≤ t) :
    cyclicColorShift t c ∈ Set.Icc 1 t := by
  by_cases hlt : c < t
  · simp [hlt]
  · have hle : t ≤ c := Nat.le_of_not_lt hlt
    simp [hle, ht]

private lemma cyclicColorShift_injOn (t : ℕ) : Set.InjOn (cyclicColorShift t) (Set.Icc 1 t) := by
  intro c₁ hc₁ c₂ hc₂ heq
  by_cases h₁ : c₁ < t <;> by_cases h₂ : c₂ < t
  · simp only [cyclicColorShift_of_lt h₁, cyclicColorShift_of_lt h₂] at heq; omega
  · simp only [cyclicColorShift_of_lt h₁, cyclicColorShift_of_le (Nat.le_of_not_lt h₂)] at heq
    have := hc₁.1; omega
  · simp only [cyclicColorShift_of_le (Nat.le_of_not_lt h₁), cyclicColorShift_of_lt h₂] at heq
    have := hc₂.1; omega
  · have := hc₁.2; have := hc₂.2; omega

private lemma cyclicColorShift_image_Icc {t : ℕ} (ht : 1 ≤ t) :
    cyclicColorShift t '' Set.Icc 1 t = Set.Icc 1 t := by
  ext y; constructor
  · rintro ⟨c, _, rfl⟩; exact cyclicColorShift_mem_Icc ht
  · rintro ⟨hy1, hyt⟩
    by_cases hy : y = 1
    · refine ⟨t, ⟨ht, le_rfl⟩, ?_⟩; simp [hy]
    · refine ⟨y - 1, ⟨by omega, by omega⟩, ?_⟩
      simp only [cyclicColorShift_of_lt (show y - 1 < t by omega)]; omega

private lemma cyclicColorShift_sdiff_image {t : ℕ} {S : Set ℕ} (ht : 1 ≤ t)
    (hsub : S ⊆ Set.Icc 1 t) :
    Set.Icc 1 t \ (cyclicColorShift t '' S) = cyclicColorShift t '' (Set.Icc 1 t \ S) := by
  ext y; constructor
  · rintro ⟨hyI, hyn⟩
    obtain ⟨c, hcI, rfl⟩ := (cyclicColorShift_image_Icc ht).symm ▸ hyI
    exact ⟨c, ⟨hcI, fun hcS ↦ hyn ⟨c, hcS, rfl⟩⟩, rfl⟩
  · rintro ⟨c, ⟨hcI, hcn⟩, rfl⟩
    exact ⟨cyclicColorShift_mem_Icc ht,
      fun ⟨c', hc', heq⟩ ↦ hcn ((cyclicColorShift_injOn t (hsub hc') hcI heq) ▸ hc')⟩

private lemma cyclicColorShift_image_interval {t : ℕ} {S : Set ℕ} (ht : 1 ≤ t)
    (hsub : S ⊆ Set.Icc 1 t) (hS : IsIntInterval S) :
    IsIntInterval (cyclicColorShift t '' S) ∨
      IsIntInterval (Set.Icc 1 t \ (cyclicColorShift t '' S)) := by
  obtain ⟨p, q, hpq, rfl⟩ := hS
  have hp1 : 1 ≤ p := (hsub ⟨le_rfl, hpq⟩).1
  have hqt : q ≤ t := (hsub ⟨hpq, le_rfl⟩).2
  by_cases hq_lt : q < t
  · refine Or.inl ⟨p + 1, q + 1, by omega, ?_⟩
    ext y; constructor
    · rintro ⟨c, ⟨hpc, hcq⟩, rfl⟩
      rw [cyclicColorShift_of_lt (by omega)]; exact ⟨by omega, by omega⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨y - 1, ⟨by omega, by omega⟩, ?_⟩; rw [cyclicColorShift_of_lt (by omega)]; omega
  · have hqt_eq : q = t := by omega
    rw [hqt_eq] at hsub ⊢
    by_cases hp1_eq : p = 1
    · rw [hp1_eq]; exact Or.inl ⟨1, t, ht, cyclicColorShift_image_Icc ht⟩
    · have hp_gt : 1 < p := by omega
      refine Or.inr ⟨2, p, hp_gt, ?_⟩
      rw [cyclicColorShift_sdiff_image ht hsub]
      ext y; constructor
      · rintro ⟨c, ⟨hcI, hcn⟩, rfl⟩
        simp only [Set.mem_Icc] at hcI hcn
        have hct : c < t := by omega
        rw [cyclicColorShift_of_lt hct]
        simp only [Set.mem_Icc]; omega
      · rintro ⟨hy2, hyp⟩
        refine ⟨y - 1, ⟨⟨by omega, by omega⟩, fun hmem ↦ ?_⟩, ?_⟩
        · simp only [Set.mem_Icc] at hmem; omega
        · rw [cyclicColorShift_of_lt (by omega)]; omega

/-- Applying the cyclic color shift `cyclicColorShift t` preserves cyclically-interval
`t`-colorings. -/
theorem IsCyclicallyIntervalColoring.compRight_cyclicColorShift {V : Type*} {G : SimpleGraph V}
    {t : ℕ} {φ : G.EdgeLabeling ℕ} (hφ : IsCyclicallyIntervalColoring G t φ) :
    IsCyclicallyIntervalColoring G t (φ.compRight (cyclicColorShift t)) := by
  have ht : 1 ≤ t := hφ.1.pos
  refine ⟨⟨ht, ?_, ?_⟩, ?_⟩
  · intro e₁ e₂ hadj heq
    exact hφ.1.isProperEdgeColoring hadj
      (cyclicColorShift_injOn t (hφ.1.mem_Icc_apply e₁) (hφ.1.mem_Icc_apply e₂) heq)
  · let g : G.edgeSet → ℕ := fun e ↦ φ e
    change Set.range (cyclicColorShift t ∘ g) = Set.Icc 1 t
    rw [Set.range_comp]
    change cyclicColorShift t '' Set.range φ = Set.Icc 1 t
    rw [hφ.1.range_eq_Icc, cyclicColorShift_image_Icc ht]
  · intro x
    rw [SimpleGraph.EdgeLabeling.incidentColorSet_compRight]
    have hsub : φ.incidentColorSet x ⊆ Set.Icc 1 t := by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hc
      exact hφ.1.mem_Icc_apply ⟨s(x, u), hu⟩
    rcases hφ.2 x with hint | hcomp
    · exact cyclicColorShift_image_interval ht hsub hint
    · have hsubc : Set.Icc 1 t \ φ.incidentColorSet x ⊆ Set.Icc 1 t := Set.sdiff_subset
      have him := cyclicColorShift_image_interval ht hsubc hcomp
      rw [← cyclicColorShift_sdiff_image ht hsub] at him
      rcases him with h1 | h2
      · exact Or.inr h1
      · have hdouble :
            Set.Icc 1 t \ (Set.Icc 1 t \ (cyclicColorShift t '' φ.incidentColorSet x)) =
              cyclicColorShift t '' φ.incidentColorSet x := by
          ext y; constructor
          · rintro ⟨hyI, hyn⟩; exact by_contra fun hny ↦ hyn ⟨hyI, hny⟩
          · rintro ⟨c, hc, rfl⟩
            exact ⟨cyclicColorShift_mem_Icc ht, fun h ↦ h.2 ⟨c, hc, rfl⟩⟩
        rw [hdouble] at h2; exact Or.inl h2

private lemma cyclicColorShift_iterate_apply {t c : ℕ} (ht : 1 ≤ t) (hc : c ∈ Set.Icc 1 t) :
    ∀ k : ℕ, ((cyclicColorShift t)^[k]) c = (c - 1 + k) % t + 1 := by
  have ⟨hc1, hct⟩ := hc
  intro k; induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    set r : ℕ := (c - 1 + k) % t
    have hr : r < t := Nat.mod_lt _ (by omega)
    have hmod : (c - 1 + (k + 1)) % t = (r + 1) % t := by
      rw [← add_assoc, Nat.add_mod (c - 1 + k) 1 t, Nat.add_mod r 1 t]
      simp [r, Nat.mod_eq_of_lt hr]
    by_cases hrt : r + 1 < t
    · rw [cyclicColorShift_of_lt hrt, hmod, Nat.mod_eq_of_lt hrt]
    · have hr_eq : r + 1 = t := by omega
      rw [cyclicColorShift_of_le (by omega), hmod, hr_eq, Nat.mod_self]

private lemma compRight_cyclicColorShift_iterate {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {φ : G.EdgeLabeling ℕ} (hφ : IsCyclicallyIntervalColoring G t φ) :
    ∀ k : ℕ, IsCyclicallyIntervalColoring G t (φ.compRight ((cyclicColorShift t)^[k])) := by
  intro k; induction k with
  | zero =>
    have hid : φ.compRight ((cyclicColorShift t)^[0]) = φ := by
      apply SimpleGraph.EdgeLabeling.ext_get; intro _ _ _; simp
    rwa [hid]
  | succ k ih =>
    have hcomp :
        φ.compRight ((cyclicColorShift t)^[k + 1]) =
          (φ.compRight ((cyclicColorShift t)^[k])).compRight (cyclicColorShift t) := by
      apply SimpleGraph.EdgeLabeling.ext_get
      intro u v huv
      simp only [SimpleGraph.EdgeLabeling.compRight_get, Function.iterate_succ_apply']
    rw [hcomp]
    exact ih.compRight_cyclicColorShift

/-- **WLOG cyclic vertex-spectrum normalization**: under any cyclically-interval `t`-coloring of a
locally finite graph, any vertex `v` of positive degree `1 ≤ G.degree v` can have its incident
color set cyclically shifted to `[1, G.degree v]`. -/
theorem IsCyclicallyIntervalColoring.exists_incidentColorSet_eq_Icc {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {t : ℕ} {φ : G.EdgeLabeling ℕ}
    (hφ : IsCyclicallyIntervalColoring G t φ) {v : V} (hv : 1 ≤ G.degree v) :
    ∃ φ' : G.EdgeLabeling ℕ,
      IsCyclicallyIntervalColoring G t φ' ∧ φ'.incidentColorSet v = Set.Icc 1 (G.degree v) := by
  have ht : 1 ≤ t := hφ.1.pos
  have hv_niso : ¬ G.IsIsolated v :=
    G.exists_adj_iff_not_isIsolated.mp ((G.degree_pos_iff_exists_adj v).mp hv)
  have hQ : IsTCyclicInterval t (φ.incidentColorSet v) :=
    hφ.isTCyclicInterval_incidentColorSet hv_niso
  have hsub : φ.incidentColorSet v ⊆ Set.Icc 1 t := hQ.subset_Icc
  have hcard_Q : (φ.incidentColorSet v).ncard = G.degree v :=
    hφ.1.isProperEdgeColoring.ncard_incidentColorSet_eq_degree v
  have hd_le_t : G.degree v ≤ t := by
    rw [← hcard_Q]
    have hle := Set.ncard_le_ncard hsub (Set.finite_Icc 1 t)
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hle; omega
  suffices hshift : ∃ k : ℕ, ((cyclicColorShift t)^[k]) '' φ.incidentColorSet v ⊆
      Set.Icc 1 (G.degree v) by
    obtain ⟨k, hk⟩ := hshift
    refine ⟨φ.compRight ((cyclicColorShift t)^[k]),
      compRight_cyclicColorShift_iterate hφ k, ?_⟩
    rw [SimpleGraph.EdgeLabeling.incidentColorSet_compRight]
    have hncard_le : (Set.Icc 1 (G.degree v)).ncard ≤
        (((cyclicColorShift t)^[k]) '' φ.incidentColorSet v).ncard := by
      have hcard' :
          (φ.compRight ((cyclicColorShift t)^[k])).incidentColorSet v =
            ((cyclicColorShift t)^[k]) '' φ.incidentColorSet v :=
        SimpleGraph.EdgeLabeling.incidentColorSet_compRight _ _ _
      have hprop' := (compRight_cyclicColorShift_iterate hφ k).1.isProperEdgeColoring
      rw [← hcard', hprop'.ncard_incidentColorSet_eq_degree,
        ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
      omega
    exact Set.eq_of_subset_of_ncard_le hk hncard_le (Set.finite_Icc 1 (G.degree v))
  rcases hφ.2 v with ⟨p, q, hpq, hQ_eq⟩ | ⟨a, b, hab, hdiff_eq⟩
  · refine ⟨t + 1 - p, ?_⟩
    have hp1 : 1 ≤ p := (hsub (hQ_eq ▸ ⟨le_rfl, hpq⟩)).1
    have hqt : q ≤ t := (hsub (hQ_eq ▸ ⟨hpq, le_rfl⟩)).2
    have hq_card : (Set.Icc p q).ncard = G.degree v := hQ_eq ▸ hcard_Q
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hq_card
    rintro _ ⟨c, hc, rfl⟩
    have hcI : c ∈ Set.Icc 1 t := hsub hc
    rw [cyclicColorShift_iterate_apply ht hcI (t + 1 - p)]
    rw [hQ_eq] at hc; simp only [Set.mem_Icc] at hc ⊢
    have hsum : c - 1 + (t + 1 - p) = t + (c - p) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  · refine ⟨t - b, ?_⟩
    have ha1 : 1 ≤ a := (hdiff_eq ▸ ⟨le_rfl, hab⟩ : a ∈ Set.Icc 1 t \ φ.incidentColorSet v).1.1
    have hbt : b ≤ t := (hdiff_eq ▸ ⟨hab, le_rfl⟩ : b ∈ Set.Icc 1 t \ φ.incidentColorSet v).1.2
    have hsum_card : (Set.Icc 1 t \ φ.incidentColorSet v).ncard +
        (φ.incidentColorSet v).ncard = (Set.Icc 1 t).ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hsub (Set.finite_Icc 1 t)
    rw [hdiff_eq, hcard_Q, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc,
      ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hsum_card
    rintro _ ⟨c, hc, rfl⟩
    have hcI : c ∈ Set.Icc 1 t := hsub hc
    have hcn : c ∉ Set.Icc a b := fun h ↦ (hdiff_eq ▸ h : c ∈ Set.Icc 1 t \ _).2 hc
    rw [cyclicColorShift_iterate_apply ht hcI (t - b)]
    simp only [Set.mem_Icc] at hcI hcn ⊢
    rcases Nat.lt_or_ge c a with hca | hac
    · have hlt_t : c - 1 + (t - b) < t := by omega
      rw [Nat.mod_eq_of_lt hlt_t]; omega
    · have hbc : b < c := by omega
      have hsum : c - 1 + (t - b) = t + (c - b - 1) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

end CyclicallyIntervalColoring

/-! ### Interval-colorability bridge and cycle/tree benchmarks -/

section BridgesAndBenchmarks

/-- Every normalized interval `t`-coloring with `1 ≤ t` is a cyclically-interval `t`-coloring. -/
theorem isCyclicallyIntervalColoring_of_isNormalizedIntervalEdgeColoring {V : Type*}
    {G : SimpleGraph V} {t : ℕ} {φ : G.EdgeLabeling ℕ} (ht : 1 ≤ t)
    (hφ : G.IsNormalizedIntervalEdgeColoring t φ) :
    IsCyclicallyIntervalColoring G t φ := by
  refine ⟨⟨ht, hφ.1, hφ.range_eq_Icc⟩, fun x ↦ ?_⟩
  by_cases hx : G.IsIsolated x
  · refine Or.inr ⟨1, t, ht, ?_⟩
    rw [(φ.incidentColorSet_eq_empty_iff x).mpr hx, Set.sdiff_empty]
  · refine Or.inl ⟨φ.minIncidentColor x, φ.maxIncidentColor x, ?_,
      hφ.isIntervalEdgeColoring.incidentColorSet_eq_Icc hx⟩
    exact φ.minIncidentColor_le_maxIncidentColor
      (hφ.isIntervalEdgeColoring.finite_incidentColorSet x)

/-- Every interval-colorable graph is cyclically-interval colorable. -/
theorem isCyclicallyIntervalColorable_of_isIntervalColorable {V : Type*} {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) : IsCyclicallyIntervalColorable G := by
  obtain ⟨t, ht, C, hC⟩ := hG
  obtain ⟨C', hC'⟩ := hC.exists_isNormalizedIntervalEdgeColoring ht
  exact ⟨t, ht, ht, C', isCyclicallyIntervalColoring_of_isNormalizedIntervalEdgeColoring ht hC'⟩

private lemma cycleGraph_adj_eq_add_or_sub {n : ℕ} (hn : 3 ≤ n) [NeZero n] {u v : Fin n} :
    (SimpleGraph.cycleGraph n).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro (h | h)
    · right; exact sub_eq_iff_eq_add'.mp (Fin.ext (h.trans h1.symm))
    · left; exact sub_eq_iff_eq_add'.mp (Fin.ext (h.trans h1.symm))
  · rintro (rfl | rfl)
    · right; rw [add_sub_cancel_left]; exact h1
    · left; rw [add_sub_cancel_left]; exact h1

private lemma cycleGraph_add_one_ne_sub_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (u : Fin n) :
    u + 1 ≠ u - 1 := by
  intro h
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have h2 : (1 + 1 : Fin n) = 0 := by
    calc (1 + 1 : Fin n) = (u + 1) - (u - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have hval : (1 + 1 : Fin n).val = 0 := congrArg Fin.val h2
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Every simple cycle `cycleGraph n` (`3 ≤ n`) admits a cyclically-interval `n`-coloring. -/
theorem isCyclicallyIntervalTColorable_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsCyclicallyIntervalTColorable (SimpleGraph.cycleGraph n) n := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  let f : ∀ u v : Fin n, (SimpleGraph.cycleGraph n).Adj u v → ℕ :=
    fun u v _ ↦ if v = u + 1 then u.val + 1 else v.val + 1
  have f_symm : ∀ (u v : Fin n) (h : (SimpleGraph.cycleGraph n).Adj u v),
      f v u h.symm = f u v h := by
    intro u v h
    rcases (cycleGraph_adj_eq_add_or_sub hn).mp h with rfl | rfl
    · have hne : u ≠ u + 1 + 1 := fun heq ↦
        cycleGraph_add_one_ne_sub_one hn (u + 1) (by
          calc (u + 1) + 1 = u := heq.symm
            _ = (u + 1) - 1 := by abel)
      simp [f, hne]
    · have hne : v ≠ v + 1 + 1 := fun heq ↦
        cycleGraph_add_one_ne_sub_one hn (v + 1) (by
          calc (v + 1) + 1 = v := heq.symm
            _ = (v + 1) - 1 := by abel)
      simp [f, hne]
  let φ : (SimpleGraph.cycleGraph n).EdgeLabeling ℕ := SimpleGraph.EdgeLabeling.mk f f_symm
  have hget : ∀ (a b : Fin n) (hab : (SimpleGraph.cycleGraph n).Adj a b),
      φ.get a b hab = f a b hab := fun _ _ _ ↦ rfl
  refine ⟨hn1, φ, ⟨hn1, ?_, ?_⟩, ?_⟩
  · rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    change f v w₁ h₁ = f v w₂ h₂ at hcol
    rcases (cycleGraph_adj_eq_add_or_sub hn).mp h₁ with h₁' | h₁' <;>
      rcases (cycleGraph_adj_eq_add_or_sub hn).mp h₂ with h₂' | h₂'
    · exact h₁'.trans h₂'.symm
    · have hne : w₂ ≠ v + 1 := fun heq ↦ cycleGraph_add_one_ne_sub_one hn v (by
        calc v + 1 = w₂ := heq.symm
          _ = v - 1 := eq_sub_of_add_eq h₂'.symm)
      simp only [f, h₁', ↓reduceIte, hne] at hcol
      exact False.elim ((SimpleGraph.cycleGraph n).ne_of_adj h₂ (Fin.ext (by omega)))
    · have hne : w₁ ≠ v + 1 := fun heq ↦ cycleGraph_add_one_ne_sub_one hn v (by
        calc v + 1 = w₁ := heq.symm
          _ = v - 1 := eq_sub_of_add_eq h₁'.symm)
      simp only [f, h₂', ↓reduceIte, hne] at hcol
      exact False.elim ((SimpleGraph.cycleGraph n).ne_of_adj h₁.symm (Fin.ext (by omega)))
    · calc w₁ = v - 1 := eq_sub_of_add_eq h₁'.symm
        _ = w₂ := (eq_sub_of_add_eq h₂'.symm).symm
  · ext c; constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ u v =>
      change f u v he ∈ Set.Icc 1 n
      dsimp only [f]; split_ifs <;> exact ⟨by omega, Fin.isLt _⟩
    · rintro ⟨hc1, hcn⟩
      let u : Fin n := ⟨c - 1, by omega⟩
      have hadj : (SimpleGraph.cycleGraph n).Adj u (u + 1) :=
        (cycleGraph_adj_eq_add_or_sub hn).mpr (Or.inl rfl)
      refine ⟨⟨s(u, u + 1), hadj⟩, ?_⟩
      change f u (u + 1) hadj = c
      simp only [f, ↓reduceIte, u]; omega
  · intro v
    have h_add : (SimpleGraph.cycleGraph n).Adj v (v + 1) :=
      (cycleGraph_adj_eq_add_or_sub hn).mpr (Or.inl rfl)
    have h_sub : (SimpleGraph.cycleGraph n).Adj v (v - 1) :=
      (cycleGraph_adj_eq_add_or_sub hn).mpr (Or.inr (by abel))
    have hc₁ : v.val + 1 ∈ φ.incidentColorSet v := by
      refine SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mpr ⟨v + 1, h_add, ?_⟩
      rw [hget]; simp [f]
    have hne_sub : v - 1 ≠ v + 1 := (cycleGraph_add_one_ne_sub_one hn v).symm
    have hc₂ : (v - 1).val + 1 ∈ φ.incidentColorSet v := by
      refine SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mpr ⟨v - 1, h_sub, ?_⟩
      rw [hget]; simp [f, hne_sub]
    have hsub_set : ∀ c ∈ φ.incidentColorSet v, c = (v - 1).val + 1 ∨ c = v.val + 1 := by
      intro c hc
      obtain ⟨w, hw, rfl⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hc
      rw [hget]
      rcases (cycleGraph_adj_eq_add_or_sub hn).mp hw with rfl | rfl
      · right; simp [f]
      · left
        have hne : w ≠ (w + 1) + 1 := fun heq ↦
          cycleGraph_add_one_ne_sub_one hn (w + 1) (by
            calc (w + 1) + 1 = w := heq.symm
              _ = (w + 1) - 1 := by abel)
        have hw_eq : (w + 1) - 1 = w := by abel
        simp [f, hne, hw_eq]
    have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
    by_cases hv0 : v.val = 0
    · have hv_zero : v = 0 := Fin.ext hv0
      subst hv_zero
      have hval_add : ((0 - 1 : Fin n).val + 1) % n = 0 := by
        have h := congrArg Fin.val (sub_add_cancel (0 : Fin n) 1)
        rwa [Fin.val_add, h1, Fin.val_zero] at h
      have hne0 : (0 - 1 : Fin n).val ≠ 0 := by
        intro h0
        have hzero : (0 - 1 : Fin n) = 0 := Fin.ext h0
        have h10 : (1 : Fin n) = 0 := by
          calc (1 : Fin n) = 0 - (0 - 1) := by abel
            _ = 0 := by rw [hzero, sub_zero]
        have := congrArg Fin.val h10; rw [h1, Fin.val_zero] at this; omega
      have hlt : (0 - 1 : Fin n).val < n := Fin.isLt _
      have hval_sub : (0 - 1 : Fin n).val = n - 1 := by
        rcases lt_or_eq_of_le (show (0 - 1 : Fin n).val + 1 ≤ n by omega) with hlt_n | heq_n
        · rw [Nat.mod_eq_of_lt hlt_n] at hval_add; omega
        · omega
      have hn_eq : (0 - 1 : Fin n).val + 1 = n := by omega
      have hc₂' : n ∈ φ.incidentColorSet 0 := by rwa [hn_eq] at hc₂
      have hc₁' : 1 ∈ φ.incidentColorSet 0 := by simpa using hc₁
      refine Or.inr ⟨2, n - 1, by omega, ?_⟩
      ext c; simp only [Set.mem_sdiff, Set.mem_Icc]; constructor
      · rintro ⟨⟨hc1, hcn⟩, hcn_inc⟩
        have hne1 : c ≠ 1 := fun h ↦ hcn_inc (h ▸ hc₁')
        have hnen : c ≠ n := fun h ↦ hcn_inc (h ▸ hc₂')
        omega
      · rintro ⟨hc2, hcn1⟩
        refine ⟨⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
        rcases hsub_set c hmem with rfl | rfl
        · rw [hval_sub] at hcn1; omega
        · simp at hc2
    · have hval_add : ((v - 1 : Fin n).val + 1) % n = v.val := by
        have h := congrArg Fin.val (sub_add_cancel v 1)
        rwa [Fin.val_add, h1] at h
      have hlt_sub : (v - 1 : Fin n).val < n := Fin.isLt _
      have hlt_v : v.val < n := Fin.isLt _
      have hval_sub : (v - 1 : Fin n).val = v.val - 1 := by
        by_cases heq : (v - 1 : Fin n).val + 1 = n
        · rw [heq, Nat.mod_self] at hval_add; exact absurd hval_add.symm hv0
        · rw [Nat.mod_eq_of_lt (by omega)] at hval_add; omega
      have hv_eq : (v - 1).val + 1 = v.val := by omega
      have hc₂' : v.val ∈ φ.incidentColorSet v := by rwa [hv_eq] at hc₂
      refine Or.inl ⟨v.val, v.val + 1, by omega, ?_⟩
      ext c; simp only [Set.mem_Icc]; constructor
      · intro hc; rcases hsub_set c hc with rfl | rfl <;> omega
      · rintro ⟨hc1, hc2⟩
        rcases (by omega : c = v.val ∨ c = v.val + 1) with rfl | rfl
        · exact hc₂'
        · exact hc₁

/-- Every simple cycle `cycleGraph n` (`3 ≤ n`) is cyclically-interval colorable. -/
theorem isCyclicallyIntervalColorable_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsCyclicallyIntervalColorable (SimpleGraph.cycleGraph n) :=
  (isCyclicallyIntervalTColorable_cycleGraph hn).isCyclicallyIntervalColorable

/-- The complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`) admits a cyclically-interval
`3`-coloring. -/
theorem isCyclicallyIntervalTColorable_top_fin_three :
    IsCyclicallyIntervalTColorable (⊤ : SimpleGraph (Fin 3)) 3 := by
  rw [← SimpleGraph.cycleGraph_three_eq_top]
  exact isCyclicallyIntervalTColorable_cycleGraph (by omega)

/-- Separation witness: `K₃` (`⊤ : SimpleGraph (Fin 3)`) is cyclically-interval colorable but
not interval colorable. -/
theorem isCyclicallyIntervalColorable_top_fin_three_and_not_isIntervalColorable :
    IsCyclicallyIntervalColorable (⊤ : SimpleGraph (Fin 3)) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsIntervalColorable :=
  ⟨isCyclicallyIntervalTColorable_top_fin_three.isCyclicallyIntervalColorable,
    SimpleGraph.not_isIntervalColorable_top_fin_three⟩

universe u

private lemma tree_degree_induce_le {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Set V) [Fintype s] [DecidableRel (G.induce s).Adj] (x : s) :
    (G.induce s).degree x ≤ G.degree x.1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_le_of_injective
    (fun y : (G.induce s).neighborSet x ↦ ⟨y.1.1, y.2⟩) ?_
  exact fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : G.neighborSet x.1 → V) h))

private lemma tree_degree_induce_compl_lt_of_adj {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w) [Fintype ({u}ᶜ : Set V)]
    [DecidableRel (G.induce ({u}ᶜ : Set V)).Adj] :
    (G.induce ({u}ᶜ : Set V)).degree ⟨w, Set.mem_compl_singleton_iff.2 hadj.ne.symm⟩ <
      G.degree w := by
  classical
  set w' : ({u}ᶜ : Set V) := ⟨w, Set.mem_compl_singleton_iff.2 hadj.ne.symm⟩
  let img : Finset V := ((G.induce ({u}ᶜ : Set V)).neighborFinset w').map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : img ⊆ G.neighborFinset w := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hz
    exact (SimpleGraph.mem_neighborFinset G w y.1).2
      ((SimpleGraph.mem_neighborFinset _ w' y).1 hy)
  have hu_mem : u ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w u).2 hadj.symm
  have hu_not : u ∉ img := fun h ↦ by
    obtain ⟨y, _, hyu⟩ := Finset.mem_map.1 h
    exact y.2 (Set.mem_singleton_iff.2 hyu)
  have hss : img ⊂ G.neighborFinset w :=
    Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hu_not (heq ▸ hu_mem)⟩
  simpa [img, SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_lt_card hss

private lemma exists_fresh_ordConnected_color {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : ℕ} {w : V} {C : G.EdgeLabeling ℕ}
    (hC_proper : G.IsProperEdgeColoring C) (hC_mem : ∀ e : G.edgeSet, C e ∈ Set.Icc 1 M)
    (hC_ord : Set.OrdConnected (C.incidentColorSet w)) (hdeg : G.degree w < M) :
    ∃ col : ℕ, col ∈ Set.Icc 1 M ∧ col ∉ C.incidentColorSet w ∧
      Set.OrdConnected (insert col (C.incidentColorSet w)) := by
  classical
  by_cases hw_iso : G.IsIsolated w
  · refine ⟨1, ⟨le_rfl, by omega⟩, ?_, ?_⟩
    · rw [(C.incidentColorSet_eq_empty_iff w).mpr hw_iso]; exact Set.notMem_empty 1
    · rw [(C.incidentColorSet_eq_empty_iff w).mpr hw_iso]
      simpa using Set.ordConnected_singleton
  · have hne : (C.incidentColorSet w).Nonempty := (C.incidentColorSet_nonempty_iff w).mpr hw_iso
    have hfin : (C.incidentColorSet w).Finite := C.finite_incidentColorSet w
    let a : ℕ := sInf (C.incidentColorSet w)
    let b : ℕ := sSup (C.incidentColorSet w)
    have hS_eq : C.incidentColorSet w = Set.Icc a b :=
      (hne.ordConnected_iff_of_bdd (OrderBot.bddBelow _) hfin.bddAbove).mp hC_ord
    have ha_mem : a ∈ Set.Icc 1 M := by
      obtain ⟨z, hz, heq⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp
        (Nat.sInf_mem hne)
      change sInf (C.incidentColorSet w) ∈ Set.Icc 1 M
      rw [← heq, SimpleGraph.EdgeLabeling.get_eq]; exact hC_mem ⟨s(w, z), hz⟩
    have hb_mem : b ∈ Set.Icc 1 M := by
      obtain ⟨z, hz, heq⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp
        (Nat.sSup_mem hne hfin.bddAbove)
      change sSup (C.incidentColorSet w) ∈ Set.Icc 1 M
      rw [← heq, SimpleGraph.EdgeLabeling.get_eq]; exact hC_mem ⟨s(w, z), hz⟩
    have ha1 : 1 ≤ a := ha_mem.1
    have hbM : b ≤ M := hb_mem.2
    have hab : a ≤ b := le_csSup hfin.bddAbove (Nat.sInf_mem hne)
    have hcard_ab : b + 1 - a = G.degree w := by
      have := hC_proper.ncard_incidentColorSet_eq_degree w
      rw [hS_eq, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at this; omega
    by_cases hb_lt : b < M
    · refine ⟨b + 1, ⟨by omega, by omega⟩, ?_, ?_⟩
      · rw [hS_eq]; simp only [Set.mem_Icc]; omega
      · have hins : insert (b + 1) (C.incidentColorSet w) = Set.Icc a (b + 1) := by
          rw [hS_eq]; ext x; simp only [Set.mem_insert_iff, Set.mem_Icc]; omega
        rw [hins]; exact Set.ordConnected_Icc
    · have ha_gt : 1 < a := by omega
      refine ⟨a - 1, ⟨by omega, by omega⟩, ?_, ?_⟩
      · rw [hS_eq]; simp only [Set.mem_Icc]; omega
      · have hins : insert (a - 1) (C.incidentColorSet w) = Set.Icc (a - 1) b := by
          rw [hS_eq]; ext x; simp only [Set.mem_insert_iff, Set.mem_Icc]; omega
        rw [hins]; exact Set.ordConnected_Icc

private theorem exists_interval_coloring_tree_aux (M : ℕ) (hM : 1 ≤ M) :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTree → (∀ v, G.degree v ≤ M) →
        ∃ C : G.EdgeLabeling ℕ,
          G.IsProperEdgeColoring C ∧
          (∀ e : G.edgeSet, C e ∈ Set.Icc 1 M) ∧
          (∀ v : V, Set.OrdConnected (C.incidentColorSet v)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard hT hdeg
    classical
    by_cases hnt : Nontrivial V
    · obtain ⟨u, hu⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, hadj_uw, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hu
      set s : Set V := {u}ᶜ
      have _ : Fintype s := Subtype.fintype (· ∈ s)
      set G' : SimpleGraph s := G.induce s
      have hT' : G'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hu, hT.isAcyclic.induce s⟩
      have hcard' : Fintype.card s < n := by
        rw [← hcard]
        have heq : Fintype.card s = (Finset.univ.erase u).card :=
          Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp [s])
        simpa [heq] using Finset.card_erase_lt_of_mem (Finset.mem_univ u)
      obtain ⟨C', hC'_proper, hC'_mem, hC'_ord⟩ := ih (Fintype.card s) hcard' G' rfl hT'
        (fun x ↦ (tree_degree_induce_le G s x).trans (hdeg x.1))
      set w' : s := ⟨w, Set.mem_compl_singleton_iff.2 hadj_uw.ne.symm⟩
      have hdeg_w' : G'.degree w' < M :=
        lt_of_lt_of_le (tree_degree_induce_compl_lt_of_adj G hadj_uw) (hdeg w)
      obtain ⟨col, hcol_mem, hcol_fresh, hcol_ord⟩ :=
        exists_fresh_ordConnected_color hC'_proper hC'_mem (hC'_ord w') hdeg_w'
      let f : ∀ a b : V, G.Adj a b → ℕ := fun a b hab ↦
        if ha : a = u then col else if hb : b = u then col else
          C' ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
      let C : G.EdgeLabeling ℕ := SimpleGraph.EdgeLabeling.mk f (fun a b _ ↦ by
        by_cases ha : a = u <;> by_cases hb : b = u <;> simp [f, ha, hb, Sym2.eq_swap])
      have hproper : G.IsProperEdgeColoring C := by
        rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
        intro v x₁ x₂ h₁ h₂ hcol
        change f v x₁ h₁ = f v x₂ h₂ at hcol
        by_cases hv : v = u
        · subst hv; exact (huniq x₁ h₁).trans (huniq x₂ h₂).symm
        · by_cases hx₁ : x₁ = u <;> by_cases hx₂ : x₂ = u
          · exact hx₁.trans hx₂.symm
          · simp only [f, hv, hx₁, hx₂, ↓reduceDIte] at hcol
            have hvw : v = w := huniq v (hx₁ ▸ h₁).symm; subst hvw
            exact False.elim (hcol_fresh (SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mpr
              ⟨⟨x₂, hx₂⟩, h₂, hcol.symm⟩))
          · simp only [f, hv, hx₁, hx₂, ↓reduceDIte] at hcol
            have hvw : v = w := huniq v (hx₂ ▸ h₂).symm; subst hvw
            exact False.elim (hcol_fresh (SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mpr
              ⟨⟨x₁, hx₁⟩, h₁, hcol⟩))
          · simp only [f, hv, hx₁, hx₂, ↓reduceDIte] at hcol
            have hC' := SimpleGraph.isProperEdgeColoring_iff_forall_adj.1 hC'_proper
            exact congrArg (Subtype.val : s → V) (hC' ⟨v, hv⟩ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h₁ h₂ hcol)
      have hget_l : ∀ (b : V) (hb : G.Adj u b), C.get u b hb = col :=
        fun _ _ ↦ by change f _ _ _ = col; simp [f]
      have hget_r : ∀ (a : V) (ha : a ≠ u) (hab : G.Adj a u), C.get a u hab = col :=
        fun _ ha _ ↦ by change f _ _ _ = col; simp [f, ha]
      have hget : ∀ (a b : V) (ha : a ≠ u) (hb : b ≠ u) (hab : G.Adj a b),
          C.get a b hab = C'.get ⟨a, ha⟩ ⟨b, hb⟩ hab :=
        fun _ _ ha hb _ ↦ by change f _ _ _ = C' _; simp [f, ha, hb]
      refine ⟨C, hproper, ?_, ?_⟩
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
        change f a b he ∈ Set.Icc 1 M
        dsimp only [f]; split_ifs with ha hb
        · exact hcol_mem
        · exact hcol_mem
        · exact hC'_mem ⟨s(⟨a, ha⟩, ⟨b, hb⟩), he⟩
      · intro v
        by_cases hv : v = u
        · rw [hv]
          have hinc : C.incidentColorSet u = {col} := Set.ext fun c ↦ by
            simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hget_l z hz,
              fun h ↦ ⟨w, hadj_uw, h ▸ hget_l w hadj_uw⟩⟩
          rw [hinc]; exact Set.ordConnected_singleton
        · by_cases hvw : v = w
          · rw [hvw]
            have hinc : C.incidentColorSet w = insert col (C'.incidentColorSet w') := by
              ext c; simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff,
                Set.mem_insert_iff]
              constructor
              · rintro ⟨z, hz, rfl⟩
                by_cases hzu : z = u
                · left; subst hzu; exact hget_r w hadj_uw.ne.symm hz
                · right; exact ⟨⟨z, hzu⟩, hz, (hget w z hadj_uw.ne.symm hzu hz).symm⟩
              · rintro (rfl | ⟨⟨z, hzu⟩, hz, rfl⟩)
                · exact ⟨u, hadj_uw.symm, hget_r w hadj_uw.ne.symm hadj_uw.symm⟩
                · exact ⟨z, hz, hget w z hadj_uw.ne.symm hzu hz⟩
            rw [hinc]; exact hcol_ord
          · have hinc : C.incidentColorSet v = C'.incidentColorSet ⟨v, hv⟩ := Set.ext fun c ↦ by
              simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff]
              exact ⟨fun ⟨z, hz, h⟩ ↦
                let hzu : z ≠ u := fun he ↦ hvw (huniq v (he ▸ hz).symm)
                ⟨⟨z, hzu⟩, hz, h ▸ (hget v z hv hzu hz).symm⟩,
                fun ⟨⟨z, hzu⟩, hz, h⟩ ↦ ⟨z, hz, h ▸ hget v z hv hzu hz⟩⟩
            rw [hinc]; exact hC'_ord ⟨v, hv⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      let C : G.EdgeLabeling ℕ := fun _ ↦ 1
      refine ⟨C, ?_, fun _ ↦ ⟨le_rfl, hM⟩, fun v ↦ ?_⟩
      · rintro ⟨s, hs⟩ _ _
        induction s using Sym2.ind with | _ a b =>
        exact (G.ne_of_adj hs (Subsingleton.elim a b)).elim
      · have hinc : C.incidentColorSet v = ∅ := Set.eq_empty_of_forall_notMem fun c hc ↦ by
          obtain ⟨u, hu, _⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hc
          exact G.ne_of_adj hu (Subsingleton.elim v u)
        rw [hinc]; exact Set.ordConnected_empty

/-- Every finite nontrivial tree admits a normalized interval `G.maxDegree`-coloring. -/
theorem exists_isNormalizedIntervalEdgeColoring_maxDegree_of_isTree {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    ∃ C : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring G.maxDegree C := by
  have hΔ : 1 ≤ G.maxDegree := by
    calc 1 = G.minDegree := hT.minDegree_eq_one_of_nontrivial.symm
      _ ≤ G.maxDegree := G.minDegree_le_maxDegree
  obtain ⟨C, hproper, hmem, hord⟩ :=
    exists_interval_coloring_tree_aux G.maxDegree hΔ (Fintype.card V) G rfl hT
      G.degree_le_maxDegree
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hsub : C.incidentColorSet v₀ ⊆ (Finset.Icc 1 G.maxDegree : Set ℕ) := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hc
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (hmem ⟨s(v₀, u), hu⟩))
  have hcard : ((Finset.Icc 1 G.maxDegree : Finset ℕ) : Set ℕ).ncard ≤
      (C.incidentColorSet v₀).ncard := by
    rw [Set.ncard_coe_finset, Nat.card_Icc, hproper.ncard_incidentColorSet_eq_degree v₀, hv₀]
    omega
  have hinc_eq : C.incidentColorSet v₀ = Set.Icc 1 G.maxDegree := by
    simpa [Finset.coe_Icc] using Set.eq_of_subset_of_ncard_le hsub hcard (Finset.finite_toSet _)
  have hrange : Set.range C = Set.Ico 1 (1 + G.maxDegree) := by
    ext c; constructor
    · rintro ⟨e, rfl⟩; have ⟨h1, h2⟩ := hmem e; simp only [Set.mem_Ico]; omega
    · rintro ⟨hc1, hc2⟩
      have hc_mem : c ∈ C.incidentColorSet v₀ := by rw [hinc_eq]; exact ⟨hc1, by omega⟩
      obtain ⟨u, hu, rfl⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hc_mem
      exact ⟨⟨s(v₀, u), hu⟩, rfl⟩
  exact ⟨C, hproper, hrange, hord⟩

/-- Every finite nontrivial tree is interval colorable. -/
theorem isIntervalColorable_of_isTree {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) : G.IsIntervalColorable := by
  classical
  have _ := Fintype.ofFinite V
  obtain ⟨C, hC⟩ := exists_isNormalizedIntervalEdgeColoring_maxDegree_of_isTree hT
  have hΔ : 0 < G.maxDegree := by
    calc 0 < 1 := Nat.one_pos
      _ = G.minDegree := hT.minDegree_eq_one_of_nontrivial.symm
      _ ≤ G.maxDegree := G.minDegree_le_maxDegree
  exact ⟨G.maxDegree, hΔ, C, hC.isIntervalEdgeColoring⟩

/-- Every finite nontrivial tree is cyclically-interval colorable. -/
theorem isCyclicallyIntervalColorable_of_isTree {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) : IsCyclicallyIntervalColorable G :=
  isCyclicallyIntervalColorable_of_isIntervalColorable (isIntervalColorable_of_isTree hT)

end BridgesAndBenchmarks

end Papers.arxiv_1305_6866
