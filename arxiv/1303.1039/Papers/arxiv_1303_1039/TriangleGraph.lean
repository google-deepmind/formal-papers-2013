module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1303_1039.TriangleGraphGeom

/-!
# Triangle Graphs $T_{k,l,m}$: Degree Structure and Non-Colorability (Theorem 3)

Formalizes the degree structure and Theorem 3 from Section 2 of
Petros A. Petrosyan's *On interval edge-colorings of outerplanar graphs* (`arXiv:1303.1039`,
2013-03-05) on the triangle-graph family $T_{k,l,m}$ (`triangleGraph k l m` for `1 ≤ k, l, m`):

- Exact vertex degrees (`4` on the central triangle `{x, y, z}` and `2` on all internal path
  vertices) and `maxDegree = 4` (`triangleGraph_maxDegree_eq_four`).
- Non-interval-colorability (`theorem_3`): for all `1 ≤ k, l, m`,
  `¬ (triangleGraph k l m).IsIntervalColorable`, proved by parity propagation along the odd-length
  internal vertex paths and parity balance in degree-`4` incident color intervals.
- Figure 1 (`pic1.eps`) realization (`fig1_triangleGraph_one`): `triangleGraph 1 1 1` is
  `2`-vertex-connected, outerplanar, has `maxDegree = 4`, and is not interval colorable.

## Main declarations

- `triangleGraph_degree_x`, `triangleGraph_degree_y`, `triangleGraph_degree_z`,
  `triangleGraph_degree_u`, `triangleGraph_degree_v`, `triangleGraph_degree_w`,
  `triangleGraph_maxDegree_eq_four`.
- `theorem_3`, `fig1_triangleGraph_one`.

## Source correspondence

- `article.tex` (Section 2, Figure 1 `pic1.eps`, and Theorem 3
  `\label{mytheorem3}`): `triangleGraph_maxDegree_eq_four`, `theorem_3`,
  `fig1_triangleGraph_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Vertex Degrees and Maximum Degree of $T_{k,l,m}$ -/

section DegreeStructure

private def uPrev (k l m : ℕ) (i : Fin (2 * k - 1)) : TriangleVert k l m :=
  if h : i.1 = 0 then .x else .u ⟨i.1 - 1, by omega⟩

private def uNext (k l m : ℕ) (i : Fin (2 * k - 1)) : TriangleVert k l m :=
  if h : i.1 + 1 = 2 * k - 1 then .y else .u ⟨i.1 + 1, by omega⟩

private def vPrev (k l m : ℕ) (j : Fin (2 * l - 1)) : TriangleVert k l m :=
  if h : j.1 = 0 then .y else .v ⟨j.1 - 1, by omega⟩

private def vNext (k l m : ℕ) (j : Fin (2 * l - 1)) : TriangleVert k l m :=
  if h : j.1 + 1 = 2 * l - 1 then .z else .v ⟨j.1 + 1, by omega⟩

private def wPrev (k l m : ℕ) (p : Fin (2 * m - 1)) : TriangleVert k l m :=
  if h : p.1 = 0 then .x else .w ⟨p.1 - 1, by omega⟩

private def wNext (k l m : ℕ) (p : Fin (2 * m - 1)) : TriangleVert k l m :=
  if h : p.1 + 1 = 2 * m - 1 then .z else .w ⟨p.1 + 1, by omega⟩

private lemma uPrev_ne_uNext {k l m : ℕ} (i : Fin (2 * k - 1)) : uPrev k l m i ≠ uNext k l m i := by
  dsimp [uPrev, uNext]; split_ifs with h1 h2
  · simp
  · simp
  · simp
  · intro heq; have := congrArg Fin.val (TriangleVert.u.inj heq); dsimp at this; omega

private lemma vPrev_ne_vNext {k l m : ℕ} (j : Fin (2 * l - 1)) : vPrev k l m j ≠ vNext k l m j := by
  dsimp [vPrev, vNext]; split_ifs with h1 h2
  · simp
  · simp
  · simp
  · intro heq; have := congrArg Fin.val (TriangleVert.v.inj heq); dsimp at this; omega

private lemma wPrev_ne_wNext {k l m : ℕ} (p : Fin (2 * m - 1)) : wPrev k l m p ≠ wNext k l m p := by
  dsimp [wPrev, wNext]; split_ifs with h1 h2
  · simp
  · simp
  · simp
  · intro heq; have := congrArg Fin.val (TriangleVert.w.inj heq); dsimp at this; omega

private lemma neighborFinset_u {k l m : ℕ} (i : Fin (2 * k - 1)) :
    (triangleGraph k l m).neighborFinset (.u i) = {uPrev k l m i, uNext k l m i} := by
  ext b; rw [mem_neighborFinset, triangleGraph_adj_u_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨j, rfl, h⟩)
    · left; simp [uPrev, hi]
    · right; simp [uNext, hi]
    · rcases h with h | h
      · right; have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
        simp [uNext, show i.1 + 1 ≠ 2 * k - 1 by omega, hj]
      · left; have hj : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [uPrev, show i.1 ≠ 0 by omega, hj]
  · rintro (rfl | rfl)
    · dsimp [uPrev]; split_ifs with h0
      · exact Or.inl ⟨rfl, h0⟩
      · exact Or.inr (Or.inr ⟨⟨i.1 - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩)
    · dsimp [uNext]; split_ifs with hlast
      · exact Or.inr (Or.inl ⟨rfl, hlast⟩)
      · exact Or.inr (Or.inr ⟨⟨i.1 + 1, by omega⟩, rfl, Or.inl rfl⟩)

private lemma neighborFinset_v {k l m : ℕ} (j : Fin (2 * l - 1)) :
    (triangleGraph k l m).neighborFinset (.v j) = {vPrev k l m j, vNext k l m j} := by
  ext b; rw [mem_neighborFinset, triangleGraph_adj_v_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨q, rfl, h⟩)
    · left; simp [vPrev, hj]
    · right; simp [vNext, hj]
    · rcases h with h | h
      · right; have hq : q = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
        simp [vNext, show j.1 + 1 ≠ 2 * l - 1 by omega, hq]
      · left; have hq : q = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [vPrev, show j.1 ≠ 0 by omega, hq]
  · rintro (rfl | rfl)
    · dsimp [vPrev]; split_ifs with h0
      · exact Or.inl ⟨rfl, h0⟩
      · exact Or.inr (Or.inr ⟨⟨j.1 - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩)
    · dsimp [vNext]; split_ifs with hlast
      · exact Or.inr (Or.inl ⟨rfl, hlast⟩)
      · exact Or.inr (Or.inr ⟨⟨j.1 + 1, by omega⟩, rfl, Or.inl rfl⟩)

private lemma neighborFinset_w {k l m : ℕ} (p : Fin (2 * m - 1)) :
    (triangleGraph k l m).neighborFinset (.w p) = {wPrev k l m p, wNext k l m p} := by
  ext b; rw [mem_neighborFinset, triangleGraph_adj_w_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨q, rfl, h⟩)
    · left; simp [wPrev, hp]
    · right; simp [wNext, hp]
    · rcases h with h | h
      · right; have hq : q = ⟨p.1 + 1, by omega⟩ := Fin.ext h.symm
        simp [wNext, show p.1 + 1 ≠ 2 * m - 1 by omega, hq]
      · left; have hq : q = ⟨p.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [wPrev, show p.1 ≠ 0 by omega, hq]
  · rintro (rfl | rfl)
    · dsimp [wPrev]; split_ifs with h0
      · exact Or.inl ⟨rfl, h0⟩
      · exact Or.inr (Or.inr ⟨⟨p.1 - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩)
    · dsimp [wNext]; split_ifs with hlast
      · exact Or.inr (Or.inl ⟨rfl, hlast⟩)
      · exact Or.inr (Or.inr ⟨⟨p.1 + 1, by omega⟩, rfl, Or.inl rfl⟩)

/-- Every internal vertex `u i` of `triangleGraph k l m` has degree `2`. -/
theorem triangleGraph_degree_u {k l m : ℕ} (i : Fin (2 * k - 1)) :
    (triangleGraph k l m).degree (.u i) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_u, Finset.card_pair (uPrev_ne_uNext i)]

/-- Every internal vertex `v j` of `triangleGraph k l m` has degree `2`. -/
theorem triangleGraph_degree_v {k l m : ℕ} (j : Fin (2 * l - 1)) :
    (triangleGraph k l m).degree (.v j) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_v, Finset.card_pair (vPrev_ne_vNext j)]

/-- Every internal vertex `w p` of `triangleGraph k l m` has degree `2`. -/
theorem triangleGraph_degree_w {k l m : ℕ} (p : Fin (2 * m - 1)) :
    (triangleGraph k l m).degree (.w p) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_w, Finset.card_pair (wPrev_ne_wNext p)]

private lemma degree_eq_four_of_neighborFinset {k l m : ℕ} {v a b c d : TriangleVert k l m}
    (hnb : (triangleGraph k l m).neighborFinset v = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (triangleGraph k l m).degree v = 4 := by
  rw [← card_neighborFinset_eq_degree, hnb,
    Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_pair hcd]

/-- Central vertex `x` of `triangleGraph k l m` (`1 ≤ k, m`) has degree `4`. -/
theorem triangleGraph_degree_x {k l m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (triangleGraph k l m).degree .x = 4 := by
  let u₀ : Fin (2 * k - 1) := ⟨0, by omega⟩
  let w₀ : Fin (2 * m - 1) := ⟨0, by omega⟩
  have hnb : (triangleGraph k l m).neighborFinset .x = {.y, .z, .u u₀, .w w₀} := by
    ext b; rw [mem_neighborFinset, triangleGraph_adj_x_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | ⟨i, rfl, hi⟩ | ⟨p, rfl, hp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (congrArg TriangleVert.u (Fin.ext hi))))
      · exact Or.inr (Or.inr (Or.inr (congrArg TriangleVert.w (Fin.ext hp))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨u₀, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨w₀, rfl, rfl⟩))
  exact degree_eq_four_of_neighborFinset hnb
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Central vertex `y` of `triangleGraph k l m` (`1 ≤ k, l`) has degree `4`. -/
theorem triangleGraph_degree_y {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (triangleGraph k l m).degree .y = 4 := by
  let uL : Fin (2 * k - 1) := ⟨2 * k - 2, by omega⟩
  let v₀ : Fin (2 * l - 1) := ⟨0, by omega⟩
  have hnb : (triangleGraph k l m).neighborFinset .y = {.x, .z, .u uL, .v v₀} := by
    ext b; rw [mem_neighborFinset, triangleGraph_adj_y_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | ⟨i, rfl, hi⟩ | ⟨j, rfl, hj⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (congrArg TriangleVert.u (Fin.ext (by dsimp [uL]; omega)))))
      · exact Or.inr (Or.inr (Or.inr (congrArg TriangleVert.v (Fin.ext hj))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨uL, rfl, by dsimp [uL]; omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v₀, rfl, rfl⟩))
  exact degree_eq_four_of_neighborFinset hnb
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Central vertex `z` of `triangleGraph k l m` (`1 ≤ l, m`) has degree `4`. -/
theorem triangleGraph_degree_z {k l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (triangleGraph k l m).degree .z = 4 := by
  let vL : Fin (2 * l - 1) := ⟨2 * l - 2, by omega⟩
  let wL : Fin (2 * m - 1) := ⟨2 * m - 2, by omega⟩
  have hnb : (triangleGraph k l m).neighborFinset .z = {.x, .y, .v vL, .w wL} := by
    ext b; rw [mem_neighborFinset, triangleGraph_adj_z_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | ⟨j, rfl, hj⟩ | ⟨p, rfl, hp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (congrArg TriangleVert.v (Fin.ext (by dsimp [vL]; omega)))))
      · exact Or.inr (Or.inr (Or.inr (congrArg TriangleVert.w (Fin.ext (by dsimp [wL]; omega)))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨vL, rfl, by dsimp [vL]; omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨wL, rfl, by dsimp [wL]; omega⟩))
  exact degree_eq_four_of_neighborFinset hnb
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- The triangle graph `triangleGraph k l m` (`1 ≤ k, l, m`) has maximum degree `4`. -/
theorem triangleGraph_maxDegree_eq_four {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (triangleGraph k l m).maxDegree = 4 := by
  have hle : (triangleGraph k l m).maxDegree ≤ 4 := by
    refine (triangleGraph k l m).maxDegree_le_of_forall_degree_le 4 fun v ↦ ?_
    cases v with
    | x => rw [triangleGraph_degree_x hk hm]
    | y => rw [triangleGraph_degree_y hk hl]
    | z => rw [triangleGraph_degree_z hl hm]
    | u i => rw [triangleGraph_degree_u i]; omega
    | v j => rw [triangleGraph_degree_v j]; omega
    | w p => rw [triangleGraph_degree_w p]; omega
  exact le_antisymm hle
    (triangleGraph_degree_x hk hm ▸ (triangleGraph k l m).degree_le_maxDegree .x)

end DegreeStructure

/-! ### 2. Non-Interval-Colorability of $T_{k,l,m}$ (Theorem 3) -/

section NonColorability

private lemma path_parity_flip {k : ℕ} (hk : 1 ≤ k) (P : ℕ → ℕ)
    (hstep : ∀ r : ℕ, r < 2 * k - 1 → (Even (P r) ↔ Odd (P (r + 1)))) :
    Even (P 0) ↔ Odd (P (2 * k - 1)) := by
  have hodd : ∀ m : ℕ, 2 * m + 1 ≤ 2 * k - 1 → (Even (P 0) ↔ Odd (P (2 * m + 1))) := by
    intro m hm
    induction m with
    | zero => exact hstep 0 (by omega)
    | succ m ih =>
      have hprev := ih (by omega)
      have h1 := hstep (2 * m + 1) (by omega)
      have h2 := hstep (2 * m + 2) (by omega)
      have hp : Even (P 0) ↔ ¬ Even (P (2 * m + 1)) := by
        simpa [← Nat.not_even_iff_odd] using hprev
      have h1' : Even (P (2 * m + 1)) ↔ ¬ Even (P (2 * m + 2)) := by
        simpa [← Nat.not_even_iff_odd] using h1
      have h2' : Even (P (2 * m + 2)) ↔ ¬ Even (P (2 * m + 3)) := by
        simpa [← Nat.not_even_iff_odd] using h2
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, ← Nat.not_even_iff_odd]
      exact ⟨fun h0 h3 ↦ hp.mp h0
          (by_contra fun hn1 ↦ h2'.mp (by_contra fun hn2 ↦ hn1 (h1'.mpr hn2)) h3),
        fun hn3 ↦ hp.mpr fun h1e ↦ hn3 (by_contra fun hn2 ↦ (h1'.mp h1e) (h2'.mpr hn2))⟩
  simpa [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] using hodd (k - 1) (by omega)

private lemma deg_two_adj_opp_parity {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {c : G.EdgeLabeling ℕ} (hc : G.IsIntervalEdgeColoring t c) {v a b : V}
    [G.LocallyFinite] (hdeg : G.degree v = 2) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hne : a ≠ b) : Even (c.get v a hva) ↔ Odd (c.get v b hvb) := by
  have hcard2 : (c.incidentColorSet v).ncard = 2 :=
    (hc.ncard_incidentColorSet_eq_degree v).trans hdeg
  have hne_c : c.get v a hva ≠ c.get v b hvb := fun heq ↦
    hne (isProperEdgeColoring_iff_forall_adj.mp hc.isProperEdgeColoring v a b hva hvb heq)
  exact (hc.ordConnected_incidentColorSet v).even_iff_odd_of_ncard_eq_two
    (hc.finite_incidentColorSet v) hcard2
    (EdgeLabeling.mem_incidentColorSet_of_adj hva)
    (EdgeLabeling.mem_incidentColorSet_of_adj hvb) hne_c

private lemma deg_four_pair_parity {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {c : G.EdgeLabeling ℕ} (hc : G.IsIntervalEdgeColoring t c) {v a b d e : V}
    [G.LocallyFinite] (hdeg : G.degree v = 4)
    (ha : G.Adj v a) (hb : G.Adj v b) (hd : G.Adj v d) (he : G.Adj v e)
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) :
    (Even (c.get v a ha) → Even (c.get v b hb) →
      Odd (c.get v d hd) ∧ Odd (c.get v e he)) ∧
    (Odd (c.get v a ha) → Odd (c.get v b hb) →
      Even (c.get v d hd) ∧ Even (c.get v e he)) := by
  have hproper := isProperEdgeColoring_iff_forall_adj.mp hc.isProperEdgeColoring v
  have hcard4 : (c.incidentColorSet v).ncard = 4 :=
    (hc.ncard_incidentColorSet_eq_degree v).trans hdeg
  have heven_cnt := (hc.ordConnected_incidentColorSet v).ncard_even_of_ncard_eq_four
    (hc.finite_incidentColorSet v) hcard4
  have hodd_cnt := (hc.ordConnected_incidentColorSet v).ncard_odd_of_ncard_eq_four
    (hc.finite_incidentColorSet v) hcard4
  have hnot_even : ∀ {w : V} (hw : G.Adj v w), a ≠ w → b ≠ w →
      Even (c.get v a ha) → Even (c.get v b hb) → Odd (c.get v w hw) := by
    intro w hw haw hbw hea heb
    rw [← Nat.not_even_iff_odd]
    intro hew
    let S : Set ℕ := {c.get v a ha, c.get v b hb, c.get v w hw}
    have hsub : S ⊆ {x ∈ c.incidentColorSet v | Even x} := by
      rintro z (rfl | rfl | rfl)
      · exact ⟨EdgeLabeling.mem_incidentColorSet_of_adj ha, hea⟩
      · exact ⟨EdgeLabeling.mem_incidentColorSet_of_adj hb, heb⟩
      · exact ⟨EdgeLabeling.mem_incidentColorSet_of_adj hw, hew⟩
    have hcab : c.get v a ha ≠ c.get v b hb := fun h ↦ hab (hproper a b ha hb h)
    have hcaw : c.get v a ha ≠ c.get v w hw := fun h ↦ haw (hproper a w ha hw h)
    have hcbw : c.get v b hb ≠ c.get v w hw := fun h ↦ hbw (hproper b w hb hw h)
    have hScard : S.ncard = 3 := by
      dsimp [S]
      rw [Set.ncard_insert_of_notMem (by simp [hcab, hcaw]), Set.ncard_pair hcbw]
    have hle := Set.ncard_le_ncard hsub ((hc.finite_incidentColorSet v).subset fun _ h ↦ h.1)
    omega
  have hnot_odd : ∀ {w : V} (hw : G.Adj v w), a ≠ w → b ≠ w →
      Odd (c.get v a ha) → Odd (c.get v b hb) → Even (c.get v w hw) := by
    intro w hw haw hbw hoa hob
    by_contra hew
    have how : Odd (c.get v w hw) := Nat.not_even_iff_odd.mp hew
    let S : Set ℕ := {c.get v a ha, c.get v b hb, c.get v w hw}
    have hsub : S ⊆ {x ∈ c.incidentColorSet v | Odd x} := by
      rintro z (rfl | rfl | rfl)
      · exact ⟨EdgeLabeling.mem_incidentColorSet_of_adj ha, hoa⟩
      · exact ⟨EdgeLabeling.mem_incidentColorSet_of_adj hb, hob⟩
      · exact ⟨EdgeLabeling.mem_incidentColorSet_of_adj hw, how⟩
    have hcab : c.get v a ha ≠ c.get v b hb := fun h ↦ hab (hproper a b ha hb h)
    have hcaw : c.get v a ha ≠ c.get v w hw := fun h ↦ haw (hproper a w ha hw h)
    have hcbw : c.get v b hb ≠ c.get v w hw := fun h ↦ hbw (hproper b w hb hw h)
    have hScard : S.ncard = 3 := by
      dsimp [S]
      rw [Set.ncard_insert_of_notMem (by simp [hcab, hcaw]), Set.ncard_pair hcbw]
    have hle := Set.ncard_le_ncard hsub ((hc.finite_incidentColorSet v).subset fun _ h ↦ h.1)
    omega
  exact ⟨fun hae' hbe' ↦ ⟨hnot_even hd had hbd hae' hbe', hnot_even he hae hbe hae' hbe'⟩,
    fun hao hbo ↦ ⟨hnot_odd hd had hbd hao hbo, hnot_odd he hae hbe hao hbo⟩⟩

private lemma odd_chain_parity {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {t k : ℕ} (hk : 1 ≤ k) {c : G.EdgeLabeling ℕ} (hc : G.IsIntervalEdgeColoring t c)
    (a b : V) (mid : Fin (2 * k - 1) → V)
    (hdeg : ∀ r : Fin (2 * k - 1), G.degree (mid r) = 2)
    (ha : G.Adj a (mid ⟨0, by omega⟩))
    (hb : G.Adj (mid ⟨2 * k - 2, by omega⟩) b)
    (hstep_adj : ∀ (r : ℕ) (hr : r + 1 < 2 * k - 1),
      G.Adj (mid ⟨r, by omega⟩) (mid ⟨r + 1, hr⟩))
    (hne_a1 : ∀ h1 : 1 < 2 * k - 1, a ≠ mid ⟨1, h1⟩)
    (hne_ab : k = 1 → a ≠ b)
    (hne_step : ∀ (r : ℕ) (hr0 : 0 < r) (hr1 : r + 1 < 2 * k - 1),
      mid ⟨r - 1, by omega⟩ ≠ mid ⟨r + 1, hr1⟩)
    (hne_end : ∀ (r : ℕ) (hr0 : 0 < r) (hr : r < 2 * k - 1), mid ⟨r - 1, by omega⟩ ≠ b) :
    Even (c.get a (mid ⟨0, by omega⟩) ha) ↔
      Odd (c.get (mid ⟨2 * k - 2, by omega⟩) b hb) := by
  let v : ℕ → V := fun r ↦
    if r = 0 then a
    else if hr : r - 1 < 2 * k - 1 then mid ⟨r - 1, hr⟩
    else b
  have hv_zero : v 0 = a := rfl
  have hv_mid : ∀ (r : ℕ) (hr : r < 2 * k - 1), v (r + 1) = mid ⟨r, hr⟩ := by
    intro r hr
    change (if r + 1 = 0 then a
      else if hr' : r + 1 - 1 < 2 * k - 1 then mid ⟨r + 1 - 1, hr'⟩ else b) = mid ⟨r, hr⟩
    have h0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
    have hlt : r + 1 - 1 < 2 * k - 1 := by omega
    simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
    exact congrArg mid (Fin.ext (Nat.add_sub_cancel r 1))
  have hv_end : v (2 * k) = b := by
    change (if 2 * k = 0 then a
      else if hr' : 2 * k - 1 < 2 * k - 1 then mid ⟨2 * k - 1, hr'⟩ else b) = b
    have h0 : 2 * k ≠ 0 := by omega
    simp [h0]
  have hadj_v : ∀ r : ℕ, r < 2 * k → G.Adj (v r) (v (r + 1)) := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [hv_zero, hv_mid 0 (by omega)]; exact ha
    · rcases lt_or_eq_of_le (show r ≤ 2 * k - 1 by omega) with hr1 | hr1
      · have hrp : r - 1 < 2 * k - 1 := by omega
        rw [show r = (r - 1) + 1 by omega, hv_mid (r - 1) hrp,
          show (r - 1) + 1 + 1 = r + 1 by omega, hv_mid r hr1]
        have hm := hstep_adj (r - 1) (by omega)
        convert hm using 3; omega
      · have hrp : r - 1 < 2 * k - 1 := by omega
        rw [show r = (r - 1) + 1 by omega, hv_mid (r - 1) hrp,
          show (r - 1) + 1 + 1 = 2 * k by omega, hv_end]
        convert hb using 3; omega
  let P : ℕ → ℕ := fun r ↦
    if hr : r < 2 * k then c.get (v r) (v (r + 1)) (hadj_v r hr) else 0
  have hP_eval : ∀ (r : ℕ) (hr : r < 2 * k),
      P r = c.get (v r) (v (r + 1)) (hadj_v r hr) := by
    intro r hr; dsimp [P]; split_ifs; rfl
  have hstep : ∀ r : ℕ, r < 2 * k - 1 → (Even (P r) ↔ Odd (P (r + 1))) := by
    intro r hr
    have hr1 : r + 1 < 2 * k := by omega
    rw [hP_eval r (by omega), hP_eval (r + 1) hr1,
      EdgeLabeling.get_comm (C := c) (v (r + 1)) (v r) (hadj_v r (by omega))]
    have hdeg1 : G.degree (v (r + 1)) = 2 := by
      rw [hv_mid r hr]; exact hdeg ⟨r, hr⟩
    have hne : v r ≠ v (r + 2) := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · rw [hv_zero]
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr) with h1 | h1
        · rw [hv_mid 1 h1]; exact hne_a1 h1
        · rw [show (0 + 2 : ℕ) = 2 * k by omega, hv_end]; exact hne_ab (by omega)
      · have hrp : r - 1 < 2 * k - 1 := by omega
        rw [show r = (r - 1) + 1 by omega, hv_mid (r - 1) hrp, show (r - 1) + 1 = r by omega]
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr) with h1 | h1
        · rw [show r + 2 = (r + 1) + 1 by omega, hv_mid (r + 1) h1]
          exact hne_step r hrpos h1
        · rw [show r + 2 = 2 * k by omega, hv_end]
          exact hne_end r hrpos hr
    exact deg_two_adj_opp_parity hc hdeg1 (hadj_v r (by omega)).symm (hadj_v (r + 1) hr1) hne
  have hflip := path_parity_flip hk P hstep
  have hP0 : P 0 = c.get a (mid ⟨0, by omega⟩) ha := by
    rw [hP_eval 0 (by omega)]; congr 1
    exact hv_mid 0 (by omega)
  have hPend : P (2 * k - 1) = c.get (mid ⟨2 * k - 2, by omega⟩) b hb := by
    rw [hP_eval (2 * k - 1) (by omega)]; congr 1
    · have hp : 2 * k - 2 < 2 * k - 1 := by omega
      have hsub := hv_mid (2 * k - 2) hp
      rwa [show 2 * k - 2 + 1 = 2 * k - 1 by omega] at hsub
    · rw [show 2 * k - 1 + 1 = 2 * k by omega]; exact hv_end
  rwa [hP0, hPend] at hflip

private lemma u_path_parity {k l m t : ℕ} (hk : 1 ≤ k) {c : (triangleGraph k l m).EdgeLabeling ℕ}
    (hc : (triangleGraph k l m).IsIntervalEdgeColoring t c) :
    Even (c.get .x (.u ⟨0, by omega⟩)
      (triangleGraph_adj_x_iff.mpr (Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, rfl, rfl⟩))))) ↔
      Odd (c.get (.u ⟨2 * k - 2, by omega⟩) .y
        (triangleGraph_adj_u_iff.mpr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)))) :=
  odd_chain_parity hk hc .x .y TriangleVert.u (fun r ↦ triangleGraph_degree_u r) _ _
    (fun r hr ↦ triangleGraph_adj_u_iff.mpr (Or.inr (Or.inr ⟨⟨r + 1, hr⟩, rfl, Or.inl rfl⟩)))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ _ heq ↦ by have := congrArg Fin.val (TriangleVert.u.inj heq); dsimp at this; omega)
    (fun _ _ _ ↦ by simp)

private lemma v_path_parity {k l m t : ℕ} (hl : 1 ≤ l) {c : (triangleGraph k l m).EdgeLabeling ℕ}
    (hc : (triangleGraph k l m).IsIntervalEdgeColoring t c) :
    Even (c.get .y (.v ⟨0, by omega⟩)
      (triangleGraph_adj_y_iff.mpr (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl, rfl⟩))))) ↔
      Odd (c.get (.v ⟨2 * l - 2, by omega⟩) .z
        (triangleGraph_adj_v_iff.mpr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)))) :=
  odd_chain_parity hl hc .y .z TriangleVert.v (fun r ↦ triangleGraph_degree_v r) _ _
    (fun r hr ↦ triangleGraph_adj_v_iff.mpr (Or.inr (Or.inr ⟨⟨r + 1, hr⟩, rfl, Or.inl rfl⟩)))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ _ heq ↦ by have := congrArg Fin.val (TriangleVert.v.inj heq); dsimp at this; omega)
    (fun _ _ _ ↦ by simp)

private lemma w_path_parity {k l m t : ℕ} (hm : 1 ≤ m) {c : (triangleGraph k l m).EdgeLabeling ℕ}
    (hc : (triangleGraph k l m).IsIntervalEdgeColoring t c) :
    Even (c.get .x (.w ⟨0, by omega⟩)
      (triangleGraph_adj_x_iff.mpr (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl, rfl⟩))))) ↔
      Odd (c.get (.w ⟨2 * m - 2, by omega⟩) .z
        (triangleGraph_adj_w_iff.mpr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)))) :=
  odd_chain_parity hm hc .x .z TriangleVert.w (fun r ↦ triangleGraph_degree_w r) _ _
    (fun r hr ↦ triangleGraph_adj_w_iff.mpr (Or.inr (Or.inr ⟨⟨r + 1, hr⟩, rfl, Or.inl rfl⟩)))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ _ heq ↦ by have := congrArg Fin.val (TriangleVert.w.inj heq); dsimp at this; omega)
    (fun _ _ _ ↦ by simp)

private lemma triangle_parity_contra {e₁₂ e₁₃ p₁₂ p₂₁ p₂₃ p₃₂ p₁₃ p₃₁ : ℕ}
    (hsame : Even e₁₂ ↔ Even e₁₃)
    (h1 : (Even e₁₂ → Even e₁₃ → Odd p₁₂ ∧ Odd p₁₃) ∧
          (Odd e₁₂ → Odd e₁₃ → Even p₁₂ ∧ Even p₁₃))
    (h2 : (Even e₁₂ → Even p₂₁ → Odd p₂₃) ∧ (Odd e₁₂ → Odd p₂₁ → Even p₂₃))
    (h3 : (Even e₁₃ → Even p₃₁ → Odd p₃₂) ∧ (Odd e₁₃ → Odd p₃₁ → Even p₃₂))
    (hp12 : Even p₁₂ ↔ Odd p₂₁) (hp13 : Even p₁₃ ↔ Odd p₃₁)
    (hp23 : Even p₂₃ ↔ Odd p₃₂) : False := by
  rcases Nat.even_or_odd e₁₂ with he12 | ho12
  · have he13 : Even e₁₃ := hsame.mp he12
    obtain ⟨hop12, hop13⟩ := h1.1 he12 he13
    have hep21 : Even p₂₁ := Nat.not_odd_iff_even.mp
      fun h ↦ (Nat.not_even_iff_odd.mpr hop12) (hp12.mpr h)
    have hep31 : Even p₃₁ := Nat.not_odd_iff_even.mp
      fun h ↦ (Nat.not_even_iff_odd.mpr hop13) (hp13.mpr h)
    have hop23 : Odd p₂₃ := h2.1 he12 hep21
    have hop32 : Odd p₃₂ := h3.1 he13 hep31
    exact (Nat.not_even_iff_odd.mpr hop23) (hp23.mpr hop32)
  · have ho13 : Odd e₁₃ := Nat.not_even_iff_odd.mp
      fun he ↦ (Nat.not_even_iff_odd.mpr ho12) (hsame.mpr he)
    obtain ⟨hep12, hep13⟩ := h1.2 ho12 ho13
    have hop21 : Odd p₂₁ := hp12.mp hep12
    have hop31 : Odd p₃₁ := hp13.mp hep13
    have hep23 : Even p₂₃ := h2.2 ho12 hop21
    have hep32 : Even p₃₂ := h3.2 ho13 hop31
    exact (Nat.not_even_iff_odd.mpr (hp23.mp hep23)) hep32

private lemma flip_parity_iff {a b : ℕ} (h : Even a ↔ Odd b) : Even b ↔ Odd a :=
  ⟨fun hb ↦ Nat.not_even_iff_odd.mp fun ha ↦ (Nat.not_even_iff_odd.mpr (h.mp ha)) hb,
   fun ha ↦ Nat.not_odd_iff_even.mp fun hb ↦ (Nat.not_even_iff_odd.mpr ha) (h.mpr hb)⟩

private lemma iff_of_not_iff_left_right {P Q R : Prop} (h1 : ¬ (P ↔ Q)) (h2 : ¬ (P ↔ R)) :
    Q ↔ R := by tauto

/-- **Theorem 3**: for all `1 ≤ k, l, m`, the triangle graph
`triangleGraph k l m` ($T_{k,l,m}$) is not interval colorable. -/
theorem theorem_3 {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ¬ (triangleGraph k l m).IsIntervalColorable := by
  rintro ⟨t, _, c, hc⟩
  let u0 : TriangleVert k l m := .u ⟨0, by omega⟩
  let uL : TriangleVert k l m := .u ⟨2 * k - 2, by omega⟩
  let v0 : TriangleVert k l m := .v ⟨0, by omega⟩
  let vL : TriangleVert k l m := .v ⟨2 * l - 2, by omega⟩
  let w0 : TriangleVert k l m := .w ⟨0, by omega⟩
  let wL : TriangleVert k l m := .w ⟨2 * m - 2, by omega⟩
  have h_xy : (triangleGraph k l m).Adj .x .y := triangleGraph_adj_x_iff.mpr (Or.inl rfl)
  have h_xz : (triangleGraph k l m).Adj .x .z := triangleGraph_adj_x_iff.mpr (Or.inr (Or.inl rfl))
  have h_yz : (triangleGraph k l m).Adj .y .z := triangleGraph_adj_y_iff.mpr (Or.inr (Or.inl rfl))
  have h_xu : (triangleGraph k l m).Adj .x u0 :=
    triangleGraph_adj_x_iff.mpr (Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, rfl, rfl⟩)))
  have h_uy : (triangleGraph k l m).Adj uL .y :=
    triangleGraph_adj_u_iff.mpr (Or.inr (Or.inl ⟨rfl, by dsimp [uL]; omega⟩))
  have h_yv : (triangleGraph k l m).Adj .y v0 :=
    triangleGraph_adj_y_iff.mpr (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl, rfl⟩)))
  have h_vz : (triangleGraph k l m).Adj vL .z :=
    triangleGraph_adj_v_iff.mpr (Or.inr (Or.inl ⟨rfl, by dsimp [vL]; omega⟩))
  have h_xw : (triangleGraph k l m).Adj .x w0 :=
    triangleGraph_adj_x_iff.mpr (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl, rfl⟩)))
  have h_wz : (triangleGraph k l m).Adj wL .z :=
    triangleGraph_adj_w_iff.mpr (Or.inr (Or.inl ⟨rfl, by dsimp [wL]; omega⟩))
  have hu := u_path_parity hk hc
  have hv := v_path_parity hl hc
  have hw := w_path_parity hm hc
  have hu' := flip_parity_iff hu
  have hv' := flip_parity_iff hv
  have hw' := flip_parity_iff hw
  have hxy_ne : (.x : TriangleVert k l m) ≠ .y := by intro h; cases h
  have hxz_ne : (.x : TriangleVert k l m) ≠ .z := by intro h; cases h
  have hyz_ne : (.y : TriangleVert k l m) ≠ .z := by intro h; cases h
  have hyu0_ne : (.y : TriangleVert k l m) ≠ u0 := by intro h; dsimp [u0] at h; cases h
  have hzu0_ne : (.z : TriangleVert k l m) ≠ u0 := by intro h; dsimp [u0] at h; cases h
  have hyw0_ne : (.y : TriangleVert k l m) ≠ w0 := by intro h; dsimp [w0] at h; cases h
  have hzw0_ne : (.z : TriangleVert k l m) ≠ w0 := by intro h; dsimp [w0] at h; cases h
  have hu0w0_ne : u0 ≠ w0 := by intro h; dsimp [u0, w0] at h; cases h
  have hxuL_ne : (.x : TriangleVert k l m) ≠ uL := by intro h; dsimp [uL] at h; cases h
  have hzuL_ne : (.z : TriangleVert k l m) ≠ uL := by intro h; dsimp [uL] at h; cases h
  have hxv0_ne : (.x : TriangleVert k l m) ≠ v0 := by intro h; dsimp [v0] at h; cases h
  have hzv0_ne : (.z : TriangleVert k l m) ≠ v0 := by intro h; dsimp [v0] at h; cases h
  have huLv0_ne : uL ≠ v0 := by intro h; dsimp [uL, v0] at h; cases h
  have hxwL_ne : (.x : TriangleVert k l m) ≠ wL := by intro h; dsimp [wL] at h; cases h
  have hywL_ne : (.y : TriangleVert k l m) ≠ wL := by intro h; dsimp [wL] at h; cases h
  have hxvL_ne : (.x : TriangleVert k l m) ≠ vL := by intro h; dsimp [vL] at h; cases h
  have hyvL_ne : (.y : TriangleVert k l m) ≠ vL := by intro h; dsimp [vL] at h; cases h
  have hwLvL_ne : wL ≠ vL := by intro h; dsimp [wL, vL] at h; cases h
  by_cases hs1 : Even (c.get .x .y h_xy) ↔ Even (c.get .x .z h_xz)
  · have hx := deg_four_pair_parity hc (triangleGraph_degree_x hk hm) h_xy h_xz h_xu h_xw
      hyz_ne hyu0_ne hyw0_ne hzu0_ne hzw0_ne
    have hy := deg_four_pair_parity hc (triangleGraph_degree_y hk hl) h_xy.symm h_uy.symm h_yz h_yv
      hxuL_ne hxz_ne hxv0_ne hzuL_ne.symm huLv0_ne
    have hz := deg_four_pair_parity hc (triangleGraph_degree_z hl hm) h_xz.symm h_wz.symm
      h_yz.symm h_vz.symm hxwL_ne hxy_ne hxvL_ne hywL_ne.symm hwLvL_ne
    rw [EdgeLabeling.get_comm (C := c) .x .y h_xy.symm,
      EdgeLabeling.get_comm (C := c) uL .y h_uy.symm] at hy
    rw [EdgeLabeling.get_comm (C := c) .x .z h_xz.symm,
      EdgeLabeling.get_comm (C := c) .y .z h_yz.symm,
      EdgeLabeling.get_comm (C := c) vL .z h_vz.symm,
      EdgeLabeling.get_comm (C := c) wL .z h_wz.symm] at hz
    exact triangle_parity_contra hs1 hx
      ⟨fun a b ↦ (hy.1 a b).2, fun a b ↦ (hy.2 a b).2⟩
      ⟨fun a b ↦ (hz.1 a b).2, fun a b ↦ (hz.2 a b).2⟩ hu hw hv
  · by_cases hs2 : Even (c.get .x .y h_xy) ↔ Even (c.get .y .z h_yz)
    · have hx' := deg_four_pair_parity hc (triangleGraph_degree_x hk hm) h_xy h_xu h_xz h_xw
        hyu0_ne hyz_ne hyw0_ne hzu0_ne.symm hu0w0_ne
      have hy' := deg_four_pair_parity hc (triangleGraph_degree_y hk hl) h_xy.symm h_yz h_uy.symm
        h_yv hxz_ne hxuL_ne hxv0_ne hzuL_ne hzv0_ne
      have hz' := deg_four_pair_parity hc (triangleGraph_degree_z hl hm) h_yz.symm h_vz.symm
        h_xz.symm h_wz.symm hyvL_ne hxy_ne.symm hywL_ne hxvL_ne.symm hwLvL_ne.symm
      rw [EdgeLabeling.get_comm (C := c) .x .y h_xy.symm,
        EdgeLabeling.get_comm (C := c) uL .y h_uy.symm] at hy'
      rw [EdgeLabeling.get_comm (C := c) .x .z h_xz.symm,
        EdgeLabeling.get_comm (C := c) .y .z h_yz.symm,
        EdgeLabeling.get_comm (C := c) vL .z h_vz.symm,
        EdgeLabeling.get_comm (C := c) wL .z h_wz.symm] at hz'
      exact triangle_parity_contra hs2 hy'
        ⟨fun a b ↦ (hx'.1 a b).2, fun a b ↦ (hx'.2 a b).2⟩
        ⟨fun a b ↦ (hz'.1 a b).2, fun a b ↦ (hz'.2 a b).2⟩ hu' hv hw
    · have hs3 := iff_of_not_iff_left_right hs1 hs2
      have hz'' := deg_four_pair_parity hc (triangleGraph_degree_z hl hm) h_xz.symm h_yz.symm
        h_wz.symm h_vz.symm hxy_ne hxwL_ne hxvL_ne hywL_ne hyvL_ne
      have hx'' := deg_four_pair_parity hc (triangleGraph_degree_x hk hm) h_xz h_xw h_xy h_xu
        hzw0_ne hyz_ne.symm hzu0_ne hyw0_ne.symm hu0w0_ne.symm
      have hy'' := deg_four_pair_parity hc (triangleGraph_degree_y hk hl) h_yz h_yv h_xy.symm
        h_uy.symm hzv0_ne hxz_ne.symm hzuL_ne hxv0_ne.symm huLv0_ne.symm
      rw [EdgeLabeling.get_comm (C := c) .x .y h_xy.symm,
        EdgeLabeling.get_comm (C := c) uL .y h_uy.symm] at hy''
      rw [EdgeLabeling.get_comm (C := c) .x .z h_xz.symm,
        EdgeLabeling.get_comm (C := c) .y .z h_yz.symm,
        EdgeLabeling.get_comm (C := c) vL .z h_vz.symm,
        EdgeLabeling.get_comm (C := c) wL .z h_wz.symm] at hz''
      exact triangle_parity_contra hs3 hz''
        ⟨fun a b ↦ (hx''.1 a b).2, fun a b ↦ (hx''.2 a b).2⟩
        ⟨fun a b ↦ (hy''.1 a b).2, fun a b ↦ (hy''.2 a b).2⟩ hw' hv' hu

/-- Figure 1 (`pic1.eps`): `triangleGraph 1 1 1` ($T_{1,1,1}$) is a `2`-vertex-connected
outerplanar graph with maximum degree `4` that admits no interval edge-coloring. -/
theorem fig1_triangleGraph_one :
    (triangleGraph 1 1 1).IsVertexConnected 2 ∧
    (triangleGraph 1 1 1).IsOuterplanar ∧
    (triangleGraph 1 1 1).maxDegree = 4 ∧
    ¬ (triangleGraph 1 1 1).IsIntervalColorable :=
  ⟨triangleGraph_isVertexConnected_two le_rfl le_rfl le_rfl,
   triangleGraph_isOuterplanar le_rfl le_rfl le_rfl,
   triangleGraph_maxDegree_eq_four le_rfl le_rfl le_rfl,
   theorem_3 le_rfl le_rfl le_rfl⟩

end NonColorability

end Papers.arxiv_1303_1039
