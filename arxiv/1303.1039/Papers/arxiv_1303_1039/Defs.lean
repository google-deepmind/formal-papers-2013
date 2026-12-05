module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import PaperLib.Combinatorics.IntervalEdgeColoring.CycleGraph
public import PaperLib.Combinatorics.IntervalEdgeColoring.RegularParity
public import PaperLib.Combinatorics.PlanarExtremal.OuterplanarMap

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core Definitions and Graph Constructions for Interval Colorings of Outerplanar Graphs

Defines the paper-specific graph predicates and families on canonical `SimpleGraph` carriers for
Petros A. Petrosyan's *On interval edge-colorings of outerplanar graphs* (`arXiv:1303.1039`):
the odd-cycle predicate `IsOddCycle`, the triangle-graph family $T_{k,l,m}$ (`triangleGraph`),
and the triangular-fan family $TF_n$ (`triangularFan`), together with isomorphism-transfer,
2-regular outerplanar cycle recognition, and small-order ($K_4 - e$) interval-coloring lemmas.

## Main declarations

- `IsOddCycle`, `isOddCycle_def`, `isOddCycle_iff`, `Iso.isOddCycle_iff`: odd-cycle predicate
  `∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃g SimpleGraph.cycleGraph (2 * k + 1))`.
- `TriangleVert`, `triangleAdj`, `triangleGraph`, `triangleVertEquiv`, `card_triangleVert`,
  `triangleGraph_adj`: vertex type and simple graph of the triangle graph $T_{k,l,m}$.
- `FanVert`, `fanAdj`, `triangularFan`, `fanVertEquiv`, `card_fanVert`, `triangularFan_adj`:
  vertex type and simple graph of the triangular fan $TF_n$.
- `iso_cycleGraph_of_isVertexConnected_two_of_maxDegree_le_two`,
  `exists_isIntervalEdgeColoring_four_verts_five_edges`: structural base cases for subcubic
  $2$-vertex-connected outerplanar graphs.

## Source correspondence

Formalizes the definitions and small base cases in `article.tex`
(`arXiv:1303.1039`, 2013-03-05):
- Section 1 & Theorem 1: odd-cycle exclusion `IsOddCycle` and small base
  cases (`C_4` and `K_4 - e`).
- Section 2 (triangle graph $T_{k,l,m}$): `TriangleVert`, `triangleGraph`.
- Section 3 (triangular fan $TF_n$): `FanVert`, `triangularFan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Odd Cycles and 2-Regular Outerplanar Cycle Recognition -/

section OddCycle

variable {V W : Type*}

/-- A simple graph `G` is an *odd cycle* if it is isomorphic to `cycleGraph (2 * k + 1)` for some
`1 ≤ k`. -/
def IsOddCycle (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃g cycleGraph (2 * k + 1))

/-- Definitional expansion of `IsOddCycle`. -/
lemma isOddCycle_def (G : SimpleGraph V) :
    IsOddCycle G ↔ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃g cycleGraph (2 * k + 1)) :=
  Iff.rfl

/-- Characterization of `IsOddCycle`. -/
@[simp, grind =]
theorem isOddCycle_iff {G : SimpleGraph V} :
    IsOddCycle G ↔ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃g cycleGraph (2 * k + 1)) :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsOddCycle`. -/
theorem Iso.isOddCycle_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsOddCycle G ↔ IsOddCycle H :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩

/-- Any finite `2`-vertex-connected outerplanar graph with `maxDegree ≤ 2` is isomorphic to
`cycleGraph (Fintype.card V)`. -/
theorem iso_cycleGraph_of_isVertexConnected_two_of_maxDegree_le_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2)
    (hout : G.IsOuterplanar) (hΔ : G.maxDegree ≤ 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := ((isVertexConnected_two_iff_card G).mp h2).1
  obtain ⟨f⟩ :=
    PaperLib.SimpleGraph.IsOuterplanar.cycleGraph_natCard_isContained_of_isVertexConnected_two
      hout h2
  rw [Nat.card_eq_fintype_card] at f
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by rw [Fintype.card_fin]⟩
  let eqV : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hbij
  have hcyc_deg : ∀ i : Fin (Fintype.card V), (cycleGraph (Fintype.card V)).degree i = 2 := by
    have hdeg_gen : ∀ (n : ℕ) (_ : 3 ≤ n) (i : Fin n), (cycleGraph n).degree i = 2 := by
      intro n hn i
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
      exact cycleGraph_degree_three_le (n := m) (v := i)
    exact fun i ↦ hdeg_gen (Fintype.card V) hcard3 i
  have hG_deg : ∀ v : V, G.degree v = 2 := fun v ↦
    le_antisymm ((G.degree_le_maxDegree v).trans hΔ) (h2.two_le_degree_of_two v)
  have hmap_adj : ∀ {i j : Fin (Fintype.card V)},
      G.Adj (f i) (f j) ↔ (cycleGraph (Fintype.card V)).Adj i j := by
    intro i j
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_adj hadj⟩
    let S : Finset V :=
      ((cycleGraph (Fintype.card V)).neighborFinset i).image f
    have hS_sub : S ⊆ G.neighborFinset (f i) := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨k, hk, rfl⟩ := hw
      rw [mem_neighborFinset] at hk ⊢
      exact f.toHom.map_adj hk
    have hS_card : S.card = 2 := by
      have hfinj : Function.Injective (f : Fin (Fintype.card V) → V) := f.injective
      dsimp [S]
      rw [Finset.card_image_of_injective _ hfinj,
        card_neighborFinset_eq_degree, hcyc_deg i]
    have hG_card : (G.neighborFinset (f i)).card = 2 := by
      rw [card_neighborFinset_eq_degree, hG_deg (f i)]
    have hS_eq : S = G.neighborFinset (f i) :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hmem : f j ∈ S := by rw [hS_eq, mem_neighborFinset]; exact hadj
    rw [Finset.mem_image] at hmem
    obtain ⟨k, hk, hfk⟩ := hmem
    rw [mem_neighborFinset] at hk
    rwa [← f.injective hfk]
  exact ⟨{
    toEquiv := eqV.symm
    map_rel_iff' := fun {a b} ↦ by
      have h := hmap_adj (i := eqV.symm a) (j := eqV.symm b)
      change G.Adj (eqV (eqV.symm a)) (eqV (eqV.symm b)) ↔ _ at h
      simpa [Equiv.apply_symm_apply] using h.symm }⟩

private lemma maxDegree_four_verts_five_edges_deg_sum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 4) (hedge : G.edgeFinset.card = 5)
    (hΔ : G.maxDegree ≤ 3) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a c ∧ G.Adj a b ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj c d := by
  classical
  have hsum : ∑ v : V, G.degree v = 10 := by
    rw [G.sum_degrees_eq_twice_card_edges, hedge]
  have hdeg_le : ∀ v : V, G.degree v ≤ 3 := fun v ↦ (G.degree_le_maxDegree v).trans hΔ
  have hlt4 : ∃ a : V, G.degree a = 3 := by
    by_contra! hle2
    have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ by
      have hv := hdeg_le v; have hne := hle2 v; omega
    simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hle
    omega
  obtain ⟨a, ha_deg⟩ := hlt4
  have hnb_a : (G.neighborFinset a).card = 3 := by rw [G.card_neighborFinset_eq_degree, ha_deg]
  have ha_compl : (Finset.univ.erase a).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  have hsub_a : G.neighborFinset a ⊆ Finset.univ.erase a := fun z hz ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset a z).mp hz).ne.symm, Finset.mem_univ z⟩
  have heq_a : G.neighborFinset a = Finset.univ.erase a :=
    Finset.eq_of_subset_of_card_le hsub_a (by omega)
  have hdeg_other_sum : ∑ v ∈ Finset.univ.erase a, G.degree v = 7 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ a)
    rw [ha_deg, hsum] at hsplit; omega
  have hex_c : ∃ c ∈ Finset.univ.erase a, G.degree c = 3 := by
    by_contra! hle2
    have hle : ∑ v ∈ Finset.univ.erase a, G.degree v ≤ ∑ _v ∈ Finset.univ.erase a, 2 :=
      Finset.sum_le_sum fun v hv ↦ by have h1 := hdeg_le v; have h2 := hle2 v hv; omega
    rw [Finset.sum_const, ha_compl, smul_eq_mul] at hle; omega
  obtain ⟨c, hc_mem, hc_deg⟩ := hex_c
  have hca : c ≠ a := (Finset.mem_erase.mp hc_mem).1
  have hrest_card : ((Finset.univ.erase a).erase c).card = 2 := by
    rw [Finset.card_erase_of_mem hc_mem, ha_compl]
  obtain ⟨b, d, hbd, hbd_eq⟩ := Finset.card_eq_two.mp hrest_card
  have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
    (hbd_eq ▸ Finset.mem_insert_self b {d}))).1
  have hbc : b ≠ c := (Finset.mem_erase.mp (hbd_eq ▸ Finset.mem_insert_self b {d})).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
    (hbd_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))).1
  have hdc : d ≠ c := (Finset.mem_erase.mp
    (hbd_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).1
  have hsub_c : G.neighborFinset c ⊆ Finset.univ.erase c := fun z hz ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset c z).mp hz).ne.symm, Finset.mem_univ z⟩
  have hc_compl : (Finset.univ.erase c).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
  have heq_c : G.neighborFinset c = Finset.univ.erase c :=
    Finset.eq_of_subset_of_card_le hsub_c (by rw [G.card_neighborFinset_eq_degree, hc_deg]; omega)
  have hadj_a : ∀ z : V, z ≠ a → G.Adj a z := fun z hz ↦ by
    rw [← G.mem_neighborFinset, heq_a]; exact Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
  have hadj_c : ∀ z : V, z ≠ c → G.Adj c z := fun z hz ↦ by
    rw [← G.mem_neighborFinset, heq_c]; exact Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
  exact ⟨a, b, c, d, hba.symm, hca.symm, hda.symm, hbc, hbd, hdc.symm,
    hadj_a c hca, hadj_a b hba, hadj_a d hda, (hadj_c b hbc).symm, hadj_c d hdc⟩

/-- Any finite graph with `4` vertices, `5` edges, and `maxDegree ≤ 3` (`K_4 - e`) admits an
interval `3`-coloring. -/
theorem exists_isIntervalEdgeColoring_four_verts_five_edges [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 4)
    (hedge : G.edgeFinset.card = 5) (hΔ : G.maxDegree ≤ 3) :
    ∃ c : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring 3 c := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hdc, h_ac, h_ab, h_ad, h_bc, h_cd⟩ :=
    maxDegree_four_verts_five_edges_deg_sum hcard hedge hΔ
  have h_univ : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d := fun v ↦ by
    have hset : ({a, b, c, d} : Finset V) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hdc, hcard]
    have hmem : v ∈ ({a, b, c, d} : Finset V) := hset ▸ Finset.mem_univ v
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hnbd : ¬ G.Adj b d := by
    intro h_bd
    have hdeg_sum : ∑ v : V, G.degree v = 10 := by
      rw [G.sum_degrees_eq_twice_card_edges, hedge]
    have hdeg3 : ∀ s : Finset V, s.card = 3 → ∀ v : V, s ⊆ G.neighborFinset v → 3 ≤ G.degree v :=
      fun s hsc v hsub ↦ by
        rw [← G.card_neighborFinset_eq_degree, ← hsc]; exact Finset.card_le_card hsub
    have h3_all : ∀ x : V, 3 ≤ G.degree x := fun x ↦ by
      rcases h_univ x with hx | hx | hx | hx <;> rw [hx]
      · refine hdeg3 {b, c, d} (by rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_pair hdc]) a fun z hz ↦ ?_
        rw [G.mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · refine hdeg3 {a, c, d} (by rw [Finset.card_insert_of_notMem (by simp [hac, had]),
          Finset.card_pair hdc]) b fun z hz ↦ ?_
        rw [G.mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact h_ab.symm
        · exact h_bc
        · exact h_bd
      · refine hdeg3 {a, b, d} (by rw [Finset.card_insert_of_notMem (by simp [hab, had]),
          Finset.card_pair hbd]) c fun z hz ↦ ?_
        rw [G.mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact h_ac.symm
        · exact h_bc.symm
        · exact h_cd
      · refine hdeg3 {a, b, c} (by rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_pair hbc]) d fun z hz ↦ ?_
        rw [G.mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact h_ad.symm
        · exact h_bd.symm
        · exact h_cd.symm
    have hge12 : 12 ≤ ∑ v : V, G.degree v := by
      have h1 : ∑ _v : V, 3 ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ h3_all v
      simpa [Finset.sum_const, hcard] using h1
    omega
  let f : Sym2 V → ℕ := fun e ↦
    if e = s(a, c) then 3
    else if e = s(a, b) ∨ e = s(c, d) then 1
    else 2
  have hsym2L : ∀ {u v p q : V}, u ≠ p → u ≠ q → s(u, v) ≠ s(p, q) := by
    intro u v p q h1 h2 h
    rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact h1 ha; exact h2 ha]
  have hsym2R : ∀ {u v p q : V}, v ≠ p → v ≠ q → s(u, v) ≠ s(p, q) := by
    intro u v p q h1 h2 h
    rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> [exact h2 hb; exact h1 hb]
  have hf_ac : f s(a, c) = 3 := by simp [f]
  have hf_ab : f s(a, b) = 1 := by simp [f, hsym2R hab.symm hbc]
  have hf_cd : f s(c, d) = 1 := by simp [f, hsym2R had.symm hdc.symm]
  have hf_bc : f s(b, c) = 2 := by
    simp [f, hsym2L hab.symm hbc, hsym2R hac.symm hbc.symm, hsym2L hbc hbd]
  have hf_ad : f s(a, d) = 2 := by
    simp [f, hsym2R had.symm hdc.symm, hsym2R had.symm hbd.symm, hsym2L hac had]
  have hadj_cases : ∀ {x y : V}, G.Adj x y →
      s(x, y) = s(a, c) ∨ s(x, y) = s(a, b) ∨ s(x, y) = s(c, d) ∨
        s(x, y) = s(b, c) ∨ s(x, y) = s(a, d) := by
    intro x y hxy
    rcases h_univ x with hx | hx | hx | hx <;> rcases h_univ y with hy | hy | hy | hy <;>
      rw [hx, hy] at hxy ⊢
    all_goals first
      | exact (G.loopless.irrefl _ hxy).elim
      | exact (hnbd hxy).elim
      | exact (hnbd hxy.symm).elim
      | exact Or.inl rfl
      | exact Or.inl Sym2.eq_swap
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inl Sym2.eq_swap)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
  have hinc_a : {k : ℕ | ∃ u : V, G.Adj a u ∧ f s(a, u) = k} = {1, 2, 3} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hau, hfk⟩ ↦ ?_, ?_⟩
    · rcases h_univ u with hu | hu | hu | hu <;> rw [hu] at hau hfk
      · exact (G.loopless.irrefl _ hau).elim
      · left; exact hfk.symm.trans hf_ab
      · right; right; exact hfk.symm.trans hf_ac
      · right; left; exact hfk.symm.trans hf_ad
    · rintro (rfl | rfl | rfl)
      · exact ⟨b, h_ab, hf_ab⟩
      · exact ⟨d, h_ad, hf_ad⟩
      · exact ⟨c, h_ac, hf_ac⟩
  have hinc_b : {k : ℕ | ∃ u : V, G.Adj b u ∧ f s(b, u) = k} = {1, 2} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hbu, hfk⟩ ↦ ?_, ?_⟩
    · rcases h_univ u with hu | hu | hu | hu <;> rw [hu] at hbu hfk
      · left; rw [Sym2.eq_swap] at hfk; exact hfk.symm.trans hf_ab
      · exact (G.loopless.irrefl _ hbu).elim
      · right; exact hfk.symm.trans hf_bc
      · exact (hnbd hbu).elim
    · rintro (rfl | rfl)
      · exact ⟨a, h_ab.symm, by rw [Sym2.eq_swap, hf_ab]⟩
      · exact ⟨c, h_bc, hf_bc⟩
  have hinc_c : {k : ℕ | ∃ u : V, G.Adj c u ∧ f s(c, u) = k} = {1, 2, 3} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hcu, hfk⟩ ↦ ?_, ?_⟩
    · rcases h_univ u with hu | hu | hu | hu <;> rw [hu] at hcu hfk
      · right; right; rw [Sym2.eq_swap] at hfk; exact hfk.symm.trans hf_ac
      · right; left; rw [Sym2.eq_swap] at hfk; exact hfk.symm.trans hf_bc
      · exact (G.loopless.irrefl _ hcu).elim
      · left; exact hfk.symm.trans hf_cd
    · rintro (rfl | rfl | rfl)
      · exact ⟨d, h_cd, hf_cd⟩
      · exact ⟨b, h_bc.symm, by rw [Sym2.eq_swap, hf_bc]⟩
      · exact ⟨a, h_ac.symm, by rw [Sym2.eq_swap, hf_ac]⟩
  have hinc_d : {k : ℕ | ∃ u : V, G.Adj d u ∧ f s(d, u) = k} = {1, 2} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hdu, hfk⟩ ↦ ?_, ?_⟩
    · rcases h_univ u with hu | hu | hu | hu <;> rw [hu] at hdu hfk
      · right; rw [Sym2.eq_swap] at hfk; exact hfk.symm.trans hf_ad
      · exact (hnbd hdu.symm).elim
      · left; rw [Sym2.eq_swap] at hfk; exact hfk.symm.trans hf_cd
      · exact (G.loopless.irrefl _ hdu).elim
    · rintro (rfl | rfl)
      · exact ⟨c, h_cd.symm, by rw [Sym2.eq_swap, hf_cd]⟩
      · exact ⟨a, h_ad.symm, by rw [Sym2.eq_swap, hf_ad]⟩
  have hvals :
      f s(b, a) = 1 ∧ f s(c, a) = 3 ∧ f s(c, b) = 2 ∧ f s(d, a) = 2 ∧ f s(d, c) = 1 :=
    ⟨by rw [Sym2.eq_swap]; exact hf_ab, by rw [Sym2.eq_swap]; exact hf_ac,
     by rw [Sym2.eq_swap]; exact hf_bc, by rw [Sym2.eq_swap]; exact hf_ad,
     by rw [Sym2.eq_swap]; exact hf_cd⟩
  refine ⟨EdgeLabeling.ofSym2 G f,
    (IsNormalizedIntervalEdgeColoring.ofSym2 ?_ ?_ ?_ ?_).isIntervalEdgeColoring⟩
  · intro v w₁ w₂ h₁ h₂ heq
    rcases h_univ v with hv | hv | hv | hv <;>
      rcases h_univ w₁ with hw₁ | hw₁ | hw₁ | hw₁ <;>
      rcases h_univ w₂ with hw₂ | hw₂ | hw₂ | hw₂ <;>
      (rw [hv] at h₁ h₂ heq; rw [hw₁] at h₁ heq; rw [hw₂] at h₂ heq; rw [hw₁, hw₂])
    all_goals first
      | exact (G.loopless.irrefl _ h₁).elim
      | exact (G.loopless.irrefl _ h₂).elim
      | exact (hnbd h₁).elim
      | exact (hnbd h₁.symm).elim
      | exact (hnbd h₂).elim
      | exact (hnbd h₂.symm).elim
      | (exfalso
         simp only [hf_ac, hf_ab, hf_cd, hf_bc, hf_ad,
           hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2] at heq
         omega)
  · intro x y hxy
    rcases hadj_cases hxy with h | h | h | h | h <;> rw [h]
    · rw [hf_ac, Set.mem_Icc]; omega
    · rw [hf_ab, Set.mem_Icc]; omega
    · rw [hf_cd, Set.mem_Icc]; omega
    · rw [hf_bc, Set.mem_Icc]; omega
    · rw [hf_ad, Set.mem_Icc]; omega
  · intro k hk
    rw [Set.mem_Icc] at hk
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact ⟨a, b, h_ab, hf_ab⟩
    · exact ⟨b, c, h_bc, hf_bc⟩
    · exact ⟨a, c, h_ac, hf_ac⟩
  · intro v
    rcases h_univ v with hv | hv | hv | hv <;> rw [hv]
    · rw [hinc_a]
      have hIcc : ({1, 2, 3} : Set ℕ) = Set.Icc 1 3 := by ext x; simp; omega
      rw [hIcc]; exact Set.ordConnected_Icc
    · rw [hinc_b]
      have hIcc : ({1, 2} : Set ℕ) = Set.Icc 1 2 := by ext x; simp; omega
      rw [hIcc]; exact Set.ordConnected_Icc
    · rw [hinc_c]
      have hIcc : ({1, 2, 3} : Set ℕ) = Set.Icc 1 3 := by ext x; simp; omega
      rw [hIcc]; exact Set.ordConnected_Icc
    · rw [hinc_d]
      have hIcc : ({1, 2} : Set ℕ) = Set.Icc 1 2 := by ext x; simp; omega
      rw [hIcc]; exact Set.ordConnected_Icc

end OddCycle

/-! ### 2. The Triangle Graph Family $T_{k,l,m}$ -/

section TriangleGraphDef

/-- Vertex type of the triangle graph $T_{k,l,m}$ (`1 ≤ k, l, m`), consisting of the central
triangle `{x, y, z}` and three paths of internal degree-`2` vertices `u_i` (`1 ≤ i ≤ 2k - 1`),
`v_j` (`1 ≤ j ≤ 2l - 1`), and `w_p` (`1 ≤ p ≤ 2m - 1`). -/
inductive TriangleVert (k l m : ℕ) : Type
  | x : TriangleVert k l m
  | y : TriangleVert k l m
  | z : TriangleVert k l m
  | u : Fin (2 * k - 1) → TriangleVert k l m
  | v : Fin (2 * l - 1) → TriangleVert k l m
  | w : Fin (2 * m - 1) → TriangleVert k l m
  deriving DecidableEq

/-- Canonical equivalence between `TriangleVert k l m` and
`Fin 3 ⊕ Fin (2 * k - 1) ⊕ Fin (2 * l - 1) ⊕ Fin (2 * m - 1)`. -/
def triangleVertEquiv (k l m : ℕ) :
    TriangleVert k l m ≃ Fin 3 ⊕ Fin (2 * k - 1) ⊕ Fin (2 * l - 1) ⊕ Fin (2 * m - 1) where
  toFun
    | .x => .inl 0
    | .y => .inl 1
    | .z => .inl 2
    | .u i => .inr (.inl i)
    | .v j => .inr (.inr (.inl j))
    | .w p => .inr (.inr (.inr p))
  invFun
    | .inl 0 => .x
    | .inl 1 => .y
    | .inl 2 => .z
    | .inr (.inl i) => .u i
    | .inr (.inr (.inl j)) => .v j
    | .inr (.inr (.inr p)) => .w p
  left_inv a := by cases a <;> rfl
  right_inv b := by
    rcases b with a | (i | (j | p))
    · fin_cases a <;> rfl
    · rfl
    · rfl
    · rfl

/-- `Fintype` instance for `TriangleVert k l m`. -/
instance instFintypeTriangleVert (k l m : ℕ) : Fintype (TriangleVert k l m) :=
  Fintype.ofEquiv _ (triangleVertEquiv k l m).symm

/-- Exact vertex count `|V(T_{k,l,m})| = 2(k + l + m)` for `1 ≤ k, l, m`. -/
theorem card_triangleVert {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    Fintype.card (TriangleVert k l m) = 2 * (k + l + m) := by
  rw [Fintype.card_congr (triangleVertEquiv k l m), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Symmetrized adjacency relation for the triangle graph $T_{k,l,m}$. -/
def triangleAdj (k l m : ℕ) : TriangleVert k l m → TriangleVert k l m → Prop
  | .x, .y | .y, .x | .y, .z | .z, .y | .x, .z | .z, .x => True
  | .x, .u i | .u i, .x => i.1 = 0
  | .y, .u i | .u i, .y => i.1 + 1 = 2 * k - 1
  | .u i, .u j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .y, .v j | .v j, .y => j.1 = 0
  | .z, .v j | .v j, .z => j.1 + 1 = 2 * l - 1
  | .v i, .v j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .x, .w p | .w p, .x => p.1 = 0
  | .z, .w p | .w p, .z => p.1 + 1 = 2 * m - 1
  | .w i, .w j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | _, _ => False

/-- The triangle graph $T_{k,l,m}$ (`1 ≤ k, l, m`). -/
def triangleGraph (k l m : ℕ) : SimpleGraph (TriangleVert k l m) where
  Adj := triangleAdj k l m
  symm := ⟨by
    intro a b hab
    cases a <;> cases b <;> simp only [triangleAdj] at hab ⊢
    all_goals first | exact hab | exact hab.symm⟩
  loopless := ⟨by
    intro a ha
    cases a <;> simp only [triangleAdj] at ha
    all_goals omega⟩

/-- Definitional expansion of `(triangleGraph k l m).Adj`. -/
lemma triangleGraph_def (k l m : ℕ) : (triangleGraph k l m).Adj = triangleAdj k l m := rfl

/-- Adjacency characterization for `triangleGraph k l m`. -/
theorem triangleGraph_adj {k l m : ℕ} {a b : TriangleVert k l m} :
    (triangleGraph k l m).Adj a b ↔ triangleAdj k l m a b :=
  Iff.rfl

/-- Decidability of adjacency on `triangleGraph k l m`. -/
instance instDecidableRelTriangleGraphAdj (k l m : ℕ) :
    DecidableRel (triangleGraph k l m).Adj := by
  intro a b
  cases a <;> cases b <;> dsimp [triangleGraph, triangleAdj] <;> infer_instance

/-- Row characterization of neighbors of `.x` in `triangleGraph k l m`. -/
theorem triangleGraph_adj_x_iff {k l m : ℕ} {b : TriangleVert k l m} :
    (triangleGraph k l m).Adj .x b ↔
      b = .y ∨ b = .z ∨ (∃ i : Fin (2 * k - 1), b = .u i ∧ i.1 = 0) ∨
        (∃ p : Fin (2 * m - 1), b = .w p ∧ p.1 = 0) := by
  cases b <;> simp [triangleGraph_adj, triangleAdj]

/-- Row characterization of neighbors of `.y` in `triangleGraph k l m`. -/
theorem triangleGraph_adj_y_iff {k l m : ℕ} {b : TriangleVert k l m} :
    (triangleGraph k l m).Adj .y b ↔
      b = .x ∨ b = .z ∨ (∃ i : Fin (2 * k - 1), b = .u i ∧ i.1 + 1 = 2 * k - 1) ∨
        (∃ j : Fin (2 * l - 1), b = .v j ∧ j.1 = 0) := by
  cases b <;> simp [triangleGraph_adj, triangleAdj]

/-- Row characterization of neighbors of `.z` in `triangleGraph k l m`. -/
theorem triangleGraph_adj_z_iff {k l m : ℕ} {b : TriangleVert k l m} :
    (triangleGraph k l m).Adj .z b ↔
      b = .x ∨ b = .y ∨ (∃ j : Fin (2 * l - 1), b = .v j ∧ j.1 + 1 = 2 * l - 1) ∨
        (∃ p : Fin (2 * m - 1), b = .w p ∧ p.1 + 1 = 2 * m - 1) := by
  cases b <;> simp [triangleGraph_adj, triangleAdj]

/-- Row characterization of neighbors of `.u i` in `triangleGraph k l m`. -/
theorem triangleGraph_adj_u_iff {k l m : ℕ} {i : Fin (2 * k - 1)} {b : TriangleVert k l m} :
    (triangleGraph k l m).Adj (.u i) b ↔
      (b = .x ∧ i.1 = 0) ∨ (b = .y ∧ i.1 + 1 = 2 * k - 1) ∨
        (∃ j : Fin (2 * k - 1), b = .u j ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) := by
  cases b <;> simp [triangleGraph_adj, triangleAdj]

/-- Row characterization of neighbors of `.v j` in `triangleGraph k l m`. -/
theorem triangleGraph_adj_v_iff {k l m : ℕ} {j : Fin (2 * l - 1)} {b : TriangleVert k l m} :
    (triangleGraph k l m).Adj (.v j) b ↔
      (b = .y ∧ j.1 = 0) ∨ (b = .z ∧ j.1 + 1 = 2 * l - 1) ∨
        (∃ q : Fin (2 * l - 1), b = .v q ∧ (j.1 + 1 = q.1 ∨ q.1 + 1 = j.1)) := by
  cases b <;> simp [triangleGraph_adj, triangleAdj]

/-- Row characterization of neighbors of `.w p` in `triangleGraph k l m`. -/
theorem triangleGraph_adj_w_iff {k l m : ℕ} {p : Fin (2 * m - 1)} {b : TriangleVert k l m} :
    (triangleGraph k l m).Adj (.w p) b ↔
      (b = .x ∧ p.1 = 0) ∨ (b = .z ∧ p.1 + 1 = 2 * m - 1) ∨
        (∃ q : Fin (2 * m - 1), b = .w q ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) := by
  cases b <;> simp [triangleGraph_adj, triangleAdj]

end TriangleGraphDef

/-! ### 3. The Triangular Fan Family $TF_n$ -/

section TriangularFanDef

/-- Vertex type of the triangular fan graph $TF_n$ (`3 ≤ n`), consisting of hub `u`, path
vertices `v_1, ..., v_{n-1}` (`v ⟨i, _⟩` represents `v_{i+1}`), and outer triangle tips
`w_1, ..., w_{n-2}` (`w ⟨j, _⟩` represents `w_{j+1}`). -/
inductive FanVert (n : ℕ) : Type
  | u : FanVert n
  | v : Fin (n - 1) → FanVert n
  | w : Fin (n - 2) → FanVert n
  deriving DecidableEq

/-- Canonical equivalence between `FanVert n` and `Unit ⊕ Fin (n - 1) ⊕ Fin (n - 2)`. -/
def fanVertEquiv (n : ℕ) : FanVert n ≃ Unit ⊕ Fin (n - 1) ⊕ Fin (n - 2) where
  toFun
    | .u => .inl ()
    | .v i => .inr (.inl i)
    | .w j => .inr (.inr j)
  invFun
    | .inl () => .u
    | .inr (.inl i) => .v i
    | .inr (.inr j) => .w j
  left_inv a := by cases a <;> rfl
  right_inv b := by rcases b with ⟨⟩ | (i | j) <;> rfl

/-- Left-unit evaluation of `(fanVertEquiv n).symm`. -/
@[simp]
lemma fanVertEquiv_symm_inl (n : ℕ) : (fanVertEquiv n).symm (.inl ()) = .u := rfl

/-- Spine-vertex evaluation of `(fanVertEquiv n).symm`. -/
@[simp]
lemma fanVertEquiv_symm_inr_inl (n : ℕ) (i : Fin (n - 1)) :
    (fanVertEquiv n).symm (.inr (.inl i)) = .v i := rfl

/-- Tip-vertex evaluation of `(fanVertEquiv n).symm`. -/
@[simp]
lemma fanVertEquiv_symm_inr_inr (n : ℕ) (j : Fin (n - 2)) :
    (fanVertEquiv n).symm (.inr (.inr j)) = .w j := rfl

/-- `Fintype` instance for `FanVert n`. -/
instance instFintypeFanVert (n : ℕ) : Fintype (FanVert n) :=
  Fintype.ofEquiv _ (fanVertEquiv n).symm

/-- Exact vertex count `|V(TF_n)| = 2 * n - 2` for `3 ≤ n`. -/
theorem card_fanVert {n : ℕ} (hn : 3 ≤ n) : Fintype.card (FanVert n) = 2 * n - 2 := by
  rw [Fintype.card_congr (fanVertEquiv n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unique, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Symmetrized adjacency relation for the triangular fan $TF_n$. -/
def fanAdj (n : ℕ) : FanVert n → FanVert n → Prop
  | .u, .v _ | .v _, .u => True
  | .v i, .v j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .v i, .w j | .w j, .v i => i.1 = j.1 ∨ i.1 = j.1 + 1
  | _, _ => False

/-- The triangular fan graph $TF_n$ (`3 ≤ n`). -/
def triangularFan (n : ℕ) : SimpleGraph (FanVert n) where
  Adj := fanAdj n
  symm := ⟨by
    intro a b hab
    cases a <;> cases b <;> simp only [fanAdj] at hab ⊢
    all_goals first | exact hab | exact hab.symm⟩
  loopless := ⟨by
    intro a ha
    cases a <;> simp only [fanAdj] at ha
    omega⟩

/-- Definitional expansion of `(triangularFan n).Adj`. -/
lemma triangularFan_def (n : ℕ) : (triangularFan n).Adj = fanAdj n := rfl

/-- Adjacency characterization for `triangularFan n`. -/
theorem triangularFan_adj {n : ℕ} {a b : FanVert n} :
    (triangularFan n).Adj a b ↔ fanAdj n a b :=
  Iff.rfl

/-- Decidability of adjacency on `triangularFan n`. -/
instance instDecidableRelTriangularFanAdj (n : ℕ) :
    DecidableRel (triangularFan n).Adj := by
  intro a b
  cases a <;> cases b <;> dsimp [triangularFan, fanAdj] <;> infer_instance

/-- Row characterization of neighbors of `.u` in `triangularFan n`. -/
theorem triangularFan_adj_u_iff {n : ℕ} {b : FanVert n} :
    (triangularFan n).Adj .u b ↔ ∃ i : Fin (n - 1), b = .v i := by
  cases b <;> simp [triangularFan_adj, fanAdj]

/-- Row characterization of neighbors of `.v i` in `triangularFan n`. -/
theorem triangularFan_adj_v_iff {n : ℕ} {i : Fin (n - 1)} {b : FanVert n} :
    (triangularFan n).Adj (.v i) b ↔
      b = .u ∨ (∃ j : Fin (n - 1), b = .v j ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
        (∃ j : Fin (n - 2), b = .w j ∧ (i.1 = j.1 ∨ i.1 = j.1 + 1)) := by
  cases b <;> simp [triangularFan_adj, fanAdj]

/-- Row characterization of neighbors of `.w j` in `triangularFan n`. -/
theorem triangularFan_adj_w_iff {n : ℕ} {j : Fin (n - 2)} {b : FanVert n} :
    (triangularFan n).Adj (.w j) b ↔
      ∃ i : Fin (n - 1), b = .v i ∧ (i.1 = j.1 ∨ i.1 = j.1 + 1) := by
  cases b <;> simp [triangularFan_adj, fanAdj]

end TriangularFanDef

end Papers.arxiv_1303_1039
