module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wil van der Aalst, "Passages in Graphs",
   arXiv:1304.1000 (v1), https://arxiv.org/abs/1304.1000. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1304_1000.PassageGraph

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Concrete Graph Examples `G₁` and `G₂` (Figures 1–4)

This module formalizes the two concrete benchmark digraphs from Wil van der Aalst,
*Passages in Graphs* (`arXiv:1304.1000v1`, Figures 1–4), verifying all numerical counts, minimal
passage decompositions, composite passages and partitionings, vertex classifications, and passage
graph adjacencies reported in the paper:

## Main declarations

- `Papers.arxiv_1304_1000.graphG1`, `Papers.arxiv_1304_1000.graphG1_arcCount`,
  `Papers.arxiv_1304_1000.g1_minPassages_eq`,
  `Papers.arxiv_1304_1000.graphG1_card_minimalPassages`,
  `Papers.arxiv_1304_1000.graphG1_card_passages`,
  `Papers.arxiv_1304_1000.graphG1_card_passagePartitions`,
  `Papers.arxiv_1304_1000.graphG1_fig2_example_passages`: graph `G₁` (`9` vertices `a..i`, `12`
  edges, `5` minimal passages `P₁..P₅`, composite passages `P₆`, `P₇`, example partitionings,
  `2⁵ = 32` passages, and `B₅ = 52` passage partitionings; Figures 1–2).
- `Papers.arxiv_1304_1000.graphG2`, `Papers.arxiv_1304_1000.graphG2_arcCount`,
  `Papers.arxiv_1304_1000.g2Partition`, `Papers.arxiv_1304_1000.isPassagePartition_g2Partition`,
  `Papers.arxiv_1304_1000.g2_minPassages_eq`,
  `Papers.arxiv_1304_1000.graphG2_card_minimalPassages`,
  `Papers.arxiv_1304_1000.graphG2_card_passages`,
  `Papers.arxiv_1304_1000.graphG2_card_passagePartitions`: graph `G₂` (`15` vertices `a..o`,
  `20` edges, 6-part passage partitioning `{P₁..P₆}`, `8` minimal passages, `2⁸ = 256` passages,
  and `B₈ = 4140` passage partitionings; Figure 3).
- `Papers.arxiv_1304_1000.graphG2_vertex_classification`,
  `Papers.arxiv_1304_1000.graphG2_passageGraph_adj_iff`,
  `Papers.arxiv_1304_1000.graphG2_passageGraph_edges`: complete 5-way vertex classification
  (`V_iso = ∅`, `V_in = {a}`, `V_out = {k, o}`, `V_loc = {e, i, m}`, `V_con = {b, c, d, f, g, h, j,
  l, n}`) and exact adjacency characterization (all `10` directed edges and `26` non-edges) of the
  passage graph of `G₂` (Figure 4).

## Source correspondence

- `passages-short-paper.tex` (`arXiv:1304.1000v1`, Figs 1–4, L265,
  L280–L295, L310–L315, L380–L381, L412–L414, L452, L465–L482, L514, L549–L553, L568–L571).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1304_1000

section ConcreteExamples

/-- Decidable `Bool` check that a list `L` of arcs is a passage of
`Digraph.ofArcSet {e | e ∈ arcL}`. -/
private def checkPassageList {n : ℕ} (arcL L : List (Fin n × Fin n)) : Bool :=
  L.all (· ∈ arcL) &&
    arcL.all fun e' ↦ if L.any (fun e ↦ e.1 == e'.1 || e.2 == e'.2) then e' ∈ L else true

/-- Soundness of `checkPassageList`. -/
private theorem isPassage_of_checkPassageList {n : ℕ} {arcL L : List (Fin n × Fin n)}
    (h : checkPassageList arcL L = true) :
    IsPassage (Digraph.ofArcSet {e | e ∈ arcL}) {e | e ∈ L} := by
  rw [checkPassageList, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  rcases h with ⟨hsub, hcl⟩
  refine ⟨fun e he ↦ ?_, fun x y hxy ↦ ⟨fun y' hadj ↦ ?_, fun x' hadj ↦ ?_⟩⟩
  · rw [Digraph.mem_arcSet_iff, Digraph.ofArcSet_adj]
    exact decide_eq_true_eq.mp (hsub e he)
  · have hadj' : (x, y') ∈ arcL := (Digraph.ofArcSet_adj _ _ _).mp hadj
    have h1 := hcl (x, y') hadj'
    have hany : L.any (fun e ↦ e.1 == (x, y').1 || e.2 == (x, y').2) = true :=
      List.any_eq_true.mpr ⟨(x, y), hxy, by simp⟩
    split at h1
    · exact decide_eq_true_eq.mp h1
    · contradiction
  · have hadj' : (x', y) ∈ arcL := (Digraph.ofArcSet_adj _ _ _).mp hadj
    have h1 := hcl (x', y) hadj'
    have hany : L.any (fun e ↦ e.1 == (x', y).1 || e.2 == (x', y).2) = true :=
      List.any_eq_true.mpr ⟨(x, y), hxy, by simp⟩
    split at h1
    · exact decide_eq_true_eq.mp h1
    · contradiction

/-- Helper: proving `minimalPassageOfEdge D e₀ = {e | e ∈ L}` when `L` is a passage containing `e₀`
and every passage `Q` containing `e₀` must contain `L`. -/
private theorem minimalPassageOfEdge_eq_of_list {n : ℕ} {D : Digraph (Fin n)}
    (L : List (Fin n × Fin n)) (e₀ : Fin n × Fin n) (he₀ : e₀ ∈ L)
    (hpas : IsPassage D {e | e ∈ L})
    (hgen : ∀ Q : Set (Fin n × Fin n), IsPassage D Q → e₀ ∈ Q → {e | e ∈ L} ⊆ Q) :
    minimalPassageOfEdge D e₀ = {e | e ∈ L} := by
  refine Set.Subset.antisymm (minimalPassageOfEdge_subset_of_mem hpas he₀) ?_
  intro x hx
  rw [minimalPassageOfEdge_def, Set.mem_sInter]
  intro Q ⟨hQ, heQ⟩
  exact hgen Q hQ heQ hx

private lemma ne_set_of_mem_notMem {α : Type*} {L₁ L₂ : List α} (a : α)
    (h₁ : a ∈ L₁) (h₂ : a ∉ L₂) : ({x | x ∈ L₁} : Set α) ≠ {x | x ∈ L₂} := by
  intro h
  have ha : a ∈ ({x | x ∈ L₂} : Set α) := h ▸ h₁
  exact h₂ ha

private lemma setOf_mem_list_ne_empty {α : Type*} {L : List α} {a : α} (ha : a ∈ L) :
    ({x | x ∈ L} : Set α) ≠ ∅ := by
  intro h
  have : a ∈ (∅ : Set α) := h ▸ ha
  exact this

private lemma exists_fst_mem_list_iff {n : ℕ} (L : List (Fin n × Fin n)) (v : Fin n) :
    (∃ y : Fin n, (v, y) ∈ L) ↔ L.any (fun p ↦ p.1 == v) = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨(v, y), hy, beq_self_eq_true v⟩,
    fun ⟨p, hp, hvp⟩ ↦ ⟨p.2, by cases p; simp_all⟩⟩

private lemma exists_snd_mem_list_iff {n : ℕ} (L : List (Fin n × Fin n)) (v : Fin n) :
    (∃ x : Fin n, (x, v) ∈ L) ↔ L.any (fun p ↦ p.2 == v) = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨(x, v), hx, beq_self_eq_true v⟩,
    fun ⟨p, hp, hvp⟩ ↦ ⟨p.1, by cases p; simp_all⟩⟩

private lemma forall_fin_iff_all {n : ℕ} (f g : Fin n → Bool)
    (h : (List.finRange n).all (fun v ↦ f v == g v) = true) :
    ∀ v : Fin n, f v = true ↔ g v = true := by
  intro v
  rw [List.all_eq_true] at h
  have hv := beq_iff_eq.mp (h v (List.mem_finRange v))
  rw [hv]

private lemma not_passageConnected_of_all {n : ℕ} {L₁ L₂ : List (Fin n × Fin n)}
    (h : (List.finRange n).all (fun v ↦
      !(L₁.any (fun p ↦ p.2 == v) && L₂.any (fun p ↦ p.1 == v))) = true) :
    ¬ PassageConnected {e | e ∈ L₁} {e | e ∈ L₂} := by
  rintro ⟨v, hv₁, hv₂⟩
  simp only [mem_passageTerm_iff, Set.mem_ofPred_eq, exists_snd_mem_list_iff] at hv₁
  simp only [mem_passageInit_iff, Set.mem_ofPred_eq, exists_fst_mem_list_iff] at hv₂
  rw [List.all_eq_true] at h
  have hv := h v (List.mem_finRange v)
  simp [hv₁, hv₂] at hv

/-- The edge list of graph `G₁` (vertices `0..8` corresponding to `a..i`). -/
def g1ArcList : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 3), (3, 5), (4, 6), (5, 7), (6, 8), (7, 8)]

/-- Concrete digraph `G₁` from Figure 1 (`9` vertices `a..i`, `12` edges). -/
def graphG1 : Digraph (Fin 9) :=
  Digraph.ofArcSet {e | e ∈ g1ArcList}

/-- Definitional unfolding of `graphG1`. -/
lemma graphG1_def : graphG1 = Digraph.ofArcSet {e | e ∈ g1ArcList} := rfl

@[simp]
theorem graphG1_adj_iff (x y : Fin 9) : graphG1.Adj x y ↔ (x, y) ∈ g1ArcList := by
  rw [graphG1_def, Digraph.ofArcSet_adj]
  rfl

/-- Decidable adjacency relation for `graphG1`. -/
local instance instDecidableAdjGraphG1 : DecidableRel graphG1.Adj :=
  fun x y ↦ decidable_of_iff ((x, y) ∈ g1ArcList) (graphG1_adj_iff x y).symm

/-- `G₁` has exactly `12` edges. -/
theorem graphG1_arcCount : graphG1.arcCount = 12 := by
  rw [Digraph.arcCount_eq_card_filter]
  decide

/-- First minimal passage `P₁ = {(a,b), (a,c)}` of `G₁`. -/
def g1P1List : List (Fin 9 × Fin 9) := [(0, 1), (0, 2)]

/-- Second minimal passage `P₂ = {(b,e), (b,f), (c,d), (c,f), (d,d), (d,f)}` of `G₁`. -/
def g1P2List : List (Fin 9 × Fin 9) := [(1, 4), (1, 5), (2, 3), (2, 5), (3, 3), (3, 5)]

/-- Third minimal passage `P₃ = {(e,g)}` of `G₁`. -/
def g1P3List : List (Fin 9 × Fin 9) := [(4, 6)]

/-- Fourth minimal passage `P₄ = {(f,h)}` of `G₁`. -/
def g1P4List : List (Fin 9 × Fin 9) := [(5, 7)]

/-- Fifth minimal passage `P₅ = {(g,i), (h,i)}` of `G₁`. -/
def g1P5List : List (Fin 9 × Fin 9) := [(6, 8), (7, 8)]

/-- Sixth example passage `P₆ = P₃ ∪ P₄ ∪ P₅ = {(e,g), (f,h), (g,i), (h,i)}` of `G₁`. -/
def g1P6List : List (Fin 9 × Fin 9) := [(4, 6), (5, 7), (6, 8), (7, 8)]

/-- Seventh example passage `P₇ = P₁ ∪ P₃ ∪ P₄ = {(a,b), (a,c), (e,g), (f,h)}` of `G₁`. -/
def g1P7List : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (4, 6), (5, 7)]

/-- Exact identification `pas_min(G₁) = {P₁, P₂, P₃, P₄, P₅}` of the minimal passages of `G₁`. -/
theorem g1_minPassages_eq :
    minimalPassageSet graphG1 =
      {{e | e ∈ g1P1List}, {e | e ∈ g1P2List}, {e | e ∈ g1P3List},
        {e | e ∈ g1P4List}, {e | e ∈ g1P5List}} := by
  have hp1 : IsPassage graphG1 {e | e ∈ g1P1List} := isPassage_of_checkPassageList (by decide)
  have hp2 : IsPassage graphG1 {e | e ∈ g1P2List} := isPassage_of_checkPassageList (by decide)
  have hp3 : IsPassage graphG1 {e | e ∈ g1P3List} := isPassage_of_checkPassageList (by decide)
  have hp4 : IsPassage graphG1 {e | e ∈ g1P4List} := isPassage_of_checkPassageList (by decide)
  have hp5 : IsPassage graphG1 {e | e ∈ g1P5List} := isPassage_of_checkPassageList (by decide)
  have hmin1 : minimalPassageOfEdge graphG1 (0, 1) = {e | e ∈ g1P1List} := by
    refine minimalPassageOfEdge_eq_of_list g1P1List (0, 1) (by decide) hp1
      fun Q hQ h01 e he ↦ ?_
    simp only [Set.mem_ofPred_eq, g1P1List, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h01
    · exact hQ.mem_of_fst_mem h01 ((graphG1_adj_iff 0 2).mpr (by decide))
  have hmin2 : minimalPassageOfEdge graphG1 (1, 4) = {e | e ∈ g1P2List} := by
    refine minimalPassageOfEdge_eq_of_list g1P2List (1, 4) (by decide) hp2
      fun Q hQ h14 e he ↦ ?_
    have h15 : (1, 5) ∈ Q := hQ.mem_of_fst_mem h14 ((graphG1_adj_iff 1 5).mpr (by decide))
    have h25 : (2, 5) ∈ Q := hQ.mem_of_snd_mem h15 ((graphG1_adj_iff 2 5).mpr (by decide))
    have h23 : (2, 3) ∈ Q := hQ.mem_of_fst_mem h25 ((graphG1_adj_iff 2 3).mpr (by decide))
    have h33 : (3, 3) ∈ Q := hQ.mem_of_snd_mem h23 ((graphG1_adj_iff 3 3).mpr (by decide))
    have h35 : (3, 5) ∈ Q := hQ.mem_of_fst_mem h33 ((graphG1_adj_iff 3 5).mpr (by decide))
    simp only [Set.mem_ofPred_eq, g1P2List, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hmin3 : minimalPassageOfEdge graphG1 (4, 6) = {e | e ∈ g1P3List} := by
    refine minimalPassageOfEdge_eq_of_list g1P3List (4, 6) (by decide) hp3 fun Q _ h46 e he ↦ ?_
    simp only [Set.mem_ofPred_eq, g1P3List, List.mem_cons, List.not_mem_nil, or_false] at he
    rwa [he]
  have hmin4 : minimalPassageOfEdge graphG1 (5, 7) = {e | e ∈ g1P4List} := by
    refine minimalPassageOfEdge_eq_of_list g1P4List (5, 7) (by decide) hp4 fun Q _ h57 e he ↦ ?_
    simp only [Set.mem_ofPred_eq, g1P4List, List.mem_cons, List.not_mem_nil, or_false] at he
    rwa [he]
  have hmin5 : minimalPassageOfEdge graphG1 (6, 8) = {e | e ∈ g1P5List} := by
    refine minimalPassageOfEdge_eq_of_list g1P5List (6, 8) (by decide) hp5
      fun Q hQ h68 e he ↦ ?_
    simp only [Set.mem_ofPred_eq, g1P5List, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h68
    · exact hQ.mem_of_snd_mem h68 ((graphG1_adj_iff 7 8).mpr (by decide))
  ext P
  simp only [mem_minimalPassageSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    obtain ⟨e, heP⟩ := hP.2.1
    have heD : e ∈ graphG1.arcSet := hP.1.subset_arcSet heP
    have hPeq := hP.eq_minimalPassageOfEdge heP
    have hL : e ∈ g1ArcList := (graphG1_adj_iff _ _).mp heD
    have hcov : g1ArcList.all (fun x ↦
        decide (x ∈ g1P1List) || decide (x ∈ g1P2List) || decide (x ∈ g1P3List) ||
          decide (x ∈ g1P4List) || decide (x ∈ g1P5List)) = true := by
      decide
    have hmem_or :
        e ∈ g1P1List ∨ e ∈ g1P2List ∨ e ∈ g1P3List ∨ e ∈ g1P4List ∨ e ∈ g1P5List := by
      have h1 := List.all_eq_true.mp hcov e hL
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h1
    have huniq := fun {e₀ : Fin 9 × Fin 9} (he₀ : e₀ ∈ graphG1.arcSet)
        (hin : e ∈ minimalPassageOfEdge graphG1 e₀) ↦
      (existsUnique_minimalPassage_mem heD).unique
        ⟨isMinimalPassage_minimalPassageOfEdge heD, mem_minimalPassageOfEdge_self graphG1 e⟩
        ⟨isMinimalPassage_minimalPassageOfEdge he₀, hin⟩
    have hcase : minimalPassageOfEdge graphG1 e ∈
        ({{e | e ∈ g1P1List}, {e | e ∈ g1P2List}, {e | e ∈ g1P3List},
          {e | e ∈ g1P4List}, {e | e ∈ g1P5List}} : Set (Set (Fin 9 × Fin 9))) := by
      rcases hmem_or with h | h | h | h | h
      · have hin : e ∈ minimalPassageOfEdge graphG1 (0, 1) := by rw [hmin1]; exact h
        have h1 := huniq ((graphG1_adj_iff 0 1).mpr (by decide)) hin
        rw [h1, hmin1]; exact Or.inl rfl
      · have hin : e ∈ minimalPassageOfEdge graphG1 (1, 4) := by rw [hmin2]; exact h
        have h1 := huniq ((graphG1_adj_iff 1 4).mpr (by decide)) hin
        rw [h1, hmin2]; exact Or.inr (Or.inl rfl)
      · have hin : e ∈ minimalPassageOfEdge graphG1 (4, 6) := by rw [hmin3]; exact h
        have h1 := huniq ((graphG1_adj_iff 4 6).mpr (by decide)) hin
        rw [h1, hmin3]; exact Or.inr (Or.inr (Or.inl rfl))
      · have hin : e ∈ minimalPassageOfEdge graphG1 (5, 7) := by rw [hmin4]; exact h
        have h1 := huniq ((graphG1_adj_iff 5 7).mpr (by decide)) hin
        rw [h1, hmin4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hin : e ∈ minimalPassageOfEdge graphG1 (6, 8) := by rw [hmin5]; exact h
        have h1 := huniq ((graphG1_adj_iff 6 8).mpr (by decide)) hin
        rw [h1, hmin5]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rwa [hPeq]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · rw [← hmin1]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG1_adj_iff 0 1).mpr (by decide))
    · rw [← hmin2]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG1_adj_iff 1 4).mpr (by decide))
    · rw [← hmin3]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG1_adj_iff 4 6).mpr (by decide))
    · rw [← hmin4]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG1_adj_iff 5 7).mpr (by decide))
    · rw [← hmin5]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG1_adj_iff 6 8).mpr (by decide))

/-- Verification of Figure 2's composite passages `P₆ = P₃ ∪ P₄ ∪ P₅` and `P₇ = P₁ ∪ P₃ ∪ P₄`,
their non-minimality, set operations (`P₅ = P₆ \ P₇`, `P₆ ∩ P₇ = P₃ ∪ P₄`), operators
(`P₅ # P₇`, `P₄ ▷ P₅`), and the three passage partitionings of `G₁` from Section 3. -/
theorem graphG1_fig2_example_passages :
    ({e | e ∈ g1P6List} =
      ({e | e ∈ g1P3List} ∪ {e | e ∈ g1P4List} ∪ {e | e ∈ g1P5List} : Set (Fin 9 × Fin 9))) ∧
    ({e | e ∈ g1P7List} =
      ({e | e ∈ g1P1List} ∪ {e | e ∈ g1P3List} ∪ {e | e ∈ g1P4List} : Set (Fin 9 × Fin 9))) ∧
    IsPassage graphG1 {e | e ∈ g1P6List} ∧
    IsPassage graphG1 {e | e ∈ g1P7List} ∧
    ¬ IsMinimalPassage graphG1 {e | e ∈ g1P6List} ∧
    ¬ IsMinimalPassage graphG1 {e | e ∈ g1P7List} ∧
    ({e | e ∈ g1P5List} =
      ({e | e ∈ g1P6List} \ {e | e ∈ g1P7List} : Set (Fin 9 × Fin 9))) ∧
    (({e | e ∈ g1P6List} ∩ {e | e ∈ g1P7List} : Set (Fin 9 × Fin 9)) =
      {e | e ∈ g1P3List} ∪ {e | e ∈ g1P4List}) ∧
    PassageDisjoint {e | e ∈ g1P5List} {e | e ∈ g1P7List} ∧
    PassageConnected {e | e ∈ g1P4List} {e | e ∈ g1P5List} ∧
    IsPassagePartition graphG1
      {{e | e ∈ g1P1List}, {e | e ∈ g1P2List}, {e | e ∈ g1P3List},
        {e | e ∈ g1P4List}, {e | e ∈ g1P5List}} ∧
    IsPassagePartition graphG1
      {{e | e ∈ g1P2List}, {e | e ∈ g1P5List}, {e | e ∈ g1P7List}} ∧
    IsPassagePartition graphG1
      {{e | e ∈ g1P1List}, {e | e ∈ g1P2List}, {e | e ∈ g1P6List}} := by
  have hp1 : IsPassage graphG1 {e | e ∈ g1P1List} := isPassage_of_checkPassageList (by decide)
  have hp2 : IsPassage graphG1 {e | e ∈ g1P2List} := isPassage_of_checkPassageList (by decide)
  have hp3 : IsPassage graphG1 {e | e ∈ g1P3List} := isPassage_of_checkPassageList (by decide)
  have hp4 : IsPassage graphG1 {e | e ∈ g1P4List} := isPassage_of_checkPassageList (by decide)
  have hp5 : IsPassage graphG1 {e | e ∈ g1P5List} := isPassage_of_checkPassageList (by decide)
  have hp6 : IsPassage graphG1 {e | e ∈ g1P6List} := isPassage_of_checkPassageList (by decide)
  have hp7 : IsPassage graphG1 {e | e ∈ g1P7List} := isPassage_of_checkPassageList (by decide)
  have hdisj : ∀ L₁ L₂ : List (Fin 9 × Fin 9),
      L₁.all (· ∉ L₂) = true →
        PassageDisjoint {e : Fin 9 × Fin 9 | e ∈ L₁} {e | e ∈ L₂} := by
    intro L₁ L₂ hL
    rw [passageDisjoint_iff, Set.disjoint_left]
    intro e he₁ he₂
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hL e he₁) he₂
  refine ⟨?_, ?_, hp6, hp7, ?_, ?_, ?_, ?_, hdisj _ _ (by decide), ⟨7, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext e
    have h := List.all_eq_true.mp (by decide : g1ArcList.all (fun x ↦
      decide (x ∈ g1P6List) ==
        (decide (x ∈ g1P3List) || decide (x ∈ g1P4List) || decide (x ∈ g1P5List))) = true)
    by_cases he : e ∈ g1ArcList
    · have hv : decide (e ∈ g1P6List) = true ↔
          (decide (e ∈ g1P3List) || decide (e ∈ g1P4List) || decide (e ∈ g1P5List)) = true := by
        rw [beq_iff_eq.mp (h e he)]
      simpa only [Set.mem_ofPred_eq, Set.mem_union, Bool.or_eq_true, decide_eq_true_eq,
        or_assoc] using hv
    · have hnot : e ∉ g1P6List ∧ e ∉ g1P3List ∧ e ∉ g1P4List ∧ e ∉ g1P5List :=
        ⟨fun h6 ↦ he (hp6.subset_arcSet h6), fun h3 ↦ he (hp3.subset_arcSet h3),
          fun h4 ↦ he (hp4.subset_arcSet h4), fun h5 ↦ he (hp5.subset_arcSet h5)⟩
      simp [hnot]
  · ext e
    have h := List.all_eq_true.mp (by decide : g1ArcList.all (fun x ↦
      decide (x ∈ g1P7List) ==
        (decide (x ∈ g1P1List) || decide (x ∈ g1P3List) || decide (x ∈ g1P4List))) = true)
    by_cases he : e ∈ g1ArcList
    · have hv : decide (e ∈ g1P7List) = true ↔
          (decide (e ∈ g1P1List) || decide (e ∈ g1P3List) || decide (e ∈ g1P4List)) = true := by
        rw [beq_iff_eq.mp (h e he)]
      simpa only [Set.mem_ofPred_eq, Set.mem_union, Bool.or_eq_true, decide_eq_true_eq,
        or_assoc] using hv
    · have hnot : e ∉ g1P7List ∧ e ∉ g1P1List ∧ e ∉ g1P3List ∧ e ∉ g1P4List :=
        ⟨fun h7 ↦ he (hp7.subset_arcSet h7), fun h1 ↦ he (hp1.subset_arcSet h1),
          fun h3 ↦ he (hp3.subset_arcSet h3), fun h4 ↦ he (hp4.subset_arcSet h4)⟩
      simp [hnot]
  · intro hm6
    have hmem : ({e | e ∈ g1P6List} : Set (Fin 9 × Fin 9)) ∈ minimalPassageSet graphG1 := hm6
    rw [g1_minPassages_eq] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h
    · exact ne_set_of_mem_notMem (4, 6) (by decide) (by decide) h
    · exact ne_set_of_mem_notMem (4, 6) (by decide) (by decide) h
    · exact ne_set_of_mem_notMem (5, 7) (by decide) (by decide) h
    · exact ne_set_of_mem_notMem (4, 6) (by decide) (by decide) h
    · exact ne_set_of_mem_notMem (4, 6) (by decide) (by decide) h
  · intro hm7
    have hmem : ({e | e ∈ g1P7List} : Set (Fin 9 × Fin 9)) ∈ minimalPassageSet graphG1 := hm7
    rw [g1_minPassages_eq] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h
    · exact ne_set_of_mem_notMem (4, 6) (by decide) (by decide) h
    · exact ne_set_of_mem_notMem (4, 6) (by decide) (by decide) h
    · exact ne_set_of_mem_notMem (0, 1) (by decide) (by decide) h
    · exact ne_set_of_mem_notMem (0, 1) (by decide) (by decide) h
    · exact ne_set_of_mem_notMem (0, 1) (by decide) (by decide) h
  · ext e
    by_cases he : e ∈ g1ArcList
    · have h : decide (e ∈ g1P5List) = true ↔
          (decide (e ∈ g1P6List) && !decide (e ∈ g1P7List)) = true := by
        rw [beq_iff_eq.mp (List.all_eq_true.mp (by decide : g1ArcList.all (fun x ↦
          decide (x ∈ g1P5List) == (decide (x ∈ g1P6List) && !decide (x ∈ g1P7List))) = true) e he)]
      simpa only [Set.mem_ofPred_eq, Set.mem_sdiff, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, decide_eq_true_eq] using h
    · have hnot : e ∉ g1P5List ∧ e ∉ g1P6List :=
        ⟨fun h5 ↦ he (hp5.subset_arcSet h5), fun h6 ↦ he (hp6.subset_arcSet h6)⟩
      simp [hnot]
  · ext e
    by_cases he : e ∈ g1ArcList
    · have h : (decide (e ∈ g1P6List) && decide (e ∈ g1P7List)) = true ↔
          (decide (e ∈ g1P3List) || decide (e ∈ g1P4List)) = true := by
        rw [beq_iff_eq.mp (List.all_eq_true.mp (by decide : g1ArcList.all (fun x ↦
          (decide (x ∈ g1P6List) && decide (x ∈ g1P7List)) ==
            (decide (x ∈ g1P3List) || decide (x ∈ g1P4List))) = true) e he)]
      simpa only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq] using h
    · have hnot : e ∉ g1P6List ∧ e ∉ g1P3List ∧ e ∉ g1P4List :=
        ⟨fun h6 ↦ he (hp6.subset_arcSet h6), fun h3 ↦ he (hp3.subset_arcSet h3),
          fun h4 ↦ he (hp4.subset_arcSet h4)⟩
      simp [hnot]
  · exact ⟨5, by decide⟩
  · exact ⟨8, by decide⟩
  · rw [← g1_minPassages_eq]
    exact isPassagePartition_minimalPassageSet graphG1
  · refine ⟨?_, ?_, ?_⟩
    · intro P hP
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      rcases hP with rfl | rfl | rfl
      · exact ⟨hp2, setOf_mem_list_ne_empty (a := (1, 4)) (by decide)⟩
      · exact ⟨hp5, setOf_mem_list_ne_empty (a := (6, 8)) (by decide)⟩
      · exact ⟨hp7, setOf_mem_list_ne_empty (a := (0, 1)) (by decide)⟩
    · ext e
      simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
        Digraph.mem_arcSet_iff, graphG1_adj_iff]
      refine ⟨?_, fun he ↦ ?_⟩
      · rintro ⟨P, rfl | rfl | rfl, heP⟩
        · exact decide_eq_true_eq.mp (List.all_eq_true.mp
            (by decide : g1P2List.all (· ∈ g1ArcList) = true) e heP)
        · exact decide_eq_true_eq.mp (List.all_eq_true.mp
            (by decide : g1P5List.all (· ∈ g1ArcList) = true) e heP)
        · exact decide_eq_true_eq.mp (List.all_eq_true.mp
            (by decide : g1P7List.all (· ∈ g1ArcList) = true) e heP)
      · have hcov : g1ArcList.all (fun x ↦
            decide (x ∈ g1P2List) || decide (x ∈ g1P5List) || decide (x ∈ g1P7List)) = true := by
          decide
        have hor : e ∈ g1P2List ∨ e ∈ g1P5List ∨ e ∈ g1P7List := by
          simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using
            List.all_eq_true.mp hcov e he
        rcases hor with h | h | h
        · exact ⟨_, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr (Or.inl rfl), h⟩
        · exact ⟨_, Or.inr (Or.inr rfl), h⟩
    · intro P₁ hP₁ P₂ hP₂ hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP₁ hP₂
      rcases hP₁ with rfl | rfl | rfl <;> rcases hP₂ with rfl | rfl | rfl
      all_goals first | exact absurd rfl hne | exact hdisj _ _ (by decide)
  · refine ⟨?_, ?_, ?_⟩
    · intro P hP
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      rcases hP with rfl | rfl | rfl
      · exact ⟨hp1, setOf_mem_list_ne_empty (a := (0, 1)) (by decide)⟩
      · exact ⟨hp2, setOf_mem_list_ne_empty (a := (1, 4)) (by decide)⟩
      · exact ⟨hp6, setOf_mem_list_ne_empty (a := (4, 6)) (by decide)⟩
    · ext e
      simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
        Digraph.mem_arcSet_iff, graphG1_adj_iff]
      refine ⟨?_, fun he ↦ ?_⟩
      · rintro ⟨P, rfl | rfl | rfl, heP⟩
        · exact decide_eq_true_eq.mp (List.all_eq_true.mp
            (by decide : g1P1List.all (· ∈ g1ArcList) = true) e heP)
        · exact decide_eq_true_eq.mp (List.all_eq_true.mp
            (by decide : g1P2List.all (· ∈ g1ArcList) = true) e heP)
        · exact decide_eq_true_eq.mp (List.all_eq_true.mp
            (by decide : g1P6List.all (· ∈ g1ArcList) = true) e heP)
      · have hcov : g1ArcList.all (fun x ↦
            decide (x ∈ g1P1List) || decide (x ∈ g1P2List) || decide (x ∈ g1P6List)) = true := by
          decide
        have hor : e ∈ g1P1List ∨ e ∈ g1P2List ∨ e ∈ g1P6List := by
          simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using
            List.all_eq_true.mp hcov e he
        rcases hor with h | h | h
        · exact ⟨_, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr (Or.inl rfl), h⟩
        · exact ⟨_, Or.inr (Or.inr rfl), h⟩
    · intro P₁ hP₁ P₂ hP₂ hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP₁ hP₂
      rcases hP₁ with rfl | rfl | rfl <;> rcases hP₂ with rfl | rfl | rfl
      all_goals first | exact absurd rfl hne | exact hdisj _ _ (by decide)

/-- `G₁` has `5` minimal passages. -/
theorem graphG1_card_minimalPassages : Nat.card (minimalPassageSet graphG1) = 5 := by
  classical
  rw [g1_minPassages_eq]
  let f : Fin 5 → Set (Fin 9 × Fin 9) := ![
    {e | e ∈ g1P1List}, {e | e ∈ g1P2List}, {e | e ∈ g1P3List},
    {e | e ∈ g1P4List}, {e | e ∈ g1P5List}]
  have hrange : Set.range f =
      {{e | e ∈ g1P1List}, {e | e ∈ g1P2List}, {e | e ∈ g1P3List},
        {e | e ∈ g1P4List}, {e | e ∈ g1P5List}} := by
    ext S
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, f]
    tauto
  let reps : Fin 5 → Fin 9 × Fin 9 := ![(0, 1), (1, 4), (4, 6), (5, 7), (6, 8)]
  let lists : Fin 5 → List (Fin 9 × Fin 9) :=
    ![g1P1List, g1P2List, g1P3List, g1P4List, g1P5List]
  have hmem : ∀ i : Fin 5, reps i ∈ lists i := by decide
  have hnot : ∀ i j : Fin 5, i ≠ j → reps i ∉ lists j := by decide
  have hfl : ∀ i : Fin 5, f i = {e | e ∈ lists i} := by
    intro i; fin_cases i <;> rfl
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rw [hfl i, hfl j] at hij
    exact ne_set_of_mem_notMem (reps i) (hmem i) (hnot i j hne) hij
  rw [← hrange, Nat.card_coe_set_eq, ← Set.image_univ, Set.ncard_image_of_injective _ hinj,
    Set.ncard_univ, Nat.card_fin]

/-- `G₁` has `32` passages (`2⁵ = 32`). -/
theorem graphG1_card_passages : Nat.card (passageSet graphG1) = 32 := by
  rw [card_passages_eq_two_pow, graphG1_card_minimalPassages]
  norm_num

private lemma bell_five : Nat.bell 5 = 52 := by
  have hb0 : Nat.bell 0 = 1 := Nat.bell_zero
  have hb1 : Nat.bell 1 = 1 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]; simp [hb0]
  have hb2 : Nat.bell 2 = 2 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]; simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : Nat.bell 3 = 5 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]; simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : Nat.bell 4 = 15 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]; simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4]; decide

private lemma bell_eight : Nat.bell 8 = 4140 := by
  have hb0 : Nat.bell 0 = 1 := Nat.bell_zero
  have hb1 : Nat.bell 1 = 1 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]; simp [hb0]
  have hb2 : Nat.bell 2 = 2 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]; simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : Nat.bell 3 = 5 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]; simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : Nat.bell 4 = 15 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]; simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : Nat.bell 5 = 52 := bell_five
  have hb6 : Nat.bell 6 = 203 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5]; decide
  have hb7 : Nat.bell 7 = 877 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
    decide
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  decide

/-- `G₁` has `B₅ = 52` passage partitionings. -/
theorem graphG1_card_passagePartitions :
    Nat.card {Part : Set (Set (Fin 9 × Fin 9)) // IsPassagePartition graphG1 Part} = 52 := by
  rw [card_passagePartitions_eq_bell, graphG1_card_minimalPassages, bell_five]

/-- The edge list of graph `G₂` (vertices `0..14` corresponding to `a..o`). -/
def g2ArcList : List (Fin 15 × Fin 15) :=
  [(0, 1), (2, 3),
   (1, 4), (1, 5), (4, 5), (3, 5), (3, 6),
   (5, 7), (6, 7),
   (7, 8), (8, 8), (8, 10), (7, 10), (7, 9),
   (9, 2), (9, 13), (11, 2),
   (13, 12), (13, 14), (12, 11)]

/-- Concrete digraph `G₂` from Figure 3 (`15` vertices `a..o`, `20` edges). -/
def graphG2 : Digraph (Fin 15) :=
  Digraph.ofArcSet {e | e ∈ g2ArcList}

/-- Definitional unfolding of `graphG2`. -/
lemma graphG2_def : graphG2 = Digraph.ofArcSet {e | e ∈ g2ArcList} := rfl

@[simp]
theorem graphG2_adj_iff (x y : Fin 15) : graphG2.Adj x y ↔ (x, y) ∈ g2ArcList := by
  rw [graphG2_def, Digraph.ofArcSet_adj]
  rfl

/-- Decidable adjacency relation for `graphG2`. -/
local instance instDecidableAdjGraphG2 : DecidableRel graphG2.Adj :=
  fun x y ↦ decidable_of_iff ((x, y) ∈ g2ArcList) (graphG2_adj_iff x y).symm

/-- `G₂` has `20` directed edges. -/
theorem graphG2_arcCount : graphG2.arcCount = 20 := by
  rw [Digraph.arcCount_eq_card_filter]
  decide

/-- First passage `P₁ = {(a,b), (c,d)}` of `G₂`. -/
def g2P1List : List (Fin 15 × Fin 15) := [(0, 1), (2, 3)]

/-- Second passage `P₂` of `G₂`. -/
def g2P2List : List (Fin 15 × Fin 15) := [(1, 4), (1, 5), (4, 5), (3, 5), (3, 6)]

/-- Third passage `P₃` of `G₂`. -/
def g2P3List : List (Fin 15 × Fin 15) := [(5, 7), (6, 7)]

/-- Fourth passage `P₄` of `G₂`. -/
def g2P4List : List (Fin 15 × Fin 15) := [(7, 8), (8, 8), (8, 10), (7, 10), (7, 9)]

/-- Fifth passage `P₅` of `G₂`. -/
def g2P5List : List (Fin 15 × Fin 15) := [(9, 2), (9, 13), (11, 2)]

/-- Sixth passage `P₆ = {(n,m), (n,o), (m,l)}` of `G₂`. -/
def g2P6List : List (Fin 15 × Fin 15) := [(13, 12), (13, 14), (12, 11)]

/-- The 6-passage partitioning `{P₁..P₆}` of `G₂` shown in Figure 3. -/
def g2Partition : Set (Set (Fin 15 × Fin 15)) :=
  {{e | e ∈ g2P1List}, {e | e ∈ g2P2List}, {e | e ∈ g2P3List},
    {e | e ∈ g2P4List}, {e | e ∈ g2P5List}, {e | e ∈ g2P6List}}

/-- The six blocks in Figure 3 form a valid passage partitioning of `G₂`. -/
theorem isPassagePartition_g2Partition : IsPassagePartition graphG2 g2Partition := by
  have hp1 : IsPassage graphG2 {e | e ∈ g2P1List} := isPassage_of_checkPassageList (by decide)
  have hp2 : IsPassage graphG2 {e | e ∈ g2P2List} := isPassage_of_checkPassageList (by decide)
  have hp3 : IsPassage graphG2 {e | e ∈ g2P3List} := isPassage_of_checkPassageList (by decide)
  have hp4 : IsPassage graphG2 {e | e ∈ g2P4List} := isPassage_of_checkPassageList (by decide)
  have hp5 : IsPassage graphG2 {e | e ∈ g2P5List} := isPassage_of_checkPassageList (by decide)
  have hp6 : IsPassage graphG2 {e | e ∈ g2P6List} := isPassage_of_checkPassageList (by decide)
  have hdisj : ∀ L₁ L₂ : List (Fin 15 × Fin 15),
      L₁.all (· ∉ L₂) = true →
        PassageDisjoint {e : Fin 15 × Fin 15 | e ∈ L₁} {e | e ∈ L₂} := by
    intro L₁ L₂ hL
    rw [passageDisjoint_iff, Set.disjoint_left]
    intro e he₁ he₂
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hL e he₁) he₂
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    change P ∈ g2Partition at hP
    simp only [g2Partition, Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hp1, setOf_mem_list_ne_empty (a := (0, 1)) (by decide)⟩
    · exact ⟨hp2, setOf_mem_list_ne_empty (a := (1, 4)) (by decide)⟩
    · exact ⟨hp3, setOf_mem_list_ne_empty (a := (5, 7)) (by decide)⟩
    · exact ⟨hp4, setOf_mem_list_ne_empty (a := (7, 8)) (by decide)⟩
    · exact ⟨hp5, setOf_mem_list_ne_empty (a := (9, 2)) (by decide)⟩
    · exact ⟨hp6, setOf_mem_list_ne_empty (a := (13, 12)) (by decide)⟩
  · ext e
    simp only [g2Partition, Set.mem_sUnion, Digraph.mem_arcSet_iff, graphG2_adj_iff]
    constructor
    · rintro ⟨P, hP, heP⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      have hsub1 : g2P1List.all (· ∈ g2ArcList) = true := by decide
      have hsub2 : g2P2List.all (· ∈ g2ArcList) = true := by decide
      have hsub3 : g2P3List.all (· ∈ g2ArcList) = true := by decide
      have hsub4 : g2P4List.all (· ∈ g2ArcList) = true := by decide
      have hsub5 : g2P5List.all (· ∈ g2ArcList) = true := by decide
      have hsub6 : g2P6List.all (· ∈ g2ArcList) = true := by decide
      rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp hsub1 e heP)
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp hsub2 e heP)
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp hsub3 e heP)
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp hsub4 e heP)
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp hsub5 e heP)
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp hsub6 e heP)
    · intro he
      have hcov : g2ArcList.all (fun x ↦ decide (x ∈ g2P1List) || decide (x ∈ g2P2List) ||
          decide (x ∈ g2P3List) || decide (x ∈ g2P4List) || decide (x ∈ g2P5List) ||
          decide (x ∈ g2P6List)) = true := by
        decide
      have hsplit : e ∈ g2P1List ∨ e ∈ g2P2List ∨ e ∈ g2P3List ∨
          e ∈ g2P4List ∨ e ∈ g2P5List ∨ e ∈ g2P6List := by
        have h1 := List.all_eq_true.mp hcov e he
        simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h1
      rcases hsplit with h | h | h | h | h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h⟩
  · intro P₁ hP₁ P₂ hP₂ hne
    simp only [g2Partition, Set.mem_insert_iff, Set.mem_singleton_iff] at hP₁ hP₂
    rcases hP₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hP₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first | exact absurd rfl hne | exact hdisj _ _ (by decide)

/-- Minimal subpassage `P₁ₐ = {(a,b)}` of `G₂`. -/
def g2M1a : List (Fin 15 × Fin 15) := [(0, 1)]

/-- Minimal subpassage `P₁_b = {(c,d)}` of `G₂`. -/
def g2M1b : List (Fin 15 × Fin 15) := [(2, 3)]

/-- Minimal subpassage `P₆ₐ = {(m,l)}` of `G₂`. -/
def g2M6a : List (Fin 15 × Fin 15) := [(12, 11)]

/-- Minimal subpassage `P₆_b = {(n,m), (n,o)}` of `G₂`. -/
def g2M6b : List (Fin 15 × Fin 15) := [(13, 12), (13, 14)]

/-- Exact identification `pas_min(G₂) = {P₁ₐ, P₁_b, P₂, P₃, P₄, P₅, P₆ₐ, P₆_b}` of the eight
minimal passages of `G₂`. -/
theorem g2_minPassages_eq :
    minimalPassageSet graphG2 =
      {{e | e ∈ g2M1a}, {e | e ∈ g2M1b}, {e | e ∈ g2P2List}, {e | e ∈ g2P3List},
        {e | e ∈ g2P4List}, {e | e ∈ g2P5List}, {e | e ∈ g2M6a}, {e | e ∈ g2M6b}} := by
  have hm1a : IsPassage graphG2 {e | e ∈ g2M1a} := isPassage_of_checkPassageList (by decide)
  have hm1b : IsPassage graphG2 {e | e ∈ g2M1b} := isPassage_of_checkPassageList (by decide)
  have hp2 : IsPassage graphG2 {e | e ∈ g2P2List} := isPassage_of_checkPassageList (by decide)
  have hp3 : IsPassage graphG2 {e | e ∈ g2P3List} := isPassage_of_checkPassageList (by decide)
  have hp4 : IsPassage graphG2 {e | e ∈ g2P4List} := isPassage_of_checkPassageList (by decide)
  have hp5 : IsPassage graphG2 {e | e ∈ g2P5List} := isPassage_of_checkPassageList (by decide)
  have hm6a : IsPassage graphG2 {e | e ∈ g2M6a} := isPassage_of_checkPassageList (by decide)
  have hm6b : IsPassage graphG2 {e | e ∈ g2M6b} := isPassage_of_checkPassageList (by decide)
  have heq1a : minimalPassageOfEdge graphG2 (0, 1) = {e | e ∈ g2M1a} := by
    refine minimalPassageOfEdge_eq_of_list g2M1a (0, 1) (by decide) hm1a fun Q _ h01 e he ↦ ?_
    simp only [Set.mem_ofPred_eq, g2M1a, List.mem_cons, List.not_mem_nil, or_false] at he
    rwa [he]
  have heq1b : minimalPassageOfEdge graphG2 (2, 3) = {e | e ∈ g2M1b} := by
    refine minimalPassageOfEdge_eq_of_list g2M1b (2, 3) (by decide) hm1b fun Q _ h23 e he ↦ ?_
    simp only [Set.mem_ofPred_eq, g2M1b, List.mem_cons, List.not_mem_nil, or_false] at he
    rwa [he]
  have heq2 : minimalPassageOfEdge graphG2 (1, 4) = {e | e ∈ g2P2List} := by
    refine minimalPassageOfEdge_eq_of_list g2P2List (1, 4) (by decide) hp2
      fun Q hQ h14 e he ↦ ?_
    have h15 : (1, 5) ∈ Q := hQ.mem_of_fst_mem h14 ((graphG2_adj_iff 1 5).mpr (by decide))
    have h45 : (4, 5) ∈ Q := hQ.mem_of_snd_mem h15 ((graphG2_adj_iff 4 5).mpr (by decide))
    have h35 : (3, 5) ∈ Q := hQ.mem_of_snd_mem h15 ((graphG2_adj_iff 3 5).mpr (by decide))
    have h36 : (3, 6) ∈ Q := hQ.mem_of_fst_mem h35 ((graphG2_adj_iff 3 6).mpr (by decide))
    simp only [Set.mem_ofPred_eq, g2P2List, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption
  have heq3 : minimalPassageOfEdge graphG2 (5, 7) = {e | e ∈ g2P3List} := by
    refine minimalPassageOfEdge_eq_of_list g2P3List (5, 7) (by decide) hp3
      fun Q hQ h57 e he ↦ ?_
    have h67 : (6, 7) ∈ Q := hQ.mem_of_snd_mem h57 ((graphG2_adj_iff 6 7).mpr (by decide))
    simp only [Set.mem_ofPred_eq, g2P3List, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> assumption
  have heq4 : minimalPassageOfEdge graphG2 (7, 8) = {e | e ∈ g2P4List} := by
    refine minimalPassageOfEdge_eq_of_list g2P4List (7, 8) (by decide) hp4
      fun Q hQ h78 e he ↦ ?_
    have h88 : (8, 8) ∈ Q := hQ.mem_of_snd_mem h78 ((graphG2_adj_iff 8 8).mpr (by decide))
    have h810 : (8, 10) ∈ Q := hQ.mem_of_fst_mem h88 ((graphG2_adj_iff 8 10).mpr (by decide))
    have h710 : (7, 10) ∈ Q := hQ.mem_of_snd_mem h810 ((graphG2_adj_iff 7 10).mpr (by decide))
    have h79 : (7, 9) ∈ Q := hQ.mem_of_fst_mem h78 ((graphG2_adj_iff 7 9).mpr (by decide))
    simp only [Set.mem_ofPred_eq, g2P4List, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption
  have heq5 : minimalPassageOfEdge graphG2 (9, 2) = {e | e ∈ g2P5List} := by
    refine minimalPassageOfEdge_eq_of_list g2P5List (9, 2) (by decide) hp5
      fun Q hQ h92 e he ↦ ?_
    have h913 : (9, 13) ∈ Q := hQ.mem_of_fst_mem h92 ((graphG2_adj_iff 9 13).mpr (by decide))
    have h112 : (11, 2) ∈ Q := hQ.mem_of_snd_mem h92 ((graphG2_adj_iff 11 2).mpr (by decide))
    simp only [Set.mem_ofPred_eq, g2P5List, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have heq6a : minimalPassageOfEdge graphG2 (12, 11) = {e | e ∈ g2M6a} := by
    refine minimalPassageOfEdge_eq_of_list g2M6a (12, 11) (by decide) hm6a
      fun Q _ h1211 e he ↦ ?_
    simp only [Set.mem_ofPred_eq, g2M6a, List.mem_cons, List.not_mem_nil, or_false] at he
    rwa [he]
  have heq6b : minimalPassageOfEdge graphG2 (13, 12) = {e | e ∈ g2M6b} := by
    refine minimalPassageOfEdge_eq_of_list g2M6b (13, 12) (by decide) hm6b
      fun Q hQ h e he ↦ ?_
    have h1314 : (13, 14) ∈ Q := hQ.mem_of_fst_mem h ((graphG2_adj_iff 13 14).mpr (by decide))
    simp only [Set.mem_ofPred_eq, g2M6b, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> assumption
  ext P
  simp only [mem_minimalPassageSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    obtain ⟨e, heP⟩ := hP.2.1
    have heD : e ∈ graphG2.arcSet := hP.1.subset_arcSet heP
    have hPeq := hP.eq_minimalPassageOfEdge heP
    have hL : e ∈ g2ArcList := (graphG2_adj_iff _ _).mp heD
    have hcov : g2ArcList.all (fun x ↦ decide (x ∈ g2M1a) || decide (x ∈ g2M1b) ||
        decide (x ∈ g2P2List) || decide (x ∈ g2P3List) || decide (x ∈ g2P4List) ||
        decide (x ∈ g2P5List) || decide (x ∈ g2M6a) || decide (x ∈ g2M6b)) = true := by
      decide
    have hmem_or : e ∈ g2M1a ∨ e ∈ g2M1b ∨ e ∈ g2P2List ∨ e ∈ g2P3List ∨
        e ∈ g2P4List ∨ e ∈ g2P5List ∨ e ∈ g2M6a ∨ e ∈ g2M6b := by
      have h1 := List.all_eq_true.mp hcov e hL
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h1
    have huniq := fun {e₀ : Fin 15 × Fin 15} (he₀ : e₀ ∈ graphG2.arcSet)
        (hin : e ∈ minimalPassageOfEdge graphG2 e₀) ↦
      (existsUnique_minimalPassage_mem heD).unique
        ⟨isMinimalPassage_minimalPassageOfEdge heD, mem_minimalPassageOfEdge_self graphG2 e⟩
        ⟨isMinimalPassage_minimalPassageOfEdge he₀, hin⟩
    have hcase : minimalPassageOfEdge graphG2 e ∈
        ({{e | e ∈ g2M1a}, {e | e ∈ g2M1b}, {e | e ∈ g2P2List}, {e | e ∈ g2P3List},
          {e | e ∈ g2P4List}, {e | e ∈ g2P5List}, {e | e ∈ g2M6a}, {e | e ∈ g2M6b}} :
          Set (Set (Fin 15 × Fin 15))) := by
      rcases hmem_or with h | h | h | h | h | h | h | h
      · have hin : e ∈ minimalPassageOfEdge graphG2 (0, 1) := by rw [heq1a]; exact h
        have h1 := huniq ((graphG2_adj_iff 0 1).mpr (by decide)) hin
        rw [h1, heq1a]; simp
      · have hin : e ∈ minimalPassageOfEdge graphG2 (2, 3) := by rw [heq1b]; exact h
        have h1 := huniq ((graphG2_adj_iff 2 3).mpr (by decide)) hin
        rw [h1, heq1b]; simp
      · have hin : e ∈ minimalPassageOfEdge graphG2 (1, 4) := by rw [heq2]; exact h
        have h1 := huniq ((graphG2_adj_iff 1 4).mpr (by decide)) hin
        rw [h1, heq2]; simp
      · have hin : e ∈ minimalPassageOfEdge graphG2 (5, 7) := by rw [heq3]; exact h
        have h1 := huniq ((graphG2_adj_iff 5 7).mpr (by decide)) hin
        rw [h1, heq3]; simp
      · have hin : e ∈ minimalPassageOfEdge graphG2 (7, 8) := by rw [heq4]; exact h
        have h1 := huniq ((graphG2_adj_iff 7 8).mpr (by decide)) hin
        rw [h1, heq4]; simp
      · have hin : e ∈ minimalPassageOfEdge graphG2 (9, 2) := by rw [heq5]; exact h
        have h1 := huniq ((graphG2_adj_iff 9 2).mpr (by decide)) hin
        rw [h1, heq5]; simp
      · have hin : e ∈ minimalPassageOfEdge graphG2 (12, 11) := by rw [heq6a]; exact h
        have h1 := huniq ((graphG2_adj_iff 12 11).mpr (by decide)) hin
        rw [h1, heq6a]; simp
      · have hin : e ∈ minimalPassageOfEdge graphG2 (13, 12) := by rw [heq6b]; exact h
        have h1 := huniq ((graphG2_adj_iff 13 12).mpr (by decide)) hin
        rw [h1, heq6b]; simp
    rwa [hPeq]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [← heq1a]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG2_adj_iff 0 1).mpr (by decide))
    · rw [← heq1b]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG2_adj_iff 2 3).mpr (by decide))
    · rw [← heq2]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG2_adj_iff 1 4).mpr (by decide))
    · rw [← heq3]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG2_adj_iff 5 7).mpr (by decide))
    · rw [← heq4]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG2_adj_iff 7 8).mpr (by decide))
    · rw [← heq5]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG2_adj_iff 9 2).mpr (by decide))
    · rw [← heq6a]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG2_adj_iff 12 11).mpr (by decide))
    · rw [← heq6b]
      exact isMinimalPassage_minimalPassageOfEdge ((graphG2_adj_iff 13 12).mpr (by decide))

/-- `G₂` has `8` minimal passages. -/
theorem graphG2_card_minimalPassages : Nat.card (minimalPassageSet graphG2) = 8 := by
  classical
  rw [g2_minPassages_eq]
  let f : Fin 8 → Set (Fin 15 × Fin 15) := ![
    {e | e ∈ g2M1a}, {e | e ∈ g2M1b}, {e | e ∈ g2P2List}, {e | e ∈ g2P3List},
    {e | e ∈ g2P4List}, {e | e ∈ g2P5List}, {e | e ∈ g2M6a}, {e | e ∈ g2M6b}]
  have hrange : Set.range f =
      {{e | e ∈ g2M1a}, {e | e ∈ g2M1b}, {e | e ∈ g2P2List}, {e | e ∈ g2P3List},
        {e | e ∈ g2P4List}, {e | e ∈ g2P5List}, {e | e ∈ g2M6a}, {e | e ∈ g2M6b}} := by
    ext S
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, f]
    tauto
  let reps : Fin 8 → Fin 15 × Fin 15 :=
    ![(0, 1), (2, 3), (1, 4), (5, 7), (7, 8), (9, 2), (12, 11), (13, 12)]
  let lists : Fin 8 → List (Fin 15 × Fin 15) :=
    ![g2M1a, g2M1b, g2P2List, g2P3List, g2P4List, g2P5List, g2M6a, g2M6b]
  have hmem : ∀ i : Fin 8, reps i ∈ lists i := by decide
  have hnot : ∀ i j : Fin 8, i ≠ j → reps i ∉ lists j := by decide
  have hfl : ∀ i : Fin 8, f i = {e | e ∈ lists i} := by
    intro i; fin_cases i <;> rfl
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rw [hfl i, hfl j] at hij
    exact ne_set_of_mem_notMem (reps i) (hmem i) (hnot i j hne) hij
  rw [← hrange, Nat.card_coe_set_eq, ← Set.image_univ, Set.ncard_image_of_injective _ hinj,
    Set.ncard_univ, Nat.card_fin]

/-- `G₂` has `256` passages (`2⁸ = 256`). -/
theorem graphG2_card_passages : Nat.card (passageSet graphG2) = 256 := by
  rw [card_passages_eq_two_pow, graphG2_card_minimalPassages]
  norm_num

/-- `G₂` has `4140` passage partitionings (`B₈ = 4140`). -/
theorem graphG2_card_passagePartitions :
    Nat.card {Part : Set (Set (Fin 15 × Fin 15)) // IsPassagePartition graphG2 Part} = 4140 := by
  rw [card_passagePartitions_eq_bell, graphG2_card_minimalPassages, bell_eight]

/-- Complete five-way vertex classification of `G₂` under `g2Partition`: `V_iso = ∅`,
`V_in = {a}`, `V_out = {k, o}`, `V_loc = {e, i, m}`, and
`V_con = {b, c, d, f, g, h, j, l, n}`. -/
theorem graphG2_vertex_classification :
    partitionIsoVerts graphG2 g2Partition = ∅ ∧
    partitionInVerts graphG2 g2Partition = {0} ∧
    partitionOutVerts graphG2 g2Partition = {10, 14} ∧
    partitionLocalVerts g2Partition = {4, 8, 12} ∧
    partitionConnectingVerts g2Partition = {1, 2, 3, 5, 6, 7, 9, 11, 13} := by
  have hiso : partitionIsoVerts graphG2 g2Partition = ∅ := by
    ext v
    simp only [mem_partitionIsoVerts_iff, mem_passageInit_iff, mem_passageTerm_iff,
      Digraph.mem_arcSet_iff, graphG2_adj_iff, Set.mem_empty_iff_false, iff_false]
    rw [exists_fst_mem_list_iff, exists_snd_mem_list_iff]
    have hall := forall_fin_iff_all
      (fun u : Fin 15 ↦ !(g2ArcList.any fun p ↦ p.1 == u) && !(g2ArcList.any fun p ↦ p.2 == u))
      (fun _ ↦ false) (by decide) v
    simpa only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Bool.false_eq_true,
      iff_false] using hall
  have hin : partitionInVerts graphG2 g2Partition = {0} := by
    ext v
    simp only [mem_partitionInVerts_iff, mem_passageInit_iff, mem_passageTerm_iff,
      Digraph.mem_arcSet_iff, graphG2_adj_iff, Set.mem_singleton_iff]
    rw [exists_fst_mem_list_iff, exists_snd_mem_list_iff]
    have hall := forall_fin_iff_all
      (fun u : Fin 15 ↦ g2ArcList.any (fun p ↦ p.1 == u) && !(g2ArcList.any fun p ↦ p.2 == u))
      (fun u : Fin 15 ↦ u == 0) (by decide) v
    simpa only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq] using hall
  have hout : partitionOutVerts graphG2 g2Partition = {10, 14} := by
    ext v
    simp only [mem_partitionOutVerts_iff, mem_passageInit_iff, mem_passageTerm_iff,
      Digraph.mem_arcSet_iff, graphG2_adj_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [exists_fst_mem_list_iff, exists_snd_mem_list_iff]
    have hall := forall_fin_iff_all
      (fun u : Fin 15 ↦ g2ArcList.any (fun p ↦ p.2 == u) && !(g2ArcList.any fun p ↦ p.1 == u))
      (fun u : Fin 15 ↦ u == 10 || u == 14) (by decide) v
    simpa only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Bool.or_eq_true,
      beq_iff_eq] using hall
  have hloc : partitionLocalVerts g2Partition = {4, 8, 12} := by
    ext v
    simp only [mem_partitionLocalVerts_iff, g2Partition, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, mem_passageInit_iff,
      mem_passageTerm_iff, Set.mem_ofPred_eq]
    simp only [exists_fst_mem_list_iff, exists_snd_mem_list_iff]
    have hall := forall_fin_iff_all
      (fun u : Fin 15 ↦
        (g2P1List.any (fun p ↦ p.1 == u) && g2P1List.any (fun p ↦ p.2 == u)) ||
        (g2P2List.any (fun p ↦ p.1 == u) && g2P2List.any (fun p ↦ p.2 == u)) ||
        (g2P3List.any (fun p ↦ p.1 == u) && g2P3List.any (fun p ↦ p.2 == u)) ||
        (g2P4List.any (fun p ↦ p.1 == u) && g2P4List.any (fun p ↦ p.2 == u)) ||
        (g2P5List.any (fun p ↦ p.1 == u) && g2P5List.any (fun p ↦ p.2 == u)) ||
        (g2P6List.any (fun p ↦ p.1 == u) && g2P6List.any (fun p ↦ p.2 == u)))
      (fun u : Fin 15 ↦ u == 4 || u == 8 || u == 12) (by decide) v
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using hall
  refine ⟨hiso, hin, hout, hloc, ?_⟩
  have hcov := partitionVertClasses_iUnion_eq isPassagePartition_g2Partition
  have hdisj := partitionVertClasses_pairwiseDisjoint isPassagePartition_g2Partition
  rw [hiso, hin, hout, hloc] at hcov hdisj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hdisj
  obtain ⟨_, ⟨_, hd_in_con, _⟩, ⟨hd_out_con, _⟩, hd_con_loc, _⟩ := hdisj
  have hd_in_con' := Set.disjoint_left.mp hd_in_con
  have hd_out_con' := Set.disjoint_left.mp hd_out_con
  have hd_con_loc' := Set.disjoint_left.mp hd_con_loc
  have hcon_ne : ∀ x : Fin 15, x = 0 ∨ x = 10 ∨ x = 14 ∨ x = 4 ∨ x = 8 ∨ x = 12 →
      x ∉ partitionConnectingVerts g2Partition := by
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl) h
    · exact @hd_in_con' _ (Set.mem_singleton _) h
    · exact @hd_out_con' _ (Or.inl rfl) h
    · exact @hd_out_con' _ (Or.inr rfl) h
    · exact @hd_con_loc' _ h (Or.inl rfl)
    · exact @hd_con_loc' _ h (Or.inr (Or.inl rfl))
    · exact @hd_con_loc' _ h (Or.inr (Or.inr rfl))
  ext v
  have hv_univ : v ∈ (Set.univ : Set (Fin 15)) := trivial
  rw [← hcov] at hv_univ
  simp only [Set.mem_union, Set.mem_empty_iff_false, Set.mem_singleton_iff, Set.mem_insert_iff,
    false_or] at hv_univ ⊢
  fin_cases v
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      true_or, or_true, false_or, or_false, or_self] at hv_univ ⊢
    first
    | exact ⟨fun h ↦ absurd h (hcon_ne _ (by decide)), False.elim⟩
    | exact ⟨fun _ ↦ trivial, fun _ ↦ hv_univ⟩

/-- First block `P₁` of `g2Partition` as a vertex of `passageGraph g2Partition`. -/
def g2Block1 : {P : Set (Fin 15 × Fin 15) // P ∈ g2Partition} :=
  ⟨{e | e ∈ g2P1List}, by simp [g2Partition]⟩

/-- Second block `P₂` of `g2Partition` as a vertex of `passageGraph g2Partition`. -/
def g2Block2 : {P : Set (Fin 15 × Fin 15) // P ∈ g2Partition} :=
  ⟨{e | e ∈ g2P2List}, by simp [g2Partition]⟩

/-- Third block `P₃` of `g2Partition` as a vertex of `passageGraph g2Partition`. -/
def g2Block3 : {P : Set (Fin 15 × Fin 15) // P ∈ g2Partition} :=
  ⟨{e | e ∈ g2P3List}, by simp [g2Partition]⟩

/-- Fourth block `P₄` of `g2Partition` as a vertex of `passageGraph g2Partition`. -/
def g2Block4 : {P : Set (Fin 15 × Fin 15) // P ∈ g2Partition} :=
  ⟨{e | e ∈ g2P4List}, by simp [g2Partition]⟩

/-- Fifth block `P₅` of `g2Partition` as a vertex of `passageGraph g2Partition`. -/
def g2Block5 : {P : Set (Fin 15 × Fin 15) // P ∈ g2Partition} :=
  ⟨{e | e ∈ g2P5List}, by simp [g2Partition]⟩

/-- Sixth block `P₆` of `g2Partition` as a vertex of `passageGraph g2Partition`. -/
def g2Block6 : {P : Set (Fin 15 × Fin 15) // P ∈ g2Partition} :=
  ⟨{e | e ∈ g2P6List}, by simp [g2Partition]⟩

private def g2BlockLists : Fin 6 → List (Fin 15 × Fin 15) :=
  ![g2P1List, g2P2List, g2P3List, g2P4List, g2P5List, g2P6List]

private def g2Blocks : Fin 6 → {P : Set (Fin 15 × Fin 15) // P ∈ g2Partition} :=
  ![g2Block1, g2Block2, g2Block3, g2Block4, g2Block5, g2Block6]

private lemma g2Blocks_val (i : Fin 6) : (g2Blocks i).1 = {e | e ∈ g2BlockLists i} := by
  fin_cases i <;> rfl

private lemma g2Blocks_injective : Function.Injective g2Blocks := by
  let reps : Fin 6 → Fin 15 × Fin 15 := ![(0, 1), (1, 4), (5, 7), (7, 8), (9, 2), (13, 12)]
  have hmem : ∀ i : Fin 6, reps i ∈ g2BlockLists i := by decide
  have hnot : ∀ i j : Fin 6, i ≠ j → reps i ∉ g2BlockLists j := by decide
  intro i j hij
  by_contra hne
  have hval := congrArg Subtype.val hij
  rw [g2Blocks_val i, g2Blocks_val j] at hval
  exact ne_set_of_mem_notMem (reps i) (hmem i) (hnot i j hne) hval

private lemma exists_g2Blocks (X : {P : Set (Fin 15 × Fin 15) // P ∈ g2Partition}) :
    ∃ i : Fin 6, X = g2Blocks i := by
  rcases X with ⟨X, hX⟩
  simp only [g2Partition, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- Exact characterization of adjacency in `passageGraph g2Partition`: an ordered pair of blocks
`(X, Y)` is an edge of the passage graph of `G₂` if and only if it is one of the `10` directed
edges shown in Figure 4 (and none of the remaining `26` pairs). -/
theorem graphG2_passageGraph_adj_iff
    (X Y : {P : Set (Fin 15 × Fin 15) // P ∈ g2Partition}) :
    (passageGraph g2Partition).Adj X Y ↔
      (X = g2Block1 ∧ Y = g2Block2) ∨
      (X = g2Block2 ∧ Y = g2Block2) ∨
      (X = g2Block2 ∧ Y = g2Block3) ∨
      (X = g2Block3 ∧ Y = g2Block4) ∨
      (X = g2Block4 ∧ Y = g2Block4) ∨
      (X = g2Block4 ∧ Y = g2Block5) ∨
      (X = g2Block5 ∧ Y = g2Block1) ∨
      (X = g2Block5 ∧ Y = g2Block6) ∨
      (X = g2Block6 ∧ Y = g2Block5) ∨
      (X = g2Block6 ∧ Y = g2Block6) := by
  obtain ⟨i, rfl⟩ := exists_g2Blocks X
  obtain ⟨j, rfl⟩ := exists_g2Blocks Y
  change PassageConnected (g2Blocks i).1 (g2Blocks j).1 ↔
    (g2Blocks i = g2Blocks 0 ∧ g2Blocks j = g2Blocks 1) ∨
    (g2Blocks i = g2Blocks 1 ∧ g2Blocks j = g2Blocks 1) ∨
    (g2Blocks i = g2Blocks 1 ∧ g2Blocks j = g2Blocks 2) ∨
    (g2Blocks i = g2Blocks 2 ∧ g2Blocks j = g2Blocks 3) ∨
    (g2Blocks i = g2Blocks 3 ∧ g2Blocks j = g2Blocks 3) ∨
    (g2Blocks i = g2Blocks 3 ∧ g2Blocks j = g2Blocks 4) ∨
    (g2Blocks i = g2Blocks 4 ∧ g2Blocks j = g2Blocks 0) ∨
    (g2Blocks i = g2Blocks 4 ∧ g2Blocks j = g2Blocks 5) ∨
    (g2Blocks i = g2Blocks 5 ∧ g2Blocks j = g2Blocks 4) ∨
    (g2Blocks i = g2Blocks 5 ∧ g2Blocks j = g2Blocks 5)
  rw [g2Blocks_val i, g2Blocks_val j]
  simp only [g2Blocks_injective.eq_iff, passageConnected_iff,
    mem_passageTerm_iff, mem_passageInit_iff, Set.mem_ofPred_eq, exists_snd_mem_list_iff,
    exists_fst_mem_list_iff]
  have hall : (List.finRange 6).all (fun a ↦ (List.finRange 6).all (fun b ↦
      ((List.finRange 15).any fun v ↦
        (g2BlockLists a).any (fun p ↦ p.2 == v) && (g2BlockLists b).any (fun p ↦ p.1 == v)) ==
      ((a == 0 && b == 1) || (a == 1 && b == 1) || (a == 1 && b == 2) ||
       (a == 2 && b == 3) || (a == 3 && b == 3) || (a == 3 && b == 4) ||
       (a == 4 && b == 0) || (a == 4 && b == 5) || (a == 5 && b == 4) ||
       (a == 5 && b == 5)))) = true := by
    decide
  have h1 := List.all_eq_true.mp hall i (List.mem_finRange i)
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 j (List.mem_finRange j))
  have hiff : ((List.finRange 15).any fun v ↦
      (g2BlockLists i).any (fun p ↦ p.2 == v) && (g2BlockLists j).any (fun p ↦ p.1 == v)) = true ↔
      ((i == 0 && j == 1) || (i == 1 && j == 1) || (i == 1 && j == 2) ||
       (i == 2 && j == 3) || (i == 3 && j == 3) || (i == 3 && j == 4) ||
       (i == 4 && j == 0) || (i == 4 && j == 5) || (i == 5 && j == 4) ||
       (i == 5 && j == 5)) = true := by
    rw [h2]
  simpa only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, or_assoc] using hiff

/-- Explicit list of all `10` directed edges of `passageGraph g2Partition` (including self-loops
at `P₂`, `P₄`, `P₆` via local vertices `e, i, m`). -/
theorem graphG2_passageGraph_edges :
    (passageGraph g2Partition).Adj g2Block1 g2Block2 ∧
    (passageGraph g2Partition).Adj g2Block2 g2Block2 ∧
    (passageGraph g2Partition).Adj g2Block2 g2Block3 ∧
    (passageGraph g2Partition).Adj g2Block3 g2Block4 ∧
    (passageGraph g2Partition).Adj g2Block4 g2Block4 ∧
    (passageGraph g2Partition).Adj g2Block4 g2Block5 ∧
    (passageGraph g2Partition).Adj g2Block5 g2Block1 ∧
    (passageGraph g2Partition).Adj g2Block5 g2Block6 ∧
    (passageGraph g2Partition).Adj g2Block6 g2Block5 ∧
    (passageGraph g2Partition).Adj g2Block6 g2Block6 := by
  simp only [graphG2_passageGraph_adj_iff]
  tauto

end ConcreteExamples

end Papers.arxiv_1304_1000
