module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingqing Zhai, Huiqiu Lin, Shicai Gong, "Spectral conditions for the existence of specified paths
and cycles in graphs", arXiv:1309.6700 (v1, 2013-09-25), https://arxiv.org/abs/1309.6700.
Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1309_6700.BipartiteLemmas

/-!
# Neighborhood-Layer Edge Bound (Lemma 1.2) for `arXiv:1309.6700`

This module formalizes Lemma 1.2 (`main.tex:181-189`) of Zhai--Lin--Gong (`arXiv:1309.6700v1`),
together with the near-complete bipartite extremal graph `almostCompleteBipartiteGraph` and its
bipartiteness and edge-count API (all under `namespace Papers.arxiv_1309_6700`):

1. **Extremal near-complete bipartite graph**:
   `almostCompleteBipartiteGraph`, `almostCompleteBipartiteGraph_def`,
   `almostCompleteBipartiteGraph_adj_inl_inr`, `almostCompleteBipartiteGraph_adj_inr_inl`,
   `almostCompleteBipartiteGraph_adj_inl_inl`, `almostCompleteBipartiteGraph_adj_inr_inr`,
   `isBipartite_almostCompleteBipartiteGraph`, `card_edgeFinset_almostCompleteBipartiteGraph`.
2. **Lemma 1.2 (`main.tex:181-189`)**:
   `IsBipartite.crossEdgeCount_neighbor_sphere_two_le` and
   `IsBipartite.crossEdgeCount_neighbor_sphere_two_eq_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1309.6700v1`), Section 1 and Section 2 (Lemma 1.2, lines
181--189 and 275--307).

## Formalization Notes

In Lemma 1.2 (`main.tex:181-189`), the bound
`e(N(u), N^2(u)) ≤ (k - 1)|N(u)| + k|N^2(u)| - k(k - 1)` requires `k ≤ |N(u)|` and
`k - 1 ≤ |N^2(u)|` (for example, `P_3` at `k = 3` has `|N(u)| = 1, |N^2(u)| = 1` and
`e(N(u), N^2(u)) = 1 > 0`), and the equality characterization additionally requires `2 ≤ k` (at
`k = 1`, the 6-vertex diameter-3 tree obtained from `u` with neighbors `x₁, x₂, x₃` and
`y₁, y₂` adjacent to `x₁` attains equality `2 = |N^2(u)|` without `G[N(u) ∪ N^2(u)]` matching
either `(i)` or `(ii)`).
-/

public section

namespace Papers.arxiv_1309_6700

open SimpleGraph Finset

/-! ### 1. Almost-Complete Bipartite Graph `almostCompleteBipartiteGraph` -/

section AlmostCompleteBipartite

/-- The bipartite graph on `Fin (k + 1) ⊕ Fin m` obtained from `K_{k, m}` (`{i : i < k}` on the
left, `Fin m` on the right) and one additional left vertex `⟨k, _⟩` adjacent to the first `k - 1`
right vertices `{j : j < k - 1}`. -/
@[expose, nolint defsWithUnderscore]
def almostCompleteBipartiteGraph (k m : ℕ) : SimpleGraph (Fin (k + 1) ⊕ Fin m) where
  Adj x y := match x, y with
    | .inl a, .inr b => a.val < k ∨ b.val < k - 1
    | .inr b, .inl a => a.val < k ∨ b.val < k - 1
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

/-- Definitional adjacency characterization of `almostCompleteBipartiteGraph`. -/
theorem almostCompleteBipartiteGraph_def (k m : ℕ) (x y : Fin (k + 1) ⊕ Fin m) :
    (almostCompleteBipartiteGraph k m).Adj x y ↔ match x, y with
      | .inl a, .inr b => a.val < k ∨ b.val < k - 1
      | .inr b, .inl a => a.val < k ∨ b.val < k - 1
      | _, _ => False := Iff.rfl

@[simp]
theorem almostCompleteBipartiteGraph_adj_inl_inr (k m : ℕ) (a : Fin (k + 1)) (b : Fin m) :
    (almostCompleteBipartiteGraph k m).Adj (.inl a) (.inr b) ↔ a.val < k ∨ b.val < k - 1 :=
  Iff.rfl

@[simp]
theorem almostCompleteBipartiteGraph_adj_inr_inl (k m : ℕ) (b : Fin m) (a : Fin (k + 1)) :
    (almostCompleteBipartiteGraph k m).Adj (.inr b) (.inl a) ↔ a.val < k ∨ b.val < k - 1 :=
  Iff.rfl

@[simp]
theorem almostCompleteBipartiteGraph_adj_inl_inl (k m : ℕ) (a a' : Fin (k + 1)) :
    ¬ (almostCompleteBipartiteGraph k m).Adj (.inl a) (.inl a') := by
  simp [almostCompleteBipartiteGraph_def]

@[simp]
theorem almostCompleteBipartiteGraph_adj_inr_inr (k m : ℕ) (b b' : Fin m) :
    ¬ (almostCompleteBipartiteGraph k m).Adj (.inr b) (.inr b') := by
  simp [almostCompleteBipartiteGraph_def]

/-- `almostCompleteBipartiteGraph k m` is bipartite. -/
theorem isBipartite_almostCompleteBipartiteGraph (k m : ℕ) :
    (almostCompleteBipartiteGraph k m).IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))) ?_⟩
  rintro (a | b) (a' | b') h <;> simp at h ⊢

private lemma isBipartiteWith_almostCompleteBipartiteGraph (k m : ℕ) :
    (almostCompleteBipartiteGraph k m).IsBipartiteWith
      ((Finset.univ.image Sum.inl : Finset (Fin (k + 1) ⊕ Fin m)) : Set (Fin (k + 1) ⊕ Fin m))
      ((Finset.univ.image Sum.inr : Finset (Fin (k + 1) ⊕ Fin m)) : Set (Fin (k + 1) ⊕ Fin m)) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun x y hxy ↦ ?_⟩
  · rintro x hx hy; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, hb⟩ := hy; cases hb
  · rcases x with a | b <;> rcases y with a' | b' <;> simp at hxy
    · exact Or.inl ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · exact Or.inr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The number of edges of `almostCompleteBipartiteGraph k m` when `k - 1 ≤ m` is
`k * m + (k - 1)`. -/
theorem card_edgeFinset_almostCompleteBipartiteGraph (k m : ℕ)
    [DecidableRel (almostCompleteBipartiteGraph k m).Adj] (hm : k - 1 ≤ m) :
    (almostCompleteBipartiteGraph k m).edgeFinset.card = k * m + (k - 1) := by
  classical
  let G := almostCompleteBipartiteGraph k m
  have hbip := isBipartiteWith_almostCompleteBipartiteGraph k m
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip,
    Finset.sum_image (g := Sum.inl) fun _ _ _ _ h ↦ Sum.inl.inj h,
    Fin.sum_univ_castSucc]
  have hcast : ∀ a : Fin k, G.degree (.inl a.castSucc) = m := fun a ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (.inl a.castSucc) = Finset.univ.image Sum.inr := by
      ext y; cases y with
      | inl a' => simp [G]
      | inr b => simp [G, a.isLt]
    rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_fin]
  have hlast : G.degree (.inl (Fin.last k)) = k - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (.inl (Fin.last k)) =
        (Finset.univ.filter fun b : Fin m ↦ b.val < k - 1).image Sum.inr := by
      ext y; cases y with
      | inl a' => simp [G]
      | inr b => simp [G, Fin.val_last]
    rw [hset, Finset.card_image_of_injective _ Sum.inr_injective]
    rw [show (Finset.univ.filter fun b : Fin m ↦ b.val < k - 1).card =
        (Finset.univ : Finset (Fin (k - 1))).card from
      Finset.card_bij (fun b hb ↦ ⟨b.val, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩]
    simp
  rw [Finset.sum_congr rfl fun a _ ↦ hcast a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, hlast]

end AlmostCompleteBipartite

/-! ### 2. Structural Characterization & Proof of Lemma 1.2 (`main.tex:181-189`) -/

section LemmaOneTwo

private lemma build_almostCompleteBipartite_iso {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {X Y : Finset W}
    (hXY : H.IsBipartiteWith (X : Set W) (Y : Set W)) (hcov : ∀ w : W, w ∈ X ∨ w ∈ Y)
    {k : ℕ} (hk : 1 ≤ k) (hX : X.card = k + 1) (hm : k - 1 ≤ Y.card)
    {v : W} (hvX : v ∈ X) (hdv : H.degree v = k - 1)
    (hall : ∀ x ∈ X.erase v, ∀ y ∈ Y, H.Adj x y) :
    Nonempty (H ≃g almostCompleteBipartiteGraph k Y.card) := by
  classical
  let X1 := X.erase v
  have hX1 : X1.card = k := by rw [Finset.card_erase_of_mem hvX, hX]; omega
  let eX1 : X1 ≃ Fin k := Fintype.equivFinOfCardEq ((Fintype.card_coe X1).trans hX1)
  let eX : X ≃ Fin (k + 1) :=
    { toFun := fun x ↦ if hx : x.1 = v then Fin.last k
        else (eX1 ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).castSucc
      invFun := fun i ↦ if hi : i.val < k then
        ⟨(eX1.symm ⟨i.val, hi⟩).1, (Finset.mem_erase.mp (eX1.symm ⟨i.val, hi⟩).2).2⟩
        else ⟨v, hvX⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        by_cases hxv : x = v
        · subst hxv; simp [Fin.val_last]
        · have hi : ((eX1 ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩).castSucc).val < k :=
            (eX1 ⟨x, _⟩).isLt
          simp [hxv]
      right_inv := fun i ↦ by
        by_cases hi : i.val < k
        · have hne : (eX1.symm ⟨i.val, hi⟩).1 ≠ v :=
            (Finset.mem_erase.mp (eX1.symm ⟨i.val, hi⟩).2).1
          simp [hi, hne]
        · have hil : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
          subst hil; simp }
  let Y1 := H.neighborFinset v
  have hY1_sub : Y1 ⊆ Y := fun y hy ↦ by
    rw [mem_neighborFinset] at hy; exact hXY.mem_of_mem_adj hvX hy
  have hY1_card : Y1.card = k - 1 := by rw [card_neighborFinset_eq_degree, hdv]
  let Y2 := Y \ Y1
  have hY2_card : Y2.card = Y.card - (k - 1) := by
    rw [Finset.card_sdiff_of_subset hY1_sub, hY1_card]
  let eY1 : Y1 ≃ Fin (k - 1) := Fintype.equivFinOfCardEq ((Fintype.card_coe Y1).trans hY1_card)
  let eY2 : Y2 ≃ Fin (Y.card - (k - 1)) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe Y2).trans hY2_card)
  let eY : Y ≃ Fin Y.card :=
    { toFun := fun y ↦ if hy1 : y.1 ∈ Y1 then ⟨(eY1 ⟨y.1, hy1⟩).val, by omega⟩
        else ⟨(k - 1) + (eY2 ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy1⟩⟩).val, by
          have hlt := (eY2 ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy1⟩⟩).isLt; omega⟩
      invFun := fun j ↦ if hj : j.val < k - 1 then
        ⟨(eY1.symm ⟨j.val, hj⟩).1, hY1_sub (eY1.symm ⟨j.val, hj⟩).2⟩
        else ⟨(eY2.symm ⟨j.val - (k - 1), by omega⟩).1,
          (Finset.mem_sdiff.mp (eY2.symm ⟨j.val - (k - 1), by omega⟩).2).1⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        by_cases hy1 : y ∈ Y1
        · have hj : (eY1 ⟨y, hy1⟩).val < k - 1 := (eY1 ⟨y, hy1⟩).isLt
          simp [hy1, hj]
        · have hj : ¬ ((k - 1) + (eY2 ⟨y, Finset.mem_sdiff.mpr ⟨hy, hy1⟩⟩).val < k - 1) := by
            omega
          simp only [hy1, ↓reduceDIte, hj]
          ext; dsimp only
          have hsub : (k - 1 + (eY2 ⟨y, Finset.mem_sdiff.mpr ⟨hy, hy1⟩⟩).val) - (k - 1) =
              (eY2 ⟨y, Finset.mem_sdiff.mpr ⟨hy, hy1⟩⟩).val := by omega
          simp [hsub]
      right_inv := fun j ↦ by
        by_cases hj : j.val < k - 1
        · have hm : (eY1.symm ⟨j.val, hj⟩).1 ∈ Y1 := (eY1.symm ⟨j.val, hj⟩).2
          simp [hj, hm]
        · have hm : (eY2.symm ⟨j.val - (k - 1), by omega⟩).1 ∉ Y1 :=
            (Finset.mem_sdiff.mp (eY2.symm ⟨j.val - (k - 1), by omega⟩).2).2
          simp only [hj, ↓reduceDIte, hm]
          ext; dsimp only
          have : (eY2 ⟨(eY2.symm ⟨j.val - (k - 1), by omega⟩).1,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp
                (eY2.symm ⟨j.val - (k - 1), by omega⟩).2).1, hm⟩⟩).val = j.val - (k - 1) := by
            have hval := congrArg Fin.val (eY2.apply_symm_apply ⟨j.val - (k - 1), by omega⟩)
            exact hval
          omega }
  have heX_lt : ∀ x : X, (eX x).val < k ↔ x.1 ≠ v := fun ⟨x, hx⟩ ↦ by
    by_cases hxv : x = v
    · subst hxv; simp [eX, Fin.val_last]
    · simp [eX, hxv, (eX1 ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩).isLt]
  have heY_lt : ∀ y : Y, (eY y).val < k - 1 ↔ H.Adj v y.1 := fun ⟨y, hy⟩ ↦ by
    by_cases hy1 : y ∈ Y1
    · have hadj : H.Adj v y := (mem_neighborFinset H v y).mp hy1
      simp [eY, hy1, hadj, (eY1 ⟨y, hy1⟩).isLt]
    · have hnadj : ¬ H.Adj v y := fun h ↦ hy1 ((mem_neighborFinset H v y).mpr h)
      simp [eY, hy1, hnadj]
  let equiv : W ≃ Fin (k + 1) ⊕ Fin Y.card :=
    { toFun := fun w ↦ if hw : w ∈ X then Sum.inl (eX ⟨w, hw⟩)
        else Sum.inr (eY ⟨w, (hcov w).resolve_left hw⟩)
      invFun := Sum.elim (fun i ↦ (eX.symm i).1) (fun j ↦ (eY.symm j).1)
      left_inv := fun w ↦ by by_cases hw : w ∈ X <;> simp [hw]
      right_inv := fun s ↦ by
        cases s with
        | inl i => simp [(eX.symm i).2]
        | inr j =>
          have hjX : (eY.symm j).1 ∉ X := Set.disjoint_right.mp hXY.disjoint (eY.symm j).2
          simp [hjX] }
  refine ⟨{ toEquiv := equiv, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change (almostCompleteBipartiteGraph k Y.card).Adj (equiv a) (equiv b) ↔ H.Adj a b
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
  · have ha' : equiv a = Sum.inl (eX ⟨a, ha⟩) := by
      dsimp only [equiv, Equiv.coe_fn_mk]; split_ifs; rfl
    have hb' : equiv b = Sum.inl (eX ⟨b, hb⟩) := by
      dsimp only [equiv, Equiv.coe_fn_mk]; split_ifs; rfl
    rw [ha', hb']
    exact iff_of_false (almostCompleteBipartiteGraph_adj_inl_inl _ _ _ _)
      fun hadj ↦ Set.disjoint_left.mp hXY.disjoint hb (hXY.mem_of_mem_adj ha hadj)
  · have hbY : b ∈ Y := (hcov b).resolve_left hb
    have ha' : equiv a = Sum.inl (eX ⟨a, ha⟩) := by
      dsimp only [equiv, Equiv.coe_fn_mk]; split_ifs; rfl
    have hb' : equiv b = Sum.inr (eY ⟨b, hbY⟩) := by
      dsimp only [equiv, Equiv.coe_fn_mk]; split_ifs; rfl
    rw [ha', hb', almostCompleteBipartiteGraph_adj_inl_inr, heX_lt ⟨a, ha⟩, heY_lt ⟨b, hbY⟩]
    constructor
    · rintro (hav | hbv)
      · exact hall a (Finset.mem_erase.mpr ⟨hav, ha⟩) b hbY
      · by_cases h : a = v
        · exact h ▸ hbv
        · exact hall a (Finset.mem_erase.mpr ⟨h, ha⟩) b hbY
    · intro hab
      by_cases hav : a = v
      · exact Or.inr (hav ▸ hab)
      · exact Or.inl hav
  · have haY : a ∈ Y := (hcov a).resolve_left ha
    have ha' : equiv a = Sum.inr (eY ⟨a, haY⟩) := by
      dsimp only [equiv, Equiv.coe_fn_mk]; split_ifs; rfl
    have hb' : equiv b = Sum.inl (eX ⟨b, hb⟩) := by
      dsimp only [equiv, Equiv.coe_fn_mk]; split_ifs; rfl
    rw [ha', hb', almostCompleteBipartiteGraph_adj_inr_inl, heX_lt ⟨b, hb⟩, heY_lt ⟨a, haY⟩]
    constructor
    · rintro (hbv | hav)
      · exact (hall b (Finset.mem_erase.mpr ⟨hbv, hb⟩) a haY).symm
      · by_cases h : b = v
        · exact (h ▸ hav).symm
        · exact (hall b (Finset.mem_erase.mpr ⟨h, hb⟩) a haY).symm
    · intro hab
      by_cases hbv : b = v
      · exact Or.inr (hbv ▸ hab.symm)
      · exact Or.inl hbv
  · have haY : a ∈ Y := (hcov a).resolve_left ha
    have ha' : equiv a = Sum.inr (eY ⟨a, haY⟩) := by
      dsimp only [equiv, Equiv.coe_fn_mk]; split_ifs; rfl
    have hb' : equiv b = Sum.inr (eY ⟨b, (hcov b).resolve_left hb⟩) := by
      dsimp only [equiv, Equiv.coe_fn_mk]; split_ifs; rfl
    rw [ha', hb']
    exact iff_of_false (almostCompleteBipartiteGraph_adj_inr_inr _ _ _ _)
      fun hadj ↦ hb (hXY.mem_of_mem_adj' haY hadj.symm)

private lemma path_mem_induce_union_walk_lt_two_mul_add_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {k : ℕ} (hfree : (pathGraph (2 * k + 3)).Free G)
    {N₁ N₂ : Finset V} (hN₁ : N₁ = G.neighborFinset u) (hN₂ : N₂ = G.metricSphereFinset u 2) :
    let S := ((N₁ ∪ N₂ : Finset V) : Set V)
    ∀ {a b : S} (q : (G.induce S).Walk a b), q.IsPath →
      a.1 ∈ N₁ → q.length + 2 < 2 * k + 3 := by
  classical
  intro S a b q hq haN₁
  let qG : G.Walk a.1 b.1 := q.map (Embedding.induce S).toHom
  have hqG_path : qG.IsPath := hq.map Subtype.val_injective
  have hu_nS : u ∉ S := by
    intro hu; simp only [S, Finset.mem_coe, Finset.mem_union] at hu
    rcases hu with huu | hu2
    · rw [hN₁, mem_neighborFinset] at huu; exact G.loopless.irrefl u huu
    · rw [hN₂, mem_metricSphereFinset_iff] at hu2; simp at hu2
  have hqG_sup : qG.support = q.support.map Subtype.val := Walk.support_map _ q
  have hu_nqG : u ∉ qG.support := fun hm ↦ by
    rw [hqG_sup, List.mem_map] at hm
    obtain ⟨z, _, hz⟩ := hm; exact hu_nS (hz ▸ z.2)
  have hua : G.Adj u a.1 := (mem_neighborFinset G u a.1).mp (hN₁ ▸ haN₁)
  by_contra! hge
  let q' := Walk.cons hua qG
  have hq'_path : q'.IsPath := hqG_path.cons hu_nqG
  have hqG_len : qG.length = q.length := Walk.length_map _ q
  have hq'_len : q'.length = q.length + 1 := by simp [q', hqG_len]
  have hsub : 2 * k + 2 ≤ q'.length := by omega
  let q'' := q'.take (2 * k + 2)
  have hq''_len : q''.length + 1 = 2 * k + 3 := by
    simp only [q'', Walk.take_length, inf_of_le_left hsub]
  exact free_pathGraph_of_isPath_length_add_one hfree q'' (hq'_path.take _) hq''_len

private lemma layerSubgraph_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {u : V}
    {N₁ N₂ : Finset V} (hN₁ : N₁ = G.neighborFinset u) (hN₂ : N₂ = G.metricSphereFinset u 2)
    {S : Finset V} (hS : S = N₁ ∪ N₂)
    {H : SimpleGraph S} (hH : H = G.induce (S : Set V)) [DecidableRel H.Adj]
    {X Y : Finset S} (hX : ∀ x, x ∈ X ↔ x.1 ∈ N₁) (hY : ∀ x, x ∈ Y ↔ x.1 ∈ N₂) :
    Disjoint N₁ N₂ ∧ H.IsBipartiteWith (X : Set S) (Y : Set S) ∧ (∀ x : S, x ∈ X ∨ x ∈ Y) ∧
      X.card = N₁.card ∧ Y.card = N₂.card ∧ H.edgeFinset.card = crossEdgeCount G N₁ N₂ := by
  subst hN₁; subst hN₂; subst hS; subst hH
  have hdisjN : Disjoint (G.neighborFinset u) (G.metricSphereFinset u 2) := by
    rw [← metricSphereFinset_one]; exact G.disjoint_metricSphereFinset (by decide)
  have hN₁_indep : G.IsIndepSet (G.neighborFinset u : Set V) := by
    rw [← metricSphereFinset_one]; exact isIndepSet_metricSphereFinset_of_isBipartite hbip u 1
  have hXset : (X : Set (G.neighborFinset u ∪ G.metricSphereFinset u 2 : Finset V)) =
      {x | x.1 ∈ G.neighborFinset u} := Set.ext fun x ↦ hX x
  have hYset : (Y : Set (G.neighborFinset u ∪ G.metricSphereFinset u 2 : Finset V)) =
      {x | x.1 ∈ G.metricSphereFinset u 2} := Set.ext fun x ↦ hY x
  have hXY :
      (G.induce ((G.neighborFinset u ∪ G.metricSphereFinset u 2 : Finset V) :
        Set V)).IsBipartiteWith (X : Set _) (Y : Set _) := by
    rw [hXset, hYset]
    exact isBipartiteWith_induce_union_of_isIndepSet G hdisjN hN₁_indep
      (isIndepSet_metricSphereFinset_of_isBipartite hbip u 2)
  have hcov : ∀ x : (G.neighborFinset u ∪ G.metricSphereFinset u 2 : Finset V), x ∈ X ∨ x ∈ Y :=
    fun x ↦ by
      rcases Finset.mem_union.mp x.2 with hx1 | hx2
      · exact Or.inl ((hX x).mpr hx1)
      · exact Or.inr ((hY x).mpr hx2)
  have hXcard : X.card = (G.neighborFinset u).card := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ (hX x).mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
      ⟨⟨v, Finset.mem_union_left _ hv⟩, (hX _).mpr hv, rfl⟩
  have hYcard : Y.card = (G.metricSphereFinset u 2).card := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ (hY x).mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
      ⟨⟨v, Finset.mem_union_right _ hv⟩, (hY _).mpr hv, rfl⟩
  have hE :
      (G.induce ((G.neighborFinset u ∪ G.metricSphereFinset u 2 : Finset V) :
        Set V)).edgeFinset.card =
      crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) := by
    convert card_edgeFinset_induce_union_eq_crossEdgeCount G hdisjN hN₁_indep
      (isIndepSet_metricSphereFinset_of_isBipartite hbip u 2)
  exact ⟨hdisjN, hXY, hcov, hXcard, hYcard, hE⟩

private lemma lemma_one_two_hasPath_case {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {u : V}
    {k : ℕ} (hk : 1 ≤ k) (hfree : (pathGraph (2 * k + 3)).Free G)
    (hnocomp : ∀ c : G.ConnectedComponent,
      IsEmpty (c.toSimpleGraph ≃g completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1))))
    (hpath : HasPathEndpointsIn
      (G.induce ((G.neighborFinset u ∪ G.metricSphereFinset u 2 : Finset V) : Set V))
      (2 * k + 1) {x | x.1 ∈ G.neighborFinset u}) :
    crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) ≤
      (k - 1) * (G.neighborFinset u).card + k * (G.metricSphereFinset u 2).card - k * (k - 1) ∧
    (crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) =
        (k - 1) * (G.neighborFinset u).card + k * (G.metricSphereFinset u 2).card - k * (k - 1) →
      Nonempty ((G.induce ((G.neighborFinset u ∪ G.metricSphereFinset u 2 : Finset V) : Set V)) ≃g
        almostCompleteBipartiteGraph k (G.metricSphereFinset u 2).card)) := by
  classical
  let N₁ := G.neighborFinset u
  let N₂ := G.metricSphereFinset u 2
  let S : Finset V := N₁ ∪ N₂
  let H := G.induce (S : Set V)
  let X : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ N₁
  let Y : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ N₂
  obtain ⟨hdisjN, hXY, hcov, hXcard, hYcard, hE⟩ :=
    layerSubgraph_spec hbip (u := u) (N₁ := N₁) (N₂ := N₂) rfl rfl (S := S) rfl (H := H) rfl
      (X := X) (Y := Y) (fun x ↦ by simp [X]) (fun x ↦ by simp [Y])
  have hpath' : HasPathEndpointsIn H (2 * k + 1) (X : Set S) := by
    simpa [X, N₁] using hpath
  obtain ⟨w₁, hw₁X, w₂, hw₂X, p, hp, hplen⟩ :=
    (hasPathEndpointsIn_iff_exists_walk (by omega : 1 ≤ 2 * k + 1)).mp hpath'
  have hplen_eq : p.length = 2 * k := by omega
  obtain ⟨hXp_1, hXp_2⟩ := IsBipartiteWith.countP_support_eq_of_mem_left_left hXY p hw₁X hw₂X
  rw [hplen_eq] at hXp_2
  have hYp_cnt_eq : _ = k := Nat.eq_of_mul_eq_mul_left (by norm_num) hXp_2
  have hXp_cnt_eq : _ = k + 1 := hXp_1.trans (congrArg (· + 1) hYp_cnt_eq)
  have hXp_card : (X.filter (· ∈ p.support)).card = k + 1 := by
    refine Eq.trans ?_ hXp_cnt_eq
    convert Walk.IsPath.card_filter_mem_support_eq_countP hp X
  have hYp_card : (Y.filter (· ∈ p.support)).card = k := by
    refine Eq.trans ?_ hYp_cnt_eq
    convert Walk.IsPath.card_filter_mem_support_eq_countP hp Y
  have hY_ge : k ≤ Y.card := hYp_card ▸ Finset.card_le_card (Finset.filter_subset _ _)
  have hX_sub : X ⊆ X.filter (· ∈ p.support) := fun xstar hxstar ↦ by
    by_contra hxstar_n
    have hxstar_np : xstar ∉ p.support := fun hm ↦
      hxstar_n (Finset.mem_filter.mpr ⟨hxstar, hm⟩)
    let pG : G.Walk w₁.1 w₂.1 := p.map (Embedding.induce (S : Set V)).toHom
    have hpG_path : pG.IsPath := hp.map Subtype.val_injective
    have hu_nS : u ∉ (S : Set V) := by
      intro hu; simp only [S, Finset.mem_coe, Finset.mem_union, N₁, N₂, mem_neighborFinset,
        mem_metricSphereFinset_iff] at hu
      rcases hu with huu | hu2
      · exact G.loopless.irrefl u huu
      · simp at hu2
    have hpG_sup : pG.support = p.support.map Subtype.val := Walk.support_map _ p
    have hu_npG : u ∉ pG.support := fun hm ↦ by
      rw [hpG_sup, List.mem_map] at hm
      obtain ⟨z, _, hz⟩ := hm; exact hu_nS (hz ▸ z.2)
    have hxstar_npG : xstar.1 ∉ pG.support := fun hm ↦ by
      rw [hpG_sup, List.mem_map] at hm
      obtain ⟨z, hz, hzeq⟩ := hm; exact hxstar_np (Subtype.ext hzeq ▸ hz)
    have hxstar_N₁ : xstar.1 ∈ N₁ := (Finset.mem_filter.mp hxstar).2
    have hw₁_N₁ : w₁.1 ∈ N₁ := (Finset.mem_filter.mp hw₁X).2
    have hxstar_u : G.Adj xstar.1 u := ((mem_neighborFinset G u xstar.1).mp hxstar_N₁).symm
    have hu_w₁ : G.Adj u w₁.1 := (mem_neighborFinset G u w₁.1).mp hw₁_N₁
    let q : G.Walk xstar.1 w₂.1 := Walk.cons hxstar_u (Walk.cons hu_w₁ pG)
    have hq_path : q.IsPath := by
      refine (hpG_path.cons hu_npG).cons ?_
      simp only [Walk.support_cons, List.mem_cons]
      rintro (hx_eq | hm)
      · exact hxstar_u.ne hx_eq
      · exact hxstar_npG hm
    have hpG_len : pG.length = p.length := Walk.length_map _ p
    have hq_len : q.length + 1 = 2 * k + 3 := by
      simp [q, Walk.length_cons, hpG_len, hplen_eq]
    exact free_pathGraph_of_isPath_length_add_one hfree q hq_path hq_len
  have hXp_eq : X.filter (· ∈ p.support) = X :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (Finset.card_le_card hX_sub)
  have hX_eq : X.card = k + 1 := by
    have hc : (X.filter (· ∈ p.support)).card = X.card := congrArg Finset.card hXp_eq
    omega
  have hN₁_eq : N₁.card = k + 1 := by omega
  have hN₂_ge : k ≤ N₂.card := by omega
  by_cases hcase1 : ∃ v ∈ X, H.degree v ≤ k - 1
  · obtain ⟨v, hvX, hdv⟩ := hcase1
    let H' := H.induce ({v}ᶜ : Set S)
    let X' := Finset.univ.filter fun x : ({v}ᶜ : Set S) ↦ x.1 ∈ X.erase v
    let Y' := Finset.univ.filter fun x : ({v}ᶜ : Set S) ↦ x.1 ∈ Y.erase v
    have hvY : v ∉ Y := Set.disjoint_left.mp hXY.disjoint hvX
    have hbip' : H'.IsBipartiteWith (X' : Set ({v}ᶜ : Set S)) (Y' : Set ({v}ᶜ : Set S)) := by
      refine ⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, fun x y hxy ↦ ?_⟩
      · simp only [X', Y', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
          true_and] at hx hy
        exact Set.disjoint_left.mp hXY.disjoint hx.2 hy.2
      · rcases hXY.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨x.2, hx⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨y.2, hy⟩⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨x.2, hx⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨y.2, hy⟩⟩⟩
    have hX'card : X'.card = k := by
      have : X'.card = (X.erase v).card := by
        refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
          ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      rw [this, Finset.card_erase_of_mem hvX, hX_eq]; omega
    have hY'card : Y'.card = N₂.card := by
      have : Y'.card = (Y.erase v).card := by
        refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
          ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      rw [this, Finset.erase_eq_of_notMem hvY, hYcard]
    have hH'_le : H'.edgeFinset.card ≤ k * N₂.card := by
      have h := card_edgeFinset_le_mul_of_isBipartiteWith hbip'
      rwa [hX'card, hY'card] at h
    have hsplit := card_edgeFinset_induce_compl_add_degree H v
    have hrhs_eq : (k - 1) * N₁.card + k * N₂.card - k * (k - 1) = k * N₂.card + (k - 1) := by
      rw [hN₁_eq]; zify [show 1 ≤ k by omega]; ring_nf; omega
    have hle_final : crossEdgeCount G N₁ N₂ ≤
        (k - 1) * N₁.card + k * N₂.card - k * (k - 1) := by
      rw [← hE, hrhs_eq]
      change H'.edgeFinset.card + H.degree v = H.edgeFinset.card at hsplit; omega
    refine ⟨hle_final, fun heq ↦ ?_⟩
    rw [← hE, hrhs_eq] at heq
    change H'.edgeFinset.card + H.degree v = H.edgeFinset.card at hsplit
    have hdv_eq : H.degree v = k - 1 := by omega
    have hH'_eq : H'.edgeFinset.card = X'.card * Y'.card := by rw [hX'card, hY'card]; omega
    have hall' := forall_adj_of_card_edgeFinset_eq_mul hbip' hH'_eq
    have hall : ∀ x ∈ X.erase v, ∀ y ∈ Y, H.Adj x y := fun x hx y hy ↦ by
      have hx' : ⟨x, (Finset.mem_erase.mp hx).1⟩ ∈ X' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hyv : y ≠ v := fun h ↦ hvY (h ▸ hy)
      have hy' : ⟨y, hyv⟩ ∈ Y' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hyv, hy⟩⟩
      exact hall' _ hx' _ hy'
    have hiso := build_almostCompleteBipartite_iso hXY hcov hk hX_eq (by omega) hvX hdv_eq hall
    exact ⟨hiso.some.trans
      { toEquiv := Equiv.sumCongr (Equiv.refl _) (finCongr hYcard)
        map_rel_iff' := by
          rintro (a | b) (a' | b') <;> simp [almostCompleteBipartiteGraph_def] }⟩
  · push Not at hcase1
    exfalso
    have hdegX : ∀ x ∈ X, k ≤ H.degree x := fun x hx ↦ by have := hcase1 x hx; omega
    have hpmax : ∀ a b : S, ∀ q : H.Walk a b, q.IsPath → q.length ≤ p.length := by
      intro a b q hq
      have hlen : ∀ {a b : S} (w : H.Walk a b), w.IsPath → a.1 ∈ N₁ →
          w.length + 2 < 2 * k + 3 :=
        path_mem_induce_union_walk_lt_two_mul_add_three (u := u) hfree rfl rfl
      rcases hcov a with haX | haY
      · have hlt := hlen q hq (Finset.mem_filter.mp haX).2; omega
      · rcases hcov b with hbX | hbY
        · have hlt := hlen q.reverse hq.reverse (Finset.mem_filter.mp hbX).2
          rw [Walk.length_reverse] at hlt; omega
        · have halt := IsBipartiteWith.countP_support_eq_of_mem_right_right hXY q haY hbY
          have hXq_le : (X.filter (· ∈ q.support)).card ≤ k + 1 :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans hX_eq.le
          have hXq_cnt : (X.filter (· ∈ q.support)).card =
              q.support.countP (· ∈ (X : Set S)) := by
            convert Walk.IsPath.card_filter_mem_support_eq_countP hq X
          have halt2 : 2 * (X.filter (· ∈ q.support)).card = q.length := by
            rw [hXq_cnt]; convert halt.2
          by_contra! hgt
          let qG : G.Walk a.1 b.1 := q.map (Embedding.induce (S : Set V)).toHom
          have hqG_len : qG.length = q.length := Walk.length_map _ q
          have hqG_len' : qG.length + 1 = 2 * k + 3 := by omega
          exact free_pathGraph_of_isPath_length_add_one hfree qG (hq.map Subtype.val_injective)
            hqG_len'
    have hnbr_w₁ : H.neighborFinset w₁ ⊆ Y.filter (· ∈ p.support) := by
      intro y hy; rw [mem_neighborFinset] at hy
      refine Finset.mem_filter.mpr ⟨hXY.mem_of_mem_adj hw₁X hy, ?_⟩
      by_contra hyn
      have hle := hpmax _ _ (Walk.cons hy.symm p) (hp.cons hyn)
      simp [Walk.length_cons] at hle
    have hdw₁ : k ≤ (H.neighborFinset w₁).card := by
      rw [card_neighborFinset_eq_degree]; exact hdegX w₁ hw₁X
    have hnbr_eq : H.neighborFinset w₁ = Y.filter (· ∈ p.support) :=
      Finset.eq_of_subset_of_card_le hnbr_w₁ (by omega)
    have hX_rot := longest_path_rotate_adj_mem_support hXY p hp hpmax hw₁X
      (fun y hyY hy_mem ↦ (mem_neighborFinset H w₁ y).mp
        (hnbr_eq ▸ Finset.mem_filter.mpr ⟨hyY, hy_mem⟩))
    have hall_p : ∀ x ∈ X, ∀ y ∈ Y.filter (· ∈ p.support), H.Adj x y := by
      intro x hx y hy
      have hx_mem : x ∈ p.support := (Finset.mem_filter.mp (hXp_eq.symm ▸ hx)).2
      have hsub_x : H.neighborFinset x ⊆ Y.filter (· ∈ p.support) := by
        intro z hz; rw [mem_neighborFinset] at hz
        exact Finset.mem_filter.mpr ⟨hXY.mem_of_mem_adj hx hz, hX_rot x hx hx_mem z hz⟩
      have hdx : k ≤ (H.neighborFinset x).card := by
        rw [card_neighborFinset_eq_degree]; exact hdegX x hx
      have heq_x : H.neighborFinset x = Y.filter (· ∈ p.support) :=
        Finset.eq_of_subset_of_card_le hsub_x (by omega)
      exact (mem_neighborFinset H x y).mp (heq_x ▸ hy)
    have hYp_eq : Y.filter (· ∈ p.support) = Y := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq ?_)
      have hsub : Y ⊆ Y.filter (· ∈ p.support) := by
        intro y hy
        have hyN₂ : y.1 ∈ N₂ := (Finset.mem_filter.mp hy).2
        obtain ⟨x, hxN₁, hxy⟩ := exists_adj_metricSphereFinset_of_succ hyN₂
        rw [metricSphereFinset_one] at hxN₁
        have hxS : x ∈ S := Finset.mem_union_left N₂ hxN₁
        have hxX : ⟨x, hxS⟩ ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxN₁⟩
        have hx_mem : ⟨x, hxS⟩ ∈ p.support := (Finset.mem_filter.mp (hXp_eq.symm ▸ hxX)).2
        exact Finset.mem_filter.mpr ⟨hy, hX_rot ⟨x, hxS⟩ hxX hx_mem y hxy⟩
      exact le_antisymm (Finset.card_le_card hsub)
        (Finset.card_le_card (Finset.filter_subset _ _))
    have hall : ∀ x ∈ N₁, ∀ y ∈ N₂, G.Adj x y := fun x hx y hy ↦ by
      have hxX : ⟨x, Finset.mem_union_left N₂ hx⟩ ∈ X :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hyYp : ⟨y, Finset.mem_union_right N₁ hy⟩ ∈ Y.filter (· ∈ p.support) := by
        rw [hYp_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      exact hall_p ⟨x, _⟩ hxX ⟨y, _⟩ hyYp
    have hN₂_eq : N₂.card = k := by
      have hc : (Y.filter (· ∈ p.support)).card = Y.card := congrArg Finset.card hYp_eq
      omega
    have hu_nN₁ : u ∉ N₁ := fun h ↦ G.loopless.irrefl u ((mem_neighborFinset G u u).mp h)
    have hu_nN₂ : u ∉ N₂ := fun h ↦ by
      have hed := mem_metricSphereFinset_iff.mp h; simp at hed
    have hN₃_ne : (G.metricSphereFinset u 3).Nonempty := by
      by_contra hN₃_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hN₃_empty
      let T : Finset V := insert u S
      let c := G.connectedComponentMk u
      have hwalk_T : ∀ {a b : V} (q : G.Walk a b), a ∈ T → b ∈ T := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b d hadj _ ih =>
          intro haT; refine ih ?_
          rcases Finset.mem_insert.mp haT with hau | haS
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left N₂
              ((mem_neighborFinset G u b).mpr (hau ▸ hadj)))
          · rcases Finset.mem_union.mp haS with ha1 | ha2
            · rcases eq_self_or_mem_metricSphereFinset_two_of_adj_of_isBipartite hbip
                ((mem_neighborFinset G u a).mp ha1) hadj with hbu | hb2
              · rw [hbu]; exact Finset.mem_insert_self u S
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right N₁ hb2)
            · rcases edist_adj_of_isBipartite hbip (mem_metricSphereFinset_iff.mp ha2) hadj with
                ⟨_, hb1⟩ | hb3
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left N₂
                  ((mem_neighborFinset G u b).mpr (edist_eq_one_iff_adj.mp (by simpa using hb1))))
              · have hb_mem : b ∈ G.metricSphereFinset u 3 :=
                  mem_metricSphereFinset_iff.mpr (by simpa using hb3)
                rw [hN₃_empty] at hb_mem; simp at hb_mem
      have hsupp : c.supp = (T : Set V) := by
        ext v; constructor
        · intro hv
          obtain ⟨q⟩ :=
            ConnectedComponent.exact (hv.symm : G.connectedComponentMk u = G.connectedComponentMk v)
          exact hwalk_T q (Finset.mem_insert_self u S)
        · intro hv
          rcases Finset.mem_insert.mp hv with hvu | hvS
          · rw [hvu]; rfl
          · rcases Finset.mem_union.mp hvS with hv1 | hv2
            · exact (ConnectedComponent.connectedComponentMk_eq_of_adj
                ((mem_neighborFinset G u v).mp hv1)).symm
            · obtain ⟨x, hx1, hxv⟩ := exists_adj_metricSphereFinset_of_succ hv2
              rw [metricSphereFinset_one] at hx1
              exact (ConnectedComponent.connectedComponentMk_eq_of_adj hxv).symm.trans
                (ConnectedComponent.connectedComponentMk_eq_of_adj
                  ((mem_neighborFinset G u x).mp hx1)).symm
      let Ac : Finset c.supp := Finset.univ.filter fun w ↦ w.1 = u ∨ w.1 ∈ N₂
      let Bc : Finset c.supp := Finset.univ.filter fun w ↦ w.1 ∈ N₁
      have hdisj_AB : Disjoint Ac Bc := Finset.disjoint_left.mpr fun w hwA hwB ↦ by
        simp only [Ac, Bc, Finset.mem_filter] at hwA hwB
        rcases hwA.2 with hwu | hw2
        · rw [hwu] at hwB; exact hu_nN₁ hwB.2
        · exact Finset.disjoint_left.mp hdisjN hwB.2 hw2
      have hcov_c : ∀ w : c.supp, w ∈ Ac ∨ w ∈ Bc := fun w ↦ by
        have hwT : w.1 ∈ T := by rw [← Finset.mem_coe, ← hsupp]; exact w.2
        rcases Finset.mem_insert.mp hwT with hwu | hwS
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hwu⟩)
        · rcases Finset.mem_union.mp hwS with hw1 | hw2
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hw2⟩)
      have hbip_c : c.toSimpleGraph.IsBipartiteWith (Ac : Set c.supp) (Bc : Set c.supp) := by
        refine ⟨Finset.disjoint_coe.mpr hdisj_AB, fun w z hwz ↦ ?_⟩
        have hadjG : G.Adj w.1 z.1 := hwz
        rcases hcov_c w with hwA | hwB <;> rcases hcov_c z with hzA | hzB
        · exfalso
          rcases (Finset.mem_filter.mp hwA).2 with hwu | hw2 <;>
            rcases (Finset.mem_filter.mp hzA).2 with hzu | hz2
          · exact hadjG.ne (hwu.trans hzu.symm)
          · rw [hwu] at hadjG; exact Finset.disjoint_left.mp hdisjN
              ((mem_neighborFinset G u z.1).mpr hadjG) hz2
          · rw [hzu] at hadjG; exact Finset.disjoint_left.mp hdisjN
              ((mem_neighborFinset G u w.1).mpr hadjG.symm) hw2
          · exact not_adj_within_metricSphereFinset_of_isBipartite hbip u 2 hw2 hz2 hadjG
        · exact Or.inl ⟨hwA, hzB⟩
        · exact Or.inr ⟨hwB, hzA⟩
        · exfalso
          exact not_adj_within_metricSphereFinset_of_isBipartite hbip u 1
            (by rw [metricSphereFinset_one]; exact (Finset.mem_filter.mp hwB).2)
            (by rw [metricSphereFinset_one]; exact (Finset.mem_filter.mp hzB).2) hadjG
      have hAc_card : Ac.card = k + 1 := by
        have hbij : Ac.card = (insert u N₂).card := by
          refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          · intro w hw; exact Finset.mem_insert.mpr (Finset.mem_filter.mp hw).2
          · intro v hv
            have hv_supp : v ∈ c.supp := by
              rw [hsupp]; rcases Finset.mem_insert.mp hv with hvu | hv2
              · rw [hvu]; exact Finset.mem_insert_self u S
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right N₁ hv2)
            exact ⟨⟨v, hv_supp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert.mp hv⟩,
              rfl⟩
        rw [hbij, Finset.card_insert_of_notMem hu_nN₂, hN₂_eq]
      have hBc_card : Bc.card = k + 1 := by
        have hbij : Bc.card = N₁.card := by
          refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          · intro w hw; exact (Finset.mem_filter.mp hw).2
          · intro v hv
            have hv_supp : v ∈ c.supp := by
              rw [hsupp]; exact Finset.mem_insert_of_mem (Finset.mem_union_left N₂ hv)
            exact ⟨⟨v, hv_supp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
        rw [hbij, hN₁_eq]
      have hall_c : ∀ w ∈ Ac, ∀ z ∈ Bc, c.toSimpleGraph.Adj w z := fun w hw z hz ↦ by
        change G.Adj w.1 z.1
        have hz1 : z.1 ∈ N₁ := (Finset.mem_filter.mp hz).2
        rcases (Finset.mem_filter.mp hw).2 with hwu | hw2
        · rw [hwu]; exact (mem_neighborFinset G u z.1).mp hz1
        · exact (hall z.1 hz1 w.1 hw2).symm
      obtain ⟨φ⟩ := completeBipartiteGraph_iso_of_forall_adj hbip_c hcov_c hall_c
      exact (hnocomp c).false (φ.trans
        (completeBipartiteGraphCongr (finCongr hAc_card) (finCongr hBc_card)))
    obtain ⟨z, hz3⟩ := hN₃_ne
    obtain ⟨y₁, hy₁2, hy₁z⟩ := exists_adj_metricSphereFinset_of_succ hz3
    obtain ⟨x₀, hx₀1, q, hq_path, hq_len, hq_sub⟩ :=
      exists_walk_odd_completeBipartite_ending hdisjN hall hk (by omega) (by omega) hy₁2
    have hq_lift : ∀ {a b : V} (w : G.Walk a b) (ha : a ∈ (S : Set V)) (hb : b ∈ (S : Set V)),
        (∀ v ∈ w.support, v ∈ (S : Set V)) →
        ∃ w' : H.Walk ⟨a, ha⟩ ⟨b, hb⟩,
          w'.support.map Subtype.val = w.support ∧ w'.length = w.length := by
      intro a b w
      induction w with
      | nil => intro ha _ _; exact ⟨.nil, rfl, rfl⟩
      | @cons a d b' had r ih =>
        intro ha hb hsub
        have hd : d ∈ (S : Set V) := hsub d (by simp [Walk.support_cons])
        obtain ⟨r', hsup, hlen⟩ := ih hd hb fun v hv ↦ hsub v (by simp [Walk.support_cons, hv])
        exact ⟨Walk.cons (show H.Adj ⟨a, ha⟩ ⟨d, hd⟩ from had) r',
          by simp [Walk.support_cons, hsup], by simp [hlen]⟩
    obtain ⟨qH, hqH_sup, hqH_len⟩ := hq_lift q (Finset.mem_union_left N₂ hx₀1)
      (Finset.mem_union_right N₁ hy₁2) fun v hv ↦ by simpa [S] using hq_sub v hv
    have hqH_path : qH.IsPath := by
      rw [Walk.isPath_def]; refine List.Nodup.of_map Subtype.val ?_
      rw [hqH_sup]; exact hq_path.support_nodup
    obtain ⟨_, hqH_2⟩ := IsBipartiteWith.countP_support_eq_of_mem_left_right hXY qH
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁2⟩)
    rw [hqH_len, hq_len] at hqH_2
    have h2 : _ = 2 * k := hqH_2.trans (by omega)
    have hXqH_cnt_eq : _ = k := Nat.eq_of_mul_eq_mul_left (by norm_num) h2
    let Xq := X.filter (· ∈ qH.support)
    have hXqH_card : Xq.card = k := by
      refine Eq.trans ?_ hXqH_cnt_eq
      convert Walk.IsPath.card_filter_mem_support_eq_countP hqH_path X
    have hXqH_lt : Xq.card < X.card := by omega
    have hXdiff : (X \ Xq).Nonempty :=
      Finset.sdiff_nonempty.mpr fun hsub ↦ absurd (Finset.card_le_card hsub) (by omega)
    obtain ⟨xstarH, hxstarH⟩ := hXdiff
    obtain ⟨hxstar_X, hxstar_n⟩ := Finset.mem_sdiff.mp hxstarH
    have hxstar_nq : xstarH.1 ∉ q.support := fun hm ↦ by
      rw [← hqH_sup, List.mem_map] at hm
      obtain ⟨w, hw, hweq⟩ := hm
      exact hxstar_n (Finset.mem_filter.mpr ⟨hxstar_X, Subtype.ext hweq ▸ hw⟩)
    have hxstar_N₁ : xstarH.1 ∈ N₁ := (Finset.mem_filter.mp hxstar_X).2
    have hxstar_u : G.Adj xstarH.1 u := ((mem_neighborFinset G u xstarH.1).mp hxstar_N₁).symm
    have hu_x₀ : G.Adj u x₀ := (mem_neighborFinset G u x₀).mp hx₀1
    have hz_nS : z ∉ S := fun hzS ↦ by
      have hz3_ed := mem_metricSphereFinset_iff.mp hz3
      rcases Finset.mem_union.mp hzS with hz1 | hz2
      · have hz1_ed : G.edist u z = (1 : ℕ) := by
          simpa using edist_eq_one_iff_adj.mpr ((mem_neighborFinset G u z).mp hz1)
        rw [hz1_ed] at hz3_ed; simp at hz3_ed
      · have hz2_ed := mem_metricSphereFinset_iff.mp hz2
        rw [hz2_ed] at hz3_ed; simp at hz3_ed
    have hz_nq : z ∉ q.support := fun hm ↦ hz_nS (hq_sub z hm)
    have hu_nS : u ∉ S := fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2; exacts [hu_nN₁ h1, hu_nN₂ h2]
    have hu_nq : u ∉ q.support := fun hm ↦ hu_nS (hq_sub u hm)
    have huz : u ≠ z := fun h ↦ by subst h; have h0 := mem_metricSphereFinset_iff.mp hz3; simp at h0
    have hxstar_z : xstarH.1 ≠ z := fun h ↦ hz_nS (h ▸ Finset.mem_union_left N₂ hxstar_N₁)
    let r : G.Walk xstarH.1 z := Walk.cons hxstar_u (Walk.cons hu_x₀ (q.concat hy₁z))
    have hr_path : r.IsPath := by
      refine ((hq_path.concat hz_nq hy₁z).cons ?_).cons ?_
      · simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (hm | h2); exacts [hu_nq hm, huz h2]
      · simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
        rintro (h1 | hm | h2)
        · exact hxstar_u.ne h1
        · exact hxstar_nq hm
        · simp only [List.not_mem_nil, or_false] at h2; exact hxstar_z h2
    have hr_len : r.length + 1 = 2 * k + 3 := by
      simp [r, Walk.length_cons, Walk.length_concat, hq_len]; omega
    exact free_pathGraph_of_isPath_length_add_one hfree r hr_path hr_len

/-- **Lemma 1.2** (`main.tex:181-189`, source label `le2`, inequality): if `G` is a finite
`P_{2k+3}`-free (`1 ≤ k`) bipartite graph with no connected component isomorphic to `K_{k+1,k+1}`,
and `u` is a vertex with `|N(u)| ≥ k` and `|N^2(u)| ≥ k - 1`, then
`e(N(u), N^2(u)) ≤ (k - 1)|N(u)| + k|N^2(u)| - k(k - 1)`. -/
theorem IsBipartite.crossEdgeCount_neighbor_sphere_two_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {k : ℕ} (hk : 1 ≤ k)
    (hfree : (SimpleGraph.pathGraph (2 * k + 3)).Free G)
    (hnocomp : ∀ c : G.ConnectedComponent,
      IsEmpty (c.toSimpleGraph ≃g _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1))))
    (u : V) (hkN1 : k ≤ (G.neighborFinset u).card)
    (hkN2 : k - 1 ≤ (G.metricSphereFinset u 2).card) :
    crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) ≤
      (k - 1) * (G.neighborFinset u).card + k * (G.metricSphereFinset u 2).card - k * (k - 1) := by
  classical
  let N₁ := G.neighborFinset u
  let N₂ := G.metricSphereFinset u 2
  let S : Finset V := N₁ ∪ N₂
  let H := G.induce (S : Set V)
  let X : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ N₁
  let Y : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ N₂
  obtain ⟨_, hXY, hcov, hXcard, hYcard, hE⟩ :=
    layerSubgraph_spec hbip (u := u) (N₁ := N₁) (N₂ := N₂) rfl rfl (S := S) rfl (H := H) rfl
      (X := X) (Y := Y) (fun x ↦ by simp [X]) (fun x ↦ by simp [Y])
  by_cases hpath : HasPathEndpointsIn H (2 * k + 1) {x | x.1 ∈ N₁}
  · exact (lemma_one_two_hasPath_case hbip hk hfree hnocomp hpath).1
  · have hX_ge : k ≤ X.card := by rw [hXcard]; exact hkN1
    have hY_ge : k - 1 ≤ Y.card := by rw [hYcard]; exact hkN2
    have hle := IsBipartiteWith.card_edgeFinset_le_of_not_hasPathEndpointsIn hXY hcov hk hX_ge
      hY_ge (by simpa [X] using hpath)
    rwa [hE, hXcard, hYcard] at hle

/-- **Lemma 1.2** (`main.tex:181-189`, source label `le2`, equality for `2 ≤ k`): if `G` is a finite
`P_{2k+3}`-free (`2 ≤ k`) bipartite graph with no connected component isomorphic to `K_{k+1,k+1}`,
and `u` is a vertex with `|N(u)| ≥ k` and `|N^2(u)| ≥ k - 1`, then equality
`e(N(u), N^2(u)) = (k - 1)|N(u)| + k|N^2(u)| - k(k - 1)` holds if and only if
`G[N(u) ∪ N^2(u)]` is isomorphic to either `K_{|N(u)|, |N^2(u)|}` (with `|N(u)| = k` or
`|N^2(u)| = k - 1`) or `almostCompleteBipartiteGraph k |N^2(u)|`. -/
theorem IsBipartite.crossEdgeCount_neighbor_sphere_two_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {k : ℕ} (hk : 2 ≤ k)
    (hfree : (SimpleGraph.pathGraph (2 * k + 3)).Free G)
    (hnocomp : ∀ c : G.ConnectedComponent,
      IsEmpty (c.toSimpleGraph ≃g _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1))))
    (u : V) (hkN1 : k ≤ (G.neighborFinset u).card)
    (hkN2 : k - 1 ≤ (G.metricSphereFinset u 2).card) :
    crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) =
        (k - 1) * (G.neighborFinset u).card + k * (G.metricSphereFinset u 2).card -
          k * (k - 1) ↔
      (Nonempty
          ((G.induce ((G.neighborFinset u : Set V) ∪ (G.metricSphereFinset u 2 : Set V))) ≃g
            _root_.completeBipartiteGraph (Fin (G.neighborFinset u).card)
              (Fin (G.metricSphereFinset u 2).card)) ∧
        ((G.neighborFinset u).card = k ∨ (G.metricSphereFinset u 2).card = k - 1)) ∨
      Nonempty
          ((G.induce ((G.neighborFinset u : Set V) ∪ (G.metricSphereFinset u 2 : Set V))) ≃g
            almostCompleteBipartiteGraph k (G.metricSphereFinset u 2).card) := by
  classical
  let N₁ := G.neighborFinset u
  let N₂ := G.metricSphereFinset u 2
  let S : Finset V := N₁ ∪ N₂
  let H := G.induce (S : Set V)
  let eS : G.induce ((G.neighborFinset u : Set V) ∪ (G.metricSphereFinset u 2 : Set V)) ≃g H :=
    { toEquiv := Set.equivOfEq (Finset.coe_union N₁ N₂).symm
      map_rel_iff' := Iff.rfl }
  let X : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ N₁
  let Y : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ N₂
  obtain ⟨hdisjN, hXY, hcov, hXcard, hYcard, hE⟩ :=
    layerSubgraph_spec hbip (u := u) (N₁ := N₁) (N₂ := N₂) rfl rfl (S := S) rfl (H := H) rfl
      (X := X) (Y := Y) (fun x ↦ by simp [X]) (fun x ↦ by simp [Y])
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hpath : HasPathEndpointsIn H (2 * k + 1) {x | x.1 ∈ N₁}
    · obtain ⟨φ⟩ := (lemma_one_two_hasPath_case hbip (by omega) hfree hnocomp hpath).2 heq
      exact Or.inr ⟨eS.trans φ⟩
    · have hX_ge : k ≤ X.card := by rw [hXcard]; exact hkN1
      have hY_ge : k - 1 ≤ Y.card := by rw [hYcard]; exact hkN2
      have heq' : H.edgeFinset.card = (k - 1) * X.card + k * Y.card - k * (k - 1) := by
        rw [hE, hXcard, hYcard]; exact heq
      obtain ⟨⟨φ⟩, hsz⟩ := (IsBipartiteWith.card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn hXY
        hcov hk hX_ge hY_ge (by simpa [X] using hpath)).mp heq'
      rw [hXcard, hYcard] at hsz
      exact Or.inl ⟨⟨(eS.trans φ).trans
        (completeBipartiteGraphCongr (finCongr hXcard) (finCongr hYcard))⟩, hsz⟩
  · rintro (⟨⟨φ⟩, hsz⟩ | hφ)
    · let φ' : H ≃g _root_.completeBipartiteGraph (Fin N₁.card) (Fin N₂.card) := eS.symm.trans φ
      rw [← hE, φ'.card_edgeFinset_eq, card_edgeFinset_completeBipartiteGraph_fin]
      rcases hsz with h1 | h2
      · rw [h1, Nat.mul_comm (k - 1) k, Nat.add_sub_cancel_left]
      · rw [h2, Nat.add_sub_cancel, Nat.mul_comm (k - 1) N₁.card]
    · obtain ⟨φ⟩ := hφ
      let φ' : H ≃g almostCompleteBipartiteGraph k N₂.card := eS.symm.trans φ
      have hcard : Fintype.card S = Fintype.card (Fin (k + 1) ⊕ Fin N₂.card) :=
        Fintype.card_congr φ'.toEquiv
      rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisjN, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin] at hcard
      have hN₁ : N₁.card = k + 1 := by omega
      have hkN2' : k - 1 ≤ N₂.card := hkN2
      rw [← hE, φ'.card_edgeFinset_eq, card_edgeFinset_almostCompleteBipartiteGraph k N₂.card hkN2',
        hN₁]
      dsimp only [N₂]
      have hge : k * (k - 1) ≤ (k - 1) * (k + 1) + k * (G.metricSphereFinset u 2).card := by
        nlinarith
      zify [show 1 ≤ k by omega, hge]; ring

end LemmaOneTwo

end Papers.arxiv_1309_6700
