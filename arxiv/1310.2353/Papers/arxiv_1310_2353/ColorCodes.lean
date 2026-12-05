module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Liu, Yumei Hu, "A note on the
   3-rainbow index of $K_{2,t}$", arXiv:1310.2353v1, https://arxiv.org/abs/1310.2353v1. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowIndex
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Color Codes and Structural Criteria for the $3$-Rainbow Index of $K_{2,t}$

Foundational color-code dictionary, small-palette bounds, and rainbow Steiner tree criteria for
$K_{2,W} = \mathrm{completeBipartiteGraph}\;(\mathrm{Fin}\;2)\;W$ (specialized to $K_{2,t}$) in
Tingting Liu and Yumei Hu, *"A note on the $3$-rainbow index of $K_{2,t}$"*, `arXiv:1310.2353v1`:

1. **Section 1 preliminaries**: `rainbowIndex 2 = rainbowConnectionNumber` and monotonicity
   $\mathrm{rx}_2(G) \le \mathrm{rx}_j(G) \le \mathrm{rx}_k(G) \le |V| - 1$.
2. **Color-code dictionary**: `hadj_inl_inr`, `colorCode`, `coloringOfCode`,
   `edgeLabelingEquivColorCode`, `IsAcceptable`, `IsBLimited`, `betaB`, and `maxAcceptableCount`.
3. **Rainbow Steiner tree builders**: $2$-, $3$-, $4$-, and $5$-edge helper subgraph builders via
   `SimpleGraph.exists_isRainbowSteinerTree_le_of_connected`.
4. **Rainbow $S$-tree characterizations & $5$-edge helper criterion**: Lemma 2.2 (1)–(3), the
   $3$-subset case split reducing to $3$-color triples, and the $5$-edge helper criterion.
5. **Small-palette bounds & base cases**: ambient independent-set bounds, $|W| \le |B|(|B| - 1)$
   yielding $\mathrm{rx}_3(K_{2,t}) \ge k$ for $t > (k - 1)(k - 2)$, Claims 1–2, and Lemma 2.1.

## Main declarations

- `Papers.arxiv_1310_2353.rainbowIndex_two_eq_rainbowConnectionNumber`,
  `Papers.arxiv_1310_2353.rainbowIndex_mono_of_le`,
  `Papers.arxiv_1310_2353.rainbowIndex_two_le_of_connected`.
- `Papers.arxiv_1310_2353.colorCode`, `Papers.arxiv_1310_2353.coloringOfCode`,
  `Papers.arxiv_1310_2353.edgeLabelingEquivColorCode`,
  `Papers.arxiv_1310_2353.IsAcceptable`, `Papers.arxiv_1310_2353.IsBLimited`,
  `Papers.arxiv_1310_2353.betaB`, `Papers.arxiv_1310_2353.maxAcceptableCount`.
- `Papers.arxiv_1310_2353.exists_rainbowSteinerTree_three_right_iff_of_card_three`,
  `Papers.arxiv_1310_2353.exists_rainbowSteinerTree_of_four_colors`,
  `Papers.arxiv_1310_2353.exists_rainbowSteinerTree_two_right`,
  `Papers.arxiv_1310_2353.exists_rainbowSteinerTree_one_right`,
  `Papers.arxiv_1310_2353.isRainbowColoring_three_of_codes_le_three_colors`,
  `Papers.arxiv_1310_2353.exists_rainbowSteinerTree_of_helper`,
  `Papers.arxiv_1310_2353.isRainbowColoring_three_of_codes_of_exists_helper`.
- `Papers.arxiv_1310_2353.claim_one`, `Papers.arxiv_1310_2353.claim_two`,
  `Papers.arxiv_1310_2353.lemma_2_1`,
  `Papers.arxiv_1310_2353.rainbowIndex_three_ge_of_mul_pred_lt`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_three_eq_of_codes`.

## Source correspondence

Corresponds to `bipartite_graph_.tex`:
- Section 1 (`lines 93–97`): `rainbowIndex_two_eq_rainbowConnectionNumber`,
  `rainbowIndex_mono_of_le`, `rainbowIndex_two_le_of_connected`.
- Section 2 (`lines 132–138`): `colorCode`, `coloringOfCode`, `edgeLabelingEquivColorCode`,
  `IsAcceptable`, `IsBLimited`, `betaB`, `maxAcceptableCount`.
- Claim 1: `claim_one`, `betaB_eq_zero_of_encard_le_one`.
- Claim 2: `claim_two`, `betaB_eq_two_of_encard_eq_two`.
- Lemma 2.1: `lemma_2_1`, `rainbowIndex_completeBipartite_two_one`,
  `rainbowIndex_completeBipartite_two_two`, `three_le_rainbowIndex_completeBipartite_two`.
- Lemma 2.2: `(1)` `exists_rainbowSteinerTree_three_right_iff_of_card_three`,
  `exists_rainbowSteinerTree_of_four_colors`; `(2)` `exists_rainbowSteinerTree_two_right`;
  `(3)` `exists_rainbowSteinerTree_one_right`.
- Helper & lower-bound tools: `rainbowIndex_three_ge_of_mul_pred_lt`,
  `isRainbowColoring_three_of_codes_le_three_colors`, `exists_rainbowSteinerTree_of_helper`,
  `isRainbowColoring_three_of_codes_of_exists_helper`,
  `rainbowIndex_completeBipartite_three_eq_of_codes`.
-/

@[expose] public section

namespace Papers.arxiv_1310_2353

open SimpleGraph

/-! ### Section 1 Preliminaries -/

section Preliminaries

/-- The $2$-rainbow index of any simple graph `G` coincides with its rainbow connection number. -/
theorem rainbowIndex_two_eq_rainbowConnectionNumber {V : Type*} (G : SimpleGraph V) :
    G.rainbowIndex 2 = G.rainbowConnectionNumber :=
  SimpleGraph.rainbowIndex_two_eq_rainbowConnectionNumber G

/-- Monotonicity of the $k$-rainbow index in `k` on a finite graph: if `j ≤ k` and
`k ≤ Fintype.card V`, then `G.rainbowIndex j ≤ G.rainbowIndex k`. -/
theorem rainbowIndex_mono_of_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Fintype.card V) : G.rainbowIndex j ≤ G.rainbowIndex k :=
  SimpleGraph.rainbowIndex_mono_k_of_finite hjk (by simpa [Nat.card_eq_fintype_card] using hk)

/-- Full chain of rainbow-index inequalities on a nontrivial finite connected graph `G` of order
`Fintype.card V` for `2 ≤ j ≤ k ≤ Fintype.card V`. -/
theorem rainbowIndex_two_le_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    (hk : k ≤ Fintype.card V) :
    1 ≤ G.rainbowIndex 2 ∧ G.rainbowIndex 2 ≤ G.rainbowIndex j ∧
      G.rainbowIndex j ≤ G.rainbowIndex k ∧
      G.rainbowIndex k ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  have h2_le : (2 : ℕ∞) ≤ ENat.card V := by
    have h2 : 2 ≤ Fintype.card V := Nat.succ_le_of_lt Fintype.one_lt_card
    simpa [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card] using h2
  refine ⟨SimpleGraph.one_le_rainbowIndex le_rfl h2_le,
    rainbowIndex_mono_of_le G hj (le_trans hjk hk), rainbowIndex_mono_of_le G hjk hk, ?_⟩
  simpa [Nat.card_eq_fintype_card] using hG.rainbowIndex_le_natCard_sub_one k

end Preliminaries

/-! ### Complete Bipartite Graph $K_{2,W}$ and Color-Code Dictionary -/

section ColorCodes

variable {W α : Type*}

/-- Canonical adjacency between `.inl i` and `.inr w` in `completeBipartiteGraph (Fin 2) W`. -/
lemma hadj_inl_inr (i : Fin 2) (w : W) :
    (completeBipartiteGraph (Fin 2) W).Adj (.inl i) (.inr w) := by simp

private lemma hadj_inr_inl (w : W) (i : Fin 2) :
    (completeBipartiteGraph (Fin 2) W).Adj (.inr w) (.inl i) := by simp

/-- Whenever `W` is nonempty, `completeBipartiteGraph (Fin 2) W` is connected. -/
theorem connected_completeBipartiteGraph_two [Nonempty W] :
    (completeBipartiteGraph (Fin 2) W).Connected := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  refine ⟨fun x y ↦ ?_⟩
  rcases x with i | w <;> rcases y with j | w'
  · exact ⟨Walk.cons (hadj_inl_inr i w₀) (Walk.cons (hadj_inr_inl w₀ j) Walk.nil)⟩
  · exact ⟨Walk.cons (hadj_inl_inr i w') Walk.nil⟩
  · exact ⟨Walk.cons (hadj_inr_inl w j) Walk.nil⟩
  · exact ⟨Walk.cons (hadj_inr_inl w 0) (Walk.cons (hadj_inl_inr 0 w') Walk.nil)⟩

/-- Any subset of the right part `Sum.inr '' S` is an independent set in
`completeBipartiteGraph (Fin 2) W`. -/
theorem isIndepSet_inr_image (S : Set W) :
    (completeBipartiteGraph (Fin 2) W).IsIndepSet (Sum.inr '' S) := by
  rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩ _ hadj; simp at hadj

private lemma isIndepSet_inr_finset (S : Finset W) :
    (completeBipartiteGraph (Fin 2) W).IsIndepSet
      ((S.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ W)) : Set (Fin 2 ⊕ W)) := by
  simpa [Finset.coe_map] using isIndepSet_inr_image (S : Set W)

/-- The color code `(c(u₀ w), c(u₁ w)) : α × α` of a vertex `w : W` under an edge labeling
`c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α`. -/
def colorCode (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (w : W) : α × α :=
  (c ⟨s(.inl 0, .inr w), hadj_inl_inr 0 w⟩, c ⟨s(.inl 1, .inr w), hadj_inl_inr 1 w⟩)

/-- Definitional formula for `colorCode`. -/
lemma colorCode_def (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (w : W) :
    colorCode c w =
      (c ⟨s(.inl 0, .inr w), hadj_inl_inr 0 w⟩, c ⟨s(.inl 1, .inr w), hadj_inl_inr 1 w⟩) := rfl

/-- Construct the edge labeling of `completeBipartiteGraph (Fin 2) W` from a color-code
assignment `f : W → α × α`. -/
def coloringOfCode (f : W → α × α) : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α :=
  EdgeLabeling.mk (fun x y h ↦ match x, y with
    | .inl i, .inr w => if i = 0 then (f w).1 else (f w).2
    | .inr w, .inl i => if i = 0 then (f w).1 else (f w).2
    | .inl _, .inl _ => False.elim (by simp at h)
    | .inr _, .inr _ => False.elim (by simp at h)) (by
    intro x y h; cases x <;> cases y <;> simp_all)

/-- Definitional expansion of `coloringOfCode` via `EdgeLabeling.mk`. -/
lemma coloringOfCode_def (f : W → α × α) :
    coloringOfCode f = EdgeLabeling.mk (fun x y h ↦ match x, y with
      | .inl i, .inr w => if i = 0 then (f w).1 else (f w).2
      | .inr w, .inl i => if i = 0 then (f w).1 else (f w).2
      | .inl _, .inl _ => False.elim (by simp at h)
      | .inr _, .inr _ => False.elim (by simp at h)) (by
      intro x y h; cases x <;> cases y <;> simp_all) := rfl

/-- Evaluation of `coloringOfCode f` on an edge `s(.inl i, .inr w)`. -/
@[simp, grind =]
theorem coloringOfCode_inl_inr (f : W → α × α) (i : Fin 2) (w : W)
    (h : (completeBipartiteGraph (Fin 2) W).Adj (.inl i) (.inr w)) :
    coloringOfCode f ⟨s(.inl i, .inr w), h⟩ = if i = 0 then (f w).1 else (f w).2 := by
  change (coloringOfCode f).get (.inl i) (.inr w) h = _; rw [coloringOfCode, EdgeLabeling.get_mk]

/-- Evaluation of `coloringOfCode f` on an edge `s(.inr w, .inl i)`. -/
@[simp, grind =]
theorem coloringOfCode_inr_inl (f : W → α × α) (w : W) (i : Fin 2)
    (h : (completeBipartiteGraph (Fin 2) W).Adj (.inr w) (.inl i)) :
    coloringOfCode f ⟨s(.inr w, .inl i), h⟩ = if i = 0 then (f w).1 else (f w).2 := by
  change (coloringOfCode f).get (.inr w) (.inl i) h = _; rw [coloringOfCode, EdgeLabeling.get_mk]

/-- Evaluation of `coloringOfCode f` on `s(.inl 0, .inr w)`. -/
theorem coloringOfCode_inl_zero_inr (f : W → α × α) (w : W)
    (h : (completeBipartiteGraph (Fin 2) W).Adj (.inl 0) (.inr w)) :
    coloringOfCode f ⟨s(.inl 0, .inr w), h⟩ = (f w).1 := by simp

/-- Evaluation of `coloringOfCode f` on `s(.inl 1, .inr w)`. -/
theorem coloringOfCode_inl_one_inr (f : W → α × α) (w : W)
    (h : (completeBipartiteGraph (Fin 2) W).Adj (.inl 1) (.inr w)) :
    coloringOfCode f ⟨s(.inl 1, .inr w), h⟩ = (f w).2 := by simp

/-- Extracting color codes from `coloringOfCode f` recovers `f`. -/
@[simp, grind =]
theorem colorCode_coloringOfCode (f : W → α × α) : colorCode (coloringOfCode f) = f := by
  funext w; ext <;> simp [colorCode]

/-- Reconstructing an edge labeling from `colorCode c` recovers `c`. -/
@[simp, grind =]
theorem coloringOfCode_colorCode (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) :
    coloringOfCode (colorCode c) = c := by
  funext ⟨e, he⟩; induction e using Sym2.ind with | _ x y =>
  rcases x with i | w <;> rcases y with j | w'
  · exact False.elim (by simp at he)
  · have hadj : (completeBipartiteGraph (Fin 2) W).Adj (.inl i) (.inr w') := he
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      exact (coloringOfCode_inl_inr (colorCode c) _ w' hadj).trans (by simp [colorCode])
  · have hadj : (completeBipartiteGraph (Fin 2) W).Adj (.inr w) (.inl j) := he
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
      refine (coloringOfCode_inr_inl (colorCode c) w _ hadj).trans ?_ <;>
      simpa [colorCode] using congrArg c (Subtype.ext Sym2.eq_swap)
  · exact False.elim (by simp at he)

/-- The canonical equivalence between edge labelings of `completeBipartiteGraph (Fin 2) W` and
color-code assignments `W → α × α`. -/
def edgeLabelingEquivColorCode :
    (completeBipartiteGraph (Fin 2) W).EdgeLabeling α ≃ (W → α × α) where
  toFun := colorCode; invFun := coloringOfCode
  left_inv := coloringOfCode_colorCode; right_inv := colorCode_coloringOfCode

@[simp] lemma edgeLabelingEquivColorCode_apply
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) :
    edgeLabelingEquivColorCode c = colorCode c := rfl

@[simp] lemma edgeLabelingEquivColorCode_symm_apply (f : W → α × α) :
    (edgeLabelingEquivColorCode (W := W) (α := α)).symm f = coloringOfCode f := rfl

/-- The vertex set `U ∪ Y` inside `Fin 2 ⊕ W` corresponding to a right-part subset `Y : Finset W`.
-/
def inducedVerts (W : Type*) (Y : Finset W) : Set (Fin 2 ⊕ W) :=
  Set.range Sum.inl ∪ Sum.inr '' (Y : Set W)

/-- Canonical graph isomorphism between `completeBipartiteGraph (Fin 2) Y` and the subgraph of
`completeBipartiteGraph (Fin 2) W` induced by `U ∪ Y`. -/
def completeBipartiteInduceIso (Y : Finset W) :
    completeBipartiteGraph (Fin 2) Y ≃g
      (completeBipartiteGraph (Fin 2) W).induce (inducedVerts W Y) where
  toFun | .inl i => ⟨.inl i, Or.inl ⟨i, rfl⟩⟩ | .inr y => ⟨.inr y.1, Or.inr ⟨y.1, y.2, rfl⟩⟩
  invFun | ⟨.inl i, _⟩ => .inl i | ⟨.inr w, hw⟩ => .inr ⟨w, by simpa [inducedVerts] using hw⟩
  left_inv x := by cases x <;> rfl
  right_inv v := by rcases v with ⟨i | w, hw⟩ <;> rfl
  map_rel_iff' := by intro a b; cases a <;> cases b <;> simp [completeBipartiteGraph_adj]

private lemma pullback_completeBipartiteInduceIso (f : W → α × α) (Y : Finset W) :
    ((coloringOfCode f).pullback (SimpleGraph.Embedding.induce (inducedVerts W Y)).toHom).pullback
      (completeBipartiteInduceIso Y).toHom = coloringOfCode (fun y : Y ↦ f y.1) := by
  funext ⟨e, he⟩; induction e using Sym2.ind with | _ x y =>
  rcases x with i | y₁ <;> rcases y with j | y₂
  · exact False.elim (by simp at he)
  · have h₁ : (completeBipartiteGraph (Fin 2) Y).Adj (.inl i) (.inr y₂) := he
    change coloringOfCode f ⟨s(.inl i, .inr y₂.1), hadj_inl_inr i y₂.1⟩ =
      coloringOfCode (fun y : Y ↦ f y.1) ⟨s(.inl i, .inr y₂), h₁⟩
    rw [coloringOfCode_inl_inr, coloringOfCode_inl_inr]
  · have h₁ : (completeBipartiteGraph (Fin 2) Y).Adj (.inr y₁) (.inl j) := he
    change coloringOfCode f ⟨s(.inr y₁.1, .inl j), hadj_inr_inl y₁.1 j⟩ =
      coloringOfCode (fun y : Y ↦ f y.1) ⟨s(.inr y₁, .inl j), h₁⟩
    rw [coloringOfCode_inr_inl, coloringOfCode_inr_inl]
  · exact False.elim (by simp at he)

private lemma pullback_completeBipartiteGraphCongr {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (f : W₂ → α × α) :
    (coloringOfCode f).pullback (completeBipartiteGraphCongr (Equiv.refl (Fin 2)) e).toHom =
      coloringOfCode (f ∘ e) := by
  funext ⟨ed, hed⟩; induction ed using Sym2.ind with | _ x y =>
  rcases x with i | w₁ <;> rcases y with j | w₂
  · exact False.elim (by simp at hed)
  · have h₁ : (completeBipartiteGraph (Fin 2) W₁).Adj (.inl i) (.inr w₂) := hed
    change coloringOfCode f ⟨s(.inl i, .inr (e w₂)), hadj_inl_inr i (e w₂)⟩ =
      coloringOfCode (f ∘ e) ⟨s(.inl i, .inr w₂), h₁⟩
    rw [coloringOfCode_inl_inr, coloringOfCode_inl_inr]; rfl
  · have h₁ : (completeBipartiteGraph (Fin 2) W₁).Adj (.inr w₁) (.inl j) := hed
    change coloringOfCode f ⟨s(.inr (e w₁), .inl j), hadj_inr_inl (e w₁) j⟩ =
      coloringOfCode (f ∘ e) ⟨s(.inr w₁, .inl j), h₁⟩
    rw [coloringOfCode_inr_inl, coloringOfCode_inr_inl]; rfl
  · exact False.elim (by simp at hed)

/-- A color-code map `f : W → α × α` is *acceptable* on `Y : Finset W` if the induced edge
labeling on the complete bipartite graph over `U ∪ Y` is a $3$-rainbow coloring. -/
def IsAcceptable (f : W → α × α) (Y : Finset W) : Prop :=
  (completeBipartiteGraph (Fin 2) Y).IsRainbowColoring 3 (coloringOfCode (fun y : Y ↦ f y.1))

/-- Definitional expansion of `IsAcceptable`. -/
lemma isAcceptable_def (f : W → α × α) (Y : Finset W) :
    IsAcceptable f Y =
      (completeBipartiteGraph (Fin 2) Y).IsRainbowColoring 3
        (coloringOfCode (fun y : Y ↦ f y.1)) := rfl

/-- Characterization of `IsAcceptable` on `completeBipartiteGraph (Fin 2) Y`. -/
theorem isAcceptable_iff_isRainbowColoring_subtype (f : W → α × α) (Y : Finset W) :
    IsAcceptable f Y ↔
      (completeBipartiteGraph (Fin 2) Y).IsRainbowColoring 3
        (coloringOfCode (fun y : Y ↦ f y.1)) := Iff.rfl

/-- Characterization of `IsAcceptable` via the induced subgraph of
`completeBipartiteGraph (Fin 2) W` on `U ∪ Y`. -/
theorem isAcceptable_iff_isRainbowColoring_induce (f : W → α × α) (Y : Finset W) :
    IsAcceptable f Y ↔
      ((completeBipartiteGraph (Fin 2) W).induce (inducedVerts W Y)).IsRainbowColoring 3
        ((coloringOfCode f).pullback
          (SimpleGraph.Embedding.induce (inducedVerts W Y)).toHom) := by
  rw [isAcceptable_iff_isRainbowColoring_subtype, ← pullback_completeBipartiteInduceIso f Y,
    Iso.isRainbowColoring_pullback_iff]

/-- On a finite type `W`, `f` is acceptable on `Finset.univ` if and only if `coloringOfCode f` is
a $3$-rainbow coloring of `completeBipartiteGraph (Fin 2) W`. -/
@[simp] theorem isAcceptable_univ_iff [Fintype W] (f : W → α × α) :
    IsAcceptable f Finset.univ ↔
      (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 (coloringOfCode f) := by
  let e : (Finset.univ : Finset W) ≃ W := Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _
  have hcomp : f ∘ e = fun y : (Finset.univ : Finset W) ↦ f y.1 := rfl
  rw [isAcceptable_iff_isRainbowColoring_subtype, ← hcomp,
    ← pullback_completeBipartiteGraphCongr e f, Iso.isRainbowColoring_pullback_iff]

/-- An edge labeling `c` of `completeBipartiteGraph (Fin 2) W` is $3$-rainbow if and only if
`colorCode c` is acceptable on `Finset.univ`. -/
theorem isRainbowColoring_iff_isAcceptable [Fintype W]
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) :
    (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 c ↔
      IsAcceptable (colorCode c) Finset.univ := by
  rw [isAcceptable_univ_iff, coloringOfCode_colorCode]

/-- Transporting `IsRainbowColoring 3` across an equivalence `e : W₁ ≃ W₂` of right parts. -/
theorem isRainbowColoring_comp_of_equiv {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (f : W₂ → α × α)
    (hacc : (completeBipartiteGraph (Fin 2) W₂).IsRainbowColoring 3 (coloringOfCode f)) :
    (completeBipartiteGraph (Fin 2) W₁).IsRainbowColoring 3 (coloringOfCode (f ∘ e)) := by
  rw [← pullback_completeBipartiteGraphCongr e f, Iso.isRainbowColoring_pullback_iff]; exact hacc

/-- Color codes `f : W → α × α` on `Y : Finset W` are *$B$-limited* if both coordinates of `f w`
belong to `B` for every `w ∈ Y`. -/
def IsBLimited (B : Set α) (f : W → α × α) (Y : Finset W) : Prop :=
  ∀ w ∈ Y, (f w).1 ∈ B ∧ (f w).2 ∈ B

/-- Definitional formula for `IsBLimited`. -/
lemma isBLimited_def (B : Set α) (f : W → α × α) (Y : Finset W) :
    IsBLimited B f Y = (∀ w ∈ Y, (f w).1 ∈ B ∧ (f w).2 ∈ B) := rfl

/-- Characterization of `IsBLimited`. -/
@[simp, grind =] theorem isBLimited_iff {B : Set α} {f : W → α × α} {Y : Finset W} :
    IsBLimited B f Y ↔ ∀ w ∈ Y, (f w).1 ∈ B ∧ (f w).2 ∈ B := Iff.rfl

/-- The set of cardinalities `t : ℕ` admitting a `B`-limited acceptable color-code assignment
`Fin t → α × α`. -/
def acceptableCounts (B : Set α) : Set ℕ :=
  {t : ℕ | ∃ f : Fin t → α × α, IsBLimited B f Finset.univ ∧ IsAcceptable f Finset.univ}

/-- Maximum number of `B`-limited acceptable color codes, valued in `ℕ∞`. -/
noncomputable def betaB (B : Set α) : ℕ∞ := ⨆ t ∈ acceptableCounts B, (t : ℕ∞)

/-- Definitional formula for `betaB`. -/
lemma betaB_def (B : Set α) : betaB B = ⨆ t ∈ acceptableCounts B, (t : ℕ∞) := rfl

/-- Natural-number maximum number of `B`-limited acceptable color codes for a finite color set
`B : Finset α`. -/
noncomputable def maxAcceptableCount (B : Finset α) : ℕ := sSup (acceptableCounts (B : Set α))

/-- Definitional formula for `maxAcceptableCount`. -/
lemma maxAcceptableCount_def (B : Finset α) :
    maxAcceptableCount B = sSup (acceptableCounts (B : Set α)) := rfl

/-- `0` is always an acceptable `B`-limited count since `Fin 2 ⊕ Fin 0` has fewer than `3`
vertices. -/
theorem zero_mem_acceptableCounts (B : Set α) : 0 ∈ acceptableCounts B := by
  refine ⟨Fin.elim0, fun w ↦ Fin.elim0 w, ?_⟩
  rw [isAcceptable_univ_iff]
  refine SimpleGraph.isRainbowColoring_of_enatCard_lt ?_ _ _
  simp only [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  norm_num

/-- Any `B`-limited acceptable `Y : Finset W` contributes `Y.card ∈ acceptableCounts B`. -/
theorem card_mem_acceptableCounts {B : Set α} {f : W → α × α} {Y : Finset W}
    (hB : IsBLimited B f Y) (hacc : IsAcceptable f Y) : Y.card ∈ acceptableCounts B := by
  let e : Fin Y.card ≃ Y := (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  refine ⟨fun i ↦ f (e i).1, fun i _ ↦ hB (e i).1 (e i).2, ?_⟩
  rw [isAcceptable_univ_iff]; exact isRainbowColoring_comp_of_equiv e (fun y : Y ↦ f y.1) hacc

/-- Every `B`-limited acceptable subset `Y : Finset W` satisfies `(Y.card : ℕ∞) ≤ betaB B`. -/
theorem card_le_betaB {B : Set α} {f : W → α × α} {Y : Finset W}
    (hB : IsBLimited B f Y) (hacc : IsAcceptable f Y) : (Y.card : ℕ∞) ≤ betaB B :=
  le_iSup_of_le Y.card (le_iSup_of_le (card_mem_acceptableCounts hB hacc) le_rfl)

/-- If `t` admits a `B`-limited acceptable code assignment, then `(t : ℕ∞) ≤ betaB B`. -/
theorem le_betaB_of_exists {B : Set α} {t : ℕ}
    (ht : ∃ f : Fin t → α × α, IsBLimited B f Finset.univ ∧ IsAcceptable f Finset.univ) :
    (t : ℕ∞) ≤ betaB B := le_iSup_of_le t (le_iSup_of_le ht le_rfl)

end ColorCodes

/-! ### Reusable Rainbow Steiner Tree Builders on $K_{2,W}$ -/

section TreeBuilders

variable {W α : Type*}

private lemma sup_isRainbow_of_ne_edges {V : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {u v : V} (h : G.Adj u v) {H : G.Subgraph} (hH : H.IsRainbow c)
    (hne : ∀ e (he : e ∈ H.edgeSet), c ⟨s(u, v), h⟩ ≠ c ⟨e, H.edgeSet_subset he⟩) :
    (G.subgraphOfAdj h ⊔ H).IsRainbow c := by
  rw [Subgraph.isRainbow_subgraphOfAdj_sup_iff]; exact ⟨hH, fun e he hc ↦ (hne e he hc).elim⟩

private lemma two_edge_isRainbow_of_ne {V : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hne : c ⟨s(u₁, v₁), h₁⟩ ≠ c ⟨s(u₂, v₂), h₂⟩) :
    (G.subgraphOfAdj h₁ ⊔ G.subgraphOfAdj h₂).IsRainbow c :=
  sup_isRainbow_of_ne_edges h₁ (Subgraph.isRainbow_subgraphOfAdj h₂ c) fun e he ↦ by
    rw [edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he; subst he; exact hne

private lemma inl_mem_bridge_verts (W : Type*) (v : W) (i : Fin 2) :
    Sum.inl i ∈ ((completeBipartiteGraph (Fin 2) W).subgraphOfAdj (hadj_inl_inr 0 v) ⊔
      (completeBipartiteGraph (Fin 2) W).subgraphOfAdj (hadj_inl_inr 1 v)).verts := by
  fin_cases i <;> simp

private lemma three_edge_steiner {V : Type*} {G : SimpleGraph V} {c : G.EdgeLabeling α}
    {S : Set V} {u₁ v₁ u₂ v₂ u₃ v₃ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃)
    (h23 : ∃ x, x ∈ (G.subgraphOfAdj h₂).verts ∧ x ∈ (G.subgraphOfAdj h₃).verts)
    (h1_23 : ∃ x, x ∈ (G.subgraphOfAdj h₁).verts ∧
      x ∈ (G.subgraphOfAdj h₂ ⊔ G.subgraphOfAdj h₃).verts)
    (hS : S ⊆ (G.subgraphOfAdj h₁ ⊔ (G.subgraphOfAdj h₂ ⊔ G.subgraphOfAdj h₃)).verts)
    (hnodup : [c ⟨s(u₁, v₁), h₁⟩, c ⟨s(u₂, v₂), h₂⟩, c ⟨s(u₃, v₃), h₃⟩].Nodup) :
    ∃ T : G.Subgraph, G.IsRainbowSteinerTree c S T := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨h12, h13⟩, h23ne⟩
  have hconn := (Subgraph.subgraphOfAdj_connected h₁).sup
    ((Subgraph.subgraphOfAdj_connected h₂).sup (Subgraph.subgraphOfAdj_connected h₃) h23) h1_23
  have hr := sup_isRainbow_of_ne_edges h₁ (two_edge_isRainbow_of_ne h₂ h₃ h23ne) fun e he ↦ by
    simp only [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.mem_union,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> assumption
  obtain ⟨T, -, hT⟩ := SimpleGraph.exists_isRainbowSteinerTree_le_of_connected hconn hS hr
  exact ⟨T, hT⟩

/-- A $2$-edge rainbow Steiner tree `{u₀ w, u₁ w}` for `{.inl 0, .inl 1, .inr w}`. -/
theorem exists_rainbowSteinerTree_pair_left
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (w : W)
    (hcol : (colorCode c w).1 ≠ (colorCode c w).2) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inl 0, .inl 1, .inr w} T := by
  let G := completeBipartiteGraph (Fin 2) W
  have h₀ : G.Adj (.inl 0) (.inr w) := hadj_inl_inr 0 w
  have h₁ : G.Adj (.inl 1) (.inr w) := hadj_inl_inr 1 w
  have hS : ({.inl 0, .inl 1, .inr w} : Set (Fin 2 ⊕ W)) ⊆
      (G.subgraphOfAdj h₀ ⊔ G.subgraphOfAdj h₁).verts := fun v hv ↦ by
    rcases hv with rfl | rfl | rfl <;> simp
  obtain ⟨T, -, hT⟩ := SimpleGraph.exists_isRainbowSteinerTree_le_of_connected
    ((Subgraph.subgraphOfAdj_connected h₀).sup (Subgraph.subgraphOfAdj_connected h₁)
      ⟨.inr w, by simp, by simp⟩) hS (two_edge_isRainbow_of_ne h₀ h₁ hcol)
  exact ⟨T, hT⟩

/-- A $2$-edge rainbow star `{u_i v₁, u_i v₂}` for `{.inl i, .inr v₁, .inr v₂}`. -/
theorem exists_rainbowSteinerTree_pair_right_same
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (i : Fin 2) {v₁ v₂ : W}
    (hcol : c ⟨s(.inl i, .inr v₁), hadj_inl_inr i v₁⟩ ≠
      c ⟨s(.inl i, .inr v₂), hadj_inl_inr i v₂⟩) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inl i, .inr v₁, .inr v₂} T := by
  let G := completeBipartiteGraph (Fin 2) W
  have h₁ : G.Adj (.inl i) (.inr v₁) := hadj_inl_inr i v₁
  have h₂ : G.Adj (.inl i) (.inr v₂) := hadj_inl_inr i v₂
  have hS : ({.inl i, .inr v₁, .inr v₂} : Set (Fin 2 ⊕ W)) ⊆
      (G.subgraphOfAdj h₁ ⊔ G.subgraphOfAdj h₂).verts := fun v hv ↦ by
    rcases hv with rfl | rfl | rfl <;> simp
  obtain ⟨T, -, hT⟩ := SimpleGraph.exists_isRainbowSteinerTree_le_of_connected
    ((Subgraph.subgraphOfAdj_connected h₁).sup (Subgraph.subgraphOfAdj_connected h₂)
      ⟨.inl i, by simp, by simp⟩) hS (two_edge_isRainbow_of_ne h₁ h₂ hcol)
  exact ⟨T, hT⟩

/-- A $3$-edge rainbow path `u_i - v₁ - u_j - v₂` for `{.inl i, .inr v₁, .inr v₂}`. -/
theorem exists_rainbowSteinerTree_path_three
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (i j : Fin 2) {v₁ v₂ : W}
    (hnodup : [c ⟨s(.inl i, .inr v₁), hadj_inl_inr i v₁⟩,
      c ⟨s(.inl j, .inr v₁), hadj_inl_inr j v₁⟩,
      c ⟨s(.inl j, .inr v₂), hadj_inl_inr j v₂⟩].Nodup) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inl i, .inr v₁, .inr v₂} T :=
  three_edge_steiner (hadj_inl_inr i v₁) (hadj_inl_inr j v₁) (hadj_inl_inr j v₂)
    ⟨.inl j, by simp, by simp⟩ ⟨.inr v₁, by simp, by simp⟩
    (fun v hv ↦ by rcases hv with rfl | rfl | rfl <;> simp) hnodup

/-- A $3$-edge rainbow star `{u_i v₁, u_i v₂, u_i v₃}` for `{.inr v₁, .inr v₂, .inr v₃}`. -/
theorem exists_rainbowSteinerTree_star_three
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (i : Fin 2) {v₁ v₂ v₃ : W}
    (hnodup : [c ⟨s(.inl i, .inr v₁), hadj_inl_inr i v₁⟩,
      c ⟨s(.inl i, .inr v₂), hadj_inl_inr i v₂⟩,
      c ⟨s(.inl i, .inr v₃), hadj_inl_inr i v₃⟩].Nodup) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inr v₁, .inr v₂, .inr v₃} T :=
  three_edge_steiner (hadj_inl_inr i v₁) (hadj_inl_inr i v₂) (hadj_inl_inr i v₃)
    ⟨.inl i, by simp, by simp⟩ ⟨.inl i, by simp, by simp⟩
    (fun v hv ↦ by rcases hv with rfl | rfl | rfl <;> simp) hnodup

/-- A $4$-edge rainbow tree `{u_{i₁} v₁, u_{i₂} v₂, u₀ v₃, u₁ v₃}` bridging `U` through `v₃`,
spanning `{.inr v₁, .inr v₂, .inr v₃}`. -/
theorem exists_rainbowSteinerTree_bridge_four
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (i₁ i₂ : Fin 2) {v₁ v₂ v₃ : W}
    (hnodup : [c ⟨s(.inl i₁, .inr v₁), hadj_inl_inr i₁ v₁⟩,
      c ⟨s(.inl i₂, .inr v₂), hadj_inl_inr i₂ v₂⟩,
      c ⟨s(.inl 0, .inr v₃), hadj_inl_inr 0 v₃⟩,
      c ⟨s(.inl 1, .inr v₃), hadj_inl_inr 1 v₃⟩].Nodup) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inr v₁, .inr v₂, .inr v₃} T := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  let G := completeBipartiteGraph (Fin 2) W
  have e₁ : G.Adj (.inl i₁) (.inr v₁) := hadj_inl_inr i₁ v₁
  have e₂ : G.Adj (.inl i₂) (.inr v₂) := hadj_inl_inr i₂ v₂
  have e₃ : G.Adj (.inl 0) (.inr v₃) := hadj_inl_inr 0 v₃
  have e₄ : G.Adj (.inl 1) (.inr v₃) := hadj_inl_inr 1 v₃
  let H₃₄ := G.subgraphOfAdj e₃ ⊔ G.subgraphOfAdj e₄
  let H₂₃₄ := G.subgraphOfAdj e₂ ⊔ H₃₄
  have hconn := (Subgraph.subgraphOfAdj_connected e₁).sup
    ((Subgraph.subgraphOfAdj_connected e₂).sup
      ((Subgraph.subgraphOfAdj_connected e₃).sup (Subgraph.subgraphOfAdj_connected e₄)
        ⟨.inr v₃, by simp, by simp⟩) ⟨.inl i₂, by simp, inl_mem_bridge_verts W v₃ i₂⟩)
    ⟨.inl i₁, by simp, Or.inr (inl_mem_bridge_verts W v₃ i₁)⟩
  have hS : ({.inr v₁, .inr v₂, .inr v₃} : Set (Fin 2 ⊕ W)) ⊆
      (G.subgraphOfAdj e₁ ⊔ H₂₃₄).verts := fun v hv ↦ by
    rcases hv with rfl | rfl | rfl <;> simp [H₂₃₄, H₃₄]
  have hr₂₃₄ := sup_isRainbow_of_ne_edges e₂ (two_edge_isRainbow_of_ne e₃ e₄ h34) fun e he ↦ by
    simp only [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.mem_union,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> assumption
  have hr := sup_isRainbow_of_ne_edges e₁ hr₂₃₄ fun e he ↦ by
    simp only [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.mem_union,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> assumption
  obtain ⟨T, -, hT⟩ := SimpleGraph.exists_isRainbowSteinerTree_le_of_connected hconn hS hr
  exact ⟨T, hT⟩

/-- A $5$-edge rainbow tree `{u_{i₁} v₁, u_{i₂} v₂, u_{i₃} v₃, u₀ w_h, u₁ w_h}` bridging `U`
through a helper vertex `w_h`, spanning `{.inr v₁, .inr v₂, .inr v₃}`. -/
theorem exists_rainbowSteinerTree_helper_five
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (i₁ i₂ i₃ : Fin 2)
    {v₁ v₂ v₃ w_h : W}
    (hnodup : [c ⟨s(.inl i₁, .inr v₁), hadj_inl_inr i₁ v₁⟩,
      c ⟨s(.inl i₂, .inr v₂), hadj_inl_inr i₂ v₂⟩,
      c ⟨s(.inl i₃, .inr v₃), hadj_inl_inr i₃ v₃⟩,
      c ⟨s(.inl 0, .inr w_h), hadj_inl_inr 0 w_h⟩,
      c ⟨s(.inl 1, .inr w_h), hadj_inl_inr 1 w_h⟩].Nodup) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inr v₁, .inr v₂, .inr v₃} T := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
  let G := completeBipartiteGraph (Fin 2) W
  have e₁ : G.Adj (.inl i₁) (.inr v₁) := hadj_inl_inr i₁ v₁
  have e₂ : G.Adj (.inl i₂) (.inr v₂) := hadj_inl_inr i₂ v₂
  have e₃ : G.Adj (.inl i₃) (.inr v₃) := hadj_inl_inr i₃ v₃
  have e₄ : G.Adj (.inl 0) (.inr w_h) := hadj_inl_inr 0 w_h
  have e₅ : G.Adj (.inl 1) (.inr w_h) := hadj_inl_inr 1 w_h
  let H₄₅ := G.subgraphOfAdj e₄ ⊔ G.subgraphOfAdj e₅
  let H₃₄₅ := G.subgraphOfAdj e₃ ⊔ H₄₅
  let H₂₃₄₅ := G.subgraphOfAdj e₂ ⊔ H₃₄₅
  have hconn₃₄₅ := (Subgraph.subgraphOfAdj_connected e₃).sup
    ((Subgraph.subgraphOfAdj_connected e₄).sup (Subgraph.subgraphOfAdj_connected e₅)
      ⟨.inr w_h, by simp, by simp⟩) ⟨.inl i₃, by simp, inl_mem_bridge_verts W w_h i₃⟩
  have hconn := (Subgraph.subgraphOfAdj_connected e₁).sup
    ((Subgraph.subgraphOfAdj_connected e₂).sup hconn₃₄₅
      ⟨.inl i₂, by simp, Or.inr (inl_mem_bridge_verts W w_h i₂)⟩)
    ⟨.inl i₁, by simp, Or.inr (Or.inr (inl_mem_bridge_verts W w_h i₁))⟩
  have hS : ({.inr v₁, .inr v₂, .inr v₃} : Set (Fin 2 ⊕ W)) ⊆
      (G.subgraphOfAdj e₁ ⊔ H₂₃₄₅).verts := fun v hv ↦ by
    rcases hv with rfl | rfl | rfl <;> simp [H₂₃₄₅, H₃₄₅, H₄₅]
  have hr₃₄₅ := sup_isRainbow_of_ne_edges e₃ (two_edge_isRainbow_of_ne e₄ e₅ h45) fun e he ↦ by
    simp only [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.mem_union,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> assumption
  have hr₂₃₄₅ := sup_isRainbow_of_ne_edges e₂ hr₃₄₅ fun e he ↦ by
    simp only [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.mem_union,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hr := sup_isRainbow_of_ne_edges e₁ hr₂₃₄₅ fun e he ↦ by
    simp only [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.mem_union,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨T, -, hT⟩ := SimpleGraph.exists_isRainbowSteinerTree_le_of_connected hconn hS hr
  exact ⟨T, hT⟩

end TreeBuilders

/-! ### Rainbow $S$-Tree Characterizations and $5$-Edge Helper Criterion -/

section SteinerCriteria

variable {W α : Type*}

/-- Forward direction for $|S \cap W| = 3$: if the three edges from a single `u_i` to
`v₁, v₂, v₃` have pairwise distinct colors, then `{.inr v₁, .inr v₂, .inr v₃}` admits a rainbow
Steiner tree. -/
theorem exists_rainbowSteinerTree_three_right_of_star
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) {v₁ v₂ v₃ : W}
    (hstar : ∃ i : Fin 2,
      c ⟨s(.inl i, .inr v₁), hadj_inl_inr i v₁⟩ ≠
        c ⟨s(.inl i, .inr v₂), hadj_inl_inr i v₂⟩ ∧
      c ⟨s(.inl i, .inr v₁), hadj_inl_inr i v₁⟩ ≠
        c ⟨s(.inl i, .inr v₃), hadj_inl_inr i v₃⟩ ∧
      c ⟨s(.inl i, .inr v₂), hadj_inl_inr i v₂⟩ ≠
        c ⟨s(.inl i, .inr v₃), hadj_inl_inr i v₃⟩) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inr v₁, .inr v₂, .inr v₃} T := by
  obtain ⟨i, h12, h13, h23⟩ := hstar
  exact exists_rainbowSteinerTree_star_three c i (by simp [h12, h13, h23])

/-- Equivalence for $|S \cap W| = 3$ on a $3$-color palette: `{.inr v₁, .inr v₂, .inr v₃}` admits
a rainbow Steiner tree if and only if some `u_i` sends pairwise distinct colors to `v₁, v₂, v₃`. -/
theorem exists_rainbowSteinerTree_three_right_iff_of_card_three [Fintype α]
    (hcard : Fintype.card α = 3) (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α)
    {v₁ v₂ v₃ : W} (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) :
    (∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inr v₁, .inr v₂, .inr v₃} T) ↔
      ∃ i : Fin 2,
        c ⟨s(.inl i, .inr v₁), hadj_inl_inr i v₁⟩ ≠
          c ⟨s(.inl i, .inr v₂), hadj_inl_inr i v₂⟩ ∧
        c ⟨s(.inl i, .inr v₁), hadj_inl_inr i v₁⟩ ≠
          c ⟨s(.inl i, .inr v₃), hadj_inl_inr i v₃⟩ ∧
        c ⟨s(.inl i, .inr v₂), hadj_inl_inr i v₂⟩ ≠
          c ⟨s(.inl i, .inr v₃), hadj_inl_inr i v₃⟩ := by
  refine ⟨?_, exists_rainbowSteinerTree_three_right_of_star c⟩
  rintro ⟨T, hT⟩
  have hfin : T.verts.Finite := hT.isRainbowTree.finite_verts
  have hle4 : T.verts.ncard ≤ 4 := by
    simpa [hcard] using hT.isRainbowTree.ncard_verts_le_fintypeCard_add_one
  have hv₁ : (Sum.inr v₁ : Fin 2 ⊕ W) ∈ T.verts := hT.subset_verts (by simp)
  have hv₂ : (Sum.inr v₂ : Fin 2 ⊕ W) ∈ T.verts := hT.subset_verts (by simp)
  have hv₃ : (Sum.inr v₃ : Fin 2 ⊕ W) ∈ T.verts := hT.subset_verts (by simp)
  obtain ⟨p₁₂⟩ := hT.connected.coe ⟨.inr v₁, hv₁⟩ ⟨.inr v₂, hv₂⟩
  have hex_inl : ∃ i : Fin 2, (Sum.inl i : Fin 2 ⊕ W) ∈ T.verts := by
    cases p₁₂ with
    | nil => exact False.elim (h₁₂ rfl)
    | @cons _ z _ hadj _ =>
      have hadjG := T.adj_sub hadj
      rcases z with ⟨i | w, hz⟩
      · exact ⟨i, hz⟩
      · exact False.elim (by simp at hadjG)
  obtain ⟨i, hi⟩ := hex_inl
  have huniq_inl : ∀ j : Fin 2, j ≠ i → (Sum.inl j : Fin 2 ⊕ W) ∉ T.verts := by
    intro j hji hj
    have hU5_card : ({.inl i, .inl j, .inr v₁, .inr v₂, .inr v₃} : Set (Fin 2 ⊕ W)).ncard = 5 := by
      rw [Set.ncard_insert_of_notMem (by simp [hji.symm]), Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp [h₁₂, h₁₃]),
        Set.ncard_insert_of_notMem (by simp [h₂₃]), Set.ncard_singleton]
    have h5le : 5 ≤ T.verts.ncard := hU5_card ▸ Set.ncard_le_ncard (fun x hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) hfin
    omega
  have hadj_of_mem : ∀ w : W, (Sum.inr w : Fin 2 ⊕ W) ∈ T.verts → T.Adj (.inl i) (.inr w) := by
    intro w hw; obtain ⟨q⟩ := hT.connected.coe ⟨.inr w, hw⟩ ⟨.inl i, hi⟩
    cases q with
    | @cons _ z _ hadj _ =>
      have hadjG := T.adj_sub hadj
      rcases z with ⟨k | w', hz⟩
      · by_cases hki : k = i
        · subst hki; exact hadj.symm
        · exact False.elim (huniq_inl k hki hz)
      · exact False.elim (by simp at hadjG)
  have hne_adj : ∀ {x y : W}, x ≠ y → T.Adj (.inl i) (.inr x) → T.Adj (.inl i) (.inr y) →
      c ⟨s(.inl i, .inr x), hadj_inl_inr i x⟩ ≠ c ⟨s(.inl i, .inr y), hadj_inl_inr i y⟩ := by
    intro x y hxy hx hy hc
    rcases Sym2.eq_iff.mp (hT.isRainbow.eq_of_adj hx hy hc) with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxy (Sum.inr.inj h)
    · exact Sum.inl_ne_inr h
  exact ⟨i, hne_adj h₁₂ (hadj_of_mem v₁ hv₁) (hadj_of_mem v₂ hv₂),
    hne_adj h₁₃ (hadj_of_mem v₁ hv₁) (hadj_of_mem v₃ hv₃),
    hne_adj h₂₃ (hadj_of_mem v₂ hv₂) (hadj_of_mem v₃ hv₃)⟩

/-- Specialized form of the $3$-color $|S \cap W| = 3$ equivalence for `coloringOfCode f`. -/
theorem exists_rainbowSteinerTree_three_right_coloringOfCode_iff [Fintype α]
    (hcard : Fintype.card α = 3) (f : W → α × α) {v₁ v₂ v₃ : W}
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) :
    (∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree (coloringOfCode f)
        {.inr v₁, .inr v₂, .inr v₃} T) ↔
      ((f v₁).1 ≠ (f v₂).1 ∧ (f v₁).1 ≠ (f v₃).1 ∧ (f v₂).1 ≠ (f v₃).1) ∨
        ((f v₁).2 ≠ (f v₂).2 ∧ (f v₁).2 ≠ (f v₃).2 ∧ (f v₂).2 ≠ (f v₃).2) := by
  rw [exists_rainbowSteinerTree_three_right_iff_of_card_three hcard (coloringOfCode f) h₁₂ h₁₃ h₂₃]
  constructor
  · rintro ⟨i, h⟩; fin_cases i <;> [left; right] <;> simpa using h
  · rintro (h | h) <;> [exact ⟨0, by simpa using h⟩; exact ⟨1, by simpa using h⟩]

private lemma pairwise_ne_of_ncard_three {x y z : α}
    (h3 : ({x, y, z} : Set α).ncard = 3) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩
  · intro hxy; subst hxy
    have hle : ({x, z} : Set α).ncard ≤ 2 := (Set.ncard_insert_le x {z}).trans (by simp)
    rw [show ({x, x, z} : Set α) = {x, z} from by ext a; simp only [Set.mem_insert_iff]; tauto]
      at h3; omega
  · intro hxz; subst hxz
    have hle : ({y, x} : Set α).ncard ≤ 2 := (Set.ncard_insert_le y {x}).trans (by simp)
    rw [show ({x, y, x} : Set α) = {y, x} from by ext a; simp only [Set.mem_insert_iff]; tauto]
      at h3; omega
  · intro hyz; subst hyz
    have hle : ({x, y} : Set α).ncard ≤ 2 := (Set.ncard_insert_le x {y}).trans (by simp)
    rw [show ({x, y, y} : Set α) = {x, y} from by ext a; simp only [Set.mem_insert_iff]; tauto]
      at h3; omega

private lemma four_colors_bridge_perm (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α)
    {v₁ v₂ v₃ w₁ w₂ w₃ : W}
    (hS : ({.inr w₁, .inr w₂, .inr w₃} : Set (Fin 2 ⊕ W)) = {.inr v₁, .inr v₂, .inr v₃})
    (ha₁ : (colorCode c w₁).1 = (colorCode c w₂).1) (ha₂₃ : (colorCode c w₂).1 ≠ (colorCode c w₃).1)
    (hA : ({(colorCode c w₁).1, (colorCode c w₂).1, (colorCode c w₃).1} : Set α) =
      {(colorCode c v₁).1, (colorCode c v₂).1, (colorCode c v₃).1})
    (hB : ({(colorCode c w₁).2, (colorCode c w₂).2, (colorCode c w₃).2} : Set α) =
      {(colorCode c v₁).2, (colorCode c v₂).2, (colorCode c v₃).2})
    (hB2 : ({(colorCode c v₁).2, (colorCode c v₂).2, (colorCode c v₃).2} : Set α).ncard = 2)
    (hdisj : Disjoint
      ({(colorCode c v₁).1, (colorCode c v₂).1, (colorCode c v₃).1} : Set α)
      ({(colorCode c v₁).2, (colorCode c v₂).2, (colorCode c v₃).2} : Set α)) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inr v₁, .inr v₂, .inr v₃} T := by
  rw [← hS]; rw [← hB] at hB2; rw [← hA, ← hB] at hdisj
  set a₁ := (colorCode c w₁).1; set a₂ := (colorCode c w₂).1; set a₃ := (colorCode c w₃).1
  set b₁ := (colorCode c w₁).2; set b₂ := (colorCode c w₂).2; set b₃ := (colorCode c w₃).2
  have ha_ne_b : ∀ x ∈ ({a₁, a₂, a₃} : Set α), ∀ y ∈ ({b₁, b₂, b₃} : Set α), x ≠ y :=
    fun x hx y hy hxy ↦ Set.disjoint_left.mp hdisj hx (hxy ▸ hy)
  have hb_or : b₁ ≠ b₃ ∨ b₂ ≠ b₃ := by
    by_contra hboth; push Not at hboth
    rw [show ({b₁, b₂, b₃} : Set α) = {b₃} from by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hboth.1, hboth.2]; tauto,
      Set.ncard_singleton] at hB2; omega
  rcases hb_or with hb₁₃ | hb₂₃
  · refine exists_rainbowSteinerTree_bridge_four c 1 0 (v₁ := w₁) (v₂ := w₂) (v₃ := w₃) ?_
    simpa [a₂, a₃, b₁, b₃, colorCode] using
      And.intro (And.intro (ha_ne_b a₂ (by simp) b₁ (by simp)).symm
        (And.intro (ha_ne_b a₃ (by simp) b₁ (by simp)).symm hb₁₃))
        (And.intro (And.intro ha₂₃ (ha_ne_b a₂ (by simp) b₃ (by simp)))
          (ha_ne_b a₃ (by simp) b₃ (by simp)))
  · refine exists_rainbowSteinerTree_bridge_four c 0 1 (v₁ := w₁) (v₂ := w₂) (v₃ := w₃) ?_
    simpa [a₁, a₃, b₂, b₃, colorCode] using
      And.intro (And.intro (ha_ne_b a₁ (by simp) b₂ (by simp))
        (And.intro (show a₁ ≠ a₃ from ha₁.symm ▸ ha₂₃) (ha_ne_b a₁ (by simp) b₃ (by simp))))
        (And.intro (And.intro (ha_ne_b a₃ (by simp) b₂ (by simp)).symm hb₂₃)
          (ha_ne_b a₃ (by simp) b₃ (by simp)))

/-- Sufficient criterion for $|S \cap W| = 3$: if the three color codes of `v₁, v₂, v₃` use
at least `4` distinct colors, then `{.inr v₁, .inr v₂, .inr v₃}` admits a rainbow Steiner tree. -/
theorem exists_rainbowSteinerTree_of_four_colors
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) {v₁ v₂ v₃ : W}
    (hfour : 4 ≤ ({(colorCode c v₁).1, (colorCode c v₁).2, (colorCode c v₂).1,
      (colorCode c v₂).2, (colorCode c v₃).1, (colorCode c v₃).2} : Set α).ncard) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inr v₁, .inr v₂, .inr v₃} T := by
  set a₁ := (colorCode c v₁).1; set b₁ := (colorCode c v₁).2
  set a₂ := (colorCode c v₂).1; set b₂ := (colorCode c v₂).2
  set a₃ := (colorCode c v₃).1; set b₃ := (colorCode c v₃).2
  let A : Set α := {a₁, a₂, a₃}; let B : Set α := {b₁, b₂, b₃}
  have hAfin : A.Finite := Set.toFinite _; have hBfin : B.Finite := Set.toFinite _
  have hA_le : A.ncard ≤ 3 :=
    (Set.ncard_insert_le a₁ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le a₂ _).trans (by simp)) 1)
  have hB_le : B.ncard ≤ 3 :=
    (Set.ncard_insert_le b₁ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le b₂ _).trans (by simp)) 1)
  rw [← show A ∪ B = {a₁, b₁, a₂, b₂, a₃, b₃} from by
    ext x; simp only [A, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    at hfour
  by_cases hA3 : A.ncard = 3
  · obtain ⟨h12, h13, h23⟩ := pairwise_ne_of_ncard_three hA3
    simp only [a₁, a₂, a₃, colorCode] at h12 h13 h23
    exact exists_rainbowSteinerTree_three_right_of_star c ⟨0, h12, h13, h23⟩
  · by_cases hB3 : B.ncard = 3
    · obtain ⟨h12, h13, h23⟩ := pairwise_ne_of_ncard_three hB3
      simp only [b₁, b₂, b₃, colorCode] at h12 h13 h23
      exact exists_rainbowSteinerTree_three_right_of_star c ⟨1, h12, h13, h23⟩
    · have hunion := Set.ncard_union_add_ncard_inter A B hAfin hBfin
      have hA2 : A.ncard = 2 := by omega
      have hB2 : B.ncard = 2 := by omega
      have hdisj : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr
        ((Set.ncard_eq_zero (hAfin.inter_of_left B)).mp (by omega))
      by_cases ha12 : a₁ = a₂
      · by_cases ha23 : a₂ = a₃
        · exfalso
          rw [show A = {a₃} from by
            ext x; simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, ha12, ha23]; tauto,
            Set.ncard_singleton] at hA2; omega
        · exact four_colors_bridge_perm c rfl ha12 ha23 rfl rfl hB2 hdisj
      · by_cases ha13 : a₁ = a₃
        · exact four_colors_bridge_perm c
            (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
            ha13 (show a₃ ≠ a₂ from ha13 ▸ ha12)
            (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
            (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hB2 hdisj
        · have ha23 : a₂ = a₃ := by
            by_contra hne
            have h3 : A.ncard = 3 := by
              rw [Set.ncard_insert_of_notMem (by simp [ha12, ha13]),
                Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
            omega
          exact four_colors_bridge_perm c
            (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
            ha23 (Ne.symm ha13)
            (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
            (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hB2 hdisj

/-- `Finset` form of the $4$-color $|S \cap W| = 3$ criterion. -/
theorem exists_rainbowSteinerTree_of_four_colors_finset [DecidableEq α]
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) {v₁ v₂ v₃ : W}
    (hfour : 4 ≤ ({(colorCode c v₁).1, (colorCode c v₁).2, (colorCode c v₂).1,
      (colorCode c v₂).2, (colorCode c v₃).1, (colorCode c v₃).2} : Finset α).card) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inr v₁, .inr v₂, .inr v₃} T :=
  exists_rainbowSteinerTree_of_four_colors c (by
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.ncard_coe_finset] using
      (by simpa [← Set.ncard_coe_finset] using hfour))

/-- `coloringOfCode` form of the $4$-color $|S \cap W| = 3$ criterion. -/
theorem exists_rainbowSteinerTree_coloringOfCode_of_four_colors (f : W → α × α) {v₁ v₂ v₃ : W}
    (hfour : 4 ≤ ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2, (f v₃).1, (f v₃).2} :
      Set α).ncard) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree (coloringOfCode f)
        {.inr v₁, .inr v₂, .inr v₃} T :=
  exists_rainbowSteinerTree_of_four_colors (coloringOfCode f) (by simpa using hfour)

/-- Criterion for $|S \cap W| = 2$: if either both coordinates of the two color codes differ or
at least `3` colors appear in the two codes, then `{.inl i, .inr v₁, .inr v₂}` admits a rainbow
Steiner tree. -/
theorem exists_rainbowSteinerTree_two_right
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (i : Fin 2) {v₁ v₂ : W}
    (hc : ((colorCode c v₁).1 ≠ (colorCode c v₂).1 ∧ (colorCode c v₁).2 ≠ (colorCode c v₂).2) ∨
      3 ≤ ({(colorCode c v₁).1, (colorCode c v₁).2,
        (colorCode c v₂).1, (colorCode c v₂).2} : Set α).ncard) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inl i, .inr v₁, .inr v₂} T := by
  by_cases hsame :
      c ⟨s(.inl i, .inr v₁), hadj_inl_inr i v₁⟩ ≠ c ⟨s(.inl i, .inr v₂), hadj_inl_inr i v₂⟩
  · exact exists_rainbowSteinerTree_pair_right_same c i hsame
  · push Not at hsame
    have h3 : 3 ≤ ({(colorCode c v₁).1, (colorCode c v₁).2,
        (colorCode c v₂).1, (colorCode c v₂).2} : Set α).ncard := by
      rcases hc with hdiff | h3
      · exfalso; fin_cases i <;> [exact hdiff.1 hsame; exact hdiff.2 hsame]
      · exact h3
    fin_cases i
    · have h_eq : ({(colorCode c v₁).1, (colorCode c v₁).2, (colorCode c v₂).1,
          (colorCode c v₂).2} : Set α) =
          {(colorCode c v₁).1, (colorCode c v₁).2, (colorCode c v₂).2} := by
        ext x; have heq1 : (colorCode c v₁).1 = (colorCode c v₂).1 := hsame
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, heq1]; tauto
      have hle : ({(colorCode c v₁).1, (colorCode c v₁).2, (colorCode c v₂).2} :
          Set α).ncard ≤ 3 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1)
      obtain ⟨h12, h13, h23⟩ := pairwise_ne_of_ncard_three (le_antisymm hle (h_eq ▸ h3))
      simp only [colorCode] at h12 h13 h23
      exact exists_rainbowSteinerTree_path_three c 0 1 (by simp [h12, h13, h23])
    · have h_eq : ({(colorCode c v₁).1, (colorCode c v₁).2, (colorCode c v₂).1,
          (colorCode c v₂).2} : Set α) =
          {(colorCode c v₁).2, (colorCode c v₁).1, (colorCode c v₂).1} := by
        ext x; have heq2 : (colorCode c v₁).2 = (colorCode c v₂).2 := hsame
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, heq2]; tauto
      have hle : ({(colorCode c v₁).2, (colorCode c v₁).1, (colorCode c v₂).1} :
          Set α).ncard ≤ 3 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1)
      obtain ⟨h12, h13, h23⟩ := pairwise_ne_of_ncard_three (le_antisymm hle (h_eq ▸ h3))
      simp only [colorCode] at h12 h13 h23
      exact exists_rainbowSteinerTree_path_three c 1 0 (by simp [h12, h13, h23])

/-- Criterion for $|S \cap W| = 2$ when codes are off-diagonal and distinct. -/
theorem exists_rainbowSteinerTree_two_right_of_ne_of_ne (f : W → α × α) (i : Fin 2)
    {v₁ v₂ : W} (hd₁ : (f v₁).1 ≠ (f v₁).2) (hd₂ : (f v₂).1 ≠ (f v₂).2) (hne : f v₁ ≠ f v₂) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree (coloringOfCode f)
        {.inl i, .inr v₁, .inr v₂} T := by
  refine exists_rainbowSteinerTree_two_right (coloringOfCode f) i ?_
  by_cases h1 : (f v₁).1 = (f v₂).1
  · right
    have h2 : (f v₁).2 ≠ (f v₂).2 := fun h ↦ hne (Prod.ext h1 h)
    have heq : ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2} : Set α) =
        {(f v₁).1, (f v₁).2, (f v₂).2} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h1]; tauto
    simpa [heq] using le_of_eq (by
      rw [Set.ncard_insert_of_notMem (by simp [hd₁, h1 ▸ hd₂]),
        Set.ncard_insert_of_notMem (by simp [h2]), Set.ncard_singleton] :
      ({(f v₁).1, (f v₁).2, (f v₂).2} : Set α).ncard = 3).symm
  · by_cases h2 : (f v₁).2 = (f v₂).2
    · right
      have heq : ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2} : Set α) =
          {(f v₁).1, (f v₂).1, (f v₁).2} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h2]; tauto
      simpa [heq] using le_of_eq (by
        rw [Set.ncard_insert_of_notMem (by simp [h1, hd₁]),
          Set.ncard_insert_of_notMem (by simp [h2 ▸ hd₂]), Set.ncard_singleton] :
        ({(f v₁).1, (f v₂).1, (f v₁).2} : Set α).ncard = 3).symm
    · left; simpa using And.intro h1 h2

/-- Criterion for $|S \cap W| = 1$: if `(colorCode c v).1 ≠ (colorCode c v).2`, then
`{.inl 0, .inl 1, .inr v}` admits a rainbow Steiner tree. -/
theorem exists_rainbowSteinerTree_one_right
    (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) (v : W)
    (hc : (colorCode c v).1 ≠ (colorCode c v).2) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inl 0, .inl 1, .inr v} T :=
  exists_rainbowSteinerTree_pair_left c v hc

private lemma finset_card_three_split_one_left {S : Finset (Fin 2 ⊕ W)} (hS : S.card = 3)
    {i j : Fin 2} (hij : i ≠ j) (hi : (.inl i : Fin 2 ⊕ W) ∈ S)
    (hj : (.inl j : Fin 2 ⊕ W) ∉ S) :
    ∃ v₁ v₂ : W, v₁ ≠ v₂ ∧ (S : Set (Fin 2 ⊕ W)) = {.inl i, .inr v₁, .inr v₂} := by
  classical
  obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hi, hS])
  have hxS : x ∈ S.erase (.inl i) := hxy_eq ▸ by simp
  have hyS : y ∈ S.erase (.inl i) := hxy_eq ▸ by simp
  have hxi : x ≠ .inl i := (Finset.mem_erase.mp hxS).1
  have hyi : y ≠ .inl i := (Finset.mem_erase.mp hyS).1
  have hxj : x ≠ .inl j := fun h ↦ hj (h ▸ Finset.erase_subset _ _ hxS)
  have hyj : y ≠ .inl j := fun h ↦ hj (h ▸ Finset.erase_subset _ _ hyS)
  have eq_inl_or : ∀ k : Fin 2, k = i ∨ k = j := fun k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases x with a | v₁ <;> rcases y with b | v₂
  · rcases eq_inl_or a with rfl | rfl <;> contradiction
  · rcases eq_inl_or a with rfl | rfl <;> contradiction
  · rcases eq_inl_or b with rfl | rfl <;> contradiction
  · refine ⟨v₁, v₂, fun h ↦ hxy (congrArg Sum.inr h), ?_⟩
    ext z; simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, ?_⟩
    · by_cases hzi : z = .inl i
      · exact Or.inl hzi
      · right; have hz' : z ∈ S.erase (.inl i) := Finset.mem_erase.mpr ⟨hzi, hz⟩
        rw [hxy_eq, Finset.mem_insert, Finset.mem_singleton] at hz'; exact hz'
    · rintro (rfl | rfl | rfl) <;>
        [exact hi; exact Finset.erase_subset _ _ hxS; exact Finset.erase_subset _ _ hyS]

/-- Case-split characterization of $3$-rainbow colorings of `completeBipartiteGraph (Fin 2) W` by
the intersection size `|S ∩ W| ∈ {1, 2, 3}`. -/
theorem isRainbowColoring_three_iff_cases (c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α) :
    (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 c ↔
      (∀ v : W, ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
        (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inl 0, .inl 1, .inr v} T) ∧
      (∀ (i : Fin 2) (v₁ v₂ : W), v₁ ≠ v₂ →
        ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
          (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c {.inl i, .inr v₁, .inr v₂} T) ∧
      (∀ (v₁ v₂ v₃ : W), v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
          (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree c
            {.inr v₁, .inr v₂, .inr v₃} T) := by
  classical
  constructor
  · intro hc
    refine ⟨fun v ↦ ?_, fun i v₁ v₂ hv ↦ ?_, fun v₁ v₂ v₃ h12 h13 h23 ↦ ?_⟩
    · simpa using hc {.inl 0, .inl 1, .inr v}
        (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair Sum.inl_ne_inr])
    · simpa using hc {.inl i, .inr v₁, .inr v₂}
        (by rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_pair (fun h ↦ hv (Sum.inr.inj h))])
    · simpa using hc {.inr v₁, .inr v₂, .inr v₃}
        (by rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair (fun h ↦ h23 (Sum.inr.inj h))])
  · rintro ⟨h1, h2, h3⟩ S hS
    by_cases hl0 : (.inl 0 : Fin 2 ⊕ W) ∈ S <;> by_cases hl1 : (.inl 1 : Fin 2 ⊕ W) ∈ S
    · have hm : (.inl 1 : Fin 2 ⊕ W) ∈ S.erase (.inl 0) :=
        Finset.mem_erase.mpr ⟨(by decide : (1 : Fin 2) ≠ 0) ∘ Sum.inl.inj, hl1⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem hl0, hS])
      have hx_mem : x ∈ (S.erase (.inl 0)).erase (.inl 1) := hx ▸ Finset.mem_singleton_self x
      have hx0 : x ≠ .inl 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
      have hx1 : x ≠ .inl 1 := (Finset.mem_erase.mp hx_mem).1
      rcases x with i | w
      · fin_cases i <;> contradiction
      · have hS_eq : (S : Set (Fin 2 ⊕ W)) = {.inl 0, .inl 1, .inr w} := by
          ext z; simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun hz ↦ ?_, ?_⟩
          · by_cases hz0 : z = .inl 0; · exact Or.inl hz0
            · by_cases hz1 : z = .inl 1; · exact Or.inr (Or.inl hz1)
              · right; right; have hz' : z ∈ (S.erase (.inl 0)).erase (.inl 1) :=
                  Finset.mem_erase.mpr ⟨hz1, Finset.mem_erase.mpr ⟨hz0, hz⟩⟩
                rw [hx, Finset.mem_singleton] at hz'; exact hz'
          · rintro (rfl | rfl | rfl) <;>
              [exact hl0; exact hl1; exact Finset.erase_subset _ _ (Finset.erase_subset _ _ hx_mem)]
        rw [hS_eq]; exact h1 w
    · obtain ⟨v₁, v₂, hv, hS_eq⟩ := finset_card_three_split_one_left hS Fin.zero_ne_one hl0 hl1
      rw [hS_eq]; exact h2 0 v₁ v₂ hv
    · obtain ⟨v₁, v₂, hv, hS_eq⟩ :=
        finset_card_three_split_one_left hS (by decide : (1 : Fin 2) ≠ 0) hl1 hl0
      rw [hS_eq]; exact h2 1 v₁ v₂ hv
    · obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp hS
      have hxS : x ∈ S := hxyz ▸ by simp
      have hyS : y ∈ S := hxyz ▸ by simp
      have hzS : z ∈ S := hxyz ▸ by simp
      rcases x with i | v₁
      · fin_cases i <;> contradiction
      · rcases y with j | v₂
        · fin_cases j <;> contradiction
        · rcases z with k | v₃
          · fin_cases k <;> contradiction
          · rw [show (S : Set (Fin 2 ⊕ W)) = {.inr v₁, .inr v₂, .inr v₃} from by
              rw [hxyz]; ext a; simp]
            exact h3 v₁ v₂ v₃ (fun h ↦ hxy (congrArg Sum.inr h))
              (fun h ↦ hxz (congrArg Sum.inr h)) (fun h ↦ hyz (congrArg Sum.inr h))

/-- Simplified $3$-rainbow criterion for injective off-diagonal color codes: only triples in `W`
need to be verified. -/
theorem isRainbowColoring_three_of_codes {f : W → α × α}
    (hdiag : ∀ w : W, (f w).1 ≠ (f w).2) (hinj : Function.Injective f)
    (htriple : ∀ v₁ v₂ v₃ : W, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
        (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree (coloringOfCode f)
          {.inr v₁, .inr v₂, .inr v₃} T) :
    (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 (coloringOfCode f) := by
  rw [isRainbowColoring_three_iff_cases]
  refine ⟨fun v ↦ exists_rainbowSteinerTree_one_right (coloringOfCode f) v (by simpa using hdiag v),
    fun i v₁ v₂ hv ↦ exists_rainbowSteinerTree_two_right_of_ne_of_ne f i (hdiag v₁) (hdiag v₂)
      (fun h ↦ hv (hinj h)), htriple⟩

private lemma three_distinct_offDiag_ncard_ge_three {x₁ y₁ x₂ y₂ x₃ y₃ : α}
    (hd₁ : x₁ ≠ y₁) (hd₂ : x₂ ≠ y₂) (hd₃ : x₃ ≠ y₃)
    (h12 : (x₁, y₁) ≠ (x₂, y₂)) (h13 : (x₁, y₁) ≠ (x₃, y₃)) (h23 : (x₂, y₂) ≠ (x₃, y₃)) :
    3 ≤ ({x₁, y₁, x₂, y₂, x₃, y₃} : Set α).ncard := by
  by_contra hlt; push Not at hlt
  let C : Set α := {x₁, y₁, x₂, y₂, x₃, y₃}
  have hC_eq : C = {x₁, y₁} := by
    have hsub : ({x₁, y₁} : Set α) ⊆ C := fun z hz ↦ by rcases hz with rfl | rfl <;> simp [C]
    have h2 : ({x₁, y₁} : Set α).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp [hd₁]), Set.ncard_singleton]
    exact (Set.eq_of_subset_of_ncard_le hsub (h2 ▸ Nat.le_of_lt_succ hlt) (Set.toFinite C)).symm
  have hx₂ : x₂ ∈ ({x₁, y₁} : Set α) := hC_eq ▸ by simp [C]
  have hy₂ : y₂ ∈ ({x₁, y₁} : Set α) := hC_eq ▸ by simp [C]
  have hx₃ : x₃ ∈ ({x₁, y₁} : Set α) := hC_eq ▸ by simp [C]
  have hy₃ : y₃ ∈ ({x₁, y₁} : Set α) := hC_eq ▸ by simp [C]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₂ hy₂ hx₃ hy₃
  rcases hx₂ with hx₂ | hx₂ <;> rcases hy₂ with hy₂ | hy₂
  · exact hd₂ (hx₂.trans hy₂.symm)
  · exact h12 (Prod.ext hx₂.symm hy₂.symm)
  · rcases hx₃ with hx₃ | hx₃ <;> rcases hy₃ with hy₃ | hy₃
    · exact hd₃ (hx₃.trans hy₃.symm)
    · exact h13 (Prod.ext hx₃.symm hy₃.symm)
    · exact h23 (Prod.ext (hx₂.trans hx₃.symm) (hy₂.trans hy₃.symm))
    · exact hd₃ (hx₃.trans hy₃.symm)
  · exact hd₂ (hx₂.trans hy₂.symm)

/-- Sharpened $3$-rainbow criterion for injective off-diagonal color codes: only triples in `W`
whose six code colors span exactly `3` colors need to be checked. -/
theorem isRainbowColoring_three_of_codes_le_three_colors {f : W → α × α}
    (hdiag : ∀ w : W, (f w).1 ≠ (f w).2) (hinj : Function.Injective f)
    (htriple : ∀ v₁ v₂ v₃ : W, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2, (f v₃).1, (f v₃).2} : Set α).ncard = 3 →
      ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
        (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree (coloringOfCode f)
          {.inr v₁, .inr v₂, .inr v₃} T) :
    (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 (coloringOfCode f) := by
  refine isRainbowColoring_three_of_codes hdiag hinj fun v₁ v₂ v₃ h12 h13 h23 ↦ ?_
  by_cases h4 : 4 ≤ ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2, (f v₃).1, (f v₃).2} : Set α).ncard
  · exact exists_rainbowSteinerTree_coloringOfCode_of_four_colors f h4
  · have hge3 := three_distinct_offDiag_ncard_ge_three (hdiag v₁) (hdiag v₂) (hdiag v₃)
      (fun h ↦ h12 (hinj h)) (fun h ↦ h13 (hinj h)) (fun h ↦ h23 (hinj h))
    exact htriple v₁ v₂ v₃ h12 h13 h23 (by omega)

private lemma helper_five_perm (f : W → α × α) {v₁ v₂ v₃ w₁ w₂ w₃ w_h : W}
    (hS : ({.inr w₁, .inr w₂, .inr w₃} : Set (Fin 2 ⊕ W)) = {.inr v₁, .inr v₂, .inr v₃})
    (hd₁ : (f w₁).1 ≠ (f w₁).2) (hd₂ : (f w₂).1 ≠ (f w₂).2) (hdh : (f w_h).1 ≠ (f w_h).2)
    (hne₁₂ : f w₁ ≠ f w₂) (ha₁₂ : (f w₁).1 = (f w₂).1) (ha₂₃ : (f w₂).1 ≠ (f w₃).1)
    (hC : ({(f w₁).1, (f w₁).2, (f w₂).1, (f w₂).2, (f w₃).1, (f w₃).2} : Set α) ⊆
      {(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2, (f v₃).1, (f v₃).2})
    (hdisj : ∀ x ∈ ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2,
        (f v₃).1, (f v₃).2} : Set α), x ≠ (f w_h).1 ∧ x ≠ (f w_h).2) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree (coloringOfCode f)
        {.inr v₁, .inr v₂, .inr v₃} T := by
  rw [← hS]
  set a₁ := (f w₁).1; set b₁ := (f w₁).2; set a₂ := (f w₂).1; set b₂ := (f w₂).2
  set a₃ := (f w₃).1; set d₁ := (f w_h).1; set d₂ := (f w_h).2
  have hb₁₂ : b₁ ≠ b₂ := fun h ↦ hne₁₂ (Prod.ext ha₁₂ h)
  have hd₁_ne := fun x hx ↦ (hdisj x (hC hx)).1
  have hd₂_ne := fun x hx ↦ (hdisj x (hC hx)).2
  by_cases hb₁a₃ : b₁ = a₃
  · refine exists_rainbowSteinerTree_helper_five (coloringOfCode f) 0 1 0
      (v₁ := w₁) (v₂ := w₂) (v₃ := w₃) (w_h := w_h) ?_
    simp [a₁, b₂, a₃, d₁, d₂, hdh, show a₁ ≠ b₂ from ha₁₂ ▸ hd₂, show a₁ ≠ a₃ from ha₁₂.symm ▸ ha₂₃,
      show b₂ ≠ a₃ from fun h ↦ hb₁₂ (hb₁a₃.trans h.symm),
      hd₁_ne a₁ (by simp [a₁]), hd₂_ne a₁ (by simp [a₁]), hd₁_ne b₂ (by simp [b₂]),
      hd₂_ne b₂ (by simp [b₂]), hd₁_ne a₃ (by simp [a₃]), hd₂_ne a₃ (by simp [a₃])]
  · refine exists_rainbowSteinerTree_helper_five (coloringOfCode f) 1 0 0
      (v₁ := w₁) (v₂ := w₂) (v₃ := w₃) (w_h := w_h) ?_
    simp [b₁, a₂, a₃, d₁, d₂, hdh, show b₁ ≠ a₂ from ha₁₂ ▸ hd₁.symm, hb₁a₃, ha₂₃,
      hd₁_ne b₁ (by simp [b₁]), hd₂_ne b₁ (by simp [b₁]), hd₁_ne a₂ (by simp [a₂]),
      hd₂_ne a₂ (by simp [a₂]), hd₁_ne a₃ (by simp [a₃]), hd₂_ne a₃ (by simp [a₃])]

/-- Five-edge helper-vertex criterion for $|S \cap W| = 3$: if `v₁, v₂, v₃` have pairwise
distinct off-diagonal codes and there exists a helper vertex `w_h` whose off-diagonal code colors
are disjoint from the six colors of `v₁, v₂, v₃`, then `{.inr v₁, .inr v₂, .inr v₃}` admits a
rainbow Steiner tree (either a $3$-star or a $5$-edge tree through `w_h`). -/
theorem exists_rainbowSteinerTree_of_helper (f : W → α × α) {v₁ v₂ v₃ w_h : W}
    (hd₁ : (f v₁).1 ≠ (f v₁).2) (hd₂ : (f v₂).1 ≠ (f v₂).2) (hd₃ : (f v₃).1 ≠ (f v₃).2)
    (hne₁₂ : f v₁ ≠ f v₂) (hne₁₃ : f v₁ ≠ f v₃) (hne₂₃ : f v₂ ≠ f v₃)
    (hdh : (f w_h).1 ≠ (f w_h).2)
    (hdisj : ∀ x ∈ ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2,
        (f v₃).1, (f v₃).2} : Set α), x ≠ (f w_h).1 ∧ x ≠ (f w_h).2) :
    ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
      (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree (coloringOfCode f)
        {.inr v₁, .inr v₂, .inr v₃} T := by
  by_cases ha12 : (f v₁).1 = (f v₂).1
  · by_cases ha23 : (f v₂).1 = (f v₃).1
    · have hb12 : (f v₁).2 ≠ (f v₂).2 := fun h ↦ hne₁₂ (Prod.ext ha12 h)
      have hb13 : (f v₁).2 ≠ (f v₃).2 := fun h ↦ hne₁₃ (Prod.ext (ha12.trans ha23) h)
      have hb23 : (f v₂).2 ≠ (f v₃).2 := fun h ↦ hne₂₃ (Prod.ext ha23 h)
      exact exists_rainbowSteinerTree_star_three (coloringOfCode f) 1 (by simp [hb12, hb13, hb23])
    · exact helper_five_perm f rfl hd₁ hd₂ hdh hne₁₂ ha12 ha23 Set.Subset.rfl hdisj
  · by_cases ha13 : (f v₁).1 = (f v₃).1
    · exact helper_five_perm f
        (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
        hd₁ hd₃ hdh hne₁₃ ha13 (ha13 ▸ ha12)
        (fun x hx ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto) hdisj
    · by_cases ha23 : (f v₂).1 = (f v₃).1
      · exact helper_five_perm f
          (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          hd₂ hd₃ hdh hne₂₃ ha23 (Ne.symm ha13)
          (fun x hx ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
          hdisj
      · exact exists_rainbowSteinerTree_star_three (coloringOfCode f) 0 (by simp [ha12, ha13, ha23])

/-- Global $3$-rainbow criterion using helper vertices: if `f` is off-diagonal and injective, and
every $3$-color triple `{v₁, v₂, v₃}` in `W` either admits a rainbow tree directly or has a
disjoint off-diagonal helper vertex `w_h`, then `coloringOfCode f` is a $3$-rainbow coloring of
`completeBipartiteGraph (Fin 2) W`. -/
theorem isRainbowColoring_three_of_codes_of_exists_helper {f : W → α × α}
    (hdiag : ∀ w : W, (f w).1 ≠ (f w).2) (hinj : Function.Injective f)
    (hhelper : ∀ v₁ v₂ v₃ : W, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2, (f v₃).1, (f v₃).2} : Set α).ncard = 3 →
      (∃ w_h : W, (f w_h).1 ≠ (f w_h).2 ∧
        ∀ x ∈ ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2,
          (f v₃).1, (f v₃).2} : Set α), x ≠ (f w_h).1 ∧ x ≠ (f w_h).2) ∨
      ∃ T : (completeBipartiteGraph (Fin 2) W).Subgraph,
        (completeBipartiteGraph (Fin 2) W).IsRainbowSteinerTree (coloringOfCode f)
          {.inr v₁, .inr v₂, .inr v₃} T) :
    (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 (coloringOfCode f) := by
  refine isRainbowColoring_three_of_codes_le_three_colors hdiag hinj
    fun v₁ v₂ v₃ h12 h13 h23 h3 ↦ ?_
  rcases hhelper v₁ v₂ v₃ h12 h13 h23 h3 with ⟨w_h, hdh, hdisj⟩ | hT
  · exact exists_rainbowSteinerTree_of_helper f (hdiag v₁) (hdiag v₂) (hdiag v₃)
      (fun h ↦ h12 (hinj h)) (fun h ↦ h13 (hinj h)) (fun h ↦ h23 (hinj h)) hdh hdisj
  · exact hT

end SteinerCriteria

/-! ### Small-Palette Bounds, Claims 1–2, and Base Cases -/

section BoundsAndClaims

variable {W α : Type*}

private lemma edge_color_in_B_of_mem {c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α}
    {B : Set α} {Y : Finset W} (hB : IsBLimited B (colorCode c) Y) {w : W} (hw : w ∈ Y)
    {v : Fin 2 ⊕ W} (hadj : (completeBipartiteGraph (Fin 2) W).Adj (.inr w) v) :
    c ⟨s(.inr w, v), hadj⟩ ∈ B := by
  rcases v with i | w'
  · fin_cases i
    · simpa [Sym2.eq_swap, colorCode] using (hB w hw).1
    · simpa [Sym2.eq_swap, colorCode] using (hB w hw).2
  · exact False.elim (by simp at hadj)

/-- In an ambient $3$-rainbow coloring of `completeBipartiteGraph (Fin 2) W`, at most `B.card`
vertices of `W` can be `B`-limited whenever `B.card ≤ 1`. -/
theorem card_le_one_of_isBLimited_ambient
    {c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α}
    (hc : (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 c)
    {B : Finset α} (hBcard : B.card ≤ 1) {Y : Finset W}
    (hB : IsBLimited (B : Set α) (colorCode c) Y) : Y.card ≤ B.card := by
  classical
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0] at hB
    simp [Finset.eq_empty_of_forall_notMem fun w hw ↦ by simpa using (hB w hw).1]
  · by_contra hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
    let S : Finset (Fin 2 ⊕ W) := {.inl 0, .inr w₁, .inr w₂}
    obtain ⟨T, hT⟩ := hc S (by
      rw [Finset.card_insert_of_notMem (by simp [Sum.inl_ne_inr]),
        Finset.card_pair (fun h ↦ hne (Sum.inr.inj h))])
    let S' : Finset (Fin 2 ⊕ W) := {.inr w₁, .inr w₂}
    have hS'card : S'.card = 2 := Finset.card_pair (fun h ↦ hne (Sum.inr.inj h))
    have hind : (completeBipartiteGraph (Fin 2) W).IsIndepSet (S' : Set (Fin 2 ⊕ W)) := by
      simpa [S', Finset.coe_insert, Finset.coe_singleton, Set.image_pair] using
        isIndepSet_inr_image ({w₁, w₂} : Set W)
    have hle := (hT.mono_terminals fun x hx ↦ by
      simp only [S', Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [S]).card_le_of_isIndepSet (by omega) hind (B := B)
        fun x y hx hadj ↦ by
          simp only [S', Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact edge_color_in_B_of_mem hB hw₁ hadj;
            exact edge_color_in_B_of_mem hB hw₂ hadj]
    omega

/-- In an ambient $3$-rainbow coloring of `completeBipartiteGraph (Fin 2) W`, at most `2` vertices
of `W` can be `B`-limited whenever `B.card ≤ 2`. -/
theorem card_le_two_of_isBLimited_ambient
    {c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α}
    (hc : (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 c)
    {B : Finset α} (hBcard : B.card ≤ 2) {Y : Finset W}
    (hB : IsBLimited (B : Set α) (colorCode c) Y) : Y.card ≤ 2 := by
  by_contra hgt
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ Y.card)
  let S : Finset (Fin 2 ⊕ W) := S₀.map ⟨Sum.inr, Sum.inr_injective⟩
  have hScard : S.card = 3 := by simpa [S] using hS₀card
  have hcS : (completeBipartiteGraph (Fin 2) W).IsRainbowColoring S.card c := hScard ▸ hc
  have hle := hcS.card_le_of_isIndepSet (hScard ▸ by decide) (isIndepSet_inr_finset S₀)
    (B := B) fun x y hx hadj ↦ by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
      obtain ⟨w, hw, rfl⟩ := hx; exact edge_color_in_B_of_mem hB (hS₀sub hw) hadj
  rw [hScard] at hle; omega

/-- Quadratic ambient upper bound: if `completeBipartiteGraph (Fin 2) W` admits a $3$-rainbow
coloring whose codes are `B`-limited for a finite palette `B` with `2 ≤ B.card`, then
`Fintype.card W ≤ B.card * (B.card - 1)`. -/
theorem fintypeCard_le_mul_pred_of_isBLimited [Fintype W]
    {c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α}
    (hc : (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 c)
    {B : Finset α} (hBcard : 2 ≤ B.card)
    (hB : IsBLimited (B : Set α) (colorCode c) Finset.univ) :
    Fintype.card W ≤ B.card * (B.card - 1) := by
  classical
  let Y_of : Finset α → Finset W := fun P ↦
    Finset.univ.filter fun w ↦ (colorCode c w).1 ∈ P ∧ (colorCode c w).2 ∈ P
  have hcover : (Finset.univ : Finset W) ⊆ (B.powersetCard 2).biUnion Y_of := by
    intro w _
    let Q : Finset α := {(colorCode c w).1, (colorCode c w).2}
    have hQB : Q ⊆ B := fun x hx ↦ by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        [exact (hB w (Finset.mem_univ w)).1; exact (hB w (Finset.mem_univ w)).2]
    obtain ⟨P, hQP, hPB, hPcard⟩ := Finset.exists_subsuperset_card_eq hQB Finset.card_le_two hBcard
    refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPB, hPcard⟩, ?_⟩
    simp only [Y_of, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hQP (by simp [Q]), hQP (by simp [Q])⟩
  have hsum : Fintype.card W ≤ ∑ P ∈ B.powersetCard 2, (Y_of P).card := by
    simpa [Finset.card_univ] using (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hterm : ∀ P ∈ B.powersetCard 2, (Y_of P).card ≤ 2 := fun P hP ↦
    card_le_two_of_isBLimited_ambient hc (Finset.mem_powersetCard.mp hP).2.le
      (fun w hw ↦ by simpa [Y_of] using hw)
  calc Fintype.card W ≤ ∑ P ∈ B.powersetCard 2, (Y_of P).card := hsum
    _ ≤ ∑ _P ∈ B.powersetCard 2, 2 := Finset.sum_le_sum hterm
    _ = (B.powersetCard 2).card * 2 := by simp
    _ = B.card * (B.card - 1) := by
      rw [Finset.card_powersetCard, Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self B.card).two_dvd

/-- Any $3$-rainbow coloring of `completeBipartiteGraph (Fin 2) W` with a finite palette `α`
satisfies `Fintype.card W ≤ Fintype.card α * (Fintype.card α - 1)`. -/
theorem fintypeCard_le_mul_pred_of_isRainbowColoring [Fintype W] [Fintype α]
    {c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α}
    (hc : (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 c) :
    Fintype.card W ≤ Fintype.card α * (Fintype.card α - 1) := by
  classical
  by_cases h2 : 2 ≤ Fintype.card α
  · simpa using fintypeCard_le_mul_pred_of_isBLimited hc (B := Finset.univ)
      (by simpa using h2) (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  · by_cases hW : IsEmpty W
    · simp
    · obtain ⟨w⟩ := not_isEmpty_iff.mp hW
      let S : Finset (Fin 2 ⊕ W) := {.inl 0, .inl 1, .inr w}
      have hScard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair Sum.inl_ne_inr]
      obtain ⟨T, hT⟩ := hc S hScard
      have hle := hT.sub_one_le_fintypeCard
      rw [show (S : Set (Fin 2 ⊕ W)).ncard = 3 by simpa using hScard] at hle; omega

/-- General quadratic lower bound on $\mathrm{rx}_3(K_{2,t})$: whenever `2 ≤ k` and
`(k - 1) * (k - 2) < t`, `(k : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3`.
-/
theorem rainbowIndex_three_ge_of_mul_pred_lt {t k : ℕ} (hk : 2 ≤ k) (ht : (k - 1) * (k - 2) < t) :
    (k : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 := by
  rw [show k = (k - 1) + 1 by omega, Nat.cast_add_one]
  refine SimpleGraph.add_one_le_rainbowIndex_of_not_isRainbowColorable ?_
  rintro ⟨c, hc⟩
  have hle := fintypeCard_le_mul_pred_of_isRainbowColoring hc
  have hsub : k - 1 - 1 = k - 2 := by omega
  simp only [Fintype.card_fin, hsub] at hle; omega

private lemma card_eq_zero_of_isBLimited_of_isAcceptable_of_encard_le_one
    {B : Set α} (hBcard : B.encard ≤ 1) {f : W → α × α} {Y : Finset W}
    (hB : IsBLimited B f Y) (hacc : IsAcceptable f Y) : Y.card = 0 := by
  classical
  by_contra hne
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  let S : Finset (Fin 2 ⊕ Y) := {.inl 0, .inl 1, .inr ⟨w, hw⟩}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair Sum.inl_ne_inr]
  obtain ⟨T, hT⟩ := hacc S hScard
  have hverts : (S : Set (Fin 2 ⊕ Y)).ncard ≤ T.verts.ncard :=
    Set.ncard_le_ncard hT.subset_verts (Set.toFinite _)
  have hSncard : (S : Set (Fin 2 ⊕ Y)).ncard = 3 := by simpa using hScard
  have hcardT := hT.isSteinerTree.card_edgeFinset'_add_one
  obtain ⟨e₁, he₁, e₂, he₂, hee⟩ := Finset.one_lt_card.mp (by omega : 1 < T.edgeFinset'.card)
  rw [Subgraph.mem_edgeFinset'] at he₁ he₂
  have hB' : IsBLimited B (colorCode (coloringOfCode (fun y : Y ↦ f y.1))) Finset.univ :=
    fun y _ ↦ by simpa using hB y.1 y.2
  have hcol_mem : ∀ e (he : e ∈ (completeBipartiteGraph (Fin 2) Y).edgeSet),
      coloringOfCode (fun y : Y ↦ f y.1) ⟨e, he⟩ ∈ B := by
    intro e he; induction e using Sym2.ind with | _ x y =>
    rcases x with i | y₁ <;> rcases y with j | y₂
    · exact False.elim (by simp at he)
    · simpa only [Sym2.eq_swap] using edge_color_in_B_of_mem hB' (Finset.mem_univ y₂) he.symm
    · exact edge_color_in_B_of_mem hB' (Finset.mem_univ y₁) he
    · exact False.elim (by simp at he)
  exact hee (hT.isRainbow he₁ he₂ (Set.encard_le_one_iff_subsingleton.mp hBcard
    (hcol_mem e₁ (T.edgeSet_subset he₁)) (hcol_mem e₂ (T.edgeSet_subset he₂))))

private lemma card_le_two_of_isBLimited_of_isAcceptable_of_encard_le_two
    {B : Set α} (hBcard : B.encard ≤ 2) {f : W → α × α} {Y : Finset W}
    (hB : IsBLimited B f Y) (hacc : IsAcceptable f Y) : Y.card ≤ 2 := by
  classical
  have hBfin : B.Finite := Set.encard_lt_top_iff.mp (hBcard.trans_lt (ENat.natCast_lt_top 2))
  let Bf : Finset α := hBfin.toFinset
  have hBfcard : Bf.card ≤ 2 := by
    have hnc : B.ncard ≤ 2 := by exact_mod_cast (hBfin.cast_ncard_eq ▸ hBcard : (B.ncard : ℕ∞) ≤ 2)
    simpa [Bf, Set.ncard_eq_toFinset_card B hBfin] using hnc
  simpa using card_le_two_of_isBLimited_ambient hacc hBfcard (B := Bf) (Y := Finset.univ)
    (fun y _ ↦ by simpa [Bf, hBfin.mem_toFinset] using hB y.1 y.2)

private lemma card_le_mul_pred_of_isBLimited_of_isAcceptable
    {B : Set α} (hBfin : B.Finite) {f : W → α × α} {Y : Finset W}
    (hB : IsBLimited B f Y) (hacc : IsAcceptable f Y) : Y.card ≤ B.ncard * (B.ncard - 1) := by
  classical
  let Bf : Finset α := hBfin.toFinset
  have hBf_eq : Bf.card = B.ncard := (Set.ncard_eq_toFinset_card B hBfin).symm
  rw [← hBf_eq]
  by_cases h2 : 2 ≤ Bf.card
  · simpa using fintypeCard_le_mul_pred_of_isBLimited hacc h2
      (B := Bf) (fun y _ ↦ by simpa [Bf, hBfin.mem_toFinset] using hB y.1 y.2)
  · have h0 := card_eq_zero_of_isBLimited_of_isAcceptable_of_encard_le_one
      (by rw [← hBfin.cast_ncard_eq, ← hBf_eq]; exact Nat.cast_le.mpr (by omega)) hB hacc
    omega

/-- For any finite color set `B`, `acceptableCounts B` is bounded above by
`B.ncard * (B.ncard - 1)`. -/
theorem bddAbove_acceptableCounts_of_finite {B : Set α} (hBfin : B.Finite) :
    BddAbove (acceptableCounts B) :=
  ⟨B.ncard * (B.ncard - 1), fun _ ⟨_, hB, hacc⟩ ↦ by
    simpa using card_le_mul_pred_of_isBLimited_of_isAcceptable hBfin hB hacc⟩

/-- Upper bound `betaB B ≤ (B.ncard * (B.ncard - 1) : ℕ)` for every finite color set `B`. -/
theorem betaB_le_mul_pred {B : Set α} (hBfin : B.Finite) :
    betaB B ≤ ((B.ncard * (B.ncard - 1) : ℕ) : ℕ∞) :=
  iSup_le fun _ ↦ iSup_le fun ⟨_, hB, hacc⟩ ↦ Nat.cast_le.mpr (by
    simpa using card_le_mul_pred_of_isBLimited_of_isAcceptable hBfin hB hacc)

/-- Upper bound `maxAcceptableCount B ≤ B.card * (B.card - 1)` for every `B : Finset α`. -/
theorem maxAcceptableCount_le_mul_pred (B : Finset α) :
    maxAcceptableCount B ≤ B.card * (B.card - 1) :=
  csSup_le ⟨0, zero_mem_acceptableCounts (B : Set α)⟩ fun _ ⟨_, hB, hacc⟩ ↦ by
    simpa using card_le_mul_pred_of_isBLimited_of_isAcceptable B.finite_toSet hB hacc

/-- On a finite color set `B : Finset α`, `betaB (B : Set α)` equals `(maxAcceptableCount B : ℕ∞)`.
-/
theorem betaB_eq_coe_maxAcceptableCount (B : Finset α) :
    betaB (B : Set α) = (maxAcceptableCount B : ℕ∞) := by
  have hne : (acceptableCounts (B : Set α)).Nonempty := ⟨0, zero_mem_acceptableCounts _⟩
  have hbdd : BddAbove (acceptableCounts (B : Set α)) :=
    bddAbove_acceptableCounts_of_finite B.finite_toSet
  exact le_antisymm
    (iSup_le fun _ ↦ iSup_le fun ht ↦ Nat.cast_le.mpr (le_csSup hbdd ht))
    (le_iSup_of_le (maxAcceptableCount B) (le_iSup_of_le (Nat.sSup_mem hne hbdd) le_rfl))

/-- For every `B : Finset α`, `maxAcceptableCount B` is attained by a `B`-limited acceptable
assignment on `Fin (maxAcceptableCount B)`. -/
theorem maxAcceptableCount_mem (B : Finset α) :
    maxAcceptableCount B ∈ acceptableCounts (B : Set α) :=
  Nat.sSup_mem ⟨0, zero_mem_acceptableCounts _⟩ (bddAbove_acceptableCounts_of_finite B.finite_toSet)

/-- Every `B`-limited acceptable subset `Y : Finset W` satisfies `Y.card ≤ maxAcceptableCount B`. -/
theorem card_le_maxAcceptableCount {B : Finset α} {f : W → α × α} {Y : Finset W}
    (hB : IsBLimited (B : Set α) f Y) (hacc : IsAcceptable f Y) :
    Y.card ≤ maxAcceptableCount B :=
  le_csSup (bddAbove_acceptableCounts_of_finite B.finite_toSet) (card_mem_acceptableCounts hB hacc)

/-- When `B.encard ≤ 1`, no nonempty `B`-limited code set is acceptable, so `betaB B = 0`. -/
theorem betaB_eq_zero_of_encard_le_one {B : Set α} (hB : B.encard ≤ 1) : betaB B = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup_le fun _ ↦ iSup_le fun ⟨_, hlim, hacc⟩ ↦ ?_
  have h0 := card_eq_zero_of_isBLimited_of_isAcceptable_of_encard_le_one hB hlim hacc
  simp only [Finset.card_univ, Fintype.card_fin] at h0; simp [h0]

/-- Singleton-palette bound: if `B.encard = 1`, then `betaB B ≤ 1`. -/
theorem claim_one {B : Set α} (hB : B.encard = 1) : betaB B ≤ 1 := by
  rw [betaB_eq_zero_of_encard_le_one hB.le]; exact zero_le_one

/-- `Finset` singleton-palette bound: if `B.card = 1`, then `maxAcceptableCount B ≤ 1`. -/
theorem claim_one_finset {B : Finset α} (hB : B.card = 1) : maxAcceptableCount B ≤ 1 := by
  have h1 : betaB (B : Set α) ≤ 1 := claim_one (by simpa using hB)
  rw [betaB_eq_coe_maxAcceptableCount] at h1; exact_mod_cast h1

/-- Two-color palette bound: if `B.encard = 2`, then `betaB B ≤ 2`. -/
theorem claim_two {B : Set α} (hB : B.encard = 2) : betaB B ≤ 2 :=
  iSup_le fun _ ↦ iSup_le fun ⟨_, hlim, hacc⟩ ↦ Nat.cast_le.mpr (by
    simpa using card_le_two_of_isBLimited_of_isAcceptable_of_encard_le_two hB.le hlim hacc)

/-- `Finset` two-color palette bound: if `B.card = 2`, then `maxAcceptableCount B ≤ 2`. -/
theorem claim_two_finset {B : Finset α} (hB : B.card = 2) : maxAcceptableCount B ≤ 2 := by
  have h2 : betaB (B : Set α) ≤ 2 := claim_two (by simpa using (by exact_mod_cast hB :
    (B : Set α).encard = 2))
  rw [betaB_eq_coe_maxAcceptableCount] at h2; exact_mod_cast h2

/-- Exact value of `betaB` for a $2$-element palette: if `B.encard = 2`, then `betaB B = 2`. -/
theorem betaB_eq_two_of_encard_eq_two {B : Set α} (hB : B.encard = 2) : betaB B = 2 := by
  refine le_antisymm (claim_two hB) ?_
  obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.mp hB
  refine le_betaB_of_exists (t := 2) ?_
  let f : Fin 2 → α × α := fun i ↦ if i = 0 then (a, b) else (b, a)
  refine ⟨f, fun w _ ↦ by fin_cases w <;> simp [f], ?_⟩
  rw [isAcceptable_univ_iff]
  refine isRainbowColoring_three_of_codes (fun w ↦ ?_) (fun x y hxy ↦ ?_)
    fun v₁ v₂ v₃ h12 h13 h23 ↦ ?_
  · fin_cases w <;> simp [f, hab, hab.symm]
  · fin_cases x <;> fin_cases y <;> simp_all [f, hab.symm]
  · omega

/-- Exact value $\mathrm{rx}_3(K_{2,1}) = 2$. -/
@[simp] theorem rainbowIndex_completeBipartite_two_one :
    (completeBipartiteGraph (Fin 2) (Fin 1)).rainbowIndex 3 = 2 := by
  simpa using (connected_completeBipartiteGraph_two (W := Fin 1)).rainbowIndex_fintypeCard_eq

/-- Explicit graph isomorphism $K_{2,2} \simeq_g C_4$. -/
def completeBipartiteTwoTwoIsoCycleFour :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4 where
  toFun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
  invFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  left_inv x := by rcases x with i | w <;> [fin_cases i; fin_cases w] <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := by
    intro a b; rcases a with i | w₁ <;> rcases b with j | w₂
    · fin_cases i <;> fin_cases j <;> simp only [completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inl, Bool.false_eq_true, and_false] <;> decide
    · fin_cases i <;> fin_cases w₂ <;> simp only [completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inr, and_self, Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr, or_false,
        iff_true] <;> decide
    · fin_cases w₁ <;> fin_cases j <;> simp only [completeBipartiteGraph_adj, Sum.isLeft_inr,
        Bool.false_eq_true, Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl, or_true,
        iff_true] <;> decide
    · fin_cases w₁ <;> fin_cases w₂ <;> simp only [completeBipartiteGraph_adj, Sum.isLeft_inr,
        Bool.false_eq_true, Sum.isRight_inr, and_true, and_false, or_self, iff_false] <;> decide

/-- Exact value $\mathrm{rx}_3(K_{2,2}) = 2$. -/
@[simp] theorem rainbowIndex_completeBipartite_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).rainbowIndex 3 = 2 :=
  (completeBipartiteTwoTwoIsoCycleFour.rainbowIndex_eq 3).trans rainbowIndex_cycleGraph_four_three

/-- Lower bound $\mathrm{rx}_3(K_{2,t}) \ge 3$ for every `t ≥ 3`. -/
theorem three_le_rainbowIndex_completeBipartite_two {t : ℕ} (ht : 3 ≤ t) :
    (3 : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 :=
  rainbowIndex_three_ge_of_mul_pred_lt (k := 3) (by omega) (by omega)

/-- Exact evaluation at `t = 1, 2` and lower bound for `t ≥ 3`. -/
theorem lemma_2_1 (t : ℕ) :
    (t = 1 ∨ t = 2 → (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = 2) ∧
      (3 ≤ t → (3 : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3) :=
  ⟨by rintro (rfl | rfl) <;> [exact rainbowIndex_completeBipartite_two_one;
    exact rainbowIndex_completeBipartite_two_two], three_le_rainbowIndex_completeBipartite_two⟩

/-- Upper bound $\mathrm{rx}_3(K_{2,t}) \le k$ from a $3$-rainbow color-code map
`f : Fin t → Fin k × Fin k`. -/
theorem rainbowIndex_completeBipartite_three_le_of_codes {t k : ℕ} {f : Fin t → Fin k × Fin k}
    (hf : (completeBipartiteGraph (Fin 2) (Fin t)).IsRainbowColoring 3 (coloringOfCode f)) :
    (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 ≤ k :=
  SimpleGraph.IsRainbowColorable.rainbowIndex_le ⟨coloringOfCode f, hf⟩

/-- Exact evaluation $\mathrm{rx}_3(K_{2,t}) = k$ for `(k - 1) * (k - 2) < t` (`k ≥ 2`) given a
$3$-rainbow color-code map `f : Fin t → Fin k × Fin k`. -/
theorem rainbowIndex_completeBipartite_three_eq_of_codes {t k : ℕ} (hk : 2 ≤ k)
    (ht : (k - 1) * (k - 2) < t) {f : Fin t → Fin k × Fin k}
    (hf : (completeBipartiteGraph (Fin 2) (Fin t)).IsRainbowColoring 3 (coloringOfCode f)) :
    (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = k :=
  le_antisymm (rainbowIndex_completeBipartite_three_le_of_codes hf)
    (rainbowIndex_three_ge_of_mul_pred_lt hk ht)

end BoundsAndClaims

end Papers.arxiv_1310_2353
