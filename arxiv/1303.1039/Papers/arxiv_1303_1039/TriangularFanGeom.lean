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

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Triangular Fans $TF_n$: Degrees, Outerplanarity, Triangulation, and Separating Triangles

Formalizes the structural, geometric, and separating-triangle properties of the triangular fan
family `triangularFan n` ($TF_n$, `3 ≤ n`) from Section 3 of Petros A. Petrosyan's *On interval
edge-colorings of outerplanar graphs* (`arXiv:1303.1039`, 2013-03-05):

- Exact vertex degrees (`n - 1` at `u`, `2` at `w j`, `3` at `v 0` and `v (n - 2)`, `5` at
  interior spine vertices `v i`) and `maxDegree = if n = 3 then 3 else max (n - 1) 5`.
- Edge count `|E(TF_n)| = 4n - 7` (`triangularFan_card_edgeFinset`), outerplanarity
  (`triangularFan_isOuterplanar`), `2`-vertex-connectivity (`triangularFan_isVertexConnected_two`),
  and outerplanar triangulation property (`triangularFan_isOuterplanarTriangulation`).
- Exact characterization and count `n - 4` (`5 ≤ n`) of separating triangles
  (`triangularFan_isSeparatingTriangle_iff`, `triangularFan_hasSeparatingTriangle`,
  `triangularFan_card_separatingTriangles`).

## Main declarations

- `triangularFan_degree_u`, `triangularFan_degree_w`, `triangularFan_degree_v_zero`,
  `triangularFan_degree_v_last`, `triangularFan_degree_v_mid`, `triangularFan_maxDegree`.
- `triangularFan_card_edgeFinset`, `triangularFan_isOuterplanar`,
  `triangularFan_isVertexConnected_two`, `triangularFan_isOuterplanarTriangulation`.
- `triangularFan_isSeparatingTriangle_iff`, `triangularFan_hasSeparatingTriangle`,
  `triangularFan_card_separatingTriangles`.

## Source correspondence

- `article.tex` (Section 3, lines 444–452 and 519–521):
  `triangularFan_isOuterplanarTriangulation`, `triangularFan_isSeparatingTriangle_iff`,
  `triangularFan_card_separatingTriangles`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Vertex Degrees, Maximum Degree, and Edge Count of $TF_n$ -/

section DegreeAndEdges

/-- The hub `.u` of `triangularFan n` has degree `n - 1`. -/
theorem triangularFan_degree_u (n : ℕ) : (triangularFan n).degree .u = n - 1 := by
  have hnb : (triangularFan n).neighborFinset .u = Finset.univ.image FanVert.v := by
    ext b
    simp only [mem_neighborFinset, triangularFan_adj_u_iff, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [← card_neighborFinset_eq_degree, hnb,
    Finset.card_image_of_injective _ (fun _ _ h ↦ FanVert.v.inj h), Finset.card_fin]

/-- Each outer tip `.w j` of `triangularFan n` (`3 ≤ n`) has degree `2`. -/
theorem triangularFan_degree_w {n : ℕ} (hn : 3 ≤ n) (j : Fin (n - 2)) :
    (triangularFan n).degree (.w j) = 2 := by
  let v₀ : Fin (n - 1) := ⟨j.1, by omega⟩
  let v₁ : Fin (n - 1) := ⟨j.1 + 1, by omega⟩
  have hnb : (triangularFan n).neighborFinset (.w j) = {.v v₀, .v v₁} := by
    ext b
    rw [mem_neighborFinset, triangularFan_adj_w_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl, h | h⟩
      · left; exact congrArg FanVert.v (Fin.ext h)
      · right; exact congrArg FanVert.v (Fin.ext h)
    · rintro (rfl | rfl)
      · exact ⟨v₀, rfl, Or.inl rfl⟩
      · exact ⟨v₁, rfl, Or.inr rfl⟩
  have hne : FanVert.v v₀ ≠ .v v₁ := fun h ↦ by
    have := congrArg Fin.val (FanVert.v.inj h); dsimp [v₀, v₁] at this; omega
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

/-- The first path vertex `.v ⟨0, _⟩` of `triangularFan n` (`3 ≤ n`) has degree `3`. -/
theorem triangularFan_degree_v_zero {n : ℕ} (hn : 3 ≤ n) :
    (triangularFan n).degree (.v ⟨0, by omega⟩) = 3 := by
  let v₁ : Fin (n - 1) := ⟨1, by omega⟩
  let w₀ : Fin (n - 2) := ⟨0, by omega⟩
  have hnb : (triangularFan n).neighborFinset (.v ⟨0, by omega⟩) = {.u, .v v₁, .w w₀} := by
    ext b
    rw [mem_neighborFinset, triangularFan_adj_v_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, rfl, h | h⟩ | ⟨j, rfl, h | h⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (congrArg FanVert.v (Fin.ext h.symm)))
      · omega
      · exact Or.inr (Or.inr (congrArg FanVert.w (Fin.ext h.symm)))
      · omega
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨v₁, rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨w₀, rfl, Or.inl rfl⟩)
  rw [← card_neighborFinset_eq_degree, hnb,
    Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

/-- The last path vertex `.v ⟨n - 2, _⟩` of `triangularFan n` (`3 ≤ n`) has degree `3`. -/
theorem triangularFan_degree_v_last {n : ℕ} (hn : 3 ≤ n) :
    (triangularFan n).degree (.v ⟨n - 2, by omega⟩) = 3 := by
  let vP : Fin (n - 1) := ⟨n - 3, by omega⟩
  let wP : Fin (n - 2) := ⟨n - 3, by omega⟩
  have hnb : (triangularFan n).neighborFinset (.v ⟨n - 2, by omega⟩) = {.u, .v vP, .w wP} := by
    ext b
    rw [mem_neighborFinset, triangularFan_adj_v_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, rfl, h | h⟩ | ⟨j, rfl, h | h⟩)
      · exact Or.inl rfl
      · have := j.isLt; omega
      · exact Or.inr (Or.inl (congrArg FanVert.v (Fin.ext (by dsimp [vP]; omega))))
      · have := j.isLt; omega
      · exact Or.inr (Or.inr (congrArg FanVert.w (Fin.ext (by dsimp [wP]; omega))))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨vP, rfl, Or.inr (by dsimp [vP]; omega)⟩)
      · exact Or.inr (Or.inr ⟨wP, rfl, Or.inr (by dsimp [wP]; omega)⟩)
  rw [← card_neighborFinset_eq_degree, hnb,
    Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

/-- Every interior path vertex `.v i` (`0 < i.1 ∧ i.1 + 1 < n - 1`) of `triangularFan n`
has degree `5`. -/
theorem triangularFan_degree_v_mid {n : ℕ} (hn : 3 ≤ n) {i : Fin (n - 1)}
    (hi0 : 0 < i.1) (hiL : i.1 + 1 < n - 1) :
    (triangularFan n).degree (.v i) = 5 := by
  let vP : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
  let vN : Fin (n - 1) := ⟨i.1 + 1, hiL⟩
  let wP : Fin (n - 2) := ⟨i.1 - 1, by omega⟩
  let wN : Fin (n - 2) := ⟨i.1, by omega⟩
  have hnb : (triangularFan n).neighborFinset (.v i) =
      {.u, .v vP, .v vN, .w wP, .w wN} := by
    ext b
    rw [mem_neighborFinset, triangularFan_adj_v_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, rfl, h | h⟩ | ⟨j, rfl, h | h⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (congrArg FanVert.v (Fin.ext h.symm))))
      · exact Or.inr (Or.inl (congrArg FanVert.v (Fin.ext (by dsimp [vP]; omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg FanVert.w (Fin.ext h.symm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (congrArg FanVert.w (Fin.ext (by dsimp [wP]; omega))))))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨vP, rfl, Or.inr (by dsimp [vP]; omega)⟩)
      · exact Or.inr (Or.inl ⟨vN, rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨wP, rfl, Or.inr (by dsimp [wP]; omega)⟩)
      · exact Or.inr (Or.inr ⟨wN, rfl, Or.inl rfl⟩)
  have hne_v : FanVert.v vP ≠ .v vN := fun h ↦ by
    have := congrArg Fin.val (FanVert.v.inj h); dsimp [vP, vN] at this; omega
  have hne_w : FanVert.w wP ≠ .w wN := fun h ↦ by
    have := congrArg Fin.val (FanVert.w.inj h); dsimp [wP, wN] at this; omega
  rw [← card_neighborFinset_eq_degree, hnb,
    Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp [hne_v]),
    Finset.card_insert_of_notMem (by simp),
    Finset.card_pair hne_w]

/-- Closed formula for `(triangularFan n).maxDegree` (`3 ≤ n`): `3` for `n = 3`, `5` for
`n = 4, 5`, and `n - 1` for `n ≥ 6`. -/
theorem triangularFan_maxDegree {n : ℕ} (hn : 3 ≤ n) :
    (triangularFan n).maxDegree = if n = 3 then 3 else max (n - 1) 5 := by
  have hle : (triangularFan n).maxDegree ≤ if n = 3 then 3 else max (n - 1) 5 := by
    refine (triangularFan n).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_
    cases x with
    | u =>
      rw [triangularFan_degree_u]
      split_ifs <;> omega
    | w j =>
      rw [triangularFan_degree_w hn j]
      split_ifs <;> omega
    | v i =>
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, triangularFan_degree_v_zero hn]
        split_ifs <;> omega
      · by_cases hiL : i.1 + 1 < n - 1
        · have hn4 : n ≠ 3 := by omega
          rw [triangularFan_degree_v_mid hn hipos hiL]
          split_ifs
          · omega
          · exact le_max_right _ _
        · have hi_eq : i = ⟨n - 2, by omega⟩ :=
            Fin.ext (by change i.1 = n - 2; have := i.isLt; omega)
          rw [hi_eq, triangularFan_degree_v_last hn]
          split_ifs <;> omega
  refine le_antisymm hle ?_
  split_ifs with hn3
  · subst hn3
    exact triangularFan_degree_v_zero (by omega) ▸
      (triangularFan 3).degree_le_maxDegree (.v ⟨0, by omega⟩)
  · rcases le_or_gt 6 n with hn6 | hn5
    · rw [max_eq_left (by omega)]
      exact triangularFan_degree_u n ▸ (triangularFan n).degree_le_maxDegree .u
    · rw [max_eq_right (by omega)]
      have hi1 : (⟨1, by omega⟩ : Fin (n - 1)).1 + 1 < n - 1 := by dsimp; omega
      have hdeg1 := triangularFan_degree_v_mid hn (i := ⟨1, by omega⟩) (by dsimp; omega) hi1
      exact hdeg1 ▸ (triangularFan n).degree_le_maxDegree (.v ⟨1, by omega⟩)

/-- Exact edge count `|E(TF_n)| = 4 * n - 7` for `3 ≤ n`. -/
theorem triangularFan_card_edgeFinset {n : ℕ} (hn : 3 ≤ n) :
    (triangularFan n).edgeFinset.card = 4 * n - 7 := by
  have hsum := (triangularFan n).sum_degrees_eq_twice_card_edges
  have hsum_univ : ∑ x : FanVert n, (triangularFan n).degree x =
      (triangularFan n).degree .u +
      (∑ i : Fin (n - 1), (triangularFan n).degree (.v i)) +
      (∑ j : Fin (n - 2), (triangularFan n).degree (.w j)) := by
    rw [← Equiv.sum_comp (fanVertEquiv n).symm, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    simp only [fanVertEquiv_symm_inl, fanVertEquiv_symm_inr_inl, fanVertEquiv_symm_inr_inr]
    exact (add_assoc _ _ _).symm
  have hw_sum : ∑ j : Fin (n - 2), (triangularFan n).degree (.w j) = 2 * (n - 2) := by
    rw [Finset.sum_congr rfl (fun j _ ↦ triangularFan_degree_w hn j),
      Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
  have hv_sum : ∑ i : Fin (n - 1), (triangularFan n).degree (.v i) =
      if n = 3 then 6 else 5 * n - 9 := by
    split_ifs with hn3
    · subst hn3
      rw [Fin.sum_univ_two, show (0 : Fin (3 - 1)) = ⟨0, by omega⟩ from rfl,
        show (1 : Fin (3 - 1)) = ⟨3 - 2, by omega⟩ from rfl,
        triangularFan_degree_v_zero (by omega), triangularFan_degree_v_last (by omega)]
    · have hn4 : 4 ≤ n := by omega
      let f : Fin (n - 1) → ℕ := fun i ↦ (triangularFan n).degree (.v i)
      let i₀ : Fin (n - 1) := ⟨0, by omega⟩
      let iL : Fin (n - 1) := ⟨n - 2, by omega⟩
      have hi₀L : iL ≠ i₀ := by intro h; have := congrArg Fin.val h; dsimp [i₀, iL] at this; omega
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (n - 1))) f (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i₀) f
        (Finset.mem_erase.mpr ⟨hi₀L, Finset.mem_univ iL⟩)
      have hrest : ∀ i ∈ (Finset.univ.erase i₀).erase iL, f i = 5 := fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        have hi0 : 0 < i.1 := by
          by_contra h0; exact hi.2.1 (Fin.ext (by dsimp [i₀]; omega))
        have hiL' : i.1 + 1 < n - 1 := by
          have := i.isLt
          by_contra hL; exact hi.1 (Fin.ext (by dsimp [iL]; omega))
        exact triangularFan_degree_v_mid hn hi0 hiL'
      have hcard_rest : ((Finset.univ.erase i₀).erase iL).card = n - 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀L, Finset.mem_univ iL⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        omega
      have hsum_rest : ∑ i ∈ (Finset.univ.erase i₀).erase iL, f i = 5 * (n - 3) := by
        rw [Finset.sum_congr rfl hrest, Finset.sum_const, hcard_rest, smul_eq_mul, mul_comm]
      have hf0 : f i₀ = 3 := triangularFan_degree_v_zero hn
      have hfL : f iL = 3 := triangularFan_degree_v_last hn
      change ∑ i : Fin (n - 1), f i = 5 * n - 9
      omega
  rw [hsum_univ, triangularFan_degree_u, hw_sum, hv_sum] at hsum
  split_ifs at hsum with hn3 <;> omega

end DegreeAndEdges

/-! ### 2. Outerplanarity, `2`-Connectivity, and Triangulation of $TF_n$ -/

section Triangulation

private def fIdx {n : ℕ} : FanVert n → ℕ
  | .u => 0
  | .v i => 2 * i.1 + 1
  | .w j => 2 * j.1 + 2

private lemma fIdx_lt {n : ℕ} (hn : 3 ≤ n) (a : FanVert n) : fIdx a < 2 * n - 2 := by
  cases a with
  | u => dsimp [fIdx]; omega
  | v i => dsimp [fIdx]; have := i.isLt; omega
  | w j => dsimp [fIdx]; have := j.isLt; omega

private lemma fIdx_injective (n : ℕ) : Function.Injective (@fIdx n) := by
  intro a b hab
  cases a <;> cases b <;> dsimp [fIdx] at hab
  all_goals first
    | rfl
    | exact (by omega)
    | exact congrArg FanVert.v (Fin.ext (by omega))
    | exact congrArg FanVert.w (Fin.ext (by omega))

private lemma triangularFan_chord_kind {n : ℕ} {a b : FanVert n}
    (hab : (triangularFan n).Adj a b) (hncs : ¬ IsCycleStep (2 * n - 2) (fIdx a) (fIdx b)) :
    (∃ i : ℕ, min (fIdx a) (fIdx b) = 0 ∧ max (fIdx a) (fIdx b) = 2 * i + 1) ∨
      (∃ j : ℕ, min (fIdx a) (fIdx b) = 2 * j + 1 ∧ max (fIdx a) (fIdx b) = 2 * j + 3) := by
  cases a with
  | u =>
    rcases triangularFan_adj_u_iff.mp hab with ⟨i, rfl⟩
    exact Or.inl ⟨i.1, by simp [fIdx], by simp [fIdx]⟩
  | v i =>
    rcases triangularFan_adj_v_iff.mp hab with rfl | ⟨j, rfl, h | h⟩ | ⟨j, rfl, h | h⟩
    · exact Or.inl ⟨i.1, by simp [fIdx], by simp [fIdx]⟩
    · exact Or.inr ⟨i.1, by dsimp [fIdx]; omega, by dsimp [fIdx]; omega⟩
    · exact Or.inr ⟨j.1, by dsimp [fIdx]; omega, by dsimp [fIdx]; omega⟩
    · exfalso; apply hncs; left; dsimp [fIdx]; omega
    · exfalso; apply hncs; right; left; dsimp [fIdx]; omega
  | w j =>
    rcases triangularFan_adj_w_iff.mp hab with ⟨i, rfl, h | h⟩
    · exfalso; apply hncs; right; left; dsimp [fIdx]; omega
    · exfalso; apply hncs; left; dsimp [fIdx]; omega

/-- Every triangular fan `triangularFan n` (`3 ≤ n`) is outerplanar. -/
theorem triangularFan_isOuterplanar {n : ℕ} (hn : 3 ≤ n) :
    (triangularFan n).IsOuterplanar := by
  refine isOuterplanar_of_laminarCircle (N := 2 * n - 2) (by omega) fIdx
    (fIdx_lt hn) (fIdx_injective n) ?_
  intro a₁ b₁ a₂ b₂ h₁ h₂ hne hncs₁ hncs₂
  rcases triangularFan_chord_kind h₁ hncs₁ with ⟨i₁, h1a, h1b⟩ | ⟨j₁, h1a, h1b⟩ <;>
    rcases triangularFan_chord_kind h₂ hncs₂ with ⟨i₂, h2a, h2b⟩ | ⟨j₂, h2a, h2b⟩
  · rw [h1a, h1b, h2a, h2b]
    rcases le_total i₁ i₂ with h | h
    · right; right; right; exact ⟨le_rfl, by omega⟩
    · right; right; left; exact ⟨le_rfl, by omega⟩
  · rw [h1a, h1b, h2a, h2b]
    rcases le_or_gt i₁ j₂ with h | h
    · left; omega
    · right; right; left; exact ⟨by omega, by omega⟩
  · rw [h1a, h1b, h2a, h2b]
    rcases le_or_gt i₂ j₁ with h | h
    · right; left; omega
    · right; right; right; exact ⟨by omega, by omega⟩
  · rcases lt_trichotomy j₁ j₂ with h | rfl | h
    · rw [h1a, h1b, h2a, h2b]; left; omega
    · exfalso
      have heq : (fIdx a₁ = fIdx a₂ ∧ fIdx b₁ = fIdx b₂) ∨
          (fIdx a₁ = fIdx b₂ ∧ fIdx b₁ = fIdx a₂) := by omega
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [fIdx_injective n ha, fIdx_injective n hb] at hne; exact hne rfl
      · rw [fIdx_injective n ha, fIdx_injective n hb, Sym2.eq_swap] at hne; exact hne rfl
    · rw [h1a, h1b, h2a, h2b]; right; left; omega

/-- Every triangular fan `triangularFan n` (`3 ≤ n`) is `2`-vertex-connected. -/
theorem triangularFan_isVertexConnected_two {n : ℕ} (hn : 3 ≤ n) :
    (triangularFan n).IsVertexConnected 2 := by
  refine PaperLib.SimpleGraph.IsOuterplanar.isVertexConnected_two_of_ncard_edgeSet
    (triangularFan_isOuterplanar hn) ?_ ?_
  · rw [Nat.card_eq_fintype_card, card_fanVert hn]; omega
  · rw [← (triangularFan n).coe_edgeFinset, Set.ncard_coe_finset,
      triangularFan_card_edgeFinset hn, Nat.card_eq_fintype_card, card_fanVert hn]
    omega

abbrev _root_.SimpleGraph.IsOuterplanarTriangulation {V : Type*} (G : SimpleGraph V) : Prop :=
  PaperLib.SimpleGraph.IsOuterplanarTriangulation G

/-- Every triangular fan `triangularFan n` (`3 ≤ n`) is an outerplanar triangulation. -/
theorem triangularFan_isOuterplanarTriangulation {n : ℕ} (hn : 3 ≤ n) :
    (triangularFan n).IsOuterplanarTriangulation := by
  dsimp only [SimpleGraph.IsOuterplanarTriangulation]
  rw [PaperLib.SimpleGraph.isOuterplanarTriangulation_iff_card_edgeFinset]
  refine ⟨triangularFan_isOuterplanar hn, ?_, ?_⟩
  · rw [card_fanVert hn]; omega
  · rw [triangularFan_card_edgeFinset hn, card_fanVert hn]; omega

end Triangulation

/-! ### 3. Separating Triangles of $TF_n$ -/

section SeparatingTriangles

abbrev _root_.SimpleGraph.IsSeparatingTriangle {V : Type*} (G : SimpleGraph V) (T : Finset V) :
    Prop :=
  PaperLib.SimpleGraph.IsOuterplanarInternalTriangle G T

abbrev _root_.SimpleGraph.HasSeparatingTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  PaperLib.SimpleGraph.HasOuterplanarInternalTriangle G

private lemma fan_commonNeighbors_w_le_one {n : ℕ} (hn : 3 ≤ n) (j : Fin (n - 2)) {y : FanVert n}
    (hadj : (triangularFan n).Adj (.w j) y) :
    ((triangularFan n).commonNeighbors (.w j) y).ncard ≤ 1 := by
  let v₀ : FanVert n := .v ⟨j.1, by omega⟩
  let v₁ : FanVert n := .v ⟨j.1 + 1, by omega⟩
  have hsub_gen : ∀ {w : FanVert n}, (triangularFan n).commonNeighbors (.w j) w ⊆ {v₀, v₁} := by
    intro w z hz
    have hzw : (triangularFan n).Adj (.w j) z := hz.1
    rcases triangularFan_adj_w_iff.mp hzw with ⟨i, rfl, h | h⟩
    · left; exact congrArg FanVert.v (Fin.ext h)
    · right; exact congrArg FanVert.v (Fin.ext h)
  rcases triangularFan_adj_w_iff.mp hadj with ⟨i, rfl, hi | hi⟩
  · have hy : FanVert.v i = v₀ := congrArg FanVert.v (Fin.ext hi)
    rw [hy]
    have hsub1 : (triangularFan n).commonNeighbors (.w j) v₀ ⊆ {v₁} := fun z hz ↦ by
      have hzv0 : (triangularFan n).Adj v₀ z := hz.2
      rcases hsub_gen hz with h | h
      · exact (hzv0.ne.symm h).elim
      · exact h
    exact (Set.ncard_le_ncard hsub1 (Set.finite_singleton _)).trans (by simp)
  · have hy : FanVert.v i = v₁ := congrArg FanVert.v (Fin.ext hi)
    rw [hy]
    have hsub1 : (triangularFan n).commonNeighbors (.w j) v₁ ⊆ {v₀} := fun z hz ↦ by
      have hzv1 : (triangularFan n).Adj v₁ z := hz.2
      rcases hsub_gen hz with h | h
      · exact h
      · exact (hzv1.ne.symm h).elim
    exact (Set.ncard_le_ncard hsub1 (Set.finite_singleton _)).trans (by simp)

private lemma fan_commonNeighbors_u_v_zero_le_one {n : ℕ} (hn : 3 ≤ n) :
    ((triangularFan n).commonNeighbors .u (.v ⟨0, by omega⟩)).ncard ≤ 1 := by
  have hsub : (triangularFan n).commonNeighbors .u (.v ⟨0, by omega⟩) ⊆
      {FanVert.v ⟨1, by omega⟩} := by
    intro z hz
    have hzu : (triangularFan n).Adj .u z := hz.1
    have hzv : (triangularFan n).Adj (.v ⟨0, by omega⟩) z := hz.2
    rcases triangularFan_adj_u_iff.mp hzu with ⟨k, rfl⟩
    rcases triangularFan_adj_v_iff.mp hzv with h | ⟨q, hq, h | h⟩ | ⟨q, hq, _⟩
    · cases h
    · have hf := FanVert.v.inj hq; have := congrArg Fin.val hf
      dsimp at h this
      exact congrArg FanVert.v (Fin.ext (by dsimp; omega))
    · have hf := FanVert.v.inj hq; have := congrArg Fin.val hf; dsimp at h this; omega
    · cases hq
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

private lemma fan_commonNeighbors_u_v_last_le_one {n : ℕ} (hn : 3 ≤ n) :
    ((triangularFan n).commonNeighbors .u (.v ⟨n - 2, by omega⟩)).ncard ≤ 1 := by
  have hsub : (triangularFan n).commonNeighbors .u (.v ⟨n - 2, by omega⟩) ⊆
      {FanVert.v ⟨n - 3, by omega⟩} := by
    intro z hz
    have hzu : (triangularFan n).Adj .u z := hz.1
    have hzv : (triangularFan n).Adj (.v ⟨n - 2, by omega⟩) z := hz.2
    rcases triangularFan_adj_u_iff.mp hzu with ⟨k, rfl⟩
    rcases triangularFan_adj_v_iff.mp hzv with h | ⟨q, hq, h | h⟩ | ⟨q, hq, _⟩
    · cases h
    · have hf := FanVert.v.inj hq; have := congrArg Fin.val hf; have := q.isLt
      dsimp at h this; omega
    · have hf := FanVert.v.inj hq; have := congrArg Fin.val hf
      dsimp at h this
      exact congrArg FanVert.v (Fin.ext (by dsimp; omega))
    · cases hq
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

private lemma fan_two_le_commonNeighbors_u_v_mid {n : ℕ} (_ : 3 ≤ n) {i : ℕ}
    (hi0 : 0 < i) (hiL : i + 1 < n - 1) :
    2 ≤ ((triangularFan n).commonNeighbors .u (.v ⟨i, by omega⟩)).ncard := by
  let vP : FanVert n := .v ⟨i - 1, by omega⟩
  let vN : FanVert n := .v ⟨i + 1, hiL⟩
  have hup : (triangularFan n).Adj .u vP := triangularFan_adj_u_iff.mpr ⟨⟨i - 1, by omega⟩, rfl⟩
  have hun : (triangularFan n).Adj .u vN := triangularFan_adj_u_iff.mpr ⟨⟨i + 1, hiL⟩, rfl⟩
  have hvp : (triangularFan n).Adj (.v ⟨i, by omega⟩) vP :=
    triangularFan_adj_v_iff.mpr (Or.inr (Or.inl ⟨⟨i - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩))
  have hvn : (triangularFan n).Adj (.v ⟨i, by omega⟩) vN :=
    triangularFan_adj_v_iff.mpr (Or.inr (Or.inl ⟨⟨i + 1, hiL⟩, rfl, Or.inl rfl⟩))
  have hsub : {vP, vN} ⊆ (triangularFan n).commonNeighbors .u (.v ⟨i, by omega⟩) := by
    rintro z (rfl | rfl)
    · exact ⟨hup, hvp⟩
    · exact ⟨hun, hvn⟩
  have hne : vP ≠ vN := fun h ↦ by
    have hf := FanVert.v.inj h; have := congrArg Fin.val hf; dsimp [vP, vN] at this; omega
  exact Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub
    ((triangularFan n).commonNeighbors .u (.v ⟨i, by omega⟩)).toFinite

private lemma fan_two_le_commonNeighbors_v_step {n : ℕ} (hn : 3 ≤ n) {i : ℕ}
    (hiL : i + 1 < n - 1) :
    2 ≤ ((triangularFan n).commonNeighbors (.v ⟨i, by omega⟩) (.v ⟨i + 1, hiL⟩)).ncard := by
  have hu1 : (triangularFan n).Adj (.v ⟨i, by omega⟩) .u := triangularFan_adj_v_iff.mpr (Or.inl rfl)
  have hu2 : (triangularFan n).Adj (.v ⟨i + 1, hiL⟩) .u := triangularFan_adj_v_iff.mpr (Or.inl rfl)
  have hw1 : (triangularFan n).Adj (.v ⟨i, by omega⟩) (.w ⟨i, by omega⟩) :=
    triangularFan_adj_v_iff.mpr (Or.inr (Or.inr ⟨⟨i, by omega⟩, rfl, Or.inl rfl⟩))
  have hw2 : (triangularFan n).Adj (.v ⟨i + 1, hiL⟩) (.w ⟨i, by omega⟩) :=
    triangularFan_adj_v_iff.mpr (Or.inr (Or.inr ⟨⟨i, by omega⟩, rfl, Or.inr rfl⟩))
  have hsub : ({.u, .w ⟨i, by omega⟩} : Set (FanVert n)) ⊆
      (triangularFan n).commonNeighbors (.v ⟨i, by omega⟩) (.v ⟨i + 1, hiL⟩) := by
    rintro z (rfl | rfl)
    · exact ⟨hu1, hu2⟩
    · exact ⟨hw1, hw2⟩
  have hne : (FanVert.u : FanVert n) ≠ .w ⟨i, by omega⟩ := by simp
  exact Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub
    ((triangularFan n).commonNeighbors (.v ⟨i, by omega⟩) (.v ⟨i + 1, hiL⟩)).toFinite

/-- Exact characterization of separating triangles in `triangularFan n` (`3 ≤ n`): a finite
vertex subset `T : Finset (FanVert n)` is a separating triangle iff `T = {.u, .v i, .v (i+1)}`
for some interior spine edge `1 ≤ i` and `i + 1 < n - 2` (i.e., `n - 4` triangles for `n ≥ 5`,
and none for `n = 3, 4`). -/
theorem triangularFan_isSeparatingTriangle_iff {n : ℕ} (hn : 3 ≤ n) {T : Finset (FanVert n)} :
    (triangularFan n).IsSeparatingTriangle T ↔
      ∃ (i : ℕ) (_ : 1 ≤ i) (hi2 : i + 1 < n - 2),
        T = {.u, .v ⟨i, by omega⟩, .v ⟨i + 1, by omega⟩} := by
  dsimp only [IsSeparatingTriangle]
  rw [PaperLib.SimpleGraph.IsOuterplanarTriangulation.isOuterplanarInternalTriangle_iff
    (triangularFan_isOuterplanarTriangulation hn)]
  constructor
  · rintro ⟨hclq, hcn⟩
    rw [isNClique_iff] at hclq
    have hno_w : ∀ j : Fin (n - 2), FanVert.w j ∉ T := fun j hj ↦ by
      have hcard_er : (T.erase (.w j)).card = 2 := by
        rw [Finset.card_erase_of_mem hj, hclq.2]
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase (.w j)).card)
      rw [Finset.mem_erase] at hy
      have hadj := hclq.1 hj hy.2 hy.1.symm
      have h2 := hcn (.w j) hj y hy.2 hy.1.symm
      have h1 := fan_commonNeighbors_w_le_one hn j hadj
      omega
    have hno_three_v : ∀ a b c : Fin (n - 1),
        FanVert.v a ∈ T → FanVert.v b ∈ T → FanVert.v c ∈ T →
        a = b ∨ a = c ∨ b = c := by
      intro a b c ha hb hc
      by_contra hnot; push Not at hnot
      have hab : (triangularFan n).Adj (.v a) (.v b) := hclq.1 ha hb (by simp [hnot.1])
      have hac : (triangularFan n).Adj (.v a) (.v c) := hclq.1 ha hc (by simp [hnot.2.1])
      have hbc : (triangularFan n).Adj (.v b) (.v c) := hclq.1 hb hc (by simp [hnot.2.2])
      rcases triangularFan_adj_v_iff.mp hab with h | ⟨_, he1, h1⟩ | ⟨_, he1, _⟩
      · cases h
      · rcases triangularFan_adj_v_iff.mp hac with h | ⟨_, he2, h2⟩ | ⟨_, he2, _⟩
        · cases h
        · rcases triangularFan_adj_v_iff.mp hbc with h | ⟨_, he3, h3⟩ | ⟨_, he3, _⟩
          · cases h
          · have v1 := congrArg Fin.val (FanVert.v.inj he1)
            have v2 := congrArg Fin.val (FanVert.v.inj he2)
            have v3 := congrArg Fin.val (FanVert.v.inj he3)
            omega
          · cases he3
        · cases he2
      · cases he1
    have hu_mem : FanVert.u ∈ T := by
      by_contra hu
      have hall_v : ∀ x ∈ T, ∃ i : Fin (n - 1), x = .v i := fun x hx ↦ by
        cases x with
        | u => exact (hu hx).elim
        | w j => exact (hno_w j hx).elim
        | v i => exact ⟨i, rfl⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hclq.2
      obtain ⟨ia, rfl⟩ := hall_v a (by simp)
      obtain ⟨ib, rfl⟩ := hall_v b (by simp)
      obtain ⟨ic, rfl⟩ := hall_v c (by simp)
      rcases hno_three_v ia ib ic (by simp) (by simp) (by simp) with rfl | rfl | rfl <;>
        exact (by simp at hab hac hbc)
    have hcard_er : (T.erase .u).card = 2 := by
      rw [Finset.card_erase_of_mem hu_mem, hclq.2]
    obtain ⟨x, y, hxy, hT_er⟩ := Finset.card_eq_two.mp hcard_er
    have hxT : x ∈ T := Finset.mem_of_mem_erase (hT_er ▸ Finset.mem_insert_self x {y})
    have hyT : y ∈ T := Finset.mem_of_mem_erase
      (hT_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hxu : x ≠ .u := (Finset.mem_erase.mp (hT_er ▸ Finset.mem_insert_self x {y})).1
    have hyu : y ≠ .u := (Finset.mem_erase.mp
      (hT_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
    obtain ⟨ix, rfl⟩ : ∃ ix : Fin (n - 1), x = .v ix := by
      cases x with
      | u => exact (hxu rfl).elim
      | w j => exact (hno_w j hxT).elim
      | v i => exact ⟨i, rfl⟩
    obtain ⟨iy, rfl⟩ : ∃ iy : Fin (n - 1), y = .v iy := by
      cases y with
      | u => exact (hyu rfl).elim
      | w j => exact (hno_w j hyT).elim
      | v i => exact ⟨i, rfl⟩
    have hadj_xy := hclq.1 hxT hyT hxy
    rcases triangularFan_adj_v_iff.mp hadj_xy with h | ⟨_, he, hstep⟩ | ⟨_, he, _⟩
    · cases h
    · have hval := congrArg Fin.val (FanVert.v.inj he)
      rcases hstep with hstep | hstep
      · let i := ix.1
        have hi_lt : i + 1 < n - 1 := by rw [← hval] at hstep; omega
        have hi0 : i ≠ 0 := fun h0 ↦ by
          have hv0 : FanVert.v ix = .v ⟨0, by omega⟩ := congrArg FanVert.v (Fin.ext h0)
          have h2 := hcn .u hu_mem (.v ix) hxT hxu.symm
          have h1 := fan_commonNeighbors_u_v_zero_le_one hn
          rw [hv0] at h2; omega
        have hi_last : i + 1 ≠ n - 2 := fun hlast ↦ by
          have hvL : FanVert.v iy = .v ⟨n - 2, by omega⟩ :=
            congrArg FanVert.v (Fin.ext (by dsimp [i]; omega))
          have h2 := hcn .u hu_mem (.v iy) hyT hyu.symm
          have h1 := fan_commonNeighbors_u_v_last_le_one hn
          rw [hvL] at h2; omega
        refine ⟨i, by omega, by omega, ?_⟩
        rw [← Finset.insert_erase hu_mem, hT_er]
        have hix : FanVert.v ix = .v ⟨i, by omega⟩ := congrArg FanVert.v (Fin.ext rfl)
        have hiy : FanVert.v iy = .v ⟨i + 1, by omega⟩ :=
          congrArg FanVert.v (Fin.ext (by dsimp [i]; omega))
        exact congrArg (insert (FanVert.u : FanVert n))
          (congrArg₂ insert hix (congrArg (fun a ↦ ({a} : Finset (FanVert n))) hiy))
      · let i := iy.1
        have hi_lt : i + 1 < n - 1 := by rw [← hval] at hstep; omega
        have hi0 : i ≠ 0 := fun h0 ↦ by
          have hv0 : FanVert.v iy = .v ⟨0, by omega⟩ := congrArg FanVert.v (Fin.ext h0)
          have h2 := hcn .u hu_mem (.v iy) hyT hyu.symm
          have h1 := fan_commonNeighbors_u_v_zero_le_one hn
          rw [hv0] at h2; omega
        have hi_last : i + 1 ≠ n - 2 := fun hlast ↦ by
          have hvL : FanVert.v ix = .v ⟨n - 2, by omega⟩ :=
            congrArg FanVert.v (Fin.ext (by dsimp [i]; omega))
          have h2 := hcn .u hu_mem (.v ix) hxT hxu.symm
          have h1 := fan_commonNeighbors_u_v_last_le_one hn
          rw [hvL] at h2; omega
        refine ⟨i, by omega, by omega, ?_⟩
        rw [← Finset.insert_erase hu_mem, hT_er, Finset.pair_comm]
        have hiy : FanVert.v iy = .v ⟨i, by omega⟩ := congrArg FanVert.v (Fin.ext rfl)
        have hix : FanVert.v ix = .v ⟨i + 1, by omega⟩ :=
          congrArg FanVert.v (Fin.ext (by dsimp [i]; omega))
        exact congrArg (insert (FanVert.u : FanVert n))
          (congrArg₂ insert hiy (congrArg (fun a ↦ ({a} : Finset (FanVert n))) hix))
    · cases he
  · rintro ⟨i, hi1, hi2, rfl⟩
    let v₀ : FanVert n := .v ⟨i, by omega⟩
    let v₁ : FanVert n := .v ⟨i + 1, by omega⟩
    have huv0 : (triangularFan n).Adj .u v₀ := triangularFan_adj_u_iff.mpr ⟨_, rfl⟩
    have huv1 : (triangularFan n).Adj .u v₁ := triangularFan_adj_u_iff.mpr ⟨_, rfl⟩
    have hv01 : (triangularFan n).Adj v₀ v₁ :=
      triangularFan_adj_v_iff.mpr (Or.inr (Or.inl ⟨_, rfl, Or.inl rfl⟩))
    have hv01_ne : v₀ ≠ v₁ := fun h ↦ by
      have hf := FanVert.v.inj h; have := congrArg Fin.val hf; dsimp [v₀, v₁] at this; omega
    refine ⟨⟨fun a ha b hb hab ↦ ?_, ?_⟩, fun x hx y hy hxy ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact huv0
      · exact huv1
      · exact huv0.symm
      · exact (hab rfl).elim
      · exact hv01
      · exact huv1.symm
      · exact hv01.symm
      · exact (hab rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair hv01_ne]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact fan_two_le_commonNeighbors_u_v_mid hn (by omega) (by omega)
      · exact fan_two_le_commonNeighbors_u_v_mid hn (by omega) (by omega)
      · exact (triangularFan n).commonNeighbors_symm v₀ .u ▸
          fan_two_le_commonNeighbors_u_v_mid hn (by omega) (by omega)
      · exact (hxy rfl).elim
      · exact fan_two_le_commonNeighbors_v_step hn (by omega)
      · exact (triangularFan n).commonNeighbors_symm v₁ .u ▸
          fan_two_le_commonNeighbors_u_v_mid hn (by omega) (by omega)
      · exact (triangularFan n).commonNeighbors_symm v₁ v₀ ▸
          fan_two_le_commonNeighbors_v_step hn (by omega)
      · exact (hxy rfl).elim

/-- Every triangular fan `triangularFan n` with `5 ≤ n` has a separating triangle. -/
theorem triangularFan_hasSeparatingTriangle {n : ℕ} (hn : 5 ≤ n) :
    (triangularFan n).HasSeparatingTriangle := by
  dsimp only [HasSeparatingTriangle]
  rw [PaperLib.SimpleGraph.hasOuterplanarInternalTriangle_iff]
  exact ⟨{.u, .v ⟨1, by omega⟩, .v ⟨2, by omega⟩},
    (triangularFan_isSeparatingTriangle_iff (n := n) (by omega)).mpr ⟨1, le_rfl, by omega, rfl⟩⟩

/-- For `5 ≤ n`, the triangular fan `triangularFan n` has exactly `n - 4` separating triangles. -/
theorem triangularFan_card_separatingTriangles {n : ℕ} (hn : 5 ≤ n) :
    {T : Finset (FanVert n) | (triangularFan n).IsSeparatingTriangle T}.ncard = n - 4 := by
  let tri : Fin (n - 4) → Finset (FanVert n) := fun r ↦
    {.u, .v ⟨r.1 + 1, by omega⟩, .v ⟨r.1 + 2, by omega⟩}
  have hinj : Function.Injective tri := fun r₁ r₂ h ↦ by
    have hmem : FanVert.v ⟨r₁.1 + 1, by omega⟩ ∈ tri r₂ := by
      rw [← h]; simp [tri]
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1
    · cases h1
    · have hf := FanVert.v.inj h1; have := congrArg Fin.val hf
      exact Fin.ext (by dsimp at this; omega)
    · have hf := FanVert.v.inj h1; have h21 : r₁.1 = r₂.1 + 1 := by
        have := congrArg Fin.val hf; dsimp at this; omega
      have hmem2 : FanVert.v ⟨r₁.1 + 2, by omega⟩ ∈ tri r₂ := by
        rw [← h]; simp [tri]
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h2 | h2 | h2
      · cases h2
      · have hf' := FanVert.v.inj h2; have := congrArg Fin.val hf'; dsimp at this; omega
      · have hf' := FanVert.v.inj h2; have := congrArg Fin.val hf'; dsimp at this; omega
  have heq : {T : Finset (FanVert n) | (triangularFan n).IsSeparatingTriangle T} =
      Set.range tri := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_range,
      triangularFan_isSeparatingTriangle_iff (n := n) (by omega)]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      refine ⟨⟨i - 1, by omega⟩, ?_⟩
      dsimp [tri]
      have hv1 : FanVert.v (n := n) ⟨(i - 1) + 1, by omega⟩ = .v ⟨i, by omega⟩ :=
        congrArg FanVert.v (Fin.ext (by dsimp; omega))
      have hv2 : FanVert.v (n := n) ⟨(i - 1) + 2, by omega⟩ = .v ⟨i + 1, by omega⟩ :=
        congrArg FanVert.v (Fin.ext (by dsimp; omega))
      exact congrArg (insert (FanVert.u : FanVert n))
        (congrArg₂ insert hv1 (congrArg (fun a ↦ ({a} : Finset (FanVert n))) hv2))
    · rintro ⟨r, rfl⟩
      exact ⟨r.1 + 1, by omega, by omega, rfl⟩
  rw [heq, Set.ncard_range_of_injective hinj, Nat.card_fin]

end SeparatingTriangles

end Papers.arxiv_1303_1039
