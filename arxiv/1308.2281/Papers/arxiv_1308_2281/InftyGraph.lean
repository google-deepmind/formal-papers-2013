module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Cai Gong, Ju-Li Zhang, Guang-Hui Xu,
   "On the determinant of the distance matrix of a bicyclic graph", arXiv:1308.2281v1,
   https://arxiv.org/abs/1308.2281. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.UnicyclicDeterminant
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_1308_2281.Preliminaries

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.OrderedGraph.Basic
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import Mathlib.Tactic.Ring

/-!
# Infinity Graphs and Reduction to Central Pendant Paths

This module formalizes the infinity graphs `\infty(p, k, q)`, the central-pendant bicyclic family
`G(p, q; n)`, bridge-path contraction, planted-tree reduction for bicyclic graphs with disjoint
cycles, and the second-order recurrence satisfied by `det D(G(p, q; n))`, verified under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Infinity graphs `\infty(p, k, q)` and central pendant family `G(p, q; n)`**:
   `InftyLeftVert`, `InftyVert`, `inftyJoinVert`, `inftyGraph`, `inftyLeftRoot`, `inftyCenter`,
   `inftyPendantGraph`, `inftyDistanceMatrix`, canonical isomorphisms `inftyOneIso` and
   `inftyPendantOneIso` for `k = 1`, vertex and edge counts, connectedness, bicyclicity, and
   degree `4` of the center vertex.
2. **Bridge-path contraction and planted-tree determinant collapse**:
   `det_distanceMatrix_inftyGraph_attachPendantPaths` (iterated bridge contraction reducing
   `\infty(p, m + 1, q)` with `r` pendant edges to `G(p, q; m + r)`) and
   `det_distanceMatrix_eq_inftyDistanceMatrix` (any finite bicyclic graph of order `n + p + q - 1`
   containing `\infty(p, k, q)` as an induced subgraph has the same distance-matrix determinant as
   `G(p, q; n)`).
3. **Second-order recurrence for `det D(G(p, q; n))`**:
   `det_inftyDistanceMatrix_add_two` and `det_inftyDistanceMatrix_rec`, showing
   `det D_n = -4 det D_{n - 1} - 4 det D_{n - 2}` for `n ≥ 2`.

## Main declarations

- `InftyLeftVert`, `InftyVert`, `inftyJoinVert`, `inftyJoinVert_def`, `inftyJoinVert_one`,
  `inftyJoinVert_add_two`
- `inftyGraph`, `inftyGraph_def`, `instDecidableRelInftyGraphAdj`,
  `inftyGraph_adj_inl_inl_inl_inl`, `inftyGraph_adj_inl_inr_inl_inr`,
  `inftyGraph_adj_inl_inl_inl_inr`, `inftyGraph_adj_inl_inr_inl_inl`, `inftyGraph_adj_inr_inr`,
  `inftyGraph_adj_inl_inr`, `inftyGraph_adj_inr_inl`
- `inftyLeftRoot`, `inftyLeftRoot_def`, `inftyCenter`, `inftyCenter_def`,
  `inftyPendantGraph`, `inftyPendantGraph_def`, `instDecidableRelInftyPendantGraphAdj`,
  `inftyDistanceMatrix`, `inftyDistanceMatrix_def`
- `inftyOneIso`, `inftyOneIso_apply_inl_inl`, `inftyOneIso_apply_inr`,
  `inftyOneIso_symm_apply_inl`, `inftyOneIso_symm_apply_inr`,
  `inftyPendantOneIso`, `det_inftyDistanceMatrix_eq_wedge_attachPendantPaths`
- `card_inftyVert`, `connected_inftyGraph`, `card_edgeFinset_inftyGraph`, `isBicyclic_inftyGraph`,
  `degree_inftyCenter`, `connected_inftyPendantGraph`, `isBicyclic_inftyPendantGraph`
- `det_distanceMatrix_inftyGraph_attachPendantPaths`, `det_distanceMatrix_eq_inftyDistanceMatrix`
- `det_inftyDistanceMatrix_add_two`, `det_inftyDistanceMatrix_rec`

## Source correspondence

Corresponds to Sections 1 and 3 of `main.tex` (`arXiv:1308.2281v1`):
- Section 1 (`L84-91`): `InftyLeftVert`, `InftyVert`, `inftyJoinVert`, `inftyGraph`.
- Section 3 (`L325-336`): `inftyLeftRoot`, `inftyCenter`, `inftyPendantGraph`,
  `inftyDistanceMatrix`, `degree_inftyCenter`, `card_inftyVert`, `isBicyclic_inftyGraph`,
  `isBicyclic_inftyPendantGraph`.
- Theorem 3.1 (`L345`): `det_distanceMatrix_inftyGraph_attachPendantPaths`,
  `det_distanceMatrix_eq_inftyDistanceMatrix`.
- Theorem 3.2 (`L425`): `det_inftyDistanceMatrix_add_two`, `det_inftyDistanceMatrix_rec`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1308_2281

/-! ### 1. Infinity Graphs `\infty(p, k, q)` and Central Pendant Family `G(p, q; n)` -/

section InftyDefinitions

/-- Vertex type of the left cycle-path wedge `C_p ∨ P_k` inside `\infty(p, k, q)`. -/
abbrev InftyLeftVert (p k : ℕ) (hk : 1 ≤ k) : Type :=
  Fin p ⊕ {w : Fin k // w ≠ ⟨0, hk⟩}

/-- Vertex type of the infinity graph `\infty(p, k, q)`, consisting of `C_p`, an internal path
`P_k` of `k` vertices (`k - 1` edges), and `C_q`. -/
abbrev InftyVert (p k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) : Type :=
  InftyLeftVert p k hk ⊕ {w : Fin q // w ≠ ⟨0, hq⟩}

/-- The attachment vertex in `InftyLeftVert p k hk` where `C_q` is wedged: `.inl ⟨0, hp⟩` when
`k = 1`, and the terminal vertex `.inr ⟨⟨k - 1, _⟩, _⟩` of `P_k` when `k ≥ 2`. -/
@[expose] def inftyJoinVert (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) : InftyLeftVert p k hk :=
  if hk1 : k = 1 then .inl ⟨0, hp⟩
  else .inr ⟨⟨k - 1, by omega⟩,
    fun h ↦ hk1 (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Definitional equation for `inftyJoinVert`. -/
theorem inftyJoinVert_def (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    inftyJoinVert p k hp hk =
      if hk1 : k = 1 then .inl ⟨0, hp⟩
      else .inr ⟨⟨k - 1, by omega⟩,
        fun h ↦ hk1 (by have := congrArg Fin.val h; dsimp at this; omega)⟩ :=
  rfl

/-- Evaluation of `inftyJoinVert` when `k = 1`. -/
@[simp]
theorem inftyJoinVert_one (p : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ 1) :
    inftyJoinVert p 1 hp hk = .inl ⟨0, hp⟩ := by
  simp [inftyJoinVert_def]

/-- Evaluation of `inftyJoinVert` when `k = m + 2`. -/
@[simp]
theorem inftyJoinVert_add_two (p m : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ m + 2) :
    inftyJoinVert p (m + 2) hp hk =
      .inr ⟨⟨m + 1, by omega⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩ := by
  simp [inftyJoinVert_def]
  rfl

/-- The infinity graph `\infty(p, k, q)` obtained by joining `C_p` at vertex `0` and `C_q` at
vertex `0` by a path `P_k` of `k` vertices (`k - 1` edges, identifying the two cycle vertices when
`k = 1`). -/
@[expose] def inftyGraph (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    SimpleGraph (InftyVert p k q hk hq) :=
  ((SimpleGraph.cycleGraph p).wedgeGraph (SimpleGraph.pathGraph k) ⟨0, hp⟩ ⟨0, hk⟩).wedgeGraph
    (SimpleGraph.cycleGraph q) (inftyJoinVert p k hp hk) ⟨0, hq⟩

/-- Definitional equation for `inftyGraph`. -/
theorem inftyGraph_def (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    inftyGraph p k q hp hk hq =
      ((SimpleGraph.cycleGraph p).wedgeGraph (SimpleGraph.pathGraph k) ⟨0, hp⟩ ⟨0, hk⟩).wedgeGraph
        (SimpleGraph.cycleGraph q) (inftyJoinVert p k hp hk) ⟨0, hq⟩ :=
  rfl

/-- Decidable adjacency on `inftyGraph`. -/
instance instDecidableRelInftyGraphAdj (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    DecidableRel (inftyGraph p k q hp hk hq).Adj :=
  inferInstanceAs (DecidableRel
    (((SimpleGraph.cycleGraph p).wedgeGraph (SimpleGraph.pathGraph k) ⟨0, hp⟩ ⟨0, hk⟩).wedgeGraph
      (SimpleGraph.cycleGraph q) (inftyJoinVert p k hp hk) ⟨0, hq⟩).Adj)

/-- Adjacency between two vertices of `C_p` in `\infty(p, k, q)`. -/
@[simp]
theorem inftyGraph_adj_inl_inl_inl_inl (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (a₁ a₂ : Fin p) :
    (inftyGraph p k q hp hk hq).Adj (.inl (.inl a₁)) (.inl (.inl a₂)) ↔
      (SimpleGraph.cycleGraph p).Adj a₁ a₂ :=
  Iff.rfl

/-- Adjacency between two internal vertices of `P_k` in `\infty(p, k, q)`. -/
@[simp]
theorem inftyGraph_adj_inl_inr_inl_inr (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (b₁ b₂ : {w : Fin k // w ≠ ⟨0, hk⟩}) :
    (inftyGraph p k q hp hk hq).Adj (.inl (.inr b₁)) (.inl (.inr b₂)) ↔
      (SimpleGraph.pathGraph k).Adj b₁.1 b₂.1 :=
  Iff.rfl

/-- Adjacency between a vertex of `C_p` and an internal vertex of `P_k` in `\infty(p, k, q)`. -/
@[simp]
theorem inftyGraph_adj_inl_inl_inl_inr (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (a : Fin p) (b : {w : Fin k // w ≠ ⟨0, hk⟩}) :
    (inftyGraph p k q hp hk hq).Adj (.inl (.inl a)) (.inl (.inr b)) ↔
      a = ⟨0, hp⟩ ∧ (SimpleGraph.pathGraph k).Adj ⟨0, hk⟩ b.1 :=
  Iff.rfl

/-- Adjacency between an internal vertex of `P_k` and a vertex of `C_p` in `\infty(p, k, q)`. -/
@[simp]
theorem inftyGraph_adj_inl_inr_inl_inl (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (b : {w : Fin k // w ≠ ⟨0, hk⟩}) (a : Fin p) :
    (inftyGraph p k q hp hk hq).Adj (.inl (.inr b)) (.inl (.inl a)) ↔
      a = ⟨0, hp⟩ ∧ (SimpleGraph.pathGraph k).Adj ⟨0, hk⟩ b.1 :=
  Iff.rfl

/-- Adjacency between two non-root vertices of `C_q` in `\infty(p, k, q)`. -/
@[simp]
theorem inftyGraph_adj_inr_inr (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (c₁ c₂ : {w : Fin q // w ≠ ⟨0, hq⟩}) :
    (inftyGraph p k q hp hk hq).Adj (.inr c₁) (.inr c₂) ↔
      (SimpleGraph.cycleGraph q).Adj c₁.1 c₂.1 :=
  Iff.rfl

/-- Adjacency between a left vertex and a non-root vertex of `C_q` in `\infty(p, k, q)`. -/
@[simp]
theorem inftyGraph_adj_inl_inr (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (x : InftyLeftVert p k hk) (c : {w : Fin q // w ≠ ⟨0, hq⟩}) :
    (inftyGraph p k q hp hk hq).Adj (.inl x) (.inr c) ↔
      x = inftyJoinVert p k hp hk ∧ (SimpleGraph.cycleGraph q).Adj ⟨0, hq⟩ c.1 :=
  Iff.rfl

/-- Adjacency between a non-root vertex of `C_q` and a left vertex in `\infty(p, k, q)`. -/
@[simp]
theorem inftyGraph_adj_inr_inl (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (c : {w : Fin q // w ≠ ⟨0, hq⟩}) (x : InftyLeftVert p k hk) :
    (inftyGraph p k q hp hk hq).Adj (.inr c) (.inl x) ↔
      x = inftyJoinVert p k hp hk ∧ (SimpleGraph.cycleGraph q).Adj ⟨0, hq⟩ c.1 :=
  Iff.rfl

/-- The attachment vertex `.inl (.inl ⟨0, hp⟩)` of `C_p` in `\infty(p, k, q)`. -/
@[expose] def inftyLeftRoot (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    InftyVert p k q hk hq :=
  .inl (.inl ⟨0, hp⟩)

/-- Definitional equation for `inftyLeftRoot`. -/
theorem inftyLeftRoot_def (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    inftyLeftRoot p k q hp hk hq = .inl (.inl ⟨0, hp⟩) :=
  rfl

/-- The unique degree-`4` center vertex of `\infty(p, 1, q)`. -/
@[expose] def inftyCenter (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    InftyVert p 1 q (by decide) hq :=
  inftyLeftRoot p 1 q hp (by decide) hq

/-- Definitional equation for `inftyCenter`. -/
theorem inftyCenter_def (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    inftyCenter p q hp hq = inftyLeftRoot p 1 q hp (by decide) hq :=
  rfl

/-- The graph `G(p, q; n)` obtained from `\infty(p, 1, q)` by attaching a pendant path of `n`
edges (`n + 1` vertices including the center) at its center vertex. -/
@[expose] def inftyPendantGraph (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    SimpleGraph (InftyVert p 1 q (by decide) hq ⊕ Fin n ⊕ Fin 0) :=
  (inftyGraph p 1 q hp (by decide) hq).attachPendantPaths (inftyCenter p q hp hq) n 0

/-- Definitional equation for `inftyPendantGraph`. -/
theorem inftyPendantGraph_def (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    inftyPendantGraph p q n hp hq =
      (inftyGraph p 1 q hp (by decide) hq).attachPendantPaths (inftyCenter p q hp hq) n 0 :=
  rfl

/-- Decidable adjacency on `inftyPendantGraph`. -/
instance instDecidableRelInftyPendantGraphAdj (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    DecidableRel (inftyPendantGraph p q n hp hq).Adj :=
  inferInstanceAs (DecidableRel
    ((inftyGraph p 1 q hp (by decide) hq).attachPendantPaths (inftyCenter p q hp hq) n 0).Adj)

/-- The distance matrix `D_n` of `G(p, q; n)` with entries in `R`. -/
@[expose] noncomputable def inftyDistanceMatrix (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (R : Type*) [NatCast R] :
    Matrix (InftyVert p 1 q (by decide) hq ⊕ Fin n ⊕ Fin 0)
      (InftyVert p 1 q (by decide) hq ⊕ Fin n ⊕ Fin 0) R :=
  (inftyPendantGraph p q n hp hq).distanceMatrix R

/-- Definitional equation for `inftyDistanceMatrix`. -/
theorem inftyDistanceMatrix_def (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (R : Type*) [NatCast R] :
    inftyDistanceMatrix p q n hp hq R = (inftyPendantGraph p q n hp hq).distanceMatrix R :=
  rfl

/-- Canonical graph isomorphism between `\infty(p, 1, q)` and the direct cut-vertex wedge
`C_p ∨ C_q` identifying `0 : Fin p` with `0 : Fin q`. -/
@[expose] def inftyOneIso (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    inftyGraph p 1 q hp (by decide) hq ≃g
      (SimpleGraph.cycleGraph p).wedgeGraph (SimpleGraph.cycleGraph q) ⟨0, hp⟩ ⟨0, hq⟩ where
  toFun
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => (b.2 (Fin.ext (by have := b.1.isLt; dsimp; omega))).elim
  | .inr c => .inr c
  invFun
  | .inl a => .inl (.inl a)
  | .inr c => .inr c
  left_inv := by
    rintro ((a | b) | c)
    · rfl
    · exact (b.2 (Fin.ext (by have := b.1.isLt; dsimp; omega))).elim
    · rfl
  right_inv := by
    rintro (a | c) <;> rfl
  map_rel_iff' := by
    rintro ((a₁ | b₁) | c₁) ((a₂ | b₂) | c₂)
    all_goals first
      | exact (b₁.2 (Fin.ext (by have := b₁.1.isLt; dsimp; omega))).elim
      | exact (b₂.2 (Fin.ext (by have := b₂.1.isLt; dsimp; omega))).elim
      | simp

/-- Image of `.inl (.inl a)` under `inftyOneIso`. -/
@[simp]
theorem inftyOneIso_apply_inl_inl (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (a : Fin p) :
    inftyOneIso p q hp hq (.inl (.inl a)) = .inl a :=
  rfl

/-- Image of `.inr c` under `inftyOneIso`. -/
@[simp]
theorem inftyOneIso_apply_inr (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (c : {w : Fin q // w ≠ ⟨0, hq⟩}) :
    inftyOneIso p q hp hq (.inr c) = .inr c :=
  rfl

/-- Inverse image of `.inl a` under `inftyOneIso`. -/
@[simp]
theorem inftyOneIso_symm_apply_inl (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (a : Fin p) :
    (inftyOneIso p q hp hq).symm (.inl a) = .inl (.inl a) :=
  rfl

/-- Inverse image of `.inr c` under `inftyOneIso`. -/
@[simp]
theorem inftyOneIso_symm_apply_inr (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (c : {w : Fin q // w ≠ ⟨0, hq⟩}) :
    (inftyOneIso p q hp hq).symm (.inr c) = .inr c :=
  rfl

/-- Canonical graph isomorphism between `G(p, q; n)` and
`(C_p ∨ C_q).attachPendantPaths (.inl ⟨0, hp⟩) n 0`. -/
def inftyPendantOneIso (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    inftyPendantGraph p q n hp hq ≃g
      ((SimpleGraph.cycleGraph p).wedgeGraph (SimpleGraph.cycleGraph q)
        ⟨0, hp⟩ ⟨0, hq⟩).attachPendantPaths (.inl ⟨0, hp⟩) n 0 :=
  SimpleGraph.attachPendantPathsCongrIso (inftyOneIso p q hp hq) (inftyCenter p q hp hq) n 0

/-- Equality of distance-matrix determinants between `G(p, q; n)` and
`(C_p ∨ C_q).attachPendantPaths (.inl ⟨0, hp⟩) n 0`. -/
theorem det_inftyDistanceMatrix_eq_wedge_attachPendantPaths (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (R : Type*) [CommRing R] :
    (inftyDistanceMatrix p q n hp hq R).det =
      ((((SimpleGraph.cycleGraph p).wedgeGraph (SimpleGraph.cycleGraph q)
        ⟨0, hp⟩ ⟨0, hq⟩).attachPendantPaths (.inl ⟨0, hp⟩) n 0).distanceMatrix R).det :=
  (inftyPendantOneIso p q n hp hq).det_distanceMatrix_eq R

/-- Vertex count of `\infty(p, k, q)`: `|V(\infty(p, k, q))| = p + q + k - 2`. -/
theorem card_inftyVert (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    Fintype.card (InftyVert p k q hk hq) = p + q + k - 2 := by
  have hk_card := Fintype.card_subtype_compl (fun w : Fin k ↦ w = ⟨0, hk⟩)
  have hq_card := Fintype.card_subtype_compl (fun w : Fin q ↦ w = ⟨0, hq⟩)
  simp only [Fintype.card_subtype_eq, Fintype.card_fin] at hk_card hq_card
  simp only [ne_eq, Fintype.card_sum, Fintype.card_fin]
  omega

private lemma connected_cycleGraph_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

/-- `\infty(p, k, q)` is connected for `p, k, q ≥ 1`. -/
theorem connected_inftyGraph (p k q : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (inftyGraph p k q hp hk hq).Connected := by
  have hpath : (SimpleGraph.pathGraph k).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  rw [inftyGraph_def]
  exact ((connected_cycleGraph_of_pos hp).wedgeGraph hpath ⟨0, hp⟩ ⟨0, hk⟩).wedgeGraph
    (connected_cycleGraph_of_pos hq) (inftyJoinVert p k hp hk) ⟨0, hq⟩

/-- Edge count of `\infty(p, k, q)`: `|E(\infty(p, k, q))| = p + q + k - 1` for `p, q ≥ 3` and
`k ≥ 1`. -/
theorem card_edgeFinset_inftyGraph (p k q : ℕ) (hp : 3 ≤ p) (hk : 1 ≤ k) (hq : 3 ≤ q) :
    (inftyGraph p k q (by omega) hk (by omega)).edgeFinset.card = p + q + k - 1 := by
  change (((SimpleGraph.cycleGraph p).wedgeGraph (SimpleGraph.pathGraph k) ⟨0, by omega⟩
    ⟨0, hk⟩).wedgeGraph (SimpleGraph.cycleGraph q) (inftyJoinVert p k (by omega) hk)
      ⟨0, by omega⟩).edgeFinset.card = p + q + k - 1
  simp only [SimpleGraph.card_edgeFinset_wedgeGraph,
    SimpleGraph.card_edgeFinset_cycleGraph hp,
    SimpleGraph.card_edgeFinset_pathGraph,
    SimpleGraph.card_edgeFinset_cycleGraph hq]
  omega

/-- `\infty(p, k, q)` is bicyclic for `p, q ≥ 3` and `k ≥ 1`. -/
theorem isBicyclic_inftyGraph (p k q : ℕ) (hp : 3 ≤ p) (hk : 1 ≤ k) (hq : 3 ≤ q) :
    (inftyGraph p k q (by omega) hk (by omega)).IsBicyclic := by
  rw [SimpleGraph.isBicyclic_iff]
  exact ⟨connected_inftyGraph p k q (by omega) hk (by omega),
    by rw [card_edgeFinset_inftyGraph p k q hp hk hq,
      card_inftyVert p k q (by omega) hk (by omega)]; omega⟩

private lemma degree_wedgeGraph_inl_self {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v₁ : V₁) (v₂ : V₂) :
    (G₁.wedgeGraph G₂ v₁ v₂).degree (.inl v₁) = G₁.degree v₁ + G₂.degree v₂ := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (G₁.wedgeGraph G₂ v₁ v₂).neighborFinset (.inl v₁) =
      (G₁.neighborFinset v₁).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((G₂.neighborFinset v₂).attach.map
        ⟨fun x ↦ Sum.inr ⟨x.1, (G₂.ne_of_adj ((G₂.mem_neighborFinset v₂ x.1).mp x.2)).symm⟩,
          fun x y h ↦ Subtype.ext (congrArg
            (fun z : V₁ ⊕ {w : V₂ // w ≠ v₂} ↦ match z with | .inl _ => v₂ | .inr w => w.1)
            h)⟩) := by
    ext (x | y)
    · simp [SimpleGraph.mem_neighborFinset]
    · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.wedgeGraph_adj_inl_inr, true_and,
        Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, Finset.mem_attach, Subtype.exists, false_or]
      exact ⟨fun h ↦ ⟨y.1, h, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ by cases hzy; exact hz⟩
  rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, Finset.card_attach]
  rw [Finset.disjoint_left]; simp

/-- For `p, q ≥ 3`, the center vertex of `\infty(p, 1, q)` has degree `4`. -/
theorem degree_inftyCenter (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (inftyGraph p 1 q (by omega) (by decide) (by omega)).degree
      (inftyCenter p q (by omega) (by omega)) = 4 := by
  rw [← (inftyOneIso p q (by omega) (by omega)).degree_eq]
  change ((SimpleGraph.cycleGraph p).wedgeGraph (SimpleGraph.cycleGraph q)
    ⟨0, by omega⟩ ⟨0, by omega⟩).degree (.inl ⟨0, by omega⟩) = 4
  rw [degree_wedgeGraph_inl_self,
    (SimpleGraph.isRegularOfDegree_cycleGraph hp) ⟨0, by omega⟩,
    (SimpleGraph.isRegularOfDegree_cycleGraph hq) ⟨0, by omega⟩]

/-- `G(p, q; n)` is connected for `p, q ≥ 1`. -/
theorem connected_inftyPendantGraph (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (inftyPendantGraph p q n hp hq).Connected :=
  (connected_inftyGraph p 1 q hp (by decide) hq).attachPendantPaths (inftyCenter p q hp hq) n 0

private def attachPendantPathsSuccWedgeIso {V : Type*} (G : SimpleGraph V) (u : V) (n : ℕ) :
    G.attachPendantPaths u (n + 1) 0 ≃g
      (G.attachPendantPaths u n 0).wedgeGraph (SimpleGraph.pathGraph 2)
        (if hn : n = 0 then .inl u else .inr (.inl ⟨n - 1, by omega⟩)) 0 where
  toFun
  | .inl v => .inl (.inl v)
  | .inr (.inl ⟨i, hi⟩) =>
      if h : i = n then .inr ⟨⟨1, by decide⟩, by decide⟩
      else .inl (.inr (.inl ⟨i, by omega⟩))
  | .inr (.inr j) => Fin.elim0 j
  invFun
  | .inl (.inl v) => .inl v
  | .inl (.inr (.inl i)) => .inr (.inl i.castSucc)
  | .inl (.inr (.inr j)) => Fin.elim0 j
  | .inr _ => .inr (.inl (Fin.last n))
  left_inv := by
    rintro (v | ⟨i, hi⟩ | j)
    · rfl
    · dsimp only
      split_ifs with h
      · subst h; rfl
      · rfl
    · exact Fin.elim0 j
  right_inv := by
    rintro ((v | ⟨i, hi⟩ | j) | ⟨w, hw⟩)
    · rfl
    · simp [show i ≠ n by omega]
    · exact Fin.elim0 j
    · have hw1 : w = ⟨1, by decide⟩ := Fin.ext (by have := w.isLt; have := hw; simp at *; omega)
      simp [Fin.last, hw1]
  map_rel_iff' := by
    rintro (v₁ | ⟨i₁, hi₁⟩ | j₁) (v₂ | ⟨i₂, hi₂⟩ | j₂)
    all_goals first
      | exact Fin.elim0 j₁ | exact Fin.elim0 j₂
      | simp only [Equiv.coe_fn_mk]
    · simp
    · by_cases h₂ : i₂ = n <;> by_cases hn : n = 0
      · subst h₂ hn; simp [SimpleGraph.pathGraph_adj]
      · subst h₂; simp [hn]
      · exact absurd hi₂ (by omega)
      · simp [h₂]
    · by_cases h₁ : i₁ = n <;> by_cases hn : n = 0
      · subst h₁ hn; simp [SimpleGraph.pathGraph_adj, eq_comm]
      · subst h₁; simp [hn]
      · exact absurd hi₁ (by omega)
      · simp [h₁]
    · by_cases h₁ : i₁ = n <;> by_cases h₂ : i₂ = n
      · subst h₁ h₂; simp
      · by_cases hn : n = 0
        · exact absurd hi₂ (by omega)
        · subst h₁; simp [h₂, hn, SimpleGraph.pathGraph_adj]; omega
      · by_cases hn : n = 0
        · exact absurd hi₁ (by omega)
        · subst h₂; simp [h₁, hn, SimpleGraph.pathGraph_adj]; omega
      · simp [h₁, h₂]

private lemma card_edgeFinset_attachPendantPaths_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (n : ℕ) :
    (G.attachPendantPaths u n 0).edgeFinset.card = G.edgeFinset.card + n := by
  classical
  induction n with
  | zero =>
    rw [(SimpleGraph.attachPendantPathsZeroZeroIso G u).card_edgeFinset_eq, add_zero]
  | succ n ih =>
    rw [(attachPendantPathsSuccWedgeIso G u n).card_edgeFinset_eq,
      SimpleGraph.card_edgeFinset_wedgeGraph,
      SimpleGraph.card_edgeFinset_pathGraph, ih]
    omega

/-- `G(p, q; n)` is bicyclic for `p, q ≥ 3`. -/
theorem isBicyclic_inftyPendantGraph (p q n : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (inftyPendantGraph p q n (by omega) (by omega)).IsBicyclic := by
  rw [SimpleGraph.isBicyclic_iff]
  refine ⟨connected_inftyPendantGraph p q n (by omega) (by omega), ?_⟩
  change ((inftyGraph p 1 q (by omega) (by decide) (by omega)).attachPendantPaths
    (inftyCenter p q (by omega) (by omega)) n 0).edgeFinset.card =
    Fintype.card (InftyVert p 1 q (by decide) (by omega) ⊕ Fin n ⊕ Fin 0) + 1
  rw [card_edgeFinset_attachPendantPaths_zero,
    card_edgeFinset_inftyGraph p 1 q hp (by decide) hq]
  have hcard : Fintype.card (InftyVert p 1 q (by decide) (by omega) ⊕ Fin n ⊕ Fin 0) =
      Fintype.card (InftyVert p 1 q (by decide) (by omega)) + (n + 0) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
  rw [hcard, card_inftyVert p 1 q (by omega) (by decide) (by omega)]
  omega

end InftyDefinitions

/-! ### 2. Bridge Contraction and Planted-Tree Determinant Collapse -/

section BridgeReduction

private abbrev InftyRightTail (m q : ℕ) (hq : 1 ≤ q) :
    SimpleGraph (Fin (m + 1) ⊕ {w : Fin q // w ≠ ⟨0, hq⟩}) :=
  (SimpleGraph.pathGraph (m + 1)).wedgeGraph (SimpleGraph.cycleGraph q) ⟨m, Nat.lt_succ_self m⟩
    ⟨0, hq⟩

private def inftyBridgeSplitIso (p q m r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((SimpleGraph.cycleGraph p).attachPendantPaths ⟨0, hp⟩ r 0).bridgeJoin
      (InftyRightTail m q hq) (.inl ⟨0, hp⟩) (.inl ⟨0, Nat.zero_lt_succ m⟩) ≃g
      (inftyGraph p (m + 2) q hp (by omega) hq).attachPendantPaths
        (inftyLeftRoot p (m + 2) q hp (by omega) hq) r 0 where
  toFun
  | .inl (.inl a) => .inl (.inl (.inl a))
  | .inl (.inr (.inl i)) => .inr (.inl i)
  | .inl (.inr (.inr j)) => Fin.elim0 j
  | .inr (.inl s) =>
      .inl (.inl (.inr ⟨s.succ, fun h ↦ Fin.succ_ne_zero s (Fin.ext (congrArg Fin.val h))⟩))
  | .inr (.inr c) => .inl (.inr c)
  invFun
  | .inl (.inl (.inl a)) => .inl (.inl a)
  | .inl (.inl (.inr ⟨⟨0, _⟩, hw⟩)) => absurd rfl hw
  | .inl (.inl (.inr ⟨⟨s + 1, hs⟩, _⟩)) => .inr (.inl ⟨s, Nat.succ_lt_succ_iff.mp hs⟩)
  | .inl (.inr c) => .inr (.inr c)
  | .inr (.inl i) => .inl (.inr (.inl i))
  | .inr (.inr j) => Fin.elim0 j
  left_inv := by
    rintro ((a | i | j) | (s | c))
    · rfl
    · rfl
    · exact Fin.elim0 j
    · rfl
    · rfl
  right_inv := by
    rintro (((a | ⟨⟨_ | s, hs⟩, hw⟩) | c) | i | j)
    · rfl
    · exact absurd rfl hw
    · rfl
    · rfl
    · rfl
    · exact Fin.elim0 j
  map_rel_iff' := by
    rintro ((a₁ | i₁ | j₁) | (s₁ | c₁)) ((a₂ | i₂ | j₂) | (s₂ | c₂))
    all_goals first
      | exact Fin.elim0 j₁ | exact Fin.elim0 j₂
      | simp only [Equiv.coe_fn_mk]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, inftyGraph_adj_inl_inl_inl_inl]
      simp
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inr_inl, SimpleGraph.bridgeJoin_adj_inl_inl]
      simp only [SimpleGraph.attachPendantPaths_adj_inl_inr_inl, inftyLeftRoot_def, Sum.inl.injEq]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.bridgeJoin_adj_inl_inr,
        inftyGraph_adj_inl_inl_inl_inr]
      simp only [SimpleGraph.pathGraph_adj, Sum.inl.injEq, Fin.val_succ, Fin.ext_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl (by omega)⟩⟩
      rcases h2 with h2 | h2 <;> omega
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.bridgeJoin_adj_inl_inr,
        inftyGraph_adj_inl_inr]
      simp [inftyJoinVert_add_two]
    · rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl, SimpleGraph.bridgeJoin_adj_inl_inl]
      simp only [SimpleGraph.attachPendantPaths_adj_inr_inl_inl, inftyLeftRoot_def, Sum.inl.injEq]
    · simp
    · rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl, SimpleGraph.bridgeJoin_adj_inl_inr]
      simp only [inftyLeftRoot_def, Sum.inl.injEq, reduceCtorEq, false_and]
    · rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl, SimpleGraph.bridgeJoin_adj_inl_inr]
      simp [inftyLeftRoot_def]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.bridgeJoin_adj_inr_inl,
        inftyGraph_adj_inl_inr_inl_inl]
      simp only [SimpleGraph.pathGraph_adj, Sum.inl.injEq, Fin.val_succ, Fin.ext_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl (by omega)⟩⟩
      rcases h2 with h2 | h2 <;> omega
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inr_inl, SimpleGraph.bridgeJoin_adj_inr_inl]
      simp only [inftyLeftRoot_def, Sum.inl.injEq, reduceCtorEq, false_and]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.bridgeJoin_adj_inr_inr,
        inftyGraph_adj_inl_inr_inl_inr]
      simp [InftyRightTail, SimpleGraph.pathGraph_adj]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.bridgeJoin_adj_inr_inr,
        inftyGraph_adj_inl_inr]
      simp only [InftyRightTail, SimpleGraph.wedgeGraph_adj_inl_inr, inftyJoinVert_add_two,
        Sum.inr.injEq, Subtype.mk.injEq, Fin.ext_iff, Fin.val_succ]
      exact and_congr_left fun _ ↦ by omega
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.bridgeJoin_adj_inr_inl,
        inftyGraph_adj_inr_inl]
      simp [inftyJoinVert_add_two]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inr_inl, SimpleGraph.bridgeJoin_adj_inr_inl]
      simp [inftyLeftRoot_def]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.bridgeJoin_adj_inr_inr,
        inftyGraph_adj_inr_inl]
      simp only [InftyRightTail, SimpleGraph.wedgeGraph_adj_inr_inl, inftyJoinVert_add_two,
        Sum.inr.injEq, Subtype.mk.injEq, Fin.ext_iff, Fin.val_succ]
      exact and_congr_left fun _ ↦ by omega
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.bridgeJoin_adj_inr_inr,
        inftyGraph_adj_inr_inr]
      simp [InftyRightTail]

private def inftyWedgeTip (p q m r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (Fin p ⊕ Fin r ⊕ Fin 0) ⊕
      {w : Fin (m + 1) ⊕ {c : Fin q // c ≠ ⟨0, hq⟩} // w ≠ .inl ⟨0, Nat.zero_lt_succ m⟩} :=
  if hr : r = 0 then .inl (.inl ⟨0, hp⟩)
  else .inl (.inr (.inl ⟨r - 1, by omega⟩))

private def inftyWedgeStepIso (p q m r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((((SimpleGraph.cycleGraph p).attachPendantPaths ⟨0, hp⟩ r 0).wedgeGraph
      (InftyRightTail m q hq) (.inl ⟨0, hp⟩) (.inl ⟨0, Nat.zero_lt_succ m⟩)).attachPendantPaths
        (inftyWedgeTip p q m r hp hq) 1 0) ≃g
      (inftyGraph p (m + 1) q hp (by omega) hq).attachPendantPaths
        (inftyLeftRoot p (m + 1) q hp (by omega) hq) (r + 1) 0 where
  toFun
  | .inl (.inl (.inl a)) => .inl (.inl (.inl a))
  | .inl (.inl (.inr (.inl i))) => .inr (.inl i.castSucc)
  | .inl (.inl (.inr (.inr j))) => Fin.elim0 j
  | .inl (.inr ⟨.inl s, hs⟩) => .inl (.inl (.inr ⟨s, fun h ↦ hs (congrArg Sum.inl h)⟩))
  | .inl (.inr ⟨.inr c, _⟩) => .inl (.inr c)
  | .inr (.inl _) => .inr (.inl (Fin.last r))
  | .inr (.inr j) => Fin.elim0 j
  invFun
  | .inl (.inl (.inl a)) => .inl (.inl (.inl a))
  | .inl (.inl (.inr s)) =>
      .inl (.inr ⟨.inl s.1, fun h ↦ s.2 (congrArg
        (fun x : Fin (m + 1) ⊕ {c : Fin q // c ≠ ⟨0, hq⟩} ↦
          match x with | .inl y => y | .inr _ => ⟨0, Nat.zero_lt_succ m⟩) h)⟩)
  | .inl (.inr c) => .inl (.inr ⟨.inr c, by simp⟩)
  | .inr (.inl ⟨i, hi⟩) =>
      if h : i = r then .inr (.inl 0)
      else .inl (.inl (.inr (.inl ⟨i, by omega⟩)))
  | .inr (.inr j) => Fin.elim0 j
  left_inv := by
    rintro (((a | i | j) | ⟨s | c, hw⟩) | ⟨k, hk⟩ | j)
    · rfl
    · simp [show i.val ≠ r by omega]
    · exact Fin.elim0 j
    · rfl
    · rfl
    · obtain rfl : k = 0 := by omega
      simp [Fin.last]
    · exact Fin.elim0 j
  right_inv := by
    rintro (((a | s) | c) | ⟨i, hi⟩ | j)
    · rfl
    · rfl
    · rfl
    · dsimp only
      split_ifs with h
      · subst h; rfl
      · rfl
    · exact Fin.elim0 j
  map_rel_iff' := by
    rintro (((a₁ | i₁ | j₁) | ⟨s₁ | c₁, hw₁⟩) | ⟨k₁, hk₁⟩ | j₁)
      (((a₂ | i₂ | j₂) | ⟨s₂ | c₂, hw₂⟩) | ⟨k₂, hk₂⟩ | j₂)
    all_goals first
      | exact Fin.elim0 j₁ | exact Fin.elim0 j₂
      | simp only [Equiv.coe_fn_mk]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        SimpleGraph.wedgeGraph_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        inftyGraph_adj_inl_inl_inl_inl]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inr_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.wedgeGraph_adj_inl_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inr_inl]
      simp only [inftyLeftRoot_def, Fin.val_castSucc, Sum.inl.injEq]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        SimpleGraph.wedgeGraph_adj_inl_inr, inftyGraph_adj_inl_inl_inl_inr]
      simp [InftyRightTail]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        SimpleGraph.wedgeGraph_adj_inl_inr, inftyGraph_adj_inl_inr]
      by_cases hm : m = 0
      · subst hm; simp [InftyRightTail, inftyJoinVert_one]
      · simp [InftyRightTail, inftyJoinVert_def, hm]
    · obtain rfl : k₂ = 0 := by omega
      simp only [inftyWedgeTip]
      rw [SimpleGraph.attachPendantPaths_adj_inl_inr_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inr_inl]
      split_ifs with hr
      · subst hr; simp only [inftyLeftRoot_def, Fin.val_last, Sum.inl.injEq, and_true]
      · simp [inftyLeftRoot_def, Fin.last, hr]
    · rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.wedgeGraph_adj_inl_inl,
        SimpleGraph.attachPendantPaths_adj_inr_inl_inl]
      simp only [inftyLeftRoot_def, Fin.val_castSucc, Sum.inl.injEq]
    · rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inr_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.wedgeGraph_adj_inl_inl,
        SimpleGraph.attachPendantPaths_adj_inr_inl_inr_inl]
      simp [Fin.val_castSucc]
    · rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.wedgeGraph_adj_inl_inr]
      simp only [inftyLeftRoot_def, Sum.inl.injEq, reduceCtorEq, false_and]
    · rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.wedgeGraph_adj_inl_inr]
      simp [inftyLeftRoot_def]
    · obtain rfl : k₂ = 0 := by omega
      simp only [inftyWedgeTip]
      split_ifs with hr
      · exact absurd i₁.isLt (by omega)
      · have hlt : (i₁ : ℕ) < r := i₁.isLt
        rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inr_inl,
          SimpleGraph.attachPendantPaths_adj_inl_inr_inl]
        simp only [Fin.val_last, Fin.val_castSucc, Sum.inl.injEq, Sum.inr.injEq, and_true,
          Fin.ext_iff]
        omega
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        SimpleGraph.wedgeGraph_adj_inr_inl, inftyGraph_adj_inl_inr_inl_inl]
      simp [InftyRightTail]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inr_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.wedgeGraph_adj_inr_inl]
      simp only [inftyLeftRoot_def, Sum.inl.injEq, reduceCtorEq, false_and]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        SimpleGraph.wedgeGraph_adj_inr_inr, inftyGraph_adj_inl_inr_inl_inr]
      simp [InftyRightTail]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        SimpleGraph.wedgeGraph_adj_inr_inr, inftyGraph_adj_inl_inr]
      rcases m with _ | m'
      · exact absurd (Fin.ext (by omega)) (fun h ↦ hw₁ (congrArg Sum.inl h))
      · rw [InftyRightTail, SimpleGraph.wedgeGraph_adj_inl_inr, inftyJoinVert_add_two]
        simp only [Sum.inr.injEq, Subtype.mk.injEq]
    · obtain rfl : k₂ = 0 := by omega
      simp only [inftyWedgeTip]
      rw [SimpleGraph.attachPendantPaths_adj_inl_inr_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inr_inl]
      split_ifs <;> simp only [inftyLeftRoot_def, Sum.inl.injEq, reduceCtorEq, false_and]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        SimpleGraph.wedgeGraph_adj_inr_inl, inftyGraph_adj_inr_inl]
      by_cases hm : m = 0
      · subst hm; simp [InftyRightTail, inftyJoinVert_one]
      · simp [InftyRightTail, inftyJoinVert_def, hm]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inr_inl,
        SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.wedgeGraph_adj_inr_inl]
      simp [inftyLeftRoot_def]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        SimpleGraph.wedgeGraph_adj_inr_inr, inftyGraph_adj_inr_inl]
      rcases m with _ | m'
      · exact absurd (Fin.ext (by omega)) (fun h ↦ hw₂ (congrArg Sum.inl h))
      · rw [InftyRightTail, SimpleGraph.wedgeGraph_adj_inr_inl, inftyJoinVert_add_two]
        simp only [Sum.inr.injEq, Subtype.mk.injEq]
    · rw [SimpleGraph.attachPendantPaths_adj_inl_inl, SimpleGraph.attachPendantPaths_adj_inl_inl,
        SimpleGraph.wedgeGraph_adj_inr_inr, inftyGraph_adj_inr_inr]
      simp [InftyRightTail]
    · obtain rfl : k₂ = 0 := by omega
      simp only [inftyWedgeTip]
      rw [SimpleGraph.attachPendantPaths_adj_inl_inr_inl]
      split_ifs <;> simp [inftyLeftRoot_def]
    · obtain rfl : k₁ = 0 := by omega
      simp only [inftyWedgeTip]
      rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl,
        SimpleGraph.attachPendantPaths_adj_inr_inl_inl]
      split_ifs with hr
      · subst hr; simp only [inftyLeftRoot_def, Fin.val_last, Sum.inl.injEq, and_true]
      · simp [inftyLeftRoot_def, Fin.last, hr]
    · obtain rfl : k₁ = 0 := by omega
      simp only [inftyWedgeTip]
      split_ifs with hr
      · exact absurd i₂.isLt (by omega)
      · rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl,
          SimpleGraph.attachPendantPaths_adj_inr_inl_inr_inl]
        simp only [Fin.val_last, Fin.val_castSucc, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff,
          and_true]
        have hlt : (i₂ : ℕ) < r := i₂.isLt
        refine ⟨?_, fun h ↦ Or.inr (by omega)⟩
        rintro (h | h) <;> omega
    · obtain rfl : k₁ = 0 := by omega
      simp only [inftyWedgeTip]
      rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl,
        SimpleGraph.attachPendantPaths_adj_inr_inl_inl]
      split_ifs <;> simp only [inftyLeftRoot_def, Sum.inl.injEq, reduceCtorEq, false_and]
    · obtain rfl : k₁ = 0 := by omega
      simp only [inftyWedgeTip]
      rw [SimpleGraph.attachPendantPaths_adj_inr_inl_inl]
      split_ifs <;> simp [inftyLeftRoot_def]
    · obtain rfl : k₁ = 0 := by omega
      obtain rfl : k₂ = 0 := by omega
      simp

/-- **Iterated bridge-path contraction**: attaching a pendant path of length `r` at the left cycle
root of `\infty(p, m + 1, q)` yields the same distance-matrix determinant as `G(p, q; m + r)` over
any commutative ring `R`. -/
theorem det_distanceMatrix_inftyGraph_attachPendantPaths (p q m r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (R : Type*) [CommRing R] :
    (((inftyGraph p (m + 1) q hp (by omega) hq).attachPendantPaths
      (inftyLeftRoot p (m + 1) q hp (by omega) hq) r 0).distanceMatrix R).det =
      (inftyDistanceMatrix p q (m + r) hp hq R).det := by
  induction m generalizing r with
  | zero =>
    have h0 : ∀ k, r = k →
        (((inftyGraph p 1 q hp (by omega) hq).attachPendantPaths
          (inftyLeftRoot p 1 q hp (by omega) hq) r 0).distanceMatrix R).det =
        (((inftyGraph p 1 q hp (by omega) hq).attachPendantPaths
          (inftyLeftRoot p 1 q hp (by omega) hq) k 0).distanceMatrix R).det := by
      rintro _ rfl; rfl
    simpa [inftyDistanceMatrix_def, inftyPendantGraph_def, inftyCenter_def] using
      h0 (0 + r) (Nat.zero_add r).symm
  | succ m ih =>
    classical
    have hG₁ : ((SimpleGraph.cycleGraph p).attachPendantPaths ⟨0, hp⟩ r 0).Connected :=
      (connected_cycleGraph_of_pos hp).attachPendantPaths ⟨0, hp⟩ r 0
    have hG₂ : (InftyRightTail m q hq).Connected := by
      refine (SimpleGraph.connected_pathGraph.mpr (by omega)).wedgeGraph
        (connected_cycleGraph_of_pos hq) ⟨m, Nat.lt_succ_self m⟩ ⟨0, hq⟩
    have hsum : ∀ k, m + (r + 1) = k →
        (inftyDistanceMatrix p q (m + (r + 1)) hp hq R).det =
          (inftyDistanceMatrix p q k hp hq R).det := by
      rintro _ rfl; rfl
    calc
      (((inftyGraph p (m + 2) q hp (by omega) hq).attachPendantPaths
        (inftyLeftRoot p (m + 2) q hp (by omega) hq) r 0).distanceMatrix R).det
        = ((((SimpleGraph.cycleGraph p).attachPendantPaths ⟨0, hp⟩ r 0).bridgeJoin
            (InftyRightTail m q hq) (.inl ⟨0, hp⟩) (.inl ⟨0, Nat.zero_lt_succ m⟩)).distanceMatrix
              R).det := by
          convert ((inftyBridgeSplitIso p q m r hp hq).det_distanceMatrix_eq R).symm
      _ = (((((SimpleGraph.cycleGraph p).attachPendantPaths ⟨0, hp⟩ r 0).wedgeGraph
            (InftyRightTail m q hq) (.inl ⟨0, hp⟩)
            (.inl ⟨0, Nat.zero_lt_succ m⟩)).wedgeGraph (SimpleGraph.pathGraph 2)
              (.inl (.inl ⟨0, hp⟩)) 0).distanceMatrix R).det := by
          convert det_distanceMatrix_bridgeJoin_eq_wedge_pendant hG₁ hG₂ (.inl ⟨0, hp⟩)
            (.inl ⟨0, Nat.zero_lt_succ m⟩) R
      _ = (((((SimpleGraph.cycleGraph p).attachPendantPaths ⟨0, hp⟩ r 0).wedgeGraph
            (InftyRightTail m q hq) (.inl ⟨0, hp⟩)
            (.inl ⟨0, Nat.zero_lt_succ m⟩)).attachPendantPaths
              (.inl (.inl ⟨0, hp⟩)) 1 0).distanceMatrix R).det := by
          convert (attachPendantEdgeIso
            (((SimpleGraph.cycleGraph p).attachPendantPaths ⟨0, hp⟩ r 0).wedgeGraph
              (InftyRightTail m q hq) (.inl ⟨0, hp⟩) (.inl ⟨0, Nat.zero_lt_succ m⟩))
            (.inl (.inl ⟨0, hp⟩))).det_distanceMatrix_eq R
      _ = (((((SimpleGraph.cycleGraph p).attachPendantPaths ⟨0, hp⟩ r 0).wedgeGraph
            (InftyRightTail m q hq) (.inl ⟨0, hp⟩)
            (.inl ⟨0, Nat.zero_lt_succ m⟩)).attachPendantPaths
              (inftyWedgeTip p q m r hp hq) 1 0).distanceMatrix R).det := by
          convert det_distanceMatrix_attachPendant_one_indep
            (hG₁.wedgeGraph hG₂ (.inl ⟨0, hp⟩) (.inl ⟨0, Nat.zero_lt_succ m⟩))
            (.inl (.inl ⟨0, hp⟩)) (inftyWedgeTip p q m r hp hq) R
      _ = (((inftyGraph p (m + 1) q hp (by omega) hq).attachPendantPaths
            (inftyLeftRoot p (m + 1) q hp (by omega) hq) (r + 1) 0).distanceMatrix R).det := by
          convert (inftyWedgeStepIso p q m r hp hq).det_distanceMatrix_eq R
      _ = (inftyDistanceMatrix p q (m + (r + 1)) hp hq R).det := ih (r + 1)
      _ = (inftyDistanceMatrix p q (m + 1 + r) hp hq R).det := hsum (m + 1 + r) (by omega)

/-- **Planted-tree determinant collapse for bicyclic graphs with disjoint cycles**: any finite
bicyclic graph `G` of order `n + p + q - 1` containing `\infty(p, k, q)` (`p, q ≥ 3`, `k ≥ 1`) as
an induced subgraph has the same distance-matrix determinant as `G(p, q; n)` over any commutative
ring `R`. -/
theorem det_distanceMatrix_eq_inftyDistanceMatrix
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hBicyc : G.IsBicyclic) {p k q n : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) (hq : 3 ≤ q)
    (hcard : Fintype.card V = n + p + q - 1)
    (e : inftyGraph p k q (by omega) hk (by omega) ↪g G)
    (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det = (inftyDistanceMatrix p q n (by omega) (by omega) R).det := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hH_bicyc : (inftyGraph p k q hp1 hk hq1).IsBicyclic := isBicyclic_inftyGraph p k q hp hk hq
  have hEdge : G.edgeFinset.card + Fintype.card (InftyVert p k q hk hq1) =
      (inftyGraph p k q hp1 hk hq1).edgeFinset.card + Fintype.card V := by
    have h1 := hBicyc.2
    have h2 := hH_bicyc.2
    omega
  have hle : Fintype.card (InftyVert p k q hk hq1) ≤ Fintype.card V :=
    Fintype.card_le_of_injective e e.injective
  have hV_card : Fintype.card (InftyVert p k q hk hq1) = p + q + k - 2 :=
    card_inftyVert p k q hp1 hk hq1
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  subst hm
  have hm1 : 1 ≤ m + 1 := by omega
  have hsub :
      ∀ r, m + (Fintype.card V - Fintype.card (InftyVert p (m + 1) q hm1 hq1)) = r →
      (inftyDistanceMatrix p q
        (m + (Fintype.card V - Fintype.card (InftyVert p (m + 1) q hm1 hq1)))
        hp1 hq1 R).det =
      (inftyDistanceMatrix p q r hp1 hq1 R).det := by
    rintro _ rfl; rfl
  rw [SimpleGraph.det_distanceMatrix_eq_attachPendantPaths_of_embedding
      hBicyc.1 hH_bicyc.1 e hEdge (inftyLeftRoot p (m + 1) q hp1 hm1 hq1) R,
    det_distanceMatrix_inftyGraph_attachPendantPaths p q m _ hp1 hq1 R,
    hsub n (by omega)]

end BridgeReduction

/-! ### 3. Second-Order Determinant Recurrence for `G(p, q; n)` -/

section Recurrence

/-- **Second-order determinant recurrence for `G(p, q; n)`**: for `p, q ≥ 1` and `n : ℕ`,
`det D_{n + 2} = -4 det D_{n + 1} - 4 det D_n` over any commutative ring `R`. -/
theorem det_inftyDistanceMatrix_add_two (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (R : Type*) [CommRing R] :
    (inftyDistanceMatrix p q (n + 2) hp hq R).det =
      -4 * (inftyDistanceMatrix p q (n + 1) hp hq R).det -
        4 * (inftyDistanceMatrix p q n hp hq R).det := by
  simp only [inftyDistanceMatrix_def, inftyPendantGraph_def]
  exact SimpleGraph.det_distanceMatrix_attachPendantPaths_add_two
    (connected_inftyGraph p 1 q hp (by decide) hq) (inftyCenter p q hp hq) n R

/-- **Second-order determinant recurrence for `G(p, q; n)` (`n ≥ 2`)**: for `p, q ≥ 1` and
`n ≥ 2`, `det D_n = -4 det D_{n - 1} - 4 det D_{n - 2}` over any commutative ring `R`. -/
theorem det_inftyDistanceMatrix_rec (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hn : 2 ≤ n)
    (R : Type*) [CommRing R] :
    (inftyDistanceMatrix p q n hp hq R).det =
      -4 * (inftyDistanceMatrix p q (n - 1) hp hq R).det -
        4 * (inftyDistanceMatrix p q (n - 2) hp hq R).det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : ∀ k, m = k →
      (inftyDistanceMatrix p q (m + 2) hp hq R).det =
        -4 * (inftyDistanceMatrix p q (m + 1) hp hq R).det -
          4 * (inftyDistanceMatrix p q k hp hq R).det := by
    rintro _ rfl
    exact det_inftyDistanceMatrix_add_two p q m hp hq R
  simpa using hsub (m + 2 - 2) (Nat.add_sub_cancel m 2).symm

end Recurrence

end Papers.arxiv_1308_2281
