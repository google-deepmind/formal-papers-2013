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

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kamalian's Bipartite Graph Family $G(m)$

This module defines R. R. Kamalian's family of finite connected bipartite simple graphs $G(m)$
($m \ge 2$) from Section 1 of "Examples of cyclically-interval non-colorable bipartite graphs"
(`arXiv:1305.6866`) and establishes all structural invariants used in the non-colorability proof,
under standard Lean axioms.

## Main declarations

- **Vertex carrier and tripartition**: `KamalianVertex`, `kamalianVertexEquivSum`,
  `instFintypeKamalianVertex`, `instNonemptyKamalianVertex`, `kamalianVZero`, `kamalianVOne`,
  `kamalianVTwo`, pairwise disjointness (`disjoint_kamalianVZero_kamalianVOne`,
  `disjoint_kamalianVZero_kamalianVTwo`, `disjoint_kamalianVOne_kamalianVTwo`,
  `disjoint_kamalianVZero_union_kamalianVOne_kamalianVTwo`), and the partition identity
  `kamalianVZero_union_kamalianVOne_union_kamalianVTwo`.
- **Edge decomposition and graph structure**: `kamalianEPrime`, `kamalianEDoublePrime`,
  `kamalianGraph`, `instDecidableRelKamalianGraphAdj`, adjacency characterization lemmas
  (`kamalianGraph_adj_xZero_y`, `kamalianGraph_adj_xOne_y`, `kamalianGraph_adj_xZero_iff`,
  `kamalianGraph_adj_xOne_iff`, `kamalianGraph_adj_y_iff`), and `edgeSet_kamalianGraph`.
- **Connectivity, bipartiteness, degrees, and chromatic index**:
  `connected_kamalianGraph_of_pos`, `connected_kamalianGraph`, `kamalianTwoColoring`,
  `isBipartiteWith_kamalianGraph`, `isBipartite_kamalianGraph`,
  `degree_kamalianGraph_xZero`, `degree_kamalianGraph_xOne`, `degree_kamalianGraph_y`,
  `maxDegree_kamalianGraph`, and `chromaticNumber_lineGraph_kamalianGraph` (via Kőnig's theorem).
- **Order, size, and common-neighbor property**: `ncard_kamalianVZero`, `ncard_kamalianVOne`,
  `ncard_kamalianVTwo`, `even_three_mul_sq_sub`, `card_kamalianVertex`, `card_kamalianVertex_rat`,
  `card_edgeFinset_kamalianGraph`, `ncard_edgeSet_kamalianGraph`, `exists_xOne_adj_adj`, and
  concrete benchmarks at $m = 2$ (plus non-vacuity and $m = 1$ sharpness).

## Source correspondence

- `Examples_Article.tex`, Section 1 (Definition of $V_{0,m}$,
  $V_{1,m}$, $V_{2,m}$, $E'_m$, $E''_{i,j,m}$, $G(m)$; bipartite structure, $\Delta(G(m)) =
  \chi'(G(m)) = m^2$, $|V(G(m))| = \frac{3m^2 - m}{2} + 1$, $|E(G(m))| = m^3$; standing
  connectedness assumption; and common-neighbor existence in $V_{1,m}$ for pairs in $V_{2,m}$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1305_6866

/-! ### 1. Vertex carrier and tripartition of $G(m)$ -/

/-- Vertex type of Kamalian's graph $G(m)$: the single apex `xZero` ($x_0$), unordered index
pairs `xOne p` ($x_{i,j}$ with $i < j$), and grid vertices `y p` ($y_{p,q}$). -/
inductive KamalianVertex (m : ℕ) : Type
  | xZero : KamalianVertex m
  | xOne (p : {p : Fin m × Fin m // p.1 < p.2}) : KamalianVertex m
  | y (p : Fin m × Fin m) : KamalianVertex m
  deriving DecidableEq

/-- Canonical equivalence decomposing `KamalianVertex m` into its three parts
$V_{0,m} \sqcup V_{1,m} \sqcup V_{2,m}$. -/
def kamalianVertexEquivSum (m : ℕ) :
    KamalianVertex m ≃ Unit ⊕ {p : Fin m × Fin m // p.1 < p.2} ⊕ (Fin m × Fin m) where
  toFun
    | .xZero => .inl ()
    | .xOne p => .inr (.inl p)
    | .y p => .inr (.inr p)
  invFun
    | .inl () => .xZero
    | .inr (.inl p) => .xOne p
    | .inr (.inr p) => .y p
  left_inv
    | .xZero => rfl
    | .xOne _ => rfl
    | .y _ => rfl
  right_inv
    | .inl () => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

/-- Definitional expansion of `kamalianVertexEquivSum`. -/
lemma kamalianVertexEquivSum_def (m : ℕ) :
    kamalianVertexEquivSum m =
      { toFun := fun
          | .xZero => .inl ()
          | .xOne p => .inr (.inl p)
          | .y p => .inr (.inr p)
        invFun := fun
          | .inl () => .xZero
          | .inr (.inl p) => .xOne p
          | .inr (.inr p) => .y p
        left_inv := fun
          | .xZero => rfl
          | .xOne _ => rfl
          | .y _ => rfl
        right_inv := fun
          | .inl () => rfl
          | .inr (.inl _) => rfl
          | .inr (.inr _) => rfl } := rfl

@[simp, grind =]
theorem kamalianVertexEquivSum_apply_xZero (m : ℕ) :
    kamalianVertexEquivSum m .xZero = .inl () := rfl

@[simp, grind =]
theorem kamalianVertexEquivSum_apply_xOne {m : ℕ}
    (p : {p : Fin m × Fin m // p.1 < p.2}) :
    kamalianVertexEquivSum m (.xOne p) = .inr (.inl p) := rfl

@[simp, grind =]
theorem kamalianVertexEquivSum_apply_y {m : ℕ} (p : Fin m × Fin m) :
    kamalianVertexEquivSum m (.y p) = .inr (.inr p) := rfl

@[simp, grind =]
theorem kamalianVertexEquivSum_symm_apply_inl (m : ℕ) :
    (kamalianVertexEquivSum m).symm (.inl ()) = .xZero := rfl

@[simp, grind =]
theorem kamalianVertexEquivSum_symm_apply_inr_inl {m : ℕ}
    (p : {p : Fin m × Fin m // p.1 < p.2}) :
    (kamalianVertexEquivSum m).symm (.inr (.inl p)) = .xOne p := rfl

@[simp, grind =]
theorem kamalianVertexEquivSum_symm_apply_inr_inr {m : ℕ} (p : Fin m × Fin m) :
    (kamalianVertexEquivSum m).symm (.inr (.inr p)) = .y p := rfl

/-- General pointwise evaluation of `kamalianVertexEquivSum`. -/
theorem kamalianVertexEquivSum_apply (m : ℕ) (v : KamalianVertex m) :
    kamalianVertexEquivSum m v = match v with
      | .xZero => .inl ()
      | .xOne p => .inr (.inl p)
      | .y p => .inr (.inr p) := by
  cases v <;> rfl

/-- General pointwise evaluation of `(kamalianVertexEquivSum m).symm`. -/
theorem kamalianVertexEquivSum_symm_apply (m : ℕ)
    (z : Unit ⊕ {p : Fin m × Fin m // p.1 < p.2} ⊕ (Fin m × Fin m)) :
    (kamalianVertexEquivSum m).symm z = match z with
      | .inl () => .xZero
      | .inr (.inl p) => .xOne p
      | .inr (.inr p) => .y p := by
  rcases z with u | (p | p)
  · rfl
  · rfl
  · rfl

/-- Finite type instance for `KamalianVertex m` induced by `kamalianVertexEquivSum m`. -/
instance instFintypeKamalianVertex (m : ℕ) : Fintype (KamalianVertex m) :=
  Fintype.ofEquiv _ (kamalianVertexEquivSum m).symm

/-- Nonemptiness instance for `KamalianVertex m`, witnessed by `xZero`. -/
instance instNonemptyKamalianVertex (m : ℕ) : Nonempty (KamalianVertex m) :=
  ⟨.xZero⟩

/-- The singleton vertex part $V_{0,m} = \{x_0\}$. -/
def kamalianVZero (m : ℕ) : Set (KamalianVertex m) := {.xZero}

/-- Definitional expansion of `kamalianVZero`. -/
lemma kamalianVZero_def (m : ℕ) : kamalianVZero m = ({.xZero} : Set (KamalianVertex m)) := rfl

@[simp, grind =]
theorem mem_kamalianVZero_iff {m : ℕ} {v : KamalianVertex m} :
    v ∈ kamalianVZero m ↔ v = .xZero := Iff.rfl

/-- The middle vertex part $V_{1,m} = \{x_{i,j} \mid 1 \le i < j \le m\}$. -/
def kamalianVOne (m : ℕ) : Set (KamalianVertex m) := Set.range KamalianVertex.xOne

/-- Definitional expansion of `kamalianVOne`. -/
lemma kamalianVOne_def (m : ℕ) :
    kamalianVOne m = Set.range (KamalianVertex.xOne (m := m)) := rfl

@[simp, grind =]
theorem mem_kamalianVOne_iff {m : ℕ} {v : KamalianVertex m} :
    v ∈ kamalianVOne m ↔ ∃ p, v = .xOne p :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩⟩

/-- The grid vertex part $V_{2,m} = \{y_{p,q} \mid 1 \le p, q \le m\}$. -/
def kamalianVTwo (m : ℕ) : Set (KamalianVertex m) := Set.range KamalianVertex.y

/-- Definitional expansion of `kamalianVTwo`. -/
lemma kamalianVTwo_def (m : ℕ) :
    kamalianVTwo m = Set.range (KamalianVertex.y (m := m)) := rfl

@[simp, grind =]
theorem mem_kamalianVTwo_iff {m : ℕ} {v : KamalianVertex m} :
    v ∈ kamalianVTwo m ↔ ∃ p, v = .y p :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩⟩

/-- Disjointness of $V_{0,m}$ and $V_{1,m}$. -/
theorem disjoint_kamalianVZero_kamalianVOne (m : ℕ) :
    Disjoint (kamalianVZero m) (kamalianVOne m) := by
  refine Set.disjoint_left.mpr fun v hv0 hv1 ↦ ?_
  rw [mem_kamalianVZero_iff] at hv0
  rw [mem_kamalianVOne_iff] at hv1
  rcases hv1 with ⟨p, hp⟩
  cases hv0 ▸ hp

/-- Disjointness of $V_{0,m}$ and $V_{2,m}$. -/
theorem disjoint_kamalianVZero_kamalianVTwo (m : ℕ) :
    Disjoint (kamalianVZero m) (kamalianVTwo m) := by
  refine Set.disjoint_left.mpr fun v hv0 hv2 ↦ ?_
  rw [mem_kamalianVZero_iff] at hv0
  rw [mem_kamalianVTwo_iff] at hv2
  rcases hv2 with ⟨p, hp⟩
  cases hv0 ▸ hp

/-- Disjointness of $V_{1,m}$ and $V_{2,m}$. -/
theorem disjoint_kamalianVOne_kamalianVTwo (m : ℕ) :
    Disjoint (kamalianVOne m) (kamalianVTwo m) := by
  refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  rw [mem_kamalianVOne_iff] at hv1
  rw [mem_kamalianVTwo_iff] at hv2
  rcases hv1 with ⟨p, rfl⟩
  rcases hv2 with ⟨q, hq⟩
  cases hq

/-- Disjointness of $V_{0,m} \cup V_{1,m}$ from $V_{2,m}$. -/
theorem disjoint_kamalianVZero_union_kamalianVOne_kamalianVTwo (m : ℕ) :
    Disjoint (kamalianVZero m ∪ kamalianVOne m) (kamalianVTwo m) :=
  disjoint_kamalianVZero_kamalianVTwo m |>.union_left (disjoint_kamalianVOne_kamalianVTwo m)

/-- The three vertex parts $V_{0,m}$, $V_{1,m}$, $V_{2,m}$ cover `KamalianVertex m`. -/
theorem kamalianVZero_union_kamalianVOne_union_kamalianVTwo (m : ℕ) :
    kamalianVZero m ∪ kamalianVOne m ∪ kamalianVTwo m = Set.univ := by
  ext v
  simp only [Set.mem_union, mem_kamalianVZero_iff, mem_kamalianVOne_iff, mem_kamalianVTwo_iff,
    Set.mem_univ, iff_true]
  cases v with
  | xZero => exact Or.inl (Or.inl rfl)
  | xOne p => exact Or.inl (Or.inr ⟨p, rfl⟩)
  | y p => exact Or.inr ⟨p, rfl⟩

/-! ### 2. Edge decomposition and simple graph $G(m)$ -/

/-- The edge subset $E'_m = \{(x_0, y_{p,q}) \mid 1 \le p, q \le m\}$. -/
def kamalianEPrime (m : ℕ) : Set (Sym2 (KamalianVertex m)) :=
  {e | ∃ p : Fin m × Fin m, e = s(.xZero, .y p)}

/-- Definitional expansion of `kamalianEPrime`. -/
lemma kamalianEPrime_def (m : ℕ) :
    kamalianEPrime m = {e | ∃ p : Fin m × Fin m, e = s(.xZero, .y p)} := rfl

@[simp, grind =]
theorem mem_kamalianEPrime_iff {m : ℕ} {e : Sym2 (KamalianVertex m)} :
    e ∈ kamalianEPrime m ↔ ∃ p : Fin m × Fin m, e = s(.xZero, .y p) := Iff.rfl

/-- The edge subset $E''_{i,j,m} = \{(x_{i,j}, y_{i,q})\} \cup \{(x_{i,j}, y_{j,q})\}$. -/
def kamalianEDoublePrime {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2}) :
    Set (Sym2 (KamalianVertex m)) :=
  {e | (∃ q : Fin m, e = s(.xOne p, .y (p.1.1, q))) ∨
       (∃ q : Fin m, e = s(.xOne p, .y (p.1.2, q)))}

/-- Definitional expansion of `kamalianEDoublePrime`. -/
lemma kamalianEDoublePrime_def {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2}) :
    kamalianEDoublePrime p =
      {e | (∃ q : Fin m, e = s(.xOne p, .y (p.1.1, q))) ∨
           (∃ q : Fin m, e = s(.xOne p, .y (p.1.2, q)))} := rfl

@[simp, grind =]
theorem mem_kamalianEDoublePrime_iff {m : ℕ}
    {p : {p : Fin m × Fin m // p.1 < p.2}} {e : Sym2 (KamalianVertex m)} :
    e ∈ kamalianEDoublePrime p ↔
      (∃ q : Fin m, e = s(.xOne p, .y (p.1.1, q))) ∨
      (∃ q : Fin m, e = s(.xOne p, .y (p.1.2, q))) := Iff.rfl

/-- Kamalian's bipartite simple graph $G(m)$ on `KamalianVertex m`. -/
def kamalianGraph (m : ℕ) : SimpleGraph (KamalianVertex m) where
  Adj
    | .xZero, .y _ => True
    | .y _, .xZero => True
    | .xOne u, .y p => p.1 = u.1.1 ∨ p.1 = u.1.2
    | .y p, .xOne u => p.1 = u.1.1 ∨ p.1 = u.1.2
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional expansion of `kamalianGraph`. -/
lemma kamalianGraph_def (m : ℕ) :
    kamalianGraph m =
      { Adj := fun u v ↦ match u, v with
          | .xZero, .y _ => True
          | .y _, .xZero => True
          | .xOne u, .y p => p.1 = u.1.1 ∨ p.1 = u.1.2
          | .y p, .xOne u => p.1 = u.1.1 ∨ p.1 = u.1.2
          | _, _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := rfl

/-- Decidable adjacency instance for `kamalianGraph m`. -/
instance instDecidableRelKamalianGraphAdj (m : ℕ) :
    DecidableRel (kamalianGraph m).Adj
  | .xZero, .xZero => isFalse id
  | .xZero, .xOne _ => isFalse id
  | .xZero, .y _ => isTrue trivial
  | .xOne _, .xZero => isFalse id
  | .xOne _, .xOne _ => isFalse id
  | .xOne u, .y p => inferInstanceAs (Decidable (p.1 = u.1.1 ∨ p.1 = u.1.2))
  | .y _, .xZero => isTrue trivial
  | .y p, .xOne u => inferInstanceAs (Decidable (p.1 = u.1.1 ∨ p.1 = u.1.2))
  | .y _, .y _ => isFalse id

/-- `xZero` is non-adjacent to itself in `kamalianGraph m`. -/
theorem kamalianGraph_adj_xZero_xZero (m : ℕ) :
    ¬ (kamalianGraph m).Adj .xZero .xZero :=
  (kamalianGraph m).irrefl

@[simp]
theorem kamalianGraph_adj_xZero_xOne {m : ℕ}
    (u : {p : Fin m × Fin m // p.1 < p.2}) :
    ¬ (kamalianGraph m).Adj .xZero (.xOne u) := id

@[simp]
theorem kamalianGraph_adj_xOne_xZero {m : ℕ}
    (u : {p : Fin m × Fin m // p.1 < p.2}) :
    ¬ (kamalianGraph m).Adj (.xOne u) .xZero := id

@[simp]
theorem kamalianGraph_adj_xOne_xOne {m : ℕ}
    (u v : {p : Fin m × Fin m // p.1 < p.2}) :
    ¬ (kamalianGraph m).Adj (.xOne u) (.xOne v) := id

@[simp]
theorem kamalianGraph_adj_y_y {m : ℕ} (p q : Fin m × Fin m) :
    ¬ (kamalianGraph m).Adj (.y p) (.y q) := id

@[simp]
theorem kamalianGraph_adj_xZero_y {m : ℕ} (p : Fin m × Fin m) :
    (kamalianGraph m).Adj .xZero (.y p) := trivial

@[simp]
theorem kamalianGraph_adj_y_xZero {m : ℕ} (p : Fin m × Fin m) :
    (kamalianGraph m).Adj (.y p) .xZero := trivial

@[simp, grind =]
theorem kamalianGraph_adj_xOne_y {m : ℕ}
    (u : {p : Fin m × Fin m // p.1 < p.2}) (p : Fin m × Fin m) :
    (kamalianGraph m).Adj (.xOne u) (.y p) ↔ p.1 = u.1.1 ∨ p.1 = u.1.2 := Iff.rfl

@[simp, grind =]
theorem kamalianGraph_adj_y_xOne {m : ℕ}
    (p : Fin m × Fin m) (u : {p : Fin m × Fin m // p.1 < p.2}) :
    (kamalianGraph m).Adj (.y p) (.xOne u) ↔ p.1 = u.1.1 ∨ p.1 = u.1.2 := Iff.rfl

/-- Characterization of neighbors of `xZero` in `kamalianGraph m`. -/
theorem kamalianGraph_adj_xZero_iff {m : ℕ} (v : KamalianVertex m) :
    (kamalianGraph m).Adj .xZero v ↔ ∃ p : Fin m × Fin m, v = .y p := by
  cases v <;> simp

/-- Characterization of neighbors of `xOne u` in `kamalianGraph m`. -/
theorem kamalianGraph_adj_xOne_iff {m : ℕ}
    (u : {p : Fin m × Fin m // p.1 < p.2}) (v : KamalianVertex m) :
    (kamalianGraph m).Adj (.xOne u) v ↔
      ∃ p : Fin m × Fin m, v = .y p ∧ (p.1 = u.1.1 ∨ p.1 = u.1.2) := by
  cases v <;> simp

/-- Characterization of neighbors of `y p` in `kamalianGraph m`. -/
theorem kamalianGraph_adj_y_iff {m : ℕ}
    (p : Fin m × Fin m) (v : KamalianVertex m) :
    (kamalianGraph m).Adj (.y p) v ↔
      v = .xZero ∨ ∃ u : {q : Fin m × Fin m // q.1 < q.2},
        v = .xOne u ∧ (p.1 = u.1.1 ∨ p.1 = u.1.2) := by
  cases v <;> simp

private lemma xOne_y_mem_iUnion_kamalianEDoublePrime_iff {m : ℕ}
    (u : {p : Fin m × Fin m // p.1 < p.2}) (p : Fin m × Fin m) :
    s(KamalianVertex.xOne u, KamalianVertex.y p) ∈
        ⋃ w : {q : Fin m × Fin m // q.1 < q.2}, kamalianEDoublePrime w ↔
      p.1 = u.1.1 ∨ p.1 = u.1.2 := by
  simp only [Set.mem_iUnion, mem_kamalianEDoublePrime_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨w, ⟨q, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨q, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · cases h1; cases h2; exact Or.inl rfl
    · cases h1
    · cases h1; cases h2; exact Or.inr rfl
    · cases h1
  · rintro (hp | hp)
    · refine ⟨u, Or.inl ⟨p.2, Or.inl ⟨rfl, congrArg KamalianVertex.y ?_⟩⟩⟩
      exact Prod.ext hp rfl
    · refine ⟨u, Or.inr ⟨p.2, Or.inl ⟨rfl, congrArg KamalianVertex.y ?_⟩⟩⟩
      exact Prod.ext hp rfl

/-- The edge set of `kamalianGraph m` coincides with $E'_m \cup \bigcup_{i < j} E''_{i,j,m}$. -/
theorem edgeSet_kamalianGraph (m : ℕ) :
    (kamalianGraph m).edgeSet =
      kamalianEPrime m ∪
        ⋃ u : {p : Fin m × Fin m // p.1 < p.2}, kamalianEDoublePrime u := by
  refine Set.ext <| Sym2.ind fun a b ↦ ?_
  rw [SimpleGraph.mem_edgeSet, Set.mem_union]
  cases a <;> cases b
  · simp
  · simp
  · simp only [kamalianGraph_adj_xZero_y, mem_kamalianEPrime_iff, true_iff]
    exact Or.inl ⟨_, rfl⟩
  · simp
  · simp
  · simp only [kamalianGraph_adj_xOne_y, mem_kamalianEPrime_iff, Sym2.eq_iff]
    constructor
    · intro h
      exact Or.inr ((xOne_y_mem_iUnion_kamalianEDoublePrime_iff _ _).mpr h)
    · rintro (⟨p, ⟨h0, _⟩ | ⟨h0, _⟩⟩ | h)
      · cases h0
      · cases h0
      · exact (xOne_y_mem_iUnion_kamalianEDoublePrime_iff _ _).mp h
  · simp only [kamalianGraph_adj_y_xZero, mem_kamalianEPrime_iff, true_iff]
    exact Or.inl ⟨_, Sym2.eq_swap⟩
  · rw [Sym2.eq_swap]
    simp only [kamalianGraph_adj_y_xOne, mem_kamalianEPrime_iff, Sym2.eq_iff]
    constructor
    · intro h
      exact Or.inr ((xOne_y_mem_iUnion_kamalianEDoublePrime_iff _ _).mpr h)
    · rintro (⟨p, ⟨h0, _⟩ | ⟨h0, _⟩⟩ | h)
      · cases h0
      · cases h0
      · exact (xOne_y_mem_iUnion_kamalianEDoublePrime_iff _ _).mp h
  · simp

/-! ### 3. Connectivity and bipartiteness of $G(m)$ -/

/-- `kamalianGraph m` is connected for every positive `m ≥ 1`. -/
theorem connected_kamalianGraph_of_pos {m : ℕ} (hm : 1 ≤ m) :
    (kamalianGraph m).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := kamalianGraph m)).mpr
    ⟨.xZero, fun v ↦ ?_⟩
  cases v with
  | xZero => exact SimpleGraph.Reachable.rfl
  | y p => exact (kamalianGraph_adj_xZero_y p).reachable
  | xOne u =>
    let q₀ : Fin m := ⟨0, hm⟩
    have hxy : (kamalianGraph m).Adj .xZero (.y (u.1.1, q₀)) := kamalianGraph_adj_xZero_y _
    have hyx : (kamalianGraph m).Adj (.y (u.1.1, q₀)) (.xOne u) :=
      (kamalianGraph_adj_y_xOne _ _).mpr (Or.inl rfl)
    exact hxy.reachable.trans hyx.reachable

/-- `kamalianGraph m` is connected for every `m ≥ 2`. -/
theorem connected_kamalianGraph {m : ℕ} (hm : 2 ≤ m) :
    (kamalianGraph m).Connected :=
  connected_kamalianGraph_of_pos (by omega)

/-- Explicit 2-coloring of `kamalianGraph m` separating $V_{0,m} \cup V_{1,m}$ and $V_{2,m}$. -/
def kamalianTwoColoring (m : ℕ) : (kamalianGraph m).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk
    (fun v ↦ match v with
      | .xZero => 0
      | .xOne _ => 0
      | .y _ => 1)
    (fun {u v} hadj ↦ by
      cases u <;> cases v <;> simp at hadj ⊢)

/-- Definitional expansion of `kamalianTwoColoring`. -/
lemma kamalianTwoColoring_def (m : ℕ) :
    kamalianTwoColoring m =
      SimpleGraph.Coloring.mk
        (fun v ↦ match v with
          | .xZero => 0
          | .xOne _ => 0
          | .y _ => 1)
        (fun {u v} hadj ↦ by
          cases u <;> cases v <;> simp at hadj ⊢) := rfl

@[simp, grind =]
theorem kamalianTwoColoring_xZero (m : ℕ) :
    kamalianTwoColoring m .xZero = 0 := rfl

@[simp, grind =]
theorem kamalianTwoColoring_xOne {m : ℕ}
    (p : {p : Fin m × Fin m // p.1 < p.2}) :
    kamalianTwoColoring m (.xOne p) = 0 := rfl

@[simp, grind =]
theorem kamalianTwoColoring_y {m : ℕ} (p : Fin m × Fin m) :
    kamalianTwoColoring m (.y p) = 1 := rfl

/-- Explicit bipartition of `kamalianGraph m` into $V_{0,m} \cup V_{1,m}$ and $V_{2,m}$. -/
theorem isBipartiteWith_kamalianGraph (m : ℕ) :
    (kamalianGraph m).IsBipartiteWith (kamalianVZero m ∪ kamalianVOne m) (kamalianVTwo m) where
  disjoint := disjoint_kamalianVZero_union_kamalianVOne_kamalianVTwo m
  mem_of_adj u v hadj := by
    cases u <;> cases v <;> simp at hadj ⊢

/-- `kamalianGraph m` is bipartite for all `m : ℕ`. -/
theorem isBipartite_kamalianGraph (m : ℕ) : (kamalianGraph m).IsBipartite :=
  (isBipartiteWith_kamalianGraph m).isBipartite

/-! ### 4. Vertex degrees, maximum degree, and chromatic index -/

/-- Exact neighbor finset of `xZero` in `kamalianGraph m`. -/
theorem neighborFinset_kamalianGraph_xZero (m : ℕ) :
    (kamalianGraph m).neighborFinset .xZero =
      Finset.univ.map ⟨KamalianVertex.y, fun _ _ h ↦ KamalianVertex.y.inj h⟩ := by
  ext v
  cases v with
  | xZero => simp
  | xOne _ => simp
  | y p =>
    simp only [SimpleGraph.mem_neighborFinset, kamalianGraph_adj_xZero_y, Finset.mem_map,
      Finset.mem_univ, true_and, true_iff]
    exact ⟨p, rfl⟩

/-- Exact degree of `xZero` in `kamalianGraph m`: $\deg(x_0) = m^2$. -/
theorem degree_kamalianGraph_xZero (m : ℕ) :
    (kamalianGraph m).degree .xZero = m ^ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_kamalianGraph_xZero,
    Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- Exact degree of `xOne u` in `kamalianGraph m`: $\deg(x_{i,j}) = 2m$. -/
theorem degree_kamalianGraph_xOne {m : ℕ}
    (u : {p : Fin m × Fin m // p.1 < p.2}) :
    (kamalianGraph m).degree (.xOne u) = 2 * m := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    show 2 * m = Fintype.card (Fin m ⊕ Fin m) by simp [two_mul], ← Finset.card_univ]
  refine (Finset.card_bij
    (fun s _ ↦ match s with
      | .inl q => KamalianVertex.y (u.1.1, q)
      | .inr q => KamalianVertex.y (u.1.2, q))
    ?_ ?_ ?_).symm
  · intro s _
    cases s with
    | inl q => simp
    | inr q => simp
  · intro s₁ _ s₂ _ heq
    cases s₁ with
    | inl q₁ =>
      cases s₂ with
      | inl q₂ => simp only [KamalianVertex.y.injEq, Prod.mk.injEq] at heq; rw [heq.2]
      | inr q₂ =>
        simp only [KamalianVertex.y.injEq, Prod.mk.injEq] at heq
        exact False.elim (ne_of_lt u.2 heq.1)
    | inr q₁ =>
      cases s₂ with
      | inl q₂ =>
        simp only [KamalianVertex.y.injEq, Prod.mk.injEq] at heq
        exact False.elim (ne_of_lt u.2 heq.1.symm)
      | inr q₂ => simp only [KamalianVertex.y.injEq, Prod.mk.injEq] at heq; rw [heq.2]
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    cases v with
    | xZero => simp at hv
    | xOne _ => simp at hv
    | y p =>
      rw [kamalianGraph_adj_xOne_y] at hv
      rcases hv with hp1 | hp2
      · refine ⟨.inl p.2, Finset.mem_univ _, ?_⟩
        exact congrArg KamalianVertex.y (Prod.ext hp1.symm rfl)
      · refine ⟨.inr p.2, Finset.mem_univ _, ?_⟩
        exact congrArg KamalianVertex.y (Prod.ext hp2.symm rfl)

private def yNeighborOfFin {m : ℕ} (p : Fin m × Fin m) (k : Fin m) : KamalianVertex m :=
  if hlt : k < p.1 then .xOne ⟨(k, p.1), hlt⟩
  else if hgt : p.1 < k then .xOne ⟨(p.1, k), hgt⟩
  else .xZero

private lemma yNeighborOfFin_of_lt {m : ℕ} {p : Fin m × Fin m} {k : Fin m} (h : k < p.1) :
    yNeighborOfFin p k = .xOne ⟨(k, p.1), h⟩ := by
  simp [yNeighborOfFin, h]

private lemma yNeighborOfFin_of_gt {m : ℕ} {p : Fin m × Fin m} {k : Fin m} (h : p.1 < k) :
    yNeighborOfFin p k = .xOne ⟨(p.1, k), h⟩ := by
  simp [yNeighborOfFin, not_lt_of_gt h, h]

private lemma yNeighborOfFin_of_eq {m : ℕ} (p : Fin m × Fin m) :
    yNeighborOfFin p p.1 = .xZero := by
  simp [yNeighborOfFin]

/-- Exact degree of `y p` in `kamalianGraph m`: $\deg(y_{p,q}) = m$. -/
theorem degree_kamalianGraph_y {m : ℕ} (p : Fin m × Fin m) :
    (kamalianGraph m).degree (.y p) = m := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  suffices h : ((kamalianGraph m).neighborFinset (.y p)).card =
      (Finset.univ : Finset (Fin m)).card by
    simpa using h
  refine (Finset.card_bij (fun k _ ↦ yNeighborOfFin p k) ?_ ?_ ?_).symm
  · intro k _
    rw [SimpleGraph.mem_neighborFinset]
    rcases lt_trichotomy k p.1 with h | h | h
    · rw [yNeighborOfFin_of_lt h]; simp
    · rw [h, yNeighborOfFin_of_eq]; simp
    · rw [yNeighborOfFin_of_gt h]; simp
  · intro k₁ _ k₂ _ heq
    rcases lt_trichotomy k₁ p.1 with h1 | h1 | h1 <;>
      rcases lt_trichotomy k₂ p.1 with h2 | h2 | h2
    · rw [yNeighborOfFin_of_lt h1, yNeighborOfFin_of_lt h2] at heq
      simp only [KamalianVertex.xOne.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact heq.1
    · rw [yNeighborOfFin_of_lt h1, h2, yNeighborOfFin_of_eq] at heq; cases heq
    · rw [yNeighborOfFin_of_lt h1, yNeighborOfFin_of_gt h2] at heq
      simp only [KamalianVertex.xOne.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact False.elim (ne_of_lt h1 heq.1)
    · rw [h1, yNeighborOfFin_of_eq, yNeighborOfFin_of_lt h2] at heq; cases heq
    · exact h1.trans h2.symm
    · rw [h1, yNeighborOfFin_of_eq, yNeighborOfFin_of_gt h2] at heq; cases heq
    · rw [yNeighborOfFin_of_gt h1, yNeighborOfFin_of_lt h2] at heq
      simp only [KamalianVertex.xOne.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact False.elim (ne_of_lt h2 heq.1.symm)
    · rw [yNeighborOfFin_of_gt h1, h2, yNeighborOfFin_of_eq] at heq; cases heq
    · rw [yNeighborOfFin_of_gt h1, yNeighborOfFin_of_gt h2] at heq
      simp only [KamalianVertex.xOne.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact heq.2
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    cases v with
    | xZero => exact ⟨p.1, Finset.mem_univ _, yNeighborOfFin_of_eq p⟩
    | y _ => simp at hv
    | xOne u =>
      rw [kamalianGraph_adj_y_xOne] at hv
      rcases hv with hp1 | hp2
      · refine ⟨u.1.2, Finset.mem_univ _, ?_⟩
        rw [yNeighborOfFin_of_gt (hp1 ▸ u.2)]
        exact congrArg KamalianVertex.xOne (Subtype.ext (Prod.ext hp1 rfl))
      · refine ⟨u.1.1, Finset.mem_univ _, ?_⟩
        rw [yNeighborOfFin_of_lt (hp2 ▸ u.2)]
        exact congrArg KamalianVertex.xOne (Subtype.ext (Prod.ext rfl hp2))

/-- Maximum degree of `kamalianGraph m` for `m ≥ 2`: $\Delta(G(m)) = m^2$. -/
theorem maxDegree_kamalianGraph {m : ℕ} (hm : 2 ≤ m) :
    (kamalianGraph m).maxDegree = m ^ 2 := by
  refine le_antisymm ((kamalianGraph m).maxDegree_le_of_forall_degree_le (m ^ 2) fun v ↦ ?_) ?_
  · cases v with
    | xZero => rw [degree_kamalianGraph_xZero]
    | xOne u =>
      rw [degree_kamalianGraph_xOne, sq]
      exact Nat.mul_le_mul_right m hm
    | y p =>
      rw [degree_kamalianGraph_y, sq]
      exact Nat.le_mul_self m
  · rw [← degree_kamalianGraph_xZero m]
    exact (kamalianGraph m).degree_le_maxDegree .xZero

/-- Chromatic index of `kamalianGraph m` for `m ≥ 2`: $\chi'(G(m)) = m^2$ by Kőnig's theorem. -/
theorem chromaticNumber_lineGraph_kamalianGraph {m : ℕ} (hm : 2 ≤ m) :
    (kamalianGraph m).lineGraph.chromaticNumber = m ^ 2 := by
  rw [(isBipartite_kamalianGraph m).chromaticNumber_lineGraph_eq_maxDegree,
    maxDegree_kamalianGraph hm]
  norm_cast

/-! ### 5. Order and size invariants of $G(m)$ -/

private def prodFinEquivPairs (m : ℕ) :
    {p : Fin m × Fin m // p.1 < p.2} ⊕ {p : Fin m × Fin m // p.1 < p.2} ⊕ Fin m ≃
      Fin m × Fin m where
  toFun
    | .inl p => p.1
    | .inr (.inl p) => (p.1.2, p.1.1)
    | .inr (.inr i) => (i, i)
  invFun p :=
    if h1 : p.1 < p.2 then .inl ⟨p, h1⟩
    else if h2 : p.2 < p.1 then .inr (.inl ⟨(p.2, p.1), h2⟩)
    else .inr (.inr p.1)
  left_inv x := by
    rcases x with ⟨⟨a, b⟩, hab⟩ | (⟨⟨a, b⟩, hab⟩ | i)
    · dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hab)]
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (not_lt_of_gt hab)),
        dite_eq_left_of_eq_true (eq_true hab)]
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl i)),
        dite_eq_right_of_eq_false (eq_false (lt_irrefl i))]
  right_inv p := by
    rcases p with ⟨a, b⟩
    dsimp only
    split_ifs with h1 h2
    · rfl
    · rfl
    · change (a, a) = (a, b)
      exact Prod.ext rfl (le_antisymm (not_lt.mp h2) (not_lt.mp h1))

private lemma two_mul_card_pairs_lt_add (m : ℕ) :
    2 * Fintype.card {p : Fin m × Fin m // p.1 < p.2} + m = m ^ 2 := by
  have hcard := Fintype.card_congr (prodFinEquivPairs m)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  nlinarith

/-- Parity of $3m^2 - m$ for every `m : ℕ`. -/
theorem even_three_mul_sq_sub (m : ℕ) : Even (3 * m ^ 2 - m) := by
  have hle : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have hpairs := two_mul_card_pairs_lt_add m
  refine ⟨m ^ 2 + Fintype.card {p : Fin m × Fin m // p.1 < p.2}, ?_⟩
  omega

/-- Cardinality of $V_{0,m}$: $|V_{0,m}| = 1$. -/
theorem ncard_kamalianVZero (m : ℕ) : (kamalianVZero m).ncard = 1 := by
  rw [kamalianVZero_def, Set.ncard_singleton]

/-- Cardinality of $V_{1,m}$: $|V_{1,m}| = \frac{m^2 - m}{2}$. -/
theorem ncard_kamalianVOne (m : ℕ) :
    (kamalianVOne m).ncard = (m ^ 2 - m) / 2 := by
  rw [kamalianVOne_def, Set.ncard_range_of_injective (fun _ _ h ↦ KamalianVertex.xOne.inj h),
    Nat.card_eq_fintype_card]
  have hpairs := two_mul_card_pairs_lt_add m
  omega

/-- Cardinality of $V_{2,m}$: $|V_{2,m}| = m^2$. -/
theorem ncard_kamalianVTwo (m : ℕ) : (kamalianVTwo m).ncard = m ^ 2 := by
  rw [kamalianVTwo_def, Set.ncard_range_of_injective (fun _ _ h ↦ KamalianVertex.y.inj h),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, sq]

/-- Exact vertex count of $G(m)$: $|V(G(m))| = \frac{3m^2 - m}{2} + 1$. -/
theorem card_kamalianVertex (m : ℕ) :
    Fintype.card (KamalianVertex m) = (3 * m ^ 2 - m) / 2 + 1 := by
  have hcard := Fintype.card_congr (kamalianVertexEquivSum m)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin] at hcard
  rw [← sq] at hcard
  have hpairs := two_mul_card_pairs_lt_add m
  have hle : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  omega

/-- Exact rational vertex count of $G(m)$: $|V(G(m))| = \frac{3m^2 - m}{2} + 1$ in $\mathbb{Q}$. -/
theorem card_kamalianVertex_rat (m : ℕ) :
    (Fintype.card (KamalianVertex m) : ℚ) = (3 * (m : ℚ) ^ 2 - m) / 2 + 1 := by
  have hcard := card_kamalianVertex m
  have heven := even_three_mul_sq_sub m
  have hmul : 2 * Fintype.card (KamalianVertex m) = 3 * m ^ 2 - m + 2 := by
    rw [hcard]
    rcases heven with ⟨r, hr⟩
    omega
  have hle : m ≤ 3 * m ^ 2 := by
    calc m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
      _ ≤ 3 * m ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
  have hnat : 2 * Fintype.card (KamalianVertex m) + m = 3 * m ^ 2 + 2 := by omega
  have hq : (2 : ℚ) * Fintype.card (KamalianVertex m) + m = 3 * (m : ℚ) ^ 2 + 2 := by
    exact_mod_cast hnat
  linarith

/-- Exact edge count of `kamalianGraph m` as a finset: $|E(G(m))| = m^3$. -/
theorem card_edgeFinset_kamalianGraph (m : ℕ) :
    (kamalianGraph m).edgeFinset.card = m ^ 3 := by
  classical
  let s : Finset (KamalianVertex m) := (kamalianVZero m ∪ kamalianVOne m).toFinset
  let e : (Fin m × Fin m) ↪ KamalianVertex m :=
    ⟨KamalianVertex.y, fun {_ _} h ↦ KamalianVertex.y.inj h⟩
  let t : Finset (KamalianVertex m) := Finset.univ.map e
  have hst : (kamalianGraph m).IsBipartiteWith (s : Set (KamalianVertex m))
      (t : Set (KamalianVertex m)) := by
    have hs : (s : Set (KamalianVertex m)) = kamalianVZero m ∪ kamalianVOne m := by
      simp [s]
    have ht : (t : Set (KamalianVertex m)) = kamalianVTwo m := by
      ext v
      simp only [t, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
        mem_kamalianVTwo_iff]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩⟩
    rw [hs, ht]
    exact isBipartiteWith_kamalianGraph m
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hst, Finset.sum_map]
  have hdeg : ∀ p : Fin m × Fin m, (kamalianGraph m).degree (e p) = m :=
    fun p ↦ degree_kamalianGraph_y p
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- Exact edge count of `kamalianGraph m` as `Set.ncard`: $|E(G(m))| = m^3$. -/
theorem ncard_edgeSet_kamalianGraph (m : ℕ) :
    (kamalianGraph m).edgeSet.ncard = m ^ 3 := by
  rw [← (kamalianGraph m).coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_kamalianGraph]

/-! ### 6. Common neighbor in $V_{1,m}$ -/

/-- Any two grid vertices $y_{p_1}, y_{p_2} \in V_{2,m}$ ($m \ge 2$) share a common neighbor
$\widetilde{x} \in V_{1,m}$ in `kamalianGraph m`. -/
theorem exists_xOne_adj_adj {m : ℕ} (hm : 2 ≤ m) (p₁ p₂ : Fin m × Fin m) :
    ∃ u : {p : Fin m × Fin m // p.1 < p.2},
      (kamalianGraph m).Adj (.xOne u) (.y p₁) ∧ (kamalianGraph m).Adj (.xOne u) (.y p₂) := by
  by_cases hne : p₁.1 = p₂.1
  · by_cases hzero : p₁.1.val = 0
    · refine ⟨⟨(p₁.1, ⟨1, hm⟩), ?_⟩, ?_, ?_⟩
      · exact Fin.lt_def.mpr (by dsimp; omega)
      · exact (kamalianGraph_adj_xOne_y _ _).mpr (Or.inl rfl)
      · exact (kamalianGraph_adj_xOne_y _ _).mpr (Or.inl hne.symm)
    · refine ⟨⟨(⟨0, by omega⟩, p₁.1), ?_⟩, ?_, ?_⟩
      · exact Fin.lt_def.mpr (by dsimp; omega)
      · exact (kamalianGraph_adj_xOne_y _ _).mpr (Or.inr rfl)
      · exact (kamalianGraph_adj_xOne_y _ _).mpr (Or.inr hne.symm)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨⟨(p₁.1, p₂.1), hlt⟩,
        (kamalianGraph_adj_xOne_y _ _).mpr (Or.inl rfl),
        (kamalianGraph_adj_xOne_y _ _).mpr (Or.inr rfl)⟩
    · exact ⟨⟨(p₂.1, p₁.1), hgt⟩,
        (kamalianGraph_adj_xOne_y _ _).mpr (Or.inr rfl),
        (kamalianGraph_adj_xOne_y _ _).mpr (Or.inl rfl)⟩

/-! ### 7. Concrete non-vacuity and sharpness witnesses -/

/-- At $m = 2$, $G(2)$ has 6 vertices. -/
theorem card_kamalianVertex_two : Fintype.card (KamalianVertex 2) = 6 := by
  rw [card_kamalianVertex]
  decide

/-- At $m = 2$, $G(2)$ has 8 edges. -/
theorem card_edgeFinset_kamalianGraph_two : (kamalianGraph 2).edgeFinset.card = 8 := by
  rw [card_edgeFinset_kamalianGraph]
  decide

/-- At $m = 2$, $\Delta(G(2)) = 4$. -/
theorem maxDegree_kamalianGraph_two : (kamalianGraph 2).maxDegree = 4 := by
  rw [maxDegree_kamalianGraph (by decide)]
  decide

/-- At $m = 2$, $\chi'(G(2)) = 4$. -/
theorem chromaticNumber_lineGraph_kamalianGraph_two :
    (kamalianGraph 2).lineGraph.chromaticNumber = 4 := by
  rw [chromaticNumber_lineGraph_kamalianGraph (by decide)]
  norm_num

/-- Sharpness of $m \ge 2$ in `exists_xOne_adj_adj`: at $m = 1$, $V_{1,1}$ is empty. -/
theorem not_exists_xOne_adj_adj_one :
    ¬ ∃ u : {p : Fin 1 × Fin 1 // p.1 < p.2},
      (kamalianGraph 1).Adj (.xOne u) (.y (0, 0)) := by
  rintro ⟨⟨⟨a, b⟩, hab⟩, _⟩
  omega

end Papers.arxiv_1305_6866
