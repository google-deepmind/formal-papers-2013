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

public import Papers.arxiv_1308_2281.DisjointCycles

import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Main Determinant Formula, Disjoint-Cycle Decomposition, and Specializations

This module completes the formalization of Gong–Zhang–Xu (`arXiv:1308.2281v1`), verified under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Closed-form determinant formula for `G(p, q; n)` and bicyclic graphs**:
   - `det_inftyDistanceMatrix_odd_succ_commRing`, `det_inftyDistanceMatrix_of_odd`, and
     `det_inftyDistanceMatrix_of_odd_charZero` combining `BaseDeterminants.lean`,
     `det_inftyDistanceMatrix_rec`, and `eq_of_recurrence_neg_four`.
   - `det_distanceMatrix_bicyclic_of_even`, `det_distanceMatrix_bicyclic_of_odd`,
     `det_distanceMatrix_bicyclic_of_odd_charZero`, and the unified formula
     `det_distanceMatrix_bicyclic_infty` (`Eq. (3.2)`).
2. **Edge-disjoint cycles characterization for bicyclic graphs**:
   - `exists_inftyGraph_embedding_of_disjoint_simpleCycles`: any finite bicyclic graph with two
     edge-disjoint simple cycles `γ₁, γ₂` contains `\infty(γ₁.length, k, γ₂.length)` as an induced
     subgraph for some `k ≥ 1`.
   - `det_distanceMatrix_bicyclic_of_disjoint_simpleCycles`: closed-form distance-matrix determinant
     formula directly from `G.IsBicyclic` and `Disjoint γ₁.edges γ₂.edges`.
3. **Planted-tree determinant independence**:
   - `det_distanceMatrix_eq_of_plantedTrees`: two connected finite graphs of equal order built from
     a shared induced connected subgraph `H` (`|E(G_i)| + |V(H)| = |E(H)| + |V(G_i)|`) have equal
     distance-matrix determinants over every commutative ring `R`.
4. **Recovering Graham–Pollack and Bapat–Kirkland–Neumann from Eq. `(3.2)`**:
   - `inftyOneOneOneIso`, `det_distanceMatrix_isTree_via_infty`, `inftyCycleIso`,
     `det_distanceMatrix_isUnicyclic_even_via_infty`, and
     `det_distanceMatrix_isUnicyclic_odd_via_infty`.
5. **Concrete joint non-vacuity witnesses**:
   - `det_distanceMatrix_inftyGraph_three_one_three`,
     `det_distanceMatrix_inftyGraph_three_two_three`,
     `det_distanceMatrix_inftyGraph_four_one_three`, and
     `det_distanceMatrix_inftyGraph_three_two_three_planted`.

## Main declarations

- `det_inftyDistanceMatrix_odd_succ_commRing`, `det_inftyDistanceMatrix_of_odd`,
  `det_inftyDistanceMatrix_of_odd_charZero`
- `det_distanceMatrix_bicyclic_of_even`, `det_distanceMatrix_bicyclic_of_odd`,
  `det_distanceMatrix_bicyclic_of_odd_charZero`, `det_distanceMatrix_bicyclic_infty`
- `exists_inftyGraph_embedding_of_disjoint_simpleCycles`,
  `det_distanceMatrix_bicyclic_of_disjoint_simpleCycles`
- `det_distanceMatrix_eq_of_plantedTrees`
- `inftyOneOneOneIso`, `det_distanceMatrix_isTree_via_infty`, `inftyCycleIso`,
  `det_distanceMatrix_isUnicyclic_even_via_infty`, `det_distanceMatrix_isUnicyclic_odd_via_infty`
- `det_distanceMatrix_inftyGraph_three_one_three`, `det_distanceMatrix_inftyGraph_three_two_three`,
  `det_distanceMatrix_inftyGraph_four_one_three`,
  `det_distanceMatrix_inftyGraph_three_two_three_planted`

## Source correspondence

Corresponds to Sections 1 and 3 of `main.tex` (`arXiv:1308.2281v1`):
- Section 1 & 3 (`L83-91`, `L325-327`): `exists_inftyGraph_embedding_of_disjoint_simpleCycles`,
  `det_distanceMatrix_bicyclic_of_disjoint_simpleCycles`.
- Section 1 & 3 (`L103-107`, `L340-344`): `det_distanceMatrix_eq_of_plantedTrees`.
- Theorem 3.4 (`L823`, Eq. `(3.2)`): `det_inftyDistanceMatrix_of_odd`,
  `det_distanceMatrix_bicyclic_of_even`, `det_distanceMatrix_bicyclic_of_odd`,
  `det_distanceMatrix_bicyclic_infty`.
- Remark (`L830-849`): `inftyOneOneOneIso`, `det_distanceMatrix_isTree_via_infty`, `inftyCycleIso`,
  `det_distanceMatrix_isUnicyclic_even_via_infty`, `det_distanceMatrix_isUnicyclic_odd_via_infty`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1308_2281

/-! ### 1. Closed-Form Determinant Formula for `G(p, q; n)` and Bicyclic Graphs -/

section MainDeterminantFormula

private lemma det_inftyDistanceMatrix_odd_succ_rat (k h n : ℕ) :
    (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) ℚ).det =
      -(2 * ((k : ℚ) * (k + 1) * (2 * h + 1) + (h : ℚ) * (h + 1) * (2 * k + 1)) +
        ((n + 1 : ℕ) : ℚ) * (2 * k + 1) * (2 * h + 1)) * (-2 : ℚ) ^ n := by
  have hrec := eq_of_recurrence_neg_four_charZero (K := ℚ)
    (f := fun m ↦ (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) m (by omega) (by omega) ℚ).det)
    (fun m ↦ det_inftyDistanceMatrix_add_two (2 * k + 1) (2 * h + 1) m (by omega) (by omega) ℚ)
    (n + 1)
  rw [hrec, det_inftyDistanceMatrix_odd_zero_commRing k h ℚ,
    det_inftyDistanceMatrix_odd_one_commRing k h ℚ, pow_succ]
  push_cast
  ring

/-- Closed-form determinant of `G(2k + 1, 2h + 1; n + 1)` over any commutative ring `R`:
`det D_{n + 1} = -(2(k(k + 1)(2h + 1) + h(h + 1)(2k + 1)) + (n + 1)(2k + 1)(2h + 1))(-2)^n`. -/
theorem det_inftyDistanceMatrix_odd_succ_commRing (k h n : ℕ) (R : Type*) [CommRing R] :
    (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) R).det =
      -(2 * ((k : R) * (k + 1) * (2 * h + 1) + (h : R) * (h + 1) * (2 * k + 1)) +
        ((n + 1 : ℕ) : R) * (2 * k + 1) * (2 * h + 1)) * (-2 : R) ^ n := by
  let c : ℤ := -(2 * ((k : ℤ) * (k + 1) * (2 * h + 1) + (h : ℤ) * (h + 1) * (2 * k + 1)) +
      ((n + 1 : ℕ) : ℤ) * (2 * k + 1) * (2 * h + 1)) * (-2 : ℤ) ^ n
  have hrat : (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) ℚ).det =
      (c : ℚ) := by
    rw [det_inftyDistanceMatrix_odd_succ_rat k h n]
    simp only [c]; push_cast; ring
  have hZ : (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) ℤ).det =
      c := by
    apply Int.cast_injective (α := ℚ)
    have hd := (Int.castRingHom ℚ).map_det
      (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) ℤ)
    have hmap : (Int.castRingHom ℚ).mapMatrix
        (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) ℤ) =
        inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) ℚ := by
      ext i j; simp [inftyDistanceMatrix_def, SimpleGraph.distanceMatrix_apply]
    rw [hmap, hrat] at hd
    exact hd
  have hdR := (Int.castRingHom R).map_det
    (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) ℤ)
  have hmapR : (Int.castRingHom R).mapMatrix
      (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) ℤ) =
      inftyDistanceMatrix (2 * k + 1) (2 * h + 1) (n + 1) (by omega) (by omega) R := by
    ext i j; simp [inftyDistanceMatrix_def, SimpleGraph.distanceMatrix_apply]
  rw [hmapR, hZ] at hdR
  have hcR : (c : R) =
      -(2 * ((k : R) * (k + 1) * (2 * h + 1) + (h : R) * (h + 1) * (2 * k + 1)) +
        ((n + 1 : ℕ) : R) * (2 * k + 1) * (2 * h + 1)) * (-2 : R) ^ n := by
    simp only [c]; push_cast; ring
  rw [← hcR]
  exact hdR.symm

/-- Closed-form determinant of `G(p, q; n)` when `p` and `q` are odd, over any field `K` of
characteristic different from `2`:
`det D_n = ((pq - 1)(p + q) / 4 + (n / 2) pq) (-2)^n`. -/
theorem det_inftyDistanceMatrix_of_odd {p q n : ℕ} (hp_odd : Odd p) (hq_odd : Odd q)
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (inftyDistanceMatrix p q n (by obtain ⟨k, rfl⟩ := hp_odd; omega)
        (by obtain ⟨h, rfl⟩ := hq_odd; omega) K).det =
      ((((p : K) * q - 1) * (p + q)) / 4 + (n : K) / 2 * ((p : K) * q)) * (-2 : K) ^ n := by
  obtain ⟨k, rfl⟩ := hp_odd
  obtain ⟨h, rfl⟩ := hq_odd
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  cases n with
  | zero =>
    rw [det_inftyDistanceMatrix_odd_zero_commRing k h K]
    simp only [pow_zero, mul_one]
    push_cast; field_simp [h4]; ring
  | succ m =>
    rw [det_inftyDistanceMatrix_odd_succ_commRing k h m K, pow_succ]
    push_cast; field_simp [h4]; ring

/-- Closed-form determinant of `G(p, q; n)` when `p` and `q` are odd over any characteristic-zero
field `K`. -/
theorem det_inftyDistanceMatrix_of_odd_charZero {p q n : ℕ} (hp_odd : Odd p) (hq_odd : Odd q)
    (K : Type*) [Field K] [CharZero K] :
    (inftyDistanceMatrix p q n (by obtain ⟨k, rfl⟩ := hp_odd; omega)
        (by obtain ⟨h, rfl⟩ := hq_odd; omega) K).det =
      ((((p : K) * q - 1) * (p + q)) / 4 + (n : K) / 2 * ((p : K) * q)) * (-2 : K) ^ n :=
  det_inftyDistanceMatrix_of_odd hp_odd hq_odd two_ne_zero

/-- **Main theorem (even-cycle vanishing)**: if `G` is a finite bicyclic graph of order
`p + q - 1 + n` containing `\infty(p, k, q)` (`p, q ≥ 3`, `k ≥ 1`) as an induced subgraph and at
least one of `p` or `q` is even, then `det D(G) = 0` over any commutative ring `R`.
Note: the source condition `n ≥ k - 1` follows automatically from `e.injective` and
`|V(\infty(p, k, q))| = p + q + k - 2 ≤ |V| = p + q - 1 + n`. -/
theorem det_distanceMatrix_bicyclic_of_even
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hBicyc : G.IsBicyclic) {p k q n : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) (hq : 3 ≤ q)
    (hcard : Fintype.card V = p + q - 1 + n)
    (e : inftyGraph p k q (by omega) hk (by omega) ↪g G)
    (heven : Even p ∨ Even q) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det = 0 := by
  have hcard' : Fintype.card V = n + p + q - 1 := by omega
  rw [det_distanceMatrix_eq_inftyDistanceMatrix hBicyc hp hk hq hcard' e R]
  exact det_inftyDistanceMatrix_of_even n hp hq heven R

/-- **Main theorem (odd-cycle formula)**: if `G` is a finite bicyclic graph of order
`p + q - 1 + n` containing `\infty(p, k, q)` (`p, q ≥ 3` odd, `k ≥ 1`) as an induced subgraph, then
over any field `K` with `2 ≠ 0`, `det D(G) = ((pq - 1)(p + q) / 4 + (n / 2) pq) (-2)^n`.
Note: `n ≥ k - 1` holds automatically from `e.injective` and `hcard`. -/
theorem det_distanceMatrix_bicyclic_of_odd
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hBicyc : G.IsBicyclic) {p k q n : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) (hq : 3 ≤ q)
    (hcard : Fintype.card V = p + q - 1 + n)
    (e : inftyGraph p k q (by omega) hk (by omega) ↪g G)
    (hp_odd : Odd p) (hq_odd : Odd q) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (G.distanceMatrix K).det =
      ((((p : K) * q - 1) * (p + q)) / 4 + (n : K) / 2 * ((p : K) * q)) * (-2 : K) ^ n := by
  have hcard' : Fintype.card V = n + p + q - 1 := by omega
  rw [det_distanceMatrix_eq_inftyDistanceMatrix hBicyc hp hk hq hcard' e K]
  exact det_inftyDistanceMatrix_of_odd hp_odd hq_odd h2

/-- Characteristic-zero specialization of `det_distanceMatrix_bicyclic_of_odd`. -/
theorem det_distanceMatrix_bicyclic_of_odd_charZero
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hBicyc : G.IsBicyclic) {p k q n : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) (hq : 3 ≤ q)
    (hcard : Fintype.card V = p + q - 1 + n)
    (e : inftyGraph p k q (by omega) hk (by omega) ↪g G)
    (hp_odd : Odd p) (hq_odd : Odd q) (K : Type*) [Field K] [CharZero K] :
    (G.distanceMatrix K).det =
      ((((p : K) * q - 1) * (p + q)) / 4 + (n : K) / 2 * ((p : K) * q)) * (-2 : K) ^ n :=
  det_distanceMatrix_bicyclic_of_odd hBicyc hp hk hq hcard e hp_odd hq_odd two_ne_zero

/-- **Main theorem (`Eq. (3.2)`)**: if `G` is a finite bicyclic graph of order `p + q - 1 + n`
containing `\infty(p, k, q)` (`p, q ≥ 3`, `k ≥ 1`) as an induced subgraph, then over any field `K`
with `2 ≠ 0`, `det D(G) = 0` when `p` or `q` is even, and
`det D(G) = ((pq - 1)(p + q) / 4 + (n / 2) pq) (-2)^n` otherwise.
Note: `n ≥ k - 1` holds automatically from `e.injective` and `hcard`. -/
theorem det_distanceMatrix_bicyclic_infty
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hBicyc : G.IsBicyclic) {p k q n : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) (hq : 3 ≤ q)
    (hcard : Fintype.card V = p + q - 1 + n)
    (e : inftyGraph p k q (by omega) hk (by omega) ↪g G)
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (G.distanceMatrix K).det =
      if Even p ∨ Even q then 0
      else ((((p : K) * q - 1) * (p + q)) / 4 + (n : K) / 2 * ((p : K) * q)) * (-2 : K) ^ n := by
  split_ifs with heven
  · exact det_distanceMatrix_bicyclic_of_even hBicyc hp hk hq hcard e heven K
  · push Not at heven
    exact det_distanceMatrix_bicyclic_of_odd hBicyc hp hk hq hcard e heven.1 heven.2 h2

end MainDeterminantFormula

/-! ### 2. Determinant Formula for Bicyclic Graphs with Edge-Disjoint Cycles -/

section DisjointCyclesFormula

/-- **Bicyclic determinant from edge-disjoint cycles (`main.tex:83-91, 325-327, 823-828`)**: if
`G` is a finite bicyclic graph of order `γ₁.length + γ₂.length - 1 + n` containing two
edge-disjoint simple cycles `γ₁` and `γ₂`, then over any field `K` with `2 ≠ 0`, `det D(G) = 0`
if `γ₁.length` or `γ₂.length` is even, and
`det D(G) = ((γ₁.length * γ₂.length - 1)(γ₁.length + γ₂.length) / 4 +`
` (n / 2) γ₁.length * γ₂.length) (-2)^n` otherwise. -/
theorem det_distanceMatrix_bicyclic_of_disjoint_simpleCycles
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hBicyc : G.IsBicyclic) (γ₁ γ₂ : SimpleGraph.SimpleCycle G)
    (hdisj : Disjoint γ₁.edges γ₂.edges) {n : ℕ}
    (hcard : Fintype.card V = γ₁.length + γ₂.length - 1 + n)
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (G.distanceMatrix K).det =
      if Even γ₁.length ∨ Even γ₂.length then 0
      else ((((γ₁.length : K) * γ₂.length - 1) * (γ₁.length + γ₂.length)) / 4 +
        (n : K) / 2 * ((γ₁.length : K) * γ₂.length)) * (-2 : K) ^ n := by
  obtain ⟨k, hk, ⟨e⟩⟩ := exists_inftyGraph_embedding_of_disjoint_simpleCycles hBicyc γ₁ γ₂ hdisj
  exact det_distanceMatrix_bicyclic_infty hBicyc γ₁.three_le_length hk γ₂.three_le_length hcard e h2

end DisjointCyclesFormula

/-! ### 3. Planted-Tree Determinant Independence -/

section PlantedTrees

/-- **Planted-tree determinant independence (`main.tex:103-107, 340-344`)**: if two finite
connected graphs `G₁` and `G₂` of equal order each contain a common finite connected graph `H` as
an induced subgraph obtained by planting trees (`|E(Gᵢ)| + |V(H)| = |E(H)| + |V(Gᵢ)|`, i.e., equal
cyclomatic numbers), then `det D(G₁) = det D(G₂)` over every commutative ring `R`. -/
theorem det_distanceMatrix_eq_of_plantedTrees
    {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂] [Fintype W]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H.Adj]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (hH : H.Connected)
    (e₁ : H ↪g G₁) (e₂ : H ↪g G₂)
    (hEdge₁ : G₁.edgeFinset.card + Fintype.card W = H.edgeFinset.card + Fintype.card V₁)
    (hEdge₂ : G₂.edgeFinset.card + Fintype.card W = H.edgeFinset.card + Fintype.card V₂)
    (hCard : Fintype.card V₁ = Fintype.card V₂)
    (R : Type*) [CommRing R] :
    (G₁.distanceMatrix R).det = (G₂.distanceMatrix R).det := by
  classical
  let w₀ : W := hH.nonempty.some
  rw [SimpleGraph.det_distanceMatrix_eq_attachPendantPaths_of_embedding hG₁ hH e₁ hEdge₁ w₀ R,
    SimpleGraph.det_distanceMatrix_eq_attachPendantPaths_of_embedding hG₂ hH e₂ hEdge₂ w₀ R,
    hCard]

end PlantedTrees

/-! ### 4. Recovering Graham–Pollack and Bapat–Kirkland–Neumann from `\infty(p, k, q)` -/

section RemarkSpecializations

/-- Identifying a single vertex with `\infty(1, 1, 1)` gives a canonical graph isomorphism
`\infty(1, 1, 1) ≃g (⊥ : SimpleGraph Unit)` (`main.tex:833-836`). -/
def inftyOneOneOneIso : inftyGraph 1 1 1 (by decide) (by decide) (by decide) ≃g
    (⊥ : SimpleGraph Unit) where
  toFun _ := ()
  invFun _ := .inl (.inl 0)
  left_inv := by
    rintro ((⟨a, ha⟩ | ⟨b, hb⟩) | ⟨c, hc⟩)
    · obtain rfl : a = 0 := by omega
      rfl
    · exact (hb (Fin.ext (by dsimp; omega))).elim
    · exact (hc (Fin.ext (by dsimp; omega))).elim
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ((a₁ | b₁) | c₁) ((a₂ | b₂) | c₂)
    all_goals first
      | exact (b₁.2 (Fin.ext (by have := b₁.1.isLt; dsimp; omega))).elim
      | exact (b₂.2 (Fin.ext (by have := b₂.1.isLt; dsimp; omega))).elim
      | exact (c₁.2 (Fin.ext (by have := c₁.1.isLt; dsimp; omega))).elim
      | exact (c₂.2 (Fin.ext (by have := c₂.1.isLt; dsimp; omega))).elim
      | (dsimp only [Equiv.coe_fn_mk]
         rw [SimpleGraph.bot_adj, false_iff]
         intro h
         exact (inftyGraph 1 1 1 (by decide) (by decide) (by decide)).ne_of_adj h
           (by simp [Fin.eq_zero a₁, Fin.eq_zero a₂]))

/-- **Remark (`main.tex:830-840`) — Graham–Pollack tree formula via `\infty(1, 1, 1)` and
`G(1, 1; |V| - 1)`**: for any finite tree `T`, embedding `\infty(1, 1, 1) ≃g K₁` into `T`
reduces `det D(T)` to `det D(G(1, 1; |V| - 1)) = -(|V| - 1) (-2)^{|V| - 2}` (when `|V| ≥ 2`) and
`0` (when `|V| = 1`), over every commutative ring `R`. -/
theorem det_distanceMatrix_isTree_via_infty
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (R : Type*) [CommRing R] :
    (T.distanceMatrix R).det =
      (inftyDistanceMatrix 1 1 (Fintype.card V - 1) (by decide) (by decide) R).det ∧
      ((T.distanceMatrix R).det =
        if Fintype.card V = 1 then 0 else -((Fintype.card V - 1 : ℕ) : R) * (-2 : R) ^
          (Fintype.card V - 2)) := by
  classical
  have hpos : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hT.connected.nonempty
  let v₀ : V := hT.connected.nonempty.some
  let e : inftyGraph 1 1 1 (by decide) (by decide) (by decide) ↪g T :=
    inftyOneOneOneIso.toEmbedding.trans
      { toFun := fun _ ↦ v₀
        inj' := fun _ _ _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by simp }
  have hcard_infty : Fintype.card (InftyVert 1 1 1 (by decide) (by decide)) = 1 :=
    card_inftyVert 1 1 1 (by decide) (by decide) (by decide)
  have hEdge_infty :
      (inftyGraph 1 1 1 (by decide) (by decide) (by decide)).edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at hx
      have hadj := inftyOneOneOneIso.map_rel_iff.mpr hx
      simp at hadj
  have hEdge : T.edgeFinset.card + Fintype.card (InftyVert 1 1 1 (by decide) (by decide)) =
      (inftyGraph 1 1 1 (by decide) (by decide) (by decide)).edgeFinset.card + Fintype.card V := by
    have hT_edge : T.edgeFinset.card + 1 = Fintype.card V := by
      have := hT.card_edgeFinset
      omega
    omega
  have hConn_infty : (inftyGraph 1 1 1 (by decide) (by decide) (by decide)).Connected :=
    connected_inftyGraph 1 1 1 (by decide) (by decide) (by decide)
  have hdet_via : (T.distanceMatrix R).det =
      (inftyDistanceMatrix 1 1 (Fintype.card V - 1) (by decide) (by decide) R).det := by
    rw [SimpleGraph.det_distanceMatrix_eq_attachPendantPaths_of_embedding hT.connected hConn_infty e
        hEdge (inftyCenter 1 1 (by decide) (by decide)) R, hcard_infty,
      inftyDistanceMatrix_def, inftyPendantGraph_def]
  refine ⟨hdet_via, ?_⟩
  rw [hdet_via]
  have hD0 : (inftyDistanceMatrix 1 1 0 (by decide) (by decide) R).det = 0 := by
    simpa using det_inftyDistanceMatrix_odd_zero_commRing 0 0 R
  split_ifs with h1
  · rw [h1, show 1 - 1 = 0 by decide, hD0]
  · obtain ⟨m, hm⟩ : ∃ m, Fintype.card V - 1 = m + 1 := ⟨Fintype.card V - 2, by omega⟩
    rw [hm, show Fintype.card V - 2 = m by omega]
    have hsucc := det_inftyDistanceMatrix_odd_succ_commRing 0 0 m R
    simp only [Nat.mul_zero, Nat.cast_zero, add_zero, mul_zero, zero_add, Nat.cast_add,
      Nat.cast_one, mul_one] at hsucc
    simpa [hm] using hsucc

/-- Identifying a single cycle `C_p` (`p ≥ 1`) with `\infty(p, 1, 1)` gives a canonical graph
isomorphism `\infty(p, 1, 1) ≃g SimpleGraph.cycleGraph p` (`main.tex:840-842`). -/
def inftyCycleIso (p : ℕ) (hp : 1 ≤ p) :
    inftyGraph p 1 1 hp (by decide) (by decide) ≃g SimpleGraph.cycleGraph p where
  toFun
  | .inl (.inl a) => a
  | .inl (.inr b) => (b.2 (Fin.ext (by have := b.1.isLt; dsimp; omega))).elim
  | .inr c => (c.2 (Fin.ext (by have := c.1.isLt; dsimp; omega))).elim
  invFun a := .inl (.inl a)
  left_inv := by
    rintro ((a | ⟨b, hb⟩) | ⟨c, hc⟩)
    · rfl
    · exact (hb (Fin.ext (by dsimp; omega))).elim
    · exact (hc (Fin.ext (by dsimp; omega))).elim
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ((a₁ | b₁) | c₁) ((a₂ | b₂) | c₂)
    all_goals first
      | exact (b₁.2 (Fin.ext (by have := b₁.1.isLt; dsimp; omega))).elim
      | exact (b₂.2 (Fin.ext (by have := b₂.1.isLt; dsimp; omega))).elim
      | exact (c₁.2 (Fin.ext (by have := c₁.1.isLt; dsimp; omega))).elim
      | exact (c₂.2 (Fin.ext (by have := c₂.1.isLt; dsimp; omega))).elim
      | simp

private lemma card_edgeFinset_inftyCycle (p : ℕ) (hp : 3 ≤ p) :
    (inftyGraph p 1 1 (by omega) (by decide) (by decide)).edgeFinset.card = p := by
  have hp1 : 1 ≤ p := by omega
  rw [(inftyCycleIso p hp1).card_edgeFinset_eq]
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
  have hsum := (SimpleGraph.cycleGraph (r + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (r + 3), (SimpleGraph.cycleGraph (r + 3)).degree v = 2 :=
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma exists_cycleGraph_embedding_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (γ : SimpleGraph.SimpleCycle G) :
    Nonempty (SimpleGraph.cycleGraph γ.length ↪g G) := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleGraph.SimpleCycle.length_ofWalk]
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  let f : Fin c.length → V := fun i ↦ c.getVert i.val
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext (hc.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt) (Nat.le_sub_one_of_lt j.isLt) hij)
  have h1val : (1 : Fin c.length).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hadj_succ : ∀ i : Fin c.length, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 < c.length
    · simpa [f, Fin.val_add, h1val, Nat.mod_eq_of_lt hlast] using c.adj_getVert_succ i.isLt
    · have hi1 : i + 1 = 0 := by
        ext; rw [Fin.val_add, h1val]; simp [show i.val + 1 = c.length by omega]
      have hget : c.getVert c.length = c.getVert 0 := by
        rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      simpa [f, hi1, ← hget, show i.val + 1 = c.length by omega] using c.adj_getVert_succ i.isLt
  have hconc := SimpleGraph.Walk.concat_dropLast (c.adj_penultimate hc.not_nil)
  have hlen_drop : c.dropLast.length = c.length - 1 := by
    have := congrArg SimpleGraph.Walk.length hconc
    rw [SimpleGraph.Walk.length_concat] at this; omega
  have hpen_eq : c.penultimate = c.getVert (c.length - 1) := by
    rw [← c.dropLast.getVert_length, hlen_drop, SimpleGraph.Walk.getVert_dropLast (by omega)]
  have he_mem : s(c.penultimate, u) ∈ (SimpleGraph.SimpleCycle.ofWalk c hc).edges := by
    rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, ← congrArg SimpleGraph.Walk.edges hconc,
      SimpleGraph.Walk.edges_concat]
    simp
  have he_notMem_drop : ∀ e ∈ c.dropLast.edges, e ∉ ({s(c.penultimate, u)} : Set (Sym2 V)) := by
    have hnodup := hc.isTrail.edges_nodup
    rw [← congrArg SimpleGraph.Walk.edges hconc, SimpleGraph.Walk.edges_concat,
      List.nodup_concat] at hnodup
    exact fun e he hmem ↦ hnodup.1 (Set.mem_singleton_iff.mp hmem ▸ he)
  have hT_del : (G.deleteEdges {s(c.penultimate, u)}).IsTree :=
    hG.deleteEdge_isTree_of_mem he_mem
  let p_del := c.dropLast.toDeleteEdges {s(c.penultimate, u)} he_notMem_drop
  have hp_del_path : p_del.IsPath :=
    SimpleGraph.Walk.IsPath.toDeleteEdges G {s(c.penultimate, u)} hc.isPath_dropLast he_notMem_drop
  have hp_map' : p_del.mapLe (G.deleteEdges_le _) = c.dropLast :=
    SimpleGraph.Walk.mapLe_toDeleteEdges_eq _ _
  have hp_del_len : p_del.length = c.length - 1 := by
    rw [← SimpleGraph.Walk.length_map _ p_del]
    change (p_del.mapLe (G.deleteEdges_le _)).length = c.length - 1
    rw [hp_map']
    exact hlen_drop
  have hp_del_getVert : ∀ k : ℕ, k < c.length → p_del.getVert k = c.getVert k := fun k hk ↦ by
    have hmap : (p_del.mapLe (G.deleteEdges_le _)).getVert k = p_del.getVert k :=
      SimpleGraph.Walk.getVert_map _ p_del k
    rw [← hmap, hp_map', SimpleGraph.Walk.getVert_dropLast hk]
  refine ⟨⟨⟨f, hinj⟩, fun {i j} ↦ ⟨fun hadj ↦ ?_, fun hab ↦ ?_⟩⟩⟩
  · wlog hlt : i.val < j.val generalizing i j
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with heq | hgt
      · obtain rfl := Fin.ext heq.symm; exact absurd hadj (G.loopless.irrefl _)
      · exact (this hadj.symm hgt).symm
    by_cases hwrap : i.val = 0 ∧ j.val = c.length - 1
    · have hj_eq : j + 1 = 0 := by
        ext; rw [Fin.val_add, h1val, hwrap.2, Nat.sub_add_cancel (by omega : 1 ≤ c.length),
          Nat.mod_self]; rfl
      have hi_eq : i = 0 := Fin.ext hwrap.1; rw [hi_eq, ← hj_eq]
      exact (TauCeti.cycleGraph_adj_add_one hlen3 j).symm
    · have hne_edge : s(f i, f j) ≠ s(c.penultimate, u) := by
        intro heq
        have hf0 : f ⟨0, by omega⟩ = u := c.getVert_zero
        have hfl : f ⟨c.length - 1, by omega⟩ = c.penultimate := hpen_eq.symm
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi' := congrArg Fin.val (hinj (h1.trans hfl.symm))
          have hj' := congrArg Fin.val (hinj (h2.trans hf0.symm)); dsimp only at hi' hj'; omega
        · exact hwrap ⟨congrArg Fin.val (hinj (h1.trans hf0.symm)),
            congrArg Fin.val (hinj (h2.trans hfl.symm))⟩
      have hadj_del : (G.deleteEdges {s(c.penultimate, u)}).Adj (p_del.getVert i.val)
          (p_del.getVert j.val) := by
        rw [hp_del_getVert i.val i.isLt, hp_del_getVert j.val j.isLt]
        exact SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne_edge⟩
      have hnot : ¬ i.val + 1 < j.val := fun hgt ↦
        hT_del.isAcyclic.not_adj_getVert_of_add_one_lt hp_del_path hgt (by omega) hadj_del
      rw [show j = i + 1 by ext; rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega]
      exact TauCeti.cycleGraph_adj_add_one hlen3 i
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
    · exact hadj_succ i
    · exact (hadj_succ j).symm

/-- **Remark (`main.tex:840-849`) — Bapat–Kirkland–Neumann even-cycle unicyclic formula via
`\infty(p, 1, 1)` and `G(p, 1; |V| - p)`**: any finite unicyclic graph `G` whose unique simple
cycle `γ` has even length `p` satisfies `det D(G) = det D(G(p, 1; |V| - p)) = 0` over every
commutative ring `R`. -/
theorem det_distanceMatrix_isUnicyclic_even_via_infty
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (γ : SimpleGraph.SimpleCycle G) (heven : Even γ.length)
    (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det =
      (inftyDistanceMatrix γ.length 1 (Fintype.card V - γ.length)
        (by have := γ.three_le_length; omega) (by decide) R).det ∧
      (G.distanceMatrix R).det = 0 := by
  classical
  have hp : 3 ≤ γ.length := γ.three_le_length
  have hp1 : 1 ≤ γ.length := by omega
  obtain ⟨eC⟩ := exists_cycleGraph_embedding_of_isUnicyclic hG γ
  let e : inftyGraph γ.length 1 1 hp1 (by decide) (by decide) ↪g G :=
    (inftyCycleIso γ.length hp1).toEmbedding.trans eC
  have hcard_infty : Fintype.card (InftyVert γ.length 1 1 (by decide) (by decide)) = γ.length := by
    have := card_inftyVert γ.length 1 1 hp1 (by decide) (by decide)
    omega
  have hEdge : G.edgeFinset.card + Fintype.card (InftyVert γ.length 1 1 (by decide) (by decide)) =
      (inftyGraph γ.length 1 1 hp1 (by decide) (by decide)).edgeFinset.card + Fintype.card V := by
    rw [hG.2, hcard_infty, card_edgeFinset_inftyCycle γ.length hp, add_comm]
  have hdet_via : (G.distanceMatrix R).det =
      (inftyDistanceMatrix γ.length 1 (Fintype.card V - γ.length) hp1 (by decide) R).det := by
    rw [SimpleGraph.det_distanceMatrix_eq_attachPendantPaths_of_embedding hG.1
        (connected_inftyGraph γ.length 1 1 hp1 (by decide) (by decide)) e hEdge
        (inftyCenter γ.length 1 hp1 (by decide)) R,
      hcard_infty, inftyDistanceMatrix_def, inftyPendantGraph_def]
  exact ⟨hdet_via, hdet_via.trans (det_inftyDistanceMatrix_even_left (Fintype.card V - γ.length)
    hp (by decide) heven R)⟩

/-- **Remark (`main.tex:840-849`) — Bapat–Kirkland–Neumann odd-cycle unicyclic formula via
`\infty(p, 1, 1)` and `G(p, 1; n)` (`n = |V| - p`)**: over any field `K` with `2 ≠ 0`, if `G`
is unicyclic with unique simple cycle `γ` of odd length `p`, then
`det D(G) = det D(G(p, 1; n)) = ((p - 1)(p + 1) / 4 + (n / 2) p) (-2)^n`. -/
theorem det_distanceMatrix_isUnicyclic_odd_via_infty
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (γ : SimpleGraph.SimpleCycle G) (hodd : Odd γ.length)
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (G.distanceMatrix K).det =
      (inftyDistanceMatrix γ.length 1 (Fintype.card V - γ.length)
        (by have := γ.three_le_length; omega) (by decide) K).det ∧
      (G.distanceMatrix K).det =
        ((((γ.length : K) - 1) * (γ.length + 1)) / 4 +
          ((Fintype.card V - γ.length : ℕ) : K) / 2 * γ.length) *
          (-2 : K) ^ (Fintype.card V - γ.length) := by
  classical
  have hp : 3 ≤ γ.length := γ.three_le_length
  have hp1 : 1 ≤ γ.length := by omega
  obtain ⟨eC⟩ := exists_cycleGraph_embedding_of_isUnicyclic hG γ
  let e : inftyGraph γ.length 1 1 hp1 (by decide) (by decide) ↪g G :=
    (inftyCycleIso γ.length hp1).toEmbedding.trans eC
  have hcard_infty : Fintype.card (InftyVert γ.length 1 1 (by decide) (by decide)) = γ.length := by
    have := card_inftyVert γ.length 1 1 hp1 (by decide) (by decide)
    omega
  have hEdge : G.edgeFinset.card + Fintype.card (InftyVert γ.length 1 1 (by decide) (by decide)) =
      (inftyGraph γ.length 1 1 hp1 (by decide) (by decide)).edgeFinset.card + Fintype.card V := by
    rw [hG.2, hcard_infty, card_edgeFinset_inftyCycle γ.length hp, add_comm]
  have hdet_via : (G.distanceMatrix K).det =
      (inftyDistanceMatrix γ.length 1 (Fintype.card V - γ.length) hp1 (by decide) K).det := by
    rw [SimpleGraph.det_distanceMatrix_eq_attachPendantPaths_of_embedding hG.1
        (connected_inftyGraph γ.length 1 1 hp1 (by decide) (by decide)) e hEdge
        (inftyCenter γ.length 1 hp1 (by decide)) K,
      hcard_infty, inftyDistanceMatrix_def, inftyPendantGraph_def]
  refine ⟨hdet_via, ?_⟩
  rw [hdet_via, det_inftyDistanceMatrix_of_odd hodd odd_one h2]
  simp only [Nat.cast_one, mul_one]

end RemarkSpecializations

/-! ### 5. Concrete Joint Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness on `\infty(3, 1, 3)` (`|V| = 5`, `p = 3`, `k = 1`, `q = 3`, `n = 0`):
satisfies `IsBicyclic` jointly with the main formula (`det D(\infty(3, 1, 3)) = 12` over `ℚ`). -/
theorem det_distanceMatrix_inftyGraph_three_one_three :
    ((inftyGraph 3 1 3 (by decide) (by decide) (by decide)).distanceMatrix ℚ).det = 12 := by
  have hBicyc := isBicyclic_inftyGraph 3 1 3 (by decide) (by decide) (by decide)
  have hcard : Fintype.card (InftyVert 3 1 3 (by decide) (by decide)) = 3 + 3 - 1 + 0 := by
    rw [card_inftyVert 3 1 3 (by decide) (by decide) (by decide)]
  rw [det_distanceMatrix_bicyclic_of_odd hBicyc (k := 1) (by decide) (by decide) (by decide) hcard
    (RelEmbedding.refl _) ⟨1, by rfl⟩ ⟨1, by rfl⟩ (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num

/-- Concrete witness on `\infty(3, 2, 3)` (`|V| = 6`, `p = 3`, `k = 2`, `q = 3`, `n = 1`):
non-center-joined bridge (`k = 2`), yielding `det D(\infty(3, 2, 3)) = -33` over `ℚ`. -/
theorem det_distanceMatrix_inftyGraph_three_two_three :
    ((inftyGraph 3 2 3 (by decide) (by decide) (by decide)).distanceMatrix ℚ).det = -33 := by
  have hBicyc := isBicyclic_inftyGraph 3 2 3 (by decide) (by decide) (by decide)
  have hcard : Fintype.card (InftyVert 3 2 3 (by decide) (by decide)) = 3 + 3 - 1 + 1 := by
    rw [card_inftyVert 3 2 3 (by decide) (by decide) (by decide)]
  rw [det_distanceMatrix_bicyclic_of_odd hBicyc (k := 2) (by decide) (by decide) (by decide) hcard
    (RelEmbedding.refl _) ⟨1, by rfl⟩ ⟨1, by rfl⟩ (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num

/-- Concrete even-cycle witness on `\infty(4, 1, 3)` (`|V| = 6`, `p = 4` even, `k = 1`, `q = 3`):
`det D(\infty(4, 1, 3)) = 0` over `ℚ`. -/
theorem det_distanceMatrix_inftyGraph_four_one_three :
    ((inftyGraph 4 1 3 (by decide) (by decide) (by decide)).distanceMatrix ℚ).det = 0 := by
  have hBicyc := isBicyclic_inftyGraph 4 1 3 (by decide) (by decide) (by decide)
  have hcard : Fintype.card (InftyVert 4 1 3 (by decide) (by decide)) = 4 + 3 - 1 + 0 := by
    rw [card_inftyVert 4 1 3 (by decide) (by decide) (by decide)]
  exact det_distanceMatrix_bicyclic_of_even hBicyc (k := 1) (by decide) (by decide) (by decide)
    hcard (RelEmbedding.refl _) (Or.inl ⟨2, by rfl⟩) ℚ

/-- Concrete non-`inftyPendantGraph` planted bicyclic witness: attaching a pendant vertex at a
non-center vertex `.inl (.inl ⟨1, by decide⟩)` of `\infty(3, 2, 3)` produces a `7`-vertex
bicyclic graph (`p = 3`, `k = 2`, `q = 3`, `n = 2`) with determinant `84` over `ℚ`. -/
theorem det_distanceMatrix_inftyGraph_three_two_three_planted :
    let H := inftyGraph 3 2 3 (by decide) (by decide) (by decide)
    let G := H.attachPendantPaths (.inl (.inl ⟨1, by decide⟩)) 1 0
    G.IsBicyclic ∧ (G.distanceMatrix ℚ).det = 84 := by
  intro H G
  have hH : H.IsBicyclic := isBicyclic_inftyGraph 3 2 3 (by decide) (by decide) (by decide)
  have hG_conn : G.Connected := hH.1.attachPendantPaths (.inl (.inl ⟨1, by decide⟩)) 1 0
  have hG_bicyc : G.IsBicyclic := by
    rw [SimpleGraph.isBicyclic_iff]
    refine ⟨hG_conn, ?_⟩
    have hcardH := card_inftyVert 3 2 3 (by decide) (by decide) (by decide)
    have hcardE : H.edgeFinset.card = 7 :=
      card_edgeFinset_inftyGraph 3 2 3 (by decide) (by decide) (by decide)
    have hcardG : Fintype.card (InftyVert 3 2 3 (by decide) (by decide) ⊕ Fin 1 ⊕ Fin 0) = 7 := by
      simp [hcardH]
    have hEG : G.edgeFinset.card = 8 := by
      let iso : H.wedgeGraph (SimpleGraph.pathGraph 2) (.inl (.inl ⟨1, by decide⟩)) 0 ≃g G :=
        attachPendantEdgeIso H (.inl (.inl ⟨1, by decide⟩))
      rw [← iso.card_edgeFinset_eq, SimpleGraph.card_edgeFinset_wedgeGraph,
        SimpleGraph.card_edgeFinset_pathGraph, hcardE]
    omega
  refine ⟨hG_bicyc, ?_⟩
  let e : H ↪g G :=
    { toFun := Sum.inl
      inj' := Sum.inl_injective
      map_rel_iff' := Iff.rfl }
  have hcard : Fintype.card (InftyVert 3 2 3 (by decide) (by decide) ⊕ Fin 1 ⊕ Fin 0) =
      3 + 3 - 1 + 2 := by
    simp [card_inftyVert 3 2 3 (by decide) (by decide) (by decide)]
  rw [det_distanceMatrix_bicyclic_of_odd hG_bicyc (k := 2) (by decide) (by decide) (by decide) hcard
    e ⟨1, by rfl⟩ ⟨1, by rfl⟩ (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num

end ConcreteWitnesses

end Papers.arxiv_1308_2281
