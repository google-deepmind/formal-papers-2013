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

public import Papers.arxiv_1308_2281.InftyGraph

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Base Distance-Matrix Determinants `det D_0` and `det D_1` for `G(p, q; n)`

This module establishes cycle-swap symmetry, even-cycle vanishing, and the closed-form base
determinants `det D_0` and `det D_1` of the central-pendant bicyclic graph family `G(p, q; n)` when
both cycle lengths `p` and `q` are odd, verified under the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Cycle-swap symmetry and even-cycle vanishing**:
   `inftyPendantSwapIso`, `det_inftyDistanceMatrix_comm`, `det_inftyDistanceMatrix_even_left`,
   `det_inftyDistanceMatrix_even_right`, `det_inftyDistanceMatrix_of_even`, and
   `det_inftyDistanceMatrix_zero_one_of_even`.
2. **Reduced odd-cycle block `D^p` and unitriangular congruence**:
   `matDp` (`D^{2k+1} = D^* - 1 d_1ᵀ - d_1 1ᵀ`), entrywise evaluation lemmas, determinant
   `det_matDp`, and unitriangular congruence to the `matB` block matrix.
3. **Schur-complement evaluation of `det D_0` and `det D_1` for odd cycles**:
   upper-unitriangular block elimination via `matB`, `matC`, `vecF`, `isSymm_matC`,
   `isUnit_det_matC`, `det_matC_charZero`, and `vecF_dotProduct_inv_mulVec_vecF_charZero` from
   `Preliminaries.lean`, establishing `det_inftyDistanceMatrix_odd_zero_commRing`,
   `det_inftyDistanceMatrix_odd_one_commRing`, `det_inftyDistanceMatrix_zero_one_of_odd`, and
   `det_inftyDistanceMatrix_zero_one_of_odd_charZero`.

## Main declarations

- `inftyPendantSwapIso`, `det_inftyDistanceMatrix_comm`
- `det_inftyDistanceMatrix_even_left`, `det_inftyDistanceMatrix_even_right`,
  `det_inftyDistanceMatrix_of_even`, `det_inftyDistanceMatrix_zero_one_of_even`
- `matDp`, `matDp_def`, `matDp_apply_inl_inl`, `matDp_apply_inr_inr`,
  `matDp_apply_inl_inr`, `matDp_apply_inr_inl`, `det_matDp`
- `det_inftyDistanceMatrix_odd_zero_commRing`, `det_inftyDistanceMatrix_odd_one_commRing`,
  `det_inftyDistanceMatrix_zero_one_of_odd`, `det_inftyDistanceMatrix_zero_one_of_odd_charZero`

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:1308.2281v1`):
- Theorem 3.3 (`L502`, Eq. `(3.1)` at `L549`): `matDp`, `det_matDp`,
  `det_inftyDistanceMatrix_comm`, `det_inftyDistanceMatrix_even_left`,
  `det_inftyDistanceMatrix_even_right`, `det_inftyDistanceMatrix_of_even`,
  `det_inftyDistanceMatrix_zero_one_of_even`, `det_inftyDistanceMatrix_odd_zero_commRing`,
  `det_inftyDistanceMatrix_odd_one_commRing`, `det_inftyDistanceMatrix_zero_one_of_odd`,
  `det_inftyDistanceMatrix_zero_one_of_odd_charZero`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1308_2281

/-! ### 1. Cycle-Swap Symmetry and Even-Cycle Vanishing of `det D(G(p, q; n))` -/

section EvenCycleVanishing

private lemma connected_cycleGraph_pos {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

private def wedgeGraphSwapIso {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    G₁.wedgeGraph G₂ v₁ v₂ ≃g G₂.wedgeGraph G₁ v₂ v₁ where
  toFun
  | .inl a => if h : a = v₁ then .inl v₂ else .inr ⟨a, h⟩
  | .inr b => .inl b.1
  invFun
  | .inl b => if h : b = v₂ then .inl v₁ else .inr ⟨b, h⟩
  | .inr a => .inl a.1
  left_inv := by
    rintro (a | b)
    · by_cases h : a = v₁ <;> simp [h]
    · simp [b.2]
  right_inv := by
    rintro (b | a)
    · by_cases h : b = v₂ <;> simp [h]
    · simp [a.2]
  map_rel_iff' := by
    rintro (a₁ | b₁) (a₂ | b₂)
    · dsimp only [Equiv.coe_fn_mk]
      by_cases h₁ : a₁ = v₁ <;> by_cases h₂ : a₂ = v₁
      · subst h₁ h₂; simp
      · subst h₁; simp [h₂]
      · subst h₂; simp [h₁, G₁.adj_comm]
      · simp [h₁, h₂]
    · dsimp only [Equiv.coe_fn_mk]
      by_cases h₁ : a₁ = v₁
      · subst h₁; simp
      · simp [h₁, b₂.2]
    · dsimp only [Equiv.coe_fn_mk]
      by_cases h₂ : a₂ = v₁
      · subst h₂; simp [G₂.adj_comm]
      · simp [h₂, b₁.2]
    · simp

/-- Canonical graph isomorphism between `G(p, q; n)` and `G(q, p; n)` swapping the two cycles. -/
def inftyPendantSwapIso (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    inftyPendantGraph p q n hp hq ≃g inftyPendantGraph q p n hq hp := by
  let eW := wedgeGraphSwapIso (SimpleGraph.cycleGraph p) (SimpleGraph.cycleGraph q)
    ⟨0, hp⟩ ⟨0, hq⟩
  have hroot : eW (.inl ⟨0, hp⟩) = .inl ⟨0, hq⟩ := by simp [eW, wedgeGraphSwapIso]
  let eP :
      ((SimpleGraph.cycleGraph p).wedgeGraph (SimpleGraph.cycleGraph q)
        ⟨0, hp⟩ ⟨0, hq⟩).attachPendantPaths (.inl ⟨0, hp⟩) n 0 ≃g
      ((SimpleGraph.cycleGraph q).wedgeGraph (SimpleGraph.cycleGraph p)
        ⟨0, hq⟩ ⟨0, hp⟩).attachPendantPaths (.inl ⟨0, hq⟩) n 0 :=
    hroot ▸ SimpleGraph.attachPendantPathsCongrIso eW (.inl ⟨0, hp⟩) n 0
  exact (inftyPendantOneIso p q n hp hq).trans (eP.trans (inftyPendantOneIso q p n hq hp).symm)

/-- Symmetry of the distance-matrix determinant of `G(p, q; n)` under swapping `p` and `q`. -/
theorem det_inftyDistanceMatrix_comm (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (R : Type*) [CommRing R] :
    (inftyDistanceMatrix p q n hp hq R).det = (inftyDistanceMatrix q p n hq hp R).det :=
  (inftyPendantSwapIso p q n hp hq).det_distanceMatrix_eq R

private lemma dist_cycleGraph_le {m : ℕ} {u v : Fin m} (h : u.val ≤ v.val) :
    (SimpleGraph.cycleGraph m).dist u v = min (v.val - u.val) (m - (v.val - u.val)) := by
  have : NeZero m := u.neZero
  have hvu : (v - u).val = v.val - u.val := Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr h)
  rw [SimpleGraph.dist_cycleGraph, min_comm, hvu]
  rcases eq_or_lt_of_le h with heq | hlt
  · obtain rfl : u = v := Fin.ext heq; simp
  · have hne : v - u ≠ 0 := fun h0 ↦ by
      have := congrArg Fin.val h0; rw [hvu] at this; simp at this; omega
    rw [show (u - v).val = m - (v.val - u.val) by
      rw [show u - v = -(v - u) by abel, Fin.val_neg, ite_eq_right_iff.mpr fun h' ↦ absurd h' hne,
        hvu]]

private lemma dist_cycleGraph_antipodal_sum {k : ℕ} (hk : 2 ≤ k) (a y : Fin (2 * k)) :
    (SimpleGraph.cycleGraph (2 * k)).dist a y +
      (SimpleGraph.cycleGraph (2 * k)).dist (a + ⟨k, by omega⟩) y = k := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hdist : ∀ u v : Fin (2 * k), (SimpleGraph.cycleGraph (2 * k)).dist u v =
      if u.val ≤ v.val then min (v.val - u.val) (2 * k - (v.val - u.val))
      else min (u.val - v.val) (2 * k - (u.val - v.val)) := fun u v ↦ by
    split_ifs with h
    · exact dist_cycleGraph_le h
    · rw [SimpleGraph.dist_comm]; exact dist_cycleGraph_le (Nat.le_of_not_le h)
  have hadd : (a + ⟨k, by omega⟩ : Fin (2 * k)).val =
      if a.val < k then a.val + k else a.val - k := by
    rw [Fin.val_add]; dsimp only; have ha := a.isLt
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega : 2 * k ≤ a.val + k),
        Nat.mod_eq_of_lt (by omega : a.val + k - 2 * k < 2 * k)]
      omega
  rw [hdist a y, hdist (a + ⟨k, by omega⟩) y, hadd]
  have := a.isLt; have := y.isLt
  split_ifs <;> omega

/-- When `p ≥ 3` is even and `q ≥ 1`, the distance-matrix determinant of `G(p, q; n)` vanishes
over every commutative ring `R`. -/
theorem det_inftyDistanceMatrix_even_left {p q : ℕ} (n : ℕ) (hp : 3 ≤ p) (hq : 1 ≤ q)
    (heven : Even p) (R : Type*) [CommRing R] :
    (inftyDistanceMatrix p q n (by omega) hq R).det = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k := even_iff_two_dvd.mp heven
  have hk : 2 ≤ k := by omega
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [det_inftyDistanceMatrix_eq_wedge_attachPendantPaths (2 * k) q n (by omega) hq R]
  have hCp : (SimpleGraph.cycleGraph (2 * k)).Connected := connected_cycleGraph_pos (by omega)
  have hCq : (SimpleGraph.cycleGraph q).Connected := connected_cycleGraph_pos hq
  have hW : ((SimpleGraph.cycleGraph (2 * k)).wedgeGraph (SimpleGraph.cycleGraph q)
      ⟨0, by omega⟩ ⟨0, hq⟩).Connected := hCp.wedgeGraph hCq ⟨0, by omega⟩ ⟨0, hq⟩
  let Vw := (Fin (2 * k) ⊕ {w : Fin q // w ≠ ⟨0, hq⟩}) ⊕ Fin n ⊕ Fin 0
  let i₀ : Vw := .inl (.inl ⟨0, by omega⟩)
  let i₁ : Vw := .inl (.inl ⟨1, by omega⟩)
  let i₂ : Vw := .inl (.inl ⟨k, by omega⟩)
  let i₃ : Vw := .inl (.inl ⟨k + 1, by omega⟩)
  have h₀₁ : i₀ ≠ i₁ := by
    intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); dsimp at this; omega
  have h₀₂ : i₀ ≠ i₂ := by
    intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); dsimp at this; omega
  have h₀₃ : i₀ ≠ i₃ := by
    intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); dsimp at this; omega
  refine SimpleGraph.det_eq_zero_of_four_rows_relation _ h₀₁ h₀₂ h₀₃ fun z ↦ ?_
  have hk0 : (⟨0, by omega⟩ + ⟨k, by omega⟩ : Fin (2 * k)) = ⟨k, by omega⟩ := by
    ext; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : k < 2 * k)]
  have hk1 : (⟨1, by omega⟩ + ⟨k, by omega⟩ : Fin (2 * k)) = ⟨k + 1, by omega⟩ := by
    ext; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 + k < 2 * k)]; omega
  rcases z with (y | c) | r | s
  · simp only [i₀, i₁, i₂, i₃, SimpleGraph.distanceMatrix_apply,
      hW.dist_attachPendantPaths_inl_inl, hCp.dist_wedgeGraph_inl_inl hCq]
    have ha := dist_cycleGraph_antipodal_sum hk ⟨0, by omega⟩ y
    have hb := dist_cycleGraph_antipodal_sum hk ⟨1, by omega⟩ y
    rw [hk0] at ha; rw [hk1] at hb
    simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → R) (ha.trans hb.symm)
  · simp only [i₀, i₁, i₂, i₃, SimpleGraph.distanceMatrix_apply,
      hW.dist_attachPendantPaths_inl_inl, hCp.dist_wedgeGraph_inl_inr hCq]
    have ha := dist_cycleGraph_antipodal_sum hk ⟨0, by omega⟩ ⟨0, by omega⟩
    have hb := dist_cycleGraph_antipodal_sum hk ⟨1, by omega⟩ ⟨0, by omega⟩
    rw [hk0] at ha; rw [hk1] at hb
    set t := (SimpleGraph.cycleGraph q).dist ⟨0, hq⟩ c.1
    have hnat : (SimpleGraph.cycleGraph (2 * k)).dist ⟨0, by omega⟩ ⟨0, by omega⟩ + t +
        ((SimpleGraph.cycleGraph (2 * k)).dist ⟨k, by omega⟩ ⟨0, by omega⟩ + t) =
        (SimpleGraph.cycleGraph (2 * k)).dist ⟨1, by omega⟩ ⟨0, by omega⟩ + t +
        ((SimpleGraph.cycleGraph (2 * k)).dist ⟨k + 1, by omega⟩ ⟨0, by omega⟩ + t) := by omega
    simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → R) hnat
  · simp only [i₀, i₁, i₂, i₃, SimpleGraph.distanceMatrix_apply,
      hW.dist_attachPendantPaths_inl_inr_inl, hCp.dist_wedgeGraph_inl_inl hCq]
    have ha := dist_cycleGraph_antipodal_sum hk ⟨0, by omega⟩ ⟨0, by omega⟩
    have hb := dist_cycleGraph_antipodal_sum hk ⟨1, by omega⟩ ⟨0, by omega⟩
    rw [hk0] at ha; rw [hk1] at hb
    have hnat : (SimpleGraph.cycleGraph (2 * k)).dist ⟨0, by omega⟩ ⟨0, by omega⟩ + r.val + 1 +
        ((SimpleGraph.cycleGraph (2 * k)).dist ⟨k, by omega⟩ ⟨0, by omega⟩ + r.val + 1) =
        (SimpleGraph.cycleGraph (2 * k)).dist ⟨1, by omega⟩ ⟨0, by omega⟩ + r.val + 1 +
        ((SimpleGraph.cycleGraph (2 * k)).dist ⟨k + 1, by omega⟩ ⟨0, by omega⟩ + r.val + 1) := by
      omega
    simpa only [Nat.cast_add, add_assoc] using congrArg (Nat.cast : ℕ → R) hnat
  · exact Fin.elim0 s

/-- When `p ≥ 1` and `q ≥ 3` is even, the distance-matrix determinant of `G(p, q; n)` vanishes
over every commutative ring `R`. -/
theorem det_inftyDistanceMatrix_even_right {p q : ℕ} (n : ℕ) (hp : 1 ≤ p) (hq : 3 ≤ q)
    (heven : Even q) (R : Type*) [CommRing R] :
    (inftyDistanceMatrix p q n hp (by omega) R).det = 0 := by
  rw [det_inftyDistanceMatrix_comm p q n hp (by omega) R]
  exact det_inftyDistanceMatrix_even_left n hq hp heven R

/-- When `p, q ≥ 3` and at least one of `p` or `q` is even, `det D(G(p, q; n)) = 0` over every
commutative ring `R`. -/
theorem det_inftyDistanceMatrix_of_even {p q : ℕ} (n : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (heven : Even p ∨ Even q) (R : Type*) [CommRing R] :
    (inftyDistanceMatrix p q n (by omega) (by omega) R).det = 0 := by
  rcases heven with hp_ev | hq_ev
  · exact det_inftyDistanceMatrix_even_left n hp (by omega) hp_ev R
  · exact det_inftyDistanceMatrix_even_right n (by omega) hq hq_ev R

/-- Base-case vanishing `det D_0 = 0 ∧ det D_1 = 0` for `G(p, q; 0)` and `G(p, q; 1)` when
`p, q ≥ 3` and at least one of `p` or `q` is even. -/
theorem det_inftyDistanceMatrix_zero_one_of_even {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (heven : Even p ∨ Even q) (R : Type*) [CommRing R] :
    (inftyDistanceMatrix p q 0 (by omega) (by omega) R).det = 0 ∧
      (inftyDistanceMatrix p q 1 (by omega) (by omega) R).det = 0 :=
  ⟨det_inftyDistanceMatrix_of_even 0 hp hq heven R,
   det_inftyDistanceMatrix_of_even 1 hp hq heven R⟩

end EvenCycleVanishing

/-! ### 2. Reduced Odd-Cycle Block `D^p` and Schur-Complement Evaluation of `det D_0`, `det D_1` -/

section OddCycleBaseDeterminants

/-- The `2k × 2k` reduced odd-cycle distance block `D^{2k+1} = D^* - 1 d_1ᵀ - d_1 1ᵀ` indexed
by `Fin k ⊕ Fin k` (corresponding to non-root cycle vertices `1, …, k` and `k + 1, …, 2k` of
`C_{2k+1}`). -/
def matDp (R : Type*) [Ring R] (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R :=
  Matrix.of fun
    | .inl i₁, .inl i₂ => -2 * ((min i₁.val i₂.val + 1 : ℕ) : R)
    | .inr j₁, .inr j₂ => -2 * ((k - max j₁.val j₂.val : ℕ) : R)
    | .inl i, .inr j => if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : R) + 1) else 0
    | .inr j, .inl i => if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : R) + 1) else 0

/-- Definitional equation for `matDp`. -/
theorem matDp_def (R : Type*) [Ring R] (k : ℕ) :
    matDp R k = Matrix.of fun
      | .inl i₁, .inl i₂ => -2 * ((min i₁.val i₂.val + 1 : ℕ) : R)
      | .inr j₁, .inr j₂ => -2 * ((k - max j₁.val j₂.val : ℕ) : R)
      | .inl i, .inr j => if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : R) + 1) else 0
      | .inr j, .inl i => if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : R) + 1) else 0 := by
  rfl

/-- Top-left block entry of `matDp`. -/
@[simp]
theorem matDp_apply_inl_inl {R : Type*} [Ring R] {k : ℕ} (i₁ i₂ : Fin k) :
    matDp R k (.inl i₁) (.inl i₂) = -2 * ((min i₁.val i₂.val + 1 : ℕ) : R) := by
  rfl

/-- Bottom-right block entry of `matDp`. -/
@[simp]
theorem matDp_apply_inr_inr {R : Type*} [Ring R] {k : ℕ} (j₁ j₂ : Fin k) :
    matDp R k (.inr j₁) (.inr j₂) = -2 * ((k - max j₁.val j₂.val : ℕ) : R) := by
  rfl

/-- Top-right block entry of `matDp`. -/
@[simp]
theorem matDp_apply_inl_inr {R : Type*} [Ring R] {k : ℕ} (i : Fin k) (j : Fin k) :
    matDp R k (.inl i) (.inr j) =
      if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : R) + 1) else 0 := by
  rfl

/-- Bottom-left block entry of `matDp`. -/
@[simp]
theorem matDp_apply_inr_inl {R : Type*} [Ring R] {k : ℕ} (j : Fin k) (i : Fin k) :
    matDp R k (.inr j) (.inl i) =
      if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : R) + 1) else 0 := by
  rfl

private def oddCycleNonRootFin (k : ℕ) : Fin k ⊕ Fin k → Fin (2 * k + 1)
  | .inl i => ⟨i.val + 1, by omega⟩
  | .inr j => ⟨k + 1 + j.val, by omega⟩

private lemma oddCycleNonRootFin_ne_zero (k : ℕ) (x : Fin k ⊕ Fin k) :
    oddCycleNonRootFin k x ≠ ⟨0, by omega⟩ := by
  rcases x with i | j <;> intro h <;>
    (have := congrArg Fin.val h; dsimp [oddCycleNonRootFin] at this; omega)

private def oddCycleDistVec (k : ℕ) : Fin k ⊕ Fin k → ℚ
  | .inl i => ((i.val + 1 : ℕ) : ℚ)
  | .inr j => ((k - j.val : ℕ) : ℚ)

private lemma dist_oddCycle_zero (k : ℕ) (x : Fin k ⊕ Fin k) :
    ((SimpleGraph.cycleGraph (2 * k + 1)).dist ⟨0, by omega⟩ (oddCycleNonRootFin k x) : ℚ) =
      oddCycleDistVec k x := by
  rcases x with i | j
  · have hi := i.isLt
    dsimp only [oddCycleNonRootFin, oddCycleDistVec]
    rw [dist_cycleGraph_le (Nat.zero_le _)]
    exact_mod_cast (by dsimp; omega :
      min (i.val + 1 - 0) (2 * k + 1 - (i.val + 1 - 0)) = i.val + 1)
  · have hj := j.isLt
    dsimp only [oddCycleNonRootFin, oddCycleDistVec]
    rw [dist_cycleGraph_le (Nat.zero_le _)]
    exact_mod_cast (by dsimp; omega :
      min (k + 1 + j.val - 0) (2 * k + 1 - (k + 1 + j.val - 0)) = k - j.val)

private lemma matDp_rat_eq_sub (k : ℕ) (x y : Fin k ⊕ Fin k) :
    matDp ℚ k x y =
      ((SimpleGraph.cycleGraph (2 * k + 1)).dist
        (oddCycleNonRootFin k x) (oddCycleNonRootFin k y) : ℚ) -
        oddCycleDistVec k x - oddCycleDistVec k y := by
  have hll : ∀ i₁ i₂ : Fin k,
      (SimpleGraph.cycleGraph (2 * k + 1)).dist ⟨i₁.val + 1, by omega⟩ ⟨i₂.val + 1, by omega⟩ =
        ((i₁.val : ℤ) - i₂.val).natAbs := fun i₁ i₂ ↦ by
    rcases le_total i₁.val i₂.val with h | h
    · rw [dist_cycleGraph_le (by dsimp; omega)]; dsimp; omega
    · rw [SimpleGraph.dist_comm, dist_cycleGraph_le (by dsimp; omega)]; dsimp; omega
  have hrr : ∀ j₁ j₂ : Fin k,
      (SimpleGraph.cycleGraph (2 * k + 1)).dist
        ⟨k + 1 + j₁.val, by omega⟩ ⟨k + 1 + j₂.val, by omega⟩ =
        ((j₁.val : ℤ) - j₂.val).natAbs := fun j₁ j₂ ↦ by
    rcases le_total j₁.val j₂.val with h | h
    · rw [dist_cycleGraph_le (by dsimp; omega)]; dsimp; omega
    · rw [SimpleGraph.dist_comm, dist_cycleGraph_le (by dsimp; omega)]; dsimp; omega
  have hlr : ∀ i j : Fin k,
      (SimpleGraph.cycleGraph (2 * k + 1)).dist ⟨i.val + 1, by omega⟩ ⟨k + 1 + j.val, by omega⟩ =
        if j.val ≤ i.val then k + j.val - i.val else k + 1 + i.val - j.val := fun i j ↦ by
    rw [dist_cycleGraph_le (by dsimp; omega)]; dsimp; split_ifs <;> omega
  rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;>
    simp only [matDp_apply_inl_inl, matDp_apply_inr_inr, matDp_apply_inl_inr, matDp_apply_inr_inl,
      oddCycleNonRootFin, oddCycleDistVec]
  · rw [hll]
    rcases le_total i₁.val i₂.val with h | h
    · rw [min_eq_left h, show ((i₁.val : ℤ) - i₂.val).natAbs = i₂.val - i₁.val by omega,
        Nat.cast_sub h]; push_cast; ring
    · rw [min_eq_right h, show ((i₁.val : ℤ) - i₂.val).natAbs = i₁.val - i₂.val by omega,
        Nat.cast_sub h]; push_cast; ring
  · rw [hlr]; split_ifs with h
    · rw [Nat.cast_sub (by omega : i₁.val ≤ k + j₂.val),
        Nat.cast_sub (by omega : j₂.val ≤ k), Nat.cast_sub h]; push_cast; ring
    · rw [Nat.cast_sub (by omega : j₂.val ≤ k + 1 + i₁.val),
        Nat.cast_sub (by omega : j₂.val ≤ k)]; push_cast; ring
  · rw [SimpleGraph.dist_comm, hlr]; split_ifs with h
    · rw [Nat.cast_sub (by omega : i₂.val ≤ k + j₁.val),
        Nat.cast_sub (by omega : j₁.val ≤ k), Nat.cast_sub h]; push_cast; ring
    · rw [Nat.cast_sub (by omega : j₁.val ≤ k + 1 + i₂.val),
        Nat.cast_sub (by omega : j₁.val ≤ k)]; push_cast; ring
  · rw [hrr]
    rcases le_total j₁.val j₂.val with h | h
    · rw [max_eq_right h, Nat.cast_sub (by omega : j₂.val ≤ k),
        Nat.cast_sub (by omega : j₁.val ≤ k),
        show ((j₁.val : ℤ) - j₂.val).natAbs = j₂.val - j₁.val by omega, Nat.cast_sub h]; ring
    · rw [max_eq_left h, Nat.cast_sub (by omega : j₁.val ≤ k),
        Nat.cast_sub (by omega : j₂.val ≤ k),
        show ((j₁.val : ℤ) - j₂.val).natAbs = j₁.val - j₂.val by omega, Nat.cast_sub h]; ring

private def cumSumLower (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i m ↦ if m.val ≤ i.val then 1 else 0

private def cumSumUpper (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun j m ↦ if j.val ≤ m.val then 1 else 0

private lemma det_cumSumLower (k : ℕ) : (cumSumLower k).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij ↦ by
    simp only [cumSumLower, Matrix.of_apply, ite_eq_right_iff, one_ne_zero]
    exact fun h ↦ absurd (OrderDual.toDual_lt_toDual.mp hij) (Nat.not_lt.mpr h)]
  exact Finset.prod_eq_one fun i _ ↦ by simp [cumSumLower]

private lemma det_cumSumUpper (k : ℕ) : (cumSumUpper k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular fun i j hij ↦ by
    simp only [cumSumUpper, Matrix.of_apply, ite_eq_right_iff, one_ne_zero]
    exact fun h ↦ absurd hij (Nat.not_lt.mpr h)]
  exact Finset.prod_eq_one fun i _ ↦ by simp [cumSumUpper]

private lemma sum_fin_ite_Ico_rat (k a c : ℕ) :
    (∑ m : Fin k, if a ≤ m.val ∧ m.val < c then (1 : ℚ) else 0) = ((min c k - a : ℕ) : ℚ) := by
  rw [Finset.sum_boole]
  have hcard := congrArg Finset.card (show (Finset.univ.filter fun m : Fin k ↦
      a ≤ m.val ∧ m.val < c).image Fin.val = Finset.Ico a (min c k) by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico, lt_min_iff]
    exact ⟨fun ⟨m, hm, hmx⟩ ↦ hmx ▸ ⟨hm.1, hm.2, m.isLt⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨x, h3⟩, ⟨h1, h2⟩, rfl⟩⟩)
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hcard
  exact_mod_cast hcard

private lemma matB_rat_eq_neg_sub (k : ℕ) (m x : Fin k) :
    matB ℚ k m x =
      -(if m = x then (1 : ℚ) else 0) - (if m.val = x.val + 1 then 1 else 0) := by
  rw [matB_apply]
  by_cases h1 : m = x
  · subst h1; simp
  · have h1v : m.val ≠ x.val := fun h ↦ h1 (Fin.ext h)
    by_cases h2 : m.val = x.val + 1 <;> simp [h1, h1v, h2]

private lemma sum_fin_ite_succ_rat {k : ℕ} (j : Fin k) (f : Fin k → ℚ) :
    (∑ m : Fin k, (if m.val = j.val + 1 then (1 : ℚ) else 0) * f m) =
      if h : j.val + 1 < k then f ⟨j.val + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val + 1, h⟩]
    · simp
    · intro m _ hm; simp [show m.val ≠ j.val + 1 from fun h' ↦ hm (Fin.ext h')]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun m _ ↦ by
      simp [show m.val ≠ j.val + 1 from fun h' ↦ h (h' ▸ m.isLt)]

private def oddCycleCongrBlock (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
  Matrix.fromBlocks (cumSumLower k) 0 0 (cumSumUpper k)

private lemma det_oddCycleCongrBlock (k : ℕ) : (oddCycleCongrBlock k).det = 1 := by
  dsimp only [oddCycleCongrBlock]
  rw [Matrix.det_fromBlocks_zero₁₂, det_cumSumLower, det_cumSumUpper, mul_one]

private lemma oddCycleCongrBlock_spec (k : ℕ) :
    oddCycleCongrBlock k *
        Matrix.fromBlocks ((-2 : ℚ) • 1) (matB ℚ k) (matB ℚ k)ᵀ ((-2 : ℚ) • 1) *
        (oddCycleCongrBlock k)ᵀ = matDp ℚ k ∧
      oddCycleCongrBlock k *ᵥ (fun _ ↦ 1) = oddCycleDistVec k := by
  have h11 : cumSumLower k * ((-2 : ℚ) • 1) * (cumSumLower k)ᵀ =
      Matrix.of fun i₁ i₂ : Fin k ↦ -2 * ((min i₁.val i₂.val + 1 : ℕ) : ℚ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext i₁ i₂
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      cumSumLower, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun m _ ↦ show (if m.val ≤ i₁.val then (1 : ℚ) else 0) *
        (if m.val ≤ i₂.val then 1 else 0) =
        if 0 ≤ m.val ∧ m.val < min i₁.val i₂.val + 1 then (1 : ℚ) else 0 by
      by_cases h1 : m.val ≤ i₁.val <;> by_cases h2 : m.val ≤ i₂.val <;> simp [h1, h2, le_min_iff],
      sum_fin_ite_Ico_rat, Nat.min_eq_left (by omega : min i₁.val i₂.val + 1 ≤ k), Nat.sub_zero]
  have h22 : cumSumUpper k * ((-2 : ℚ) • 1) * (cumSumUpper k)ᵀ =
      Matrix.of fun j₁ j₂ : Fin k ↦ -2 * ((k - max j₁.val j₂.val : ℕ) : ℚ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext j₁ j₂
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      cumSumUpper, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun m _ ↦ show (if j₁.val ≤ m.val then (1 : ℚ) else 0) *
        (if j₂.val ≤ m.val then 1 else 0) =
        if max j₁.val j₂.val ≤ m.val ∧ m.val < k then (1 : ℚ) else 0 by
      by_cases h1 : j₁.val ≤ m.val <;> by_cases h2 : j₂.val ≤ m.val <;>
        simp [h1, h2, m.isLt, max_le_iff], sum_fin_ite_Ico_rat, min_self]
  have hSB : cumSumLower k * matB ℚ k = Matrix.of fun i x : Fin k ↦
      -(if x.val ≤ i.val then (1 : ℚ) else 0) - (if x.val + 1 ≤ i.val then 1 else 0) := by
    ext i x
    simp only [Matrix.mul_apply, cumSumLower, matB_rat_eq_neg_sub, Matrix.of_apply, mul_sub,
      mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have s1 : (∑ m : Fin k, (if m.val ≤ i.val then (1 : ℚ) else 0) *
        if m = x then 1 else 0) = if x.val ≤ i.val then 1 else 0 := by simp
    have s2 : (∑ m : Fin k, (if m.val ≤ i.val then (1 : ℚ) else 0) *
        if m.val = x.val + 1 then 1 else 0) = if x.val + 1 ≤ i.val then 1 else 0 := by
      simp_rw [mul_comm (if _ ≤ _ then (1 : ℚ) else 0) _]
      rw [sum_fin_ite_succ_rat]; split_ifs with h1 h2 h2 <;> first | rfl | omega
    rw [s1, s2]
  have h12 : cumSumLower k * matB ℚ k * (cumSumUpper k)ᵀ = Matrix.of fun i j : Fin k ↦
      if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : ℚ) + 1) else 0 := by
    ext i j; rw [hSB]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, cumSumUpper,
      sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have s1 : (∑ x : Fin k, (if x.val ≤ i.val then (1 : ℚ) else 0) *
        if j.val ≤ x.val then 1 else 0) = ((min (i.val + 1) k - j.val : ℕ) : ℚ) := by
      rw [← sum_fin_ite_Ico_rat]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp <;> omega
    have s2 : (∑ x : Fin k, (if x.val + 1 ≤ i.val then (1 : ℚ) else 0) *
        if j.val ≤ x.val then 1 else 0) = ((min i.val k - j.val : ℕ) : ℚ) := by
      rw [← sum_fin_ite_Ico_rat]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp <;> omega
    rw [s1, s2, Nat.min_eq_left (by omega : i.val + 1 ≤ k), Nat.min_eq_left i.isLt.le]
    split_ifs with h
    · rw [Nat.cast_sub (by omega : j.val ≤ i.val + 1), Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]; norm_num
  have h21 : cumSumUpper k * (matB ℚ k)ᵀ * (cumSumLower k)ᵀ = Matrix.of fun j i : Fin k ↦
      if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : ℚ) + 1) else 0 := by
    have ht := congrArg Matrix.transpose h12
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc] at ht
    rw [ht]; rfl
  refine ⟨?_, ?_⟩
  · dsimp only [oddCycleCongrBlock]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, h11, h12, h21, h22]
    ext (i₁ | j₁) (i₂ | j₂) <;> rfl
  · ext (i | j)
    · simp only [oddCycleCongrBlock, Matrix.mulVec, dotProduct, cumSumLower, oddCycleDistVec,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_one,
        add_zero, Fintype.sum_sum_type, Finset.sum_const_zero, Matrix.of_apply]
      have h := sum_fin_ite_Ico_rat k 0 (i.val + 1)
      rw [Nat.min_eq_left i.isLt, Nat.sub_zero] at h; simpa [Nat.lt_succ_iff] using h
    · simp only [oddCycleCongrBlock, Matrix.mulVec, dotProduct, cumSumUpper, oddCycleDistVec,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_one,
        zero_add, Fintype.sum_sum_type, Finset.sum_const_zero, Matrix.of_apply]
      have h := sum_fin_ite_Ico_rat k j.val k
      rw [min_self] at h; simpa [Fin.isLt] using h

/-- Determinant of the reduced odd-cycle block `matDp R k` equals `2k + 1` over every
commutative ring `R`. -/
theorem det_matDp {R : Type*} [CommRing R] (k : ℕ) :
    (matDp R k).det = 2 * (k : R) + 1 := by
  have hrat : (matDp ℚ k).det = ((2 * k + 1 : ℤ) : ℚ) := by
    rw [← (oddCycleCongrBlock_spec k).1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      det_oddCycleCongrBlock, one_mul, mul_one]
    let U : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
      Matrix.fromBlocks 1 ((2⁻¹ : ℚ) • matB ℚ k) 0 1
    have hU : U.det = 1 := by dsimp only [U]; simp
    have hmul : U * Matrix.fromBlocks ((-2 : ℚ) • 1) (matB ℚ k) (matB ℚ k)ᵀ ((-2 : ℚ) • 1) =
        Matrix.fromBlocks (matC ℚ k) 0 (matB ℚ k)ᵀ ((-2 : ℚ) • 1) := by
      dsimp only [U]; rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      congr 1
      · rw [Matrix.smul_mul, matC_def, sub_eq_add_neg, ← neg_smul, add_comm]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
        ext i j; norm_num
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hU, one_mul, Matrix.det_fromBlocks_zero₁₂, det_matC_charZero ℚ k,
      Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    rw [hdet, show (-2 : ℚ) = (-1 : ℚ) * 2 by ring, mul_pow]
    have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    push_cast; field_simp [h2]; ring_nf; rw [mul_comm k 2, pow_mul]; norm_num
  have hZ : (matDp ℤ k).det = (2 * k + 1 : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    have hd := (Int.castRingHom ℚ).map_det (matDp ℤ k)
    have hmap : (Int.castRingHom ℚ).mapMatrix (matDp ℤ k) = matDp ℚ k := by
      ext (i₁ | j₁) (i₂ | j₂) <;>
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matDp_apply_inl_inl,
          matDp_apply_inr_inr, matDp_apply_inl_inr, matDp_apply_inr_inl] <;>
        (try split_ifs) <;>
        simp only [map_mul, map_neg, map_add, map_ofNat, map_one, map_zero, eq_intCast,
          Int.cast_natCast]
    rw [hmap, hrat] at hd; exact hd
  have hdR := (Int.castRingHom R).map_det (matDp ℤ k)
  have hmapR : (Int.castRingHom R).mapMatrix (matDp ℤ k) = matDp R k := by
    ext (i₁ | j₁) (i₂ | j₂) <;>
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matDp_apply_inl_inl,
        matDp_apply_inr_inr, matDp_apply_inl_inr, matDp_apply_inr_inl] <;>
      (try split_ifs) <;>
      simp only [map_mul, map_neg, map_add, map_ofNat, map_one, map_zero, eq_intCast,
        Int.cast_natCast]
  rw [hmapR, hZ] at hdR
  simpa using hdR.symm

private lemma det_oddWedge_core_rat (k h : ℕ) (c₀ : ℚ) :
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ c₀)
      (Matrix.of fun _ (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) ↦ (1 : ℚ))
      (Matrix.of fun (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) _ ↦ (1 : ℚ))
      (Matrix.fromBlocks ((-2 : ℚ) • 1)
        (Matrix.fromBlocks (matB ℚ k) 0 0 (matB ℚ h))
        (Matrix.fromBlocks (matB ℚ k)ᵀ 0 0 (matB ℚ h)ᵀ)
        ((-2 : ℚ) • 1))).det =
      (c₀ + ((k : ℚ) + h) / 2 -
        vecF ℚ k ⬝ᵥ ((matC ℚ k)⁻¹ *ᵥ vecF ℚ k) -
        vecF ℚ h ⬝ᵥ ((matC ℚ h)⁻¹ *ᵥ vecF ℚ h)) *
        (2 * (k : ℚ) + 1) * (2 * (h : ℚ) + 1) := by
  let B_kh : Matrix (Fin k ⊕ Fin h) (Fin k ⊕ Fin h) ℚ :=
    Matrix.fromBlocks (matB ℚ k) 0 0 (matB ℚ h)
  let C_kh : Matrix (Fin k ⊕ Fin h) (Fin k ⊕ Fin h) ℚ :=
    Matrix.fromBlocks (matC ℚ k) 0 0 (matC ℚ h)
  let F_kh : Fin k ⊕ Fin h → ℚ := Sum.elim (vecF ℚ k) (vecF ℚ h)
  let e : Unit ⊕ ((Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) ≃
      (Unit ⊕ (Fin k ⊕ Fin h)) ⊕ (Fin k ⊕ Fin h) :=
    { toFun
      | .inl () => .inl (.inl ())
      | .inr (.inl a) => .inl (.inr a)
      | .inr (.inr b) => .inr b
      invFun
      | .inl (.inl ()) => .inl ()
      | .inl (.inr a) => .inr (.inl a)
      | .inr b => .inr (.inr b)
      left_inv := by rintro (_ | a | b) <;> rfl
      right_inv := by rintro ((_ | a) | b) <;> rfl }
  rw [← Matrix.det_reindex_self e]
  let A₁₁ : Matrix (Unit ⊕ (Fin k ⊕ Fin h)) (Unit ⊕ (Fin k ⊕ Fin h)) ℚ :=
    Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ c₀)
      (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) ((-2 : ℚ) • 1)
  let A₁₂ : Matrix (Unit ⊕ (Fin k ⊕ Fin h)) (Fin k ⊕ Fin h) ℚ :=
    Matrix.of fun x y ↦ match x with | .inl () => 1 | .inr a => B_kh a y
  have hreind :
      (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ c₀)
        (Matrix.of fun _ (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) ↦ (1 : ℚ))
        (Matrix.of fun (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) _ ↦ (1 : ℚ))
        (Matrix.fromBlocks ((-2 : ℚ) • 1) B_kh
          (Matrix.fromBlocks (matB ℚ k)ᵀ 0 0 (matB ℚ h)ᵀ)
          ((-2 : ℚ) • 1))).reindex e e =
        Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ ((-2 : ℚ) • 1) := by
    ext ((_ | (i₁ | j₁)) | (i₁ | j₁)) ((_ | (i₂ | j₂)) | (i₂ | j₂)) <;>
      rfl
  rw [hreind]
  let c₁ : ℚ := c₀ + ((k : ℚ) + h) / 2
  let S₁ : Matrix (Unit ⊕ (Fin k ⊕ Fin h)) (Unit ⊕ (Fin k ⊕ Fin h)) ℚ :=
    Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ c₁)
      (Matrix.of fun _ a ↦ F_kh a) (Matrix.of fun a _ ↦ F_kh a) C_kh
  let U₁ : Matrix ((Unit ⊕ (Fin k ⊕ Fin h)) ⊕ (Fin k ⊕ Fin h))
      ((Unit ⊕ (Fin k ⊕ Fin h)) ⊕ (Fin k ⊕ Fin h)) ℚ :=
    Matrix.fromBlocks 1 ((2⁻¹ : ℚ) • A₁₂) 0 1
  have hU₁ : U₁.det = 1 := by dsimp only [U₁]; simp
  have hmul₁ : U₁ * Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ ((-2 : ℚ) • 1) =
      Matrix.fromBlocks S₁ 0 A₁₂ᵀ ((-2 : ℚ) • 1) := by
    dsimp only [U₁]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    congr 1
    · rw [Matrix.smul_mul]
      ext (_ | (i₁ | j₁)) (_ | (i₂ | j₂))
      · dsimp only [A₁₁, A₁₂, S₁, c₁]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.transpose_apply,
          smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring
      · dsimp only [A₁₁, A₁₂, S₁, B_kh, F_kh]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
          Matrix.transpose_apply, Matrix.zero_apply, smul_eq_mul, one_mul,
          Finset.sum_const_zero, add_zero, Sum.elim_inl, vecF_apply]
        ring
      · dsimp only [A₁₁, A₁₂, S₁, B_kh, F_kh]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply, smul_eq_mul, one_mul,
          Finset.sum_const_zero, zero_add, Sum.elim_inr, vecF_apply]
        ring
      · dsimp only [A₁₁, A₁₂, S₁, B_kh, F_kh]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply, smul_eq_mul, mul_one,
          Finset.sum_const_zero, add_zero, Sum.elim_inl, vecF_apply]
        ring
      · have hc := matC_apply (K := ℚ) i₁ i₂
        dsimp only [A₁₁, A₁₂, S₁, B_kh, C_kh]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.smul_apply, Matrix.zero_apply, Matrix.one_apply, Matrix.of_apply,
          Matrix.transpose_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero,
          Sum.inl.injEq, hc]
        ring
      · dsimp only [A₁₁, A₁₂, S₁, B_kh, C_kh]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp
      · dsimp only [A₁₁, A₁₂, S₁, B_kh, F_kh]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Matrix.transpose_apply, Matrix.zero_apply, smul_eq_mul, mul_one,
          Finset.sum_const_zero, zero_add, Sum.elim_inr, vecF_apply]
        ring
      · dsimp only [A₁₁, A₁₂, S₁, B_kh, C_kh]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp
      · have hc := matC_apply (K := ℚ) j₁ j₂
        dsimp only [A₁₁, A₁₂, S₁, B_kh, C_kh]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
          Matrix.zero_apply, Matrix.one_apply, Matrix.of_apply, Matrix.transpose_apply,
          smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, Sum.inr.injEq, hc]
        ring
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      ext x y; norm_num
  have hdet₁ := congrArg Matrix.det hmul₁
  rw [Matrix.det_mul, hU₁, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hdet₁
  rw [hdet₁]
  let u_k : Fin k → ℚ := (matC ℚ k)⁻¹ *ᵥ vecF ℚ k
  let u_h : Fin h → ℚ := (matC ℚ h)⁻¹ *ᵥ vecF ℚ h
  let u_kh : Fin k ⊕ Fin h → ℚ := Sum.elim u_k u_h
  let U₂ : Matrix (Unit ⊕ (Fin k ⊕ Fin h)) (Unit ⊕ (Fin k ⊕ Fin h)) ℚ :=
    Matrix.fromBlocks 1 (Matrix.of fun _ a ↦ -u_kh a) 0 1
  have hU₂ : U₂.det = 1 := by dsimp only [U₂]; simp
  let s_top : ℚ := c₁ - vecF ℚ k ⬝ᵥ u_k - vecF ℚ h ⬝ᵥ u_h
  have hmul₂ : U₂ * S₁ =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ s_top) 0
        (Matrix.of fun a _ ↦ F_kh a) C_kh := by
    dsimp only [U₂, S₁]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    congr 1
    · ext _ _
      dsimp only [u_kh, F_kh, s_top]
      rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, dotProduct_comm (vecF ℚ k),
        dotProduct_comm (vecF ℚ h)]
      simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, dotProduct, neg_mul,
        Finset.sum_neg_distrib]
      ring
    · ext _ (j | j)
      · have hunit : IsUnit (matC ℚ k).det :=
          isUnit_det_matC two_ne_zero (by exact_mod_cast (by omega : 2 * k + 1 ≠ 0))
        have hsymm : ∀ i : Fin k, matC ℚ k i j = matC ℚ k j i := fun i ↦
          congrFun (congrFun (isSymm_matC ℚ k) j) i
        have hsum : (∑ i : Fin k, -u_k i * matC ℚ k i j) = -vecF ℚ k j := by
          have hv : (matC ℚ k *ᵥ u_k) j = vecF ℚ k j := by
            dsimp only [u_k]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
          rw [← hv, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsymm i]; ring
        dsimp only [u_kh, F_kh, C_kh]
        rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero, hsum]
        ring
      · have hunit : IsUnit (matC ℚ h).det :=
          isUnit_det_matC two_ne_zero (by exact_mod_cast (by omega : 2 * h + 1 ≠ 0))
        have hsymm : ∀ i : Fin h, matC ℚ h i j = matC ℚ h j i := fun i ↦
          congrFun (congrFun (isSymm_matC ℚ h) j) i
        have hsum : (∑ i : Fin h, -u_h i * matC ℚ h i j) = -vecF ℚ h j := by
          have hv : (matC ℚ h *ᵥ u_h) j = vecF ℚ h j := by
            dsimp only [u_h]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
          rw [← hv, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsymm i]; ring
        dsimp only [u_kh, F_kh, C_kh]
        rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
          zero_add, hsum]
        ring
  have hdet₂ := congrArg Matrix.det hmul₂
  rw [Matrix.det_mul, hU₂, one_mul, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun (_ _ : Unit) ↦ s_top), Matrix.of_apply] at hdet₂
  have hCdet : C_kh.det = (matC ℚ k).det * (matC ℚ h).det := by
    dsimp only [C_kh]; rw [Matrix.det_fromBlocks_zero₁₂]
  rw [hdet₂, hCdet, det_matC_charZero ℚ k, det_matC_charZero ℚ h, pow_add (-2 : ℚ) k h]
  have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2h : (2 : ℚ) ^ h ≠ 0 := pow_ne_zero h (by norm_num)
  have hprod_k : ((-1 : ℚ) ^ k * (2 * (k : ℚ) + 1) / (2 : ℚ) ^ k) * (-2 : ℚ) ^ k =
      2 * (k : ℚ) + 1 := by
    rw [show (-2 : ℚ) = (-1 : ℚ) * 2 by ring, mul_pow]
    field_simp [h2k]; ring_nf; rw [mul_comm k 2, pow_mul]; norm_num
  have hprod_h : ((-1 : ℚ) ^ h * (2 * (h : ℚ) + 1) / (2 : ℚ) ^ h) * (-2 : ℚ) ^ h =
      2 * (h : ℚ) + 1 := by
    rw [show (-2 : ℚ) = (-1 : ℚ) * 2 by ring, mul_pow]
    field_simp [h2h]; ring_nf; rw [mul_comm h 2, pow_mul]; norm_num
  dsimp only [s_top, c₁, u_k, u_h]
  calc
    (c₀ + ((k : ℚ) + h) / 2 - vecF ℚ k ⬝ᵥ ((matC ℚ k)⁻¹ *ᵥ vecF ℚ k) -
        vecF ℚ h ⬝ᵥ ((matC ℚ h)⁻¹ *ᵥ vecF ℚ h)) *
      ((-1 : ℚ) ^ k * (2 * (k : ℚ) + 1) / (2 : ℚ) ^ k *
        ((-1 : ℚ) ^ h * (2 * (h : ℚ) + 1) / (2 : ℚ) ^ h)) *
      ((-2 : ℚ) ^ k * (-2 : ℚ) ^ h)
      = (c₀ + ((k : ℚ) + h) / 2 - vecF ℚ k ⬝ᵥ ((matC ℚ k)⁻¹ *ᵥ vecF ℚ k) -
          vecF ℚ h ⬝ᵥ ((matC ℚ h)⁻¹ *ᵥ vecF ℚ h)) *
        (((-1 : ℚ) ^ k * (2 * (k : ℚ) + 1) / (2 : ℚ) ^ k) * (-2 : ℚ) ^ k) *
        (((-1 : ℚ) ^ h * (2 * (h : ℚ) + 1) / (2 : ℚ) ^ h) * (-2 : ℚ) ^ h) := by ring
    _ = (c₀ + ((k : ℚ) + h) / 2 - vecF ℚ k ⬝ᵥ ((matC ℚ k)⁻¹ *ᵥ vecF ℚ k) -
          vecF ℚ h ⬝ᵥ ((matC ℚ h)⁻¹ *ᵥ vecF ℚ h)) *
        (2 * (k : ℚ) + 1) * (2 * (h : ℚ) + 1) := by rw [hprod_k, hprod_h]

private def oddWedgeEquiv (k h : ℕ) :
    Unit ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)) ≃
      Fin (2 * k + 1) ⊕ {w : Fin (2 * h + 1) // w ≠ ⟨0, by omega⟩} where
  toFun
  | .inl () => .inl ⟨0, by omega⟩
  | .inr (.inl x) => .inl (oddCycleNonRootFin k x)
  | .inr (.inr y) => .inr ⟨oddCycleNonRootFin h y, oddCycleNonRootFin_ne_zero h y⟩
  invFun
  | .inl a =>
      if h0 : a.val = 0 then .inl ()
      else if h1 : a.val ≤ k then .inr (.inl (.inl ⟨a.val - 1, by omega⟩))
      else .inr (.inl (.inr ⟨a.val - k - 1, by omega⟩))
  | .inr ⟨b, hb⟩ =>
      if h1 : b.val ≤ h then .inr (.inr (.inl ⟨b.val - 1, by
        have := Fin.val_ne_of_ne hb; dsimp at this; omega⟩))
      else .inr (.inr (.inr ⟨b.val - h - 1, by omega⟩))
  left_inv := by
    rintro (_ | (i | j) | (i | j)) <;> dsimp only [oddCycleNonRootFin] <;>
      split_ifs <;> (try simp [Fin.ext_iff]) <;> omega
  right_inv := by
    rintro (⟨a, ha⟩ | ⟨⟨b, hb⟩, hne⟩)
    · dsimp only [oddCycleNonRootFin]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    · have hb0 : b ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      dsimp only [oddCycleNonRootFin]
      split_ifs <;> simp [Subtype.ext_iff, Fin.ext_iff] <;> omega

private def swapBlocksEquiv (k h : ℕ) :
    (Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h) ≃ (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h) where
  toFun
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr j) => .inr (.inl j)
  | .inr (.inl i) => .inl (.inr i)
  | .inr (.inr j) => .inr (.inr j)
  invFun
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr i) => .inr (.inl i)
  | .inr (.inl j) => .inl (.inr j)
  | .inr (.inr j) => .inr (.inr j)
  left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

private lemma det_oddWedge_dp_rat (k h : ℕ) :
    (Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
      (Matrix.of fun _ x ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
      (Matrix.of fun x _ ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
      (Matrix.fromBlocks (matDp ℚ k) 0 0 (matDp ℚ h))).det =
      (k : ℚ) * (k + 1) * (2 * h + 1) + (h : ℚ) * (h + 1) * (2 * k + 1) := by
  have hk_spec := oddCycleCongrBlock_spec k
  have hh_spec := oddCycleCongrBlock_spec h
  let T_kh : Matrix ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h))
      ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)) ℚ :=
    Matrix.fromBlocks (oddCycleCongrBlock k) 0 0 (oddCycleCongrBlock h)
  let Q : Matrix (Unit ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)))
      (Unit ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h))) ℚ :=
    Matrix.fromBlocks 1 0 0 T_kh
  have hQ_det : Q.det = 1 := by
    dsimp only [Q, T_kh]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_fromBlocks_zero₁₂,
      det_oddCycleCongrBlock, det_oddCycleCongrBlock, mul_one, mul_one]
  let A_k : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
    Matrix.fromBlocks ((-2 : ℚ) • 1) (matB ℚ k) (matB ℚ k)ᵀ ((-2 : ℚ) • 1)
  let A_h : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℚ :=
    Matrix.fromBlocks ((-2 : ℚ) • 1) (matB ℚ h) (matB ℚ h)ᵀ ((-2 : ℚ) • 1)
  have hQmul :
      Q * Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
        (Matrix.of fun _ _ ↦ (1 : ℚ)) (Matrix.of fun _ _ ↦ (1 : ℚ))
        (Matrix.fromBlocks A_k 0 0 A_h) * Qᵀ =
        Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
          (Matrix.of fun _ x ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
          (Matrix.of fun x _ ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
          (Matrix.fromBlocks (matDp ℚ k) 0 0 (matDp ℚ h)) := by
    have hQt : Qᵀ = Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) 0 0 T_khᵀ := by
      ext (_ | _) (_ | _) <;> rfl
    dsimp only [Q]
    rw [hQt, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    congr 1
    · ext _ (x | y)
      · simpa [T_kh, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congrFun hk_spec.2 x
      · simpa [T_kh, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congrFun hh_spec.2 y
    · ext (x | y) _
      · simpa [T_kh, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congrFun hk_spec.2 x
      · simpa [T_kh, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congrFun hh_spec.2 y
    · dsimp only [T_kh, A_k, A_h]
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hk_spec.1, hh_spec.1]
  rw [← hQmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ_det, one_mul, mul_one]
  let es : Unit ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)) ≃
      Unit ⊕ ((Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) :=
    Equiv.sumCongr (Equiv.refl Unit) (swapBlocksEquiv k h)
  rw [← Matrix.det_reindex_self es]
  have hswap :
      (Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
        (Matrix.of fun _ _ ↦ (1 : ℚ)) (Matrix.of fun _ _ ↦ (1 : ℚ))
        (Matrix.fromBlocks A_k 0 0 A_h)).reindex es es =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (0 : ℚ))
        (Matrix.of fun _ (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) ↦ (1 : ℚ))
        (Matrix.of fun (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) _ ↦ (1 : ℚ))
        (Matrix.fromBlocks ((-2 : ℚ) • 1)
          (Matrix.fromBlocks (matB ℚ k) 0 0 (matB ℚ h))
          (Matrix.fromBlocks (matB ℚ k)ᵀ 0 0 (matB ℚ h)ᵀ)
          ((-2 : ℚ) • 1)) := by
    ext (_ | ((i₁ | j₁) | (i₁ | j₁))) (_ | ((i₂ | j₂) | (i₂ | j₂))) <;>
      simp [es, swapBlocksEquiv, A_k, A_h, Matrix.one_apply]
  rw [hswap, det_oddWedge_core_rat k h 0, vecF_dotProduct_inv_mulVec_vecF_charZero ℚ k,
    vecF_dotProduct_inv_mulVec_vecF_charZero ℚ h]
  have h2k : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have h2h : (2 * (h : ℚ) + 1) ≠ 0 := by positivity
  field_simp [h2k, h2h]; ring

private lemma det_oddWedge_pendant_dp_rat (k h : ℕ) :
    (Matrix.fromBlocks
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (0 : ℚ) else -2) else 1)
      (Matrix.of fun i x ↦ if i = 0 then Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x else 0)
      (Matrix.of fun x j ↦ if j = 0 then Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x else 0)
      (Matrix.fromBlocks (matDp ℚ k) 0 0 (matDp ℚ h))).det =
      -(2 * ((k : ℚ) * (k + 1) * (2 * h + 1) + (h : ℚ) * (h + 1) * (2 * k + 1)) +
        (2 * k + 1) * (2 * h + 1)) := by
  have hk_spec := oddCycleCongrBlock_spec k
  have hh_spec := oddCycleCongrBlock_spec h
  let T_kh : Matrix ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h))
      ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)) ℚ :=
    Matrix.fromBlocks (oddCycleCongrBlock k) 0 0 (oddCycleCongrBlock h)
  let Q : Matrix (Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)))
      (Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h))) ℚ :=
    Matrix.fromBlocks 1 0 0 T_kh
  have hQ_det : Q.det = 1 := by
    dsimp only [Q, T_kh]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_fromBlocks_zero₁₂,
      det_oddCycleCongrBlock, det_oddCycleCongrBlock, mul_one, mul_one]
  let A_k : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
    Matrix.fromBlocks ((-2 : ℚ) • 1) (matB ℚ k) (matB ℚ k)ᵀ ((-2 : ℚ) • 1)
  let A_h : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℚ :=
    Matrix.fromBlocks ((-2 : ℚ) • 1) (matB ℚ h) (matB ℚ h)ᵀ ((-2 : ℚ) • 1)
  let tl : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (0 : ℚ) else -2) else 1
  have hQmul :
      Q * Matrix.fromBlocks tl
        (Matrix.of fun i _ ↦ if i = 0 then (1 : ℚ) else 0)
        (Matrix.of fun _ j ↦ if j = 0 then (1 : ℚ) else 0)
        (Matrix.fromBlocks A_k 0 0 A_h) * Qᵀ =
        Matrix.fromBlocks tl
          (Matrix.of fun i x ↦
            if i = 0 then Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x else 0)
          (Matrix.of fun x j ↦
            if j = 0 then Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x else 0)
          (Matrix.fromBlocks (matDp ℚ k) 0 0 (matDp ℚ h)) := by
    have hQt : Qᵀ = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 T_khᵀ := by
      ext (i | _) (j | _) <;> simp [Q, eq_comm, Matrix.one_apply]
    dsimp only [Q]
    rw [hQt, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    congr 1
    · ext i (x | y)
      · fin_cases i
        · simpa [T_kh, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
            congrFun hk_spec.2 x
        · simp [T_kh, Matrix.mul_apply]
      · fin_cases i
        · simpa [T_kh, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
            congrFun hh_spec.2 y
        · simp [T_kh, Matrix.mul_apply]
    · ext (x | y) j
      · fin_cases j
        · simpa [T_kh, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
            congrFun hk_spec.2 x
        · simp [T_kh, Matrix.mul_apply]
      · fin_cases j
        · simpa [T_kh, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
            congrFun hh_spec.2 y
        · simp [T_kh, Matrix.mul_apply]
    · dsimp only [T_kh, A_k, A_h]
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hk_spec.1, hh_spec.1]
  rw [← hQmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ_det, one_mul, mul_one]
  let ep : Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)) ≃
      (Unit ⊕ ((Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h))) ⊕ Unit :=
    { toFun
      | .inl ⟨0, _⟩ => .inl (.inl ())
      | .inl ⟨1, _⟩ => .inr ()
      | .inr z => .inl (.inr (swapBlocksEquiv k h z))
      invFun
      | .inl (.inl ()) => .inl 0
      | .inl (.inr w) => .inr ((swapBlocksEquiv k h).symm w)
      | .inr () => .inl 1
      left_inv := by
        rintro (i | z)
        · fin_cases i <;> rfl
        · simp
      right_inv := by rintro ((_ | w) | _) <;> simp }
  rw [← Matrix.det_reindex_self ep]
  let M_core0 := Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (0 : ℚ))
    (Matrix.of fun _ (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) ↦ (1 : ℚ))
    (Matrix.of fun (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) _ ↦ (1 : ℚ))
    (Matrix.fromBlocks ((-2 : ℚ) • 1)
      (Matrix.fromBlocks (matB ℚ k) 0 0 (matB ℚ h))
      (Matrix.fromBlocks (matB ℚ k)ᵀ 0 0 (matB ℚ h)ᵀ)
      ((-2 : ℚ) • 1))
  let M_core_half := Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (2⁻¹ : ℚ))
    (Matrix.of fun _ (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) ↦ (1 : ℚ))
    (Matrix.of fun (_ : (Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) _ ↦ (1 : ℚ))
    (Matrix.fromBlocks ((-2 : ℚ) • 1)
      (Matrix.fromBlocks (matB ℚ k) 0 0 (matB ℚ h))
      (Matrix.fromBlocks (matB ℚ k)ᵀ 0 0 (matB ℚ h)ᵀ)
      ((-2 : ℚ) • 1))
  let v_pen : Unit ⊕ ((Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h)) → ℚ
    | .inl () => 1
    | .inr _ => 0
  have hreind :
      (Matrix.fromBlocks tl
        (Matrix.of fun i _ ↦ if i = 0 then (1 : ℚ) else 0)
        (Matrix.of fun _ j ↦ if j = 0 then (1 : ℚ) else 0)
        (Matrix.fromBlocks A_k 0 0 A_h)).reindex ep ep =
      Matrix.fromBlocks M_core0 (Matrix.of fun x _ ↦ v_pen x)
        (Matrix.of fun _ x ↦ v_pen x) (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℚ)) := by
    ext ((_ | ((i₁ | j₁) | (i₁ | j₁))) | _) ((_ | ((i₂ | j₂) | (i₂ | j₂))) | _) <;>
      simp [ep, swapBlocksEquiv, tl, A_k, A_h, M_core0, v_pen, Matrix.one_apply]
  rw [hreind]
  let U_pen : Matrix ((Unit ⊕ ((Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h))) ⊕ Unit)
      ((Unit ⊕ ((Fin k ⊕ Fin h) ⊕ (Fin k ⊕ Fin h))) ⊕ Unit) ℚ :=
    Matrix.fromBlocks 1 (Matrix.of fun x _ ↦ (2⁻¹ : ℚ) * v_pen x) 0 1
  have hU_pen : U_pen.det = 1 := by dsimp only [U_pen]; simp
  have hmul_pen :
      U_pen * Matrix.fromBlocks M_core0 (Matrix.of fun x _ ↦ v_pen x)
        (Matrix.of fun _ x ↦ v_pen x) (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℚ)) =
      Matrix.fromBlocks M_core_half 0
        (Matrix.of fun _ x ↦ v_pen x) (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℚ)) := by
    dsimp only [U_pen]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    congr 1
    · ext (_ | w₁) (_ | w₂) <;> simp [M_core0, M_core_half, v_pen, Matrix.mul_apply]
    · ext (_ | w) _ <;> simp [v_pen, Matrix.mul_apply]
  have hdet_pen := congrArg Matrix.det hmul_pen
  rw [Matrix.det_mul, hU_pen, one_mul, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℚ)), Matrix.of_apply] at hdet_pen
  rw [hdet_pen, det_oddWedge_core_rat k h (2⁻¹ : ℚ),
    vecF_dotProduct_inv_mulVec_vecF_charZero ℚ k,
    vecF_dotProduct_inv_mulVec_vecF_charZero ℚ h]
  have h2k : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have h2h : (2 * (h : ℚ) + 1) ≠ 0 := by positivity
  field_simp [h2k, h2h]; ring

private lemma det_distanceMatrix_cast_int {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : ℤ) (h : (G.distanceMatrix ℚ).det = (c : ℚ))
    (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det = (c : R) := by
  have hZ : (G.distanceMatrix ℤ).det = c := by
    apply Int.cast_injective (α := ℚ)
    have hd := (Int.castRingHom ℚ).map_det (G.distanceMatrix ℤ)
    rw [show (Int.castRingHom ℚ).mapMatrix (G.distanceMatrix ℤ) = G.distanceMatrix ℚ by
      ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply, SimpleGraph.distanceMatrix_apply],
      h] at hd
    exact hd
  have hdR := (Int.castRingHom R).map_det (G.distanceMatrix ℤ)
  rw [show (Int.castRingHom R).mapMatrix (G.distanceMatrix ℤ) = G.distanceMatrix R by
    ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply, SimpleGraph.distanceMatrix_apply],
    hZ] at hdR
  simpa using hdR.symm

/-- Closed-form determinant of `G(2k + 1, 2h + 1; 0)` over any commutative ring `R`:
`det D_0 = k(k + 1)(2h + 1) + h(h + 1)(2k + 1)`. -/
theorem det_inftyDistanceMatrix_odd_zero_commRing (k h : ℕ) (R : Type*) [CommRing R] :
    (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) 0 (by omega) (by omega) R).det =
      (k : R) * (k + 1) * (2 * h + 1) + (h : R) * (h + 1) * (2 * k + 1) := by
  have hCp : (SimpleGraph.cycleGraph (2 * k + 1)).Connected := connected_cycleGraph_pos (by omega)
  have hCh : (SimpleGraph.cycleGraph (2 * h + 1)).Connected := connected_cycleGraph_pos (by omega)
  let W := (SimpleGraph.cycleGraph (2 * k + 1)).wedgeGraph (SimpleGraph.cycleGraph (2 * h + 1))
    ⟨0, by omega⟩ ⟨0, by omega⟩
  have hW_rat : (W.distanceMatrix ℚ).det =
      (k : ℚ) * (k + 1) * (2 * h + 1) + (h : ℚ) * (h + 1) * (2 * k + 1) := by
    rw [← Matrix.det_reindex_self (oddWedgeEquiv k h).symm]
    let M := (W.distanceMatrix ℚ).reindex (oddWedgeEquiv k h).symm (oddWedgeEquiv k h).symm
    let P : Matrix (Unit ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)))
        (Unit ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h))) ℚ :=
      Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ -1) 1
    have hP : P.det = 1 := by dsimp only [P]; simp
    have hPM : P * M * Pᵀ = Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
        (Matrix.of fun _ x ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
        (Matrix.of fun x _ ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
        (Matrix.fromBlocks (matDp ℚ k) 0 0 (matDp ℚ h)) := by
      have hM_blocks : M = Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
          (Matrix.of fun _ x ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
          (Matrix.of fun x _ ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
          (Matrix.of fun x y ↦
            (W.dist (oddWedgeEquiv k h (.inr x)) (oddWedgeEquiv k h (.inr y)) : ℚ)) := by
        ext (_ | (x₁ | y₁)) (_ | (x₂ | y₂))
        · simp [M, W, oddWedgeEquiv]
        · simp only [M, W, oddWedgeEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
            SimpleGraph.distanceMatrix_apply, hCp.dist_wedgeGraph_inl_inl hCh, Sum.elim_inl]
          exact dist_oddCycle_zero k x₂
        · simp only [M, W, oddWedgeEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
            SimpleGraph.distanceMatrix_apply, hCp.dist_wedgeGraph_inl_inr hCh, Sum.elim_inr,
            SimpleGraph.dist_self, zero_add]
          exact dist_oddCycle_zero h y₂
        · simp only [M, W, oddWedgeEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
            SimpleGraph.distanceMatrix_apply, hCp.dist_wedgeGraph_inl_inl hCh, Sum.elim_inl]
          rw [SimpleGraph.dist_comm]; exact dist_oddCycle_zero k x₁
        · rfl
        · rfl
        · simp only [M, W, oddWedgeEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
            SimpleGraph.distanceMatrix_apply, hCp.dist_wedgeGraph_inr_inl hCh, Sum.elim_inr,
            SimpleGraph.dist_self, zero_add]
          exact dist_oddCycle_zero h y₁
        · rfl
        · rfl
      have hPt : Pᵀ = Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) (Matrix.of fun _ _ ↦ -1) 0 1 := by
        ext (_ | _) (_ | _) <;> simp [P, eq_comm, Matrix.one_apply]
      dsimp only [P]
      rw [hM_blocks, hPt, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.one_mul, zero_add]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.mul_one, add_zero]
      congr 1
      · ext _ z; simp
      · ext z _; simp
      · ext (x₁ | y₁) (x₂ | y₂)
        · simp only [W, oddWedgeEquiv, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.mul_apply,
            Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply, Matrix.zero_apply,
            Matrix.fromBlocks_apply₁₁, hCp.dist_wedgeGraph_inl_inl hCh, Sum.elim_inl,
            matDp_rat_eq_sub]
          ring
        · simp only [W, oddWedgeEquiv, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.mul_apply,
            Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, hCp.dist_wedgeGraph_inl_inr hCh, Sum.elim_inl, Sum.elim_inr,
            Nat.cast_add]
          rw [SimpleGraph.dist_comm (u := oddCycleNonRootFin k x₁), dist_oddCycle_zero k x₁,
            dist_oddCycle_zero h y₂]
          ring
        · simp only [W, oddWedgeEquiv, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.mul_apply,
            Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, hCp.dist_wedgeGraph_inr_inl hCh, Sum.elim_inl, Sum.elim_inr,
            Nat.cast_add]
          rw [SimpleGraph.dist_comm (u := oddCycleNonRootFin k x₂), dist_oddCycle_zero k x₂,
            dist_oddCycle_zero h y₁]
          ring
        · simp only [W, oddWedgeEquiv, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.mul_apply,
            Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply, Matrix.zero_apply,
            Matrix.fromBlocks_apply₂₂, hCp.dist_wedgeGraph_inr_inr hCh, Sum.elim_inr,
            matDp_rat_eq_sub]
          ring
    change M.det = _
    rw [show M.det = (P * M * Pᵀ).det by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP, one_mul, mul_one],
      hPM, det_oddWedge_dp_rat]
  rw [det_inftyDistanceMatrix_eq_wedge_attachPendantPaths (2 * k + 1) (2 * h + 1) 0
      (by omega) (by omega) R,
    (SimpleGraph.attachPendantPathsZeroZeroIso W (.inl ⟨0, by omega⟩)).det_distanceMatrix_eq R,
    det_distanceMatrix_cast_int W
      ((k : ℤ) * (k + 1) * (2 * h + 1) + (h : ℤ) * (h + 1) * (2 * k + 1))
      (by rw [hW_rat]; push_cast; ring) R]
  push_cast; ring

/-- Closed-form determinant of `G(2k + 1, 2h + 1; 1)` over any commutative ring `R`:
`det D_1 = -(2(k(k + 1)(2h + 1) + h(h + 1)(2k + 1)) + (2k + 1)(2h + 1))`. -/
theorem det_inftyDistanceMatrix_odd_one_commRing (k h : ℕ) (R : Type*) [CommRing R] :
    (inftyDistanceMatrix (2 * k + 1) (2 * h + 1) 1 (by omega) (by omega) R).det =
      -(2 * ((k : R) * (k + 1) * (2 * h + 1) + (h : R) * (h + 1) * (2 * k + 1)) +
        (2 * k + 1) * (2 * h + 1)) := by
  have hCp : (SimpleGraph.cycleGraph (2 * k + 1)).Connected := connected_cycleGraph_pos (by omega)
  have hCh : (SimpleGraph.cycleGraph (2 * h + 1)).Connected := connected_cycleGraph_pos (by omega)
  let W := (SimpleGraph.cycleGraph (2 * k + 1)).wedgeGraph (SimpleGraph.cycleGraph (2 * h + 1))
    ⟨0, by omega⟩ ⟨0, by omega⟩
  have hW : W.Connected := hCp.wedgeGraph hCh ⟨0, by omega⟩ ⟨0, by omega⟩
  have hW1_rat : ((W.attachPendantPaths (.inl ⟨0, by omega⟩) 1 0).distanceMatrix ℚ).det =
      -(2 * ((k : ℚ) * (k + 1) * (2 * h + 1) + (h : ℚ) * (h + 1) * (2 * k + 1)) +
        (2 * k + 1) * (2 * h + 1)) := by
    rw [SimpleGraph.det_distanceMatrix_attachPendantPaths_one_eq hW (.inl ⟨0, by omega⟩) ℚ]
    let e₁ : Unit ⊕ (Unit ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h))) ≃
        Unit ⊕ (Fin (2 * k + 1) ⊕ {w : Fin (2 * h + 1) // w ≠ ⟨0, by omega⟩}) :=
      Equiv.sumCongr (Equiv.refl Unit) (oddWedgeEquiv k h)
    let e₀ : Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)) ≃
        Unit ⊕ (Unit ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h))) :=
      { toFun
        | .inl ⟨0, _⟩ => .inr (.inl ())
        | .inl ⟨_ + 1, _⟩ => .inl ()
        | .inr z => .inr (.inr z)
        invFun
        | .inl () => .inl 1
        | .inr (.inl ()) => .inl 0
        | .inr (.inr z) => .inr z
        left_inv := by
          rintro (i | z)
          · fin_cases i <;> rfl
          · rfl
        right_inv := by rintro (_ | _ | z) <;> rfl }
    rw [← Matrix.det_reindex_self e₁.symm]
    have hreind₁ :
        (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℚ))
          (Matrix.of fun (_ : Unit) _ ↦ 1) (Matrix.of fun _ (_ : Unit) ↦ 1)
          (W.distanceMatrix ℚ)).reindex e₁.symm e₁.symm =
        Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℚ))
          (Matrix.of fun (_ : Unit) _ ↦ 1) (Matrix.of fun _ (_ : Unit) ↦ 1)
          (Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
            (Matrix.of fun _ x ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
            (Matrix.of fun x _ ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
            (Matrix.of fun z₁ z₂ ↦
              (W.dist (oddWedgeEquiv k h (.inr z₁)) (oddWedgeEquiv k h (.inr z₂)) : ℚ))) := by
      have hW_blocks :
          (W.distanceMatrix ℚ).reindex (oddWedgeEquiv k h).symm (oddWedgeEquiv k h).symm =
          Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
            (Matrix.of fun _ x ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
            (Matrix.of fun x _ ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
            (Matrix.of fun z₁ z₂ ↦
              (W.dist (oddWedgeEquiv k h (.inr z₁)) (oddWedgeEquiv k h (.inr z₂)) : ℚ)) := by
        ext (a₁ | (x₁ | y₁)) (a₂ | (x₂ | y₂))
        · have : a₁ = () := rfl
          have : a₂ = () := rfl
          subst a₁ a₂
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, SimpleGraph.distanceMatrix_apply]
          erw [SimpleGraph.dist_self]
          rfl
        · simp only [W, oddWedgeEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
            SimpleGraph.distanceMatrix_apply, hCp.dist_wedgeGraph_inl_inl hCh, Sum.elim_inl]
          exact dist_oddCycle_zero k x₂
        · simp only [W, oddWedgeEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
            SimpleGraph.distanceMatrix_apply, hCp.dist_wedgeGraph_inl_inr hCh, Sum.elim_inr,
            SimpleGraph.dist_self, zero_add]
          exact dist_oddCycle_zero h y₂
        · simp only [W, oddWedgeEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
            SimpleGraph.distanceMatrix_apply, hCp.dist_wedgeGraph_inl_inl hCh, Sum.elim_inl]
          rw [SimpleGraph.dist_comm]; exact dist_oddCycle_zero k x₁
        · rfl
        · rfl
        · simp only [W, oddWedgeEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
            SimpleGraph.distanceMatrix_apply, hCp.dist_wedgeGraph_inr_inl hCh, Sum.elim_inr,
            SimpleGraph.dist_self, zero_add]
          exact dist_oddCycle_zero h y₁
        · rfl
        · rfl
      rw [← hW_blocks]
      ext (_ | _) (_ | _) <;> rfl
    rw [hreind₁, ← Matrix.det_reindex_self e₀.symm]
    let M := (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℚ))
      (Matrix.of fun (_ : Unit) _ ↦ 1) (Matrix.of fun _ (_ : Unit) ↦ 1)
      (Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
        (Matrix.of fun _ x ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
        (Matrix.of fun x _ ↦ Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x)
        (Matrix.of fun z₁ z₂ ↦
          (W.dist (oddWedgeEquiv k h (.inr z₁)) (oddWedgeEquiv k h (.inr z₂)) : ℚ)))).reindex
      e₀.symm e₀.symm
    let K : Matrix ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)) (Fin 2) ℚ :=
      Matrix.of fun _ i ↦ if i = 0 then -1 else 0
    let P : Matrix (Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h)))
        (Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin h ⊕ Fin h))) ℚ := Matrix.fromBlocks 1 0 K 1
    have hP : P.det = 1 := by dsimp only [P]; simp
    have hPM : P * M * Pᵀ = Matrix.fromBlocks
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (0 : ℚ) else -2) else 1)
        (Matrix.of fun i x ↦
          if i = 0 then Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x else 0)
        (Matrix.of fun x j ↦
          if j = 0 then Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) x else 0)
        (Matrix.fromBlocks (matDp ℚ k) 0 0 (matDp ℚ h)) := by
      have hM_eq : M = Matrix.fromBlocks
          (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (0 : ℚ) else -2) else 1)
          (Matrix.of fun i z ↦
            if i = 0 then Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) z else 1)
          (Matrix.of fun z j ↦
            if j = 0 then Sum.elim (oddCycleDistVec k) (oddCycleDistVec h) z else 1)
          (Matrix.of fun z₁ z₂ ↦
            (W.dist (oddWedgeEquiv k h (.inr z₁)) (oddWedgeEquiv k h (.inr z₂)) : ℚ)) := by
        ext (i₁ | z₁) (i₂ | z₂)
        · fin_cases i₁ <;> fin_cases i₂ <;> rfl
        · fin_cases i₁ <;> rfl
        · fin_cases i₂ <;> rfl
        · rfl
      have hPt : Pᵀ = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) Kᵀ 0 1 := by
        ext (i | _) (j | _) <;> simp [P, eq_comm, Matrix.one_apply]
      dsimp only [P]
      rw [hM_eq, hPt, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.one_mul]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.mul_one, add_zero]
      congr 1
      · ext i z; fin_cases i <;> simp [Matrix.mul_apply, K]
      · ext z j; fin_cases j <;> simp [Matrix.mul_apply, K]
      · ext (x₁ | y₁) (x₂ | y₂)
        · simp only [W, oddWedgeEquiv, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.mul_apply,
            Fin.sum_univ_two, K, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte,
            zero_ne_one, one_ne_zero, zero_mul, add_zero, Matrix.fromBlocks_apply₁₁,
            hCp.dist_wedgeGraph_inl_inl hCh, Sum.elim_inl, matDp_rat_eq_sub]
          ring
        · simp only [W, oddWedgeEquiv, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.mul_apply,
            Fin.sum_univ_two, K, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte,
            zero_ne_one, one_ne_zero, zero_mul, add_zero, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, hCp.dist_wedgeGraph_inl_inr hCh, Sum.elim_inl, Sum.elim_inr,
            Nat.cast_add]
          rw [SimpleGraph.dist_comm (u := oddCycleNonRootFin k x₁), dist_oddCycle_zero k x₁,
            dist_oddCycle_zero h y₂]
          ring
        · simp only [W, oddWedgeEquiv, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.mul_apply,
            Fin.sum_univ_two, K, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte,
            zero_ne_one, one_ne_zero, zero_mul, add_zero, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, hCp.dist_wedgeGraph_inr_inl hCh, Sum.elim_inl, Sum.elim_inr,
            Nat.cast_add]
          rw [SimpleGraph.dist_comm (u := oddCycleNonRootFin k x₂), dist_oddCycle_zero k x₂,
            dist_oddCycle_zero h y₁]
          ring
        · simp only [W, oddWedgeEquiv, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.mul_apply,
            Fin.sum_univ_two, K, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte,
            zero_ne_one, one_ne_zero, zero_mul, add_zero, Matrix.fromBlocks_apply₂₂,
            hCp.dist_wedgeGraph_inr_inr hCh, Sum.elim_inr, matDp_rat_eq_sub]
          ring
    change M.det = _
    rw [show M.det = (P * M * Pᵀ).det by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP, one_mul, mul_one],
      hPM, det_oddWedge_pendant_dp_rat]
  rw [det_inftyDistanceMatrix_eq_wedge_attachPendantPaths (2 * k + 1) (2 * h + 1) 1
      (by omega) (by omega) R,
    det_distanceMatrix_cast_int (W.attachPendantPaths (.inl ⟨0, by omega⟩) 1 0)
      (-(2 * ((k : ℤ) * (k + 1) * (2 * h + 1) + (h : ℤ) * (h + 1) * (2 * k + 1)) +
        (2 * k + 1) * (2 * h + 1)))
      (by rw [hW1_rat]; push_cast; ring) R]
  push_cast; ring

/-- Base-case determinants `det D_0 = (pq - 1)(p + q) / 4` and
`det D_1 = -(1/2)(p + q)(pq - 1) - pq` for `G(p, q; 0)` and `G(p, q; 1)` when `p` and `q` are odd,
over any field `K` of characteristic different from `2`. -/
theorem det_inftyDistanceMatrix_zero_one_of_odd {p q : ℕ} (hp_odd : Odd p) (hq_odd : Odd q)
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (inftyDistanceMatrix p q 0 (by obtain ⟨k, rfl⟩ := hp_odd; omega)
        (by obtain ⟨h, rfl⟩ := hq_odd; omega) K).det =
      (((p : K) * q - 1) * (p + q)) / 4 ∧
    (inftyDistanceMatrix p q 1 (by obtain ⟨k, rfl⟩ := hp_odd; omega)
        (by obtain ⟨h, rfl⟩ := hq_odd; omega) K).det =
      -(1 / 2 : K) * ((p : K) + q) * ((p : K) * q - 1) - (p : K) * q := by
  obtain ⟨k, rfl⟩ := hp_odd
  obtain ⟨h, rfl⟩ := hq_odd
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  refine ⟨?_, ?_⟩
  · rw [det_inftyDistanceMatrix_odd_zero_commRing k h K]
    push_cast; field_simp [h4]; ring
  · rw [det_inftyDistanceMatrix_odd_one_commRing k h K]
    push_cast; field_simp [h2]; ring

/-- Base-case determinants `det D_0` and `det D_1` for `G(p, q; 0)` and `G(p, q; 1)` when `p` and
`q` are odd, over any characteristic-zero field `K`. -/
theorem det_inftyDistanceMatrix_zero_one_of_odd_charZero {p q : ℕ} (hp_odd : Odd p)
    (hq_odd : Odd q) (K : Type*) [Field K] [CharZero K] :
    (inftyDistanceMatrix p q 0 (by obtain ⟨k, rfl⟩ := hp_odd; omega)
        (by obtain ⟨h, rfl⟩ := hq_odd; omega) K).det =
      (((p : K) * q - 1) * (p + q)) / 4 ∧
    (inftyDistanceMatrix p q 1 (by obtain ⟨k, rfl⟩ := hp_odd; omega)
        (by obtain ⟨h, rfl⟩ := hq_odd; omega) K).det =
      -(1 / 2 : K) * ((p : K) + q) * ((p : K) * q - 1) - (p : K) * q :=
  det_inftyDistanceMatrix_zero_one_of_odd hp_odd hq_odd two_ne_zero

end OddCycleBaseDeterminants

end Papers.arxiv_1308_2281
