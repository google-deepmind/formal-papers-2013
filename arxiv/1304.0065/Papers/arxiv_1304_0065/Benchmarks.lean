module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masakazu Muramatsu, Hayato Waki, and Levent
   Tunçel, "A Perturbed Sums of Squares Theorem for Polynomial Optimization and its Applications",
   arXiv:1304.0065 (v2), https://arxiv.org/abs/1304.0065v2, DOI: 10.1080/10556788.2015.1052969.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_1304_0065.AdaptiveSOS

import PaperLib.Optimization.SumOfSquares.SOSConvex
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Analytic Benchmark Polynomial Optimization Problems and Equality Reformulations

Analytic benchmark polynomial optimization problems (POPs) and equality-constraint reformulations
under standard Lean axioms for Muramatsu, Waki, and Tunçel, *A Perturbed Sums of Squares Theorem
for Polynomial Optimization and its Applications* (`arXiv:1304.0065v2`):

1. **Prestel–Delzell non-Archimedean POP**: `prestelDelzellObj`, `prestelDelzellConstr`,
   compactness of the feasible set, exact characterization of global minimizers `(1 / 2, 1)` and
   `(1, 1 / 2)`, optimal value `-3 / 2`, non-Archimedeanness of the generated quadratic module, and
   emptiness of all Lasserre and Adaptive SOS feasible sets
   (`not_isArchimedeanQuadraticModule_prestelDelzell`,
   `lasserreSOSFeasibleSet_prestelDelzell_eq_empty`,
   `adaptiveSOSFeasibleSet_prestelDelzell_eq_empty`).
2. **GLOBALLIB `st_e08` benchmark POP**: `stE08Obj`, `stE08Constr`, exact global minimizer
   `stE08Minimizer = ![(√6 - √2) / 8, (√6 + √2) / 8]` (`isPOPMinimizer_stE08`), and exact optimal
   value `(3 * √6 - √2) / 8` (`popOptVal_stE08`).
3. **Matrix copositivity detection and BoxQP**: `IsCopositive`, `copositiveObj`, `copositiveConstr`,
   equivalence between copositivity and nonnegativity of the simplex POP optimal value
   (`isCopositive_iff_popOptVal_nonneg`), and global minimizer existence for box-constrained
   quadratic programs (`boxQPConstr`, `feasibleSet_boxQPConstr`, `exists_isPOPMinimizer_boxQP`).
4. **Equality-constrained POP reformulation**: `eqFeasibleSet` and exact feasible-set equivalence
   with negated-square polynomial inequality constraints (`feasibleSet_neg_sq_eq_eqFeasibleSet`).

## Main declarations

- `Papers.arxiv_1304_0065.prestelDelzellObj`, `prestelDelzellConstr`,
  `isCompact_feasibleSet_prestelDelzell`, `isPOPMinimizer_prestelDelzell_iff`,
  `popOptVal_prestelDelzell`, `not_isArchimedeanQuadraticModule_prestelDelzell`,
  `lasserreSOSFeasibleSet_prestelDelzell_eq_empty`,
  `adaptiveSOSFeasibleSet_prestelDelzell_eq_empty`.
- `Papers.arxiv_1304_0065.stE08Obj`, `stE08Constr`, `stE08Minimizer`, `isPOPMinimizer_stE08`,
  `popOptVal_stE08`.
- `Papers.arxiv_1304_0065.IsCopositive`, `copositiveObj`, `copositiveConstr`,
  `isCopositive_iff_popOptVal_nonneg`, `boxQPConstr`, `feasibleSet_boxQPConstr`,
  `exists_isPOPMinimizer_boxQP`.
- `Papers.arxiv_1304_0065.eqFeasibleSet`, `feasibleSet_neg_sq_eq_eqFeasibleSet`.

## Source correspondence

Corresponds to `{newSec3.tex,newSec5.tex}`:
- `newSec3.tex`:
  `prestelDelzellObj`, `prestelDelzellConstr`, `isCompact_feasibleSet_prestelDelzell`,
  `isPOPMinimizer_prestelDelzell_iff`, `popOptVal_prestelDelzell`,
  `not_isArchimedeanQuadraticModule_prestelDelzell`,
  `lasserreSOSFeasibleSet_prestelDelzell_eq_empty`,
  `adaptiveSOSFeasibleSet_prestelDelzell_eq_empty`, `stE08Obj`, `stE08Constr`, `stE08Minimizer`,
  `isPOPMinimizer_stE08`, `popOptVal_stE08`, `IsCopositive`, `copositiveObj`, `copositiveConstr`,
  `isCopositive_iff_popOptVal_nonneg`, `boxQPConstr`, `feasibleSet_boxQPConstr`,
  `exists_isPOPMinimizer_boxQP`.
- `newSec5.tex`: `eqFeasibleSet`, `feasibleSet_neg_sq_eq_eqFeasibleSet`
  (all in `Papers.arxiv_1304_0065`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1304_0065

open MvPolynomial Optimization.SumOfSquares Set
open scoped Matrix

private lemma totalDegree_neg_eq {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by
    ext α
    have hneg := (lcoeff ℝ α).map_neg p
    rw [lcoeff_apply, lcoeff_apply] at hneg
    rw [mem_support_iff, mem_support_iff, hneg, neg_ne_zero]
  simp only [MvPolynomial.totalDegree, hsupp]

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]; exact (totalDegree_add p (-q)).trans (by rw [totalDegree_neg_eq])

private lemma totalDegree_finset_sum_le {σ κ : Type*} (s : Finset κ)
    (g : κ → MvPolynomial σ ℝ) {d : ℕ} (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans <|
      max_le (hg a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-! ### 1. Prestel–Delzell non-Archimedean POP -/

section PrestelDelzell

/-- Objective polynomial `-X 0 - X 1` of the bivariate Prestel–Delzell non-Archimedean POP
(Eq. (16), `newSec3.tex:57-67`). -/
@[expose]
noncomputable def prestelDelzellObj : MvPolynomial (Fin 2) ℝ := -X 0 - X 1

theorem prestelDelzellObj_def : prestelDelzellObj = (-X 0 - X 1 : MvPolynomial (Fin 2) ℝ) := rfl

/-- Constraint family `![X 0 - C (1 / 2), X 1 - C (1 / 2), C (1 / 2) - X 0 * X 1]` of the bivariate
Prestel–Delzell POP (Eq. (16), `newSec3.tex:57-67`). -/
@[expose]
noncomputable def prestelDelzellConstr : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 - C (1 / 2), X 1 - C (1 / 2), C (1 / 2) - X 0 * X 1]

theorem prestelDelzellConstr_def :
    prestelDelzellConstr = ![(X 0 : MvPolynomial (Fin 2) ℝ) - C (1 / 2),
      X 1 - C (1 / 2), C (1 / 2) - X 0 * X 1] := rfl

private lemma mem_feasibleSet_prestelDelzell_iff {x : Fin 2 → ℝ} :
    x ∈ feasibleSet prestelDelzellConstr ↔ 1 / 2 ≤ x 0 ∧ 1 / 2 ≤ x 1 ∧ x 0 * x 1 ≤ 1 / 2 := by
  rw [mem_feasibleSet_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ j ↦ ?_⟩
  · have h0 := h 0; simp [prestelDelzellConstr_def] at h0; linarith
  · have h1 := h 1; simp [prestelDelzellConstr_def] at h1; linarith
  · have h2 := h 2; simp [prestelDelzellConstr_def] at h2; linarith
  · fin_cases j <;> simp [prestelDelzellConstr_def] <;> linarith

/-- The feasible set of the Prestel–Delzell POP is compact in `Fin 2 → ℝ` (contained in
`[1 / 2, 1]^2`), even though its associated quadratic module is non-Archimedean. -/
theorem isCompact_feasibleSet_prestelDelzell : IsCompact (feasibleSet prestelDelzellConstr) := by
  refine (isCompact_boxSet (Fin 2) 1).of_isClosed_subset
    (isClosed_feasibleSet prestelDelzellConstr) fun x hx ↦ ?_
  obtain ⟨hx0, hx1, hxy⟩ := mem_feasibleSet_prestelDelzell_iff.mp hx
  rw [mem_boxSet_iff, Fin.forall_fin_two]
  exact ⟨⟨by linarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩

private lemma prestelDelzell_eval_ge {x : Fin 2 → ℝ} (hx : x ∈ feasibleSet prestelDelzellConstr) :
    -3 / 2 ≤ eval x prestelDelzellObj := by
  obtain ⟨hx0, hx1, hxy⟩ := mem_feasibleSet_prestelDelzell_iff.mp hx
  rw [prestelDelzellObj_def, map_sub, map_neg, eval_X, eval_X]
  have hid : (1 / 2) * (3 / 2 - (x 0 + x 1)) =
      (1 / 2 - x 0 * x 1) + (x 0 - 1 / 2) * (x 1 - 1 / 2) := by ring
  have hprod : 0 ≤ (x 0 - 1 / 2) * (x 1 - 1 / 2) := by nlinarith
  linarith

/-- The point `(1 / 2, 1)` is a global POP minimizer of the Prestel–Delzell POP. -/
theorem isPOPMinimizer_prestelDelzell_left :
    IsPOPMinimizer prestelDelzellObj prestelDelzellConstr ![1 / 2, 1] := by
  refine isPOPMinimizer_iff.mpr
    ⟨by rw [mem_feasibleSet_prestelDelzell_iff]; norm_num, fun x hx ↦ ?_⟩
  have hl : eval ![(1 / 2 : ℝ), 1] prestelDelzellObj = -3 / 2 := by
    rw [prestelDelzellObj_def]; norm_num
  linarith [prestelDelzell_eval_ge hx]

/-- The point `(1, 1 / 2)` is a global POP minimizer of the Prestel–Delzell POP. -/
theorem isPOPMinimizer_prestelDelzell_right :
    IsPOPMinimizer prestelDelzellObj prestelDelzellConstr ![1, 1 / 2] := by
  refine isPOPMinimizer_iff.mpr
    ⟨by rw [mem_feasibleSet_prestelDelzell_iff]; norm_num, fun x hx ↦ ?_⟩
  have hr : eval ![(1 : ℝ), 1 / 2] prestelDelzellObj = -3 / 2 := by
    rw [prestelDelzellObj_def]; norm_num
  linarith [prestelDelzell_eval_ge hx]

/-- Complete characterization of the global minimizers of the Prestel–Delzell POP (Eq. (16),
`newSec3.tex:57-67`): a point `x : Fin 2 → ℝ` is a global POP minimizer if and only if `x = ![1 / 2,
1]` or `x = ![1, 1 / 2]`. -/
theorem isPOPMinimizer_prestelDelzell_iff {x : Fin 2 → ℝ} :
    IsPOPMinimizer prestelDelzellObj prestelDelzellConstr x ↔
      x = ![1 / 2, 1] ∨ x = ![1, 1 / 2] := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (· ▸ isPOPMinimizer_prestelDelzell_left)
    (· ▸ isPOPMinimizer_prestelDelzell_right)⟩
  obtain ⟨hx0, hx1, hxy⟩ := mem_feasibleSet_prestelDelzell_iff.mp hx.mem_feasibleSet
  have hl : eval ![(1 / 2 : ℝ), 1] prestelDelzellObj = -3 / 2 := by
    rw [prestelDelzellObj_def]; norm_num
  have heq_obj : eval x prestelDelzellObj = -3 / 2 :=
    le_antisymm (hl ▸ hx.eval_le isPOPMinimizer_prestelDelzell_left.mem_feasibleSet)
      (prestelDelzell_eval_ge hx.mem_feasibleSet)
  rw [prestelDelzellObj_def, map_sub, map_neg, eval_X, eval_X] at heq_obj
  have hprod_nn : 0 ≤ (x 0 - 1 / 2) * (x 1 - 1 / 2) := by nlinarith
  have hprod_eq : x 0 * x 1 = 1 / 2 := by linarith
  rcases mul_eq_zero.mp (by linarith : (x 0 - 1 / 2) * (x 1 - 1 / 2) = 0) with h0 | h1
  · left; ext i; fin_cases i <;> simp <;> nlinarith
  · right; ext i; fin_cases i <;> simp <;> nlinarith

/-- Exact optimal value `-3 / 2` of the Prestel–Delzell POP (Eq. (16), `newSec3.tex:57-67`). -/
theorem popOptVal_prestelDelzell : popOptVal prestelDelzellObj prestelDelzellConstr = -3 / 2 := by
  rw [isPOPMinimizer_prestelDelzell_left.popOptVal_eq, prestelDelzellObj_def]; norm_num

private lemma homogeneousComponent_C_of_pos {σ : Type*} {n : ℕ} (hn : 0 < n) (c : ℝ) :
    homogeneousComponent n (C c : MvPolynomial σ ℝ) = 0 :=
  homogeneousComponent_eq_zero n (C c) ((totalDegree_C c).trans_lt hn)

private lemma homogeneousComponent_of_isHomogeneous {σ : Type*} {n : ℕ} {p : MvPolynomial σ ℝ}
    (hp : MvPolynomial.IsHomogeneous p n) : homogeneousComponent n p = p := by
  ext d; rw [coeff_homogeneousComponent]
  by_cases hc : p.coeff d = 0
  · simp [hc]
  · have hd : d.degree = n := by
      change (d.sum fun _ e ↦ e) = n; simpa [Finsupp.weight_apply] using hp hc
    simp [hd]

private lemma homogeneousComponent_mul_of_totalDegree_le {σ : Type*} {a b : ℕ}
    {p q : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    homogeneousComponent (a + b) (p * q) = homogeneousComponent a p * homogeneousComponent b q := by
  classical
  ext d; rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases hd : d.degree = a + b
  · simp only [hd, ↓reduceIte]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdeg_sum : x.1.degree + x.2.degree = a + b := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hd]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = a
    · simp [h1, show x.2.degree = b by omega]
    · by_cases h1lt : a < x.1.degree
      · simp [h1, coeff_eq_zero_of_totalDegree_lt (hp.trans_lt h1lt)]
      · have h2lt : b < x.2.degree := by omega
        simp [h1, ne_of_gt h2lt, coeff_eq_zero_of_totalDegree_lt (hq.trans_lt h2lt)]
  · simp only [hd, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = a
    · simp [show x.2.degree ≠ b from fun h2 ↦ hd (by
        rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2])]
    · simp [h1]

private lemma homogeneousComponent_totalDegree_ne_zero {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  have hsupp : p.support.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at hemp; exact hp hemp
  obtain ⟨s, hs, hsdeg⟩ := Finset.exists_mem_eq_sup p.support hsupp Finsupp.degree
  intro hz
  have hc : (homogeneousComponent p.totalDegree p).coeff s ≠ 0 := by
    rw [coeff_homogeneousComponent]; simp only [show s.degree = p.totalDegree from hsdeg.symm,
      ↓reduceIte]; exact MvPolynomial.mem_support_iff.mp hs
  exact hc (by simp [hz])

private lemma isSumSq_homogeneousComponent_two_mul {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : IsSumSq p) {m : ℕ} (hm : p.totalDegree ≤ 2 * m) :
    IsSumSq (homogeneousComponent (2 * m) p) := by
  obtain ⟨k, h, hdeg, rfl⟩ := isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hp hm
  rw [map_sum, show ∑ x : Fin k, homogeneousComponent (2 * m) (h x ^ 2) =
      ∑ j : Fin k, homogeneousComponent m (h j) ^ 2 from Finset.sum_congr rfl fun j _ ↦ by
    simpa only [sq, two_mul] using homogeneousComponent_mul_of_totalDegree_le (hdeg j) (hdeg j)]
  exact IsSumSq.sum_sq Finset.univ fun j ↦ homogeneousComponent m (h j)

private lemma even_totalDegree_of_isSumSq {σ : Type*} {p : MvPolynomial σ ℝ} (hp : IsSumSq p) :
    ∃ d : ℕ, p.totalDegree = 2 * d := by
  rcases Nat.even_or_odd p.totalDegree with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact ⟨d, by omega⟩
  · obtain ⟨k, h, hdeg, hp_eq⟩ := isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hp
      (show p.totalDegree ≤ 2 * (d + 1) by omega)
    have hcomp_sum : ∑ j : Fin k, homogeneousComponent (d + 1) (h j) ^ 2 = 0 := by
      rw [← homogeneousComponent_eq_zero (2 * (d + 1)) p (by omega), hp_eq, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simpa only [sq, two_mul] using
          (homogeneousComponent_mul_of_totalDegree_le (hdeg j) (hdeg j)).symm
    have hhj_zero (j : Fin k) : homogeneousComponent (d + 1) (h j) = 0 :=
      MvPolynomial.funext fun x ↦ by
        have hev := congrArg (eval x) hcomp_sum; simp only [map_sum, map_pow, map_zero] at hev
        exact sq_eq_zero_iff.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hev j (Finset.mem_univ j)
    have hdeg_le_d (j : Fin k) : (h j).totalDegree ≤ d := by
      by_contra hlt
      have heq_d1 : (h j).totalDegree = d + 1 := by have := hdeg j; omega
      exact homogeneousComponent_totalDegree_ne_zero (fun hz ↦ by simp [hz] at heq_d1)
        (heq_d1 ▸ hhj_zero j)
    have hp_le : p.totalDegree ≤ 2 * d := hp_eq ▸ totalDegree_finset_sum_le Finset.univ _
      fun j _ ↦ (totalDegree_pow (h j) 2).trans (Nat.mul_le_mul_left 2 (hdeg_le_d j))
    omega

private lemma homogeneous_eq_zero_of_forall_ray {d : ℕ} {H : MvPolynomial (Fin 2) ℝ}
    (hH : MvPolynomial.IsHomogeneous H d) {s : ℝ} (hs : s ≠ 0)
    (heval : ∀ n : ℕ, eval ![s * ((n : ℝ) + 1), 1] H = 0) : H = 0 := by
  classical
  let P : Polynomial ℝ := aeval ![Polynomial.X, (1 : Polynomial ℝ)] H
  have hP_eval (u : ℝ) : Polynomial.eval u P = eval ![u, 1] H := by
    dsimp [P]; conv_lhs => rw [H.as_sum]
    conv_rhs => rw [H.as_sum]
    rw [map_sum, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, aeval_monomial, eval_monomial, ← Polynomial.C_eq_algebraMap,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]; simp
  have hP_zero : P = 0 := by
    by_contra hP_ne
    let emb : Fin (P.natDegree + 1) ↪ ℝ :=
      ⟨fun k ↦ s * (((k : ℕ) : ℝ) + 1), fun a b hab ↦ Fin.ext <| Nat.cast_injective
        (by dsimp at hab; linarith [mul_left_cancel₀ hs hab] : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ))⟩
    have hroots : Finset.univ.map emb ⊆ P.roots.toFinset := fun u hu ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hu
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
      exact heval k
    have hcard := (Finset.card_le_card hroots).trans (Multiset.toFinset_card_le P.roots) |>.trans
      (Polynomial.card_roots' P)
    rw [Finset.card_map, Finset.card_fin] at hcard; omega
  refine MvPolynomial.ext _ _ fun α ↦ ?_
  have hz0 := (lcoeff ℝ α).map_zero; rw [lcoeff_apply] at hz0; rw [hz0]
  by_cases hα : α ∈ H.support
  · have hdeg_α : α 0 + α 1 = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hH (MvPolynomial.mem_support_iff.mp hα)
    have hP_coeff : P.coeff (α 0) = H.coeff α := by
      dsimp [P]; conv_lhs => rw [H.as_sum]
      rw [map_sum, Polynomial.finsetSum_coeff]
      have hterm (β : Fin 2 →₀ ℕ) :
          (aeval ![Polynomial.X, (1 : Polynomial ℝ)] (monomial β (H.coeff β))).coeff (α 0) =
            if α 0 = β 0 then H.coeff β else 0 := by
        rw [aeval_monomial, ← Polynomial.C_eq_algebraMap,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp_rw [hterm]; rw [Finset.sum_eq_single α]
      · simp
      · intro β hβ hβα
        have hβ_deg : β 0 + β 1 = d := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
            hH (MvPolynomial.mem_support_iff.mp hβ)
        have h0_ne : α 0 ≠ β 0 := fun h0 ↦ hβα <| by
          ext i; fin_cases i; · exact h0.symm
          · dsimp; omega
        simp [h0_ne]
      · intro habs; exact absurd hα habs
    rw [← hP_coeff, hP_zero, Polynomial.coeff_zero]
  · exact MvPolynomial.notMem_support_iff.mp hα

private lemma mem_prestelDelzell_qm_decomp {g : MvPolynomial (Fin 2) ℝ}
    (hg : g ∈ AddSubmonoid.quadraticModuleClosure (Set.range prestelDelzellConstr)) :
    ∃ σ₀ σ₁ σ₂ σ₃ : MvPolynomial (Fin 2) ℝ,
      IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧ IsSumSq σ₃ ∧
        g = σ₀ + σ₁ * (X 0 - C (1 / 2)) + σ₂ * (X 1 - C (1 / 2)) +
          σ₃ * (C (1 / 2) - X 0 * X 1) := by
  let f₀ : MvPolynomial (Fin 2) ℝ := X 0 - C (1 / 2)
  let f₁ : MvPolynomial (Fin 2) ℝ := X 1 - C (1 / 2)
  let f₂ : MvPolynomial (Fin 2) ℝ := C (1 / 2) - X 0 * X 1
  let U : AddSubmonoid (MvPolynomial (Fin 2) ℝ) :=
    { carrier := {p | ∃ σ₀ σ₁ σ₂ σ₃ : MvPolynomial (Fin 2) ℝ,
        IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧ IsSumSq σ₃ ∧
          p = σ₀ + σ₁ * f₀ + σ₂ * f₁ + σ₃ * f₂}
      zero_mem' := ⟨0, 0, 0, 0, IsSumSq.zero, IsSumSq.zero, IsSumSq.zero, IsSumSq.zero, by simp⟩
      add_mem' := fun ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hp⟩
          ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃, hq⟩ ↦
        ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, ha₀.add hb₀, ha₁.add hb₁, ha₂.add hb₂,
          ha₃.add hb₃, by rw [hp, hq]; ring⟩ }
  have hU_qm : U.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨⟨1, 0, 0, 0, IsSumSq.one, IsSumSq.zero, IsSumSq.zero, IsSumSq.zero, by simp⟩,
      fun a _ ⟨s₀, s₁, s₂, s₃, hs₀, hs₁, hs₂, hs₃, hp_eq⟩ ↦
        have ha2 : IsSumSq (a ^ 2) := (IsSquare.sq a).isSumSq
        ⟨a ^ 2 * s₀, a ^ 2 * s₁, a ^ 2 * s₂, a ^ 2 * s₃,
          ha2.mul hs₀, ha2.mul hs₁, ha2.mul hs₂, ha2.mul hs₃, by rw [hp_eq]; ring⟩⟩
  have hrange : Set.range prestelDelzellConstr ⊆ (U : Set (MvPolynomial (Fin 2) ℝ)) := by
    rintro _ ⟨j, rfl⟩; fin_cases j
    · exact ⟨0, 1, 0, 0, IsSumSq.zero, IsSumSq.one, IsSumSq.zero, IsSumSq.zero, by
        simp [prestelDelzellConstr_def, f₀]⟩
    · exact ⟨0, 0, 1, 0, IsSumSq.zero, IsSumSq.zero, IsSumSq.one, IsSumSq.zero, by
        simp [prestelDelzellConstr_def, f₁]⟩
    · exact ⟨0, 0, 0, 1, IsSumSq.zero, IsSumSq.zero, IsSumSq.zero, IsSumSq.one, by
        simp [prestelDelzellConstr_def, f₂]⟩
  exact (AddSubmonoid.quadraticModuleClosure_le_iff hU_qm).mpr hrange hg

private noncomputable def prodDegBound {σ : Type*} (p : MvPolynomial σ ℝ) (k : ℕ) : ℕ :=
  by classical exact if p = 0 then 0 else p.totalDegree + k

private lemma prodDegBound_spec {σ : Type*} (p q : MvPolynomial σ ℝ) {k : ℕ}
    (hq : q.totalDegree ≤ k) :
    ((p = 0 ∧ prodDegBound p k = 0) ∨ (p ≠ 0 ∧ prodDegBound p k = p.totalDegree + k)) ∧
      (p * q).totalDegree ≤ prodDegBound p k := by
  classical
  by_cases hp : p = 0
  · have hb : prodDegBound p k = 0 := by simp [prodDegBound, hp]
    exact ⟨Or.inl ⟨hp, hb⟩, by simp [hp]⟩
  · have hb : prodDegBound p k = p.totalDegree + k := by simp [prodDegBound, hp]
    exact ⟨Or.inr ⟨hp, hb⟩, hb ▸ (totalDegree_mul p q).trans (Nat.add_le_add_left hq _)⟩

private lemma eq_zero_of_isSumSq_ray_le_zero {a b : ℕ} {A B : MvPolynomial (Fin 2) ℝ}
    (hA_hom : MvPolynomial.IsHomogeneous A a) (hB_hom : MvPolynomial.IsHomogeneous B b)
    (hA_sos : IsSumSq A) (hB_sos : IsSumSq B) {s : ℝ} (hs : s ≠ 0)
    (hle : ∀ n : ℕ, eval ![s * ((n : ℝ) + 1), 1] A +
      ((n : ℝ) + 1) * eval ![s * ((n : ℝ) + 1), 1] B ≤ 0) : A = 0 ∧ B = 0 := by
  have hzero (n : ℕ) :
      eval ![s * ((n : ℝ) + 1), 1] A = 0 ∧ eval ![s * ((n : ℝ) + 1), 1] B = 0 := by
    have ha := MvPolynomial.isSumSq_eval_nonneg hA_sos ![s * ((n : ℝ) + 1), 1]
    have hb := MvPolynomial.isSumSq_eval_nonneg hB_sos ![s * ((n : ℝ) + 1), 1]
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have h := hle n
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨homogeneous_eq_zero_of_forall_ray hA_hom hs fun n ↦ (hzero n).1,
    homogeneous_eq_zero_of_forall_ray hB_hom hs fun n ↦ (hzero n).2⟩

private lemma not_mem_quadraticModuleClosure_prestelDelzell (ρ : ℝ) :
    prestelDelzellObj - C ρ ∉
      AddSubmonoid.quadraticModuleClosure (Set.range prestelDelzellConstr) := by
  classical
  intro hmem
  obtain ⟨σ₀, σ₁, σ₂, σ₃, hs₀, hs₁, hs₂, hs₃, heq⟩ := mem_prestelDelzell_qm_decomp hmem
  obtain ⟨d₀, hd₀⟩ := even_totalDegree_of_isSumSq hs₀
  obtain ⟨d₁, hd₁⟩ := even_totalDegree_of_isSumSq hs₁
  obtain ⟨d₂, hd₂⟩ := even_totalDegree_of_isSumSq hs₂
  obtain ⟨d₃, hd₃⟩ := even_totalDegree_of_isSumSq hs₃
  let f₀ : MvPolynomial (Fin 2) ℝ := X 0 - C (1 / 2)
  let f₁ : MvPolynomial (Fin 2) ℝ := X 1 - C (1 / 2)
  let f₂ : MvPolynomial (Fin 2) ℝ := C (1 / 2) - X 0 * X 1
  have hf₀_deg : f₀.totalDegree ≤ 1 := (totalDegree_sub_le _ _).trans (by simp)
  have hf₁_deg : f₁.totalDegree ≤ 1 := (totalDegree_sub_le _ _).trans (by simp)
  have hf₂_deg : f₂.totalDegree ≤ 2 :=
    (totalDegree_sub_le _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  have hf₀_hom : homogeneousComponent 1 f₀ = X 0 := by
    dsimp [f₀]; rw [map_sub, homogeneousComponent_C_of_pos Nat.one_pos, sub_zero]
    exact homogeneousComponent_of_isHomogeneous (isHomogeneous_X ℝ (0 : Fin 2))
  have hf₁_hom : homogeneousComponent 1 f₁ = X 1 := by
    dsimp [f₁]; rw [map_sub, homogeneousComponent_C_of_pos Nat.one_pos, sub_zero]
    exact homogeneousComponent_of_isHomogeneous (isHomogeneous_X ℝ (1 : Fin 2))
  have hf₂_hom : homogeneousComponent 2 f₂ = -(X 0 * X 1) := by
    dsimp [f₂]; rw [map_sub, homogeneousComponent_C_of_pos Nat.two_pos, zero_sub]; congr 1
    exact homogeneousComponent_of_isHomogeneous
      ((isHomogeneous_X ℝ (0 : Fin 2)).mul (isHomogeneous_X ℝ (1 : Fin 2)))
  let g : MvPolynomial (Fin 2) ℝ := prestelDelzellObj - C ρ
  have hg_deg_le : g.totalDegree ≤ 1 := by
    dsimp [g]; rw [prestelDelzellObj_def]
    exact (totalDegree_sub_le _ _).trans (max_le ((totalDegree_sub_le _ _).trans
      (max_le (by rw [totalDegree_neg_eq]; simp) (by simp))) (by simp))
  have hg_deg_ge : 1 ≤ g.totalDegree := by
    have hne : g ≠ C (g.coeff 0) := fun hc ↦ by
      have h1 := congrArg (eval ![1, 0]) hc; have h0 := congrArg (eval ![0, 0]) hc
      simp [g, prestelDelzellObj_def] at h1 h0
    by_contra h0; exact hne (totalDegree_eq_zero_iff_eq_C.mp (by omega))
  let M₀ := prodDegBound σ₀ 0; let M₁ := prodDegBound σ₁ 1
  let M₂ := prodDegBound σ₂ 1; let M₃ := prodDegBound σ₃ 2
  obtain ⟨hM₀_def, hdeg_p₀'⟩ := prodDegBound_spec σ₀ 1 (by simp)
  have hdeg_p₀ : σ₀.totalDegree ≤ M₀ := by simpa using hdeg_p₀'
  obtain ⟨hM₁_def, hdeg_p₁⟩ := prodDegBound_spec σ₁ f₀ hf₀_deg
  obtain ⟨hM₂_def, hdeg_p₂⟩ := prodDegBound_spec σ₂ f₁ hf₁_deg
  obtain ⟨hM₃_def, hdeg_p₃⟩ := prodDegBound_spec σ₃ f₂ hf₂_deg
  let M : ℕ := max (max M₀ M₁) (max M₂ M₃)
  have hM_le_all : M₀ ≤ M ∧ M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hM_choice : M = M₀ ∨ M = M₁ ∨ M = M₂ ∨ M = M₃ := by
    dsimp [M]; rcases max_choice (max M₀ M₁) (max M₂ M₃) with h1 | h2
    · rcases max_choice M₀ M₁ with ha | hb <;> omega
    · rcases max_choice M₂ M₃ with hc | hd <;> omega
  have hg_eq : g = σ₀ + σ₁ * f₀ + σ₂ * f₁ + σ₃ * f₂ := heq
  have hM_ge_one : 1 ≤ M := hg_deg_ge.trans <| by
    rw [hg_eq]
    refine (totalDegree_add _ _).trans (max_le ?_ (hdeg_p₃.trans hM_le_all.2.2.2))
    refine (totalDegree_add _ _).trans (max_le ?_ (hdeg_p₂.trans hM_le_all.2.2.1))
    exact (totalDegree_add _ _).trans
      (max_le (hdeg_p₀.trans hM_le_all.1) (hdeg_p₁.trans hM_le_all.2.1))
  rcases Nat.even_or_odd M with ⟨m, hm_even⟩ | ⟨m, hm_odd⟩
  · have hm_pos : 1 ≤ m := by omega
    have hM₁_lt : M₁ < 2 * m := by rcases hM₁_def with ⟨_, h0⟩ | ⟨_, h0⟩ <;> omega
    have hM₂_lt : M₂ < 2 * m := by rcases hM₂_def with ⟨_, h0⟩ | ⟨_, h0⟩ <;> omega
    have hM₀_le : σ₀.totalDegree ≤ 2 * m := by
      rcases hM₀_def with ⟨h, _⟩ | ⟨_, h0⟩
      · simp [h]
      · omega
    have hσ₃_le : σ₃.totalDegree ≤ 2 * (m - 1) := by
      rcases hM₃_def with ⟨h, _⟩ | ⟨_, h0⟩
      · simp [h]
      · omega
    have hsum_hom : homogeneousComponent (2 * m) σ₀ +
        homogeneousComponent (2 * (m - 1)) σ₃ * (-(X 0 * X 1)) = 0 := by
      have := congrArg (homogeneousComponent (2 * m)) hg_eq
      rw [homogeneousComponent_eq_zero _ _ (by omega : g.totalDegree < 2 * m), map_add, map_add,
        map_add, homogeneousComponent_eq_zero _ _ (hdeg_p₁.trans_lt hM₁_lt),
        homogeneousComponent_eq_zero _ _ (hdeg_p₂.trans_lt hM₂_lt),
        show homogeneousComponent (2 * m) (σ₃ * f₂) =
          homogeneousComponent (2 * (m - 1)) σ₃ * (-(X 0 * X 1)) by
          rw [← (by omega : 2 * (m - 1) + 2 = 2 * m),
            homogeneousComponent_mul_of_totalDegree_le hσ₃_le hf₂_deg, hf₂_hom]] at this
      simpa using this.symm
    obtain ⟨hhom₀_zero, hhom₃_zero⟩ := eq_zero_of_isSumSq_ray_le_zero
      (homogeneousComponent_isHomogeneous _ _) (homogeneousComponent_isHomogeneous _ _)
      (isSumSq_homogeneousComponent_two_mul hs₀ hM₀_le)
      (isSumSq_homogeneousComponent_two_mul hs₃ hσ₃_le) (by norm_num : (-1 : ℝ) ≠ 0) fun n ↦ by
        have hev := congrArg (eval ![-1 * ((n : ℝ) + 1), 1]) hsum_hom
        simp only [map_add, map_mul, map_neg, eval_X, map_zero, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hev
        linarith
    rcases (by omega : M = M₀ ∨ M = M₃) with hM0 | hM3
    · rcases hM₀_def with ⟨_, h0⟩ | ⟨hσ₀_ne, h0⟩
      · omega
      · exact homogeneousComponent_totalDegree_ne_zero hσ₀_ne
          ((by omega : σ₀.totalDegree = 2 * m) ▸ hhom₀_zero)
    · rcases hM₃_def with ⟨_, h0⟩ | ⟨hσ₃_ne, h0⟩
      · omega
      · exact homogeneousComponent_totalDegree_ne_zero hσ₃_ne
          ((by omega : σ₃.totalDegree = 2 * (m - 1)) ▸ hhom₃_zero)
  · have hM₀_lt : M₀ < 2 * m + 1 := by rcases hM₀_def with ⟨_, h0⟩ | ⟨_, h0⟩ <;> omega
    have hM₃_lt : M₃ < 2 * m + 1 := by rcases hM₃_def with ⟨_, h0⟩ | ⟨_, h0⟩ <;> omega
    have hσ₁_le : σ₁.totalDegree ≤ 2 * m := by
      rcases hM₁_def with ⟨h, _⟩ | ⟨_, h0⟩
      · simp [h]
      · omega
    have hσ₂_le : σ₂.totalDegree ≤ 2 * m := by
      rcases hM₂_def with ⟨h, _⟩ | ⟨_, h0⟩
      · simp [h]
      · omega
    have hsum_hom : homogeneousComponent (2 * m + 1) g =
        homogeneousComponent (2 * m) σ₁ * X 0 + homogeneousComponent (2 * m) σ₂ * X 1 := by
      have := congrArg (homogeneousComponent (2 * m + 1)) hg_eq
      rw [map_add, map_add, map_add,
        homogeneousComponent_eq_zero _ _ (hdeg_p₀.trans_lt hM₀_lt),
        homogeneousComponent_eq_zero _ _ (hdeg_p₃.trans_lt hM₃_lt),
        homogeneousComponent_mul_of_totalDegree_le hσ₁_le hf₀_deg, hf₀_hom,
        homogeneousComponent_mul_of_totalDegree_le hσ₂_le hf₁_deg, hf₁_hom] at this
      simpa using this
    obtain ⟨hhom₂_zero, hhom₁_zero⟩ := eq_zero_of_isSumSq_ray_le_zero
      (homogeneousComponent_isHomogeneous _ _) (homogeneousComponent_isHomogeneous _ _)
      (isSumSq_homogeneousComponent_two_mul hs₂ hσ₂_le)
      (isSumSq_homogeneousComponent_two_mul hs₁ hσ₁_le) one_ne_zero fun n ↦ by
        have hg_np : eval ![1 * ((n : ℝ) + 1), 1] (homogeneousComponent (2 * m + 1) g) ≤ 0 := by
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · have hg1 : homogeneousComponent 1 g = -X 0 - X 1 := by
              dsimp [g]; rw [prestelDelzellObj_def, map_sub,
                homogeneousComponent_C_of_pos Nat.one_pos, sub_zero, map_sub, map_neg,
                homogeneousComponent_of_isHomogeneous (isHomogeneous_X ℝ (0 : Fin 2)),
                homogeneousComponent_of_isHomogeneous (isHomogeneous_X ℝ (1 : Fin 2))]
            simp only [Nat.mul_zero, zero_add, hg1, map_sub, map_neg, eval_X, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
        rw [hsum_hom] at hg_np
        simp only [map_add, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one] at hg_np
        linarith
    rcases (by omega : M = M₁ ∨ M = M₂) with hM1 | hM2
    · rcases hM₁_def with ⟨_, h0⟩ | ⟨hσ₁_ne, h0⟩
      · omega
      · exact homogeneousComponent_totalDegree_ne_zero hσ₁_ne
          ((by omega : σ₁.totalDegree = 2 * m) ▸ hhom₁_zero)
    · rcases hM₂_def with ⟨_, h0⟩ | ⟨hσ₂_ne, h0⟩
      · omega
      · exact homogeneousComponent_totalDegree_ne_zero hσ₂_ne
          ((by omega : σ₂.totalDegree = 2 * m) ▸ hhom₂_zero)

/-- The quadratic module generated by `prestelDelzellConstr` is not Archimedean, even though
`feasibleSet prestelDelzellConstr` is compact. -/
theorem not_isArchimedeanQuadraticModule_prestelDelzell :
    ¬ (AddSubmonoid.quadraticModuleClosure
        (Set.range prestelDelzellConstr)).IsArchimedeanQuadraticModule := by
  intro hArch
  obtain ⟨k, hk⟩ := (AddSubmonoid.isArchimedeanQuadraticModule_iff.mp hArch).2 (X 0 + X 1)
  have hrew : (k : MvPolynomial (Fin 2) ℝ) - (X 0 + X 1) = prestelDelzellObj - C (-(k : ℝ)) := by
    rw [prestelDelzellObj_def, map_neg, ← map_natCast C k]; ring
  exact not_mem_quadraticModuleClosure_prestelDelzell (-(k : ℝ)) (hrew ▸ hk)

/-- For every relaxation order `r : ℕ`, Lasserre's SOS feasible set for the Prestel–Delzell POP is
empty. -/
theorem lasserreSOSFeasibleSet_prestelDelzell_eq_empty (r : ℕ) :
    lasserreSOSFeasibleSet prestelDelzellObj prestelDelzellConstr r = ∅ := by
  ext ρ; simp only [mem_lasserreSOSFeasibleSet_iff, mem_empty_iff_false, iff_false]
  exact fun h ↦ not_mem_quadraticModuleClosure_prestelDelzell ρ h.mem_quadraticModuleClosure

/-- For every relaxation order `r : ℕ`, the Adaptive SOS feasible set for the Prestel–Delzell POP is
empty. -/
theorem adaptiveSOSFeasibleSet_prestelDelzell_eq_empty (r : ℕ) :
    adaptiveSOSFeasibleSet prestelDelzellObj prestelDelzellConstr r = ∅ :=
  Set.eq_empty_of_subset
    (adaptiveSOSFeasibleSet_subset_lasserreSOSFeasibleSet prestelDelzellObj prestelDelzellConstr r)
    (lasserreSOSFeasibleSet_prestelDelzell_eq_empty r)

end PrestelDelzell

/-! ### 2. GLOBALLIB `st_e08` benchmark POP -/

section StE08

/-- Objective polynomial `2 * X 0 + X 1` of the GLOBALLIB `st_e08` POP (Eq. (17),
`newSec3.tex:92-101`). -/
@[expose]
noncomputable def stE08Obj : MvPolynomial (Fin 2) ℝ := 2 * X 0 + X 1

theorem stE08Obj_def : stE08Obj = (2 * X 0 + X 1 : MvPolynomial (Fin 2) ℝ) := rfl

/-- Six-constraint family `![X 0 * X 1 - C (1 / 16), X 0 ^ 2 + X 1 ^ 2 - C (1 / 4), X 0, 1 - X 0,
X 1, 1 - X 1]` of the GLOBALLIB `st_e08` POP (Eq. (17), `newSec3.tex:92-101`). -/
@[expose]
noncomputable def stE08Constr : Fin 6 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 * X 1 - C (1 / 16), X 0 ^ 2 + X 1 ^ 2 - C (1 / 4), X 0, 1 - X 0, X 1, 1 - X 1]

theorem stE08Constr_def :
    stE08Constr = ![(X 0 : MvPolynomial (Fin 2) ℝ) * X 1 - C (1 / 16),
      X 0 ^ 2 + X 1 ^ 2 - C (1 / 4), X 0, 1 - X 0, X 1, 1 - X 1] := rfl

/-- Exact global minimizer `![(Real.sqrt 6 - Real.sqrt 2) / 8, (Real.sqrt 6 + Real.sqrt 2) / 8]` of
the `st_e08` POP (Eq. (17), `newSec3.tex:92-101`). -/
@[expose]
noncomputable def stE08Minimizer : Fin 2 → ℝ :=
  ![(Real.sqrt 6 - Real.sqrt 2) / 8, (Real.sqrt 6 + Real.sqrt 2) / 8]

theorem stE08Minimizer_def :
    stE08Minimizer = ![(Real.sqrt 6 - Real.sqrt 2) / 8, (Real.sqrt 6 + Real.sqrt 2) / 8] := rfl

/-- `stE08Minimizer` is a global POP minimizer of `stE08Obj` subject to `stE08Constr` (Eq. (17),
`newSec3.tex:92-101`). -/
theorem isPOPMinimizer_stE08 : IsPOPMinimizer stE08Obj stE08Constr stE08Minimizer := by
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt_s6 : Real.sqrt 2 < Real.sqrt 6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs6_lt_3 : Real.sqrt 6 < 3 := by nlinarith
  refine isPOPMinimizer_iff.mpr ⟨mem_feasibleSet_iff.mpr fun j ↦ ?_, fun z hz ↦ ?_⟩
  · fin_cases j <;> simp [stE08Constr_def, stE08Minimizer_def] <;> nlinarith
  · rw [mem_feasibleSet_iff] at hz
    let x := z 0; let y := z 1
    have h0 : 0 ≤ x * y - 1 / 16 := by simpa [stE08Constr_def, x, y] using hz 0
    have h1 : 0 ≤ x ^ 2 + y ^ 2 - 1 / 4 := by simpa [stE08Constr_def, x, y] using hz 1
    have h2 : 0 ≤ x := by simpa [stE08Constr_def, x] using hz 2
    have h3 : 0 ≤ 1 - x := by simpa [stE08Constr_def, x] using hz 3
    have h4 : 0 ≤ y := by simpa [stE08Constr_def, y] using hz 4
    have h5 : 0 ≤ 1 - y := by simpa [stE08Constr_def, y] using hz 5
    let xStar := (Real.sqrt 6 - Real.sqrt 2) / 8; let yStar := (Real.sqrt 6 + Real.sqrt 2) / 8
    have hsum_sq : (Real.sqrt 6 / 4) ^ 2 ≤ (x + y) ^ 2 := by nlinarith
    have hsum_ge : Real.sqrt 6 / 4 ≤ x + y := by nlinarith
    have hev_star : eval stE08Minimizer stE08Obj = 2 * xStar + yStar := by
      simp [stE08Obj_def, stE08Minimizer_def, xStar, yStar]
    have hev_z : eval z stE08Obj = 2 * x + y := by simp [stE08Obj_def, x, y]
    rw [hev_star, hev_z]
    rcases le_or_gt xStar x with hx_ge | hx_lt
    · dsimp [xStar, yStar] at hx_ge ⊢; linarith
    · have hx_pos : 0 < x := by nlinarith
      have hxy_star : xStar * yStar = 1 / 16 := by dsimp [xStar, yStar]; nlinarith
      have hy_diff_pos : 0 < yStar - 2 * x := by
        have h3s2 : Real.sqrt 6 < 3 * Real.sqrt 2 := by nlinarith
        dsimp [xStar, yStar] at hx_lt ⊢; linarith
      have hid : x * ((2 * x + y) - (2 * xStar + yStar)) =
          (x * y - xStar * yStar) + (xStar - x) * (yStar - 2 * x) := by ring
      have hrhs_pos : 0 < (x * y - xStar * yStar) + (xStar - x) * (yStar - 2 * x) := by nlinarith
      nlinarith

/-- Exact optimal value `(3 * Real.sqrt 6 - Real.sqrt 2) / 8` of the GLOBALLIB `st_e08` POP
(Eq. (17), `newSec3.tex:92-101`). -/
theorem popOptVal_stE08 : popOptVal stE08Obj stE08Constr = (3 * Real.sqrt 6 - Real.sqrt 2) / 8 := by
  rw [isPOPMinimizer_stE08.popOptVal_eq, stE08Obj_def, stE08Minimizer_def]; simp; ring

end StE08

/-! ### 3. Matrix copositivity detection and BoxQP -/

section CopositivityAndBoxQP

/-- A matrix `A : Matrix σ σ ℝ` is *copositive* if `xᵀ A x ≥ 0` for every vector `x` in the
nonnegative orthant `{x : σ → ℝ | ∀ i, 0 ≤ x i}`. -/
@[expose]
def IsCopositive {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) : Prop :=
  ∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ dotProduct x (A.mulVec x)

theorem isCopositive_def {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) :
    IsCopositive A = (∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ dotProduct x (A.mulVec x)) := rfl

@[simp, grind =] theorem isCopositive_iff {σ : Type*} [Fintype σ] {A : Matrix σ σ ℝ} :
    IsCopositive A ↔ ∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ dotProduct x (A.mulVec x) := Iff.rfl

/-- Homogeneous quadratic objective `∑ i, ∑ k, C (A i k) * X i * X k` for matrix copositivity
detection. -/
@[expose]
noncomputable def copositiveObj {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i : σ, ∑ k : σ, C (A i k) * X i * X k

theorem copositiveObj_def {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) :
    copositiveObj A = ∑ i : σ, ∑ k : σ, C (A i k) * X i * X k := rfl

@[simp, grind =] theorem eval_copositiveObj {σ : Type*} [Fintype σ]
    (A : Matrix σ σ ℝ) (x : σ → ℝ) : eval x (copositiveObj A) = dotProduct x (A.mulVec x) := by
  have heq : copositiveObj A = quadFormPoly A 0 0 := by
    rw [copositiveObj_def, quadFormPoly_def]; simp
  rw [heq, eval_quadFormPoly]; simp

/-- Standard simplex constraint family `Sum.elim X ![1 - ∑ i, X i, (∑ i, X i) - 1]` encoding
`x i ≥ 0` for all `i : σ` together with `1 - ∑ i, x i = 0`. -/
@[expose]
noncomputable def copositiveConstr (σ : Type*) [Fintype σ] : Sum σ (Fin 2) → MvPolynomial σ ℝ :=
  Sum.elim X ![1 - ∑ i : σ, X i, (∑ i : σ, X i) - 1]

theorem copositiveConstr_def (σ : Type*) [Fintype σ] :
    copositiveConstr σ = Sum.elim X ![1 - ∑ i : σ, X i, (∑ i : σ, X i) - 1] := rfl

private lemma mem_feasibleSet_copositiveConstr_iff {σ : Type*} [Fintype σ] {x : σ → ℝ} :
    x ∈ feasibleSet (copositiveConstr σ) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : σ, x i = 1 := by
  rw [mem_feasibleSet_iff, Sum.forall, Fin.forall_fin_two]
  simp only [copositiveConstr_def, Sum.elim_inl, Sum.elim_inr, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_sub, map_one, map_sum, sub_nonneg]
  exact ⟨fun ⟨hnn, hle, hge⟩ ↦ ⟨hnn, le_antisymm hle hge⟩,
    fun ⟨hnn, hsum⟩ ↦ ⟨hnn, hsum.le, hsum.ge⟩⟩

/-- **Copositivity POP Equivalence** (Eq. (18), `newSec3.tex:119-125`): over a nonempty
finite index type `σ`, `A : Matrix σ σ ℝ` is copositive if and only if the simplex-constrained POP
optimal value `popOptVal (copositiveObj A) (copositiveConstr σ)` is nonnegative. -/
theorem isCopositive_iff_popOptVal_nonneg {σ : Type*} [Fintype σ] [Nonempty σ]
    {A : Matrix σ σ ℝ} : IsCopositive A ↔ 0 ≤ popOptVal (copositiveObj A) (copositiveConstr σ) := by
  classical
  have hne : (feasibleSet (copositiveConstr σ)).Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    refine ⟨fun i ↦ if i = i₀ then 1 else 0, mem_feasibleSet_copositiveConstr_iff.mpr ⟨?_, by simp⟩⟩
    intro i; split_ifs <;> norm_num
  have hK_compact : IsCompact (feasibleSet (copositiveConstr σ)) := by
    refine (isCompact_boxSet σ 1).of_isClosed_subset
      (isClosed_feasibleSet (copositiveConstr σ)) fun x hx ↦ ?_
    obtain ⟨hnn, hsum⟩ := mem_feasibleSet_copositiveConstr_iff.mp hx
    exact mem_boxSet_iff.mpr fun i ↦ ⟨by linarith [hnn i],
      hsum ▸ Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ i)⟩
  obtain ⟨xStar, hxStar, hmin⟩ :=
    hK_compact.exists_isMinOn hne (MvPolynomial.continuous_eval (copositiveObj A)).continuousOn
  have hpop_min : IsPOPMinimizer (copositiveObj A) (copositiveConstr σ) xStar :=
    ⟨hxStar, isMinOn_iff.mp hmin⟩
  refine ⟨fun hcop ↦ ?_, fun hopt x hx ↦ ?_⟩
  · refine le_popOptVal_of_mem_popLowerBoundSet hne (mem_popLowerBoundSet_iff.mpr fun x hx ↦ ?_)
    rw [eval_copositiveObj, sub_zero]; exact hcop x (mem_feasibleSet_copositiveConstr_iff.mp hx).1
  · let s : ℝ := ∑ i : σ, x i
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hx i : 0 ≤ s) with hs0 | hs_pos
    · have hx0 : x = 0 := funext fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx k).mp hs0.symm i (Finset.mem_univ i)
      subst hx0; simp
    · let y : σ → ℝ := fun i ↦ s⁻¹ * x i
      have hy_feas : y ∈ feasibleSet (copositiveConstr σ) :=
        mem_feasibleSet_copositiveConstr_iff.mpr
          ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hx i), by
            dsimp [y]; rw [← Finset.mul_sum, inv_mul_cancel₀ hs_pos.ne']⟩
      have hy_ge : 0 ≤ eval y (copositiveObj A) :=
        hopt.trans (hpop_min.popOptVal_eq ▸ hpop_min.eval_le hy_feas)
      rw [eval_copositiveObj] at hy_ge
      have hscale : dotProduct y (A.mulVec y) = s⁻¹ ^ 2 * dotProduct x (A.mulVec x) := by
        change dotProduct (s⁻¹ • x) (A.mulVec (s⁻¹ • x)) = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      rw [hscale] at hy_ge
      have hsinv_pos : 0 < s⁻¹ ^ 2 := by positivity
      nlinarith

/-- Constraint family `Sum.elim X (fun i ↦ 1 - X i)` of the unit-cube quadratic program BoxQP
(Eq. (19), `newSec3.tex:148-156`, `0 ≤ x i ≤ 1` for all `i : σ`). -/
@[expose]
noncomputable def boxQPConstr (σ : Type*) : Sum σ σ → MvPolynomial σ ℝ :=
  Sum.elim X (fun i ↦ 1 - X i)

theorem boxQPConstr_def (σ : Type*) : boxQPConstr σ = Sum.elim X (fun i ↦ 1 - X i) := rfl

/-- The feasible set of `boxQPConstr σ` is the unit hypercube `[0, 1]^σ`. -/
theorem feasibleSet_boxQPConstr (σ : Type*) :
    feasibleSet (boxQPConstr σ) = Set.pi Set.univ (fun _ ↦ Set.Icc 0 1) := by
  ext x
  simp only [mem_feasibleSet_iff, Sum.forall, boxQPConstr_def, Sum.elim_inl, Sum.elim_inr,
    eval_X, map_sub, map_one, sub_nonneg, mem_univ_pi, mem_Icc]
  exact ⟨fun ⟨h0, h1⟩ i ↦ ⟨h0 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- Every BoxQP instance (Eq. (19), `newSec3.tex:148-156`) minimizing
`quadFormLinPoly Q c` over `[0, 1]^σ` attains a global POP minimizer. -/
theorem exists_isPOPMinimizer_boxQP {σ : Type*} [Fintype σ]
    (Q : Matrix σ σ ℝ) (c : σ → ℝ) :
    ∃ xStar : σ → ℝ, IsPOPMinimizer (quadFormLinPoly Q c) (boxQPConstr σ) xStar := by
  have hK_compact : IsCompact (feasibleSet (boxQPConstr σ)) := by
    rw [feasibleSet_boxQPConstr]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : (feasibleSet (boxQPConstr σ)).Nonempty := by
    rw [feasibleSet_boxQPConstr]; exact ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨xStar, hxStar, hmin⟩ := hK_compact.exists_isMinOn hK_ne
    (MvPolynomial.continuous_eval (quadFormLinPoly Q c)).continuousOn
  exact ⟨xStar, hxStar, isMinOn_iff.mp hmin⟩

end CopositivityAndBoxQP

/-! ### 4. Equality-constrained POP reformulation -/

section EqualityConstrainedPOP

/-- Equality-constrained feasible set `{x : σ → ℝ | ∀ k, eval x (g k) = 0}` of a family of
polynomial equations `g : ι → MvPolynomial σ ℝ` (Eq. (26), `newSec5.tex:11-24`). -/
@[expose]
def eqFeasibleSet {σ ι : Type*} (g : ι → MvPolynomial σ ℝ) : Set (σ → ℝ) :=
  {x | ∀ k, eval x (g k) = 0}

theorem eqFeasibleSet_def {σ ι : Type*} (g : ι → MvPolynomial σ ℝ) :
    eqFeasibleSet g = {x | ∀ k, eval x (g k) = 0} := rfl

@[simp, grind =] theorem mem_eqFeasibleSet_iff {σ ι : Type*}
    {g : ι → MvPolynomial σ ℝ} {x : σ → ℝ} :
    x ∈ eqFeasibleSet g ↔ ∀ k, eval x (g k) = 0 := Iff.rfl

/-- Replacing polynomial equality constraints `g k = 0` by negated-square inequality constraints
`-(g k) ^ 2 ≥ 0` preserves the feasible region identically (Eq. (26), `newSec5.tex:11-24`). -/
theorem feasibleSet_neg_sq_eq_eqFeasibleSet {σ ι : Type*} (g : ι → MvPolynomial σ ℝ) :
    feasibleSet (fun k ↦ -(g k) ^ 2) = eqFeasibleSet g := by
  ext x; simp only [mem_feasibleSet_iff, mem_eqFeasibleSet_iff, map_neg, map_pow]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)),
    fun h ↦ by simp [h]⟩

end EqualityConstrainedPOP

end Papers.arxiv_1304_0065
