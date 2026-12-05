module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Irving, Forrest Green, "A
   deterministic pseudorandom perturbation scheme for arbitrary polynomial predicates",
   arXiv:1308.1986, https://arxiv.org/abs/1308.1986. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1308_1986.InfinitesimalOrder

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic

/-!
# Symbolic Perturbation Scheme, Easy-Corner Bounds & l'Hôpital Rounding (`arXiv:1308.1986`)

Formalizes the deterministic pseudorandom perturbation scheme of Geoffrey Irving and
Forrest Green, *"A deterministic pseudorandom perturbation scheme for arbitrary polynomial
predicates"* (`arXiv:1308.1986`, `main.tex:111–175, 262–275`), together with Yap's scheme,
the easy-corner simplex cardinality, simultaneous real realization of finite predicate families,
and perturbed rational / square-root constructions via l'Hôpital's rule and nearest-integer
rounding.

## Main definitions

- `perturbedPoly`: the `k`-th perturbation polynomial
  `f_k(ε₁, …, ε_k) = f(x + ∑_{j=1}^k ε_j y_j) ∈ R[ε₁, …, ε_k]` (`main.tex:161–167`).
- `yapPerturbedPoly`: Yap's scheme `f(x₁ + ε₁, …, x_n + ε_n)` via `MvPolynomial.shift`
  (`CslibFrontier.Foundations.Data.MvPolynomial.Shift`, `main.tex:111–116`).
- `easyCorner`: the degree-`d` nonnegative integer lattice simplex
  `{e : Fin k → ℕ | ∑ i, e i ≤ d}` (`main.tex:171, 401`).
- `perturbedRatioLimit`: the ratio of matching least-infinitesimal coefficients
  `f_k.coeff m_g / g_k.coeff m_g` implementing l'Hôpital's rule for perturbed rational
  constructions (`main.tex:262–267`).

## Main results

- `yapPerturbedPoly_eq_zero_iff`, `card_support_le_choose`: Yap's scheme vanishes iff `f = 0`
  and uses at most `Nat.choose (n + d) n` monomials, while level `k` of the Irving–Green scheme
  uses at most `Nat.choose (k + d) k` monomials (`main.tex:112–115, 171–174`).
- `infinitesimalSign_perturbedPoly_eq_of_prefix_ne_zero`: early-stopping correctness — once
  `f_k ≠ 0`, extending the perturbation series to any `m ≥ k` preserves the exact symbolic sign
  (`main.tex:158–170`).
- `perturbedPoly_eq_zero_iff_of_span_top`: spanning perturbation vectors guarantee termination
  with a nonzero polynomial for every nonzero `f`.
- `exists_simultaneous_real_perturbation`: a single small real perturbation realizes the exact
  symbolic signs of any finite family of geometric predicates simultaneously.
- `tendsto_realPerturbEval_div`, `tendsto_sqrt_realPerturbEval_div`,
  `abs_sub_round_perturbedRatioLimit_le_half`: l'Hôpital limit theorem for rational and
  square-root constructions, prefix stability of rational limits, and `1 / 2` rounding error
  bound (`main.tex:262–271`).
-/

public section

namespace Papers.arxiv_1308_1986

open MvPolynomial

/-! ### Perturbation polynomial operator and basic properties -/

/-- The `k`-th perturbation truncation `f_k(ε₁, …, ε_k) = f(x + ∑_{j=1}^k ε_j y_j)`
associated to an `n`-variable polynomial `f`, input point `x`, and perturbation vectors
`y : Fin k → Fin n → R` (`main.tex:161–167`). -/
noncomputable def perturbedPoly {n k : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) (y : Fin k → Fin n → R) :
    MvPolynomial (Fin k) R :=
  MvPolynomial.aeval
    (fun i : Fin n ↦ C (x i) + ∑ j : Fin k, C (y j i) * (X j : MvPolynomial (Fin k) R)) f

/-- At level `k = 0`, `f_0 = f(x)` as a constant polynomial (`main.tex:162`). -/
theorem perturbedPoly_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) (y : Fin 0 → Fin n → R) :
    perturbedPoly f x y = C (MvPolynomial.eval x f) := by
  unfold perturbedPoly
  have hfn : (fun i : Fin n ↦ C (x i) + ∑ j : Fin 0, C (y j i) * (X j : MvPolynomial (Fin 0) R)) =
      fun i : Fin n ↦ C (x i) := by
    ext i
    simp
  rw [hfn]
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih => simp [map_mul, ih]

/-- Evaluating `perturbedPoly f x y` at `e : Fin k → R` evaluates `f` at
`x + ∑ j, e j • y j`. -/
theorem eval_perturbedPoly {n k : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) (y : Fin k → Fin n → R) (e : Fin k → R) :
    MvPolynomial.eval e (perturbedPoly f x y) =
      MvPolynomial.eval (fun i : Fin n ↦ x i + ∑ j : Fin k, e j * y j i) f := by
  unfold perturbedPoly
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul, ih, map_mul, MvPolynomial.eval_X, map_add,
      MvPolynomial.eval_C, map_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]

/-- Evaluating `f_k` with `ε_j = 1` and all other `ε_{j'} = 0` yields `f(x + y_j)`
(`main.tex:177–178`). -/
theorem eval_single_perturbedPoly {n k : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) (y : Fin k → Fin n → R) (j : Fin k) :
    MvPolynomial.eval (fun r : Fin k ↦ if r = j then (1 : R) else 0) (perturbedPoly f x y) =
      MvPolynomial.eval (fun i : Fin n ↦ x i + y j i) f := by
  classical
  rw [eval_perturbedPoly]
  have harg :
      (fun i : Fin n ↦ x i + ∑ r : Fin k, (if r = j then (1 : R) else 0) * y r i) =
        fun i : Fin n ↦ x i + y j i := by
    ext i
    simp
  rw [harg]

/-- Deterministic vanishing implication (`main.tex:177–178`): if `f_k = 0` as a polynomial in
`ε₁, …, ε_k`, then `f(x + y_j) = 0` for every `j : Fin k`. -/
theorem eval_add_eq_zero_of_perturbedPoly_eq_zero {n k : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin n) R} {x : Fin n → R} {y : Fin k → Fin n → R}
    (hf : perturbedPoly f x y = 0) (j : Fin k) :
    MvPolynomial.eval (fun i : Fin n ↦ x i + y j i) f = 0 := by
  rw [← eval_single_perturbedPoly f x y j, hf, map_zero]

private theorem totalDegree_sum_le {α σ R : Type*} [CommSemiring R]
    (s : Finset α) (g : α → MvPolynomial σ R) (d : ℕ)
    (hg : ∀ a ∈ s, (g a).totalDegree ≤ d) :
    (∑ a ∈ s, g a).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    exact max_le (hg a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private theorem totalDegree_prod_le {α σ R : Type*} [CommSemiring R]
    (s : Finset α) (g : α → MvPolynomial σ R) :
    (∏ a ∈ s, g a).totalDegree ≤ ∑ a ∈ s, (g a).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private theorem totalDegree_affine_le_one {k : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (a : Fin k → R) :
    (C c + ∑ j : Fin k, C (a j) * (X j : MvPolynomial (Fin k) R)).totalDegree ≤ 1 := by
  have hsum : (∑ j : Fin k, C (a j) * (X j : MvPolynomial (Fin k) R)).totalDegree ≤ 1 := by
    refine totalDegree_sum_le Finset.univ _ 1 fun j _ ↦ ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X]
    simpa using MvPolynomial.totalDegree_monomial_le (R := R) (Finsupp.single j 1) (1 : R)
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  rw [MvPolynomial.totalDegree_C]
  exact max_le (Nat.zero_le 1) hsum

/-- Linear perturbation never increases total degree: `totalDegree f_k ≤ totalDegree f`. -/
theorem totalDegree_perturbedPoly_le {n k : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) (y : Fin k → Fin n → R) :
    (perturbedPoly f x y).totalDegree ≤ f.totalDegree := by
  classical
  let g : Fin n → MvPolynomial (Fin k) R :=
    fun i ↦ C (x i) + ∑ j : Fin k, C (y j i) * (X j : MvPolynomial (Fin k) R)
  have hg : ∀ i : Fin n, (g i).totalDegree ≤ 1 := fun i ↦
    totalDegree_affine_le_one (x i) (fun j ↦ y j i)
  have heq : perturbedPoly f x y =
      ∑ m ∈ f.support, C (f.coeff m) * ∏ i : Fin n, (g i) ^ m i := by
    conv_lhs => rw [f.as_sum]
    rw [perturbedPoly, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    congr 1
    refine Finset.prod_subset (Finset.subset_univ m.support) ?_
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [heq]
  refine totalDegree_sum_le f.support _ f.totalDegree fun m hm ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (totalDegree_prod_le Finset.univ _) ?_
  calc ∑ i : Fin n, ((g i) ^ m i).totalDegree
      ≤ ∑ i : Fin n, m i * (g i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow (g i) (m i)
    _ ≤ ∑ i : Fin n, m i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (m i) (hg i)
    _ = m.sum (fun _ e ↦ e) := by
        simp only [mul_one, Finsupp.sum]
        symm
        exact Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi ↦
          Finsupp.notMem_support_iff.mp hi
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hm

/-- Prefix truncation commutes with `perturbedPoly`: setting `ε_j = 0` for `j ≥ k` in `f_m`
recovers `f_k` (`main.tex:158–169`). -/
theorem truncFin_perturbedPoly {n k m : ℕ} {R : Type*} [CommSemiring R]
    (hk : k ≤ m) (f : MvPolynomial (Fin n) R) (x : Fin n → R) (y : Fin m → Fin n → R) :
    truncFin hk (perturbedPoly f x y) = perturbedPoly f x (y ∘ Fin.castLE hk) := by
  classical
  unfold perturbedPoly
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, ih, MvPolynomial.aeval_X, map_add, map_sum]
    congr 1
    have hC : ∀ r : R, truncFin hk (C r : MvPolynomial (Fin m) R) = C r := fun r ↦ by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    simp only [hC]
    congr 1
    have hsum :
        (∑ j : Fin m, C (y j i) * truncFin hk (X j : MvPolynomial (Fin m) R)) =
          ∑ j : Fin k, C (y (Fin.castLE hk j) i) * (X j : MvPolynomial (Fin k) R) := by
      have hterm : ∀ j : Fin m,
          C (y j i) * truncFin hk (X j : MvPolynomial (Fin m) R) =
            if h : j.val < k then C (y j i) * (X ⟨j.val, h⟩ : MvPolynomial (Fin k) R) else 0 := by
        intro j
        by_cases hj : j.val < k
        · simp [hj, truncFin_X_of_lt hk hj]
        · simp [hj, truncFin_X_of_ge hk (le_of_not_gt hj)]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin m ↦ j.val < k) Finset.univ)
        (fun j _ hj ↦ by
          have hnot : ¬ j.val < k := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [hnot])]
      refine Finset.sum_bij (fun (j : Fin m) hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        ?_ ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        refine ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro j hj
        have hlt : j.val < k := (Finset.mem_filter.mp hj).2
        have hcast : Fin.castLE hk ⟨j.val, hlt⟩ = j := Fin.ext rfl
        simp [hlt, hcast]
    exact hsum

/-- **Early-stopping correctness** (`main.tex:158–170`): if the `k`-th perturbation polynomial
`f_k` is nonzero, then for every extension `y : Fin m → Fin n → R` (`k ≤ m`), `f_m ≠ 0` and
`f_m` has the exact same least-infinitesimal coefficient as `f_k`. -/
theorem leastInfinitesimalCoeff_perturbedPoly_eq_of_prefix_ne_zero {n k m : ℕ} {R : Type*}
    [CommSemiring R] (hk : k ≤ m) (f : MvPolynomial (Fin n) R) (x : Fin n → R)
    (y : Fin m → Fin n → R) (hfk : perturbedPoly f x (y ∘ Fin.castLE hk) ≠ 0) :
    leastInfinitesimalCoeff (perturbedPoly f x y) =
      leastInfinitesimalCoeff (perturbedPoly f x (y ∘ Fin.castLE hk)) := by
  have htr : truncFin hk (perturbedPoly f x y) ≠ 0 := by
    rwa [truncFin_perturbedPoly hk f x y]
  rw [leastInfinitesimalCoeff_eq_of_truncFin_ne_zero hk htr, truncFin_perturbedPoly hk f x y]

/-- **Early-stopping sign correctness** (`main.tex:158–170`): once `f_k ≠ 0`, stopping at level
`k` produces the exact same symbolic sign as continuing to any higher level `m ≥ k`. -/
theorem infinitesimalSign_perturbedPoly_eq_of_prefix_ne_zero {n k m : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] (hk : k ≤ m) (f : MvPolynomial (Fin n) R) (x : Fin n → R)
    (y : Fin m → Fin n → R) (hfk : perturbedPoly f x (y ∘ Fin.castLE hk) ≠ 0) :
    infinitesimalSign (perturbedPoly f x y) =
      infinitesimalSign (perturbedPoly f x (y ∘ Fin.castLE hk)) := by
  rw [infinitesimalSign_eq_sign_coeff, infinitesimalSign_eq_sign_coeff,
    leastInfinitesimalCoeff_perturbedPoly_eq_of_prefix_ne_zero hk f x y hfk]

/-! ### Yap's scheme and easy-corner monomial count bounds -/

/-- Yap's deterministic symbolic perturbation `f(x₁ + ε₁, …, x_n + ε_n)` (`main.tex:111–116`),
reusing `MvPolynomial.shift` from `CslibFrontier.Foundations.Data.MvPolynomial.Shift`. -/
noncomputable abbrev yapPerturbedPoly {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) : MvPolynomial (Fin n) R :=
  MvPolynomial.shift x f

/-- Evaluating Yap's shifted polynomial at `v` equals `f(x + v)`. -/
theorem eval_yapPerturbedPoly {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (x v : Fin n → R) :
    MvPolynomial.eval v (yapPerturbedPoly f x) = MvPolynomial.eval (fun i ↦ x i + v i) f := by
  rw [yapPerturbedPoly, MvPolynomial.eval_shift]
  have harg : (fun i : Fin n ↦ v i + x i) = fun i : Fin n ↦ x i + v i :=
    funext fun i ↦ add_comm (v i) (x i)
  rw [harg]

/-- Yap's perturbation is the special case of `perturbedPoly` using the standard basis vectors. -/
theorem yapPerturbedPoly_eq_perturbedPoly_stdBasis {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) :
    yapPerturbedPoly f x =
      perturbedPoly f x (fun j i : Fin n ↦ if j = i then (1 : R) else 0) := by
  classical
  unfold yapPerturbedPoly perturbedPoly
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.shift_X, MvPolynomial.aeval_X, ih]
    congr 1
    have hsum : (∑ j : Fin n, C (if j = i then (1 : R) else 0) * (X j : MvPolynomial (Fin n) R)) =
        X i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum, add_comm]

/-- Yap's scheme yields a nonzero polynomial iff `f` is nonzero (`main.tex:112–113`). -/
theorem yapPerturbedPoly_eq_zero_iff {n : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) :
    yapPerturbedPoly f x = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hinj := MvPolynomial.shift_injective (R := R) (A := R) (σ := Fin n)
      (fun _ _ h ↦ h) x
    exact hinj (by simpa [yapPerturbedPoly] using h)
  · rintro rfl
    simp [yapPerturbedPoly]

/-- Translation preserves total degree exactly over any commutative ring. -/
theorem totalDegree_yapPerturbedPoly {n : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) :
    (yapPerturbedPoly f x).totalDegree = f.totalDegree := by
  apply le_antisymm
  · rw [yapPerturbedPoly_eq_perturbedPoly_stdBasis]
    exact totalDegree_perturbedPoly_le f x _
  · have hback : f = yapPerturbedPoly (yapPerturbedPoly f x) (fun i ↦ -x i) :=
      (MvPolynomial.shift_neg_shift x f).symm
    conv_lhs => rw [hback]
    rw [yapPerturbedPoly_eq_perturbedPoly_stdBasis]
    exact totalDegree_perturbedPoly_le _ _ _

/-- **Spanning termination theorem**: if the perturbation vectors `y₁, …, y_k` span `R^n`
(i.e. `Submodule.span R (Set.range y) = ⊤`), then `f_k = 0 ↔ f = 0`. -/
theorem perturbedPoly_eq_zero_iff_of_span_top {n k : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) {y : Fin k → Fin n → R}
    (hspan : Submodule.span R (Set.range y) = ⊤) :
    perturbedPoly f x y = 0 ↔ f = 0 := by
  classical
  constructor
  · intro hfk
    have hcoeff : ∀ r : Fin n, ∃ c : Fin k → R,
        (fun i : Fin n ↦ ∑ j : Fin k, c j * y j i) = fun i : Fin n ↦ if i = r then 1 else 0 := by
      intro r
      have hmem : (fun i : Fin n ↦ if i = r then (1 : R) else 0) ∈
          Submodule.span R (Set.range y) := by
        rw [hspan]
        trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      ext i
      have hi := congrFun hc i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    choose A hA using hcoeff
    let φ : MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin n) R :=
      MvPolynomial.aeval fun j : Fin k ↦ ∑ r : Fin n, C (A r j) * (X r : MvPolynomial (Fin n) R)
    have hcomp : ∀ q : MvPolynomial (Fin n) R, φ (perturbedPoly q x y) = yapPerturbedPoly q x := by
      intro q
      unfold perturbedPoly yapPerturbedPoly
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p i ih =>
        rw [map_mul, MvPolynomial.aeval_X, map_mul, ih, map_mul, MvPolynomial.shift_X, map_add,
          map_sum]
        congr 1
        have hC : ∀ r : R, φ (C r : MvPolynomial (Fin k) R) = C r := fun r ↦ by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
        rw [hC, add_comm]
        congr 1
        calc (∑ j : Fin k, φ (C (y j i) * (X j : MvPolynomial (Fin k) R)))
            = ∑ j : Fin k, C (y j i) *
                ∑ r : Fin n, C (A r j) * (X r : MvPolynomial (Fin n) R) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [φ]
          _ = ∑ j : Fin k, ∑ r : Fin n, C (A r j * y j i) * (X r : MvPolynomial (Fin n) R) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [map_mul]
              ring
          _ = ∑ r : Fin n, (∑ j : Fin k, C (A r j * y j i)) * (X r : MvPolynomial (Fin n) R) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_mul]
          _ = ∑ r : Fin n, C (∑ j : Fin k, A r j * y j i) * (X r : MvPolynomial (Fin n) R) := by
              simp only [map_sum]
          _ = ∑ r : Fin n, C (if i = r then (1 : R) else 0) * (X r : MvPolynomial (Fin n) R) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              have hri := congrFun (hA r) i
              rw [hri]
          _ = X i := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro r _ hri
                simp [Ne.symm hri]
              · intro hi
                exact (hi (Finset.mem_univ i)).elim
    have hyap : yapPerturbedPoly f x = 0 := by
      rw [← hcomp f, hfk, map_zero]
    exact (yapPerturbedPoly_eq_zero_iff f x).mp hyap
  · rintro rfl
    simp [perturbedPoly]

/-- The degree-`d` nonnegative integer lattice simplex ("easy corner")
`{e : Fin k → ℕ | ∑ i, e i ≤ d}` (`main.tex:171, 401`). -/
def easyCorner (k d : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (d + 1)).filter fun e ↦ (∑ i : Fin k, e i) ≤ d

/-- Membership characterization for `easyCorner`. -/
theorem mem_easyCorner_iff {k d : ℕ} {e : Fin k → ℕ} :
    e ∈ easyCorner k d ↔ (∑ i : Fin k, e i) ≤ d := by
  unfold easyCorner
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact And.right
  · intro hsum
    refine ⟨fun i ↦ Finset.mem_range.mpr ?_, hsum⟩
    have hi : e i ≤ ∑ j : Fin k, e j :=
      Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

private theorem sum_choose_hockey_stick (k d : ℕ) :
    ∑ m ∈ Finset.range (d + 1), (k + m).choose k = (k + d + 1).choose (k + 1) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + (d + 1) + 1 = (k + d + 1) + 1 := by omega
    have h2 : k + (d + 1) = k + d + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (k + d + 1) k, add_comm]

/-- **Easy-corner cardinality theorem** (`main.tex:114, 171, 174`): the number of nonnegative
integer tuples `(e₁, …, e_k)` with `e₁ + ⋯ + e_k ≤ d` is `Nat.choose (k + d) k`. -/
theorem card_easyCorner (k d : ℕ) : (easyCorner k d).card = (k + d).choose k := by
  induction k generalizing d with
  | zero =>
    have huniv : easyCorner 0 d = {Fin.elim0} := by
      ext e
      rw [mem_easyCorner_iff, Finset.mem_singleton]
      simp [Subsingleton.elim e Fin.elim0]
    rw [huniv]
    simp
  | succ k ih =>
    have hpart : (easyCorner (k + 1) d).card =
        ∑ r ∈ Finset.range (d + 1), (easyCorner k (d - r)).card := by
      have hbi : (easyCorner (k + 1) d).card =
          ((Finset.range (d + 1)).sigma fun r ↦ easyCorner k (d - r)).card := by
        symm
        refine Finset.card_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_
        · rintro ⟨r, tail⟩ hp
          rw [Finset.mem_sigma, Finset.mem_range, mem_easyCorner_iff] at hp
          dsimp only at hp
          rw [mem_easyCorner_iff, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · rintro ⟨r₁, t₁⟩ _ ⟨r₂, t₂⟩ _ h
          have hr : r₁ = r₂ := by
            have := congrFun h 0
            simpa using this
          subst hr
          have ht : t₁ = t₂ := by
            ext i
            have := congrFun h i.succ
            simpa using this
          subst ht
          rfl
        · intro e he
          rw [mem_easyCorner_iff, Fin.sum_univ_succ] at he
          refine ⟨⟨e 0, Fin.tail e⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma, Finset.mem_range, mem_easyCorner_iff]
            dsimp only
            refine ⟨by omega, ?_⟩
            simpa [Fin.tail] using Nat.le_sub_of_add_le' he
          · ext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j
              simp [Fin.tail]
      rw [hbi, Finset.card_sigma]
    rw [hpart]
    simp_rw [ih]
    have hrev : (∑ r ∈ Finset.range (d + 1), (k + (d - r)).choose k) =
        ∑ m ∈ Finset.range (d + 1), (k + m).choose k := by
      refine Finset.sum_bij (fun r _ ↦ d - r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr ⊢
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        rw [Finset.mem_range] at hr₁ hr₂
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨d - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r _
        rfl
    rw [hrev, sum_choose_hockey_stick]
    congr 1
    omega

/-- Any `k`-variable polynomial of total degree `≤ d` has at most `Nat.choose (k + d) k`
nonzero monomials (`main.tex:114, 174`). -/
theorem card_support_le_choose {k d : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin k) R} (hp : p.totalDegree ≤ d) :
    p.support.card ≤ (k + d).choose k := by
  rw [← card_easyCorner k d]
  refine Finset.card_le_card_of_injOn (fun m : Fin k →₀ ℕ ↦ (m : Fin k → ℕ)) ?_ ?_
  · intro m hm
    refine Finset.mem_coe.mpr (mem_easyCorner_iff.mpr ?_)
    have hdeg : m.sum (fun _ e ↦ e) ≤ d :=
      le_trans (MvPolynomial.le_totalDegree (Finset.mem_coe.mp hm)) hp
    have hsum : (∑ i : Fin k, m i) = m.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum]
      symm
      exact Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi
    rwa [hsum]
  · intro m₁ _ m₂ _ h
    exact Finsupp.ext (congrFun h)

/-- Support bound for Yap's perturbation: at most `Nat.choose (n + d) n` terms (`main.tex:114`). -/
theorem card_support_yapPerturbedPoly_le {n : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) :
    (yapPerturbedPoly f x).support.card ≤ (n + f.totalDegree).choose n :=
  card_support_le_choose (le_of_eq (totalDegree_yapPerturbedPoly f x))

/-- Support bound for level-`k` Irving–Green perturbation: at most `Nat.choose (k + d) k` terms
(`main.tex:174`). -/
theorem card_support_perturbedPoly_le {n k : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (x : Fin n → R) (y : Fin k → Fin n → R) :
    (perturbedPoly f x y).support.card ≤ (k + f.totalDegree).choose k :=
  card_support_le_choose (totalDegree_perturbedPoly_le f x y)

/-! ### Simultaneous real realization of finite predicate families -/

/-- **Simultaneous real realization**: for any finite family `F` of real polynomial predicates,
base point `x`, perturbation vectors `y`, and base `M` strictly exceeding every degree in `F`,
there exists `τ > 0` such that for all `t ∈ (0, τ)`, evaluating every `f ∈ F` at the real
perturbed point `x + ∑ j, t^(M^j) • y_j` yields the exact symbolic sign
`infinitesimalSign (perturbedPoly f x y)`. -/
theorem exists_simultaneous_real_perturbation {n k M : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) (y : Fin k → Fin n → ℝ)
    (hM : ∀ f ∈ F, f.totalDegree < M) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) τ, ∀ f ∈ F,
      SignType.sign (MvPolynomial.eval (fun i : Fin n ↦
        x i + ∑ j : Fin k, t ^ (M ^ (j : ℕ)) * y j i) f) =
        infinitesimalSign (perturbedPoly f x y) := by
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ f ∈ F,
      SignType.sign (realPerturbEval M (perturbedPoly f x y) t) =
        infinitesimalSign (perturbedPoly f x y) := by
    rw [Filter.eventually_all_finset]
    intro f hf
    have hdeg : (perturbedPoly f x y).totalDegree < M :=
      lt_of_le_of_lt (totalDegree_perturbedPoly_le f x y) (hM f hf)
    exact eventually_sign_realPerturbEval_eq (perturbedPoly f x y) hdeg
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨τ, hτ, hball⟩
  refine ⟨τ, hτ, fun t ⟨ht0, htτ⟩ f hf ↦ ?_⟩
  have hdist : dist t 0 < τ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact htτ
  have heq : MvPolynomial.eval (fun i : Fin n ↦
      x i + ∑ j : Fin k, t ^ (M ^ (j : ℕ)) * y j i) f =
      realPerturbEval M (perturbedPoly f x y) t := by
    rw [realPerturbEval_apply, eval_perturbedPoly]
  rw [heq]
  exact hball hdist ht0 f hf

/-! ### Perturbed rational constructions, l'Hôpital's rule, and rounding (`main.tex:262–271`) -/

/-- Finiteness condition for a perturbed rational function `fk / gk`: no nonzero monomial in
`fk` is strictly less infinitesimal than the dominant monomial of `gk` (`main.tex:264–265`). -/
def HasFinitePerturbedRatio {k : ℕ} (fk gk : MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ m ∈ fk.support, colexLe (leastInfinitesimalMonomial gk) m

/-- Perturbed rational limit computed by matching the least-infinitesimal monomial of `gk`
in `fk` and `gk` (`main.tex:262–266`, l'Hôpital's rule). -/
noncomputable def perturbedRatioLimit {k : ℕ} (fk gk : MvPolynomial (Fin k) ℝ) : ℝ :=
  fk.coeff (leastInfinitesimalMonomial gk) / leastInfinitesimalCoeff gk

private theorem tendsto_realPerturbEval_div_pow_of_fin {k M : ℕ}
    {fk gk : MvPolynomial (Fin k) ℝ} (hgk : gk ≠ 0)
    (hfin : HasFinitePerturbedRatio fk gk)
    (hMg : gk.totalDegree < M) :
    Filter.Tendsto
      (fun t : ℝ ↦ realPerturbEval M fk t / t ^ (baseWeight M (leastInfinitesimalMonomial gk)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fk.coeff (leastInfinitesimalMonomial gk))) := by
  classical
  set m₀ := leastInfinitesimalMonomial gk
  set w₀ := baseWeight M m₀
  have hm₀_lt : ∀ i : Fin k, m₀ i < M :=
    entry_lt_of_mem_support_of_totalDegree_lt (leastInfinitesimalMonomial_mem_support hgk) hMg
  let g : ℝ → ℝ := fun t ↦
    fk.coeff m₀ + ∑ m ∈ fk.support.erase m₀, fk.coeff m * t ^ (baseWeight M m - w₀)
  have heq :
      (fun t : ℝ ↦ realPerturbEval M fk t / t ^ w₀) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] g := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
    have htw : t ^ w₀ ≠ 0 := pow_ne_zero w₀ (ne_of_gt ht)
    have hsplit : realPerturbEval M fk t =
        fk.coeff m₀ * t ^ w₀ +
          ∑ m ∈ fk.support.erase m₀, fk.coeff m * t ^ (baseWeight M m) := by
      rw [realPerturbEval_eq_sum]
      by_cases hm₀_f : m₀ ∈ fk.support
      · exact (Finset.add_sum_erase _ _ hm₀_f).symm
      · rw [MvPolynomial.notMem_support_iff.mp hm₀_f, zero_mul, zero_add,
          Finset.erase_eq_of_notMem hm₀_f]
    rw [hsplit, add_div, mul_div_cancel_right₀ _ htw, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
    have hm_supp : m ∈ fk.support := (Finset.mem_erase.mp hm).2
    have hcolex : colexLt m₀ m :=
      colexLt_of_colexLe_of_ne (hfin m hm_supp) hm_ne.symm
    have hw_lt : w₀ < baseWeight M m := baseWeight_lt_of_colexLt hm₀_lt hcolex
    have hpow : t ^ (baseWeight M m) = t ^ (baseWeight M m - w₀) * t ^ w₀ := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hw_lt)]
    rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ htw]
  have htend_g : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (fk.coeff m₀)) := by
    have hsum :
        Filter.Tendsto
          (fun t : ℝ ↦ ∑ m ∈ fk.support.erase m₀, fk.coeff m * t ^ (baseWeight M m - w₀))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hterm : ∀ m ∈ fk.support.erase m₀,
          Filter.Tendsto (fun t : ℝ ↦ fk.coeff m * t ^ (baseWeight M m - w₀))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        intro m hm
        have hm_ne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
        have hm_supp : m ∈ fk.support := (Finset.mem_erase.mp hm).2
        have hcolex : colexLt m₀ m :=
          colexLt_of_colexLe_of_ne (hfin m hm_supp) hm_ne.symm
        have hw_lt : w₀ < baseWeight M m := baseWeight_lt_of_colexLt hm₀_lt hcolex
        have hsub_pos : baseWeight M m - w₀ ≠ 0 := Nat.sub_ne_zero_of_lt hw_lt
        have hc : Continuous (fun t : ℝ ↦ t ^ (baseWeight M m - w₀)) := continuous_pow _
        have hpow_t :
            Filter.Tendsto (fun t : ℝ ↦ t ^ (baseWeight M m - w₀))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa [zero_pow hsub_pos] using
            (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hpow_t.const_mul (fk.coeff m)
      have hfin_sum : ∀ (s : Finset (Fin k →₀ ℕ)),
          (∀ m ∈ s, Filter.Tendsto (fun t : ℝ ↦ fk.coeff m * t ^ (baseWeight M m - w₀))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) →
          Filter.Tendsto (fun t : ℝ ↦ ∑ m ∈ s, fk.coeff m * t ^ (baseWeight M m - w₀))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp
        | insert a t hat ih =>
          intro h
          have ha := h a (Finset.mem_insert_self a t)
          have ht' := ih (fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
          simpa [Finset.sum_insert hat] using ha.add ht'
      exact hfin_sum _ hterm
    simpa [g] using (tendsto_const_nhds (x := fk.coeff m₀)).add hsum
  exact htend_g.congr' heq.symm

/-- **l'Hôpital limit theorem for perturbed rational constructions** (`main.tex:262–266`):
if `gk ≠ 0` and `fk` has no nonzero monomial strictly less infinitesimal than the dominant
monomial of `gk`, then `fk(t, t^M, …) / gk(t, t^M, …)` converges as `t → 0⁺` to
`perturbedRatioLimit fk gk`. -/
theorem tendsto_realPerturbEval_div {k M : ℕ} {fk gk : MvPolynomial (Fin k) ℝ}
    (hgk : gk ≠ 0) (hfin : HasFinitePerturbedRatio fk gk)
    (hMg : gk.totalDegree < M) :
    Filter.Tendsto
      (fun t : ℝ ↦ realPerturbEval M fk t / realPerturbEval M gk t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (perturbedRatioLimit fk gk)) := by
  set w₀ := baseWeight M (leastInfinitesimalMonomial gk)
  have hnum := tendsto_realPerturbEval_div_pow_of_fin hgk hfin hMg
  have hden := realPerturbEval_div_pow_tendsto hgk hMg
  have hdiv := hnum.div hden (leastInfinitesimalCoeff_ne_zero hgk)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
  have htw : t ^ w₀ ≠ 0 := pow_ne_zero w₀ (ne_of_gt ht)
  exact div_div_div_cancel_right₀ htw (realPerturbEval M fk t) (realPerturbEval M gk t)

/-- **Square-root rational construction limit** (`main.tex:266–267`): if `gk ≠ 0` and
`HasFinitePerturbedRatio fk gk`, then `√(fk(t, …) / gk(t, …)) → √(perturbedRatioLimit fk gk)`
as `t → 0⁺`. -/
theorem tendsto_sqrt_realPerturbEval_div {k M : ℕ} {fk gk : MvPolynomial (Fin k) ℝ}
    (hgk : gk ≠ 0) (hfin : HasFinitePerturbedRatio fk gk)
    (hMg : gk.totalDegree < M) :
    Filter.Tendsto
      (fun t : ℝ ↦ Real.sqrt (realPerturbEval M fk t / realPerturbEval M gk t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.sqrt (perturbedRatioLimit fk gk))) :=
  (tendsto_realPerturbEval_div hgk hfin hMg).sqrt

/-- **Nearest-integer rounding accuracy** (`main.tex:266–271`): rounding the perturbed rational
limit to the nearest integer stays within distance `1 / 2` of the true limit. -/
theorem abs_sub_round_perturbedRatioLimit_le_half {k : ℕ} (fk gk : MvPolynomial (Fin k) ℝ) :
    |perturbedRatioLimit fk gk - (round (perturbedRatioLimit fk gk) : ℝ)| ≤ 1 / 2 :=
  abs_sub_round (perturbedRatioLimit fk gk)

/-- Nearest-integer rounding accuracy for square-root rational constructions
(`main.tex:266–271`). -/
theorem abs_sub_round_sqrt_perturbedRatioLimit_le_half {k : ℕ} (fk gk : MvPolynomial (Fin k) ℝ) :
    |Real.sqrt (perturbedRatioLimit fk gk) -
      (round (Real.sqrt (perturbedRatioLimit fk gk)) : ℝ)| ≤ 1 / 2 :=
  abs_sub_round (Real.sqrt (perturbedRatioLimit fk gk))

/-- **Prefix stability of perturbed rational limits**: if `g_k ≠ 0` (`k ≤ m`), then extending
`f` and `g` to level `m` leaves `perturbedRatioLimit` unchanged. -/
theorem perturbedRatioLimit_eq_of_truncFin_ne_zero {k m : ℕ} (hk : k ≤ m)
    {fm gm : MvPolynomial (Fin m) ℝ} (hgk : truncFin hk gm ≠ 0) :
    perturbedRatioLimit fm gm = perturbedRatioLimit (truncFin hk fm) (truncFin hk gm) := by
  unfold perturbedRatioLimit
  rw [leastInfinitesimalMonomial_eq_mapDomain_of_truncFin_ne_zero hk hgk,
    ← coeff_truncFin hk fm, leastInfinitesimalCoeff_eq_of_truncFin_ne_zero hk hgk]

/-- Non-degenerate witness verifying early stopping, l'Hôpital rational limit (`3 / 2`), and
nearest-integer rounding (`|3/2 - round(3/2)| ≤ 1/2`) on a degenerate input `x = (0, 0)` where
`f(0, 0) = g(0, 0) = 0`. -/
theorem perturbationScheme_nonvacuity_witness :
    let f : MvPolynomial (Fin 2) ℝ := C 3 * X 0 + C 5 * X 1
    let g : MvPolynomial (Fin 2) ℝ := C 2 * X 0 + C 7 * X 1
    let x : Fin 2 → ℝ := ![0, 0]
    let y : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    perturbedPoly g x (y ∘ Fin.castLE (by omega : 1 ≤ 2)) ≠ 0 ∧
    HasFinitePerturbedRatio (perturbedPoly f x y) (perturbedPoly g x y) ∧
    perturbedRatioLimit (perturbedPoly f x y) (perturbedPoly g x y) = 3 / 2 := by
  intro f g x y
  have hfk1 : perturbedPoly f x (y ∘ Fin.castLE (by omega : 1 ≤ 2)) = C 3 * X (0 : Fin 1) := by
    simp [perturbedPoly, f, x, y]
  have hgk1 : perturbedPoly g x (y ∘ Fin.castLE (by omega : 1 ≤ 2)) = C 2 * X (0 : Fin 1) := by
    simp [perturbedPoly, g, x, y]
  have hgk1_ne : perturbedPoly g x (y ∘ Fin.castLE (by omega : 1 ≤ 2)) ≠ 0 := by
    rw [hgk1]
    intro h0
    have := congrArg (fun p ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℝ)) p) h0
    norm_num at this
  have hfm : perturbedPoly f x y = C 3 * X (0 : Fin 2) + C 5 * X (1 : Fin 2) := by
    simp [perturbedPoly, f, x, y, Fin.sum_univ_two]
  have hmg1 : leastInfinitesimalMonomial (perturbedPoly g x (y ∘ Fin.castLE (by omega : 1 ≤ 2))) =
      Finsupp.single (0 : Fin 1) 1 := by
    rw [hgk1]
    have hmon : (C (2 : ℝ) * X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) =
        monomial (Finsupp.single (0 : Fin 1) 1) 2 := by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon]
    exact leastInfinitesimalMonomial_monomial (by norm_num)
  have hmg : leastInfinitesimalMonomial (perturbedPoly g x y) = Finsupp.single (0 : Fin 2) 1 := by
    have htr : truncFin (by omega : 1 ≤ 2) (perturbedPoly g x y) ≠ 0 := by
      rw [truncFin_perturbedPoly]
      exact hgk1_ne
    rw [leastInfinitesimalMonomial_eq_mapDomain_of_truncFin_ne_zero (by omega : 1 ≤ 2) htr,
      truncFin_perturbedPoly, hmg1, Finsupp.mapDomain_single]
    rfl
  refine ⟨hgk1_ne, ?_, ?_⟩
  · intro m hm
    rw [hmg]
    rw [hfm] at hm
    have hsub : m ∈ (C (3 : ℝ) * X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).support ∪
        (C (5 : ℝ) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).support :=
      MvPolynomial.support_add hm
    have hmon0 : (C (3 : ℝ) * X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
        monomial (Finsupp.single (0 : Fin 2) 1) 3 := by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    have hmon1 : (C (5 : ℝ) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
        monomial (Finsupp.single (1 : Fin 2) 1) 5 := by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    rcases Finset.mem_union.mp hsub with h0 | h1
    · rw [hmon0, MvPolynomial.support_monomial] at h0
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.mem_singleton] at h0
      rw [h0]
      exact colexLe_refl _
    · rw [hmon1, MvPolynomial.support_monomial] at h1
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.mem_singleton] at h1
      rw [h1]
      exact colexLe_of_colexLt (by simpa using colexLt_single_of_lt (by decide : (0 : Fin 2) < 1) 1)
  · have htr : truncFin (by omega : 1 ≤ 2) (perturbedPoly g x y) ≠ 0 := by
      rw [truncFin_perturbedPoly]
      exact hgk1_ne
    rw [perturbedRatioLimit_eq_of_truncFin_ne_zero (by omega : 1 ≤ 2) htr,
      truncFin_perturbedPoly, truncFin_perturbedPoly]
    unfold perturbedRatioLimit
    rw [leastInfinitesimalCoeff_eq_coeff, hmg1, hfk1, hgk1]
    have h1 : (C (3 : ℝ) * X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).coeff
        (Finsupp.single (0 : Fin 1) 1) = 3 := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      simp
    have h2 : (C (2 : ℝ) * X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).coeff
        (Finsupp.single (0 : Fin 1) 1) = 2 := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      simp
    rw [h1, h2]

end Papers.arxiv_1308_1986

end
