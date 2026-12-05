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

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_1308_1986.PerturbationScheme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Vandermonde Factorization & Multivariate Newton Interpolation (`arXiv:1308.1986`, App. A)

Formalizes Appendix A of Geoffrey Irving and Forrest Green, *"A deterministic pseudorandom
perturbation scheme for arbitrary polynomial predicates"* (`arXiv:1308.1986`,
`main.tex:357–409`), reusing `Mathlib.LinearAlgebra.Vandermonde`,
`Mathlib.Algebra.Group.ForwardDiff`, `Mathlib.RingTheory.Polynomial.Pochhammer`, and
`TauCeti.RingTheory.Polynomial.Pochhammer`.

## Main definitions

- `newtonBasisMatrix`, `bidiagU`, `bidiagL`, `prodBidiagU`, `prodBidiagL`, `prodBidiagLInv`:
  the lower-triangular Newton basis evaluation matrix and the bidiagonal factors of the
  `n × n` Vandermonde matrix (`main.tex:366–378`).
- `recDivDiff`: recursive divided differences along nodes `x : Fin n → K`.
- `coordFwdDiff`, `mvFwdDiff`: commuting coordinate forward differences and their multivariate
  iterated composition.
- `mvNewtonBasis`: multivariate falling-factorial Newton basis `∏_i x_i(x_i-1)⋯(x_i-α_i+1)`
  (`main.tex:405`).
- `expandSingleVar`, `expandAllVars`: commuting single-variable Newton-to-monomial expansion
  operators (`main.tex:407–408`).

## Main results

- `newtonBasisMatrix_mul_prodBidiagU`, `prodBidiagL_mul_newtonBasisMatrix`,
  `prodBidiagL_mul_vandermonde`, `vandermonde_eq_prodBidiagLInv_mul_prodBidiagU`,
  `vandermonde_fin4_factorization`: general `n × n` bidiagonal Vandermonde factorization and
  exact `4 × 4` degree-3 specialization (`main.tex:366–376`).
- `factorial_mul_prodBidiagL_is_int`: clearing fractions by `d!` on integer nodes `x_k = k`
  (`main.tex:381–382`).
- `fwdDiff_iter_descPochhammer_eq`, `factorial_dvd_fwdDiff_iter_eval`: Qiaochu Yuan's proof
  that `k! ∣ Δ^k f(x)` for every integer polynomial `f ∈ ℤ[X]` (`main.tex:384–399`).
- `prod_factorial_dvd_mvFwdDiff_eval`: multivariate integrality
  `∏_i α_i! ∣ (Δ₁^{α₁} ⋯ Δ_k^{α_k} f)(x)` (`main.tex:401–402`).
- `mvPolynomial_eq_sum_mvNewtonBasis`, `eq_zero_iff_eval_easyCorner_eq_zero`: exact
  multivariate Newton interpolation and zero detection on the easy corner `easyCorner k d`
  (`main.tex:170–173, 400–408`).
- `expandSingleVar_comm`: single-variable Newton-to-monomial expansion operators commute
  (`main.tex:407–408`).
-/

public section

namespace Papers.arxiv_1308_1986

open Matrix MvPolynomial

/-! ### General `n × n` Vandermonde bidiagonal factorization (`main.tex:366–378`) -/

/-- Lower-triangular Newton basis evaluation matrix `N_{i, j} = ∏_{r < j} (x_i - x_r)`. -/
def newtonBasisMatrix {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < j.val), (x i - x r)

/-- Upper bidiagonal Newton-to-monomial factor `U_{k+1}` (`0`-indexed `k`): `1` on the diagonal
and `x_{i - k}` at `(i, i + 1)` for `k ≤ i` (`main.tex:372–374`). -/
def bidiagU {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (k : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if h : j.val = i.val + 1 ∧ k ≤ i.val then x ⟨i.val - k, by omega⟩
    else 0

/-- Product `U_1 · U_2 ⋯ U_m` of the first `m` upper bidiagonal factors. -/
def prodBidiagU {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | m + 1 => prodBidiagU x m * bidiagU x m

private def interMatrixQ {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (m : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.val < m then x i ^ j.val
    else x i ^ m * ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < j.val - m), (x i - x r)

private theorem interMatrixQ_zero {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    interMatrixQ x 0 = newtonBasisMatrix x := by
  ext i j
  simp [interMatrixQ, newtonBasisMatrix]

private theorem interMatrixQ_last {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    interMatrixQ x (n - 1) = Matrix.vandermonde x := by
  ext i j
  simp only [interMatrixQ, Matrix.of_apply, Matrix.vandermonde_apply]
  split_ifs with hlt
  · rfl
  · have hj : j.val = n - 1 := by omega
    have hfilt : Finset.univ.filter (fun r : Fin n ↦ r.val < j.val - (n - 1)) = ∅ := by
      ext r
      simp [hj]
    rw [hfilt, Finset.prod_empty, mul_one, hj]

private theorem interMatrixQ_mul_bidiagU {n : ℕ} {R : Type*} [CommRing R]
    (x : Fin n → R) (m : ℕ) :
    interMatrixQ x m * bidiagU x m = interMatrixQ x (m + 1) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hj : j.val ≤ m
  · have hcol : ∀ l : Fin n, bidiagU x m l j = if l = j then 1 else 0 := by
      intro l
      simp only [bidiagU, Matrix.of_apply]
      by_cases hlj : l = j
      · simp [hlj]
      · have hnot : ¬ (j.val = l.val + 1 ∧ m ≤ l.val) := by omega
        simp [hlj, hnot]
    simp_rw [hcol]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one, interMatrixQ, Matrix.of_apply]
      by_cases hjlt : j.val < m
      · have hjlt' : j.val < m + 1 := Nat.lt_succ_of_lt hjlt
        simp [hjlt, hjlt']
      · have hjeq : j.val = m := by omega
        simp [hjeq]
    · intro l _ hlj
      simp [hlj]
    · intro hnot
      exact (hnot (Finset.mem_univ j)).elim
  · have hj_gt : m < j.val := lt_of_not_ge hj
    let jPrev : Fin n := ⟨j.val - 1, by omega⟩
    have hjPrev_ne : jPrev ≠ j := fun h ↦ by
      have := congrArg Fin.val h
      simp [jPrev] at this
      omega
    have hsum :
        (∑ l : Fin n, interMatrixQ x m i l * bidiagU x m l j) =
          interMatrixQ x m i j * bidiagU x m j j +
            interMatrixQ x m i jPrev * bidiagU x m jPrev j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjPrev_ne, Finset.mem_univ jPrev⟩)]
      have hrest :
          ∑ l ∈ (Finset.univ.erase j).erase jPrev, interMatrixQ x m i l * bidiagU x m l j = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hljp : l ≠ jPrev := (Finset.mem_erase.mp hl).1
        have hnot : ¬ (j.val = l.val + 1 ∧ m ≤ l.val) := by
          rintro ⟨heq, _⟩
          exact hljp (Fin.ext (by simp [jPrev]; omega))
        simp [bidiagU, hlj, hnot]
      rw [hrest, add_zero]
    rw [hsum]
    have hUjj : bidiagU x m j j = 1 := by simp [bidiagU]
    have hUjp : bidiagU x m jPrev j = x ⟨j.val - 1 - m, by omega⟩ := by
      have hcond : j.val = jPrev.val + 1 ∧ m ≤ jPrev.val := by
        simp [jPrev]
        omega
      simp only [bidiagU, Matrix.of_apply, hjPrev_ne, ↓reduceIte, hcond]
      rfl
    rw [hUjj, hUjp, mul_one]
    have hQ1 : interMatrixQ x m i j =
        x i ^ m * ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < j.val - m), (x i - x r) := by
      simp [interMatrixQ, not_lt_of_gt hj_gt]
    have hQ2 : interMatrixQ x m i jPrev =
        x i ^ m * ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < j.val - (m + 1)),
          (x i - x r) := by
      have hnotlt : ¬ jPrev.val < m := by simp [jPrev]; omega
      have hsub : jPrev.val - m = j.val - (m + 1) := by simp [jPrev]; omega
      simp [interMatrixQ, hnotlt, hsub]
    rw [hQ1, hQ2]
    let piv : Fin n := ⟨j.val - (m + 1), by omega⟩
    have hpiv_notMem : piv ∉ Finset.univ.filter (fun r : Fin n ↦ r.val < j.val - (m + 1)) := by
      simp [piv]
    have hfilt_eq :
        Finset.univ.filter (fun r : Fin n ↦ r.val < j.val - m) =
          insert piv (Finset.univ.filter (fun r : Fin n ↦ r.val < j.val - (m + 1))) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, piv]
      constructor
      · intro hr
        by_cases hlt : r.val < j.val - (m + 1)
        · exact Or.inr hlt
        · left
          apply Fin.ext
          change r.val = j.val - (m + 1)
          omega
      · rintro (rfl | hlt)
        · change j.val - (m + 1) < j.val - m
          omega
        · omega
    have hSubEq : (⟨j.val - 1 - m, by omega⟩ : Fin n) = piv := by
      apply Fin.ext
      change j.val - 1 - m = j.val - (m + 1)
      omega
    rw [hfilt_eq, Finset.prod_insert hpiv_notMem, hSubEq]
    have hnotlt' : ¬ j.val < m + 1 := by omega
    simp only [interMatrixQ, Matrix.of_apply, hnotlt', ↓reduceIte]
    rw [pow_succ]
    ring

/-- **Upper bidiagonal Vandermonde factorization over any `CommRing`** (`main.tex:372–375`):
`newtonBasisMatrix x * (U_1 ⋯ U_{n-1}) = Matrix.vandermonde x`. -/
theorem newtonBasisMatrix_mul_prodBidiagU {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    newtonBasisMatrix x * prodBidiagU x (n - 1) = Matrix.vandermonde x := by
  have hstep : ∀ m : ℕ, newtonBasisMatrix x * prodBidiagU x m = interMatrixQ x m := by
    intro m
    induction m with
    | zero =>
      simp [prodBidiagU, interMatrixQ_zero]
    | succ m ih =>
      rw [prodBidiagU, ← Matrix.mul_assoc, ih, interMatrixQ_mul_bidiagU]
  rw [hstep (n - 1), interMatrixQ_last]

/-- Lower bidiagonal divided-difference factor `L_{k+1}` (`0`-indexed `k`): identity on rows
`i ≤ k`, and row `i > k` has `(x_{i-(k+1)} - x_i)⁻¹` at `(i, i - 1)` and
`(x_i - x_{i-(k+1)})⁻¹` at `(i, i)` (`main.tex:369–371`). -/
noncomputable def bidiagL {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) (k : ℕ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if h : k + 1 ≤ i.val then
      if i = j then (x i - x ⟨i.val - (k + 1), by omega⟩)⁻¹
      else if j.val + 1 = i.val then (x ⟨i.val - (k + 1), by omega⟩ - x i)⁻¹
      else 0
    else if i = j then 1 else 0

/-- Product `L_m ⋯ L_2 · L_1` of the first `m` lower bidiagonal divided-difference matrices. -/
noncomputable def prodBidiagL {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) :
    ℕ → Matrix (Fin n) (Fin n) K
  | 0 => 1
  | m + 1 => bidiagL x m * prodBidiagL x m

/-- Product `L_1⁻¹ · L_2⁻¹ ⋯ L_m⁻¹` matching the order in eq. `(1)` (`main.tex:369–371`). -/
noncomputable def prodBidiagLInv {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) :
    ℕ → Matrix (Fin n) (Fin n) K
  | 0 => 1
  | m + 1 => prodBidiagLInv x m * (bidiagL x m)⁻¹

/-- Recursive divided difference `f[x_a, …, x_{a+k}]` on nodes `x : Fin n → K`. -/
noncomputable def recDivDiff {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) (f : Fin n → K) :
    ℕ → ℕ → K
  | 0, a => if h : a < n then f ⟨a, h⟩ else 0
  | k + 1, a =>
    if h : a + k + 1 < n then
      (recDivDiff x f k (a + 1) - recDivDiff x f k a) /
        (x ⟨a + k + 1, h⟩ - x ⟨a, by omega⟩)
    else 0

private theorem bidiagL_mulVec {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) (k : ℕ)
    (v : Fin n → K) (i : Fin n) :
    (bidiagL x k *ᵥ v) i =
      if h : k + 1 ≤ i.val then
        (v i - v ⟨i.val - 1, by omega⟩) / (x i - x ⟨i.val - (k + 1), by omega⟩)
      else v i := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : k + 1 ≤ i.val
  · simp only [h, ↓reduceDIte]
    let iPrev : Fin n := ⟨i.val - 1, by omega⟩
    have hiPrev_ne : iPrev ≠ i := fun heq ↦ by
      have := congrArg Fin.val heq
      simp [iPrev] at this
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hiPrev_ne, Finset.mem_univ iPrev⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase iPrev, bidiagL x k i j * v j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1.symm
      have hjip : j ≠ iPrev := (Finset.mem_erase.mp hj).1
      have hnot : j.val + 1 ≠ i.val := fun heq ↦ hjip (Fin.ext (by simp [iPrev]; omega))
      simp only [bidiagL, Matrix.of_apply, h, ↓reduceDIte, hji, ↓reduceIte, hnot, zero_mul]
    rw [hrest, add_zero]
    have hLii : bidiagL x k i i = (x i - x ⟨i.val - (k + 1), by omega⟩)⁻¹ := by
      simp only [bidiagL, Matrix.of_apply, h, ↓reduceDIte, ↓reduceIte]
    have hLip : bidiagL x k i iPrev = (x ⟨i.val - (k + 1), by omega⟩ - x i)⁻¹ := by
      have hprev : iPrev.val + 1 = i.val := by simp [iPrev]; omega
      simp only [bidiagL, Matrix.of_apply, h, ↓reduceDIte, hiPrev_ne.symm, ↓reduceIte, hprev]
    rw [hLii, hLip]
    have hneg : x ⟨i.val - (k + 1), by omega⟩ - x i = -(x i - x ⟨i.val - (k + 1), by omega⟩) := by
      ring
    rw [hneg, inv_neg, div_eq_mul_inv]
    ring
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp only [bidiagL, Matrix.of_apply, h, ↓reduceDIte, ↓reduceIte, one_mul]
    · intro j _ hji
      simp only [bidiagL, Matrix.of_apply, h, ↓reduceDIte, hji.symm, ↓reduceIte, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim

/-- Applying `L_m ⋯ L_1` to a value vector `f` computes the table of recursive divided
differences (`main.tex:380–381`). -/
theorem prodBidiagL_mulVec_eq_recDivDiff {n : ℕ} {K : Type*} [Field K] (x : Fin n → K)
    (f : Fin n → K) (m : ℕ) (i : Fin n) :
    (prodBidiagL x m *ᵥ f) i =
      if i.val < m then recDivDiff x f i.val 0 else recDivDiff x f m (i.val - m) := by
  induction m generalizing i with
  | zero =>
    simp [prodBidiagL, recDivDiff, i.isLt]
  | succ m ih =>
    rw [prodBidiagL, ← Matrix.mulVec_mulVec, bidiagL_mulVec]
    by_cases h : m + 1 ≤ i.val
    · have hnotlt : ¬ i.val < m + 1 := not_lt_of_ge h
      simp only [h, ↓reduceDIte, hnotlt, ↓reduceIte]
      have hi1 : ¬ i.val < m := by omega
      have hi2 : ¬ (⟨i.val - 1, by omega⟩ : Fin n).val < m := by simp; omega
      rw [ih i, ih ⟨i.val - 1, by omega⟩]
      simp only [hi1, hi2, ↓reduceIte]
      have ha_lt : i.val - (m + 1) + m + 1 < n := by omega
      have hidx1 : (⟨i.val - (m + 1) + m + 1, ha_lt⟩ : Fin n) = i := by
        apply Fin.ext
        change i.val - (m + 1) + m + 1 = i.val
        omega
      have hidx2 : i.val - m = i.val - (m + 1) + 1 := by omega
      have hidx3 : (⟨i.val - 1, by omega⟩ : Fin n).val - m = i.val - (m + 1) := by simp; omega
      rw [recDivDiff]
      simp only [ha_lt, ↓reduceDIte, hidx1, hidx2, hidx3]
    · have hlt : i.val < m + 1 := lt_of_not_ge h
      simp only [h, ↓reduceDIte, hlt, ↓reduceIte]
      rw [ih i]
      by_cases him : i.val < m
      · simp [him]
      · have heq : i.val = m := by omega
        simp [heq]

/-- At `m = n - 1`, `(L_{n-1} ⋯ L_1 *ᵥ f)_i = f[x_0, …, x_i]` for every `i : Fin n`. -/
theorem prodBidiagL_last_mulVec {n : ℕ} {K : Type*} [Field K] (x : Fin n → K)
    (f : Fin n → K) (i : Fin n) :
    (prodBidiagL x (n - 1) *ᵥ f) i = recDivDiff x f i.val 0 := by
  rw [prodBidiagL_mulVec_eq_recDivDiff]
  by_cases h : i.val < n - 1
  · simp [h]
  · have heq : i.val = n - 1 := by omega
    simp [heq]

private theorem recDivDiff_const {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) (c : K)
    {k a : ℕ} (hk : 1 ≤ k) :
    recDivDiff x (fun _ ↦ c) k a = 0 := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [recDivDiff]
    split_ifs with hlt
    · cases k with
      | zero =>
        simp [recDivDiff, hlt, show a < n by omega]
      | succ k' =>
        rw [ih (Nat.succ_le_succ (Nat.zero_le _)), ih (Nat.succ_le_succ (Nat.zero_le _))]
        simp
    · rfl

private theorem recDivDiff_mul_linear {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) (g : Fin n → K) (c : K) :
    ∀ k a (ha : a + k < n),
      (recDivDiff x (fun i ↦ (x i - c) * g i) k a =
        (x ⟨a + k, ha⟩ - c) * recDivDiff x g k a +
          (if k = 0 then 0 else recDivDiff x g (k - 1) a)) ∧
      (recDivDiff x (fun i ↦ (x i - c) * g i) k a =
        (x ⟨a, by omega⟩ - c) * recDivDiff x g k a +
          (if k = 0 then 0 else recDivDiff x g (k - 1) (a + 1))) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    simp [recDivDiff]
  | succ k ih =>
    intro a ha
    have ha' : a + k + 1 < n := by omega
    have hdiff_ne : x ⟨a + k + 1, ha'⟩ - x ⟨a, by omega⟩ ≠ 0 := by
      intro h0
      have heq := hx (sub_eq_zero.mp h0)
      have := congrArg Fin.val heq
      simp at this
      omega
    have h1 := (ih (a + 1) (by omega)).1
    have h2 := (ih a (by omega)).2
    have hstep :
        recDivDiff x (fun i ↦ (x i - c) * g i) (k + 1) a =
          ((x ⟨a + k + 1, ha'⟩ - c) * recDivDiff x g k (a + 1) -
            (x ⟨a, by omega⟩ - c) * recDivDiff x g k a) /
          (x ⟨a + k + 1, ha'⟩ - x ⟨a, by omega⟩) := by
      rw [recDivDiff]
      simp only [ha', ↓reduceDIte]
      have hidx : (⟨a + 1 + k, by omega⟩ : Fin n) = ⟨a + k + 1, ha'⟩ := by
        apply Fin.ext
        change a + 1 + k = a + k + 1
        omega
      rw [h1, h2, hidx]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        ring
    have hrec_g : recDivDiff x g (k + 1) a =
        (recDivDiff x g k (a + 1) - recDivDiff x g k a) /
          (x ⟨a + k + 1, ha'⟩ - x ⟨a, by omega⟩) := by
      rw [recDivDiff]
      simp only [ha', ↓reduceDIte]
    have hidx_top : (⟨a + (k + 1), ha⟩ : Fin n) = ⟨a + k + 1, ha'⟩ := by
      apply Fin.ext
      change a + (k + 1) = a + k + 1
      omega
    constructor
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hstep, hrec_g, hidx_top]
      field_simp [hdiff_ne]
      ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hstep, hrec_g]
      field_simp [hdiff_ne]
      ring

private theorem recDivDiff_newton_col {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) (j : Fin n) :
    ∀ r k, r ≤ j.val → r + k < n →
      recDivDiff x (fun i ↦
        ∏ s ∈ Finset.univ.filter (fun s : Fin n ↦ r ≤ s.val ∧ s.val < j.val), (x i - x s)) k r =
      if r + k = j.val then 1 else 0 := by
  intro r k hr hrk
  induction k generalizing r with
  | zero =>
    have hlt : r < n := by omega
    rw [recDivDiff]
    simp only [hlt, ↓reduceDIte]
    by_cases h : r = j.val
    · have hfilt : Finset.univ.filter (fun s : Fin n ↦ r ≤ s.val ∧ s.val < j.val) = ∅ := by
        ext s
        simp [h]
      rw [hfilt, Finset.prod_empty]
      simp [h]
    · have hrlt : r < j.val := lt_of_le_of_ne hr h
      have hmem : (⟨r, hlt⟩ : Fin n) ∈
          Finset.univ.filter (fun s : Fin n ↦ r ≤ s.val ∧ s.val < j.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hrlt⟩
      have hzero :
          ∏ s ∈ Finset.univ.filter (fun s : Fin n ↦ r ≤ s.val ∧ s.val < j.val),
            (x ⟨r, hlt⟩ - x s) = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      rw [hzero]
      simp [h]
  | succ k ih =>
    by_cases h : r = j.val
    · have hfilt : Finset.univ.filter (fun s : Fin n ↦ r ≤ s.val ∧ s.val < j.val) = ∅ := by
        ext s
        simp [h]
      have hfn : (fun i : Fin n ↦
          ∏ s ∈ Finset.univ.filter (fun s : Fin n ↦ r ≤ s.val ∧ s.val < j.val), (x i - x s)) =
          fun _ ↦ (1 : K) := by
        ext i
        rw [hfilt, Finset.prod_empty]
      rw [hfn, recDivDiff_const x 1 (Nat.succ_le_succ (Nat.zero_le _))]
      have hne : r + (k + 1) ≠ j.val := by omega
      simp [hne]
    · have hrlt : r < j.val := lt_of_le_of_ne hr h
      let rFin : Fin n := ⟨r, by omega⟩
      have hnotMem : rFin ∉ Finset.univ.filter
          (fun s : Fin n ↦ r + 1 ≤ s.val ∧ s.val < j.val) := by
        simp [rFin]
      have hfilt_eq :
          Finset.univ.filter (fun s : Fin n ↦ r ≤ s.val ∧ s.val < j.val) =
            insert rFin (Finset.univ.filter (fun s : Fin n ↦ r + 1 ≤ s.val ∧ s.val < j.val)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hs1, hs2⟩
          by_cases hsr : r + 1 ≤ s.val
          · exact Or.inr ⟨hsr, hs2⟩
          · left
            apply Fin.ext
            dsimp only [rFin]
            omega
        · rintro (rfl | ⟨hs1, hs2⟩)
          · exact ⟨le_rfl, hrlt⟩
          · exact ⟨by omega, hs2⟩
      have hfn : (fun i : Fin n ↦
          ∏ s ∈ Finset.univ.filter (fun s : Fin n ↦ r ≤ s.val ∧ s.val < j.val), (x i - x s)) =
          fun i : Fin n ↦ (x i - x rFin) *
            ∏ s ∈ Finset.univ.filter (fun s : Fin n ↦ r + 1 ≤ s.val ∧ s.val < j.val),
              (x i - x s) := by
        ext i
        rw [hfilt_eq, Finset.prod_insert hnotMem]
      rw [hfn]
      have hpeel := (recDivDiff_mul_linear hx
        (fun i : Fin n ↦ ∏ s ∈ Finset.univ.filter
          (fun s : Fin n ↦ r + 1 ≤ s.val ∧ s.val < j.val), (x i - x s))
        (x rFin) (k + 1) r hrk).2
      rw [hpeel]
      have hzero : x ⟨r, by omega⟩ - x rFin = 0 := sub_self _
      rw [hzero, zero_mul, zero_add]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hih := ih (r + 1) (by omega) (by omega)
      have heq_iff : (r + 1 + k = j.val) ↔ (r + (k + 1) = j.val) := by omega
      simpa [heq_iff] using hih

/-- **Lower bidiagonal inversion of the Newton basis matrix**: for pairwise distinct nodes `x`,
`(L_{n-1} ⋯ L_1) * newtonBasisMatrix x = 1`. -/
theorem prodBidiagL_mul_newtonBasisMatrix {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) :
    prodBidiagL x (n - 1) * newtonBasisMatrix x = 1 := by
  ext i j
  have hcol : (prodBidiagL x (n - 1) * newtonBasisMatrix x) i j =
      (prodBidiagL x (n - 1) *ᵥ fun r ↦ newtonBasisMatrix x r j) i := rfl
  rw [hcol, prodBidiagL_last_mulVec]
  have hfn : (fun r : Fin n ↦ newtonBasisMatrix x r j) =
      fun r : Fin n ↦ ∏ s ∈ Finset.univ.filter (fun s : Fin n ↦ 0 ≤ s.val ∧ s.val < j.val),
        (x r - x s) := by
    ext r
    simp [newtonBasisMatrix]
  rw [hfn, recDivDiff_newton_col hx j 0 i.val (Nat.zero_le _) (by simp)]
  simp only [zero_add, Matrix.one_apply]
  have hiff : i.val = j.val ↔ i = j := Fin.ext_iff.symm
  simp [hiff]

/-- **General `n × n` Vandermonde LU/bidiagonal identity (`main.tex:366–378`)**:
`(L_{n-1} ⋯ L_1) * V(x) = U_1 ⋯ U_{n-1}`. -/
theorem prodBidiagL_mul_vandermonde {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) :
    prodBidiagL x (n - 1) * Matrix.vandermonde x = prodBidiagU x (n - 1) := by
  rw [← newtonBasisMatrix_mul_prodBidiagU, ← Matrix.mul_assoc,
    prodBidiagL_mul_newtonBasisMatrix hx, Matrix.one_mul]

/-- Each lower bidiagonal factor `bidiagL x k` is invertible for pairwise distinct nodes `x`. -/
theorem isUnit_bidiagL {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) (k : ℕ) :
    IsUnit (bidiagL x k) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have htri : (bidiagL x k).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hnot : j.val + 1 ≠ i.val := by omega
    simp [bidiagL, hne, hnot]
  rw [Matrix.det_of_isLowerTriangular (bidiagL x k) htri]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  simp only [bidiagL, Matrix.of_apply, ↓reduceIte]
  split_ifs with h
  · refine inv_ne_zero (sub_ne_zero.mpr fun heq ↦ ?_)
    have := congrArg Fin.val (hx heq)
    simp at this
    omega
  · exact one_ne_zero

private theorem prodBidiagLInv_mul_prodBidiagL {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) (m : ℕ) :
    prodBidiagLInv x m * prodBidiagL x m = 1 := by
  induction m with
  | zero =>
    simp [prodBidiagLInv, prodBidiagL]
  | succ m ih =>
    have hdet : IsUnit (bidiagL x m).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bidiagL hx m)
    rw [prodBidiagLInv, prodBidiagL, Matrix.mul_assoc,
      ← Matrix.mul_assoc (bidiagL x m)⁻¹ (bidiagL x m),
      Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul, ih]

/-- **General `n × n` explicit Vandermonde bidiagonal factorization (`main.tex:366–376`)**:
`V(x) = (L_1⁻¹ · L_2⁻¹ ⋯ L_{n-1}⁻¹) * (U_1 · U_2 ⋯ U_{n-1})`. -/
theorem vandermonde_eq_prodBidiagLInv_mul_prodBidiagU {n : ℕ} {K : Type*} [Field K]
    {x : Fin n → K} (hx : Function.Injective x) :
    Matrix.vandermonde x = prodBidiagLInv x (n - 1) * prodBidiagU x (n - 1) := by
  calc Matrix.vandermonde x
      = 1 * Matrix.vandermonde x := (Matrix.one_mul _).symm
    _ = (prodBidiagLInv x (n - 1) * prodBidiagL x (n - 1)) * Matrix.vandermonde x := by
        rw [prodBidiagLInv_mul_prodBidiagL hx]
    _ = prodBidiagLInv x (n - 1) * (prodBidiagL x (n - 1) * Matrix.vandermonde x) :=
        Matrix.mul_assoc _ _ _
    _ = prodBidiagLInv x (n - 1) * prodBidiagU x (n - 1) := by
        rw [prodBidiagL_mul_vandermonde hx]

/-- **Degree-3 (`4 × 4`) Vandermonde factorization matching eq. `(1)` entry-for-entry**
(`main.tex:366–376`). -/
theorem vandermonde_fin4_factorization {K : Type*} [Field K] {x : Fin 4 → K}
    (hx : Function.Injective x) :
    Matrix.vandermonde x =
      (bidiagL x 0)⁻¹ * (bidiagL x 1)⁻¹ * (bidiagL x 2)⁻¹ *
        bidiagU x 0 * bidiagU x 1 * bidiagU x 2 := by
  have h := vandermonde_eq_prodBidiagLInv_mul_prodBidiagU hx
  simpa [prodBidiagLInv, prodBidiagU, Matrix.mul_assoc] using h

/-- **Clearing denominators by `d!` on consecutive integer nodes `x_i = i`** (`main.tex:381–382`):
for `x i = (i : ℚ)` on `Fin (d + 1)`, every entry of `d! • (L_d ⋯ L_1)` is an integer. -/
theorem factorial_mul_prodBidiagL_is_int (d : ℕ) :
    ∀ m ≤ d, ∃ M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ,
      ((m.factorial : ℚ) • prodBidiagL (fun i : Fin (d + 1) ↦ (i.val : ℚ)) m) =
        M.map (Int.castRingHom ℚ) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    ext i j
    simp [prodBidiagL, Matrix.one_apply]
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hm) with ⟨M, hM⟩
    let Bm : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
      Matrix.of fun i j ↦
        if m + 1 ≤ i.val then
          if i = j then 1
          else if j.val + 1 = i.val then -1
          else 0
        else if i = j then (m + 1 : ℤ) else 0
    have hBm : ((m + 1 : ℚ) • bidiagL (fun i : Fin (d + 1) ↦ (i.val : ℚ)) m) =
        Bm.map (Int.castRingHom ℚ) := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, bidiagL, Matrix.of_apply, Matrix.map_apply, Bm,
        Int.coe_castRingHom]
      split_ifs with h1 h2 h3
      · have hdiff : (i.val : ℚ) - ((i.val - (m + 1) : ℕ) : ℚ) = (m + 1 : ℚ) := by
          have : (i.val - (m + 1)) + (m + 1) = i.val := Nat.sub_add_cancel h1
          have hcast : ((i.val - (m + 1) : ℕ) : ℚ) + (m + 1 : ℚ) = (i.val : ℚ) := by
            exact_mod_cast this
          linarith
        rw [hdiff, mul_inv_cancel₀ (by positivity)]
        norm_num
      · have hdiff : ((i.val - (m + 1) : ℕ) : ℚ) - (i.val : ℚ) = -((m + 1 : ℚ)) := by
          have : (i.val - (m + 1)) + (m + 1) = i.val := Nat.sub_add_cancel h1
          have hcast : ((i.val - (m + 1) : ℕ) : ℚ) + (m + 1 : ℚ) = (i.val : ℚ) := by
            exact_mod_cast this
          linarith
        rw [hdiff, inv_neg, mul_neg, mul_inv_cancel₀ (by positivity)]
        norm_num
      · simp
      · push_cast; ring
      · simp
    refine ⟨Bm * M, ?_⟩
    have hfac : (((m + 1).factorial : ℕ) : ℚ) = ((m.factorial : ℕ) : ℚ) * ((m + 1 : ℚ)) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [prodBidiagL, hfac, mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, hBm, hM,
      Matrix.map_mul]

/-! ### Univariate forward-difference integrality (`main.tex:384–399`) -/

/-- Exact Newton-basis iterated forward difference identity (`main.tex:394–398`), built on
`TauCeti.fwdDiff_iter_descPochhammer_eval`:
`Δ^k (x(x-1)⋯(x-(n-1))) = k! · C(n, n - k) · x(x-1)⋯(x-(n-k-1))` for `k ≤ n`. -/
theorem fwdDiff_iter_descPochhammer_eq {n k : ℕ} (hk : k ≤ n) (x : ℤ) :
    ((fwdDiff (1 : ℤ))^[k] (fun t : ℤ ↦ (descPochhammer ℤ n).eval t)) x =
      ((k.factorial * n.choose (n - k) : ℕ) : ℤ) * (descPochhammer ℤ (n - k)).eval x := by
  have h := congrFun (TauCeti.fwdDiff_iter_descPochhammer_eval (R := ℤ) n k) x
  rw [h, Nat.choose_symm hk, ← Nat.descFactorial_eq_factorial_mul_choose]

/-- For `k > n`, the `k`-th forward difference of `descPochhammer ℤ n` vanishes identically. -/
theorem fwdDiff_iter_descPochhammer_eq_zero_of_lt {n k : ℕ} (hk : n < k) (x : ℤ) :
    ((fwdDiff (1 : ℤ))^[k] (fun t : ℤ ↦ (descPochhammer ℤ n).eval t)) x = 0 := by
  have h := congrFun (TauCeti.fwdDiff_iter_descPochhammer_eval (R := ℤ) n k) x
  rw [h, Nat.descFactorial_eq_zero_iff_lt.mpr hk]
  simp

/-- **Divisibility of forward differences of integer polynomials (Qiaochu Yuan,
`main.tex:384–399`)**: for every `f ∈ ℤ[X]`, every `k : ℕ`, and every `x : ℤ`,
`k! ∣ Δ^k f(x)` in `ℤ`. -/
theorem factorial_dvd_fwdDiff_iter_eval (f : Polynomial ℤ) (k : ℕ) (x : ℤ) :
    ((k.factorial : ℕ) : ℤ) ∣ ((fwdDiff (1 : ℤ))^[k] (fun t : ℤ ↦ f.eval t)) x := by
  have hpow : ∀ m : ℕ, ((k.factorial : ℕ) : ℤ) ∣
      ((fwdDiff (1 : ℤ))^[k] (fun t : ℤ ↦ t ^ m)) x := by
    intro m
    have hexp : (fun t : ℤ ↦ t ^ m) =
        ∑ j ∈ Finset.range (m + 1),
          ((m.stirlingSecond j : ℕ) : ℤ) • (fun t : ℤ ↦ (descPochhammer ℤ j).eval t) := by
      ext t
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval (R := ℤ) m t
    rw [hexp, fwdDiff_iter_finsetSum, Finset.sum_apply]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hkj : k ≤ j
    · rw [fwdDiff_iter_descPochhammer_eq hkj x]
      refine dvd_mul_of_dvd_right ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      rw [Nat.cast_mul]
      exact dvd_mul_right _ _
    · rw [fwdDiff_iter_descPochhammer_eq_zero_of_lt (lt_of_not_ge hkj) x, mul_zero]
      exact dvd_zero _
  have hf : (fun t : ℤ ↦ f.eval t) =
      ∑ m ∈ f.support, f.coeff m • (fun t : ℤ ↦ t ^ m) := by
    ext t
    rw [Polynomial.eval_eq_sum]
    simp [Polynomial.sum_def, Finset.sum_apply]
  rw [hf, fwdDiff_iter_finsetSum, Finset.sum_apply]
  refine Finset.dvd_sum fun m _ ↦ ?_
  rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_of_dvd_right (hpow m) _

/-! ### Multivariate forward differences & easy-corner interpolation (`main.tex:400–408`) -/

/-- Single-coordinate forward difference `(Δ_i f)(x) = f(x + e_i) - f(x)`. -/
def coordFwdDiff {k : ℕ} {G : Type*} [AddCommGroup G] (i : Fin k)
    (f : (Fin k → ℤ) → G) : (Fin k → ℤ) → G :=
  fun x ↦ f (Function.update x i (x i + 1)) - f x

/-- Evaluation formula for `coordFwdDiff`. -/
theorem coordFwdDiff_apply {k : ℕ} {G : Type*} [AddCommGroup G] (i : Fin k)
    (f : (Fin k → ℤ) → G) (x : Fin k → ℤ) :
    coordFwdDiff i f x = f (Function.update x i (x i + 1)) - f x := by
  rfl

/-- Additivity of `coordFwdDiff`. -/
theorem coordFwdDiff_add {k : ℕ} {G : Type*} [AddCommGroup G] (i : Fin k)
    (f g : (Fin k → ℤ) → G) :
    coordFwdDiff i (f + g) = coordFwdDiff i f + coordFwdDiff i g := by
  ext x
  simp only [coordFwdDiff_apply, Pi.add_apply]
  abel

/-- Scalar linearity of `coordFwdDiff`. -/
theorem coordFwdDiff_smul {k : ℕ} {R G : Type*} [Ring R] [AddCommGroup G] [Module R G]
    (i : Fin k) (r : R) (f : (Fin k → ℤ) → G) :
    coordFwdDiff i (r • f) = r • coordFwdDiff i f := by
  ext x
  simp only [coordFwdDiff_apply, Pi.smul_apply, smul_sub]

/-- Coordinate forward differences in different coordinates commute. -/
theorem coordFwdDiff_comm {k : ℕ} {G : Type*} [AddCommGroup G] (i j : Fin k)
    (f : (Fin k → ℤ) → G) :
    coordFwdDiff i (coordFwdDiff j f) = coordFwdDiff j (coordFwdDiff i f) := by
  ext x
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [coordFwdDiff_apply]
    have h1 : Function.update (Function.update x i (x i + 1)) j
        (Function.update x i (x i + 1) j + 1) =
        Function.update (Function.update x j (x j + 1)) i
          (Function.update x j (x j + 1) i + 1) := by
      rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij,
        Function.update_comm hij]
    rw [h1]
    abel

/-- Multivariate iterated forward difference `Δ_0^{α_0} ⋯ Δ_{k-1}^{α_{k-1}} f`. -/
def mvFwdDiff {k : ℕ} {G : Type*} [AddCommGroup G] (α : Fin k → ℕ)
    (f : (Fin k → ℤ) → G) : (Fin k → ℤ) → G :=
  (List.finRange k).foldr (fun i acc ↦ (coordFwdDiff i)^[α i] acc) f

private theorem coordFwdDiff_iter_add {k : ℕ} {G : Type*} [AddCommGroup G] (i : Fin k) (n : ℕ)
    (f g : (Fin k → ℤ) → G) :
    (coordFwdDiff i)^[n] (f + g) = (coordFwdDiff i)^[n] f + (coordFwdDiff i)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, coordFwdDiff_add]
    exact ih _ _

private theorem coordFwdDiff_iter_smul {k : ℕ} {R G : Type*} [Ring R] [AddCommGroup G]
    [Module R G] (i : Fin k) (n : ℕ) (r : R) (f : (Fin k → ℤ) → G) :
    (coordFwdDiff i)^[n] (r • f) = r • (coordFwdDiff i)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, coordFwdDiff_smul]
    exact ih _

private theorem mvFwdDiff_fold_add {k : ℕ} {G : Type*} [AddCommGroup G] (α : Fin k → ℕ) :
    ∀ (l : List (Fin k)) (f g : (Fin k → ℤ) → G),
      l.foldr (fun i acc ↦ (coordFwdDiff i)^[α i] acc) (f + g) =
        l.foldr (fun i acc ↦ (coordFwdDiff i)^[α i] acc) f +
          l.foldr (fun i acc ↦ (coordFwdDiff i)^[α i] acc) g
  | [], _, _ => rfl
  | i :: t, f, g => by
    simp only [List.foldr_cons]
    rw [mvFwdDiff_fold_add α t f g, coordFwdDiff_iter_add]

private theorem mvFwdDiff_fold_smul {k : ℕ} {R G : Type*} [Ring R] [AddCommGroup G] [Module R G]
    (α : Fin k → ℕ) (r : R) :
    ∀ (l : List (Fin k)) (f : (Fin k → ℤ) → G),
      l.foldr (fun i acc ↦ (coordFwdDiff i)^[α i] acc) (r • f) =
        r • l.foldr (fun i acc ↦ (coordFwdDiff i)^[α i] acc) f
  | [], _ => rfl
  | i :: t, f => by
    simp only [List.foldr_cons]
    rw [mvFwdDiff_fold_smul α r t f, coordFwdDiff_iter_smul]

/-- Additivity of `mvFwdDiff`. -/
theorem mvFwdDiff_add {k : ℕ} {G : Type*} [AddCommGroup G] (α : Fin k → ℕ)
    (f g : (Fin k → ℤ) → G) :
    mvFwdDiff α (f + g) = mvFwdDiff α f + mvFwdDiff α g :=
  mvFwdDiff_fold_add α (List.finRange k) f g

/-- Finite-sum linearity of `mvFwdDiff`. -/
theorem mvFwdDiff_finsetSum {ι : Type*} {k : ℕ} {G : Type*} [AddCommGroup G] (α : Fin k → ℕ)
    (s : Finset ι) (f : ι → (Fin k → ℤ) → G) :
    mvFwdDiff α (∑ a ∈ s, f a) = ∑ a ∈ s, mvFwdDiff α (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : mvFwdDiff α (0 : (Fin k → ℤ) → G) = 0 := by
      have h := mvFwdDiff_add α (0 : (Fin k → ℤ) → G) 0
      simpa using h
    simpa using h0
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, mvFwdDiff_add, ih, Finset.sum_insert hat]

/-- Scalar linearity of `mvFwdDiff`. -/
theorem mvFwdDiff_smul {k : ℕ} {R G : Type*} [Ring R] [AddCommGroup G] [Module R G]
    (α : Fin k → ℕ) (r : R) (f : (Fin k → ℤ) → G) :
    mvFwdDiff α (r • f) = r • mvFwdDiff α f :=
  mvFwdDiff_fold_smul α r (List.finRange k) f

private theorem coordFwdDiff_prod_separable {k : ℕ} (i : Fin k) (g : Fin k → ℤ → ℤ) :
    coordFwdDiff i (fun x : Fin k → ℤ ↦ ∏ j : Fin k, g j (x j)) =
      fun x : Fin k → ℤ ↦ ∏ j : Fin k, (if j = i then fwdDiff (1 : ℤ) (g j) else g j) (x j) := by
  ext x
  rw [coordFwdDiff_apply]
  have h1 : (∏ j : Fin k, g j (Function.update x i (x i + 1) j)) =
      g i (x i + 1) * ∏ j ∈ Finset.univ.erase i, g j (x j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have h2 : (∏ j : Fin k, g j (x j)) = g i (x i) * ∏ j ∈ Finset.univ.erase i, g j (x j) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have h3 : (∏ j : Fin k, (if j = i then fwdDiff (1 : ℤ) (g j) else g j) (x j)) =
      (g i (x i + 1) - g i (x i)) * ∏ j ∈ Finset.univ.erase i, g j (x j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, fwdDiff]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [h1, h2, h3, sub_mul]

private theorem coordFwdDiff_iter_prod_separable {k : ℕ} (i : Fin k) (n : ℕ)
    (g : Fin k → ℤ → ℤ) :
    (coordFwdDiff i)^[n] (fun x : Fin k → ℤ ↦ ∏ j : Fin k, g j (x j)) =
      fun x : Fin k → ℤ ↦
        ∏ j : Fin k, (if j = i then (fwdDiff (1 : ℤ))^[n] (g j) else g j) (x j) := by
  induction n generalizing g with
  | zero =>
    ext x
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, coordFwdDiff_prod_separable, ih]
    ext x
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp [Function.iterate_succ_apply]
    · simp [hji]

/-- Separability of `mvFwdDiff` on products of univariate functions:
`mvFwdDiff α (∏_j g_j(x_j)) x = ∏_j (Δ^{α_j} g_j)(x_j)`. -/
theorem mvFwdDiff_prod_separable {k : ℕ} (α : Fin k → ℕ) (g : Fin k → ℤ → ℤ) (x : Fin k → ℤ) :
    mvFwdDiff α (fun v : Fin k → ℤ ↦ ∏ j : Fin k, g j (v j)) x =
      ∏ j : Fin k, ((fwdDiff (1 : ℤ))^[α j] (g j)) (x j) := by
  have hfold : ∀ (l : List (Fin k)), l.Nodup →
      l.foldr (fun i acc ↦ (coordFwdDiff i)^[α i] acc)
        (fun v : Fin k → ℤ ↦ ∏ j : Fin k, g j (v j)) =
      fun v : Fin k → ℤ ↦
        ∏ j : Fin k, (if j ∈ l then (fwdDiff (1 : ℤ))^[α j] (g j) else g j) (v j) := by
    intro l
    induction l with
    | nil =>
      intro _
      ext v
      simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      rw [ih hnd.2, coordFwdDiff_iter_prod_separable]
      ext v
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hja : j = a
      · subst hja
        simp [hnd.1]
      · simp [hja]
  have h := congrFun (hfold (List.finRange k) (List.nodup_finRange k)) x
  simpa [mvFwdDiff, List.mem_finRange] using h

/-- **Multivariate forward-difference integrality (`main.tex:401–402`)**: for every
`f ∈ ℤ[x_0, …, x_{k-1}]`, multi-index `α : Fin k → ℕ`, and integer point `x : Fin k → ℤ`,
`∏_i α_i! ∣ (Δ_0^{α_0} ⋯ Δ_{k-1}^{α_{k-1}} f)(x)` in `ℤ`. -/
theorem prod_factorial_dvd_mvFwdDiff_eval {k : ℕ} (f : MvPolynomial (Fin k) ℤ)
    (α : Fin k → ℕ) (x : Fin k → ℤ) :
    ((∏ i : Fin k, (α i).factorial : ℕ) : ℤ) ∣
      mvFwdDiff α (fun v : Fin k → ℤ ↦ MvPolynomial.eval v f) x := by
  have hf : (fun v : Fin k → ℤ ↦ MvPolynomial.eval v f) =
      ∑ m ∈ f.support, f.coeff m • (fun v : Fin k → ℤ ↦ ∏ i : Fin k, (v i) ^ m i) := by
    ext v
    rw [MvPolynomial.eval_eq']
    simp [Finset.sum_apply]
  rw [hf, mvFwdDiff_finsetSum, Finset.sum_apply]
  refine Finset.dvd_sum fun m _ ↦ ?_
  rw [mvFwdDiff_smul, Pi.smul_apply, smul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  have hsep := mvFwdDiff_prod_separable α (fun i (t : ℤ) ↦ t ^ m i) x
  rw [hsep, Nat.cast_prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  have hpoly : (fun t : ℤ ↦ t ^ m i) =
      fun t : ℤ ↦ ((Polynomial.X : Polynomial ℤ) ^ m i).eval t := by
    ext t
    simp
  rw [hpoly]
  exact factorial_dvd_fwdDiff_iter_eval ((Polynomial.X : Polynomial ℤ) ^ m i) (α i) (x i)

/-- Multivariate Newton basis polynomial `∏_i x_i(x_i - 1)⋯(x_i - α_i + 1)` (`main.tex:405`). -/
noncomputable def mvNewtonBasis {k : ℕ} (α : Fin k → ℕ) : MvPolynomial (Fin k) ℤ :=
  ∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ) (descPochhammer ℤ (α i))

/-- Evaluation of `mvNewtonBasis α` is the product of univariate `descPochhammer` evaluations. -/
theorem eval_mvNewtonBasis {k : ℕ} (α : Fin k → ℕ) (v : Fin k → ℤ) :
    MvPolynomial.eval v (mvNewtonBasis α) =
      ∏ i : Fin k, (descPochhammer ℤ (α i)).eval (v i) := by
  unfold mvNewtonBasis
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcomp : ∀ p : Polynomial ℤ,
      MvPolynomial.eval v (Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ) p) = p.eval (v i) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
  exact hcomp (descPochhammer ℤ (α i))

/-- Orthogonality of `mvNewtonBasis` under multivariate forward differences at the origin:
`mvFwdDiff β (mvNewtonBasis α) 0 = ∏_i α_i!` if `α = β`, else `0`. -/
theorem mvFwdDiff_mvNewtonBasis_zero {k : ℕ} (α β : Fin k → ℕ) :
    mvFwdDiff β (fun v : Fin k → ℤ ↦ MvPolynomial.eval v (mvNewtonBasis α)) 0 =
      if α = β then ((∏ i : Fin k, (α i).factorial : ℕ) : ℤ) else 0 := by
  have hev : (fun v : Fin k → ℤ ↦ MvPolynomial.eval v (mvNewtonBasis α)) =
      fun v : Fin k → ℤ ↦ ∏ i : Fin k, (descPochhammer ℤ (α i)).eval (v i) :=
    funext (eval_mvNewtonBasis α)
  rw [hev, mvFwdDiff_prod_separable β (fun i (t : ℤ) ↦ (descPochhammer ℤ (α i)).eval t) 0]
  by_cases h : α = β
  · subst h
    simp only [↓reduceIte, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Pi.zero_apply, fwdDiff_iter_descPochhammer_eq le_rfl]
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin k, α i ≠ β i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Pi.zero_apply]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact fwdDiff_iter_descPochhammer_eq_zero_of_lt hlt 0
    · rw [fwdDiff_iter_descPochhammer_eq (le_of_lt hgt) 0]
      have hsub : α i - β i ≠ 0 := Nat.sub_ne_zero_of_lt hgt
      simp [hsub]

private theorem poly_X_pow_eq_sum_stirling_descPochhammer (m : ℕ) :
    (Polynomial.X : Polynomial ℤ) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((m.stirlingSecond j : ℕ) : ℤ) * descPochhammer ℤ j := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hmul : ∀ j : ℕ,
        Polynomial.C ((m.stirlingSecond j : ℕ) : ℤ) * descPochhammer ℤ j * Polynomial.X =
          Polynomial.C (((j * m.stirlingSecond j : ℕ) : ℤ)) * descPochhammer ℤ j +
            Polynomial.C ((m.stirlingSecond j : ℕ) : ℤ) * descPochhammer ℤ (j + 1) := by
      intro j
      rw [descPochhammer_succ_right, Nat.cast_mul, map_mul]
      simp only [Polynomial.C_eq_natCast]
      ring
    simp_rw [hmul, Finset.sum_add_distrib]
    have h1 :
        (∑ j ∈ Finset.range (m + 1),
            Polynomial.C (((j * m.stirlingSecond j : ℕ) : ℤ)) * descPochhammer ℤ j) =
          ∑ j ∈ Finset.range (m + 2),
            Polynomial.C (((j * m.stirlingSecond j : ℕ) : ℤ)) * descPochhammer ℤ j := by
      symm
      rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)]
      simp
    have h2 :
        (∑ j ∈ Finset.range (m + 1),
            Polynomial.C ((m.stirlingSecond j : ℕ) : ℤ) * descPochhammer ℤ (j + 1)) =
          ∑ j ∈ Finset.range (m + 2),
            (if j = 0 then 0 else
              Polynomial.C ((m.stirlingSecond (j - 1) : ℕ) : ℤ) * descPochhammer ℤ j) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero =>
      simp [Nat.stirlingSecond_succ_zero]
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.stirlingSecond_succ_succ, Nat.cast_add, map_add, add_mul]

private theorem X_pow_eq_sum_stirling_descPochhammer {k : ℕ} (i : Fin k) (m : ℕ) :
    (X i : MvPolynomial (Fin k) ℤ) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        C ((m.stirlingSecond j : ℕ) : ℤ) *
          Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ) (descPochhammer ℤ j) := by
  have happ := congrArg (Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ))
    (poly_X_pow_eq_sum_stirling_descPochhammer m)
  simpa [map_sum, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using happ

/-- **Multivariate Newton basis expansion on the easy corner (`main.tex:400–408`)**:
every integer polynomial `f ∈ ℤ[x_0, …, x_{k-1}]` of total degree `≤ d` is a `ℤ`-linear
combination of `{mvNewtonBasis α | α ∈ easyCorner k d}`, with each integer coefficient `c α`
uniquely given by `∏_i α_i! · c α = mvFwdDiff α f 0`. -/
theorem mvPolynomial_eq_sum_mvNewtonBasis {k d : ℕ} {f : MvPolynomial (Fin k) ℤ}
    (hf : f.totalDegree ≤ d) :
    ∃ c : (Fin k → ℕ) → ℤ,
      f = ∑ α ∈ easyCorner k d, C (c α) * mvNewtonBasis α ∧
      ∀ β ∈ easyCorner k d,
        ((∏ i : Fin k, (β i).factorial : ℕ) : ℤ) * c β =
          mvFwdDiff β (fun v : Fin k → ℤ ↦ MvPolynomial.eval v f) 0 := by
  classical
  have hexists_mon : ∀ (m : Fin k →₀ ℕ), (∑ i : Fin k, m i) ≤ d →
      ∃ c : (Fin k → ℕ) → ℤ,
        monomial m (1 : ℤ) = ∑ α ∈ easyCorner k d, C (c α) * mvNewtonBasis α := by
    intro m hm
    have hmon_eq : monomial m (1 : ℤ) = ∏ i : Fin k, (X i : MvPolynomial (Fin k) ℤ) ^ m i := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      exact Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hmon_eq]
    simp_rw [X_pow_eq_sum_stirling_descPochhammer]
    have hprod_coe :
        (∏ i : Fin k, ∑ j ∈ Finset.range (m i + 1),
            C (((m i).stirlingSecond j : ℕ) : ℤ) *
              Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ) (descPochhammer ℤ j)) =
          ∑ α : (i : Fin k) → ↥(Finset.range (m i + 1)),
            ∏ i : Fin k, C (((m i).stirlingSecond (α i).1 : ℕ) : ℤ) *
              Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ) (descPochhammer ℤ (α i).1) := by
      have hps := Fintype.prod_sum (f := fun (i : Fin k) (j : ↥(Finset.range (m i + 1))) ↦
        C (((m i).stirlingSecond j.1 : ℕ) : ℤ) *
          Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ) (descPochhammer ℤ j.1))
      rw [← hps]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (Finset.sum_coe_sort (Finset.range (m i + 1)) _).symm
    rw [hprod_coe]
    let c : (Fin k → ℕ) → ℤ := fun α ↦
      if ∀ i : Fin k, α i ≤ m i then ∏ i : Fin k, ((m i).stirlingSecond (α i) : ℤ) else 0
    refine ⟨c, ?_⟩
    have hbox_sub : (Fintype.piFinset fun i : Fin k ↦ Finset.range (m i + 1)) ⊆
        easyCorner k d := by
      intro α hα
      rw [Fintype.mem_piFinset] at hα
      rw [mem_easyCorner_iff]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hm
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hα i))
    have hsum1 :
        (∑ α : (i : Fin k) → ↥(Finset.range (m i + 1)),
            ∏ i : Fin k, C (((m i).stirlingSecond (α i).1 : ℕ) : ℤ) *
              Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ) (descPochhammer ℤ (α i).1)) =
          ∑ α ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.range (m i + 1)),
            C (c α) * mvNewtonBasis α := by
      refine Finset.sum_bij (fun α _ i ↦ (α i).1) ?_ ?_ ?_ ?_
      · intro α _
        rw [Fintype.mem_piFinset]
        exact fun i ↦ (α i).2
      · intro α₁ _ α₂ _ h
        ext i
        exact congrFun h i
      · intro α hα
        rw [Fintype.mem_piFinset] at hα
        exact ⟨fun i ↦ ⟨α i, hα i⟩, Finset.mem_univ _, rfl⟩
      · intro α _
        have hle : ∀ i : Fin k, (α i).1 ≤ m i := fun i ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (α i).2)
        rw [Finset.prod_mul_distrib, ← map_prod]
        simp [c, hle, mvNewtonBasis]
    rw [hsum1]
    refine Finset.sum_subset hbox_sub fun α _ hα_not ↦ ?_
    have hnot : ¬ ∀ i : Fin k, α i ≤ m i := by
      intro hle
      apply hα_not
      rw [Fintype.mem_piFinset]
      exact fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))
    simp [c, hnot]
  have hexists : ∃ c : (Fin k → ℕ) → ℤ,
      f = ∑ α ∈ easyCorner k d, C (c α) * mvNewtonBasis α := by
    have hterm : ∀ m ∈ f.support, ∃ cm : (Fin k → ℕ) → ℤ,
        monomial m (1 : ℤ) = ∑ α ∈ easyCorner k d, C (cm α) * mvNewtonBasis α := by
      intro m hm
      have hdeg : (∑ i : Fin k, m i) ≤ d := by
        have h1 : m.sum (fun _ e ↦ e) ≤ d := le_trans (MvPolynomial.le_totalDegree hm) hf
        have hsum : (∑ i : Fin k, m i) = m.sum (fun _ e ↦ e) := by
          rw [Finsupp.sum]
          symm
          exact Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi ↦
            Finsupp.notMem_support_iff.mp hi
        rwa [hsum]
      exact hexists_mon m hdeg
    choose cm hcm using hterm
    refine ⟨fun α ↦ ∑ m ∈ f.support.attach, f.coeff m.1 * cm m.1 m.2 α, ?_⟩
    conv_lhs => rw [f.as_sum]
    calc (∑ m ∈ f.support, monomial m (f.coeff m))
        = ∑ m ∈ f.support.attach, C (f.coeff m.1) * monomial m.1 (1 : ℤ) := by
          rw [← Finset.sum_attach f.support (fun m ↦ monomial m (f.coeff m))]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [MvPolynomial.C_mul_monomial, mul_one]
      _ = ∑ m ∈ f.support.attach,
            ∑ α ∈ easyCorner k d, C (f.coeff m.1 * cm m.1 m.2 α) * mvNewtonBasis α := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hcm m.1 m.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← mul_assoc, ← map_mul]
      _ = ∑ α ∈ easyCorner k d,
            C (∑ m ∈ f.support.attach, f.coeff m.1 * cm m.1 m.2 α) * mvNewtonBasis α := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
  rcases hexists with ⟨c, hc⟩
  refine ⟨c, hc, fun β hβ ↦ ?_⟩
  have hfn : (fun v : Fin k → ℤ ↦ MvPolynomial.eval v f) =
      ∑ α ∈ easyCorner k d,
        c α • (fun v : Fin k → ℤ ↦ MvPolynomial.eval v (mvNewtonBasis α)) := by
    ext v
    rw [hc, map_sum]
    simp [Finset.sum_apply]
  rw [hfn, mvFwdDiff_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single β]
  · rw [mvFwdDiff_smul, Pi.smul_apply, smul_eq_mul, mvFwdDiff_mvNewtonBasis_zero]
    simp [mul_comm]
  · intro α _ hαβ
    rw [mvFwdDiff_smul, Pi.smul_apply, smul_eq_mul, mvFwdDiff_mvNewtonBasis_zero]
    simp [hαβ]
  · intro hnot
    exact (hnot hβ).elim

private theorem coordFwdDiff_iter_eq_zero_of_box_zero {k : ℕ} (i : Fin k) (n : ℕ)
    (g : (Fin k → ℤ) → ℤ) (x : Fin k → ℤ)
    (hg : ∀ r ≤ n, g (Function.update x i (x i + r)) = 0) :
    ((coordFwdDiff i)^[n] g) x = 0 := by
  induction n generalizing x with
  | zero =>
    have h0 := hg 0 le_rfl
    simpa [Function.update_eq_self] using h0
  | succ n ih =>
    rw [Function.iterate_succ_apply', coordFwdDiff_apply]
    have h1 : ((coordFwdDiff i)^[n] g) (Function.update x i (x i + 1)) = 0 := by
      refine ih (Function.update x i (x i + 1)) fun r hr ↦ ?_
      rw [Function.update_self, Function.update_idem]
      have h := hg (r + 1) (Nat.succ_le_succ hr)
      have heq : x i + 1 + (r : ℤ) = x i + ((r + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq]
    have h2 : ((coordFwdDiff i)^[n] g) x = 0 :=
      ih x fun r hr ↦ hg r (Nat.le_succ_of_le hr)
    rw [h1, h2, sub_self]

private theorem mvFwdDiff_eq_zero_of_box_zero {k : ℕ} (α : Fin k → ℕ)
    (g : (Fin k → ℤ) → ℤ)
    (hg : ∀ e : Fin k → ℕ, (∀ i : Fin k, e i ≤ α i) → g (fun i ↦ (e i : ℤ)) = 0) :
    mvFwdDiff α g 0 = 0 := by
  have hfold : ∀ (l : List (Fin k)), l.Nodup → ∀ (x : Fin k → ℕ),
      (∀ i : Fin k, i ∉ l → x i ≤ α i) →
      (∀ i : Fin k, i ∈ l → x i = 0) →
      (l.foldr (fun i acc ↦ (coordFwdDiff i)^[α i] acc) g) (fun i ↦ (x i : ℤ)) = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ x hx _
      exact hg x fun i ↦ hx i List.not_mem_nil
    | cons a t ih =>
      intro hnd x hx_out hx_in
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      refine coordFwdDiff_iter_eq_zero_of_box_zero a (α a) _ (fun i ↦ (x i : ℤ)) fun r hr ↦ ?_
      have hxa : x a = 0 := hx_in a (List.mem_cons_self ..)
      let x' : Fin k → ℕ := Function.update x a r
      have hupd : Function.update (fun i : Fin k ↦ (x i : ℤ)) a ((x a : ℤ) + (r : ℤ)) =
          fun i : Fin k ↦ (x' i : ℤ) := by
        ext i
        by_cases hia : i = a
        · subst hia
          simp [x', hxa]
        · simp [x', hia]
      rw [hupd]
      refine ih hnd.2 x' ?_ ?_
      · intro i hi
        by_cases hia : i = a
        · subst hia
          simpa [x'] using hr
        · have hnot : i ∉ a :: t := by simp [hia, hi]
          simpa [x', hia] using hx_out i hnot
      · intro i hi
        have hia : i ≠ a := fun heq ↦ hnd.1 (heq ▸ hi)
        simpa [x', hia] using hx_in i (List.mem_cons_of_mem a hi)
  have h := hfold (List.finRange k) (List.nodup_finRange k) (fun _ ↦ 0)
    (fun i hi ↦ (hi (List.mem_finRange i)).elim) (fun _ _ ↦ rfl)
  have h0 : (fun _ : Fin k ↦ ((0 : ℕ) : ℤ)) = (0 : Fin k → ℤ) := rfl
  rw [h0] at h
  exact h

/-- **Easy-corner uniqueness and zero detection (`main.tex:170–173, 400–402`)**: an integer
polynomial `f ∈ ℤ[ε₁, …, ε_k]` of total degree `≤ d` vanishes identically if and only if
it vanishes at all `C(k + d, k)` nonnegative integer points `e ∈ easyCorner k d`. -/
theorem eq_zero_iff_eval_easyCorner_eq_zero {k d : ℕ} {f : MvPolynomial (Fin k) ℤ}
    (hf : f.totalDegree ≤ d) :
    f = 0 ↔ ∀ e ∈ easyCorner k d, MvPolynomial.eval (fun i : Fin k ↦ (e i : ℤ)) f = 0 := by
  constructor
  · rintro rfl e _
    simp
  · intro heval
    rcases mvPolynomial_eq_sum_mvNewtonBasis hf with ⟨c, hc, hdiff⟩
    rw [hc]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hbox : mvFwdDiff β (fun v : Fin k → ℤ ↦ MvPolynomial.eval v f) 0 = 0 := by
      refine mvFwdDiff_eq_zero_of_box_zero β _ fun e he ↦ ?_
      refine heval e (mem_easyCorner_iff.mpr ?_)
      exact le_trans (Finset.sum_le_sum fun i _ ↦ he i) (mem_easyCorner_iff.mp hβ)
    have hmul := hdiff β hβ
    rw [hbox] at hmul
    have hfac_ne : ((∏ i : Fin k, (β i).factorial : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (β i)
    have hcβ : c β = 0 := (mul_eq_zero.mp hmul).resolve_left hfac_ne
    rw [hcβ, map_zero, zero_mul]

/-! ### Commuting single-variable Newton-to-monomial expansion (`main.tex:407–408`) -/

/-- Single-variable Newton-to-monomial expansion operator along coordinate `i` acting on
coefficient tables `(Fin k → ℕ) → ℤ` supported within degree `d` (`main.tex:407–408`):
replaces `descPochhammer ℤ n (x_i)` by its integer monomial expansion while leaving all
other variables fixed (block diagonal in the remaining coordinates). -/
noncomputable def expandSingleVar {k : ℕ} (d : ℕ) (i : Fin k) (T : (Fin k → ℕ) → ℤ) :
    (Fin k → ℕ) → ℤ :=
  fun β ↦ ∑ n ∈ Finset.range (d + 1),
    (descPochhammer ℤ n).coeff (β i) * T (Function.update β i n)

/-- **Commutativity of single-variable Newton-to-monomial expansions (`main.tex:407–408`)**:
expanding coordinate `i` then coordinate `j` equals expanding `j` then `i`. -/
theorem expandSingleVar_comm {k : ℕ} (d : ℕ) (i j : Fin k) (T : (Fin k → ℕ) → ℤ) :
    expandSingleVar d i (expandSingleVar d j T) =
      expandSingleVar d j (expandSingleVar d i T) := by
  ext β
  by_cases hij : i = j
  · subst hij; rfl
  · unfold expandSingleVar
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij,
      Function.update_comm hij]
    ring

/-- Composed multivariate Newton-to-monomial expansion over all coordinates `0, …, k - 1`. -/
noncomputable def expandAllVars {k : ℕ} (d : ℕ) (T : (Fin k → ℕ) → ℤ) : (Fin k → ℕ) → ℤ :=
  (List.finRange k).foldr (expandSingleVar d) T

private theorem prod_aeval_X_eq_sum {k : ℕ} (p : Fin k → Polynomial ℤ) (N : ℕ)
    (hN : ∀ i : Fin k, (p i).natDegree ≤ N) :
    (∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ) (p i)) =
      ∑ γ ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range (N + 1)),
        monomial (Finsupp.equivFunOnFinite.symm γ) (∏ i : Fin k, (p i).coeff (γ i)) := by
  have hfactor : ∀ i : Fin k,
      Polynomial.aeval (X i : MvPolynomial (Fin k) ℤ) (p i) =
        ∑ r ∈ Finset.range (N + 1),
          C ((p i).coeff r) * (X i : MvPolynomial (Fin k) ℤ) ^ r := by
    intro i
    have hsum : p i = ∑ r ∈ Finset.range (N + 1),
        Polynomial.C ((p i).coeff r) * Polynomial.X ^ r := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (p i)]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hN i))) fun r _ hr ↦ ?_
      have hgt : (p i).natDegree < r := by
        simp only [Finset.mem_range, not_lt] at hr
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
    conv_lhs => rw [hsum]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  have hmono : (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℤ) ^ (γ i)) =
      monomial (Finsupp.equivFunOnFinite.symm γ) (1 : ℤ) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  rw [hmono, MvPolynomial.C_mul_monomial, mul_one]

/-- Standard monomial coefficient of the multivariate Newton basis polynomial `mvNewtonBasis α`. -/
theorem coeff_mvNewtonBasis {k : ℕ} (α : Fin k → ℕ) (β : Fin k →₀ ℕ) :
    (mvNewtonBasis α).coeff β = ∏ i : Fin k, (descPochhammer ℤ (α i)).coeff (β i) := by
  classical
  let N : ℕ := max (Finset.univ.sup fun i : Fin k ↦ (descPochhammer ℤ (α i)).natDegree)
    (Finset.univ.sup fun i : Fin k ↦ β i)
  have hN : ∀ i : Fin k, (descPochhammer ℤ (α i)).natDegree ≤ N := fun i ↦
    le_trans (Finset.le_sup (f := fun j : Fin k ↦ (descPochhammer ℤ (α j)).natDegree)
      (Finset.mem_univ i)) (le_max_left _ _)
  have hβN : ∀ i : Fin k, β i ≤ N := fun i ↦
    le_trans (Finset.le_sup (f := fun j : Fin k ↦ β j) (Finset.mem_univ i)) (le_max_right _ _)
  unfold mvNewtonBasis
  rw [prod_aeval_X_eq_sum (fun i ↦ descPochhammer ℤ (α i)) N hN, MvPolynomial.coeff_sum]
  let βf : Fin k → ℕ := fun i ↦ β i
  have hβmem : βf ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range (N + 1)) := by
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hβN i))
  rw [Finset.sum_eq_single βf]
  · have heq : Finsupp.equivFunOnFinite.symm βf = β := by
      ext i; rfl
    rw [heq, MvPolynomial.coeff_monomial]
    simp [βf]
  · intro γ _ hγ
    rw [MvPolynomial.coeff_monomial]
    have hne : Finsupp.equivFunOnFinite.symm γ ≠ β := by
      intro h
      apply hγ
      funext i
      simpa [βf] using DFunLike.congr_fun h i
    simp [hne]
  · intro hnot
    exact (hnot hβmem).elim

private theorem expandAllVars_fold_eq {k : ℕ} (d : ℕ) (T : (Fin k → ℕ) → ℤ) :
    ∀ (l : List (Fin k)), l.Nodup → ∀ (β : Fin k → ℕ),
      l.foldr (expandSingleVar d) T β =
        ∑ α ∈ Fintype.piFinset (fun i : Fin k ↦
            if i ∈ l then Finset.range (d + 1) else {β i}),
          (∏ i ∈ l.toFinset, (descPochhammer ℤ (α i)).coeff (β i)) * T α
  | [], _, β => by
    have hpi :
        Fintype.piFinset (fun i : Fin k ↦ if i ∈ ([] : List (Fin k)) then Finset.range (d + 1)
          else {β i}) = {β} := by
      ext α
      simp [funext_iff]
    rw [hpi]
    simp
  | i :: rest, hnodup, β => by
    classical
    rcases List.nodup_cons.mp hnodup with ⟨hi, hrest⟩
    simp only [List.foldr_cons, expandSingleVar]
    have hih := fun n ↦ expandAllVars_fold_eq d T rest hrest (Function.update β i n)
    simp_rw [hih, Finset.mul_sum]
    let S : ℕ → Finset (Fin k → ℕ) := fun n ↦
      Fintype.piFinset (fun j : Fin k ↦
        if j ∈ rest then Finset.range (d + 1) else {Function.update β i n j})
    have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ) S := by
      intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro α hα1 hα2
      rw [Fintype.mem_piFinset] at hα1 hα2
      have h1 : α i = n₁ := by simpa [hi] using hα1 i
      have h2 : α i = n₂ := by simpa [hi] using hα2 i
      exact hne (h1.symm.trans h2)
    have hunion :
        (Finset.range (d + 1)).biUnion S =
          Fintype.piFinset (fun j : Fin k ↦
            if j ∈ i :: rest then Finset.range (d + 1) else {β j}) := by
      ext α
      simp only [Finset.mem_biUnion, Fintype.mem_piFinset, S, List.mem_cons]
      constructor
      · rintro ⟨n, hn, hα⟩ j
        have hj := hα j
        by_cases hji : j = i
        · subst hji
          have hαi : α j = n := by simpa [hi] using hj
          simpa [hαi] using hn
        · by_cases hjr : j ∈ rest
          · simpa [hjr] using hj
          · simpa [hji, hjr] using hj
      · intro hα
        have hαi : α i ∈ Finset.range (d + 1) := by simpa using hα i
        refine ⟨α i, hαi, fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · have hj := hα j
          by_cases hjr : j ∈ rest
          · simpa [hjr] using hj
          · simpa [hji, hjr] using hj
    rw [← hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun α hα ↦ ?_
    have hαi : α i = n := by
      rw [Fintype.mem_piFinset] at hα
      simpa [hi] using hα i
    have hfinset : (i :: rest).toFinset = insert i rest.toFinset := by
      simp
    have hinot : i ∉ rest.toFinset := by
      simpa using hi
    rw [hfinset, Finset.prod_insert hinot, hαi, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hinot (h ▸ hj)
    rw [Function.update_of_ne hji]

/-- **Correctness of multivariate Newton-to-monomial expansion (`main.tex:406–409`)**:
for any coefficient table `T` supported on `easyCorner k d`, `expandAllVars d T` computes the
exact standard monomial coefficients of `∑ α ∈ easyCorner k d, C (T α) * mvNewtonBasis α`. -/
theorem expandAllVars_eq_coeff {k d : ℕ} (T : (Fin k → ℕ) → ℤ)
    (hT : ∀ α : Fin k → ℕ, α ∉ easyCorner k d → T α = 0) (β : Fin k →₀ ℕ) :
    expandAllVars d T (fun i ↦ β i) =
      (∑ α ∈ easyCorner k d, C (T α) * mvNewtonBasis α).coeff β := by
  classical
  unfold expandAllVars
  rw [expandAllVars_fold_eq d T (List.finRange k) (List.nodup_finRange k) (fun i ↦ β i)]
  have hpi :
      Fintype.piFinset (fun i : Fin k ↦
          if i ∈ List.finRange k then Finset.range (d + 1) else {β i}) =
        Fintype.piFinset (fun _ : Fin k ↦ Finset.range (d + 1)) := by
    congr 1
    funext i
    simp [List.mem_finRange]
  have hto : (List.finRange k).toFinset = Finset.univ := by
    ext i; simp
  rw [hpi, hto]
  have hsub : easyCorner k d ⊆ Fintype.piFinset (fun _ : Fin k ↦ Finset.range (d + 1)) := by
    intro α hα
    rw [mem_easyCorner_iff] at hα
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)) hα))
  rw [← Finset.sum_subset hsub]
  · rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, coeff_mvNewtonBasis, mul_comm]
  · intro α _ hα
    rw [hT α hα, mul_zero]

/-- **End-to-end easy-corner Newton interpolation and expansion (`main.tex:391–409`)**:
every integer polynomial `f` of total degree `≤ d` has an easy-corner Newton coefficient table
`T` determined by `mvFwdDiff` whose coordinate-by-coordinate expansion `expandAllVars d T`
recovers every standard monomial coefficient `f.coeff β`. -/
theorem expandAllVars_newton_coeff_eq_coeff {k d : ℕ} {f : MvPolynomial (Fin k) ℤ}
    (hf : f.totalDegree ≤ d) :
    ∃ T : (Fin k → ℕ) → ℤ,
      (∀ α : Fin k → ℕ, α ∉ easyCorner k d → T α = 0) ∧
      (∀ α ∈ easyCorner k d,
        ((∏ i : Fin k, (α i).factorial : ℕ) : ℤ) * T α =
          mvFwdDiff α (fun v : Fin k → ℤ ↦ MvPolynomial.eval v f) 0) ∧
      (∀ β : Fin k →₀ ℕ, expandAllVars d T (fun i ↦ β i) = f.coeff β) := by
  classical
  obtain ⟨c, hfeq, hcfwd⟩ := mvPolynomial_eq_sum_mvNewtonBasis hf
  let T : (Fin k → ℕ) → ℤ := fun α ↦ if α ∈ easyCorner k d then c α else 0
  have hTsupp : ∀ α : Fin k → ℕ, α ∉ easyCorner k d → T α = 0 := fun α hα ↦ by simp [T, hα]
  refine ⟨T, hTsupp, ?_, ?_⟩
  · intro α hα
    simpa [T, hα] using hcfwd α hα
  · intro β
    rw [expandAllVars_eq_coeff T hTsupp β]
    have hsum : ∑ α ∈ easyCorner k d, C (T α) * mvNewtonBasis α = f := by
      rw [hfeq]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      simp [T, hα]
    rw [hsum]

/-- Non-degenerate witness verifying the degree-3 (`4 × 4`) Vandermonde factorization on
distinct rational nodes `x = (0, 1, 2, 3)` and multivariate forward-difference integrality
on a nonconstant bivariate integer polynomial. -/
theorem vandermondeInterpolation_nonvacuity_witness :
    let x : Fin 4 → ℚ := fun i ↦ (i.val : ℚ)
    Matrix.vandermonde x =
      (bidiagL x 0)⁻¹ * (bidiagL x 1)⁻¹ * (bidiagL x 2)⁻¹ *
        bidiagU x 0 * bidiagU x 1 * bidiagU x 2 ∧
    (2 : ℤ) ∣ mvFwdDiff (![2, 0])
      (fun v : Fin 2 → ℤ ↦ MvPolynomial.eval v ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ 2 +
        X 0 * X 1)) 0 := by
  intro x
  have hx : Function.Injective x := fun i j h ↦ Fin.ext (Nat.cast_injective (R := ℚ) h)
  refine ⟨vandermonde_fin4_factorization hx, ?_⟩
  have h := prod_factorial_dvd_mvFwdDiff_eval
    ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ 2 + X 0 * X 1) ![2, 0] 0
  simpa [Fin.prod_univ_two] using h

end Papers.arxiv_1308_1986

end
