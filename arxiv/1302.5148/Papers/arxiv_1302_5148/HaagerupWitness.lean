module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, "An obstruction to
   subfactor principal graphs from the graph planar algebra embedding theorem", arXiv:1302.5148
   (v2), https://arxiv.org/abs/1302.5148. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1302_5148.HaagerupBox

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Algebra.TemperleyLieb.Basic
import Papers.arxiv_1302_5148.OmegaMinusOne

/-!
# Certified Verification of the Haagerup 4-Box and Joint Non-Vacuity Witness

This module proves that the explicit Haagerup 4-box generator `haagerupS` defined in
`HaagerupBox.lean` satisfies Equation (0.1) (`S^2 = f^{(4)}`) on every even-to-even matrix block
`ℳ_{a, b}` of `haagerupGraph`, and combines all witnesses into `haagerup_main_theorem_nonvacuous`,
an unconditional joint non-vacuity witness for `haagerup_main_theorem`,
`gpa_obstruction_from_delta`, `gpa_obstruction_theorem`, `omega_neg_one_forces_haagerup`, and
Lemmas 2.1 to 2.3.

## Method

Conjugating each block matrix `ℳ_{a, b}` by `diag(√(dim p₁ dim p₂ dim p₃))` eliminates all
square roots of vertex dimensions while preserving matrix multiplication. At the Haagerup index
`t = δ^2 = (5 + √13) / 2` (which satisfies `t^2 = 5 t - 3`), the identities
`(t - 1)(t - 4) = 1`, `(t - 2)(t - 3) = 3`, `t(5 - t) = 3`, and `t(t - 2)(t - 4) = 3` place all
entries of `3 • conj(e_k) / δ` and `3 • conj(S)` inside `ℤ[t]` (and `ℤ[t][λ]` with `λ^2 = 2 - t`).
Scaling `S^2 = f^{(4)}` by `243 = 3^5` yields an exact matrix identity over `ℤ[t]`, verified for
all 36 even-to-even blocks by Lean kernel reduction (`decide`, with no `native_decide` or floats).
-/

public section

namespace Papers.arxiv_1302_5148

open scoped BigOperators

section ZtArithmetic

/-- Exact elements `a + b * t` of the quadratic integer ring `ℤ[t] / (t^2 - 5 * t + 3)`. -/
private structure Zt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Zt

private def zero : Zt := ⟨0, 0⟩
private def one : Zt := ⟨1, 0⟩
private def ofInt (n : ℤ) : Zt := ⟨n, 0⟩
private def add (x y : Zt) : Zt := ⟨x.a + y.a, x.b + y.b⟩
private def sub (x y : Zt) : Zt := ⟨x.a - y.a, x.b - y.b⟩
private def mul (x y : Zt) : Zt :=
  ⟨x.a * y.a - 3 * x.b * y.b, x.a * y.b + x.b * y.a + 5 * x.b * y.b⟩

private def eval (t : ℂ) (x : Zt) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * t

private lemma eval_zero (t : ℂ) : zero.eval t = 0 := by simp [eval, zero]
private lemma eval_ofInt (t : ℂ) (n : ℤ) : (ofInt n).eval t = (n : ℂ) := by simp [eval, ofInt]

private lemma eval_add (t : ℂ) (x y : Zt) : (x.add y).eval t = x.eval t + y.eval t := by
  simp only [eval, add, Int.cast_add]; ring

private lemma eval_sub (t : ℂ) (x y : Zt) : (x.sub y).eval t = x.eval t - y.eval t := by
  simp only [eval, sub, Int.cast_sub]; ring

private lemma eval_mul {t : ℂ} (ht : t ^ 2 = 5 * t - 3) (x y : Zt) :
    (x.mul y).eval t = x.eval t * y.eval t := by
  simp only [eval, mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -(x.b : ℂ) * (y.b : ℂ) * ht

end Zt

/-- Concrete `n × n` matrix of `Zt` values stored as nested lists for fast kernel evaluation. -/
private abbrev ZtMat := List (List Zt)

private def matGet (M : ZtMat) (i j : ℕ) : Zt :=
  (M.getD i []).getD j Zt.zero

/-- Shape invariant: `A` has `n` rows, each of length `n`. -/
private def IsMat (n : ℕ) (A : ZtMat) : Prop :=
  A.length = n ∧ ∀ r ∈ A, r.length = n

private def matOfList {α : Type*} (xs : List α) (f : α → α → Zt) : ZtMat :=
  xs.map fun x ↦ xs.map fun y ↦ f x y

private lemma isMat_matOfList {α : Type*} (xs : List α) (f : α → α → Zt) :
    IsMat xs.length (matOfList xs f) := by
  refine ⟨by simp [matOfList], fun r hr ↦ ?_⟩
  rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
  simp

private lemma matGet_matOfList {α : Type*} (xs : List α) (f : α → α → Zt)
    (i j : Fin xs.length) :
    matGet (matOfList xs f) i.val j.val = f xs[i] xs[j] := by
  simp only [matGet, matOfList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt,
    Option.map_some, Option.getD_some]
  rfl

private def matId (n : ℕ) (c : Zt) : ZtMat :=
  matOfList (List.range n) fun i j ↦ if i == j then c else Zt.zero

private def matZero (n : ℕ) : ZtMat :=
  List.replicate n (List.replicate n Zt.zero)

private def matAdd (A B : ZtMat) : ZtMat :=
  List.zipWith (List.zipWith Zt.add) A B

private def matSub (A B : ZtMat) : ZtMat :=
  List.zipWith (List.zipWith Zt.sub) A B

private def matSmul (c : Zt) (A : ZtMat) : ZtMat :=
  A.map (List.map (Zt.mul c))

private def dotZt : List Zt → List Zt → Zt
  | x :: xs, y :: ys => (x.mul y).add (dotZt xs ys)
  | _, _ => Zt.zero

private def matCol (M : ZtMat) (j : ℕ) : List Zt :=
  M.map fun row ↦ row.getD j Zt.zero

private def matMul (n : ℕ) (A B : ZtMat) : ZtMat :=
  let cols := (List.range n).map (matCol B)
  A.map fun row ↦ cols.map (dotZt row)

/-- Evaluate a `ZtMat` to a `Matrix (Fin n) (Fin n) ℂ` at `t`. -/
private def matEval (n : ℕ) (t : ℂ) (A : ZtMat) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (matGet A i.val j.val).eval t

private lemma isMat_matId (n : ℕ) (c : Zt) : IsMat n (matId n c) := by
  simpa [matId, List.length_range] using isMat_matOfList (List.range n) _

private lemma isMat_matAdd {n : ℕ} {A B : ZtMat} (hA : IsMat n A) (hB : IsMat n B) :
    IsMat n (matAdd A B) := by
  refine ⟨by simp [matAdd, hA.left, hB.left], fun r hr ↦ ?_⟩
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  have hin : i < n := by simpa [matAdd, hA.left, hB.left] using hi
  have hiA : i < A.length := by rw [hA.left]; exact hin
  have hiB : i < B.length := by rw [hB.left]; exact hin
  simp only [matAdd, List.getElem_zipWith, List.length_zipWith,
    hA.right _ (List.getElem_mem hiA), hB.right _ (List.getElem_mem hiB), min_self]

private lemma isMat_matSub {n : ℕ} {A B : ZtMat} (hA : IsMat n A) (hB : IsMat n B) :
    IsMat n (matSub A B) := by
  refine ⟨by simp [matSub, hA.left, hB.left], fun r hr ↦ ?_⟩
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  have hin : i < n := by simpa [matSub, hA.left, hB.left] using hi
  have hiA : i < A.length := by rw [hA.left]; exact hin
  have hiB : i < B.length := by rw [hB.left]; exact hin
  simp only [matSub, List.getElem_zipWith, List.length_zipWith,
    hA.right _ (List.getElem_mem hiA), hB.right _ (List.getElem_mem hiB), min_self]

private lemma isMat_matSmul {n : ℕ} {A : ZtMat} (c : Zt) (hA : IsMat n A) :
    IsMat n (matSmul c A) := by
  refine ⟨by simp [matSmul, hA.left], fun r hr ↦ ?_⟩
  rcases List.mem_map.mp hr with ⟨row, hrow, rfl⟩
  simp [hA.right row hrow]

private lemma isMat_matMul {n : ℕ} {A B : ZtMat} (hA : IsMat n A) :
    IsMat n (matMul n A B) := by
  refine ⟨by simp [matMul, hA.left], fun r hr ↦ ?_⟩
  rcases List.mem_map.mp hr with ⟨row, _, rfl⟩
  simp

private lemma matEval_matId (n : ℕ) (t : ℂ) (c : Zt) :
    matEval n t (matId n c) = c.eval t • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  have hi : i.val < (List.range n).length := by simp [i.isLt]
  have hj : j.val < (List.range n).length := by simp [j.isLt]
  have hget := matGet_matOfList (List.range n) (fun x y ↦ if x == y then c else Zt.zero)
    ⟨i.val, hi⟩ ⟨j.val, hj⟩
  simp only [matEval, Matrix.of_apply, matId, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hget]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
    simp [h, hne, Zt.eval_zero]

private lemma matEval_matZero (n : ℕ) (t : ℂ) :
    matEval n t (matZero n) = 0 := by
  ext i j
  simp only [matEval, Matrix.of_apply, Matrix.zero_apply, matZero, matGet,
    List.getD_eq_getElem?_getD, List.getElem?_replicate, i.isLt, j.isLt, ↓reduceIte,
    Option.getD_some, Zt.eval_zero]

private lemma matEval_matAdd {n : ℕ} (t : ℂ) {A B : ZtMat} (hA : IsMat n A) (hB : IsMat n B) :
    matEval n t (matAdd A B) = matEval n t A + matEval n t B := by
  ext i j
  have hiA : i.val < A.length := by rw [hA.left]; exact i.isLt
  have hiB : i.val < B.length := by rw [hB.left]; exact i.isLt
  have hjA : j.val < A[i.val].length := by rw [hA.right _ (List.getElem_mem hiA)]; exact j.isLt
  have hjB : j.val < B[i.val].length := by rw [hB.right _ (List.getElem_mem hiB)]; exact j.isLt
  simp only [matEval, Matrix.of_apply, Matrix.add_apply, matAdd, matGet,
    List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hiA,
    List.getElem?_eq_getElem hiB, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB,
    Option.getD_some, Zt.eval_add]

private lemma matEval_matSub {n : ℕ} (t : ℂ) {A B : ZtMat} (hA : IsMat n A) (hB : IsMat n B) :
    matEval n t (matSub A B) = matEval n t A - matEval n t B := by
  ext i j
  have hiA : i.val < A.length := by rw [hA.left]; exact i.isLt
  have hiB : i.val < B.length := by rw [hB.left]; exact i.isLt
  have hjA : j.val < A[i.val].length := by rw [hA.right _ (List.getElem_mem hiA)]; exact j.isLt
  have hjB : j.val < B[i.val].length := by rw [hB.right _ (List.getElem_mem hiB)]; exact j.isLt
  simp only [matEval, Matrix.of_apply, Matrix.sub_apply, matSub, matGet,
    List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hiA,
    List.getElem?_eq_getElem hiB, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB,
    Option.getD_some, Zt.eval_sub]

private lemma matEval_matSmul {n : ℕ} {t : ℂ} (ht : t ^ 2 = 5 * t - 3) (c : Zt) {A : ZtMat}
    (hA : IsMat n A) :
    matEval n t (matSmul c A) = c.eval t • matEval n t A := by
  ext i j
  have hiA : i.val < A.length := by rw [hA.left]; exact i.isLt
  have hjA : j.val < A[i.val].length := by rw [hA.right _ (List.getElem_mem hiA)]; exact j.isLt
  simp only [matEval, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, matSmul, matGet,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiA,
    List.getElem?_eq_getElem hjA, Option.map_some, Option.getD_some, Zt.eval_mul ht]

private lemma eval_dotZt {t : ℂ} (ht : t ^ 2 = 5 * t - 3) :
    ∀ (n : ℕ) (xs ys : List Zt), xs.length = n → ys.length = n →
      (dotZt xs ys).eval t =
        ∑ k : Fin n, (xs.getD k.val Zt.zero).eval t * (ys.getD k.val Zt.zero).eval t
  | 0, [], [], _, _ => by simp [dotZt, Zt.eval_zero]
  | n + 1, x :: xs, y :: ys, hx, hy => by
    simp only [List.length_cons, Nat.succ.injEq] at hx hy
    rw [dotZt, Zt.eval_add, Zt.eval_mul ht, eval_dotZt ht n xs ys hx hy, Fin.sum_univ_succ]
    simp

private lemma matEval_matMul {n : ℕ} {t : ℂ} (ht : t ^ 2 = 5 * t - 3) {A B : ZtMat}
    (hA : IsMat n A) (hB : IsMat n B) :
    matEval n t (matMul n A B) = matEval n t A * matEval n t B := by
  ext i j
  have hiA : i.val < A.length := by rw [hA.left]; exact i.isLt
  have hjR : j.val < (List.range n).length := by simp [j.isLt]
  simp only [matEval, Matrix.of_apply, Matrix.mul_apply, matMul, matGet,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiA,
    List.getElem?_eq_getElem hjR, Option.map_some, Option.getD_some, List.getElem_range]
  have hrow : A[i.val].length = n := hA.right _ (List.getElem_mem hiA)
  have hcol : (matCol B j.val).length = n := by simp [matCol, hB.left]
  rw [eval_dotZt ht n A[i.val] (matCol B j.val) hrow hcol]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkB : k.val < B.length := by rw [hB.left]; exact k.isLt
  simp only [matCol, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hkB, Option.map_some, Option.getD_some]

end ZtArithmetic

section BlockChecker

/-- Explicit adjacency list for `haagerupGraph`. -/
private def nbrList : Fin 10 → List (Fin 10)
  | 0 => [1]
  | 1 => [0, 2]
  | 2 => [1, 3]
  | 3 => [2, 4, 7]
  | 4 => [3, 5]
  | 5 => [4, 6]
  | 6 => [5]
  | 7 => [3, 8]
  | 8 => [7, 9]
  | 9 => [8]

private lemma mem_nbrList_iff : ∀ u v : Fin 10, v ∈ nbrList u ↔ haagerupAdj u v := by decide

/-- Explicit enumeration of intermediate vertex triples `(v₁, v₂, v₃)` for length-4 paths from
`a` to `b` in `haagerupGraph`. -/
private def paths4List (a b : Fin 10) : List (Fin 10 × Fin 10 × Fin 10) :=
  (nbrList a).flatMap fun v1 ↦
    (nbrList v1).flatMap fun v2 ↦
      (nbrList v2).filterMap fun v3 ↦
        if haagerupAdj v3 b then some (v1, v2, v3) else none

private lemma paths4List_nodup : ∀ a b : Fin 10, (paths4List a b).Nodup := by decide

private lemma mem_paths4List_iff (a b v1 v2 v3 : Fin 10) :
    (v1, v2, v3) ∈ paths4List a b ↔
      haagerupAdj a v1 ∧ haagerupAdj v1 v2 ∧ haagerupAdj v2 v3 ∧ haagerupAdj v3 b := by
  simp only [paths4List, List.mem_flatMap, List.mem_filterMap, mem_nbrList_iff]
  constructor
  · rintro ⟨w1, h1, w2, h2, w3, h3, h4⟩
    split_ifs at h4 with hadj
    · cases h4; exact ⟨h1, h2, h3, hadj⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨v1, h1, v2, h2, v3, h3, by simp [h4]⟩

/-- The `i`-th length-4 path from `a` to `b` in `haagerupGraph`. -/
private def pathAt (a b : Fin 10) (i : Fin (paths4List a b).length) : Path4 haagerupGraph a b :=
  let t := (paths4List a b)[i]
  have hmem : (t.fst, t.snd.fst, t.snd.snd) ∈ paths4List a b := List.getElem_mem i.isLt
  have hadj := (mem_paths4List_iff a b t.fst t.snd.fst t.snd.snd).mp hmem
  { v₁ := t.fst, v₂ := t.snd.fst, v₃ := t.snd.snd,
    adj₀₁ := hadj.left, adj₁₂ := hadj.right.left,
    adj₂₃ := hadj.right.right.left, adj₃₄ := hadj.right.right.right }

/-- Bijection between `Fin (paths4List a b).length` and `Path4 haagerupGraph a b`. -/
private noncomputable def path4EquivFin (a b : Fin 10) :
    Fin (paths4List a b).length ≃ Path4 haagerupGraph a b :=
  Equiv.ofBijective (pathAt a b)
    ⟨fun i j h ↦ by
      have h1 : ((paths4List a b)[i]).fst = ((paths4List a b)[j]).fst := congrArg Path4.v₁ h
      have h2 : ((paths4List a b)[i]).snd.fst = ((paths4List a b)[j]).snd.fst :=
        congrArg Path4.v₂ h
      have h3 : ((paths4List a b)[i]).snd.snd = ((paths4List a b)[j]).snd.snd :=
        congrArg Path4.v₃ h
      have heq : (paths4List a b)[i.val] = (paths4List a b)[j.val] :=
        Prod.ext h1 (Prod.ext h2 h3)
      exact Fin.ext ((List.Nodup.getElem_inj_iff (paths4List_nodup a b)).mp heq),
    fun p ↦ by
      have hmem : (p.v₁, p.v₂, p.v₃) ∈ paths4List a b :=
        (mem_paths4List_iff a b p.v₁ p.v₂ p.v₃).mpr ⟨p.adj₀₁, p.adj₁₂, p.adj₂₃, p.adj₃₄⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨k, hk⟩, Path4.ext ?_ ?_ ?_⟩
      · exact congrArg Prod.fst hget
      · exact congrArg (fun x ↦ x.snd.fst) hget
      · exact congrArg (fun x ↦ x.snd.snd) hget⟩

/-- Parity-stripped vertex dimension `dim_q(v) ∈ ℤ[t]`. -/
private def dimQ : Fin 10 → Zt
  | 0 => Zt.one | 1 => Zt.one | 2 => ⟨-1, 1⟩ | 3 => ⟨-2, 1⟩ | 4 => ⟨-1, 1⟩
  | 5 => Zt.one | 6 => Zt.one | 7 => ⟨-1, 1⟩ | 8 => Zt.one | 9 => Zt.one

/-- Inverse of `dim_q(v)` in `ℤ[t]` for even vertices (`(t - 1)⁻¹ = t - 4`). -/
private def invEven : Fin 10 → Zt
  | 2 => ⟨-4, 1⟩ | 4 => ⟨-4, 1⟩ | 7 => ⟨-4, 1⟩ | _ => Zt.one

/-- Value of `3 / (t * dim_q(v))` in `ℤ[t]` for odd vertices (`3/t = 5 - t`,
`3/(t*(t - 2)) = t - 4`). -/
private def invTOdd : Fin 10 → Zt
  | 3 => ⟨-4, 1⟩ | _ => ⟨5, -1⟩

/-- Exact `ℤ[t]` value of `3 * u₀ / (dim a * dim b * dim v₁ * dim v₂ * dim v₃)`. -/
private def sFactor3 (a b v1 v2 v3 : Fin 10) : Zt :=
  let base := ((Zt.mk (-1) 1).mul (Zt.mk (-1) 1)).mul
    ((invEven a).mul ((invEven b).mul (invEven v2)))
  let f :=
    if v1 == 3 && v3 == 3 then Zt.mk (-3) 1
    else if v1 == 3 || v3 == 3 then Zt.ofInt 3
    else Zt.mk (-6) 3
  base.mul f

private def loopARaw (a b p1 p2 p3 q1 q2 q3 : Fin 10) : ℤ :=
  signV a * signV p1 * signV p2 * signV p3 * signV b * signV q3 * signV q2 * signV q1 *
    cycSign (addMod3 (armV a) (armV b)) (addMod3 (armV p2) (armV q2))

private def loopBRaw (a b p1 p2 p3 q1 q2 q3 : Fin 10) : ℤ :=
  signV a * signV p1 * signV p2 * signV p3 * signV b * signV q3 * signV q2 * signV q1 *
    cycSign (armV a) (armV b) * cycSign (armV p2) (armV q2)

private def E0Mat (a b : Fin 10) : ZtMat :=
  matOfList (paths4List a b) fun p q ↦
    if a == p.snd.fst && p.snd.fst == q.snd.fst && p.snd.snd == q.snd.snd then
      (Zt.ofInt 3).mul ((dimQ p.fst).mul (invEven a))
    else Zt.zero

private def E1Mat (a b : Fin 10) : ZtMat :=
  matOfList (paths4List a b) fun p q ↦
    if p.fst == p.snd.snd && p.fst == q.fst && p.snd.snd == q.snd.snd then
      (dimQ p.snd.fst).mul (invTOdd p.fst)
    else Zt.zero

private def E2Mat (a b : Fin 10) : ZtMat :=
  matOfList (paths4List a b) fun p q ↦
    if p.snd.fst == b && p.fst == q.fst && p.snd.fst == q.snd.fst then
      (Zt.ofInt 3).mul ((dimQ p.snd.snd).mul (invEven b))
    else Zt.zero

private def SreMat (a b : Fin 10) : ZtMat :=
  matOfList (paths4List a b) fun p q ↦
    (Zt.ofInt (loopARaw a b p.fst p.snd.fst p.snd.snd q.fst q.snd.fst q.snd.snd)).mul
      (sFactor3 a b q.fst q.snd.fst q.snd.snd)

private def SimMat (a b : Fin 10) : ZtMat :=
  matOfList (paths4List a b) fun p q ↦
    (Zt.ofInt (loopBRaw a b p.fst p.snd.fst p.snd.snd q.fst q.snd.fst q.snd.snd)).mul
      (sFactor3 a b q.fst q.snd.fst q.snd.snd)

private def F243Mat (a b : Fin 10) : ZtMat :=
  let n := (paths4List a b).length
  let e0 := E0Mat a b
  let e1 := E1Mat a b
  let e2 := E2Mat a b
  let e01 := matMul n e0 e1
  let e10 := matMul n e1 e0
  let e12 := matMul n e1 e2
  let e21 := matMul n e2 e1
  let e02 := matMul n e0 e2
  let e012 := matMul n e01 e2
  let e210 := matMul n e21 e0
  let e021 := matMul n e02 e1
  let e102 := matMul n e1 e02
  let e1021 := matMul n e102 e1
  let m := matId n (Zt.ofInt 243)
  let m := matSub m (matSmul ⟨0, 27⟩ e0)
  let m := matSub m (matSmul ⟨-81, 54⟩ e1)
  let m := matSub m (matSmul ⟨0, 27⟩ e2)
  let m := matAdd m (matSmul ⟨-27, 18⟩ e01)
  let m := matAdd m (matSmul ⟨-27, 18⟩ e10)
  let m := matAdd m (matSmul ⟨-27, 18⟩ e12)
  let m := matAdd m (matSmul ⟨-27, 18⟩ e21)
  let m := matAdd m (matSmul ⟨27, 9⟩ e02)
  let m := matSub m (matSmul ⟨-9, 6⟩ e012)
  let m := matSub m (matSmul ⟨-9, 6⟩ e210)
  let m := matSub m (matSmul ⟨9, 3⟩ e021)
  let m := matSub m (matSmul ⟨9, 3⟩ e102)
  matAdd m (matSmul ⟨3, 1⟩ e1021)

private def lhsReMat (a b : Fin 10) : ZtMat :=
  let n := (paths4List a b).length
  let sr := SreMat a b
  let si := SimMat a b
  matSmul (Zt.ofInt 27) (matAdd (matMul n sr sr) (matSmul ⟨2, -1⟩ (matMul n si si)))

private def lhsImMat (a b : Fin 10) : ZtMat :=
  let n := (paths4List a b).length
  let sr := SreMat a b
  let si := SimMat a b
  matAdd (matMul n sr si) (matMul n si sr)

/-- Certified boolean check for `243 • conj(S_{a, b}^2) = 243 • conj((f^{(4)})_{a, b})` in
`ℤ[t][λ]`. -/
private def checkBlock (a b : Fin 10) : Bool :=
  decide (lhsReMat a b = F243Mat a b ∧ lhsImMat a b = matZero (paths4List a b).length)

end BlockChecker

section BlockSoundness

private noncomputable def pathSqrt {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ)
    {a b : Fin 10} (p : Path4 haagerupGraph a b) : ℂ :=
  ((Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) : ℝ) : ℂ)

private lemma pathSqrt_ne_zero {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ)
    {a b : Fin 10} (p : Path4 haagerupGraph a b) : pathSqrt E p ≠ 0 := by
  have hpos : 0 < E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ :=
    mul_pos (mul_pos (E.pos p.v₁) (E.pos p.v₂)) (E.pos p.v₃)
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))

private noncomputable def conjFinMat {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ)
    (a b : Fin 10) (M : Matrix (Path4 haagerupGraph a b) (Path4 haagerupGraph a b) ℂ) :
    Matrix (Fin (paths4List a b).length) (Fin (paths4List a b).length) ℂ :=
  Matrix.of fun i j ↦
    pathSqrt E (path4EquivFin a b i) *
      M (path4EquivFin a b i) (path4EquivFin a b j) *
      (pathSqrt E (path4EquivFin a b j))⁻¹

private lemma conjFinMat_one {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ) (a b : Fin 10) :
    conjFinMat E a b 1 = 1 := by
  ext i j
  simp only [conjFinMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [mul_inv_cancel₀ (pathSqrt_ne_zero E _)]
  · have hne : path4EquivFin a b i ≠ path4EquivFin a b j :=
      fun h' ↦ h ((path4EquivFin a b).injective h')
    simp [h, hne]

private lemma conjFinMat_add {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ) (a b : Fin 10)
    (A B : Matrix (Path4 haagerupGraph a b) (Path4 haagerupGraph a b) ℂ) :
    conjFinMat E a b (A + B) = conjFinMat E a b A + conjFinMat E a b B := by
  ext i j; simp only [conjFinMat, Matrix.of_apply, Matrix.add_apply]; ring

private lemma conjFinMat_sub {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ) (a b : Fin 10)
    (A B : Matrix (Path4 haagerupGraph a b) (Path4 haagerupGraph a b) ℂ) :
    conjFinMat E a b (A - B) = conjFinMat E a b A - conjFinMat E a b B := by
  ext i j; simp only [conjFinMat, Matrix.of_apply, Matrix.sub_apply]; ring

private lemma conjFinMat_smul {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ) (a b : Fin 10)
    (c : ℂ) (A : Matrix (Path4 haagerupGraph a b) (Path4 haagerupGraph a b) ℂ) :
    conjFinMat E a b (c • A) = c • conjFinMat E a b A := by
  ext i j; simp only [conjFinMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma conjFinMat_mul {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ) (a b : Fin 10)
    (A B : Matrix (Path4 haagerupGraph a b) (Path4 haagerupGraph a b) ℂ) :
    conjFinMat E a b (A * B) = conjFinMat E a b A * conjFinMat E a b B := by
  ext i j
  simp only [conjFinMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Fintype.sum_equiv (path4EquivFin a b) _ _ fun k ↦ ?_).symm
  have hne := pathSqrt_ne_zero E (path4EquivFin a b k)
  calc pathSqrt E (path4EquivFin a b i) * A (path4EquivFin a b i) (path4EquivFin a b k) *
          (pathSqrt E (path4EquivFin a b k))⁻¹ *
        (pathSqrt E (path4EquivFin a b k) * B (path4EquivFin a b k) (path4EquivFin a b j) *
          (pathSqrt E (path4EquivFin a b j))⁻¹)
      = pathSqrt E (path4EquivFin a b i) * A (path4EquivFin a b i) (path4EquivFin a b k) *
          ((pathSqrt E (path4EquivFin a b k))⁻¹ * pathSqrt E (path4EquivFin a b k)) *
          B (path4EquivFin a b k) (path4EquivFin a b j) *
          (pathSqrt E (path4EquivFin a b j))⁻¹ := by ring
    _ = pathSqrt E (path4EquivFin a b i) *
          (A (path4EquivFin a b i) (path4EquivFin a b k) *
            B (path4EquivFin a b k) (path4EquivFin a b j)) *
          (pathSqrt E (path4EquivFin a b j))⁻¹ := by
        rw [inv_mul_cancel₀ hne]; ring

private lemma conjFinMat_inj {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ) (a b : Fin 10)
    {A B : Matrix (Path4 haagerupGraph a b) (Path4 haagerupGraph a b) ℂ}
    (h : conjFinMat E a b A = conjFinMat E a b B) : A = B := by
  ext p q
  let i := (path4EquivFin a b).symm p
  let j := (path4EquivFin a b).symm q
  have hij := congrArg (fun M ↦ M i j) h
  simp only [conjFinMat, Matrix.of_apply, i, j, Equiv.apply_symm_apply] at hij
  exact mul_left_cancel₀ (pathSqrt_ne_zero E p)
    (mul_right_cancel₀ (inv_ne_zero (pathSqrt_ne_zero E q)) (by linear_combination hij))

/-- Real square-root cancellation helper for conjugated Temperley-Lieb generators. -/
private lemma sqrt_conj_ratio {x y c d : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    ((Real.sqrt (x * c) : ℝ) : ℂ) * ((Real.sqrt (x * y) / d : ℝ) : ℂ) *
      (((Real.sqrt (y * c) : ℝ) : ℂ))⁻¹ = ((x / d : ℝ) : ℂ) := by
  have hne : ((Real.sqrt (y * c) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hy hc)))
  rw [mul_inv_eq_iff_eq_mul₀ hne]
  simp only [← Complex.ofReal_mul]
  congr 1
  have hmul : Real.sqrt (x * c) * Real.sqrt (x * y) = x * Real.sqrt (y * c) := by
    have hrearr : x * c * (x * y) = (x * x) * (y * c) := by ring
    rw [← Real.sqrt_mul (by positivity), hrearr,
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self (le_of_lt hx)]
  calc Real.sqrt (x * c) * (Real.sqrt (x * y) / d)
      = (Real.sqrt (x * c) * Real.sqrt (x * y)) / d := by ring
    _ = (x * Real.sqrt (y * c)) / d := by rw [hmul]
    _ = x / d * Real.sqrt (y * c) := by ring

private lemma dim_even_eq_dimQ (δ : ℝ) (v : Fin 10) (hv : isEvenV v = true) :
    ((haagerupDim δ v : ℝ) : ℂ) = (dimQ v).eval ((δ : ℂ) ^ 2) := by
  fin_cases v <;> simp only [isEvenV, haagerupDim, dimQ, Zt.eval, Zt.one] at hv ⊢
  all_goals first | contradiction | (push_cast; ring)

private lemma dim_odd_eq_dimQ (δ : ℝ) (v : Fin 10) (hv : isEvenV v = false) :
    ((haagerupDim δ v : ℝ) : ℂ) = (δ : ℂ) * (dimQ v).eval ((δ : ℂ) ^ 2) := by
  fin_cases v <;> simp only [isEvenV, haagerupDim, dimQ, Zt.eval, Zt.one] at hv ⊢
  all_goals first | contradiction | (push_cast; ring)

private lemma dim_even_mul_invEven {δ : ℝ} (ht : ((δ : ℂ) ^ 2) ^ 2 = 5 * (δ : ℂ) ^ 2 - 3)
    (v : Fin 10) (hv : isEvenV v = true) :
    ((haagerupDim δ v : ℝ) : ℂ) * (invEven v).eval ((δ : ℂ) ^ 2) = 1 := by
  fin_cases v <;> simp only [isEvenV, haagerupDim, invEven, Zt.eval, Zt.one] at hv ⊢
  all_goals first
    | contradiction
    | (push_cast; linear_combination ht)
    | (push_cast; ring)

private lemma dim_odd_mul_delta_invTOdd {δ : ℝ} (ht : ((δ : ℂ) ^ 2) ^ 2 = 5 * (δ : ℂ) ^ 2 - 3)
    (v : Fin 10) (hv : isEvenV v = false) :
    (δ : ℂ) * ((haagerupDim δ v : ℝ) : ℂ) * (invTOdd v).eval ((δ : ℂ) ^ 2) = 3 := by
  fin_cases v <;> simp only [isEvenV, haagerupDim, invTOdd, Zt.eval] at hv ⊢
  all_goals first
    | contradiction
    | (push_cast; linear_combination -ht)
    | (push_cast; linear_combination (((δ : ℂ) ^ 2) - 1) * ht)

private lemma sFactor3_mul_denom {δ : ℝ} (ht : ((δ : ℂ) ^ 2) ^ 2 = 5 * (δ : ℂ) ^ 2 - 3)
    {a b v1 v2 v3 : Fin 10} (ha : isEvenV a = true) (hb : isEvenV b = true)
    (h1 : isEvenV v1 = false) (h2 : isEvenV v2 = true) (h3 : isEvenV v3 = false) :
    (sFactor3 a b v1 v2 v3).eval ((δ : ℂ) ^ 2) *
      (((haagerupDim δ a * haagerupDim δ b * haagerupDim δ v1 * haagerupDim δ v2 *
        haagerupDim δ v3 : ℝ) : ℂ)) =
    9 * ((δ : ℂ) ^ 2 - 1) ^ 3 := by
  set tC : ℂ := (δ : ℂ) ^ 2
  have hea := dim_even_mul_invEven ht a ha
  have heb := dim_even_mul_invEven ht b hb
  have he2 := dim_even_mul_invEven ht v2 h2
  have ho1 := dim_odd_eq_dimQ δ v1 h1
  have ho3 := dim_odd_eq_dimQ δ v3 h3
  simp only [Complex.ofReal_mul]
  rw [ho1, ho3]
  simp only [sFactor3, Zt.eval_mul ht]
  have hbase :
      ((Zt.mk (-1) 1).eval tC * (Zt.mk (-1) 1).eval tC *
        ((invEven a).eval tC * ((invEven b).eval tC * (invEven v2).eval tC))) *
      ((haagerupDim δ a : ℂ) * (haagerupDim δ b : ℂ) * ((δ : ℂ) * (dimQ v1).eval tC) *
        (haagerupDim δ v2 : ℂ) * ((δ : ℂ) * (dimQ v3).eval tC)) =
      (tC - 1) ^ 2 * tC * (dimQ v1).eval tC * (dimQ v3).eval tC := by
    have h11 : (Zt.mk (-1) 1).eval tC = tC - 1 := by
      simp only [Zt.eval, Int.cast_neg, Int.cast_one]; ring
    rw [h11]
    calc (tC - 1) * (tC - 1) *
          ((invEven a).eval tC * ((invEven b).eval tC * (invEven v2).eval tC)) *
          ((haagerupDim δ a : ℂ) * (haagerupDim δ b : ℂ) * ((δ : ℂ) * (dimQ v1).eval tC) *
            (haagerupDim δ v2 : ℂ) * ((δ : ℂ) * (dimQ v3).eval tC))
        = (tC - 1) ^ 2 *
          (((haagerupDim δ a : ℂ) * (invEven a).eval tC) *
            ((haagerupDim δ b : ℂ) * (invEven b).eval tC) *
            ((haagerupDim δ v2 : ℂ) * (invEven v2).eval tC)) *
          ((δ : ℂ) ^ 2 * (dimQ v1).eval tC * (dimQ v3).eval tC) := by ring
      _ = (tC - 1) ^ 2 * tC * (dimQ v1).eval tC * (dimQ v3).eval tC := by
          rw [hea, heb, he2]; dsimp only [tC]; ring
  calc ((Zt.mk (-1) 1).eval tC * (Zt.mk (-1) 1).eval tC *
          ((invEven a).eval tC * ((invEven b).eval tC * (invEven v2).eval tC)) *
          (if (v1 == 3 && v3 == 3) = true then Zt.mk (-3) 1
            else if (v1 == 3 || v3 == 3) = true then Zt.ofInt 3 else Zt.mk (-6) 3).eval tC) *
        ((haagerupDim δ a : ℂ) * (haagerupDim δ b : ℂ) * ((δ : ℂ) * (dimQ v1).eval tC) *
          (haagerupDim δ v2 : ℂ) * ((δ : ℂ) * (dimQ v3).eval tC))
      = (tC - 1) ^ 2 * tC * (dimQ v1).eval tC * (dimQ v3).eval tC *
          (if (v1 == 3 && v3 == 3) = true then Zt.mk (-3) 1
            else if (v1 == 3 || v3 == 3) = true then Zt.ofInt 3 else Zt.mk (-6) 3).eval tC := by
          rw [← hbase]; ring
    _ = 9 * (tC - 1) ^ 3 := by
        fin_cases v1 <;> fin_cases v3 <;>
          simp only [isEvenV] at h1 h3
        all_goals first
          | contradiction
          | (simp +decide only [dimQ, Zt.eval, Zt.one, Zt.ofInt, ↓reduceIte];
              push_cast; linear_combination 3 * (tC - 1) ^ 2 * ht)
          | (simp +decide only [dimQ, Zt.eval, ↓reduceIte];
              push_cast; linear_combination (tC - 1) ^ 2 * (tC ^ 2 - 2 * tC + 3) * ht)

private lemma path4_parities {a b : Fin 10} (ha : isEvenV a = true)
    (p : Path4 haagerupGraph a b) :
    isEvenV p.v₁ = false ∧ isEvenV p.v₂ = true ∧ isEvenV p.v₃ = false := by
  have h1 := haagerupAdj_isEvenV a p.v₁ p.adj₀₁
  have h2 := haagerupAdj_isEvenV p.v₁ p.v₂ p.adj₁₂
  have h3 := haagerupAdj_isEvenV p.v₂ p.v₃ p.adj₂₃
  rw [ha] at h1
  have hp1 : isEvenV p.v₁ = false := by
    cases hv : isEvenV p.v₁
    · rfl
    · rw [hv] at h1; exact absurd h1 (by decide)
  rw [hp1] at h2
  have hp2 : isEvenV p.v₂ = true := by
    cases hv : isEvenV p.v₂
    · rw [hv] at h2; exact absurd h2 (by decide)
    · rfl
  rw [hp2] at h3
  have hp3 : isEvenV p.v₃ = false := by
    cases hv : isEvenV p.v₃
    · rfl
    · rw [hv] at h3; exact absurd h3 (by decide)
  exact ⟨hp1, hp2, hp3⟩

private lemma haagerup_t_sq_complex {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0) :
    (((q₀ + q₀⁻¹ : ℝ) : ℂ) ^ 2) ^ 2 = 5 * ((q₀ + q₀⁻¹ : ℝ) : ℂ) ^ 2 - 3 := by
  have h := congrArg Complex.ofReal (haagerup_t_props hq₀ hpoly).left
  simpa using h

private lemma conj_tl4Gen_zero_eq {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0)
    (a b : Fin 10) (ha : isEvenV a = true) :
    (3 : ℂ) • conjFinMat (haagerupEigen hq₀ hpoly) a b
      (tl4Gen haagerupGraph (haagerupEigen hq₀ hpoly).dim a b 0) =
    ((q₀ + q₀⁻¹ : ℝ) : ℂ) • matEval (paths4List a b).length
      (((q₀ + q₀⁻¹ : ℝ) : ℂ) ^ 2) (E0Mat a b) := by
  set δ : ℝ := q₀ + q₀⁻¹
  set E := haagerupEigen hq₀ hpoly
  have ht := haagerup_t_sq_complex hq₀ hpoly
  ext i j
  set p := path4EquivFin a b i
  set q := path4EquivFin a b j
  have hp_par := path4_parities ha p
  simp only [Matrix.smul_apply, smul_eq_mul, conjFinMat, Matrix.of_apply, tl4Gen_zero_apply,
    matEval, E0Mat, matGet_matOfList]
  -- Identify tuple components of `paths4List` with `p.v₁, p.v₂, p.v₃` and `q.v₁, q.v₂, q.v₃`.
  change (3 : ℂ) * (pathSqrt E p * (if a = p.v₂ ∧ p.v₂ = q.v₂ ∧ p.v₃ = q.v₃ then
      ((Real.sqrt (E.dim p.v₁ * E.dim q.v₁) / E.dim a : ℝ) : ℂ) else 0) * (pathSqrt E q)⁻¹) =
    (δ : ℂ) * (if (a == p.v₂ && p.v₂ == q.v₂ && p.v₃ == q.v₃) = true then
      (Zt.ofInt 3).mul ((dimQ p.v₁).mul (invEven a)) else Zt.zero).eval ((δ : ℂ) ^ 2)
  split_ifs with h hb hb
  · have hratio : pathSqrt E p * ((Real.sqrt (E.dim p.v₁ * E.dim q.v₁) / E.dim a : ℝ) : ℂ) *
        (pathSqrt E q)⁻¹ = ((E.dim p.v₁ / E.dim a : ℝ) : ℂ) := by
      have hc : 0 < E.dim p.v₂ * E.dim p.v₃ := mul_pos (E.pos p.v₂) (E.pos p.v₃)
      simpa only [pathSqrt, h.right.left, h.right.right, mul_assoc] using
        sqrt_conj_ratio (d := E.dim a) (E.pos p.v₁) (E.pos q.v₁) hc
    rw [hratio, Complex.ofReal_div, Zt.eval_mul ht, Zt.eval_mul ht, Zt.eval_ofInt]
    have ha_ne : ((E.dim a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (E.pos a))
    have hda := dim_even_mul_invEven ht a ha
    have hdp1 := dim_odd_eq_dimQ δ p.v₁ hp_par.left
    simp only [E, haagerupEigen_dim] at ha_ne ⊢
    rw [mul_div_assoc', div_eq_iff ha_ne, hdp1]
    linear_combination -3 * (δ : ℂ) * (dimQ p.v₁).eval ((δ : ℂ) ^ 2) * hda
  · exact absurd (by simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]; exact h) hb
  · exact absurd (by simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using hb) h
  · simp [Zt.eval_zero]

private lemma conj_tl4Gen_one_eq {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0)
    (a b : Fin 10) (ha : isEvenV a = true) :
    (3 : ℂ) • conjFinMat (haagerupEigen hq₀ hpoly) a b
      (tl4Gen haagerupGraph (haagerupEigen hq₀ hpoly).dim a b 1) =
    ((q₀ + q₀⁻¹ : ℝ) : ℂ) • matEval (paths4List a b).length
      (((q₀ + q₀⁻¹ : ℝ) : ℂ) ^ 2) (E1Mat a b) := by
  set δ : ℝ := q₀ + q₀⁻¹
  set E := haagerupEigen hq₀ hpoly
  have ht := haagerup_t_sq_complex hq₀ hpoly
  ext i j
  set p := path4EquivFin a b i
  set q := path4EquivFin a b j
  have hp_par := path4_parities ha p
  simp only [Matrix.smul_apply, smul_eq_mul, conjFinMat, Matrix.of_apply, tl4Gen_one_apply,
    matEval, E1Mat, matGet_matOfList]
  -- Identify tuple components of `paths4List` with `p.v₁, p.v₂, p.v₃` and `q.v₁, q.v₂, q.v₃`.
  change (3 : ℂ) * (pathSqrt E p * (if p.v₁ = p.v₃ ∧ p.v₁ = q.v₁ ∧ p.v₃ = q.v₃ then
      ((Real.sqrt (E.dim p.v₂ * E.dim q.v₂) / E.dim p.v₁ : ℝ) : ℂ) else 0) * (pathSqrt E q)⁻¹) =
    (δ : ℂ) * (if (p.v₁ == p.v₃ && p.v₁ == q.v₁ && p.v₃ == q.v₃) = true then
      (dimQ p.v₂).mul (invTOdd p.v₁) else Zt.zero).eval ((δ : ℂ) ^ 2)
  split_ifs with h hb hb
  · have hratio : pathSqrt E p * ((Real.sqrt (E.dim p.v₂ * E.dim q.v₂) / E.dim p.v₁ : ℝ) : ℂ) *
        (pathSqrt E q)⁻¹ = ((E.dim p.v₂ / E.dim p.v₁ : ℝ) : ℂ) := by
      have hc : 0 < E.dim p.v₁ * E.dim p.v₃ := mul_pos (E.pos p.v₁) (E.pos p.v₃)
      have hp_eq : E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ = E.dim p.v₂ * (E.dim p.v₁ * E.dim p.v₃) :=
        by ring
      have hq_eq : E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ = E.dim q.v₂ * (E.dim p.v₁ * E.dim p.v₃) :=
        by rw [← h.right.left, ← h.right.right]; ring
      simpa only [pathSqrt, hp_eq, hq_eq] using
        sqrt_conj_ratio (d := E.dim p.v₁) (E.pos p.v₂) (E.pos q.v₂) hc
    rw [hratio, Complex.ofReal_div, Zt.eval_mul ht]
    have hp1_ne : ((E.dim p.v₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (E.pos p.v₁))
    have hdp2 := dim_even_eq_dimQ δ p.v₂ hp_par.right.left
    have hdp1 := dim_odd_mul_delta_invTOdd ht p.v₁ hp_par.left
    simp only [E, haagerupEigen_dim] at hp1_ne ⊢
    rw [mul_div_assoc', div_eq_iff hp1_ne, hdp2]
    linear_combination -(dimQ p.v₂).eval ((δ : ℂ) ^ 2) * hdp1
  · exact absurd (by simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]; exact h) hb
  · exact absurd (by simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using hb) h
  · simp [Zt.eval_zero]

private lemma conj_tl4Gen_two_eq {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0)
    (a b : Fin 10) (ha : isEvenV a = true) (hb : isEvenV b = true) :
    (3 : ℂ) • conjFinMat (haagerupEigen hq₀ hpoly) a b
      (tl4Gen haagerupGraph (haagerupEigen hq₀ hpoly).dim a b 2) =
    ((q₀ + q₀⁻¹ : ℝ) : ℂ) • matEval (paths4List a b).length
      (((q₀ + q₀⁻¹ : ℝ) : ℂ) ^ 2) (E2Mat a b) := by
  set δ : ℝ := q₀ + q₀⁻¹
  set E := haagerupEigen hq₀ hpoly
  have ht := haagerup_t_sq_complex hq₀ hpoly
  ext i j
  set p := path4EquivFin a b i
  set q := path4EquivFin a b j
  have hp_par := path4_parities ha p
  simp only [Matrix.smul_apply, smul_eq_mul, conjFinMat, Matrix.of_apply, tl4Gen_two_apply,
    matEval, E2Mat, matGet_matOfList]
  -- Identify tuple components of `paths4List` with `p.v₁, p.v₂, p.v₃` and `q.v₁, q.v₂, q.v₃`.
  change (3 : ℂ) * (pathSqrt E p * (if p.v₂ = b ∧ p.v₁ = q.v₁ ∧ p.v₂ = q.v₂ then
      ((Real.sqrt (E.dim p.v₃ * E.dim q.v₃) / E.dim b : ℝ) : ℂ) else 0) * (pathSqrt E q)⁻¹) =
    (δ : ℂ) * (if (p.v₂ == b && p.v₁ == q.v₁ && p.v₂ == q.v₂) = true then
      (Zt.ofInt 3).mul ((dimQ p.v₃).mul (invEven b)) else Zt.zero).eval ((δ : ℂ) ^ 2)
  split_ifs with h hb' hb'
  · have hratio : pathSqrt E p * ((Real.sqrt (E.dim p.v₃ * E.dim q.v₃) / E.dim b : ℝ) : ℂ) *
        (pathSqrt E q)⁻¹ = ((E.dim p.v₃ / E.dim b : ℝ) : ℂ) := by
      have hc : 0 < E.dim p.v₁ * E.dim p.v₂ := mul_pos (E.pos p.v₁) (E.pos p.v₂)
      have hp_eq : E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ = E.dim p.v₃ * (E.dim p.v₁ * E.dim p.v₂) :=
        by ring
      have hq_eq : E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ = E.dim q.v₃ * (E.dim p.v₁ * E.dim p.v₂) :=
        by rw [← h.right.left, ← h.right.right]; ring
      simpa only [pathSqrt, hp_eq, hq_eq] using
        sqrt_conj_ratio (d := E.dim b) (E.pos p.v₃) (E.pos q.v₃) hc
    rw [hratio, Complex.ofReal_div, Zt.eval_mul ht, Zt.eval_mul ht, Zt.eval_ofInt]
    have hb_ne : ((E.dim b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (E.pos b))
    have hdb := dim_even_mul_invEven ht b hb
    have hdp3 := dim_odd_eq_dimQ δ p.v₃ hp_par.right.right
    simp only [E, haagerupEigen_dim] at hb_ne ⊢
    rw [mul_div_assoc', div_eq_iff hb_ne, hdp3]
    linear_combination -3 * (δ : ℂ) * (dimQ p.v₃).eval ((δ : ℂ) ^ 2) * hdb
  · exact absurd (by simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]; exact h) hb'
  · exact absurd (by simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using hb') h
  · simp [Zt.eval_zero]

private lemma conj_haagerupS_eq {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0)
    (a b : Fin 10) (ha : isEvenV a = true) (hb : isEvenV b = true) :
    (3 : ℂ) • conjFinMat (haagerupEigen hq₀ hpoly) a b
      ((haagerupS (haagerupEigen hq₀ hpoly)).toMatrix a b) =
    matEval (paths4List a b).length (((q₀ + q₀⁻¹ : ℝ) : ℂ) ^ 2) (SreMat a b) +
      haagerupLam ((q₀ + q₀⁻¹) ^ 2) •
        matEval (paths4List a b).length (((q₀ + q₀⁻¹ : ℝ) : ℂ) ^ 2) (SimMat a b) := by
  set δ : ℝ := q₀ + q₀⁻¹
  set E := haagerupEigen hq₀ hpoly
  have ht := haagerup_t_sq_complex hq₀ hpoly
  ext i j
  set p := path4EquivFin a b i
  set q := path4EquivFin a b j
  have hq_par := path4_parities ha q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, conjFinMat, Matrix.of_apply,
    GPA4.toMatrix_apply, matEval, SreMat, SimMat, matGet_matOfList]
  have hlop := haagerupS_toLopsided E (Loop8.ofPath4 p q)
  rw [GPA4.toLopsided_ofPath4 E.pos] at hlop
  have hA : haagerupLoopA (Loop8.ofPath4 p q) =
      loopARaw a b p.v₁ p.v₂ p.v₃ q.v₁ q.v₂ q.v₃ := haagerupLoopA_ofPath4 ha p q
  have hB : haagerupLoopB (Loop8.ofPath4 p q) =
      loopBRaw a b p.v₁ p.v₂ p.v₃ q.v₁ q.v₂ q.v₃ := haagerupLoopB_ofPath4 ha p q
  have hdenom_pos : 0 < E.dim a * E.dim b * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ := by
    have := E.pos a; have := E.pos b; have := E.pos q.v₁; have := E.pos q.v₂; have := E.pos q.v₃
    positivity
  have hdenom_ne :
      (((E.dim a * E.dim b * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hdenom_pos)
  have hprod_sqrt :
      pathSqrt E p * (pathSqrt E q)⁻¹ *
        (((E.dim a * E.dim b * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ : ℝ) : ℂ)) =
      ((E.dim a * E.dim b *
        Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ *
          E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃) : ℝ) : ℂ) := by
    rw [mul_assoc, mul_comm (pathSqrt E q)⁻¹, ← mul_assoc,
      mul_inv_eq_iff_eq_mul₀ (pathSqrt_ne_zero E q)]
    simp only [pathSqrt, ← Complex.ofReal_mul]
    congr 1
    have hp_nn : 0 ≤ E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ := by
      have := E.pos p.v₁; have := E.pos p.v₂; have := E.pos p.v₃; positivity
    have hq_nn : 0 ≤ E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ := by
      have := E.pos q.v₁; have := E.pos q.v₂; have := E.pos q.v₃; positivity
    have hsq : Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ *
        E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃) =
        Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) *
        Real.sqrt (E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃) := by
      rw [← Real.sqrt_mul hp_nn]; congr 1; ring
    rw [hsq]
    have hqsq := Real.mul_self_sqrt hq_nn
    linear_combination
      -(E.dim a * E.dim b * Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃)) * hqsq
  have hconj_eq :
      pathSqrt E p * haagerupS E (Loop8.ofPath4 p q) * (pathSqrt E q)⁻¹ *
        (((E.dim a * E.dim b * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ : ℝ) : ℂ)) =
      haagerupU (δ ^ 2) (Loop8.ofPath4 p q) := by
    calc pathSqrt E p * haagerupS E (Loop8.ofPath4 p q) * (pathSqrt E q)⁻¹ *
            (((E.dim a * E.dim b * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ : ℝ) : ℂ))
        = (pathSqrt E p * (pathSqrt E q)⁻¹ *
            (((E.dim a * E.dim b * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ : ℝ) : ℂ))) *
            haagerupS E (Loop8.ofPath4 p q) := by ring
      _ = haagerupU (δ ^ 2) (Loop8.ofPath4 p q) := by rw [hprod_sqrt, hlop]
  have hsf := sFactor3_mul_denom ht ha hb hq_par.left hq_par.right.left hq_par.right.right
  refine mul_right_cancel₀ hdenom_ne ?_
  calc (3 : ℂ) * (pathSqrt E p * haagerupS E (Loop8.ofPath4 p q) * (pathSqrt E q)⁻¹) *
          (((E.dim a * E.dim b * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ : ℝ) : ℂ))
      = 3 * haagerupU (δ ^ 2) (Loop8.ofPath4 p q) := by rw [← hconj_eq]; ring
    _ = 9 * ((δ : ℂ) ^ 2 - 1) ^ 3 *
          ((loopARaw a b p.v₁ p.v₂ p.v₃ q.v₁ q.v₂ q.v₃ : ℂ) +
            (loopBRaw a b p.v₁ p.v₂ p.v₃ q.v₁ q.v₂ q.v₃ : ℂ) * haagerupLam (δ ^ 2)) := by
        rw [haagerupU_eq, hA, hB]; push_cast; ring
    _ = (Zt.eval ((δ : ℂ) ^ 2)
            ((Zt.ofInt (loopARaw a b p.v₁ p.v₂ p.v₃ q.v₁ q.v₂ q.v₃)).mul
              (sFactor3 a b q.v₁ q.v₂ q.v₃)) +
          haagerupLam (δ ^ 2) * Zt.eval ((δ : ℂ) ^ 2)
            ((Zt.ofInt (loopBRaw a b p.v₁ p.v₂ p.v₃ q.v₁ q.v₂ q.v₃)).mul
              (sFactor3 a b q.v₁ q.v₂ q.v₃))) *
        (((E.dim a * E.dim b * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ : ℝ) : ℂ)) := by
        rw [Zt.eval_mul ht, Zt.eval_mul ht, Zt.eval_ofInt, Zt.eval_ofInt]
        simp only [E, haagerupEigen_dim]
        rw [← hsf]; ring

/-- Exact scalar identities matching the 243-scaled Jones-Wenzl coefficients to `Zt` elements. -/
private lemma jw4_scaled_coeffs {δC : ℂ} (ht : (δC ^ 2) ^ 2 = 5 * δC ^ 2 - 3)
    (hδne : δC ≠ 0) (ht1ne : δC ^ 2 - 1 ≠ 0) (ht2ne : δC ^ 2 - 2 ≠ 0) :
    243 * ((δC ^ 2 - 1) / (δC * (δC ^ 2 - 2))) * (δC / 3) = (Zt.mk 0 27).eval (δC ^ 2) ∧
    243 * (δC ^ 2 / (δC * (δC ^ 2 - 2))) * (δC / 3) = (Zt.mk (-81) 54).eval (δC ^ 2) ∧
    243 * (δC / (δC * (δC ^ 2 - 2))) * (δC / 3) * (δC / 3) = (Zt.mk (-27) 18).eval (δC ^ 2) ∧
    243 * (δC ^ 3 / ((δC ^ 2 - 1) * δC * (δC ^ 2 - 2))) * (δC / 3) * (δC / 3) =
      (Zt.mk 27 9).eval (δC ^ 2) ∧
    243 * (1 / (δC * (δC ^ 2 - 2))) * (δC / 3) * (δC / 3) * (δC / 3) =
      (Zt.mk (-9) 6).eval (δC ^ 2) ∧
    243 * (δC ^ 2 / ((δC ^ 2 - 1) * δC * (δC ^ 2 - 2))) *
      (δC / 3) * (δC / 3) * (δC / 3) = (Zt.mk 9 3).eval (δC ^ 2) ∧
    243 * (δC / ((δC ^ 2 - 1) * δC * (δC ^ 2 - 2))) *
      (δC / 3) * (δC / 3) * (δC / 3) * (δC / 3) = (Zt.mk 3 1).eval (δC ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Zt.eval, Int.cast_zero, Int.cast_ofNat, zero_add]
    field_simp [hδne, ht2ne]; linear_combination -81 * ht
  · simp only [Zt.eval, Int.cast_neg, Int.cast_ofNat]
    field_simp [hδne, ht2ne]; linear_combination -162 * ht
  · simp only [Zt.eval, Int.cast_neg, Int.cast_ofNat]
    field_simp [hδne, ht2ne]; linear_combination -162 * ht
  · simp only [Zt.eval, Int.cast_ofNat]
    field_simp [hδne, ht1ne, ht2ne]; linear_combination -81 * (δC ^ 2 + 2) * ht
  · simp only [Zt.eval, Int.cast_neg, Int.cast_ofNat]
    field_simp [hδne, ht2ne]; linear_combination -162 * ht
  · simp only [Zt.eval, Int.cast_ofNat]
    field_simp [hδne, ht1ne, ht2ne]; linear_combination -81 * (δC ^ 2 + 2) * ht
  · simp only [Zt.eval, Int.cast_ofNat]
    field_simp [hδne, ht1ne, ht2ne]; linear_combination -81 * (δC ^ 2 + 2) * ht

/-- Unfolding `matEval` of `F243Mat a b` into its 14-term polynomial in
`E0Mat`, `E1Mat`, `E2Mat`. -/
private lemma matEval_F243Mat {t : ℂ} (ht : t ^ 2 = 5 * t - 3) (a b : Fin 10) :
    let n := (paths4List a b).length
    let A0 := matEval n t (E0Mat a b)
    let A1 := matEval n t (E1Mat a b)
    let A2 := matEval n t (E2Mat a b)
    matEval n t (F243Mat a b) =
      (243 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
      - (Zt.mk 0 27).eval t • A0
      - (Zt.mk (-81) 54).eval t • A1
      - (Zt.mk 0 27).eval t • A2
      + (Zt.mk (-27) 18).eval t • (A0 * A1)
      + (Zt.mk (-27) 18).eval t • (A1 * A0)
      + (Zt.mk (-27) 18).eval t • (A1 * A2)
      + (Zt.mk (-27) 18).eval t • (A2 * A1)
      + (Zt.mk 27 9).eval t • (A0 * A2)
      - (Zt.mk (-9) 6).eval t • (A0 * A1 * A2)
      - (Zt.mk (-9) 6).eval t • (A2 * A1 * A0)
      - (Zt.mk 9 3).eval t • (A0 * A2 * A1)
      - (Zt.mk 9 3).eval t • (A1 * (A0 * A2))
      + (Zt.mk 3 1).eval t • (A1 * (A0 * A2) * A1) := by
  have he0m : IsMat (paths4List a b).length (E0Mat a b) := isMat_matOfList _ _
  have he1m : IsMat (paths4List a b).length (E1Mat a b) := isMat_matOfList _ _
  have he2m : IsMat (paths4List a b).length (E2Mat a b) := isMat_matOfList _ _
  have hm01 := isMat_matMul (B := E1Mat a b) he0m
  have hm10 := isMat_matMul (B := E0Mat a b) he1m
  have hm12 := isMat_matMul (B := E2Mat a b) he1m
  have hm21 := isMat_matMul (B := E1Mat a b) he2m
  have hm02 := isMat_matMul (B := E2Mat a b) he0m
  have hm012 := isMat_matMul (B := E2Mat a b) hm01
  have hm210 := isMat_matMul (B := E0Mat a b) hm21
  have hm021 := isMat_matMul (B := E1Mat a b) hm02
  have hm102 := isMat_matMul (B := matMul (paths4List a b).length (E0Mat a b) (E2Mat a b)) he1m
  have hm1021 := isMat_matMul (B := E1Mat a b) hm102
  have h1 := isMat_matSub (isMat_matId (paths4List a b).length (Zt.ofInt 243))
    (isMat_matSmul ⟨0, 27⟩ he0m)
  have h2 := isMat_matSub h1 (isMat_matSmul ⟨-81, 54⟩ he1m)
  have h3 := isMat_matSub h2 (isMat_matSmul ⟨0, 27⟩ he2m)
  have h4 := isMat_matAdd h3 (isMat_matSmul ⟨-27, 18⟩ hm01)
  have h5 := isMat_matAdd h4 (isMat_matSmul ⟨-27, 18⟩ hm10)
  have h6 := isMat_matAdd h5 (isMat_matSmul ⟨-27, 18⟩ hm12)
  have h7 := isMat_matAdd h6 (isMat_matSmul ⟨-27, 18⟩ hm21)
  have h8 := isMat_matAdd h7 (isMat_matSmul ⟨27, 9⟩ hm02)
  have h9 := isMat_matSub h8 (isMat_matSmul ⟨-9, 6⟩ hm012)
  have h10 := isMat_matSub h9 (isMat_matSmul ⟨-9, 6⟩ hm210)
  have h11 := isMat_matSub h10 (isMat_matSmul ⟨9, 3⟩ hm021)
  have h12 := isMat_matSub h11 (isMat_matSmul ⟨9, 3⟩ hm102)
  dsimp only [F243Mat]
  rw [matEval_matAdd _ h12 (isMat_matSmul _ hm1021),
    matEval_matSub _ h11 (isMat_matSmul _ hm102),
    matEval_matSub _ h10 (isMat_matSmul _ hm021),
    matEval_matSub _ h9 (isMat_matSmul _ hm210),
    matEval_matSub _ h8 (isMat_matSmul _ hm012),
    matEval_matAdd _ h7 (isMat_matSmul _ hm02),
    matEval_matAdd _ h6 (isMat_matSmul _ hm21),
    matEval_matAdd _ h5 (isMat_matSmul _ hm12),
    matEval_matAdd _ h4 (isMat_matSmul _ hm10),
    matEval_matAdd _ h3 (isMat_matSmul _ hm01),
    matEval_matSub _ h2 (isMat_matSmul _ he2m),
    matEval_matSub _ h1 (isMat_matSmul _ he1m),
    matEval_matSub _ (isMat_matId _ _) (isMat_matSmul _ he0m),
    matEval_matId, Zt.eval_ofInt,
    matEval_matSmul ht _ he0m, matEval_matSmul ht _ he1m, matEval_matSmul ht _ he2m,
    matEval_matSmul ht _ hm01, matEval_matSmul ht _ hm10, matEval_matSmul ht _ hm12,
    matEval_matSmul ht _ hm21, matEval_matSmul ht _ hm02, matEval_matSmul ht _ hm012,
    matEval_matSmul ht _ hm210, matEval_matSmul ht _ hm021, matEval_matSmul ht _ hm102,
    matEval_matSmul ht _ hm1021,
    matEval_matMul ht hm102 he1m, matEval_matMul ht he1m hm02,
    matEval_matMul ht hm02 he1m, matEval_matMul ht hm21 he0m, matEval_matMul ht hm01 he2m,
    matEval_matMul ht he0m he2m, matEval_matMul ht he2m he1m, matEval_matMul ht he1m he2m,
    matEval_matMul ht he1m he0m, matEval_matMul ht he0m he1m]
  norm_num

/-- Scaled expansion of `243 • conjFinMat E (jw4Matrix E a b)` as `matEval (F243Mat a b)`. -/
private lemma conj_jw4Matrix_eq {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0)
    (a b : Fin 10) (ha : isEvenV a = true) (hb : isEvenV b = true) :
    (243 : ℂ) • conjFinMat (haagerupEigen hq₀ hpoly) a b
      (jw4Matrix (haagerupEigen hq₀ hpoly) a b) =
    matEval (paths4List a b).length (((q₀ + q₀⁻¹ : ℝ) : ℂ) ^ 2) (F243Mat a b) := by
  set δ : ℝ := q₀ + q₀⁻¹
  set δC : ℂ := (δ : ℂ)
  set E := haagerupEigen hq₀ hpoly
  have ht : (δC ^ 2) ^ 2 = 5 * δC ^ 2 - 3 := haagerup_t_sq_complex hq₀ hpoly
  have htgt4 : 4 < δ ^ 2 := (haagerup_t_props hq₀ hpoly).right
  have hδpos : 0 < δ := by
    have : 0 < q₀ := by linarith
    positivity
  have hδne : δC ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδpos)
  have ht1ne : δC ^ 2 - 1 ≠ 0 := by
    have h : (δ ^ 2 - 1 : ℝ) ≠ 0 := by linarith
    simpa [δC] using Complex.ofReal_ne_zero.mpr h
  have ht2ne : δC ^ 2 - 2 ≠ 0 := by
    have h : (δ ^ 2 - 2 : ℝ) ≠ 0 := by linarith
    simpa [δC] using Complex.ofReal_ne_zero.mpr h
  have hq2 : TauCeti.qInt ℂ δC 2 = δC := TauCeti.qInt_two δC
  have hq3 : TauCeti.qInt ℂ δC 3 = δC ^ 2 - 1 := TauCeti.qInt_three δC
  have hq4 : TauCeti.qInt ℂ δC 4 = δC * (δC ^ 2 - 2) := by
    rw [TauCeti.qInt_add_two δC 2, hq3, hq2]; ring
  have hjw := congrArg (fun x ↦ conjFinMat E a b (tl4Hom E a b x))
    (jonesWenzl_four_eq δC (by rw [hq2]; exact hδne) (by rw [hq3]; exact ht1ne)
      (by rw [hq4]; exact mul_ne_zero hδne ht2ne))
  rw [← jw4Matrix_def] at hjw
  have h0 : conjFinMat E a b (tl4Hom E a b (TauCeti.TemperleyLieb.e δC 0)) =
      (δC / 3) • matEval (paths4List a b).length (δC ^ 2) (E0Mat a b) := by
    rw [tl4Hom_e]
    have hc := conj_tl4Gen_zero_eq hq₀ hpoly a b ha
    calc conjFinMat E a b (tl4Gen haagerupGraph E.dim a b 0)
        = (3 : ℂ)⁻¹ • ((3 : ℂ) • conjFinMat E a b (tl4Gen haagerupGraph E.dim a b 0)) := by
            rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      _ = (δC / 3) • matEval (paths4List a b).length (δC ^ 2) (E0Mat a b) := by
            rw [hc, smul_smul]; congr 1; ring
  have h1 : conjFinMat E a b (tl4Hom E a b (TauCeti.TemperleyLieb.e δC 1)) =
      (δC / 3) • matEval (paths4List a b).length (δC ^ 2) (E1Mat a b) := by
    rw [tl4Hom_e]
    have hc := conj_tl4Gen_one_eq hq₀ hpoly a b ha
    calc conjFinMat E a b (tl4Gen haagerupGraph E.dim a b 1)
        = (3 : ℂ)⁻¹ • ((3 : ℂ) • conjFinMat E a b (tl4Gen haagerupGraph E.dim a b 1)) := by
            rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      _ = (δC / 3) • matEval (paths4List a b).length (δC ^ 2) (E1Mat a b) := by
            rw [hc, smul_smul]; congr 1; ring
  have h2 : conjFinMat E a b (tl4Hom E a b (TauCeti.TemperleyLieb.e δC 2)) =
      (δC / 3) • matEval (paths4List a b).length (δC ^ 2) (E2Mat a b) := by
    rw [tl4Hom_e]
    have hc := conj_tl4Gen_two_eq hq₀ hpoly a b ha hb
    calc conjFinMat E a b (tl4Gen haagerupGraph E.dim a b 2)
        = (3 : ℂ)⁻¹ • ((3 : ℂ) • conjFinMat E a b (tl4Gen haagerupGraph E.dim a b 2)) := by
            rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      _ = (δC / 3) • matEval (paths4List a b).length (δC ^ 2) (E2Mat a b) := by
            rw [hc, smul_smul]; congr 1; ring
  rcases jw4_scaled_coeffs ht hδne ht1ne ht2ne with ⟨hs_a, hs_b, hs_c, hs_d, hs_f1, hs_f2, hs_g⟩
  rw [hjw, matEval_F243Mat ht a b]
  simp only [map_add, map_sub, map_smul, map_mul, map_one,
    conjFinMat_add, conjFinMat_sub, conjFinMat_smul, conjFinMat_mul, conjFinMat_one,
    hq2, hq3, hq4, h0, h1, h2, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul,
    Matrix.mul_assoc]
  simp only [← mul_assoc, hs_a, hs_b, hs_c, hs_d, hs_f1, hs_f2, hs_g]

/-- Soundness of the certified `ℤ[t][λ]` checker: if `checkBlock a b = true` for even vertices
`a, b`, then `SatisfiesS2Block (haagerupEigen hq₀ hpoly) 1 (haagerupS _) a b`. -/
private theorem checkBlock_sound {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0)
    (a b : Fin 10) (ha : isEvenV a = true) (hb : isEvenV b = true)
    (hcheck : checkBlock a b = true) :
    SatisfiesS2Block (haagerupEigen hq₀ hpoly) 1 (haagerupS (haagerupEigen hq₀ hpoly)) a b := by
  set δ : ℝ := q₀ + q₀⁻¹
  set tC : ℂ := ((δ : ℂ) ^ 2)
  set E := haagerupEigen hq₀ hpoly
  have ht : tC ^ 2 = 5 * tC - 3 := haagerup_t_sq_complex hq₀ hpoly
  have htgt4 : 4 < δ ^ 2 := (haagerup_t_props hq₀ hpoly).right
  have hlam : haagerupLam (δ ^ 2) ^ 2 = (Zt.mk 2 (-1)).eval tC := by
    rw [haagerupLam_sq (by linarith)]
    simp only [Zt.eval, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    push_cast; ring
  simp only [checkBlock, decide_eq_true_eq] at hcheck
  have hsr : IsMat (paths4List a b).length (SreMat a b) := isMat_matOfList _ _
  have hsi : IsMat (paths4List a b).length (SimMat a b) := isMat_matOfList _ _
  have hre : matEval (paths4List a b).length tC (lhsReMat a b) =
      matEval (paths4List a b).length tC (F243Mat a b) :=
    congrArg (matEval (paths4List a b).length tC) hcheck.left
  have him : matEval (paths4List a b).length tC (lhsImMat a b) = 0 := by
    rw [congrArg (matEval (paths4List a b).length tC) hcheck.right, matEval_matZero]
  have hsrsr := isMat_matMul (B := SreMat a b) hsr
  have hsisi := isMat_matMul (B := SimMat a b) hsi
  have hsrsi := isMat_matMul (B := SimMat a b) hsr
  have hsisr := isMat_matMul (B := SreMat a b) hsi
  dsimp only [lhsReMat] at hre
  rw [matEval_matSmul ht _ (isMat_matAdd hsrsr (isMat_matSmul _ hsisi)),
    matEval_matAdd _ hsrsr (isMat_matSmul _ hsisi),
    matEval_matSmul ht _ hsisi, matEval_matMul ht hsr hsr, matEval_matMul ht hsi hsi,
    Zt.eval_ofInt] at hre
  dsimp only [lhsImMat] at him
  rw [matEval_matAdd _ hsrsi hsisr, matEval_matMul ht hsr hsi, matEval_matMul ht hsi hsr] at him
  have hS := conj_haagerupS_eq hq₀ hpoly a b ha hb
  have hF := conj_jw4Matrix_eq hq₀ hpoly a b ha hb
  have h243 :
      (243 : ℂ) • conjFinMat E a b ((haagerupS E).toMatrix a b * (haagerupS E).toMatrix a b) =
      (243 : ℂ) • conjFinMat E a b (jw4Matrix E a b) := by
    rw [conjFinMat_mul, hF, ← hre]
    set A := matEval (paths4List a b).length tC (SreMat a b)
    set B := matEval (paths4List a b).length tC (SimMat a b)
    set lam := haagerupLam (δ ^ 2)
    have hsq :
        ((3 : ℂ) • conjFinMat E a b ((haagerupS E).toMatrix a b)) *
        ((3 : ℂ) • conjFinMat E a b ((haagerupS E).toMatrix a b)) =
        (A * A + (Zt.mk 2 (-1)).eval tC • (B * B)) + lam • (A * B + B * A) := by
      rw [hS, add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, show lam * lam = lam ^ 2 by ring, hlam, smul_add]
      abel
    calc (243 : ℂ) • (conjFinMat E a b ((haagerupS E).toMatrix a b) *
            conjFinMat E a b ((haagerupS E).toMatrix a b))
        = (27 : ℂ) • (((3 : ℂ) • conjFinMat E a b ((haagerupS E).toMatrix a b)) *
            ((3 : ℂ) • conjFinMat E a b ((haagerupS E).toMatrix a b))) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]; norm_num
      _ = (27 : ℂ) • (A * A + (Zt.mk 2 (-1)).eval tC • (B * B)) := by
          rw [hsq, him, smul_zero, add_zero]
      _ = ((27 : ℤ) : ℂ) • (A * A + (Zt.mk 2 (-1)).eval tC • (B * B)) := by norm_num
  have hconj_eq : conjFinMat E a b ((haagerupS E).toMatrix a b * (haagerupS E).toMatrix a b) =
      conjFinMat E a b (jw4Matrix E a b) := by
    have hinv := congrArg (fun M ↦ (243 : ℂ)⁻¹ • M) h243
    simpa [smul_smul] using hinv
  have hmat_eq := conjFinMat_inj E a b hconj_eq
  simp only [SatisfiesS2Block, sub_self, Complex.ofReal_zero, zero_smul, zero_add,
    Complex.ofReal_one, one_smul]
  exact hmat_eq

private lemma checkBlock_row0 : ∀ b : Fin 10, isEvenV b = true → checkBlock 0 b = true := by decide
private lemma checkBlock_row2 : ∀ b : Fin 10, isEvenV b = true → checkBlock 2 b = true := by decide
private lemma checkBlock_row4 : ∀ b : Fin 10, isEvenV b = true → checkBlock 4 b = true := by decide
private lemma checkBlock_row6 : ∀ b : Fin 10, isEvenV b = true → checkBlock 6 b = true := by decide
private lemma checkBlock_row7 : ∀ b : Fin 10, isEvenV b = true → checkBlock 7 b = true := by decide
private lemma checkBlock_row9 : ∀ b : Fin 10, isEvenV b = true → checkBlock 9 b = true := by decide

private lemma checkBlock_all_even (a b : Fin 10) (ha : isEvenV a = true) (hb : isEvenV b = true) :
    checkBlock a b = true := by
  fin_cases a
  · exact checkBlock_row0 b hb
  · simp [isEvenV] at ha
  · exact checkBlock_row2 b hb
  · simp [isEvenV] at ha
  · exact checkBlock_row4 b hb
  · simp [isEvenV] at ha
  · exact checkBlock_row6 b hb
  · exact checkBlock_row7 b hb
  · simp [isEvenV] at ha
  · exact checkBlock_row9 b hb

/-- The explicit Haagerup 4-box `haagerupS` satisfies Equation (0.1) (`S^2 = f^{(4)}`) on every
even-to-even matrix block `ℳ_{a, b}` of `haagerupGraph`. -/
theorem haagerupS_satisfiesS2_all_even {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0)
    (a b : Fin 10) (ha : isEvenV a = true) (hb : isEvenV b = true) :
    SatisfiesS2Block (haagerupEigen hq₀ hpoly) 1 (haagerupS (haagerupEigen hq₀ hpoly)) a b :=
  checkBlock_sound hq₀ hpoly a b ha hb (checkBlock_all_even a b ha hb)

end BlockSoundness

section JointNonVacuity

/-- **Unconditional joint non-vacuity witness** for `haagerup_main_theorem`,
`gpa_obstruction_from_delta`, `gpa_obstruction_theorem`, `omega_neg_one_forces_haagerup`,
and Lemmas 2.1 to 2.3 of arXiv:1302.5148v2.

Exhibits the unique Haagerup root `q₀ > 1`, the positive `(q₀ + q₀⁻¹)`-eigenvector `E` on
`haagerupGraph`, and Peters' explicit 4-box generator `S ∈ GPA4 haagerupGraph` satisfying all
hypotheses jointly:
- `haagerupGraph` is connected and begins like `Γ` (`haagerupGraphBeginsLikeGamma`);
- `E.dim 0 = 1`, `∀ v, 1 ≤ E.dim v`, and `E.dim P = 1 * E.dim Q`;
- `S` is a lowest-weight rotational eigenvector with eigenvalue `ω = -1` and `S_{0123P,0123P} = 1`;
- `S` satisfies Equation (0.1) (`S^2 = f^{(4)}`) on all six matrix blocks required by the main
  theorem (and in fact on every even-to-even matrix block of `haagerupGraph`). -/
theorem haagerup_main_theorem_nonvacuous :
    ∃ (q₀ : ℝ) (E : PositiveEigenvector haagerupGraph (q₀ + q₀⁻¹)) (S : GPA4 haagerupGraph),
      1 < q₀ ∧
      q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0 ∧
      haagerupGraph.Connected ∧
      E.dim haagerupGraphBeginsLikeGamma.v0 = 1 ∧
      (∀ v, 1 ≤ E.dim v) ∧
      E.dim haagerupGraphBeginsLikeGamma.vP = 1 * E.dim haagerupGraphBeginsLikeGamma.vQ ∧
      S.IsRotationalEigenvector E.dim (-1) ∧
      S.IsLowestWeight E.dim ∧
      S (Loop8.ofPath4 haagerupGraphBeginsLikeGamma.p0123P
        haagerupGraphBeginsLikeGamma.p0123P) = 1 ∧
      SatisfiesS2Block E 1 S haagerupGraphBeginsLikeGamma.v0 haagerupGraphBeginsLikeGamma.vP ∧
      SatisfiesS2Block E 1 S haagerupGraphBeginsLikeGamma.v0 haagerupGraphBeginsLikeGamma.vQ ∧
      SatisfiesS2Block E 1 S haagerupGraphBeginsLikeGamma.v2 haagerupGraphBeginsLikeGamma.v2 ∧
      SatisfiesS2Block E 1 S haagerupGraphBeginsLikeGamma.v2 haagerupGraphBeginsLikeGamma.vP ∧
      SatisfiesS2Block E 1 S haagerupGraphBeginsLikeGamma.v2 haagerupGraphBeginsLikeGamma.vQ ∧
      SatisfiesS2Block E 1 S haagerupGraphBeginsLikeGamma.vP haagerupGraphBeginsLikeGamma.vQ := by
  rcases lemma9_four_real_roots.exists with ⟨q₀, hq₀, hpoly, _, _, _⟩
  refine ⟨q₀, haagerupEigen hq₀ hpoly, haagerupS (haagerupEigen hq₀ hpoly),
    hq₀, hpoly, haagerupGraph_connected,
    by rw [haagerupEigen_dim]; rfl,
    fun v ↦ by rw [haagerupEigen_dim]; exact haagerupDim_ge_one hq₀ hpoly v,
    by simp [haagerupEigen_dim, haagerupDim, haagerupGraphBeginsLikeGamma],
    haagerupS_rot _, haagerupS_lw _, haagerupS_0123P hq₀ hpoly,
    haagerupS_satisfiesS2_all_even hq₀ hpoly 0 4 rfl rfl,
    haagerupS_satisfiesS2_all_even hq₀ hpoly 0 7 rfl rfl,
    haagerupS_satisfiesS2_all_even hq₀ hpoly 2 2 rfl rfl,
    haagerupS_satisfiesS2_all_even hq₀ hpoly 2 4 rfl rfl,
    haagerupS_satisfiesS2_all_even hq₀ hpoly 2 7 rfl rfl,
    haagerupS_satisfiesS2_all_even hq₀ hpoly 4 7 rfl rfl⟩

/-- Direct instantiation confirming that the joint witness discharges every hypothesis of
`haagerup_main_theorem`, `gpa_obstruction_from_delta`, `gpa_obstruction_theorem`,
`omega_neg_one_forces_haagerup`, and Lemmas 2.1 to 2.3. -/
example : True := by
  rcases haagerup_main_theorem_nonvacuous with
    ⟨q₀, E, S, hq₀, _, hconn, hdim0, hdim_ge, hr, hrot, hlw, hκ,
      h0P, h0Q, h22, h2P, h2Q, hPQ⟩
  have hr' : E.dim haagerupGraphBeginsLikeGamma.vP = E.dim haagerupGraphBeginsLikeGamma.vQ := by
    simpa using hr
  have _ := haagerup_main_theorem hconn haagerupGraphBeginsLikeGamma E hdim0 hdim_ge hr
    (Or.inl ⟨rfl, rfl⟩) hrot hlw h0P h0Q h22 h2P h2Q hPQ
  have _ := gpa_obstruction_from_delta haagerupGraphBeginsLikeGamma E hdim0 hr
    (Or.inl ⟨rfl, rfl⟩) hrot hlw h0P h0Q h22 h2P h2Q hPQ
  have _ := gpa_obstruction_theorem haagerupGraphBeginsLikeGamma hq₀ E hdim0 hr
    (Or.inl ⟨rfl, rfl⟩) hrot hlw h0P h0Q h22 h2P h2Q hPQ
  have _ := omega_neg_one_forces_haagerup haagerupGraphBeginsLikeGamma hq₀ E hdim0 hr'
    hrot hlw h0P h22 h2P hPQ
  have _ := lemma6_omega_neg_one haagerupGraphBeginsLikeGamma hq₀ E hdim0 hr'
    hrot hlw hκ h22 h2P
  have _ := lemma7_omega_neg_one haagerupGraphBeginsLikeGamma hq₀ E hdim0 hr'
    hrot hlw hκ h22 h2P
  have _ := lemma8_omega_neg_one haagerupGraphBeginsLikeGamma hq₀ E hdim0 hr'
    hrot hlw hκ h22 h2P hPQ
  trivial

end JointNonVacuity

end Papers.arxiv_1302_5148
