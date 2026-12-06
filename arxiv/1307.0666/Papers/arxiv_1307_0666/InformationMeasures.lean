module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eszter Gselmann, "Stability type results concerning the fundamental equation of information of
multiplicative type", arXiv:1307.0666 (v1), https://arxiv.org/abs/1307.0666 (DOI:
10.4064/cm114-1-4). Original paper copyright (c) 2013 Eszter Gselmann, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1307_0666.Multiplicative

/-!
# Information Measures and the Fundamental Equation of Information (`arXiv:1307.0666v1`)

This module formalizes $M$-recursive and $3$-semisymmetric information measures on vector
probability simplices $\Gamma_n$, the fundamental equation of information of multiplicative type
$M$ on the subsimplex domain $D_k$ together with its $\varepsilon$-approximate stability form,
the exact parametric models, and the stability reduction lemma from Eszter Gselmann's paper
*"Stability type results concerning the fundamental equation of information of multiplicative type"*
(`arXiv:1307.0666v1`).

## Main declarations

- `Papers.arxiv_1307_0666.IsMRecursiveVec`, `Papers.arxiv_1307_0666.isMRecursiveVec_def`,
  `Papers.arxiv_1307_0666.isMRecursiveVec_iff`: $M$-recursivity of an information measure
  sequence on $\Gamma_{m + 3}$.
- `Papers.arxiv_1307_0666.IsThreeSemiSymmetricVec`,
  `Papers.arxiv_1307_0666.isThreeSemiSymmetricVec_def`,
  `Papers.arxiv_1307_0666.isThreeSemiSymmetricVec_iff`: $3$-semisymmetry on $\Gamma_3$.
- `Papers.arxiv_1307_0666.multInfoLHS`, `Papers.arxiv_1307_0666.multInfoLHS_def`,
  `Papers.arxiv_1307_0666.multInfoLHS_apply`: left-hand expression
  $f(x) + M(\mathbf{1} - x) f(y / (\mathbf{1} - x))$ of the fundamental equation.
- `Papers.arxiv_1307_0666.IsMultInfoSolution`,
  `Papers.arxiv_1307_0666.isMultInfoSolution_def`,
  `Papers.arxiv_1307_0666.isMultInfoSolution_iff`: exact solutions of the fundamental equation of
  information of multiplicative type $M$ on $D_k$.
- `Papers.arxiv_1307_0666.IsApproxMultInfoSolution`,
  `Papers.arxiv_1307_0666.isApproxMultInfoSolution_def`,
  `Papers.arxiv_1307_0666.isApproxMultInfoSolution_iff`: $\varepsilon$-approximate solutions on
  $D_k$.
- `Papers.arxiv_1307_0666.multInfoModel`, `Papers.arxiv_1307_0666.multInfoModel_def`,
  `Papers.arxiv_1307_0666.multInfoModel_apply`, `Papers.arxiv_1307_0666.multEntropyModel`,
  `Papers.arxiv_1307_0666.multEntropyModel_zero`,
  `Papers.arxiv_1307_0666.multEntropyModel_succ`,
  `Papers.arxiv_1307_0666.multEntropyModel_two`,
  `Papers.arxiv_1307_0666.multEntropyModel_three`,
  `Papers.arxiv_1307_0666.multEntropyModel_of_neZero`: exact parametric models for solutions of
  the fundamental equation and for $M$-recursive $3$-semisymmetric information measures.
- `Papers.arxiv_1307_0666.isMultInfoSolution_of_isMRecursiveVec_and_isThreeSemiSymmetricVec`:
  derivation of the fundamental equation for $f(x) = I_2(\mathbf{1} - x, x)$ from $M$-recursivity
  and $3$-semisymmetry.
- `Papers.arxiv_1307_0666.isMultInfoSolution_multInfoModel`,
  `Papers.arxiv_1307_0666.isMRecursiveVec_multEntropyModel`,
  `Papers.arxiv_1307_0666.isThreeSemiSymmetricVec_multEntropyModel`,
  `Papers.arxiv_1307_0666.multEntropyModel_two_vecCons_one_sub`: model exactness theorems and
  two-outcome bridge identity.
- `Papers.arxiv_1307_0666.isApproxMultInfoSolution_of_approx_recursivity`: reduction of
  approximate recursivity and approximate $3$-semisymmetry on $\Gamma_3$ to
  $(\varepsilon_1 + 2\varepsilon_2)$-approximate solution of the fundamental equation on $D_k$.
- Non-vacuity and non-tautology witnesses (`isMultInfoSolution_zero`,
  `exists_not_isMultInfoSolution`, `isMRecursiveVec_zero`, `exists_not_isMRecursiveVec`,
  `isThreeSemiSymmetricVec_zero`, `exists_not_isThreeSemiSymmetricVec`, and sharpness checks for
  `IsMultOnBox` and dimension $0$).

## Source correspondence

- Section 1 (`main.tex`, lines 129–152, Definitions 1.1–1.2): definitions of information measure,
  $M$-recursivity (`IsMRecursiveVec`), and $3$-semisymmetry (`IsThreeSemiSymmetricVec`).
- Section 1 (`main.tex`, lines 155–167, Theorem 1.1, equation `(5)`): fundamental equation of
  information of multiplicative type (`multInfoLHS`, `IsMultInfoSolution`) and derivation of the
  functional equation for $f(x) = I_2(\mathbf{1} - x, x)$
  (`isMultInfoSolution_of_isMRecursiveVec_and_isThreeSemiSymmetricVec`).
- Section 3 (`main.tex`, lines 191–205, Theorem 3.1, equations `(6)` and `(7)`): approximate
  fundamental equation (`IsApproxMultInfoSolution`) and parametric solution model
  (`multInfoModel`, `isMultInfoSolution_multInfoModel`).
- Section 3 (`main.tex`, lines 366–367 and 464–469, Theorem 3.2): parametric information measure
  model (`multEntropyModel`, `isMRecursiveVec_multEntropyModel`,
  `isThreeSemiSymmetricVec_multEntropyModel`, `multEntropyModel_two_vecCons_one_sub`).
- Section 3 (`main.tex`, lines 379–423, equation `(21)` in proof of Theorem 3.2):
  triangle-inequality reduction from approximate $3$-recursivity and $3$-semisymmetry to
  `IsApproxMultInfoSolution` (`isApproxMultInfoSolution_of_approx_recursivity`).

## Formalization notes

None in the formalized statements. In Section 3 of `main.tex`, the proof of Theorem 3.2 writes
`d = b - a` (line 447) and uses `+ d * (M(p_1) - 1)` in the auxiliary definition of $J_n$
(line 465), whereas the statement of Theorem 3.2 (line 367) uses `- d * (M(p_1) - 1)`, for which
the matching parameter is `d = a - b` (`multEntropyModel_two_vecCons_one_sub`). Lines 405–419 also
contain typographical swaps between `x` and `y` in equation `(21)`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1307_0666

/-! ### Information Measure Properties and the Fundamental Equation -/

/-- **Definition 1.2(i)** (`main.tex:136-145`): a sequence of functions
$I_n : \Gamma_n \to \mathbb{R}$ is $M$-recursive if for all $m \in \mathbb{N}$ and
$p \in \Gamma_{m + 3}$,
$I_{m + 3}(p) = I_{m + 2}(\mathrm{contractFirstTwoVec}\; p) +
M(p_0 + p_1)\, I_2(\mathrm{normalizeFirstTwoVec}\; p)$,
following Lean's convention $0 / (0 + 0) = 0$. -/
@[expose, nolint defsWithUnderscore]
def IsMRecursiveVec (k : ℕ) (M : (Fin k → ℝ) → ℝ)
    (I : ∀ n, (Fin n → Fin k → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) ⦃p : Fin (m + 3) → Fin k → ℝ⦄, p ∈ probSimplexVec k (m + 3) →
    I (m + 3) p =
      I (m + 2) (contractFirstTwoVec p) + M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)

lemma isMRecursiveVec_def (k : ℕ) (M : (Fin k → ℝ) → ℝ)
    (I : ∀ n, (Fin n → Fin k → ℝ) → ℝ) :
    IsMRecursiveVec k M I ↔
      ∀ (m : ℕ) ⦃p : Fin (m + 3) → Fin k → ℝ⦄, p ∈ probSimplexVec k (m + 3) →
        I (m + 3) p =
          I (m + 2) (contractFirstTwoVec p) + M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p) :=
  Iff.rfl

@[simp, grind =]
lemma isMRecursiveVec_iff {k : ℕ} {M : (Fin k → ℝ) → ℝ}
    {I : ∀ n, (Fin n → Fin k → ℝ) → ℝ} :
    IsMRecursiveVec k M I ↔
      ∀ (m : ℕ) ⦃p : Fin (m + 3) → Fin k → ℝ⦄, (∀ i j, 0 ≤ p i j) → ∑ i, p i = 1 →
        I (m + 3) p =
          I (m + 2) (contractFirstTwoVec p) + M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p) := by
  simp only [isMRecursiveVec_def, mem_probSimplexVec_iff, and_imp]

/-- **Definition 1.2(ii)** (`main.tex:146-152`): a sequence of functions
$I_n : \Gamma_n \to \mathbb{R}$ is $3$-semisymmetric if $I_3(p_0, p_1, p_2) = I_3(p_0, p_2, p_1)$
for all $p \in \Gamma_3$. -/
@[expose, nolint defsWithUnderscore]
def IsThreeSemiSymmetricVec (k : ℕ) (I : ∀ n, (Fin n → Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃p : Fin 3 → Fin k → ℝ⦄, p ∈ probSimplexVec k 3 →
    I 3 p = I 3 (swapSecondThirdVec p)

lemma isThreeSemiSymmetricVec_def (k : ℕ) (I : ∀ n, (Fin n → Fin k → ℝ) → ℝ) :
    IsThreeSemiSymmetricVec k I ↔
      ∀ ⦃p : Fin 3 → Fin k → ℝ⦄, p ∈ probSimplexVec k 3 →
        I 3 p = I 3 (swapSecondThirdVec p) :=
  Iff.rfl

@[simp, grind =]
lemma isThreeSemiSymmetricVec_iff {k : ℕ} {I : ∀ n, (Fin n → Fin k → ℝ) → ℝ} :
    IsThreeSemiSymmetricVec k I ↔
      ∀ ⦃p : Fin 3 → Fin k → ℝ⦄, (∀ i j, 0 ≤ p i j) → ∑ i, p i = 1 →
        I 3 p = I 3 (swapSecondThirdVec p) := by
  simp only [isThreeSemiSymmetricVec_def, mem_probSimplexVec_iff, and_imp]

/-- One side of the fundamental equation of information of multiplicative type $M$:
$f(x) + M(\mathbf{1} - x)\, f(y / (\mathbf{1} - x))$. -/
@[nolint defsWithUnderscore]
def multInfoLHS (k : ℕ) (M : (Fin k → ℝ) → ℝ) (f : (Fin k → ℝ) → ℝ)
    (x y : Fin k → ℝ) : ℝ :=
  f x + M (1 - x) * f (fun j ↦ y j / (1 - x j))

lemma multInfoLHS_def (k : ℕ) (M : (Fin k → ℝ) → ℝ) (f : (Fin k → ℝ) → ℝ) :
    multInfoLHS k M f = fun x y ↦ f x + M (1 - x) * f (fun j ↦ y j / (1 - x j)) := by
  rfl

@[simp, grind =]
lemma multInfoLHS_apply (k : ℕ) (M : (Fin k → ℝ) → ℝ) (f : (Fin k → ℝ) → ℝ)
    (x y : Fin k → ℝ) :
    multInfoLHS k M f x y = f x + M (1 - x) * f (fun j ↦ y j / (1 - x j)) := by
  rfl

/-- A function $f : \mathbb{R}^k \to \mathbb{R}$ solves the fundamental equation of information
of multiplicative type $M$ on $D_k$ if
$\mathrm{multInfoLHS}\; k\; M\; f\; x\; y = \mathrm{multInfoLHS}\; k\; M\; f\; y\; x$
for all $(x, y) \in D_k$. -/
@[expose, nolint defsWithUnderscore]
def IsMultInfoSolution (k : ℕ) (M : (Fin k → ℝ) → ℝ) (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin k → ℝ⦄, (x, y) ∈ subsimplexVec k →
    multInfoLHS k M f x y = multInfoLHS k M f y x

lemma isMultInfoSolution_def (k : ℕ) (M : (Fin k → ℝ) → ℝ) (f : (Fin k → ℝ) → ℝ) :
    IsMultInfoSolution k M f ↔
      ∀ ⦃x y : Fin k → ℝ⦄, (x, y) ∈ subsimplexVec k →
        multInfoLHS k M f x y = multInfoLHS k M f y x :=
  Iff.rfl

@[simp, grind =]
lemma isMultInfoSolution_iff {k : ℕ} {M : (Fin k → ℝ) → ℝ} {f : (Fin k → ℝ) → ℝ} :
    IsMultInfoSolution k M f ↔
      ∀ ⦃x y : Fin k → ℝ⦄, (∀ j, 0 ≤ x j ∧ x j < 1) → (∀ j, 0 ≤ y j ∧ y j < 1) →
        (∀ j, x j + y j ≤ 1) →
          f x + M (1 - x) * f (fun j ↦ y j / (1 - x j)) =
            f y + M (1 - y) * f (fun j ↦ x j / (1 - y j)) := by
  simp only [isMultInfoSolution_def, mem_subsimplexVec_iff, Set.mem_Ico, and_imp,
    multInfoLHS_apply]

/-- A function $f : \mathbb{R}^k \to \mathbb{R}$ is an $\varepsilon$-approximate solution of the
fundamental equation of information of multiplicative type $M$ on $D_k$ if
$\lvert \mathrm{multInfoLHS}\; k\; M\; f\; x\; y -
\mathrm{multInfoLHS}\; k\; M\; f\; y\; x \rvert \le \varepsilon$
for all $(x, y) \in D_k$. -/
@[expose, nolint defsWithUnderscore]
def IsApproxMultInfoSolution (k : ℕ) (M : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin k → ℝ⦄, (x, y) ∈ subsimplexVec k →
    |multInfoLHS k M f x y - multInfoLHS k M f y x| ≤ ε

lemma isApproxMultInfoSolution_def (k : ℕ) (M : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (f : (Fin k → ℝ) → ℝ) :
    IsApproxMultInfoSolution k M ε f ↔
      ∀ ⦃x y : Fin k → ℝ⦄, (x, y) ∈ subsimplexVec k →
        |multInfoLHS k M f x y - multInfoLHS k M f y x| ≤ ε :=
  Iff.rfl

@[simp, grind =]
lemma isApproxMultInfoSolution_iff {k : ℕ} {M : (Fin k → ℝ) → ℝ} {ε : ℝ}
    {f : (Fin k → ℝ) → ℝ} :
    IsApproxMultInfoSolution k M ε f ↔
      ∀ ⦃x y : Fin k → ℝ⦄, (∀ j, 0 ≤ x j ∧ x j < 1) → (∀ j, 0 ≤ y j ∧ y j < 1) →
        (∀ j, x j + y j ≤ 1) →
          |f x + M (1 - x) * f (fun j ↦ y j / (1 - x j)) -
            (f y + M (1 - y) * f (fun j ↦ x j / (1 - y j)))| ≤ ε := by
  simp only [isApproxMultInfoSolution_def, mem_subsimplexVec_iff, Set.mem_Ico, and_imp,
    multInfoLHS_apply]

/-- Parametric model solution $x \mapsto a M(x) + b (M(\mathbf{1} - x) - 1)$ of the fundamental
equation of information of multiplicative type $M$. -/
@[nolint defsWithUnderscore]
def multInfoModel {k : ℕ} (a b : ℝ) (M : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  a * M x + b * (M (1 - x) - 1)

lemma multInfoModel_def {k : ℕ} (a b : ℝ) (M : (Fin k → ℝ) → ℝ) :
    multInfoModel a b M = fun x ↦ a * M x + b * (M (1 - x) - 1) := by
  rfl

@[simp, grind =]
lemma multInfoModel_apply {k : ℕ} (a b : ℝ) (M : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :
    multInfoModel a b M x = a * M x + b * (M (1 - x) - 1) := by
  rfl

/-- Parametric model $M$-recursive and $3$-semisymmetric information measure:
$J_n(p_0, \dots, p_{n - 1}) = c \bigl(\sum_{i = 0}^{n - 1} M(p_i) - 1\bigr) - d (M(p_0) - 1)$
for $n \ge 1$, and $0$ for $n = 0$. -/
@[nolint defsWithUnderscore]
def multEntropyModel {k : ℕ} (c d : ℝ) (M : (Fin k → ℝ) → ℝ) :
    ∀ n, (Fin n → Fin k → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, p => c * (∑ i, M (p i) - 1) - d * (M (p 0) - 1)

lemma multEntropyModel_zero_def {k : ℕ} (c d : ℝ) (M : (Fin k → ℝ) → ℝ) :
    multEntropyModel c d M 0 = 0 := by
  rfl

lemma multEntropyModel_succ_def {k : ℕ} (c d : ℝ) (M : (Fin k → ℝ) → ℝ) (n : ℕ) :
    multEntropyModel c d M (n + 1) =
      fun p ↦ c * (∑ i, M (p i) - 1) - d * (M (p 0) - 1) := by
  rfl

@[simp, grind =]
lemma multEntropyModel_zero {k : ℕ} (c d : ℝ) (M : (Fin k → ℝ) → ℝ)
    (p : Fin 0 → Fin k → ℝ) :
    multEntropyModel c d M 0 p = 0 := by
  rfl

@[simp, grind =]
lemma multEntropyModel_succ {k : ℕ} (c d : ℝ) (M : (Fin k → ℝ) → ℝ) (n : ℕ)
    (p : Fin (n + 1) → Fin k → ℝ) :
    multEntropyModel c d M (n + 1) p = c * (∑ i, M (p i) - 1) - d * (M (p 0) - 1) := by
  rfl

@[grind =]
lemma multEntropyModel_two {k : ℕ} (c d : ℝ) (M : (Fin k → ℝ) → ℝ)
    (p : Fin 2 → Fin k → ℝ) :
    multEntropyModel c d M 2 p = c * (M (p 0) + M (p 1) - 1) - d * (M (p 0) - 1) := by
  change c * (∑ i : Fin 2, M (p i) - 1) - d * (M (p 0) - 1) = _
  rw [Fin.sum_univ_two]

@[grind =]
lemma multEntropyModel_three {k : ℕ} (c d : ℝ) (M : (Fin k → ℝ) → ℝ)
    (p : Fin 3 → Fin k → ℝ) :
    multEntropyModel c d M 3 p =
      c * (M (p 0) + M (p 1) + M (p 2) - 1) - d * (M (p 0) - 1) := by
  change c * (∑ i : Fin 3, M (p i) - 1) - d * (M (p 0) - 1) = _
  rw [Fin.sum_univ_three]

/-- Evaluation formula for `multEntropyModel` at any nonzero arity `n`. -/
lemma multEntropyModel_of_neZero {k : ℕ} (c d : ℝ) (M : (Fin k → ℝ) → ℝ)
    {n : ℕ} [NeZero n] (p : Fin n → Fin k → ℝ) :
    multEntropyModel c d M n p = c * (∑ i, M (p i) - 1) - d * (M (p 0) - 1) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [multEntropyModel_succ]

/-! ### Reduction from Information Measures to the Fundamental Equation -/

private lemma subsimplex_triple_mem_probSimplexVec {k : ℕ} {x y : Fin k → ℝ}
    (hxy : (x, y) ∈ subsimplexVec k) :
    ![1 - x - y, y, x] ∈ probSimplexVec k 3 := by
  rw [vecCons_three_mem_probSimplexVec_iff]
  have hxy' := mem_subsimplexVec_iff.mp hxy
  refine ⟨fun j ↦ ?_, fun j ↦ (hxy'.2.1 j).1, fun j ↦ (hxy'.1 j).1, ?_⟩
  · simp only [Pi.sub_apply, Pi.one_apply]
    linarith [hxy'.2.2 j]
  · funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    ring

private lemma subsimplex_triple_swap {k : ℕ} (x y : Fin k → ℝ) :
    swapSecondThirdVec ![1 - x - y, y, x] = ![1 - y - x, x, y] := by
  have h0 : 1 - x - y = 1 - y - x := by
    funext j
    simp only [Pi.sub_apply, Pi.one_apply]
    ring
  rw [swapSecondThirdVec_vecCons_three, h0]

private lemma subsimplex_recursivity_rhs {k : ℕ} (M : (Fin k → ℝ) → ℝ)
    (I : ∀ n, (Fin n → Fin k → ℝ) → ℝ) {x y : Fin k → ℝ}
    (hxy : (x, y) ∈ subsimplexVec k) :
    I 2 (contractFirstTwoVec ![1 - x - y, y, x]) +
      M ((![1 - x - y, y, x] : Fin 3 → Fin k → ℝ) 0 + ![1 - x - y, y, x] 1) *
        I 2 (normalizeFirstTwoVec ![1 - x - y, y, x]) =
      multInfoLHS k M (fun z ↦ I 2 ![1 - z, z]) x y := by
  have hcontract : contractFirstTwoVec ![1 - x - y, y, x] = ![1 - x, x] := by
    have h0 : (1 - x - y) + y = 1 - x := by
      funext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
      ring
    rw [contractFirstTwoVec_vecCons_three, h0]
  have hsum : (![1 - x - y, y, x] : Fin 3 → Fin k → ℝ) 0 + ![1 - x - y, y, x] 1 = 1 - x := by
    funext j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    ring
  have hnorm : normalizeFirstTwoVec ![1 - x - y, y, x] =
      ![1 - (fun j ↦ y j / (1 - x j)), fun j ↦ y j / (1 - x j)] := by
    have h0 : (fun j ↦ (1 - x j - y j) / ((1 - x j - y j) + y j)) =
        1 - (fun j ↦ y j / (1 - x j)) := by
      funext j
      have hpos : 0 < 1 - x j := one_sub_fst_pos_of_mem_subsimplexVec hxy j
      simp only [Pi.sub_apply, Pi.one_apply]
      field_simp [hpos.ne']
      ring
    have h1 : (fun j ↦ y j / ((1 - x j - y j) + y j)) = fun j ↦ y j / (1 - x j) := by
      funext j
      have hden : (1 - x j - y j) + y j = 1 - x j := by ring
      rw [hden]
    rw [normalizeFirstTwoVec_vecCons_three]
    simp only [Pi.sub_apply, Pi.one_apply]
    rw [h0, h1]
  rw [hcontract, hsum, hnorm, multInfoLHS_apply]

/-- **Theorem 1.1** (`main.tex:155-167`, Eq. (5)): if an information measure sequence $I_n$
is $M$-recursive and $3$-semisymmetric, then $f(x) := I_2(\mathbf{1} - x, x)$ solves the
fundamental equation of information of multiplicative type $M$ on $D_k$. -/
theorem isMultInfoSolution_of_isMRecursiveVec_and_isThreeSemiSymmetricVec
    {k : ℕ} {M : (Fin k → ℝ) → ℝ} {I : ∀ n, (Fin n → Fin k → ℝ) → ℝ}
    (hrec : IsMRecursiveVec k M I) (hsym : IsThreeSemiSymmetricVec k I) :
    IsMultInfoSolution k M (fun x ↦ I 2 ![1 - x, x]) := by
  intro x y hxy
  have hp : ![1 - x - y, y, x] ∈ probSimplexVec k 3 :=
    subsimplex_triple_mem_probSimplexVec hxy
  have hp' : ![1 - y - x, x, y] ∈ probSimplexVec k 3 :=
    subsimplex_triple_mem_probSimplexVec (swap_mem_subsimplexVec hxy)
  have hlhs := hrec 0 hp
  have hrhs := hrec 0 hp'
  rw [subsimplex_recursivity_rhs M I hxy] at hlhs
  rw [subsimplex_recursivity_rhs M I (swap_mem_subsimplexVec hxy)] at hrhs
  rw [← hlhs, ← hrhs, hsym hp, subsimplex_triple_swap]

/-- Approximate $3$-recursivity (with error $\varepsilon_2$) and approximate $3$-semisymmetry
(with error $\varepsilon_1$) imply that $f(x) := I_2(\mathbf{1} - x, x)$ is an
$(\varepsilon_1 + 2\varepsilon_2)$-approximate solution of the fundamental equation of information
of multiplicative type $M$ on $D_k$. -/
theorem isApproxMultInfoSolution_of_approx_recursivity
    {k : ℕ} {M : (Fin k → ℝ) → ℝ} {I : ∀ n, (Fin n → Fin k → ℝ) → ℝ} {ε₁ ε₂ : ℝ}
    (hrec : ∀ p ∈ probSimplexVec k 3,
      |I 3 p - I 2 (contractFirstTwoVec p) -
        M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)| ≤ ε₂)
    (hsym : ∀ p ∈ probSimplexVec k 3,
      |I 3 p - I 3 (swapSecondThirdVec p)| ≤ ε₁) :
    IsApproxMultInfoSolution k M (ε₁ + 2 * ε₂) (fun x ↦ I 2 ![1 - x, x]) := by
  intro x y hxy
  let p : Fin 3 → Fin k → ℝ := ![1 - x - y, y, x]
  let p' : Fin 3 → Fin k → ℝ := ![1 - y - x, x, y]
  have hp : p ∈ probSimplexVec k 3 := subsimplex_triple_mem_probSimplexVec hxy
  have hp' : p' ∈ probSimplexVec k 3 :=
    subsimplex_triple_mem_probSimplexVec (swap_mem_subsimplexVec hxy)
  have h1 : |I 3 p - multInfoLHS k M (fun z ↦ I 2 ![1 - z, z]) x y| ≤ ε₂ := by
    have h := hrec p hp
    rwa [sub_sub, subsimplex_recursivity_rhs M I hxy] at h
  have h2 : |I 3 p - I 3 p'| ≤ ε₁ := by
    simpa [p, p', subsimplex_triple_swap] using hsym p hp
  have h3 : |I 3 p' - multInfoLHS k M (fun z ↦ I 2 ![1 - z, z]) y x| ≤ ε₂ := by
    have h := hrec p' hp'
    rwa [sub_sub, subsimplex_recursivity_rhs M I (swap_mem_subsimplexVec hxy)] at h
  have h1' : |multInfoLHS k M (fun z ↦ I 2 ![1 - z, z]) x y - I 3 p| ≤ ε₂ := by
    rwa [abs_sub_comm]
  have htri1 :
      |multInfoLHS k M (fun z ↦ I 2 ![1 - z, z]) x y - I 3 p'| ≤ ε₂ + ε₁ :=
    le_trans (abs_sub_le _ (I 3 p) _) (add_le_add h1' h2)
  have htri2 :
      |multInfoLHS k M (fun z ↦ I 2 ![1 - z, z]) x y -
        multInfoLHS k M (fun z ↦ I 2 ![1 - z, z]) y x| ≤ (ε₂ + ε₁) + ε₂ :=
    le_trans (abs_sub_le _ (I 3 p') _) (add_le_add htri1 h3)
  linarith

/-! ### Exact Parametric Models and Bridges -/

private lemma multInfoLHS_multInfoModel {k : ℕ} {M : (Fin k → ℝ) → ℝ} (a b : ℝ)
    (hM : IsMultOnBox k M) {x y : Fin k → ℝ} (hxy : (x, y) ∈ subsimplexVec k) :
    multInfoLHS k M (multInfoModel a b M) x y =
      a * M x + a * M y + b * M (1 - x - y) - b := by
  have h1x_box : 1 - x ∈ unitBoxVec k := one_sub_fst_mem_unitBoxVec_of_mem_subsimplexVec hxy
  have hdiv_box : y / (1 - x) ∈ unitBoxVec k :=
    div_one_sub_fst_mem_unitBoxVec_of_mem_subsimplexVec hxy
  have h1div_box : 1 - y / (1 - x) ∈ unitBoxVec k := one_sub_mem_unitBoxVec_iff.mpr hdiv_box
  have hmul_y : (1 - x) * (y / (1 - x)) = y := by
    funext j
    have hpos : 0 < 1 - x j := one_sub_fst_pos_of_mem_subsimplexVec hxy j
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.div_apply]
    exact mul_div_cancel₀ (y j) hpos.ne'
  have hmul_sub : (1 - x) * (1 - y / (1 - x)) = 1 - x - y := by
    funext j
    have hpos : 0 < 1 - x j := one_sub_fst_pos_of_mem_subsimplexVec hxy j
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.div_apply]
    field_simp [hpos.ne']
  have hMy : M (1 - x) * M (y / (1 - x)) = M y := by
    rw [← (isMultOnBox_def k M).mp hM h1x_box hdiv_box, hmul_y]
  have hMsub : M (1 - x) * M (1 - y / (1 - x)) = M (1 - x - y) := by
    rw [← (isMultOnBox_def k M).mp hM h1x_box h1div_box, hmul_sub]
  change a * M x + b * (M (1 - x) - 1) +
      M (1 - x) * (a * M (y / (1 - x)) + b * (M (1 - y / (1 - x)) - 1)) =
    a * M x + a * M y + b * M (1 - x - y) - b
  trans a * M x + a * (M (1 - x) * M (y / (1 - x))) +
      b * (M (1 - x) * M (1 - y / (1 - x))) - b
  · ring
  · rw [hMy, hMsub]

/-- For every multiplicative function $M$ on $[0, 1]^k$ and scalars $a, b \in \mathbb{R}$, the
parametric model `multInfoModel a b M` solves the fundamental equation of information of
multiplicative type $M$ on $D_k$. -/
theorem isMultInfoSolution_multInfoModel {k : ℕ} {M : (Fin k → ℝ) → ℝ} (a b : ℝ)
    (hM : IsMultOnBox k M) :
    IsMultInfoSolution k M (multInfoModel a b M) := by
  intro x y hxy
  rw [multInfoLHS_multInfoModel a b hM hxy,
    multInfoLHS_multInfoModel a b hM (swap_mem_subsimplexVec hxy)]
  have hsub : 1 - x - y = 1 - y - x := by
    funext j
    simp only [Pi.sub_apply, Pi.one_apply]
    ring
  rw [hsub, add_comm (a * M x) (a * M y)]

/-- For every multiplicative function $M$ on $[0, 1]^k$ and scalars $c, d \in \mathbb{R}$, the
parametric model `multEntropyModel c d M` is $M$-recursive. -/
theorem isMRecursiveVec_multEntropyModel {k : ℕ} {M : (Fin k → ℝ) → ℝ} (c d : ℝ)
    (hM : IsMultOnBox k M) :
    IsMRecursiveVec k M (multEntropyModel c d M) := by
  intro m p hp
  rw [mem_probSimplexVec_iff] at hp
  have hp01_box : p 0 + p 1 ∈ unitBoxVec k := by
    rw [mem_unitBoxVec_iff]
    intro j
    refine ⟨add_nonneg (hp.1 0 j) (hp.1 1 j), ?_⟩
    have hsum : (∑ i : Fin (m + 3), p i j) = 1 := by
      have h := congr_fun hp.2 j
      simpa [Finset.sum_apply] using h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one] at hsum
    have htail : 0 ≤ ∑ i : Fin (m + 1), p i.succ.succ j :=
      Finset.sum_nonneg fun i _ ↦ hp.1 i.succ.succ j
    simp only [Pi.add_apply]
    linarith
  have hq0_eq : normalizeFirstTwoVec p 0 = p 0 / (p 0 + p 1) := by
    funext j
    simp
  have hq1_eq : normalizeFirstTwoVec p 1 = p 1 / (p 0 + p 1) := by
    funext j
    simp
  have hq0_box : normalizeFirstTwoVec p 0 ∈ unitBoxVec k := by
    rw [hq0_eq]
    exact div_mem_unitBoxVec_of_le (fun j ↦ hp.1 0 j)
      (fun j ↦ le_add_of_nonneg_right (hp.1 1 j))
  have hq1_box : normalizeFirstTwoVec p 1 ∈ unitBoxVec k := by
    rw [hq1_eq]
    exact div_mem_unitBoxVec_of_le (fun j ↦ hp.1 1 j)
      (fun j ↦ le_add_of_nonneg_left (hp.1 0 j))
  have hmul0 : (p 0 + p 1) * normalizeFirstTwoVec p 0 = p 0 := by
    funext j
    simp only [Pi.mul_apply, Pi.add_apply, normalizeFirstTwoVec_zero]
    rcases (add_nonneg (hp.1 0 j) (hp.1 1 j)).eq_or_lt with h0 | hpos
    · have hp0 : p 0 j = 0 := by linarith [hp.1 0 j, hp.1 1 j]
      simp [hp0]
    · exact mul_div_cancel₀ (p 0 j) hpos.ne'
  have hmul1 : (p 0 + p 1) * normalizeFirstTwoVec p 1 = p 1 := by
    funext j
    simp only [Pi.mul_apply, Pi.add_apply, normalizeFirstTwoVec_one]
    rcases (add_nonneg (hp.1 0 j) (hp.1 1 j)).eq_or_lt with h0 | hpos
    · have hp1 : p 1 j = 0 := by linarith [hp.1 0 j, hp.1 1 j]
      simp [hp1]
    · exact mul_div_cancel₀ (p 1 j) hpos.ne'
  have hM0 : M (p 0 + p 1) * M (normalizeFirstTwoVec p 0) = M (p 0) := by
    rw [← (isMultOnBox_def k M).mp hM hp01_box hq0_box, hmul0]
  have hM1 : M (p 0 + p 1) * M (normalizeFirstTwoVec p 1) = M (p 1) := by
    rw [← (isMultOnBox_def k M).mp hM hp01_box hq1_box, hmul1]
  have hsum_p : ∑ i : Fin (m + 3), M (p i) =
      M (p 0) + M (p 1) + ∑ i : Fin (m + 1), M (p i.succ.succ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one, add_assoc]
  have hsum_c : ∑ i : Fin (m + 2), M (contractFirstTwoVec p i) =
      M (p 0 + p 1) + ∑ i : Fin (m + 1), M (p i.succ.succ) := by
    rw [Fin.sum_univ_succ, contractFirstTwoVec_zero]
    simp only [contractFirstTwoVec_succ]
  rw [multEntropyModel_succ c d M (m + 2) p,
    multEntropyModel_succ c d M (m + 1) (contractFirstTwoVec p), multEntropyModel_two,
    hsum_p, hsum_c, contractFirstTwoVec_zero]
  trans c * (M (p 0 + p 1) * M (normalizeFirstTwoVec p 0)) +
      c * (M (p 0 + p 1) * M (normalizeFirstTwoVec p 1)) +
      c * (∑ i : Fin (m + 1), M (p i.succ.succ)) - c -
      d * (M (p 0 + p 1) * M (normalizeFirstTwoVec p 0)) + d
  · rw [hM0, hM1]
    ring
  · ring

/-- For all scalars $c, d \in \mathbb{R}$ and any function $M : \mathbb{R}^k \to \mathbb{R}$, the
parametric model `multEntropyModel c d M` is $3$-semisymmetric. -/
theorem isThreeSemiSymmetricVec_multEntropyModel {k : ℕ} (c d : ℝ)
    (M : (Fin k → ℝ) → ℝ) :
    IsThreeSemiSymmetricVec k (multEntropyModel c d M) := by
  intro p _
  simp only [multEntropyModel_three, swapSecondThirdVec_zero, swapSecondThirdVec_one,
    swapSecondThirdVec_two]
  ring

/-- Bridge identity between the two-outcome parametric entropy model and the fundamental-equation
model: `multEntropyModel a (a - b) M 2 ![1 - x, x] = multInfoModel a b M x`. -/
theorem multEntropyModel_two_vecCons_one_sub {k : ℕ} (a b : ℝ) (M : (Fin k → ℝ) → ℝ)
    (x : Fin k → ℝ) :
    multEntropyModel a (a - b) M 2 ![1 - x, x] = multInfoModel a b M x := by
  simp only [multEntropyModel_two, Matrix.cons_val_zero, Matrix.cons_val_one, multInfoModel_apply]
  ring

/-! ### Exact/Approximate Equivalence, Closure, and Non-Vacuity Witnesses -/

/-- Exact solutions to the fundamental equation of information of multiplicative type $M$ coincide
with $0$-approximate solutions. -/
theorem isMultInfoSolution_iff_isApproxMultInfoSolution_zero {k : ℕ}
    {M : (Fin k → ℝ) → ℝ} {f : (Fin k → ℝ) → ℝ} :
    IsMultInfoSolution k M f ↔ IsApproxMultInfoSolution k M 0 f := by
  simp only [isMultInfoSolution_def, isApproxMultInfoSolution_def, abs_nonpos_iff, sub_eq_zero]

/-- Monotonicity of approximate solutions in the error tolerance $\varepsilon$. -/
theorem IsApproxMultInfoSolution.mono {k : ℕ} {M : (Fin k → ℝ) → ℝ} {ε₁ ε₂ : ℝ}
    {f : (Fin k → ℝ) → ℝ} (hε : ε₁ ≤ ε₂) (hf : IsApproxMultInfoSolution k M ε₁ f) :
    IsApproxMultInfoSolution k M ε₂ f :=
  fun _ _ hxy ↦ (hf hxy).trans hε

/-- Pointwise sums of solutions to the fundamental equation of multiplicative type $M$ are
solutions. -/
theorem IsMultInfoSolution.add {k : ℕ} {M : (Fin k → ℝ) → ℝ} {f₁ f₂ : (Fin k → ℝ) → ℝ}
    (h₁ : IsMultInfoSolution k M f₁) (h₂ : IsMultInfoSolution k M f₂) :
    IsMultInfoSolution k M (f₁ + f₂) := by
  intro x y hxy
  have e1 := h₁ hxy
  have e2 := h₂ hxy
  simp only [multInfoLHS_apply, Pi.add_apply] at e1 e2 ⊢
  linarith

/-- Scalar multiples of solutions to the fundamental equation of multiplicative type $M$ are
solutions. -/
theorem IsMultInfoSolution.smul {k : ℕ} {M : (Fin k → ℝ) → ℝ} (c : ℝ)
    {f : (Fin k → ℝ) → ℝ} (hf : IsMultInfoSolution k M f) :
    IsMultInfoSolution k M (fun x ↦ c * f x) := by
  intro x y hxy
  have e := hf hxy
  simp only [multInfoLHS_apply] at e ⊢
  calc
    c * f x + M (1 - x) * (c * f (fun j ↦ y j / (1 - x j))) =
        c * (f x + M (1 - x) * f (fun j ↦ y j / (1 - x j))) := by ring
    _ = c * (f y + M (1 - y) * f (fun j ↦ x j / (1 - y j))) := by rw [e]
    _ = c * f y + M (1 - y) * (c * f (fun j ↦ x j / (1 - y j))) := by ring

/-- The identically zero function solves the fundamental equation of multiplicative type $M$. -/
theorem isMultInfoSolution_zero (k : ℕ) (M : (Fin k → ℝ) → ℝ) :
    IsMultInfoSolution k M 0 := by
  intro x y _
  simp [multInfoLHS_apply]

/-- The identically zero function is an $\varepsilon$-approximate solution for any
$\varepsilon \ge 0$. -/
theorem isApproxMultInfoSolution_zero (k : ℕ) (M : (Fin k → ℝ) → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    IsApproxMultInfoSolution k M ε 0 := by
  intro x y _
  simpa [multInfoLHS_apply] using hε

/-- The identically zero information measure is $M$-recursive for every $M$. -/
theorem isMRecursiveVec_zero (k : ℕ) (M : (Fin k → ℝ) → ℝ) :
    IsMRecursiveVec k M (fun _ _ ↦ 0) := by
  intro m p _
  simp

/-- The identically zero information measure is $3$-semisymmetric. -/
theorem isThreeSemiSymmetricVec_zero (k : ℕ) :
    IsThreeSemiSymmetricVec k (fun _ _ ↦ 0) := by
  intro p _
  rfl

/-- For every dimension $k > 0$ and every function $M$, there exists a function $f$ failing to
solve the fundamental equation of information of multiplicative type $M$ on $D_k$. -/
theorem exists_not_isMultInfoSolution {k : ℕ} (hk : 0 < k) (M : (Fin k → ℝ) → ℝ) :
    ∃ f : (Fin k → ℝ) → ℝ, ¬ IsMultInfoSolution k M f := by
  classical
  let j₀ : Fin k := ⟨0, hk⟩
  let f : (Fin k → ℝ) → ℝ := fun z ↦ if z j₀ = 1 / 2 then 1 else 0
  refine ⟨f, fun hf ↦ ?_⟩
  let x : Fin k → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let y : Fin k → ℝ := fun _ ↦ (1 / 3 : ℝ)
  have hxy : (x, y) ∈ subsimplexVec k := by
    rw [mem_subsimplexVec_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ by norm_num⟩
  have heq := hf hxy
  have hfx : f x = 1 := by simp [f, x]
  have hfy : f y = 0 := by
    simp only [f, y]
    split_ifs with h
    · norm_num at h
    · rfl
  have hf1 : f (fun j ↦ y j / (1 - x j)) = 0 := by
    simp only [f, x, y]
    split_ifs with h
    · norm_num at h
    · rfl
  have hf2 : f (fun j ↦ x j / (1 - y j)) = 0 := by
    simp only [f, x, y]
    split_ifs with h
    · norm_num at h
    · rfl
  simp only [multInfoLHS_apply, hfx, hfy, hf1, hf2, mul_zero, add_zero] at heq
  norm_num at heq

/-- Sharpness witness for $k > 0$ in `exists_not_isMultInfoSolution`: in dimension $k = 0$, every
function satisfies the fundamental equation of information trivially. -/
theorem isMultInfoSolution_zero_dim (M : (Fin 0 → ℝ) → ℝ) (f : (Fin 0 → ℝ) → ℝ) :
    IsMultInfoSolution 0 M f := by
  intro x y _
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  rfl

/-- For every dimension $k$ and every function $M$, there exists an information measure sequence
failing $M$-recursivity. -/
theorem exists_not_isMRecursiveVec (k : ℕ) (M : (Fin k → ℝ) → ℝ) :
    ∃ I : ∀ n, (Fin n → Fin k → ℝ) → ℝ, ¬ IsMRecursiveVec k M I := by
  let I : ∀ n, (Fin n → Fin k → ℝ) → ℝ := fun n _ ↦ if n = 3 then 1 else 0
  refine ⟨I, fun hrec ↦ ?_⟩
  have hp : (fun _ : Fin 3 ↦ fun _ : Fin k ↦ (1 / 3 : ℝ)) ∈ probSimplexVec k 3 :=
    openProbSimplexVec_subset_probSimplexVec k 3 (uniform_mem_openProbSimplexVec (by norm_num))
  have h := hrec 0 hp
  simp [I] at h

/-- For every dimension $k > 0$, there exists an information measure sequence failing
$3$-semisymmetry. -/
theorem exists_not_isThreeSemiSymmetricVec {k : ℕ} (hk : 0 < k) :
    ∃ I : ∀ n, (Fin n → Fin k → ℝ) → ℝ, ¬ IsThreeSemiSymmetricVec k I := by
  let j₀ : Fin k := ⟨0, hk⟩
  let I : ∀ n, (Fin n → Fin k → ℝ) → ℝ := fun n p ↦ if h : 1 < n then p ⟨1, h⟩ j₀ else 0
  refine ⟨I, fun hsym ↦ ?_⟩
  let p : Fin 3 → Fin k → ℝ := ![fun _ ↦ (1 / 2 : ℝ), fun _ ↦ (1 / 2 : ℝ), 0]
  have hp : p ∈ probSimplexVec k 3 := by
    rw [vecCons_three_mem_probSimplexVec_iff]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl, ?_⟩
    funext j
    simp only [Pi.add_apply, Pi.zero_apply, Pi.one_apply]
    norm_num
  have h := hsym hp
  have hlhs : I 3 p = 1 / 2 := by
    simp [I, p]
  have hrhs : I 3 (swapSecondThirdVec p) = 0 := by
    simp [I, p, swapSecondThirdVec_one]
  rw [hlhs, hrhs] at h
  norm_num at h

/-- Sharpness witness for $k > 0$ in `exists_not_isThreeSemiSymmetricVec`: in dimension $k = 0$,
every information measure sequence is $3$-semisymmetric. -/
theorem isThreeSemiSymmetricVec_zero_dim (I : ∀ n, (Fin n → Fin 0 → ℝ) → ℝ) :
    IsThreeSemiSymmetricVec 0 I := by
  intro p _
  have h : p = swapSecondThirdVec p := by
    funext i j
    exact Fin.elim0 j
  rw [← h]

/-- Sharpness witness showing that multiplicativity of $M$ on $[0, 1]^k$ cannot be dropped from
`isMultInfoSolution_multInfoModel`. -/
theorem exists_not_isMultInfoSolution_multInfoModel_not_mult :
    ∃ (M : (Fin 1 → ℝ) → ℝ) (a b : ℝ),
      ¬ IsMultOnBox 1 M ∧ ¬ IsMultInfoSolution 1 M (multInfoModel a b M) := by
  let M : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 + 1
  refine ⟨M, 1, 0, fun hM ↦ ?_, fun hsol ↦ ?_⟩
  · have h := (isMultOnBox_def 1 M).mp hM
      (one_mem_unitBoxVec (k := 1)) (one_mem_unitBoxVec (k := 1))
    simp [M] at h
  · let x : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let y : Fin 1 → ℝ := 0
    have hxy : (x, y) ∈ subsimplexVec 1 := by
      rw [mem_subsimplexVec_iff]
      refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨le_rfl, zero_lt_one⟩,
        fun _ ↦ by norm_num [x, y]⟩
    have h := hsol hxy
    simp [multInfoLHS_apply, multInfoModel_apply, M, x, y] at h
    norm_num at h

/-- Sharpness witness showing that multiplicativity of $M$ on $[0, 1]^k$ cannot be dropped from
`isMRecursiveVec_multEntropyModel`. -/
theorem exists_not_isMRecursiveVec_multEntropyModel_not_mult :
    ∃ (M : (Fin 1 → ℝ) → ℝ) (c d : ℝ),
      ¬ IsMultOnBox 1 M ∧ ¬ IsMRecursiveVec 1 M (multEntropyModel c d M) := by
  let M : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 + 1
  refine ⟨M, 1, 0, fun hM ↦ ?_, fun hrec ↦ ?_⟩
  · have h := (isMultOnBox_def 1 M).mp hM
      (one_mem_unitBoxVec (k := 1)) (one_mem_unitBoxVec (k := 1))
    simp [M] at h
  · let p : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ (1 / 2 : ℝ), fun _ ↦ (1 / 2 : ℝ), 0]
    have hp : p ∈ probSimplexVec 1 3 := by
      rw [vecCons_three_mem_probSimplexVec_iff]
      refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl, ?_⟩
      funext j
      simp [Pi.add_apply]
      norm_num
    have h := hrec 0 hp
    change multEntropyModel 1 0 M 3 p =
      multEntropyModel 1 0 M 2 (contractFirstTwoVec p) +
        M (p 0 + p 1) * multEntropyModel 1 0 M 2 (normalizeFirstTwoVec p) at h
    simp [Fin.sum_univ_three, contractFirstTwoVec_vecCons_three,
      normalizeFirstTwoVec_vecCons_three, M, p] at h
    norm_num at h

end Papers.arxiv_1307_0666
end
end
