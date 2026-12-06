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

public import PaperLib.Algebra.Jordan.EuclideanSpectral.SymmetricCone
public import Papers.arxiv_1304_0065.Defs

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Symmetric-Cone Polynomial Optimization, Bilinear Matrix Inequalities, and Perturbed SOS

Polynomial optimization over symmetric cones of finite-dimensional Euclidean Jordan algebras,
specialization bridges to nonnegative orthants and bilinear matrix inequality eigenvalue problems,
perturbed sum-of-squares certificates, and a normalization-domain counterexample under standard Lean
axioms for Muramatsu, Waki, and Tunçel, *A Perturbed Sums of Squares Theorem for Polynomial
Optimization and its Applications* (`arXiv:1304.0065v2`):

1. **`J`-valued multivariate polynomials**: finitely supported monomial representations
   `G : (σ →₀ ℕ) →₀ J`, evaluation `jordanPolyEval` with continuity, constant embedding
   `jordanPolyConst`, bilinear Jordan product `jordanPolyMul`, recursive Jordan power
   `jordanPolyPow`, and scalar inner-product polynomial `jordanPolyInner`.
2. **Symmetric-cone POP and specialization bridges**: feasible set `symConeFeasibleSet`, truncated
   feasible set `symConeTruncFeasibleSet`, lower-bound set `symConeLowerBoundSet`, optimal value
   `symConeOptVal`, and global minimizer `IsSymConePOPMinimizer`; exact equivalence with standard
   inequality-constrained POP via `diagJordanPoly` over `DiagJordan m`; and the bilinear matrix
   inequality eigenvalue problem (`bmiSymmMatrix`, `bmiSlackPoly`, `bmiFeasibleSet`, `bmiOptVal`)
   over `SymmMatrix κ` with nonemptiness, boundedness below, and global-minimizer attainment under
   `[Nonempty κ]`.
3. **Symmetric-cone penalty polynomial and perturbed SOS theorem**: box spectral-radius supremum
   `symConeBoxMax`, penalty polynomials `symConePenaltyPolyWith` and `symConePenaltyPoly` with
   pointwise `r`-monotonicity on `boxSet σ b`, strict box-positivity (`exists_symConePenalty_pos`),
   and the symmetric-cone perturbed SOS theorem (`symCone_perturbed_sos`,
   `symCone_perturbed_sos_of_isSymConePOPMinimizer`).
4. **Truncated-supremum counterexample and symmetric-matrix LMI witness**: truncated feasible
   spectral-radius supremum `symConeTruncMax`, counterexample `not_symCone_perturbed_sos_truncMax`
   when normalizing by `symConeTruncMax` instead of `symConeBoxMax`, and concrete `2 × 2`
   symmetric-matrix LMI witness `exists_symCone_perturbed_sos_symmMatrix_witness`.

## Main declarations

- `Papers.arxiv_1304_0065.jordanPolyEval`, `jordanPolyConst`, `jordanPolyMul`, `jordanPolyPow`,
  `jordanPolyInner`.
- `Papers.arxiv_1304_0065.symConeFeasibleSet`, `symConeTruncFeasibleSet`, `symConeLowerBoundSet`,
  `symConeOptVal`, `IsSymConePOPMinimizer`, `diagJordanPoly`.
- `Papers.arxiv_1304_0065.bmiSymmMatrix`, `bmiSlackPoly`, `bmiFeasibleSet`, `bmiOptVal`,
  `exists_mem_bmiFeasibleSet_eq_bmiOptVal`.
- `Papers.arxiv_1304_0065.symConeBoxMax`, `symConePenaltyPolyWith`, `symConePenaltyPoly`,
  `exists_symConePenalty_pos`, `symCone_perturbed_sos`,
  `symCone_perturbed_sos_of_isSymConePOPMinimizer`.
- `Papers.arxiv_1304_0065.symConeTruncMax`, `not_symCone_perturbed_sos_truncMax`,
  `exists_symCone_perturbed_sos_symmMatrix_witness`.

## Source correspondence

Corresponds to `{newSec3.tex,newSec4.tex}`:
- `newSec4.tex`: `jordanPolyEval`,
  `continuous_jordanPolyEval`, `jordanPolyConst`, `jordanPolyMul`, `jordanPolyPow`,
  `jordanPolyInner`, `symConeFeasibleSet`, `isClosed_symConeFeasibleSet`,
  `symConeTruncFeasibleSet`, `isCompact_symConeTruncFeasibleSet`, `symConeLowerBoundSet`,
  `bddAbove_symConeLowerBoundSet_of_nonempty`, `symConeOptVal`, `IsSymConePOPMinimizer`,
  `IsSymConePOPMinimizer.symConeOptVal_eq`, `IsSymConePOPMinimizer.eq_sInf_image`,
  `IsSymConePOPMinimizer.sub_pos_of_lt`, `diagJordanPoly`, `jordanPolyEval_diagJordanPoly_apply`,
  `symConeFeasibleSet_diagJordanPoly`, `symConeOptVal_diagJordanPoly`.
- `newSec3.tex` and `newSec4.tex:210`: `bmiSymmMatrix`,
  `bmiSlackPoly`, `jordanPolyEval_bmiSlackPoly`,
  `jordanPolyEval_bmiSlackPoly_mem_symmetricCone_iff`, `bmiFeasibleSet`, `isClosed_bmiFeasibleSet`,
  `bmiFeasibleSet_nonempty`, `bddBelow_image_fst_bmiFeasibleSet`, `bmiOptVal`,
  `exists_mem_bmiFeasibleSet_eq_bmiOptVal`.
- `newSec4.tex`: `symConeBoxMax`,
  `bddAbove_image_maxAbsSpectralVal_boxSet`, `maxAbsSpectralVal_le_symConeBoxMax`,
  `symConeBoxMax_nonneg`, `symConePenaltyPolyWith`, `symConePenaltyPoly`,
  `eval_symConePenaltyPoly_mono`, `exists_symConePenalty_pos`, `symCone_perturbed_sos`,
  `symCone_perturbed_sos_of_isSymConePOPMinimizer`, `symConeTruncMax`,
  `not_symCone_perturbed_sos_truncMax`, `exists_symCone_perturbed_sos_symmMatrix_witness`
  (all in `Papers.arxiv_1304_0065`).

## Formalization Notes

- **Normalization domain in `newSec4.tex:215-217` (`arXiv:1304.0065v2`)**: In Section 4.3
  (`newSec4.tex:202`), the scaling constant $M$ in Eq. (24) (`newSec4.tex:213-222`) is written as
  $\sup\{\text{maximum absolute eigenvalue of } G(x) : x \in \bar{K}\}$, taking the supremum over
  the truncated feasible set $\bar{K} = B \cap K$ instead of the ambient coordinate box
  $B = [-b, b]^n$ (contrast `newSec2.tex:32-34`, where $R_j = \max_{x \in B} \lvert f_j(x)\rvert$
  is taken over $B$, and Kojima–Muramatsu (2007), Lemma 4, which requires bounding the eigenvalues
  of $G(x)$ across the entire compact domain). When $G(x)$ attains a positive eigenvalue larger
  than $2M$ at some infeasible box point $x \in B \setminus \bar{K}$, the corresponding spectral
  summand $-\lambda_i(G(x))(1 - \lambda_i(G(x))/M)^{2r}$ tends to $-\infty$ as $r \to \infty$,
  refuting Theorem 9 (`newSec4.tex:227-233`, see `not_symCone_perturbed_sos_truncMax` on
  `J = DiagJordan 2`, `f = X 0 ^ 2`, `G(x) = (4 x_0 + 1, -2 x_0)`, `x^\ast = 0`, `b = 1`,
  `ρ = -1`, where `symConeTruncMax G 1 = 1` and `f - ρ + ψ_r` evaluates to
  `2 - 5 * 16 ^ r + 2 * 9 ^ r < 0` at `x = 1 ∈ B` for all `r ≥ 1`). Defining `symConeBoxMax G b`
  as the supremum over `boxSet σ b` restores uniform control across $B$ and yields Theorem 9
  (`symCone_perturbed_sos`).
-/

public section

namespace Papers.arxiv_1304_0065

open CommJordan Filter MvPolynomial Optimization.SumOfSquares Set Topology
open scoped InnerProductSpace BigOperators Matrix

/-! ### 1. `J`-valued multivariate polynomials on `(σ →₀ ℕ) →₀ J` -/

section JordanPolynomials

/-- Evaluation of a finitely supported `J`-valued multivariate polynomial `G : (σ →₀ ℕ) →₀ J` at
`x : σ → ℝ`, sending each monomial coefficient `(α, v)` to `eval x (monomial α 1) • v`. -/
@[expose]
noncomputable def jordanPolyEval {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) (G : (σ →₀ ℕ) →₀ J) : J :=
  G.sum fun α v ↦ eval x (monomial α (1 : ℝ)) • v

theorem jordanPolyEval_def {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) (G : (σ →₀ ℕ) →₀ J) :
    jordanPolyEval x G = G.sum fun α v ↦ eval x (monomial α (1 : ℝ)) • v := rfl

@[simp, grind =] theorem jordanPolyEval_zero {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) : jordanPolyEval x (0 : (σ →₀ ℕ) →₀ J) = 0 :=
  Finsupp.sum_zero_index

@[simp, grind =] theorem jordanPolyEval_single {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) (α : σ →₀ ℕ) (v : J) :
    jordanPolyEval x (Finsupp.single α v) = eval x (monomial α (1 : ℝ)) • v :=
  Finsupp.sum_single_index (smul_zero _)

@[simp, grind =] theorem jordanPolyEval_add {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) (G₁ G₂ : (σ →₀ ℕ) →₀ J) :
    jordanPolyEval x (G₁ + G₂) = jordanPolyEval x G₁ + jordanPolyEval x G₂ :=
  Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)

@[simp, grind =] theorem jordanPolyEval_neg {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) (G : (σ →₀ ℕ) →₀ J) : jordanPolyEval x (-G) = -jordanPolyEval x G := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← jordanPolyEval_add, neg_add_cancel, jordanPolyEval_zero]

@[simp, grind =] theorem jordanPolyEval_sub {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) (G₁ G₂ : (σ →₀ ℕ) →₀ J) :
    jordanPolyEval x (G₁ - G₂) = jordanPolyEval x G₁ - jordanPolyEval x G₂ := by
  rw [sub_eq_add_neg, jordanPolyEval_add, jordanPolyEval_neg, sub_eq_add_neg]

@[simp, grind =] theorem jordanPolyEval_smul {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) (c : ℝ) (G : (σ →₀ ℕ) →₀ J) :
    jordanPolyEval x (c • G) = c • jordanPolyEval x G := by
  rw [jordanPolyEval_def, jordanPolyEval_def, Finsupp.sum_smul_index' (fun _ ↦ smul_zero _),
    Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ c _

private lemma jordanPolyEval_finset_sum {ι σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) (s : Finset ι) (H : ι → ((σ →₀ ℕ) →₀ J)) :
    jordanPolyEval x (∑ i ∈ s, H i) = ∑ i ∈ s, jordanPolyEval x (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, jordanPolyEval_add, ih]

/-- Continuity of `x ↦ jordanPolyEval x G` for any topological `ℝ`-vector space `J` with continuous
addition and scalar multiplication. -/
theorem continuous_jordanPolyEval {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    [TopologicalSpace J] [ContinuousAdd J] [ContinuousSMul ℝ J] (G : (σ →₀ ℕ) →₀ J) :
    Continuous fun x : σ → ℝ ↦ jordanPolyEval x G := by
  classical
  simp only [jordanPolyEval_def, Finsupp.sum]
  suffices h : ∀ s : Finset (σ →₀ ℕ),
      Continuous fun x : σ → ℝ ↦ ∑ α ∈ s, eval x (monomial α (1 : ℝ)) • G α from h G.support
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert α s hα ih =>
    simp only [Finset.sum_insert hα]
    exact ((MvPolynomial.continuous_eval _).smul continuous_const).add ih

/-- The constant `J`-valued multivariate polynomial `Finsupp.single 0 v`. -/
@[expose]
noncomputable def jordanPolyConst {σ J : Type*} [Zero J] (v : J) : (σ →₀ ℕ) →₀ J :=
  Finsupp.single 0 v

theorem jordanPolyConst_def {σ J : Type*} [Zero J] (v : J) :
    (jordanPolyConst v : (σ →₀ ℕ) →₀ J) = Finsupp.single 0 v := rfl

@[simp, grind =] theorem jordanPolyEval_const {σ J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : σ → ℝ) (v : J) : jordanPolyEval x (jordanPolyConst v) = v := by
  rw [jordanPolyConst_def, jordanPolyEval_single, monomial_zero', map_one, map_one, one_smul]

/-- Bilinear Cauchy product of `J`-valued multivariate polynomials induced by multiplication in a
non-unital non-associative ring `J`. -/
@[expose]
noncomputable def jordanPolyMul {σ J : Type*} [NonUnitalNonAssocRing J]
    (G₁ G₂ : (σ →₀ ℕ) →₀ J) : (σ →₀ ℕ) →₀ J :=
  G₁.sum fun α u ↦ G₂.sum fun β v ↦ Finsupp.single (α + β) (u * v)

theorem jordanPolyMul_def {σ J : Type*} [NonUnitalNonAssocRing J] (G₁ G₂ : (σ →₀ ℕ) →₀ J) :
    jordanPolyMul G₁ G₂ = G₁.sum fun α u ↦ G₂.sum fun β v ↦ Finsupp.single (α + β) (u * v) := rfl

@[simp, grind =] theorem jordanPolyEval_mul {σ J : Type*} [NonUnitalNonAssocRing J] [Module ℝ J]
    [SMulCommClass ℝ J J] [IsScalarTower ℝ J J] (x : σ → ℝ) (G₁ G₂ : (σ →₀ ℕ) →₀ J) :
    jordanPolyEval x (jordanPolyMul G₁ G₂) = jordanPolyEval x G₁ * jordanPolyEval x G₂ := by
  rw [jordanPolyMul_def, Finsupp.sum, jordanPolyEval_finset_sum]
  simp only [Finsupp.sum, jordanPolyEval_finset_sum, jordanPolyEval_single]
  rw [jordanPolyEval_def, jordanPolyEval_def, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hmon : monomial (α + β) (1 : ℝ) = monomial α (1 : ℝ) * monomial β (1 : ℝ) := by
    rw [monomial_mul_monomial, one_mul]
  rw [hmon, map_mul, mul_smul, ← mul_smul_comm, smul_mul_assoc]

/-- Recursive Jordan power of a `J`-valued multivariate polynomial: `0 ↦ Finsupp.single 0 1` and
`k + 1 ↦ jordanPolyMul G (jordanPolyPow G k)`. -/
@[expose]
noncomputable def jordanPolyPow {σ J : Type*} [NonAssocRing J]
    (G : (σ →₀ ℕ) →₀ J) : ℕ → ((σ →₀ ℕ) →₀ J)
  | 0 => Finsupp.single 0 1
  | k + 1 => jordanPolyMul G (jordanPolyPow G k)

theorem jordanPolyPow_zero {σ J : Type*} [NonAssocRing J] (G : (σ →₀ ℕ) →₀ J) :
    jordanPolyPow G 0 = Finsupp.single 0 1 := rfl

theorem jordanPolyPow_succ {σ J : Type*} [NonAssocRing J] (G : (σ →₀ ℕ) →₀ J) (k : ℕ) :
    jordanPolyPow G (k + 1) = jordanPolyMul G (jordanPolyPow G k) := rfl

@[simp, grind =] theorem jordanPolyEval_pow {σ J : Type*} [EuclideanJordanAlgebra J]
    (x : σ → ℝ) (G : (σ →₀ ℕ) →₀ J) (k : ℕ) :
    jordanPolyEval x (jordanPolyPow G k) = CommJordan.jordanPow (jordanPolyEval x G) k := by
  induction k with
  | zero => rw [jordanPolyPow_zero, jordanPolyEval_single, monomial_zero', map_one, map_one,
      one_smul, jordanPow_zero]
  | succ k ih => rw [jordanPolyPow_succ, jordanPolyEval_mul, ih, jordanPow_succ]

/-- Scalar multivariate polynomial representing the pointwise real inner product
`x ↦ ⟪jordanPolyEval x G₁, jordanPolyEval x G₂⟫_ℝ` of two `J`-valued polynomials. -/
@[expose]
noncomputable def jordanPolyInner {σ J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (G₁ G₂ : (σ →₀ ℕ) →₀ J) : MvPolynomial σ ℝ :=
  G₁.sum fun α u ↦ G₂.sum fun β v ↦ monomial (α + β) ⟪u, v⟫_ℝ

theorem jordanPolyInner_def {σ J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (G₁ G₂ : (σ →₀ ℕ) →₀ J) :
    jordanPolyInner G₁ G₂ = G₁.sum fun α u ↦ G₂.sum fun β v ↦ monomial (α + β) ⟪u, v⟫_ℝ := rfl

@[simp, grind =] theorem eval_jordanPolyInner {σ J : Type*} [NormedAddCommGroup J]
    [InnerProductSpace ℝ J] (x : σ → ℝ) (G₁ G₂ : (σ →₀ ℕ) →₀ J) :
    eval x (jordanPolyInner G₁ G₂) = ⟪jordanPolyEval x G₁, jordanPolyEval x G₂⟫_ℝ := by
  rw [jordanPolyInner_def, jordanPolyEval_def, jordanPolyEval_def]
  simp only [Finsupp.sum, map_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hmon : monomial (α + β) ⟪G₁ α, G₂ β⟫_ℝ =
      C ⟪G₁ α, G₂ β⟫_ℝ * (monomial α (1 : ℝ) * monomial β (1 : ℝ)) := by
    rw [monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
  rw [hmon, map_mul, map_mul, eval_C, real_inner_smul_left, real_inner_smul_right]
  ring

end JordanPolynomials

/-! ### 2. Symmetric-cone POP and specialization bridges -/

section SymConePOP

variable {σ J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- The feasible set `{x : σ → ℝ | jordanPolyEval x G ∈ symmetricCone J}` of the symmetric-cone
polynomial optimization problem Eq. (23) (`newSec4.tex:205-209`). -/
@[expose]
def symConeFeasibleSet (G : (σ →₀ ℕ) →₀ J) : Set (σ → ℝ) :=
  {x | jordanPolyEval x G ∈ symmetricCone J}

theorem symConeFeasibleSet_def (G : (σ →₀ ℕ) →₀ J) :
    symConeFeasibleSet G = {x | jordanPolyEval x G ∈ symmetricCone J} := rfl

@[simp, grind =] theorem mem_symConeFeasibleSet_iff {G : (σ →₀ ℕ) →₀ J} {x : σ → ℝ} :
    x ∈ symConeFeasibleSet G ↔ jordanPolyEval x G ∈ symmetricCone J := Iff.rfl

/-- The symmetric-cone feasible region `symConeFeasibleSet G` is closed in `σ → ℝ`. -/
theorem isClosed_symConeFeasibleSet (G : (σ →₀ ℕ) →₀ J) : IsClosed (symConeFeasibleSet G) :=
  CommJordan.isClosed_symmetricCone.preimage (continuous_jordanPolyEval G)

/-- The box-truncated symmetric-cone feasible set `boxSet σ b ∩ symConeFeasibleSet G`. -/
@[expose]
def symConeTruncFeasibleSet (G : (σ →₀ ℕ) →₀ J) (b : ℝ) : Set (σ → ℝ) :=
  boxSet σ b ∩ symConeFeasibleSet G

theorem symConeTruncFeasibleSet_def (G : (σ →₀ ℕ) →₀ J) (b : ℝ) :
    symConeTruncFeasibleSet G b = boxSet σ b ∩ symConeFeasibleSet G := rfl

@[simp, grind =] theorem mem_symConeTruncFeasibleSet_iff {G : (σ →₀ ℕ) →₀ J} {b : ℝ} {x : σ → ℝ} :
    x ∈ symConeTruncFeasibleSet G b ↔ x ∈ boxSet σ b ∧ x ∈ symConeFeasibleSet G := Iff.rfl

/-- The box-truncated symmetric-cone feasible set `symConeTruncFeasibleSet G b` is compact. -/
theorem isCompact_symConeTruncFeasibleSet (G : (σ →₀ ℕ) →₀ J) (b : ℝ) :
    IsCompact (symConeTruncFeasibleSet G b) :=
  (isCompact_boxSet σ b).inter_right (isClosed_symConeFeasibleSet G)

/-- The set `{ρ : ℝ | ∀ x ∈ symConeFeasibleSet G, 0 ≤ eval x f - ρ}` of lower bounds of `f` on
`symConeFeasibleSet G`. -/
@[expose]
def symConeLowerBoundSet (f : MvPolynomial σ ℝ) (G : (σ →₀ ℕ) →₀ J) : Set ℝ :=
  {ρ | ∀ x ∈ symConeFeasibleSet G, 0 ≤ eval x f - ρ}

theorem symConeLowerBoundSet_def (f : MvPolynomial σ ℝ) (G : (σ →₀ ℕ) →₀ J) :
    symConeLowerBoundSet f G = {ρ | ∀ x ∈ symConeFeasibleSet G, 0 ≤ eval x f - ρ} := rfl

@[simp, grind =] theorem mem_symConeLowerBoundSet_iff {f : MvPolynomial σ ℝ}
    {G : (σ →₀ ℕ) →₀ J} {ρ : ℝ} :
    ρ ∈ symConeLowerBoundSet f G ↔ ∀ x ∈ symConeFeasibleSet G, 0 ≤ eval x f - ρ := Iff.rfl

/-- Every lower bound `ρ ∈ symConeLowerBoundSet f G` satisfies `ρ ≤ eval x f` on
`symConeFeasibleSet G`. -/
theorem le_eval_of_mem_symConeLowerBoundSet {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J} {ρ : ℝ}
    (hρ : ρ ∈ symConeLowerBoundSet f G) {x : σ → ℝ} (hx : x ∈ symConeFeasibleSet G) :
    ρ ≤ eval x f := sub_nonneg.mp (hρ x hx)

/-- Whenever `symConeFeasibleSet G` is nonempty, `symConeLowerBoundSet f G` is bounded above. -/
theorem bddAbove_symConeLowerBoundSet_of_nonempty (f : MvPolynomial σ ℝ) {G : (σ →₀ ℕ) →₀ J}
    (hne : (symConeFeasibleSet G).Nonempty) : BddAbove (symConeLowerBoundSet f G) :=
  let ⟨x₀, hx₀⟩ := hne; ⟨eval x₀ f, fun _ hρ ↦ le_eval_of_mem_symConeLowerBoundSet hρ hx₀⟩

/-- Optimal value `sSup (symConeLowerBoundSet f G)` of the symmetric-cone POP Eq. (23)
(`newSec4.tex:205-209`) minimizing `f` subject to `jordanPolyEval x G ∈ symmetricCone J`. -/
@[expose]
noncomputable def symConeOptVal (f : MvPolynomial σ ℝ) (G : (σ →₀ ℕ) →₀ J) : ℝ :=
  sSup (symConeLowerBoundSet f G)

theorem symConeOptVal_def (f : MvPolynomial σ ℝ) (G : (σ →₀ ℕ) →₀ J) :
    symConeOptVal f G = sSup (symConeLowerBoundSet f G) := rfl

/-- Global minimizer predicate for `f` over `symConeFeasibleSet G`. -/
@[expose]
def IsSymConePOPMinimizer (f : MvPolynomial σ ℝ) (G : (σ →₀ ℕ) →₀ J) (xStar : σ → ℝ) : Prop :=
  xStar ∈ symConeFeasibleSet G ∧ ∀ x ∈ symConeFeasibleSet G, eval xStar f ≤ eval x f

theorem isSymConePOPMinimizer_def (f : MvPolynomial σ ℝ) (G : (σ →₀ ℕ) →₀ J) (xStar : σ → ℝ) :
    IsSymConePOPMinimizer f G xStar =
      (xStar ∈ symConeFeasibleSet G ∧ ∀ x ∈ symConeFeasibleSet G, eval xStar f ≤ eval x f) := rfl

@[simp, grind =] theorem isSymConePOPMinimizer_iff {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J}
    {xStar : σ → ℝ} :
    IsSymConePOPMinimizer f G xStar ↔
      xStar ∈ symConeFeasibleSet G ∧ ∀ x ∈ symConeFeasibleSet G, eval xStar f ≤ eval x f :=
  Iff.rfl

/-- Feasibility of a symmetric-cone POP minimizer. -/
theorem IsSymConePOPMinimizer.mem_symConeFeasibleSet {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J}
    {xStar : σ → ℝ} (h : IsSymConePOPMinimizer f G xStar) : xStar ∈ symConeFeasibleSet G := h.1

/-- Objective minimality of a symmetric-cone POP minimizer across `symConeFeasibleSet G`. -/
theorem IsSymConePOPMinimizer.eval_le {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J}
    {xStar : σ → ℝ} (h : IsSymConePOPMinimizer f G xStar) {x : σ → ℝ}
    (hx : x ∈ symConeFeasibleSet G) : eval xStar f ≤ eval x f := h.2 x hx

/-- At any global minimizer `xStar`, `eval xStar f` belongs to `symConeLowerBoundSet f G`. -/
theorem IsSymConePOPMinimizer.eval_mem_symConeLowerBoundSet {f : MvPolynomial σ ℝ}
    {G : (σ →₀ ℕ) →₀ J} {xStar : σ → ℝ} (h : IsSymConePOPMinimizer f G xStar) :
    eval xStar f ∈ symConeLowerBoundSet f G := fun _ hx ↦ sub_nonneg.mpr (h.eval_le hx)

/-- At any global minimizer `xStar`, `symConeOptVal f G` equals `eval xStar f`. -/
theorem IsSymConePOPMinimizer.symConeOptVal_eq {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J}
    {xStar : σ → ℝ} (h : IsSymConePOPMinimizer f G xStar) : symConeOptVal f G = eval xStar f :=
  IsGreatest.csSup_eq ⟨h.eval_mem_symConeLowerBoundSet,
    fun _ hρ ↦ le_eval_of_mem_symConeLowerBoundSet hρ h.mem_symConeFeasibleSet⟩

/-- When a global minimizer exists, `symConeOptVal f G` equals the infimum of `f` over
`symConeFeasibleSet G`. -/
theorem IsSymConePOPMinimizer.eq_sInf_image {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J}
    {xStar : σ → ℝ} (h : IsSymConePOPMinimizer f G xStar) :
    symConeOptVal f G = sInf ((fun x ↦ eval x f) '' symConeFeasibleSet G) := by
  rw [h.symConeOptVal_eq]; symm
  refine IsLeast.csInf_eq ⟨⟨xStar, h.mem_symConeFeasibleSet, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact h.eval_le hx

/-- For any strict lower bound `ρ < symConeOptVal f G` in the presence of a global minimizer,
`eval x f - ρ` is strictly positive across `symConeFeasibleSet G`. -/
theorem IsSymConePOPMinimizer.sub_pos_of_lt {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J}
    {xStar : σ → ℝ} (h : IsSymConePOPMinimizer f G xStar) {ρ : ℝ} (hρ : ρ < symConeOptVal f G)
    {x : σ → ℝ} (hx : x ∈ symConeFeasibleSet G) : 0 < eval x f - ρ := by
  rw [h.symConeOptVal_eq] at hρ; exact sub_pos.mpr (hρ.trans_le (h.eval_le hx))

end SymConePOP

section OrthantAndBMIBridges

private lemma diagJordan_finset_sum_apply {ι : Type*} {m : ℕ} (s : Finset ι)
    (h : ι → DiagJordan m) (k : Fin m) :
    (∑ i ∈ s, h i).toLp.ofLp k = ∑ i ∈ s, (h i).toLp.ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DiagJordan.add_toLp, PiLp.add_apply, ih]

/-- Embedding of scalar polynomial inequality constraints `fConstr : Fin m → MvPolynomial σ ℝ`
into a `DiagJordan m`-valued polynomial via the standard Jordan frame `DiagJordan.basisIdem`. -/
@[expose]
noncomputable def diagJordanPoly {σ : Type*} {m : ℕ}
    (fConstr : Fin m → MvPolynomial σ ℝ) : (σ →₀ ℕ) →₀ DiagJordan m :=
  ∑ j : Fin m, ∑ α ∈ (fConstr j).support,
    Finsupp.single α ((fConstr j).coeff α • DiagJordan.basisIdem j)

theorem diagJordanPoly_def {σ : Type*} {m : ℕ} (fConstr : Fin m → MvPolynomial σ ℝ) :
    diagJordanPoly fConstr =
      ∑ j : Fin m, ∑ α ∈ (fConstr j).support,
        Finsupp.single α ((fConstr j).coeff α • DiagJordan.basisIdem j) := rfl

/-- Coordinatewise evaluation of `diagJordanPoly fConstr` recovers `eval x (fConstr j)`. -/
@[simp, grind =] theorem jordanPolyEval_diagJordanPoly_apply {σ : Type*} {m : ℕ} (x : σ → ℝ)
    (fConstr : Fin m → MvPolynomial σ ℝ) (j : Fin m) :
    (jordanPolyEval x (diagJordanPoly fConstr)).toLp.ofLp j = eval x (fConstr j) := by
  rw [diagJordanPoly_def, jordanPolyEval_finset_sum, diagJordan_finset_sum_apply,
    Finset.sum_eq_single j]
  · rw [jordanPolyEval_finset_sum, diagJordan_finset_sum_apply]
    conv_rhs => rw [(fConstr j).as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [jordanPolyEval_single, DiagJordan.smul_toLp, PiLp.smul_apply,
      DiagJordan.basisIdem_apply, ↓reduceIte, smul_eq_mul, mul_one]
    have hmon : monomial α ((fConstr j).coeff α) =
        C ((fConstr j).coeff α) * monomial α (1 : ℝ) := by rw [C_mul_monomial, mul_one]
    rw [hmon, map_mul, eval_C, mul_comm]
  · intro i _ hij
    rw [jordanPolyEval_finset_sum, diagJordan_finset_sum_apply]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp only [jordanPolyEval_single, DiagJordan.smul_toLp, PiLp.smul_apply,
      DiagJordan.basisIdem_apply, hij.symm, ↓reduceIte, smul_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- On `DiagJordan m`, the symmetric-cone feasible set of `diagJordanPoly fConstr` coincides with
the nonnegative-orthant POP feasible set `feasibleSet fConstr`. -/
@[simp] theorem symConeFeasibleSet_diagJordanPoly {σ : Type*} {m : ℕ}
    (fConstr : Fin m → MvPolynomial σ ℝ) :
    symConeFeasibleSet (diagJordanPoly fConstr) = feasibleSet fConstr := by
  ext x; simp only [mem_symConeFeasibleSet_iff, DiagJordan.mem_symmetricCone_iff,
    jordanPolyEval_diagJordanPoly_apply, mem_feasibleSet_iff]

/-- On `DiagJordan m`, `symConeOptVal f (diagJordanPoly fConstr)` coincides with
`popOptVal f fConstr`. -/
@[simp] theorem symConeOptVal_diagJordanPoly {σ : Type*} {m : ℕ} (f : MvPolynomial σ ℝ)
    (fConstr : Fin m → MvPolynomial σ ℝ) :
    symConeOptVal f (diagJordanPoly fConstr) = popOptVal f fConstr := by
  simp only [symConeOptVal_def, popOptVal_def, symConeLowerBoundSet_def, popLowerBoundSet_def,
    symConeFeasibleSet_diagJordanPoly]

private lemma eval_monomial_single_one {ν : Type*} (z : ν → ℝ) (v : ν) :
    eval z (monomial (Finsupp.single v 1) (1 : ℝ)) = z v := by
  rw [← X_pow_eq_monomial, pow_one, eval_X]

/-- The bilinear symmetric matrix pencil
`B_k(x, y) = ∑ i, ∑ j, (x i * y j) • B_ij i j + ∑ i, x i • B_i0 i + ∑ j, y j • B_0j j + B_00`. -/
@[expose]
noncomputable def bmiSymmMatrix {σ τ κ : Type*} [Fintype σ] [Fintype τ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) (x : σ → ℝ) (y : τ → ℝ) : SymmMatrix κ :=
  ∑ i, ∑ j, (x i * y j) • B_ij i j + ∑ i, x i • B_i0 i + ∑ j, y j • B_0j j + B_00

theorem bmiSymmMatrix_def {σ τ κ : Type*} [Fintype σ] [Fintype τ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) (x : σ → ℝ) (y : τ → ℝ) :
    bmiSymmMatrix B_ij B_i0 B_0j B_00 x y =
      ∑ i, ∑ j, (x i * y j) • B_ij i j + ∑ i, x i • B_i0 i + ∑ j, y j • B_0j j + B_00 := rfl

/-- `SymmMatrix κ`-valued polynomial in variables `Unit ⊕ (σ ⊕ τ)` representing the bilinear
matrix inequality slack `s • 1 - B_k(x, y)` of Eq. (20) (`newSec3.tex:274-285`). -/
@[expose]
noncomputable def bmiSlackPoly {σ τ κ : Type*} [Fintype σ] [Fintype τ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) : (Unit ⊕ (σ ⊕ τ) →₀ ℕ) →₀ SymmMatrix κ :=
  Finsupp.single (Finsupp.single (Sum.inl ()) 1) (1 : SymmMatrix κ) -
    (∑ i : σ, ∑ j : τ,
        Finsupp.single (Finsupp.single (Sum.inr (Sum.inl i)) 1 +
          Finsupp.single (Sum.inr (Sum.inr j)) 1) (B_ij i j) +
      ∑ i : σ, Finsupp.single (Finsupp.single (Sum.inr (Sum.inl i)) 1) (B_i0 i) +
      ∑ j : τ, Finsupp.single (Finsupp.single (Sum.inr (Sum.inr j)) 1) (B_0j j) +
      jordanPolyConst B_00)

theorem bmiSlackPoly_def {σ τ κ : Type*} [Fintype σ] [Fintype τ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) :
    bmiSlackPoly B_ij B_i0 B_0j B_00 =
      Finsupp.single (Finsupp.single (Sum.inl ()) 1) (1 : SymmMatrix κ) -
        (∑ i : σ, ∑ j : τ,
            Finsupp.single (Finsupp.single (Sum.inr (Sum.inl i)) 1 +
              Finsupp.single (Sum.inr (Sum.inr j)) 1) (B_ij i j) +
          ∑ i : σ, Finsupp.single (Finsupp.single (Sum.inr (Sum.inl i)) 1) (B_i0 i) +
          ∑ j : τ, Finsupp.single (Finsupp.single (Sum.inr (Sum.inr j)) 1) (B_0j j) +
          jordanPolyConst B_00) := rfl

/-- Evaluating `bmiSlackPoly` at `(s, x, y)` yields `s • 1 - bmiSymmMatrix B_ij B_i0 B_0j B_00 x y`.
-/
@[simp] theorem jordanPolyEval_bmiSlackPoly {σ τ κ : Type*} [Fintype σ] [Fintype τ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) (s : ℝ) (x : σ → ℝ) (y : τ → ℝ) :
    jordanPolyEval (Sum.elim (fun _ ↦ s) (Sum.elim x y)) (bmiSlackPoly B_ij B_i0 B_0j B_00) =
      s • (1 : SymmMatrix κ) - bmiSymmMatrix B_ij B_i0 B_0j B_00 x y := by
  let z : Unit ⊕ (σ ⊕ τ) → ℝ := Sum.elim (fun _ ↦ s) (Sum.elim x y)
  change jordanPolyEval z (bmiSlackPoly B_ij B_i0 B_0j B_00) = _
  rw [bmiSlackPoly_def, bmiSymmMatrix_def, jordanPolyEval_sub, jordanPolyEval_single,
    eval_monomial_single_one]
  simp only [jordanPolyEval_add, jordanPolyEval_finset_sum, jordanPolyEval_single,
    jordanPolyEval_const]
  have hs1 : ∑ i : σ, ∑ j : τ,
      eval z (monomial (Finsupp.single (Sum.inr (Sum.inl i)) 1 +
        Finsupp.single (Sum.inr (Sum.inr j)) 1) (1 : ℝ)) • B_ij i j =
      ∑ i : σ, ∑ j : τ, (x i * y j) • B_ij i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have hmon : monomial (Finsupp.single (Sum.inr (Sum.inl i) : Unit ⊕ (σ ⊕ τ)) 1 +
          Finsupp.single (Sum.inr (Sum.inr j)) 1) (1 : ℝ) =
          monomial (Finsupp.single (Sum.inr (Sum.inl i)) 1) 1 *
            monomial (Finsupp.single (Sum.inr (Sum.inr j)) 1) 1 := by
        rw [monomial_mul_monomial, one_mul]
      rw [hmon, map_mul, eval_monomial_single_one, eval_monomial_single_one]; rfl
  have hs2 : ∑ i : σ,
      eval z (monomial (Finsupp.single (Sum.inr (Sum.inl i)) 1) (1 : ℝ)) • B_i0 i =
      ∑ i : σ, x i • B_i0 i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [eval_monomial_single_one]; rfl
  have hs3 : ∑ j : τ,
      eval z (monomial (Finsupp.single (Sum.inr (Sum.inr j)) 1) (1 : ℝ)) • B_0j j =
      ∑ j : τ, y j • B_0j j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [eval_monomial_single_one]; rfl
  rw [hs1, hs2, hs3]; rfl

/-- Symmetric-cone membership of `bmiSlackPoly` at `(s, x, y)` is equivalent to positive
semidefiniteness of `s • 1 - bmiSymmMatrix B_ij B_i0 B_0j B_00 x y`. -/
theorem jordanPolyEval_bmiSlackPoly_mem_symmetricCone_iff {σ τ κ : Type*}
    [Fintype σ] [Fintype τ] [Fintype κ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) (s : ℝ) (x : σ → ℝ) (y : τ → ℝ) :
    jordanPolyEval (Sum.elim (fun _ ↦ s) (Sum.elim x y)) (bmiSlackPoly B_ij B_i0 B_0j B_00) ∈
        symmetricCone (SymmMatrix κ) ↔
      (s • (1 : SymmMatrix κ) - bmiSymmMatrix B_ij B_i0 B_0j B_00 x y).val.PosSemidef := by
  rw [jordanPolyEval_bmiSlackPoly, SymmMatrix.mem_symmetricCone_iff]

/-- Feasible region of the bilinear matrix inequality eigenvalue problem: triples `(s, x, y)` with
`s • 1 - B_k(x, y) ∈ symmetricCone (SymmMatrix κ)`, `x ∈ [0, 1]^σ`, and `y ∈ [0, 1]^τ`. -/
@[expose]
def bmiFeasibleSet {σ τ κ : Type*} [Fintype σ] [Fintype τ] [Fintype κ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) : Set (ℝ × (σ → ℝ) × (τ → ℝ)) :=
  {p | p.1 • (1 : SymmMatrix κ) - bmiSymmMatrix B_ij B_i0 B_0j B_00 p.2.1 p.2.2 ∈
      symmetricCone (SymmMatrix κ) ∧
    (∀ i, p.2.1 i ∈ Set.Icc 0 1) ∧ ∀ j, p.2.2 j ∈ Set.Icc 0 1}

theorem bmiFeasibleSet_def {σ τ κ : Type*} [Fintype σ] [Fintype τ] [Fintype κ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) :
    bmiFeasibleSet B_ij B_i0 B_0j B_00 =
      {p | p.1 • (1 : SymmMatrix κ) - bmiSymmMatrix B_ij B_i0 B_0j B_00 p.2.1 p.2.2 ∈
          symmetricCone (SymmMatrix κ) ∧
        (∀ i, p.2.1 i ∈ Set.Icc 0 1) ∧ ∀ j, p.2.2 j ∈ Set.Icc 0 1} := rfl

@[simp, grind =] theorem mem_bmiFeasibleSet_iff {σ τ κ : Type*} [Fintype σ] [Fintype τ] [Fintype κ]
    {B_ij : σ → τ → SymmMatrix κ} {B_i0 : σ → SymmMatrix κ} {B_0j : τ → SymmMatrix κ}
    {B_00 : SymmMatrix κ} {p : ℝ × (σ → ℝ) × (τ → ℝ)} :
    p ∈ bmiFeasibleSet B_ij B_i0 B_0j B_00 ↔
      p.1 • (1 : SymmMatrix κ) - bmiSymmMatrix B_ij B_i0 B_0j B_00 p.2.1 p.2.2 ∈
        symmetricCone (SymmMatrix κ) ∧
      (∀ i, p.2.1 i ∈ Set.Icc 0 1) ∧ ∀ j, p.2.2 j ∈ Set.Icc 0 1 := Iff.rfl

/-- The BMIEP feasible set `bmiFeasibleSet` is closed in `ℝ × (σ → ℝ) × (τ → ℝ)`. -/
theorem isClosed_bmiFeasibleSet {σ τ κ : Type*} [Fintype σ] [Fintype τ] [Fintype κ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) : IsClosed (bmiFeasibleSet B_ij B_i0 B_0j B_00) := by
  have hcont_elim : Continuous (fun p : ℝ × (σ → ℝ) × (τ → ℝ) ↦
      Sum.elim (fun _ : Unit ↦ p.1) (Sum.elim p.2.1 p.2.2)) := by
    rw [continuous_pi_iff]
    rintro (_ | (i | j))
    · exact continuous_fst
    · exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have hclosed1 : IsClosed {p : ℝ × (σ → ℝ) × (τ → ℝ) |
      p.1 • (1 : SymmMatrix κ) - bmiSymmMatrix B_ij B_i0 B_0j B_00 p.2.1 p.2.2 ∈
        symmetricCone (SymmMatrix κ)} := by
    have heq : {p : ℝ × (σ → ℝ) × (τ → ℝ) |
        p.1 • (1 : SymmMatrix κ) - bmiSymmMatrix B_ij B_i0 B_0j B_00 p.2.1 p.2.2 ∈
          symmetricCone (SymmMatrix κ)} =
        (fun p ↦ jordanPolyEval (Sum.elim (fun _ ↦ p.1) (Sum.elim p.2.1 p.2.2))
          (bmiSlackPoly B_ij B_i0 B_0j B_00)) ⁻¹' (symmetricCone (SymmMatrix κ) : Set _) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
        jordanPolyEval_bmiSlackPoly]
    rw [heq]
    exact CommJordan.isClosed_symmetricCone.preimage
      ((continuous_jordanPolyEval _).comp hcont_elim)
  have hclosed2 : IsClosed {p : ℝ × (σ → ℝ) × (τ → ℝ) | ∀ i, p.2.1 i ∈ Set.Icc 0 1} := by
    rw [show {p : ℝ × (σ → ℝ) × (τ → ℝ) | ∀ i, p.2.1 i ∈ Set.Icc 0 1} =
        ⋂ i : σ, (fun p : ℝ × (σ → ℝ) × (τ → ℝ) ↦ p.2.1 i) ⁻¹' Set.Icc 0 1 by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have hclosed3 : IsClosed {p : ℝ × (σ → ℝ) × (τ → ℝ) | ∀ j, p.2.2 j ∈ Set.Icc 0 1} := by
    rw [show {p : ℝ × (σ → ℝ) × (τ → ℝ) | ∀ j, p.2.2 j ∈ Set.Icc 0 1} =
        ⋂ j : τ, (fun p : ℝ × (σ → ℝ) × (τ → ℝ) ↦ p.2.2 j) ⁻¹' Set.Icc 0 1 by ext; simp]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  exact hclosed1.inter (hclosed2.inter hclosed3)

private lemma maxAbsSpectralVal_smul_one_sub_mem_symmetricCone {J : Type*}
    [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] (z : J) :
    maxAbsSpectralVal z • (1 : J) - z ∈ symmetricCone J := by
  obtain ⟨r, F, α, hz⟩ := exists_jordanFrame_spectral_decomp z
  refine mem_symmetricCone_iff_exists_jordanFrame.mpr
    ⟨r, F, fun i ↦ maxAbsSpectralVal z - α i, fun i ↦ ?_, ?_⟩
  · linarith [le_abs_self (α i), abs_le_maxAbsSpectralVal_of_jordanFrame F α hz.symm i]
  · calc maxAbsSpectralVal z • (1 : J) - z
        = maxAbsSpectralVal z • ∑ i, F.idem i - ∑ i, α i • F.idem i := by rw [F.sum_eq_one, hz]
      _ = ∑ i, (maxAbsSpectralVal z - α i) • F.idem i := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm

/-- The BMIEP feasible set is always nonempty, witnessed at `(maxAbsSpectralVal B_00, 0, 0)`. -/
theorem bmiFeasibleSet_nonempty {σ τ κ : Type*} [Fintype σ] [Fintype τ] [Fintype κ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) : (bmiFeasibleSet B_ij B_i0 B_0j B_00).Nonempty := by
  refine ⟨(maxAbsSpectralVal B_00, 0, 0), mem_bmiFeasibleSet_iff.mpr ⟨?_,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩
  dsimp only
  have hB0 : bmiSymmMatrix B_ij B_i0 B_0j B_00 0 0 = B_00 := by simp [bmiSymmMatrix_def]
  rw [hB0]
  exact maxAbsSpectralVal_smul_one_sub_mem_symmetricCone B_00

private lemma symmMatrix_finset_sum_val_apply {ι κ : Type*} (s : Finset ι)
    (f : ι → SymmMatrix κ) (a b : κ) :
    (∑ i ∈ s, f i).val a b = ∑ i ∈ s, (f i).val a b := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, SymmMatrix.add_val, Matrix.add_apply, ih]

/-- When `κ` is nonempty, the set of feasible eigenvalue bounds
`Prod.fst '' bmiFeasibleSet B_ij B_i0 B_0j B_00` is bounded below. -/
theorem bddBelow_image_fst_bmiFeasibleSet {σ τ κ : Type*} [Fintype σ] [Fintype τ] [Fintype κ]
    [Nonempty κ] (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ)
    (B_0j : τ → SymmMatrix κ) (B_00 : SymmMatrix κ) :
    BddBelow (Prod.fst '' bmiFeasibleSet B_ij B_i0 B_0j B_00) := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let U : ℝ := ∑ i : σ, ∑ j : τ, |(B_ij i j).val k₀ k₀| +
    ∑ i : σ, |(B_i0 i).val k₀ k₀| + ∑ j : τ, |(B_0j j).val k₀ k₀| + |B_00.val k₀ k₀|
  refine ⟨-U, ?_⟩
  rintro _ ⟨⟨s, x, y⟩, hp, rfl⟩
  obtain ⟨hcone, hx, hy⟩ := mem_bmiFeasibleSet_iff.mp hp
  have hdiag : 0 ≤ (s • (1 : SymmMatrix κ) - bmiSymmMatrix B_ij B_i0 B_0j B_00 x y).val k₀ k₀ :=
    (SymmMatrix.mem_symmetricCone_iff.mp hcone).diag_nonneg
  simp only [SymmMatrix.sub_val, SymmMatrix.smul_val, SymmMatrix.one_val, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
  have hs1 : |∑ i, ∑ j, x i * y j * (B_ij i j).val k₀ k₀| ≤
      ∑ i, ∑ j, |(B_ij i j).val k₀ k₀| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (hx i).1, abs_of_nonneg (hy j).1]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (by nlinarith [(hx i).1, (hx i).2, (hy j).1, (hy j).2])
  have hs2 : |∑ i, x i * (B_i0 i).val k₀ k₀| ≤ ∑ i, |(B_i0 i).val k₀ k₀| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (hx i).1]; exact mul_le_of_le_one_left (abs_nonneg _) (hx i).2
  have hs3 : |∑ j, y j * (B_0j j).val k₀ k₀| ≤ ∑ j, |(B_0j j).val k₀ k₀| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (hy j).1]; exact mul_le_of_le_one_left (abs_nonneg _) (hy j).2
  have hB_eq : (bmiSymmMatrix B_ij B_i0 B_0j B_00 x y).val k₀ k₀ =
      ∑ i, ∑ j, x i * y j * (B_ij i j).val k₀ k₀ + ∑ i, x i * (B_i0 i).val k₀ k₀ +
        ∑ j, y j * (B_0j j).val k₀ k₀ + B_00.val k₀ k₀ := by
    simp [bmiSymmMatrix_def, symmMatrix_finset_sum_val_apply]
  rw [hB_eq] at hdiag
  linarith [neg_abs_le (∑ i, ∑ j, x i * y j * (B_ij i j).val k₀ k₀),
    neg_abs_le (∑ i, x i * (B_i0 i).val k₀ k₀), neg_abs_le (∑ j, y j * (B_0j j).val k₀ k₀),
    neg_abs_le (B_00.val k₀ k₀)]

/-- Optimal value `sInf (Prod.fst '' bmiFeasibleSet B_ij B_i0 B_0j B_00)` of the bilinear matrix
inequality eigenvalue problem. -/
@[expose]
noncomputable def bmiOptVal {σ τ κ : Type*} [Fintype σ] [Fintype τ] [Fintype κ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) : ℝ :=
  sInf (Prod.fst '' bmiFeasibleSet B_ij B_i0 B_0j B_00)

theorem bmiOptVal_def {σ τ κ : Type*} [Fintype σ] [Fintype τ] [Fintype κ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) :
    bmiOptVal B_ij B_i0 B_0j B_00 = sInf (Prod.fst '' bmiFeasibleSet B_ij B_i0 B_0j B_00) := rfl

/-- When `κ` is nonempty, the BMIEP attains a global minimizer `(sStar, xStar, yStar)` in
`bmiFeasibleSet` with `sStar = bmiOptVal B_ij B_i0 B_0j B_00`. -/
theorem exists_mem_bmiFeasibleSet_eq_bmiOptVal {σ τ κ : Type*}
    [Fintype σ] [Fintype τ] [Fintype κ] [Nonempty κ]
    (B_ij : σ → τ → SymmMatrix κ) (B_i0 : σ → SymmMatrix κ) (B_0j : τ → SymmMatrix κ)
    (B_00 : SymmMatrix κ) :
    ∃ pStar ∈ bmiFeasibleSet B_ij B_i0 B_0j B_00, pStar.1 = bmiOptVal B_ij B_i0 B_0j B_00 := by
  obtain ⟨p₀, hp₀⟩ := bmiFeasibleSet_nonempty B_ij B_i0 B_0j B_00
  obtain ⟨L, hL⟩ := bddBelow_image_fst_bmiFeasibleSet B_ij B_i0 B_0j B_00
  let C : Set (ℝ × (σ → ℝ) × (τ → ℝ)) :=
    bmiFeasibleSet B_ij B_i0 B_0j B_00 ∩ {p | p.1 ≤ p₀.1}
  have hC_ne : C.Nonempty := ⟨p₀, hp₀, Set.mem_ofPred_eq.mpr le_rfl⟩
  have hC_closed : IsClosed C :=
    (isClosed_bmiFeasibleSet B_ij B_i0 B_0j B_00).inter
      (isClosed_le continuous_fst continuous_const)
  have hbox_compact : IsCompact (Set.Icc L p₀.1 ×ˢ
      ((Set.pi Set.univ fun _ : σ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : τ ↦ Set.Icc (0 : ℝ) 1))) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hC_compact : IsCompact C := hbox_compact.of_isClosed_subset hC_closed fun p hp ↦
    ⟨⟨hL ⟨p, hp.1, rfl⟩, Set.mem_ofPred_eq.mp hp.2⟩,
      Set.mem_univ_pi.mpr (mem_bmiFeasibleSet_iff.mp hp.1).2.1,
      Set.mem_univ_pi.mpr (mem_bmiFeasibleSet_iff.mp hp.1).2.2⟩
  obtain ⟨pStar, hpStarC, hmin⟩ := hC_compact.exists_isMinOn hC_ne continuous_fst.continuousOn
  refine ⟨pStar, hpStarC.1, ?_⟩
  rw [bmiOptVal_def]; symm
  refine IsLeast.csInf_eq ⟨⟨pStar, hpStarC.1, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rcases le_or_gt p.1 p₀.1 with hle | hgt
  · exact isMinOn_iff.mp hmin p ⟨hp, Set.mem_ofPred_eq.mpr hle⟩
  · exact (Set.mem_ofPred_eq.mp hpStarC.2).trans hgt.le

end OrthantAndBMIBridges

/-! ### 3. Symmetric-cone penalty polynomial and perturbed SOS theorem -/

section SymConePerturbedSOS

private lemma jordanFrame_sum_mul_sum' {J : Type*} [EuclideanJordanAlgebra J] {k : ℕ}
    (F : JordanFrame J k) (α β : Fin k → ℝ) :
    (∑ i, α i • F.idem i) * (∑ j, β j • F.idem j) = ∑ i, (α i * β i) • F.idem i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, (F.idem_isIdempotent i).eq]
  · intro j _ hji; rw [smul_mul_smul_comm, F.orthogonal hji.symm, smul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma jordanFrame_jordanPow_sum {J : Type*} [EuclideanJordanAlgebra J] {k : ℕ}
    (F : JordanFrame J k) (β : Fin k → ℝ) (m : ℕ) :
    CommJordan.jordanPow (∑ i, β i • F.idem i) m = ∑ i, (β i ^ m) • F.idem i := by
  induction m with
  | zero => rw [jordanPow_zero, ← F.sum_eq_one]; exact (Finset.sum_congr rfl fun _ _ ↦ by simp).symm
  | succ m ih =>
    rw [jordanPow_succ, ih, jordanFrame_sum_mul_sum']
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']

private lemma inner_jordanPow_one_sub_smul_eq {J : Type*} [EuclideanJordanAlgebra J] {z : J}
    {k : ℕ} (F : JordanFrame J k) (lam : Fin k → ℝ) (hz : z = ∑ i, lam i • F.idem i)
    (c : ℝ) (m : ℕ) :
    ⟪z, CommJordan.jordanPow (1 - c • z) m⟫_ℝ =
      ∑ i, lam i * (1 - c * lam i) ^ m * ‖F.idem i‖ ^ 2 := by
  have h1cz : 1 - c • z = ∑ i, (1 - c * lam i) • F.idem i := by
    rw [← F.sum_eq_one, hz, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, sub_smul, one_smul]
  rw [h1cz, jordanFrame_jordanPow_sum, hz, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc]
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, F.inner_idem_eq_zero_of_ne hji.symm,
      mul_zero, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Supremum of `maxAbsSpectralVal (jordanPolyEval x G)` over the coordinate hypercube
`boxSet σ b`. -/
@[expose]
noncomputable def symConeBoxMax {σ J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    (G : (σ →₀ ℕ) →₀ J) (b : ℝ) : ℝ :=
  sSup ((fun x ↦ maxAbsSpectralVal (jordanPolyEval x G)) '' boxSet σ b)

theorem symConeBoxMax_def {σ J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    (G : (σ →₀ ℕ) →₀ J) (b : ℝ) :
    symConeBoxMax G b =
      sSup ((fun x ↦ maxAbsSpectralVal (jordanPolyEval x G)) '' boxSet σ b) := rfl

/-- On any coordinate hypercube `boxSet σ b`, the spectral-radius image
`(fun x ↦ maxAbsSpectralVal (jordanPolyEval x G)) '' boxSet σ b` is bounded above. -/
theorem bddAbove_image_maxAbsSpectralVal_boxSet {σ J : Type*} [EuclideanJordanAlgebra J]
    [FiniteDimensional ℝ J] (G : (σ →₀ ℕ) →₀ J) (b : ℝ) :
    BddAbove ((fun x ↦ maxAbsSpectralVal (jordanPolyEval x G)) '' boxSet σ b) := by
  obtain ⟨C, _, hC⟩ := exists_pos_forall_maxAbsSpectralVal_le_mul_norm (J := J)
  obtain ⟨B, hB⟩ := ((isCompact_boxSet σ b).image
    (continuous_const.mul (continuous_jordanPolyEval G).norm)).bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hC (jordanPolyEval x G)).trans (hB ⟨x, hx, rfl⟩)

/-- For every `x ∈ boxSet σ b`, `maxAbsSpectralVal (jordanPolyEval x G) ≤ symConeBoxMax G b`. -/
theorem maxAbsSpectralVal_le_symConeBoxMax {σ J : Type*} [EuclideanJordanAlgebra J]
    [FiniteDimensional ℝ J] (G : (σ →₀ ℕ) →₀ J) {b : ℝ} {x : σ → ℝ} (hx : x ∈ boxSet σ b) :
    maxAbsSpectralVal (jordanPolyEval x G) ≤ symConeBoxMax G b :=
  le_csSup (bddAbove_image_maxAbsSpectralVal_boxSet G b) ⟨x, hx, rfl⟩

/-- For `0 ≤ b`, `symConeBoxMax G b` is nonnegative. -/
theorem symConeBoxMax_nonneg {σ J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    (G : (σ →₀ ℕ) →₀ J) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ symConeBoxMax G b :=
  (maxAbsSpectralVal_nonneg _).trans (maxAbsSpectralVal_le_symConeBoxMax G (zero_mem_boxSet σ hb))

/-- If `symConeBoxMax G b = 0`, then `jordanPolyEval x G = 0` throughout `boxSet σ b`. -/
theorem jordanPolyEval_eq_zero_of_mem_boxSet_of_symConeBoxMax_eq_zero {σ J : Type*}
    [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] {G : (σ →₀ ℕ) →₀ J} {b : ℝ}
    (hM : symConeBoxMax G b = 0) {x : σ → ℝ} (hx : x ∈ boxSet σ b) :
    jordanPolyEval x G = 0 :=
  maxAbsSpectralVal_eq_zero_iff.mp <| le_antisymm
    (hM ▸ maxAbsSpectralVal_le_symConeBoxMax G hx) (maxAbsSpectralVal_nonneg _)

/-- Symmetric-cone penalty polynomial `-G(x) • (e - M⁻¹ • G(x))^(2r)` parameterized by an explicit
scaling constant `M : ℝ`. -/
@[expose]
noncomputable def symConePenaltyPolyWith {σ J : Type*} [EuclideanJordanAlgebra J]
    (G : (σ →₀ ℕ) →₀ J) (M : ℝ) (r : ℕ) : MvPolynomial σ ℝ :=
  -jordanPolyInner G (jordanPolyPow (jordanPolyConst (1 : J) - M⁻¹ • G) (2 * r))

theorem symConePenaltyPolyWith_def {σ J : Type*} [EuclideanJordanAlgebra J]
    (G : (σ →₀ ℕ) →₀ J) (M : ℝ) (r : ℕ) :
    symConePenaltyPolyWith G M r =
      -jordanPolyInner G (jordanPolyPow (jordanPolyConst (1 : J) - M⁻¹ • G) (2 * r)) := rfl

@[simp, grind =] theorem eval_symConePenaltyPolyWith {σ J : Type*} [EuclideanJordanAlgebra J]
    (G : (σ →₀ ℕ) →₀ J) (M : ℝ) (r : ℕ) (x : σ → ℝ) :
    eval x (symConePenaltyPolyWith G M r) =
      -⟪jordanPolyEval x G, CommJordan.jordanPow (1 - M⁻¹ • jordanPolyEval x G) (2 * r)⟫_ℝ := by
  simp only [symConePenaltyPolyWith_def, map_neg, eval_jordanPolyInner, jordanPolyEval_pow,
    jordanPolyEval_sub, jordanPolyEval_const, jordanPolyEval_smul]

/-- Symmetric-cone penalty polynomial `-G(x) • (e - (symConeBoxMax G b)⁻¹ • G(x))^(2r)` scaled by
the box spectral-radius supremum `symConeBoxMax G b` (Eq. (24), `newSec4.tex:213-222`). -/
@[expose]
noncomputable def symConePenaltyPoly {σ J : Type*} [EuclideanJordanAlgebra J]
    [FiniteDimensional ℝ J] (G : (σ →₀ ℕ) →₀ J) (b : ℝ) (r : ℕ) : MvPolynomial σ ℝ :=
  symConePenaltyPolyWith G (symConeBoxMax G b) r

theorem symConePenaltyPoly_def {σ J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    (G : (σ →₀ ℕ) →₀ J) (b : ℝ) (r : ℕ) :
    symConePenaltyPoly G b r = symConePenaltyPolyWith G (symConeBoxMax G b) r := rfl

@[simp, grind =] theorem eval_symConePenaltyPoly {σ J : Type*} [EuclideanJordanAlgebra J]
    [FiniteDimensional ℝ J] (G : (σ →₀ ℕ) →₀ J) (b : ℝ) (r : ℕ) (x : σ → ℝ) :
    eval x (symConePenaltyPoly G b r) =
      -⟪jordanPolyEval x G,
        CommJordan.jordanPow (1 - (symConeBoxMax G b)⁻¹ • jordanPolyEval x G) (2 * r)⟫_ℝ := by
  rw [symConePenaltyPoly_def, eval_symConePenaltyPolyWith]

private lemma eigenvalue_penalty_term_le {M lam : ℝ} (hM_pos : 0 < M) (hlam : |lam| ≤ M)
    {r : ℕ} (hr : 1 ≤ r) :
    lam * (1 - M⁻¹ * lam) ^ (2 * r) ≤ M / (2 * (r : ℝ)) := by
  rcases lt_or_ge lam 0 with hneg | hnn
  · have hpow_nn : 0 ≤ (1 - M⁻¹ * lam) ^ (2 * r) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
    exact (mul_nonpos_of_nonpos_of_nonneg hneg.le hpow_nn).trans (by positivity)
  · let t : ℝ := M⁻¹ * lam
    have ht0 : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hM_pos.le) hnn
    have ht1 : t ≤ 1 := by
      dsimp [t]; rw [inv_mul_le_iff₀ hM_pos, mul_one]; exact (le_abs_self lam).trans hlam
    have hbern := mul_one_sub_pow_le_inv ht0 ht1 (show 1 ≤ 2 * r by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hbern
    calc lam * (1 - t) ^ (2 * r)
        = M * (t * (1 - t) ^ (2 * r)) := by
          dsimp [t]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
      _ ≤ M * (1 / (2 * (r : ℝ))) := mul_le_mul_of_nonneg_left hbern hM_pos.le
      _ = M / (2 * (r : ℝ)) := mul_one_div _ _

/-- Pointwise monotonicity of `symConePenaltyPoly G b r` in `r` across `boxSet σ b`. -/
theorem eval_symConePenaltyPoly_mono {σ J : Type*} [EuclideanJordanAlgebra J]
    [FiniteDimensional ℝ J] (G : (σ →₀ ℕ) →₀ J) {b : ℝ} {x : σ → ℝ} (hx : x ∈ boxSet σ b)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    eval x (symConePenaltyPoly G b r₁) ≤ eval x (symConePenaltyPoly G b r₂) := by
  let M : ℝ := symConeBoxMax G b
  have hM_nn : 0 ≤ M := (maxAbsSpectralVal_nonneg _).trans (maxAbsSpectralVal_le_symConeBoxMax G hx)
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · rw [eval_symConePenaltyPoly, eval_symConePenaltyPoly,
      jordanPolyEval_eq_zero_of_mem_boxSet_of_symConeBoxMax_eq_zero hM0.symm hx]
    simp only [inner_zero_left, neg_zero, le_rfl]
  · obtain ⟨k, F, lam, hz⟩ := exists_jordanFrame_spectral_decomp (jordanPolyEval x G)
    rw [eval_symConePenaltyPoly, eval_symConePenaltyPoly,
      inner_jordanPow_one_sub_smul_eq F lam hz.symm M⁻¹,
      inner_jordanPow_one_sub_smul_eq F lam hz.symm M⁻¹, neg_le_neg_iff]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    let t : ℝ := M⁻¹ * lam i
    have ht1 : t ≤ 1 := by
      dsimp [t]; rw [inv_mul_le_iff₀ hM_pos, mul_one]
      exact (le_abs_self _).trans <|
        (abs_le_maxAbsSpectralVal_of_jordanFrame F lam hz.symm i).trans
          (maxAbsSpectralVal_le_symConeBoxMax G hx)
    have hmono := neg_le_neg_iff.mp (neg_mul_one_sub_pow_mono (by linarith : t ≤ 2) hr)
    have hid (m : ℕ) : lam i * (1 - t) ^ m = M * (t * (1 - t) ^ m) := by
      dsimp [t]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
    rw [hid (2 * r₂), hid (2 * r₁)]
    exact mul_le_mul_of_nonneg_left hmono hM_pos.le

private lemma neg_div_two_mul_le_eval_symConePenaltyPoly {σ J : Type*} [EuclideanJordanAlgebra J]
    [FiniteDimensional ℝ J] (G : (σ →₀ ℕ) →₀ J) {b : ℝ} {x : σ → ℝ} (hx : x ∈ boxSet σ b)
    {r : ℕ} (hr : 1 ≤ r) :
    -(symConeBoxMax G b * ‖(1 : J)‖ ^ 2 / (2 * (r : ℝ))) ≤ eval x (symConePenaltyPoly G b r) := by
  let M : ℝ := symConeBoxMax G b
  have hM_nn : 0 ≤ M := (maxAbsSpectralVal_nonneg _).trans (maxAbsSpectralVal_le_symConeBoxMax G hx)
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · dsimp [M] at hM0
    rw [eval_symConePenaltyPoly,
      jordanPolyEval_eq_zero_of_mem_boxSet_of_symConeBoxMax_eq_zero hM0.symm hx, ← hM0]
    simp only [zero_mul, zero_div, neg_zero, inner_zero_left, le_rfl]
  · obtain ⟨k, F, lam, hz⟩ := exists_jordanFrame_spectral_decomp (jordanPolyEval x G)
    rw [eval_symConePenaltyPoly, inner_jordanPow_one_sub_smul_eq F lam hz.symm M⁻¹, neg_le_neg_iff]
    calc ∑ i, lam i * (1 - M⁻¹ * lam i) ^ (2 * r) * ‖F.idem i‖ ^ 2
        ≤ ∑ i, (M / (2 * (r : ℝ))) * ‖F.idem i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (eigenvalue_penalty_term_le hM_pos
              ((abs_le_maxAbsSpectralVal_of_jordanFrame F lam hz.symm i).trans
                (maxAbsSpectralVal_le_symConeBoxMax G hx)) hr) (sq_nonneg _)
      _ = (M / (2 * (r : ℝ))) * ∑ i, ‖F.idem i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = M * ‖(1 : J)‖ ^ 2 / (2 * (r : ℝ)) := by rw [sum_norm_sq_idem F, div_mul_eq_mul_div]

private lemma exists_open_superset_symConeTruncFeasibleSet {σ J : Type*} [EuclideanJordanAlgebra J]
    [FiniteDimensional ℝ J] {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J} {b ρ : ℝ}
    (hpos : ∀ x ∈ symConeTruncFeasibleSet G b, 0 < eval x f - ρ) :
    ∃ (δ : ℝ) (U : Set (σ → ℝ)), 0 < δ ∧ IsOpen U ∧
      symConeTruncFeasibleSet G b ⊆ U ∧ ∀ x ∈ U, δ < eval x f - ρ := by
  rcases (symConeTruncFeasibleSet G b).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, ∅, zero_lt_one, isOpen_empty, hemp ▸ Subset.rfl, fun _ hx ↦ hx.elim⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_symConeTruncFeasibleSet G b).exists_isMinOn hne
      ((MvPolynomial.continuous_eval f).sub continuous_const).continuousOn
    refine ⟨(eval x₀ f - ρ) / 2, {x | (eval x₀ f - ρ) / 2 < eval x f - ρ}, half_pos (hpos x₀ hx₀),
      isOpen_lt continuous_const ((MvPolynomial.continuous_eval f).sub continuous_const),
      fun x hx ↦ ?_, fun _ hx ↦ Set.mem_ofPred_eq.mp hx⟩
    have hle : eval x₀ f - ρ ≤ eval x f - ρ := isMinOn_iff.mp hmin x hx
    exact Set.mem_ofPred_eq.mpr (by linarith [hpos x₀ hx₀])

/-- **Symmetric-Cone Penalty Positivity Theorem**: if `eval x f - ρ > 0` across
`symConeTruncFeasibleSet G b`, then there exists `rTilde ≥ 1` such that
`f - C ρ + symConePenaltyPoly G b r` is strictly positive on `boxSet σ b` for all `r ≥ rTilde`. -/
theorem exists_symConePenalty_pos {σ J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J} {b ρ : ℝ}
    (hpos : ∀ x ∈ symConeTruncFeasibleSet G b, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      ∀ r ≥ rTilde, ∀ x ∈ boxSet σ b, 0 < eval x (f - C ρ + symConePenaltyPoly G b r) := by
  classical
  suffices hsingle : ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      ∀ x ∈ boxSet σ b, 0 < eval x f - ρ + eval x (symConePenaltyPoly G b rTilde) by
    obtain ⟨rTilde, hr1, hr0⟩ := hsingle
    refine ⟨rTilde, hr1, fun r hr x hx ↦ ?_⟩
    rw [map_add, map_sub, eval_C]; linarith [hr0 x hx, eval_symConePenaltyPoly_mono G hx hr]
  obtain ⟨δ, U, hδ, hU_open, hK_sub, hU_gt⟩ := exists_open_superset_symConeTruncFeasibleSet hpos
  let M : ℝ := symConeBoxMax G b
  let K₁ : ℝ := M * ‖(1 : J)‖ ^ 2
  let r₁ : ℕ := ⌈K₁ / δ⌉₊ + 1
  have hpos_on_U : ∀ {r : ℕ}, 1 ≤ r → r₁ ≤ r → ∀ {x : σ → ℝ}, x ∈ boxSet σ b → x ∈ U →
      0 < eval x f - ρ + eval x (symConePenaltyPoly G b r) := by
    intro r hr1 hr_r1 x hx hxU
    have hpen := neg_div_two_mul_le_eval_symConePenaltyPoly G hx hr1
    have hr_gt : K₁ / δ < (r : ℝ) :=
      (by dsimp [r₁]; push_cast; linarith [Nat.le_ceil (K₁ / δ)] : K₁ / δ < (r₁ : ℝ)).trans_le
        (Nat.cast_le.mpr hr_r1)
    have hdiv_lt : K₁ / (2 * (r : ℝ)) < δ := by
      rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hδ).mp hr_gt; nlinarith
    dsimp only [K₁, M] at hdiv_lt; linarith [hU_gt x hxU]
  let D : Set (σ → ℝ) := boxSet σ b \ U
  rcases D.eq_empty_or_nonempty with hD_emp | ⟨x₁, hx₁D⟩
  · refine ⟨max 1 r₁, le_max_left _ _, fun x hx ↦ hpos_on_U (le_max_left _ _) (le_max_right _ _)
      hx ?_⟩
    by_contra hxU; exact Set.eq_empty_iff_forall_notMem.mp hD_emp x ⟨hx, hxU⟩
  · let S : Set J := (fun x ↦ jordanPolyEval x G) '' D
    have hS_compact : IsCompact S :=
      ((isCompact_boxSet σ b).diff hU_open).image (continuous_jordanPolyEval G)
    have hS_disj : ∀ z ∈ S, z ∉ symmetricCone J := by
      rintro _ ⟨x, ⟨hxB, hxU⟩, rfl⟩ hz; exact hxU (hK_sub ⟨hxB, hz⟩)
    obtain ⟨α, hα_pos, hsep⟩ :=
      exists_pos_neg_eigenvalue_of_isCompact_disjoint_symmetricCone hS_compact hS_disj
    obtain ⟨μ, hμ_pos, hnorm_idem⟩ := exists_pos_forall_norm_sq_ge_of_isIdempotentElem (J := J)
    have hM_pos : 0 < M := by
      obtain ⟨k₁, F₁, lam₁, hz₁⟩ := exists_jordanFrame_spectral_decomp (jordanPolyEval x₁ G)
      obtain ⟨i₁, hi₁⟩ := hsep (jordanPolyEval x₁ G) ⟨x₁, hx₁D, rfl⟩ k₁ F₁ lam₁ hz₁.symm
      have habs : α ≤ |lam₁ i₁| := by rw [abs_of_neg (by linarith)]; linarith
      exact hα_pos.trans_le <| habs.trans <|
        (abs_le_maxAbsSpectralVal_of_jordanFrame F₁ lam₁ hz₁.symm i₁).trans
          (maxAbsSpectralVal_le_symConeBoxMax G hx₁D.1)
    let Mf : ℝ := polyBoxMax (f - C ρ) b
    let slope : ℝ := 2 * α ^ 2 * μ / M
    have hslope_pos : 0 < slope := by dsimp [slope]; positivity
    let r₂ : ℕ := ⌈(Mf + K₁) / slope⌉₊ + 1
    let rTilde : ℕ := max 1 (max r₁ r₂)
    have hr1 : 1 ≤ rTilde := le_max_left _ _
    refine ⟨rTilde, hr1, fun x hx ↦ ?_⟩
    by_cases hxU : x ∈ U
    · exact hpos_on_U hr1 ((le_max_left r₁ r₂).trans (le_max_right _ _)) hx hxU
    · obtain ⟨k, F, lam, hz⟩ := exists_jordanFrame_spectral_decomp (jordanPolyEval x G)
      obtain ⟨i₀, hi₀⟩ := hsep (jordanPolyEval x G) ⟨x, ⟨hx, hxU⟩, rfl⟩ k F lam hz.symm
      have hμ_i₀ : μ ≤ ‖F.idem i₀‖ ^ 2 :=
        hnorm_idem (F.idem i₀) (F.idem_isIdempotent i₀) (F.idem_ne_zero i₀)
      have hbase_ge : 1 + α / M ≤ 1 - M⁻¹ * lam i₀ := by
        rw [div_eq_inv_mul]
        linarith [mul_le_mul_of_nonneg_left (by linarith : α ≤ -lam i₀) (inv_nonneg.mpr hM_pos.le)]
      have hpow_ge : 1 + (2 * (rTilde : ℝ)) * (α / M) ≤ (1 - M⁻¹ * lam i₀) ^ (2 * rTilde) := by
        have hαM_nn : 0 ≤ α / M := div_nonneg hα_pos.le hM_pos.le
        have hbern := one_add_mul_le_pow ((by norm_num : (-2 : ℝ) ≤ 0).trans hαM_nn) (2 * rTilde)
        rw [Nat.cast_mul, Nat.cast_ofNat] at hbern
        exact hbern.trans (pow_le_pow_left₀ (add_nonneg zero_le_one hαM_nn) hbase_ge _)
      have hmain_term : lam i₀ * (1 - M⁻¹ * lam i₀) ^ (2 * rTilde) * ‖F.idem i₀‖ ^ 2 ≤
          -(α * μ + slope * (rTilde : ℝ)) := by
        have hpow_nn : 0 ≤ (1 - M⁻¹ * lam i₀) ^ (2 * rTilde) :=
          (by positivity : 0 ≤ 1 + (2 * (rTilde : ℝ)) * (α / M)).trans hpow_ge
        have hprod1 := mul_le_mul (by linarith : α ≤ -lam i₀) hpow_ge (by positivity) (by linarith)
        have hprod2 := mul_le_mul hprod1 hμ_i₀ hμ_pos.le (mul_nonneg (by linarith) hpow_nn)
        have heq : α * (1 + (2 * (rTilde : ℝ)) * (α / M)) * μ = α * μ + slope * (rTilde : ℝ) := by
          dsimp [slope]; ring
        have hneg_eq : (-lam i₀) * (1 - M⁻¹ * lam i₀) ^ (2 * rTilde) * ‖F.idem i₀‖ ^ 2 =
            -(lam i₀ * (1 - M⁻¹ * lam i₀) ^ (2 * rTilde) * ‖F.idem i₀‖ ^ 2) := by ring
        linarith
      have herase_le : ∑ i ∈ Finset.univ.erase i₀,
          lam i * (1 - M⁻¹ * lam i) ^ (2 * rTilde) * ‖F.idem i‖ ^ 2 ≤ K₁ := by
        calc ∑ i ∈ Finset.univ.erase i₀, lam i * (1 - M⁻¹ * lam i) ^ (2 * rTilde) * ‖F.idem i‖ ^ 2
            ≤ ∑ i ∈ Finset.univ.erase i₀, M * ‖F.idem i‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                ((eigenvalue_penalty_term_le hM_pos
                  ((abs_le_maxAbsSpectralVal_of_jordanFrame F lam hz.symm i).trans
                    (maxAbsSpectralVal_le_symConeBoxMax G hx)) hr1).trans
                  (div_le_self hM_pos.le (by exact_mod_cast (show 1 ≤ 2 * rTilde by omega))))
                (sq_nonneg _)
          _ ≤ ∑ i : Fin k, M * ‖F.idem i‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i₀ Finset.univ)
                fun _ _ _ ↦ mul_nonneg hM_pos.le (sq_nonneg _)
          _ = K₁ := by rw [← Finset.mul_sum, sum_norm_sq_idem F]
      have hpen_ge : α * μ + slope * (rTilde : ℝ) - K₁ ≤
          eval x (symConePenaltyPoly G b rTilde) := by
        rw [eval_symConePenaltyPoly, inner_jordanPow_one_sub_smul_eq F lam hz.symm M⁻¹,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        linarith
      have hf_ge : -Mf ≤ eval x f - ρ := by
        have habs := abs_eval_le_polyBoxMax (f - C ρ) hx
        rw [map_sub, eval_C] at habs; exact (abs_le.mp habs).1
      have hr_slope : Mf + K₁ < slope * (rTilde : ℝ) := by
        have h1 : (Mf + K₁) / slope < (r₂ : ℝ) := by
          dsimp [r₂]; push_cast; linarith [Nat.le_ceil ((Mf + K₁) / slope)]
        have h2 : (r₂ : ℝ) ≤ (rTilde : ℝ) :=
          Nat.cast_le.mpr ((le_max_right r₁ r₂).trans (le_max_right _ _))
        have := (div_lt_iff₀ hslope_pos).mp (h1.trans_le h2)
        linarith
      linarith [mul_pos hα_pos hμ_pos]

/-- **Symmetric-Cone Perturbed Sum-of-Squares Theorem** (Theorem 9, `newSec4.tex:227-233`): if `0 <
b` and `eval x f - ρ > 0` across `symConeTruncFeasibleSet G b`, then there exists `rTilde ≥ 1` such
that `f - C ρ + symConePenaltyPoly G b r` is strictly positive on `boxSet σ b` for all `r ≥ rTilde`,
and moreover for every `ε > 0` there exists `rHat ≥ 1` such that `f - C ρ + ε • thetaBoxPoly σ r b +
symConePenaltyPoly G b rTilde` is a sum of squares for all `r ≥ rHat`. -/
theorem symCone_perturbed_sos {σ J : Type*} [Fintype σ] [EuclideanJordanAlgebra J]
    [FiniteDimensional ℝ J] {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J} {b : ℝ} (hb : 0 < b) {ρ : ℝ}
    (hpos : ∀ x ∈ symConeTruncFeasibleSet G b, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x ∈ boxSet σ b, 0 < eval x (f - C ρ + symConePenaltyPoly G b r)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ rHat : ℕ, 1 ≤ rHat ∧
        ∀ r ≥ rHat,
          IsSumSq (f - C ρ + ε • thetaBoxPoly σ r b + symConePenaltyPoly G b rTilde) := by
  obtain ⟨rTilde, hr1, hrpos⟩ := exists_symConePenalty_pos hpos
  refine ⟨rTilde, hr1, hrpos, fun ε hε ↦ ?_⟩
  let g : MvPolynomial σ ℝ := f - C ρ + symConePenaltyPoly G b rTilde
  have hg_nn : ∀ x : σ → ℝ, (∀ i, x i ∈ Set.Icc (-b) b) → 0 ≤ eval x g := fun x hx ↦
    (hrpos rTilde le_rfl x (mem_boxSet_iff.mpr hx)).le
  obtain ⟨rHat, hrHat1, hsos⟩ := exists_isSumSq_add_smul_thetaBoxPoly g hb hg_nn hε
  refine ⟨rHat, hrHat1, fun r hr ↦ ?_⟩
  have hrew : g + ε • thetaBoxPoly σ r b =
      f - C ρ + ε • thetaBoxPoly σ r b + symConePenaltyPoly G b rTilde := by
    dsimp [g]; abel
  exact hrew ▸ hsos r hr

/-- Specialization of Theorem 9 (`newSec4.tex:227-233`) to a symmetric-cone
POP possessing a global minimizer `xStar` and any strict lower bound `ρ < symConeOptVal f G` on
`boxSet σ (boxBound xStar)`. -/
theorem symCone_perturbed_sos_of_isSymConePOPMinimizer {σ J : Type*} [Fintype σ]
    [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] {f : MvPolynomial σ ℝ} {G : (σ →₀ ℕ) →₀ J}
    {xStar : σ → ℝ} (hxStar : IsSymConePOPMinimizer f G xStar) {ρ : ℝ}
    (hρ : ρ < symConeOptVal f G) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x ∈ boxSet σ (boxBound xStar),
        0 < eval x (f - C ρ + symConePenaltyPoly G (boxBound xStar) r)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ rHat : ℕ, 1 ≤ rHat ∧
        ∀ r ≥ rHat,
          IsSumSq (f - C ρ + ε • thetaBoxPoly σ r (boxBound xStar) +
            symConePenaltyPoly G (boxBound xStar) rTilde) :=
  symCone_perturbed_sos (boxBound_pos xStar) fun _ hx ↦
    hxStar.sub_pos_of_lt hρ (mem_symConeTruncFeasibleSet_iff.mp hx).2

end SymConePerturbedSOS

/-! ### 4. Truncated-supremum counterexample and symmetric-matrix LMI witness -/

section CounterexampleAndWitness

/-- Supremum of `maxAbsSpectralVal (jordanPolyEval x G)` restricted to the truncated feasible set
`symConeTruncFeasibleSet G b` rather than the full hypercube `boxSet σ b`. -/
@[expose]
noncomputable def symConeTruncMax {σ J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    (G : (σ →₀ ℕ) →₀ J) (b : ℝ) : ℝ :=
  sSup ((fun x ↦ maxAbsSpectralVal (jordanPolyEval x G)) '' symConeTruncFeasibleSet G b)

theorem symConeTruncMax_def {σ J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    (G : (σ →₀ ℕ) →₀ J) (b : ℝ) :
    symConeTruncMax G b =
      sSup ((fun x ↦ maxAbsSpectralVal (jordanPolyEval x G)) '' symConeTruncFeasibleSet G b) := rfl

private lemma maxAbsSpectralVal_diagJordan_two (z : DiagJordan 2) :
    maxAbsSpectralVal z = max |z.toLp.ofLp 0| (max |z.toLp.ofLp 1| 0) := by
  rw [DiagJordan.maxAbsSpectralVal_eq, Fin.univ_succ, Finset.fold_cons, Finset.fold_map,
    Fin.univ_succ, Finset.fold_cons, Finset.fold_map, Finset.univ_eq_empty, Finset.fold_empty]
  rfl

/-- Counterexample showing that normalizing `symConePenaltyPolyWith` by `symConeTruncMax` (over the
truncated feasible set `symConeTruncFeasibleSet G b`) instead of `symConeBoxMax` (over `boxSet σ b`,
cf. Eq. (24), `newSec4.tex:213-222`) fails to achieve box positivity and
refutes Theorem 9 (`newSec4.tex:227-233`): on `J = DiagJordan 2`,
`f = X 0 ^ 2`, and `G(x) = (4 x_0 + 1, -2 x_0)` with global minimizer `xStar = 0` (`boxBound 0 = 1`)
and `ρ = -1`, `symConeTruncMax G 1 = 1 > 0` while
`f - C (-1) + symConePenaltyPolyWith G (symConeTruncMax G 1) r` is strictly negative at
`x = 1 ∈ boxSet (Fin 1) 1` for every `r ≥ 1`. -/
theorem not_symCone_perturbed_sos_truncMax :
    let f : MvPolynomial (Fin 1) ℝ := X 0 ^ 2
    let G : (Fin 1 →₀ ℕ) →₀ DiagJordan 2 := diagJordanPoly ![4 * X 0 + 1, -2 * X 0]
    IsSymConePOPMinimizer f G 0 ∧
      symConeOptVal f G = 0 ∧
      boxBound (0 : Fin 1 → ℝ) = 1 ∧
      (∀ x ∈ symConeTruncFeasibleSet G 1, 0 < eval x f - (-1)) ∧
      symConeTruncMax G 1 = 1 ∧
      (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ boxSet (Fin 1) 1 ∧
      ∀ r ≥ 1,
        eval (fun _ ↦ (1 : ℝ))
          (f - C (-1) + symConePenaltyPolyWith G (symConeTruncMax G 1) r) < 0 := by
  intro f G
  have hfeas0 : (0 : Fin 1 → ℝ) ∈ symConeFeasibleSet G := by
    rw [symConeFeasibleSet_diagJordanPoly, mem_feasibleSet_iff]
    intro j; fin_cases j <;> simp
  have hmin : IsSymConePOPMinimizer f G 0 := ⟨hfeas0, fun _ _ ↦ by simp [f, sq_nonneg]⟩
  have hopt : symConeOptVal f G = 0 := by simp [hmin.symConeOptVal_eq, f]
  have hbox : boxBound (0 : Fin 1 → ℝ) = 1 := le_antisymm
    (by rw [boxBound_def, Finset.fold_max_le]; exact ⟨le_rfl, fun _ _ ↦ by simp⟩)
    (one_le_boxBound 0)
  have hpos : ∀ x ∈ symConeTruncFeasibleSet G 1, 0 < eval x f - (-1) := fun _ hx ↦
    hmin.sub_pos_of_lt (by linarith) hx.2
  have hmax0 : maxAbsSpectralVal (jordanPolyEval (0 : Fin 1 → ℝ) G) = 1 := by
    rw [maxAbsSpectralVal_diagJordan_two]
    simp only [G, jordanPolyEval_diagJordanPoly_apply]; norm_num
  have htruncMax : symConeTruncMax G 1 = 1 := by
    rw [symConeTruncMax_def]
    refine IsGreatest.csSup_eq ⟨⟨0, ⟨zero_mem_boxSet (Fin 1) zero_le_one, hfeas0⟩, hmax0⟩, ?_⟩
    rintro _ ⟨x, ⟨_, hxF⟩, rfl⟩
    rw [symConeFeasibleSet_diagJordanPoly, mem_feasibleSet_iff] at hxF
    have hx0 := hxF 0; have hx1 := hxF 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul,
      map_neg, map_ofNat, map_one, eval_X] at hx0 hx1
    dsimp only
    rw [maxAbsSpectralVal_diagJordan_two]
    simp only [G, jordanPolyEval_diagJordanPoly_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_add, map_mul, map_neg, map_ofNat, map_one, eval_X, max_le_iff,
      zero_le_one, and_true, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hx1_box : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ boxSet (Fin 1) 1 :=
    mem_boxSet_iff_abs_le.mpr fun _ ↦ by norm_num
  refine ⟨hmin, hopt, hbox, hpos, htruncMax, hx1_box, fun r hr ↦ ?_⟩
  rw [htruncMax, map_add, map_sub, eval_C, eval_symConePenaltyPolyWith]
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hz₁ : jordanPolyEval x₁ G =
      ∑ i : Fin 2, (![(5 : ℝ), -2] i) • (DiagJordan.stdFrame 2).idem i :=
    DiagJordan.ext (by
      ext k
      change (jordanPolyEval x₁ G).toLp.ofLp k =
        (∑ i : Fin 2, (![(5 : ℝ), -2] i) • DiagJordan.basisIdem i).toLp.ofLp k
      rw [diagJordan_finset_sum_apply, Fin.sum_univ_two]
      fin_cases k <;>
        (simp only [x₁, G, jordanPolyEval_diagJordanPoly_apply, DiagJordan.smul_toLp,
           PiLp.smul_apply, DiagJordan.basisIdem_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val_fin_one]
         norm_num))
  rw [inner_jordanPow_one_sub_smul_eq (DiagJordan.stdFrame 2) ![(5 : ℝ), -2] hz₁ 1⁻¹,
    Fin.sum_univ_two]
  have hnorm0 : ‖(DiagJordan.stdFrame 2).idem 0‖ = 1 :=
    norm_eq_one_of_isPrimitiveIdempotent ((DiagJordan.stdFrame 2).isPrimitive 0)
  have hnorm1 : ‖(DiagJordan.stdFrame 2).idem 1‖ = 1 :=
    norm_eq_one_of_isPrimitiveIdempotent ((DiagJordan.stdFrame 2).isPrimitive 1)
  rw [hnorm0, hnorm1]
  simp only [f, map_pow, eval_X, one_pow, sub_neg_eq_add, inv_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h16 : (1 - (5 : ℝ)) ^ (2 * r) = (16 : ℝ) ^ r := by rw [pow_mul]; norm_num
  have h9 : (1 + (2 : ℝ)) ^ (2 * r) = (9 : ℝ) ^ r := by rw [pow_mul]; norm_num
  rw [h16, h9]
  have h9_le_16 : (9 : ℝ) ^ r ≤ (16 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
  have h16_ge : (16 : ℝ) ≤ (16 : ℝ) ^ r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hr
  linarith

/-- Concrete non-degenerate `2 × 2` symmetric-matrix LMI witness instantiating
`symCone_perturbed_sos_of_isSymConePOPMinimizer` on `SymmMatrix (Fin 2)` with the off-diagonal
linear matrix inequality `[[x_0, -1], [-1, x_0]] ≽ 0` and linear objective `f(x) = x_0`. -/
theorem exists_symCone_perturbed_sos_symmMatrix_witness :
    ∃ (f : MvPolynomial (Fin 1) ℝ) (G : (Fin 1 →₀ ℕ) →₀ SymmMatrix (Fin 2)) (xStar : Fin 1 → ℝ),
      (0 : Fin 1 → ℝ) ∉ symConeFeasibleSet G ∧
      IsSymConePOPMinimizer f G xStar ∧
      symConeOptVal f G = 1 ∧
      ∃ rTilde : ℕ, 1 ≤ rTilde ∧
        (∀ r ≥ rTilde, ∀ x ∈ boxSet (Fin 1) (boxBound xStar),
          0 < eval x (f - C 0 + symConePenaltyPoly G (boxBound xStar) r)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ rHat : ℕ, 1 ≤ rHat ∧
          ∀ r ≥ rHat,
            IsSumSq (f - C 0 + ε • thetaBoxPoly (Fin 1) r (boxBound xStar) +
              symConePenaltyPoly G (boxBound xStar) rTilde) := by
  let offDiag : SymmMatrix (Fin 2) :=
    ⟨Matrix.of fun i j ↦ if i = j then 0 else 1,
     Matrix.IsSymm.ext fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> simp_all [eq_comm]⟩
  let f : MvPolynomial (Fin 1) ℝ := X 0
  let G : (Fin 1 →₀ ℕ) →₀ SymmMatrix (Fin 2) :=
    Finsupp.single (Finsupp.single 0 1) (1 : SymmMatrix (Fin 2)) - jordanPolyConst offDiag
  let xStar : Fin 1 → ℝ := fun _ ↦ 1
  have heval : ∀ x : Fin 1 → ℝ,
      jordanPolyEval x G = x 0 • (1 : SymmMatrix (Fin 2)) - offDiag := fun x ↦ by
    rw [jordanPolyEval_sub, jordanPolyEval_single, eval_monomial_single_one, jordanPolyEval_const]
  have h0_not_feas : (0 : Fin 1 → ℝ) ∉ symConeFeasibleSet G := by
    rw [mem_symConeFeasibleSet_iff, heval, SymmMatrix.mem_symmetricCone_iff]
    intro hpsd
    have hquad := hpsd.dotProduct_mulVec_nonneg ![1, 1]
    simp only [Pi.zero_apply, zero_smul, zero_sub, SymmMatrix.neg_val, star_trivial,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct, offDiag, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hquad
    norm_num at hquad
  have hxStar_feas : xStar ∈ symConeFeasibleSet G := by
    rw [mem_symConeFeasibleSet_iff, heval, SymmMatrix.mem_symmetricCone_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; exact (xStar 0 • 1 - offDiag).isSymm
    · change 0 ≤ star v ⬝ᵥ ((xStar 0 • (1 : SymmMatrix (Fin 2)) - offDiag).val *ᵥ v)
      have hexp : star v ⬝ᵥ ((xStar 0 • (1 : SymmMatrix (Fin 2)) - offDiag).val *ᵥ v) =
          (v 0 - v 1) ^ 2 := by
        simp only [xStar, one_smul, SymmMatrix.sub_val, SymmMatrix.one_val, star_trivial,
          Fin.sum_univ_two, Matrix.mulVec, dotProduct, offDiag]
        norm_num
        ring
      rw [hexp]; exact sq_nonneg _
  have hmin : IsSymConePOPMinimizer f G xStar := by
    refine ⟨hxStar_feas, fun x hx ↦ ?_⟩
    rw [mem_symConeFeasibleSet_iff, heval, SymmMatrix.mem_symmetricCone_iff] at hx
    have hquad := hx.dotProduct_mulVec_nonneg ![1, 1]
    have hexp :
        star (![(1 : ℝ), 1]) ⬝ᵥ ((x 0 • (1 : SymmMatrix (Fin 2)) - offDiag).val *ᵥ ![1, 1]) =
          2 * (x 0 - 1) := by
      simp only [SymmMatrix.sub_val, SymmMatrix.smul_val, SymmMatrix.one_val, star_trivial,
        Fin.sum_univ_two, Matrix.mulVec, dotProduct, offDiag, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
      ring
    rw [hexp] at hquad
    simp only [f, xStar, eval_X]
    linarith
  have hopt : symConeOptVal f G = 1 := by simp [hmin.symConeOptVal_eq, f, xStar]
  exact ⟨f, G, xStar, h0_not_feas, hmin, hopt,
    symCone_perturbed_sos_of_isSymConePOPMinimizer hmin (by rw [hopt]; norm_num)⟩

end CounterexampleAndWitness

end Papers.arxiv_1304_0065
