module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. C. Mota, "Communication-Efficient
   Algorithms For Distributed Optimization", arXiv:1312.0263 (v1), https://arxiv.org/abs/1312.0263.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.LinearProgramming.ExactRegularization
public import Papers.arxiv_1312_0263.Conjugates

/-!
# Row-Partition, Exact Regularization, and Column-Partition Sparse Duality (`arXiv:1312.0263v1`)

Formalization of distributed compressed sensing reformulations from Chapter 3 (§3.2) of
João F. C. Mota, *Communication-Efficient Algorithms For Distributed Optimization*
(`arXiv:1312.0263v1`), covering row-partition decompositions, exact Tikhonov regularization of
Basis Pursuit, conic epigraph reductions, and column-partition Lagrangian duals for Basis Pursuit
(BP), Basis Pursuit Denoising (BPDN), Reversed Lasso, and Lasso, proved under standard Lean axioms.

## Main declarations

- **Row-partition decompositions**: `rowBlockMatrix`,
  `rowBlockVec`, `rowPartition_bp_equiv`,
  `rowPartition_bpdn_equiv`,
  `rowPartition_lasso_equiv`.
- **Exact regularization of Basis Pursuit**: `bpEpigraph_inf_identity`,
  `basisPursuit_exactRegularization`.
- **Column-partition BP dual**: `bpPrimalRecovery`,
  `bpDualMaxObj`, `bpDualNodeObj`,
  `bpDualMaxObj_eq_neg_sum`,
  `bpDualMaxObj_eq_coe`, `bp_weak_duality`,
  `bpPrimalRecovery_isUniqueMin_and_strongDuality`.
- **Column-partition BPDN epigraph reduction and dual**:
  `bpdn_epigraph_reduction`,
  `iInf_half_add_div_four_norm_sq_add_inner`,
  `bpdnDualMaxObj`, `bpdnDualNodeObj`,
  `bpdnDualMaxObj_eq_neg_sum`,
  `bpdn_weak_duality`,
  `bpdn_dual_sign_counterexample`.
- **Column-partition Reversed Lasso epigraph reduction and dual**:
  `reversedLasso_epigraph_reduction`,
  `ballQuadDualVal`, `ballQuadMinVec`,
  `isUniqueMinOn_closedBall_quadLinear_of_le`,
  `isUniqueMinOn_closedBall_quadLinear_of_ge`,
  `isLeast_closedBall_quadLinear`,
  `iInf_closedBall_quadLinear`,
  `reversedLassoDualMaxObj`,
  `reversedLassoDualNodeObj`,
  `reversedLassoDualMaxObj_eq_neg_sum`,
  `reversedLasso_weak_duality`,
  `reversedLasso_inner_inf_counterexample`.
- **Column-partition Lasso epigraph reduction and dual**:
  `iInf_quad_add_self_of_le`,
  `lasso_epigraph_reduction`,
  `lassoDualMaxObj`, `lassoDualNodeObj`,
  `lassoDualMaxObj_eq_neg_sum`,
  `lasso_weak_duality`.

## Source correspondence

- `02-MainMatter/globalClass.tex`
  (`\label{Ch:GlobalVariable}`, `\label{SubSec:GC:SparseSolutions}`):
  - Row partition: `\label{Eq:GlobalRecastBP}`, `\label{Eq:GlobalRecastBPDN}`,
    `\label{Eq:GlobalRecastLasso}`.
  - Exact BP regularization: `\label{Eq:RegularizedBP}`, `\label{Eq:ProofExactRegularizationBP}`,
    `\label{Eq:ProofRegularizationBPIdentity}`, Theorem 3.5 (lines 171–229).
  - Column-partition BP: `\label{Eq:BPDual1}`–`\label{Eq:BPDual4}`, `\label{Eq:BPSoftSolution}`.
  - Column-partition BPDN: `\label{Eq:RegularizationBPDN1}`–`\label{Eq:RegularizationBPDN3}`,
    `\label{Eq:ManipulationBPDN1}`–`\label{Eq:ManipulationBPDN4}`.
  - Column-partition Reversed Lasso: `\label{Eq:RegularizarionReversedLasso1}`–
    `\label{Eq:RegularizarionReversedLasso3}`, `\label{Eq:ReversedLassoDualization1}`–
    `\label{Eq:ReversedLassoDualization4}`.
  - Column-partition Lasso: `\label{Eq:RegularizationLasso1}`–`\label{Eq:RegularizationLasso4}`,
    `\label{Eq:DualizationLasso1}`–`\label{Eq:DualizationLasso4}` (lines 474–578).

## Formalization notes

Two statement discrepancies in `02-MainMatter/globalClass.tex` (`arXiv:1312.0263v1`) are
identified and repaired:

1. **BPDN dual linear-term sign (Eqs. (3.28)–(3.29), lines 336–344)**: Negating `bᵀ λ + ...` in
   Eq. (3.27) gives `-bᵀ λ` (and `-(1/P) bᵀ λ` per node) in the dual minimization problem, whereas
   Eqs. (3.28)–(3.29) write `+bᵀ λ` and `+(1/P) bᵀ λ`. Repaired in `bpdnDualMaxObj_eq_neg_sum`;
   multi-node ($P = 2 \ge 2$), underdetermined ($m = 1 < 2 = n$), full-row-rank counterexample with
   `β = 1 > 0` and `δ = 2 > 0` in `bpdn_dual_sign_counterexample`.
2. **Reversed-lasso ball-constrained quadratic infimum (Eq. (3.36), line 446)**: The infimum
   `inf_{‖y‖ ≤ σ} (λᵀ y + (δ/4) ‖y‖²)` in Eq. (3.35) is stated on line 446 to equal
   `(δ/2) σ² - σ ‖λ‖` and dropped to `-σ ‖λ‖` in Eq. (3.36). Its true value is `-(1/δ) ‖λ‖²` for
   `‖λ‖ ≤ (δ/2) σ` (interior minimizer `-(2/δ) λ`) and `(δ/4) σ² - σ ‖λ‖` for `‖λ‖ ≥ (δ/2) σ`
   (boundary minimizer `-(σ / ‖λ‖) λ`). Repaired in `isLeast_closedBall_quadLinear` and
   `reversedLassoDualMaxObj_eq_neg_sum`; counterexample with `σ = 1 > 0` and `δ = 4 > 0` in
   `reversedLasso_inner_inf_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_1312_0263

open Filter Set Topology
open scoped BigOperators NNReal InnerProductSpace Matrix

/-! ### Private Helpers -/

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma sum_ne_bot_of_forall {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma iInf_coe_eq_coe_of_isMin {α : Type*} {f : α → ℝ} {x₀ : α}
    (hmin : ∀ x, f x₀ ≤ f x) : (⨅ x : α, (f x : EReal)) = (f x₀ : EReal) :=
  le_antisymm (iInf_le (fun x ↦ (f x : EReal)) x₀)
    (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hmin x))

private lemma inner_toLp_ofLp {m : Type*} [Fintype m] (v : m → ℝ) (x : EuclideanSpace ℝ m) :
    ⟪WithLp.toLp 2 v, x⟫_ℝ = v ⬝ᵥ x.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, RCLike.conj_to_real, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x.ofLp i) (v i)

private lemma sum_coe_add_erealIndicator_eq_top {P E : Type*} [Fintype P]
    (g : P → ℝ) (S : P → Set E) (x : E) {p₀ : P} (hp₀ : x ∉ S p₀) :
    (∑ p : P, ((g p : EReal) + TauCeti.erealIndicator (S p) x)) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase (Finset.univ : Finset P)
    (fun p ↦ (g p : EReal) + TauCeti.erealIndicator (S p) x) (Finset.mem_univ p₀),
    TauCeti.erealIndicator_of_notMem hp₀, EReal.coe_add_top, EReal.top_add_of_ne_bot]
  exact sum_ne_bot_of_forall _ _ fun p _ ↦
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩

/-! ### 1. Row-Partition Equivalences (Chapter 3 §3.2) -/

section RowPartition

section Defs
variable {P : Type*} {m_p : P → Type*} {n : Type*}

/-- Block-row stacked matrix formed from row blocks `A_p p : Matrix (m_p p) n ℝ`. -/
def rowBlockMatrix (A_p : ∀ p : P, Matrix (m_p p) n ℝ) : Matrix (Σ p : P, m_p p) n ℝ :=
  Matrix.of fun q j ↦ A_p q.1 q.2 j

/-- Definitional formula for `rowBlockMatrix`. -/
lemma rowBlockMatrix_def (A_p : ∀ p : P, Matrix (m_p p) n ℝ) :
    rowBlockMatrix A_p = Matrix.of fun q j ↦ A_p q.1 q.2 j := rfl

@[simp, grind =]
lemma rowBlockMatrix_apply (A_p : ∀ p : P, Matrix (m_p p) n ℝ) (q : Σ p : P, m_p p) (j : n) :
    rowBlockMatrix A_p q j = A_p q.1 q.2 j := rfl

/-- Block-row stacked right-hand-side vector formed from `b_p p : m_p p → ℝ`. -/
def rowBlockVec (b_p : ∀ p : P, m_p p → ℝ) : (Σ p : P, m_p p) → ℝ := fun q ↦ b_p q.1 q.2

/-- Definitional formula for `rowBlockVec`. -/
lemma rowBlockVec_def (b_p : ∀ p : P, m_p p → ℝ) :
    rowBlockVec b_p = fun q ↦ b_p q.1 q.2 := rfl

@[simp, grind =]
lemma rowBlockVec_apply (b_p : ∀ p : P, m_p p → ℝ) (q : Σ p : P, m_p p) :
    rowBlockVec b_p q = b_p q.1 q.2 := rfl

private lemma rowBlockMatrix_mulVec_eq_iff [Fintype n]
    (A_p : ∀ p : P, Matrix (m_p p) n ℝ) (b_p : ∀ p : P, m_p p → ℝ) (v : n → ℝ) :
    rowBlockMatrix A_p *ᵥ v = rowBlockVec b_p ↔ ∀ p : P, A_p p *ᵥ v = b_p p :=
  ⟨fun h p ↦ funext fun i ↦ congrFun h ⟨p, i⟩, fun h ↦ funext fun ⟨p, i⟩ ↦ congrFun (h p) i⟩
end Defs

variable {P : Type*} [Fintype P] {m_p : P → Type*} {n : Type*} [Fintype n]

/-- Row-partition equivalence for Basis Pursuit (BP) in `EReal` over nonempty `P`. -/
theorem rowPartition_bp_equiv [Nonempty P]
    (A_p : ∀ p : P, Matrix (m_p p) n ℝ) (b_p : ∀ p : P, m_p p → ℝ) (x : EuclideanSpace ℝ n) :
    ∑ p : P, ((((1 / (Fintype.card P : ℝ)) * ∑ j, |x.ofLp j| : ℝ) : EReal) +
        TauCeti.erealIndicator {y : EuclideanSpace ℝ n | A_p p *ᵥ y.ofLp = b_p p} x) =
      ((∑ j, |x.ofLp j| : ℝ) : EReal) +
        TauCeti.erealIndicator
          {y : EuclideanSpace ℝ n | rowBlockMatrix A_p *ᵥ y.ofLp = rowBlockVec b_p} x := by
  have hcard : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hx : rowBlockMatrix A_p *ᵥ x.ofLp = rowBlockVec b_p
  · have hxp := (rowBlockMatrix_mulVec_eq_iff A_p b_p x.ofLp).mp hx
    have hLHS : ∑ p : P, ((((1 / (Fintype.card P : ℝ)) * ∑ j, |x.ofLp j| : ℝ) : EReal) +
          TauCeti.erealIndicator {y : EuclideanSpace ℝ n | A_p p *ᵥ y.ofLp = b_p p} x) =
        ∑ _p : P, (((1 / (Fintype.card P : ℝ)) * ∑ j, |x.ofLp j| : ℝ) : EReal) :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [TauCeti.erealIndicator_of_mem (by simpa using hxp p), add_zero]
    rw [hLHS, TauCeti.erealIndicator_of_mem (by simpa using hx), add_zero, coe_finset_sum_ereal,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1; field_simp [hcard]
  · obtain ⟨p₀, hp₀⟩ : ∃ p₀ : P, A_p p₀ *ᵥ x.ofLp ≠ b_p p₀ := by
      by_contra hall; push Not at hall
      exact hx ((rowBlockMatrix_mulVec_eq_iff A_p b_p x.ofLp).mpr hall)
    rw [TauCeti.erealIndicator_of_notMem (by simpa using hx), EReal.coe_add_top]
    exact sum_coe_add_erealIndicator_eq_top
      (fun _ ↦ (1 / (Fintype.card P : ℝ)) * ∑ j, |x.ofLp j|)
      (fun p ↦ {y : EuclideanSpace ℝ n | A_p p *ᵥ y.ofLp = b_p p}) x (p₀ := p₀)
      (by simpa using hp₀)

variable [∀ p, Fintype (m_p p)]

/-- Row-partition equivalence for Basis Pursuit Denoising (BPDN) over nonempty `P`. -/
theorem rowPartition_bpdn_equiv [Nonempty P]
    (A_p : ∀ p : P, Matrix (m_p p) n ℝ) (b_p : ∀ p : P, m_p p → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ n) :
    ∑ p : P, ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (A_p p *ᵥ x.ofLp - b_p p)‖ ^ 2 +
        (β / (Fintype.card P : ℝ)) * ∑ j, |x.ofLp j|) =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (rowBlockMatrix A_p *ᵥ x.ofLp - rowBlockVec b_p)‖ ^ 2 +
        β * ∑ j, |x.ofLp j| := by
  have hcard : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
  have hquad : (∑ p : P, ‖WithLp.toLp 2 (A_p p *ᵥ x.ofLp - b_p p)‖ ^ 2) =
      ∑ p : P, ∑ i : m_p p,
        (WithLp.toLp 2 (rowBlockMatrix A_p *ᵥ x.ofLp - rowBlockVec b_p) ⟨p, i⟩) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hquad, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]

/-- Row-partition equivalence for Lasso in `EReal` over nonempty `P`. -/
theorem rowPartition_lasso_equiv [Nonempty P]
    (A_p : ∀ p : P, Matrix (m_p p) n ℝ) (b_p : ∀ p : P, m_p p → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ n) :
    ∑ p : P, ((((1 / 2 : ℝ) * ‖WithLp.toLp 2 (A_p p *ᵥ x.ofLp - b_p p)‖ ^ 2 : ℝ) : EReal) +
        TauCeti.erealIndicator {y : EuclideanSpace ℝ n | ∑ j, |y.ofLp j| ≤ γ} x) =
      (((1 / 2 : ℝ) * ‖WithLp.toLp 2 (rowBlockMatrix A_p *ᵥ x.ofLp - rowBlockVec b_p)‖ ^ 2 : ℝ) :
          EReal) +
        TauCeti.erealIndicator {y : EuclideanSpace ℝ n | ∑ j, |y.ofLp j| ≤ γ} x := by
  by_cases hx : ∑ j, |x.ofLp j| ≤ γ
  · have hLHS : (∑ p : P, ((((1 / 2 : ℝ) * ‖WithLp.toLp 2 (A_p p *ᵥ x.ofLp - b_p p)‖ ^ 2 : ℝ) :
            EReal) + TauCeti.erealIndicator {y : EuclideanSpace ℝ n | ∑ j, |y.ofLp j| ≤ γ} x)) =
        ∑ p : P, (((1 / 2 : ℝ) * ‖WithLp.toLp 2 (A_p p *ᵥ x.ofLp - b_p p)‖ ^ 2 : ℝ) : EReal) :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [TauCeti.erealIndicator_of_mem (by simpa using hx), add_zero]
    rw [hLHS, TauCeti.erealIndicator_of_mem (by simpa using hx), add_zero, coe_finset_sum_ereal,
      EReal.coe_eq_coe_iff, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  · obtain ⟨p₀⟩ := ‹Nonempty P›
    have hx_not : x ∉ {y : EuclideanSpace ℝ n | ∑ j, |y.ofLp j| ≤ γ} := by simpa using hx
    conv_rhs => rw [TauCeti.erealIndicator_of_notMem hx_not, EReal.coe_add_top]
    exact sum_coe_add_erealIndicator_eq_top
      (fun p ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A_p p *ᵥ x.ofLp - b_p p)‖ ^ 2)
      (fun _ ↦ {y : EuclideanSpace ℝ n | ∑ j, |y.ofLp j| ≤ γ}) x (p₀ := p₀) hx_not

end RowPartition

/-! ### 2. Exact Tikhonov Regularization of Basis Pursuit (Chapter 3 §3.2) -/

section ExactBPRegularization

/-- Epigraph infimum identity for regularized Basis Pursuit (`0 ≤ δ`):
`⨅ t ∈ {t | ∀ i, -t i ≤ x i ∧ x i ≤ t i}, (∑ i, t i + (δ / 4) ‖t‖₂²) = ‖x‖₁ + (δ / 4) ‖x‖₂²`. -/
theorem bpEpigraph_inf_identity {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 ≤ δ) (x : n → ℝ) :
    (⨅ t : ↥{t : n → ℝ | ∀ i, -t i ≤ x i ∧ x i ≤ t i},
        (((∑ i : n, t.1 i) + (δ / 4) * PaperLib.Matrix.vecL2NormSq t.1 : ℝ) : EReal)) =
      ((PaperLib.Matrix.vecL1Norm x + (δ / 4) * PaperLib.Matrix.vecL2NormSq x : ℝ) : EReal) := by
  let t₀ : ↥{t : n → ℝ | ∀ i, -t i ≤ x i ∧ x i ≤ t i} :=
    ⟨fun i ↦ |x i|, fun i ↦ ⟨neg_abs_le (x i), le_abs_self (x i)⟩⟩
  have hmin : ∀ t : ↥{t : n → ℝ | ∀ i, -t i ≤ x i ∧ x i ≤ t i},
      (∑ i : n, t₀.1 i) + (δ / 4) * PaperLib.Matrix.vecL2NormSq t₀.1 ≤
        (∑ i : n, t.1 i) + (δ / 4) * PaperLib.Matrix.vecL2NormSq t.1 := fun t ↦ by
    rw [LinearProgramming.vecL1Norm_add_vecL2NormSq_epigraph_abs δ x]
    exact LinearProgramming.vecL1Norm_add_vecL2NormSq_le_epigraph hδ t.2
  rw [iInf_coe_eq_coe_of_isMin hmin, EReal.coe_eq_coe_iff]
  exact LinearProgramming.vecL1Norm_add_vecL2NormSq_epigraph_abs δ x

/-- Exact Tikhonov regularization of Basis Pursuit on `EuclideanSpace ℝ n`: whenever
`A *ᵥ x.ofLp = b` is feasible, there exists `δBar > 0` such that for all `0 ≤ δ ≤ δBar`, every
minimizer of `(∑ j, |x.ofLp j|) + (δ / 2) * ‖x‖ ^ 2` over `{x | A *ᵥ x.ofLp = b}` also minimizes
`∑ j, |x.ofLp j|` over `{x | A *ᵥ x.ofLp = b}`, and for `0 < δ ≤ δBar` the regularized minimizer is
unique and has minimal squared Euclidean norm `‖x‖ ^ 2` among all Basis Pursuit solutions. -/
theorem basisPursuit_exactRegularization {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ)
    (hfeas : ∃ x : EuclideanSpace ℝ n, A *ᵥ x.ofLp = b) :
    ∃ δBar > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δBar →
      (∀ x : EuclideanSpace ℝ n, A *ᵥ x.ofLp = b →
        IsMinOn (fun z : EuclideanSpace ℝ n ↦ (∑ j, |z.ofLp j|) + (δ / 2) * ‖z‖ ^ 2)
          {z | A *ᵥ z.ofLp = b} x →
        IsMinOn (fun z : EuclideanSpace ℝ n ↦ ∑ j, |z.ofLp j|) {z | A *ᵥ z.ofLp = b} x) ∧
      (0 < δ →
        (∃! x : EuclideanSpace ℝ n, A *ᵥ x.ofLp = b ∧
          IsMinOn (fun z : EuclideanSpace ℝ n ↦ (∑ j, |z.ofLp j|) + (δ / 2) * ‖z‖ ^ 2)
            {z | A *ᵥ z.ofLp = b} x) ∧
        ∀ x : EuclideanSpace ℝ n, A *ᵥ x.ofLp = b →
          IsMinOn (fun z : EuclideanSpace ℝ n ↦ (∑ j, |z.ofLp j|) + (δ / 2) * ‖z‖ ^ 2)
            {z | A *ᵥ z.ofLp = b} x →
          ∀ y : EuclideanSpace ℝ n, A *ᵥ y.ofLp = b →
            IsMinOn (fun z : EuclideanSpace ℝ n ↦ ∑ j, |z.ofLp j|) {z | A *ᵥ z.ofLp = b} y →
              ‖x‖ ^ 2 ≤ ‖y‖ ^ 2) := by
  let e : EuclideanSpace ℝ n ≃ (n → ℝ) := WithLp.equiv 2 (n → ℝ)
  have hl1 : ∀ x : EuclideanSpace ℝ n, PaperLib.Matrix.vecL1Norm (e x) = ∑ j, |x.ofLp j| :=
    fun x ↦ PaperLib.Matrix.vecL1Norm_def x.ofLp
  have hl2 : ∀ x : EuclideanSpace ℝ n, PaperLib.Matrix.vecL2NormSq (e x) = ‖x‖ ^ 2 := fun x ↦ by
    rw [PaperLib.Matrix.vecL2NormSq_def, EuclideanSpace.real_norm_sq_eq]; rfl
  have hbp_iff : ∀ x : EuclideanSpace ℝ n, LinearProgramming.IsBasisPursuitMin A b (e x) ↔
      A *ᵥ x.ofLp = b ∧
        IsMinOn (fun z : EuclideanSpace ℝ n ↦ ∑ j, |z.ofLp j|) {z | A *ᵥ z.ofLp = b} x := by
    intro x; rw [LinearProgramming.isBasisPursuitMin_iff]
    refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, fun z hz ↦ ?_⟩, fun ⟨hx, hmin⟩ ↦ ⟨hx, fun v hv ↦ ?_⟩⟩
    · have h := hmin (e z) hz; rwa [hl1 x, hl1 z] at h
    · have h : (∑ j, |x.ofLp j|) ≤ ∑ j, |(e.symm v).ofLp j| := @hmin (e.symm v) hv
      rwa [← hl1 x, ← hl1 (e.symm v), e.apply_symm_apply] at h
  have hreg_iff : ∀ (δ : ℝ) (x : EuclideanSpace ℝ n),
      LinearProgramming.IsRegBasisPursuitMin A b δ (e x) ↔
        A *ᵥ x.ofLp = b ∧
          IsMinOn (fun z : EuclideanSpace ℝ n ↦ (∑ j, |z.ofLp j|) + (δ / 2) * ‖z‖ ^ 2)
            {z | A *ᵥ z.ofLp = b} x := by
    intro δ x; rw [LinearProgramming.isRegBasisPursuitMin_iff]
    refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, fun z hz ↦ ?_⟩, fun ⟨hx, hmin⟩ ↦ ⟨hx, fun v hv ↦ ?_⟩⟩
    · have h := hmin (e z) hz; rwa [hl1 x, hl2 x, hl1 z, hl2 z] at h
    · have h : (∑ j, |x.ofLp j|) + (δ / 2) * ‖x‖ ^ 2 ≤
          (∑ j, |(e.symm v).ofLp j|) + (δ / 2) * ‖e.symm v‖ ^ 2 := @hmin (e.symm v) hv
      rwa [← hl1 x, ← hl2 x, ← hl1 (e.symm v), ← hl2 (e.symm v), e.apply_symm_apply] at h
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨δBar, hδBar, hmain⟩ :=
    LinearProgramming.exists_exactRegularization_basisPursuit A b ⟨e x₀, hx₀⟩
  refine ⟨δBar, hδBar, fun δ hδ0 hδle ↦ ?_⟩
  obtain ⟨hpart1, hpart2⟩ := hmain δ hδ0 hδle
  refine ⟨fun x hx hmin ↦ ((hbp_iff x).mp (hpart1 (e x) ((hreg_iff δ x).mpr ⟨hx, hmin⟩))).2,
    fun hδpos ↦ ?_⟩
  obtain ⟨⟨vStar, hvStar, hvUniq⟩, hminNorm⟩ := hpart2 hδpos
  refine ⟨⟨e.symm vStar, ?_, fun x hx ↦ ?_⟩, fun x hx hxmin y hy hymin ↦ ?_⟩
  · exact (hreg_iff δ (e.symm vStar)).mp (by simpa only [e.apply_symm_apply] using hvStar)
  · exact e.injective
      (by simpa only [e.apply_symm_apply] using hvUniq (e x) ((hreg_iff δ x).mpr hx))
  · have hle :=
      hminNorm (e x) ((hreg_iff δ x).mpr ⟨hx, hxmin⟩) (e y) ((hbp_iff y).mpr ⟨hy, hymin⟩)
    rwa [hl2 x, hl2 y] at hle

end ExactBPRegularization

/-! ### 3. Column-Partition Basis Pursuit Dual (Chapter 3 §3.2) -/

section ColumnPartitionBPDual

section RecoveryDefs
variable {P m : Type*} [Fintype m] {n_p : P → Type*}

/-- Closed-form soft-thresholded primal recovery map for regularized BP. -/
noncomputable def bpPrimalRecovery (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (δ : ℝ)
    (lam : EuclideanSpace ℝ m) (p : P) : EuclideanSpace ℝ (n_p p) :=
  softThreshVec 1 δ (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp))

/-- Definitional formula for `bpPrimalRecovery`. -/
lemma bpPrimalRecovery_def (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (δ : ℝ)
    (lam : EuclideanSpace ℝ m) (p : P) :
    bpPrimalRecovery A_p δ lam p = softThreshVec 1 δ (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) := rfl

@[simp, grind =]
lemma bpPrimalRecovery_apply (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (δ : ℝ)
    (lam : EuclideanSpace ℝ m) (p : P) (j : n_p p) :
    (bpPrimalRecovery A_p δ lam p).ofLp j =
      Real.softThreshold 1 (((A_p p)ᵀ *ᵥ lam.ofLp) j) / δ := rfl
end RecoveryDefs

variable {P m : Type*} [Fintype P] [Fintype m] {n_p : P → Type*} [∀ p, Fintype (n_p p)]

/-- Lagrangian dual maximization objective of regularized Basis Pursuit. -/
noncomputable def bpDualMaxObj (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (δ : ℝ)
    (lam : EuclideanSpace ℝ m) : EReal :=
  ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) + ⨅ x : (∀ p : P, EuclideanSpace ℝ (n_p p)),
    ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
      lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal)

/-- Definitional formula for `bpDualMaxObj`. -/
lemma bpDualMaxObj_def (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (δ : ℝ)
    (lam : EuclideanSpace ℝ m) :
    bpDualMaxObj A_p b δ lam = ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
      ⨅ x : (∀ p : P, EuclideanSpace ℝ (n_p p)),
        ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
          lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal) := rfl

/-- Node-$p$ objective `h_p⋆(A_pᵀ λ) - (1 / P) bᵀ λ` in the distributed BP dual problem. -/
noncomputable def bpDualNodeObj (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (δ : ℝ)
    (p : P) (lam : EuclideanSpace ℝ m) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (n_p p))) (l1QuadObj 1 δ)
      (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) -
    (((1 / (Fintype.card P : ℝ)) * (b ⬝ᵥ lam.ofLp) : ℝ) : EReal)

/-- Definitional formula for `bpDualNodeObj`. -/
lemma bpDualNodeObj_def (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (δ : ℝ)
    (p : P) (lam : EuclideanSpace ℝ m) :
    bpDualNodeObj A_p b δ p lam =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (n_p p))) (l1QuadObj 1 δ)
          (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) -
        (((1 / (Fintype.card P : ℝ)) * (b ⬝ᵥ lam.ofLp) : ℝ) : EReal) := rfl

private lemma bp_inner_sum_eq (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (lam : EuclideanSpace ℝ m)
    (x : ∀ p : P, EuclideanSpace ℝ (n_p p)) :
    lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp =
      ∑ p : P, ⟪WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp), x p⟫_ℝ := by
  have hdot : lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp =
      ∑ p : P, lam.ofLp ⬝ᵥ (A_p p *ᵥ (x p).ofLp) := by
    simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
  rw [hdot]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_toLp_ofLp, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

private lemma inner_toLp_sub_sum_mulVec (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (x : ∀ p : P, EuclideanSpace ℝ (n_p p)) (lam : EuclideanSpace ℝ m) :
    ⟪lam, WithLp.toLp 2 ((∑ p : P, A_p p *ᵥ (x p).ofLp) - b)⟫_ℝ =
      lam.ofLp ⬝ᵥ (∑ p : P, A_p p *ᵥ (x p).ofLp) - b ⬝ᵥ lam.ofLp := by
  rw [real_inner_comm, inner_toLp_ofLp, sub_dotProduct, dotProduct_comm _ lam.ofLp]

private lemma l1Quad_block_gap {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (lam : EuclideanSpace ℝ m)
    (x : ∀ p : P, EuclideanSpace ℝ (n_p p)) :
    let xStar : ∀ p : P, EuclideanSpace ℝ (n_p p) :=
      fun p ↦ softThreshVec β δ (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp))
    (∑ p : P, (β * (∑ j, |(xStar p).ofLp j|) + (δ / 2) * ∑ j, (xStar p).ofLp j ^ 2) -
        lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (xStar p).ofLp) +
      (δ / 2) * ∑ p : P, ‖x p - xStar p‖ ^ 2 ≤
    ∑ p : P, (β * (∑ j, |(x p).ofLp j|) + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
      lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp := by
  intro xStar
  rw [bp_inner_sum_eq, bp_inner_sum_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hgap := l1QuadObj_dual_gap hβ hδ (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) (x p)
  change _ ≤ _ at hgap; linarith

private lemma iInf_l1Quad_block_sub_inner (A_p : ∀ p : P, Matrix m (n_p p) ℝ)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (lam : EuclideanSpace ℝ m) :
    (⨅ x : (∀ p : P, EuclideanSpace ℝ (n_p p)),
      ((∑ p : P, (β * ∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
        lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal)) =
      ((-∑ p : P, (1 / (2 * δ)) * ∑ j, (max 0 (|((A_p p)ᵀ *ᵥ lam.ofLp) j| - β)) ^ 2 : ℝ) :
        EReal) := by
  set xStar : ∀ p : P, EuclideanSpace ℝ (n_p p) :=
    fun p ↦ softThreshVec β δ (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp))
  have hmin : ∀ x : ∀ p : P, EuclideanSpace ℝ (n_p p),
      ∑ p : P, (β * (∑ j, |(xStar p).ofLp j|) + (δ / 2) * ∑ j, (xStar p).ofLp j ^ 2) -
        lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (xStar p).ofLp ≤
      ∑ p : P, (β * (∑ j, |(x p).ofLp j|) + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
        lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp := fun x ↦
    le_trans (le_add_of_nonneg_right (mul_nonneg (half_pos hδ).le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (l1Quad_block_gap hβ hδ A_p lam x)
  rw [iInf_coe_eq_coe_of_isMin hmin, EReal.coe_eq_coe_iff, bp_inner_sum_eq,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hev := l1QuadObj_eval_softThreshVec hβ hδ (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp))
  change _ - ⟪_, xStar p⟫_ℝ = _; linarith

private lemma sum_sub_div_card [Nonempty P] (f : P → ℝ) (c : ℝ) :
    (∑ p : P, (f p - (1 / (Fintype.card P : ℝ)) * c)) = (∑ p : P, f p) - c := by
  have hcard : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1; field_simp [hcard]

/-- Exact equivalence between `bpDualMaxObj` and the negative of `∑ p, bpDualNodeObj`. -/
theorem bpDualMaxObj_eq_neg_sum [Nonempty P] (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (lam : EuclideanSpace ℝ m) :
    bpDualMaxObj A_p b δ lam = -∑ p : P, bpDualNodeObj A_p b δ p lam := by
  rw [bpDualMaxObj_def]
  have hinf := iInf_l1Quad_block_sub_inner A_p zero_le_one hδ lam
  simp only [one_mul] at hinf; rw [hinf, ← EReal.coe_add]
  have hrhs : (∑ p : P, bpDualNodeObj A_p b δ p lam) =
      ((∑ p : P, ((1 / (2 * δ)) * ∑ j, (max 0 (|((A_p p)ᵀ *ᵥ lam.ofLp) j| - 1)) ^ 2 -
        (1 / (Fintype.card P : ℝ)) * (b ⬝ᵥ lam.ofLp)) : ℝ) : EReal) := by
    rw [← coe_finset_sum_ereal]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [bpDualNodeObj_def, fenchelConjugate_l1QuadObj_one hδ, ← EReal.coe_sub]
  rw [hrhs, ← EReal.coe_neg, EReal.coe_eq_coe_iff, sum_sub_div_card]; ring

/-- Closed-form real-valued evaluation of `bpDualMaxObj A_p b δ lam`. -/
theorem bpDualMaxObj_eq_coe (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (lam : EuclideanSpace ℝ m) :
    bpDualMaxObj A_p b δ lam = ((b ⬝ᵥ lam.ofLp - ∑ p : P, (1 / (2 * δ)) *
        ∑ j, (max 0 (|((A_p p)ᵀ *ᵥ lam.ofLp) j| - 1)) ^ 2 : ℝ) : EReal) := by
  rw [bpDualMaxObj_def]
  have hinf := iInf_l1Quad_block_sub_inner A_p zero_le_one hδ lam
  simp only [one_mul] at hinf; rw [hinf, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

/-- Weak duality for regularized Basis Pursuit. -/
theorem bp_weak_duality (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (δ : ℝ)
    {x : ∀ p : P, EuclideanSpace ℝ (n_p p)} (hx : ∑ p : P, A_p p *ᵥ (x p).ofLp = b)
    (lam : EuclideanSpace ℝ m) :
    bpDualMaxObj A_p b δ lam ≤
      ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) : ℝ) : EReal) := by
  rw [bpDualMaxObj_def]
  have hle := iInf_le (fun y : (∀ p : P, EuclideanSpace ℝ (n_p p)) ↦
    ((∑ p : P, (∑ j, |(y p).ofLp j| + (δ / 2) * ∑ j, (y p).ofLp j ^ 2) -
      lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (y p).ofLp : ℝ) : EReal)) x
  calc
    ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) + _ ≤ ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
        ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
          lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal) := add_le_add le_rfl hle
    _ = ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) : ℝ) : EReal) := by
        rw [← EReal.coe_add, hx, dotProduct_comm b lam.ofLp]; congr 1; ring

/-- Strong duality and unique primal recovery for regularized Basis Pursuit whenever
`bpPrimalRecovery A_p δ lamStar` is primal feasible (`0 < δ`). -/
theorem bpPrimalRecovery_isUniqueMin_and_strongDuality (A_p : ∀ p : P, Matrix m (n_p p) ℝ)
    (b : m → ℝ) {δ : ℝ} (hδ : 0 < δ) (lamStar : EuclideanSpace ℝ m)
    (hfeas : ∑ p : P, A_p p *ᵥ (bpPrimalRecovery A_p δ lamStar p).ofLp = b) :
    let xStar := bpPrimalRecovery A_p δ lamStar
    IsMinOn (fun x : ∀ p : P, EuclideanSpace ℝ (n_p p) ↦
          ∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2))
        {x | ∑ p : P, A_p p *ᵥ (x p).ofLp = b} xStar ∧
      (∀ x : ∀ p : P, EuclideanSpace ℝ (n_p p), ∑ p : P, A_p p *ᵥ (x p).ofLp = b →
        IsMinOn (fun y : ∀ p : P, EuclideanSpace ℝ (n_p p) ↦
              ∑ p : P, (∑ j, |(y p).ofLp j| + (δ / 2) * ∑ j, (y p).ofLp j ^ 2))
            {y | ∑ p : P, A_p p *ᵥ (y p).ofLp = b} x → x = xStar) ∧
      bpDualMaxObj A_p b δ lamStar =
        ((∑ p : P, (∑ j, |(xStar p).ofLp j| + (δ / 2) * ∑ j, (xStar p).ofLp j ^ 2) : ℝ) :
          EReal) ∧
      IsMaxOn (bpDualMaxObj A_p b δ) Set.univ lamStar := by
  intro xStar
  have hgap : ∀ x : ∀ p : P, EuclideanSpace ℝ (n_p p), ∑ p : P, A_p p *ᵥ (x p).ofLp = b →
      (∑ p : P, (∑ j, |(xStar p).ofLp j| + (δ / 2) * ∑ j, (xStar p).ofLp j ^ 2)) +
          (δ / 2) * ∑ p : P, ‖x p - xStar p‖ ^ 2 ≤
        ∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) := fun x hx ↦ by
    have hl := l1Quad_block_gap zero_le_one hδ A_p lamStar x
    simp only [one_mul, ← bpPrimalRecovery_def] at hl
    change (_ - lamStar.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (xStar p).ofLp) + _ ≤
      _ - lamStar.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp at hl
    rw [hfeas, hx] at hl; linarith
  have hisMin : IsMinOn (fun x : ∀ p : P, EuclideanSpace ℝ (n_p p) ↦
        ∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2))
      {x | ∑ p : P, A_p p *ᵥ (x p).ofLp = b} xStar := fun x hx ↦ by
    change _ ≤ _; have hx' := hgap x (Set.mem_ofPred_eq.mp hx)
    have hnonneg : 0 ≤ (δ / 2) * ∑ p : P, ‖x p - xStar p‖ ^ 2 :=
      mul_nonneg (half_pos hδ).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have huniq : ∀ x : ∀ p : P, EuclideanSpace ℝ (n_p p), ∑ p : P, A_p p *ᵥ (x p).ofLp = b →
      IsMinOn (fun y : ∀ p : P, EuclideanSpace ℝ (n_p p) ↦
          ∑ p : P, (∑ j, |(y p).ofLp j| + (δ / 2) * ∑ j, (y p).ofLp j ^ 2))
        {y | ∑ p : P, A_p p *ᵥ (y p).ofLp = b} x → x = xStar := fun x hx hxmin ↦ by
    have hle : _ ≤ _ := hxmin (Set.mem_ofPred_eq.mpr hfeas); dsimp only at hle
    have hx' := hgap x hx
    have hsum0 : ∑ p : P, ‖x p - xStar p‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (half_pos hδ))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ext p i
    have hp0 : ‖x p - xStar p‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 p (Finset.mem_univ p)
    exact congrArg (fun v : EuclideanSpace ℝ (n_p p) ↦ v.ofLp i)
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)))
  have hstrong : bpDualMaxObj A_p b δ lamStar =
      ((∑ p : P, (∑ j, |(xStar p).ofLp j| + (δ / 2) * ∑ j, (xStar p).ofLp j ^ 2) : ℝ) : EReal) := by
    rw [bpDualMaxObj_eq_coe A_p b hδ, EReal.coe_eq_coe_iff]
    have heval : (∑ p : P, (1 / (2 * δ)) * ∑ j, (max 0 (|((A_p p)ᵀ *ᵥ lamStar.ofLp) j| - 1)) ^ 2) =
        ∑ p : P, (⟪WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lamStar.ofLp), xStar p⟫_ℝ -
          (∑ j, |(xStar p).ofLp j| + (δ / 2) * ∑ j, (xStar p).ofLp j ^ 2)) :=
      Finset.sum_congr rfl fun p _ ↦ by
        have hev := l1QuadObj_eval_softThreshVec zero_le_one hδ
          (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lamStar.ofLp))
        simp only [one_mul] at hev; exact hev.symm
    rw [heval, Finset.sum_sub_distrib, ← bp_inner_sum_eq, hfeas, dotProduct_comm b lamStar.ofLp]
    ring
  exact ⟨hisMin, huniq, hstrong,
    isMaxOn_univ_iff.mpr fun lam ↦ hstrong ▸ bp_weak_duality A_p b δ hfeas lam⟩

end ColumnPartitionBPDual

/-! ### 4. Column-Partition BPDN Epigraph Reduction and Dual (Chapter 3 §3.2) -/

section ColumnPartitionBPDNDual

/-- Conic epigraph reduction for regularized BPDN (`0 ≤ β`, `0 < δ`): eliminating `u = Ax - b`,
`-t ≤ x ≤ t`, and `‖u‖² ≤ v` from `(1/2) v + β (1ᵀ t) + (δ/4)(‖x‖² + ‖t‖² + ‖u‖² + v²)` yields
`(1/2 + δ/4) ‖Ax - b‖² + β ‖x‖₁ + (δ/2) ‖x‖² + (δ/4) ‖Ax - b‖⁴`. -/
theorem bpdn_epigraph_reduction {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ n) :
    (⨅ w : ↥{w : EuclideanSpace ℝ n × EuclideanSpace ℝ m × ℝ |
        ‖w.2.1‖ ^ 2 ≤ w.2.2 ∧ (∀ j, -(w.1.ofLp j) ≤ x.ofLp j ∧ x.ofLp j ≤ w.1.ofLp j) ∧
        w.2.1 = WithLp.toLp 2 (A *ᵥ x.ofLp - b)},
      (((1 / 2 : ℝ) * w.1.2.2 + β * (∑ j : n, w.1.1.ofLp j) +
        (δ / 4) * (‖x‖ ^ 2 + ‖w.1.1‖ ^ 2 + ‖w.1.2.1‖ ^ 2 + w.1.2.2 ^ 2) : ℝ) : EReal)) =
      (((1 / 2 + δ / 4) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - b)‖ ^ 2 + β * (∑ j : n, |x.ofLp j|) +
        (δ / 2) * ‖x‖ ^ 2 + (δ / 4) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - b)‖ ^ 4 : ℝ) : EReal) := by
  set u : EuclideanSpace ℝ m := WithLp.toLp 2 (A *ᵥ x.ofLp - b)
  set t₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ |x.ofLp j|)
  have ht₀_norm : ‖t₀‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ sq_abs (x.ofLp j)
  let w₀ : ↥{w : EuclideanSpace ℝ n × EuclideanSpace ℝ m × ℝ |
      ‖w.2.1‖ ^ 2 ≤ w.2.2 ∧ (∀ j, -(w.1.ofLp j) ≤ x.ofLp j ∧ x.ofLp j ≤ w.1.ofLp j) ∧
      w.2.1 = u} :=
    ⟨(t₀, u, ‖u‖ ^ 2), le_rfl, fun j ↦ ⟨neg_abs_le (x.ofLp j), le_abs_self (x.ofLp j)⟩, rfl⟩
  have hmin : ∀ w : ↥{w : EuclideanSpace ℝ n × EuclideanSpace ℝ m × ℝ |
        ‖w.2.1‖ ^ 2 ≤ w.2.2 ∧ (∀ j, -(w.1.ofLp j) ≤ x.ofLp j ∧ x.ofLp j ≤ w.1.ofLp j) ∧
        w.2.1 = u},
      (1 / 2 : ℝ) * w₀.1.2.2 + β * (∑ j : n, w₀.1.1.ofLp j) +
        (δ / 4) * (‖x‖ ^ 2 + ‖w₀.1.1‖ ^ 2 + ‖w₀.1.2.1‖ ^ 2 + w₀.1.2.2 ^ 2) ≤
      (1 / 2 : ℝ) * w.1.2.2 + β * (∑ j : n, w.1.1.ofLp j) +
        (δ / 4) * (‖x‖ ^ 2 + ‖w.1.1‖ ^ 2 + ‖w.1.2.1‖ ^ 2 + w.1.2.2 ^ 2) := fun w ↦ by
    obtain ⟨hv, ht, hu⟩ := w.2
    have hv' : ‖u‖ ^ 2 ≤ w.1.2.2 := by rwa [hu] at hv
    have habs : ∀ j : n, |x.ofLp j| ≤ w.1.1.ofLp j := fun j ↦ abs_le.mpr (ht j)
    have hl1 : ∑ j : n, |x.ofLp j| ≤ ∑ j : n, w.1.1.ofLp j :=
      Finset.sum_le_sum fun j _ ↦ habs j
    have ht_norm : ‖x‖ ^ 2 ≤ ‖w.1.1‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_sum fun j _ ↦
        (sq_abs (x.ofLp j)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (habs j) 2)
    have hv_sq : (‖u‖ ^ 2) ^ 2 ≤ w.1.2.2 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hv' 2
    have hmul1 : β * (∑ j : n, |x.ofLp j|) ≤ β * (∑ j : n, w.1.1.ofLp j) :=
      mul_le_mul_of_nonneg_left hl1 hβ
    have hmul2 : (δ / 4) * (‖x‖ ^ 2 + ‖x‖ ^ 2 + ‖u‖ ^ 2 + (‖u‖ ^ 2) ^ 2) ≤
        (δ / 4) * (‖x‖ ^ 2 + ‖w.1.1‖ ^ 2 + ‖u‖ ^ 2 + w.1.2.2 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hδ.le zero_le_four)
    change (1 / 2 : ℝ) * ‖u‖ ^ 2 + β * (∑ j : n, |x.ofLp j|) +
        (δ / 4) * (‖x‖ ^ 2 + ‖t₀‖ ^ 2 + ‖u‖ ^ 2 + (‖u‖ ^ 2) ^ 2) ≤ _
    rw [ht₀_norm, hu]; linarith
  rw [iInf_coe_eq_coe_of_isMin hmin, EReal.coe_eq_coe_iff]
  change (1 / 2 : ℝ) * ‖u‖ ^ 2 + β * (∑ j : n, |x.ofLp j|) +
      (δ / 4) * (‖x‖ ^ 2 + ‖t₀‖ ^ 2 + ‖u‖ ^ 2 + (‖u‖ ^ 2) ^ 2) = _
  rw [ht₀_norm]; ring

variable {P m : Type*} [Fintype P] [Fintype m] {n_p : P → Type*} [∀ p, Fintype (n_p p)]

/-- Exact quadratic infimum on `EuclideanSpace ℝ m` for `0 < δ`:
`⨅ y, ((1 / 2 + δ / 4) ‖y‖² + ⟪lam, y⟫_ℝ) = -(1 / (2 + δ)) ‖lam‖²`, uniquely attained at
`-(2 / (2 + δ)) • lam`. -/
theorem iInf_half_add_div_four_norm_sq_add_inner {δ : ℝ} (hδ : 0 < δ)
    (lam : EuclideanSpace ℝ m) :
    (⨅ y : EuclideanSpace ℝ m, (((1 / 2 + δ / 4) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ : ℝ) : EReal)) =
        ((-(1 / (2 + δ)) * ‖lam‖ ^ 2 : ℝ) : EReal) ∧
      IsMinOn (fun y : EuclideanSpace ℝ m ↦ (1 / 2 + δ / 4) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ)
        Set.univ (-(2 / (2 + δ)) • lam) ∧
      ∀ y : EuclideanSpace ℝ m, IsMinOn (fun z : EuclideanSpace ℝ m ↦
          (1 / 2 + δ / 4) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ) Set.univ y → y = -(2 / (2 + δ)) • lam := by
  have h2δ : (0 : ℝ) < 2 + δ := by linarith
  have hcoeff : (0 : ℝ) < 1 / 2 + δ / 4 := by positivity
  set yStar : EuclideanSpace ℝ m := -(2 / (2 + δ)) • lam
  have hsq : ∀ y : EuclideanSpace ℝ m, (1 / 2 + δ / 4) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ =
      -(1 / (2 + δ)) * ‖lam‖ ^ 2 + (1 / 2 + δ / 4) * ‖y - yStar‖ ^ 2 := fun y ↦ by
    rw [show y - yStar = y + (2 / (2 + δ)) • lam by simp only [yStar, neg_smul, sub_neg_eq_add],
      norm_add_sq_real, real_inner_smul_right, real_inner_comm y lam, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow]; field_simp [h2δ.ne']; ring
  have hmin : IsMinOn (fun y : EuclideanSpace ℝ m ↦ (1 / 2 + δ / 4) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ)
      Set.univ yStar := isMinOn_univ_iff.mpr fun y ↦ by
    rw [hsq yStar, hsq y, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have huniq : ∀ y : EuclideanSpace ℝ m, IsMinOn (fun z : EuclideanSpace ℝ m ↦
        (1 / 2 + δ / 4) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ) Set.univ y → y = yStar := fun y hy ↦ by
    have hle : _ ≤ _ := hy (Set.mem_univ yStar); dsimp only at hle
    rw [hsq y, hsq yStar, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hcoeff) (sq_nonneg _))))
  refine ⟨?_, hmin, huniq⟩
  rw [iInf_coe_eq_coe_of_isMin (x₀ := yStar) (fun y ↦ hmin (Set.mem_univ y)), hsq yStar,
    sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]

/-- Lagrangian dual maximization objective of regularized BPDN. -/
noncomputable def bpdnDualMaxObj (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (β δ : ℝ)
    (lam : EuclideanSpace ℝ m) : EReal :=
  ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
    (⨅ y : EuclideanSpace ℝ m, (((1 / 2 + δ / 4) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ : ℝ) : EReal)) +
    ⨅ x : (∀ p : P, EuclideanSpace ℝ (n_p p)),
      ((∑ p : P, (β * ∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
        lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal)

/-- Definitional formula for `bpdnDualMaxObj`. -/
lemma bpdnDualMaxObj_def (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (β δ : ℝ)
    (lam : EuclideanSpace ℝ m) :
    bpdnDualMaxObj A_p b β δ lam = ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
      (⨅ y : EuclideanSpace ℝ m, (((1 / 2 + δ / 4) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ : ℝ) : EReal)) +
      ⨅ x : (∀ p : P, EuclideanSpace ℝ (n_p p)),
        ((∑ p : P, (β * ∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
          lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal) := rfl

/-- Repaired node-$p$ objective `h̄_p⋆(A_pᵀ λ) - (1 / P) bᵀ λ + (1 / ((2 + δ) P)) ‖λ‖²` in the
distributed BPDN dual minimization formulation. -/
noncomputable def bpdnDualNodeObj (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (β δ : ℝ)
    (p : P) (lam : EuclideanSpace ℝ m) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (n_p p))) (l1QuadObj β δ)
      (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) -
    (((1 / (Fintype.card P : ℝ)) * (b ⬝ᵥ lam.ofLp) : ℝ) : EReal) +
    (((1 / ((2 + δ) * (Fintype.card P : ℝ))) * ‖lam‖ ^ 2 : ℝ) : EReal)

/-- Definitional formula for `bpdnDualNodeObj`. -/
lemma bpdnDualNodeObj_def (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (β δ : ℝ)
    (p : P) (lam : EuclideanSpace ℝ m) :
    bpdnDualNodeObj A_p b β δ p lam =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (n_p p))) (l1QuadObj β δ)
          (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) -
        (((1 / (Fintype.card P : ℝ)) * (b ⬝ᵥ lam.ofLp) : ℝ) : EReal) +
        (((1 / ((2 + δ) * (Fintype.card P : ℝ))) * ‖lam‖ ^ 2 : ℝ) : EReal) := rfl

/-- Exact equivalence between `bpdnDualMaxObj` and the negative of `∑ p, bpdnDualNodeObj`. -/
theorem bpdnDualMaxObj_eq_neg_sum [Nonempty P] (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (lam : EuclideanSpace ℝ m) :
    bpdnDualMaxObj A_p b β δ lam = -∑ p : P, bpdnDualNodeObj A_p b β δ p lam := by
  have hcard : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2δ : (2 : ℝ) + δ ≠ 0 := by linarith
  rw [bpdnDualMaxObj_def, (iInf_half_add_div_four_norm_sq_add_inner hδ lam).1,
    iInf_l1Quad_block_sub_inner A_p hβ hδ lam, ← EReal.coe_add, ← EReal.coe_add]
  have hrhs : (∑ p : P, bpdnDualNodeObj A_p b β δ p lam) =
      ((∑ p : P, ((1 / (2 * δ)) * ∑ j, (max 0 (|((A_p p)ᵀ *ᵥ lam.ofLp) j| - β)) ^ 2 -
        (1 / (Fintype.card P : ℝ)) * (b ⬝ᵥ lam.ofLp) +
        (1 / ((2 + δ) * (Fintype.card P : ℝ))) * ‖lam‖ ^ 2) : ℝ) : EReal) := by
    rw [← coe_finset_sum_ereal]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [bpdnDualNodeObj_def, fenchelConjugate_l1QuadObj hβ hδ, ← EReal.coe_sub, ← EReal.coe_add]
  rw [hrhs, ← EReal.coe_neg, EReal.coe_eq_coe_iff, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sum_sub_div_card,
    show (Fintype.card P : ℝ) * ((1 / ((2 + δ) * (Fintype.card P : ℝ))) * ‖lam‖ ^ 2) =
      (1 / (2 + δ)) * ‖lam‖ ^ 2 by field_simp [hcard, h2δ]]
  ring

/-- Weak duality for regularized BPDN. -/
theorem bpdn_weak_duality (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (β δ : ℝ)
    (x : ∀ p : P, EuclideanSpace ℝ (n_p p)) (lam : EuclideanSpace ℝ m) :
    bpdnDualMaxObj A_p b β δ lam ≤
      (((1 / 2 + δ / 4) * ‖WithLp.toLp 2 ((∑ p : P, A_p p *ᵥ (x p).ofLp) - b)‖ ^ 2 +
        ∑ p : P, (β * ∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) : ℝ) : EReal) := by
  set y : EuclideanSpace ℝ m := WithLp.toLp 2 ((∑ p : P, A_p p *ᵥ (x p).ofLp) - b)
  have hle_y := iInf_le (fun y' : EuclideanSpace ℝ m ↦
    (((1 / 2 + δ / 4) * ‖y'‖ ^ 2 + ⟪lam, y'⟫_ℝ : ℝ) : EReal)) y
  have hle_x := iInf_le (fun x' : (∀ p : P, EuclideanSpace ℝ (n_p p)) ↦
    ((∑ p : P, (β * ∑ j, |(x' p).ofLp j| + (δ / 2) * ∑ j, (x' p).ofLp j ^ 2) -
      lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x' p).ofLp : ℝ) : EReal)) x
  rw [bpdnDualMaxObj_def]
  calc
    ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) + _ + _ ≤ ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
        (((1 / 2 + δ / 4) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ : ℝ) : EReal) +
        ((∑ p : P, (β * ∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
          lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal) :=
      add_le_add (add_le_add le_rfl hle_y) hle_x
    _ = (((1 / 2 + δ / 4) * ‖y‖ ^ 2 +
          ∑ p : P, (β * ∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) : ℝ) : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff,
          inner_toLp_sub_sum_mulVec A_p b x lam]; ring

private lemma fin1_eq_of_coord {a b : EuclideanSpace ℝ (Fin 1)} (h : a.ofLp 0 = b.ofLp 0) :
    a = b := by ext i; fin_cases i; exact h

/-- Multi-node ($P = 2 \ge 2$), underdetermined ($m = 1 < 2 = n$), full-row-rank counterexample
demonstrating the linear-term sign discrepancy in the BPDN dual reformulation for `A_p 0 = 1`,
`A_p 1 = 0`, `b = fun _ ↦ 2`, `β = 1 > 0`, and `δ = 2 > 0`. -/
theorem bpdn_dual_sign_counterexample :
    let A_p : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun p ↦ if p = 0 then 1 else 0
    let horizBlock : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
      Matrix.of fun i q ↦ A_p q.1 i q.2
    let b : Fin 1 → ℝ := fun _ ↦ 2; let β : ℝ := 1; let δ : ℝ := 2
    let srcMinObj : EuclideanSpace ℝ (Fin 1) → ℝ := fun lam ↦
      ∑ p : Fin 2, ((1 / (2 * δ)) * ∑ j, (max 0 (|((A_p p)ᵀ *ᵥ lam.ofLp) j| - β)) ^ 2 +
        (1 / (Fintype.card (Fin 2) : ℝ)) * (b ⬝ᵥ lam.ofLp) +
        (1 / ((2 + δ) * (Fintype.card (Fin 2) : ℝ))) * ‖lam‖ ^ 2)
    let lamTrue : EuclideanSpace ℝ (Fin 1) := !₂[5 / 2]
    let lamSrc : EuclideanSpace ℝ (Fin 1) := !₂[-5 / 2]
    (2 ≤ Fintype.card (Fin 2) ∧
        Fintype.card (Fin 1) < Fintype.card (Σ _ : Fin 2, Fin 1) ∧
        Function.Surjective horizBlock.mulVec ∧
        0 < β ∧ 0 < δ) ∧
      (bpdnDualMaxObj A_p b β δ lamTrue = ((23 / 8 : ℝ) : EReal) ∧
        IsMaxOn (bpdnDualMaxObj A_p b β δ) Set.univ lamTrue ∧
        ∀ lam : EuclideanSpace ℝ (Fin 1),
          IsMaxOn (bpdnDualMaxObj A_p b β δ) Set.univ lam → lam = lamTrue) ∧
      (srcMinObj lamSrc = -23 / 8 ∧ srcMinObj lamTrue = 57 / 8 ∧
        IsMinOn srcMinObj Set.univ lamSrc ∧
        ∀ lam : EuclideanSpace ℝ (Fin 1), IsMinOn srcMinObj Set.univ lam → lam = lamSrc) ∧
      ¬ IsMinOn srcMinObj Set.univ lamTrue := by
  intro A_p horizBlock b β δ srcMinObj lamTrue lamSrc
  have hβ : (0 : ℝ) < β := by norm_num
  have hδ : (0 : ℝ) < δ := by norm_num
  have hA0 : A_p 0 = 1 := rfl
  have hA1 : A_p 1 = 0 := rfl
  have hsurj : Function.Surjective horizBlock.mulVec := fun y ↦
    ⟨fun q ↦ if q.1 = 0 then y 0 else 0, by
      ext i; fin_cases i
      simp [horizBlock, A_p, Matrix.mulVec, dotProduct, Fintype.sum_sigma]⟩
  have hsrc_eval : ∀ lam : EuclideanSpace ℝ (Fin 1), srcMinObj lam =
      2 * lam.ofLp 0 + (1 / 4) * (lam.ofLp 0) ^ 2 + (1 / 4) * (max 0 (|lam.ofLp 0| - 1)) ^ 2 := by
    intro lam
    simp only [srcMinObj, b, β, δ, Fin.sum_univ_two, Fin.isValue, hA0, hA1,
      Matrix.transpose_one, Matrix.one_mulVec, Matrix.transpose_zero, Matrix.zero_mulVec,
      Pi.zero_apply, abs_zero, zero_sub, dotProduct, Fin.sum_univ_one,
      EuclideanSpace.real_norm_sq_eq, Fintype.card_fin, Nat.cast_ofNat]
    rw [show max (0 : ℝ) (-1) = 0 by norm_num]; ring
  have htrue_eval : ∀ lam : EuclideanSpace ℝ (Fin 1), bpdnDualMaxObj A_p b β δ lam =
      ((2 * lam.ofLp 0 - (1 / 4) * (lam.ofLp 0) ^ 2 -
        (1 / 4) * (max 0 (|lam.ofLp 0| - 1)) ^ 2 : ℝ) : EReal) := fun lam ↦ by
    rw [bpdnDualMaxObj_eq_neg_sum A_p b hβ.le hδ, Fin.sum_univ_two, bpdnDualNodeObj_def,
      bpdnDualNodeObj_def, fenchelConjugate_l1QuadObj hβ.le hδ,
      fenchelConjugate_l1QuadObj hβ.le hδ, Fintype.card_fin, ← EReal.coe_sub, ← EReal.coe_add,
      ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    simp only [b, β, δ, Fin.isValue, hA0, hA1, Matrix.transpose_one, Matrix.one_mulVec,
      Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply, abs_zero, zero_sub,
      dotProduct, Fin.sum_univ_one, EuclideanSpace.real_norm_sq_eq, Nat.cast_ofNat]
    rw [show max (0 : ℝ) (-1) = 0 by norm_num]; ring
  have hsrc_bound : ∀ t : ℝ, -23 / 8 + (1 / 4) * (t + 5 / 2) ^ 2 ≤
      2 * t + (1 / 4) * t ^ 2 + (1 / 4) * (max 0 (|t| - 1)) ^ 2 := fun t ↦ by
    rcases le_total |t| 1 with habs | habs
    · rw [max_eq_left (sub_nonpos.mpr habs)]; obtain ⟨_, _⟩ := abs_le.mp habs
      nlinarith [sq_nonneg (t + 4)]
    · rw [max_eq_right (sub_nonneg.mpr habs)]
      rcases lt_or_ge t 0 with ht | ht <;> [rw [abs_of_neg ht]; rw [abs_of_nonneg ht]] <;> nlinarith
  have htrue_bound : ∀ t : ℝ, 2 * t - (1 / 4) * t ^ 2 - (1 / 4) * (max 0 (|t| - 1)) ^ 2 +
      (1 / 4) * (t - 5 / 2) ^ 2 ≤ 23 / 8 := fun t ↦ by
    have h := hsrc_bound (-t); rw [abs_neg] at h; linarith
  have hT : lamTrue.ofLp 0 = 5 / 2 := by simp [lamTrue]
  have hS : lamSrc.ofLp 0 = -5 / 2 := by simp [lamSrc]
  refine ⟨⟨by decide, by decide, hsurj, hβ, hδ⟩, ⟨by rw [htrue_eval, hT]; norm_num, ?_, ?_⟩,
      ⟨by rw [hsrc_eval, hS]; norm_num, by rw [hsrc_eval, hT]; norm_num, ?_, ?_⟩, ?_⟩
  · rw [isMaxOn_univ_iff]; intro lam; rw [htrue_eval, htrue_eval, hT, EReal.coe_le_coe_iff]
    have h := htrue_bound (lam.ofLp 0); norm_num at h ⊢; linarith [sq_nonneg (lam.ofLp 0 - 5 / 2)]
  · intro lam hmax
    have hle : bpdnDualMaxObj A_p b β δ lamTrue ≤ bpdnDualMaxObj A_p b β δ lam :=
      hmax (Set.mem_univ lamTrue)
    rw [htrue_eval, htrue_eval, hT, EReal.coe_le_coe_iff] at hle
    have h := htrue_bound (lam.ofLp 0)
    have hsq : (lam.ofLp 0 - 5 / 2) ^ 2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (a := (1 / 4 : ℝ)) (by norm_num at hle; linarith) (by norm_num))
      (sq_nonneg _)
    exact fin1_eq_of_coord (by rw [hT]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rw [isMinOn_univ_iff]; intro lam; rw [hsrc_eval, hsrc_eval, hS]
    have h := hsrc_bound (lam.ofLp 0); norm_num at h ⊢; linarith [sq_nonneg (lam.ofLp 0 + 5 / 2)]
  · intro lam hmin
    have hle : srcMinObj lam ≤ srcMinObj lamSrc := hmin (Set.mem_univ lamSrc)
    rw [hsrc_eval, hsrc_eval, hS] at hle
    have h := hsrc_bound (lam.ofLp 0)
    have hsq : (lam.ofLp 0 + 5 / 2) ^ 2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (a := (1 / 4 : ℝ)) (by norm_num at hle; linarith) (by norm_num))
      (sq_nonneg _)
    exact fin1_eq_of_coord (by rw [hS]; linarith [sq_eq_zero_iff.mp hsq])
  · intro hmin
    have hle : srcMinObj lamTrue ≤ srcMinObj lamSrc := hmin (Set.mem_univ lamSrc)
    rw [hsrc_eval, hsrc_eval, hT, hS] at hle; norm_num at hle

end ColumnPartitionBPDNDual

/-! ### 5. Column-Partition Reversed Lasso Epigraph Reduction and Dual (Chapter 3 §3.2) -/

section ColumnPartitionReversedLassoDual

/-- Conic epigraph reduction for regularized Reversed Lasso (`0 ≤ δ`): eliminating `v = σ`,
`u = Ax - b`, `-t ≤ x ≤ t`, and `‖u‖ ≤ v` from `1ᵀ t + (δ/4)(‖x‖² + ‖t‖² + ‖u‖² + v²)` yields
`‖x‖₁ + (δ/2) ‖x‖² + (δ/4) ‖Ax - b‖² + (δ/4) σ²` on `{x | ‖Ax - b‖ ≤ σ}` and `⊤` outside. -/
theorem reversedLasso_epigraph_reduction {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : EuclideanSpace ℝ n) :
    (⨅ w : ↥{w : EuclideanSpace ℝ n × EuclideanSpace ℝ m × ℝ |
        ‖w.2.1‖ ≤ w.2.2 ∧ w.2.2 = σ ∧
        (∀ j, -(w.1.ofLp j) ≤ x.ofLp j ∧ x.ofLp j ≤ w.1.ofLp j) ∧
        w.2.1 = WithLp.toLp 2 (A *ᵥ x.ofLp - b)},
      (((∑ j : n, w.1.1.ofLp j) +
        (δ / 4) * (‖x‖ ^ 2 + ‖w.1.1‖ ^ 2 + ‖w.1.2.1‖ ^ 2 + w.1.2.2 ^ 2) : ℝ) : EReal)) =
      (((∑ j : n, |x.ofLp j|) + (δ / 2) * ‖x‖ ^ 2 +
        (δ / 4) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - b)‖ ^ 2 + (δ / 4) * σ ^ 2 : ℝ) : EReal) +
        TauCeti.erealIndicator
          {y : EuclideanSpace ℝ n | ‖WithLp.toLp 2 (A *ᵥ y.ofLp - b)‖ ≤ σ} x := by
  set u : EuclideanSpace ℝ m := WithLp.toLp 2 (A *ᵥ x.ofLp - b)
  by_cases hfeas : ‖u‖ ≤ σ
  · rw [TauCeti.erealIndicator_of_mem (by simpa [u] using hfeas), add_zero]
    set t₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ |x.ofLp j|)
    have ht₀_norm : ‖t₀‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ sq_abs (x.ofLp j)
    let w₀ : ↥{w : EuclideanSpace ℝ n × EuclideanSpace ℝ m × ℝ |
        ‖w.2.1‖ ≤ w.2.2 ∧ w.2.2 = σ ∧
        (∀ j, -(w.1.ofLp j) ≤ x.ofLp j ∧ x.ofLp j ≤ w.1.ofLp j) ∧ w.2.1 = u} :=
      ⟨(t₀, u, σ), hfeas, rfl, fun j ↦ ⟨neg_abs_le (x.ofLp j), le_abs_self (x.ofLp j)⟩, rfl⟩
    have hmin : ∀ w : ↥{w : EuclideanSpace ℝ n × EuclideanSpace ℝ m × ℝ |
          ‖w.2.1‖ ≤ w.2.2 ∧ w.2.2 = σ ∧
          (∀ j, -(w.1.ofLp j) ≤ x.ofLp j ∧ x.ofLp j ≤ w.1.ofLp j) ∧ w.2.1 = u},
        (∑ j : n, w₀.1.1.ofLp j) +
          (δ / 4) * (‖x‖ ^ 2 + ‖w₀.1.1‖ ^ 2 + ‖w₀.1.2.1‖ ^ 2 + w₀.1.2.2 ^ 2) ≤
        (∑ j : n, w.1.1.ofLp j) +
          (δ / 4) * (‖x‖ ^ 2 + ‖w.1.1‖ ^ 2 + ‖w.1.2.1‖ ^ 2 + w.1.2.2 ^ 2) := fun w ↦ by
      obtain ⟨_, hv, ht, hu⟩ := w.2
      have habs : ∀ j : n, |x.ofLp j| ≤ w.1.1.ofLp j := fun j ↦ abs_le.mpr (ht j)
      have hl1 : ∑ j : n, |x.ofLp j| ≤ ∑ j : n, w.1.1.ofLp j :=
        Finset.sum_le_sum fun j _ ↦ habs j
      have ht_norm : ‖x‖ ^ 2 ≤ ‖w.1.1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_le_sum fun j _ ↦
          (sq_abs (x.ofLp j)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (habs j) 2)
      have hmul : (δ / 4) * (‖x‖ ^ 2 + ‖x‖ ^ 2 + ‖u‖ ^ 2 + σ ^ 2) ≤
          (δ / 4) * (‖x‖ ^ 2 + ‖w.1.1‖ ^ 2 + ‖u‖ ^ 2 + σ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hδ zero_le_four)
      change (∑ j : n, |x.ofLp j|) + (δ / 4) * (‖x‖ ^ 2 + ‖t₀‖ ^ 2 + ‖u‖ ^ 2 + σ ^ 2) ≤ _
      rw [ht₀_norm, hu, hv]; linarith
    rw [iInf_coe_eq_coe_of_isMin hmin, EReal.coe_eq_coe_iff]
    change (∑ j : n, |x.ofLp j|) + (δ / 4) * (‖x‖ ^ 2 + ‖t₀‖ ^ 2 + ‖u‖ ^ 2 + σ ^ 2) = _
    rw [ht₀_norm]; ring
  · rw [TauCeti.erealIndicator_of_notMem (by simpa [u] using hfeas), EReal.coe_add_top]
    exact eq_top_iff.mpr (le_iInf fun w ↦ False.elim (hfeas (by
      obtain ⟨hle, hv, _, hu⟩ := w.2; rwa [hu, hv] at hle)))

section BallQuadraticInf

section BallDefs
variable {H : Type*} [NormedAddCommGroup H]

/-- Exact optimal value of `inf_{‖y‖ ≤ σ} (⟪lam, y⟫_ℝ + (δ / 4) ‖y‖²)` (`0 < δ`, `0 ≤ σ`). -/
noncomputable def ballQuadDualVal (δ σ : ℝ) (lam : H) : ℝ :=
  if ‖lam‖ ≤ (δ / 2) * σ then -(1 / δ) * ‖lam‖ ^ 2 else (δ / 4) * σ ^ 2 - σ * ‖lam‖

/-- Definitional formula for `ballQuadDualVal`. -/
lemma ballQuadDualVal_def (δ σ : ℝ) (lam : H) : ballQuadDualVal δ σ lam =
    if ‖lam‖ ≤ (δ / 2) * σ then -(1 / δ) * ‖lam‖ ^ 2 else (δ / 4) * σ ^ 2 - σ * ‖lam‖ := rfl

@[simp, grind =]
theorem ballQuadDualVal_of_le (δ σ : ℝ) {lam : H} (h : ‖lam‖ ≤ (δ / 2) * σ) :
    ballQuadDualVal δ σ lam = -(1 / δ) * ‖lam‖ ^ 2 := by rw [ballQuadDualVal_def, ite_eq_left h]

theorem ballQuadDualVal_of_gt (δ σ : ℝ) {lam : H} (h : (δ / 2) * σ < ‖lam‖) :
    ballQuadDualVal δ σ lam = (δ / 4) * σ ^ 2 - σ * ‖lam‖ := by
  rw [ballQuadDualVal_def, ite_eq_right (not_le.mpr h)]

theorem ballQuadDualVal_of_ge {δ σ : ℝ} (hδ : 0 < δ) {lam : H} (h : (δ / 2) * σ ≤ ‖lam‖) :
    ballQuadDualVal δ σ lam = (δ / 4) * σ ^ 2 - σ * ‖lam‖ := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [ballQuadDualVal_of_le δ σ heq.symm.le, ← heq]; field_simp [hδ.ne']; ring
  · exact ballQuadDualVal_of_gt δ σ hlt

variable [NormedSpace ℝ H]

/-- Exact minimizer of `y ↦ ⟪lam, y⟫_ℝ + (δ / 4) ‖y‖²` over `Metric.closedBall (0 : H) σ`. -/
noncomputable def ballQuadMinVec (δ σ : ℝ) (lam : H) : H :=
  if ‖lam‖ ≤ (δ / 2) * σ then -(2 / δ) • lam else -(σ / ‖lam‖) • lam

/-- Definitional formula for `ballQuadMinVec`. -/
lemma ballQuadMinVec_def (δ σ : ℝ) (lam : H) : ballQuadMinVec δ σ lam =
    if ‖lam‖ ≤ (δ / 2) * σ then -(2 / δ) • lam else -(σ / ‖lam‖) • lam := rfl

@[simp, grind =]
theorem ballQuadMinVec_of_le (δ σ : ℝ) {lam : H} (h : ‖lam‖ ≤ (δ / 2) * σ) :
    ballQuadMinVec δ σ lam = -(2 / δ) • lam := by rw [ballQuadMinVec_def, ite_eq_left h]

theorem ballQuadMinVec_of_gt (δ σ : ℝ) {lam : H} (h : (δ / 2) * σ < ‖lam‖) :
    ballQuadMinVec δ σ lam = -(σ / ‖lam‖) • lam := by
  rw [ballQuadMinVec_def, ite_eq_right (not_le.mpr h)]
end BallDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ballQuad_gap_of_le {δ : ℝ} (hδ : 0 < δ) (lam y : H) :
    ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2 =
      -(1 / δ) * ‖lam‖ ^ 2 + (δ / 4) * ‖y - (-(2 / δ) • lam)‖ ^ 2 := by
  rw [show y - -(2 / δ) • lam = y + (2 / δ) • lam by simp [neg_smul], norm_add_sq_real,
    real_inner_smul_right, real_inner_comm y lam, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow]; field_simp [hδ.ne']; ring

private lemma ballQuad_val_and_gap_of_ge {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) {lam : H}
    (h : (δ / 2) * σ ≤ ‖lam‖) :
    let yStar : H := -(σ / ‖lam‖) • lam
    yStar ∈ Metric.closedBall (0 : H) σ ∧
      ⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2 = (δ / 4) * σ ^ 2 - σ * ‖lam‖ ∧
      ∀ y : H, ‖y‖ ≤ σ → (δ / 4) * σ ^ 2 - σ * ‖lam‖ + (δ / 4) * ‖y - yStar‖ ^ 2 ≤
        ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2 := by
  intro yStar
  have hlam_pos : 0 < ‖lam‖ := lt_of_lt_of_le (by positivity) h
  have hyStar_norm : ‖yStar‖ = σ := by
    rw [show yStar = -(σ / ‖lam‖) • lam from rfl, neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hσ.le hlam_pos.le), div_mul_cancel₀ _ hlam_pos.ne']
  have hlam_eq : lam = -(‖lam‖ / σ) • yStar := by
    rw [show yStar = -(σ / ‖lam‖) • lam from rfl, neg_smul, neg_smul, smul_neg, neg_neg, smul_smul]
    rw [show (‖lam‖ / σ) * (σ / ‖lam‖) = 1 by field_simp [hlam_pos.ne', hσ.ne'], one_smul]
  have hyStar_val : ⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2 = (δ / 4) * σ ^ 2 - σ * ‖lam‖ := by
    conv_lhs => rw [hlam_eq]
    rw [neg_smul, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hyStar_norm]
    field_simp [hσ.ne']; ring
  refine ⟨mem_closedBall_zero_iff.mpr hyStar_norm.le, hyStar_val, fun y hy ↦ ?_⟩
  have hsq : ‖y - yStar‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪yStar, y⟫_ℝ + σ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm y yStar, hyStar_norm]
  have hinner_diff : ⟪yStar, y - yStar⟫_ℝ =
      -(1 / 2) * ‖y - yStar‖ ^ 2 - (1 / 2) * (σ ^ 2 - ‖y‖ ^ 2) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hyStar_norm]; linarith
  have h1 : ⟪lam, y⟫_ℝ - ⟪lam, yStar⟫_ℝ = -(‖lam‖ / σ) * ⟪yStar, y - yStar⟫_ℝ := by
    rw [← inner_sub_right]; conv_lhs => rw [hlam_eq]
    rw [neg_smul, inner_neg_left, real_inner_smul_left]; ring
  have hobj_diff : (⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2) - (⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2) =
      (‖lam‖ / (2 * σ)) * ‖y - yStar‖ ^ 2 + (‖lam‖ / (2 * σ) - δ / 4) * (σ ^ 2 - ‖y‖ ^ 2) := by
    rw [show (⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2) - (⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2) =
        (⟪lam, y⟫_ℝ - ⟪lam, yStar⟫_ℝ) + (δ / 4) * (‖y‖ ^ 2 - ‖yStar‖ ^ 2) by ring,
      h1, hinner_diff, hyStar_norm]; ring
  have ht1 : (δ / 4) * ‖y - yStar‖ ^ 2 ≤ (‖lam‖ / (2 * σ)) * ‖y - yStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (by linarith)) (sq_nonneg _)
  have ht2 : 0 ≤ (‖lam‖ / (2 * σ) - δ / 4) * (σ ^ 2 - ‖y‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith)))
      (sub_nonneg.mpr (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg y), abs_of_nonneg hσ.le]; exact hy)))
  linarith

/-- Interior regime (`‖lam‖ ≤ (δ / 2) * σ`): `-(2 / δ) • lam` uniquely minimizes
`y ↦ ⟪lam, y⟫_ℝ + (δ / 4) ‖y‖²` on `Metric.closedBall 0 σ` with value `-(1 / δ) ‖lam‖²`. -/
theorem isUniqueMinOn_closedBall_quadLinear_of_le {δ σ : ℝ} (hδ : 0 < δ)
    {lam : H} (h : ‖lam‖ ≤ (δ / 2) * σ) :
    let yStar : H := -(2 / δ) • lam
    yStar ∈ Metric.closedBall (0 : H) σ ∧
      ⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2 = -(1 / δ) * ‖lam‖ ^ 2 ∧
      IsMinOn (fun y : H ↦ ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2) (Metric.closedBall 0 σ) yStar ∧
      ∀ y ∈ Metric.closedBall (0 : H) σ,
        IsMinOn (fun z : H ↦ ⟪lam, z⟫_ℝ + (δ / 4) * ‖z‖ ^ 2) (Metric.closedBall 0 σ) y →
          y = yStar := by
  intro yStar
  have hyStar_mem : yStar ∈ Metric.closedBall (0 : H) σ := by
    rw [mem_closedBall_zero_iff, show yStar = -(2 / δ) • lam from rfl, neg_smul, norm_neg,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 / δ) * ‖lam‖ ≤ (2 / δ) * ((δ / 2) * σ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = σ := by field_simp [hδ.ne']
  have hyStar_val : ⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2 = -(1 / δ) * ‖lam‖ ^ 2 := by
    rw [ballQuad_gap_of_le hδ lam yStar, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero]
  refine ⟨hyStar_mem, hyStar_val, fun y _ ↦ ?_, fun y _ hy_min ↦ ?_⟩
  · change ⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2 ≤ ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2
    rw [ballQuad_gap_of_le hδ lam y, hyStar_val]; exact le_add_of_nonneg_right (by positivity)
  · have hle : ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2 ≤ ⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2 :=
      hy_min hyStar_mem
    rw [ballQuad_gap_of_le hδ lam y, hyStar_val] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (a := δ / 4) (by linarith) (by positivity)) (sq_nonneg _))))

/-- Boundary regime (`(δ / 2) * σ ≤ ‖lam‖`): `-(σ / ‖lam‖) • lam` uniquely minimizes
`y ↦ ⟪lam, y⟫_ℝ + (δ / 4) ‖y‖²` on `Metric.closedBall 0 σ` with value `(δ / 4) σ² - σ ‖lam‖`. -/
theorem isUniqueMinOn_closedBall_quadLinear_of_ge {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ)
    {lam : H} (h : (δ / 2) * σ ≤ ‖lam‖) :
    let yStar : H := -(σ / ‖lam‖) • lam
    yStar ∈ Metric.closedBall (0 : H) σ ∧
      ⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2 = (δ / 4) * σ ^ 2 - σ * ‖lam‖ ∧
      IsMinOn (fun y : H ↦ ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2) (Metric.closedBall 0 σ) yStar ∧
      ∀ y ∈ Metric.closedBall (0 : H) σ,
        IsMinOn (fun z : H ↦ ⟪lam, z⟫_ℝ + (δ / 4) * ‖z‖ ^ 2) (Metric.closedBall 0 σ) y →
          y = yStar := by
  intro yStar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hyStar0 : yStar = 0 := by simp [yStar]
    have hball0 : ∀ y ∈ Metric.closedBall (0 : H) 0, y = 0 := fun y hy ↦ by
      simpa only [mem_closedBall_zero_iff, norm_le_zero_iff] using hy
    refine ⟨by simp [hyStar0], by simp [hyStar0], fun y hy ↦ by simp [hball0 y hy, hyStar0],
      fun y hy _ ↦ by rw [hball0 y hy, hyStar0]⟩
  · obtain ⟨hyStar_mem, hyStar_val, hgap⟩ := ballQuad_val_and_gap_of_ge hδ hσ_pos h
    refine ⟨hyStar_mem, hyStar_val, fun y hy ↦ ?_, fun y hy hy_min ↦ ?_⟩
    · change ⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2 ≤ ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2
      have hg := hgap y (mem_closedBall_zero_iff.mp hy)
      rw [hyStar_val]; exact le_trans (le_add_of_nonneg_right (by positivity)) hg
    · have hle : ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2 ≤ ⟪lam, yStar⟫_ℝ + (δ / 4) * ‖yStar‖ ^ 2 :=
        hy_min hyStar_mem
      have hg := hgap y (mem_closedBall_zero_iff.mp hy); rw [hyStar_val] at hle
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_right (a := δ / 4) (by linarith) (by positivity)) (sq_nonneg _))))

/-- Exact `IsLeast` characterization of the ball-constrained quadratic infimum (`0 < δ`,
`0 ≤ σ`). -/
theorem isLeast_closedBall_quadLinear {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (lam : H) :
    IsLeast ((fun y : H ↦ ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2) '' Metric.closedBall 0 σ)
      (ballQuadDualVal δ σ lam) := by
  rcases le_or_gt ‖lam‖ ((δ / 2) * σ) with hle | hlt
  · obtain ⟨hmem, hval, hmin, _⟩ := isUniqueMinOn_closedBall_quadLinear_of_le hδ hle
    rw [ballQuadDualVal_of_le δ σ hle]
    exact ⟨⟨-(2 / δ) • lam, hmem, hval⟩, by rintro _ ⟨y, hy, rfl⟩; rw [← hval]; exact hmin hy⟩
  · obtain ⟨hmem, hval, hmin, _⟩ := isUniqueMinOn_closedBall_quadLinear_of_ge hδ hσ hlt.le
    rw [ballQuadDualVal_of_gt δ σ hlt]
    exact ⟨⟨-(σ / ‖lam‖) • lam, hmem, hval⟩, by rintro _ ⟨y, hy, rfl⟩; rw [← hval]; exact hmin hy⟩

/-- `EReal` infimum formula for the ball-constrained quadratic subproblem (`0 < δ`, `0 ≤ σ`). -/
theorem iInf_closedBall_quadLinear {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (lam : H) :
    (⨅ y : ↥(Metric.closedBall (0 : H) σ),
        ((⟪lam, y.1⟫_ℝ + (δ / 4) * ‖y.1‖ ^ 2 : ℝ) : EReal)) =
      (ballQuadDualVal δ σ lam : EReal) := by
  rcases le_or_gt ‖lam‖ ((δ / 2) * σ) with hle | hlt
  · obtain ⟨hmem, hval, hmin, _⟩ := isUniqueMinOn_closedBall_quadLinear_of_le hδ hle
    rw [ballQuadDualVal_of_le δ σ hle, ← hval]
    exact iInf_coe_eq_coe_of_isMin (x₀ := (⟨-(2 / δ) • lam, hmem⟩ : ↥(Metric.closedBall (0 : H) σ)))
      fun y ↦ hmin y.2
  · obtain ⟨hmem, hval, hmin, _⟩ := isUniqueMinOn_closedBall_quadLinear_of_ge hδ hσ hlt.le
    rw [ballQuadDualVal_of_gt δ σ hlt, ← hval]
    exact iInf_coe_eq_coe_of_isMin
      (x₀ := (⟨-(σ / ‖lam‖) • lam, hmem⟩ : ↥(Metric.closedBall (0 : H) σ))) fun y ↦ hmin y.2

end BallQuadraticInf

section ColumnPartitionReversedLasso

variable {P m : Type*} [Fintype P] [Fintype m] {n_p : P → Type*} [∀ p, Fintype (n_p p)]

/-- Lagrangian dual maximization objective of regularized Reversed Lasso. -/
noncomputable def reversedLassoDualMaxObj (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (σ δ : ℝ) (lam : EuclideanSpace ℝ m) : EReal :=
  ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) + (⨅ y : ↥(Metric.closedBall (0 : EuclideanSpace ℝ m) σ),
      ((⟪lam, y.1⟫_ℝ + (δ / 4) * ‖y.1‖ ^ 2 : ℝ) : EReal)) +
    ⨅ x : (∀ p : P, EuclideanSpace ℝ (n_p p)),
      ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
        lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal)

/-- Definitional formula for `reversedLassoDualMaxObj`. -/
lemma reversedLassoDualMaxObj_def (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (σ δ : ℝ) (lam : EuclideanSpace ℝ m) :
    reversedLassoDualMaxObj A_p b σ δ lam = ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
      (⨅ y : ↥(Metric.closedBall (0 : EuclideanSpace ℝ m) σ),
        ((⟪lam, y.1⟫_ℝ + (δ / 4) * ‖y.1‖ ^ 2 : ℝ) : EReal)) +
      ⨅ x : (∀ p : P, EuclideanSpace ℝ (n_p p)),
        ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
          lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal) := rfl

/-- Repaired node-$p$ objective `h_p⋆(A_pᵀ λ) - (1 / P) ballQuadDualVal δ σ λ - (1 / P) bᵀ λ`
in the distributed Reversed Lasso dual minimization formulation. -/
noncomputable def reversedLassoDualNodeObj (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (σ δ : ℝ) (p : P) (lam : EuclideanSpace ℝ m) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (n_p p))) (l1QuadObj 1 δ)
      (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) -
    (((1 / (Fintype.card P : ℝ)) * ballQuadDualVal δ σ lam : ℝ) : EReal) -
    (((1 / (Fintype.card P : ℝ)) * (b ⬝ᵥ lam.ofLp) : ℝ) : EReal)

/-- Definitional formula for `reversedLassoDualNodeObj`. -/
lemma reversedLassoDualNodeObj_def (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (σ δ : ℝ) (p : P) (lam : EuclideanSpace ℝ m) :
    reversedLassoDualNodeObj A_p b σ δ p lam =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (n_p p))) (l1QuadObj 1 δ)
          (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) -
        (((1 / (Fintype.card P : ℝ)) * ballQuadDualVal δ σ lam : ℝ) : EReal) -
        (((1 / (Fintype.card P : ℝ)) * (b ⬝ᵥ lam.ofLp) : ℝ) : EReal) := rfl

/-- Exact equivalence between `reversedLassoDualMaxObj` and the negative of the repaired sum
`∑ p, reversedLassoDualNodeObj`. -/
theorem reversedLassoDualMaxObj_eq_neg_sum [Nonempty P] (A_p : ∀ p : P, Matrix m (n_p p) ℝ)
    (b : m → ℝ) {σ δ : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ) (lam : EuclideanSpace ℝ m) :
    reversedLassoDualMaxObj A_p b σ δ lam =
      -∑ p : P, reversedLassoDualNodeObj A_p b σ δ p lam := by
  rw [reversedLassoDualMaxObj_def, iInf_closedBall_quadLinear hδ hσ lam]
  have hinf := iInf_l1Quad_block_sub_inner A_p zero_le_one hδ lam
  simp only [one_mul] at hinf; rw [hinf, ← EReal.coe_add, ← EReal.coe_add]
  have hrhs : (∑ p : P, reversedLassoDualNodeObj A_p b σ δ p lam) =
      ((∑ p : P, ((1 / (2 * δ)) * ∑ j, (max 0 (|((A_p p)ᵀ *ᵥ lam.ofLp) j| - 1)) ^ 2 -
        (1 / (Fintype.card P : ℝ)) * ballQuadDualVal δ σ lam -
        (1 / (Fintype.card P : ℝ)) * (b ⬝ᵥ lam.ofLp)) : ℝ) : EReal) := by
    rw [← coe_finset_sum_ereal]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [reversedLassoDualNodeObj_def, fenchelConjugate_l1QuadObj_one hδ, ← EReal.coe_sub,
        ← EReal.coe_sub]
  rw [hrhs, ← EReal.coe_neg, EReal.coe_eq_coe_iff, sum_sub_div_card, sum_sub_div_card]; ring

/-- Weak duality for regularized Reversed Lasso. -/
theorem reversedLasso_weak_duality (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (σ δ : ℝ) {x : ∀ p : P, EuclideanSpace ℝ (n_p p)}
    (hx : ‖WithLp.toLp 2 ((∑ p : P, A_p p *ᵥ (x p).ofLp) - b)‖ ≤ σ)
    (lam : EuclideanSpace ℝ m) :
    reversedLassoDualMaxObj A_p b σ δ lam ≤
      ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) +
        (δ / 4) * ‖WithLp.toLp 2 ((∑ p : P, A_p p *ᵥ (x p).ofLp) - b)‖ ^ 2 : ℝ) : EReal) := by
  set y : EuclideanSpace ℝ m := WithLp.toLp 2 ((∑ p : P, A_p p *ᵥ (x p).ofLp) - b)
  have hle_y := iInf_le (fun y' : ↥(Metric.closedBall (0 : EuclideanSpace ℝ m) σ) ↦
    ((⟪lam, y'.1⟫_ℝ + (δ / 4) * ‖y'.1‖ ^ 2 : ℝ) : EReal)) ⟨y, mem_closedBall_zero_iff.mpr hx⟩
  have hle_x := iInf_le (fun x' : (∀ p : P, EuclideanSpace ℝ (n_p p)) ↦
    ((∑ p : P, (∑ j, |(x' p).ofLp j| + (δ / 2) * ∑ j, (x' p).ofLp j ^ 2) -
      lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x' p).ofLp : ℝ) : EReal)) x
  rw [reversedLassoDualMaxObj_def]
  calc
    ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) + _ + _ ≤ ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
        ((⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2 : ℝ) : EReal) +
        ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) -
          lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal) :=
      add_le_add (add_le_add le_rfl hle_y) hle_x
    _ = ((∑ p : P, (∑ j, |(x p).ofLp j| + (δ / 2) * ∑ j, (x p).ofLp j ^ 2) +
          (δ / 4) * ‖y‖ ^ 2 : ℝ) : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff,
          inner_toLp_sub_sum_mulVec A_p b x lam]; ring

/-- Counterexample for the ball-constrained quadratic infimum discrepancy in Reversed Lasso
(`H = ℝ`, `σ = 1 > 0`, `δ = 4 > 0`, `lam = 1`). -/
theorem reversedLasso_inner_inf_counterexample :
    let σ : ℝ := 1; let δ : ℝ := 4
    let obj : ℝ → ℝ → ℝ := fun lam y ↦ ⟪lam, y⟫_ℝ + (δ / 4) * ‖y‖ ^ 2
    (0 < σ ∧ 0 < δ) ∧
      IsLeast (obj 1 '' Metric.closedBall (0 : ℝ) σ) (-1 / 4 : ℝ) ∧
      IsMinOn (obj 1) (Metric.closedBall (0 : ℝ) σ) (-1 / 2 : ℝ) ∧
      (∀ y ∈ Metric.closedBall (0 : ℝ) σ,
        IsMinOn (obj 1) (Metric.closedBall (0 : ℝ) σ) y → y = (-1 / 2 : ℝ)) ∧
      (-1 / 4 : ℝ) ≠ (δ / 2) * σ ^ 2 - σ * |1| ∧
      (-1 / 4 : ℝ) ≠ (δ / 4) * σ ^ 2 - σ * |1| ∧ (-1 / 4 : ℝ) ≠ -σ * |1| ∧
      IsLeast (obj 0 '' Metric.closedBall (0 : ℝ) σ) (0 : ℝ) ∧
      ((-1 / 4 : ℝ) - (0 : ℝ) ≠ (-σ * |1|) - (-σ * |0|)) := by
  intro σ δ obj
  have hσ : (0 : ℝ) < σ := by norm_num
  have hδ : (0 : ℝ) < δ := by norm_num
  have h1 : ‖(1 : ℝ)‖ ≤ (δ / 2) * σ := by norm_num [δ, σ]
  have h0 : ‖(0 : ℝ)‖ ≤ (δ / 2) * σ := by norm_num [δ, σ]
  have hmin1 := isUniqueMinOn_closedBall_quadLinear_of_le hδ h1
  have hleast1 := isLeast_closedBall_quadLinear hδ hσ.le (1 : ℝ)
  have hleast0 := isLeast_closedBall_quadLinear hδ hσ.le (0 : ℝ)
  rw [ballQuadDualVal_of_le δ σ h1] at hleast1; rw [ballQuadDualVal_of_le δ σ h0] at hleast0
  rw [show -(2 / δ) • (1 : ℝ) = (-1 / 2 : ℝ) by norm_num [δ]] at hmin1
  rw [show -(1 / δ) * ‖(1 : ℝ)‖ ^ 2 = (-1 / 4 : ℝ) by norm_num [δ]] at hleast1
  rw [show -(1 / δ) * ‖(0 : ℝ)‖ ^ 2 = (0 : ℝ) by norm_num [δ]] at hleast0
  refine ⟨⟨hσ, hδ⟩, hleast1, hmin1.2.2.1, hmin1.2.2.2, ?_, ?_, ?_, hleast0, ?_⟩ <;> norm_num

end ColumnPartitionReversedLasso

end ColumnPartitionReversedLassoDual

/-! ### 6. Column-Partition Lasso Epigraph Reduction and Dual (Chapter 3 §3.2) -/

section ColumnPartitionLassoDual

/-- Scalar epigraph elimination identity for regularized Lasso (`0 < δ`, `0 ≤ a`):
`⨅ (v : ℝ) (_ : a ≤ v), (v + (δ / 4) * v ^ 2) = a + (δ / 4) * a ^ 2`. -/
theorem iInf_quad_add_self_of_le {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) :
    (⨅ (v : ℝ) (_ : a ≤ v), ((v + (δ / 4) * v ^ 2 : ℝ) : EReal)) =
      ((a + (δ / 4) * a ^ 2 : ℝ) : EReal) := by
  refine le_antisymm (iInf₂_le a le_rfl) (le_iInf₂ fun v hv ↦ EReal.coe_le_coe_iff.mpr ?_)
  have hsq : a ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ ha hv 2
  have hmul : (δ / 4) * a ^ 2 ≤ (δ / 4) * v ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (div_nonneg hδ.le zero_le_four)
  linarith

/-- Conic epigraph reduction for regularized Lasso (`0 < δ`): eliminating `t = γ`, `u = Ax - b`,
and `‖u‖ ≤ v` from `v + (δ / 4) (‖x‖² + t² + ‖u‖² + v²)` yields
`‖Ax - b‖ + (δ / 2) ‖Ax - b‖² + (δ / 4) ‖x‖² + (δ / 4) γ²` on `{x | ‖x‖₁ ≤ γ}` and `⊤`
outside. -/
theorem lasso_epigraph_reduction {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ n) :
    (⨅ w : ↥{w : ℝ × EuclideanSpace ℝ m × ℝ |
        ‖w.2.1‖ ≤ w.2.2 ∧ (∑ j : n, |x.ofLp j|) ≤ w.1 ∧
        w.2.1 = WithLp.toLp 2 (A *ᵥ x.ofLp - b) ∧ w.1 = γ},
      ((w.1.2.2 + (δ / 4) * (‖x‖ ^ 2 + w.1.1 ^ 2 + ‖w.1.2.1‖ ^ 2 + w.1.2.2 ^ 2) : ℝ) : EReal)) =
      ((‖WithLp.toLp 2 (A *ᵥ x.ofLp - b)‖ +
          (δ / 2) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - b)‖ ^ 2 +
          (δ / 4) * ‖x‖ ^ 2 + (δ / 4) * γ ^ 2 : ℝ) : EReal) +
        TauCeti.erealIndicator {y : EuclideanSpace ℝ n | ∑ j : n, |y.ofLp j| ≤ γ} x := by
  set u : EuclideanSpace ℝ m := WithLp.toLp 2 (A *ᵥ x.ofLp - b)
  by_cases hfeas : ∑ j : n, |x.ofLp j| ≤ γ
  · rw [TauCeti.erealIndicator_of_mem (by simpa using hfeas), add_zero]
    let w₀ : ↥{w : ℝ × EuclideanSpace ℝ m × ℝ |
        ‖w.2.1‖ ≤ w.2.2 ∧ (∑ j : n, |x.ofLp j|) ≤ w.1 ∧ w.2.1 = u ∧ w.1 = γ} :=
      ⟨(γ, u, ‖u‖), le_rfl, hfeas, rfl, rfl⟩
    have hmin : ∀ w : ↥{w : ℝ × EuclideanSpace ℝ m × ℝ |
          ‖w.2.1‖ ≤ w.2.2 ∧ (∑ j : n, |x.ofLp j|) ≤ w.1 ∧ w.2.1 = u ∧ w.1 = γ},
        w₀.1.2.2 + (δ / 4) * (‖x‖ ^ 2 + w₀.1.1 ^ 2 + ‖w₀.1.2.1‖ ^ 2 + w₀.1.2.2 ^ 2) ≤
        w.1.2.2 + (δ / 4) * (‖x‖ ^ 2 + w.1.1 ^ 2 + ‖w.1.2.1‖ ^ 2 + w.1.2.2 ^ 2) := fun w ↦ by
      obtain ⟨hv, _, hu, ht⟩ := w.2
      have hv' : ‖u‖ ≤ w.1.2.2 := by rwa [hu] at hv
      have hv_inf : ((‖u‖ + (δ / 4) * ‖u‖ ^ 2 : ℝ) : EReal) ≤
          ((w.1.2.2 + (δ / 4) * w.1.2.2 ^ 2 : ℝ) : EReal) := by
        rw [← iInf_quad_add_self_of_le hδ (norm_nonneg u)]
        exact iInf₂_le w.1.2.2 hv'
      rw [EReal.coe_le_coe_iff] at hv_inf
      change ‖u‖ + (δ / 4) * (‖x‖ ^ 2 + γ ^ 2 + ‖u‖ ^ 2 + ‖u‖ ^ 2) ≤ _
      rw [hu, ht]; linarith
    rw [iInf_coe_eq_coe_of_isMin hmin, EReal.coe_eq_coe_iff]
    change ‖u‖ + (δ / 4) * (‖x‖ ^ 2 + γ ^ 2 + ‖u‖ ^ 2 + ‖u‖ ^ 2) = _; ring
  · rw [TauCeti.erealIndicator_of_notMem (by simpa using hfeas), EReal.coe_add_top]
    exact eq_top_iff.mpr (le_iInf fun w ↦ False.elim (hfeas (by
      obtain ⟨_, hl1, _, ht⟩ := w.2; rwa [ht] at hl1)))

variable {P m : Type*} [Fintype P] [Fintype m] {n_p : P → Type*} [∀ p, Fintype (n_p p)]

/-- Lagrangian dual maximization objective of regularized Lasso. -/
noncomputable def lassoDualMaxObj (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (γ δ : ℝ) (lam : EuclideanSpace ℝ m) (μ : ℝ) : EReal :=
  ((b ⬝ᵥ lam.ofLp - γ * μ : ℝ) : EReal) +
    (⨅ y : EuclideanSpace ℝ m, ((‖y‖ + (δ / 2) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ : ℝ) : EReal)) +
    ⨅ x : (∀ p : P, EuclideanSpace ℝ (n_p p)),
      ((∑ p : P, (μ * ∑ j, |(x p).ofLp j| + (δ / 4) * ∑ j, (x p).ofLp j ^ 2) -
        lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal)

/-- Definitional formula for `lassoDualMaxObj`. -/
lemma lassoDualMaxObj_def (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (γ δ : ℝ) (lam : EuclideanSpace ℝ m) (μ : ℝ) :
    lassoDualMaxObj A_p b γ δ lam μ = ((b ⬝ᵥ lam.ofLp - γ * μ : ℝ) : EReal) +
      (⨅ y : EuclideanSpace ℝ m, ((‖y‖ + (δ / 2) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ : ℝ) : EReal)) +
      ⨅ x : (∀ p : P, EuclideanSpace ℝ (n_p p)),
        ((∑ p : P, (μ * ∑ j, |(x p).ofLp j| + (δ / 4) * ∑ j, (x p).ofLp j ^ 2) -
          lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal) := rfl

/-- Node-$p$ objective `(1/P)(γ μ - bᵀ λ + g⋆(-λ)) + l_p(A_pᵀ λ, μ) + ι_{μ ≥ 0}(μ)` in the
distributed Lasso dual minimization formulation, where `g = l2QuadObj δ` and
`l_p(η, μ) = fenchelConjugate (innerₗ _) (l1QuadObj μ (δ / 2)) η`. -/
noncomputable def lassoDualNodeObj (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (γ δ : ℝ) (p : P) (lam : EuclideanSpace ℝ m) (μ : ℝ) : EReal :=
  ((1 / (Fintype.card P : ℝ) : ℝ) : EReal) *
      (((γ * μ - b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ m)) (l2QuadObj δ) (-lam)) +
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (n_p p))) (l1QuadObj μ (δ / 2))
      (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) +
    TauCeti.erealIndicator {μ' : ℝ | 0 ≤ μ'} μ

/-- Definitional formula for `lassoDualNodeObj`. -/
lemma lassoDualNodeObj_def (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (γ δ : ℝ) (p : P) (lam : EuclideanSpace ℝ m) (μ : ℝ) :
    lassoDualNodeObj A_p b γ δ p lam μ =
      ((1 / (Fintype.card P : ℝ) : ℝ) : EReal) *
          (((γ * μ - b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
            TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ m)) (l2QuadObj δ) (-lam)) +
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (n_p p))) (l1QuadObj μ (δ / 2))
          (WithLp.toLp 2 ((A_p p)ᵀ *ᵥ lam.ofLp)) +
        TauCeti.erealIndicator {μ' : ℝ | 0 ≤ μ'} μ := rfl

private lemma iInf_l2Quad_add_inner {δ : ℝ} (hδ : 0 < δ) (lam : EuclideanSpace ℝ m) :
    (⨅ y : EuclideanSpace ℝ m, ((‖y‖ + (δ / 2) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ : ℝ) : EReal)) =
      ((-(if ‖-lam‖ ≤ 1 then (0 : ℝ) else
        (1 / (2 * δ)) * (‖-lam‖ ^ 2 - 2 * ‖-lam‖ + 1)) : ℝ) : EReal) := by
  have hmax := isMaxOn_univ_iff.mp (isUniqueMax_l2QuadObj hδ (-lam)).1
  have hmin : ∀ y : EuclideanSpace ℝ m,
      ‖l2ShrinkVec δ (-lam)‖ + (δ / 2) * ‖l2ShrinkVec δ (-lam)‖ ^ 2 +
        ⟪lam, l2ShrinkVec δ (-lam)⟫_ℝ ≤
      ‖y‖ + (δ / 2) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ := fun y ↦ by
    have hy := hmax y
    rw [inner_neg_left, inner_neg_left] at hy; linarith
  rw [iInf_coe_eq_coe_of_isMin hmin, EReal.coe_eq_coe_iff]
  have hev := l2QuadObj_eval_l2ShrinkVec hδ (-lam)
  rw [inner_neg_left] at hev; linarith

/-- Exact equivalence between `lassoDualMaxObj` and the negative of `∑ p, lassoDualNodeObj` for
`0 ≤ μ` and `0 < δ`. -/
theorem lassoDualMaxObj_eq_neg_sum [Nonempty P] (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ)
    (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (lam : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 ≤ μ) :
    lassoDualMaxObj A_p b γ δ lam μ = -∑ p : P, lassoDualNodeObj A_p b γ δ p lam μ := by
  have hcard : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set gVal : ℝ := if ‖-lam‖ ≤ 1 then 0 else (1 / (2 * δ)) * (‖-lam‖ ^ 2 - 2 * ‖-lam‖ + 1)
  have hg : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ m)) (l2QuadObj δ) (-lam) =
      (gVal : EReal) := by
    rw [fenchelConjugate_l2QuadObj hδ (-lam)]; dsimp only [gVal]; split_ifs <;> rfl
  have hinf_x := iInf_l1Quad_block_sub_inner A_p hμ (half_pos hδ) lam
  have hq : (δ / 2) / 2 = δ / 4 := by ring
  rw [hq] at hinf_x
  rw [lassoDualMaxObj_def, iInf_l2Quad_add_inner hδ lam, hinf_x, ← EReal.coe_add, ← EReal.coe_add]
  have hrhs : (∑ p : P, lassoDualNodeObj A_p b γ δ p lam μ) =
      ((∑ p : P, ((1 / (Fintype.card P : ℝ)) * (γ * μ - b ⬝ᵥ lam.ofLp + gVal) +
        (1 / (2 * (δ / 2))) * ∑ j, (max 0 (|((A_p p)ᵀ *ᵥ lam.ofLp) j| - μ)) ^ 2) : ℝ) :
        EReal) := by
    rw [← coe_finset_sum_ereal]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [lassoDualNodeObj_def, hg, fenchelConjugate_l1QuadObj hμ (half_pos hδ),
        TauCeti.erealIndicator_of_mem (by simpa using hμ), add_zero, ← EReal.coe_add,
        ← EReal.coe_mul, ← EReal.coe_add]
  rw [hrhs, ← EReal.coe_neg, EReal.coe_eq_coe_iff, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card P : ℝ) * ((1 / (Fintype.card P : ℝ)) * (γ * μ - b ⬝ᵥ lam.ofLp + gVal)) =
      γ * μ - b ⬝ᵥ lam.ofLp + gVal by field_simp [hcard]]
  ring

/-- Weak duality for regularized Lasso (`∑ p, ‖x_p‖₁ ≤ γ` and `0 ≤ μ`). -/
theorem lasso_weak_duality (A_p : ∀ p : P, Matrix m (n_p p) ℝ) (b : m → ℝ) (γ δ : ℝ)
    {x : ∀ p : P, EuclideanSpace ℝ (n_p p)}
    (hx : ∑ p : P, ∑ j, |(x p).ofLp j| ≤ γ)
    (lam : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 ≤ μ) :
    lassoDualMaxObj A_p b γ δ lam μ ≤
      ((‖WithLp.toLp 2 ((∑ p : P, A_p p *ᵥ (x p).ofLp) - b)‖ +
        (δ / 2) * ‖WithLp.toLp 2 ((∑ p : P, A_p p *ᵥ (x p).ofLp) - b)‖ ^ 2 +
        (δ / 4) * ∑ p : P, ∑ j, (x p).ofLp j ^ 2 : ℝ) : EReal) := by
  set y : EuclideanSpace ℝ m := WithLp.toLp 2 ((∑ p : P, A_p p *ᵥ (x p).ofLp) - b)
  have hle_y := iInf_le (fun y' : EuclideanSpace ℝ m ↦
    ((‖y'‖ + (δ / 2) * ‖y'‖ ^ 2 + ⟪lam, y'⟫_ℝ : ℝ) : EReal)) y
  have hle_x := iInf_le (fun x' : (∀ p : P, EuclideanSpace ℝ (n_p p)) ↦
    ((∑ p : P, (μ * ∑ j, |(x' p).ofLp j| + (δ / 4) * ∑ j, (x' p).ofLp j ^ 2) -
      lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x' p).ofLp : ℝ) : EReal)) x
  rw [lassoDualMaxObj_def]
  calc
    ((b ⬝ᵥ lam.ofLp - γ * μ : ℝ) : EReal) + _ + _ ≤ ((b ⬝ᵥ lam.ofLp - γ * μ : ℝ) : EReal) +
        ((‖y‖ + (δ / 2) * ‖y‖ ^ 2 + ⟪lam, y⟫_ℝ : ℝ) : EReal) +
        ((∑ p : P, (μ * ∑ j, |(x p).ofLp j| + (δ / 4) * ∑ j, (x p).ofLp j ^ 2) -
          lam.ofLp ⬝ᵥ ∑ p : P, A_p p *ᵥ (x p).ofLp : ℝ) : EReal) :=
      add_le_add (add_le_add le_rfl hle_y) hle_x
    _ ≤ ((‖y‖ + (δ / 2) * ‖y‖ ^ 2 + (δ / 4) * ∑ p : P, ∑ j, (x p).ofLp j ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        inner_toLp_sub_sum_mulVec A_p b x lam, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have hμx : μ * (∑ p : P, ∑ j, |(x p).ofLp j|) ≤ μ * γ :=
        mul_le_mul_of_nonneg_left hx hμ
      linarith

end ColumnPartitionLassoDual

end Papers.arxiv_1312_0263
