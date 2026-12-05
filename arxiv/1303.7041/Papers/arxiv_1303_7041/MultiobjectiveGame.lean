module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "The core of the games
   with fractional linear utility functions", arXiv:1303.7041v1,
   https://arxiv.org/abs/1303.7041. Original paper copyright (c) 2013 Monica Patriche,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1303_7041.CooperativeCore
public import Papers.arxiv_1303_7041.SingleObjective
public import Papers.arxiv_1303_7041.MultiobjectiveDuality

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Real

/-!
# Multiobjective Fractional Linear Production Games and Stable Outcomes

Formalization of Section 3 of Monica Patriche, *"The core of the games with fractional linear
utility functions"* (`arXiv:1303.7041v1`, CC BY 3.0), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on `CooperativeCore`, `SingleObjective`, and
`MultiobjectiveDuality`:

1. **Multiobjective fractional production model & Chakraborty–Gupta feasibility**: `multiFracObj`,
   `posNumIndexSet`, `nonposNumIndexSet`, `chakrabortyGuptaSet`,
   `chakrabortyGupta_multiQuotSet_nonempty_and_convex`, `multiObjImage`, convexity, monotonicity,
   and compactness.
2. **Multiobjective cooperative game, balancedness, and non-superadditivity**: `multiObjProdGame`,
   balancedness (`multiObjProdGame_isBalancedSetGame`), and non-superadditivity
   (`exists_multiObjProdGame_balanced_and_not_superadditive`).
3. **Augmented MOLP block system, stable outcome theorem, and Note 4**:
   `multiPrimalBlockMatrix`, `multiPrimalObjMatrix`, `multiPrimalRhs`,
   `exists_isMolpDualParetoOpt_multiProd`, `multiEqualDualAlloc`,
   `multiEqualDualAlloc_mem_stableOutcomeSet`,
   `multiEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg`, and compiling counterexamples
   `exists_dualParetoOpt_first_col_not_mem_stableOutcomeSet` and
   `exists_dualParetoOpt_neg_coord_under_posNumIndexSet_eq_univ`.
4. **Joint `Fin 3` benchmark**: `exists_joint_multiObj_benchmark_fin3`.

## Source correspondence (`main.tex`, `arXiv:1303.7041v1`)

- Section 3.1 (lines 496–575, 606–616): `multiFracObj`, `posNumIndexSet`, `nonposNumIndexSet`,
  `chakrabortyGuptaSet`, `chakrabortyGupta_multiQuotSet_nonempty_and_convex`, `multiObjImage`.
- Section 3.2 (lines 576–674): `multiObjProdGame`, `multiObjProdGame_isBalancedSetGame`,
  `exists_multiObjProdGame_balanced_and_not_superadditive`.
- Section 3.2 (lines 733–812): `multiPrimalBlockMatrix`, `multiPrimalObjMatrix`, `multiPrimalRhs`,
  `multiEqualDualAlloc`, `multiEqualDualAlloc_mem_stableOutcomeSet`.

## Formalization notes

4. **Stable-outcome formula and omitted nonnegativity hypothesis** (Section 3.2, lines 735–811):
   the source statement defines `u_{ik} = (1/n) * ω^*_{k1}` using only the first column of the dual
   matrix `ω^*` instead of `(ω^* b')_k = ∑_{j ∈ I} ω^*_{k j}`, and assumes `0 ≤ ω^* b'` without
   requiring `0 ≤ N_k(x)` everywhere (`I^C = ∅` permits negative dual objective entries). Both
   discrepancies are exhibited in `exists_dualParetoOpt_first_col_not_mem_stableOutcomeSet` and
   `exists_dualParetoOpt_neg_coord_under_posNumIndexSet_eq_univ`, and repaired in
   `multiEqualDualAlloc_mem_stableOutcomeSet` and
   `multiEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1303_7041

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

/-! ### 1. Multiobjective fractional linear production model and Chakraborty–Gupta feasibility -/

section MultiobjectiveProductionModel

/-- Vector-valued fractional linear objective `F(x) = (k ↦ (c k ⬝ᵥ x + c₀ k) / (d k ⬝ᵥ x + d₀ k))`
of the multiobjective production problem. -/
noncomputable def multiFracObj {r p : Type*} [Fintype p] (c : r → p → ℝ) (c₀ : r → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) (x : p → ℝ) : r → ℝ :=
  fun k ↦ fracObj (c k) (c₀ k) (d k) (d₀ k) x

/-- Definitional equality for `multiFracObj`. -/
theorem multiFracObj_def {r p : Type*} [Fintype p] (c : r → p → ℝ) (c₀ : r → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) (x : p → ℝ) :
    multiFracObj c c₀ d d₀ x = fun k ↦ fracObj (c k) (c₀ k) (d k) (d₀ k) x := rfl

/-- Coordinatewise evaluation formula for `multiFracObj`. -/
@[simp, grind =]
theorem multiFracObj_apply {r p : Type*} [Fintype p] (c : r → p → ℝ) (c₀ : r → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) (x : p → ℝ) (k : r) :
    multiFracObj c c₀ d d₀ x k = fracObj (c k) (c₀ k) (d k) (d₀ k) x := rfl

/-- Index set `I = {k | ∃ x ∈ D, 0 ≤ fracNum (c k) (c₀ k) x}` of objectives attaining a
nonnegative numerator somewhere on `D`. -/
def posNumIndexSet {r p : Type*} [Fintype p] (D : Set (p → ℝ)) (c : r → p → ℝ)
    (c₀ : r → ℝ) : Set r :=
  {k | ∃ x ∈ D, 0 ≤ fracNum (c k) (c₀ k) x}

/-- Definitional equality for `posNumIndexSet`. -/
theorem posNumIndexSet_def {r p : Type*} [Fintype p] (D : Set (p → ℝ)) (c : r → p → ℝ)
    (c₀ : r → ℝ) :
    posNumIndexSet D c c₀ = {k | ∃ x ∈ D, 0 ≤ fracNum (c k) (c₀ k) x} := rfl

/-- Membership characterization for `posNumIndexSet`. -/
@[simp, grind =]
theorem mem_posNumIndexSet_iff {r p : Type*} [Fintype p] {D : Set (p → ℝ)} {c : r → p → ℝ}
    {c₀ : r → ℝ} {k : r} :
    k ∈ posNumIndexSet D c c₀ ↔ ∃ x ∈ D, 0 ≤ fracNum (c k) (c₀ k) x := .rfl

/-- Index set `I^C = {k | ∀ x ∈ D, fracNum (c k) (c₀ k) x ≤ 0}` of objectives with nonpositive
numerator everywhere on `D`. -/
def nonposNumIndexSet {r p : Type*} [Fintype p] (D : Set (p → ℝ)) (c : r → p → ℝ)
    (c₀ : r → ℝ) : Set r :=
  {k | ∀ x ∈ D, fracNum (c k) (c₀ k) x ≤ 0}

/-- Definitional equality for `nonposNumIndexSet`. -/
theorem nonposNumIndexSet_def {r p : Type*} [Fintype p] (D : Set (p → ℝ)) (c : r → p → ℝ)
    (c₀ : r → ℝ) :
    nonposNumIndexSet D c c₀ = {k | ∀ x ∈ D, fracNum (c k) (c₀ k) x ≤ 0} := rfl

/-- Membership characterization for `nonposNumIndexSet`. -/
@[simp, grind =]
theorem mem_nonposNumIndexSet_iff {r p : Type*} [Fintype p] {D : Set (p → ℝ)} {c : r → p → ℝ}
    {c₀ : r → ℝ} {k : r} :
    k ∈ nonposNumIndexSet D c c₀ ↔ ∀ x ∈ D, fracNum (c k) (c₀ k) x ≤ 0 := .rfl

/-- Every index outside `posNumIndexSet D c c₀` belongs to `nonposNumIndexSet D c c₀`. -/
theorem compl_posNumIndexSet_subset_nonposNumIndexSet {r p : Type*} [Fintype p]
    (D : Set (p → ℝ)) (c : r → p → ℝ) (c₀ : r → ℝ) :
    (posNumIndexSet D c c₀)ᶜ ⊆ nonposNumIndexSet D c c₀ := by
  intro k hk x hx
  have hnot : ¬ 0 ≤ fracNum (c k) (c₀ k) x := fun h ↦ hk ⟨x, hx, h⟩
  exact (lt_of_not_ge hnot).le

/-- General Chakraborty–Gupta constraint set (Problem `(5)`) parameterized by index set `I`. -/
noncomputable def chakrabortyGuptaSet {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ)
    (I : Set r) : Set (ℝ × (p → ℝ)) :=
  {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧
    (∀ k ∈ I, ty.1 * fracDen (d k) (d₀ k) (ty.1⁻¹ • ty.2) ≤ 1) ∧
    (∀ k ∉ I, ty.1 * fracNum (c k) (c₀ k) (ty.1⁻¹ • ty.2) ≤ 1) ∧
    A *ᵥ (ty.1⁻¹ • ty.2) - bS ≤ 0}

/-- Definitional equality for `chakrabortyGuptaSet`. -/
theorem chakrabortyGuptaSet_def {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) (I : Set r) :
    chakrabortyGuptaSet A bS c c₀ d d₀ I =
      {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧
        (∀ k ∈ I, ty.1 * fracDen (d k) (d₀ k) (ty.1⁻¹ • ty.2) ≤ 1) ∧
        (∀ k ∉ I, ty.1 * fracNum (c k) (c₀ k) (ty.1⁻¹ • ty.2) ≤ 1) ∧
        A *ᵥ (ty.1⁻¹ • ty.2) - bS ≤ 0} := rfl

/-- Membership characterization for `chakrabortyGuptaSet`. -/
@[simp, grind =]
theorem mem_chakrabortyGuptaSet_iff {r m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {c : r → p → ℝ} {c₀ : r → ℝ} {d : r → p → ℝ} {d₀ : r → ℝ} {I : Set r}
    {ty : ℝ × (p → ℝ)} :
    ty ∈ chakrabortyGuptaSet A bS c c₀ d d₀ I ↔
      0 < ty.1 ∧ 0 ≤ ty.2 ∧
        (∀ k ∈ I, ty.1 * fracDen (d k) (d₀ k) (ty.1⁻¹ • ty.2) ≤ 1) ∧
        (∀ k ∉ I, ty.1 * fracNum (c k) (c₀ k) (ty.1⁻¹ • ty.2) ≤ 1) ∧
        A *ᵥ (ty.1⁻¹ • ty.2) - bS ≤ 0 := .rfl

/-- When `I = Set.univ`, `chakrabortyGuptaSet` equals `multiQuotSet`. -/
theorem chakrabortyGuptaSet_univ_eq_multiQuotSet {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    chakrabortyGuptaSet A bS c c₀ d d₀ Set.univ = multiQuotSet A bS d d₀ := by
  ext ty
  simp [mem_chakrabortyGuptaSet_iff, mem_multiQuotSet_iff, fracDen_apply]

/-- When `I = Set.univ`, the `0 < t` slice of `chakrabortyGuptaSet` equals `multiQuotSet`. -/
theorem chakrabortyGuptaSet_univ_inter_pos {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    {ty ∈ chakrabortyGuptaSet A bS c c₀ d d₀ Set.univ | 0 < ty.1} = multiQuotSet A bS d d₀ := by
  ext ty
  simp [mem_chakrabortyGuptaSet_iff, mem_multiQuotSet_iff, fracDen_apply]
  tauto

private lemma isClosed_multiTransformedLPSet {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    IsClosed (multiTransformedLPSet A bS d d₀) := by
  have h1 : IsClosed {ty : ℝ × (p → ℝ) | 0 ≤ ty.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {ty : ℝ × (p → ℝ) | 0 ≤ ty.2} := by
    rw [show {ty : ℝ × (p → ℝ) | 0 ≤ ty.2} = ⋂ j : p, {ty : ℝ × (p → ℝ) | 0 ≤ ty.2 j} by
      ext ty; simp [Pi.le_def]]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp continuous_snd)
  have h3 : IsClosed {ty : ℝ × (p → ℝ) | ∀ k : r, d k ⬝ᵥ ty.2 + d₀ k * ty.1 ≤ 1} := by
    rw [show {ty : ℝ × (p → ℝ) | ∀ k : r, d k ⬝ᵥ ty.2 + d₀ k * ty.1 ≤ 1} =
        ⋂ k : r, {ty : ℝ × (p → ℝ) | d k ⬝ᵥ ty.2 + d₀ k * ty.1 ≤ 1} by ext ty; simp]
    exact isClosed_iInter fun k ↦ isClosed_le ((continuous_sum_finset Finset.univ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)).add
      (continuous_const.mul continuous_fst)) continuous_const
  have h4 : IsClosed {ty : ℝ × (p → ℝ) | A *ᵥ ty.2 - ty.1 • bS ≤ 0} := by
    rw [show {ty : ℝ × (p → ℝ) | A *ᵥ ty.2 - ty.1 • bS ≤ 0} =
        ⋂ i : m, {ty : ℝ × (p → ℝ) | (A *ᵥ ty.2) i - ty.1 * bS i ≤ 0} by
      ext ty; simp [Pi.le_def]]
    exact isClosed_iInter fun i ↦ isClosed_le ((continuous_sum_finset Finset.univ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)).sub
      (continuous_fst.mul continuous_const)) continuous_const
  have hEq : multiTransformedLPSet A bS d d₀ =
      {ty | 0 ≤ ty.1} ∩ {ty | 0 ≤ ty.2} ∩
        {ty | ∀ k : r, d k ⬝ᵥ ty.2 + d₀ k * ty.1 ≤ 1} ∩
        {ty | A *ᵥ ty.2 - ty.1 • bS ≤ 0} := by
    ext ⟨t, y⟩; simp [mem_multiTransformedLPSet_iff]; tauto
  rw [hEq]
  exact ((h1.inter h2).inter h3).inter h4

/-- When `I = Set.univ` and `prodFeasibleSet A bS` is nonempty, the topological closure of
`chakrabortyGuptaSet` equals `multiTransformedLPSet`. -/
theorem closure_chakrabortyGuptaSet_univ_eq_multiTransformedLPSet {r m p : Type*} [Finite r]
    [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ)
    (d₀ : r → ℝ) (hne : (prodFeasibleSet A bS).Nonempty) :
    closure (chakrabortyGuptaSet A bS c c₀ d d₀ Set.univ) =
      multiTransformedLPSet A bS d d₀ := by
  have := Fintype.ofFinite r
  rw [chakrabortyGuptaSet_univ_eq_multiQuotSet]
  refine le_antisymm ?_ fun ⟨t, y⟩ hty ↦ ?_
  · refine closure_minimal ?_ (isClosed_multiTransformedLPSet A bS d d₀)
    intro ty hq
    rw [multiQuotSet_eq_inter_pos] at hq
    exact hq.1
  · rcases hty.1.eq_or_lt with rfl | ht_pos
    · obtain ⟨x₀, hx₀A, hx₀0⟩ := hne
      let M : ℝ := ∑ k : r, max 0 (d k ⬝ᵥ x₀ + d₀ k)
      have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ le_max_left _ _
      have hM_ge : ∀ k : r, d k ⬝ᵥ x₀ + d₀ k ≤ M := fun k ↦
        (le_max_right 0 _).trans (Finset.single_le_sum
          (f := fun j : r ↦ max 0 (d j ⬝ᵥ x₀ + d₀ j))
          (fun j _ ↦ le_max_left _ _) (Finset.mem_univ k))
      let dir : ℝ × (p → ℝ) := ((M + 1)⁻¹, (M + 1)⁻¹ • x₀ - y)
      let C : ℝ := ‖dir‖ + 1
      have hC_pos : 0 < C := by positivity
      rw [Metric.mem_closure_iff]
      intro ε hε
      let α : ℝ := min (1 / 2) (ε / (2 * C))
      have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hε (by linarith))
      have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
      have hα_le_eps : α ≤ ε / (2 * C) := min_le_right _ _
      let t' : ℝ := α / (M + 1)
      let y' : p → ℝ := (1 - α) • y + t' • x₀
      have ht'_pos : 0 < t' := div_pos hα_pos (by linarith)
      have hy'_nonneg : 0 ≤ y' := fun j ↦
        add_nonneg (mul_nonneg (by linarith) (hty.2.1 j)) (mul_nonneg ht'_pos.le (hx₀0 j))
      have hd' : ∀ k : r, d k ⬝ᵥ y' + d₀ k * t' ≤ 1 := fun k ↦ by
        have h1 : d k ⬝ᵥ y' + d₀ k * t' =
            (1 - α) * (d k ⬝ᵥ y + d₀ k * 0) + α * ((d k ⬝ᵥ x₀ + d₀ k) / (M + 1)) := by
          simp only [y', t', dotProduct_add, dotProduct_smul, smul_eq_mul]
          ring
        have hdy : d k ⬝ᵥ y + d₀ k * 0 ≤ 1 := hty.2.2.1 k
        have hdx : (d k ⬝ᵥ x₀ + d₀ k) / (M + 1) ≤ 1 :=
          (div_le_one (by linarith)).mpr ((hM_ge k).trans (by linarith))
        rw [h1]
        nlinarith
      have hA' : A *ᵥ y' - t' • bS ≤ 0 := fun i ↦ by
        have hAy : (A *ᵥ y) i - 0 * bS i ≤ 0 := hty.2.2.2 i
        have hAx : (A *ᵥ x₀) i ≤ bS i := hx₀A i
        simp only [y', Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply] at hAy ⊢
        nlinarith
      refine ⟨(t', y'), ?_, ?_⟩
      · rw [multiQuotSet_eq_inter_pos]
        exact ⟨⟨ht'_pos.le, hy'_nonneg, hd', hA'⟩, ht'_pos⟩
      · have hdiff : (0, y) - (t', y') = (-α) • dir := by
          ext <;> simp [dir, t', y', div_eq_mul_inv]
          ring
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]
        calc α * ‖dir‖ ≤ (ε / (2 * C)) * C :=
            mul_le_mul hα_le_eps (by linarith [norm_nonneg dir]) (norm_nonneg dir) (by positivity)
          _ = ε / 2 := by field_simp [hC_pos.ne']
          _ < ε := half_lt_self hε
    · exact subset_closure ((multiQuotSet_eq_inter_pos A bS d d₀).symm ▸ ⟨hty, ht_pos⟩)

/-- **Chakraborty–Gupta nonemptiness and convexity theorem** (`I = Set.univ`):
constructing `t = inf_{k} (d k ⬝ᵥ x₀ + d₀ k)⁻¹ > 0` and `y = t • x₀` proves `multiQuotSet` is
nonempty and convex. -/
theorem chakrabortyGupta_multiQuotSet_nonempty_and_convex {r m p : Type*} [Finite r]
    [Nonempty r] [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ)
    (hne : (prodFeasibleSet A bS).Nonempty)
    (hden : ∀ x ∈ prodFeasibleSet A bS, ∀ k : r, 0 < fracDen (d k) (d₀ k) x) :
    (multiQuotSet A bS d d₀).Nonempty ∧ Convex ℝ (multiQuotSet A bS d d₀) := by
  have := Fintype.ofFinite r
  obtain ⟨x₀, hx₀⟩ := hne
  let t : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : r ↦ (fracDen (d k) (d₀ k) x₀)⁻¹)
  let y : p → ℝ := t • x₀
  have ht_pos : 0 < t := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact inv_pos.mpr (hden x₀ hx₀ k)
  have hmem : (t, y) ∈ multiQuotSet A bS d d₀ := by
    refine ⟨ht_pos, smul_nonneg ht_pos.le hx₀.2, fun k ↦ ?_, fun i ↦ ?_⟩
    · have hle : t ≤ (fracDen (d k) (d₀ k) x₀)⁻¹ :=
        Finset.inf'_le (fun j : r ↦ (fracDen (d j) (d₀ j) x₀)⁻¹) (Finset.mem_univ k)
      have hpos : 0 < fracDen (d k) (d₀ k) x₀ := hden x₀ hx₀ k
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      simpa [y, inv_smul_smul₀ ht_pos.ne', fracDen_apply] using hmul
    · simpa [y, inv_smul_smul₀ ht_pos.ne'] using hx₀.1 i
  have hconv : Convex ℝ (multiQuotSet A bS d d₀) := by
    rw [multiQuotSet_eq_inter_pos, show {ty ∈ multiTransformedLPSet A bS d d₀ | 0 < ty.1} =
        multiTransformedLPSet A bS d d₀ ∩ {ty | 0 < ty.1} from rfl]
    refine (convex_multiTransformedLPSet A bS d d₀).inter ?_
    rintro ⟨t₁, y₁⟩ ht₁ ⟨t₂, y₂⟩ ht₂ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · simpa [show b = 1 by linarith] using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₁) (mul_nonneg hb ht₂.le)
  exact ⟨⟨(t, y), hmem⟩, hconv⟩

/-- Nonemptiness and convexity of the closed transformed LP feasible set
`multiTransformedLPSet`. -/
theorem chakrabortyGupta_multiTransformedLPSet_nonempty_and_convex {r m p : Type*} [Fintype p]
    (A : Matrix m p ℝ) (bS : m → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    (multiTransformedLPSet A bS d d₀).Nonempty ∧ Convex ℝ (multiTransformedLPSet A bS d d₀) :=
  ⟨⟨(0, 0), zero_mem_multiTransformedLPSet A bS d d₀⟩, convex_multiTransformedLPSet A bS d d₀⟩

/-- Objective image `T̂_S = multiTransformedObj c c₀ '' multiTransformedLPSet A bS d d₀`. -/
def multiObjImage {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) : Set (r → ℝ) :=
  multiTransformedObj c c₀ '' multiTransformedLPSet A bS d d₀

/-- Definitional equality for `multiObjImage`. -/
theorem multiObjImage_def {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    multiObjImage A bS c c₀ d d₀ =
      multiTransformedObj c c₀ '' multiTransformedLPSet A bS d d₀ := rfl

/-- Membership characterization for `multiObjImage`. -/
@[simp, grind =]
theorem mem_multiObjImage_iff {r m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {c : r → p → ℝ} {c₀ : r → ℝ} {d : r → p → ℝ} {d₀ : r → ℝ} {z : r → ℝ} :
    z ∈ multiObjImage A bS c c₀ d d₀ ↔
      ∃ ty ∈ multiTransformedLPSet A bS d d₀, multiTransformedObj c c₀ ty = z := .rfl

/-- The origin `0` always lies in `multiObjImage A bS c c₀ d d₀`. -/
theorem zero_mem_multiObjImage {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    0 ∈ multiObjImage A bS c c₀ d d₀ :=
  ⟨(0, 0), zero_mem_multiTransformedLPSet A bS d d₀, by ext k; simp⟩

/-- Convexity of `multiObjImage`. -/
theorem convex_multiObjImage {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    Convex ℝ (multiObjImage A bS c c₀ d d₀) := by
  rintro _ ⟨ty₁, hty₁, rfl⟩ _ ⟨ty₂, hty₂, rfl⟩ a b ha hb hab
  refine ⟨a • ty₁ + b • ty₂, convex_multiTransformedLPSet A bS d d₀ hty₁ hty₂ ha hb hab, ?_⟩
  ext k
  simp only [multiTransformedObj_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, dotProduct_add, dotProduct_smul, Pi.add_apply, Pi.smul_apply]
  ring

/-- Monotonicity of `multiObjImage` in the resource right-hand side `bS`. -/
theorem multiObjImage_mono_of_le {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    {b₁ b₂ : m → ℝ} (hb : b₁ ≤ b₂) (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    multiObjImage A b₁ c c₀ d d₀ ⊆ multiObjImage A b₂ c c₀ d d₀ := by
  rintro z ⟨⟨t, y⟩, ⟨ht, hy0, hd, hA⟩, rfl⟩
  refine ⟨(t, y), ⟨ht, hy0, hd, fun i ↦ ?_⟩, rfl⟩
  have hi := hA i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonpos] at hi ⊢
  exact hi.trans (mul_le_mul_of_nonneg_left (hb i) ht)

/-- Compactness of `multiObjImage A bS c c₀ d d₀` when `prodFeasibleSet A bS` is nonempty,
bounded, and has strictly positive denominators throughout. -/
theorem isCompact_multiObjImage_of_isBounded {r m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (bS : m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ)
    (hne : (prodFeasibleSet A bS).Nonempty)
    (hbdd : Bornology.IsBounded (prodFeasibleSet A bS))
    (hden : ∀ x ∈ prodFeasibleSet A bS, ∀ k : r, 0 < fracDen (d k) (d₀ k) x) :
    IsCompact (multiObjImage A bS c c₀ d d₀) := by
  by_cases hempty : IsEmpty r
  · exact Set.Subsingleton.finite (Set.subsingleton_of_subsingleton) |>.isCompact
  have : Nonempty r := not_isEmpty_iff.mp hempty
  have hcomp : IsCompact (multiTransformedLPSet A bS d d₀) :=
    isCompact_multiTransformedLPSet_of_isBounded A bS d d₀ hne hbdd
      (fun x hxA hx0 k ↦ hden x ⟨hxA, hx0⟩ k)
  have hcont : Continuous (multiTransformedObj c c₀) :=
    continuous_pi fun k ↦ (continuous_sum_finset Finset.univ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)).add
      (continuous_const.mul continuous_fst)
  exact hcomp.image hcont

end MultiobjectiveProductionModel

/-! ### 2. Multiobjective cooperative game, balancedness, and non-superadditivity -/

section MultiobjectiveCooperativeGame

/-- Multiobjective fractional linear production cooperative game `(N, V)`:
assigns `{0}` to the empty coalition, `paretoDownwardNonneg (T̂_S)` to proper nonempty `S`,
and `paretoDownwardNonneg (γ • T̂_N)` to the grand coalition `Finset.univ`. -/
def multiObjProdGame {N r m p : Type*} [Fintype N] [DecidableEq N] [Fintype p]
    (A : Matrix m p ℝ) (b : N → m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) (γ : ℝ) (S : Finset N) : Set (r → ℝ) :=
  if ¬ S.Nonempty then {0}
  else if S = Finset.univ then
    paretoDownwardNonneg ((γ • ·) '' multiObjImage A (coalitionRes b Finset.univ) c c₀ d d₀)
  else paretoDownwardNonneg (multiObjImage A (coalitionRes b S) c c₀ d d₀)

/-- Definitional equality for `multiObjProdGame`. -/
theorem multiObjProdGame_def {N r m p : Type*} [Fintype N] [DecidableEq N] [Fintype p]
    (A : Matrix m p ℝ) (b : N → m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) (γ : ℝ) (S : Finset N) :
    multiObjProdGame A b c c₀ d d₀ γ S =
      (if ¬ S.Nonempty then {0}
       else if S = Finset.univ then
         paretoDownwardNonneg ((γ • ·) '' multiObjImage A (coalitionRes b Finset.univ) c c₀ d d₀)
       else paretoDownwardNonneg (multiObjImage A (coalitionRes b S) c c₀ d d₀)) := rfl

/-- Value of `multiObjProdGame` on the empty coalition. -/
@[simp]
theorem multiObjProdGame_empty {N r m p : Type*} [Fintype N] [DecidableEq N] [Fintype p]
    (A : Matrix m p ℝ) (b : N → m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) (γ : ℝ) :
    multiObjProdGame A b c c₀ d d₀ γ ∅ = {0} := by
  simp [multiObjProdGame]

/-- Value of `multiObjProdGame` on the grand coalition `Finset.univ`. -/
@[simp]
theorem multiObjProdGame_univ {N r m p : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype p] (A : Matrix m p ℝ) (b : N → m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) (γ : ℝ) :
    multiObjProdGame A b c c₀ d d₀ γ Finset.univ =
      paretoDownwardNonneg
        ((γ • ·) '' multiObjImage A (coalitionRes b Finset.univ) c c₀ d d₀) := by
  simp [multiObjProdGame, Finset.univ_nonempty]

/-- Value of `multiObjProdGame` on a nonempty proper coalition `S ≠ Finset.univ`. -/
theorem multiObjProdGame_of_proper {N r m p : Type*} [Fintype N] [DecidableEq N] [Fintype p]
    (A : Matrix m p ℝ) (b : N → m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) (γ : ℝ) {S : Finset N} (hS : S.Nonempty)
    (hSne : S ≠ Finset.univ) :
    multiObjProdGame A b c c₀ d d₀ γ S =
      paretoDownwardNonneg (multiObjImage A (coalitionRes b S) c c₀ d d₀) := by
  simp [multiObjProdGame, hS, hSne]

private lemma convex_sum_le_one_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : Set E} (hT : Convex ℝ T) (h0 : (0 : E) ∈ T) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (z : ι → E) (ha : ∀ i ∈ s, 0 ≤ a i) (hz : ∀ i ∈ s, z i ∈ T)
    (hsum : ∑ i ∈ s, a i ≤ 1) :
    (∑ i ∈ s, a i • z i) ∈ T := by
  let W : ℝ := ∑ i ∈ s, a i
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg ha
  rcases hW_nonneg.eq_or_lt with hW0 | hW_pos
  · have hzero : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hW0.symm
    have hsum0 : ∑ i ∈ s, a i • z i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_smul]
    simpa [hsum0] using h0
  · have hz_avg : (∑ i ∈ s, (a i / W) • z i) ∈ T :=
      hT.sum_mem (fun i hi ↦ div_nonneg (ha i hi) hW_pos.le) (by
        rw [← Finset.sum_div]; exact div_self hW_pos.ne') hz
    have hcomb : ∑ i ∈ s, a i • z i = W • (∑ i ∈ s, (a i / W) • z i) + (1 - W) • (0 : E) := by
      rw [smul_zero, add_zero, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hW_pos.ne']
    rw [hcomb]
    exact hT hz_avg h0 hW_pos.le (sub_nonneg.mpr hsum) (by ring)

private lemma isParetoOptimalOn_smul_image {r : Type*} {X : Set (r → ℝ)} {γ : ℝ} (hγ : 0 < γ)
    {z : r → ℝ} (hz : GameTheory.IsParetoOptimalOn X z) :
    GameTheory.IsParetoOptimalOn ((γ • ·) '' X) (γ • z) := by
  refine ⟨⟨z, hz.mem, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ hle
  have hy_eq : y = z := hz.eq_of_le hy fun k ↦ (mul_le_mul_iff_right₀ hγ).mp (hle k)
  rw [hy_eq]

/-- **Multiobjective production game balancedness**: under nonnegative endowments `0 ≤ b i`,
nonempty bounded grand-coalition feasible set `D_N`, strictly positive denominators throughout
`D_N`, and `max (maxBalancedWeightSum N) (Fintype.card N) < γ`, `multiObjProdGame` is balanced. -/
theorem multiObjProdGame_isBalancedSetGame {N r m p : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Finite r] [Finite m] [Fintype p] {A : Matrix m p ℝ}
    {b : N → m → ℝ} {c : r → p → ℝ} {c₀ : r → ℝ} {d : r → p → ℝ} {d₀ : r → ℝ} {γ : ℝ}
    (hb : ∀ i : N, 0 ≤ b i)
    (hne : (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty)
    (hbdd : Bornology.IsBounded (prodFeasibleSet A (coalitionRes b Finset.univ)))
    (hden : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
      ∀ k : r, 0 < fracDen (d k) (d₀ k) x)
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ) :
    IsBalancedSetGame (multiObjProdGame A b c c₀ d d₀ γ) := by
  classical
  have := Fintype.ofFinite r
  have := Fintype.ofFinite m
  have hcard_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_lt : (Fintype.card N : ℝ) < γ := (le_max_right _ _).trans_lt hγ
  have hγ_pos : 0 < γ := hcard_pos.trans hcard_lt
  let TN := multiObjImage A (coalitionRes b Finset.univ) c c₀ d d₀
  have hTN_comp : IsCompact TN := isCompact_multiObjImage_of_isBounded A _ c c₀ d d₀ hne hbdd hden
  have hTN_conv : Convex ℝ TN := convex_multiObjImage A _ c c₀ d d₀
  have h0_TN : (0 : r → ℝ) ∈ TN := zero_mem_multiObjImage A _ c c₀ d d₀
  intro B w hB v hv
  have hv_nonneg : ∀ S ∈ B, 0 ≤ v S := fun S hS ↦ by
    have hvS := hv S hS
    by_cases hSU : S = Finset.univ
    · subst hSU
      rw [multiObjProdGame_univ] at hvS
      exact hvS.1
    · rw [multiObjProdGame_of_proper A b c c₀ d d₀ γ (hB.nonempty hS) hSU] at hvS
      exact hvS.1
  have hproper_ex : ∀ S ∈ B.erase Finset.univ, ∃ z ∈ TN, v S ≤ z := fun S hS ↦ by
    have hvS := hv S (Finset.mem_of_mem_erase hS)
    rw [multiObjProdGame_of_proper A b c c₀ d d₀ γ
      (hB.nonempty (Finset.mem_of_mem_erase hS)) (Finset.ne_of_mem_erase hS)] at hvS
    obtain ⟨_, z, hzPO, hvz⟩ := hvS
    exact ⟨z, multiObjImage_mono_of_le A (coalitionRes_mono_of_nonneg hb (Finset.subset_univ S))
      c c₀ d d₀ hzPO.mem, hvz⟩
  have huniv_ex : ∃ zU ∈ TN, Finset.univ ∈ B → v Finset.univ ≤ γ • zU := by
    by_cases hU : Finset.univ ∈ B
    · have hvU := hv Finset.univ hU
      rw [multiObjProdGame_univ] at hvU
      obtain ⟨_, _, hzPO, hvz⟩ := hvU
      obtain ⟨zU, hzU, rfl⟩ := hzPO.mem
      exact ⟨zU, hzU, fun _ ↦ hvz⟩
    · exact ⟨0, h0_TN, fun h ↦ absurd h hU⟩
  obtain ⟨zU, hzU_mem, hzU_le⟩ := huniv_ex
  let cU : ℝ := if Finset.univ ∈ B then w Finset.univ else 0
  have hcU_nonneg : 0 ≤ cU := by
    by_cases hU : Finset.univ ∈ B
    · simp [cU, hU, (hB.pos hU).le]
    · simp [cU, hU]
  have hcU_le : cU ≤ 1 := by
    by_cases hU : Finset.univ ∈ B
    · simp only [cU, hU, ↓reduceIte]
      let i₀ : N := Classical.arbitrary N
      calc w Finset.univ
          ≤ ∑ S ∈ B with i₀ ∈ S, w S := Finset.single_le_sum
            (fun S hS ↦ (hB.pos (Finset.mem_filter.mp hS).1).le)
            (Finset.mem_filter.mpr ⟨hU, Finset.mem_univ i₀⟩)
        _ = 1 := hB.sum_eq i₀
    · simp [cU, hU]
  let a : Finset N → ℝ := fun S ↦ if S = Finset.univ then cU else w S / γ
  let z' : Finset N → r → ℝ := fun S ↦
    if S = Finset.univ then zU
    else if h : S ∈ B.erase Finset.univ then Classical.choose (hproper_ex S h)
    else 0
  let B_ins : Finset (Finset N) := insert Finset.univ B
  have ha_nonneg : ∀ S ∈ B_ins, 0 ≤ a S := fun S hS ↦ by
    by_cases hSU : S = Finset.univ
    · simp [a, hSU, hcU_nonneg]
    · have hSB : S ∈ B := (Finset.mem_insert.mp hS).resolve_left hSU
      simp only [a, hSU, ↓reduceIte]
      exact div_nonneg (hB.pos hSB).le hγ_pos.le
  have hz'_mem : ∀ S ∈ B_ins, z' S ∈ TN := fun S hS ↦ by
    by_cases hSU : S = Finset.univ
    · simp [z', hSU, hzU_mem]
    · have hSB : S ∈ B.erase Finset.univ :=
        Finset.mem_erase.mpr ⟨hSU, (Finset.mem_insert.mp hS).resolve_left hSU⟩
      simp only [z', hSU, ↓reduceIte, hSB, ↓reduceDIte]
      exact (Classical.choose_spec (hproper_ex S hSB)).1
  have hsum_a_le : ∑ S ∈ B_ins, a S ≤ 1 := by
    have hsplit := Finset.add_sum_erase B_ins a (Finset.mem_insert_self Finset.univ B)
    have herase : B_ins.erase Finset.univ = B.erase Finset.univ := by
      ext S; simp [B_ins]
    have hrest : ∑ S ∈ B.erase Finset.univ, a S = (∑ S ∈ B.erase Finset.univ, w S) / γ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      simp [a, Finset.ne_of_mem_erase hS]
    have hbound : ∑ S ∈ B.erase Finset.univ, w S ≤ γ * (1 - cU) :=
      (sum_erase_univ_weights_le_of_isBalancedCollection hB).trans
        (mul_le_mul_of_nonneg_right hcard_lt.le (sub_nonneg.mpr hcU_le))
    have hdiv : (∑ S ∈ B.erase Finset.univ, w S) / γ ≤ 1 - cU :=
      (div_le_iff₀ hγ_pos).mpr (by linarith)
    rw [← hsplit, herase, hrest]
    simp only [a, ↓reduceIte]
    linarith
  let zComb : r → ℝ := ∑ S ∈ B_ins, a S • z' S
  have hzComb_mem : zComb ∈ TN :=
    convex_sum_le_one_zero_mem hTN_conv h0_TN B_ins a z' ha_nonneg hz'_mem hsum_a_le
  have hinv_le : γ⁻¹ • ∑ S ∈ B, w S • v S ≤ zComb := by
    have hrewrite : γ⁻¹ • ∑ S ∈ B, w S • v S =
        (if Finset.univ ∈ B then w Finset.univ • (γ⁻¹ • v Finset.univ) else 0) +
          ∑ S ∈ B.erase Finset.univ, (w S / γ) • v S := by
      rw [Finset.smul_sum]
      by_cases hU : Finset.univ ∈ B
      · rw [← Finset.add_sum_erase B _ hU]
        simp only [hU, ↓reduceIte]
        congr 1
        · rw [smul_smul, smul_smul, mul_comm]
        · refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [smul_smul, div_eq_inv_mul]
      · rw [Finset.erase_eq_of_notMem hU]
        simp only [hU, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [smul_smul, div_eq_inv_mul]
    have hzComb_split : zComb = cU • zU + ∑ S ∈ B.erase Finset.univ, a S • z' S := by
      have hsplit := Finset.add_sum_erase B_ins (fun S ↦ a S • z' S)
        (Finset.mem_insert_self Finset.univ B)
      have herase : B_ins.erase Finset.univ = B.erase Finset.univ := by
        ext S; simp [B_ins]
      dsimp [zComb]
      rw [← hsplit, herase]
      simp [a, z']
    rw [hrewrite, hzComb_split]
    refine add_le_add ?_ (Finset.sum_le_sum fun S hS ↦ ?_)
    · by_cases hU : Finset.univ ∈ B
      · simp only [hU, ↓reduceIte, cU]
        refine smul_le_smul_of_nonneg_left ?_ (hB.pos hU).le
        intro k
        have hk := hzU_le hU k
        simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
        exact (inv_mul_le_iff₀ hγ_pos).mpr (by linarith)
      · simp [hU, cU]
    · have hSne := Finset.ne_of_mem_erase hS
      simp only [a, z', hSne, ↓reduceIte, hS, ↓reduceDIte]
      exact smul_le_smul_of_nonneg_left (Classical.choose_spec (hproper_ex S hS)).2
        (div_nonneg (hB.pos (Finset.mem_of_mem_erase hS)).le hγ_pos.le)
  obtain ⟨zStar, hzStar_PO, hzComb_le⟩ :=
    exists_isParetoOptimalOn_ge_of_isCompact hTN_comp hzComb_mem
  have hvSum_nonneg : 0 ≤ ∑ S ∈ B, w S • v S :=
    Finset.sum_nonneg fun S hS ↦ smul_nonneg (hB.pos hS).le (hv_nonneg S hS)
  have hvSum_le : ∑ S ∈ B, w S • v S ≤ γ • zStar := fun k ↦ by
    have hk := (hinv_le.trans hzComb_le) k
    simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
    exact (inv_mul_le_iff₀ hγ_pos).mp hk
  rw [multiObjProdGame_univ]
  exact ⟨hvSum_nonneg, γ • zStar, isParetoOptimalOn_smul_image hγ_pos hzStar_PO, hvSum_le⟩

/-- **Non-superadditivity of `multiObjProdGame`**: there exists a genuine instance satisfying all
hypotheses of `multiObjProdGame_isBalancedSetGame` whose game is balanced yet not superadditive. -/
theorem exists_multiObjProdGame_balanced_and_not_superadditive :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 3 → Fin 1 → ℝ) (c : Fin 2 → Fin 1 → ℝ)
      (c₀ : Fin 2 → ℝ) (d : Fin 2 → Fin 1 → ℝ) (d₀ : Fin 2 → ℝ) (γ : ℝ),
      (∀ i : Fin 3, 0 ≤ b i) ∧
      (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty ∧
      Bornology.IsBounded (prodFeasibleSet A (coalitionRes b Finset.univ)) ∧
      (∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
        ∀ k : Fin 2, 0 < fracDen (d k) (d₀ k) x) ∧
      max (maxBalancedWeightSum (Fin 3)) (Fintype.card (Fin 3)) < γ ∧
      IsBalancedSetGame (multiObjProdGame A b c c₀ d d₀ γ) ∧
      ¬ IsSuperadditiveSetGame (multiObjProdGame A b c c₀ d d₀ γ) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let b : Fin 3 → Fin 1 → ℝ := fun _ ↦ ![1]
  let c : Fin 2 → Fin 1 → ℝ := fun _ ↦ ![0]
  let c₀ : Fin 2 → ℝ := fun _ ↦ 1
  let d : Fin 2 → Fin 1 → ℝ := fun _ ↦ ![0]
  let d₀ : Fin 2 → ℝ := fun _ ↦ 1
  let γ : ℝ := 4
  have hb : ∀ i : Fin 3, 0 ≤ b i := fun _ j ↦ by fin_cases j; simp [b]
  have hne : (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty :=
    ⟨0, fun i ↦ by fin_cases i; simp [A, b], le_rfl⟩
  have hbdd : Bornology.IsBounded (prodFeasibleSet A (coalitionRes b Finset.univ)) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨3, fun x ⟨hxA, hx0⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    rw [Subsingleton.elim j 0]
    have h0 := hxA 0
    simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, one_mul, coalitionRes_apply, Fin.sum_univ_three] at h0
    rw [Real.norm_eq_abs, abs_of_nonneg (hx0 0)]
    linarith
  have hden : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
      ∀ k : Fin 2, 0 < fracDen (d k) (d₀ k) x := fun x _ k ↦ by
    simp [fracDen_apply, d, d₀]
  have hγ : max (maxBalancedWeightSum (Fin 3)) (Fintype.card (Fin 3)) < γ := by
    rw [max_maxBalancedWeightSum_card_eq]; norm_num [γ]
  have hbal := multiObjProdGame_isBalancedSetGame (c := c) (c₀ := c₀) hb hne hbdd hden hγ
  have hone_mem : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ →
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ multiObjProdGame A b c c₀ d d₀ γ S := by
    intro S hS hSne
    rw [multiObjProdGame_of_proper A b c c₀ d d₀ γ hS hSne]
    refine ⟨fun _ ↦ zero_le_one, fun _ ↦ 1, ⟨?_, fun z hz hle ↦ ?_⟩, le_rfl⟩
    · refine ⟨(1, 0), ⟨zero_le_one, le_rfl, fun k ↦ by simp [d, d₀], fun i ↦ ?_⟩, ?_⟩
      · fin_cases i
        simp only [Matrix.mulVec_zero, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          one_mul, zero_sub, Left.neg_nonpos_iff, coalitionRes_apply]
        exact Finset.sum_nonneg fun a _ ↦ hb a 0
      · ext k; simp [c, c₀]
    · rcases hz with ⟨⟨t, y⟩, ⟨_, _, hd, _⟩, rfl⟩
      ext k
      have htk : t ≤ 1 := by simpa [d, d₀] using hd k
      have hle_k := hle k
      simp only [multiTransformedObj_apply, c, c₀, dotProduct, Fin.sum_univ_one,
        Matrix.cons_val_zero, zero_mul, zero_add, one_mul] at hle_k ⊢
      linarith
  have hnot_sup : ¬ IsSuperadditiveSetGame (multiObjProdGame A b c c₀ d d₀ γ) := by
    intro hsup
    have h01 : ({0} : Finset (Fin 3)) ∪ {1} ≠ Finset.univ := fun h ↦ by
      have : (2 : Fin 3) ∈ ({0} : Finset (Fin 3)) ∪ {1} := h ▸ Finset.mem_univ 2
      simp at this
    have hmem := hsup {0} {1} ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)
      (fun _ ↦ 1) (hone_mem {0} ⟨0, by simp⟩ (fun h ↦ by
        have := h ▸ Finset.mem_univ (2 : Fin 3); simp at this))
      (fun _ ↦ 1) (hone_mem {1} ⟨1, by simp⟩ (fun h ↦ by
        have := h ▸ Finset.mem_univ (2 : Fin 3); simp at this))
    rw [multiObjProdGame_of_proper A b c c₀ d d₀ γ ⟨0, by simp⟩ h01] at hmem
    obtain ⟨_, z, ⟨⟨⟨t, y⟩, ⟨_, _, hd, _⟩, rfl⟩, _⟩, hle⟩ := hmem
    have h0 := hle 0
    have ht1 : t ≤ 1 := by simpa [d, d₀] using hd 0
    simp only [Pi.add_apply, multiTransformedObj_apply, c, c₀, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_zero, zero_mul, zero_add, one_mul] at h0
    linarith
  exact ⟨A, b, c, c₀, d, d₀, γ, hb, hne, hbdd, hden, hγ, hbal, hnot_sup⟩

end MultiobjectiveCooperativeGame

/-! ### 3. Augmented MOLP block system, dual stable outcomes, and counterexamples -/

section AugmentedMolpAndStableOutcome

/-- Augmented multiobjective LP constraint matrix `A'(S) = [[d, d₀], [A, -b(S)]]`. -/
def multiPrimalBlockMatrix {r m p : Type*} (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) : Matrix (r ⊕ m) (p ⊕ Unit) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl k, .inl j => d k j
    | .inl k, .inr () => d₀ k
    | .inr i, .inl j => A i j
    | .inr i, .inr () => -bS i

/-- Definitional equality for `multiPrimalBlockMatrix`. -/
theorem multiPrimalBlockMatrix_def {r m p : Type*} (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) :
    multiPrimalBlockMatrix A bS d d₀ =
      Matrix.of fun row col ↦ match row, col with
        | .inl k, .inl j => d k j
        | .inl k, .inr () => d₀ k
        | .inr i, .inl j => A i j
        | .inr i, .inr () => -bS i := rfl

/-- Entry evaluation formula for `multiPrimalBlockMatrix`. -/
@[simp, grind =]
theorem multiPrimalBlockMatrix_apply {r m p : Type*} (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) (row : r ⊕ m) (col : p ⊕ Unit) :
    multiPrimalBlockMatrix A bS d d₀ row col = match row, col with
      | .inl k, .inl j => d k j
      | .inl k, .inr () => d₀ k
      | .inr i, .inl j => A i j
      | .inr i, .inr () => -bS i := rfl

/-- Augmented multiobjective LP objective matrix `c' = [c, c₀]` on `r × (p ⊕ Unit)`. -/
def multiPrimalObjMatrix {r p : Type*} (c : r → p → ℝ) (c₀ : r → ℝ) :
    Matrix r (p ⊕ Unit) ℝ :=
  Matrix.of fun k col ↦ match col with
    | .inl j => c k j
    | .inr () => c₀ k

/-- Definitional equality for `multiPrimalObjMatrix`. -/
theorem multiPrimalObjMatrix_def {r p : Type*} (c : r → p → ℝ) (c₀ : r → ℝ) :
    multiPrimalObjMatrix c c₀ = Matrix.of fun k col ↦ match col with
      | .inl j => c k j
      | .inr () => c₀ k := rfl

/-- Entry evaluation formula for `multiPrimalObjMatrix`. -/
@[simp, grind =]
theorem multiPrimalObjMatrix_apply {r p : Type*} (c : r → p → ℝ) (c₀ : r → ℝ)
    (k : r) (col : p ⊕ Unit) :
    multiPrimalObjMatrix c c₀ k col = match col with
      | .inl j => c k j
      | .inr () => c₀ k := rfl

/-- Augmented right-hand side `b' = (1_r, 0_m)` on `r ⊕ m`. -/
def multiPrimalRhs {r m : Type*} : r ⊕ m → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) 0

/-- Definitional equality for `multiPrimalRhs`. -/
theorem multiPrimalRhs_def {r m : Type*} :
    (multiPrimalRhs : r ⊕ m → ℝ) = Sum.elim (fun _ ↦ 1) 0 := rfl

/-- Entry evaluation formula for `multiPrimalRhs`. -/
@[simp, grind =]
theorem multiPrimalRhs_apply {r m : Type*} (row : r ⊕ m) :
    (multiPrimalRhs : r ⊕ m → ℝ) row = Sum.elim (fun _ ↦ 1) 0 row := rfl

/-- When `r` is nonempty, `multiPrimalRhs ≠ 0`. -/
theorem multiPrimalRhs_ne_zero {r m : Type*} [Nonempty r] :
    (multiPrimalRhs : r ⊕ m → ℝ) ≠ 0 := by
  obtain ⟨k₀⟩ := ‹Nonempty r›
  intro h
  have := congrFun h (.inl k₀)
  simp [multiPrimalRhs] at this

private lemma multiPrimalBlockMatrix_mulVec_inl {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) (u : p ⊕ Unit → ℝ) (k : r) :
    (multiPrimalBlockMatrix A bS d d₀ *ᵥ u) (.inl k) =
      d k ⬝ᵥ (u ∘ Sum.inl) + d₀ k * u (.inr ()) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma multiPrimalBlockMatrix_mulVec_inr {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) (u : p ⊕ Unit → ℝ) (i : m) :
    (multiPrimalBlockMatrix A bS d d₀ *ᵥ u) (.inr i) =
      (A *ᵥ (u ∘ Sum.inl)) i - u (.inr ()) * bS i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm]

private lemma multiPrimalObjMatrix_mulVec {r p : Type*} [Fintype p] (c : r → p → ℝ) (c₀ : r → ℝ)
    (u : p ⊕ Unit → ℝ) :
    multiPrimalObjMatrix c c₀ *ᵥ u = multiTransformedObj c c₀ (u (.inr ()), u ∘ Sum.inl) := by
  ext k
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, multiTransformedObj_apply]

/-- Equivalence between `multiPrimalBlockMatrix A bS d d₀ *ᵥ u ≤ multiPrimalRhs ∧ 0 ≤ u` and
`(u (.inr ()), u ∘ Sum.inl) ∈ multiTransformedLPSet A bS d d₀`. -/
theorem mem_multiTransformedLPSet_iff_multiPrimalBlockMatrix {r m p : Type*} [Fintype p]
    {A : Matrix m p ℝ} {bS : m → ℝ} {d : r → p → ℝ} {d₀ : r → ℝ} {u : p ⊕ Unit → ℝ} :
    (u (.inr ()), u ∘ Sum.inl) ∈ multiTransformedLPSet A bS d d₀ ↔
      multiPrimalBlockMatrix A bS d d₀ *ᵥ u ≤ multiPrimalRhs ∧ 0 ≤ u := by
  rw [mem_multiTransformedLPSet_iff]
  constructor
  · rintro ⟨ht, hy0, hd, hA⟩
    refine ⟨fun row ↦ ?_, Sum.rec hy0 fun () ↦ ht⟩
    cases row with
    | inl k => simpa [multiPrimalBlockMatrix_mulVec_inl] using hd k
    | inr i => simpa [multiPrimalBlockMatrix_mulVec_inr] using hA i
  · rintro ⟨hAu, hu0⟩
    refine ⟨hu0 (.inr ()), fun j ↦ hu0 (.inl j), fun k ↦ ?_, fun i ↦ ?_⟩
    · simpa [multiPrimalBlockMatrix_mulVec_inl] using hAu (.inl k)
    · simpa [multiPrimalBlockMatrix_mulVec_inr] using hAu (.inr i)

/-- Exact image equivalence `(multiPrimalObjMatrix c c₀ *ᵥ ·) '' {u | A' *ᵥ u ≤ b' ∧ 0 ≤ u} =
multiObjImage A bS c c₀ d d₀`. -/
theorem image_multiPrimalObjMatrix_eq {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    (multiPrimalObjMatrix c c₀ *ᵥ ·) ''
        {u : p ⊕ Unit → ℝ | multiPrimalBlockMatrix A bS d d₀ *ᵥ u ≤ multiPrimalRhs ∧ 0 ≤ u} =
      multiObjImage A bS c c₀ d d₀ := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u (.inr ()), u ∘ Sum.inl),
      mem_multiTransformedLPSet_iff_multiPrimalBlockMatrix.mpr hu,
      (multiPrimalObjMatrix_mulVec c c₀ u).symm⟩
  · rintro ⟨⟨t, y⟩, hty, rfl⟩
    let u : p ⊕ Unit → ℝ := Sum.elim y (fun _ ↦ t)
    refine ⟨u, mem_multiTransformedLPSet_iff_multiPrimalBlockMatrix.mp hty, ?_⟩
    exact multiPrimalObjMatrix_mulVec c c₀ u

/-- Scaled image equivalence `((γ • multiPrimalObjMatrix c c₀) *ᵥ ·) '' {u | A' *ᵥ u ≤ b' ∧
0 ≤ u} = (γ • ·) '' multiObjImage A bS c c₀ d d₀`. -/
theorem image_smul_multiPrimalObjMatrix_eq {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (c : r → p → ℝ) (c₀ : r → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) (γ : ℝ) :
    ((γ • multiPrimalObjMatrix c c₀) *ᵥ ·) ''
        {u : p ⊕ Unit → ℝ | multiPrimalBlockMatrix A bS d d₀ *ᵥ u ≤ multiPrimalRhs ∧ 0 ≤ u} =
      (γ • ·) '' multiObjImage A bS c c₀ d d₀ := by
  rw [← image_multiPrimalObjMatrix_eq A bS c c₀ d d₀]
  ext z
  simp only [Set.mem_image, Matrix.smul_mulVec]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨multiPrimalObjMatrix c c₀ *ᵥ u, ⟨u, hu, rfl⟩, heq⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, heq⟩ ↦ ⟨u, hu, heq⟩⟩

private lemma zero_le_multiPrimalRhs {r m : Type*} : (0 : r ⊕ m → ℝ) ≤ multiPrimalRhs :=
  Sum.rec (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)

/-- Existence of a dual Pareto optimal solution `WStar` of the slack-extended grand-coalition
dual `D(N)` whenever `prodFeasibleSet A bN` is nonempty and bounded with positive denominators. -/
theorem exists_isMolpDualParetoOpt_multiProd {r m p : Type*} [Fintype r] [Nonempty r]
    [Fintype m] [DecidableEq (r ⊕ m)] [Fintype p] {A : Matrix m p ℝ} {bN : m → ℝ}
    {c : r → p → ℝ} {c₀ : r → ℝ} {d : r → p → ℝ} {d₀ : r → ℝ} (γ : ℝ)
    (hne : (prodFeasibleSet A bN).Nonempty)
    (hbdd : Bornology.IsBounded (prodFeasibleSet A bN))
    (hden : ∀ x ∈ prodFeasibleSet A bN, ∀ k : r, 0 < fracDen (d k) (d₀ k) x) :
    ∃ WStar : Matrix r (r ⊕ m) ℝ,
      IsMolpDualParetoOpt (molpSlackMatrix (multiPrimalBlockMatrix A bN d d₀))
        multiPrimalRhs (molpSlackObj (γ • multiPrimalObjMatrix c c₀)) WStar := by
  let A' := multiPrimalBlockMatrix A bN d d₀
  let C' := γ • multiPrimalObjMatrix c c₀
  have hcomp : IsCompact ((C' *ᵥ ·) '' {u : p ⊕ Unit → ℝ | A' *ᵥ u ≤ multiPrimalRhs ∧ 0 ≤ u}) := by
    rw [image_smul_multiPrimalObjMatrix_eq]
    exact (isCompact_multiObjImage_of_isBounded A bN c c₀ d d₀ hne hbdd hden).image
      (continuous_const_smul γ)
  have h0 : (0 : r → ℝ) ∈ (C' *ᵥ ·) '' {u : p ⊕ Unit → ℝ | A' *ᵥ u ≤ multiPrimalRhs ∧ 0 ≤ u} :=
    ⟨0, ⟨by simpa only [Matrix.mulVec_zero] using zero_le_multiPrimalRhs, le_rfl⟩,
      Matrix.mulVec_zero C'⟩
  obtain ⟨zStar, hzStar_PO, -⟩ := exists_isParetoOptimalOn_ge_of_isCompact hcomp h0
  rw [← image_molpSlack_eq A' multiPrimalRhs C'] at hzStar_PO
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := hzStar_PO.mem
  have hxStar_PO : IsMolpPrimalParetoOpt (molpSlackMatrix A') multiPrimalRhs
      (molpSlackObj C') xStar :=
    isMolpPrimalParetoOpt_iff_isParetoOptimalOn.mpr ⟨hxStar_mem, hxStar_eq ▸ hzStar_PO⟩
  have hT9 := isMolpPrimalParetoOpt_iff_exists_dual_eq (m := r ⊕ m)
    (C := molpSlackObj C') multiPrimalRhs_ne_zero hxStar_mem
  obtain ⟨WStar, hWStar, hEq⟩ := hT9.1.mp hxStar_PO
  exact ⟨WStar, hT9.2 WStar hWStar hEq⟩

/-- Equal-division dual allocation `u_{ik} = (1 / |N|) * (WStar *ᵥ multiPrimalRhs) k` generated by
a dual matrix `WStar`. -/
noncomputable def multiEqualDualAlloc (N : Type*) [Fintype N] {r m : Type*} [Fintype r]
    [Fintype m] (WStar : Matrix r (r ⊕ m) ℝ) : N → r → ℝ :=
  fun _ k ↦ (1 / (Fintype.card N : ℝ)) * (WStar *ᵥ multiPrimalRhs) k

/-- Definitional equality for `multiEqualDualAlloc`. -/
theorem multiEqualDualAlloc_def (N : Type*) [Fintype N] {r m : Type*} [Fintype r] [Fintype m]
    (WStar : Matrix r (r ⊕ m) ℝ) :
    multiEqualDualAlloc N WStar =
      fun _ k ↦ (1 / (Fintype.card N : ℝ)) * (WStar *ᵥ multiPrimalRhs) k := rfl

/-- Coordinatewise evaluation formula for `multiEqualDualAlloc`. -/
@[simp, grind =]
theorem multiEqualDualAlloc_apply (N : Type*) [Fintype N] {r m : Type*} [Fintype r] [Fintype m]
    (WStar : Matrix r (r ⊕ m) ℝ) (i : N) (k : r) :
    multiEqualDualAlloc N WStar i k =
      (1 / (Fintype.card N : ℝ)) * (WStar *ᵥ multiPrimalRhs) k := rfl

/-- Explicit sum formula `(WStar *ᵥ multiPrimalRhs) k = ∑ j : r, WStar k (.inl j)`. -/
theorem mulVec_multiPrimalRhs_eq {r m : Type*} [Fintype r] [Fintype m]
    (WStar : Matrix r (r ⊕ m) ℝ) (k : r) :
    (WStar *ᵥ multiPrimalRhs) k = ∑ j : r, WStar k (.inl j) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, multiPrimalRhs]

/-- **Multiobjective dual stable-outcome and imputation theorem**:
if `WStar` is dual Pareto optimal for `D(N)` with `0 ≤ WStar *ᵥ multiPrimalRhs`, then
`multiEqualDualAlloc N WStar` is grand-coalition Pareto optimal, lies in `stableOutcomeSet`, and
lies in `imputationSet`. -/
theorem multiEqualDualAlloc_mem_stableOutcomeSet {N r m p : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype r] [Fintype m] [DecidableEq (r ⊕ m)] [Fintype p]
    {A : Matrix m p ℝ} {b : N → m → ℝ} {c : r → p → ℝ} {c₀ : r → ℝ} {d : r → p → ℝ}
    {d₀ : r → ℝ} {γ : ℝ} {WStar : Matrix r (r ⊕ m) ℝ} (hb : ∀ i : N, 0 ≤ b i)
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ)
    (hW : IsMolpDualParetoOpt
      (molpSlackMatrix (multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀))
      multiPrimalRhs (molpSlackObj (γ • multiPrimalObjMatrix c c₀)) WStar)
    (hNonneg : 0 ≤ WStar *ᵥ multiPrimalRhs) :
    GameTheory.IsParetoOptimalOn (multiObjProdGame A b c c₀ d d₀ γ Finset.univ)
        (∑ i : N, multiEqualDualAlloc N WStar i) ∧
      multiEqualDualAlloc N WStar ∈ stableOutcomeSet (multiObjProdGame A b c c₀ d d₀ γ) ∧
      multiEqualDualAlloc N WStar ∈ imputationSet (multiObjProdGame A b c c₀ d d₀ γ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_lt : (Fintype.card N : ℝ) < γ := (le_max_right _ _).trans_lt hγ
  have hγ_pos : 0 < γ := hcard_pos.trans hcard_lt
  let u := multiEqualDualAlloc N WStar
  have hu_nonneg : ∀ i : N, 0 ≤ u i := fun _ k ↦
    mul_nonneg (one_div_nonneg.mpr hcard_pos.le) (hNonneg k)
  have hu_sum_univ : ∑ i : N, u i = WStar *ᵥ multiPrimalRhs := by
    ext k
    simp only [Finset.sum_apply, u, multiEqualDualAlloc_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  let A'_N := multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀
  let C'_γ := γ • multiPrimalObjMatrix c c₀
  have hne_u : {x : p ⊕ Unit → ℝ | A'_N *ᵥ x ≤ multiPrimalRhs ∧ 0 ≤ x}.Nonempty :=
    ⟨0, by simpa only [Matrix.mulVec_zero] using zero_le_multiPrimalRhs, le_rfl⟩
  have hPO_img : GameTheory.IsParetoOptimalOn
      ((γ • ·) '' multiObjImage A (coalitionRes b Finset.univ) c c₀ d d₀)
      (WStar *ᵥ multiPrimalRhs) := by
    have h1 := molpDualObj_mem_paretoOptimalOn_of_slack_dualParetoOpt hne_u hW
    rwa [image_smul_multiPrimalObjMatrix_eq] at h1
  have hPO_univ : GameTheory.IsParetoOptimalOn (multiObjProdGame A b c c₀ d d₀ γ Finset.univ)
      (∑ i : N, u i) := by
    rw [hu_sum_univ, multiObjProdGame_univ, isParetoOptimalOn_paretoDownwardNonneg_iff]
    exact ⟨hNonneg, hPO_img⟩
  have hSO : u ∈ stableOutcomeSet (multiObjProdGame A b c c₀ d d₀ γ) := by
    refine ⟨hu_nonneg, fun S hS ↦ ?_⟩
    by_cases hSU : S = Finset.univ
    · subst hSU
      exact fun h ↦ h.2 hPO_univ
    · rintro ⟨hmem, hnotPO⟩
      rw [multiObjProdGame_of_proper A b c c₀ d d₀ γ hS hSU] at hmem hnotPO
      obtain ⟨_, z, hzPO, hlt⟩ :=
        mem_paretoDownwardNonneg_and_not_isParetoOptimalOn_iff.mp ⟨hmem, hnotPO⟩
      have hz_TN : z ∈ multiObjImage A (coalitionRes b Finset.univ) c c₀ d d₀ :=
        multiObjImage_mono_of_le A (coalitionRes_mono_of_nonneg hb (Finset.subset_univ S))
          c c₀ d d₀ hzPO.mem
      have hγz_mem : γ • z ∈ (C'_γ *ᵥ ·) ''
          {x : p ⊕ Unit → ℝ | A'_N *ᵥ x ≤ multiPrimalRhs ∧ 0 ≤ x} := by
        rw [image_smul_multiPrimalObjMatrix_eq]
        exact ⟨z, hz_TN, rfl⟩
      rw [← image_molpSlack_eq A'_N multiPrimalRhs C'_γ] at hγz_mem
      obtain ⟨x_univ, hx_univ, hx_eq⟩ := hγz_mem
      have hwd := molp_weak_duality hx_univ hW.1
      have hcardS : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have hdiv : γ⁻¹ ≤ (S.card : ℝ) / (Fintype.card N : ℝ) := by
        rw [← one_div]
        calc 1 / γ ≤ 1 / (Fintype.card N : ℝ) := one_div_le_one_div_of_le hcard_pos hcard_lt.le
          _ = 1 * (1 / (Fintype.card N : ℝ)) := (one_mul _).symm
          _ ≤ (S.card : ℝ) * (1 / (Fintype.card N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardS (one_div_nonneg.mpr hcard_pos.le)
          _ = (S.card : ℝ) / (Fintype.card N : ℝ) := by ring
      have hsumS : ∑ i ∈ S, u i = ((S.card : ℝ) / (Fintype.card N : ℝ)) •
          (WStar *ᵥ multiPrimalRhs) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u, multiEqualDualAlloc_apply,
          Finset.sum_const, nsmul_eq_mul]
        ring
      have hinv_lt : γ⁻¹ • (WStar *ᵥ multiPrimalRhs) < z := by
        have hle : γ⁻¹ • (WStar *ᵥ multiPrimalRhs) ≤ ∑ i ∈ S, u i := by
          rw [hsumS]
          intro k
          exact mul_le_mul_of_nonneg_right hdiv (hNonneg k)
        exact lt_of_le_of_lt hle hlt
      have hdual_lt : molpDualObj multiPrimalRhs WStar <
          molpPrimalObj (molpSlackObj C'_γ) x_univ := by
        rw [hx_eq, molpDualObj_def]
        obtain ⟨hle, k₀, hlt_k₀⟩ := Pi.lt_def.mp hinv_lt
        refine Pi.lt_def.mpr ⟨fun k ↦ ?_, k₀, ?_⟩
        · have hk := mul_le_mul_of_nonneg_left (hle k) hγ_pos.le
          simpa [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hγ_pos.ne'] using hk
        · have hk := mul_lt_mul_of_pos_left hlt_k₀ hγ_pos
          simpa [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hγ_pos.ne'] using hk
      exact hwd hdual_lt
  exact ⟨hPO_univ, hSO, mem_imputationSet_of_mem_stableOutcomeSet_of_isParetoOptimalOn hSO hPO_univ⟩

private lemma recessionCone_zero_of_isBounded {m p : Type*} [Fintype p] {A : Matrix m p ℝ}
    {bS : m → ℝ} (hne : (prodFeasibleSet A bS).Nonempty)
    (hbdd : Bornology.IsBounded (prodFeasibleSet A bS)) {y : p → ℝ} (hy0 : 0 ≤ y)
    (hAy : A *ᵥ y ≤ 0) : y = 0 := by
  obtain ⟨x₀, hx₀A, hx₀0⟩ := hne
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hray : ∀ s : ℝ, 0 ≤ s → x₀ + s • y ∈ prodFeasibleSet A bS := fun s hs ↦
    ⟨fun i ↦ by
      have hi₁ := hx₀A i
      have hi₃ : (A *ᵥ y) i ≤ 0 := hAy i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith,
      fun j ↦ add_nonneg (hx₀0 j) (mul_nonneg hs (hy0 j))⟩
  ext j
  by_contra hj
  have hj_pos : 0 < y j := lt_of_le_of_ne (hy0 j) (Ne.symm hj)
  have hR0 : 0 ≤ R := by
    have h0 := hR ⟨hx₀A, hx₀0⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at h0
    exact (norm_nonneg _).trans h0
  let s : ℝ := (R + 1 + ‖x₀ j‖) / y j
  have hs_nonneg : 0 ≤ s := div_nonneg (by positivity) hj_pos.le
  have hmem := hR (hray s hs_nonneg)
  simp only [Metric.mem_closedBall, dist_zero_right] at hmem
  have hj_le : ‖(x₀ + s • y) j‖ ≤ ‖x₀ + s • y‖ := norm_le_pi_norm (x₀ + s • y) j
  have hs_eq : (x₀ + s • y) j = x₀ j + (R + 1 + ‖x₀ j‖) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s]
    field_simp [hj_pos.ne']
  have hnorm_ge : R + 1 ≤ ‖(x₀ + s • y) j‖ := by
    rw [hs_eq, Real.norm_eq_abs]
    have h1 : 0 ≤ x₀ j + ‖x₀ j‖ := by
      rw [Real.norm_eq_abs]; linarith [neg_abs_le (x₀ j)]
    rw [abs_of_nonneg (by linarith)]
    linarith
  linarith

/-- When every objective numerator is nonnegative throughout `D_N`, every dual Pareto optimal
`WStar` automatically satisfies `0 ≤ WStar *ᵥ multiPrimalRhs`, so `multiEqualDualAlloc N WStar`
lies in `stableOutcomeSet` and `imputationSet`. -/
theorem multiEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg {N r m p : Type*} [Fintype N]
    [Nonempty N] [DecidableEq N] [Fintype r] [Fintype m] [DecidableEq (r ⊕ m)] [Fintype p]
    {A : Matrix m p ℝ} {b : N → m → ℝ} {c : r → p → ℝ} {c₀ : r → ℝ} {d : r → p → ℝ}
    {d₀ : r → ℝ} {γ : ℝ} {WStar : Matrix r (r ⊕ m) ℝ} (hb : ∀ i : N, 0 ≤ b i)
    (hne : (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty)
    (hbdd : Bornology.IsBounded (prodFeasibleSet A (coalitionRes b Finset.univ)))
    (hden : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
      ∀ k : r, 0 < fracDen (d k) (d₀ k) x)
    (hNum : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
      ∀ k : r, 0 ≤ fracNum (c k) (c₀ k) x)
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ)
    (hW : IsMolpDualParetoOpt
      (molpSlackMatrix (multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀))
      multiPrimalRhs (molpSlackObj (γ • multiPrimalObjMatrix c c₀)) WStar) :
    GameTheory.IsParetoOptimalOn (multiObjProdGame A b c c₀ d d₀ γ Finset.univ)
        (∑ i : N, multiEqualDualAlloc N WStar i) ∧
      multiEqualDualAlloc N WStar ∈ stableOutcomeSet (multiObjProdGame A b c c₀ d d₀ γ) ∧
      multiEqualDualAlloc N WStar ∈ imputationSet (multiObjProdGame A b c c₀ d d₀ γ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : 0 < γ := hcard_pos.trans ((le_max_right _ _).trans_lt hγ)
  let A'_N := multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀
  let C'_γ := γ • multiPrimalObjMatrix c c₀
  have hne_u : {x : p ⊕ Unit → ℝ | A'_N *ᵥ x ≤ multiPrimalRhs ∧ 0 ≤ x}.Nonempty :=
    ⟨0, by simpa only [Matrix.mulVec_zero] using zero_le_multiPrimalRhs, le_rfl⟩
  have hPO := molpDualObj_mem_paretoOptimalOn_of_slack_dualParetoOpt hne_u hW
  rw [image_smul_multiPrimalObjMatrix_eq] at hPO
  obtain ⟨z, ⟨⟨t, y⟩, ⟨ht, hy0, _, hAy⟩, rfl⟩, hz_eq⟩ := hPO.mem
  have hNonneg : 0 ≤ WStar *ᵥ multiPrimalRhs := by
    rw [← hz_eq]
    intro k
    simp only [Pi.smul_apply, smul_eq_mul]
    refine mul_nonneg hγ_pos.le ?_
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hy_eq : y = 0 := recessionCone_zero_of_isBounded hne hbdd hy0 (by simpa using hAy)
      simp [hy_eq]
    · have hx_mem : t⁻¹ • y ∈ prodFeasibleSet A (coalitionRes b Finset.univ) := by
        refine ⟨fun i ↦ ?_, smul_nonneg (inv_pos.mpr ht_pos).le hy0⟩
        have hi := hAy i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_nonpos,
          Matrix.mulVec_smul] at hi ⊢
        have hmul := mul_le_mul_of_nonneg_left hi (inv_pos.mpr ht_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hmul
      have hden_pos := hden (t⁻¹ • y) hx_mem k
      have hnum_nonneg := hNum (t⁻¹ • y) hx_mem k
      have hobj_nonneg : 0 ≤ fracObj (c k) (c₀ k) (d k) (d₀ k) (t⁻¹ • y) :=
        div_nonneg hnum_nonneg hden_pos.le
      have hprod_eq : multiTransformedObj c c₀ (t, y) k =
          (t * fracDen (d k) (d₀ k) (t⁻¹ • y)) *
            fracObj (c k) (c₀ k) (d k) (d₀ k) (t⁻¹ • y) := by
        rw [fracObj_apply, mul_assoc, mul_div_cancel₀ _ hden_pos.ne']
        simp only [multiTransformedObj_apply, fracNum_apply, dotProduct_smul, smul_eq_mul]
        field_simp [ht_pos.ne']
      rw [hprod_eq]
      exact mul_nonneg (mul_nonneg ht_pos.le hden_pos.le) hobj_nonneg
  exact multiEqualDualAlloc_mem_stableOutcomeSet hb hγ hW hNonneg

private lemma mem_molpDualSet_molpSlack_of_weights {r m p : Type*} [Fintype r] [Fintype m]
    [DecidableEq m] [Fintype p] {A : Matrix m p ℝ} {C : Matrix r p ℝ} {W : Matrix r m ℝ}
    (lam : r → ℝ) (hlam : ∀ k, 0 < lam k)
    (hW_nonneg : ∀ i : m, 0 ≤ (Wᵀ *ᵥ lam) i)
    (hCA : ∀ j : p, (Cᵀ *ᵥ lam) j ≤ (Aᵀ *ᵥ (Wᵀ *ᵥ lam)) j) :
    W ∈ molpDualSet (molpSlackMatrix A) (molpSlackObj C) := by
  rw [mem_molpDualSet_iff_exists_pos_weights]
  refine ⟨lam, hlam, fun col ↦ ?_⟩
  rcases col with j | i
  · have hC : ((molpSlackObj (m := m) C)ᵀ *ᵥ lam) (.inl j) = (Cᵀ *ᵥ lam) j := by
      rw [molpSlackObj_def]; simp [Matrix.mulVec, dotProduct]
    have hWA : ((W * molpSlackMatrix A)ᵀ *ᵥ lam) (.inl j) = (Aᵀ *ᵥ (Wᵀ *ᵥ lam)) j := by
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, molpSlackMatrix_def]
      simp [Matrix.mulVec, dotProduct]
    rw [hC, hWA]
    exact hCA j
  · have hC : ((molpSlackObj (m := m) C)ᵀ *ᵥ lam) (.inr i) = 0 := by
      rw [molpSlackObj_def]; simp [Matrix.mulVec, dotProduct]
    have hWA : ((W * molpSlackMatrix A)ᵀ *ᵥ lam) (.inr i) = (Wᵀ *ᵥ lam) i := by
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, molpSlackMatrix_def]
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [hC, hWA]
    exact hW_nonneg i

private lemma isCompact_fin1_interval_two :
    IsCompact (prodFeasibleSet (Matrix.of ![![(1 : ℝ)]]) (coalitionRes (fun _ : Fin 2 ↦ ![1])
      Finset.univ)) := by
  have hEq : prodFeasibleSet (Matrix.of ![![(1 : ℝ)]])
      (coalitionRes (fun _ : Fin 2 ↦ ![1]) Finset.univ) =
      Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 2 := by
    ext x
    simp only [mem_prodFeasibleSet_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, coalitionRes_apply, Fin.sum_univ_two, Set.mem_univ_pi, Set.mem_Icc,
      Pi.le_def, Pi.zero_apply]
    constructor
    · intro ⟨h1, h2⟩ j
      rw [Subsingleton.elim j 0]
      have h10 := h1 0
      simp only [Matrix.cons_val_zero, one_mul] at h10
      exact ⟨h2 0, by linarith⟩
    · intro h
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [Subsingleton.elim i 0]
        simp only [Matrix.cons_val_zero, one_mul]
        linarith [(h 0).2]
      · rw [Subsingleton.elim j 0]; exact (h 0).1
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- **Note 4a (First-column formula counterexample)**: under all standing assumptions
(nonnegative endowments, nonempty compact `D_N`, positive denominators, positive numerators
everywhere, and `γ > max (γ*, n)`), there exists a dual Pareto optimal `WStar` of `D(N)` with
`WStar k (.inl 0) = 0` and `WStar k (.inl 1) > 0`. The literal first-column formula
`uLit i k = (1 / |N|) * WStar k (.inl 0)` equals `0` and lies outside both `stableOutcomeSet`
and `imputationSet`, whereas `multiEqualDualAlloc (Fin 2) WStar` lies in both. -/
theorem exists_dualParetoOpt_first_col_not_mem_stableOutcomeSet :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 2 → Fin 1 → ℝ) (c : Fin 2 → Fin 1 → ℝ)
      (c₀ : Fin 2 → ℝ) (d : Fin 2 → Fin 1 → ℝ) (d₀ : Fin 2 → ℝ) (γ : ℝ)
      (WStar : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ),
      (∀ i : Fin 2, 0 ≤ b i) ∧
      (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty ∧
      IsCompact (prodFeasibleSet A (coalitionRes b Finset.univ)) ∧
      (∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
        ∀ k : Fin 2, 0 < fracDen (d k) (d₀ k) x) ∧
      (∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
        ∀ k : Fin 2, 0 < fracNum (c k) (c₀ k) x) ∧
      max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ ∧
      IsMolpDualParetoOpt
        (molpSlackMatrix (multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀))
        multiPrimalRhs (molpSlackObj (γ • multiPrimalObjMatrix c c₀)) WStar ∧
      (∀ k : Fin 2, WStar k (.inl 0) = 0 ∧ 0 < WStar k (.inl 1)) ∧
      let uLit : Fin 2 → Fin 2 → ℝ :=
        fun _ k ↦ (1 / (Fintype.card (Fin 2) : ℝ)) * WStar k (.inl 0)
      uLit ∉ stableOutcomeSet (multiObjProdGame A b c c₀ d d₀ γ) ∧
      uLit ∉ imputationSet (multiObjProdGame A b c c₀ d d₀ γ) ∧
      multiEqualDualAlloc (Fin 2) WStar ∈ stableOutcomeSet (multiObjProdGame A b c c₀ d d₀ γ) ∧
      multiEqualDualAlloc (Fin 2) WStar ∈ imputationSet (multiObjProdGame A b c c₀ d d₀ γ) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let b : Fin 2 → Fin 1 → ℝ := fun _ ↦ ![1]
  let c : Fin 2 → Fin 1 → ℝ := 0
  let c₀ : Fin 2 → ℝ := fun _ ↦ 1
  let d : Fin 2 → Fin 1 → ℝ := 0
  let d₀ : Fin 2 → ℝ := fun _ ↦ 1
  let γ : ℝ := 3
  let WStar : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ := Matrix.of fun _ ↦ Sum.elim ![0, 3] 0
  have hb : ∀ i : Fin 2, 0 ≤ b i := fun _ j ↦ by fin_cases j; simp [b]
  have hne : (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty :=
    ⟨0, fun i ↦ by fin_cases i; simp [A, b], le_rfl⟩
  have hcomp : IsCompact (prodFeasibleSet A (coalitionRes b Finset.univ)) :=
    isCompact_fin1_interval_two
  have hden : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
      ∀ k : Fin 2, 0 < fracDen (d k) (d₀ k) x := fun _ _ _ ↦ by simp [fracDen_apply, d, d₀]
  have hnum : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
      ∀ k : Fin 2, 0 < fracNum (c k) (c₀ k) x := fun _ _ _ ↦ by simp [fracNum_apply, c, c₀]
  have hγ : max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ := by
    rw [max_maxBalancedWeightSum_card_eq]; norm_num [γ]
  let A'_N := multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀
  let C'_γ := γ • multiPrimalObjMatrix c c₀
  let xStar : (Fin 1 ⊕ Unit) ⊕ (Fin 2 ⊕ Fin 1) → ℝ :=
    Sum.elim (Sum.elim 0 (fun () ↦ 1)) (Sum.elim 0 (fun _ ↦ 2))
  have hxStar_mem : xStar ∈ molpPrimalSet (molpSlackMatrix A'_N) multiPrimalRhs := by
    rw [molpPrimalSet_def, molpSlackMatrix_def]
    refine ⟨funext fun row ↦ ?_, ?_⟩
    · rcases row with k | i
      · fin_cases k <;> simp [A'_N, d, d₀, xStar, Matrix.fromCols_mulVec,
          multiPrimalBlockMatrix_mulVec_inl]
      · rw [Subsingleton.elim i 0]
        simp [A'_N, A, b, d, d₀, xStar, Matrix.fromCols_mulVec,
          multiPrimalBlockMatrix_mulVec_inr, coalitionRes_apply]
    · rintro ((j | ⟨⟩) | (k | i)) <;> simp [xStar]
  have hW_feas : WStar ∈ molpDualSet (molpSlackMatrix A'_N) (molpSlackObj C'_γ) := by
    refine mem_molpDualSet_molpSlack_of_weights (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (fun row ↦ ?_) (fun col ↦ ?_)
    · rcases row with k | i
      · fin_cases k <;> simp [WStar, Matrix.mulVec, dotProduct]
      · rw [Subsingleton.elim i 0]; simp [WStar, Matrix.mulVec, dotProduct]
    · rcases col with j | ⟨⟩
      · rw [Subsingleton.elim j 0]; simp [A'_N, C'_γ, WStar, c, d, Matrix.mulVec, dotProduct]
      · simp [A'_N, C'_γ, WStar, c₀, d₀, γ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two]
  have hEq : molpPrimalObj (molpSlackObj C'_γ) xStar = molpDualObj multiPrimalRhs WStar := by
    rw [molpPrimalObj_def, molpDualObj_def, molpSlackObj_def]
    ext k
    fin_cases k <;> simp [C'_γ, c, c₀, γ, xStar, WStar, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  have hW_PO := (molp_paretoOpt_of_obj_eq hxStar_mem hW_feas hEq).2
  have hNonneg : 0 ≤ WStar *ᵥ multiPrimalRhs := by
    intro k
    fin_cases k <;> simp [WStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hT10 := multiEqualDualAlloc_mem_stableOutcomeSet hb hγ hW_PO hNonneg
  let uLit : Fin 2 → Fin 2 → ℝ :=
    fun _ k ↦ (1 / (Fintype.card (Fin 2) : ℝ)) * WStar k (.inl 0)
  have huLit_zero : uLit = 0 := by ext i k; simp [uLit, WStar]
  have h3_eq : WStar *ᵥ multiPrimalRhs = fun _ ↦ 3 := by
    ext k; fin_cases k <;> simp [WStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hsum_alloc : ∑ i : Fin 2, multiEqualDualAlloc (Fin 2) WStar i = WStar *ᵥ multiPrimalRhs := by
    ext k
    simp only [Finset.sum_apply, multiEqualDualAlloc_apply, Finset.sum_const, Finset.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hPO_3 : GameTheory.IsParetoOptimalOn (multiObjProdGame A b c c₀ d d₀ γ Finset.univ)
      (WStar *ᵥ multiPrimalRhs) := hsum_alloc ▸ hT10.1
  have h0_mem : (0 : Fin 2 → ℝ) ∈ multiObjProdGame A b c c₀ d d₀ γ Finset.univ := by
    rw [multiObjProdGame_univ]
    have hPO' := hPO_3
    rw [multiObjProdGame_univ, isParetoOptimalOn_paretoDownwardNonneg_iff] at hPO'
    exact ⟨le_rfl, WStar *ᵥ multiPrimalRhs, hPO'.2, hNonneg⟩
  have h0_notPO : ¬ GameTheory.IsParetoOptimalOn (multiObjProdGame A b c c₀ d d₀ γ Finset.univ)
      0 := by
    intro h0
    have heq0 := h0.eq_of_le hPO_3.mem hNonneg
    have h0' := congrFun heq0 0
    rw [h3_eq] at h0'
    norm_num at h0'
  have hW_cols : ∀ k : Fin 2, WStar k (.inl 0) = 0 ∧ 0 < WStar k (.inl 1) := fun _ ↦
    ⟨by simp [WStar], by simp [WStar]⟩
  have hsum_uLit : ∑ i : Fin 2, uLit i = 0 := by rw [huLit_zero]; simp
  have huLit_notSO : uLit ∉ stableOutcomeSet (multiObjProdGame A b c c₀ d d₀ γ) := by
    intro hSO
    have hmem0 : (∑ i : Fin 2, uLit i) ∈ multiObjProdGame A b c c₀ d d₀ γ Finset.univ := by
      rw [hsum_uLit]; exact h0_mem
    have hnotPO0 : ¬ GameTheory.IsParetoOptimalOn (multiObjProdGame A b c c₀ d d₀ γ Finset.univ)
        (∑ i : Fin 2, uLit i) := by
      rw [hsum_uLit]; exact h0_notPO
    exact hSO.2 Finset.univ Finset.univ_nonempty ⟨hmem0, hnotPO0⟩
  have huLit_notImp : uLit ∉ imputationSet (multiObjProdGame A b c c₀ d d₀ γ) := by
    intro hImp; have hPO := hImp.2.1; rw [hsum_uLit] at hPO; exact h0_notPO hPO
  exact ⟨A, b, c, c₀, d, d₀, γ, WStar, hb, hne, hcomp, hden, hnum, hγ, hW_PO, hW_cols,
    huLit_notSO, huLit_notImp, hT10.2.1, hT10.2.2⟩

/-- **Note 4b (Negative dual entry under `I^C = ∅`)**: even when `D_N = [0, 2]` is nonempty
and compact, `0 ≤ b i`, `fracDen = 1 > 0`, and `posNumIndexSet D_N c c₀ = Set.univ` (`I^C = ∅`),
there exists a dual Pareto optimal `WStar` of `D(N)` whose dual objective `WStar *ᵥ multiPrimalRhs`
has a negative entry, so `multiEqualDualAlloc (Fin 2) WStar` violates nonnegativity and lies outside
`stableOutcomeSet`. -/
theorem exists_dualParetoOpt_neg_coord_under_posNumIndexSet_eq_univ :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 2 → Fin 1 → ℝ) (c : Fin 2 → Fin 1 → ℝ)
      (c₀ : Fin 2 → ℝ) (d : Fin 2 → Fin 1 → ℝ) (d₀ : Fin 2 → ℝ) (γ : ℝ)
      (WStar : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ),
      (∀ i : Fin 2, 0 ≤ b i) ∧
      (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty ∧
      IsCompact (prodFeasibleSet A (coalitionRes b Finset.univ)) ∧
      (∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
        ∀ k : Fin 2, 0 < fracDen (d k) (d₀ k) x) ∧
      posNumIndexSet (prodFeasibleSet A (coalitionRes b Finset.univ)) c c₀ = Set.univ ∧
      max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ ∧
      IsMolpDualParetoOpt
        (molpSlackMatrix (multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀))
        multiPrimalRhs (molpSlackObj (γ • multiPrimalObjMatrix c c₀)) WStar ∧
      (WStar *ᵥ multiPrimalRhs) 0 < 0 ∧
      (∀ i : Fin 2, ¬ (0 ≤ multiEqualDualAlloc (Fin 2) WStar i)) ∧
      multiEqualDualAlloc (Fin 2) WStar ∉ stableOutcomeSet (multiObjProdGame A b c c₀ d d₀ γ) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let b : Fin 2 → Fin 1 → ℝ := fun _ ↦ ![1]
  let c : Fin 2 → Fin 1 → ℝ := ![ ![1], ![-1] ]
  let c₀ : Fin 2 → ℝ := ![-1, 1]
  let d : Fin 2 → Fin 1 → ℝ := 0
  let d₀ : Fin 2 → ℝ := fun _ ↦ 1
  let γ : ℝ := 3
  let WStar : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.of ![Sum.elim ![-3, 0] 0, Sum.elim ![3, 0] 0]
  have hb : ∀ i : Fin 2, 0 ≤ b i := fun _ j ↦ by fin_cases j; simp [b]
  have hne : (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty :=
    ⟨0, fun i ↦ by fin_cases i; simp [A, b], le_rfl⟩
  have hcomp : IsCompact (prodFeasibleSet A (coalitionRes b Finset.univ)) :=
    isCompact_fin1_interval_two
  have hden : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
      ∀ k : Fin 2, 0 < fracDen (d k) (d₀ k) x := fun _ _ _ ↦ by simp [fracDen_apply, d, d₀]
  have hposNum : posNumIndexSet (prodFeasibleSet A (coalitionRes b Finset.univ)) c c₀ =
      Set.univ := by
    ext k; simp only [mem_posNumIndexSet_iff, Set.mem_univ, iff_true]
    fin_cases k
    · refine ⟨![2], ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · rw [Subsingleton.elim i 0]; simp [A, b, Matrix.mulVec, dotProduct, coalitionRes_apply]
      · rw [Subsingleton.elim j 0]; norm_num
      · simp [fracNum_apply, c, c₀, dotProduct]
    · refine ⟨![0], ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · rw [Subsingleton.elim i 0]; simp [A, b, Matrix.mulVec, dotProduct, coalitionRes_apply]
      · rw [Subsingleton.elim j 0]; norm_num
      · simp [fracNum_apply, c, c₀, dotProduct]
  have hγ : max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ := by
    rw [max_maxBalancedWeightSum_card_eq]; norm_num [γ]
  let A'_N := multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀
  let C'_γ := γ • multiPrimalObjMatrix c c₀
  let xStar : (Fin 1 ⊕ Unit) ⊕ (Fin 2 ⊕ Fin 1) → ℝ :=
    Sum.elim (Sum.elim 0 (fun () ↦ 1)) (Sum.elim 0 (fun _ ↦ 2))
  have hxStar_mem : xStar ∈ molpPrimalSet (molpSlackMatrix A'_N) multiPrimalRhs := by
    rw [molpPrimalSet_def, molpSlackMatrix_def]
    refine ⟨funext fun row ↦ ?_, ?_⟩
    · rcases row with k | i
      · fin_cases k <;> simp [A'_N, d, d₀, xStar, Matrix.fromCols_mulVec,
          multiPrimalBlockMatrix_mulVec_inl]
      · rw [Subsingleton.elim i 0]
        simp [A'_N, A, b, d, d₀, xStar, Matrix.fromCols_mulVec,
          multiPrimalBlockMatrix_mulVec_inr, coalitionRes_apply]
    · rintro ((j | ⟨⟩) | (k | i)) <;> simp [xStar]
  have hW_feas : WStar ∈ molpDualSet (molpSlackMatrix A'_N) (molpSlackObj C'_γ) := by
    refine mem_molpDualSet_molpSlack_of_weights ![1, 2] (fun k ↦ by fin_cases k <;> norm_num)
      (fun row ↦ ?_) (fun col ↦ ?_)
    · rcases row with k | i
      · fin_cases k <;> simp [WStar, Matrix.mulVec, dotProduct]
      · rw [Subsingleton.elim i 0]; simp [WStar, Matrix.mulVec, dotProduct]
    · rcases col with j | ⟨⟩
      · rw [Subsingleton.elim j 0]
        simp [A'_N, C'_γ, WStar, c, d, γ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · simp [A'_N, C'_γ, WStar, c₀, d₀, γ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two]
  have hEq : molpPrimalObj (molpSlackObj C'_γ) xStar = molpDualObj multiPrimalRhs WStar := by
    rw [molpPrimalObj_def, molpDualObj_def, molpSlackObj_def]
    ext k
    fin_cases k <;> simp [C'_γ, c, c₀, γ, xStar, WStar, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  have hW_PO := (molp_paretoOpt_of_obj_eq hxStar_mem hW_feas hEq).2
  have hneg : (WStar *ᵥ multiPrimalRhs) 0 < 0 := by
    simp [WStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hnot_nonneg : ∀ i : Fin 2, ¬ (0 ≤ multiEqualDualAlloc (Fin 2) WStar i) := fun i h0 ↦ by
    have hi0 := h0 0
    simp only [multiEqualDualAlloc_apply, Fintype.card_fin, Nat.cast_ofNat, Pi.zero_apply] at hi0
    linarith
  exact ⟨A, b, c, c₀, d, d₀, γ, WStar, hb, hne, hcomp, hden, hposNum, hγ, hW_PO, hneg,
    hnot_nonneg, fun hSO ↦ hnot_nonneg 0 (hSO.1 0)⟩

end AugmentedMolpAndStableOutcome

/-! ### 4. Joint `Fin 3` benchmark (balancedness and dual stable outcome simultaneously) -/

section JointBenchmark

/-- Joint non-vacuity benchmark on `N = Fin 3`, `r = Fin 2` objectives, `m = Fin 2` resources,
and `p = Fin 2` goods with positive pairwise distinct endowments, non-constant objectives and
denominators, and an explicit dual Pareto optimal `WStar` witnessing balancedness and dual
stable-outcome and imputation membership simultaneously. -/
theorem exists_joint_multiObj_benchmark_fin3 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 3 → Fin 2 → ℝ) (c : Fin 2 → Fin 2 → ℝ)
      (c₀ : Fin 2 → ℝ) (d : Fin 2 → Fin 2 → ℝ) (d₀ : Fin 2 → ℝ) (γ : ℝ)
      (WStar : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      (∀ i j : Fin 3, i ≠ j → b i ≠ b j) ∧
      (∀ i : Fin 3, 0 < b i) ∧
      d 0 ≠ d 1 ∧
      (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty ∧
      Bornology.IsBounded (prodFeasibleSet A (coalitionRes b Finset.univ)) ∧
      (∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
        ∀ k : Fin 2, 0 < fracDen (d k) (d₀ k) x) ∧
      (∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
        ∀ k : Fin 2, 0 < fracNum (c k) (c₀ k) x) ∧
      max (maxBalancedWeightSum (Fin 3)) (Fintype.card (Fin 3)) < γ ∧
      IsBalancedSetGame (multiObjProdGame A b c c₀ d d₀ γ) ∧
      IsMolpDualParetoOpt
        (molpSlackMatrix (multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀))
        multiPrimalRhs (molpSlackObj (γ • multiPrimalObjMatrix c c₀)) WStar ∧
      GameTheory.IsParetoOptimalOn (multiObjProdGame A b c c₀ d d₀ γ Finset.univ)
        (∑ i : Fin 3, multiEqualDualAlloc (Fin 3) WStar i) ∧
      multiEqualDualAlloc (Fin 3) WStar ∈ stableOutcomeSet (multiObjProdGame A b c c₀ d d₀ γ) ∧
      multiEqualDualAlloc (Fin 3) WStar ∈ imputationSet (multiObjProdGame A b c c₀ d d₀ γ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let b : Fin 3 → Fin 2 → ℝ := ![ ![1, 2], ![2, 1], ![1, 3] ]
  let c : Fin 2 → Fin 2 → ℝ := ![ ![2, 3], ![3, 2] ]
  let c₀ : Fin 2 → ℝ := ![1, 1]
  let d : Fin 2 → Fin 2 → ℝ := ![ ![1, 2], ![2, 1] ]
  let d₀ : Fin 2 → ℝ := ![1, 1]
  let γ : ℝ := 4
  let WStar : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.of ![Sum.elim ![44 / 7, 0] ![4 / 7, 0], Sum.elim ![0, 44 / 7] ![4 / 7, 0]]
  have hb_pos : ∀ i : Fin 3, 0 < b i := fun i ↦ by
    refine ⟨fun k ↦ by fin_cases i <;> fin_cases k <;> norm_num [b], ?_⟩
    intro h; have h0 := h 0; fin_cases i <;> simp [b] at h0 <;> norm_num at h0
  have hb_nonneg : ∀ i : Fin 3, 0 ≤ b i := fun i ↦ (hb_pos i).le
  have hb_dist : ∀ i j : Fin 3, i ≠ j → b i ≠ b j := fun i j hij heq ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    · have h := congrFun heq 0; simp [b] at h
    · have h := congrFun heq 1; simp [b] at h
    · have h := congrFun heq 0; simp [b] at h
    · have h := congrFun heq 0; simp [b] at h
    · have h := congrFun heq 1; simp [b] at h
    · have h := congrFun heq 0; simp [b] at h
  have hd_ne : d 0 ≠ d 1 := fun h ↦ by have h0 := congrFun h 0; simp [d] at h0
  have hbN : coalitionRes b Finset.univ = ![4, 6] := by
    ext k; fin_cases k <;> simp [coalitionRes_apply, b, Fin.sum_univ_three] <;> norm_num
  have hne : (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty :=
    ⟨0, fun i ↦ by rw [hbN]; fin_cases i <;> simp, le_rfl⟩
  have hbdd : Bornology.IsBounded (prodFeasibleSet A (coalitionRes b Finset.univ)) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨4, fun x ⟨hxA, hx0⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    have h0 := hxA 0; rw [hbN] at h0
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0
    have hx00 : 0 ≤ x 0 := hx0 0; have hx01 : 0 ≤ x 1 := hx0 1
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp only [Real.norm_eq_abs]
    · rw [abs_of_nonneg hx00]; linarith
    · rw [abs_of_nonneg hx01]; linarith
  have hden : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
      ∀ k : Fin 2, 0 < fracDen (d k) (d₀ k) x := by
    intro x ⟨_, hx0⟩
    have hx00 : 0 ≤ x 0 := hx0 0; have hx01 : 0 ≤ x 1 := hx0 1
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [fracDen_apply, d, d₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> linarith
  have hnum : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ),
      ∀ k : Fin 2, 0 < fracNum (c k) (c₀ k) x := by
    intro x ⟨_, hx0⟩
    have hx00 : 0 ≤ x 0 := hx0 0; have hx01 : 0 ≤ x 1 := hx0 1
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [fracNum_apply, c, c₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> linarith
  have hγ : max (maxBalancedWeightSum (Fin 3)) (Fintype.card (Fin 3)) < γ := by
    rw [max_maxBalancedWeightSum_card_eq]; norm_num [γ]
  have hbal := multiObjProdGame_isBalancedSetGame (c := c) (c₀ := c₀) hb_nonneg hne hbdd hden hγ
  let A'_N := multiPrimalBlockMatrix A (coalitionRes b Finset.univ) d d₀
  let C'_γ := γ • multiPrimalObjMatrix c c₀
  let xStar : (Fin 2 ⊕ Unit) ⊕ (Fin 2 ⊕ Fin 2) → ℝ :=
    Sum.elim (Sum.elim ![2 / 7, 2 / 7] (fun () ↦ 1 / 7)) 0
  have hxStar_mem : xStar ∈ molpPrimalSet (molpSlackMatrix A'_N) multiPrimalRhs := by
    rw [molpPrimalSet_def, molpSlackMatrix_def]
    refine ⟨funext fun row ↦ ?_, ?_⟩
    · rcases row with k | i
      · fin_cases k <;>
          simp [A'_N, d, d₀, xStar, Matrix.fromCols_mulVec,
            multiPrimalBlockMatrix_mulVec_inl, dotProduct, Fin.sum_univ_two] <;> norm_num
      · dsimp only [A'_N]; rw [hbN]; fin_cases i <;>
          simp [A, xStar, Matrix.fromCols_mulVec,
            multiPrimalBlockMatrix_mulVec_inr] <;> norm_num
    · rintro ((j | ⟨⟩) | (k | i))
      · fin_cases j <;> norm_num [xStar]
      · norm_num [xStar]
      · simp [xStar]
      · simp [xStar]
  have hW_feas : WStar ∈ molpDualSet (molpSlackMatrix A'_N) (molpSlackObj C'_γ) := by
    refine mem_molpDualSet_molpSlack_of_weights ![1, 1] (fun k ↦ by fin_cases k <;> norm_num)
      (fun row ↦ ?_) (fun col ↦ ?_)
    · rcases row with k | i
      · fin_cases k <;> (simp [WStar, Matrix.mulVec, dotProduct]; norm_num)
      · fin_cases i
        · simp [WStar, Matrix.mulVec, dotProduct]; norm_num
        · simp [WStar, Matrix.mulVec, dotProduct]
    · rcases col with j | ⟨⟩
      · fin_cases j <;>
          simp [A'_N, C'_γ, WStar, A, c, d, γ, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
      · dsimp only [A'_N]; rw [hbN]
        simp [C'_γ, WStar, c₀, d₀, γ, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two]
        norm_num
  have hEq : molpPrimalObj (molpSlackObj C'_γ) xStar = molpDualObj multiPrimalRhs WStar := by
    rw [molpPrimalObj_def, molpDualObj_def, molpSlackObj_def]
    ext k
    fin_cases k <;> simp [C'_γ, c, c₀, γ, xStar, WStar, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  have hW_PO := (molp_paretoOpt_of_obj_eq hxStar_mem hW_feas hEq).2
  have hT10 := multiEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg hb_nonneg hne hbdd hden
    (fun x hx k ↦ (hnum x hx k).le) hγ hW_PO
  exact ⟨A, b, c, c₀, d, d₀, γ, WStar, hb_dist, hb_pos, hd_ne, hne, hbdd, hden, hnum, hγ, hbal,
    hW_PO, hT10.1, hT10.2.1, hT10.2.2⟩

end JointBenchmark

end Papers.arxiv_1303_7041
