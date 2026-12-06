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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_1304_0065.Defs

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Rational Box Penalties and Correlatively Sparse Perturbed Sum-of-Squares

Rational-polynomial box-penalty extensions and correlatively sparse perturbed sum-of-squares (SOS)
theorems under standard Lean axioms for Muramatsu, Waki, and Tunçel, *A Perturbed Sums of Squares
Theorem for Polynomial Optimization and its Applications* (`arXiv:1304.0065v2`):

1. **Rational box penalties**: `ratBoxPenaltyFun`, monotonicity `ratBoxPenaltyFun_mono`, uniform box
   positivity `exists_ratBoxPenaltyFun_pos` and `exists_ratBoxPenaltyFun_pos_of_isPOPMinimizer`, and
   the degree-reducing quartic dominator identity `ratBoxPenaltyFun_quartic_example`.
2. **Correlative sparsity graph and Waki's sparse SOS relaxation**: `correlativeSparsityGraph`,
   clique-cover decompositions `exists_supported_decomp_of_clique_cover` and
   `forall_constr_mem_supported_of_clique_cover`, and Waki's relaxation (`IsWakiSparseMultSOS`,
   `wakiSparseSOSFeasibleSet`, `wakiSparseSOSOptVal`,
   `wakiSparseSOSFeasibleSet_subset_lasserreSOSFeasibleSet`,
   `wakiSparseSOSOptVal_le_lasserreSOSOptVal`).
3. **Correlatively sparse perturbed SOS**: `sparseBoxPenaltyPoly`, `sparseThetaBoxPoly`, positive
   box-penalty decompositions `exists_correlativeSparse_boxPenalty_decomp` and
   `exists_correlativeSparse_boxPenalty_decomp_of_pos_on_feasibleSet`, the correlatively sparse
   perturbed SOS theorem `correlativeSparse_perturbed_sos`, and specializations
   `correlativeSparse_perturbed_sos_of_isPOPMinimizer` and
   `correlativeSparse_perturbed_sos_of_clique_cover`.
4. **Statement-discrepancy counterexamples and chain witness**: `PaperLiteralRIP`, three-cycle
   refutation `not_correlativeSparse_perturbed_sos_of_paperLiteralRIP`, duplicate-clique separation
   `hasRunningIntersection_not_paperLiteralRIP_duplicate`, constraint-cover necessity
   `not_correlativeSparse_boxPenalty_pos_without_cover`, `r`-dependence of positive components
   `not_exists_r_indep_correlativeSparse_boxPenalty_decomp`, and the two-clique chain witness
   `exists_correlativeSparse_chain_witness`.

## Main declarations

- `Papers.arxiv_1304_0065.ratBoxPenaltyFun`, `exists_ratBoxPenaltyFun_pos`,
  `exists_ratBoxPenaltyFun_pos_of_isPOPMinimizer`, `ratBoxPenaltyFun_quartic_example`.
- `Papers.arxiv_1304_0065.correlativeSparsityGraph`, `exists_supported_decomp_of_clique_cover`,
  `forall_constr_mem_supported_of_clique_cover`, `IsWakiSparseMultSOS`,
  `wakiSparseSOSFeasibleSet`, `wakiSparseSOSOptVal`,
  `wakiSparseSOSFeasibleSet_subset_lasserreSOSFeasibleSet`,
  `wakiSparseSOSOptVal_le_lasserreSOSOptVal`.
- `Papers.arxiv_1304_0065.sparseBoxPenaltyPoly`, `sparseThetaBoxPoly`,
  `lasserre_netzer_unitBox_sos`, `grimm_netzer_schweighofer_box_decomp`,
  `exists_correlativeSparse_boxPenalty_decomp`,
  `exists_correlativeSparse_boxPenalty_decomp_of_pos_on_feasibleSet`,
  `correlativeSparse_perturbed_sos`, `correlativeSparse_perturbed_sos_of_isPOPMinimizer`,
  `correlativeSparse_perturbed_sos_of_clique_cover`.
- `Papers.arxiv_1304_0065.PaperLiteralRIP`,
  `not_correlativeSparse_perturbed_sos_of_paperLiteralRIP`,
  `hasRunningIntersection_not_paperLiteralRIP_duplicate`,
  `not_correlativeSparse_boxPenalty_pos_without_cover`,
  `not_exists_r_indep_correlativeSparse_boxPenalty_decomp`,
  `exists_correlativeSparse_chain_witness`.

## Source correspondence

Corresponds to `{newSec4.tex,appendix.tex}`:
- `newSec4.tex:4-24`: `ratBoxPenaltyFun`,
  `ratBoxPenaltyFun_def`, `ratBoxPenaltyFun_apply`, `ratBoxPenaltyFun_mono`,
  `exists_ratBoxPenaltyFun_pos`, `exists_ratBoxPenaltyFun_pos_of_isPOPMinimizer`,
  `ratBoxPenaltyFun_quartic_example`.
- `newSec4.tex:28-64`:
  `correlativeSparsityGraph`, `correlativeSparsityGraph_def`, `correlativeSparsityGraph_adj`,
  `exists_supported_decomp_of_clique_cover`, `forall_constr_mem_supported_of_clique_cover`,
  `IsWakiSparseMultSOS`, `isWakiSparseMultSOS_def`, `isWakiSparseMultSOS_iff`,
  `IsWakiSparseMultSOS.isLasserreMultSOS`, `wakiSparseSOSFeasibleSet`,
  `wakiSparseSOSFeasibleSet_def`, `mem_wakiSparseSOSFeasibleSet_iff`, `wakiSparseSOSOptVal`,
  `wakiSparseSOSOptVal_def`, `wakiSparseSOSFeasibleSet_subset_lasserreSOSFeasibleSet`,
  `wakiSparseSOSOptVal_le_lasserreSOSOptVal`.
- `newSec4.tex:96-182`, `appendix.tex:1-20`:
  `lasserre_netzer_unitBox_sos`, `grimm_netzer_schweighofer_box_decomp`,
  `Optimization.SumOfSquares.exists_isSumSq_add_smul_thetaBoxUnitPoly`,
  `Optimization.SumOfSquares.exists_supported_pos_decomp_box`,
  `Optimization.SumOfSquares.not_exists_supported_pos_decomp_diagonal`, and
  `Optimization.SumOfSquares.not_exists_supported_pos_decomp_three_cycle`,
  together with `sparseBoxPenaltyPoly`, `sparseBoxPenaltyPoly_def`, `eval_sparseBoxPenaltyPoly`,
  `sparseBoxPenaltyPoly_mem_supported`, `sparseBoxPenaltyPoly_univ`,
  `eval_sparseBoxPenaltyPoly_mono`, `sparseThetaBoxPoly`, `sparseThetaBoxPoly_def`,
  `eval_sparseThetaBoxPoly`, `isVarsBoundedSOS_sparseThetaBoxPoly`, `isVarsSOS_sparseThetaBoxPoly`,
  `sparseThetaBoxPoly_univ`, `exists_correlativeSparse_boxPenalty_decomp`,
  `exists_correlativeSparse_boxPenalty_decomp_of_pos_on_feasibleSet`,
  `correlativeSparse_perturbed_sos`, `correlativeSparse_perturbed_sos_of_isPOPMinimizer`,
  `correlativeSparse_perturbed_sos_of_clique_cover`, `PaperLiteralRIP`, `paperLiteralRIP_def`,
  `paperLiteralRIP_iff`, `not_correlativeSparse_perturbed_sos_of_paperLiteralRIP`,
  `hasRunningIntersection_not_paperLiteralRIP_duplicate`,
  `not_correlativeSparse_boxPenalty_pos_without_cover`,
  `not_exists_r_indep_correlativeSparse_boxPenalty_decomp`, `exists_correlativeSparse_chain_witness`
  (all new declarations in `Papers.arxiv_1304_0065`).

## Formalization Notes

1. **Running intersection display (`newSec4.tex:99`)**: `PaperLiteralRIP` quantifies `∃ t` without
   `t ≤ h` and writes `⊂` instead of `⊆`, admitting three-cycle families where Theorem 5
   (`newSec4.tex:120-125`) fails (`not_correlativeSparse_perturbed_sos_of_paperLiteralRIP`) while
   excluding repeated cliques (`hasRunningIntersection_not_paperLiteralRIP_duplicate`). Section 3
   uses `HasRunningIntersection`.
2. **Constraint covering (`newSec4.tex:108`)**: `\cup_{h=1}^p J_h = \{1, ..., m\}` holds for clique
   covers (`forall_constr_mem_supported_of_clique_cover`) and is stated explicitly for general RIP
   families (`not_correlativeSparse_boxPenalty_pos_without_cover`).
3. **Quantifier order and box domain in Lemma 6 and Lemma 14 (`newSec4.tex:135-142`,
   `appendix.tex:5-18`)**: the positive summands `g_h` depend on `r ≥ rTilde`
   (`not_exists_r_indep_correlativeSparse_boxPenalty_decomp`), and `B` is specialized to the
   compact Cartesian box `boxSet σ b`
   (`Optimization.SumOfSquares.not_exists_supported_pos_decomp_diagonal`).
-/

public section

namespace Papers.arxiv_1304_0065

open MvPolynomial Optimization.SumOfSquares Set

private lemma exists_nat_threshold_of_compact_mono_pos {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {φ : ℕ → X → ℝ}
    (hcont : ∀ r ≥ 1, ContinuousOn (φ r) K)
    (hmono : ∀ ⦃r₁ r₂ : ℕ⦄, 1 ≤ r₁ → r₁ ≤ r₂ → ∀ x ∈ K, φ r₁ x ≤ φ r₂ x)
    (hpt : ∀ x ∈ K, ∃ r ≥ 1, 0 < φ r x) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧ ∀ r ≥ rTilde, ∀ x ∈ K, 0 < φ r x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : {r : ℕ // 1 ≤ r} → Set K := fun r ↦ {x : K | 0 < φ r.1 x.1}
  have hU_open : ∀ r : {r : ℕ // 1 ≤ r}, IsOpen (U r) := fun r ↦
    isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.mp (hcont r.1 r.2))
  have hcover : (Set.univ : Set K) ⊆ ⋃ r : {r : ℕ // 1 ≤ r}, U r := fun x _ ↦
    let ⟨r, hr1, hrx⟩ := hpt x.1 x.2; Set.mem_iUnion.mpr ⟨⟨r, hr1⟩, hrx⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
  refine ⟨max 1 (s.sup Subtype.val), le_max_left _ _, fun r hr x hx ↦ ?_⟩
  obtain ⟨r₀, hr₀_mem, hr₀_pos⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (⟨x, hx⟩ : K)))
  have hr₀_le : r₀.1 ≤ r :=
    (Finset.le_sup (f := Subtype.val) hr₀_mem).trans ((le_max_right 1 _).trans hr)
  exact lt_of_lt_of_le hr₀_pos (hmono r₀.2 hr₀_le x hx)

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} {K : Set X} (hf : ∀ j ∈ s, ContinuousOn (f j) K) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert a t, f j x) = fun x ↦ f a x + ∑ j ∈ t, f j x := by
      ext x; exact Finset.sum_insert hat
    rw [hsum]; exact ha.add ht

private lemma eval_eq_of_mem_supported {σ : Type*} {W : Set σ} {q : MvPolynomial σ ℝ}
    (hq : q ∈ MvPolynomial.supported ℝ W) {x₁ x₂ : σ → ℝ}
    (hx : ∀ i ∈ W, x₁ i = x₂ i) : eval x₁ q = eval x₂ q := by
  rw [MvPolynomial.supported_eq_range_rename, AlgHom.mem_range] at hq; obtain ⟨q₀, rfl⟩ := hq
  have hfun : x₁ ∘ (Subtype.val : W → σ) = x₂ ∘ Subtype.val := funext fun ⟨i, hi⟩ ↦ hx i hi
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename, hfun]
/-! ### 1. Sums of squares of rational polynomials -/

section RationalBoxPenalty

/-- The rational box-penalty function
`ψ̃_r(x) = - ∑ j, eval x (fConstr j) * (1 - eval x (fConstr j) / eval x (gDom j)) ^ (2 * r)`. -/
@[expose]
noncomputable def ratBoxPenaltyFun {σ ι : Type*} [Fintype ι]
    (fConstr gDom : ι → MvPolynomial σ ℝ) (r : ℕ) (x : σ → ℝ) : ℝ :=
  - ∑ j : ι, eval x (fConstr j) * (1 - eval x (fConstr j) / eval x (gDom j)) ^ (2 * r)

theorem ratBoxPenaltyFun_def {σ ι : Type*} [Fintype ι]
    (fConstr gDom : ι → MvPolynomial σ ℝ) (r : ℕ) (x : σ → ℝ) :
    ratBoxPenaltyFun fConstr gDom r x =
      - ∑ j : ι, eval x (fConstr j) * (1 - eval x (fConstr j) / eval x (gDom j)) ^ (2 * r) := rfl

@[simp, grind =] theorem ratBoxPenaltyFun_apply {σ ι : Type*} [Fintype ι]
    (fConstr gDom : ι → MvPolynomial σ ℝ) (r : ℕ) (x : σ → ℝ) :
    ratBoxPenaltyFun fConstr gDom r x =
      - ∑ j : ι, eval x (fConstr j) * (1 - eval x (fConstr j) / eval x (gDom j)) ^ (2 * r) := rfl

private lemma eval_gDom_pos_of_dom {σ : Type*} {p g : MvPolynomial σ ℝ} {x : σ → ℝ}
    (hle : |eval x p| ≤ eval x g) (hne : eval x g ≠ 0) : 0 < eval x g :=
  lt_of_le_of_ne ((abs_nonneg _).trans hle) hne.symm

private lemma ratBoxPenalty_term_le {σ : Type*} {p g : MvPolynomial σ ℝ} {b : ℝ} {x : σ → ℝ}
    (hx : x ∈ boxSet σ b) (hle : |eval x p| ≤ eval x g) (hne : eval x g ≠ 0)
    {r : ℕ} (hr : 1 ≤ r) :
    eval x p * (1 - eval x p / eval x g) ^ (2 * r) ≤ polyBoxMax g b / (2 * (r : ℝ)) := by
  have hg_pos : 0 < eval x g := eval_gDom_pos_of_dom hle hne
  have hg_max : eval x g ≤ polyBoxMax g b := (le_abs_self _).trans (abs_eval_le_polyBoxMax g hx)
  rcases lt_or_ge (eval x p) 0 with hneg | hnn
  · have hpow : 0 ≤ (1 - eval x p / eval x g) ^ (2 * r) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
    exact (mul_nonpos_of_nonpos_of_nonneg hneg.le hpow).trans
      (div_nonneg (hg_pos.le.trans hg_max) (by positivity))
  · let t : ℝ := eval x p / eval x g
    have hbern := mul_one_sub_pow_le_inv (div_nonneg hnn hg_pos.le)
      ((div_le_one hg_pos).mpr ((le_abs_self _).trans hle)) (show 1 ≤ 2 * r by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hbern
    calc eval x p * (1 - t) ^ (2 * r)
        = eval x g * (t * (1 - t) ^ (2 * r)) := by
          dsimp [t]; rw [← mul_assoc, mul_div_cancel₀ _ hne]
      _ ≤ eval x g * (1 / (2 * (r : ℝ))) := mul_le_mul_of_nonneg_left hbern hg_pos.le
      _ ≤ polyBoxMax g b / (2 * (r : ℝ)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hg_max (by positivity)

/-- Pointwise monotonicity of `ratBoxPenaltyFun fConstr gDom r x` in `r` whenever each `gDom j`
dominates `|fConstr j|` and is nonzero at `x`. -/
theorem ratBoxPenaltyFun_mono {σ ι : Type*} [Fintype ι]
    (fConstr gDom : ι → MvPolynomial σ ℝ) {x : σ → ℝ}
    (hg_le : ∀ j, |eval x (fConstr j)| ≤ eval x (gDom j))
    (hg_ne : ∀ j, eval x (gDom j) ≠ 0) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    ratBoxPenaltyFun fConstr gDom r₁ x ≤ ratBoxPenaltyFun fConstr gDom r₂ x := by
  rw [ratBoxPenaltyFun_apply, ratBoxPenaltyFun_apply, neg_le_neg_iff]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hg_pos : 0 < eval x (gDom j) := eval_gDom_pos_of_dom (hg_le j) (hg_ne j)
  let t : ℝ := eval x (fConstr j) / eval x (gDom j)
  have ht1 : t ≤ 1 := (div_le_one hg_pos).mpr ((le_abs_self _).trans (hg_le j))
  have hmono := neg_le_neg_iff.mp (neg_mul_one_sub_pow_mono (by linarith : t ≤ 2) hr)
  have hid (k : ℕ) : eval x (fConstr j) * (1 - t) ^ k = eval x (gDom j) * (t * (1 - t) ^ k) := by
    dsimp [t]; rw [← mul_assoc, mul_div_cancel₀ _ (hg_ne j)]
  rw [hid (2 * r₂), hid (2 * r₁)]; exact mul_le_mul_of_nonneg_left hmono hg_pos.le

/-- **Uniform Box Positivity for Rational Box Penalties** (Corollary 4, `newSec4.tex:10-13`): if `0
≤ b`, every `gDom j` dominates `|fConstr j|` and is nonzero on `boxSet σ b`, and `0 < eval x f - ρ`
on `truncFeasibleSet fConstr b`, then there exists `rTilde ≥ 1` such that `0 < eval x f - ρ +
ratBoxPenaltyFun fConstr gDom r x` for all `r ≥ rTilde` and `x ∈ boxSet σ b`. -/
theorem exists_ratBoxPenaltyFun_pos {σ ι : Type*} [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr gDom : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hg_le : ∀ j, ∀ x ∈ boxSet σ b, |eval x (fConstr j)| ≤ eval x (gDom j))
    (hg_ne : ∀ j, ∀ x ∈ boxSet σ b, eval x (gDom j) ≠ 0)
    {ρ : ℝ} (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      ∀ r ≥ rTilde, ∀ x ∈ boxSet σ b, 0 < eval x f - ρ + ratBoxPenaltyFun fConstr gDom r x := by
  classical
  let G : ℝ := ∑ j : ι, polyBoxMax (gDom j) b
  refine exists_nat_threshold_of_compact_mono_pos (isCompact_boxSet σ b)
    (φ := fun r x ↦ eval x f - ρ + ratBoxPenaltyFun fConstr gDom r x) ?_ ?_ ?_
  · intro r _
    refine ((MvPolynomial.continuous_eval f).continuousOn.sub continuousOn_const).add ?_
    exact (continuousOn_sum_finset fun j _ ↦
      (MvPolynomial.continuous_eval (fConstr j)).continuousOn.mul
        ((continuousOn_const.sub ((MvPolynomial.continuous_eval (fConstr j)).continuousOn.div
          (MvPolynomial.continuous_eval (gDom j)).continuousOn (hg_ne j))).pow (2 * r))).neg
  · intro r₁ r₂ _ hr x hx
    exact add_le_add_right
      (ratBoxPenaltyFun_mono fConstr gDom (fun j ↦ hg_le j x hx) (fun j ↦ hg_ne j x hx) hr) _
  · intro x hx
    by_cases hx_feas : x ∈ feasibleSet fConstr
    · have hfx : 0 < eval x f - ρ := hpos x ⟨hx, hx_feas⟩
      let r : ℕ := Nat.ceil (G / (eval x f - ρ)) + 1
      have hr1 : 1 ≤ r := Nat.le_add_left 1 _
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hmul : G < (r : ℝ) * (eval x f - ρ) := (div_lt_iff₀ hfx).mp <| by
        dsimp [r]; push_cast; linarith [Nat.le_ceil (G / (eval x f - ρ))]
      have hdiv_lt : G / (2 * (r : ℝ)) < eval x f - ρ :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      have hsum_le : ∑ j : ι, eval x (fConstr j) *
          (1 - eval x (fConstr j) / eval x (gDom j)) ^ (2 * r) ≤ G / (2 * (r : ℝ)) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ by
          simpa only [div_eq_mul_inv] using
            ratBoxPenalty_term_le hx (hg_le j x hx) (hg_ne j x hx) hr1
      exact ⟨r, hr1, by rw [ratBoxPenaltyFun_apply]; linarith⟩
    · rw [mem_feasibleSet_iff] at hx_feas; push Not at hx_feas; obtain ⟨j₀, hj₀⟩ := hx_feas
      have hg₀_pos : 0 < eval x (gDom j₀) := eval_gDom_pos_of_dom (hg_le j₀ x hx) (hg_ne j₀ x hx)
      let u : ℝ := -eval x (fConstr j₀); have hu_pos : 0 < u := neg_pos.mpr hj₀
      let c : ℝ := u / eval x (gDom j₀); have hc_pos : 0 < c := div_pos hu_pos hg₀_pos
      have h2uc_pos : 0 < 2 * u * c := by positivity
      let r : ℕ := Nat.ceil ((G - (eval x f - ρ) + 1) / (2 * u * c)) + 1
      have hr1 : 1 ≤ r := Nat.le_add_left 1 _
      have hr_big : G - (eval x f - ρ) + 1 ≤ (r : ℝ) * (2 * u * c) := le_of_lt <|
        (div_lt_iff₀ h2uc_pos).mp (by
          dsimp [r]; push_cast; linarith [Nat.le_ceil ((G - (eval x f - ρ) + 1) / (2 * u * c))])
      have hj₀_term : eval x (fConstr j₀) *
          (1 - eval x (fConstr j₀) / eval x (gDom j₀)) ^ (2 * r) ≤ -(2 * u * c * (r : ℝ)) := by
        have hbern : 1 + ((2 * r : ℕ) : ℝ) * c ≤ (1 + c) ^ (2 * r) :=
          one_add_mul_le_pow (by linarith) (2 * r)
        rw [Nat.cast_mul, Nat.cast_ofNat] at hbern
        have h1 : 1 - eval x (fConstr j₀) / eval x (gDom j₀) = 1 + c := by dsimp [c, u]; ring
        rw [h1]; nlinarith [mul_le_mul_of_nonneg_left hbern hu_pos.le]
      have h2r_ge1 : (1 : ℝ) ≤ 2 * (r : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hr1]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, eval x (fConstr j) *
          (1 - eval x (fConstr j) / eval x (gDom j)) ^ (2 * r) ≤ G :=
        (Finset.sum_le_sum fun j _ ↦ (ratBoxPenalty_term_le hx (hg_le j x hx) (hg_ne j x hx)
          hr1).trans (div_le_self (polyBoxMax_nonneg (gDom j) hb) h2r_ge1)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun j ↦ polyBoxMax_nonneg (gDom j) hb)
      refine ⟨r, hr1, ?_⟩
      rw [ratBoxPenaltyFun_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; nlinarith

/-- Specialization of Corollary 4 (`newSec4.tex:10-13`) to a global POP minimizer
`xStar` on `boxSet σ (boxBound xStar)` for any strict lower bound `ρ < popOptVal f fConstr`. -/
theorem exists_ratBoxPenaltyFun_pos_of_isPOPMinimizer {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr gDom : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar)
    (hg_le : ∀ j, ∀ x ∈ boxSet σ (boxBound xStar), |eval x (fConstr j)| ≤ eval x (gDom j))
    (hg_ne : ∀ j, ∀ x ∈ boxSet σ (boxBound xStar), eval x (gDom j) ≠ 0)
    {ρ : ℝ} (hρ : ρ < popOptVal f fConstr) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      ∀ r ≥ rTilde, ∀ x ∈ boxSet σ (boxBound xStar),
        0 < eval x f - ρ + ratBoxPenaltyFun fConstr gDom r x :=
  exists_ratBoxPenaltyFun_pos (boxBound_pos xStar).le hg_le hg_ne fun _ hx ↦
    hxStar.sub_pos_of_lt hρ hx.2

/-- Degree-reducing rational box-penalty example (`newSec4.tex:16-24`) on `[-1, 1]`: for
`f_1(x) = 1 - x^4` and `g_1(x) = 2 * (1 + x^2)`, `g_1` strictly dominates `|f_1|` on
`boxSet (Fin 1) 1`, and the rational box penalty equals
`-(1 - x^4) * (1 - (1 - x^2) / 2) ^ (2 * r)` identically. -/
theorem ratBoxPenaltyFun_quartic_example :
    let fConstr : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1 - X 0 ^ 4
    let gDom : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 2 * (1 + X 0 ^ 2)
    (∀ x ∈ boxSet (Fin 1) 1,
      |eval x (fConstr 0)| ≤ eval x (gDom 0) ∧ eval x (gDom 0) ≠ 0) ∧
    (∀ (r : ℕ) (x : Fin 1 → ℝ),
      ratBoxPenaltyFun fConstr gDom r x =
        eval x (-(1 - X 0 ^ 4) * (1 - C (1 / 2) * (1 - X 0 ^ 2)) ^ (2 * r))) := by
  intro fConstr gDom; refine ⟨fun x hx ↦ ?_, fun r x ↦ ?_⟩
  · have habs : |x 0| ≤ 1 := abs_le.mpr (mem_boxSet_iff.mp hx 0)
    have hsq_le : (x 0) ^ 2 ≤ 1 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
    have hpow4_le : (x 0) ^ 4 ≤ 1 := by nlinarith [sq_nonneg (x 0)]
    simp only [fConstr, gDom, map_sub, map_one, map_pow, map_mul, map_add, map_ofNat, eval_X]
    refine ⟨?_, by nlinarith [sq_nonneg (x 0)]⟩
    rw [abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg (x 0)]
  · have hquot : (1 - (x 0) ^ 4) / (2 * (1 + (x 0) ^ 2)) = (1 / 2 : ℝ) * (1 - (x 0) ^ 2) := by
      rw [div_eq_iff (by nlinarith [sq_nonneg (x 0)])]; ring
    simp only [ratBoxPenaltyFun_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, fConstr, gDom, map_mul, map_neg, map_sub, map_one, map_pow, map_add,
      map_ofNat, eval_X, eval_C]
    rw [hquot]; ring

end RationalBoxPenalty

/-! ### 2. Correlative sparsity graph and Waki's sparse SOS relaxation -/

section CorrelativeSparsityAndWakiSOS

/-- The correlative sparsity graph of a POP minimizing `f` subject to `fConstr`: distinct variables
`k ≠ l` are adjacent when they co-occur with positive exponent in a monomial of `f.support` or both
appear in `(fConstr j).vars` for some constraint `j`. -/
@[expose]
def correlativeSparsityGraph {σ ι : Type*} (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) : SimpleGraph σ where
  Adj k l := k ≠ l ∧
    ((∃ α ∈ f.support, 1 ≤ α k ∧ 1 ≤ α l) ∨
      ∃ j : ι, k ∈ (fConstr j).vars ∧ l ∈ (fConstr j).vars)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.imp (fun ⟨α, hα, hk, hl⟩ ↦ ⟨α, hα, hl, hk⟩)
      (fun ⟨j, hk, hl⟩ ↦ ⟨j, hl, hk⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem correlativeSparsityGraph_def {σ ι : Type*} (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) :
    correlativeSparsityGraph f fConstr =
      { Adj := fun k l ↦ k ≠ l ∧
          ((∃ α ∈ f.support, 1 ≤ α k ∧ 1 ≤ α l) ∨
            ∃ j : ι, k ∈ (fConstr j).vars ∧ l ∈ (fConstr j).vars)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦
          ⟨hne.symm, h.imp (fun ⟨α, hα, hk, hl⟩ ↦ ⟨α, hα, hl, hk⟩)
            (fun ⟨j, hk, hl⟩ ↦ ⟨j, hl, hk⟩)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem correlativeSparsityGraph_adj {σ ι : Type*} (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) (k l : σ) :
    (correlativeSparsityGraph f fConstr).Adj k l ↔
      k ≠ l ∧ ((∃ α ∈ f.support, 1 ≤ α k ∧ 1 ≤ α l) ∨
        ∃ j : ι, k ∈ (fConstr j).vars ∧ l ∈ (fConstr j).vars) := Iff.rfl

/-- If `1 ≤ p` and `C : Fin p → Set σ` covers every clique of `correlativeSparsityGraph f fConstr`,
then `f` decomposes as `∑ h, fHat h` with each `fHat h ∈ MvPolynomial.supported ℝ (C h)`. -/
theorem exists_supported_decomp_of_clique_cover {σ ι : Type*} {f : MvPolynomial σ ℝ}
    {fConstr : ι → MvPolynomial σ ℝ} {p : ℕ} (hp : 1 ≤ p) {C : Fin p → Set σ}
    (hclique : ∀ s : Set σ,
      (correlativeSparsityGraph f fConstr).IsClique s → ∃ h : Fin p, s ⊆ C h) :
    ∃ fHat : Fin p → MvPolynomial σ ℝ,
      (∀ h, fHat h ∈ MvPolynomial.supported ℝ (C h)) ∧ f = ∑ h, fHat h := by
  classical
  have hmon_clique : ∀ α ∈ f.support,
      (correlativeSparsityGraph f fConstr).IsClique (α.support : Set σ) :=
    fun α hα k hk l hl hne ↦ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hk hl
    exact ⟨hne, Or.inl ⟨α, hα, Nat.one_le_iff_ne_zero.mpr hk, Nat.one_le_iff_ne_zero.mpr hl⟩⟩
  let idx : (σ →₀ ℕ) → Fin p := fun α ↦
    if hα : α ∈ f.support ∧ α ≠ 0 then (hclique (α.support : Set σ) (hmon_clique α hα.1)).choose
    else ⟨0, by omega⟩
  refine ⟨fun h ↦ ∑ α ∈ f.support with idx α = h, monomial α (f.coeff α), fun h ↦ ?_, ?_⟩
  · refine (MvPolynomial.supported ℝ (C h)).sum_mem fun α hα_filt ↦ ?_
    rcases Finset.mem_filter.mp hα_filt with ⟨hα_supp, rfl⟩
    by_cases hα0 : α = 0
    · subst hα0; rw [monomial_zero', ← MvPolynomial.algebraMap_eq]
      exact (MvPolynomial.supported ℝ (C (idx 0))).algebraMap_mem (f.coeff 0)
    · have hidx_eq : idx α = (hclique (α.support : Set σ) (hmon_clique α hα_supp)).choose := by
        dsimp only [idx]
        split_ifs with h
        · rfl
        · exact absurd ⟨hα_supp, hα0⟩ h
      rw [hidx_eq, MvPolynomial.mem_supported,
        MvPolynomial.vars_monomial (MvPolynomial.mem_support_iff.mp hα_supp)]
      exact (hclique (α.support : Set σ) (hmon_clique α hα_supp)).choose_spec
  · exact f.as_sum.trans (Finset.sum_fiberwise_of_maps_to (s := f.support) (t := Finset.univ)
      (g := idx) (f := fun α ↦ monomial α (f.coeff α)) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- If `1 ≤ p` and `C : Fin p → Set σ` covers every clique of `correlativeSparsityGraph f fConstr`,
then every constraint `fConstr j` is supported in at least one `C h`. -/
theorem forall_constr_mem_supported_of_clique_cover {σ ι : Type*} {f : MvPolynomial σ ℝ}
    {fConstr : ι → MvPolynomial σ ℝ} {p : ℕ} (hp : 1 ≤ p) {C : Fin p → Set σ}
    (hclique : ∀ s : Set σ, (correlativeSparsityGraph f fConstr).IsClique s → ∃ h : Fin p, s ⊆ C h)
    (j : ι) : ∃ h : Fin p, fConstr j ∈ MvPolynomial.supported ℝ (C h) := by
  by_cases hvars : (fConstr j).vars = ∅
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars, ← MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.supported ℝ (C ⟨0, by omega⟩)).algebraMap_mem _
  · have hcl : (correlativeSparsityGraph f fConstr).IsClique ((fConstr j).vars : Set σ) :=
      fun k hk l hl hne ↦ ⟨hne, Or.inr ⟨j, Finset.mem_coe.mp hk, Finset.mem_coe.mp hl⟩⟩
    obtain ⟨h, hh⟩ := hclique ((fConstr j).vars : Set σ) hcl
    exact ⟨h, MvPolynomial.mem_supported.mpr hh⟩

/-- Degree-guarded correlatively sparse SOS multiplier condition for constraint `p` over variable
subset `D` at relaxation order `r`. -/
@[expose]
def IsWakiSparseMultSOS {σ : Type*} (r : ℕ) (D : Set σ) (p σj : MvPolynomial σ ℝ) : Prop :=
  σj = 0 ∨ (p.totalDegree ≤ 2 * r ∧ IsVarsBoundedSOS (lasserreOrder r p.totalDegree) D σj)

theorem isWakiSparseMultSOS_def {σ : Type*} (r : ℕ) (D : Set σ) (p σj : MvPolynomial σ ℝ) :
    IsWakiSparseMultSOS r D p σj =
      (σj = 0 ∨ (p.totalDegree ≤ 2 * r ∧
        IsVarsBoundedSOS (lasserreOrder r p.totalDegree) D σj)) := rfl

@[simp, grind =] theorem isWakiSparseMultSOS_iff {σ : Type*} {r : ℕ} {D : Set σ}
    {p σj : MvPolynomial σ ℝ} :
    IsWakiSparseMultSOS r D p σj ↔
      σj = 0 ∨ (p.totalDegree ≤ 2 * r ∧
        IsVarsBoundedSOS (lasserreOrder r p.totalDegree) D σj) := Iff.rfl

/-- Every Waki sparse SOS multiplier at order `r` is a valid Lasserre SOS multiplier. -/
theorem IsWakiSparseMultSOS.isLasserreMultSOS {σ : Type*} {r : ℕ} {D : Set σ}
    {p σj : MvPolynomial σ ℝ} (h : IsWakiSparseMultSOS r D p σj) : IsLasserreMultSOS r p σj :=
  h.elim Or.inl fun ⟨hp, hs⟩ ↦ Or.inr ⟨hp, hs.isBoundedDegreeSOS⟩

/-- Feasible set of Waki's order-`r` correlatively sparse SOS relaxation (Eq. (21),
`newSec4.tex:54-62`) associated with variable subsets `C : Fin p → Set σ` and constraint multiplier
variable subsets `D : ι → Set σ`. -/
@[expose]
def wakiSparseSOSFeasibleSet {σ ι : Type*} [Fintype ι] {p : ℕ}
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (C : Fin p → Set σ) (D : ι → Set σ) (r : ℕ) : Set ℝ :=
  {ρ | ∃ (σ₀ : Fin p → MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
    (∀ h, IsVarsBoundedSOS r (C h) (σ₀ h)) ∧
      (∀ j, IsWakiSparseMultSOS r (D j) (fConstr j) (σm j)) ∧
      f - MvPolynomial.C ρ = (∑ h, σ₀ h) + ∑ j, σm j * fConstr j}

theorem wakiSparseSOSFeasibleSet_def {σ ι : Type*} [Fintype ι] {p : ℕ}
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (C : Fin p → Set σ) (D : ι → Set σ) (r : ℕ) :
    wakiSparseSOSFeasibleSet f fConstr C D r =
      {ρ | ∃ (σ₀ : Fin p → MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
        (∀ h, IsVarsBoundedSOS r (C h) (σ₀ h)) ∧
          (∀ j, IsWakiSparseMultSOS r (D j) (fConstr j) (σm j)) ∧
          f - MvPolynomial.C ρ = (∑ h, σ₀ h) + ∑ j, σm j * fConstr j} := rfl

@[simp, grind =] theorem mem_wakiSparseSOSFeasibleSet_iff {σ ι : Type*} [Fintype ι] {p : ℕ}
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {C : Fin p → Set σ} {D : ι → Set σ} {r : ℕ} {ρ : ℝ} :
    ρ ∈ wakiSparseSOSFeasibleSet f fConstr C D r ↔
      ∃ (σ₀ : Fin p → MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
        (∀ h, IsVarsBoundedSOS r (C h) (σ₀ h)) ∧
          (∀ j, IsWakiSparseMultSOS r (D j) (fConstr j) (σm j)) ∧
          f - MvPolynomial.C ρ = (∑ h, σ₀ h) + ∑ j, σm j * fConstr j := Iff.rfl

/-- Optimal value `sSup (wakiSparseSOSFeasibleSet f fConstr C D r)` of Waki's order-`r`
correlatively sparse SOS relaxation (Eq. (21), `newSec4.tex:54-62`). -/
@[expose]
noncomputable def wakiSparseSOSOptVal {σ ι : Type*} [Fintype ι] {p : ℕ}
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (C : Fin p → Set σ) (D : ι → Set σ) (r : ℕ) : ℝ :=
  sSup (wakiSparseSOSFeasibleSet f fConstr C D r)

theorem wakiSparseSOSOptVal_def {σ ι : Type*} [Fintype ι] {p : ℕ}
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (C : Fin p → Set σ) (D : ι → Set σ) (r : ℕ) :
    wakiSparseSOSOptVal f fConstr C D r = sSup (wakiSparseSOSFeasibleSet f fConstr C D r) := rfl

/-- Every feasible lower bound of Waki's correlatively sparse SOS relaxation at order `r` is
feasible for Lasserre's dense SOS relaxation at order `r`. -/
theorem wakiSparseSOSFeasibleSet_subset_lasserreSOSFeasibleSet
    {σ ι : Type*} [Fintype ι] {p : ℕ}
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (C : Fin p → Set σ) (D : ι → Set σ) (r : ℕ) :
    wakiSparseSOSFeasibleSet f fConstr C D r ⊆ lasserreSOSFeasibleSet f fConstr r := by
  rintro ρ ⟨σ₀, σm, hσ₀, hσm, heq⟩
  exact ⟨∑ h, σ₀ h, σm, IsBoundedDegreeSOS.sum fun h _ ↦ (hσ₀ h).isBoundedDegreeSOS,
    fun j ↦ (hσm j).isLasserreMultSOS, heq⟩

/-- Real optimal-value comparison: when `wakiSparseSOSFeasibleSet` and `feasibleSet` are nonempty,
`wakiSparseSOSOptVal f fConstr C D r ≤ lasserreSOSOptVal f fConstr r`. -/
theorem wakiSparseSOSOptVal_le_lasserreSOSOptVal {σ ι : Type*} [Fintype ι] {p : ℕ}
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (C : Fin p → Set σ) (D : ι → Set σ) (r : ℕ)
    (hwaki : (wakiSparseSOSFeasibleSet f fConstr C D r).Nonempty)
    (hfeas : (feasibleSet fConstr).Nonempty) :
    wakiSparseSOSOptVal f fConstr C D r ≤ lasserreSOSOptVal f fConstr r :=
  csSup_le_csSup (bddAbove_lasserreSOSFeasibleSet_of_nonempty f hfeas r) hwaki
    (wakiSparseSOSFeasibleSet_subset_lasserreSOSFeasibleSet f fConstr C D r)

end CorrelativeSparsityAndWakiSOS

/-! ### 3. Correlatively sparse perturbed SOS -/

section CorrelativeSparsePerturbedSOS

/-- **Lasserre–Netzer Hypercube Perturbation Theorem** (Lemma 8, `newSec4.tex:151-156`, recalling
Corollary 3.3 of Lasserre–Netzer 2007): if `f : MvPolynomial σ ℝ` in finitely many variables is
nonnegative on `[-1, 1]^σ`, then for every `ε > 0` there exists `rHat ≥ 1` such that `f + ε •
thetaBoxUnitPoly σ r` is a sum of squares for every `r ≥ rHat`. -/
theorem lasserre_netzer_unitBox_sos {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ ℝ) (hf : ∀ x : σ → ℝ, (∀ i, x i ∈ Set.Icc (-1) 1) → 0 ≤ eval x f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, IsSumSq (f + ε • thetaBoxUnitPoly σ r) :=
  exists_isSumSq_add_smul_thetaBoxUnitPoly f hf hε

/-- **Box Specialization of Grimm–Netzer–Schweighofer Positive Decomposition** (Lemma 14,
`appendix.tex:5-10`, recalling Lemma 3 of Grimm–Netzer–Schweighofer 2007): for `0 ≤ b` and any
family `C : Fin p → Set σ` satisfying `HasRunningIntersection C`, every sum `∑ h, fHat h` of `C
h`-supported polynomials strictly positive on `boxSet σ b` decomposes as `∑ h, g h` with each `g h`
supported in `C h` and strictly positive on `boxSet σ b`. -/
theorem grimm_netzer_schweighofer_box_decomp {σ : Type*} [Finite σ] {b : ℝ} (hb : 0 ≤ b)
    {p : ℕ} {C : Fin p → Set σ} (hrip : HasRunningIntersection C)
    {fHat : Fin p → MvPolynomial σ ℝ} (hfHat : ∀ h, fHat h ∈ MvPolynomial.supported ℝ (C h))
    (hpos : ∀ x ∈ Set.pi Set.univ (fun _ : σ ↦ Set.Icc (-b) b), 0 < eval x (∑ h, fHat h)) :
    ∃ g : Fin p → MvPolynomial σ ℝ, (∀ h, g h ∈ MvPolynomial.supported ℝ (C h)) ∧
      (∀ h, ∀ x ∈ Set.pi Set.univ (fun _ : σ ↦ Set.Icc (-b) b), 0 < eval x (g h)) ∧
      ∑ h, g h = ∑ h, fHat h :=
  exists_supported_pos_decomp_box hb hrip hfHat hpos

/-- Clique-local polynomial box penalty `ψ_{r, h}` summing `-f_j * (1 - R_j⁻¹ * f_j) ^ (2 * r)`
over all constraints `f_j` supported in `C h`. -/
@[expose]
noncomputable def sparseBoxPenaltyPoly {σ ι : Type*} [Fintype ι] {p : ℕ}
    (fConstr : ι → MvPolynomial σ ℝ) (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) :
    MvPolynomial σ ℝ :=
  - ∑ j ∈ @Finset.filter ι (fun j ↦ fConstr j ∈ MvPolynomial.supported ℝ (C h))
      (fun _ ↦ Classical.propDecidable _) Finset.univ,
    fConstr j * (1 - MvPolynomial.C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j) ^ (2 * r)

theorem sparseBoxPenaltyPoly_def {σ ι : Type*} [Fintype ι] {p : ℕ}
    (fConstr : ι → MvPolynomial σ ℝ) (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) :
    sparseBoxPenaltyPoly fConstr C b r h =
      - ∑ j ∈ @Finset.filter ι (fun j ↦ fConstr j ∈ MvPolynomial.supported ℝ (C h))
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
        fConstr j * (1 - MvPolynomial.C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j) ^ (2 * r) := rfl

@[simp, grind =] theorem eval_sparseBoxPenaltyPoly {σ ι : Type*} [Fintype ι] {p : ℕ}
    (fConstr : ι → MvPolynomial σ ℝ) (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) (x : σ → ℝ) :
    eval x (sparseBoxPenaltyPoly fConstr C b r h) =
      - ∑ j ∈ @Finset.filter ι (fun j ↦ fConstr j ∈ MvPolynomial.supported ℝ (C h))
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
        eval x (fConstr j) *
          (1 - (polyBoxMax (fConstr j) b)⁻¹ * eval x (fConstr j)) ^ (2 * r) := by
  simp [sparseBoxPenaltyPoly_def]

/-- For every index `h`, `sparseBoxPenaltyPoly fConstr C b r h` belongs to
`MvPolynomial.supported ℝ (C h)`. -/
theorem sparseBoxPenaltyPoly_mem_supported {σ ι : Type*} [Fintype ι] {p : ℕ}
    (fConstr : ι → MvPolynomial σ ℝ) (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) :
    sparseBoxPenaltyPoly fConstr C b r h ∈ MvPolynomial.supported ℝ (C h) := by
  classical
  rw [sparseBoxPenaltyPoly_def]
  let A := MvPolynomial.supported ℝ (C h)
  refine A.neg_mem (A.sum_mem fun j hj ↦ ?_)
  have hj_mem : fConstr j ∈ A := (Finset.mem_filter.mp hj).2
  exact A.mul_mem hj_mem
    (A.pow_mem (A.sub_mem A.one_mem (A.mul_mem (A.algebraMap_mem _) hj_mem)) (2 * r))

/-- When `C h = Set.univ`, `sparseBoxPenaltyPoly fConstr C b r h` equals
`boxPenaltyPoly fConstr b r`. -/
theorem sparseBoxPenaltyPoly_univ {σ ι : Type*} [Fintype ι] {p : ℕ}
    (fConstr : ι → MvPolynomial σ ℝ) {C : Fin p → Set σ} (b : ℝ) (r : ℕ) {h : Fin p}
    (hC : C h = Set.univ) :
    sparseBoxPenaltyPoly fConstr C b r h = boxPenaltyPoly fConstr b r := by
  classical
  rw [sparseBoxPenaltyPoly_def, boxPenaltyPoly_def]
  have hfilt : @Finset.filter ι (fun j ↦ fConstr j ∈ MvPolynomial.supported ℝ (C h))
      (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ by rw [hC]; simp
  rw [hfilt]

/-- Pointwise monotonicity of `sparseBoxPenaltyPoly fConstr C b r h` in `r` on `boxSet σ b`. -/
theorem eval_sparseBoxPenaltyPoly_mono {σ ι : Type*} [Fintype ι] {p : ℕ}
    (fConstr : ι → MvPolynomial σ ℝ) (C : Fin p → Set σ) {b : ℝ} {x : σ → ℝ}
    (hx : x ∈ boxSet σ b) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (h : Fin p) :
    eval x (sparseBoxPenaltyPoly fConstr C b r₁ h) ≤
      eval x (sparseBoxPenaltyPoly fConstr C b r₂ h) := by
  rw [eval_sparseBoxPenaltyPoly, eval_sparseBoxPenaltyPoly, neg_le_neg_iff]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hR_nn : 0 ≤ polyBoxMax (fConstr j) b :=
    (abs_nonneg _).trans (abs_eval_le_polyBoxMax (fConstr j) hx)
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · rw [eval_eq_zero_of_mem_boxSet_of_polyBoxMax_eq_zero hR0.symm hx]; simp
  · let t : ℝ := (polyBoxMax (fConstr j) b)⁻¹ * eval x (fConstr j)
    have ht1 : t ≤ 1 := by
      dsimp [t]; rw [inv_mul_le_iff₀ hR_pos, mul_one]
      exact (le_abs_self _).trans (abs_eval_le_polyBoxMax (fConstr j) hx)
    have hmono := neg_le_neg_iff.mp (neg_mul_one_sub_pow_mono (by linarith : t ≤ 2) hr)
    have hid (k : ℕ) : eval x (fConstr j) * (1 - t) ^ k =
        polyBoxMax (fConstr j) b * (t * (1 - t) ^ k) := by
      dsimp [t]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
    rw [hid (2 * r₂), hid (2 * r₁)]; exact mul_le_mul_of_nonneg_left hmono hR_pos.le

/-- Clique-local rescaled box SOS perturbation polynomial
`Θ_{r, h, b}(x) = 1 + ∑_{i ∈ C h} C (b⁻¹ ^ (2 * r)) * X i ^ (2 * r)`. -/
@[expose]
noncomputable def sparseThetaBoxPoly {σ : Type*} [Fintype σ] {p : ℕ}
    (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) : MvPolynomial σ ℝ :=
  1 + ∑ i ∈ @Finset.filter σ (· ∈ C h) (fun _ ↦ Classical.propDecidable _) Finset.univ,
    MvPolynomial.C (b⁻¹ ^ (2 * r)) * X i ^ (2 * r)

theorem sparseThetaBoxPoly_def {σ : Type*} [Fintype σ] {p : ℕ}
    (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) :
    sparseThetaBoxPoly C b r h =
      1 + ∑ i ∈ @Finset.filter σ (· ∈ C h) (fun _ ↦ Classical.propDecidable _) Finset.univ,
        MvPolynomial.C (b⁻¹ ^ (2 * r)) * X i ^ (2 * r) := rfl

@[simp, grind =] theorem eval_sparseThetaBoxPoly {σ : Type*} [Fintype σ] {p : ℕ}
    (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) (x : σ → ℝ) :
    eval x (sparseThetaBoxPoly C b r h) =
      1 + ∑ i ∈ @Finset.filter σ (· ∈ C h) (fun _ ↦ Classical.propDecidable _) Finset.univ,
        (x i / b) ^ (2 * r) := by
  rw [sparseThetaBoxPoly_def, map_add, map_one, map_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, eval_C, map_pow, eval_X, div_eq_mul_inv, mul_pow, mul_comm]

/-- `sparseThetaBoxPoly C b r h` belongs to `IsVarsBoundedSOS r (C h)`. -/
theorem isVarsBoundedSOS_sparseThetaBoxPoly {σ : Type*} [Fintype σ] {p : ℕ}
    (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) :
    IsVarsBoundedSOS r (C h) (sparseThetaBoxPoly C b r h) := by
  classical
  rw [sparseThetaBoxPoly_def]
  refine (isVarsBoundedSOS_one r (C h)).add (IsVarsBoundedSOS.sum fun i hi ↦ ?_)
  have hi_mem : i ∈ C h := (Finset.mem_filter.mp hi).2
  have hsq : MvPolynomial.C (b⁻¹ ^ (2 * r)) * (X i : MvPolynomial σ ℝ) ^ (2 * r) =
      (MvPolynomial.C (b⁻¹ ^ r) * X i ^ r) ^ 2 := by
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm r 2]
  rw [hsq]
  let A := MvPolynomial.supported ℝ (C h)
  have hsupp : MvPolynomial.C (b⁻¹ ^ r) * (X i : MvPolynomial σ ℝ) ^ r ∈ A :=
    A.mul_mem (A.algebraMap_mem _) (A.pow_mem (MvPolynomial.X_mem_supported.mpr hi_mem) r)
  refine isVarsBoundedSOS_sq hsupp ((totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add]; exact (totalDegree_pow (X i) r).trans (by simp [totalDegree_X])

/-- `sparseThetaBoxPoly C b r h` belongs to `IsVarsSOS (C h)`. -/
theorem isVarsSOS_sparseThetaBoxPoly {σ : Type*} [Fintype σ] {p : ℕ}
    (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) :
    IsVarsSOS (C h) (sparseThetaBoxPoly C b r h) :=
  (isVarsBoundedSOS_sparseThetaBoxPoly C b r h).isVarsSOS

/-- When `C h = Set.univ`, `sparseThetaBoxPoly C b r h` equals `thetaBoxPoly σ r b`. -/
theorem sparseThetaBoxPoly_univ {σ : Type*} [Fintype σ] {p : ℕ}
    {C : Fin p → Set σ} (b : ℝ) (r : ℕ) {h : Fin p} (hC : C h = Set.univ) :
    sparseThetaBoxPoly C b r h = thetaBoxPoly σ r b := by
  classical
  rw [sparseThetaBoxPoly_def, thetaBoxPoly_def]
  have hfilt : @Finset.filter σ (· ∈ C h) (fun _ ↦ Classical.propDecidable _) Finset.univ =
      Finset.univ := Finset.filter_true_of_mem fun i _ ↦ by rw [hC]; trivial
  rw [hfilt]

private lemma rename_thetaBoxPoly_eq_sparseThetaBoxPoly {σ : Type*} [Fintype σ] {p : ℕ}
    (C : Fin p → Set σ) (b : ℝ) (r : ℕ) (h : Fin p) [Fintype (C h)] :
    MvPolynomial.rename (Subtype.val : C h → σ) (thetaBoxPoly (C h) r b) =
      sparseThetaBoxPoly C b r h := by
  classical
  rw [thetaBoxPoly_def, sparseThetaBoxPoly_def, map_add, map_one, map_sum]; congr 1
  refine Finset.sum_bij (fun (i : C h) _ ↦ i.1)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    fun i _ ↦ ?_
  rw [map_mul, rename_C, map_pow (MvPolynomial.rename (Subtype.val : C h → σ)), rename_X]

/-- **Correlatively Sparse Box-Penalty Positive Decomposition** (Lemma 6, `newSec4.tex:135-142`; cf.
Remark 7, `newSec4.tex:143-149`): if `C : Fin p → Set σ` satisfies `HasRunningIntersection C`, every
constraint `fConstr j` is supported in at least one `C h`, `f = ∑ h, fHat h` with each `fHat h ∈
MvPolynomial.supported ℝ (C h)`, `0 ≤ b`, and `0 < eval x f` on `truncFeasibleSet fConstr b`, then
there exists `rTilde ≥ 1` such that for every `r ≥ rTilde` there exist `C h`-supported polynomials
`g h` strictly positive on `boxSet σ b` satisfying `f = - ∑ h, sparseBoxPenaltyPoly fConstr C b r h
+ ∑ h, g h`. -/
theorem exists_correlativeSparse_boxPenalty_decomp {σ ι : Type*} [Finite σ] [Fintype ι]
    {p : ℕ} {C : Fin p → Set σ} (hrip : HasRunningIntersection C)
    {fConstr : ι → MvPolynomial σ ℝ}
    (hcover : ∀ j : ι, ∃ h : Fin p, fConstr j ∈ MvPolynomial.supported ℝ (C h))
    {fHat : Fin p → MvPolynomial σ ℝ} (hfHat : ∀ h, fHat h ∈ MvPolynomial.supported ℝ (C h))
    {f : MvPolynomial σ ℝ} (hf_eq : f = ∑ h, fHat h) {b : ℝ} (hb : 0 ≤ b)
    (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧ ∀ r ≥ rTilde, ∃ g : Fin p → MvPolynomial σ ℝ,
      (∀ h, g h ∈ MvPolynomial.supported ℝ (C h)) ∧
      (∀ h, ∀ x ∈ boxSet σ b, 0 < eval x (g h)) ∧
      f = - ∑ h, sparseBoxPenaltyPoly fConstr C b r h + ∑ h, g h := by
  classical
  let Rsum : ℝ := ∑ j : ι, polyBoxMax (fConstr j) b
  have hRsum_nn : 0 ≤ Rsum := Finset.sum_nonneg fun j _ ↦ polyBoxMax_nonneg (fConstr j) hb
  let M : ℝ := (p : ℝ) * Rsum
  have hsparse_lb : ∀ {r : ℕ} (hr : 1 ≤ r) {x : σ → ℝ} (hx : x ∈ boxSet σ b) (h : Fin p),
      -(Rsum / (2 * (r : ℝ))) ≤ eval x (sparseBoxPenaltyPoly fConstr C b r h) := by
    intro r hr x hx h
    rw [eval_sparseBoxPenaltyPoly, neg_le_neg_iff]
    let filt := @Finset.filter ι (fun j ↦ fConstr j ∈ MvPolynomial.supported ℝ (C h))
      (fun _ ↦ Classical.propDecidable _) Finset.univ
    calc ∑ j ∈ filt, eval x (fConstr j) *
          (1 - (polyBoxMax (fConstr j) b)⁻¹ * eval x (fConstr j)) ^ (2 * r)
        ≤ ∑ j ∈ filt, polyBoxMax (fConstr j) b / (2 * (r : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ mul_one_sub_inv_polyBoxMax_pow_le (fConstr j) hx hr
      _ ≤ ∑ j : ι, polyBoxMax (fConstr j) b / (2 * (r : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦
            div_nonneg (polyBoxMax_nonneg (fConstr j) hb) (by positivity)
      _ = Rsum / (2 * (r : ℝ)) := by simp only [Rsum, div_eq_mul_inv, Finset.sum_mul]
  have hthresh : ∃ rTilde : ℕ, 1 ≤ rTilde ∧ ∀ r ≥ rTilde, ∀ x ∈ boxSet σ b,
      0 < eval x (f + ∑ h, sparseBoxPenaltyPoly fConstr C b r h) := by
    refine exists_nat_threshold_of_compact_mono_pos (isCompact_boxSet σ b)
      (φ := fun r x ↦ eval x (f + ∑ h, sparseBoxPenaltyPoly fConstr C b r h))
      (fun r _ ↦ (MvPolynomial.continuous_eval _).continuousOn) ?_ ?_
    · intro r₁ r₂ _ hr x hx; simp only [map_add, map_sum]
      exact add_le_add_right
        (Finset.sum_le_sum fun h _ ↦ eval_sparseBoxPenaltyPoly_mono fConstr C hx hr h) _
    · intro x hx
      by_cases hx_feas : x ∈ feasibleSet fConstr
      · have hfx : 0 < eval x f := hpos x ⟨hx, hx_feas⟩
        let r : ℕ := Nat.ceil (M / eval x f) + 1
        have hr1 : 1 ≤ r := Nat.le_add_left 1 _
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have hmul : M < (r : ℝ) * eval x f := (div_lt_iff₀ hfx).mp <| by
          dsimp [r]; push_cast; linarith [Nat.le_ceil (M / eval x f)]
        have hdiv_lt : M / (2 * (r : ℝ)) < eval x f :=
          (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
        have hsum_lb : -(M / (2 * (r : ℝ))) ≤
            ∑ h : Fin p, eval x (sparseBoxPenaltyPoly fConstr C b r h) := by
          calc -(M / (2 * (r : ℝ)))
              = ∑ _h : Fin p, -(Rsum / (2 * (r : ℝ))) := by
                simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
            _ ≤ ∑ h : Fin p, eval x (sparseBoxPenaltyPoly fConstr C b r h) :=
                Finset.sum_le_sum fun h _ ↦ hsparse_lb hr1 hx h
        exact ⟨r, hr1, by rw [map_add, map_sum]; linarith⟩
      · rw [mem_feasibleSet_iff] at hx_feas; push Not at hx_feas; obtain ⟨j₀, hj₀⟩ := hx_feas
        obtain ⟨h₀, hh₀⟩ := hcover j₀
        let u : ℝ := -eval x (fConstr j₀); have hu_pos : 0 < u := neg_pos.mpr hj₀
        have hR₀_pos : 0 < polyBoxMax (fConstr j₀) b := by
          linarith [abs_eval_le_polyBoxMax (fConstr j₀) hx, neg_le_abs (eval x (fConstr j₀))]
        let c : ℝ := (polyBoxMax (fConstr j₀) b)⁻¹ * u
        have hc_pos : 0 < c := mul_pos (inv_pos.mpr hR₀_pos) hu_pos
        have h2uc_pos : 0 < 2 * u * c := by positivity
        let r : ℕ := Nat.ceil ((M - eval x f + 1) / (2 * u * c)) + 1
        have hr1 : 1 ≤ r := Nat.le_add_left 1 _
        have hr_big : M - eval x f + 1 ≤ (r : ℝ) * (2 * u * c) := le_of_lt <|
          (div_lt_iff₀ h2uc_pos).mp (by
            dsimp [r]; push_cast; linarith [Nat.le_ceil ((M - eval x f + 1) / (2 * u * c))])
        have h2r_ge1 : (1 : ℝ) ≤ 2 * (r : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hr1]
        let filt₀ := @Finset.filter ι (fun j ↦ fConstr j ∈ MvPolynomial.supported ℝ (C h₀))
          (fun _ ↦ Classical.propDecidable _) Finset.univ
        have hj₀_mem : j₀ ∈ filt₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hh₀⟩
        have hj₀_term : eval x (fConstr j₀) *
            (1 - (polyBoxMax (fConstr j₀) b)⁻¹ * eval x (fConstr j₀)) ^ (2 * r) ≤
              -(2 * u * c * (r : ℝ)) := by
          have hbern : 1 + ((2 * r : ℕ) : ℝ) * c ≤ (1 + c) ^ (2 * r) :=
            one_add_mul_le_pow (by linarith) (2 * r)
          rw [Nat.cast_mul, Nat.cast_ofNat] at hbern
          have h1 : 1 - (polyBoxMax (fConstr j₀) b)⁻¹ * eval x (fConstr j₀) = 1 + c := by
            dsimp [c, u]; ring
          rw [h1]; nlinarith [mul_le_mul_of_nonneg_left hbern hu_pos.le]
        have hh₀_lb : 2 * u * c * (r : ℝ) - Rsum ≤
            eval x (sparseBoxPenaltyPoly fConstr C b r h₀) := by
          rw [eval_sparseBoxPenaltyPoly]; change _ ≤ - ∑ j ∈ filt₀, _
          rw [← Finset.add_sum_erase _ _ hj₀_mem]
          have hrest : ∑ j ∈ filt₀.erase j₀, eval x (fConstr j) *
              (1 - (polyBoxMax (fConstr j) b)⁻¹ * eval x (fConstr j)) ^ (2 * r) ≤ Rsum :=
            (Finset.sum_le_sum fun j _ ↦ (mul_one_sub_inv_polyBoxMax_pow_le (fConstr j) hx
              hr1).trans (div_le_self (polyBoxMax_nonneg (fConstr j) hb) h2r_ge1)).trans
              (Finset.sum_le_univ_sum_of_nonneg fun j ↦ polyBoxMax_nonneg (fConstr j) hb)
          linarith
        have hother_lb : -((p : ℝ) - 1) * Rsum ≤
            ∑ h ∈ Finset.univ.erase h₀, eval x (sparseBoxPenaltyPoly fConstr C b r h) := by
          have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr fun hp0 ↦ Fin.elim0 (hp0 ▸ h₀)
          calc -((p : ℝ) - 1) * Rsum
              = ∑ _h ∈ Finset.univ.erase h₀, (-Rsum) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ h₀),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hp1, Nat.cast_one]
                ring
            _ ≤ ∑ h ∈ Finset.univ.erase h₀, eval x (sparseBoxPenaltyPoly fConstr C b r h) :=
                Finset.sum_le_sum fun h _ ↦ by
                  linarith [hsparse_lb hr1 hx h, div_le_self hRsum_nn h2r_ge1]
        refine ⟨r, hr1, ?_⟩
        rw [map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ h₀)]
        dsimp [M] at hr_big; nlinarith
  obtain ⟨rTilde, hrTilde1, hrTilde⟩ := hthresh
  refine ⟨rTilde, hrTilde1, fun r hr ↦ ?_⟩
  let FHat : Fin p → MvPolynomial σ ℝ := fun h ↦ fHat h + sparseBoxPenaltyPoly fConstr C b r h
  have hFHat_supp : ∀ h, FHat h ∈ MvPolynomial.supported ℝ (C h) := fun h ↦
    (MvPolynomial.supported ℝ (C h)).add_mem (hfHat h)
      (sparseBoxPenaltyPoly_mem_supported fConstr C b r h)
  have hFHat_sum : ∑ h, FHat h = f + ∑ h, sparseBoxPenaltyPoly fConstr C b r h := by
    rw [Finset.sum_add_distrib, ← hf_eq]
  obtain ⟨g, hg_supp, hg_pos, hg_sum⟩ := exists_supported_pos_decomp_box hb hrip hFHat_supp
    fun x hx ↦ by rw [← boxSet_def] at hx; rw [hFHat_sum]; exact hrTilde r hr x hx
  refine ⟨g, hg_supp, fun h x hx ↦ hg_pos h x (by rwa [← boxSet_def]), ?_⟩
  rw [hg_sum, hFHat_sum]; ring

/-- Global-feasibility corollary of Lemma 6 (`newSec4.tex:135-142`) under
`0 < eval x f` for all `x ∈ feasibleSet fConstr`. -/
theorem exists_correlativeSparse_boxPenalty_decomp_of_pos_on_feasibleSet
    {σ ι : Type*} [Finite σ] [Fintype ι]
    {p : ℕ} {C : Fin p → Set σ} (hrip : HasRunningIntersection C)
    {fConstr : ι → MvPolynomial σ ℝ}
    (hcover : ∀ j : ι, ∃ h : Fin p, fConstr j ∈ MvPolynomial.supported ℝ (C h))
    {fHat : Fin p → MvPolynomial σ ℝ} (hfHat : ∀ h, fHat h ∈ MvPolynomial.supported ℝ (C h))
    {f : MvPolynomial σ ℝ} (hf_eq : f = ∑ h, fHat h) {b : ℝ} (hb : 0 ≤ b)
    (hposK : ∀ x ∈ feasibleSet fConstr, 0 < eval x f) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧ ∀ r ≥ rTilde, ∃ g : Fin p → MvPolynomial σ ℝ,
      (∀ h, g h ∈ MvPolynomial.supported ℝ (C h)) ∧
      (∀ h, ∀ x ∈ boxSet σ b, 0 < eval x (g h)) ∧
      f = - ∑ h, sparseBoxPenaltyPoly fConstr C b r h + ∑ h, g h :=
  exists_correlativeSparse_boxPenalty_decomp hrip hcover hfHat hf_eq hb fun _ hx ↦ hposK _ hx.2

/-- **Correlatively Sparse Perturbed SOS Theorem** (Theorem 5, Eq. (22), `newSec4.tex:120-125`): if
`1 ≤ p`, `C : Fin p → Set σ` satisfies
`HasRunningIntersection C`, every constraint `fConstr j` is supported in at least one `C h`,
`f = ∑ h, fHat h` with each `fHat h ∈ MvPolynomial.supported ℝ (C h)`, `0 < b`, and
`0 < eval x f - ρ` on `truncFeasibleSet fConstr b`, then there exists `rTilde ≥ 1` such that:
1. `f - C ρ + ∑ h, sparseBoxPenaltyPoly fConstr C b r h` is strictly positive on `boxSet σ b` for
   all `r ≥ rTilde`, and
2. for every `ε > 0`, there exists `rHat ≥ 1` such that for all `r ≥ rHat`,
   `f - C ρ + ε • ∑ h, sparseThetaBoxPoly C b r h + ∑ h, sparseBoxPenaltyPoly fConstr C b rTilde h`
   equals `∑ h, σh h` with `IsVarsSOS (C h) (σh h)` for every `h`. -/
theorem correlativeSparse_perturbed_sos {σ ι : Type*} [Fintype σ] [Fintype ι]
    {p : ℕ} (hp : 1 ≤ p) {C : Fin p → Set σ} (hrip : HasRunningIntersection C)
    {fConstr : ι → MvPolynomial σ ℝ}
    (hcover : ∀ j : ι, ∃ h : Fin p, fConstr j ∈ MvPolynomial.supported ℝ (C h))
    {fHat : Fin p → MvPolynomial σ ℝ} (hfHat : ∀ h, fHat h ∈ MvPolynomial.supported ℝ (C h))
    {f : MvPolynomial σ ℝ} (hf_eq : f = ∑ h, fHat h) {b : ℝ} (hb : 0 < b)
    {ρ : ℝ} (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x ∈ boxSet σ b,
        0 < eval x (f - MvPolynomial.C ρ + ∑ h, sparseBoxPenaltyPoly fConstr C b r h)) ∧
      ∀ (ε : ℝ), ε > 0 → ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, ∃ σh : Fin p → MvPolynomial σ ℝ,
        (∀ h, IsVarsSOS (C h) (σh h)) ∧
        f - MvPolynomial.C ρ + ε • ∑ h, sparseThetaBoxPoly C b r h +
          ∑ h, sparseBoxPenaltyPoly fConstr C b rTilde h = ∑ h, σh h := by
  classical
  let h₀ : Fin p := ⟨0, by omega⟩
  let fHat' : Fin p → MvPolynomial σ ℝ := fun h ↦
    if h = h₀ then fHat h - MvPolynomial.C ρ else fHat h
  have hfHat'_supp : ∀ h, fHat' h ∈ MvPolynomial.supported ℝ (C h) := fun h ↦ by
    dsimp [fHat']; split_ifs
    · exact (MvPolynomial.supported ℝ (C h)).sub_mem (hfHat h)
        ((MvPolynomial.supported ℝ (C h)).algebraMap_mem ρ)
    · exact hfHat h
  have hfHat'_sum : f - MvPolynomial.C ρ = ∑ h, fHat' h := by
    have hrew : ∀ h : Fin p, fHat' h = fHat h - if h = h₀ then MvPolynomial.C ρ else 0 :=
      fun h ↦ by dsimp [fHat']; split_ifs <;> simp
    simp_rw [hrew]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ h₀, ← hf_eq]; simp
  obtain ⟨rTilde, hrTilde1, hg_all⟩ := exists_correlativeSparse_boxPenalty_decomp hrip hcover
    hfHat'_supp hfHat'_sum hb.le fun x hx ↦ by rw [map_sub, eval_C]; exact hpos x hx
  refine ⟨rTilde, hrTilde1, fun r hr x hx ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨g, _, hg_pos, hg_eq⟩ := hg_all r hr
    rw [show f - MvPolynomial.C ρ + ∑ h, sparseBoxPenaltyPoly fConstr C b r h = ∑ h, g h by
      rw [hg_eq]; ring, map_sum]
    exact Finset.sum_pos (fun h _ ↦ hg_pos h x hx) ⟨h₀, Finset.mem_univ h₀⟩
  · obtain ⟨g, hg_supp, hg_pos, hg_eq⟩ := hg_all rTilde le_rfl
    have hex_h : ∀ h : Fin p, ∃ rHat_h : ℕ, 1 ≤ rHat_h ∧ ∀ r ≥ rHat_h,
        IsVarsSOS (C h) (g h + ε • sparseThetaBoxPoly C b r h) := fun h ↦ by
      let _ : Fintype (C h) := Fintype.ofFinite (C h)
      have hmem := hg_supp h
      rw [MvPolynomial.supported_eq_range_rename, AlgHom.mem_range] at hmem
      obtain ⟨qh, hqh⟩ := hmem
      have hqh_nn : ∀ y : C h → ℝ, (∀ i, y i ∈ Set.Icc (-b) b) → 0 ≤ eval y qh := fun y hy ↦ by
        let x : σ → ℝ := fun i ↦ if hi : i ∈ C h then y ⟨i, hi⟩ else 0
        have hx_box : x ∈ boxSet σ b := mem_boxSet_iff.mpr fun i ↦ by
          dsimp [x]
          split_ifs with hi
          · exact hy ⟨i, hi⟩
          · exact ⟨by linarith, hb.le⟩
        have hcomp : x ∘ (Subtype.val : C h → σ) = y := funext fun ⟨i, hi⟩ ↦ by simp [x, hi]
        have hev : eval y qh = eval x (g h) := by rw [← hqh, MvPolynomial.eval_rename, hcomp]
        exact hev ▸ (hg_pos h x hx_box).le
      obtain ⟨rHat_h, hrHat_h1, hrHat_h⟩ := exists_isSumSq_add_smul_thetaBoxPoly qh hb hqh_nn hε
      refine ⟨rHat_h, hrHat_h1, fun r hr ↦ isVarsSOS_iff_exists_rename_isSumSq.mpr
        ⟨qh + ε • thetaBoxPoly (C h) r b, hrHat_h r hr, ?_⟩⟩
      rw [map_add, map_smul, hqh, rename_thetaBoxPoly_eq_sparseThetaBoxPoly]
    choose rHat_h _ hrHat_h using hex_h
    refine ⟨max 1 (Finset.univ.sup rHat_h), le_max_left _ _, fun r hr ↦
      ⟨fun h ↦ g h + ε • sparseThetaBoxPoly C b r h, fun h ↦ hrHat_h h r
        ((Finset.le_sup (f := rHat_h) (Finset.mem_univ h)).trans ((le_max_right 1 _).trans hr)),
        by rw [Finset.sum_add_distrib, ← Finset.smul_sum, hg_eq]; abel⟩⟩

/-- Specialization of Theorem 5 (Eq. (22), `newSec4.tex:120-125`) to a global POP minimizer `xStar`
on `boxSet σ (boxBound xStar)` for any strict lower bound `ρ < popOptVal f fConstr`. -/
theorem correlativeSparse_perturbed_sos_of_isPOPMinimizer {σ ι : Type*} [Fintype σ] [Fintype ι]
    {p : ℕ} (hp : 1 ≤ p) {C : Fin p → Set σ} (hrip : HasRunningIntersection C)
    {fConstr : ι → MvPolynomial σ ℝ}
    (hcover : ∀ j : ι, ∃ h : Fin p, fConstr j ∈ MvPolynomial.supported ℝ (C h))
    {fHat : Fin p → MvPolynomial σ ℝ} (hfHat : ∀ h, fHat h ∈ MvPolynomial.supported ℝ (C h))
    {f : MvPolynomial σ ℝ} (hf_eq : f = ∑ h, fHat h) {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar) {ρ : ℝ} (hρ : ρ < popOptVal f fConstr) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x ∈ boxSet σ (boxBound xStar),
        0 < eval x (f - MvPolynomial.C ρ +
          ∑ h, sparseBoxPenaltyPoly fConstr C (boxBound xStar) r h)) ∧
      ∀ (ε : ℝ), ε > 0 → ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, ∃ σh : Fin p → MvPolynomial σ ℝ,
        (∀ h, IsVarsSOS (C h) (σh h)) ∧
        f - MvPolynomial.C ρ + ε • ∑ h, sparseThetaBoxPoly C (boxBound xStar) r h +
          ∑ h, sparseBoxPenaltyPoly fConstr C (boxBound xStar) rTilde h = ∑ h, σh h :=
  correlativeSparse_perturbed_sos hp hrip hcover hfHat hf_eq (boxBound_pos xStar) fun _ hx ↦
    hxStar.sub_pos_of_lt hρ hx.2

/-- Specialization of Theorem 5 (Eq. (22), `newSec4.tex:120-125`) when `C : Fin p → Set σ` satisfies
`HasRunningIntersection C` and covers every clique of `correlativeSparsityGraph f fConstr`. -/
theorem correlativeSparse_perturbed_sos_of_clique_cover {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {p : ℕ} (hp : 1 ≤ p) {C : Fin p → Set σ} (hrip : HasRunningIntersection C)
    (hclique : ∀ s : Set σ, (correlativeSparsityGraph f fConstr).IsClique s → ∃ h : Fin p, s ⊆ C h)
    {xStar : σ → ℝ} (hxStar : IsPOPMinimizer f fConstr xStar)
    {ρ : ℝ} (hρ : ρ < popOptVal f fConstr) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x ∈ boxSet σ (boxBound xStar),
        0 < eval x (f - MvPolynomial.C ρ +
          ∑ h, sparseBoxPenaltyPoly fConstr C (boxBound xStar) r h)) ∧
      ∀ (ε : ℝ), ε > 0 → ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, ∃ σh : Fin p → MvPolynomial σ ℝ,
        (∀ h, IsVarsSOS (C h) (σh h)) ∧
        f - MvPolynomial.C ρ + ε • ∑ h, sparseThetaBoxPoly C (boxBound xStar) r h +
          ∑ h, sparseBoxPenaltyPoly fConstr C (boxBound xStar) rTilde h = ∑ h, σh h := by
  obtain ⟨fHat, hfHat, hf_eq⟩ := exists_supported_decomp_of_clique_cover hp hclique
  exact correlativeSparse_perturbed_sos_of_isPOPMinimizer hp hrip
    (forall_constr_mem_supported_of_clique_cover hp hclique) hfHat hf_eq hxStar hρ

end CorrelativeSparsePerturbedSOS

/-! ### 4. Statement-discrepancy counterexamples and chain witness -/

section DiscrepancyCounterexamplesAndWitness

/-- Strict-inclusion variant of the running intersection condition quantifying `∃ t : Fin p`
without restricting `t ≤ h` and requiring strict subset inclusion `⊂`. -/
@[expose]
def PaperLiteralRIP {σ : Type*} {p : ℕ} (C : Fin p → Set σ) : Prop :=
  ∀ (h : Fin p) (hh : h.1 + 1 < p),
    ∃ t : Fin p, C ⟨h.1 + 1, hh⟩ ∩ (⋃ (s : Fin p) (_ : s.1 ≤ h.1), C s) ⊂ C t

theorem paperLiteralRIP_def {σ : Type*} {p : ℕ} (C : Fin p → Set σ) :
    PaperLiteralRIP C = (∀ (h : Fin p) (hh : h.1 + 1 < p),
      ∃ t : Fin p, C ⟨h.1 + 1, hh⟩ ∩ (⋃ (s : Fin p) (_ : s.1 ≤ h.1), C s) ⊂ C t) := rfl

@[simp, grind =] theorem paperLiteralRIP_iff {σ : Type*} {p : ℕ} {C : Fin p → Set σ} :
    PaperLiteralRIP C ↔ ∀ (h : Fin p) (hh : h.1 + 1 < p),
      ∃ t : Fin p, C ⟨h.1 + 1, hh⟩ ∩ (⋃ (s : Fin p) (_ : s.1 ≤ h.1), C s) ⊂ C t := Iff.rfl

private lemma cycle_h_ge_neg_one (u v : ℝ) :
    -1 ≤ 100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) - 1 := by
  linarith [show 0 ≤ 100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) by positivity]

private lemma cycle_h_gt_two_of_same_side {u v : ℝ}
    (h : (u ≤ 1 / 2 ∧ v ≤ 1 / 2) ∨ (1 / 2 ≤ u ∧ 1 / 2 ≤ v)) :
    2 < 100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) - 1 := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · nlinarith [show 1 / 4 ≤ (u - 1) ^ 2 + v ^ 2 by nlinarith [sq_nonneg v],
      show 1 / 4 ≤ u ^ 2 + (v - 1) ^ 2 by nlinarith [sq_nonneg u]]
  · nlinarith [show 1 / 4 ≤ (u - 1) ^ 2 + v ^ 2 by nlinarith [sq_nonneg (u - 1)],
      show 1 / 4 ≤ u ^ 2 + (v - 1) ^ 2 by nlinarith [sq_nonneg (v - 1)]]

private lemma polyBoxMax_one_sub_X_sq (j : Fin 6) :
    polyBoxMax ((1 : MvPolynomial (Fin 6) ℝ) - X j ^ 2) 1 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [polyBoxMax_def]
    refine csSup_le ((boxSet_nonempty (Fin 6) zero_le_one).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have habs : |x j| ≤ 1 := mem_boxSet_iff_abs_le.mp hx j
    have hsq_le : (x j) ^ 2 ≤ 1 := by nlinarith [sq_abs (x j), abs_nonneg (x j)]
    simp only [map_sub, map_one, map_pow, eval_X]
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (x j)]
  · have h0 := abs_eval_le_polyBoxMax ((1 : MvPolynomial (Fin 6) ℝ) - X j ^ 2)
      (zero_mem_boxSet (Fin 6) zero_le_one)
    simp only [map_sub, map_one, map_pow, eval_X, Pi.zero_apply] at h0
    norm_num at h0; exact h0

private lemma eval_three_cycle_fin6_pos (x : Fin 6 → ℝ) :
    let h := fun u v : MvPolynomial (Fin 6) ℝ ↦
      100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) - 1
    0 < eval x (10 * (h (X 0) (X 1) + h (X 1) (X 2) + h (X 0) (X 2))) := by
  intro h
  have hev : ∀ i j : Fin 6, eval x (h (X i) (X j)) =
      100 * ((x i - 1) ^ 2 + x j ^ 2) * (x i ^ 2 + (x j - 1) ^ 2) - 1 := fun i j ↦ by simp [h]
  rw [map_mul, map_ofNat, map_add, map_add, hev, hev, hev]
  have h01 := cycle_h_ge_neg_one (x 0) (x 1)
  have h12 := cycle_h_ge_neg_one (x 1) (x 2)
  have h02 := cycle_h_ge_neg_one (x 0) (x 2)
  rcases le_total (x 0) (1 / 2) with hx0 | hx0 <;> rcases le_total (x 1) (1 / 2) with hx1 | hx1
  · linarith [cycle_h_gt_two_of_same_side (Or.inl ⟨hx0, hx1⟩)]
  · rcases le_total (x 2) (1 / 2) with hx2 | hx2
    · linarith [cycle_h_gt_two_of_same_side (Or.inl ⟨hx0, hx2⟩)]
    · linarith [cycle_h_gt_two_of_same_side (Or.inr ⟨hx1, hx2⟩)]
  · rcases le_total (x 2) (1 / 2) with hx2 | hx2
    · linarith [cycle_h_gt_two_of_same_side (Or.inl ⟨hx1, hx2⟩)]
    · linarith [cycle_h_gt_two_of_same_side (Or.inr ⟨hx0, hx2⟩)]
  · linarith [cycle_h_gt_two_of_same_side (Or.inr ⟨hx0, hx1⟩)]

private lemma paperLiteralRIP_three_cycle_fin6 :
    PaperLiteralRIP (![{0, 1, 3}, {1, 2, 4}, {0, 2, 5}] : Fin 3 → Set (Fin 6)) := by
  set C : Fin 3 → Set (Fin 6) := ![{0, 1, 3}, {1, 2, 4}, {0, 2, 5}]
  intro k hk
  fin_cases k
  · refine ⟨0, ssubset_iff_subset_ne.mpr ⟨fun i ⟨_, hi0⟩ ↦ ?_, fun heq ↦ ?_⟩⟩
    · rcases Set.mem_iUnion₂.mp hi0 with ⟨s, hs, his⟩
      fin_cases s
      · exact his
      · simp at hs
      · simp at hs
    · have h0 : (0 : Fin 6) ∈ C 0 := by simp [C]
      rw [← heq] at h0; exact (by simp [C] : (0 : Fin 6) ∉ C 1) h0.1
  · refine ⟨2, ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun heq ↦ ?_⟩⟩
    have h5 : (5 : Fin 6) ∈ C 2 := by simp [C]
    rw [← heq] at h5; rcases Set.mem_iUnion₂.mp h5.2 with ⟨s, hs, h5s⟩
    fin_cases s
    · simp [C] at h5s
    · simp [C] at h5s
    · simp at hs
  · simp at hk

/-- **Counterexample under `PaperLiteralRIP`** for Theorem 5 (`newSec4.tex:96-125`): on `Fin 6` with
`p = 3`, `C = ![{0, 1, 3}, {1, 2, 4}, {0, 2, 5}]`, `fConstr i = 1 - X i ^ 2`, and the scaled
three-cycle polynomial `f = 10 * (h(X 0, X 1) + h(X 1, X 2) + h(X 0, X 2))`, `PaperLiteralRIP C`
holds, every `C k` is nonempty, every constraint and objective summand is `C k`-supported, and a
global POP minimizer `xStar` exists with `boxBound xStar = 1` and `0 < popOptVal f fConstr`, yet at
`ρ = 0` and `ε = 1` no `rTilde, r : ℕ` admit a sparse SOS decomposition in `∑ k, IsVarsSOS (C k)`.
-/
theorem not_correlativeSparse_perturbed_sos_of_paperLiteralRIP :
    let C : Fin 3 → Set (Fin 6) := ![{0, 1, 3}, {1, 2, 4}, {0, 2, 5}]
    let fConstr : Fin 6 → MvPolynomial (Fin 6) ℝ := fun i ↦ 1 - X i ^ 2
    let h : MvPolynomial (Fin 6) ℝ → MvPolynomial (Fin 6) ℝ → MvPolynomial (Fin 6) ℝ :=
      fun u v ↦ 100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) - 1
    let f : MvPolynomial (Fin 6) ℝ := 10 * (h (X 0) (X 1) + h (X 1) (X 2) + h (X 0) (X 2))
    PaperLiteralRIP C ∧
    (∀ k, (C k).Nonempty) ∧
    (∀ j, ∃ k, fConstr j ∈ MvPolynomial.supported ℝ (C k)) ∧
    (∃ fHat : Fin 3 → MvPolynomial (Fin 6) ℝ,
      (∀ k, fHat k ∈ MvPolynomial.supported ℝ (C k)) ∧ f = ∑ k, fHat k) ∧
    (∃ xStar : Fin 6 → ℝ,
      IsPOPMinimizer f fConstr xStar ∧ boxBound xStar = 1 ∧ 0 < popOptVal f fConstr) ∧
    ¬ ∃ (rTilde r : ℕ) (σh : Fin 3 → MvPolynomial (Fin 6) ℝ),
      (∀ k, IsVarsSOS (C k) (σh k)) ∧
      f - MvPolynomial.C 0 + (1 : ℝ) • ∑ k, sparseThetaBoxPoly C 1 r k +
        ∑ k, sparseBoxPenaltyPoly fConstr C 1 rTilde k = ∑ k, σh k := by
  intro C fConstr h f
  have hh_supp : ∀ {W : Set (Fin 6)} {u v : MvPolynomial (Fin 6) ℝ},
      u ∈ MvPolynomial.supported ℝ W → v ∈ MvPolynomial.supported ℝ W →
      10 * h u v ∈ MvPolynomial.supported ℝ W := fun {W u v} hu hv ↦ by
    let A := MvPolynomial.supported ℝ W
    exact A.mul_mem (A.algebraMap_mem (10 : ℝ))
      (A.sub_mem (A.mul_mem (A.mul_mem (A.algebraMap_mem (100 : ℝ))
        (A.add_mem (A.pow_mem (A.sub_mem hu A.one_mem) 2) (A.pow_mem hv 2)))
        (A.add_mem (A.pow_mem hu 2) (A.pow_mem (A.sub_mem hv A.one_mem) 2))) A.one_mem)
  refine ⟨paperLiteralRIP_three_cycle_fin6, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> [exact ⟨3, by simp [C]⟩; exact ⟨4, by simp [C]⟩; exact ⟨5, by simp [C]⟩]
  · intro j
    have hs : ∀ {k : Fin 3}, j ∈ C k → fConstr j ∈ MvPolynomial.supported ℝ (C k) := fun {k} hj ↦
      (MvPolynomial.supported ℝ (C k)).sub_mem (MvPolynomial.supported ℝ (C k)).one_mem
        ((MvPolynomial.supported ℝ (C k)).pow_mem (MvPolynomial.X_mem_supported.mpr hj) 2)
    fin_cases j
    · exact ⟨0, hs (by simp [C])⟩
    · exact ⟨0, hs (by simp [C])⟩
    · exact ⟨1, hs (by simp [C])⟩
    · exact ⟨0, hs (by simp [C])⟩
    · exact ⟨1, hs (by simp [C])⟩
    · exact ⟨2, hs (by simp [C])⟩
  · refine ⟨![10 * h (X 0) (X 1), 10 * h (X 1) (X 2), 10 * h (X 0) (X 2)], fun k ↦ ?_, ?_⟩
    · fin_cases k <;>
        exact hh_supp (MvPolynomial.X_mem_supported.mpr (by simp [C]))
          (MvPolynomial.X_mem_supported.mpr (by simp [C]))
    · rw [Fin.sum_univ_three]; dsimp [f]; ring
  · have hfeas_eq : feasibleSet fConstr = boxSet (Fin 6) 1 := by
      ext x; rw [mem_feasibleSet_iff, mem_boxSet_iff_abs_le]
      exact forall_congr' fun i ↦ by
        simp only [fConstr, map_sub, map_one, map_pow, eval_X, sub_nonneg, sq_le_one_iff_abs_le_one]
    obtain ⟨xStar, hxStar_feas, hxStar_min⟩ :=
      (hfeas_eq ▸ isCompact_boxSet (Fin 6) 1).exists_isMinOn
        (hfeas_eq ▸ boxSet_nonempty (Fin 6) zero_le_one)
        (MvPolynomial.continuous_eval f).continuousOn
    have hxStar : IsPOPMinimizer f fConstr xStar := ⟨hxStar_feas, isMinOn_iff.mp hxStar_min⟩
    have hbox_eq : boxBound xStar = 1 := le_antisymm
      (by rw [boxBound_def, Finset.fold_max_le]
          exact ⟨le_rfl, fun i _ ↦ mem_boxSet_iff_abs_le.mp (hfeas_eq ▸ hxStar_feas) i⟩)
      (one_le_boxBound xStar)
    exact ⟨xStar, hxStar, hbox_eq, hxStar.popOptVal_eq ▸ eval_three_cycle_fin6_pos xStar⟩
  · classical
    rintro ⟨rTilde, r, σh, hσh, heq⟩
    let p000 : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 0]; let p001 : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]
    let p010 : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]; let p100 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    have hp001 : p001 ∈ boxSet (Fin 6) 1 :=
      mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> simp [p001]
    have hp010 : p010 ∈ boxSet (Fin 6) 1 :=
      mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> simp [p010]
    have hp100 : p100 ∈ boxSet (Fin 6) 1 :=
      mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> simp [p100]
    have htheta_ub : ∀ {x : Fin 6 → ℝ} (hx : x ∈ boxSet (Fin 6) 1) (k : Fin 3),
        eval x (sparseThetaBoxPoly C 1 r k) ≤ 4 := fun {x} hx k ↦ by
      rw [eval_sparseThetaBoxPoly]
      let filt := @Finset.filter (Fin 6) (· ∈ C k) (fun _ ↦ Classical.propDecidable _) Finset.univ
      have hterm : ∀ i ∈ filt, (x i / 1) ^ (2 * r) ≤ (1 : ℝ) := fun i _ ↦ by
        rw [div_one, pow_mul]; have habs := mem_boxSet_iff_abs_le.mp hx i
        exact pow_le_one₀ (sq_nonneg _) (by nlinarith [sq_abs (x i), abs_nonneg (x i)])
      have hcard : filt.card ≤ 3 := by
        fin_cases k
        · refine (Finset.card_le_card fun i hi ↦ ?_).trans
            (by decide : ({0, 1, 3} : Finset (Fin 6)).card ≤ 3)
          simpa [C] using (Finset.mem_filter.mp hi).2
        · refine (Finset.card_le_card fun i hi ↦ ?_).trans
            (by decide : ({1, 2, 4} : Finset (Fin 6)).card ≤ 3)
          simpa [C] using (Finset.mem_filter.mp hi).2
        · refine (Finset.card_le_card fun i hi ↦ ?_).trans
            (by decide : ({0, 2, 5} : Finset (Fin 6)).card ≤ 3)
          simpa [C] using (Finset.mem_filter.mp hi).2
      have hsum : ∑ i ∈ filt, (x i / 1) ^ (2 * r) ≤ 3 :=
        (Finset.sum_le_card_nsmul filt _ 1 hterm).trans (by simpa using hcard)
      linarith
    have htheta_p000 : ∀ k : Fin 3, 1 ≤ eval p000 (sparseThetaBoxPoly C 1 r k) := fun k ↦ by
      rw [eval_sparseThetaBoxPoly]
      have hnn : 0 ≤ ∑ i ∈ @Finset.filter (Fin 6) (· ∈ C k)
          (fun _ ↦ Classical.propDecidable _) Finset.univ, (p000 i / 1) ^ (2 * r) :=
        Finset.sum_nonneg fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
      linarith
    have hpen_nonpos : ∀ {x : Fin 6 → ℝ} (hx : x ∈ boxSet (Fin 6) 1) (k : Fin 3),
        eval x (sparseBoxPenaltyPoly fConstr C 1 rTilde k) ≤ 0 := fun {x} hx k ↦ by
      rw [eval_sparseBoxPenaltyPoly]; refine neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ ?_)
      have hxj := mem_boxSet_iff_abs_le.mp hx j
      have hfj : 0 ≤ eval x (fConstr j) := by
        simp only [fConstr, map_sub, map_one, map_pow, eval_X]
        nlinarith [sq_abs (x j), abs_nonneg (x j)]
      exact mul_nonneg hfj (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) rTilde)
    have hpen_p000 : ∀ k : Fin 3, -6 ≤ eval p000 (sparseBoxPenaltyPoly fConstr C 1 rTilde k) :=
      fun k ↦ by
        rw [eval_sparseBoxPenaltyPoly, neg_le_neg_iff]
        let filt := @Finset.filter (Fin 6) (fun j ↦ fConstr j ∈ MvPolynomial.supported ℝ (C k))
          (fun _ ↦ Classical.propDecidable _) Finset.univ
        refine (Finset.sum_le_card_nsmul filt _ 1 fun j _ ↦ ?_).trans ?_
        · have hp0 : p000 j = 0 := by fin_cases j <;> rfl
          simp only [fConstr, polyBoxMax_one_sub_X_sq j, inv_one, one_mul, map_sub, map_one,
            map_pow, eval_X, hp0]
          rcases Nat.eq_zero_or_pos rTilde with rfl | hr_pos
          · norm_num
          · simp [zero_pow (by omega : 2 * rTilde ≠ 0)]
        · simpa using Finset.card_le_card (Finset.subset_univ filt)
    have hσ0_eq : eval p001 (σh 0) = eval p000 (σh 0) :=
      eval_eq_of_mem_supported (hσh 0).mem_supported fun i hi ↦ by
        rcases (by simpa [C] using hi : i = 0 ∨ i = 1 ∨ i = 3) with rfl | rfl | rfl <;> rfl
    have hσ1_eq : eval p100 (σh 1) = eval p000 (σh 1) :=
      eval_eq_of_mem_supported (hσh 1).mem_supported fun i hi ↦ by
        rcases (by simpa [C] using hi : i = 1 ∨ i = 2 ∨ i = 4) with rfl | rfl | rfl <;> rfl
    have hσ2_eq : eval p010 (σh 2) = eval p000 (σh 2) :=
      eval_eq_of_mem_supported (hσh 2).mem_supported fun i hi ↦ by
        rcases (by simpa [C] using hi : i = 0 ∨ i = 2 ∨ i = 5) with rfl | rfl | rfl <;> rfl
    have hev_id : ∀ x : Fin 6 → ℝ,
        eval x f + (eval x (sparseThetaBoxPoly C 1 r 0) + eval x (sparseThetaBoxPoly C 1 r 1) +
          eval x (sparseThetaBoxPoly C 1 r 2)) +
        (eval x (sparseBoxPenaltyPoly fConstr C 1 rTilde 0) +
          eval x (sparseBoxPenaltyPoly fConstr C 1 rTilde 1) +
          eval x (sparseBoxPenaltyPoly fConstr C 1 rTilde 2)) =
        eval x (σh 0) + eval x (σh 1) + eval x (σh 2) := fun x ↦ by
      have hx_eq := congrArg (eval x) heq
      simp only [one_smul, map_add, map_sub, eval_C, sub_zero, Fin.sum_univ_three] at hx_eq
      linarith
    have hf_pts : eval p000 f = 2970 ∧ eval p001 f = 970 ∧
        eval p010 f = 970 ∧ eval p100 f = 970 := by
      simp [f, h, p000, p001, p010, p100]; norm_num
    linarith [hev_id p000, hev_id p001, hev_id p010, hev_id p100,
      hf_pts.1, hf_pts.2.1, hf_pts.2.2.1, hf_pts.2.2.2,
      htheta_ub hp001 0, htheta_ub hp001 1, htheta_ub hp001 2,
      htheta_ub hp010 0, htheta_ub hp010 1, htheta_ub hp010 2,
      htheta_ub hp100 0, htheta_ub hp100 1, htheta_ub hp100 2,
      htheta_p000 0, htheta_p000 1, htheta_p000 2,
      hpen_nonpos hp001 0, hpen_nonpos hp001 1, hpen_nonpos hp001 2,
      hpen_nonpos hp010 0, hpen_nonpos hp010 1, hpen_nonpos hp010 2,
      hpen_nonpos hp100 0, hpen_nonpos hp100 1, hpen_nonpos hp100 2,
      hpen_p000 0, hpen_p000 1, hpen_p000 2, hσ0_eq, hσ1_eq, hσ2_eq,
      (hσh 0).eval_nonneg p010, (hσh 0).eval_nonneg p100,
      (hσh 1).eval_nonneg p001, (hσh 1).eval_nonneg p010,
      (hσh 2).eval_nonneg p001, (hσh 2).eval_nonneg p100]

/-- Duplicate-clique witness separating `HasRunningIntersection` from `PaperLiteralRIP`: the
repeated clique family `![{0, 1}, {0, 1}]` on `Fin 2` satisfies `HasRunningIntersection` while
violating strict set inclusion in `PaperLiteralRIP`. -/
theorem hasRunningIntersection_not_paperLiteralRIP_duplicate :
    let C : Fin 2 → Set (Fin 2) := ![{0, 1}, {0, 1}]
    HasRunningIntersection C ∧ ¬ PaperLiteralRIP C := by
  intro C; refine ⟨fun h hh ↦ ?_, fun hlit ↦ ?_⟩
  · have hh0 : h = 0 := Fin.ext (by omega)
    subst hh0; refine ⟨0, le_rfl, fun i ⟨_, hi⟩ ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hi with ⟨s, hs, his⟩
    have hs0 : s = 0 := Fin.ext (by omega); exact hs0 ▸ his
  · obtain ⟨t, hssub⟩ := hlit 0 (by decide)
    refine not_ssubset_of_subset (fun i _ ↦ ?_) hssub
    fin_cases i <;> exact ⟨by simp [C], Set.mem_iUnion₂.mpr ⟨0, le_rfl, by simp [C]⟩⟩

/-- Counterexample showing necessity of the constraint-cover condition: on `Fin 2` with
`C = ![{0}, {1}]`, `f = X 0 + X 1`, and `fConstr = fun _ : Fin 1 ↦ X 0 + X 1`, `C` satisfies
`HasRunningIntersection`, `0` is a global POP minimizer, and `-1 / 2 < popOptVal f fConstr`, yet
`sparseBoxPenaltyPoly` vanishes identically and `f - C (-1 / 2) + ∑ h, sparseBoxPenaltyPoly` takes
the negative value `-3 / 2` at `![-1, -1] ∈ boxSet (Fin 2) (boxBound 0)` for every `r : ℕ`. -/
theorem not_correlativeSparse_boxPenalty_pos_without_cover :
    let C : Fin 2 → Set (Fin 2) := ![{0}, {1}]
    let f : MvPolynomial (Fin 2) ℝ := X 0 + X 1
    let fConstr : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 + X 1
    let xStar : Fin 2 → ℝ := 0
    let ρ : ℝ := -1 / 2
    HasRunningIntersection C ∧
    IsPOPMinimizer f fConstr xStar ∧
    ρ < popOptVal f fConstr ∧
    ∀ r : ℕ, ∃ x ∈ boxSet (Fin 2) (boxBound xStar),
      eval x (f - MvPolynomial.C ρ + ∑ h, sparseBoxPenaltyPoly fConstr C (boxBound xStar) r h) <
        0 := by
  intro C f fConstr xStar ρ
  have hmin : IsPOPMinimizer f fConstr xStar :=
    ⟨fun _ ↦ by simp [fConstr, xStar], fun x hx ↦ by
      have hx0 := hx 0
      simp only [f, fConstr, xStar, Pi.zero_apply, map_add, eval_X, add_zero] at hx0 ⊢; exact hx0⟩
  refine ⟨fun h hh ↦ ?_, hmin, ?_, fun r ↦ ?_⟩
  · have hh0 : h = 0 := Fin.ext (by omega)
    subst hh0; refine ⟨0, le_rfl, fun i ⟨hi1, hi0⟩ ↦ ?_⟩
    have hi_eq1 : i = 1 := by simpa [C] using hi1
    subst hi_eq1; rcases Set.mem_iUnion₂.mp hi0 with ⟨s, hs, his⟩
    have hs0 : s = 0 := Fin.ext (by omega); subst hs0; simp [C] at his
  · rw [hmin.popOptVal_eq]; simp [f, xStar, ρ]; norm_num
  · have hnot0 : fConstr 0 ∉ MvPolynomial.supported ℝ (C 0) := fun hmem ↦ by
      have heq := eval_eq_of_mem_supported hmem (x₁ := ![(0 : ℝ), 1]) (x₂ := ![(0 : ℝ), 0])
        fun i hi ↦ by rw [show i = 0 by simpa [C] using hi]; rfl
      simp [fConstr] at heq
    have hnot1 : fConstr 0 ∉ MvPolynomial.supported ℝ (C 1) := fun hmem ↦ by
      have heq := eval_eq_of_mem_supported hmem (x₁ := ![(1 : ℝ), 0]) (x₂ := ![(0 : ℝ), 0])
        fun i hi ↦ by rw [show i = 1 by simpa [C] using hi]; rfl
      simp [fConstr] at heq
    have hpen0 : ∀ h : Fin 2, sparseBoxPenaltyPoly fConstr C (boxBound xStar) r h = 0 := fun h ↦ by
      rw [sparseBoxPenaltyPoly_def]
      have hemp : @Finset.filter (Fin 1) (fun j ↦ fConstr j ∈ MvPolynomial.supported ℝ (C h))
          (fun _ ↦ Classical.propDecidable _) Finset.univ = ∅ := by
        ext j; rw [Fin.eq_zero j]; fin_cases h <;> simp [hnot0, hnot1]
      rw [hemp, Finset.sum_empty, neg_zero]
    have hbox_eq : boxBound xStar = 1 := le_antisymm
      (by rw [boxBound_def, Finset.fold_max_le]; exact ⟨le_rfl, fun _ _ ↦ by simp [xStar]⟩)
      (one_le_boxBound xStar)
    refine ⟨![-1, -1], ?_, ?_⟩
    · rw [hbox_eq]; exact mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> simp
    · simp only [Fin.sum_univ_two, hpen0 0, hpen0 1, add_zero, f, ρ, map_sub, map_add, eval_X,
        eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num

/-- Counterexample for Lemma 6 and Remark 7 (`newSec4.tex:135-149`) showing that the positive
decomposition summands `g` in `exists_correlativeSparse_boxPenalty_decomp` cannot be chosen
independently of `r ≥ rTilde`. -/
theorem not_exists_r_indep_correlativeSparse_boxPenalty_decomp :
    let C : Fin 1 → Set (Fin 1) := ![Set.univ]
    let f : MvPolynomial (Fin 1) ℝ := 1
    let fConstr : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ X 0
    let b : ℝ := 1
    HasRunningIntersection C ∧
    (∀ j, ∃ h, fConstr j ∈ MvPolynomial.supported ℝ (C h)) ∧
    (∀ x ∈ feasibleSet fConstr, 0 < eval x f) ∧
    ¬ ∃ (rTilde : ℕ) (g : Fin 1 → MvPolynomial (Fin 1) ℝ),
      ∀ r ≥ rTilde, f = - ∑ h, sparseBoxPenaltyPoly fConstr C b r h + ∑ h, g h := by
  intro C f fConstr b
  refine ⟨hasRunningIntersection_of_le_one le_rfl C, fun _ ↦ ⟨0, by simp [C]⟩,
    fun _ _ ↦ by simp [f], ?_⟩
  rintro ⟨rTilde, g, hall⟩
  have hmax : polyBoxMax (fConstr 0) b = 1 := le_antisymm
    (by rw [polyBoxMax_def]; refine csSup_le ((boxSet_nonempty (Fin 1) zero_le_one).image _) ?_
        rintro _ ⟨x, hx, rfl⟩; simpa [fConstr, b] using mem_boxSet_iff_abs_le.mp hx 0)
    (by have h1_mem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ boxSet (Fin 1) b :=
          mem_boxSet_iff.mpr fun _ ↦ by simp [b]
        simpa [fConstr] using abs_eval_le_polyBoxMax (fConstr 0) h1_mem)
  let r : ℕ := max 1 rTilde
  let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have heq1 := congrArg (eval x) (hall r (le_max_right 1 rTilde))
  have heq2 := congrArg (eval x) (hall (r + 1) (by omega))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    sparseBoxPenaltyPoly_univ fConstr b _ (by simp [C] : C 0 = Set.univ), map_add, map_neg,
    eval_boxPenaltyPoly, hmax, fConstr, x, eval_X, inv_one, one_mul, neg_neg] at heq1 heq2
  have hpow_pos : (0 : ℝ) < (1 - (1 / 2 : ℝ)) ^ (2 * r) := by positivity
  have hstep : (1 - (1 / 2 : ℝ)) ^ (2 * (r + 1)) = (1 - (1 / 2 : ℝ)) ^ (2 * r) * (1 / 4) := by
    rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]; norm_num
  rw [hstep] at heq2; nlinarith

/-- Non-degenerate two-clique chain witness on `Fin 3` instantiating
`correlativeSparse_perturbed_sos_of_clique_cover` for `C = ![{0, 1}, {1, 2}]`,
`f = X 0 ^ 2 + (X 1 - X 0) ^ 2 + (X 2 - X 1) ^ 2`, and
`fConstr = ![1 - X 0 ^ 2 - X 1 ^ 2, 1 - X 1 ^ 2 - X 2 ^ 2]`. -/
theorem exists_correlativeSparse_chain_witness :
    let C : Fin 2 → Set (Fin 3) := ![{0, 1}, {1, 2}]
    let f : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + (X 1 - X 0) ^ 2 + (X 2 - X 1) ^ 2
    let fConstr : Fin 2 → MvPolynomial (Fin 3) ℝ :=
      ![1 - X 0 ^ 2 - X 1 ^ 2, 1 - X 1 ^ 2 - X 2 ^ 2]
    HasRunningIntersection C ∧
    (∀ h, C h ≠ Set.univ) ∧
    (∀ s : Set (Fin 3), (correlativeSparsityGraph f fConstr).IsClique s → ∃ h : Fin 2, s ⊆ C h) ∧
    IsPOPMinimizer f fConstr 0 ∧
    popOptVal f fConstr = 0 ∧
    ∀ ρ < 0, ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x ∈ boxSet (Fin 3) (boxBound (0 : Fin 3 → ℝ)),
        0 < eval x (f - MvPolynomial.C ρ +
          ∑ h, sparseBoxPenaltyPoly fConstr C (boxBound (0 : Fin 3 → ℝ)) r h)) ∧
      ∀ (ε : ℝ), ε > 0 → ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat,
        ∃ σh : Fin 2 → MvPolynomial (Fin 3) ℝ,
          (∀ h, IsVarsSOS (C h) (σh h)) ∧
          f - MvPolynomial.C ρ + ε • ∑ h, sparseThetaBoxPoly C (boxBound (0 : Fin 3 → ℝ)) r h +
            ∑ h, sparseBoxPenaltyPoly fConstr C (boxBound (0 : Fin 3 → ℝ)) rTilde h =
            ∑ h, σh h := by
  intro C f fConstr
  have hrip : HasRunningIntersection C := fun h hh ↦ by
    have hh0 : h = 0 := Fin.ext (by omega)
    subst hh0; refine ⟨0, le_rfl, fun i ⟨_, hi0⟩ ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hi0 with ⟨s, hs, his⟩
    have hs0 : s = 0 := Fin.ext (by omega); exact hs0 ▸ his
  have hne_univ : ∀ h : Fin 2, C h ≠ Set.univ := fun h heq ↦ by
    fin_cases h
    · exact (by simp [C] : (2 : Fin 3) ∉ C 0) (heq ▸ Set.mem_univ 2)
    · exact (by simp [C] : (0 : Fin 3) ∉ C 1) (heq ▸ Set.mem_univ 0)
  have hclique : ∀ s : Set (Fin 3),
      (correlativeSparsityGraph f fConstr).IsClique s → ∃ h : Fin 2, s ⊆ C h := by
    have hf01 : (X 0 ^ 2 + (X 1 - X 0) ^ 2 : MvPolynomial (Fin 3) ℝ) ∈
        MvPolynomial.supported ℝ (C 0) := by
      let A := MvPolynomial.supported ℝ (C 0)
      have hX0 : (X 0 : MvPolynomial (Fin 3) ℝ) ∈ A :=
        MvPolynomial.X_mem_supported.mpr (by simp [C])
      have hX1 : (X 1 : MvPolynomial (Fin 3) ℝ) ∈ A :=
        MvPolynomial.X_mem_supported.mpr (by simp [C])
      exact A.add_mem (A.pow_mem hX0 2) (A.pow_mem (A.sub_mem hX1 hX0) 2)
    have hf12 : ((X 2 - X 1) ^ 2 : MvPolynomial (Fin 3) ℝ) ∈ MvPolynomial.supported ℝ (C 1) := by
      let A := MvPolynomial.supported ℝ (C 1)
      exact A.pow_mem (A.sub_mem (MvPolynomial.X_mem_supported.mpr (by simp [C]))
        (MvPolynomial.X_mem_supported.mpr (by simp [C]))) 2
    have hc0 : fConstr 0 ∈ MvPolynomial.supported ℝ (C 0) := by
      let A := MvPolynomial.supported ℝ (C 0)
      exact A.sub_mem (A.sub_mem A.one_mem
        (A.pow_mem (MvPolynomial.X_mem_supported.mpr (by simp [C])) 2))
        (A.pow_mem (MvPolynomial.X_mem_supported.mpr (by simp [C])) 2)
    have hc1 : fConstr 1 ∈ MvPolynomial.supported ℝ (C 1) := by
      let A := MvPolynomial.supported ℝ (C 1)
      exact A.sub_mem (A.sub_mem A.one_mem
        (A.pow_mem (MvPolynomial.X_mem_supported.mpr (by simp [C])) 2))
        (A.pow_mem (MvPolynomial.X_mem_supported.mpr (by simp [C])) 2)
    have hnot_adj : ¬ (correlativeSparsityGraph f fConstr).Adj 0 2 := by
      classical
      rintro ⟨_, ⟨α, hα, hα0, hα2⟩ | ⟨j, hj0, hj2⟩⟩
      · rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hα_l | hα_r
        · have h2_not : (2 : Fin 3) ∉ (X 0 ^ 2 + (X 1 - X 0) ^ 2 : MvPolynomial (Fin 3) ℝ).vars :=
            fun h2v ↦ (by simp [C] : (2 : Fin 3) ∉ C 0)
              (MvPolynomial.mem_supported.mp hf01 (Finset.mem_coe.mpr h2v))
          have := MvPolynomial.mem_support_notMem_vars_zero hα_l h2_not; omega
        · have h0_not : (0 : Fin 3) ∉ ((X 2 - X 1) ^ 2 : MvPolynomial (Fin 3) ℝ).vars :=
            fun h0v ↦ (by simp [C] : (0 : Fin 3) ∉ C 1)
              (MvPolynomial.mem_supported.mp hf12 (Finset.mem_coe.mpr h0v))
          have := MvPolynomial.mem_support_notMem_vars_zero hα_r h0_not; omega
      · fin_cases j
        · exact (by simp [C] : (2 : Fin 3) ∉ C 0)
            (MvPolynomial.mem_supported.mp hc0 (Finset.mem_coe.mpr hj2))
        · exact (by simp [C] : (0 : Fin 3) ∉ C 1)
            (MvPolynomial.mem_supported.mp hc1 (Finset.mem_coe.mpr hj0))
    intro s hs
    by_cases h0s : (0 : Fin 3) ∈ s
    · by_cases h2s : (2 : Fin 3) ∈ s
      · exact absurd (hs h0s h2s (by decide)) hnot_adj
      · refine ⟨0, fun i hi ↦ ?_⟩; fin_cases i <;> [simp [C]; simp [C]; exact absurd hi h2s]
    · refine ⟨1, fun i hi ↦ ?_⟩; fin_cases i <;> [exact absurd hi h0s; simp [C]; simp [C]]
  have hmin : IsPOPMinimizer f fConstr 0 := ⟨fun j ↦ by fin_cases j <;> simp [fConstr],
    fun x _ ↦ by
      simp only [f, Pi.zero_apply, map_add, map_sub, map_pow, eval_X, sub_self]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 0), sq_nonneg (x 2 - x 1)]⟩
  have hopt : popOptVal f fConstr = 0 := by rw [hmin.popOptVal_eq]; simp [f]
  exact ⟨hrip, hne_univ, hclique, hmin, hopt, fun ρ hρ ↦
    correlativeSparse_perturbed_sos_of_clique_cover (by decide) hrip hclique hmin (hopt ▸ hρ)⟩

end DiscrepancyCounterexamplesAndWitness

end Papers.arxiv_1304_0065
