module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priya Shahi, Jatinderdeep Kaur, S. S.
   Bhatia, "Coincidence and Common Fixed Point Results for Generalized $\alpha$-$\psi$
   Contractive Type Mappings with Applications", arXiv:1306.3498,
   https://arxiv.org/abs/1306.3498. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import PaperLib.Topology.FixedPoint.WeakContraction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Preliminaries and Main Coincidence and Common Fixed-Point Results

This module formalizes Sections 2 and 3 of Priya Shahi, Jatinderdeep Kaur, and S. S. Bhatia,
*Coincidence and Common Fixed Point Results for Generalized $\alpha$-$\psi$ Contractive Type
Mappings with Applications* (`arXiv:1306.3498v1`, `main.tex`,
lines 48–390) under standard Lean axioms.

The class $\Psi$ of $(c)$-comparison functions (Definition 2.1) is represented by
`IsCComparisonFunction` from `PaperLib.Topology.FixedPoint.ComparisonFunction`, with strict
subdiagonal decay $\psi(t) < t$ for $t > 0$ given by
`IsCComparisonFunction.isComparisonFunction.apply_lt_self`, and Jungck's commutativity at
coincidence points is represented by `Function.WeaklyCompatible` from
`PaperLib.Topology.FixedPoint.WeakContraction`.

## Main declarations

- `IsAlphaPsiContractive`, `IsAlphaPsiContractiveMap`, `IsAlphaAdmissible`, `HasAlphaUpperBound`,
  `exists_fixedPt_of_alphaPsiContractive_continuous`, `exists_fixedPt_of_alphaPsiContractive_seq`,
  `existsUnique_fixedPt_of_alphaPsiContractive_continuous`,
  `existsUnique_fixedPt_of_alphaPsiContractive_seq`: Samet–Vetro–Vetro $\alpha$-$\psi$-contractive
  and $\alpha$-admissible self-mappings, upper-bound condition `(C)`, and fixed-point existence and
  uniqueness theorems.
- `karapinarSametM`, `IsGeneralizedAlphaPsiContractive`, `IsGeneralizedAlphaPsiContractiveMap`,
  `IsCoincidencePtFamily`, `IsPointOfCoincidenceFamily`, `IsCommonFixedPtFamily`, `coincidenceSet`:
  Karapinar–Samet generalized distance functional $M(x, y)$, generalized $\alpha$-$\psi$-contractive
  mappings, $N$-map coincidence/common fixed-point notions, and the binary coincidence locus
  $C(g, f)$.
- `IsAlphaAdmissibleWrt`, `isAlphaAdmissibleWrt_id_iff`: $\alpha$-admissibility of $f$ with respect
  to $g$ and reduction to `IsAlphaAdmissible` when $g = \mathrm{id}$.
- `example32Alpha`, `example32F`, `example32G`, `example33Alpha`, `example33F`, `example33G`,
  `example34Alpha`, `example34F`, `example34G`: concrete examples of mappings that are
  $\alpha$-admissible with respect to $g$ (including separation from ordinary
  $\alpha$-admissibility).
- `pairM`, `IsGeneralizedAlphaPsiContractivePair`, `IsGeneralizedAlphaPsiContractivePairMap`,
  `exists_coincidencePt_of_generalizedAlphaPsiContractivePair`,
  `eq_on_coincidenceSet_of_generalizedAlphaPsiContractivePair`,
  `existsUnique_commonFixedPt_of_coincidencePt`,
  `existsUnique_commonFixedPt_of_generalizedAlphaPsiContractivePair`: generalized
  $\alpha$-$\psi$-contractive pairs $(f, g)$ and the main coincidence and unique common fixed-point
  theorems.
- `example36F`, `example36G`, `example36Alpha`, `example36Psi`,
  `existsUnique_commonFixedPt_example36`: non-continuous, globally non-commuting witness on
  $[0, \infty)$ satisfying all hypotheses of the main theorems with unique common fixed point $0$.

## Source correspondence

- Source file: `main.tex` (`arXiv:1306.3498v1`, lines 48–390)
- Definition 2.1 (`main.tex` lines 51–57): `IsCComparisonFunction`,
  `isCComparisonFunction_iff_summable_succ_pos`
- Definition 2.2 (`main.tex` lines 60–66): `IsAlphaPsiContractive`, `IsAlphaPsiContractiveMap`
- Definition 2.3 (`main.tex` lines 68–73): `IsAlphaAdmissible`
- Theorem 2.1 (`\label{1.1}`, `main.tex` lines 77–83):
  `exists_fixedPt_of_alphaPsiContractive_continuous`
- Theorem 2.2 (`\label{1.2}`, `main.tex` lines 85–91):
  `exists_fixedPt_of_alphaPsiContractive_seq`
- Condition `(C)` and uniqueness (`main.tex` lines 93–95): `HasAlphaUpperBound`,
  `eq_of_isFixedPt_of_hasAlphaUpperBound`,
  `existsUnique_fixedPt_of_alphaPsiContractive_continuous`,
  `existsUnique_fixedPt_of_alphaPsiContractive_seq`
- Definition 2.4 (`main.tex` lines 98–104): `karapinarSametM`, `IsGeneralizedAlphaPsiContractive`,
  `IsGeneralizedAlphaPsiContractiveMap`
- Definition 2.5 and $C(g, f)$ (`main.tex` lines 108–115): `IsCoincidencePtFamily`,
  `IsPointOfCoincidenceFamily`, `IsCommonFixedPtFamily`, `coincidenceSet`
- Definition 3.1 and Remark 3.1 (`main.tex` lines 120–129): `IsAlphaAdmissibleWrt`,
  `isAlphaAdmissibleWrt_id_iff`
- Example 3.2 (`main.tex` lines 133–151): `not_mapsTo_inv_Ici_one`, `not_mapsTo_exp_neg_Ici_one`,
  `example32Alpha`, `example32F`, `example32G`, `not_isAlphaAdmissible_example32F`,
  `isAlphaAdmissibleWrt_example32F_example32G`
- Example 3.3 (`main.tex` lines 154–165): `example33Alpha`, `example33F`, `example33G`,
  `isAlphaAdmissibleWrt_example33F_example33G`
- Example 3.4 (`main.tex` lines 167–178): `not_mapsTo_log_one_add_div_three_Ici_one`,
  `example34Alpha`, `example34F`, `example34G`, `isAlphaAdmissibleWrt_example34F_example34G`
- Definition 3.5 (`main.tex` lines 182–188): `pairM`, `IsGeneralizedAlphaPsiContractivePair`,
  `IsGeneralizedAlphaPsiContractivePairMap`
- Theorem 3.1 (`\label{main}`, `main.tex` lines 191–290):
  `exists_coincidencePt_of_generalizedAlphaPsiContractivePair`
- Theorem 3.2 (`\label{main2}`, `main.tex` lines 294–347):
  `eq_on_coincidenceSet_of_generalizedAlphaPsiContractivePair`,
  `existsUnique_commonFixedPt_of_coincidencePt`,
  `existsUnique_commonFixedPt_of_generalizedAlphaPsiContractivePair`
- Example 3.6 (`main.tex` lines 352–389): `example36F`, `example36G`, `example36Alpha`,
  `example36Psi`, `not_continuous_example36F`, `not_commute_example36F_example36G`,
  `isGeneralizedAlphaPsiContractivePair_example36`, `isAlphaAdmissibleWrt_example36`,
  `coincidenceSet_example36_eq_singleton_zero`, `existsUnique_commonFixedPt_example36`,
  `commonFixedPt_example36_iff`

## Formalization Notes

In `arXiv:1306.3498v1`, two illustrative examples in Section 3 state $X = [1, \infty)$ as the
carrier domain while defining $f, g : X \to X$ by real formulas whose ranges leave $[1, \infty)$:

1. **Example 3.2 (`main.tex` lines 133–151)**: On $X = [1, \infty)$, $f(x) = 1 / x$ gives
   $f(2) = 1 / 2 \notin [1, \infty)$ (`not_mapsTo_inv_Ici_one`) and $g(x) = e^{-x}$ gives
   $g(1) = e^{-1} \notin [1, \infty)$ (`not_mapsTo_exp_neg_Ici_one`). Extending the carrier to its
   natural domain $X = (0, \infty)$ (`Set.Ioi (0 : ℝ)`) makes $f$ and $g$ genuine self-mappings
   while preserving the exact formulas and both stated conclusions
   (`not_isAlphaAdmissible_example32F` and `isAlphaAdmissibleWrt_example32F_example32G`).
2. **Example 3.4 (`main.tex` lines 167–178)**: On $X = [1, \infty)$,
   $f(x) = \ln(1 + x / 3)$ gives $f(1) = \ln(4 / 3) < 1$, so $f(1) \notin [1, \infty)$
   (`not_mapsTo_log_one_add_div_three_Ici_one`). Extending the carrier to $X = [0, \infty)$
   (`Set.Ici (0 : ℝ)`) makes both $f(x) = \ln(1 + x / 3)$ and $g(x) = \sqrt{x}$ genuine
   self-mappings and preserves the exact formula for $\alpha$ (which specifically tests
   $x, y \in [0, 1]$) together with $\alpha$-admissibility of $f$ with respect to $g$
   (`isAlphaAdmissibleWrt_example34F_example34G`).
-/

@[expose] public section

namespace Papers.arxiv_1306_3498

section Preliminaries

open Set Filter Function

/-- Equivalence between `IsCComparisonFunction` and nondecreasing self-mappings of $[0, \infty)$
whose positive-index iterate series $\sum_{n=1}^\infty \psi^{[n]}(t)$ converges for every
$t > 0$. -/
theorem isCComparisonFunction_iff_summable_succ_pos {ψ : ℝ → ℝ} :
    IsCComparisonFunction ψ ↔
      MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
        ∀ t > 0, Summable (fun n : ℕ ↦ (ψ^[n + 1]) t) := by
  rw [isCComparisonFunction_iff]
  refine ⟨fun ⟨hmaps, hmono, hsum⟩ ↦ ⟨hmaps, hmono, fun t ht ↦
    (summable_nat_add_iff 1).mpr (hsum t (le_of_lt ht))⟩,
    fun ⟨hmaps, hmono, hsum⟩ ↦ ⟨hmaps, hmono, ?_⟩⟩
  have hsum0 : ∀ t > 0, Summable (fun k : ℕ ↦ (ψ^[k]) t) := fun t ht ↦
    (summable_nat_add_iff 1).mp (hsum t ht)
  have hcomp : IsComparisonFunction ψ :=
    isComparisonFunction_iff.mpr ⟨hmaps, hmono, fun t ht ↦ (hsum0 t ht).tendsto_atTop_zero⟩
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hz : (fun k : ℕ ↦ (ψ^[k]) 0) = fun _ ↦ 0 :=
      funext fun k ↦ hcomp.iterate_zero k
    exact hz ▸ summable_zero
  · exact hsum0 t hpos

/-- Helper: if consecutive distances of a sequence $(u_n)$ satisfy
$d(u_{n+1}, u_{n+2}) \le \psi(d(u_n, u_{n+1}))$ for a $(c)$-comparison function $\psi$, then
$(u_n)$ is a Cauchy sequence. -/
private lemma cauchySeq_of_dist_succ_le_psi {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ}
    (hψ : IsCComparisonFunction ψ) {u : ℕ → X}
    (hstep : ∀ n, dist (u (n + 1)) (u (n + 2)) ≤ ψ (dist (u n) (u (n + 1)))) :
    CauchySeq u := by
  have hcomp := hψ.isComparisonFunction
  have hiter : ∀ n, dist (u n) (u (n + 1)) ≤ (ψ^[n]) (dist (u 0) (u 1)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep k).trans (hψ.monotoneOn dist_nonneg (hcomp.iterate_nonneg k dist_nonneg) ih)
  exact cauchySeq_of_dist_le_of_summable _ hiter (hψ.summable_iterate dist_nonneg)

/-- A self-mapping $T : X \to X$ on a pseudometric space is *$\alpha$-$\psi$-contractive* with
respect to $\alpha : X \to X \to \mathbb{R}$ and $\psi : \mathbb{R} \to \mathbb{R}$ if $\alpha$ is
nonnegative, $\psi$ is a $(c)$-comparison function, and
$\alpha(x, y) \, d(Tx, Ty) \le \psi(d(x, y))$ for all $x, y \in X$. -/
def IsAlphaPsiContractive {X : Type*} [PseudoMetricSpace X]
    (α : X → X → ℝ) (ψ : ℝ → ℝ) (T : X → X) : Prop :=
  (∀ x y, 0 ≤ α x y) ∧ IsCComparisonFunction ψ ∧
    ∀ x y, α x y * dist (T x) (T y) ≤ ψ (dist x y)

lemma isAlphaPsiContractive_def {X : Type*} [PseudoMetricSpace X]
    (α : X → X → ℝ) (ψ : ℝ → ℝ) (T : X → X) :
    IsAlphaPsiContractive α ψ T =
      ((∀ x y, 0 ≤ α x y) ∧ IsCComparisonFunction ψ ∧
        ∀ x y, α x y * dist (T x) (T y) ≤ ψ (dist x y)) :=
  rfl

@[simp, grind =]
lemma isAlphaPsiContractive_iff {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X} :
    IsAlphaPsiContractive α ψ T ↔
      (∀ x y, 0 ≤ α x y) ∧ IsCComparisonFunction ψ ∧
        ∀ x y, α x y * dist (T x) (T y) ≤ ψ (dist x y) :=
  Iff.rfl

lemma IsAlphaPsiContractive.alpha_nonneg {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X} (h : IsAlphaPsiContractive α ψ T) (x y : X) :
    0 ≤ α x y :=
  h.1 x y

lemma IsAlphaPsiContractive.isCComparisonFunction {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X} (h : IsAlphaPsiContractive α ψ T) :
    IsCComparisonFunction ψ :=
  h.2.1

lemma IsAlphaPsiContractive.mul_dist_le {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X} (h : IsAlphaPsiContractive α ψ T) (x y : X) :
    α x y * dist (T x) (T y) ≤ ψ (dist x y) :=
  h.2.2 x y

/-- Existential form of an $\alpha$-$\psi$-contractive self-mapping on a pseudometric space. -/
def IsAlphaPsiContractiveMap {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ α ψ, IsAlphaPsiContractive α ψ T

lemma isAlphaPsiContractiveMap_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsAlphaPsiContractiveMap T = ∃ α ψ, IsAlphaPsiContractive α ψ T :=
  rfl

@[simp, grind =]
lemma isAlphaPsiContractiveMap_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsAlphaPsiContractiveMap T ↔ ∃ α ψ, IsAlphaPsiContractive α ψ T :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ is *$\alpha$-admissible* if $1 \le \alpha(x, y)$ implies
$1 \le \alpha(Tx, Ty)$ for all $x, y \in X$. -/
def IsAlphaAdmissible {X : Type*} (α : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y)

lemma isAlphaAdmissible_def {X : Type*} (α : X → X → ℝ) (T : X → X) :
    IsAlphaAdmissible α T = ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y) :=
  rfl

@[simp, grind =]
lemma isAlphaAdmissible_iff {X : Type*} {α : X → X → ℝ} {T : X → X} :
    IsAlphaAdmissible α T ↔ ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y) :=
  Iff.rfl

private lemma cauchySeq_iterate_of_alphaPsiContractive {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X}
    (hcontr : IsAlphaPsiContractive α ψ T) (hadm : IsAlphaAdmissible α T)
    {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀)) :
    (∀ n, 1 ≤ α (T^[n] x₀) (T^[n + 1] x₀)) ∧ CauchySeq (fun n ↦ T^[n] x₀) := by
  have hα_seq : ∀ n, 1 ≤ α (T^[n] x₀) (T^[n + 1] x₀) := fun n ↦ by
    induction n with
    | zero => simpa using hx₀
    | succ k ih =>
      simp only [Function.iterate_succ_apply'] at ih ⊢
      exact hadm _ _ ih
  refine ⟨hα_seq, cauchySeq_of_dist_succ_le_psi hcontr.isCComparisonFunction fun n ↦ ?_⟩
  calc dist (T^[n + 1] x₀) (T^[n + 2] x₀)
      = 1 * dist (T (T^[n] x₀)) (T (T^[n + 1] x₀)) := by
        simp [Function.iterate_succ_apply']
    _ ≤ α (T^[n] x₀) (T^[n + 1] x₀) * dist (T (T^[n] x₀)) (T (T^[n + 1] x₀)) :=
        mul_le_mul_of_nonneg_right (hα_seq n) dist_nonneg
    _ ≤ ψ (dist (T^[n] x₀) (T^[n + 1] x₀)) := hcontr.mul_dist_le _ _

/-- Samet–Vetro–Vetro fixed-point theorem under continuity: on a complete metric space, every
continuous $\alpha$-admissible $\alpha$-$\psi$-contractive self-mapping admitting $x_0 \in X$ with
$1 \le \alpha(x_0, Tx_0)$ has a fixed point. -/
theorem exists_fixedPt_of_alphaPsiContractive_continuous {X : Type*}
    [MetricSpace X] [CompleteSpace X] {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X}
    (hcontr : IsAlphaPsiContractive α ψ T) (hadm : IsAlphaAdmissible α T)
    (hx₀ : ∃ x₀ : X, 1 ≤ α x₀ (T x₀)) (hcont : Continuous T) :
    ∃ x : X, IsFixedPt T x := by
  obtain ⟨x₀, hx₀⟩ := hx₀
  obtain ⟨_, hcauchy⟩ := cauchySeq_iterate_of_alphaPsiContractive hcontr hadm hx₀
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨x, isFixedPt_of_tendsto_iterate hx hcont.continuousAt⟩

/-- Samet–Vetro–Vetro fixed-point theorem under sequential $\alpha$-regularity: on a complete
metric space, every $\alpha$-admissible $\alpha$-$\psi$-contractive self-mapping admitting
$x_0 \in X$ with $1 \le \alpha(x_0, Tx_0)$ and preserving $\alpha \ge 1$ along limits of
$\alpha$-chained sequences has a fixed point. -/
theorem exists_fixedPt_of_alphaPsiContractive_seq {X : Type*}
    [MetricSpace X] [CompleteSpace X] {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X}
    (hcontr : IsAlphaPsiContractive α ψ T) (hadm : IsAlphaAdmissible α T)
    (hx₀ : ∃ x₀ : X, 1 ≤ α x₀ (T x₀))
    (hseq : ∀ (u : ℕ → X) (x : X), (∀ n, 1 ≤ α (u n) (u (n + 1))) →
      Tendsto u atTop (nhds x) → ∀ n, 1 ≤ α (u n) x) :
    ∃ x : X, IsFixedPt T x := by
  obtain ⟨x₀, hx₀⟩ := hx₀
  obtain ⟨hα_seq, hcauchy⟩ := cauchySeq_iterate_of_alphaPsiContractive hcontr hadm hx₀
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hα_lim : ∀ n, 1 ≤ α (T^[n] x₀) x := hseq _ x hα_seq hx
  have hcomp := hcontr.isCComparisonFunction.isComparisonFunction
  have hTx : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (nhds (T x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hx)
    calc dist (T^[n + 1] x₀) (T x)
        = 1 * dist (T (T^[n] x₀)) (T x) := by simp [Function.iterate_succ_apply']
      _ ≤ α (T^[n] x₀) x * dist (T (T^[n] x₀)) (T x) :=
          mul_le_mul_of_nonneg_right (hα_lim n) dist_nonneg
      _ ≤ ψ (dist (T^[n] x₀) x) := hcontr.mul_dist_le _ _
      _ ≤ dist (T^[n] x₀) x := hcomp.apply_le_self dist_nonneg
  exact ⟨x, tendsto_nhds_unique hTx ((tendsto_add_atTop_iff_nat 1).mpr hx)⟩

/-- Upper-bound condition `(C)` on $\alpha : X \to X \to \mathbb{R}$: for every pair $x, y \in X$,
there exists $z \in X$ such that $1 \le \alpha(x, z)$ and $1 \le \alpha(y, z)$. -/
def HasAlphaUpperBound {X : Type*} (α : X → X → ℝ) : Prop :=
  ∀ x y : X, ∃ z : X, 1 ≤ α x z ∧ 1 ≤ α y z

lemma hasAlphaUpperBound_def {X : Type*} (α : X → X → ℝ) :
    HasAlphaUpperBound α = ∀ x y : X, ∃ z : X, 1 ≤ α x z ∧ 1 ≤ α y z :=
  rfl

@[simp, grind =]
lemma hasAlphaUpperBound_iff {X : Type*} {α : X → X → ℝ} :
    HasAlphaUpperBound α ↔ ∀ x y : X, ∃ z : X, 1 ≤ α x z ∧ 1 ≤ α y z :=
  Iff.rfl

private lemma tendsto_iterate_fixedPt_of_one_le_alpha {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X}
    (hcontr : IsAlphaPsiContractive α ψ T) (hadm : IsAlphaAdmissible α T)
    {x z : X} (hx : IsFixedPt T x) (hxz : 1 ≤ α x z) :
    Tendsto (fun n ↦ T^[n] z) atTop (nhds x) := by
  have hcomp := hcontr.isCComparisonFunction.isComparisonFunction
  have hα_iter : ∀ n, 1 ≤ α x (T^[n] z) := fun n ↦ by
    induction n with
    | zero => simpa using hxz
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hx.eq]
      exact hadm x (T^[k] z) ih
  have hdist_iter : ∀ n, dist x (T^[n] z) ≤ (ψ^[n]) (dist x z) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hstep : dist x (T (T^[k] z)) ≤ ψ (dist x (T^[k] z)) := by
        calc dist x (T (T^[k] z))
            = 1 * dist (T x) (T (T^[k] z)) := by rw [hx.eq, one_mul]
          _ ≤ α x (T^[k] z) * dist (T x) (T (T^[k] z)) :=
              mul_le_mul_of_nonneg_right (hα_iter k) dist_nonneg
          _ ≤ ψ (dist x (T^[k] z)) := hcontr.mul_dist_le _ _
      exact hstep.trans
        (hcontr.isCComparisonFunction.monotoneOn dist_nonneg (hcomp.iterate_nonneg k dist_nonneg)
          ih)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (hcomp.tendsto_iterate_of_nonneg (dist_nonneg : 0 ≤ dist x z))
  simpa [dist_comm] using hdist_iter n

/-- Any $\alpha$-admissible $\alpha$-$\psi$-contractive self-mapping on a metric space satisfying
`HasAlphaUpperBound α` has at most one fixed point. -/
theorem eq_of_isFixedPt_of_hasAlphaUpperBound {X : Type*} [MetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X}
    (hcontr : IsAlphaPsiContractive α ψ T) (hadm : IsAlphaAdmissible α T)
    (hupper : HasAlphaUpperBound α) {x y : X} (hx : IsFixedPt T x) (hy : IsFixedPt T y) :
    x = y := by
  obtain ⟨z, hxz, hyz⟩ := hupper x y
  exact tendsto_nhds_unique
    (tendsto_iterate_fixedPt_of_one_le_alpha hcontr hadm hx hxz)
    (tendsto_iterate_fixedPt_of_one_le_alpha hcontr hadm hy hyz)

/-- Unique fixed-point theorem for continuous $\alpha$-admissible $\alpha$-$\psi$-contractive
mappings under `HasAlphaUpperBound`. -/
theorem existsUnique_fixedPt_of_alphaPsiContractive_continuous {X : Type*}
    [MetricSpace X] [CompleteSpace X] {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X}
    (hcontr : IsAlphaPsiContractive α ψ T) (hadm : IsAlphaAdmissible α T)
    (hx₀ : ∃ x₀ : X, 1 ≤ α x₀ (T x₀)) (hcont : Continuous T)
    (hupper : HasAlphaUpperBound α) :
    ∃! x : X, IsFixedPt T x := by
  obtain ⟨x, hx⟩ := exists_fixedPt_of_alphaPsiContractive_continuous hcontr hadm hx₀ hcont
  exact ⟨x, hx, fun y hy ↦ eq_of_isFixedPt_of_hasAlphaUpperBound hcontr hadm hupper hy hx⟩

/-- Unique fixed-point theorem for sequentially regular $\alpha$-admissible
$\alpha$-$\psi$-contractive mappings under `HasAlphaUpperBound`. -/
theorem existsUnique_fixedPt_of_alphaPsiContractive_seq {X : Type*}
    [MetricSpace X] [CompleteSpace X] {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X}
    (hcontr : IsAlphaPsiContractive α ψ T) (hadm : IsAlphaAdmissible α T)
    (hx₀ : ∃ x₀ : X, 1 ≤ α x₀ (T x₀))
    (hseq : ∀ (u : ℕ → X) (x : X), (∀ n, 1 ≤ α (u n) (u (n + 1))) →
      Tendsto u atTop (nhds x) → ∀ n, 1 ≤ α (u n) x)
    (hupper : HasAlphaUpperBound α) :
    ∃! x : X, IsFixedPt T x := by
  obtain ⟨x, hx⟩ := exists_fixedPt_of_alphaPsiContractive_seq hcontr hadm hx₀ hseq
  exact ⟨x, hx, fun y hy ↦ eq_of_isFixedPt_of_hasAlphaUpperBound hcontr hadm hupper hy hx⟩

/-- Karapinar–Samet generalized distance functional
$M(x, y) = \max\{d(x, y), \frac{d(x, Tx) + d(y, Ty)}{2}, \frac{d(x, Ty) + d(y, Tx)}{2}\}$. -/
noncomputable def karapinarSametM {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) : ℝ :=
  max (dist x y)
    (max ((dist x (T x) + dist y (T y)) / 2)
      ((dist x (T y) + dist y (T x)) / 2))

lemma karapinarSametM_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    karapinarSametM T = fun x y ↦
      max (dist x y)
        (max ((dist x (T x) + dist y (T y)) / 2)
          ((dist x (T y) + dist y (T x)) / 2)) :=
  rfl

@[simp, grind =]
lemma karapinarSametM_apply {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    karapinarSametM T x y =
      max (dist x y)
        (max ((dist x (T x) + dist y (T y)) / 2)
          ((dist x (T y) + dist y (T x)) / 2)) :=
  rfl

lemma dist_le_karapinarSametM {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    dist x y ≤ karapinarSametM T x y :=
  le_max_left _ _

lemma half_add_dist_self_le_karapinarSametM {X : Type*} [PseudoMetricSpace X]
    (T : X → X) (x y : X) :
    (dist x (T x) + dist y (T y)) / 2 ≤ karapinarSametM T x y :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma half_add_dist_cross_le_karapinarSametM {X : Type*} [PseudoMetricSpace X]
    (T : X → X) (x y : X) :
    (dist x (T y) + dist y (T x)) / 2 ≤ karapinarSametM T x y :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma karapinarSametM_nonneg {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    0 ≤ karapinarSametM T x y :=
  dist_nonneg.trans (dist_le_karapinarSametM T x y)

lemma karapinarSametM_symm {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    karapinarSametM T x y = karapinarSametM T y x := by
  simp only [karapinarSametM_apply, dist_comm x y, add_comm (dist x (T x)),
    add_comm (dist x (T y))]

/-- A self-mapping $T : X \to X$ is *generalized $\alpha$-$\psi$-contractive* (in the sense of
Karapinar–Samet) if $\alpha$ is nonnegative, $\psi$ is a $(c)$-comparison function, and
$\alpha(x, y) \, d(Tx, Ty) \le \psi(M(x, y))$ for all $x, y \in X$. -/
def IsGeneralizedAlphaPsiContractive {X : Type*} [PseudoMetricSpace X]
    (α : X → X → ℝ) (ψ : ℝ → ℝ) (T : X → X) : Prop :=
  (∀ x y, 0 ≤ α x y) ∧ IsCComparisonFunction ψ ∧
    ∀ x y, α x y * dist (T x) (T y) ≤ ψ (karapinarSametM T x y)

lemma isGeneralizedAlphaPsiContractive_def {X : Type*} [PseudoMetricSpace X]
    (α : X → X → ℝ) (ψ : ℝ → ℝ) (T : X → X) :
    IsGeneralizedAlphaPsiContractive α ψ T =
      ((∀ x y, 0 ≤ α x y) ∧ IsCComparisonFunction ψ ∧
        ∀ x y, α x y * dist (T x) (T y) ≤ ψ (karapinarSametM T x y)) :=
  rfl

@[simp, grind =]
lemma isGeneralizedAlphaPsiContractive_iff {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X} :
    IsGeneralizedAlphaPsiContractive α ψ T ↔
      (∀ x y, 0 ≤ α x y) ∧ IsCComparisonFunction ψ ∧
        ∀ x y, α x y * dist (T x) (T y) ≤ ψ (karapinarSametM T x y) :=
  Iff.rfl

/-- Existential form of a Karapinar–Samet generalized $\alpha$-$\psi$-contractive self-mapping. -/
def IsGeneralizedAlphaPsiContractiveMap {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ α ψ, IsGeneralizedAlphaPsiContractive α ψ T

lemma isGeneralizedAlphaPsiContractiveMap_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsGeneralizedAlphaPsiContractiveMap T = ∃ α ψ, IsGeneralizedAlphaPsiContractive α ψ T :=
  rfl

@[simp, grind =]
lemma isGeneralizedAlphaPsiContractiveMap_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGeneralizedAlphaPsiContractiveMap T ↔ ∃ α ψ, IsGeneralizedAlphaPsiContractive α ψ T :=
  Iff.rfl

/-- Every Samet–Vetro–Vetro $\alpha$-$\psi$-contractive self-mapping is Karapinar–Samet generalized
$\alpha$-$\psi$-contractive. -/
theorem IsAlphaPsiContractive.isGeneralizedAlphaPsiContractive {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X} (h : IsAlphaPsiContractive α ψ T) :
    IsGeneralizedAlphaPsiContractive α ψ T :=
  ⟨h.1, h.2.1, fun x y ↦ (h.2.2 x y).trans
    (h.2.1.monotoneOn dist_nonneg (karapinarSametM_nonneg T x y) (dist_le_karapinarSametM T x y))⟩

/-- A point $x \in X$ is a *coincidence point* of a family $T : \mathrm{Fin}\,N \to X \to X$ of
self-mappings if there exists $w \in X$ such that $T_i(x) = w$ for every $i \in \mathrm{Fin}\,N$. -/
def IsCoincidencePtFamily {X : Type*} {N : ℕ} (T : Fin N → X → X) (x : X) : Prop :=
  ∃ w : X, ∀ i : Fin N, T i x = w

lemma isCoincidencePtFamily_def {X : Type*} {N : ℕ} (T : Fin N → X → X) (x : X) :
    IsCoincidencePtFamily T x = ∃ w : X, ∀ i : Fin N, T i x = w :=
  rfl

@[simp, grind =]
lemma isCoincidencePtFamily_iff {X : Type*} {N : ℕ} {T : Fin N → X → X} {x : X} :
    IsCoincidencePtFamily T x ↔ ∃ w : X, ∀ i : Fin N, T i x = w :=
  Iff.rfl

/-- A point $w \in X$ is a *point of coincidence* of a family $T : \mathrm{Fin}\,N \to X \to X$ if
there exists $x \in X$ such that $T_i(x) = w$ for every $i \in \mathrm{Fin}\,N$. -/
def IsPointOfCoincidenceFamily {X : Type*} {N : ℕ} (T : Fin N → X → X) (w : X) : Prop :=
  ∃ x : X, ∀ i : Fin N, T i x = w

lemma isPointOfCoincidenceFamily_def {X : Type*} {N : ℕ} (T : Fin N → X → X) (w : X) :
    IsPointOfCoincidenceFamily T w = ∃ x : X, ∀ i : Fin N, T i x = w :=
  rfl

@[simp, grind =]
lemma isPointOfCoincidenceFamily_iff {X : Type*} {N : ℕ} {T : Fin N → X → X} {w : X} :
    IsPointOfCoincidenceFamily T w ↔ ∃ x : X, ∀ i : Fin N, T i x = w :=
  Iff.rfl

/-- A point $x \in X$ is a *common fixed point* of a family $T : \mathrm{Fin}\,N \to X \to X$ if
$T_i(x) = x$ for every $i \in \mathrm{Fin}\,N$. -/
def IsCommonFixedPtFamily {X : Type*} {N : ℕ} (T : Fin N → X → X) (x : X) : Prop :=
  ∀ i : Fin N, T i x = x

lemma isCommonFixedPtFamily_def {X : Type*} {N : ℕ} (T : Fin N → X → X) (x : X) :
    IsCommonFixedPtFamily T x = ∀ i : Fin N, T i x = x :=
  rfl

@[simp, grind =]
lemma isCommonFixedPtFamily_iff {X : Type*} {N : ℕ} {T : Fin N → X → X} {x : X} :
    IsCommonFixedPtFamily T x ↔ ∀ i : Fin N, T i x = x :=
  Iff.rfl

/-- Every common fixed point of a family $T : \mathrm{Fin}\,N \to X \to X$ (in particular for
$N \ge 2$) is both a coincidence point and a point of coincidence of $T$. -/
theorem IsCommonFixedPtFamily.isCoincidencePtFamily {X : Type*} {N : ℕ} {T : Fin N → X → X}
    {x : X} (h : IsCommonFixedPtFamily T x) :
    IsCoincidencePtFamily T x ∧ IsPointOfCoincidenceFamily T x :=
  ⟨⟨x, h⟩, ⟨x, h⟩⟩

/-- The set $C(g, f) = \{z \in X \mid g(z) = f(z)\}$ of coincidence points of self-mappings
$g, f : X \to X$. -/
def coincidenceSet {X : Type*} (g f : X → X) : Set X :=
  {z : X | g z = f z}

lemma coincidenceSet_def {X : Type*} (g f : X → X) :
    coincidenceSet g f = {z : X | g z = f z} :=
  rfl

@[simp, grind =]
lemma mem_coincidenceSet_iff {X : Type*} {g f : X → X} {z : X} :
    z ∈ coincidenceSet g f ↔ g z = f z :=
  Iff.rfl

lemma coincidenceSet_comm {X : Type*} (g f : X → X) :
    coincidenceSet g f = coincidenceSet f g := by
  ext z
  simp [eq_comm]

/-- For a two-mapping family $T : \mathrm{Fin}\,2 \to X \to X$, `IsCoincidencePtFamily T x`
coincides with membership in `coincidenceSet (T 0) (T 1)`. -/
theorem isCoincidencePtFamily_two_iff {X : Type*} {T : Fin 2 → X → X} {x : X} :
    IsCoincidencePtFamily T x ↔ x ∈ coincidenceSet (T 0) (T 1) := by
  rw [isCoincidencePtFamily_iff, mem_coincidenceSet_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ (hw 0).trans (hw 1).symm,
    fun h ↦ ⟨T 0 x, Fin.forall_fin_two.mpr ⟨rfl, h.symm⟩⟩⟩

/-- For a two-mapping family $T : \mathrm{Fin}\,2 \to X \to X$, `IsCommonFixedPtFamily T x`
coincides with $T_0(x) = x \land T_1(x) = x$. -/
theorem isCommonFixedPtFamily_two_iff {X : Type*} {T : Fin 2 → X → X} {x : X} :
    IsCommonFixedPtFamily T x ↔ T 0 x = x ∧ T 1 x = x :=
  Fin.forall_fin_two

end Preliminaries

section AlphaAdmissibleWrt

open Set

/-- A self-mapping $f : X \to X$ is *$\alpha$-admissible with respect to $g : X \to X$* if
$1 \le \alpha(g(x), g(y))$ implies $1 \le \alpha(f(x), f(y))$ for all $x, y \in X$. -/
def IsAlphaAdmissibleWrt {X : Type*} (α : X → X → ℝ) (f g : X → X) : Prop :=
  ∀ x y : X, 1 ≤ α (g x) (g y) → 1 ≤ α (f x) (f y)

lemma isAlphaAdmissibleWrt_def {X : Type*} (α : X → X → ℝ) (f g : X → X) :
    IsAlphaAdmissibleWrt α f g = ∀ x y : X, 1 ≤ α (g x) (g y) → 1 ≤ α (f x) (f y) :=
  rfl

@[simp, grind =]
lemma isAlphaAdmissibleWrt_iff {X : Type*} {α : X → X → ℝ} {f g : X → X} :
    IsAlphaAdmissibleWrt α f g ↔ ∀ x y : X, 1 ≤ α (g x) (g y) → 1 ≤ α (f x) (f y) :=
  Iff.rfl

/-- Being $\alpha$-admissible with respect to the identity mapping is equivalent to ordinary
$\alpha$-admissibility. -/
theorem isAlphaAdmissibleWrt_id_iff {X : Type*} {α : X → X → ℝ} {f : X → X} :
    IsAlphaAdmissibleWrt α f id ↔ IsAlphaAdmissible α f :=
  Iff.rfl

/-- The reciprocal formula $x \mapsto 1 / x$ does not map $[1, \infty)$ into $[1, \infty)$ (for
instance at $x = 2$, where $1 / 2 < 1$). -/
theorem not_mapsTo_inv_Ici_one : ¬ MapsTo (fun x : ℝ ↦ 1 / x) (Ici 1) (Ici 1) := by
  intro h
  have h2 : (1 : ℝ) ≤ 1 / 2 := h (by norm_num : (2 : ℝ) ∈ Ici 1)
  norm_num at h2

/-- The decaying exponential formula $x \mapsto e^{-x}$ does not map $[1, \infty)$ into
$[1, \infty)$ (for instance at $x = 1$, where $e^{-1} < 1$). -/
theorem not_mapsTo_exp_neg_Ici_one : ¬ MapsTo (fun x : ℝ ↦ Real.exp (-x)) (Ici 1) (Ici 1) := by
  intro h
  have h1 : (1 : ℝ) ≤ Real.exp (-1) := h (le_rfl : (1 : ℝ) ∈ Ici 1)
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Weight function $\alpha : (0, \infty) \times (0, \infty) \to [0, \infty)$ taking value $2$ when
$x > y$ and $1 / 3$ otherwise. -/
noncomputable def example32Alpha (x y : Ioi (0 : ℝ)) : ℝ :=
  if (y : ℝ) < (x : ℝ) then 2 else 1 / 3

lemma example32Alpha_def :
    example32Alpha = fun x y : Ioi (0 : ℝ) ↦ if (y : ℝ) < (x : ℝ) then 2 else 1 / 3 :=
  rfl

@[simp, grind =]
lemma example32Alpha_apply (x y : Ioi (0 : ℝ)) :
    example32Alpha x y = if (y : ℝ) < (x : ℝ) then 2 else 1 / 3 :=
  rfl

lemma example32Alpha_nonneg (x y : Ioi (0 : ℝ)) : 0 ≤ example32Alpha x y := by
  rw [example32Alpha_apply]
  split_ifs <;> norm_num

/-- Reciprocal self-mapping $f(x) = 1 / x$ on $(0, \infty)$. -/
noncomputable def example32F (x : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
  ⟨1 / (x : ℝ), mem_Ioi.mpr (one_div_pos.mpr x.2)⟩

lemma example32F_def :
    example32F = fun x : Ioi (0 : ℝ) ↦ ⟨1 / (x : ℝ), mem_Ioi.mpr (one_div_pos.mpr x.2)⟩ :=
  rfl

@[simp, grind =]
lemma coe_example32F (x : Ioi (0 : ℝ)) : (example32F x : ℝ) = 1 / (x : ℝ) :=
  rfl

/-- Decaying exponential self-mapping $g(x) = e^{-x}$ on $(0, \infty)$. -/
noncomputable def example32G (x : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
  ⟨Real.exp (-(x : ℝ)), mem_Ioi.mpr (Real.exp_pos _)⟩

lemma example32G_def :
    example32G = fun x : Ioi (0 : ℝ) ↦ ⟨Real.exp (-(x : ℝ)), mem_Ioi.mpr (Real.exp_pos _)⟩ :=
  rfl

@[simp, grind =]
lemma coe_example32G (x : Ioi (0 : ℝ)) : (example32G x : ℝ) = Real.exp (-(x : ℝ)) :=
  rfl

/-- On $(0, \infty)$, $f(x) = 1 / x$ is not $\alpha$-admissible for `example32Alpha`. -/
theorem not_isAlphaAdmissible_example32F : ¬ IsAlphaAdmissible example32Alpha example32F := by
  intro hadm
  have h := hadm ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ (by norm_num [example32Alpha_apply])
  norm_num [example32Alpha_apply] at h

/-- On $(0, \infty)$, $f(x) = 1 / x$ is $\alpha$-admissible with respect to $g(x) = e^{-x}$ for
`example32Alpha`. -/
theorem isAlphaAdmissibleWrt_example32F_example32G :
    IsAlphaAdmissibleWrt example32Alpha example32F example32G := by
  intro x y hxy
  rw [example32Alpha_apply] at hxy
  rw [example32Alpha_apply]
  split_ifs at hxy with hlt
  · rw [coe_example32G, coe_example32G] at hlt
    have hxy_lt : (x : ℝ) < (y : ℝ) := by linarith [Real.exp_lt_exp.mp hlt]
    have hinv : 1 / (y : ℝ) < 1 / (x : ℝ) :=
      one_div_lt_one_div_of_lt (mem_Ioi.mp x.2) hxy_lt
    split_ifs with hgoal
    · norm_num
    · rw [coe_example32F, coe_example32F] at hgoal
      exact absurd hinv hgoal
  · norm_num at hxy

/-- Weight function $\alpha : [0, \infty) \times [0, \infty) \to [0, \infty)$ taking value $1$ when
$x \ge y$ and $0$ when $x < y$. -/
noncomputable def example33Alpha (x y : Ici (0 : ℝ)) : ℝ :=
  if (y : ℝ) ≤ (x : ℝ) then 1 else 0

lemma example33Alpha_def :
    example33Alpha = fun x y : Ici (0 : ℝ) ↦ if (y : ℝ) ≤ (x : ℝ) then 1 else 0 :=
  rfl

@[simp, grind =]
lemma example33Alpha_apply (x y : Ici (0 : ℝ)) :
    example33Alpha x y = if (y : ℝ) ≤ (x : ℝ) then 1 else 0 :=
  rfl

lemma example33Alpha_nonneg (x y : Ici (0 : ℝ)) : 0 ≤ example33Alpha x y := by
  rw [example33Alpha_apply]
  split_ifs <;> norm_num

/-- Exponential self-mapping $f(x) = e^x$ on $[0, \infty)$. -/
noncomputable def example33F (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨Real.exp (x : ℝ), mem_Ici.mpr (Real.exp_nonneg _)⟩

lemma example33F_def :
    example33F = fun x : Ici (0 : ℝ) ↦ ⟨Real.exp (x : ℝ), mem_Ici.mpr (Real.exp_nonneg _)⟩ :=
  rfl

@[simp, grind =]
lemma coe_example33F (x : Ici (0 : ℝ)) : (example33F x : ℝ) = Real.exp (x : ℝ) :=
  rfl

/-- Squaring self-mapping $g(x) = x^2$ on $[0, \infty)$. -/
def example33G (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨(x : ℝ) ^ 2, mem_Ici.mpr (sq_nonneg _)⟩

lemma example33G_def :
    example33G = fun x : Ici (0 : ℝ) ↦ ⟨(x : ℝ) ^ 2, mem_Ici.mpr (sq_nonneg _)⟩ :=
  rfl

@[simp, grind =]
lemma coe_example33G (x : Ici (0 : ℝ)) : (example33G x : ℝ) = (x : ℝ) ^ 2 :=
  rfl

/-- On $[0, \infty)$, $f(x) = e^x$ is $\alpha$-admissible with respect to $g(x) = x^2$ for
`example33Alpha`. -/
theorem isAlphaAdmissibleWrt_example33F_example33G :
    IsAlphaAdmissibleWrt example33Alpha example33F example33G := by
  intro x y hxy
  rw [example33Alpha_apply] at hxy
  rw [example33Alpha_apply]
  split_ifs at hxy with hsq
  · rw [coe_example33G, coe_example33G] at hsq
    have hyx : (y : ℝ) ≤ (x : ℝ) := by
      by_contra hlt
      have hxy_lt : (x : ℝ) < (y : ℝ) := not_le.mp hlt
      have hpos : 0 < ((y : ℝ) - (x : ℝ)) * ((y : ℝ) + (x : ℝ)) :=
        mul_pos (sub_pos.mpr hxy_lt) (by linarith [mem_Ici.mp x.2])
      linarith
    have hexp : Real.exp (y : ℝ) ≤ Real.exp (x : ℝ) := Real.exp_le_exp.mpr hyx
    split_ifs with hgoal
    · norm_num
    · rw [coe_example33F, coe_example33F] at hgoal
      exact absurd hexp hgoal
  · norm_num at hxy

/-- The logarithmic formula $x \mapsto \ln(1 + x / 3)$ does not map $[1, \infty)$ into
$[1, \infty)$ (at $x = 1$, $\ln(4 / 3) < 1$ because $4 / 3 < 2 < e$). -/
theorem not_mapsTo_log_one_add_div_three_Ici_one :
    ¬ MapsTo (fun x : ℝ ↦ Real.log (1 + x / 3)) (Ici 1) (Ici 1) := by
  intro h
  have h1 : (1 : ℝ) ≤ Real.log (1 + 1 / 3) := h (le_rfl : (1 : ℝ) ∈ Ici 1)
  have hexp : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlt : Real.log (1 + 1 / 3) < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
  linarith

/-- Weight function $\alpha : [0, \infty) \times [0, \infty) \to [0, \infty)$ taking value $3$ when
$x, y \in [0, 1]$ and $1 / 2$ otherwise. -/
noncomputable def example34Alpha (x y : Ici (0 : ℝ)) : ℝ :=
  if (x : ℝ) ∈ Icc 0 1 ∧ (y : ℝ) ∈ Icc 0 1 then 3 else 1 / 2

lemma example34Alpha_def :
    example34Alpha = fun x y : Ici (0 : ℝ) ↦
      if (x : ℝ) ∈ Icc 0 1 ∧ (y : ℝ) ∈ Icc 0 1 then 3 else 1 / 2 :=
  rfl

@[simp, grind =]
lemma example34Alpha_apply (x y : Ici (0 : ℝ)) :
    example34Alpha x y = if (x : ℝ) ∈ Icc 0 1 ∧ (y : ℝ) ∈ Icc 0 1 then 3 else 1 / 2 :=
  rfl

lemma example34Alpha_nonneg (x y : Ici (0 : ℝ)) : 0 ≤ example34Alpha x y := by
  rw [example34Alpha_apply]
  split_ifs <;> norm_num

/-- Logarithmic self-mapping $f(x) = \ln(1 + x / 3)$ on $[0, \infty)$. -/
noncomputable def example34F (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨Real.log (1 + (x : ℝ) / 3), mem_Ici.mpr (Real.log_nonneg (by linarith [mem_Ici.mp x.2]))⟩

lemma example34F_def :
    example34F = fun x : Ici (0 : ℝ) ↦
      ⟨Real.log (1 + (x : ℝ) / 3),
        mem_Ici.mpr (Real.log_nonneg (by linarith [mem_Ici.mp x.2]))⟩ :=
  rfl

@[simp, grind =]
lemma coe_example34F (x : Ici (0 : ℝ)) :
    (example34F x : ℝ) = Real.log (1 + (x : ℝ) / 3) :=
  rfl

/-- Square-root self-mapping $g(x) = \sqrt{x}$ on $[0, \infty)$. -/
noncomputable def example34G (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨Real.sqrt (x : ℝ), mem_Ici.mpr (Real.sqrt_nonneg _)⟩

lemma example34G_def :
    example34G = fun x : Ici (0 : ℝ) ↦ ⟨Real.sqrt (x : ℝ), mem_Ici.mpr (Real.sqrt_nonneg _)⟩ :=
  rfl

@[simp, grind =]
lemma coe_example34G (x : Ici (0 : ℝ)) : (example34G x : ℝ) = Real.sqrt (x : ℝ) :=
  rfl

private lemma log_one_add_div_three_mem_Icc_of_sqrt_le_one {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : Real.sqrt t ≤ 1) : Real.log (1 + t / 3) ∈ Icc (0 : ℝ) 1 := by
  have ht_le : t ≤ 1 := by
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg t) ht1
    rwa [Real.mul_self_sqrt ht0, mul_one] at hmul
  have hexp : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨Real.log_nonneg (by linarith), le_of_lt ?_⟩
  exact (Real.log_lt_iff_lt_exp (by linarith)).mpr (by linarith)

/-- On $[0, \infty)$, $f(x) = \ln(1 + x / 3)$ is $\alpha$-admissible with respect to
$g(x) = \sqrt{x}$ for `example34Alpha`. -/
theorem isAlphaAdmissibleWrt_example34F_example34G :
    IsAlphaAdmissibleWrt example34Alpha example34F example34G := by
  intro x y hxy
  rw [example34Alpha_apply] at hxy
  rw [example34Alpha_apply]
  split_ifs at hxy with hmem
  · rw [coe_example34G, coe_example34G] at hmem
    have hfx : (example34F x : ℝ) ∈ Icc (0 : ℝ) 1 := by
      rw [coe_example34F]
      exact log_one_add_div_three_mem_Icc_of_sqrt_le_one (mem_Ici.mp x.2) hmem.1.2
    have hfy : (example34F y : ℝ) ∈ Icc (0 : ℝ) 1 := by
      rw [coe_example34F]
      exact log_one_add_div_three_mem_Icc_of_sqrt_le_one (mem_Ici.mp y.2) hmem.2.2
    split_ifs with hgoal
    · norm_num
    · exact absurd ⟨hfx, hfy⟩ hgoal
  · norm_num at hxy

end AlphaAdmissibleWrt

section MainTheorems

open Set Filter Function

/-- Generalized distance functional for a pair $(f, g)$ of self-mappings on a pseudometric space:
$M(gx, gy) = \max\{d(gx, gy), \frac{d(gx, fx) + d(gy, fy)}{2}, \frac{d(gx, fy) + d(gy, fx)}{2}\}$.
Because the expression depends on $f(x)$ and $f(y)$ as well as $g(x)$ and $g(y)$, `pairM f g`
takes $x, y \in X$ directly. -/
noncomputable def pairM {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) : ℝ :=
  max (dist (g x) (g y))
    (max ((dist (g x) (f x) + dist (g y) (f y)) / 2)
      ((dist (g x) (f y) + dist (g y) (f x)) / 2))

lemma pairM_def {X : Type*} [PseudoMetricSpace X] (f g : X → X) :
    pairM f g = fun x y ↦
      max (dist (g x) (g y))
        (max ((dist (g x) (f x) + dist (g y) (f y)) / 2)
          ((dist (g x) (f y) + dist (g y) (f x)) / 2)) :=
  rfl

@[simp, grind =]
lemma pairM_apply {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) :
    pairM f g x y =
      max (dist (g x) (g y))
        (max ((dist (g x) (f x) + dist (g y) (f y)) / 2)
          ((dist (g x) (f y) + dist (g y) (f x)) / 2)) :=
  rfl

lemma dist_le_pairM {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) :
    dist (g x) (g y) ≤ pairM f g x y :=
  le_max_left _ _

lemma half_add_dist_self_le_pairM {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) :
    (dist (g x) (f x) + dist (g y) (f y)) / 2 ≤ pairM f g x y :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma half_add_dist_cross_le_pairM {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) :
    (dist (g x) (f y) + dist (g y) (f x)) / 2 ≤ pairM f g x y :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma pairM_nonneg {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) :
    0 ≤ pairM f g x y :=
  dist_nonneg.trans (dist_le_pairM f g x y)

lemma pairM_symm {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) :
    pairM f g x y = pairM f g y x := by
  simp only [pairM_apply, dist_comm (g x) (g y), add_comm (dist (g x) (f x)),
    add_comm (dist (g x) (f y))]

/-- When $g = \mathrm{id}$, `pairM f id` coincides with `karapinarSametM f`. -/
theorem pairM_id_eq_karapinarSametM {X : Type*} [PseudoMetricSpace X] (f : X → X) (x y : X) :
    pairM f id x y = karapinarSametM f x y :=
  rfl

/-- Any nonnegative Hardy–Rogers linear combination of $d(gx, gy)$, $d(gx, fx) + d(gy, fy)$, and
$d(gx, fy) + d(gy, fx)$ is bounded above by $(A + 2B + 2C) \, M(gx, gy)$. -/
theorem hardyRogers_le_mul_pairM {X : Type*} [PseudoMetricSpace X] (f g : X → X)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (x y : X) :
    A * dist (g x) (g y) + B * (dist (g x) (f x) + dist (g y) (f y)) +
        C * (dist (g x) (f y) + dist (g y) (f x)) ≤
      (A + 2 * B + 2 * C) * pairM f g x y := by
  have h1 := dist_le_pairM f g x y
  have h2 := half_add_dist_self_le_pairM f g x y
  have h3 := half_add_dist_cross_le_pairM f g x y
  nlinarith

/-- Any nonnegative Hardy–Rogers linear combination of $d(x, y)$, $d(x, Tx) + d(y, Ty)$, and
$d(x, Ty) + d(y, Tx)$ is bounded above by $(A + 2B + 2C) \, M(x, y)$. -/
theorem hardyRogers_le_mul_karapinarSametM {X : Type*} [PseudoMetricSpace X] (T : X → X)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (x y : X) :
    A * dist x y + B * (dist x (T x) + dist y (T y)) +
        C * (dist x (T y) + dist y (T x)) ≤
      (A + 2 * B + 2 * C) * karapinarSametM T x y :=
  hardyRogers_le_mul_pairM T id hA hB hC x y

/-- A pair $(f, g)$ of self-mappings on a pseudometric space is a *generalized $\alpha$-$\psi$
contractive pair* if $\alpha$ is nonnegative, $\psi$ is a $(c)$-comparison function, and
$\alpha(g(x), g(y)) \, d(f(x), f(y)) \le \psi(M(g(x), g(y)))$ for all $x, y \in X$. -/
def IsGeneralizedAlphaPsiContractivePair {X : Type*} [PseudoMetricSpace X]
    (α : X → X → ℝ) (ψ : ℝ → ℝ) (f g : X → X) : Prop :=
  (∀ x y, 0 ≤ α x y) ∧ IsCComparisonFunction ψ ∧
    ∀ x y, α (g x) (g y) * dist (f x) (f y) ≤ ψ (pairM f g x y)

lemma isGeneralizedAlphaPsiContractivePair_def {X : Type*} [PseudoMetricSpace X]
    (α : X → X → ℝ) (ψ : ℝ → ℝ) (f g : X → X) :
    IsGeneralizedAlphaPsiContractivePair α ψ f g =
      ((∀ x y, 0 ≤ α x y) ∧ IsCComparisonFunction ψ ∧
        ∀ x y, α (g x) (g y) * dist (f x) (f y) ≤ ψ (pairM f g x y)) :=
  rfl

@[simp, grind =]
lemma isGeneralizedAlphaPsiContractivePair_iff {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {f g : X → X} :
    IsGeneralizedAlphaPsiContractivePair α ψ f g ↔
      (∀ x y, 0 ≤ α x y) ∧ IsCComparisonFunction ψ ∧
        ∀ x y, α (g x) (g y) * dist (f x) (f y) ≤ ψ (pairM f g x y) :=
  Iff.rfl

lemma IsGeneralizedAlphaPsiContractivePair.alpha_nonneg {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {f g : X → X}
    (h : IsGeneralizedAlphaPsiContractivePair α ψ f g) (x y : X) :
    0 ≤ α x y :=
  h.1 x y

lemma IsGeneralizedAlphaPsiContractivePair.isCComparisonFunction {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {f g : X → X}
    (h : IsGeneralizedAlphaPsiContractivePair α ψ f g) :
    IsCComparisonFunction ψ :=
  h.2.1

lemma IsGeneralizedAlphaPsiContractivePair.mul_dist_le {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {f g : X → X}
    (h : IsGeneralizedAlphaPsiContractivePair α ψ f g) (x y : X) :
    α (g x) (g y) * dist (f x) (f y) ≤ ψ (pairM f g x y) :=
  h.2.2 x y

/-- Existential form of a generalized $\alpha$-$\psi$ contractive pair $(f, g)$. -/
def IsGeneralizedAlphaPsiContractivePairMap {X : Type*} [PseudoMetricSpace X]
    (f g : X → X) : Prop :=
  ∃ α ψ, IsGeneralizedAlphaPsiContractivePair α ψ f g

lemma isGeneralizedAlphaPsiContractivePairMap_def {X : Type*} [PseudoMetricSpace X]
    (f g : X → X) :
    IsGeneralizedAlphaPsiContractivePairMap f g =
      ∃ α ψ, IsGeneralizedAlphaPsiContractivePair α ψ f g :=
  rfl

@[simp, grind =]
lemma isGeneralizedAlphaPsiContractivePairMap_iff {X : Type*} [PseudoMetricSpace X]
    {f g : X → X} :
    IsGeneralizedAlphaPsiContractivePairMap f g ↔
      ∃ α ψ, IsGeneralizedAlphaPsiContractivePair α ψ f g :=
  Iff.rfl

/-- When $g = \mathrm{id}$, `IsGeneralizedAlphaPsiContractivePair α ψ f id` reduces to
`IsGeneralizedAlphaPsiContractive α ψ f`. -/
theorem isGeneralizedAlphaPsiContractivePair_id_iff {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {f : X → X} :
    IsGeneralizedAlphaPsiContractivePair α ψ f id ↔ IsGeneralizedAlphaPsiContractive α ψ f :=
  Iff.rfl

/-- Helper: if $b \ge 0$, $a \ge 0$, and $b \le \psi(\max(a, b))$ for a $(c)$-comparison function
$\psi$, then $b \le \psi(a)$. -/
private lemma le_psi_of_le_psi_max {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ ψ (max a b)) :
    b ≤ ψ a := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · exact hψ.isComparisonFunction.apply_nonneg ha
  · by_cases hab : a ≤ b
    · rw [max_eq_right hab] at hle
      exact absurd (hle.trans_lt (hψ.isComparisonFunction.apply_lt_self hb_pos)) (lt_irrefl b)
    · rwa [max_eq_left (le_of_not_ge hab)] at hle

/-- Coincidence point theorem for generalized $\alpha$-$\psi$ contractive pairs: on a complete
metric space, if $f(X) \subseteq g(X)$, $(f, g)$ is a generalized $\alpha$-$\psi$ contractive pair,
$f$ is $\alpha$-admissible with respect to $g$, there exists $x_0 \in X$ with
$1 \le \alpha(g(x_0), f(x_0))$, every $\alpha$-chained sequence $(g(x_n))$ converging to $g(z)$
admits a subsequence $(g(x_{\varphi(k)}))$ with $1 \le \alpha(g(x_{\varphi(k)}), g(z))$, and
$g(X)$ is closed, then $f$ and $g$ admit a coincidence point. -/
theorem exists_coincidencePt_of_generalizedAlphaPsiContractivePair
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hcontr : IsGeneralizedAlphaPsiContractivePair α ψ f g)
    (hadm : IsAlphaAdmissibleWrt α f g)
    (hx₀ : ∃ x₀ : X, 1 ≤ α (g x₀) (f x₀))
    (hseq : ∀ (x : ℕ → X) (z : X),
      (∀ n, 1 ≤ α (g (x n)) (g (x (n + 1)))) →
      Tendsto (fun n ↦ g (x n)) atTop (nhds (g z)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ α (g (x (φ k))) (g z))
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f := by
  classical
  obtain ⟨x₀, hx₀_ge⟩ := hx₀
  have hψ := hcontr.isCComparisonFunction
  have hcomp := hψ.isComparisonFunction
  choose step hstep using fun x : X ↦ hrange ⟨x, rfl⟩
  let x : ℕ → X := Nat.rec x₀ (fun _ prev ↦ step prev)
  have hx_succ : ∀ n, g (x (n + 1)) = f (x n) := fun n ↦ hstep (x n)
  have hα_seq : ∀ n, 1 ≤ α (g (x n)) (g (x (n + 1))) := fun n ↦ by
    induction n with
    | zero =>
      rw [hx_succ 0]
      exact hx₀_ge
    | succ k ih =>
      rw [hx_succ (k + 1), hx_succ k]
      exact hadm (x k) (x (k + 1)) ih
  have hfx_step : ∀ n, dist (f (x (n + 1))) (f (x (n + 2))) ≤ ψ (dist (f (x n)) (f (x (n + 1)))) :=
    fun n ↦ by
      let a := dist (f (x n)) (f (x (n + 1)))
      let b := dist (f (x (n + 1))) (f (x (n + 2)))
      have hM : pairM f g (x (n + 1)) (x (n + 2)) ≤ max a b := by
        rw [pairM_apply, hx_succ n, hx_succ (n + 1), dist_self, add_zero]
        refine max_le (le_max_left a b) (max_le ?_ ?_)
        · linarith [le_max_left a b, le_max_right a b]
        · have htri : dist (f (x n)) (f (x (n + 2))) ≤ a + b := dist_triangle _ _ _
          linarith [le_max_left a b, le_max_right a b]
      have hle_max : b ≤ ψ (max a b) := by
        calc b = 1 * dist (f (x (n + 1))) (f (x (n + 2))) := (one_mul _).symm
          _ ≤ α (g (x (n + 1))) (g (x (n + 2))) * dist (f (x (n + 1))) (f (x (n + 2))) :=
              mul_le_mul_of_nonneg_right (hα_seq (n + 1)) dist_nonneg
          _ ≤ ψ (pairM f g (x (n + 1)) (x (n + 2))) := hcontr.mul_dist_le _ _
          _ ≤ ψ (max a b) := hψ.monotoneOn (pairM_nonneg f g _ _)
              (dist_nonneg.trans (le_max_left a b)) hM
      exact le_psi_of_le_psi_max hψ dist_nonneg dist_nonneg hle_max
  obtain ⟨w, hw_fx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_succ_le_psi (u := fun n ↦ f (x n)) hψ hfx_step)
  have hw_gx : Tendsto (fun n ↦ g (x n)) atTop (nhds w) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa only [hx_succ] using hw_fx)
  obtain ⟨z, hgz⟩ : w ∈ range g :=
    hclosed.mem_of_tendsto hw_gx (Eventually.of_forall fun n ↦ ⟨x n, rfl⟩)
  rw [← hgz] at hw_gx hw_fx
  obtain ⟨φ, hφ_mono, hα_sub⟩ := hseq x z hα_seq hw_gx
  refine ⟨z, ?_⟩
  rw [mem_coincidenceSet_iff]
  by_contra hne
  have hD : 0 < dist (g z) (f z) := dist_pos.mpr hne
  let D := dist (g z) (f z)
  have hev_gx : ∀ᶠ k in atTop, dist (g (x (φ k))) (g z) < D / 4 :=
    (tendsto_iff_dist_tendsto_zero.mp (hw_gx.comp hφ_mono.tendsto_atTop)).eventually
      (gt_mem_nhds (by positivity : 0 < D / 4))
  have hev_fx : ∀ᶠ k in atTop, dist (f (x (φ k))) (g z) < D / 4 :=
    (tendsto_iff_dist_tendsto_zero.mp (hw_fx.comp hφ_mono.tendsto_atTop)).eventually
      (gt_mem_nhds (by positivity : 0 < D / 4))
  obtain ⟨k, hdg, hdf⟩ := (hev_gx.and hev_fx).exists
  let m := φ k
  have hM_le : pairM f g (x m) z ≤ 3 * D / 4 := by
    rw [pairM_apply]
    refine max_le (by linarith) (max_le ?_ ?_)
    · have htri : dist (g (x m)) (f (x m)) ≤ dist (g (x m)) (g z) + dist (f (x m)) (g z) :=
        dist_triangle_right _ _ _
      linarith
    · have htri : dist (g (x m)) (f z) ≤ dist (g (x m)) (g z) + D := dist_triangle _ _ _
      have hsym : dist (g z) (f (x m)) = dist (f (x m)) (g z) := dist_comm _ _
      linarith
  have hdf_fz : dist (f (x m)) (f z) < 3 * D / 4 := by
    calc dist (f (x m)) (f z)
        = 1 * dist (f (x m)) (f z) := (one_mul _).symm
      _ ≤ α (g (x m)) (g z) * dist (f (x m)) (f z) :=
          mul_le_mul_of_nonneg_right (hα_sub k) dist_nonneg
      _ ≤ ψ (pairM f g (x m) z) := hcontr.mul_dist_le (x m) z
      _ ≤ ψ (3 * D / 4) :=
          hψ.monotoneOn (pairM_nonneg f g (x m) z) (mem_Ici.mpr (by positivity)) hM_le
      _ < 3 * D / 4 := hcomp.apply_lt_self (by positivity)
  have htri_final : D ≤ dist (f (x m)) (g z) + dist (f (x m)) (f z) := by
    simpa [D, dist_comm (g z) (f (x m))] using dist_triangle (g z) (f (x m)) (f z)
  linarith

private lemma tendsto_jungck_of_coincidencePt {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {f g : X → X}
    (hcontr : IsGeneralizedAlphaPsiContractivePair α ψ f g)
    (hadm : IsAlphaAdmissibleWrt α f g)
    {u : X} (hu : u ∈ coincidenceSet g f)
    {w : ℕ → X} (hw : ∀ n, g (w (n + 1)) = f (w n)) (hα₀ : 1 ≤ α (g u) (g (w 0))) :
    Tendsto (fun n ↦ g (w n)) atTop (nhds (g u)) := by
  rw [mem_coincidenceSet_iff] at hu
  have hψ := hcontr.isCComparisonFunction
  have hcomp := hψ.isComparisonFunction
  have hα_n : ∀ n, 1 ≤ α (g u) (g (w n)) := fun n ↦ by
    induction n with
    | zero => exact hα₀
    | succ k ih =>
      rw [hw k, hu]
      exact hadm u (w k) ih
  have hstep : ∀ n, dist (g u) (g (w (n + 1))) ≤ ψ (dist (g u) (g (w n))) := fun n ↦ by
    let a := dist (g u) (g (w n))
    let b := dist (g u) (g (w (n + 1)))
    have hM : pairM f g u (w n) ≤ max a b := by
      rw [pairM_apply, ← hu, dist_self, zero_add, ← hw n]
      refine max_le (le_max_left a b) (max_le ?_ ?_)
      · have htri : dist (g (w n)) (g (w (n + 1))) ≤ a + b := by
          simpa [a, b, dist_comm] using dist_triangle (g (w n)) (g u) (g (w (n + 1)))
        linarith [le_max_left a b, le_max_right a b]
      · have hsym : dist (g (w n)) (g u) = a := dist_comm _ _
        linarith [le_max_left a b, le_max_right a b]
    have hle_max : b ≤ ψ (max a b) := by
      calc b = 1 * dist (f u) (f (w n)) := by rw [← hu, ← hw n, one_mul]
        _ ≤ α (g u) (g (w n)) * dist (f u) (f (w n)) :=
            mul_le_mul_of_nonneg_right (hα_n n) dist_nonneg
        _ ≤ ψ (pairM f g u (w n)) := hcontr.mul_dist_le u (w n)
        _ ≤ ψ (max a b) :=
            hψ.monotoneOn (pairM_nonneg f g u (w n)) (dist_nonneg.trans (le_max_left a b)) hM
    exact le_psi_of_le_psi_max hψ dist_nonneg dist_nonneg hle_max
  have hiter : ∀ n, dist (g u) (g (w n)) ≤ (ψ^[n]) (dist (g u) (g (w 0))) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep k).trans (hψ.monotoneOn dist_nonneg (hcomp.iterate_nonneg k dist_nonneg) ih)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (hcomp.tendsto_iterate_of_nonneg (dist_nonneg : 0 ≤ dist (g u) (g (w 0))))
  simpa [dist_comm] using hiter n

/-- Uniqueness of points of coincidence for a generalized $\alpha$-$\psi$ contractive pair $(f, g)$:
if $f(X) \subseteq g(X)$, $f$ is $\alpha$-admissible with respect to $g$, and two coincidence
points $u, v \in C(g, f)$ admit $w \in X$ with $1 \le \alpha(g(u), g(w))$ and
$1 \le \alpha(g(v), g(w))$, then $g(u) = g(v)$. -/
theorem eq_on_coincidenceSet_of_generalizedAlphaPsiContractivePair
    {X : Type*} [MetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hcontr : IsGeneralizedAlphaPsiContractivePair α ψ f g)
    (hadm : IsAlphaAdmissibleWrt α f g)
    {u v : X} (hu : u ∈ coincidenceSet g f) (hv : v ∈ coincidenceSet g f)
    (hupper : ∃ w : X, 1 ≤ α (g u) (g w) ∧ 1 ≤ α (g v) (g w)) :
    g u = g v := by
  classical
  obtain ⟨w₀, huw₀, hvw₀⟩ := hupper
  choose step hstep using fun x : X ↦ hrange ⟨x, rfl⟩
  let w : ℕ → X := Nat.rec w₀ (fun _ prev ↦ step prev)
  have hw_succ : ∀ n, g (w (n + 1)) = f (w n) := fun n ↦ hstep (w n)
  exact tendsto_nhds_unique
    (tendsto_jungck_of_coincidencePt hcontr hadm hu hw_succ huw₀)
    (tendsto_jungck_of_coincidencePt hcontr hadm hv hw_succ hvw₀)

/-- Jungck reduction from a unique point of coincidence to a unique common fixed point: if
$C(g, f)$ is nonempty, $g$ is constant on $C(g, f)$, and $f, g$ are weakly compatible, then $f$ and
$g$ possess a unique common fixed point. -/
theorem existsUnique_commonFixedPt_of_coincidencePt {X : Type*} {f g : X → X}
    (hcoinc : ∃ u : X, u ∈ coincidenceSet g f)
    (huniq_poc : ∀ u ∈ coincidenceSet g f, ∀ v ∈ coincidenceSet g f, g u = g v)
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z := by
  obtain ⟨u, hu⟩ := hcoinc
  have hgu_fu : g u = f u := mem_coincidenceSet_iff.mp hu
  let z := g u
  have hz_coinc : z ∈ coincidenceSet g f := by
    rw [mem_coincidenceSet_iff]
    have hcomm_u : f (g u) = g (f u) := hcomm.commute_of_eq hgu_fu.symm
    calc g z = g (f u) := congr_arg g hgu_fu
      _ = f (g u) := hcomm_u.symm
  have hgz : g z = z := huniq_poc z hz_coinc u hu
  have hfz : f z = z := (mem_coincidenceSet_iff.mp hz_coinc).symm.trans hgz
  refine ⟨z, ⟨hfz, hgz⟩, fun y ⟨hfy, hgy⟩ ↦ ?_⟩
  have hy_coinc : y ∈ coincidenceSet g f := mem_coincidenceSet_iff.mpr (hgy.trans hfy.symm)
  exact hgy.symm.trans (huniq_poc y hy_coinc u hu)

/-- Unique common fixed-point theorem for generalized $\alpha$-$\psi$ contractive pairs: under the
hypotheses of `exists_coincidencePt_of_generalizedAlphaPsiContractivePair`, if moreover every
$u, v \in C(g, f)$ admit $w \in X$ with $1 \le \alpha(g(u), g(w))$ and $1 \le \alpha(g(v), g(w))$
and $f, g$ commute at their coincidence points, then $f$ and $g$ have a unique common fixed
point. -/
theorem existsUnique_commonFixedPt_of_generalizedAlphaPsiContractivePair
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hcontr : IsGeneralizedAlphaPsiContractivePair α ψ f g)
    (hadm : IsAlphaAdmissibleWrt α f g)
    (hx₀ : ∃ x₀ : X, 1 ≤ α (g x₀) (f x₀))
    (hseq : ∀ (x : ℕ → X) (z : X),
      (∀ n, 1 ≤ α (g (x n)) (g (x (n + 1)))) →
      Tendsto (fun n ↦ g (x n)) atTop (nhds (g z)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ α (g (x (φ k))) (g z))
    (hclosed : IsClosed (range g))
    (hupper : ∀ u ∈ coincidenceSet g f, ∀ v ∈ coincidenceSet g f,
      ∃ w : X, 1 ≤ α (g u) (g w) ∧ 1 ≤ α (g v) (g w))
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z :=
  existsUnique_commonFixedPt_of_coincidencePt
    (exists_coincidencePt_of_generalizedAlphaPsiContractivePair hrange hcontr hadm hx₀ hseq
      hclosed)
    (fun u hu v hv ↦
      eq_on_coincidenceSet_of_generalizedAlphaPsiContractivePair hrange hcontr hadm hu hv
        (hupper u hu v hv))
    hcomm

end MainTheorems

section Example36

open Set Filter Function

/-- Piecewise linear discontinuous self-mapping on $[0, \infty)$ defined by $f(x) = 2x - 3 / 2$ for
$x > 2$ and $f(x) = x / 3$ for $0 \le x \le 2$. -/
noncomputable def example36F (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨if 2 < (x : ℝ) then 2 * (x : ℝ) - 3 / 2 else (x : ℝ) / 3,
    mem_Ici.mpr (by split_ifs with h <;> linarith [mem_Ici.mp x.2])⟩

lemma example36F_def :
    example36F = fun x : Ici (0 : ℝ) ↦
      ⟨if 2 < (x : ℝ) then 2 * (x : ℝ) - 3 / 2 else (x : ℝ) / 3,
        mem_Ici.mpr (by split_ifs with h <;> linarith [mem_Ici.mp x.2])⟩ :=
  rfl

@[simp, grind =]
lemma coe_example36F (x : Ici (0 : ℝ)) :
    (example36F x : ℝ) = if 2 < (x : ℝ) then 2 * (x : ℝ) - 3 / 2 else (x : ℝ) / 3 :=
  rfl

lemma coe_example36F_of_gt_two {x : Ici (0 : ℝ)} (hx : 2 < (x : ℝ)) :
    (example36F x : ℝ) = 2 * (x : ℝ) - 3 / 2 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

lemma coe_example36F_of_le_two {x : Ici (0 : ℝ)} (hx : (x : ℝ) ≤ 2) :
    (example36F x : ℝ) = (x : ℝ) / 3 :=
  ite_eq_right_iff.mpr fun hgt ↦ absurd hgt (not_lt.mpr hx)

/-- Halving self-mapping $g(x) = x / 2$ on $[0, \infty)$. -/
noncomputable def example36G (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨(x : ℝ) / 2, mem_Ici.mpr (by linarith [mem_Ici.mp x.2])⟩

lemma example36G_def :
    example36G = fun x : Ici (0 : ℝ) ↦
      ⟨(x : ℝ) / 2, mem_Ici.mpr (by linarith [mem_Ici.mp x.2])⟩ :=
  rfl

@[simp, grind =]
lemma coe_example36G (x : Ici (0 : ℝ)) : (example36G x : ℝ) = (x : ℝ) / 2 :=
  rfl

/-- Weight function $\alpha : [0, \infty) \times [0, \infty) \to [0, \infty)$ taking value $1$ when
$x, y \in [0, 1]$ and $0$ otherwise. -/
noncomputable def example36Alpha (x y : Ici (0 : ℝ)) : ℝ :=
  if (x : ℝ) ∈ Icc 0 1 ∧ (y : ℝ) ∈ Icc 0 1 then 1 else 0

lemma example36Alpha_def :
    example36Alpha = fun x y : Ici (0 : ℝ) ↦
      if (x : ℝ) ∈ Icc 0 1 ∧ (y : ℝ) ∈ Icc 0 1 then 1 else 0 :=
  rfl

@[simp, grind =]
lemma example36Alpha_apply (x y : Ici (0 : ℝ)) :
    example36Alpha x y = if (x : ℝ) ∈ Icc 0 1 ∧ (y : ℝ) ∈ Icc 0 1 then 1 else 0 :=
  rfl

/-- Linear $(c)$-comparison function $\psi(t) = \frac{4}{5} t$. -/
noncomputable def example36Psi (t : ℝ) : ℝ :=
  (4 / 5) * t

lemma example36Psi_def : example36Psi = fun t : ℝ ↦ (4 / 5) * t :=
  rfl

@[simp, grind =]
lemma example36Psi_apply (t : ℝ) : example36Psi t = (4 / 5) * t :=
  rfl

/-- `example36F` is discontinuous on $[0, \infty)$ (with a jump from $2 / 3$ to $5 / 2$ at
$x = 2$). -/
theorem not_continuous_example36F : ¬ Continuous example36F := by
  intro hcont
  let u : ℕ → Ici (0 : ℝ) := fun n ↦ ⟨2 + 1 / ((n : ℝ) + 1), mem_Ici.mpr (by positivity)⟩
  let x₂ : Ici (0 : ℝ) := ⟨2, by norm_num⟩
  have hu_tend : Tendsto u atTop (nhds x₂) := by
    rw [tendsto_subtype_rng]
    simpa [u, x₂] using
      (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_tend1 : Tendsto (fun n ↦ (example36F (u n) : ℝ)) atTop (nhds (2 / 3)) := by
    have hc : Tendsto (fun n ↦ (example36F (u n) : ℝ)) atTop (nhds (example36F x₂ : ℝ)) :=
      (continuous_subtype_val.comp hcont).tendsto x₂ |>.comp hu_tend
    simpa [x₂, coe_example36F] using hc
  have hf_eq : (fun n : ℕ ↦ (example36F (u n) : ℝ)) =
      fun n : ℕ ↦ 5 / 2 + 2 * (1 / ((n : ℝ) + 1)) := by
    ext n
    have hgt : (2 : ℝ) < (u n : ℝ) := by
      change (2 : ℝ) < 2 + 1 / ((n : ℝ) + 1)
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [coe_example36F_of_gt_two hgt]
    change 2 * (2 + 1 / ((n : ℝ) + 1)) - 3 / 2 = 5 / 2 + 2 * (1 / ((n : ℝ) + 1))
    ring
  have hf_tend2 : Tendsto (fun n ↦ (example36F (u n) : ℝ)) atTop (nhds (5 / 2)) := by
    rw [hf_eq]
    simpa using (tendsto_const_nhds (x := (5 / 2 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
  linarith [tendsto_nhds_unique hf_tend1 hf_tend2]

/-- `example36F` and `example36G` do not commute globally on $[0, \infty)$ (for instance at
$x = 3$, where $f(g(3)) = 1 / 2 \ne 9 / 4 = g(f(3))$). -/
theorem not_commute_example36F_example36G : ¬ Function.Commute example36F example36G := by
  intro hcomm
  have h3 := congr_arg Subtype.val (hcomm ⟨3, by norm_num⟩)
  norm_num [coe_example36F, coe_example36G] at h3

theorem range_example36G_eq_univ : range example36G = univ := by
  ext y
  refine ⟨fun _ ↦ mem_univ y,
    fun _ ↦ ⟨⟨2 * (y : ℝ), mem_Ici.mpr (by linarith [mem_Ici.mp y.2])⟩, ?_⟩⟩
  ext
  simp [coe_example36G]

theorem range_example36F_subset_range_example36G : range example36F ⊆ range example36G := by
  rw [range_example36G_eq_univ]
  exact subset_univ _

theorem isClosed_range_example36G : IsClosed (range example36G) := by
  rw [range_example36G_eq_univ]
  exact isClosed_univ

theorem isCComparisonFunction_example36Psi : IsCComparisonFunction example36Psi := by
  rw [example36Psi_def]
  exact isCComparisonFunction_const_mul (by norm_num) (by norm_num)

/-- `(example36F, example36G)` is a generalized $\alpha$-$\psi$ contractive pair on $[0, \infty)$
with respect to `example36Alpha` and `example36Psi`. -/
theorem isGeneralizedAlphaPsiContractivePair_example36 :
    IsGeneralizedAlphaPsiContractivePair example36Alpha example36Psi example36F example36G := by
  refine ⟨fun x y ↦ by rw [example36Alpha_apply]; split_ifs <;> norm_num,
    isCComparisonFunction_example36Psi, fun x y ↦ ?_⟩
  rw [example36Alpha_apply, example36Psi_apply]
  split_ifs with hmem
  · have hx2 : (x : ℝ) ≤ 2 := by linarith [hmem.1.2, coe_example36G x]
    have hy2 : (y : ℝ) ≤ 2 := by linarith [hmem.2.2, coe_example36G y]
    have hdist_f : dist (example36F x) (example36F y) = |(x : ℝ) / 3 - (y : ℝ) / 3| := by
      rw [Subtype.dist_eq, Real.dist_eq, coe_example36F_of_le_two hx2, coe_example36F_of_le_two hy2]
    have hdist_g : dist (example36G x) (example36G y) = |(x : ℝ) / 2 - (y : ℝ) / 2| := by
      rw [Subtype.dist_eq, Real.dist_eq, coe_example36G, coe_example36G]
    have hle_dg : 1 * dist (example36F x) (example36F y) ≤
        (4 / 5) * dist (example36G x) (example36G y) := by
      rw [one_mul, hdist_f, hdist_g,
        show (x : ℝ) / 3 - (y : ℝ) / 3 = (1 / 3) * ((x : ℝ) - (y : ℝ)) by ring,
        show (x : ℝ) / 2 - (y : ℝ) / 2 = (1 / 2) * ((x : ℝ) - (y : ℝ)) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
    exact hle_dg.trans
      (mul_le_mul_of_nonneg_left (dist_le_pairM example36F example36G x y) (by norm_num))
  · rw [zero_mul]
    exact mul_nonneg (by norm_num) (pairM_nonneg example36F example36G x y)

/-- `example36F` is $\alpha$-admissible with respect to `example36G` for `example36Alpha`. -/
theorem isAlphaAdmissibleWrt_example36 :
    IsAlphaAdmissibleWrt example36Alpha example36F example36G := by
  intro x y hxy
  rw [example36Alpha_apply] at hxy
  rw [example36Alpha_apply]
  split_ifs at hxy with hmem
  · have hx2 : (x : ℝ) ≤ 2 := by linarith [hmem.1.2, coe_example36G x]
    have hy2 : (y : ℝ) ≤ 2 := by linarith [hmem.2.2, coe_example36G y]
    have hfx : (example36F x : ℝ) ∈ Icc (0 : ℝ) 1 := by
      rw [coe_example36F_of_le_two hx2]
      exact ⟨by linarith [mem_Ici.mp x.2], by linarith⟩
    have hfy : (example36F y : ℝ) ∈ Icc (0 : ℝ) 1 := by
      rw [coe_example36F_of_le_two hy2]
      exact ⟨by linarith [mem_Ici.mp y.2], by linarith⟩
    split_ifs with hgoal
    · exact le_rfl
    · exact absurd ⟨hfx, hfy⟩ hgoal
  · norm_num at hxy

theorem exists_initial_example36 :
    ∃ x₀ : Ici (0 : ℝ), 1 ≤ example36Alpha (example36G x₀) (example36F x₀) :=
  ⟨⟨1, zero_le_one⟩, by norm_num [example36Alpha_apply, coe_example36G, coe_example36F]⟩

theorem seq_condition_example36 (x : ℕ → Ici (0 : ℝ)) (z : Ici (0 : ℝ))
    (hchain : ∀ n, 1 ≤ example36Alpha (example36G (x n)) (example36G (x (n + 1))))
    (htend : Tendsto (fun n ↦ example36G (x n)) atTop (nhds (example36G z))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, 1 ≤ example36Alpha (example36G (x (φ k))) (example36G z) := by
  have hg_mem : ∀ n, (example36G (x n) : ℝ) ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    have hn := hchain n
    rw [example36Alpha_apply] at hn
    split_ifs at hn with hmem
    · exact hmem.1
    · norm_num at hn
  have hval_tend : Tendsto (fun n ↦ (example36G (x n) : ℝ)) atTop (nhds (example36G z : ℝ)) :=
    (continuous_subtype_val.tendsto (example36G z)).comp htend
  have hgz_le : (example36G z : ℝ) ≤ 1 :=
    le_of_tendsto' hval_tend fun n ↦ (hg_mem n).2
  have hgz_mem : (example36G z : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨mem_Ici.mp (example36G z).2, hgz_le⟩
  refine ⟨id, strictMono_id, fun k ↦ ?_⟩
  rw [example36Alpha_apply]
  split_ifs with hgoal
  · exact le_rfl
  · exact absurd ⟨hg_mem k, hgz_mem⟩ hgoal

/-- The coincidence set $C(g, f)$ for `example36G` and `example36F` on $[0, \infty)$ is the
singleton $\{0\}$. -/
theorem coincidenceSet_example36_eq_singleton_zero :
    coincidenceSet example36G example36F = {⟨0, le_rfl⟩} := by
  ext z
  rw [mem_coincidenceSet_iff, mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff,
    coe_example36G, coe_example36F]
  constructor
  · intro hz
    split_ifs at hz with hgt <;> linarith
  · intro hz
    rw [hz]
    norm_num

theorem weaklyCompatible_example36F_example36G :
    WeaklyCompatible example36F example36G := by
  intro z hz
  have hz0 : z = ⟨0, le_rfl⟩ := by
    have hmem : z ∈ coincidenceSet example36G example36F := mem_coincidenceSet_iff.mpr hz.symm
    rwa [coincidenceSet_example36_eq_singleton_zero, mem_singleton_iff] at hmem
  subst hz0
  ext
  norm_num [coe_example36F, coe_example36G]

theorem upper_bound_example36 :
    ∀ u ∈ coincidenceSet example36G example36F, ∀ v ∈ coincidenceSet example36G example36F,
      ∃ w : Ici (0 : ℝ),
        1 ≤ example36Alpha (example36G u) (example36G w) ∧
          1 ≤ example36Alpha (example36G v) (example36G w) := by
  intro u hu v hv
  rw [coincidenceSet_example36_eq_singleton_zero, mem_singleton_iff] at hu hv
  subst hu hv
  exact ⟨⟨0, le_rfl⟩, by norm_num [example36Alpha_apply, coe_example36G]⟩

/-- Direct application of `existsUnique_commonFixedPt_of_generalizedAlphaPsiContractivePair` to the
non-continuous, globally non-commuting pair `(example36F, example36G)` on $[0, \infty)$. -/
theorem existsUnique_commonFixedPt_example36 :
    ∃! z : Ici (0 : ℝ), example36F z = z ∧ example36G z = z := by
  have : CompleteSpace (Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  exact existsUnique_commonFixedPt_of_generalizedAlphaPsiContractivePair
    range_example36F_subset_range_example36G
    isGeneralizedAlphaPsiContractivePair_example36
    isAlphaAdmissibleWrt_example36
    exists_initial_example36
    seq_condition_example36
    isClosed_range_example36G
    upper_bound_example36
    weaklyCompatible_example36F_example36G

/-- Zero is the unique common fixed point of `example36F` and `example36G` on $[0, \infty)$. -/
theorem commonFixedPt_example36_iff (z : Ici (0 : ℝ)) :
    (example36F z = z ∧ example36G z = z) ↔ z = ⟨0, le_rfl⟩ := by
  constructor
  · rintro ⟨hfz, hgz⟩
    exact existsUnique_commonFixedPt_example36.unique ⟨hfz, hgz⟩
      ⟨by ext; norm_num [coe_example36F], by ext; norm_num [coe_example36G]⟩
  · rintro rfl
    exact ⟨by ext; norm_num [coe_example36F], by ext; norm_num [coe_example36G]⟩

end Example36

end Papers.arxiv_1306_3498
