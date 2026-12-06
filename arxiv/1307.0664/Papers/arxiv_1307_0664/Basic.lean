module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann,
"On the stability of the modified entropy equation", arXiv:1307.0664 (v1),
https://arxiv.org/abs/1307.0664 (DOI: 10.1007/s00025-010-0053-1). Original paper copyright (c)
2013 Eszter Gselmann, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author or copyright
holders is implied. See README.md. -/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modified Entropy Equations, Positive-Length Real Intervals, and Multiplicative Functions

This module formalizes the foundational domains, functional-equation predicates, and symmetry
conditions from Section 1 (and Sections 3–4) of Eszter Gselmann, *On the stability of the modified
entropy equation* (`arXiv:1307.0664v1`, lines 110–166, 442–454, 831–921):

1. **Real intervals of positive length**: defines `Papers.arxiv_1307_0664.IsRealInterval` for
   subsets $U \subseteq \mathbb{R}$ that are order-connected and contain two distinct points
   $a < b$, proves equivalence with nontrivial real convex sets, supplies constructors for standard
   bounded and unbounded intervals, and proves closure under Minkowski addition $U + V$.
2. **Multiplicative and logarithmic functions on subsets of $\mathbb{R}_{++}$**: defines the
   multiplicative domain pair set `Papers.arxiv_1307_0664.mulPairsOn` ($\mathcal{I}$),
   multiplicative functions `Papers.arxiv_1307_0664.IsMultiplicativeOnSet`, and logarithmic
   functions `Papers.arxiv_1307_0664.IsLogarithmicOnSet`, together with characterizations on
   $(0, +\infty)$ and $(0, 1)$ and canonical power/logarithm witnesses.
3. **One-dimensional and $k$-dimensional modified entropy equations**: defines the positive and
   nonnegative cones $\mathbb{R}_{++}^k$ and $\mathbb{R}_+^k$, cone-multiplicative functions
   `Papers.arxiv_1307_0664.IsMultiplicativeOnPosCone`, the one-dimensional modified entropy
   equation `Papers.arxiv_1307_0664.IsModifiedEntropyOneDim` (Eq. (1.1)) and its general vector
   form `Papers.arxiv_1307_0664.IsModifiedEntropyVec` (Eq. (1.2)), their approximate
   counterparts, and exact/approximate ternary permutation symmetry on $\mathbb{R}_+^3$ and
   $\mathbb{R}_+^{3k}$.

## Main declarations

- `Papers.arxiv_1307_0664.IsRealInterval`, `Papers.arxiv_1307_0664.isRealInterval_def`,
  `Papers.arxiv_1307_0664.isRealInterval_iff`,
  `Papers.arxiv_1307_0664.isRealInterval_iff_convex_and_nontrivial`,
  `Papers.arxiv_1307_0664.IsRealInterval.add`, `Papers.arxiv_1307_0664.isRealInterval_Ioo`,
  `Papers.arxiv_1307_0664.isRealInterval_Icc`, `Papers.arxiv_1307_0664.isRealInterval_Ioc`,
  `Papers.arxiv_1307_0664.isRealInterval_Ico`, `Papers.arxiv_1307_0664.isRealInterval_Ioi`.
- `Papers.arxiv_1307_0664.mulPairsOn`, `Papers.arxiv_1307_0664.IsMultiplicativeOnSet`,
  `Papers.arxiv_1307_0664.IsLogarithmicOnSet`,
  `Papers.arxiv_1307_0664.isMultiplicativeOnSet_Ioi_iff`,
  `Papers.arxiv_1307_0664.isMultiplicativeOnSet_Ioo_iff`,
  `Papers.arxiv_1307_0664.isLogarithmicOnSet_Ioi_iff`,
  `Papers.arxiv_1307_0664.isLogarithmicOnSet_Ioo_iff`,
  `Papers.arxiv_1307_0664.isMultiplicativeOnSet_rpow`,
  `Papers.arxiv_1307_0664.isLogarithmicOnSet_log`.
- `Papers.arxiv_1307_0664.posConeVec`, `Papers.arxiv_1307_0664.nonnegConeVec`,
  `Papers.arxiv_1307_0664.IsMultiplicativeOnPosCone`,
  `Papers.arxiv_1307_0664.isMultiplicativeOnPosCone_one_rpow`,
  `Papers.arxiv_1307_0664.IsModifiedEntropyOneDim`,
  `Papers.arxiv_1307_0664.IsModifiedEntropyVec`,
  `Papers.arxiv_1307_0664.isModifiedEntropyVec_one_rpow_iff`,
  `Papers.arxiv_1307_0664.IsSymmetricTernaryOnNonneg`,
  `Papers.arxiv_1307_0664.IsApproxModifiedEntropyOneDim`,
  `Papers.arxiv_1307_0664.IsApproxSymmetricTernaryOnNonneg`,
  `Papers.arxiv_1307_0664.IsApproxModifiedEntropyVec`,
  `Papers.arxiv_1307_0664.IsSymmetricTernaryOnNonnegVec`,
  `Papers.arxiv_1307_0664.isSymmetricTernaryOnNonnegVec_one_iff`,
  `Papers.arxiv_1307_0664.IsApproxSymmetricTernaryOnNonnegVec`,
  `Papers.arxiv_1307_0664.isApproxSymmetricTernaryOnNonnegVec_zero_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1307.0664v1`):
- Section 1, Eqs. (1.1)–(1.2) (lines 112–125): `posConeVec`, `nonnegConeVec`,
  `IsMultiplicativeOnPosCone`, `IsModifiedEntropyOneDim`, `IsModifiedEntropyVec`,
  `isModifiedEntropyVec_one_rpow_iff`.
- Section 1, real intervals and Minkowski sum $U + V$ (lines 137–142): `IsRealInterval`,
  `isRealInterval_iff_convex_and_nontrivial`, `IsRealInterval.add`.
- Section 1, Definition 1.1 (lines 147–165): `mulPairsOn`, `IsMultiplicativeOnSet`,
  `IsLogarithmicOnSet`.
- Section 3 (Eqs. (3.1)–(3.2), lines 446–454) and Section 4 (Corollary 4.1 and Open Problems
  4.2–4.3, lines 831–921): `IsSymmetricTernaryOnNonneg`, `IsApproxModifiedEntropyOneDim`,
  `IsApproxSymmetricTernaryOnNonneg`, `IsApproxModifiedEntropyVec`,
  `IsSymmetricTernaryOnNonnegVec`, `isSymmetricTernaryOnNonnegVec_one_iff`,
  `IsApproxSymmetricTernaryOnNonnegVec`, `isApproxSymmetricTernaryOnNonnegVec_zero_iff`.

## Formalization notes

In Section 3 (Eq. (3.2)) and Section 4 (Open Problems 4.2–4.3), approximate and exact permutation
symmetry are formulated on $\mathbb{R}_+^3$ and $(\mathbb{R}_+^k)^3$
(`IsApproxSymmetricTernaryOnNonneg`, `IsSymmetricTernaryOnNonnegVec`,
`IsApproxSymmetricTernaryOnNonnegVec`) to match $f : \mathbb{R}_+^3 \to \mathbb{R}$, proof lines
502, 514, and 531, and Corollary 4.1 (see `README.md ## Formalization Notes`).
-/

public section

noncomputable section

open scoped Pointwise

namespace Papers.arxiv_1307_0664

section RealIntervals

/-- A subset $U \subseteq \mathbb{R}$ is a real interval of positive length if it is order-connected
and contains two points $a < b$. -/
@[expose] def IsRealInterval (U : Set ℝ) : Prop :=
  U.OrdConnected ∧ ∃ a ∈ U, ∃ b ∈ U, a < b

/-- Definitional unfolding of `IsRealInterval`. -/
lemma isRealInterval_def (U : Set ℝ) :
    IsRealInterval U ↔ U.OrdConnected ∧ ∃ a ∈ U, ∃ b ∈ U, a < b :=
  Iff.rfl

/-- Pointwise characterization of `IsRealInterval`. -/
@[simp, grind =]
lemma isRealInterval_iff {U : Set ℝ} :
    IsRealInterval U ↔ U.OrdConnected ∧ ∃ a ∈ U, ∃ b ∈ U, a < b :=
  Iff.rfl

/-- Extracts `Set.OrdConnected` from `IsRealInterval`. -/
lemma IsRealInterval.ordConnected {U : Set ℝ} (hU : IsRealInterval U) : U.OrdConnected :=
  hU.1

/-- Extracts an ordered pair $a < b$ in $U$ from `IsRealInterval U`. -/
lemma IsRealInterval.exists_lt {U : Set ℝ} (hU : IsRealInterval U) :
    ∃ a ∈ U, ∃ b ∈ U, a < b :=
  hU.2

/-- Every positive-length real interval is nonempty. -/
lemma IsRealInterval.nonempty {U : Set ℝ} (hU : IsRealInterval U) : U.Nonempty := by
  obtain ⟨a, ha, _⟩ := hU.2
  exact ⟨a, ha⟩

/-- Every positive-length real interval is nontrivial. -/
lemma IsRealInterval.nontrivial {U : Set ℝ} (hU : IsRealInterval U) : U.Nontrivial := by
  obtain ⟨a, ha, b, hb, hab⟩ := hU.2
  exact ⟨a, ha, b, hb, hab.ne⟩

/-- A subset of $\mathbb{R}$ is a positive-length real interval if and only if it is convex and
nontrivial. -/
theorem isRealInterval_iff_convex_and_nontrivial {U : Set ℝ} :
    IsRealInterval U ↔ Convex ℝ U ∧ U.Nontrivial := by
  rw [isRealInterval_def, ← convex_iff_ordConnected]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, b, hb, hab.ne⟩, ?_⟩
  rintro ⟨a, ha, b, hb, hne⟩
  rcases hne.lt_or_gt with hab | hba
  · exact ⟨a, ha, b, hb, hab⟩
  · exact ⟨b, hb, a, ha, hba⟩

/-- Every open interval $(a, b)$ with $a < b$ is a positive-length real interval. -/
theorem isRealInterval_Ioo {a b : ℝ} (hab : a < b) : IsRealInterval (Set.Ioo a b) :=
  ⟨Set.ordConnected_Ioo, (2 * a + b) / 3, ⟨by linarith, by linarith⟩,
    (a + 2 * b) / 3, ⟨by linarith, by linarith⟩, by linarith⟩

/-- Every closed interval $[a, b]$ with $a < b$ is a positive-length real interval. -/
theorem isRealInterval_Icc {a b : ℝ} (hab : a < b) : IsRealInterval (Set.Icc a b) :=
  ⟨Set.ordConnected_Icc, a, Set.left_mem_Icc.mpr hab.le, b, Set.right_mem_Icc.mpr hab.le, hab⟩

/-- Every half-open interval $(a, b]$ with $a < b$ is a positive-length real interval. -/
theorem isRealInterval_Ioc {a b : ℝ} (hab : a < b) : IsRealInterval (Set.Ioc a b) :=
  ⟨Set.ordConnected_Ioc, (a + b) / 2, ⟨by linarith, by linarith⟩,
    b, Set.right_mem_Ioc.mpr hab, by linarith⟩

/-- Every half-open interval $[a, b)$ with $a < b$ is a positive-length real interval. -/
theorem isRealInterval_Ico {a b : ℝ} (hab : a < b) : IsRealInterval (Set.Ico a b) :=
  ⟨Set.ordConnected_Ico, a, Set.left_mem_Ico.mpr hab,
    (a + b) / 2, ⟨by linarith, by linarith⟩, by linarith⟩

/-- Every open upper ray $(a, +\infty)$ is a positive-length real interval. -/
theorem isRealInterval_Ioi (a : ℝ) : IsRealInterval (Set.Ioi a) :=
  ⟨Set.ordConnected_Ioi, a + 1, Set.mem_Ioi.mpr (by linarith),
    a + 2, Set.mem_Ioi.mpr (by linarith), by linarith⟩

/-- The empty set is not a positive-length real interval. -/
theorem not_isRealInterval_empty : ¬ IsRealInterval (∅ : Set ℝ) := by
  simp

/-- A singleton $\{c\}$ is not a positive-length real interval. -/
theorem not_isRealInterval_singleton (c : ℝ) : ¬ IsRealInterval ({c} : Set ℝ) := by
  rintro ⟨_, a, ha, b, hb, hlt⟩
  rw [Set.mem_singleton_iff] at ha hb
  rw [ha, hb] at hlt
  exact lt_irrefl c hlt

/-- If $U$ and $V$ are real intervals of positive length, then their Minkowski sum
$U + V = \{u + v \mid u \in U, v \in V\}$ is also a real interval of positive length. -/
theorem IsRealInterval.add {U V : Set ℝ} (hU : IsRealInterval U) (hV : IsRealInterval V) :
    IsRealInterval (U + V) := by
  rw [isRealInterval_iff_convex_and_nontrivial] at hU hV ⊢
  refine ⟨hU.1.add hV.1, ?_⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hU.2
  obtain ⟨v, hv⟩ := hV.2.nonempty
  exact ⟨u₁ + v, Set.add_mem_add hu₁ hv, u₂ + v, Set.add_mem_add hu₂ hv,
    fun h ↦ hne (add_right_cancel h)⟩

end RealIntervals

section MultiplicativeAndLogarithmicOnSet

/-- For $I \subseteq \mathbb{R}$, the pair domain
$\mathcal{I} = \{(x, y) \in \mathbb{R}_{++}^2 \mid x, y, x y \in I\}$ from Definition 1.1
(`main.tex:147-165`, `arXiv:1307.0664v1`). -/
@[expose] def mulPairsOn (I : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 * p.2 ∈ I}

/-- Definitional unfolding of `mulPairsOn`. -/
lemma mulPairsOn_def (I : Set ℝ) :
    mulPairsOn I = {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 * p.2 ∈ I} :=
  rfl

/-- Membership characterization for `mulPairsOn I`. -/
@[simp, grind =]
lemma mem_mulPairsOn_iff {I : Set ℝ} {p : ℝ × ℝ} :
    p ∈ mulPairsOn I ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 * p.2 ∈ I :=
  Iff.rfl

/-- Definition 1.1 (`main.tex:147-165`, `arXiv:1307.0664v1`): a function
$\mu : \mathbb{R} \to \mathbb{R}$ is multiplicative on $\mathcal{I} = \mathrm{mulPairsOn}(I)$ if
$\mu(x y) = \mu(x) \mu(y)$ whenever $(x, y) \in \mathcal{I}$. -/
@[expose] def IsMultiplicativeOnSet (I : Set ℝ) (μ : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ mulPairsOn I → μ (x * y) = μ x * μ y

/-- Definitional unfolding of `IsMultiplicativeOnSet`. -/
lemma isMultiplicativeOnSet_def (I : Set ℝ) (μ : ℝ → ℝ) :
    IsMultiplicativeOnSet I μ ↔ ∀ ⦃x y : ℝ⦄, (x, y) ∈ mulPairsOn I → μ (x * y) = μ x * μ y :=
  Iff.rfl

/-- Coordinate characterization of `IsMultiplicativeOnSet`. -/
@[simp, grind =]
lemma isMultiplicativeOnSet_iff {I : Set ℝ} {μ : ℝ → ℝ} :
    IsMultiplicativeOnSet I μ ↔
      ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x ∈ I → y ∈ I → x * y ∈ I → μ (x * y) = μ x * μ y := by
  simp [isMultiplicativeOnSet_def, and_imp]

/-- On $\mathbb{R}_{++} = (0, +\infty)$, `IsMultiplicativeOnSet` reduces to
$\mu(x y) = \mu(x) \mu(y)$ for all $x, y > 0$. -/
theorem isMultiplicativeOnSet_Ioi_iff {μ : ℝ → ℝ} :
    IsMultiplicativeOnSet (Set.Ioi 0) μ ↔ ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → μ (x * y) = μ x * μ y := by
  rw [isMultiplicativeOnSet_iff]
  exact ⟨fun h x y hx hy ↦ h hx hy hx hy (mul_pos hx hy), fun h x y hx hy _ _ _ ↦ h hx hy⟩

/-- On $(0, 1)$, `IsMultiplicativeOnSet` reduces to $\mu(x y) = \mu(x) \mu(y)$ for all
$x, y \in (0, 1)$. -/
theorem isMultiplicativeOnSet_Ioo_iff {μ : ℝ → ℝ} :
    IsMultiplicativeOnSet (Set.Ioo 0 1) μ ↔
      ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 → μ (x * y) = μ x * μ y := by
  rw [isMultiplicativeOnSet_iff]
  refine ⟨fun h x y hx hy ↦ h hx.1 hy.1 hx hy ⟨mul_pos hx.1 hy.1, ?_⟩,
    fun h x y _ _ hx hy _ ↦ h hx hy⟩
  nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- For every $\alpha \in \mathbb{R}$ and $I \subseteq \mathbb{R}$, the power function
$x \mapsto x^\alpha$ satisfies `IsMultiplicativeOnSet I`. -/
theorem isMultiplicativeOnSet_rpow (I : Set ℝ) (α : ℝ) :
    IsMultiplicativeOnSet I (fun x ↦ x ^ α) := by
  rw [isMultiplicativeOnSet_iff]
  intro x y hx hy _ _ _
  exact Real.mul_rpow hx.le hy.le

/-- Definition 1.1 (`main.tex:147-165`, `arXiv:1307.0664v1`): a function
$l : \mathbb{R} \to \mathbb{R}$ is logarithmic on $\mathcal{I} = \mathrm{mulPairsOn}(I)$ if
$l(x y) = l(x) + l(y)$ whenever $(x, y) \in \mathcal{I}$. -/
@[expose] def IsLogarithmicOnSet (I : Set ℝ) (l : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ mulPairsOn I → l (x * y) = l x + l y

/-- Definitional unfolding of `IsLogarithmicOnSet`. -/
lemma isLogarithmicOnSet_def (I : Set ℝ) (l : ℝ → ℝ) :
    IsLogarithmicOnSet I l ↔ ∀ ⦃x y : ℝ⦄, (x, y) ∈ mulPairsOn I → l (x * y) = l x + l y :=
  Iff.rfl

/-- Coordinate characterization of `IsLogarithmicOnSet`. -/
@[simp, grind =]
lemma isLogarithmicOnSet_iff {I : Set ℝ} {l : ℝ → ℝ} :
    IsLogarithmicOnSet I l ↔
      ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x ∈ I → y ∈ I → x * y ∈ I → l (x * y) = l x + l y := by
  simp [isLogarithmicOnSet_def, and_imp]

/-- Restricting a logarithmic function on $J$ to a subset $I \subseteq J$ preserves
`IsLogarithmicOnSet`. -/
lemma IsLogarithmicOnSet.mono {I J : Set ℝ} {l : ℝ → ℝ}
    (hIJ : I ⊆ J) (hl : IsLogarithmicOnSet J l) :
    IsLogarithmicOnSet I l := by
  rw [isLogarithmicOnSet_iff] at hl ⊢
  intro x y hx hy hxI hyI hxyI
  exact hl hx hy (hIJ hxI) (hIJ hyI) (hIJ hxyI)

/-- On $\mathbb{R}_{++} = (0, +\infty)$, `IsLogarithmicOnSet` reduces to $l(x y) = l(x) + l(y)$ for
all $x, y > 0$. -/
theorem isLogarithmicOnSet_Ioi_iff {l : ℝ → ℝ} :
    IsLogarithmicOnSet (Set.Ioi 0) l ↔ ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → l (x * y) = l x + l y := by
  rw [isLogarithmicOnSet_iff]
  exact ⟨fun h x y hx hy ↦ h hx hy hx hy (mul_pos hx hy), fun h x y hx hy _ _ _ ↦ h hx hy⟩

/-- On $(0, 1)$, `IsLogarithmicOnSet` reduces to $l(x y) = l(x) + l(y)$ for all
$x, y \in (0, 1)$. -/
theorem isLogarithmicOnSet_Ioo_iff {l : ℝ → ℝ} :
    IsLogarithmicOnSet (Set.Ioo 0 1) l ↔
      ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 → l (x * y) = l x + l y := by
  rw [isLogarithmicOnSet_iff]
  refine ⟨fun h x y hx hy ↦ h hx.1 hy.1 hx hy ⟨mul_pos hx.1 hy.1, ?_⟩,
    fun h x y _ _ hx hy _ ↦ h hx hy⟩
  nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- The zero function satisfies `IsLogarithmicOnSet I` for every $I \subseteq \mathbb{R}$. -/
theorem isLogarithmicOnSet_zero (I : Set ℝ) : IsLogarithmicOnSet I 0 := by
  simp

/-- The natural logarithm `Real.log` satisfies `IsLogarithmicOnSet I` for every
$I \subseteq \mathbb{R}$. -/
theorem isLogarithmicOnSet_log (I : Set ℝ) : IsLogarithmicOnSet I Real.log := by
  rw [isLogarithmicOnSet_iff]
  intro x y hx hy _ _ _
  exact Real.log_mul hx.ne' hy.ne'

end MultiplicativeAndLogarithmicOnSet

section ModifiedEntropyEquations

/-- The open positive cone
$\mathbb{R}_{++}^k = \{x \in \mathbb{R}^k \mid \forall i,\; 0 < x_i\}$. -/
@[expose] def posConeVec (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ i, 0 < x i}

/-- Definitional unfolding of `posConeVec`. -/
lemma posConeVec_def (k : ℕ) : posConeVec k = {x | ∀ i, 0 < x i} :=
  rfl

/-- Membership characterization for `posConeVec k`. -/
@[simp, grind =]
lemma mem_posConeVec_iff {k : ℕ} {x : Fin k → ℝ} :
    x ∈ posConeVec k ↔ ∀ i, 0 < x i :=
  Iff.rfl

/-- The nonnegative orthant
$\mathbb{R}_+^k = \{x \in \mathbb{R}^k \mid \forall i,\; 0 \le x_i\}$. -/
@[expose] def nonnegConeVec (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional unfolding of `nonnegConeVec`. -/
lemma nonnegConeVec_def (k : ℕ) : nonnegConeVec k = {x | ∀ i, 0 ≤ x i} :=
  rfl

/-- Membership characterization for `nonnegConeVec k`. -/
@[simp, grind =]
lemma mem_nonnegConeVec_iff {k : ℕ} {x : Fin k → ℝ} :
    x ∈ nonnegConeVec k ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- A function $\mu : \mathbb{R}^k \to \mathbb{R}$ is multiplicative on the positive cone
$\mathbb{R}_{++}^k$ if $\mu(x y) = \mu(x) \mu(y)$ for all $x, y \in \mathbb{R}_{++}^k$ under
componentwise multiplication. -/
@[expose] def IsMultiplicativeOnPosCone (k : ℕ) (μ : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → μ (x * y) = μ x * μ y

/-- Definitional unfolding of `IsMultiplicativeOnPosCone`. -/
lemma isMultiplicativeOnPosCone_def (k : ℕ) (μ : (Fin k → ℝ) → ℝ) :
    IsMultiplicativeOnPosCone k μ ↔
      ∀ ⦃x y : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → μ (x * y) = μ x * μ y :=
  Iff.rfl

/-- Pointwise characterization of `IsMultiplicativeOnPosCone`. -/
@[simp, grind =]
lemma isMultiplicativeOnPosCone_iff {k : ℕ} {μ : (Fin k → ℝ) → ℝ} :
    IsMultiplicativeOnPosCone k μ ↔
      ∀ ⦃x y : Fin k → ℝ⦄, (∀ i, 0 < x i) → (∀ i, 0 < y i) → μ (x * y) = μ x * μ y :=
  Iff.rfl

/-- In dimension $k = 1$, every power map $v \mapsto v_0^\alpha$ ($\alpha \in \mathbb{R}$) is
multiplicative on the positive cone $\mathbb{R}_{++}^1$. -/
theorem isMultiplicativeOnPosCone_one_rpow (α : ℝ) :
    IsMultiplicativeOnPosCone 1 (fun v ↦ (v 0) ^ α) := by
  rw [isMultiplicativeOnPosCone_iff]
  intro x y hx hy
  exact Real.mul_rpow (hx 0).le (hy 0).le

/-- Eq. (1.1) (`main.tex:112-114`, `arXiv:1307.0664v1`): the one-dimensional modified entropy
functional equation of degree $\alpha \in \mathbb{R}$,
$$f(x, y, z) = f(x, y + z, 0) + (y + z)^\alpha f\!\left(0, \frac{y}{y + z}, \frac{z}{y + z}\right)$$
for all $x, y, z > 0$. -/
@[expose] def IsModifiedEntropyOneDim (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
    f x y z = f x (y + z) 0 + (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z))

/-- Definitional unfolding of `IsModifiedEntropyOneDim`. -/
lemma isModifiedEntropyOneDim_def (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsModifiedEntropyOneDim α f ↔
      ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        f x y z = f x (y + z) 0 + (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z)) :=
  Iff.rfl

/-- Pointwise characterization of `IsModifiedEntropyOneDim`. -/
@[simp, grind =]
lemma isModifiedEntropyOneDim_iff {α : ℝ} {f : ℝ → ℝ → ℝ → ℝ} :
    IsModifiedEntropyOneDim α f ↔
      ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        f x y z = f x (y + z) 0 + (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z)) :=
  Iff.rfl

/-- Eq. (1.2) (`main.tex:118-120`, `arXiv:1307.0664v1`): the $k$-dimensional modified entropy
functional equation associated with $\mu : \mathbb{R}^k \to \mathbb{R}$,
$$f(x, y, z) = f(x, y + z, 0) + \mu(y + z) f\!\left(0, \frac{y}{y + z}, \frac{z}{y + z}\right)$$
for all $x, y, z \in \mathbb{R}_{++}^k$ under componentwise vector addition and division. -/
@[expose] def IsModifiedEntropyVec (k : ℕ) (μ : (Fin k → ℝ) → ℝ)
    (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y z : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
    f x y z = f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z))

/-- Definitional unfolding of `IsModifiedEntropyVec`. -/
lemma isModifiedEntropyVec_def (k : ℕ) (μ : (Fin k → ℝ) → ℝ)
    (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ) :
    IsModifiedEntropyVec k μ f ↔
      ∀ ⦃x y z : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
        f x y z = f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z)) :=
  Iff.rfl

/-- Pointwise characterization of `IsModifiedEntropyVec`. -/
@[simp, grind =]
lemma isModifiedEntropyVec_iff {k : ℕ} {μ : (Fin k → ℝ) → ℝ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ} :
    IsModifiedEntropyVec k μ f ↔
      ∀ ⦃x y z : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
        f x y z = f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z)) :=
  Iff.rfl

/-- In dimension $k = 1$ with $\mu(v) = v_0^\alpha$, `IsModifiedEntropyVec` coincides with
`IsModifiedEntropyOneDim α` via single-coordinate evaluation. -/
theorem isModifiedEntropyVec_one_rpow_iff (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsModifiedEntropyVec 1 (fun v ↦ (v 0) ^ α) (fun x y z ↦ f (x 0) (y 0) (z 0)) ↔
      IsModifiedEntropyOneDim α f := by
  constructor
  · intro hf x y z hx hy hz
    have h := hf (x := fun _ ↦ x) (y := fun _ ↦ y) (z := fun _ ↦ z)
      (fun _ ↦ hx) (fun _ ↦ hy) (fun _ ↦ hz)
    simpa using h
  · intro hf x y z hx hy hz
    exact hf (hx 0) (hy 0) (hz 0)

/-- Exact permutation symmetry of $f : \mathbb{R}^3 \to \mathbb{R}$ on $\mathbb{R}_+^3$
(Corollary 4.1, `main.tex:833-835`): $f(\sigma(x, y, z)) = f(x, y, z)$ for all $x, y, z \ge 0$ and
$\sigma \in S_3$. -/
@[expose] def IsSymmetricTernaryOnNonneg (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → ∀ σ : Equiv.Perm (Fin 3),
    f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) = f x y z

/-- Definitional unfolding of `IsSymmetricTernaryOnNonneg`. -/
lemma isSymmetricTernaryOnNonneg_def (f : ℝ → ℝ → ℝ → ℝ) :
    IsSymmetricTernaryOnNonneg f ↔
      ∀ ⦃x y z : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → ∀ σ : Equiv.Perm (Fin 3),
        f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) = f x y z :=
  Iff.rfl

/-- Pointwise characterization of `IsSymmetricTernaryOnNonneg`. -/
@[simp, grind =]
lemma isSymmetricTernaryOnNonneg_iff {f : ℝ → ℝ → ℝ → ℝ} :
    IsSymmetricTernaryOnNonneg f ↔
      ∀ ⦃x y z : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → ∀ σ : Equiv.Perm (Fin 3),
        f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) = f x y z :=
  Iff.rfl

/-- Eq. (3.1) (`main.tex:446-448`, `arXiv:1307.0664v1`): approximate satisfaction of the
one-dimensional modified entropy equation of degree $\alpha$ with tolerance $\varepsilon_1$,
$$\left|f(x, y, z) - f(x, y + z, 0) -
  (y + z)^\alpha f\!\left(0, \frac{y}{y + z}, \frac{z}{y + z}\right)\right| \le \varepsilon_1$$
for all $x, y, z > 0$. -/
@[expose] def IsApproxModifiedEntropyOneDim (α ε₁ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
    |f x y z - f x (y + z) 0 - (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z))| ≤ ε₁

/-- Definitional unfolding of `IsApproxModifiedEntropyOneDim`. -/
lemma isApproxModifiedEntropyOneDim_def (α ε₁ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsApproxModifiedEntropyOneDim α ε₁ f ↔
      ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        |f x y z - f x (y + z) 0 - (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z))| ≤ ε₁ :=
  Iff.rfl

/-- Pointwise characterization of `IsApproxModifiedEntropyOneDim`. -/
@[simp, grind =]
lemma isApproxModifiedEntropyOneDim_iff {α ε₁ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} :
    IsApproxModifiedEntropyOneDim α ε₁ f ↔
      ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        |f x y z - f x (y + z) 0 - (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z))| ≤ ε₁ :=
  Iff.rfl

/-- Zero-tolerance approximate solutions of the one-dimensional modified entropy equation are
exact solutions. -/
theorem isApproxModifiedEntropyOneDim_zero_iff {α : ℝ} {f : ℝ → ℝ → ℝ → ℝ} :
    IsApproxModifiedEntropyOneDim α 0 f ↔ IsModifiedEntropyOneDim α f := by
  rw [isApproxModifiedEntropyOneDim_def, isModifiedEntropyOneDim_def]
  refine forall₃_congr fun x y z ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  rw [abs_nonpos_iff]
  constructor <;> intro h <;> linarith

/-- Eq. (3.2) (`main.tex:450-454`, `arXiv:1307.0664v1`, extended to $\mathbb{R}_+^3$ as used in
proof lines 502, 514, and 531): approximate ternary permutation symmetry of
$f : \mathbb{R}^3 \to \mathbb{R}$ on $\mathbb{R}_+^3$ with tolerance $\varepsilon_2$,
$$|f(x, y, z) - f(\sigma(x, y, z))| \le \varepsilon_2$$
for all $x, y, z \ge 0$ and all permutations $\sigma \in S_3$. -/
@[expose] def IsApproxSymmetricTernaryOnNonneg (ε₂ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → ∀ σ : Equiv.Perm (Fin 3),
    |f x y z - f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2))| ≤ ε₂

/-- Definitional unfolding of `IsApproxSymmetricTernaryOnNonneg`. -/
lemma isApproxSymmetricTernaryOnNonneg_def (ε₂ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsApproxSymmetricTernaryOnNonneg ε₂ f ↔
      ∀ ⦃x y z : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → ∀ σ : Equiv.Perm (Fin 3),
        |f x y z - f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2))| ≤ ε₂ :=
  Iff.rfl

/-- Pointwise characterization of `IsApproxSymmetricTernaryOnNonneg`. -/
@[simp, grind =]
lemma isApproxSymmetricTernaryOnNonneg_iff {ε₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} :
    IsApproxSymmetricTernaryOnNonneg ε₂ f ↔
      ∀ ⦃x y z : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → ∀ σ : Equiv.Perm (Fin 3),
        |f x y z - f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2))| ≤ ε₂ :=
  Iff.rfl

/-- Zero-tolerance approximate symmetry on $\mathbb{R}_+^3$ is equivalent to exact symmetry on
$\mathbb{R}_+^3$. -/
theorem isApproxSymmetricTernaryOnNonneg_zero_iff {f : ℝ → ℝ → ℝ → ℝ} :
    IsApproxSymmetricTernaryOnNonneg 0 f ↔ IsSymmetricTernaryOnNonneg f := by
  rw [isApproxSymmetricTernaryOnNonneg_def, isSymmetricTernaryOnNonneg_def]
  refine forall₃_congr fun x y z ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [abs_nonpos_iff, sub_eq_zero, eq_comm]

/-- First-second coordinate swap bound from `IsApproxSymmetricTernaryOnNonneg`. -/
lemma IsApproxSymmetricTernaryOnNonneg.swap_first_second {ε₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsApproxSymmetricTernaryOnNonneg ε₂ f) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |f x y z - f y x z| ≤ ε₂ := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have h := hf hx hy hz σ
  have h0 : σ 0 = 1 := by decide
  have h1 : σ 1 = 0 := by decide
  have h2 : σ 2 = 2 := by decide
  simpa [h0, h1, h2] using h

/-- Second-third coordinate swap bound from `IsApproxSymmetricTernaryOnNonneg`. -/
lemma IsApproxSymmetricTernaryOnNonneg.swap_second_third {ε₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsApproxSymmetricTernaryOnNonneg ε₂ f) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |f x y z - f x z y| ≤ ε₂ := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h := hf hx hy hz σ
  have h0 : σ 0 = 0 := by decide
  have h1 : σ 1 = 2 := by decide
  have h2 : σ 2 = 1 := by decide
  simpa [h0, h1, h2] using h

/-- Cyclic permutation $(x, y, z) \mapsto (z, x, y)$ bound from
`IsApproxSymmetricTernaryOnNonneg`. -/
lemma IsApproxSymmetricTernaryOnNonneg.rotate_right {ε₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsApproxSymmetricTernaryOnNonneg ε₂ f) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |f x y z - f z x y| ≤ ε₂ := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  have h := hf hx hy hz σ
  have h0 : σ 0 = 2 := by decide
  have h1 : σ 1 = 0 := by decide
  have h2 : σ 2 = 1 := by decide
  simpa [h0, h1, h2] using h

/-- Approximate satisfaction of the $k$-dimensional modified entropy equation associated with $\mu$
with tolerance $\varepsilon_1$ on $\mathbb{R}_{++}^k$. -/
@[expose] def IsApproxModifiedEntropyVec (k : ℕ) (μ : (Fin k → ℝ) → ℝ) (ε₁ : ℝ)
    (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y z : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
    |f x y z - f x (y + z) 0 - μ (y + z) * f 0 (y / (y + z)) (z / (y + z))| ≤ ε₁

/-- Definitional unfolding of `IsApproxModifiedEntropyVec`. -/
lemma isApproxModifiedEntropyVec_def (k : ℕ) (μ : (Fin k → ℝ) → ℝ) (ε₁ : ℝ)
    (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ) :
    IsApproxModifiedEntropyVec k μ ε₁ f ↔
      ∀ ⦃x y z : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
        |f x y z - f x (y + z) 0 - μ (y + z) * f 0 (y / (y + z)) (z / (y + z))| ≤ ε₁ :=
  Iff.rfl

/-- Pointwise characterization of `IsApproxModifiedEntropyVec`. -/
@[simp, grind =]
lemma isApproxModifiedEntropyVec_iff {k : ℕ} {μ : (Fin k → ℝ) → ℝ} {ε₁ : ℝ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ} :
    IsApproxModifiedEntropyVec k μ ε₁ f ↔
      ∀ ⦃x y z : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
        |f x y z - f x (y + z) 0 - μ (y + z) * f 0 (y / (y + z)) (z / (y + z))| ≤ ε₁ :=
  Iff.rfl

/-- Exact ternary permutation symmetry of $f : \mathbb{R}^{3k} \to \mathbb{R}$ on
$(\mathbb{R}_+^k)^3$: $f(\sigma(x, y, z)) = f(x, y, z)$ for all $x, y, z \in \mathbb{R}_+^k$ and
$\sigma \in S_3$. -/
@[expose] def IsSymmetricTernaryOnNonnegVec (k : ℕ)
    (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y z : Fin k → ℝ⦄,
    x ∈ nonnegConeVec k → y ∈ nonnegConeVec k → z ∈ nonnegConeVec k →
      ∀ σ : Equiv.Perm (Fin 3),
        f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) = f x y z

/-- Definitional unfolding of `IsSymmetricTernaryOnNonnegVec`. -/
lemma isSymmetricTernaryOnNonnegVec_def (k : ℕ)
    (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ) :
    IsSymmetricTernaryOnNonnegVec k f ↔
      ∀ ⦃x y z : Fin k → ℝ⦄,
        x ∈ nonnegConeVec k → y ∈ nonnegConeVec k → z ∈ nonnegConeVec k →
          ∀ σ : Equiv.Perm (Fin 3),
            f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) = f x y z :=
  Iff.rfl

/-- Pointwise characterization of `IsSymmetricTernaryOnNonnegVec`. -/
@[simp, grind =]
lemma isSymmetricTernaryOnNonnegVec_iff {k : ℕ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ} :
    IsSymmetricTernaryOnNonnegVec k f ↔
      ∀ ⦃x y z : Fin k → ℝ⦄,
        x ∈ nonnegConeVec k → y ∈ nonnegConeVec k → z ∈ nonnegConeVec k →
          ∀ σ : Equiv.Perm (Fin 3),
            f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) = f x y z :=
  Iff.rfl

/-- In dimension $k = 1$, `IsSymmetricTernaryOnNonnegVec 1` coincides with
`IsSymmetricTernaryOnNonneg` via single-coordinate evaluation. -/
theorem isSymmetricTernaryOnNonnegVec_one_iff (f : ℝ → ℝ → ℝ → ℝ) :
    IsSymmetricTernaryOnNonnegVec 1 (fun x y z ↦ f (x 0) (y 0) (z 0)) ↔
      IsSymmetricTernaryOnNonneg f := by
  have hcoord : ∀ (x y z : ℝ) (j : Fin 3),
      (![(fun _ : Fin 1 ↦ x), (fun _ : Fin 1 ↦ y), (fun _ : Fin 1 ↦ z)] :
        Fin 3 → Fin 1 → ℝ) j 0 = (![x, y, z] : Fin 3 → ℝ) j := by
    rintro x y z ⟨_ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · omega
  have hcoord_vec : ∀ (x y z : Fin 1 → ℝ) (j : Fin 3),
      (![x, y, z] : Fin 3 → Fin 1 → ℝ) j 0 = (![x 0, y 0, z 0] : Fin 3 → ℝ) j := by
    rintro x y z ⟨_ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · omega
  constructor
  · intro hf x y z hx hy hz σ
    have h := hf (x := fun _ ↦ x) (y := fun _ ↦ y) (z := fun _ ↦ z)
      (fun _ ↦ hx) (fun _ ↦ hy) (fun _ ↦ hz) σ
    simpa only [hcoord x y z (σ 0), hcoord x y z (σ 1), hcoord x y z (σ 2)] using h
  · intro hf x y z hx hy hz σ
    have h := hf (hx 0) (hy 0) (hz 0) σ
    simpa only [hcoord_vec x y z (σ 0), hcoord_vec x y z (σ 1), hcoord_vec x y z (σ 2)] using h

/-- Approximate ternary permutation symmetry of $f : \mathbb{R}^{3k} \to \mathbb{R}$ on
$(\mathbb{R}_+^k)^3$ with tolerance $\varepsilon_2$. -/
@[expose] def IsApproxSymmetricTernaryOnNonnegVec (k : ℕ) (ε₂ : ℝ)
    (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y z : Fin k → ℝ⦄,
    x ∈ nonnegConeVec k → y ∈ nonnegConeVec k → z ∈ nonnegConeVec k →
      ∀ σ : Equiv.Perm (Fin 3),
        |f x y z - f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2))| ≤ ε₂

/-- Definitional unfolding of `IsApproxSymmetricTernaryOnNonnegVec`. -/
lemma isApproxSymmetricTernaryOnNonnegVec_def (k : ℕ) (ε₂ : ℝ)
    (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ) :
    IsApproxSymmetricTernaryOnNonnegVec k ε₂ f ↔
      ∀ ⦃x y z : Fin k → ℝ⦄,
        x ∈ nonnegConeVec k → y ∈ nonnegConeVec k → z ∈ nonnegConeVec k →
          ∀ σ : Equiv.Perm (Fin 3),
            |f x y z - f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2))| ≤ ε₂ :=
  Iff.rfl

/-- Pointwise characterization of `IsApproxSymmetricTernaryOnNonnegVec`. -/
@[simp, grind =]
lemma isApproxSymmetricTernaryOnNonnegVec_iff {k : ℕ} {ε₂ : ℝ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ} :
    IsApproxSymmetricTernaryOnNonnegVec k ε₂ f ↔
      ∀ ⦃x y z : Fin k → ℝ⦄,
        x ∈ nonnegConeVec k → y ∈ nonnegConeVec k → z ∈ nonnegConeVec k →
          ∀ σ : Equiv.Perm (Fin 3),
            |f x y z - f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2))| ≤ ε₂ :=
  Iff.rfl

/-- Zero-tolerance approximate ternary symmetry on $(\mathbb{R}_+^k)^3$ is equivalent to exact
ternary symmetry on $(\mathbb{R}_+^k)^3$. -/
theorem isApproxSymmetricTernaryOnNonnegVec_zero_iff {k : ℕ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ} :
    IsApproxSymmetricTernaryOnNonnegVec k 0 f ↔ IsSymmetricTernaryOnNonnegVec k f := by
  rw [isApproxSymmetricTernaryOnNonnegVec_def, isSymmetricTernaryOnNonnegVec_def]
  refine forall₃_congr fun x y z ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [abs_nonpos_iff, sub_eq_zero, eq_comm]

end ModifiedEntropyEquations

end Papers.arxiv_1307_0664
