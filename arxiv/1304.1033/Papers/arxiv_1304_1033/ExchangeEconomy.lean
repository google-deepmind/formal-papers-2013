module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carlos Hervés-Beloso and Monica Patriche,
"A Fixed Point Theorem and Equilibria of Abstract Economies with w-Upper Semicontinuous
Set-Valued Maps", arXiv:1304.1033 (v1), https://arxiv.org/abs/1304.1033. Original paper copyright
(c) 2013 Carlos Hervés-Beloso and Monica Patriche, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_1304_1033.Preliminaries

/-!
# Abstract Economies and Asymmetric-Information Exchange Economies

This module formalizes Yuan's two-constraint abstract economy model, its classical Borglin–Keiding
and Yannelis–Prabhakar specializations, preference correspondence counterexamples and Chateauneuf
order-interval irreflexivity criteria, and two-constraint exchange economy models under asymmetric
information and uncertain delivery.

For an agent index type $I$, topological strategy spaces $(X_i)_{i \in I}$, constraint maps
$A_i, B_i : \prod_j X_j \to \mathcal{P}(X_i)$, and preference maps
$P_i : \prod_j X_j \to \mathcal{P}(X_i)$, an equilibrium is a profile $x^\ast$ satisfying
$x_i^\ast \in \overline{B_i}(x^\ast)$ and $A_i(x^\ast) \cap P_i(x^\ast) = \emptyset$ for all
$i \in I$. Strict utility preferences $P_i(x) = \{y \mid u_i(x_i) < u_i(y)\}$ can violate
$x_i \notin \overline{P_i}(x)$ on $[0, 1]$, whereas order-interval preferences
$P_i(x) = \{y \mid u_i(x_i) < v_i(y)\}$ with lower semicontinuous $u_i$, upper semicontinuous
$v_i$, and $v_i < u_i$ satisfy $x_i \notin \overline{P_i}(x)$ globally. We also formalize two-period
pure exchange economies with asymmetric information over $\mathrm{Option}\,\Omega \times L$, prove
that equilibria of the associated $(|I| + 1)$-player abstract economy induce asymmetric-information
equilibria, establish closedness and convexity of the uncertain-delivery constraint $G_i$, and
construct an explicit two-agent, two-state boundary equilibrium in $\overline{B_i} \setminus B_i$.

## Main declarations

- `GameTheory.IsAbstractEconomyEquilibrium`, `GameTheory.IsBorglinKeidingEquilibrium`,
  `GameTheory.isBorglinKeidingEquilibrium_iff_of_isClosed_setValuedGraph`.
- `GameTheory.strictUtilityPreference`, `GameTheory.orderIntervalPreference`,
  `GameTheory.exists_mem_graphAdherence_strictUtilityPreference`,
  `GameTheory.notMem_graphAdherence_orderIntervalPreference`.
- `GameTheory.consumptionOrthant`, `GameTheory.pricePairing`, `GameTheory.IsPhysicallyFeasible`,
  `GameTheory.IsInformationallyFeasible`, `GameTheory.asymInfoBudget`, `GameTheory.asymInfoSet`,
  `GameTheory.IsAsymInfoEquilibrium`, `GameTheory.assocEconomySpace`,
  `GameTheory.assocProfileEquiv`, `GameTheory.assocSmallConstraint`,
  `GameTheory.assocInfoConstraint`, `GameTheory.assocBasePreference`, `GameTheory.assocPreference`,
  `GameTheory.assocBigConstraint`, `GameTheory.assocSmallConstraint_inter_assocPreference_subset`,
  `GameTheory.isAsymInfoEquilibrium_of_associatedEconomy`.
- `GameTheory.uncertainDeliveryConstraint`, `GameTheory.isClosed_uncertainDeliveryConstraint`,
  `GameTheory.convex_uncertainDeliveryConstraint`,
  `GameTheory.isAsymInfoEquilibrium_asymInfoWitness`.

## Source correspondence

- Paper: Carlos Hervés-Beloso and Monica Patriche, "A Fixed Point Theorem and Equilibria of
  Abstract Economies with w-Upper Semicontinuous Set-Valued Maps", `arXiv:1304.1033v1`, Sections
  4.1–4.2 (lines 392–620 of `main.tex`).
- Definitions 4.1–4.2 (lines 403–410): `IsAbstractEconomyEquilibrium`,
  `IsAbstractEconomyEquilibrium.mem_graphAdherence`,
  `IsAbstractEconomyEquilibrium.inter_eq_empty`.
- Remark 4.1 (lines 412–418): `IsBorglinKeidingEquilibrium`,
  `graphAdherence_eq_closure_of_isClosed_setValuedGraph`,
  `isBorglinKeidingEquilibrium_iff_of_isClosed_setValuedGraph`.
- Remark 4.2 (lines 420–433): `strictUtilityPreference`, `notMem_strictUtilityPreference_self`,
  `zero_mem_graphAdherence_strictUtilityPreference_Icc`,
  `exists_mem_graphAdherence_strictUtilityPreference`, `orderIntervalPreference`,
  `notMem_graphAdherence_orderIntervalPreference_of_lt`,
  `notMem_graphAdherence_orderIntervalPreference`,
  `nonempty_and_irreflexive_orderIntervalPreference_Icc`.
- Definitions 4.3–4.5 (lines 476–513): `consumptionOrthant`, `zero_mem_consumptionOrthant`,
  `isClosed_consumptionOrthant`, `convex_consumptionOrthant`, `pricePairing`,
  `continuous_pricePairing`, `pricePairing_add_right`, `pricePairing_sub`,
  `pricePairing_smul_right`, `pricePairing_sum_right`, `pricePairing_single_left`,
  `pricePairing_stdSimplex_single_left`, `IsPhysicallyFeasible`, `IsInformationallyFeasible`,
  `asymInfoBudget`, `pricePairing_le_of_mem_graphAdherence_asymInfoBudget`, `asymInfoSet`,
  `isInformationallyFeasible_iff_forall_mem_asymInfoSet`, `IsAsymInfoEquilibrium`.
- Definition 4.6, Remark 4.3 & Proposition 4.1 (lines 515–595): `assocEconomySpace`,
  `instTopologicalSpaceAssocEconomySpace`, `assocProfileEquiv`, `assocSmallConstraint`,
  `assocInfoConstraint`, `assocBasePreference`, `assocPreference`, `assocBigConstraint`,
  `assocSmallConstraint_inter_assocPreference_subset`,
  `graphAdherence_assocBigConstraint_some_eq`, `isAsymInfoEquilibrium_of_associatedEconomy`.
- Uncertain delivery & intended-domain equilibrium witness (lines 602–619):
  `uncertainDeliveryConstraint`, `zero_mem_uncertainDeliveryConstraint`,
  `isClosed_uncertainDeliveryConstraint`, `convex_uncertainDeliveryConstraint`,
  `isClosed_setValuedGraph_uncertainDeliveryConstraint`, `asymInfoWitnessSignal`,
  `asymInfoWitnessEndowment`, `asymInfoWitnessPref`, `asymInfoWitnessPrice`,
  `notMem_asymInfoBudget_asymInfoWitness`, `nonempty_preferred_infoSet_asymInfoWitness`,
  `isAbstractEconomyEquilibrium_asymInfoWitness`, `isAsymInfoEquilibrium_asymInfoWitness`.
-/

public section

namespace Papers.arxiv_1304_1033

open Set Filter Topology Convexity

namespace GameTheory

/-! ### Yuan's Two-Constraint Abstract Economy Model and Classical Specializations -/

/-- When a set-valued map $T : Y_1 \to \mathcal{P}(Y_2)$ has a closed graph in $Y_1 \times Y_2$,
its graph adherence $\overline{T}(x)$ coincides with the fiber closure $\overline{T(x)}$ for every
$x \in Y_1$. -/
lemma graphAdherence_eq_closure_of_isClosed_setValuedGraph {Y₁ Y₂ : Type*}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {T : Y₁ → Set Y₂}
    (hT : IsClosed (setValuedGraph T)) (x : Y₁) :
    graphAdherence T x = closure (T x) := by
  rw [graphAdherence_eq_self_of_isClosed_setValuedGraph hT x,
    closure_eq_self_of_isClosed_setValuedGraph hT x]

section AbstractEconomy

variable {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]

/-- Profile $x^\ast \in \prod_{i \in I} X_i$ is an equilibrium of the two-constraint abstract
economy $(X_i, A_i, P_i, B_i)_{i \in I}$ if $x_i^\ast \in \overline{B_i}(x^\ast)$ and
$A_i(x^\ast) \cap P_i(x^\ast) = \emptyset$ for every agent $i \in I$. -/
@[expose]
def IsAbstractEconomyEquilibrium (A P B : ∀ i, (∀ j, X j) → Set (X i))
    (xStar : ∀ i, X i) : Prop :=
  ∀ i, xStar i ∈ graphAdherence (B i) xStar ∧ A i xStar ∩ P i xStar = ∅

lemma isAbstractEconomyEquilibrium_def (A P B : ∀ i, (∀ j, X j) → Set (X i)) (xStar : ∀ i, X i) :
    IsAbstractEconomyEquilibrium A P B xStar =
      (∀ i, xStar i ∈ graphAdherence (B i) xStar ∧ A i xStar ∩ P i xStar = ∅) := rfl

@[simp, grind =] lemma isAbstractEconomyEquilibrium_iff
    {A P B : ∀ i, (∀ j, X j) → Set (X i)} {xStar : ∀ i, X i} :
    IsAbstractEconomyEquilibrium A P B xStar ↔
      ∀ i, xStar i ∈ graphAdherence (B i) xStar ∧ A i xStar ∩ P i xStar = ∅ := Iff.rfl

/-- At an abstract economy equilibrium $x^\ast$, every agent's coordinate $x_i^\ast$ belongs to the
graph adherence $\overline{B_i}(x^\ast)$. -/
lemma IsAbstractEconomyEquilibrium.mem_graphAdherence
    {A P B : ∀ i, (∀ j, X j) → Set (X i)} {xStar : ∀ i, X i}
    (h : IsAbstractEconomyEquilibrium A P B xStar) (i : I) :
    xStar i ∈ graphAdherence (B i) xStar := (h i).1

/-- At an abstract economy equilibrium $x^\ast$, the constraint value $A_i(x^\ast)$ and preference
value $P_i(x^\ast)$ are disjoint for every agent $i \in I$. -/
lemma IsAbstractEconomyEquilibrium.inter_eq_empty
    {A P B : ∀ i, (∀ j, X j) → Set (X i)} {xStar : ∀ i, X i}
    (h : IsAbstractEconomyEquilibrium A P B xStar) (i : I) : A i xStar ∩ P i xStar = ∅ := (h i).2

/-- Single-constraint Borglin–Keiding specialization of `IsAbstractEconomyEquilibrium` obtained
when both constraint correspondences coincide ($A_i = B_i$ for every $i \in I$). -/
@[expose]
def IsBorglinKeidingEquilibrium (B P : ∀ i, (∀ j, X j) → Set (X i))
    (xStar : ∀ i, X i) : Prop :=
  IsAbstractEconomyEquilibrium B P B xStar

lemma isBorglinKeidingEquilibrium_def (B P : ∀ i, (∀ j, X j) → Set (X i)) (xStar : ∀ i, X i) :
    IsBorglinKeidingEquilibrium B P xStar = IsAbstractEconomyEquilibrium B P B xStar := rfl

@[simp, grind =] lemma isBorglinKeidingEquilibrium_iff
    {B P : ∀ i, (∀ j, X j) → Set (X i)} {xStar : ∀ i, X i} :
    IsBorglinKeidingEquilibrium B P xStar ↔
      ∀ i, xStar i ∈ graphAdherence (B i) xStar ∧ B i xStar ∩ P i xStar = ∅ := Iff.rfl

/-- When every constraint correspondence $B_i$ has a closed graph in $(\prod_j X_j) \times X_i$,
`IsBorglinKeidingEquilibrium B P xStar` reduces to the classical Yannelis–Prabhakar equilibrium
condition $x_i^\ast \in B_i(x^\ast)$ and $B_i(x^\ast) \cap P_i(x^\ast) = \emptyset$ for all
$i \in I$. -/
theorem isBorglinKeidingEquilibrium_iff_of_isClosed_setValuedGraph
    {B P : ∀ i, (∀ j, X j) → Set (X i)} (hB : ∀ i, IsClosed (setValuedGraph (B i)))
    {xStar : ∀ i, X i} :
    IsBorglinKeidingEquilibrium B P xStar ↔
      ∀ i, xStar i ∈ B i xStar ∧ B i xStar ∩ P i xStar = ∅ := by
  simp only [isBorglinKeidingEquilibrium_iff]
  exact forall_congr' fun i ↦ by rw [graphAdherence_eq_self_of_isClosed_setValuedGraph (hB i) xStar]

end AbstractEconomy

/-! ### Strict Utility Preferences vs. Chateauneuf Order-Interval Preferences -/

section PreferenceDefs

variable {I : Type*} {X : I → Type*}

/-- Standard strict utility preference correspondence sending a profile $x \in \prod_j X_j$ to
$\{y \in X_i \mid u(x_i) < u(y)\}$ for a real-valued utility $u : X_i \to \mathbb{R}$. -/
@[expose]
def strictUtilityPreference (i : I) (u : X i → ℝ) (x : ∀ j, X j) : Set (X i) :=
  {y : X i | u (x i) < u y}

lemma strictUtilityPreference_def (i : I) (u : X i → ℝ) (x : ∀ j, X j) :
    strictUtilityPreference i u x = {y : X i | u (x i) < u y} := rfl

@[simp, grind =] lemma mem_strictUtilityPreference_iff
    {i : I} {u : X i → ℝ} {x : ∀ j, X j} {y : X i} :
    y ∈ strictUtilityPreference i u x ↔ u (x i) < u y := Iff.rfl

/-- Strict utility preferences are pointwise irreflexive: $x_i \notin P_i(x)$ for every profile
$x$. -/
lemma notMem_strictUtilityPreference_self (i : I) (u : X i → ℝ) (x : ∀ j, X j) :
    x i ∉ strictUtilityPreference i u x := by simp

/-- Chateauneuf order-interval preference correspondence sending a profile $x \in \prod_j X_j$ to
$\{y \in X_i \mid u(x_i) < v(y)\}$ for threshold functions $u, v : X_i \to \mathbb{R}$. -/
@[expose]
def orderIntervalPreference (i : I) (u v : X i → ℝ) (x : ∀ j, X j) : Set (X i) :=
  {y : X i | u (x i) < v y}

lemma orderIntervalPreference_def (i : I) (u v : X i → ℝ) (x : ∀ j, X j) :
    orderIntervalPreference i u v x = {y : X i | u (x i) < v y} := rfl

@[simp, grind =] lemma mem_orderIntervalPreference_iff
    {i : I} {u v : X i → ℝ} {x : ∀ j, X j} {y : X i} :
    y ∈ orderIntervalPreference i u v x ↔ u (x i) < v y := Iff.rfl

end PreferenceDefs

section PreferenceIrreflexivity

/-- On the single-agent strategy space $X_{()} = [0, 1]$ with identity utility $u(y) = y$, the
profile $x_{()} = 0$ belongs to the graph adherence $\overline{P_{()}}(x)$ of
`strictUtilityPreference () Subtype.val`, even though $0 \notin P_{()}(x)$. -/
theorem zero_mem_graphAdherence_strictUtilityPreference_Icc :
    let x : Unit → Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
    x () ∈ graphAdherence (strictUtilityPreference () Subtype.val) x := by
  intro x
  refine closure_subset_graphAdherence (strictUtilityPreference () Subtype.val) x ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  let t : ℝ := min 1 (ε / 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hε)
  refine ⟨⟨t, ht_pos.le, min_le_left 1 (ε / 2)⟩, by simpa [x] using ht_pos, ?_⟩
  change |0 - t| < ε; rw [zero_sub, abs_neg, abs_of_pos ht_pos]
  exact (min_le_right 1 (ε / 2)).trans_lt (half_lt_self hε)

/-- Concrete counterexample showing that graph-adherence irreflexivity
$x_i \notin \overline{P_i}(x)$ fails in general for standard strict utility preferences on
$[0, 1]$. -/
theorem exists_mem_graphAdherence_strictUtilityPreference :
    ∃ x : Unit → Icc (0 : ℝ) 1,
      x () ∈ graphAdherence (strictUtilityPreference () Subtype.val) x :=
  ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩, zero_mem_graphAdherence_strictUtilityPreference_Icc⟩

/-- Pointwise graph-adherence irreflexivity for Chateauneuf order-interval preferences: if $u$ is
lower semicontinuous, $v$ is upper semicontinuous, and $v(x_i) < u(x_i)$ at profile $x$, then
$x_i \notin \overline{P_i}(x)$. -/
theorem notMem_graphAdherence_orderIntervalPreference_of_lt {I : Type*} {X : I → Type*}
    [∀ j, TopologicalSpace (X j)] {i : I} {u v : X i → ℝ}
    (hu : LowerSemicontinuous u) (hv : UpperSemicontinuous v) {x : ∀ j, X j}
    (hvu : v (x i) < u (x i)) :
    x i ∉ graphAdherence (orderIntervalPreference i u v) x := by
  intro hx; obtain ⟨c, hvc, hcu⟩ := exists_between hvu
  have hU_open : IsOpen {z : ∀ j, X j | c < u (z i)} := (hu.isOpen c).preimage (continuous_apply i)
  rw [mem_graphAdherence_iff, mem_closure_iff] at hx
  rcases hx ({z : ∀ j, X j | c < u (z i)} ×ˢ {y : X i | v y < c})
      (hU_open.prod (hv.isOpen c)) ⟨hcu, hvc⟩ with ⟨⟨z, y⟩, ⟨hzU, hyV⟩, hzyG⟩
  rw [mem_setValuedGraph_iff, mem_orderIntervalPreference_iff] at hzyG
  change c < u (z i) at hzU; change v y < c at hyV; linarith

/-- Global graph-adherence irreflexivity for Chateauneuf order-interval preferences: if $u$ is
lower semicontinuous, $v$ is upper semicontinuous, and $v(y) < u(y)$ for all $y \in X_i$, then
$x_i \notin \overline{P_i}(x)$ for every profile $x \in \prod_j X_j$. -/
theorem notMem_graphAdherence_orderIntervalPreference {I : Type*} {X : I → Type*}
    [∀ j, TopologicalSpace (X j)] {i : I} {u v : X i → ℝ}
    (hu : LowerSemicontinuous u) (hv : UpperSemicontinuous v) (hvu : ∀ y : X i, v y < u y)
    (x : ∀ j, X j) :
    x i ∉ graphAdherence (orderIntervalPreference i u v) x :=
  notMem_graphAdherence_orderIntervalPreference_of_lt hu hv (hvu (x i))

/-- Non-vacuity benchmark on $[0, 1]$: with $v(y) = y$ and $u(y) = y + 1/2$, the order-interval
preference correspondence is nonempty at $x_{()} = 0$ while satisfying
$x_{()} \notin \overline{P_{()}}(x)$ for every profile $x : \mathrm{Unit} \to [0, 1]$. -/
theorem nonempty_and_irreflexive_orderIntervalPreference_Icc :
    let u : Icc (0 : ℝ) 1 → ℝ := fun y ↦ (y : ℝ) + 1 / 2
    let v : Icc (0 : ℝ) 1 → ℝ := Subtype.val
    let x₀ : Unit → Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
    (orderIntervalPreference () u v x₀).Nonempty ∧
      ∀ x : Unit → Icc (0 : ℝ) 1, x () ∉ graphAdherence (orderIntervalPreference () u v) x := by
  intro u v x₀; refine ⟨⟨⟨1, zero_le_one, le_rfl⟩, by simp [u, v, x₀]; norm_num⟩, ?_⟩
  refine notMem_graphAdherence_orderIntervalPreference
    (semicontinuous_iff_isOpen.mpr fun c ↦
      isOpen_lt continuous_const (continuous_subtype_val.add continuous_const))
    (semicontinuous_iff_isOpen.mpr fun c ↦ isOpen_lt continuous_subtype_val continuous_const)
    fun y ↦ by simp only [u, v]; linarith

end PreferenceIrreflexivity

/-! ### Pure Exchange Economy with Asymmetric Information -/

section ConsumptionOrthant

/-- Nonnegative consumption orthant $\mathbb{R}_+^{\mathrm{Option}\,\Omega \times L}$ of two-period
state-contingent commodity bundles, indexing period $0$ by `none` and future state $s \in \Omega$
by `some s`. -/
@[expose]
def consumptionOrthant (Ω L : Type*) : Set (Option Ω × L → ℝ) := {y | ∀ k, 0 ≤ y k}

lemma consumptionOrthant_def (Ω L : Type*) :
    consumptionOrthant Ω L = {y | ∀ k, 0 ≤ y k} := rfl

@[simp, grind =] lemma mem_consumptionOrthant_iff {Ω L : Type*} {y : Option Ω × L → ℝ} :
    y ∈ consumptionOrthant Ω L ↔ ∀ k, 0 ≤ y k := Iff.rfl

/-- The zero commodity bundle belongs to `consumptionOrthant Ω L`. -/
lemma zero_mem_consumptionOrthant (Ω L : Type*) :
    (0 : Option Ω × L → ℝ) ∈ consumptionOrthant Ω L := fun _ ↦ le_rfl

/-- The consumption orthant `consumptionOrthant Ω L` is closed in
$\mathbb{R}^{\mathrm{Option}\,\Omega \times L}$. -/
lemma isClosed_consumptionOrthant (Ω L : Type*) : IsClosed (consumptionOrthant Ω L) := by
  have heq : consumptionOrthant Ω L = ⋂ k : Option Ω × L, {y | 0 ≤ y k} := by ext y; simp
  rw [heq]; exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)

/-- The consumption orthant `consumptionOrthant Ω L` is convex over $\mathbb{R}$. -/
lemma convex_consumptionOrthant (Ω L : Type*) : Convex ℝ (consumptionOrthant Ω L) :=
  fun _ hx _ hy _ _ ha hb _ k ↦ add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

end ConsumptionOrthant

section PricePairing

variable {K : Type*} [Fintype K]

/-- Finite-dimensional bilinear price-bundle pairing $p \cdot y = \sum_{k \in K} p_k y_k$. -/
@[expose]
def pricePairing (p y : K → ℝ) : ℝ := ∑ k, p k * y k

lemma pricePairing_def (p y : K → ℝ) : pricePairing p y = ∑ k, p k * y k := rfl

@[simp, grind =] lemma pricePairing_apply (p y : K → ℝ) : pricePairing p y = ∑ k, p k * y k := rfl

/-- Joint continuity of `pricePairing` on $(K \to \mathbb{R}) \times (K \to \mathbb{R})$. -/
lemma continuous_pricePairing :
    Continuous (fun q : (K → ℝ) × (K → ℝ) ↦ pricePairing q.1 q.2) := by
  simp only [pricePairing_apply]; fun_prop

/-- Pairing any price vector with the zero bundle evaluates to $0$. -/
lemma pricePairing_zero_right (p : K → ℝ) : pricePairing p 0 = 0 := by simp

/-- Right additivity of `pricePairing`. -/
lemma pricePairing_add_right (p y₁ y₂ : K → ℝ) :
    pricePairing p (y₁ + y₂) = pricePairing p y₁ + pricePairing p y₂ := by
  simp only [pricePairing_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right subtraction linearity of `pricePairing`. -/
lemma pricePairing_sub (p y₁ y₂ : K → ℝ) :
    pricePairing p (y₁ - y₂) = pricePairing p y₁ - pricePairing p y₂ := by
  simp only [pricePairing_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Right scalar homogeneity of `pricePairing`. -/
lemma pricePairing_smul_right (c : ℝ) (p y : K → ℝ) :
    pricePairing p (c • y) = c * pricePairing p y := by
  simp only [pricePairing_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right finite-sum linearity of `pricePairing`. -/
lemma pricePairing_sum_right {ι : Type*} (s : Finset ι) (p : K → ℝ) (f : ι → K → ℝ) :
    pricePairing p (∑ i ∈ s, f i) = ∑ i ∈ s, pricePairing p (f i) := by
  simp only [pricePairing_apply, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- Pairing a finitely supported point-mass vector `Finsupp.single k c` on the left evaluates
$c \cdot y_k$. -/
lemma pricePairing_single_left (k : K) (c : ℝ) (y : K → ℝ) :
    pricePairing (Finsupp.single k c) y = c * y k := by
  classical rw [pricePairing_apply, Fintype.sum_eq_single k]
  · simp
  · intro j hjk; rw [Finsupp.single_eq_of_ne hjk, zero_mul]

/-- Pairing a standard-simplex vertex `StdSimplex.single k` on the left extracts the $k$-th
coordinate $y_k$. -/
lemma pricePairing_stdSimplex_single_left (k : K) (y : K → ℝ) :
    pricePairing (StdSimplex.single (R := ℝ) k).weights y = y k := by
  simpa using pricePairing_single_left k 1 y

end PricePairing

section FeasibilityAndInfo

/-- Allocation $x = (x^i)_{i \in I}$ is physically feasible with respect to initial endowments
$e = (e^i)_{i \in I}$ if $\sum_{i \in I} x_k^i \le \sum_{i \in I} e_k^i$ for every dated-contingent
commodity $k \in \mathrm{Option}\,\Omega \times L$. -/
@[expose]
def IsPhysicallyFeasible {I Ω L : Type*} [Fintype I]
    (e x : I → consumptionOrthant Ω L) : Prop :=
  ∀ k : Option Ω × L, ∑ i, (x i : Option Ω × L → ℝ) k ≤ ∑ i, (e i : Option Ω × L → ℝ) k

lemma isPhysicallyFeasible_def {I Ω L : Type*} [Fintype I] (e x : I → consumptionOrthant Ω L) :
    IsPhysicallyFeasible e x =
      (∀ k : Option Ω × L, ∑ i, (x i : Option Ω × L → ℝ) k ≤ ∑ i, (e i : Option Ω × L → ℝ) k) :=
  rfl

@[simp, grind =] lemma isPhysicallyFeasible_iff {I Ω L : Type*} [Fintype I]
    {e x : I → consumptionOrthant Ω L} :
    IsPhysicallyFeasible e x ↔
      ∀ k : Option Ω × L, ∑ i, (x i : Option Ω × L → ℝ) k ≤ ∑ i, (e i : Option Ω × L → ℝ) k :=
  Iff.rfl

/-- Information constraint correspondence $I_i : \Delta \to
\mathcal{P}(\mathbb{R}_+^{\mathrm{Option}\,\Omega \times L})$ sending a price $p \in \Delta$ to the
set of bundles whose second-period coordinates agree across states indistinguishable under
$\pi_i(p)$. -/
@[expose]
def asymInfoSet {Ω L Signal : Type*}
    (πi : StdSimplex ℝ (Option Ω × L) → Ω → Signal)
    (p : StdSimplex ℝ (Option Ω × L)) : Set (consumptionOrthant Ω L) :=
  {y : consumptionOrthant Ω L | ∀ s s', πi p s = πi p s' →
    ∀ g : L, (y : Option Ω × L → ℝ) (some s, g) = (y : Option Ω × L → ℝ) (some s', g)}

lemma asymInfoSet_def {Ω L Signal : Type*} (πi : StdSimplex ℝ (Option Ω × L) → Ω → Signal)
    (p : StdSimplex ℝ (Option Ω × L)) :
    asymInfoSet πi p = {y : consumptionOrthant Ω L | ∀ s s', πi p s = πi p s' →
      ∀ g : L, (y : Option Ω × L → ℝ) (some s, g) = (y : Option Ω × L → ℝ) (some s', g)} := rfl

@[simp, grind =] lemma mem_asymInfoSet_iff {Ω L Signal : Type*}
    {πi : StdSimplex ℝ (Option Ω × L) → Ω → Signal}
    {p : StdSimplex ℝ (Option Ω × L)} {y : consumptionOrthant Ω L} :
    y ∈ asymInfoSet πi p ↔ ∀ s s', πi p s = πi p s' →
      ∀ g : L, (y : Option Ω × L → ℝ) (some s, g) = (y : Option Ω × L → ℝ) (some s', g) := Iff.rfl

variable {I Ω L : Type*} {S : I → Type*}

/-- Allocation $x = (x^i)_{i \in I}$ is informationally feasible at price $p \in \Delta$ under
price-dependent private signals $\widehat{\pi}_i(p) : \Omega \to S_i$ if for every agent $i \in I$
and every pair of states $s, s' \in \Omega$ with $\widehat{\pi}_i(p)(s) = \widehat{\pi}_i(p)(s')$,
agent $i$'s second-period consumption satisfies $x_s^i = x_{s'}^i$. -/
@[expose]
def IsInformationallyFeasible (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i)
    (p : StdSimplex ℝ (Option Ω × L)) (x : I → consumptionOrthant Ω L) : Prop :=
  ∀ i s s', πHat i p s = πHat i p s' →
    ∀ g : L, (x i : Option Ω × L → ℝ) (some s, g) = (x i : Option Ω × L → ℝ) (some s', g)

lemma isInformationallyFeasible_def (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i)
    (p : StdSimplex ℝ (Option Ω × L)) (x : I → consumptionOrthant Ω L) :
    IsInformationallyFeasible πHat p x = (∀ i s s', πHat i p s = πHat i p s' →
      ∀ g : L, (x i : Option Ω × L → ℝ) (some s, g) = (x i : Option Ω × L → ℝ) (some s', g)) := rfl

@[simp, grind =]
lemma isInformationallyFeasible_iff {πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i}
    {p : StdSimplex ℝ (Option Ω × L)} {x : I → consumptionOrthant Ω L} :
    IsInformationallyFeasible πHat p x ↔ ∀ i s s', πHat i p s = πHat i p s' →
      ∀ g : L, (x i : Option Ω × L → ℝ) (some s, g) = (x i : Option Ω × L → ℝ) (some s', g) :=
  Iff.rfl

/-- An allocation $x$ is informationally feasible at $p$ if and only if $x^i \in I_i(p)$ for every
agent $i \in I$. -/
lemma isInformationallyFeasible_iff_forall_mem_asymInfoSet
    {πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i}
    {p : StdSimplex ℝ (Option Ω × L)} {x : I → consumptionOrthant Ω L} :
    IsInformationallyFeasible πHat p x ↔ ∀ i, x i ∈ asymInfoSet (πHat i) p := Iff.rfl

end FeasibilityAndInfo

section BudgetAndEquilibrium

variable {Ω L : Type*} [Fintype Ω] [Fintype L]

/-- Strict budget correspondence $B_i : \Delta \to \mathcal{P}(\mathbb{R}_+^{\mathrm{Option}\,\Omega
\times L})$ of an agent with endowment $e^i$, sending $p \in \Delta$ to
$\{y \in \mathbb{R}_+^{\mathrm{Option}\,\Omega \times L} \mid p \cdot y < p \cdot e^i\}$. -/
@[expose]
def asymInfoBudget (ei : consumptionOrthant Ω L) (p : StdSimplex ℝ (Option Ω × L)) :
    Set (consumptionOrthant Ω L) :=
  {y : consumptionOrthant Ω L |
    pricePairing p.weights (y : Option Ω × L → ℝ) < pricePairing p.weights (ei : Option Ω × L → ℝ)}

lemma asymInfoBudget_def (ei : consumptionOrthant Ω L) (p : StdSimplex ℝ (Option Ω × L)) :
    asymInfoBudget ei p = {y : consumptionOrthant Ω L |
      pricePairing p.weights (y : Option Ω × L → ℝ) <
        pricePairing p.weights (ei : Option Ω × L → ℝ)} := rfl

@[simp, grind =] lemma mem_asymInfoBudget_iff {ei y : consumptionOrthant Ω L}
    {p : StdSimplex ℝ (Option Ω × L)} :
    y ∈ asymInfoBudget ei p ↔ pricePairing p.weights (y : Option Ω × L → ℝ) <
      pricePairing p.weights (ei : Option Ω × L → ℝ) := Iff.rfl

private lemma continuous_stdSimplex_weights_fn (K : Type*) :
    Continuous (fun p : StdSimplex ℝ K ↦ (p.weights : K → ℝ)) :=
  continuous_pi fun k ↦ StdSimplex.continuous_weights_apply ℝ k

/-- Every bundle $y$ in the graph adherence $\overline{B_i}(p)$ of the strict budget correspondence
satisfies the weak budget inequality $p \cdot y \le p \cdot e^i$. -/
theorem pricePairing_le_of_mem_graphAdherence_asymInfoBudget
    {ei y : consumptionOrthant Ω L} {p : StdSimplex ℝ (Option Ω × L)}
    (hy : y ∈ graphAdherence (asymInfoBudget ei) p) :
    pricePairing p.weights (y : Option Ω × L → ℝ) ≤
      pricePairing p.weights (ei : Option Ω × L → ℝ) := by
  have hw : Continuous (fun qz : StdSimplex ℝ (Option Ω × L) × consumptionOrthant Ω L ↦
      (qz.1.weights : Option Ω × L → ℝ)) :=
    (continuous_stdSimplex_weights_fn (Option Ω × L)).comp continuous_fst
  have hC : IsClosed {qz : StdSimplex ℝ (Option Ω × L) × consumptionOrthant Ω L |
      pricePairing qz.1.weights (qz.2 : Option Ω × L → ℝ) ≤
        pricePairing qz.1.weights (ei : Option Ω × L → ℝ)} :=
    isClosed_le (continuous_pricePairing.comp (hw.prodMk (continuous_subtype_val.comp
      continuous_snd))) (continuous_pricePairing.comp (hw.prodMk continuous_const))
  exact closure_minimal
    (fun _ hqz ↦ (mem_asymInfoBudget_iff.mp (mem_setValuedGraph_iff.mp hqz)).le) hC
    (mem_graphAdherence_iff.mp hy)

end BudgetAndEquilibrium

section AsymInfoEquilibrium

variable {I Ω L : Type*} [Fintype I] [Fintype Ω] [Fintype L] {S : I → Type*}

/-- Pair $(x^\ast, p^\ast)$ is an equilibrium of the pure exchange economy with asymmetric
information $(I, \Omega, \widehat{\pi}_i, Q_i', e^i)_{i \in I}$ if $x^\ast$ is physically feasible,
$(x^\ast)^i \in \overline{I_i}(p^\ast) \cap \overline{B_i}(p^\ast)$ for every $i \in I$, and no
bundle $y \in Q_i'(x^\ast) \cap I_i(p^\ast)$ belongs to the strict budget set $B_i(p^\ast)$. -/
@[expose]
def IsAsymInfoEquilibrium (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i)
    (Q' : I → (I → consumptionOrthant Ω L) → Set (consumptionOrthant Ω L))
    (e xStar : I → consumptionOrthant Ω L) (pStar : StdSimplex ℝ (Option Ω × L)) : Prop :=
  IsPhysicallyFeasible e xStar ∧ ∀ i, xStar i ∈ graphAdherence (asymInfoSet (πHat i)) pStar ∩
      graphAdherence (asymInfoBudget (e i)) pStar ∧
    ∀ y ∈ Q' i xStar ∩ asymInfoSet (πHat i) pStar, y ∉ asymInfoBudget (e i) pStar

lemma isAsymInfoEquilibrium_def (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i)
    (Q' : I → (I → consumptionOrthant Ω L) → Set (consumptionOrthant Ω L))
    (e xStar : I → consumptionOrthant Ω L) (pStar : StdSimplex ℝ (Option Ω × L)) :
    IsAsymInfoEquilibrium πHat Q' e xStar pStar =
      (IsPhysicallyFeasible e xStar ∧ ∀ i, xStar i ∈ graphAdherence (asymInfoSet (πHat i)) pStar ∩
          graphAdherence (asymInfoBudget (e i)) pStar ∧
        ∀ y ∈ Q' i xStar ∩ asymInfoSet (πHat i) pStar, y ∉ asymInfoBudget (e i) pStar) := rfl

@[simp, grind =] lemma isAsymInfoEquilibrium_iff {πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i}
    {Q' : I → (I → consumptionOrthant Ω L) → Set (consumptionOrthant Ω L)}
    {e xStar : I → consumptionOrthant Ω L} {pStar : StdSimplex ℝ (Option Ω × L)} :
    IsAsymInfoEquilibrium πHat Q' e xStar pStar ↔
      IsPhysicallyFeasible e xStar ∧ ∀ i, xStar i ∈ graphAdherence (asymInfoSet (πHat i)) pStar ∩
          graphAdherence (asymInfoBudget (e i)) pStar ∧
        ∀ y ∈ Q' i xStar ∩ asymInfoSet (πHat i) pStar, y ∉ asymInfoBudget (e i) pStar := Iff.rfl

end AsymInfoEquilibrium

/-! ### Associated $(|I| + 1)$-Agent Abstract Economy and Equilibrium Transfer -/

section AssociatedSpace

/-- Player action space family over `Option I` for the associated $(|I| + 1)$-player abstract
economy, assigning `consumptionOrthant Ω L` to each consumer `some i` and the price simplex
`StdSimplex ℝ (Option Ω × L)` to the market maker `none`. -/
abbrev assocEconomySpace (I Ω L : Type*) : Option I → Type _
  | some _ => consumptionOrthant Ω L
  | none => StdSimplex ℝ (Option Ω × L)

/-- Product-coordinate topology on `assocEconomySpace I Ω L idx`, matching the subspace topology on
`consumptionOrthant Ω L` for `some i` and the standard simplex topology for `none`. -/
noncomputable instance instTopologicalSpaceAssocEconomySpace (I Ω L : Type*) :
    ∀ idx : Option I, TopologicalSpace (assocEconomySpace I Ω L idx)
  | some _ => inferInstance
  | none => inferInstance

variable {I Ω L : Type*}

/-- Canonical homeomorphism between allocation-price pairs $(x, p) \in (\prod_{i \in I} X_i) \times
\Delta$ and profiles of the associated $(|I| + 1)$-player abstract economy over `Option I`. -/
@[expose]
noncomputable def assocProfileEquiv :
    ((I → consumptionOrthant Ω L) × StdSimplex ℝ (Option Ω × L)) ≃ₜ
      (∀ idx : Option I, assocEconomySpace I Ω L idx) where
  toFun xp | some i => xp.1 i | none => xp.2
  invFun z := (fun i ↦ z (some i), z none)
  left_inv xp := by cases xp; rfl
  right_inv z := by ext idx; cases idx <;> rfl
  continuous_toFun := continuous_pi fun
    | some i => (continuous_apply i).comp continuous_fst
    | none => continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply (some i)).prodMk (continuous_apply none)

@[simp] lemma assocProfileEquiv_apply_some
    (xp : (I → consumptionOrthant Ω L) × StdSimplex ℝ (Option Ω × L)) (i : I) :
    assocProfileEquiv xp (some i) = xp.1 i := rfl

@[simp] lemma assocProfileEquiv_apply_none
    (xp : (I → consumptionOrthant Ω L) × StdSimplex ℝ (Option Ω × L)) :
    assocProfileEquiv xp none = xp.2 := rfl

@[simp] lemma assocProfileEquiv_symm_apply (z : ∀ idx : Option I, assocEconomySpace I Ω L idx) :
    assocProfileEquiv.symm z = (fun i ↦ z (some i), z none) := rfl

/-- Information constraint correspondence $I_{\mathrm{idx}}$ of the associated abstract economy,
equal to $I_i(p)$ for consumer `some i` and the full simplex $\Delta$ for `none`. -/
@[expose]
def assocInfoConstraint {S : I → Type*}
    (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i) :
    ∀ idx : Option I, (∀ j : Option I, assocEconomySpace I Ω L j) →
      Set (assocEconomySpace I Ω L idx)
  | some i, z => asymInfoSet (πHat i) (z none)
  | none, _ => univ

@[simp, grind =] lemma assocInfoConstraint_some {S : I → Type*}
    (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i) (i : I)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocInfoConstraint πHat (some i) z = asymInfoSet (πHat i) (z none) := rfl

@[simp, grind =] lemma assocInfoConstraint_none {S : I → Type*}
    (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocInfoConstraint πHat none z = univ := rfl

end AssociatedSpace

section AssociatedConstraints

variable {I Ω L : Type*} [Fintype Ω] [Fintype L]

/-- First constraint correspondence $A_{\mathrm{idx}}$ of the associated abstract economy, equal to
the strict budget set $B_i(p)$ for consumer `some i` and the full simplex $\Delta$ for `none`. -/
@[expose]
def assocSmallConstraint (e : I → consumptionOrthant Ω L) :
    ∀ idx : Option I, (∀ j : Option I, assocEconomySpace I Ω L j) →
      Set (assocEconomySpace I Ω L idx)
  | some i, z => asymInfoBudget (e i) (z none)
  | none, _ => univ

@[simp, grind =] lemma assocSmallConstraint_some (e : I → consumptionOrthant Ω L) (i : I)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocSmallConstraint e (some i) z = asymInfoBudget (e i) (z none) := rfl

@[simp, grind =] lemma assocSmallConstraint_none (e : I → consumptionOrthant Ω L)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocSmallConstraint e none z = univ := rfl

section BigConstraint

variable {S : I → Type*} (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i)
  (e : I → consumptionOrthant Ω L)

/-- Second constraint correspondence $B_{\mathrm{idx}}(z) = A_{\mathrm{idx}}(z) \cap
I_{\mathrm{idx}}(z)$ of the associated $(|I| + 1)$-player abstract economy. -/
@[expose]
def assocBigConstraint (idx : Option I)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    Set (assocEconomySpace I Ω L idx) :=
  assocSmallConstraint e idx z ∩ assocInfoConstraint πHat idx z

lemma assocBigConstraint_def (idx : Option I) (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocBigConstraint πHat e idx z =
      assocSmallConstraint e idx z ∩ assocInfoConstraint πHat idx z := rfl

@[simp, grind =] lemma assocBigConstraint_some (i : I)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocBigConstraint πHat e (some i) z =
      asymInfoBudget (e i) (z none) ∩ asymInfoSet (πHat i) (z none) := rfl

@[simp, grind =] lemma assocBigConstraint_none (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocBigConstraint πHat e none z = univ := inter_univ _

end BigConstraint

private lemma graphAdherence_comp_subset {X₁ X₂ Y : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    {f : X₁ → X₂} (hf : Continuous f) (T : X₂ → Set Y) (x : X₁) :
    graphAdherence (fun z ↦ T (f z)) x ⊆ graphAdherence T (f x) := by
  intro y hy; rw [mem_graphAdherence_iff] at hy ⊢
  have hpre : setValuedGraph (fun z ↦ T (f z)) = Prod.map f id ⁻¹' setValuedGraph T := by
    ext ⟨z, w⟩; simp
  rw [hpre] at hy; exact (hf.prodMap continuous_id).closure_preimage_subset (setValuedGraph T) hy

/-- For every consumer $i \in I$ and profile $z$, the graph adherence of `assocBigConstraint` at
`some i` equals the graph adherence on $\Delta$ of $p \mapsto B_i(p) \cap I_i(p)$ at
$z_{\mathrm{none}}$. -/
lemma graphAdherence_assocBigConstraint_some_eq {S : I → Type*}
    (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i) (e : I → consumptionOrthant Ω L) (i : I)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    graphAdherence (assocBigConstraint πHat e (some i)) z =
      graphAdherence (fun p ↦ asymInfoBudget (e i) p ∩ asymInfoSet (πHat i) p) (z none) := by
  let F : StdSimplex ℝ (Option Ω × L) → Set (consumptionOrthant Ω L) :=
    fun p ↦ asymInfoBudget (e i) p ∩ asymInfoSet (πHat i) p
  have hfun : assocBigConstraint πHat e (some i) = fun w ↦ F (w none) :=
    funext (assocBigConstraint_some πHat e i)
  have hproj : Continuous (fun w : ∀ j : Option I, assocEconomySpace I Ω L j ↦ w none) :=
    continuous_apply none
  refine Subset.antisymm (hfun ▸ graphAdherence_comp_subset hproj F z) ?_
  let g : StdSimplex ℝ (Option Ω × L) → ∀ j : Option I, assocEconomySpace I Ω L j :=
    fun p idx ↦ match idx with | some j => z (some j) | none => p
  have hg : Continuous g := continuous_pi fun | some _ => continuous_const | none => continuous_id
  have hgz : g (z none) = z := by ext idx; cases idx <;> rfl
  have hcomp : (fun p ↦ assocBigConstraint πHat e (some i) (g p)) = F := by ext p y; rfl
  have hsub := graphAdherence_comp_subset hg (assocBigConstraint πHat e (some i)) (z none)
  rwa [hcomp, hgz] at hsub

end AssociatedConstraints

section AssociatedTransfer

variable {I Ω L : Type*} [Fintype I] [Fintype Ω] [Fintype L]

section BasePref

variable (e : I → consumptionOrthant Ω L)
  (Q' : I → (I → consumptionOrthant Ω L) → Set (consumptionOrthant Ω L))

/-- Base preference correspondence $Q_{\mathrm{idx}}$ of the associated abstract economy, equal to
$Q_i'(x)$ for consumer `some i` and $\{q \in \Delta \mid p \cdot \sum_i (x^i - e^i) < q \cdot
\sum_i (x^i - e^i)\}$ for the market maker `none`. -/
@[expose]
def assocBasePreference :
    ∀ idx : Option I, (∀ j : Option I, assocEconomySpace I Ω L j) →
      Set (assocEconomySpace I Ω L idx)
  | some i, z => Q' i (fun j ↦ z (some j))
  | none, z => {q : StdSimplex ℝ (Option Ω × L) |
      pricePairing (z none).weights
        (∑ i, ((z (some i) : Option Ω × L → ℝ) - (e i : Option Ω × L → ℝ))) <
      pricePairing q.weights
        (∑ i, ((z (some i) : Option Ω × L → ℝ) - (e i : Option Ω × L → ℝ)))}

@[simp, grind =] lemma assocBasePreference_some (i : I)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocBasePreference e Q' (some i) z = Q' i (fun j ↦ z (some j)) := rfl

@[simp, grind =] lemma assocBasePreference_none_def
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocBasePreference e Q' none z = {q : StdSimplex ℝ (Option Ω × L) |
      pricePairing (z none).weights
        (∑ i, ((z (some i) : Option Ω × L → ℝ) - (e i : Option Ω × L → ℝ))) <
      pricePairing q.weights
        (∑ i, ((z (some i) : Option Ω × L → ℝ) - (e i : Option Ω × L → ℝ)))} := rfl

end BasePref

/-- Membership characterization of the market maker's base preference set $Q_{n+1}(x, p)$. -/
@[grind =] lemma mem_assocBasePreference_none_iff {e : I → consumptionOrthant Ω L}
    {Q' : I → (I → consumptionOrthant Ω L) → Set (consumptionOrthant Ω L)}
    {z : ∀ j : Option I, assocEconomySpace I Ω L j} {q : StdSimplex ℝ (Option Ω × L)} :
    q ∈ assocBasePreference e Q' none z ↔
      pricePairing (z none).weights
        (∑ i, ((z (some i) : Option Ω × L → ℝ) - (e i : Option Ω × L → ℝ))) <
      pricePairing q.weights
        (∑ i, ((z (some i) : Option Ω × L → ℝ) - (e i : Option Ω × L → ℝ))) := Iff.rfl

section AssocPref

variable {S : I → Type*} (πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i)
  (e : I → consumptionOrthant Ω L)
  (Q' : I → (I → consumptionOrthant Ω L) → Set (consumptionOrthant Ω L))

/-- Preference correspondence $P_{\mathrm{idx}}(z) = Q_{\mathrm{idx}}(z) \cap I_{\mathrm{idx}}(z)$
of the associated $(|I| + 1)$-player abstract economy. -/
@[expose]
def assocPreference (idx : Option I)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    Set (assocEconomySpace I Ω L idx) :=
  assocBasePreference e Q' idx z ∩ assocInfoConstraint πHat idx z

lemma assocPreference_def (idx : Option I) (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocPreference πHat e Q' idx z =
      assocBasePreference e Q' idx z ∩ assocInfoConstraint πHat idx z := rfl

@[simp, grind =] lemma assocPreference_some (i : I)
    (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocPreference πHat e Q' (some i) z =
      Q' i (fun j ↦ z (some j)) ∩ asymInfoSet (πHat i) (z none) := rfl

@[simp, grind =] lemma assocPreference_none (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocPreference πHat e Q' none z = assocBasePreference e Q' none z := inter_univ _

/-- Compatibility inclusion $A_{\mathrm{idx}}(z) \cap P_{\mathrm{idx}}(z) \subseteq
B_{\mathrm{idx}}(z)$ for every player `idx : Option I` and profile $z$ in the associated abstract
economy. -/
lemma assocSmallConstraint_inter_assocPreference_subset
    (idx : Option I) (z : ∀ j : Option I, assocEconomySpace I Ω L j) :
    assocSmallConstraint e idx z ∩ assocPreference πHat e Q' idx z ⊆
      assocBigConstraint πHat e idx z :=
  fun _ ⟨hyA, _, hyI⟩ ↦ ⟨hyA, hyI⟩

end AssocPref

/-- Every equilibrium $(x^\ast, p^\ast)$ of the associated $(|I| + 1)$-player abstract economy is
an equilibrium of the pure exchange economy with asymmetric information. -/
theorem isAsymInfoEquilibrium_of_associatedEconomy {S : I → Type*}
    {πHat : ∀ i, StdSimplex ℝ (Option Ω × L) → Ω → S i}
    {Q' : I → (I → consumptionOrthant Ω L) → Set (consumptionOrthant Ω L)}
    {e xStar : I → consumptionOrthant Ω L} {pStar : StdSimplex ℝ (Option Ω × L)}
    (heq : IsAbstractEconomyEquilibrium (assocSmallConstraint e) (assocPreference πHat e Q')
      (assocBigConstraint πHat e) (assocProfileEquiv (xStar, pStar))) :
    IsAsymInfoEquilibrium πHat Q' e xStar pStar := by
  let zStar := assocProfileEquiv (xStar, pStar)
  have hmem : ∀ i : I, xStar i ∈ graphAdherence (asymInfoSet (πHat i)) pStar ∧
      xStar i ∈ graphAdherence (asymInfoBudget (e i)) pStar := fun i ↦ by
    have hBi := heq.mem_graphAdherence (some i)
    rw [assocProfileEquiv_apply_some, graphAdherence_assocBigConstraint_some_eq,
      assocProfileEquiv_apply_none] at hBi
    exact (graphAdherence_inter_subset (asymInfoBudget (e i)) (asymInfoSet (πHat i)) pStar hBi).symm
  have hbudget_le : ∀ i : I, pricePairing pStar.weights (xStar i : Option Ω × L → ℝ) ≤
      pricePairing pStar.weights (e i : Option Ω × L → ℝ) :=
    fun i ↦ pricePairing_le_of_mem_graphAdherence_asymInfoBudget (hmem i).2
  have hopt : ∀ i : I, ∀ y ∈ Q' i xStar ∩ asymInfoSet (πHat i) pStar,
      y ∉ asymInfoBudget (e i) pStar := fun i y hy hyB ↦ by
    have hmem_inter : y ∈ assocSmallConstraint e (some i) zStar ∩
        assocPreference πHat e Q' (some i) zStar := by
      simp only [zStar, assocSmallConstraint_some, assocPreference_some,
        assocProfileEquiv_apply_none, assocProfileEquiv_apply_some]; exact ⟨hyB, hy⟩
    rwa [heq.inter_eq_empty (some i)] at hmem_inter
  refine ⟨fun k ↦ ?_, fun i ↦ ⟨⟨(hmem i).1, (hmem i).2⟩, hopt i⟩⟩
  let excess : Option Ω × L → ℝ := ∑ i, ((xStar i : Option Ω × L → ℝ) - (e i : Option Ω × L → ℝ))
  have hpStar_nonpos : pricePairing pStar.weights excess ≤ 0 := by
    rw [pricePairing_sum_right]
    exact Finset.sum_nonpos fun i _ ↦ by rw [pricePairing_sub]; linarith [hbudget_le i]
  have hq_le : ∀ q : StdSimplex ℝ (Option Ω × L),
      pricePairing q.weights excess ≤ pricePairing pStar.weights excess := by
    intro q; by_contra hlt; push Not at hlt
    have hq_mem : q ∈ assocSmallConstraint e none zStar ∩
        assocPreference πHat e Q' none zStar := by
      rw [assocSmallConstraint_none, assocPreference_none, univ_inter,
        mem_assocBasePreference_none_iff]
      simpa only [zStar, assocProfileEquiv_apply_none, assocProfileEquiv_apply_some] using hlt
    rwa [heq.inter_eq_empty none] at hq_mem
  have hk_nonpos : excess k ≤ 0 := by
    have hsingle := hq_le (StdSimplex.single k)
    rw [pricePairing_stdSimplex_single_left] at hsingle; exact hsingle.trans hpStar_nonpos
  have hexcess_k : excess k =
      (∑ i, (xStar i : Option Ω × L → ℝ) k) - ∑ i, (e i : Option Ω × L → ℝ) k := by
    simp only [excess, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
  linarith

end AssociatedTransfer

/-! ### Uncertain-Delivery Constraint and Concrete Asymmetric-Information Equilibrium Witness -/

section UncertainDelivery

variable {X Ω L Signal : Type*} [Fintype L]

/-- Correia-da-Silva and Hervés-Beloso uncertain-delivery constraint correspondence
$G_i : X \times \Delta \to \mathcal{P}(\mathbb{R}^{\Omega \times L})$, consisting of all portfolios
$y \in \mathbb{R}^{\Omega \times L}$ satisfying $p_s \cdot y(s) \le p_s \cdot y(s')$ whenever
states $s, s' \in \Omega$ are indistinguishable under agent $i$'s signal $f_i(s') = f_i(s)$. -/
@[expose]
def uncertainDeliveryConstraint (fi : Ω → Signal) (xp : X × StdSimplex ℝ (Ω × L)) :
    Set (Ω × L → ℝ) :=
  {y : Ω × L → ℝ | ∀ s s' : Ω, fi s' = fi s →
    pricePairing (fun g : L ↦ xp.2.weights (s, g)) (fun g : L ↦ y (s, g)) ≤
      pricePairing (fun g : L ↦ xp.2.weights (s, g)) (fun g : L ↦ y (s', g))}

lemma uncertainDeliveryConstraint_def (fi : Ω → Signal) (xp : X × StdSimplex ℝ (Ω × L)) :
    uncertainDeliveryConstraint fi xp =
      {y : Ω × L → ℝ | ∀ s s' : Ω, fi s' = fi s →
        pricePairing (fun g : L ↦ xp.2.weights (s, g)) (fun g : L ↦ y (s, g)) ≤
          pricePairing (fun g : L ↦ xp.2.weights (s, g)) (fun g : L ↦ y (s', g))} := rfl

@[simp, grind =] lemma mem_uncertainDeliveryConstraint_iff {fi : Ω → Signal}
    {xp : X × StdSimplex ℝ (Ω × L)} {y : Ω × L → ℝ} :
    y ∈ uncertainDeliveryConstraint fi xp ↔
      ∀ s s' : Ω, fi s' = fi s →
        pricePairing (fun g : L ↦ xp.2.weights (s, g)) (fun g : L ↦ y (s, g)) ≤
          pricePairing (fun g : L ↦ xp.2.weights (s, g)) (fun g : L ↦ y (s', g)) := Iff.rfl

/-- The zero portfolio always belongs to `uncertainDeliveryConstraint fi xp`. -/
lemma zero_mem_uncertainDeliveryConstraint (fi : Ω → Signal) (xp : X × StdSimplex ℝ (Ω × L)) :
    (0 : Ω × L → ℝ) ∈ uncertainDeliveryConstraint fi xp := by simp

/-- The uncertain-delivery correspondence `uncertainDeliveryConstraint fi` has a closed graph in
$(X \times \Delta) \times \mathbb{R}^{\Omega \times L}$. -/
theorem isClosed_setValuedGraph_uncertainDeliveryConstraint [TopologicalSpace X]
    (fi : Ω → Signal) :
    IsClosed (setValuedGraph (uncertainDeliveryConstraint (X := X) (L := L) fi)) := by
  have heq : setValuedGraph (uncertainDeliveryConstraint (X := X) (L := L) fi) =
      ⋂ (s : Ω) (s' : Ω) (_ : fi s' = fi s),
        {q : (X × StdSimplex ℝ (Ω × L)) × (Ω × L → ℝ) |
          pricePairing (fun g : L ↦ q.1.2.weights (s, g)) (fun g : L ↦ q.2 (s, g)) ≤
            pricePairing (fun g : L ↦ q.1.2.weights (s, g)) (fun g : L ↦ q.2 (s', g))} := by
    ext ⟨xp, y⟩; simp
  rw [heq]; refine isClosed_iInter fun s ↦ isClosed_iInter fun s' ↦ isClosed_iInter fun _ ↦ ?_
  have hslice : ∀ t : Ω, Continuous (fun q : (X × StdSimplex ℝ (Ω × L)) × (Ω × L → ℝ) ↦
      pricePairing (fun g : L ↦ q.1.2.weights (s, g)) (fun g : L ↦ q.2 (t, g))) := fun t ↦ by
    simp only [pricePairing_apply]; fun_prop
  exact isClosed_le (hslice s) (hslice s')

/-- Every value `uncertainDeliveryConstraint fi xp` is closed in $\mathbb{R}^{\Omega \times L}$. -/
theorem isClosed_uncertainDeliveryConstraint (fi : Ω → Signal) (xp : X × StdSimplex ℝ (Ω × L)) :
    IsClosed (uncertainDeliveryConstraint fi xp) := by
  let emb : (Ω × L → ℝ) → (Unit × StdSimplex ℝ (Ω × L)) × (Ω × L → ℝ) := fun y ↦ (((), xp.2), y)
  exact (isClosed_setValuedGraph_uncertainDeliveryConstraint (X := Unit) (L := L) fi).preimage
    (f := emb) (continuous_const.prodMk continuous_id)

/-- Every value `uncertainDeliveryConstraint fi xp` is convex over $\mathbb{R}$. -/
theorem convex_uncertainDeliveryConstraint (fi : Ω → Signal) (xp : X × StdSimplex ℝ (Ω × L)) :
    Convex ℝ (uncertainDeliveryConstraint fi xp) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb _ s s' hss'
  let ps : L → ℝ := fun g ↦ xp.2.weights (s, g)
  have hlin : ∀ t : Ω, (fun g : L ↦ (a • y₁ + b • y₂) (t, g)) =
      a • (fun g : L ↦ y₁ (t, g)) + b • (fun g : L ↦ y₂ (t, g)) := fun _ ↦ rfl
  change pricePairing ps (fun g : L ↦ (a • y₁ + b • y₂) (s, g)) ≤
    pricePairing ps (fun g : L ↦ (a • y₁ + b • y₂) (s', g))
  rw [hlin s, hlin s', pricePairing_add_right, pricePairing_add_right, pricePairing_smul_right,
    pricePairing_smul_right, pricePairing_smul_right, pricePairing_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (hy₁ s s' hss') ha)
    (mul_le_mul_of_nonneg_left (hy₂ s s' hss') hb)

end UncertainDelivery

section AsymInfoWitness

/-- Two-agent asymmetric signal family on two future states $\Omega = \mathrm{Fin}\,2$: agent $0$
observes the exact state ($s \mapsto s$), while agent $1$ receives a constant uninformative signal
($s \mapsto 0$). -/
@[expose]
def asymInfoWitnessSignal :
    ∀ _ : Fin 2, StdSimplex ℝ (Option (Fin 2) × Fin 1) → Fin 2 → Fin 2
  | 0, _, s => s
  | 1, _, _ => 0
lemma asymInfoWitnessSignal_def (i : Fin 2) (p : StdSimplex ℝ (Option (Fin 2) × Fin 1))
    (s : Fin 2) : asymInfoWitnessSignal i p s = if i = 0 then s else 0 := by
  rcases i with ⟨_ | _ | _, hn⟩ <;> [rfl; rfl; omega]
@[simp, grind =] lemma asymInfoWitnessSignal_zero
    (p : StdSimplex ℝ (Option (Fin 2) × Fin 1)) (s : Fin 2) :
    asymInfoWitnessSignal 0 p s = s := rfl
@[simp, grind =] lemma asymInfoWitnessSignal_one
    (p : StdSimplex ℝ (Option (Fin 2) × Fin 1)) (s : Fin 2) :
    asymInfoWitnessSignal 1 p s = 0 := rfl

/-- Strictly positive unit endowments $e_k^i = 1$ for both agents across all dated-contingent
commodities in $\mathrm{Option}\,(\mathrm{Fin}\,2) \times \mathrm{Fin}\,1$. -/
@[expose]
def asymInfoWitnessEndowment : Fin 2 → consumptionOrthant (Fin 2) (Fin 1) :=
  fun _ ↦ ⟨fun _ ↦ 1, fun _ ↦ zero_le_one⟩
lemma asymInfoWitnessEndowment_def (i : Fin 2) :
    asymInfoWitnessEndowment i = ⟨fun _ ↦ 1, fun _ ↦ zero_le_one⟩ := rfl
@[simp, grind =] lemma coe_asymInfoWitnessEndowment_apply (i : Fin 2)
    (k : Option (Fin 2) × Fin 1) :
    (asymInfoWitnessEndowment i : Option (Fin 2) × Fin 1 → ℝ) k = 1 := rfl

/-- Strictly monotone aggregate consumption preference correspondence $Q_i'(x) = \{y \mid
\sum_k x_k^i < \sum_k y_k\}$ for the two-agent asymmetric-information witness economy. -/
@[expose]
def asymInfoWitnessPref (i : Fin 2) (x : Fin 2 → consumptionOrthant (Fin 2) (Fin 1)) :
    Set (consumptionOrthant (Fin 2) (Fin 1)) :=
  {y | ∑ k, (x i : Option (Fin 2) × Fin 1 → ℝ) k < ∑ k, (y : Option (Fin 2) × Fin 1 → ℝ) k}
lemma asymInfoWitnessPref_def (i : Fin 2) (x : Fin 2 → consumptionOrthant (Fin 2) (Fin 1)) :
    asymInfoWitnessPref i x = {y : consumptionOrthant (Fin 2) (Fin 1) |
      ∑ k, (x i : Option (Fin 2) × Fin 1 → ℝ) k <
        ∑ k, (y : Option (Fin 2) × Fin 1 → ℝ) k} := rfl
@[simp, grind =] lemma mem_asymInfoWitnessPref_iff {i : Fin 2}
    {x : Fin 2 → consumptionOrthant (Fin 2) (Fin 1)} {y : consumptionOrthant (Fin 2) (Fin 1)} :
    y ∈ asymInfoWitnessPref i x ↔ ∑ k, (x i : Option (Fin 2) × Fin 1 → ℝ) k <
      ∑ k, (y : Option (Fin 2) × Fin 1 → ℝ) k := Iff.rfl

/-- Uniform barycenter equilibrium price vector $p^\ast \in \Delta$ assigning weight $1/3$ to each
of the three dated-contingent commodities in $\mathrm{Option}\,(\mathrm{Fin}\,2) \times
\mathrm{Fin}\,1$. -/
@[expose]
noncomputable def asymInfoWitnessPrice : StdSimplex ℝ (Option (Fin 2) × Fin 1) :=
  StdSimplex.barycenter
lemma asymInfoWitnessPrice_def : asymInfoWitnessPrice = StdSimplex.barycenter := rfl
@[simp, grind =] lemma weights_asymInfoWitnessPrice_apply (k : Option (Fin 2) × Fin 1) :
    asymInfoWitnessPrice.weights k = 3⁻¹ := by
  rw [asymInfoWitnessPrice_def, StdSimplex.weights_barycenter_apply]; norm_num

/-- At `asymInfoWitnessPrice`, neither agent's equilibrium bundle lies in the strict budget set
`asymInfoBudget`, showing that equilibrium membership holds strictly via graph adherence
$\overline{B_i} \setminus B_i$. -/
theorem notMem_asymInfoBudget_asymInfoWitness (i : Fin 2) :
    asymInfoWitnessEndowment i ∉
      asymInfoBudget (asymInfoWitnessEndowment i) asymInfoWitnessPrice := by simp

/-- For both the informed agent ($i = 0$) and the uninformed agent ($i = 1$), the set
$Q_i'(x^\ast) \cap I_i(p^\ast)$ of strictly preferred informationally feasible bundles is nonempty
at the equilibrium allocation. -/
theorem nonempty_preferred_infoSet_asymInfoWitness (i : Fin 2) :
    (asymInfoWitnessPref i asymInfoWitnessEndowment ∩
      asymInfoSet (asymInfoWitnessSignal i) asymInfoWitnessPrice).Nonempty := by
  refine ⟨⟨fun _ ↦ 2, fun _ ↦ by norm_num⟩, ?_, fun _ _ _ _ ↦ rfl⟩
  simp only [mem_asymInfoWitnessPref_iff, coe_asymInfoWitnessEndowment_apply, Finset.sum_const,
    nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Finset.univ : Finset (Option (Fin 2) × Fin 1)).card := by
    exact_mod_cast Finset.univ_nonempty.card_pos
  linarith

/-- The profile `(asymInfoWitnessEndowment, asymInfoWitnessPrice)` is an equilibrium of the
associated $3$-player abstract economy. -/
theorem isAbstractEconomyEquilibrium_asymInfoWitness :
    IsAbstractEconomyEquilibrium
      (assocSmallConstraint asymInfoWitnessEndowment)
      (assocPreference asymInfoWitnessSignal asymInfoWitnessEndowment asymInfoWitnessPref)
      (assocBigConstraint asymInfoWitnessSignal asymInfoWitnessEndowment)
      (assocProfileEquiv (asymInfoWitnessEndowment, asymInfoWitnessPrice)) := by
  let zStar := assocProfileEquiv (asymInfoWitnessEndowment, asymInfoWitnessPrice)
  intro idx; cases idx with
  | some i =>
    refine ⟨closure_subset_graphAdherence _ zStar (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_),
      eq_empty_of_forall_notMem fun y ⟨hyB, hyQ, _⟩ ↦ ?_⟩
    · let t : ℝ := max 0 (1 - ε / 2)
      let yt : consumptionOrthant (Fin 2) (Fin 1) := ⟨fun _ ↦ t, fun _ ↦ le_max_left 0 (1 - ε / 2)⟩
      have ht_lt_one : t < 1 := max_lt zero_lt_one (by linarith)
      refine ⟨yt, ⟨?_, fun _ _ _ _ ↦ rfl⟩, ?_⟩
      · rw [assocSmallConstraint_some]; dsimp only [zStar]
        rw [assocProfileEquiv_apply_none, mem_asymInfoBudget_iff,
          pricePairing_apply, pricePairing_apply]
        have hsum_t : ∑ k : Option (Fin 2) × Fin 1, asymInfoWitnessPrice.weights k * t = t := by
          rw [← Finset.sum_mul, asymInfoWitnessPrice.total_of_fintype, one_mul]
        have hsum_one : ∑ k, asymInfoWitnessPrice.weights k *
            (asymInfoWitnessEndowment i : Option (Fin 2) × Fin 1 → ℝ) k = 1 := by
          simp only [coe_asymInfoWitnessEndowment_apply, mul_one,
            asymInfoWitnessPrice.total_of_fintype]
        linarith
      · change dist (fun _ : Option (Fin 2) × Fin 1 ↦ (1 : ℝ))
          (fun _ : Option (Fin 2) × Fin 1 ↦ t) < ε
        rw [dist_pi_lt_iff hε]; intro _
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [le_max_right 0 (1 - ε / 2)]
    · simp only [assocSmallConstraint_some, assocProfileEquiv_apply_none, mem_asymInfoBudget_iff,
        pricePairing_apply, weights_asymInfoWitnessPrice_apply, coe_asymInfoWitnessEndowment_apply,
        ← Finset.mul_sum] at hyB
      simp only [assocBasePreference_some, assocProfileEquiv_apply_some,
        mem_asymInfoWitnessPref_iff, coe_asymInfoWitnessEndowment_apply] at hyQ
      linarith
  | none =>
    refine ⟨subset_graphAdherence _ _ (by rw [assocBigConstraint_none]; exact mem_univ _),
      eq_empty_of_forall_notMem fun q ⟨_, hq⟩ ↦ ?_⟩
    rw [assocPreference_none, mem_assocBasePreference_none_iff] at hq
    simp only [assocProfileEquiv_apply_some, sub_self, Finset.sum_const_zero,
      pricePairing_zero_right, lt_self_iff_false] at hq

/-- By the associated-economy transfer theorem, `(asymInfoWitnessEndowment, asymInfoWitnessPrice)`
is an equilibrium of the two-agent pure exchange economy with asymmetric information. -/
theorem isAsymInfoEquilibrium_asymInfoWitness :
    IsAsymInfoEquilibrium asymInfoWitnessSignal asymInfoWitnessPref
      asymInfoWitnessEndowment asymInfoWitnessEndowment asymInfoWitnessPrice :=
  isAsymInfoEquilibrium_of_associatedEconomy isAbstractEconomyEquilibrium_asymInfoWitness

end AsymInfoWitness

end GameTheory

end Papers.arxiv_1304_1033

end
