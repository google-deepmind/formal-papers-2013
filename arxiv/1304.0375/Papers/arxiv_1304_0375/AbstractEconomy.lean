module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Existence of equilibrium
   for an abstract economy with private information and a countable space of actions",
   arXiv:1304.0375, https://arxiv.org/abs/1304.0375. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Games and Abstract Economies with Private Information

This module formalizes the game-theoretic and economic models in Sections 3 and 4 (Definitions
5–9) of Monica Patriche, *Existence of equilibrium for an abstract economy with private
information and a countable space of actions* (`arXiv:1304.0375`):

- `Papers.«arxiv-1304.0375».FiniteGameWithPrivateInfo`: H. Yu and Z. Zhang's (2007) model of a
  finite expected-utility game with private information and countable complete metric action
  spaces (Definition 5).
- `Papers.«arxiv-1304.0375».expectedPayoff`, `Papers.«arxiv-1304.0375».IsPureNashEquilibrium`:
  expected payoff functional and pure-strategy Nash equilibrium (Definitions 6–7).
- `Papers.«arxiv-1304.0375».AbstractEconomyWithPrivateInfo`: Patriche's model of an abstract
  economy (generalized game) with private information, countable complete metric action spaces,
  feasible action correspondences $D_i$, constraint correspondences $\alpha_i$, and preference
  correspondences $P_i$ (Definition 8).
- `Papers.«arxiv-1304.0375».IsPureStrategy`, `Papers.«arxiv-1304.0375».IsFeasibleStrategy`,
  `Papers.«arxiv-1304.0375».strategyActionDist`, `Papers.«arxiv-1304.0375».IsEquilibrium`: pure
  strategies, feasible strategy selections, induced action distributions
  $(\mu \circ \tau_i^{-1}) \circ g_i^{-1}$, and equilibrium profiles (Definition 9).
-/

@[expose] public section

namespace Papers.arxiv_1304_0375

open MeasureTheory ProbabilityTheory Set

section PureStrategies

variable {I : Type*} {Z A : I → Type*}
  [∀ i, MeasurableSpace (Z i)] [∀ i, MeasurableSpace (A i)]

/-- A pure strategy for player $i$ is a measurable function $g_i : Z_i \to A_i$ mapping private
information signals to actions (Sections 3–4, $\mathrm{Meas}(Z_i, A_i)$). -/
def IsPureStrategy (i : I) (g_i : Z i → A i) : Prop :=
  Measurable g_i

/-- Definitional unfolding of `IsPureStrategy`. -/
lemma isPureStrategy_def (i : I) (g_i : Z i → A i) :
    IsPureStrategy i g_i = Measurable g_i :=
  rfl

/-- Characterization of `IsPureStrategy`. -/
@[simp]
lemma isPureStrategy_iff {i : I} {g_i : Z i → A i} :
    IsPureStrategy i g_i ↔ Measurable g_i :=
  Iff.rfl

/-- A feasible pure strategy for player $i$ is a measurable selection $g_i \in \mathrm{Meas}(Z_i,
D_i)$, i.e., a measurable map $g_i : Z_i \to A_i$ with $g_i(z_i) \in D_i(z_i)$ for every
$z_i \in Z_i$ (Sections 3–4). -/
def IsFeasibleStrategy {i : I} (D_i : Z i → Set (A i)) (g_i : Z i → A i) : Prop :=
  Measurable g_i ∧ ∀ z_i : Z i, g_i z_i ∈ D_i z_i

/-- Definitional unfolding of `IsFeasibleStrategy`. -/
lemma isFeasibleStrategy_def {i : I} (D_i : Z i → Set (A i)) (g_i : Z i → A i) :
    IsFeasibleStrategy D_i g_i = (Measurable g_i ∧ ∀ z_i : Z i, g_i z_i ∈ D_i z_i) :=
  rfl

/-- Characterization of `IsFeasibleStrategy`. -/
@[simp]
lemma isFeasibleStrategy_iff {i : I} {D_i : Z i → Set (A i)} {g_i : Z i → A i} :
    IsFeasibleStrategy D_i g_i ↔ Measurable g_i ∧ ∀ z_i : Z i, g_i z_i ∈ D_i z_i :=
  Iff.rfl

/-- Every feasible pure strategy is a pure strategy. -/
lemma IsFeasibleStrategy.isPureStrategy {i : I} {D_i : Z i → Set (A i)} {g_i : Z i → A i}
    (h : IsFeasibleStrategy D_i g_i) : IsPureStrategy i g_i :=
  h.1

/-- Given a joint probability measure $\mu$ on $\prod_{j \in I} Z_j$ and a measurable pure
strategy $g_i : Z_i \to A_i$, `strategyActionDist μ i g_i hg_i` is the induced action
probability measure $(\mu \circ \tau_i^{-1}) \circ g_i^{-1} \in \mathcal{P}(A_i)$ where
$\tau_i(\omega) = \omega(i)$ is the $i$-th coordinate projection (Section 4). -/
noncomputable def strategyActionDist (μ : Measure (∀ j, Z j)) [IsProbabilityMeasure μ]
    (i : I) (g_i : Z i → A i) (hg_i : Measurable g_i) : ProbabilityMeasure (A i) :=
  have : IsProbabilityMeasure (μ.map fun ω : ∀ j, Z j ↦ ω i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  ⟨(μ.map fun ω : ∀ j, Z j ↦ ω i).map g_i,
    (Measure.isProbabilityMeasure_map_iff hg_i.aemeasurable).mpr inferInstance⟩

/-- Underlying measure of `strategyActionDist`. -/
@[simp]
lemma coe_strategyActionDist (μ : Measure (∀ j, Z j)) [IsProbabilityMeasure μ]
    (i : I) (g_i : Z i → A i) (hg_i : Measurable g_i) :
    ((strategyActionDist μ i g_i hg_i : ProbabilityMeasure (A i)) : Measure (A i)) =
      (μ.map fun ω : ∀ j, Z j ↦ ω i).map g_i :=
  rfl

/-- Pushforward formula for `strategyActionDist` directly from $\mu$. -/
lemma coe_strategyActionDist_eq_map_comp (μ : Measure (∀ j, Z j)) [IsProbabilityMeasure μ]
    (i : I) (g_i : Z i → A i) (hg_i : Measurable g_i) :
    ((strategyActionDist μ i g_i hg_i : ProbabilityMeasure (A i)) : Measure (A i)) =
      μ.map fun ω : ∀ j, Z j ↦ g_i (ω i) := by
  rw [coe_strategyActionDist, Measure.map_map hg_i (measurable_pi_apply i)]
  rfl

end PureStrategies

section FiniteGameWithPrivateInformation

/-- **Definition 5 [19]**: H. Yu and Z. Zhang's model of a finite game with private information
$\Gamma = (I, ((Z_i, \mathcal{Z}_i), (X_i, \mathcal{X}_i), (A_i, D_i), u_i)_{i \in I}, \mu)$
over $(\Omega, \mathcal{F}) = \prod_{i \in I} (Z_i \times X_i, \mathcal{Z}_i \otimes
\mathcal{X}_i)$, where $\tau_i(\omega) = (\omega(i))_1$ and $\chi_i(\omega) = (\omega(i))_2$
are the action-signal and payoff-state projections. -/
structure FiniteGameWithPrivateInfo (I : Type*) [Fintype I] where
  /-- Private action-information spaces $Z_i$. -/
  Z : I → Type*
  /-- Private payoff-information spaces $X_i$. -/
  X : I → Type*
  /-- Countable complete metric action spaces $A_i$. -/
  A : I → Type*
  /-- Measurable space structures on private action-information spaces $Z_i$. -/
  (measZ : ∀ i, MeasurableSpace (Z i))
  /-- Measurable space structures on private payoff-information spaces $X_i$. -/
  (measX : ∀ i, MeasurableSpace (X i))
  /-- Metric space structures on action spaces $A_i$. -/
  (metricA : ∀ i, MetricSpace (A i))
  /-- Completeness of the metric spaces $A_i$. -/
  (completeA : ∀ i, CompleteSpace (A i))
  /-- Countability of the action spaces $A_i$. -/
  (countableA : ∀ i, Countable (A i))
  /-- Measurable space structures on action spaces $A_i$. -/
  (measA : ∀ i, MeasurableSpace (A i))
  /-- Compatibility of the Borel and measurable structures on $A_i$. -/
  (borelA : ∀ i, BorelSpace (A i))
  /-- Feasible action correspondences $D_i : Z_i \to \mathcal{P}(A_i)$. -/
  D : ∀ i, Z i → Set (A i)
  /-- Utility functions $u_i : (\prod_{j \in I} A_j) \times X_i \to \mathbb{R}$. -/
  u : ∀ i, (∀ j, A j) → X i → ℝ
  /-- Joint probability measure $\mu$ on $\Omega = \prod_{i \in I} (Z_i \times X_i)$. -/
  μ : Measure (∀ i, Z i × X i)

scoped[Papers.arxiv_1304_0375] attribute [instance] FiniteGameWithPrivateInfo.measZ
  FiniteGameWithPrivateInfo.measX FiniteGameWithPrivateInfo.metricA
  FiniteGameWithPrivateInfo.completeA FiniteGameWithPrivateInfo.countableA
  FiniteGameWithPrivateInfo.measA FiniteGameWithPrivateInfo.borelA

/-- **Definition 6 [19]**: Expected payoff $U_i(g) = \int_\Omega u_i(g_1(\tau_1(\omega)), \dots,
g_n(\tau_n(\omega)), \chi_i(\omega)) \, \mathrm{d}\mu(\omega)$ for player $i$ under pure
strategy profile $g$. -/
noncomputable def expectedPayoff {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    (i : I) (g : ∀ j, Γ.Z j → Γ.A j) : ℝ :=
  ∫ ω : ∀ j, Γ.Z j × Γ.X j, Γ.u i (fun j ↦ g j (ω j).1) (ω i).2 ∂Γ.μ

/-- Definitional unfolding of `expectedPayoff`. -/
lemma expectedPayoff_def {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    (i : I) (g : ∀ j, Γ.Z j → Γ.A j) :
    expectedPayoff Γ i g =
      ∫ ω : ∀ j, Γ.Z j × Γ.X j, Γ.u i (fun j ↦ g j (ω j).1) (ω i).2 ∂Γ.μ :=
  rfl

/-- **Definition 7 [19]**: A pure-strategy Nash equilibrium of $\Gamma$ is a feasible strategy
profile $g^* \in \prod_{i \in I} \mathrm{Meas}(Z_i, D_i)$ such that
$U_i(g^*) \ge U_i(g_i, g_{-i}^*)$ for every player $i \in I$ and every
$g_i \in \mathrm{Meas}(Z_i, D_i)$. -/
def IsPureNashEquilibrium {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) (g : ∀ j, Γ.Z j → Γ.A j) : Prop :=
  (∀ i : I, IsFeasibleStrategy (Γ.D i) (g i)) ∧
    ∀ (i : I) (g_i : Γ.Z i → Γ.A i), IsFeasibleStrategy (Γ.D i) g_i →
      expectedPayoff Γ i (Function.update g i g_i) ≤ expectedPayoff Γ i g

/-- Definitional unfolding of `IsPureNashEquilibrium`. -/
lemma isPureNashEquilibrium_def {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) (g : ∀ j, Γ.Z j → Γ.A j) :
    IsPureNashEquilibrium Γ g =
      ((∀ i : I, IsFeasibleStrategy (Γ.D i) (g i)) ∧
        ∀ (i : I) (g_i : Γ.Z i → Γ.A i), IsFeasibleStrategy (Γ.D i) g_i →
          expectedPayoff Γ i (Function.update g i g_i) ≤ expectedPayoff Γ i g) :=
  rfl

/-- Characterization of `IsPureNashEquilibrium`. -/
@[simp]
lemma isPureNashEquilibrium_iff {I : Type*} [Fintype I] [DecidableEq I]
    {Γ : FiniteGameWithPrivateInfo I} {g : ∀ j, Γ.Z j → Γ.A j} :
    IsPureNashEquilibrium Γ g ↔
      (∀ i : I, IsFeasibleStrategy (Γ.D i) (g i)) ∧
        ∀ (i : I) (g_i : Γ.Z i → Γ.A i), IsFeasibleStrategy (Γ.D i) g_i →
          expectedPayoff Γ i (Function.update g i g_i) ≤ expectedPayoff Γ i g :=
  Iff.rfl

end FiniteGameWithPrivateInformation

section AbstractEconomyWithPrivateInformation

/-- **Definition 8**: An abstract economy (or generalized game) with private information and a
countable space of actions $\Gamma = (I, ((Z_i, \mathcal{Z}_i), (A_i, \alpha_i, P_i))_{i \in I},
\mu)$ with feasible action correspondences $D_i : Z_i \to \mathcal{P}(A_i)$. -/
structure AbstractEconomyWithPrivateInfo (I : Type*) [Fintype I] where
  /-- Private information spaces $Z_i$. -/
  Z : I → Type*
  /-- Countable complete metric action spaces $A_i$. -/
  A : I → Type*
  /-- Measurable space structures on private information spaces $Z_i$. -/
  (measZ : ∀ i, MeasurableSpace (Z i))
  /-- Metric space structures on action spaces $A_i$. -/
  (metricA : ∀ i, MetricSpace (A i))
  /-- Completeness of the metric spaces $A_i$. -/
  (completeA : ∀ i, CompleteSpace (A i))
  /-- Countability of the action spaces $A_i$. -/
  (countableA : ∀ i, Countable (A i))
  /-- Measurable space structures on action spaces $A_i$. -/
  (measA : ∀ i, MeasurableSpace (A i))
  /-- Compatibility of the Borel and measurable structures on $A_i$. -/
  (borelA : ∀ i, BorelSpace (A i))
  /-- Joint probability measure $\mu$ on $(\Omega, \mathcal{F}) = \prod_{i \in I} (Z_i,
  \mathcal{Z}_i)$. -/
  μ : Measure (∀ i, Z i)
  /-- Feasible action correspondences $D_i : Z_i \to \mathcal{P}(A_i)$. -/
  D : ∀ i, Z i → Set (A i)
  /-- Constraint correspondences $\alpha_i : Z_i \times \prod_{j \in I} \mathcal{P}(A_j) \to
  \mathcal{P}(A_i)$. -/
  α : ∀ i, Z i → (∀ j, ProbabilityMeasure (A j)) → Set (A i)
  /-- Preference correspondences $P_i : Z_i \times \prod_{j \in I} \mathcal{P}(A_j) \to
  \mathcal{P}(A_i)$. -/
  P : ∀ i, Z i → (∀ j, ProbabilityMeasure (A j)) → Set (A i)

scoped[Papers.arxiv_1304_0375] attribute [instance] AbstractEconomyWithPrivateInfo.measZ
  AbstractEconomyWithPrivateInfo.metricA AbstractEconomyWithPrivateInfo.completeA
  AbstractEconomyWithPrivateInfo.countableA AbstractEconomyWithPrivateInfo.measA
  AbstractEconomyWithPrivateInfo.borelA

/-- **Definition 9**: An equilibrium for an abstract economy with private information $\Gamma$
is a feasible pure strategy profile $g^* \in \prod_{i \in I} \mathrm{Meas}(Z_i, D_i)$ such that
for each agent $i \in I$ and each signal $z_i \in Z_i$, writing
$\lambda_j^* = (\mu \circ \tau_j^{-1}) \circ (g_j^*)^{-1}$:
1. $g_i^*(z_i) \in \alpha_i(z_i, \lambda_1^*, \dots, \lambda_n^*)$, and
2. $\alpha_i(z_i, \lambda_1^*, \dots, \lambda_n^*) \cap P_i(z_i, \lambda_1^*, \dots, \lambda_n^*)
   = \emptyset$. -/
def IsEquilibrium {I : Type*} [Fintype I] (Γ : AbstractEconomyWithPrivateInfo I)
    [IsProbabilityMeasure Γ.μ] (g : ∀ i, Γ.Z i → Γ.A i) : Prop :=
  ∃ hg : ∀ i : I, IsFeasibleStrategy (Γ.D i) (g i),
    let lam : ∀ j, ProbabilityMeasure (Γ.A j) :=
      fun j ↦ strategyActionDist Γ.μ j (g j) (hg j).1
    ∀ (i : I) (z_i : Γ.Z i),
      g i z_i ∈ Γ.α i z_i lam ∧ Γ.α i z_i lam ∩ Γ.P i z_i lam = ∅

/-- Definitional unfolding of `IsEquilibrium`. -/
lemma isEquilibrium_def {I : Type*} [Fintype I] (Γ : AbstractEconomyWithPrivateInfo I)
    [IsProbabilityMeasure Γ.μ] (g : ∀ i, Γ.Z i → Γ.A i) :
    IsEquilibrium Γ g =
      (∃ hg : ∀ i : I, IsFeasibleStrategy (Γ.D i) (g i),
        let lam : ∀ j, ProbabilityMeasure (Γ.A j) :=
          fun j ↦ strategyActionDist Γ.μ j (g j) (hg j).1
        ∀ (i : I) (z_i : Γ.Z i),
          g i z_i ∈ Γ.α i z_i lam ∧ Γ.α i z_i lam ∩ Γ.P i z_i lam = ∅) :=
  rfl

/-- Characterization of `IsEquilibrium`. -/
@[simp]
lemma isEquilibrium_iff {I : Type*} [Fintype I] (Γ : AbstractEconomyWithPrivateInfo I)
    [IsProbabilityMeasure Γ.μ] {g : ∀ i, Γ.Z i → Γ.A i} :
    IsEquilibrium Γ g ↔
      ∃ hg : ∀ i : I, IsFeasibleStrategy (Γ.D i) (g i),
        let lam : ∀ j, ProbabilityMeasure (Γ.A j) :=
          fun j ↦ strategyActionDist Γ.μ j (g j) (hg j).1
        ∀ (i : I) (z_i : Γ.Z i),
          g i z_i ∈ Γ.α i z_i lam ∧ Γ.α i z_i lam ∩ Γ.P i z_i lam = ∅ :=
  Iff.rfl

end AbstractEconomyWithPrivateInformation

end Papers.arxiv_1304_0375
