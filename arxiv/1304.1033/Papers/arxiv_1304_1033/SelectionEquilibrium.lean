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

public import Papers.arxiv_1304_1033.ExchangeEconomy

import Papers.arxiv_1304_1033.FixedPoint

/-!
# Selection Property and Equilibrium Existence in Locally Convex Spaces

This module formalizes the e-upper semicontinuous selection property (`HasEUSCSProperty` and its
multi-agent coordinate-split form `HasAgentEUSCSProperty`), proves equilibrium existence for
Yuan's two-constraint abstract economies over arbitrary (possibly uncountable) agent sets in
locally convex real topological vector spaces without requiring the Hausdorff separation axiom,
establishes two compact real-interval counterexamples documenting statement discrepancies in the
printed selection definition and equilibrium theorem, and verifies a concrete two-agent economy
whose preferred-constraint correspondence fails upper hemicontinuity while satisfying all
hypotheses of the repaired equilibrium theorem.

For $X \subseteq E$, a topological space $Y$, and $K \subseteq X \times Y$, a correspondence
$T : X \times Y \to \mathcal{P}(X)$ has the e-upper semicontinuous selection property on $K$ if for
every absolutely convex zero neighborhood $V$ in $E$ there exists an upper hemicontinuous
correspondence $S : X \times Y \to \mathcal{P}(X)$ with convex values in $E$ such that $S(p)$ is
nonempty, $S(p) \subseteq T(p) + V$, and $p_1 \notin \overline{S(p)}$ for all $p \in K$. Using the
coordinate-splitting homeomorphism $\prod_{j \in I} X_j \simeq X_i \times \prod_{j \ne i} X_j$, we
transport this property to agent correspondences $T_i : \prod_{j \in I} X_j \to \mathcal{P}(X_i)$
and glue $\overline{F_i^{V_i}}(x)$ on $W_i = \{x \mid A_i(x) \cap P_i(x) \ne \emptyset\}$ with
$\overline{B_i(x) + V_i} \cap X_i$ outside $W_i$ to obtain approximate fixed points and pass to the
limit over open absolutely convex symmetric zero neighborhoods.

## Main declarations

- `GameTheory.HasEUSCSProperty`, `GameTheory.hasEUSCSProperty_iff_isAbsConvexSymmNhds`:
  the e-upper semicontinuous selection property on $K \subseteq X \times Y$ and its equivalence
  with quantification over open absolutely convex symmetric neighborhoods of $0$ in locally convex
  spaces.
- `GameTheory.piSplitHomeomorph`, `GameTheory.HasAgentEUSCSProperty`,
  `GameTheory.hasAgentEUSCSProperty_iff_exists`,
  `GameTheory.hasAgentEUSCSProperty_iff_isAbsConvexSymmNhds`: coordinate-splitting homeomorphism
  (without `[DecidableEq I]`) and agent-level selection property on $W \subseteq \prod_j X_j$.
- `GameTheory.HasWeakEUSCSProperty`, `GameTheory.hasWeakEUSCSProperty_always`,
  `GameTheory.HasWeakAgentEUSCSProperty`, `GameTheory.hasWeakAgentEUSCSProperty_always`,
  `GameTheory.not_forall_equilibrium_without_nonempty_selection`: counterexample showing that
  omitting nonemptiness of $S^V(p)$ on $K$ makes the selection condition vacuous via
  $S^V = \emptyset$ and refutes equilibrium existence on $[0, 1]$.
- `GameTheory.constraintSubsetCounterexampleB`, `GameTheory.constraintSubsetCounterexampleAP`,
  `GameTheory.not_forall_equilibrium_without_constraint_subset`: counterexample on $[0, 1]$ showing
  that even under the repaired `HasAgentEUSCSProperty`, equilibrium existence fails when the
  compatibility inclusion $A_i(x) \cap P_i(x) \subseteq \overline{B_i(x)}$ is omitted.
- `GameTheory.exists_abstractEconomyEquilibrium_of_hasEUSCSProperty`,
  `GameTheory.exists_borglinKeidingEquilibrium_of_hasEUSCSProperty`: sharp repaired equilibrium
  existence theorems in locally convex real topological vector spaces (without `T2Space`).
- `GameTheory.twoAgentWitnessConstraint`, `GameTheory.twoAgentWitnessPreference`,
  `GameTheory.not_upperHemicontinuous_closure_inter_twoAgentWitness`,
  `GameTheory.exists_equilibrium_twoAgentWitness`: two-agent (`Fin 2`) benchmark economy with
  nonempty open $W_i$ and non-upper-hemicontinuous $\overline{A_i \cap P_i}$ satisfying every
  hypothesis of `exists_abstractEconomyEquilibrium_of_hasEUSCSProperty`.

## Source correspondence

- Paper: Carlos Hervés-Beloso and Monica Patriche, "A Fixed Point Theorem and Equilibria of
  Abstract Economies with w-Upper Semicontinuous Set-Valued Maps", `arXiv:1304.1033v1`, Section
  4.3, Part II (lines 984–1112 of `main.tex`).
- Definition 4.7 and agent-profile formulation (lines 987–996, 1025–1030):
  `HasEUSCSProperty`, `hasEUSCSProperty_iff_isAbsConvexSymmNhds`, `piSplitHomeomorph`,
  `HasAgentEUSCSProperty`, `hasAgentEUSCSProperty_iff_exists`,
  `hasAgentEUSCSProperty_iff_isAbsConvexSymmNhds`.
- Statement discrepancy counterexamples for Definition 4.7 and Theorem 4.3 (lines 991–1071):
  `HasWeakEUSCSProperty`, `hasWeakEUSCSProperty_always`, `HasWeakAgentEUSCSProperty`,
  `hasWeakAgentEUSCSProperty_always`, `not_forall_equilibrium_without_nonempty_selection`,
  `constraintSubsetCounterexampleB`, `constraintSubsetCounterexampleAP`,
  `not_forall_equilibrium_without_constraint_subset`.
- Theorem 4.3 and two-agent benchmark (lines 1001–1112):
  `exists_abstractEconomyEquilibrium_of_hasEUSCSProperty`,
  `exists_borglinKeidingEquilibrium_of_hasEUSCSProperty`, `twoAgentWitnessConstraint`,
  `twoAgentWitnessPreference`, `not_upperHemicontinuous_closure_inter_twoAgentWitness`,
  `exists_equilibrium_twoAgentWitness`.
-/

public section

namespace Papers.arxiv_1304_1033

open Set Filter Topology
open scoped Pointwise

namespace GameTheory

/-! ### The e-Upper Semicontinuous Selection Property and Coordinate Splitting -/

section EUSCSProperty

private lemma upperHemicontinuous_comp_continuous {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {S : β → Set γ} {f : α → β} (hS : UpperHemicontinuous S) (hf : Continuous f) :
    UpperHemicontinuous (fun a ↦ S (f a)) :=
  UpperHemicontinuous.of_forall_isOpen fun a U hU hSU ↦
    hf.continuousAt.preimage_mem_nhds (hS.forall_isOpen (f a) U hU hSU)

/-- Set-valued map $T : X \times Y \to \mathcal{P}(X)$ (for a subset $X \subseteq E$ of a real
topological module $E$ and a topological space $Y$) has the e-upper semicontinuous selection
property on $K \subseteq X \times Y$ if for every convex balanced neighborhood $V$ of $0$ in $E$
there exists an upper hemicontinuous correspondence $S : X \times Y \to \mathcal{P}(X)$ with convex
values in $E$ such that for every $p = (x, y) \in K$, $S(p)$ is nonempty,
$S(p) \subseteq T(p) + V$ in $E$, and $x \notin \overline{S(p)}$ in $X$. -/
@[expose]
def HasEUSCSProperty {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalSpace Y] {X : Set E}
    (K : Set (X × Y)) (T : X × Y → Set X) : Prop :=
  ∀ V : Set E, V ∈ 𝓝 (0 : E) → Convex ℝ V → Balanced ℝ V →
    ∃ S : X × Y → Set X, UpperHemicontinuous S ∧
      (∀ p, Convex ℝ (((↑) : X → E) '' S p)) ∧
      ∀ p ∈ K, (S p).Nonempty ∧ (((↑) : X → E) '' S p ⊆ (((↑) : X → E) '' T p) + V) ∧
        p.1 ∉ closure (S p)

lemma hasEUSCSProperty_def {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalSpace Y] {X : Set E}
    (K : Set (X × Y)) (T : X × Y → Set X) :
    HasEUSCSProperty K T =
      (∀ V : Set E, V ∈ 𝓝 (0 : E) → Convex ℝ V → Balanced ℝ V →
        ∃ S : X × Y → Set X, UpperHemicontinuous S ∧
          (∀ p, Convex ℝ (((↑) : X → E) '' S p)) ∧
          ∀ p ∈ K, (S p).Nonempty ∧ (((↑) : X → E) '' S p ⊆ (((↑) : X → E) '' T p) + V) ∧
            p.1 ∉ closure (S p)) := rfl

@[simp, grind =]
lemma hasEUSCSProperty_iff {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalSpace Y] {X : Set E}
    {K : Set (X × Y)} {T : X × Y → Set X} :
    HasEUSCSProperty K T ↔
      ∀ V : Set E, V ∈ 𝓝 (0 : E) → Convex ℝ V → Balanced ℝ V →
        ∃ S : X × Y → Set X, UpperHemicontinuous S ∧
          (∀ p, Convex ℝ (((↑) : X → E) '' S p)) ∧
          ∀ p ∈ K, (S p).Nonempty ∧ (((↑) : X → E) '' S p ⊆ (((↑) : X → E) '' T p) + V) ∧
            p.1 ∉ closure (S p) := Iff.rfl

/-- In a locally convex real topological vector space $E$, `HasEUSCSProperty K T` holds if and only
if the approximate upper hemicontinuous selection condition holds for every open absolutely convex
symmetric neighborhood $V$ of $0$ in $E$. -/
theorem hasEUSCSProperty_iff_isAbsConvexSymmNhds {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [TopologicalSpace Y] {X : Set E}
    {K : Set (X × Y)} {T : X × Y → Set X} :
    HasEUSCSProperty K T ↔
      ∀ V : Set E, IsAbsConvexSymmNhds V →
        ∃ S : X × Y → Set X, UpperHemicontinuous S ∧
          (∀ p, Convex ℝ (((↑) : X → E) '' S p)) ∧
          ∀ p ∈ K, (S p).Nonempty ∧ (((↑) : X → E) '' S p ⊆ (((↑) : X → E) '' T p) + V) ∧
            p.1 ∉ closure (S p) := by
  rw [hasEUSCSProperty_iff]
  refine ⟨fun h V hV ↦ ?_, fun h V hV _ _ ↦ ?_⟩
  · rcases isAbsConvexSymmNhds_iff.mp hV with ⟨hVo, h0V, hVc, hVb⟩
    exact h V (hVo.mem_nhds h0V) hVc hVb
  · rcases hasBasis_isAbsConvexSymmNhds.mem_iff.mp hV with ⟨W, hW, hWV⟩
    obtain ⟨S, hS_uhc, hS_conv, hS_K⟩ := h W hW
    refine ⟨S, hS_uhc, hS_conv, fun p hp ↦ ?_⟩
    rcases hS_K p hp with ⟨hne, hsub, hnot⟩
    exact ⟨hne, hsub.trans (add_subset_add_left hWV), hnot⟩

/-- Coordinate-splitting homeomorphism identifying a product topological space $\prod_{j \in I} X_j$
with $X_i \times \prod_{j \ne i} X_j$ at coordinate $i \in I$, without assuming decidable equality
on the index type $I$. -/
@[expose]
noncomputable def piSplitHomeomorph {I : Type*} {X : I → Type*}
    [∀ j, TopologicalSpace (X j)] (i : I) :
    (∀ j, X j) ≃ₜ X i × (∀ j : {j : I // j ≠ i}, X j) :=
  @Homeomorph.piSplitAt I (Classical.decEq I) i X _

lemma piSplitHomeomorph_apply {I : Type*} {X : I → Type*}
    [∀ j, TopologicalSpace (X j)] (i : I) (x : ∀ j, X j) :
    piSplitHomeomorph i x = (x i, fun (j : {j : I // j ≠ i}) ↦ x j.1) := rfl

@[simp, grind =]
lemma piSplitHomeomorph_apply_fst {I : Type*} {X : I → Type*}
    [∀ j, TopologicalSpace (X j)] (i : I) (x : ∀ j, X j) :
    (piSplitHomeomorph i x).1 = x i := rfl

@[simp, grind =]
lemma piSplitHomeomorph_apply_snd {I : Type*} {X : I → Type*}
    [∀ j, TopologicalSpace (X j)] (i : I) (x : ∀ j, X j) (j : {j : I // j ≠ i}) :
    (piSplitHomeomorph i x).2 j = x j.1 := rfl

@[simp, grind =]
lemma piSplitHomeomorph_symm_apply_self {I : Type*} {X : I → Type*}
    [∀ j, TopologicalSpace (X j)] (i : I) (p : X i × (∀ j : {j : I // j ≠ i}, X j)) :
    (piSplitHomeomorph i).symm p i = p.1 := by
  simp [piSplitHomeomorph]

@[simp, grind =]
lemma piSplitHomeomorph_symm_apply_ne {I : Type*} {X : I → Type*}
    [∀ j, TopologicalSpace (X j)] (i : I) (p : X i × (∀ j : {j : I // j ≠ i}, X j))
    {j : I} (hj : j ≠ i) :
    (piSplitHomeomorph i).symm p j = p.2 ⟨j, hj⟩ := by
  simp [piSplitHomeomorph, hj]

/-- Agent-$i$ e-upper semicontinuous selection property on $W \subseteq \prod_{j \in I} X_j$ for a
correspondence $T : \prod_{j \in I} X_j \to \mathcal{P}(X_i)$, defined by transporting $W$ and $T$
across `piSplitHomeomorph i` to $X_i \times \prod_{j \ne i} X_j$. -/
@[expose]
def HasAgentEUSCSProperty {I : Type*} {E : I → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] {X : ∀ j, Set (E j)}
    (i : I) (W : Set (∀ j, X j)) (T : (∀ j, X j) → Set (X i)) : Prop :=
  HasEUSCSProperty ((piSplitHomeomorph i) '' W) (fun p ↦ T ((piSplitHomeomorph i).symm p))

lemma hasAgentEUSCSProperty_def {I : Type*} {E : I → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] {X : ∀ j, Set (E j)}
    (i : I) (W : Set (∀ j, X j)) (T : (∀ j, X j) → Set (X i)) :
    HasAgentEUSCSProperty i W T =
      HasEUSCSProperty ((piSplitHomeomorph i) '' W) (fun p ↦ T ((piSplitHomeomorph i).symm p)) :=
  rfl

@[simp, grind =]
lemma hasAgentEUSCSProperty_iff {I : Type*} {E : I → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] {X : ∀ j, Set (E j)}
    {i : I} {W : Set (∀ j, X j)} {T : (∀ j, X j) → Set (X i)} :
    HasAgentEUSCSProperty i W T ↔
      HasEUSCSProperty ((piSplitHomeomorph i) '' W) (fun p ↦ T ((piSplitHomeomorph i).symm p)) :=
  Iff.rfl

/-- Direct profile-level characterization of `HasAgentEUSCSProperty`: $T$ has the agent-$i$
e-upper semicontinuous selection property on $W \subseteq \prod_{j \in I} X_j$ if and only if for
every convex balanced zero neighborhood $V \subseteq E_i$ there exists an upper hemicontinuous
correspondence $F : \prod_{j \in I} X_j \to \mathcal{P}(X_i)$ with convex values in $E_i$ such that
for all $x \in W$, $F(x)$ is nonempty, $F(x) \subseteq T(x) + V$, and $x_i \notin \overline{F(x)}$.
-/
theorem hasAgentEUSCSProperty_iff_exists {I : Type*} {E : I → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)]
    {X : ∀ j, Set (E j)} {i : I} {W : Set (∀ j, X j)} {T : (∀ j, X j) → Set (X i)} :
    HasAgentEUSCSProperty i W T ↔
      ∀ V : Set (E i), V ∈ 𝓝 (0 : E i) → Convex ℝ V → Balanced ℝ V →
        ∃ F : (∀ j, X j) → Set (X i), UpperHemicontinuous F ∧
          (∀ x, Convex ℝ (((↑) : X i → E i) '' F x)) ∧
          ∀ x ∈ W, (F x).Nonempty ∧
            (((↑) : X i → E i) '' F x ⊆ (((↑) : X i → E i) '' T x) + V) ∧
            x i ∉ closure (F x) := by
  rw [hasAgentEUSCSProperty_iff, hasEUSCSProperty_iff]
  refine forall₄_congr fun V _ _ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨S, hS_uhc, hS_conv, hS_W⟩
    refine ⟨fun x ↦ S (piSplitHomeomorph i x),
      upperHemicontinuous_comp_continuous hS_uhc (piSplitHomeomorph i).continuous,
      fun x ↦ hS_conv (piSplitHomeomorph i x), fun x hxW ↦ ?_⟩
    rcases hS_W (piSplitHomeomorph i x) (mem_image_of_mem _ hxW) with ⟨hne, hsub, hnot⟩
    rw [(piSplitHomeomorph i).symm_apply_apply] at hsub
    rw [piSplitHomeomorph_apply_fst] at hnot
    exact ⟨hne, hsub, hnot⟩
  · rintro ⟨F, hF_uhc, hF_conv, hF_W⟩
    refine ⟨fun p ↦ F ((piSplitHomeomorph i).symm p),
      upperHemicontinuous_comp_continuous hF_uhc (piSplitHomeomorph i).symm.continuous,
      fun p ↦ hF_conv ((piSplitHomeomorph i).symm p), ?_⟩
    rintro _ ⟨x, hxW, rfl⟩
    rcases hF_W x hxW with ⟨hne, hsub, hnot⟩
    dsimp only
    rw [(piSplitHomeomorph i).symm_apply_apply, piSplitHomeomorph_apply_fst]
    exact ⟨hne, hsub, hnot⟩

/-- Locally convex neighborhood-basis form of `HasAgentEUSCSProperty`, quantifying over open
absolutely convex symmetric neighborhoods of $0$ in $E_i$. -/
theorem hasAgentEUSCSProperty_iff_isAbsConvexSymmNhds {I : Type*} {E : I → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)]
    {X : ∀ j, Set (E j)} {i : I} [IsTopologicalAddGroup (E i)] [ContinuousSMul ℝ (E i)]
    [LocallyConvexSpace ℝ (E i)] {W : Set (∀ j, X j)} {T : (∀ j, X j) → Set (X i)} :
    HasAgentEUSCSProperty i W T ↔
      ∀ V : Set (E i), IsAbsConvexSymmNhds V →
        ∃ F : (∀ j, X j) → Set (X i), UpperHemicontinuous F ∧
          (∀ x, Convex ℝ (((↑) : X i → E i) '' F x)) ∧
          ∀ x ∈ W, (F x).Nonempty ∧
            (((↑) : X i → E i) '' F x ⊆ (((↑) : X i → E i) '' T x) + V) ∧
            x i ∉ closure (F x) := by
  rw [hasAgentEUSCSProperty_iff_exists]
  refine ⟨fun h V hV ↦ ?_, fun h V hV _ _ ↦ ?_⟩
  · rcases isAbsConvexSymmNhds_iff.mp hV with ⟨hVo, h0V, hVc, hVb⟩
    exact h V (hVo.mem_nhds h0V) hVc hVb
  · rcases hasBasis_isAbsConvexSymmNhds.mem_iff.mp hV with ⟨U, hU, hUV⟩
    obtain ⟨F, hF_uhc, hF_conv, hF_W⟩ := h U hU
    exact ⟨F, hF_uhc, hF_conv, fun x hxW ↦ ⟨(hF_W x hxW).1,
      (hF_W x hxW).2.1.trans (add_subset_add_left hUV), (hF_W x hxW).2.2⟩⟩

end EUSCSProperty

/-! ### Counterexamples to Unrepaired Selection and Compatibility Hypotheses -/

section Counterexamples

/-- Literal un-repaired version of `HasEUSCSProperty` omitting the requirement
$(S(p)).\mathrm{Nonempty}$ for $p \in K$. -/
@[expose]
def HasWeakEUSCSProperty {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalSpace Y] {X : Set E}
    (K : Set (X × Y)) (T : X × Y → Set X) : Prop :=
  ∀ V : Set E, V ∈ 𝓝 (0 : E) → Convex ℝ V → Balanced ℝ V →
    ∃ S : X × Y → Set X, UpperHemicontinuous S ∧
      (∀ p, Convex ℝ (((↑) : X → E) '' S p)) ∧
      ∀ p ∈ K, (((↑) : X → E) '' S p ⊆ (((↑) : X → E) '' T p) + V) ∧
        p.1 ∉ closure (S p)

lemma hasWeakEUSCSProperty_def {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalSpace Y] {X : Set E}
    (K : Set (X × Y)) (T : X × Y → Set X) :
    HasWeakEUSCSProperty K T =
      (∀ V : Set E, V ∈ 𝓝 (0 : E) → Convex ℝ V → Balanced ℝ V →
        ∃ S : X × Y → Set X, UpperHemicontinuous S ∧
          (∀ p, Convex ℝ (((↑) : X → E) '' S p)) ∧
          ∀ p ∈ K, (((↑) : X → E) '' S p ⊆ (((↑) : X → E) '' T p) + V) ∧
            p.1 ∉ closure (S p)) := rfl

@[simp, grind =]
lemma hasWeakEUSCSProperty_iff {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalSpace Y] {X : Set E}
    {K : Set (X × Y)} {T : X × Y → Set X} :
    HasWeakEUSCSProperty K T ↔
      ∀ V : Set E, V ∈ 𝓝 (0 : E) → Convex ℝ V → Balanced ℝ V →
        ∃ S : X × Y → Set X, UpperHemicontinuous S ∧
          (∀ p, Convex ℝ (((↑) : X → E) '' S p)) ∧
          ∀ p ∈ K, (((↑) : X → E) '' S p ⊆ (((↑) : X → E) '' T p) + V) ∧
            p.1 ∉ closure (S p) := Iff.rfl

/-- Without nonemptiness of $S(p)$ on $K$, the constant empty correspondence $S \equiv \emptyset$
witnesses `HasWeakEUSCSProperty K T` vacuously for every subset $K$ and every correspondence $T$. -/
theorem hasWeakEUSCSProperty_always {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalSpace Y] {X : Set E}
    (K : Set (X × Y)) (T : X × Y → Set X) :
    HasWeakEUSCSProperty K T := by
  rw [hasWeakEUSCSProperty_iff]
  intro _ _ _ _
  refine ⟨fun _ ↦ ∅, Semicontinuous.const, fun _ ↦ by simp [convex_empty], fun _ _ ↦ ?_⟩
  simp

/-- Agent-$i$ counterpart of `HasWeakEUSCSProperty` on $W \subseteq \prod_{j \in I} X_j$. -/
@[expose]
def HasWeakAgentEUSCSProperty {I : Type*} {E : I → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] {X : ∀ j, Set (E j)}
    (i : I) (W : Set (∀ j, X j)) (T : (∀ j, X j) → Set (X i)) : Prop :=
  HasWeakEUSCSProperty ((piSplitHomeomorph i) '' W) (fun p ↦ T ((piSplitHomeomorph i).symm p))

lemma hasWeakAgentEUSCSProperty_def {I : Type*} {E : I → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] {X : ∀ j, Set (E j)}
    (i : I) (W : Set (∀ j, X j)) (T : (∀ j, X j) → Set (X i)) :
    HasWeakAgentEUSCSProperty i W T =
      HasWeakEUSCSProperty ((piSplitHomeomorph i) '' W)
        (fun p ↦ T ((piSplitHomeomorph i).symm p)) := rfl

@[simp, grind =]
lemma hasWeakAgentEUSCSProperty_iff {I : Type*} {E : I → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] {X : ∀ j, Set (E j)}
    {i : I} {W : Set (∀ j, X j)} {T : (∀ j, X j) → Set (X i)} :
    HasWeakAgentEUSCSProperty i W T ↔
      HasWeakEUSCSProperty ((piSplitHomeomorph i) '' W)
        (fun p ↦ T ((piSplitHomeomorph i).symm p)) := Iff.rfl

/-- Every agent correspondence vacuously satisfies `HasWeakAgentEUSCSProperty`. -/
theorem hasWeakAgentEUSCSProperty_always {I : Type*} {E : I → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] {X : ∀ j, Set (E j)}
    (i : I) (W : Set (∀ j, X j)) (T : (∀ j, X j) → Set (X i)) :
    HasWeakAgentEUSCSProperty i W T :=
  hasWeakEUSCSProperty_always _ _

/-- Counterexample to omitting nonemptiness in `HasEUSCSProperty`: on the nonempty compact convex
strategy space $X_{()} = [0, 1] \subseteq \mathbb{R}$, the constant full-interval correspondences
$A = P = B \equiv [0, 1]$ satisfy $A_i(x) \cap P_i(x) \subseteq B_i(x)$, have upper hemicontinuous
nonempty convex-valued closures $\overline{B_i(x)}$, open $W_i = \{x \mid (A_i(x) \cap
P_i(x)).\mathrm{Nonempty}\}$, and `HasWeakAgentEUSCSProperty` for $\overline{A_i \cap P_i}$ on
$W_i$, yet admit no abstract economy equilibrium. -/
theorem not_forall_equilibrium_without_nonempty_selection :
    let X : Unit → Set ℝ := fun _ ↦ Icc (0 : ℝ) 1
    let APB : ∀ i : Unit, (∀ j, X j) → Set (X i) := fun _ _ ↦ univ
    (∀ i, (X i).Nonempty ∧ IsCompact (X i) ∧ Convex ℝ (X i)) ∧
      (∀ i, UpperHemicontinuous (fun x : ∀ j, X j ↦ closure (APB i x))) ∧
      (∀ i x, (closure (APB i x)).Nonempty ∧
        Convex ℝ (((↑) : X i → ℝ) '' closure (APB i x)) ∧
        APB i x ∩ APB i x ⊆ APB i x) ∧
      (∀ i, IsOpen {x : ∀ j, X j | (APB i x ∩ APB i x).Nonempty}) ∧
      (∀ i, HasWeakAgentEUSCSProperty i {x : ∀ j, X j | (APB i x ∩ APB i x).Nonempty}
        (fun x ↦ closure (APB i x ∩ APB i x))) ∧
      ¬ ∃ xStar : ∀ i, X i, IsAbstractEconomyEquilibrium APB APB APB xStar := by
  dsimp only
  have h0 : (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ (univ : Set (Icc (0 : ℝ) 1)) := mem_univ _
  refine ⟨fun _ ↦ ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc 0 1⟩,
    fun _ ↦ Semicontinuous.const,
    fun _ _ ↦ ⟨⟨⟨0, by norm_num⟩, by simp⟩, ?_, inter_subset_left⟩,
    fun _ ↦ ?_,
    fun i ↦ hasWeakAgentEUSCSProperty_always i _ _,
    ?_⟩
  · rw [closure_univ, Subtype.coe_image_univ]
    exact convex_Icc 0 1
  · have hW_univ : {x : Unit → Icc (0 : ℝ) 1 |
        ((univ : Set (Icc (0 : ℝ) 1)) ∩ univ).Nonempty} = univ :=
      eq_univ_of_forall fun _ ↦ ⟨⟨0, by norm_num⟩, h0, h0⟩
    rw [hW_univ]
    exact isOpen_univ
  · rintro ⟨xStar, heq⟩
    have hempty := heq.inter_eq_empty ()
    simp only [inter_self] at hempty
    exact notMem_empty (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) (hempty ▸ h0)

/-- Constant singleton second-constraint correspondence $B_{()}(x) = \{0\}$ on $X_{()} = [0, 1]$ for
the counterexample omitting $A_i(x) \cap P_i(x) \subseteq \overline{B_i(x)}$. -/
@[expose]
def constraintSubsetCounterexampleB (_ : Unit) (_ : Unit → Icc (0 : ℝ) 1) :
    Set (Icc (0 : ℝ) 1) :=
  {⟨0, by norm_num⟩}

lemma constraintSubsetCounterexampleB_def (i : Unit) (x : Unit → Icc (0 : ℝ) 1) :
    constraintSubsetCounterexampleB i x = {⟨0, by norm_num⟩} := rfl

@[simp, grind =]
lemma mem_constraintSubsetCounterexampleB_iff {i : Unit} {x : Unit → Icc (0 : ℝ) 1}
    {y : Icc (0 : ℝ) 1} :
    y ∈ constraintSubsetCounterexampleB i x ↔ y = ⟨0, by norm_num⟩ :=
  mem_singleton_iff

/-- First-constraint and preference correspondence on $X_{()} = [0, 1]$ equal to $\{1\}$ when
$x_{()} < 1/2$ and $\emptyset$ when $x_{()} \ge 1/2$. -/
@[expose]
noncomputable def constraintSubsetCounterexampleAP (_ : Unit)
    (x : Unit → Icc (0 : ℝ) 1) : Set (Icc (0 : ℝ) 1) :=
  if (x () : ℝ) < 1 / 2 then {⟨1, by norm_num⟩} else ∅

lemma constraintSubsetCounterexampleAP_def (i : Unit) (x : Unit → Icc (0 : ℝ) 1) :
    constraintSubsetCounterexampleAP i x =
      if (x () : ℝ) < 1 / 2 then {⟨1, by norm_num⟩} else ∅ := rfl

@[simp, grind =]
lemma mem_constraintSubsetCounterexampleAP_iff {i : Unit} {x : Unit → Icc (0 : ℝ) 1}
    {y : Icc (0 : ℝ) 1} :
    y ∈ constraintSubsetCounterexampleAP i x ↔
      (x () : ℝ) < 1 / 2 ∧ y = ⟨1, by norm_num⟩ := by
  simp [constraintSubsetCounterexampleAP]

/-- Counterexample to omitting $A_i(x) \cap P_i(x) \subseteq \overline{B_i(x)}$: on the nonempty
compact convex strategy space $X_{()} = [0, 1] \subseteq \mathbb{R}$, the economy with
$B_{()}(x) = \{0\}$ and $A_{()}(x) = P_{()}(x) = \{1\}$ for $x_{()} < 1/2$ (and $\emptyset$
otherwise) has upper hemicontinuous nonempty convex-valued $\overline{B_i(x)}$, open nonempty
$W_{()} = \{x \mid x_{()} < 1/2\}$, and satisfies the repaired `HasAgentEUSCSProperty` on $W_{()}$
(witnessed by the constant singleton $F(x) = \{1\}$), yet admits no abstract economy equilibrium. -/
theorem not_forall_equilibrium_without_constraint_subset :
    let X : Unit → Set ℝ := fun _ ↦ Icc (0 : ℝ) 1
    (∀ i, (X i).Nonempty ∧ IsCompact (X i) ∧ Convex ℝ (X i)) ∧
      (∀ i, UpperHemicontinuous
        (fun x : ∀ j, X j ↦ closure (constraintSubsetCounterexampleB i x))) ∧
      (∀ i x, (closure (constraintSubsetCounterexampleB i x)).Nonempty ∧
        Convex ℝ (((↑) : X i → ℝ) '' closure (constraintSubsetCounterexampleB i x))) ∧
      (∀ i, IsOpen {x : ∀ j, X j |
        (constraintSubsetCounterexampleAP i x ∩ constraintSubsetCounterexampleAP i x).Nonempty}) ∧
      (∀ i, HasAgentEUSCSProperty i
        {x : ∀ j, X j |
          (constraintSubsetCounterexampleAP i x ∩ constraintSubsetCounterexampleAP i x).Nonempty}
        (fun x ↦ closure
          (constraintSubsetCounterexampleAP i x ∩ constraintSubsetCounterexampleAP i x))) ∧
      ¬ ∃ xStar : ∀ i, X i,
        IsAbstractEconomyEquilibrium constraintSubsetCounterexampleAP
          constraintSubsetCounterexampleAP constraintSubsetCounterexampleB xStar := by
  dsimp only
  let zeroPt : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let onePt : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hW_eq : ∀ i : Unit,
      {x : Unit → Icc (0 : ℝ) 1 |
        (constraintSubsetCounterexampleAP i x ∩ constraintSubsetCounterexampleAP i x).Nonempty} =
        {x : Unit → Icc (0 : ℝ) 1 | (x () : ℝ) < 1 / 2} := fun i ↦ by
    ext x
    simp only [mem_ofPred_eq, inter_self]
    exact ⟨fun ⟨_, hy⟩ ↦ (mem_constraintSubsetCounterexampleAP_iff.mp hy).1,
      fun hx ↦ ⟨onePt, mem_constraintSubsetCounterexampleAP_iff.mpr ⟨hx, rfl⟩⟩⟩
  refine ⟨fun _ ↦ ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc 0 1⟩,
    fun _ ↦ UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Filter.univ_mem' fun _ ↦ h,
    fun _ _ ↦ ⟨⟨zeroPt, subset_closure (mem_constraintSubsetCounterexampleB_iff.mpr rfl)⟩, ?_⟩,
    fun i ↦ ?_,
    fun i ↦ ?_,
    ?_⟩
  · rw [constraintSubsetCounterexampleB_def, closure_singleton, image_singleton]
    exact convex_singleton 0
  · rw [hW_eq i]
    exact isOpen_lt (continuous_subtype_val.comp (continuous_apply ())) continuous_const
  · cases i
    rw [hasAgentEUSCSProperty_iff_exists, hW_eq ()]
    intro V hV _ _
    refine ⟨fun _ ↦ {onePt}, Semicontinuous.const,
      fun _ ↦ by rw [image_singleton]; exact convex_singleton 1, fun x hx ↦ ?_⟩
    have hx_lt : (x () : ℝ) < 1 / 2 := hx
    have hAP_eq : constraintSubsetCounterexampleAP () x ∩ constraintSubsetCounterexampleAP () x =
        {onePt} := by
      rw [inter_self, constraintSubsetCounterexampleAP_def, ite_eq_left hx_lt]
    refine ⟨singleton_nonempty onePt, ?_, ?_⟩
    · rw [hAP_eq, closure_singleton, image_singleton, singleton_subset_iff]
      exact ⟨1, rfl, 0, mem_of_mem_nhds hV, add_zero 1⟩
    · rw [closure_singleton, mem_singleton_iff]
      intro hxeq
      have hx1 : (x () : ℝ) = 1 := congrArg Subtype.val hxeq
      linarith
  · rintro ⟨xStar, heq⟩
    have hxB := heq.mem_graphAdherence ()
    have hconst : constraintSubsetCounterexampleB () = fun _ ↦ {zeroPt} := rfl
    rw [hconst, graphAdherence_const_of_isClosed isClosed_singleton xStar,
      mem_singleton_iff] at hxB
    have hx0 : (xStar () : ℝ) = 0 := congrArg Subtype.val hxB
    have hone_mem : onePt ∈
        constraintSubsetCounterexampleAP () xStar ∩ constraintSubsetCounterexampleAP () xStar := by
      rw [inter_self, mem_constraintSubsetCounterexampleAP_iff]
      exact ⟨by linarith, rfl⟩
    rw [heq.inter_eq_empty ()] at hone_mem
    exact notMem_empty onePt hone_mem

end Counterexamples

/-! ### Equilibrium Existence Under the e-Upper Semicontinuous Selection Property -/

section EquilibriumExistence

private lemma upperHemicontinuous_image_of_continuous {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {S : α → Set β} {f : β → γ} (hS : UpperHemicontinuous S) (hf : Continuous f) :
    UpperHemicontinuous (fun x ↦ f '' S x) :=
  UpperHemicontinuous.of_forall_isOpen fun x U hU hSU ↦
    (hS.forall_isOpen x (f ⁻¹' U) (hU.preimage hf) (image_subset_iff.mp hSU)).mono
      fun _ hx' ↦ image_subset_iff.mpr hx'

private lemma upperHemicontinuous_closure_of_normal {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [NormalSpace β] {F : α → Set β}
    (hF : UpperHemicontinuous F) : UpperHemicontinuous (fun x ↦ closure (F x)) := by
  refine UpperHemicontinuous.of_forall_isOpen fun x U hU hsub ↦ ?_
  obtain ⟨G, hGo, hFG, hGU⟩ := normal_exists_closure_subset isClosed_closure hU hsub
  exact (hF.forall_isOpen x G hGo (subset_closure.trans hFG)).mono
    fun _ hx' ↦ (closure_mono hx').trans hGU

private lemma closure_add_closure_subset_closure_add {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (M N : Set E) :
    closure M + closure N ⊆ closure (M + N) := by
  calc closure M + closure N
      = (fun p : E × E ↦ p.1 + p.2) '' (closure M ×ˢ closure N) := (image_prod (· + ·)).symm
    _ = (fun p : E × E ↦ p.1 + p.2) '' closure (M ×ˢ N) := by rw [closure_prod_eq]
    _ ⊆ closure ((fun p : E × E ↦ p.1 + p.2) '' (M ×ˢ N)) :=
        image_closure_subset_closure_image continuous_add
    _ = closure (M + N) := congrArg closure (image_prod (· + ·))

private lemma closure_image_add_eq_image_closure_add_closure {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {X : Set E} (hX_cpt : IsCompact X)
    (S : Set X) (V : Set E) :
    closure ((((↑) : X → E) '' S) + V) = (((↑) : X → E) '' closure S) + closure V := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_cpt
  have hK_cpt : IsCompact (((↑) : X → E) '' closure S) :=
    isClosed_closure.isCompact.image continuous_subtype_val
  have hclosed : IsClosed ((((↑) : X → E) '' closure S) + closure V) :=
    isClosed_closure.add_left_of_isCompact hK_cpt
  refine Subset.antisymm
    (closure_minimal (add_subset_add (image_mono subset_closure) subset_closure) hclosed) ?_
  calc (((↑) : X → E) '' closure S) + closure V
      ⊆ closure (((↑) : X → E) '' S) + closure V :=
        add_subset_add_right (image_closure_subset_closure_image continuous_subtype_val)
    _ ⊆ closure ((((↑) : X → E) '' S) + V) := closure_add_closure_subset_closure_add _ _

private lemma upperHemicontinuous_preimage_closure_add {α E : Type*} [TopologicalSpace α]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] {X : Set E}
    (hX_cpt : IsCompact X) {B : α → Set X}
    (hB_uhc : UpperHemicontinuous (fun x ↦ closure (B x))) (V : Set E) :
    UpperHemicontinuous
      (fun x ↦ {y : X | (y : E) ∈ closure ((((↑) : X → E) '' B x) + V)}) := by
  let S : α → Set E := fun x ↦ ((↑) : X → E) '' closure (B x)
  have hS_uhc : UpperHemicontinuous S :=
    upperHemicontinuous_image_of_continuous hB_uhc continuous_subtype_val
  have h_ambient : UpperHemicontinuous (fun x ↦ (S x + closure V) ∩ X) :=
    upperHemicontinuous_add_inter hS_uhc isClosed_closure hX_cpt
  refine UpperHemicontinuous.of_forall_isOpen fun x U hU hsub ↦ ?_
  rcases isOpen_induced_iff.mp hU with ⟨UE, hUE, hUE_eq⟩
  have h_amb_sub : (S x + closure V) ∩ X ⊆ UE := by
    rintro z ⟨hz_add, hzX⟩
    have hz_mem : (⟨z, hzX⟩ : X) ∈ {y : X | (y : E) ∈ closure ((((↑) : X → E) '' B x) + V)} := by
      change z ∈ closure ((((↑) : X → E) '' B x) + V)
      rwa [closure_image_add_eq_image_closure_add_closure hX_cpt (B x) V]
    have hzU : (⟨z, hzX⟩ : X) ∈ U := hsub hz_mem
    rwa [← hUE_eq] at hzU
  refine (h_ambient.forall_isOpen x UE hUE h_amb_sub).mono fun x' hx' y hy ↦ ?_
  rw [← hUE_eq]
  change (y : E) ∈ UE
  apply hx'
  refine ⟨?_, y.2⟩
  rwa [← closure_image_add_eq_image_closure_add_closure hX_cpt (B x') V]

private lemma upperHemicontinuous_piecewise_of_isOpen {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {W : Set α} (hW : IsOpen W)
    {F G T : α → Set β} (hF : UpperHemicontinuous F) (hG : UpperHemicontinuous G)
    (hFG : ∀ x ∈ W, F x ⊆ G x) (hT_on : ∀ x ∈ W, T x = F x) (hT_off : ∀ x, x ∉ W → T x = G x) :
    UpperHemicontinuous T := by
  refine UpperHemicontinuous.of_forall_isOpen fun x U hU hTU ↦ ?_
  by_cases hxW : x ∈ W
  · rw [hT_on x hxW] at hTU
    refine Filter.mem_of_superset
      (Filter.inter_mem (hW.mem_nhds hxW) (hF.forall_isOpen x U hU hTU)) ?_
    rintro x' ⟨hx'W, hx'F⟩
    change T x' ⊆ U
    rwa [hT_on x' hx'W]
  · rw [hT_off x hxW] at hTU
    refine Filter.mem_of_superset (hG.forall_isOpen x U hU hTU) fun x' hx'G ↦ ?_
    change T x' ⊆ U
    by_cases hx'W : x' ∈ W
    · rw [hT_on x' hx'W]
      exact (hFG x' hx'W).trans hx'G
    · rwa [hT_off x' hx'W]

private lemma isClosed_setValuedGraph_of_upperHemicontinuous_regular
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [RegularSpace β]
    {G : α → Set β} (hG_uhc : UpperHemicontinuous G) (hG_closed : ∀ x, IsClosed (G x)) :
    IsClosed (setValuedGraph G) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hnot
  rw [mem_compl_iff, mem_setValuedGraph_iff] at hnot
  obtain ⟨C, hC_nhds, hC_closed, hC_sub⟩ :=
    exists_mem_nhds_isClosed_subset ((hG_closed x).isOpen_compl.mem_nhds hnot)
  rcases mem_nhds_iff.mp hC_nhds with ⟨W, hWC, hWo, hyW⟩
  have hGx_sub : G x ⊆ Cᶜ := fun z hz hzC ↦ hC_sub hzC hz
  rcases mem_nhds_iff.mp (hG_uhc.forall_isOpen x Cᶜ hC_closed.isOpen_compl hGx_sub) with
    ⟨V, hVG, hVo, hxV⟩
  refine ⟨V ×ˢ W, ?_, hVo.prod hWo, ⟨hxV, hyW⟩⟩
  rintro ⟨x', y'⟩ ⟨hx'V, hy'W⟩ hy'G
  exact hVG hx'V hy'G (hWC hy'W)

private lemma convex_image_closure_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {X : Set E} (hX_conv : Convex ℝ X) {M : Set X}
    (hM_conv : Convex ℝ (((↑) : X → E) '' M)) :
    Convex ℝ (((↑) : X → E) '' closure M) := by
  have heq : ((↑) : X → E) '' closure M = X ∩ closure (((↑) : X → E) '' M) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image M]
    ext z
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ ⟨y.2, hy⟩, fun ⟨hzX, hzC⟩ ↦ ⟨⟨z, hzX⟩, hzC, rfl⟩⟩
  rw [heq]
  exact hX_conv.inter hM_conv.closure

private lemma isAbsConvexSymmNhds_biInter_finset {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {ι : Type*} (s : Finset ι) {V : ι → Set F}
    (hV : ∀ k ∈ s, IsAbsConvexSymmNhds (V k)) :
    IsAbsConvexSymmNhds (⋂ k ∈ s, V k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAbsConvexSymmNhds_univ
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hV a (Finset.mem_insert_self a s)).inter
      (ih fun k hk ↦ hV k (Finset.mem_insert_of_mem hk))

/-- Equilibrium existence for two-constraint abstract economies under the e-upper semicontinuous
selection property in locally convex real topological vector spaces (without requiring `T2Space`):
let $I$ be an arbitrary (possibly uncountable) agent index type, let $(E_i)_{i \in I}$ be locally
convex real topological vector spaces, and let $X_i \subseteq E_i$ be nonempty compact convex
strategy sets. Suppose for each agent $i \in I$ that $x \mapsto \overline{B_i(x)}$ is upper
hemicontinuous with nonempty convex values in $E_i$, $A_i(x) \cap P_i(x) \subseteq
\overline{B_i(x)}$ for every profile $x \in \prod_{j \in I} X_j$, the set
$W_i = \{x \mid A_i(x) \cap P_i(x) \ne \emptyset\}$ is open, and
$x \mapsto \overline{A_i(x) \cap P_i(x)}$ satisfies `HasAgentEUSCSProperty` on $W_i$. Then there
exists an equilibrium profile $x^\ast \in \prod_{i \in I} X_i$ satisfying
$x_i^\ast \in \overline{B_i}(x^\ast)$ and $A_i(x^\ast) \cap P_i(x^\ast) = \emptyset$ for all
$i \in I$. -/
theorem exists_abstractEconomyEquilibrium_of_hasEUSCSProperty {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] {X : ∀ i, Set (E i)}
    {A P B : ∀ i, (∀ j, X j) → Set (X i)}
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_cpt : ∀ i, IsCompact (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    (hB_uhc : ∀ i, UpperHemicontinuous (fun x : ∀ j, X j ↦ closure (B i x)))
    (hB_ne : ∀ i x, (closure (B i x)).Nonempty)
    (hB_conv : ∀ i x, Convex ℝ (((↑) : X i → E i) '' closure (B i x)))
    (hAPB : ∀ i x, A i x ∩ P i x ⊆ closure (B i x))
    (hW_open : ∀ i, IsOpen {x : ∀ j, X j | (A i x ∩ P i x).Nonempty})
    (h_euscs : ∀ i, HasAgentEUSCSProperty i {x : ∀ j, X j | (A i x ∩ P i x).Nonempty}
      (fun x ↦ closure (A i x ∩ P i x))) :
    ∃ xStar : ∀ i, X i, IsAbstractEconomyEquilibrium A P B xStar := by
  classical
  have : ∀ i, CompactSpace (X i) := fun i ↦ isCompact_iff_compactSpace.mp (hX_cpt i)
  let W : ∀ i, Set (∀ j, X j) := fun i ↦ {x | (A i x ∩ P i x).Nonempty}
  let BV : ∀ i, Set (E i) → (∀ j, X j) → Set (X i) := fun i Vi x ↦
    {y : X i | (y : E i) ∈ closure ((((↑) : X i → E i) '' B i x) + Vi)}
  have hBV_uhc : ∀ i (Vi : Set (E i)), UpperHemicontinuous (BV i Vi) := fun i Vi ↦
    upperHemicontinuous_preimage_closure_add (hX_cpt i) (hB_uhc i) Vi
  have hBV_closed : ∀ i (Vi : Set (E i)) x, IsClosed (BV i Vi x) := fun _ _ _ ↦
    isClosed_closure.preimage continuous_subtype_val
  let 𝔅 := ∀ i, {Vi : Set (E i) // IsAbsConvexSymmNhds Vi}
  let Q : 𝔅 → Set (∀ j, X j) := fun V ↦
    {x : ∀ j, X j | ∀ i, x i ∈ BV i (V i).1 x ∧ x ∉ W i}
  have hQ_closed : ∀ V : 𝔅, IsClosed (Q V) := fun V ↦ by
    have heq : Q V = ⋂ i : I,
        ((fun x : ∀ j, X j ↦ (x, x i)) ⁻¹' setValuedGraph (BV i (V i).1)) ∩ (W i)ᶜ := by
      ext x
      simp only [Q, W, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage,
        mem_setValuedGraph_iff, mem_compl_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    exact ((isClosed_setValuedGraph_of_upperHemicontinuous_regular
      (hBV_uhc i (V i).1) (hBV_closed i (V i).1)).preimage
        (continuous_id.prodMk (continuous_apply i))).inter (hW_open i).isClosed_compl
  have hQ_ne : ∀ V : 𝔅, (Q V).Nonempty := fun V ↦ by
    have hexF : ∀ i : I, ∃ F : (∀ j, X j) → Set (X i), UpperHemicontinuous F ∧
        (∀ x, Convex ℝ (((↑) : X i → E i) '' F x)) ∧
        ∀ x ∈ W i, (F x).Nonempty ∧
          (((↑) : X i → E i) '' F x ⊆
            (((↑) : X i → E i) '' closure (A i x ∩ P i x)) + (V i).1) ∧
          x i ∉ closure (F x) :=
      fun i ↦ (hasAgentEUSCSProperty_iff_isAbsConvexSymmNhds.mp (h_euscs i)) (V i).1 (V i).2
    let F : ∀ i, (∀ j, X j) → Set (X i) := fun i ↦ (hexF i).choose
    have hF_spec := fun i ↦ (hexF i).choose_spec
    let TV : ∀ i, (∀ j, X j) → Set (X i) := fun i x ↦
      if x ∈ W i then closure (F i x) else BV i (V i).1 x
    have hF_sub_BV : ∀ i, ∀ x ∈ W i, closure (F i x) ⊆ BV i (V i).1 x := fun i x hxW ↦ by
      refine closure_minimal (fun y hyF ↦ ?_) (hBV_closed i (V i).1 x)
      change (y : E i) ∈ closure ((((↑) : X i → E i) '' B i x) + (V i).1)
      rw [closure_image_add_eq_image_closure_add_closure (hX_cpt i) (B i x) (V i).1]
      have h_clos_sub : closure (A i x ∩ P i x) ⊆ closure (B i x) :=
        closure_minimal (hAPB i x) isClosed_closure
      exact ((hF_spec i).2.2 x hxW).2.1 (mem_image_of_mem _ hyF) |>
        add_subset_add (image_mono h_clos_sub) subset_closure
    have hTV_uhc : ∀ i, UpperHemicontinuous (TV i) := fun i ↦
      upperHemicontinuous_piecewise_of_isOpen (hW_open i)
        (upperHemicontinuous_closure_of_normal (hF_spec i).1)
        (hBV_uhc i (V i).1) (hF_sub_BV i)
        (fun _ hxW ↦ ite_eq_left hxW) (fun _ hxW ↦ ite_eq_right hxW)
    have hD_ne : ∀ i, (univ : Set (X i)).Nonempty :=
      fun i ↦ ⟨⟨(hX_ne i).some, (hX_ne i).some_mem⟩, mem_univ _⟩
    have hD_conv : ∀ i, Convex ℝ (((↑) : X i → E i) '' (univ : Set (X i))) :=
      fun i ↦ by rw [Subtype.coe_image_univ]; exact hX_conv i
    obtain ⟨xV, _, hxV_fp⟩ := exists_fixedPt_pi_of_forall_upperHemicontinuous
      hD_ne (fun _ ↦ isCompact_univ) hD_conv hTV_uhc
      (fun i x _ ↦ by
        by_cases hxW : x ∈ W i
        · simp only [TV, ite_eq_left hxW]; exact isClosed_closure
        · simp only [TV, ite_eq_right hxW]; exact hBV_closed i (V i).1 x)
      (fun _ _ _ ↦ subset_univ _)
      (fun i x _ ↦ by
        by_cases hxW : x ∈ W i
        · simp only [TV, ite_eq_left hxW]
          exact closure_nonempty_iff.mpr ((hF_spec i).2.2 x hxW).1
        · simp only [TV, ite_eq_right hxW]
          rcases hB_ne i x with ⟨y₀, hy₀⟩
          refine ⟨y₀, ?_⟩
          change (y₀ : E i) ∈ closure ((((↑) : X i → E i) '' B i x) + (V i).1)
          rw [closure_image_add_eq_image_closure_add_closure (hX_cpt i) (B i x) (V i).1]
          exact ⟨(y₀ : E i), mem_image_of_mem _ hy₀, 0,
            subset_closure (isAbsConvexSymmNhds_iff.mp (V i).2).2.1, add_zero _⟩)
      (fun i x _ ↦ by
        by_cases hxW : x ∈ W i
        · simp only [TV, ite_eq_left hxW]
          exact convex_image_closure_of_convex (hX_conv i) ((hF_spec i).2.1 x)
        · simp only [TV, ite_eq_right hxW]
          have himg : ((↑) : X i → E i) '' BV i (V i).1 x =
              X i ∩ ((((↑) : X i → E i) '' closure (B i x)) + closure (V i).1) := by
            ext z
            simp only [BV, closure_image_add_eq_image_closure_add_closure (hX_cpt i) (B i x),
              mem_image, mem_ofPred_eq, mem_inter_iff]
            exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ ⟨y.2, hy⟩, fun ⟨hzX, hzA⟩ ↦ ⟨⟨z, hzX⟩, hzA, rfl⟩⟩
          rw [himg]
          exact (hX_conv i).inter
            ((hB_conv i x).add (isAbsConvexSymmNhds_iff.mp (V i).2).2.2.1.closure))
    refine ⟨xV, fun i ↦ ?_⟩
    have hx_mem := hxV_fp i
    have hx_notW : xV ∉ W i := fun hxW ↦ by
      rw [show TV i xV = closure (F i xV) from ite_eq_left hxW] at hx_mem
      exact ((hF_spec i).2.2 xV hxW).2.2 hx_mem
    rw [show TV i xV = BV i (V i).1 xV from ite_eq_right hx_notW] at hx_mem
    exact ⟨hx_mem, hx_notW⟩
  have hQ_fip : ∀ s : Finset 𝔅, (⋂ V ∈ s, Q V).Nonempty := fun s ↦ by
    let V₀ : 𝔅 := fun i ↦
      ⟨⋂ V ∈ s, (V i).1, isAbsConvexSymmNhds_biInter_finset s fun V _ ↦ (V i).2⟩
    obtain ⟨x₀, hx₀⟩ := hQ_ne V₀
    refine ⟨x₀, mem_iInter₂.mpr fun V hVs i ↦ ⟨?_, (hx₀ i).2⟩⟩
    exact closure_mono (add_subset_add_left (biInter_subset_of_mem hVs)) (hx₀ i).1
  obtain ⟨xStar, hxStar_mem⟩ := CompactSpace.iInter_nonempty hQ_closed hQ_fip
  refine ⟨xStar, isAbstractEconomyEquilibrium_iff.mpr fun i ↦ ⟨?_, ?_⟩⟩
  · apply iInter_closure_add_subset_graphAdherence
      (𝔅 := {Vi | IsAbsConvexSymmNhds Vi}) hasBasis_isAbsConvexSymmNhds xStar
    intro Vi hVi
    let Vsys : 𝔅 := fun j ↦
      if h : j = i then h ▸ ⟨Vi, hVi⟩ else ⟨univ, isAbsConvexSymmNhds_univ⟩
    have hmem_Vsys := (mem_iInter.mp hxStar_mem Vsys i).1
    simpa [Vsys, BV] using hmem_Vsys
  · let Vuniv : 𝔅 := fun _ ↦ ⟨univ, isAbsConvexSymmNhds_univ⟩
    exact not_nonempty_iff_eq_empty.mp (mem_iInter.mp hxStar_mem Vuniv i).2

/-- Single-constraint Borglin–Keiding specialization of
`exists_abstractEconomyEquilibrium_of_hasEUSCSProperty` when $A_i = B_i$ for every agent $i \in I$,
discharging the compatibility inclusion $B_i(x) \cap P_i(x) \subseteq \overline{B_i(x)}$
automatically. -/
theorem exists_borglinKeidingEquilibrium_of_hasEUSCSProperty {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] {X : ∀ i, Set (E i)}
    {B P : ∀ i, (∀ j, X j) → Set (X i)}
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_cpt : ∀ i, IsCompact (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    (hB_uhc : ∀ i, UpperHemicontinuous (fun x : ∀ j, X j ↦ closure (B i x)))
    (hB_ne : ∀ i x, (closure (B i x)).Nonempty)
    (hB_conv : ∀ i x, Convex ℝ (((↑) : X i → E i) '' closure (B i x)))
    (hW_open : ∀ i, IsOpen {x : ∀ j, X j | (B i x ∩ P i x).Nonempty})
    (h_euscs : ∀ i, HasAgentEUSCSProperty i {x : ∀ j, X j | (B i x ∩ P i x).Nonempty}
      (fun x ↦ closure (B i x ∩ P i x))) :
    ∃ xStar : ∀ i, X i, IsBorglinKeidingEquilibrium B P xStar := by
  obtain ⟨xStar, hxStar⟩ := exists_abstractEconomyEquilibrium_of_hasEUSCSProperty
    hX_ne hX_cpt hX_conv hB_uhc hB_ne hB_conv
    (fun _ _ ↦ inter_subset_left.trans subset_closure) hW_open h_euscs
  exact ⟨xStar, isBorglinKeidingEquilibrium_iff.mpr fun i ↦ isAbstractEconomyEquilibrium_iff.mp
    hxStar i⟩

end EquilibriumExistence

/-! ### Two-Agent Intended-Domain Benchmark with Non-Upper-Hemicontinuous Preferred Constraints -/

section TwoAgentWitness

/-- Constraint correspondence $B_i(x) = [0, 1/2] \subseteq [0, 1]$ for the two-agent (`Fin 2`)
benchmark economy on $X_i = [0, 1]$. -/
@[expose]
noncomputable def twoAgentWitnessConstraint (_ : Fin 2)
    (_ : Fin 2 → Icc (0 : ℝ) 1) : Set (Icc (0 : ℝ) 1) :=
  Subtype.val ⁻¹' Icc (0 : ℝ) (1 / 2)

lemma twoAgentWitnessConstraint_def (i : Fin 2) (x : Fin 2 → Icc (0 : ℝ) 1) :
    twoAgentWitnessConstraint i x = Subtype.val ⁻¹' Icc (0 : ℝ) (1 / 2) := rfl

@[simp, grind =]
lemma mem_twoAgentWitnessConstraint_iff {i : Fin 2} {x : Fin 2 → Icc (0 : ℝ) 1}
    {y : Icc (0 : ℝ) 1} :
    y ∈ twoAgentWitnessConstraint i x ↔ (y : ℝ) ≤ 1 / 2 := by
  simp only [twoAgentWitnessConstraint, mem_preimage, mem_Icc, y.2.1, true_and]

/-- Chateauneuf order-interval preference correspondence
$P_i(x) = \{y \in [0, 1] \mid x_i + 1/4 < y\}$ for agent $i \in \mathrm{Fin}\,2$. -/
@[expose]
noncomputable def twoAgentWitnessPreference (i : Fin 2) :
    (Fin 2 → Icc (0 : ℝ) 1) → Set (Icc (0 : ℝ) 1) :=
  orderIntervalPreference i (fun y : Icc (0 : ℝ) 1 ↦ (y : ℝ) + 1 / 4) Subtype.val

lemma twoAgentWitnessPreference_def (i : Fin 2) :
    twoAgentWitnessPreference i =
      orderIntervalPreference i (fun y : Icc (0 : ℝ) 1 ↦ (y : ℝ) + 1 / 4) Subtype.val := rfl

@[simp, grind =]
lemma mem_twoAgentWitnessPreference_iff {i : Fin 2} {x : Fin 2 → Icc (0 : ℝ) 1}
    {y : Icc (0 : ℝ) 1} :
    y ∈ twoAgentWitnessPreference i x ↔ (x i : ℝ) + 1 / 4 < (y : ℝ) :=
  mem_orderIntervalPreference_iff

private lemma twoAgentWitness_nonempty_inter_iff (i : Fin 2) (x : Fin 2 → Icc (0 : ℝ) 1) :
    (twoAgentWitnessConstraint i x ∩ twoAgentWitnessPreference i x).Nonempty ↔
      (x i : ℝ) < 1 / 4 := by
  refine ⟨fun ⟨y, hyC, hyP⟩ ↦ ?_, fun hx ↦ ⟨⟨1 / 2, by norm_num⟩,
    by rw [mem_twoAgentWitnessConstraint_iff], ?_⟩⟩
  · linarith [mem_twoAgentWitnessConstraint_iff.mp hyC, mem_twoAgentWitnessPreference_iff.mp hyP]
  · rw [mem_twoAgentWitnessPreference_iff]; change (x i : ℝ) + 1 / 4 < 1 / 2; linarith

/-- For each agent $i \in \mathrm{Fin}\,2$, the preferred-constraint closure correspondence
$x \mapsto \overline{A_i(x) \cap P_i(x)}$ of the two-agent benchmark economy is not upper
hemicontinuous on $[0, 1]^2$. -/
theorem not_upperHemicontinuous_closure_inter_twoAgentWitness (i : Fin 2) :
    ¬ UpperHemicontinuous (fun x : Fin 2 → Icc (0 : ℝ) 1 ↦
      closure (twoAgentWitnessConstraint i x ∩ twoAgentWitnessPreference i x)) := by
  intro h
  let x₀ : Fin 2 → Icc (0 : ℝ) 1 := fun _ ↦ ⟨1 / 4, by norm_num⟩
  have hx₀_empty :
      closure (twoAgentWitnessConstraint i x₀ ∩ twoAgentWitnessPreference i x₀) ⊆ ∅ := by
    have hinter_empty : twoAgentWitnessConstraint i x₀ ∩ twoAgentWitnessPreference i x₀ = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hne ↦ by
        have hlt := (twoAgentWitness_nonempty_inter_iff i x₀).mp hne
        change (1 / 4 : ℝ) < 1 / 4 at hlt; linarith
    rw [hinter_empty, closure_empty]
  rcases Metric.eventually_nhds_iff.mp (h.forall_isOpen x₀ ∅ isOpen_empty hx₀_empty) with
    ⟨δ, hδ, hball⟩
  let r : ℝ := max 0 (1 / 4 - δ / 2)
  have hr_lt : r < 1 / 4 := max_lt (by norm_num) (by linarith)
  let x' : Fin 2 → Icc (0 : ℝ) 1 := fun _ ↦ ⟨r, le_max_left _ _, hr_lt.le.trans (by norm_num)⟩
  have hdist : dist x' x₀ < δ := (dist_pi_lt_iff hδ).mpr fun _ ↦ by
    change |r - 1 / 4| < δ
    rw [abs_of_neg (by linarith)]; linarith [le_max_right (0 : ℝ) (1 / 4 - δ / 2)]
  have half_mem : (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
      closure (twoAgentWitnessConstraint i x' ∩ twoAgentWitnessPreference i x') :=
    subset_closure ⟨by rw [mem_twoAgentWitnessConstraint_iff],
      by rw [mem_twoAgentWitnessPreference_iff]; change r + 1 / 4 < 1 / 2; linarith⟩
  exact hball hdist half_mem

/-- Intended-domain two-agent (`Fin 2`) non-vacuity benchmark: on $X_i = [0, 1] \subseteq
\mathbb{R}$, `twoAgentWitnessConstraint` and `twoAgentWitnessPreference` have nonempty open sets
$W_i = \{x \mid A_i(x) \cap P_i(x) \ne \emptyset\}$ and non-upper-hemicontinuous closures
$\overline{A_i(x) \cap P_i(x)}$, satisfy all hypotheses of
`exists_abstractEconomyEquilibrium_of_hasEUSCSProperty`, and admit an equilibrium (including the
explicit profile $x^\ast = (1/2, 1/2)$). -/
theorem exists_equilibrium_twoAgentWitness :
    (∀ i : Fin 2,
      {x : Fin 2 → Icc (0 : ℝ) 1 |
        (twoAgentWitnessConstraint i x ∩ twoAgentWitnessPreference i x).Nonempty}.Nonempty) ∧
    (∀ i : Fin 2, ¬ UpperHemicontinuous (fun x : Fin 2 → Icc (0 : ℝ) 1 ↦
      closure (twoAgentWitnessConstraint i x ∩ twoAgentWitnessPreference i x))) ∧
    (∃ xStar : Fin 2 → Icc (0 : ℝ) 1,
      IsAbstractEconomyEquilibrium twoAgentWitnessConstraint twoAgentWitnessPreference
        twoAgentWitnessConstraint xStar) ∧
    IsBorglinKeidingEquilibrium twoAgentWitnessConstraint twoAgentWitnessPreference
      (fun _ ↦ ⟨1 / 2, by norm_num⟩) := by
  let halfPt : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hB_closed : ∀ (i : Fin 2) x, IsClosed (twoAgentWitnessConstraint i x) := fun _ _ ↦
    isClosed_Icc.preimage continuous_subtype_val
  have hW_eq : ∀ i : Fin 2,
      {x : Fin 2 → Icc (0 : ℝ) 1 |
        (twoAgentWitnessConstraint i x ∩ twoAgentWitnessPreference i x).Nonempty} =
        {x : Fin 2 → Icc (0 : ℝ) 1 | (x i : ℝ) < 1 / 4} :=
    fun i ↦ Set.ext fun x ↦ twoAgentWitness_nonempty_inter_iff i x
  refine ⟨fun i ↦ ⟨fun _ ↦ ⟨0, by norm_num⟩,
      (twoAgentWitness_nonempty_inter_iff i _).mpr (by norm_num)⟩,
    not_upperHemicontinuous_closure_inter_twoAgentWitness, ?_, ?_⟩
  · refine exists_abstractEconomyEquilibrium_of_hasEUSCSProperty
      (fun _ ↦ ⟨0, by norm_num⟩) (fun _ ↦ isCompact_Icc) (fun _ ↦ convex_Icc 0 1)
      (fun _ ↦ UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Filter.univ_mem' fun _ ↦ h)
      (fun _ _ ↦ ⟨⟨0, by norm_num⟩,
        subset_closure (by rw [mem_twoAgentWitnessConstraint_iff]; norm_num)⟩)
      (fun i x ↦ ?_) (fun _ _ ↦ inter_subset_left.trans subset_closure)
      (fun i ↦ hW_eq i ▸ isOpen_lt (continuous_subtype_val.comp (continuous_apply i))
        continuous_const)
      (fun i ↦ ?_)
    · rw [(hB_closed i x).closure_eq]
      have himg : ((↑) : Icc (0 : ℝ) 1 → ℝ) '' twoAgentWitnessConstraint i x =
          Icc (0 : ℝ) (1 / 2) := by
        ext r
        exact ⟨fun ⟨y, hy, hyr⟩ ↦ hyr ▸ ⟨y.2.1, mem_twoAgentWitnessConstraint_iff.mp hy⟩,
          fun ⟨hr0, hr12⟩ ↦ ⟨⟨r, hr0, hr12.trans (by norm_num)⟩,
            mem_twoAgentWitnessConstraint_iff.mpr hr12, rfl⟩⟩
      rw [himg]; exact convex_Icc 0 (1 / 2)
    · rw [hasAgentEUSCSProperty_iff_exists, hW_eq i]
      intro V hV _ _
      refine ⟨fun _ ↦ {halfPt}, Semicontinuous.const,
        fun _ ↦ by rw [image_singleton]; exact convex_singleton (1 / 2), fun x hx ↦ ?_⟩
      have hx_lt : (x i : ℝ) < 1 / 4 := hx
      have hhalf_mem : halfPt ∈
          closure (twoAgentWitnessConstraint i x ∩ twoAgentWitnessPreference i x) :=
        subset_closure ⟨by rw [mem_twoAgentWitnessConstraint_iff],
          by rw [mem_twoAgentWitnessPreference_iff]; change (x i : ℝ) + 1 / 4 < 1 / 2; linarith⟩
      refine ⟨singleton_nonempty halfPt, ?_, ?_⟩
      · rw [image_singleton, singleton_subset_iff]
        exact ⟨1 / 2, mem_image_of_mem _ hhalf_mem, 0, mem_of_mem_nhds hV, add_zero _⟩
      · rw [closure_singleton, mem_singleton_iff]
        intro hxeq; linarith [show (x i : ℝ) = 1 / 2 from congrArg Subtype.val hxeq]
  · refine isBorglinKeidingEquilibrium_iff.mpr fun i ↦ ⟨?_, ?_⟩
    · have hconst : twoAgentWitnessConstraint i =
          fun _ ↦ Subtype.val ⁻¹' Icc (0 : ℝ) (1 / 2) := rfl
      rw [hconst, graphAdherence_const_of_isClosed (isClosed_Icc.preimage continuous_subtype_val)]
      exact ⟨by norm_num, le_rfl⟩
    · refine not_nonempty_iff_eq_empty.mp fun hne ↦ ?_
      have hlt := (twoAgentWitness_nonempty_inter_iff i (fun _ ↦ halfPt)).mp hne
      change (1 / 2 : ℝ) < 1 / 4 at hlt; linarith

end TwoAgentWitness

end GameTheory

end Papers.arxiv_1304_1033

end
