module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Fixed point theorems for
   nonconvex valued correspondences and applications in game theory", arXiv:1304.0716,
   https://arxiv.org/abs/1304.0716. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# Preliminaries, Biconvexity, Nonconvex-Valued Correspondences, and Generalized Quasi-Games

This module formalizes Section 2 (Preliminaries and notation) and the core definitions of
Sections 3 and 4 of Monica Patriche, *Fixed point theorems for nonconvex valued correspondences
and applications in game theory* (`arXiv:1304.0716v1`):

- Section 2 correspondence operations (`correspondenceConvexHull`, `correspondenceClosure`,
  `correspondenceInter`, `correspondenceSubGraph`, `graphAdherence`, `thickenedCorrespondence`)
  and the inclusion $\mathrm{cl}_Y T(x) \subseteq \overline{T}(x)$ (`main.tex:124-146`).
- Definition 1 (`main.tex:148-154`): upper semicontinuous correspondences
  (`IsUpperSemicontinuousOn`) and equivalence with Mathlib's `UpperHemicontinuousOn`.
- Definitions 2–4, Theorems 1–2 (Aumann and Hart [2]), and Lemma 1 (Gorski, Pfeuffer, and
  Klamroth [10]) (`main.tex:159-196`): biconvex sets (`IsBiconvexSet`), biconvex combinations
  (`IsBiconvexCombination`), the biconvex hull (`biconvexHull`), characterization of biconvex sets
  by biconvex combinations (`isBiconvexSet_iff_biconvexCombination_mem`), minimality of the
  biconvex hull (`isBiconvexSet_biconvexHull`, `biconvexHull_minimal`), and the inclusion
  $\mathrm{biconv}(A) \subseteq \mathrm{conv}(A)$ (`biconvexHull_subset_convexHull`).
- Section 3 correspondence classes (`main.tex:213-501`): weakly naturally quasiconvex (WNQ)
  correspondences (`IsWeaklyNaturallyQuasiconvexOn`), correspondences with weakly convex graph
  (WCG, `HasWeaklyConvexGraphOn`) and Remark 4, correspondences with $*$-weakly convex graph
  (`HasStarWeaklyConvexGraphOn`), $*$-weakly naturally quasiconvex correspondences
  (`IsStarWeaklyNaturallyQuasiconvexOn`), and weakly biconvex correspondences
  (`IsWeaklyBiconvexOn`).
- Section 4 definitions (`main.tex:671-689`): generalized quasi-games (`GeneralizedQuasiGame`),
  $n$-person quasi-games (`NPersonQuasiGame`), and equilibrium points
  (`GeneralizedQuasiGame.IsEquilibrium`).
-/

public section

namespace Papers.arxiv_1304_0716

open Set Filter Topology
open scoped Pointwise

/-! ## Section 2: Correspondence Notation and Preliminaries (`main.tex:124-154`) -/

/-- The pointwise convex hull correspondence $(\mathrm{co} T)(x) = \mathrm{co}(T(x))$
(`main.tex:133-136`). -/
def correspondenceConvexHull {X E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : X → Set E) (x : X) : Set E :=
  convexHull ℝ (T x)

lemma correspondenceConvexHull_def {X E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : X → Set E) :
    correspondenceConvexHull T = fun x ↦ convexHull ℝ (T x) := by rfl

@[simp]
lemma correspondenceConvexHull_apply {X E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : X → Set E) (x : X) :
    correspondenceConvexHull T x = convexHull ℝ (T x) := by rfl

lemma mem_correspondenceConvexHull_iff {X E : Type*} [AddCommMonoid E] [Module ℝ E]
    {T : X → Set E} {x : X} {y : E} :
    y ∈ correspondenceConvexHull T x ↔ y ∈ convexHull ℝ (T x) := by rfl

/-- The pointwise relative closure correspondence
$(\mathrm{cl}_Y T)(x) = \mathrm{cl}(T(x)) \cap Y$ (`main.tex:133-136`). -/
def correspondenceClosure {X Y : Type*} [TopologicalSpace Y]
    (S : Set Y) (T : X → Set Y) (x : X) : Set Y :=
  closure (T x) ∩ S

lemma correspondenceClosure_def {X Y : Type*} [TopologicalSpace Y]
    (S : Set Y) (T : X → Set Y) :
    correspondenceClosure S T = fun x ↦ closure (T x) ∩ S := by rfl

@[simp]
lemma correspondenceClosure_apply {X Y : Type*} [TopologicalSpace Y]
    (S : Set Y) (T : X → Set Y) (x : X) :
    correspondenceClosure S T x = closure (T x) ∩ S := by rfl

lemma mem_correspondenceClosure_iff {X Y : Type*} [TopologicalSpace Y]
    {S : Set Y} {T : X → Set Y} {x : X} {y : Y} :
    y ∈ correspondenceClosure S T x ↔ y ∈ closure (T x) ∧ y ∈ S := by rfl

/-- The pointwise intersection correspondence $(T \cap F)(x) = T(x) \cap F(x)$
(`main.tex:133-136`). -/
def correspondenceInter {X Y : Type*} (T F : X → Set Y) (x : X) : Set Y :=
  T x ∩ F x

lemma correspondenceInter_def {X Y : Type*} (T F : X → Set Y) :
    correspondenceInter T F = fun x ↦ T x ∩ F x := by rfl

@[simp]
lemma correspondenceInter_apply {X Y : Type*} (T F : X → Set Y) (x : X) :
    correspondenceInter T F x = T x ∩ F x := by rfl

lemma mem_correspondenceInter_iff {X Y : Type*} {T F : X → Set Y} {x : X} {y : Y} :
    y ∈ correspondenceInter T F x ↔ y ∈ T x ∧ y ∈ F x := by rfl

/-- The graph of a correspondence $T : X \to 2^Y$ restricted to $A \times B$,
$\mathrm{Gr}(T) = \{(x, y) \in A \times B \mid y \in T(x)\}$ (`main.tex:138-139`). -/
def correspondenceSubGraph {X Y : Type*} (A : Set X) (B : Set Y) (T : X → Set Y) :
    Set (X × Y) :=
  {p : X × Y | p.1 ∈ A ∧ p.2 ∈ B ∧ p.2 ∈ T p.1}

lemma correspondenceSubGraph_def {X Y : Type*} (A : Set X) (B : Set Y) (T : X → Set Y) :
    correspondenceSubGraph A B T = {p : X × Y | p.1 ∈ A ∧ p.2 ∈ B ∧ p.2 ∈ T p.1} := by rfl

@[simp]
lemma mem_correspondenceSubGraph_iff {X Y : Type*} {A : Set X} {B : Set Y}
    {T : X → Set Y} {p : X × Y} :
    p ∈ correspondenceSubGraph A B T ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ p.2 ∈ T p.1 := by rfl

/-- The graph adherence correspondence
$\overline{T}(x) = \{y \in B : (x, y) \in \mathrm{cl}_{A \times B} \mathrm{Gr}(T)\}$
(`main.tex:141-143`). -/
def graphAdherence {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (T : X → Set Y) (x : X) : Set Y :=
  {y ∈ B | (x, y) ∈ closure (correspondenceSubGraph A B T)}

lemma graphAdherence_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (T : X → Set Y) :
    graphAdherence A B T =
      fun x ↦ {y ∈ B | (x, y) ∈ closure (correspondenceSubGraph A B T)} := by rfl

@[simp]
lemma mem_graphAdherence_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {T : X → Set Y} {x : X} {y : Y} :
    y ∈ graphAdherence A B T x ↔
      y ∈ B ∧ (x, y) ∈ closure (correspondenceSubGraph A B T) := by rfl

/-- For every $x \in A$ with $T(x) \subseteq B$, the relative closure of $T(x)$ in $B$ is
contained in the graph adherence $\overline{T}(x)$ (`main.tex:145`). -/
theorem correspondenceClosure_subset_graphAdherence {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y} {T : X → Set Y}
    (hTB : ∀ x ∈ A, T x ⊆ B) {x : X} (hx : x ∈ A) :
    correspondenceClosure B T x ⊆ graphAdherence A B T x := by
  rintro y ⟨hy_cl, hyB⟩
  rw [mem_graphAdherence_iff]
  refine ⟨hyB, ?_⟩
  rw [mem_closure_iff] at hy_cl ⊢
  intro W hWo hxyW
  rw [isOpen_prod_iff] at hWo
  rcases hWo x y hxyW with ⟨U, V, hUo, hVo, hxU, hyV, hUVW⟩
  rcases hy_cl V hVo hyV with ⟨z, hzV, hzT⟩
  exact ⟨(x, z), hUVW ⟨hxU, hzV⟩, hx, hTB x hx hzT, hzT⟩

/-- The $V$-thickened correspondence $T_V(x) = (T(x) + V) \cap Y$ (`main.tex:334-336`). -/
def thickenedCorrespondence {X F : Type*} [Add F]
    (Y : Set F) (T : X → Set F) (V : Set F) (x : X) : Set F :=
  (T x + V) ∩ Y

lemma thickenedCorrespondence_def {X F : Type*} [Add F]
    (Y : Set F) (T : X → Set F) (V : Set F) :
    thickenedCorrespondence Y T V = fun x ↦ (T x + V) ∩ Y := by rfl

@[simp]
lemma thickenedCorrespondence_apply {X F : Type*} [Add F]
    (Y : Set F) (T : X → Set F) (V : Set F) (x : X) :
    thickenedCorrespondence Y T V x = (T x + V) ∩ Y := by rfl

lemma mem_thickenedCorrespondence_iff {X F : Type*} [Add F]
    {Y : Set F} {T : X → Set F} {V : Set F} {x : X} {y : F} :
    y ∈ thickenedCorrespondence Y T V x ↔ y ∈ T x + V ∧ y ∈ Y := by rfl

/-- Definition 1 (`main.tex:148-154`): A correspondence $T : X \to 2^Y$ is upper semicontinuous
on $A \subseteq X$ if for each $x \in A$ and each open set $V$ in $Y$ with $T(x) \subseteq V$,
there exists an open neighborhood $U$ of $x$ such that $T(y) \subseteq V$ for each
$y \in A \cap U$. -/
def IsUpperSemicontinuousOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (T : X → Set Y) : Prop :=
  ∀ x ∈ A, ∀ V : Set Y, IsOpen V → T x ⊆ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ A, y ∈ U → T y ⊆ V

lemma isUpperSemicontinuousOn_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (T : X → Set Y) :
    IsUpperSemicontinuousOn A T =
      (∀ x ∈ A, ∀ V : Set Y, IsOpen V → T x ⊆ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ A, y ∈ U → T y ⊆ V) := by rfl

@[simp]
lemma isUpperSemicontinuousOn_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {T : X → Set Y} :
    IsUpperSemicontinuousOn A T ↔
      ∀ x ∈ A, ∀ V : Set Y, IsOpen V → T x ⊆ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ A, y ∈ U → T y ⊆ V := by rfl

/-- Equivalence between `IsUpperSemicontinuousOn` (Definition 1, `main.tex:148-154`) and
Mathlib's `UpperHemicontinuousOn`. -/
theorem isUpperSemicontinuousOn_iff_upperHemicontinuousOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {T : X → Set Y} :
    IsUpperSemicontinuousOn A T ↔ UpperHemicontinuousOn T A :=
  upperHemicontinuousOn_iff_exists_open.symm

/-! ## Section 2: Biconvex Sets, Combinations, and Biconvex Hull (`main.tex:156-201`) -/

/-- The vertical section $B_x = \{y \in E_2 : (x, y) \in B\}$ of $B \subseteq E_1 \times E_2$ at
$x \in E_1$ (`main.tex:161`). -/
def fstSection {E₁ E₂ : Type*} (B : Set (E₁ × E₂)) (x : E₁) : Set E₂ :=
  Prod.mk x ⁻¹' B

lemma fstSection_def {E₁ E₂ : Type*} (B : Set (E₁ × E₂)) (x : E₁) :
    fstSection B x = Prod.mk x ⁻¹' B := by rfl

@[simp]
lemma mem_fstSection_iff {E₁ E₂ : Type*} {B : Set (E₁ × E₂)} {x : E₁} {y : E₂} :
    y ∈ fstSection B x ↔ (x, y) ∈ B := by rfl

/-- The horizontal section $B_y = \{x \in E_1 : (x, y) \in B\}$ of $B \subseteq E_1 \times E_2$ at
$y \in E_2$ (`main.tex:162`). -/
def sndSection {E₁ E₂ : Type*} (B : Set (E₁ × E₂)) (y : E₂) : Set E₁ :=
  (fun x ↦ (x, y)) ⁻¹' B

lemma sndSection_def {E₁ E₂ : Type*} (B : Set (E₁ × E₂)) (y : E₂) :
    sndSection B y = (fun x ↦ (x, y)) ⁻¹' B := by rfl

@[simp]
lemma mem_sndSection_iff {E₁ E₂ : Type*} {B : Set (E₁ × E₂)} {x : E₁} {y : E₂} :
    x ∈ sndSection B y ↔ (x, y) ∈ B := by rfl

/-- Definition 2 (`main.tex:159-164`, Aumann and Hart [2]): A set $B \subseteq E_1 \times E_2$ is
biconvex if every section $B_x = \{y \in E_2 : (x, y) \in B\}$ is convex and every section
$B_y = \{x \in E_1 : (x, y) \in B\}$ is convex. -/
def IsBiconvexSet {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (B : Set (E₁ × E₂)) : Prop :=
  (∀ x : E₁, Convex ℝ (fstSection B x)) ∧ (∀ y : E₂, Convex ℝ (sndSection B y))

lemma isBiconvexSet_def {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (B : Set (E₁ × E₂)) :
    IsBiconvexSet B =
      ((∀ x : E₁, Convex ℝ (fstSection B x)) ∧ (∀ y : E₂, Convex ℝ (sndSection B y))) := by rfl

@[simp]
lemma isBiconvexSet_iff {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {B : Set (E₁ × E₂)} :
    IsBiconvexSet B ↔
      (∀ x : E₁, Convex ℝ (fstSection B x)) ∧ (∀ y : E₂, Convex ℝ (sndSection B y)) := by rfl

/-- Definition 3 (`main.tex:166-172`, Aumann and Hart [2]): Given points
$p_1, \dots, p_n \in E_1 \times E_2$ and weights $\lambda \in \Delta_{n-1}$, the convex
combination $q = \sum_{i=1}^n \lambda_i p_i$ is a biconvex combination if all $p_i$ share the
first coordinate of $q$ or all $p_i$ share the second coordinate of $q$. -/
def IsBiconvexCombination {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {n : ℕ} (p : Fin n → E₁ × E₂) (w : Fin n → ℝ)
    (q : E₁ × E₂) : Prop :=
  w ∈ kkmSimplex (Fin n) ∧ q = ∑ i, w i • p i ∧
    ((∀ i, (p i).1 = q.1) ∨ (∀ i, (p i).2 = q.2))

lemma isBiconvexCombination_def {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {n : ℕ} (p : Fin n → E₁ × E₂) (w : Fin n → ℝ)
    (q : E₁ × E₂) :
    IsBiconvexCombination p w q =
      (w ∈ kkmSimplex (Fin n) ∧ q = ∑ i, w i • p i ∧
        ((∀ i, (p i).1 = q.1) ∨ (∀ i, (p i).2 = q.2))) := by rfl

@[simp]
lemma isBiconvexCombination_iff {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {n : ℕ} {p : Fin n → E₁ × E₂} {w : Fin n → ℝ}
    {q : E₁ × E₂} :
    IsBiconvexCombination p w q ↔
      w ∈ kkmSimplex (Fin n) ∧ q = ∑ i, w i • p i ∧
        ((∀ i, (p i).1 = q.1) ∨ (∀ i, (p i).2 = q.2)) := by rfl

/-- Theorem 1 (`main.tex:174-177`, Aumann and Hart [2]): A set $B \subseteq E_1 \times E_2$ is
biconvex if and only if $B$ contains all biconvex combinations of its elements. -/
theorem isBiconvexSet_iff_biconvexCombination_mem {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {B : Set (E₁ × E₂)} :
    IsBiconvexSet B ↔
      ∀ {n : ℕ} (p : Fin n → E₁ × E₂) (w : Fin n → ℝ) (q : E₁ × E₂),
        (∀ i, p i ∈ B) → IsBiconvexCombination p w q → q ∈ B := by
  constructor
  · rintro ⟨hfst, hsnd⟩ n p w ⟨x, y⟩ hp ⟨⟨hw_nonneg, hw_sum⟩, hq_eq, hslice⟩
    rcases hslice with hfst_eq | hsnd_eq
    · have hy_eq : y = ∑ i : Fin n, w i • (p i).2 := by
        have h := congrArg Prod.snd hq_eq
        simpa [Prod.snd_sum] using h
      have hmem : ∑ i : Fin n, w i • (p i).2 ∈ fstSection B x :=
        (hfst x).sum_mem (fun i _ ↦ hw_nonneg i) hw_sum fun i _ ↦ by
          rw [mem_fstSection_iff]
          have hpi : (x, (p i).2) = p i := by ext <;> [exact (hfst_eq i).symm; rfl]
          rw [hpi]
          exact hp i
      rwa [← hy_eq, mem_fstSection_iff] at hmem
    · have hx_eq : x = ∑ i : Fin n, w i • (p i).1 := by
        have h := congrArg Prod.fst hq_eq
        simpa [Prod.fst_sum] using h
      have hmem : ∑ i : Fin n, w i • (p i).1 ∈ sndSection B y :=
        (hsnd y).sum_mem (fun i _ ↦ hw_nonneg i) hw_sum fun i _ ↦ by
          rw [mem_sndSection_iff]
          have hpi : ((p i).1, y) = p i := by ext <;> [rfl; exact (hsnd_eq i).symm]
          rw [hpi]
          exact hp i
      rwa [← hx_eq, mem_sndSection_iff] at hmem
  · intro h
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      let p : Fin 2 → E₁ × E₂ := ![((x, y₁)), ((x, y₂))]
      let w : Fin 2 → ℝ := ![a, b]
      have hp : ∀ i : Fin 2, p i ∈ B := by
        intro i
        fin_cases i
        · exact hy₁
        · exact hy₂
      have hw : w ∈ kkmSimplex (Fin 2) := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> assumption
        · simpa [w, Fin.sum_univ_two] using hab
      have hq : (x, a • y₁ + b • y₂) = ∑ i : Fin 2, w i • p i := by
        ext <;> simp [p, w, Fin.sum_univ_two, ← add_smul, hab]
      exact h p w (x, a • y₁ + b • y₂) hp ⟨hw, hq, Or.inl fun i ↦ by fin_cases i <;> rfl⟩
    · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      let p : Fin 2 → E₁ × E₂ := ![((x₁, y)), ((x₂, y))]
      let w : Fin 2 → ℝ := ![a, b]
      have hp : ∀ i : Fin 2, p i ∈ B := by
        intro i
        fin_cases i
        · exact hx₁
        · exact hx₂
      have hw : w ∈ kkmSimplex (Fin 2) := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> assumption
        · simpa [w, Fin.sum_univ_two] using hab
      have hq : (a • x₁ + b • x₂, y) = ∑ i : Fin 2, w i • p i := by
        ext <;> simp [p, w, Fin.sum_univ_two, ← add_smul, hab]
      exact h p w (a • x₁ + b • x₂, y) hp ⟨hw, hq, Or.inr fun i ↦ by fin_cases i <;> rfl⟩

/-- Definition 4 (`main.tex:179-185`, Aumann and Hart [2]): The biconvex hull
$\mathrm{biconv}(A)$ of $A \subseteq E_1 \times E_2$ is the intersection of all biconvex
sets containing $A$. -/
def biconvexHull {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (A : Set (E₁ × E₂)) : Set (E₁ × E₂) :=
  ⋂₀ {B : Set (E₁ × E₂) | A ⊆ B ∧ IsBiconvexSet B}

lemma biconvexHull_def {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (A : Set (E₁ × E₂)) :
    biconvexHull A = ⋂₀ {B : Set (E₁ × E₂) | A ⊆ B ∧ IsBiconvexSet B} := by rfl

@[simp]
lemma mem_biconvexHull_iff {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {A : Set (E₁ × E₂)} {p : E₁ × E₂} :
    p ∈ biconvexHull A ↔ ∀ B : Set (E₁ × E₂), A ⊆ B → IsBiconvexSet B → p ∈ B := by
  simp [biconvexHull]

/-- Theorem 2, part 1 (`main.tex:187-191`, Aumann and Hart [2]): The biconvex hull of any set $A$
is a biconvex set. -/
theorem isBiconvexSet_biconvexHull {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (A : Set (E₁ × E₂)) :
    IsBiconvexSet (biconvexHull A) := by
  rw [isBiconvexSet_iff]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hsec : fstSection (biconvexHull A) x =
        ⋂ B ∈ {B : Set (E₁ × E₂) | A ⊆ B ∧ IsBiconvexSet B}, fstSection B x := by
      ext y
      simp [biconvexHull]
    rw [hsec]
    exact convex_iInter₂ fun B hB ↦ hB.2.1 x
  · have hsec : sndSection (biconvexHull A) y =
        ⋂ B ∈ {B : Set (E₁ × E₂) | A ⊆ B ∧ IsBiconvexSet B}, sndSection B y := by
      ext x
      simp [biconvexHull]
    rw [hsec]
    exact convex_iInter₂ fun B hB ↦ hB.2.2 y

/-- Theorem 2, part 2 (`main.tex:187-191`, Aumann and Hart [2]): Every set $A$ is contained in its
biconvex hull. -/
theorem subset_biconvexHull {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (A : Set (E₁ × E₂)) :
    A ⊆ biconvexHull A :=
  fun _ hp ↦ mem_biconvexHull_iff.mpr fun _ hAB _ ↦ hAB hp

/-- Theorem 2, part 3 (`main.tex:187-191`, Aumann and Hart [2]): The biconvex hull
$\mathrm{biconv}(A)$ is the smallest biconvex set containing $A$. -/
theorem biconvexHull_minimal {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {A B : Set (E₁ × E₂)}
    (hAB : A ⊆ B) (hB : IsBiconvexSet B) :
    biconvexHull A ⊆ B :=
  fun _ hp ↦ mem_biconvexHull_iff.mp hp B hAB hB

/-- A biconvex set equals its own biconvex hull. -/
theorem biconvexHull_eq_self {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {B : Set (E₁ × E₂)} (hB : IsBiconvexSet B) :
    biconvexHull B = B :=
  Subset.antisymm (biconvexHull_minimal Subset.rfl hB) (subset_biconvexHull B)

/-- Every convex subset of $E_1 \times E_2$ is biconvex. -/
theorem Convex.isBiconvexSet {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {C : Set (E₁ × E₂)} (hC : Convex ℝ C) :
    IsBiconvexSet C := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hmem := hC hy₁ hy₂ ha hb hab
    have hfst : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    simpa [Prod.smul_mk, Prod.mk_add_mk, hfst] using hmem
  · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have hmem := hC hx₁ hx₂ ha hb hab
    have hsnd : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
    simpa [Prod.smul_mk, Prod.mk_add_mk, hsnd] using hmem

/-- Lemma 1 (`main.tex:193-196`, Gorski, Pfeuffer and Klamroth [10]): For any set
$A \subseteq E_1 \times E_2$, $\mathrm{biconv}(A) \subseteq \mathrm{conv}(A)$. -/
theorem biconvexHull_subset_convexHull {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (A : Set (E₁ × E₂)) :
    biconvexHull A ⊆ convexHull ℝ A :=
  biconvexHull_minimal (subset_convexHull ℝ A) (Convex.isBiconvexSet (convex_convexHull ℝ A))

/-! ## Section 3: Nonconvex-Valued Correspondence Classes (`main.tex:213-501`) -/

/-- A family of continuous reparametrization functions $g_1, \dots, g_n : \mathbb{R} \to \mathbb{R}$
satisfying $g_i(0) = 0$ and $g_i(1) = 1$ whose coordinatewise action maps $\Delta_{n-1}$
bijectively onto $\Delta_{n-1}$ (`main.tex:219-222`). -/
structure IsSimplexReparametrization {n : ℕ} (g : Fin n → ℝ → ℝ) : Prop where
  /-- Each component $g_i$ is continuous. -/
  continuous_comp : ∀ i : Fin n, Continuous (g i)
  /-- Each component fixes $0$: $g_i(0) = 0$. -/
  map_zero : ∀ i : Fin n, g i 0 = 0
  /-- Each component fixes $1$: $g_i(1) = 1$. -/
  map_one : ∀ i : Fin n, g i 1 = 1
  /-- Coordinatewise evaluation maps $\Delta_{n-1}$ into $\Delta_{n-1}$. -/
  mapsTo_stdSimplex : MapsTo (fun w i ↦ g i (w i)) (kkmSimplex (Fin n)) (kkmSimplex (Fin n))
  /-- Coordinatewise evaluation is a bijection on $\Delta_{n-1}$. -/
  bijOn_stdSimplex : BijOn (fun w i ↦ g i (w i)) (kkmSimplex (Fin n)) (kkmSimplex (Fin n))

/-- The identity reparametrization $g_i(t) = t$ satisfies `IsSimplexReparametrization`. -/
theorem isSimplexReparametrization_id (n : ℕ) :
    IsSimplexReparametrization (fun (_ : Fin n) (t : ℝ) ↦ t) :=
  ⟨fun _ ↦ continuous_id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ hw ↦ hw, bijOn_id _⟩

/-- Definition 5 (`main.tex:213-226`): A correspondence $T : E \to 2^F$ is weakly naturally
quasiconvex (WNQ) on $X \subseteq E$ into $Y \subseteq F$ if for each $n \ge 1$ and each finite
tuple $x_1, \dots, x_n \in X$, there exist $y_i \in T(x_i) \cap Y$ and a simplex
reparametrization $g = (g_1, \dots, g_n)$ such that for every
$\lambda \in \Delta_{n-1}$, $\sum_{i=1}^n g_i(\lambda_i) y_i \in T(\sum_{i=1}^n \lambda_i x_i)$. -/
def IsWeaklyNaturallyQuasiconvexOn {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (X : Set E) (Y : Set F) (T : E → Set F) : Prop :=
  ∀ ⦃n : ℕ⦄ (x : Fin (n + 1) → E), (∀ i, x i ∈ X) →
    ∃ (y : Fin (n + 1) → F) (g : Fin (n + 1) → ℝ → ℝ),
      (∀ i, y i ∈ T (x i) ∧ y i ∈ Y) ∧
      IsSimplexReparametrization g ∧
      ∀ w ∈ kkmSimplex (Fin (n + 1)),
        ∑ i, g i (w i) • y i ∈ T (∑ i, w i • x i)

lemma isWeaklyNaturallyQuasiconvexOn_def {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (X : Set E) (Y : Set F) (T : E → Set F) :
    IsWeaklyNaturallyQuasiconvexOn X Y T =
      (∀ ⦃n : ℕ⦄ (x : Fin (n + 1) → E), (∀ i, x i ∈ X) →
        ∃ (y : Fin (n + 1) → F) (g : Fin (n + 1) → ℝ → ℝ),
          (∀ i, y i ∈ T (x i) ∧ y i ∈ Y) ∧
          IsSimplexReparametrization g ∧
          ∀ w ∈ kkmSimplex (Fin (n + 1)),
            ∑ i, g i (w i) • y i ∈ T (∑ i, w i • x i)) := by rfl

@[simp]
lemma isWeaklyNaturallyQuasiconvexOn_iff {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {X : Set E} {Y : Set F} {T : E → Set F} :
    IsWeaklyNaturallyQuasiconvexOn X Y T ↔
      ∀ ⦃n : ℕ⦄ (x : Fin (n + 1) → E), (∀ i, x i ∈ X) →
        ∃ (y : Fin (n + 1) → F) (g : Fin (n + 1) → ℝ → ℝ),
          (∀ i, y i ∈ T (x i) ∧ y i ∈ Y) ∧
          IsSimplexReparametrization g ∧
          ∀ w ∈ kkmSimplex (Fin (n + 1)),
            ∑ i, g i (w i) • y i ∈ T (∑ i, w i • x i) := by rfl

/-- Definition 6 (`main.tex:392-413`, Ding and He Yiran [7]): A correspondence $T : E \to 2^F$
has a weakly convex graph (WCG) on $X \subseteq E$ into $Y \subseteq F$ if for each finite tuple
$x_1, \dots, x_n \in X$, there exist $y_i \in T(x_i) \cap Y$ such that for all
$\lambda \in \Delta_{n-1}$, $\sum_{i=1}^n \lambda_i y_i \in T(\sum_{i=1}^n \lambda_i x_i)$. -/
def HasWeaklyConvexGraphOn {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (X : Set E) (Y : Set F) (T : E → Set F) : Prop :=
  ∀ ⦃n : ℕ⦄ (x : Fin (n + 1) → E), (∀ i, x i ∈ X) →
    ∃ y : Fin (n + 1) → F,
      (∀ i, y i ∈ T (x i) ∧ y i ∈ Y) ∧
      ∀ w ∈ kkmSimplex (Fin (n + 1)),
        ∑ i, w i • y i ∈ T (∑ i, w i • x i)

lemma hasWeaklyConvexGraphOn_def {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (X : Set E) (Y : Set F) (T : E → Set F) :
    HasWeaklyConvexGraphOn X Y T =
      (∀ ⦃n : ℕ⦄ (x : Fin (n + 1) → E), (∀ i, x i ∈ X) →
        ∃ y : Fin (n + 1) → F,
          (∀ i, y i ∈ T (x i) ∧ y i ∈ Y) ∧
          ∀ w ∈ kkmSimplex (Fin (n + 1)),
            ∑ i, w i • y i ∈ T (∑ i, w i • x i)) := by rfl

@[simp]
lemma hasWeaklyConvexGraphOn_iff {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {X : Set E} {Y : Set F} {T : E → Set F} :
    HasWeaklyConvexGraphOn X Y T ↔
      ∀ ⦃n : ℕ⦄ (x : Fin (n + 1) → E), (∀ i, x i ∈ X) →
        ∃ y : Fin (n + 1) → F,
          (∀ i, y i ∈ T (x i) ∧ y i ∈ Y) ∧
          ∀ w ∈ kkmSimplex (Fin (n + 1)),
            ∑ i, w i • y i ∈ T (∑ i, w i • x i) := by rfl

/-- Every correspondence with a weakly convex graph (WCG) is weakly naturally quasiconvex (WNQ)
via the identity simplex reparametrization (`main.tex:392-413`). -/
theorem HasWeaklyConvexGraphOn.isWeaklyNaturallyQuasiconvexOn {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {X : Set E} {Y : Set F} {T : E → Set F} (hT : HasWeaklyConvexGraphOn X Y T) :
    IsWeaklyNaturallyQuasiconvexOn X Y T := by
  intro n x hx
  rcases hT x hx with ⟨y, hy, hcomb⟩
  exact ⟨y, fun _ t ↦ t, hy, isSimplexReparametrization_id (n + 1), hcomb⟩

/-- Equivalence of equations (1) and (2) in Definition 6 (`main.tex:401-413`):
$\mathrm{co}\{(x_1, y_1), \dots, (x_n, y_n)\} \subseteq \mathrm{Gr}(T)$ if and only if
$\sum_{i=1}^n \lambda_i y_i \in T(\sum_{i=1}^n \lambda_i x_i)$ for all
$\lambda \in \Delta_{n-1}$. -/
theorem convexHull_range_pair_subset_graph_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} {T : E → Set F} {n : ℕ}
    (hX : Convex ℝ X) (hY : Convex ℝ Y)
    {x : Fin (n + 1) → E} {y : Fin (n + 1) → F}
    (hx : ∀ i, x i ∈ X) (hy : ∀ i, y i ∈ Y) :
    convexHull ℝ (range fun i ↦ (x i, y i)) ⊆ correspondenceSubGraph X Y T ↔
      ∀ w ∈ kkmSimplex (Fin (n + 1)), ∑ i, w i • y i ∈ T (∑ i, w i • x i) := by
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · intro h w ⟨hw0, hw1⟩
    have hmem : (∑ i, w i • x i, ∑ i, w i • y i) ∈
        {z : E × F | ∃ (s : Finset (Fin (n + 1))) (w' : Fin (n + 1) → ℝ),
          (∀ i ∈ s, 0 ≤ w' i) ∧ ∑ i ∈ s, w' i = 1 ∧
            s.affineCombination ℝ (fun i ↦ (x i, y i)) w' = z} := by
      refine ⟨Finset.univ, w, fun i _ ↦ hw0 i, hw1, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    exact (h hmem).2.2
  · rintro h _ ⟨s, w, hw0, hw1, rfl⟩
    let w' : Fin (n + 1) → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'_nonneg : ∀ i, 0 ≤ w' i := by
      intro i
      dsimp [w']
      split_ifs with hi
      · exact hw0 i hi
      · exact le_rfl
    have hw'_sum : ∑ i, w' i = 1 := by
      simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hw1
    have hw'_mem : w' ∈ kkmSimplex (Fin (n + 1)) := ⟨hw'_nonneg, hw'_sum⟩
    have haff : s.affineCombination ℝ (fun i ↦ (x i, y i)) w =
        (∑ i, w' i • x i, ∑ i, w' i • y i) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      ext
      · simp [w', Finset.sum_ite_mem, Prod.fst_sum]
      · simp [w', Finset.sum_ite_mem, Prod.snd_sum]
    rw [haff, mem_correspondenceSubGraph_iff]
    refine ⟨?_, ?_, h w' hw'_mem⟩
    · exact hX.sum_mem (fun i _ ↦ hw'_nonneg i) hw'_sum fun i _ ↦ hx i
    · exact hY.sum_mem (fun i _ ↦ hw'_nonneg i) hw'_sum fun i _ ↦ hy i

/-- Remark (`main.tex:415-416`): If $\mathrm{Gr}(T)$ is convex and $T(x) \cap Y \ne \emptyset$
for all $x \in X$, then $T$ has a weakly convex graph on $X$. -/
theorem hasWeaklyConvexGraphOn_of_convex_graph {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} {T : E → Set F}
    (hne : ∀ x ∈ X, (T x ∩ Y).Nonempty)
    (hconv : Convex ℝ (correspondenceSubGraph X Y T)) :
    HasWeaklyConvexGraphOn X Y T := by
  intro n x hx
  choose y hyT hyY using fun i ↦ hne (x i) (hx i)
  refine ⟨y, fun i ↦ ⟨hyT i, hyY i⟩, fun w ⟨hw0, hw1⟩ ↦ ?_⟩
  have hmem : ∑ i : Fin (n + 1), w i • (x i, y i) ∈ correspondenceSubGraph X Y T :=
    hconv.sum_mem (fun i _ ↦ hw0 i) hw1 fun i _ ↦
      mem_correspondenceSubGraph_iff.mpr ⟨hx i, hyY i, hyT i⟩
  have hpair : (∑ i : Fin (n + 1), w i • (x i, y i)) =
      (∑ i, w i • x i, ∑ i, w i • y i) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hpair, mem_correspondenceSubGraph_iff] at hmem
  exact hmem.2.2

/-- Remark (`main.tex:415-416`): If $\bigcap_{x \in X} (T(x) \cap Y) \ne \emptyset$, then $T$ has a
weakly convex graph on $X$. -/
theorem hasWeaklyConvexGraphOn_of_nonempty_biInter {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {X : Set E} {Y : Set F} {T : E → Set F}
    (hX : Convex ℝ X) (hinter : (⋂ x ∈ X, (T x ∩ Y)).Nonempty) :
    HasWeaklyConvexGraphOn X Y T := by
  rcases hinter with ⟨y₀, hy₀⟩
  intro n x hx
  refine ⟨fun _ ↦ y₀, fun i ↦ mem_iInter₂.mp hy₀ (x i) (hx i), fun w ⟨hw0, hw1⟩ ↦ ?_⟩
  have hsum_y : (∑ i : Fin (n + 1), w i • y₀) = y₀ := by
    rw [← Finset.sum_smul, hw1, one_smul]
  rw [hsum_y]
  have hx_comb : ∑ i : Fin (n + 1), w i • x i ∈ X :=
    hX.sum_mem (fun i _ ↦ hw0 i) hw1 fun i _ ↦ hx i
  exact (mem_iInter₂.mp hy₀ _ hx_comb).1

/-- Remark 4 (`main.tex:418-421`): If $T : X \to 2^Y$ has a weakly convex graph on $X$ and
$X_0 \subseteq X$, then the restriction of $T$ to $X_0$ also has a weakly convex graph. -/
theorem HasWeaklyConvexGraphOn.mono_dom {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {X₀ X : Set E} {Y : Set F} {T : E → Set F}
    (hT : HasWeaklyConvexGraphOn X Y T) (hsub : X₀ ⊆ X) :
    HasWeaklyConvexGraphOn X₀ Y T :=
  fun _ x hx ↦ hT x fun i ↦ hsub (hx i)

/-- Definition 7 (`main.tex:425-432`): A correspondence $T : E \to 2^F$ has a $*$-weakly convex
graph on $X \subseteq E$ into $Y \subseteq F$ if for each neighborhood $V$ of $0$ in $F$, the
thickened correspondence $T_V(x) = (T(x) + V) \cap Y$ has a weakly convex graph on $X$. -/
def HasStarWeaklyConvexGraphOn {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (X : Set E) (Y : Set F) (T : E → Set F) : Prop :=
  ∀ V ∈ 𝓝 (0 : F), HasWeaklyConvexGraphOn X Y (thickenedCorrespondence Y T V)

lemma hasStarWeaklyConvexGraphOn_def {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (X : Set E) (Y : Set F) (T : E → Set F) :
    HasStarWeaklyConvexGraphOn X Y T =
      (∀ V ∈ 𝓝 (0 : F), HasWeaklyConvexGraphOn X Y (thickenedCorrespondence Y T V)) := by rfl

@[simp]
lemma hasStarWeaklyConvexGraphOn_iff {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {X : Set E} {Y : Set F} {T : E → Set F} :
    HasStarWeaklyConvexGraphOn X Y T ↔
      ∀ V ∈ 𝓝 (0 : F), HasWeaklyConvexGraphOn X Y (thickenedCorrespondence Y T V) := by rfl

/-- Definition 8 (`main.tex:462-469`): A correspondence $T : E \to 2^F$ is $*$-weakly naturally
quasiconvex on $X \subseteq E$ into $Y \subseteq F$ if for each neighborhood $V$ of $0$ in $F$,
the thickened correspondence $T_V(x) = (T(x) + V) \cap Y$ is weakly naturally quasiconvex on
$X$. -/
def IsStarWeaklyNaturallyQuasiconvexOn {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (X : Set E) (Y : Set F) (T : E → Set F) : Prop :=
  ∀ V ∈ 𝓝 (0 : F), IsWeaklyNaturallyQuasiconvexOn X Y (thickenedCorrespondence Y T V)

lemma isStarWeaklyNaturallyQuasiconvexOn_def {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (X : Set E) (Y : Set F) (T : E → Set F) :
    IsStarWeaklyNaturallyQuasiconvexOn X Y T =
      (∀ V ∈ 𝓝 (0 : F), IsWeaklyNaturallyQuasiconvexOn X Y (thickenedCorrespondence Y T V)) := by
  rfl

@[simp]
lemma isStarWeaklyNaturallyQuasiconvexOn_iff {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {X : Set E} {Y : Set F} {T : E → Set F} :
    IsStarWeaklyNaturallyQuasiconvexOn X Y T ↔
      ∀ V ∈ 𝓝 (0 : F), IsWeaklyNaturallyQuasiconvexOn X Y (thickenedCorrespondence Y T V) := by
  rfl

/-- Every correspondence with a $*$-weakly convex graph is $*$-weakly naturally quasiconvex. -/
theorem HasStarWeaklyConvexGraphOn.isStarWeaklyNaturallyQuasiconvexOn {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {X : Set E} {Y : Set F} {T : E → Set F} (hT : HasStarWeaklyConvexGraphOn X Y T) :
    IsStarWeaklyNaturallyQuasiconvexOn X Y T :=
  fun V hV ↦ (hT V hV).isWeaklyNaturallyQuasiconvexOn

/-- Definition 9 (`main.tex:490-501`): Let $B \subseteq E_1 \times E_2$ be a biconvex set and
$Z \subseteq F$ be a convex subset. A correspondence $T : E_1 \times E_2 \to 2^F$ is weakly
biconvex on $B$ into $Z$ if for each finite tuple $p_1, \dots, p_n \in B$, there exist
$z_i \in T(p_i) \cap Z$ such that for every biconvex combination $q = \sum_{i=1}^n \lambda_i p_i$
in $B$, we have $\sum_{i=1}^n \lambda_i z_i \in T(q)$. -/
def IsWeaklyBiconvexOn {E₁ E₂ F : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] [AddCommMonoid F] [Module ℝ F]
    (B : Set (E₁ × E₂)) (Z : Set F) (T : E₁ × E₂ → Set F) : Prop :=
  ∀ ⦃n : ℕ⦄ (p : Fin (n + 1) → E₁ × E₂), (∀ i, p i ∈ B) →
    ∃ z : Fin (n + 1) → F,
      (∀ i, z i ∈ T (p i) ∧ z i ∈ Z) ∧
      ∀ (w : Fin (n + 1) → ℝ) (q : E₁ × E₂),
        IsBiconvexCombination p w q → q ∈ B → ∑ i, w i • z i ∈ T q

lemma isWeaklyBiconvexOn_def {E₁ E₂ F : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] [AddCommMonoid F] [Module ℝ F]
    (B : Set (E₁ × E₂)) (Z : Set F) (T : E₁ × E₂ → Set F) :
    IsWeaklyBiconvexOn B Z T =
      (∀ ⦃n : ℕ⦄ (p : Fin (n + 1) → E₁ × E₂), (∀ i, p i ∈ B) →
        ∃ z : Fin (n + 1) → F,
          (∀ i, z i ∈ T (p i) ∧ z i ∈ Z) ∧
          ∀ (w : Fin (n + 1) → ℝ) (q : E₁ × E₂),
            IsBiconvexCombination p w q → q ∈ B → ∑ i, w i • z i ∈ T q) := by rfl

@[simp]
lemma isWeaklyBiconvexOn_iff {E₁ E₂ F : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] [AddCommMonoid F] [Module ℝ F]
    {B : Set (E₁ × E₂)} {Z : Set F} {T : E₁ × E₂ → Set F} :
    IsWeaklyBiconvexOn B Z T ↔
      ∀ ⦃n : ℕ⦄ (p : Fin (n + 1) → E₁ × E₂), (∀ i, p i ∈ B) →
        ∃ z : Fin (n + 1) → F,
          (∀ i, z i ∈ T (p i) ∧ z i ∈ Z) ∧
          ∀ (w : Fin (n + 1) → ℝ) (q : E₁ × E₂),
            IsBiconvexCombination p w q → q ∈ B → ∑ i, w i • z i ∈ T q := by rfl

/-! ## Section 4: Generalized Quasi-Games and Equilibria (`main.tex:671-689`) -/

/-- Definition 10 (`main.tex:671-679`): A generalized quasi-game
$\Gamma = (X_i, A_i, B_i, P_i)_{i \in I}$ with agent set $I$, strategy sets $X_i \subseteq E_i$,
constraint correspondences $A_i, B_i : X \times X \to 2^{E_i}$, and preference correspondences
$P_i : X \times X \to 2^{E_i}$. -/
@[ext]
structure GeneralizedQuasiGame (I : Type*) (E : I → Type*) where
  /-- The strategy set $X_i \subseteq E_i$ of agent $i \in I$. -/
  X : ∀ i : I, Set (E i)
  /-- The first constraint correspondence $A_i : (\prod_j E_j)^2 \to 2^{E_i}$. -/
  A : ∀ i : I, ((∀ j, E j) × (∀ j, E j)) → Set (E i)
  /-- The second constraint correspondence $B_i : (\prod_j E_j)^2 \to 2^{E_i}$. -/
  B : ∀ i : I, ((∀ j, E j) × (∀ j, E j)) → Set (E i)
  /-- The preference correspondence $P_i : (\prod_j E_j)^2 \to 2^{E_i}$. -/
  P : ∀ i : I, ((∀ j, E j) × (∀ j, E j)) → Set (E i)

/-- An $n$-person quasi-game (`main.tex:681-682`) is a `GeneralizedQuasiGame` indexed by
`Fin n`. -/
abbrev NPersonQuasiGame (n : ℕ) (E : Fin n → Type*) :=
  GeneralizedQuasiGame (Fin n) E

/-- The joint strategy profile set $X = \prod_{i \in I} X_i$ of a `GeneralizedQuasiGame`
(`main.tex:674`). -/
def GeneralizedQuasiGame.strategyProfiles {I : Type*} {E : I → Type*}
    (Γ : GeneralizedQuasiGame I E) : Set (∀ i, E i) :=
  univ.pi Γ.X

lemma GeneralizedQuasiGame.strategyProfiles_def {I : Type*} {E : I → Type*}
    (Γ : GeneralizedQuasiGame I E) :
    Γ.strategyProfiles = univ.pi Γ.X := by rfl

@[simp]
lemma GeneralizedQuasiGame.mem_strategyProfiles_iff {I : Type*} {E : I → Type*}
    {Γ : GeneralizedQuasiGame I E} {x : ∀ i, E i} :
    x ∈ Γ.strategyProfiles ↔ ∀ i, x i ∈ Γ.X i := by
  simp [GeneralizedQuasiGame.strategyProfiles]

/-- The paired state space $Z = X \times X$ of a `GeneralizedQuasiGame` (`main.tex:713`). -/
def GeneralizedQuasiGame.stateSpace {I : Type*} {E : I → Type*}
    (Γ : GeneralizedQuasiGame I E) : Set ((∀ i, E i) × (∀ i, E i)) :=
  Γ.strategyProfiles ×ˢ Γ.strategyProfiles

lemma GeneralizedQuasiGame.stateSpace_def {I : Type*} {E : I → Type*}
    (Γ : GeneralizedQuasiGame I E) :
    Γ.stateSpace = Γ.strategyProfiles ×ˢ Γ.strategyProfiles := by rfl

@[simp]
lemma GeneralizedQuasiGame.mem_stateSpace_iff {I : Type*} {E : I → Type*}
    {Γ : GeneralizedQuasiGame I E} {z : (∀ i, E i) × (∀ i, E i)} :
    z ∈ Γ.stateSpace ↔ (∀ i, z.1 i ∈ Γ.X i) ∧ (∀ i, z.2 i ∈ Γ.X i) := by
  simp [GeneralizedQuasiGame.stateSpace]

/-- The active improvement set $W_i = \{(x, y) \in Z \mid (A_i \cap P_i)(x, y) \ne \emptyset\}$
for agent $i \in I$ (`main.tex:726-728`). -/
def GeneralizedQuasiGame.activeSet {I : Type*} {E : I → Type*}
    (Γ : GeneralizedQuasiGame I E) (i : I) : Set ((∀ j, E j) × (∀ j, E j)) :=
  {z ∈ Γ.stateSpace | (Γ.A i z ∩ Γ.P i z).Nonempty}

lemma GeneralizedQuasiGame.activeSet_def {I : Type*} {E : I → Type*}
    (Γ : GeneralizedQuasiGame I E) (i : I) :
    Γ.activeSet i = {z ∈ Γ.stateSpace | (Γ.A i z ∩ Γ.P i z).Nonempty} := by rfl

@[simp]
lemma GeneralizedQuasiGame.mem_activeSet_iff {I : Type*} {E : I → Type*}
    {Γ : GeneralizedQuasiGame I E} {i : I} {z : (∀ j, E j) × (∀ j, E j)} :
    z ∈ Γ.activeSet i ↔ z ∈ Γ.stateSpace ∧ (Γ.A i z ∩ Γ.P i z).Nonempty := by rfl

/-- Definition 11 (`main.tex:684-689`): A pair $(x^*, y^*) \in X \times X$ is an equilibrium for
the generalized quasi-game $\Gamma$ if for each $i \in I$,
$y^*_i \in \mathrm{cl}\,B_i(x^*, y^*)$ and $A_i(x^*, y^*) \cap P_i(x^*, y^*) = \emptyset$. -/
def GeneralizedQuasiGame.IsEquilibrium {I : Type*} {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] (Γ : GeneralizedQuasiGame I E)
    (zStar : (∀ i, E i) × (∀ i, E i)) : Prop :=
  zStar ∈ Γ.stateSpace ∧
    ∀ i : I, zStar.2 i ∈ closure (Γ.B i zStar) ∧ Γ.A i zStar ∩ Γ.P i zStar = ∅

lemma GeneralizedQuasiGame.isEquilibrium_def {I : Type*} {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] (Γ : GeneralizedQuasiGame I E)
    (zStar : (∀ i, E i) × (∀ i, E i)) :
    Γ.IsEquilibrium zStar =
      (zStar ∈ Γ.stateSpace ∧
        ∀ i : I, zStar.2 i ∈ closure (Γ.B i zStar) ∧ Γ.A i zStar ∩ Γ.P i zStar = ∅) := by rfl

@[simp]
lemma GeneralizedQuasiGame.isEquilibrium_iff {I : Type*} {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] {Γ : GeneralizedQuasiGame I E}
    {zStar : (∀ i, E i) × (∀ i, E i)} :
    Γ.IsEquilibrium zStar ↔
      zStar ∈ Γ.stateSpace ∧
        ∀ i : I, zStar.2 i ∈ closure (Γ.B i zStar) ∧ Γ.A i zStar ∩ Γ.P i zStar = ∅ := by rfl

end Papers.arxiv_1304_0716
