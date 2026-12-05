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

public import PaperLib.Topology.FixedPoint.CyclicContraction
public import Papers.arxiv_1306_3498.MainResults

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cyclic Contractive Pair Consequences

This module formalizes Section 4.3 of Priya Shahi, Jatinderdeep Kaur, and S. S. Bhatia,
*Coincidence and Common Fixed Point Results for Generalized $\alpha$-$\psi$ Contractive Type
Mappings with Applications* (`arXiv:1306.3498v1`, `main.tex`,
lines 682–833) under standard Lean axioms. The `%`-commented draft corollaries at lines
837–896 of `main.tex` are excluded from the compiled source and omitted.

## Main declarations

- `IsKirkCyclicMap`, `IsKirkCyclicContraction`, `IsKirkCyclicMap.isCyclicRepresentation`,
  `IsKirkCyclicContraction.isCyclicPhiContraction`: two-set Kirk–Srinivasan–Veeramani cyclic
  mappings and cyclic contractions, together with their bridge to the multi-set cyclic
  definitions in `PaperLib.Topology.FixedPoint.CyclicContraction`.
- `isClosed_image_subtypeVal_iff`, `mem_inter_of_coincidencePt_cyclic`: closedness transfer
  between $Y = A_1 \cup A_2$ and $X$, and containment of every coincidence point of $(f, g)$ in
  $A_1 \cap A_2$.
- `exists_coincidencePt_cyclic_of_psi_pairM`,
  `existsUnique_commonFixedPt_cyclic_of_psi_pairM`: Corollary 4.17, deriving
  coincidence and unique common fixed points in $A_1 \cap A_2$ for cyclic generalized
  $\psi$-contractive pairs $(f, g)$ from Theorems 3.1 and 3.2.
- `exists_coincidencePt_cyclic_of_psi_dist`, `existsUnique_commonFixedPt_cyclic_of_psi_dist`,
  `exists_coincidencePt_cyclic_of_mul_pairM`, `existsUnique_commonFixedPt_cyclic_of_mul_pairM`,
  `exists_coincidencePt_cyclic_of_hardyRogers`,
  `existsUnique_commonFixedPt_cyclic_of_hardyRogers`,
  `exists_coincidencePt_cyclic_of_mul_dist`, `existsUnique_commonFixedPt_cyclic_of_mul_dist`,
  `exists_coincidencePt_cyclic_of_kannan`, `existsUnique_commonFixedPt_cyclic_of_kannan`,
  `exists_coincidencePt_cyclic_of_chatterjea`, `existsUnique_commonFixedPt_cyclic_of_chatterjea`:
  Corollaries 4.18, 4.19, 4.21 and repaired Corollaries 4.20, 4.22, 4.23.
- `existsUnique_fixedPt_cyclic_of_psi_dist`, `existsUnique_fixedPt_cyclic_of_mul_karapinarSametM`,
  `existsUnique_fixedPt_cyclic_of_hardyRogers`, `existsUnique_fixedPt_cyclic_of_mul_dist`,
  `existsUnique_fixedPt_cyclic_of_kannan`, `existsUnique_fixedPt_cyclic_of_chatterjea`,
  `IsKirkCyclicContraction.existsUnique_fixedPt`: the $g = \mathrm{id}_Y$ Remarks specializing
  Corollaries 4.18–4.23 to Karapinar–Samet Corollaries 3.19–3.24, together with the
  Kirk–Srinivasan–Veeramani cyclic contraction fixed-point theorem.
- `cyclicNegSwap`, `counterexample_cor420_unconstrained`, `counterexample_cor422_ge_half`,
  `cyclicShiftTwo`, `counterexample_cor423_ge_half`: Lean counterexamples on $\mathbb{R}$
  documenting the missing parameter constraints in Corollaries 4.20, 4.22, and 4.23.
- `cyclicWitnessF`, `cyclicWitnessG`, `not_continuous_cyclicWitnessF`,
  `not_commute_cyclicWitnessF_cyclicWitnessG`, `cyclicWitnessG_ne_id`,
  `existsUnique_commonFixedPt_cyclicWitness`, `commonFixedPt_cyclicWitness_iff`:
  non-continuous, globally non-commuting cyclic pair witness on $[-2, 2]$ with $g \neq \mathrm{id}$
  satisfying all hypotheses of Corollaries 4.17 and 4.21 with unique common fixed point $0$.

## Source correspondence

- Source file: `main.tex` (`arXiv:1306.3498v1`, lines 682–833)
- Introductory cyclic definitions (`main.tex` lines 683–684): `IsKirkCyclicMap`,
  `IsKirkCyclicContraction`, `IsKirkCyclicContraction.existsUnique_fixedPt`
- Corollary 4.17 (`\label{cyclic}`, `main.tex` lines 685–745):
  `mem_inter_of_coincidencePt_cyclic`, `exists_coincidencePt_cyclic_of_psi_pairM`,
  `existsUnique_commonFixedPt_cyclic_of_psi_pairM`
- Corollary 4.18 (`main.tex` lines 749–759): `exists_coincidencePt_cyclic_of_psi_dist`,
  `existsUnique_commonFixedPt_cyclic_of_psi_dist`
- Corollary 4.19 (`main.tex` lines 762–772): `exists_coincidencePt_cyclic_of_mul_pairM`,
  `existsUnique_commonFixedPt_cyclic_of_mul_pairM`
- Corollary 4.20 (`main.tex` lines 775–785, repaired):
  `exists_coincidencePt_cyclic_of_hardyRogers`, `existsUnique_commonFixedPt_cyclic_of_hardyRogers`,
  `counterexample_cor420_unconstrained`
- Corollary 4.21 (`main.tex` lines 787–797): `exists_coincidencePt_cyclic_of_mul_dist`,
  `existsUnique_commonFixedPt_cyclic_of_mul_dist`
- Corollary 4.22 (`main.tex` lines 800–810, repaired): `exists_coincidencePt_cyclic_of_kannan`,
  `existsUnique_commonFixedPt_cyclic_of_kannan`, `counterexample_cor422_ge_half`
- Corollary 4.23 (`main.tex` lines 812–822, repaired):
  `exists_coincidencePt_cyclic_of_chatterjea`, `existsUnique_commonFixedPt_cyclic_of_chatterjea`,
  `counterexample_cor423_ge_half`
- Remarks ($g = I_X$ / $I_Y$, `main.tex` lines 824–832):
  `existsUnique_fixedPt_cyclic_of_psi_dist`,
  `existsUnique_fixedPt_cyclic_of_mul_karapinarSametM`,
  `existsUnique_fixedPt_cyclic_of_hardyRogers`, `existsUnique_fixedPt_cyclic_of_mul_dist`,
  `existsUnique_fixedPt_cyclic_of_kannan`, `existsUnique_fixedPt_cyclic_of_chatterjea`

## Formalization Notes

In `arXiv:1306.3498v1`, three cyclic corollaries in Section 4.3 carry copy-pasted parameter
hypotheses on $\lambda \in (0, 1)$ under which the stated conclusions fail:

1. **Corollary 4.20 (`main.tex` lines 775–785)**: Condition (iv) states "there exists a constant
   $\lambda \in (0, 1)$ such that $d(fx, fy) \le A d(gx, gy) + B[d(gx, fx) + d(gy, fy)] +
   C[d(gx, fy) + d(gy, fx)]$", omitting the Hardy–Rogers constraints $A, B, C \ge 0$ with
   $A + 2B + 2C < 1$ (and leaving $A, B, C$ unconnected to $\lambda$). On $X = \mathbb{R}$ with
   $A_1 = \{-1\}$, $A_2 = \{1\}$, $g = \mathrm{id}_Y$, and $f(-1) = 1, f(1) = -1$ (with
   $A = 1, B = C = 0$, $\lambda = 1 / 2$), all stated hypotheses hold while $f$ and $g$ have no
   coincidence point (`counterexample_cor420_unconstrained`). The repaired theorems
   `exists_coincidencePt_cyclic_of_hardyRogers` and
   `existsUnique_commonFixedPt_cyclic_of_hardyRogers` assume $0 \le A, B, C$ and
   $A + 2B + 2C < 1$.
2. **Corollary 4.22 (`main.tex` lines 800–810)**: Condition (iv) assumes $\lambda \in (0, 1)$ for
   the cyclic Kannan inequality $d(fx, fy) \le \lambda [d(gx, fx) + d(gy, fy)]$ instead of
   $\lambda \in (0, 1 / 2)$. For every $\lambda \ge 1 / 2$ (in particular every
   $\lambda \in [1 / 2, 1)$), the same two-point swap on $A_1 = \{-1\}$, $A_2 = \{1\}$ in
   $\mathbb{R}$ satisfies all hypotheses with no coincidence or common fixed point
   (`counterexample_cor422_ge_half`). The repaired theorems assume $0 \le \lambda < 1 / 2$.
3. **Corollary 4.23 (`main.tex` lines 812–822)**: Condition (iv) assumes $\lambda \in (0, 1)$ for
   the cyclic Chatterjea inequality $d(fx, fy) \le \lambda [d(gx, fy) + d(gy, fx)]$ instead of
   $\lambda \in (0, 1 / 2)$. On $X = \mathbb{R}$ with $A_1 = [-1, \infty)$, $A_2 = [0, \infty)$,
   $g = \mathrm{id}_Y$, and $f(x) = x + 2$, all hypotheses hold for every $\lambda \ge 1 / 2$ (in
   particular every $\lambda \in [1 / 2, 1)$) with no coincidence or common fixed point
   (`counterexample_cor423_ge_half`). The repaired theorems assume $0 \le \lambda < 1 / 2$.
-/

@[expose] public section

namespace Papers.arxiv_1306_3498

section KirkCyclic

open Set Function

/-- A mapping $T : X \to X$ is a two-set *Kirk cyclic mapping* with respect to subsets
$A, B \subseteq X$ if $A$ and $B$ are nonempty, $T(A) \subseteq B$, and $T(B) \subseteq A$. -/
def IsKirkCyclicMap {X : Type*} (A B : Set X) (T : X → X) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ MapsTo T A B ∧ MapsTo T B A

lemma isKirkCyclicMap_def {X : Type*} (A B : Set X) (T : X → X) :
    IsKirkCyclicMap A B T = (A.Nonempty ∧ B.Nonempty ∧ MapsTo T A B ∧ MapsTo T B A) :=
  rfl

@[simp, grind =]
lemma isKirkCyclicMap_iff {X : Type*} {A B : Set X} {T : X → X} :
    IsKirkCyclicMap A B T ↔ A.Nonempty ∧ B.Nonempty ∧ MapsTo T A B ∧ MapsTo T B A :=
  Iff.rfl

lemma IsKirkCyclicMap.left_nonempty {X : Type*} {A B : Set X} {T : X → X}
    (h : IsKirkCyclicMap A B T) : A.Nonempty :=
  h.1

lemma IsKirkCyclicMap.right_nonempty {X : Type*} {A B : Set X} {T : X → X}
    (h : IsKirkCyclicMap A B T) : B.Nonempty :=
  h.2.1

lemma IsKirkCyclicMap.mapsTo_left_right {X : Type*} {A B : Set X} {T : X → X}
    (h : IsKirkCyclicMap A B T) : MapsTo T A B :=
  h.2.2.1

lemma IsKirkCyclicMap.mapsTo_right_left {X : Type*} {A B : Set X} {T : X → X}
    (h : IsKirkCyclicMap A B T) : MapsTo T B A :=
  h.2.2.2

lemma IsKirkCyclicMap.mapsTo_union {X : Type*} {A B : Set X} {T : X → X}
    (h : IsKirkCyclicMap A B T) : MapsTo T (A ∪ B) (A ∪ B) := by
  rintro x (hxA | hxB)
  · exact Or.inr (h.mapsTo_left_right hxA)
  · exact Or.inl (h.mapsTo_right_left hxB)

lemma IsKirkCyclicMap.symm {X : Type*} {A B : Set X} {T : X → X}
    (h : IsKirkCyclicMap A B T) : IsKirkCyclicMap B A T :=
  ⟨h.right_nonempty, h.left_nonempty, h.mapsTo_right_left, h.mapsTo_left_right⟩

/-- Every fixed point of a two-set Kirk cyclic mapping lying in $A \cup B$ belongs to
$A \cap B$. -/
theorem IsKirkCyclicMap.mem_inter_of_isFixedPt {X : Type*} {A B : Set X} {T : X → X}
    (h : IsKirkCyclicMap A B T) {p : X} (hp_mem : p ∈ A ∪ B) (hp : IsFixedPt T p) :
    p ∈ A ∩ B := by
  rcases hp_mem with hpA | hpB
  · exact ⟨hpA, hp.eq ▸ h.mapsTo_left_right hpA⟩
  · exact ⟨hp.eq ▸ h.mapsTo_right_left hpB, hpB⟩

private lemma fin_two_shift_zero :
    (⟨((0 : Fin 2).val + 1) % 2, Nat.mod_lt _ (NeZero.pos 2)⟩ : Fin 2) = 1 :=
  rfl

private lemma fin_two_shift_one :
    (⟨((1 : Fin 2).val + 1) % 2, Nat.mod_lt _ (NeZero.pos 2)⟩ : Fin 2) = 0 :=
  rfl

/-- A two-set Kirk cyclic mapping induces a two-set Rus cyclic representation in the sense of
`IsCyclicRepresentation`. -/
theorem IsKirkCyclicMap.isCyclicRepresentation {X : Type*} {A B : Set X} {T : X → X}
    (h : IsKirkCyclicMap A B T) :
    IsCyclicRepresentation (fun i : Fin 2 ↦ if i = 0 then A else B) T := by
  rw [isCyclicRepresentation_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨h.left_nonempty, h.right_nonempty⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simpa [fin_two_shift_zero] using h.mapsTo_left_right
  · simpa [fin_two_shift_one] using h.mapsTo_right_left

/-- A mapping $T : X \to X$ on a pseudometric space is a two-set *Kirk cyclic contraction* with
factor $k \in (0, 1)$ with respect to $A, B \subseteq X$ if it is a Kirk cyclic mapping on $(A, B)$,
$0 < k < 1$, and $d(Tx, Ty) \le k \, d(x, y)$ for all $x \in A$ and $y \in B$. -/
def IsKirkCyclicContraction {X : Type*} [PseudoMetricSpace X] (k : ℝ) (A B : Set X)
    (T : X → X) : Prop :=
  IsKirkCyclicMap A B T ∧ 0 < k ∧ k < 1 ∧
    ∀ x ∈ A, ∀ y ∈ B, dist (T x) (T y) ≤ k * dist x y

lemma isKirkCyclicContraction_def {X : Type*} [PseudoMetricSpace X] (k : ℝ) (A B : Set X)
    (T : X → X) :
    IsKirkCyclicContraction k A B T =
      (IsKirkCyclicMap A B T ∧ 0 < k ∧ k < 1 ∧
        ∀ x ∈ A, ∀ y ∈ B, dist (T x) (T y) ≤ k * dist x y) :=
  rfl

@[simp, grind =]
lemma isKirkCyclicContraction_iff {X : Type*} [PseudoMetricSpace X] {k : ℝ} {A B : Set X}
    {T : X → X} :
    IsKirkCyclicContraction k A B T ↔
      IsKirkCyclicMap A B T ∧ 0 < k ∧ k < 1 ∧
        ∀ x ∈ A, ∀ y ∈ B, dist (T x) (T y) ≤ k * dist x y :=
  Iff.rfl

lemma IsKirkCyclicContraction.isKirkCyclicMap {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    {A B : Set X} {T : X → X} (h : IsKirkCyclicContraction k A B T) :
    IsKirkCyclicMap A B T :=
  h.1

lemma IsKirkCyclicContraction.k_pos {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    {A B : Set X} {T : X → X} (h : IsKirkCyclicContraction k A B T) : 0 < k :=
  h.2.1

lemma IsKirkCyclicContraction.k_lt_one {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    {A B : Set X} {T : X → X} (h : IsKirkCyclicContraction k A B T) : k < 1 :=
  h.2.2.1

lemma IsKirkCyclicContraction.dist_le {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    {A B : Set X} {T : X → X} (h : IsKirkCyclicContraction k A B T)
    {x : X} (hx : x ∈ A) {y : X} (hy : y ∈ B) :
    dist (T x) (T y) ≤ k * dist x y :=
  h.2.2.2 x hx y hy

lemma IsKirkCyclicContraction.symm {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    {A B : Set X} {T : X → X} (h : IsKirkCyclicContraction k A B T) :
    IsKirkCyclicContraction k B A T :=
  ⟨h.isKirkCyclicMap.symm, h.k_pos, h.k_lt_one, fun x hx y hy ↦ by
    rw [dist_comm (T x) (T y), dist_comm x y]
    exact h.dist_le hy hx⟩

/-- Every two-set Kirk cyclic contraction induces a two-set cyclic $\varphi$-contraction with
$\varphi(t) = k t$. -/
theorem IsKirkCyclicContraction.isCyclicPhiContraction {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    {A B : Set X} {T : X → X} (h : IsKirkCyclicContraction k A B T) :
    IsCyclicPhiContraction (fun t ↦ k * t) (fun i : Fin 2 ↦ if i = 0 then A else B) T := by
  rw [isCyclicPhiContraction_iff]
  refine ⟨h.isKirkCyclicMap.isCyclicRepresentation,
    (isCComparisonFunction_const_mul h.k_pos.le h.k_lt_one).isComparisonFunction,
    Fin.forall_fin_two.mpr ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
  · simp only [fin_two_shift_zero, ↓reduceIte, Fin.isValue, one_ne_zero] at hx hy
    exact h.dist_le hx hy
  · simp only [fin_two_shift_one, ↓reduceIte, Fin.isValue, one_ne_zero] at hx hy
    rw [dist_comm (T x) (T y), dist_comm x y]
    exact h.dist_le hy hx

end KirkCyclic

section CyclicPairResults

open Set Filter Function

/-- When $A_1 \cup A_2$ is closed in $X$, a subset $S \subseteq A_1 \cup A_2$ is closed in the
subspace topology on $A_1 \cup A_2$ if and only if its image in $X$ is closed. -/
theorem isClosed_image_subtypeVal_iff {X : Type*} [TopologicalSpace X] {A₁ A₂ : Set X}
    (hU : IsClosed (A₁ ∪ A₂)) (S : Set ↥(A₁ ∪ A₂)) :
    IsClosed S ↔ IsClosed (Subtype.val '' S) :=
  hU.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed

/-- If $f, g : A_1 \cup A_2 \to A_1 \cup A_2$ satisfy $f(A_1) \subseteq g(A_2)$,
$f(A_2) \subseteq g(A_1)$, and $g$ is injective, then every coincidence point $z$ of $f$ and $g$
belongs to $A_1 \cap A_2$. -/
theorem mem_inter_of_coincidencePt_cyclic {X : Type*} {A₁ A₂ : Set X}
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g) {z : ↥(A₁ ∪ A₂)} (hz : z ∈ coincidenceSet g f) :
    (z : X) ∈ A₁ ∩ A₂ := by
  rw [mem_coincidenceSet_iff] at hz
  rcases z.2 with hz₁ | hz₂
  · have hfz : f z ∈ g '' (Subtype.val ⁻¹' A₂) := hfA₁ ⟨z, hz₁, rfl⟩
    rw [← hz] at hfz
    obtain ⟨w, hw₂, hgw⟩ := hfz
    have hzw : z = w := hginj hgw.symm
    exact ⟨hz₁, hzw ▸ hw₂⟩
  · have hfz : f z ∈ g '' (Subtype.val ⁻¹' A₁) := hfA₂ ⟨z, hz₂, rfl⟩
    rw [← hz] at hfz
    obtain ⟨w, hw₁, hgw⟩ := hfz
    have hzw : z = w := hginj hgw.symm
    exact ⟨hzw ▸ hw₁, hz₂⟩

private theorem cyclic_pair_aux
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ ψ (pairM f g x y)) :
    (∃ z : ↥(A₁ ∪ A₂), (z : X) ∈ A₁ ∩ A₂ ∧ z ∈ coincidenceSet g f) ∧
      (WeaklyCompatible f g →
        ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z ∧ g z = z) ∧
          ∀ w : ↥(A₁ ∪ A₂), f w = w ∧ g w = w → w = z) := by
  classical
  have : CompleteSpace ↥(A₁ ∪ A₂) := (hA₁_cl.union hA₂_cl).completeSpace_coe
  let S₁ : Set ↥(A₁ ∪ A₂) := Subtype.val ⁻¹' A₁
  let S₂ : Set ↥(A₁ ∪ A₂) := Subtype.val ⁻¹' A₂
  let α : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂) → ℝ := fun u v ↦
    if (u ∈ g '' S₁ ∧ v ∈ g '' S₂) ∨ (u ∈ g '' S₂ ∧ v ∈ g '' S₁) then 1 else 0
  have hα_iff : ∀ u v : ↥(A₁ ∪ A₂),
      1 ≤ α u v ↔ (u ∈ g '' S₁ ∧ v ∈ g '' S₂) ∨ (u ∈ g '' S₂ ∧ v ∈ g '' S₁) := by
    intro u v
    dsimp only [α]
    split_ifs with h
    · exact iff_of_true le_rfl h
    · exact iff_of_false (by norm_num) h
  have hrange : range f ⊆ range g := by
    rintro _ ⟨x, rfl⟩
    rcases x.2 with hx₁ | hx₂
    · exact image_subset_range _ _ (hfA₁ ⟨x, hx₁, rfl⟩)
    · exact image_subset_range _ _ (hfA₂ ⟨x, hx₂, rfl⟩)
  have hrange_eq : range g = (g '' S₁) ∪ (g '' S₂) := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      rcases x.2 with hx₁ | hx₂
      · exact Or.inl ⟨x, hx₁, rfl⟩
      · exact Or.inr ⟨x, hx₂, rfl⟩
    · rintro (h₁ | h₂)
      · exact image_subset_range _ _ h₁
      · exact image_subset_range _ _ h₂
  have hclosed : IsClosed (range g) := by
    rw [hrange_eq]
    exact hgA₁.union hgA₂
  have hpair : IsGeneralizedAlphaPsiContractivePair α ψ f g := by
    rw [isGeneralizedAlphaPsiContractivePair_iff]
    refine ⟨fun u v ↦ by dsimp only [α]; split_ifs <;> norm_num, hψ, fun x y ↦ ?_⟩
    dsimp only [α]
    split_ifs with hxy
    · rw [one_mul]
      rcases hxy with ⟨⟨x', hx', hgx⟩, ⟨y', hy', hgy⟩⟩ | ⟨⟨x', hx', hgx⟩, ⟨y', hy', hgy⟩⟩
      · have hxx : x' = x := hginj hgx
        have hyy : y' = y := hginj hgy
        exact hcontr x y (hxx ▸ hx') (hyy ▸ hy')
      · have hxx : x' = x := hginj hgx
        have hyy : y' = y := hginj hgy
        rw [dist_comm (f x) (f y), pairM_symm f g x y]
        exact hcontr y x (hyy ▸ hy') (hxx ▸ hx')
    · rw [zero_mul]
      exact hψ.isComparisonFunction.apply_nonneg (pairM_nonneg f g x y)
  have hadm : IsAlphaAdmissibleWrt α f g := by
    rw [isAlphaAdmissibleWrt_iff]
    intro x y hxy
    rw [hα_iff] at hxy ⊢
    rcases hxy with ⟨⟨x', hx', hgx⟩, ⟨y', hy', hgy⟩⟩ | ⟨⟨x', hx', hgx⟩, ⟨y', hy', hgy⟩⟩
    · have hx₁ : x ∈ S₁ := hginj hgx ▸ hx'
      have hy₂ : y ∈ S₂ := hginj hgy ▸ hy'
      exact Or.inr ⟨hfA₁ ⟨x, hx₁, rfl⟩, hfA₂ ⟨y, hy₂, rfl⟩⟩
    · have hx₂ : x ∈ S₂ := hginj hgx ▸ hx'
      have hy₁ : y ∈ S₁ := hginj hgy ▸ hy'
      exact Or.inl ⟨hfA₂ ⟨x, hx₂, rfl⟩, hfA₁ ⟨y, hy₁, rfl⟩⟩
  have hx₀ : ∃ x₀ : ↥(A₁ ∪ A₂), 1 ≤ α (g x₀) (f x₀) := by
    obtain ⟨a₀, ha₀⟩ := hA_ne.1
    refine ⟨⟨a₀, Or.inl ha₀⟩, (hα_iff _ _).mpr (Or.inl ⟨⟨⟨a₀, Or.inl ha₀⟩, ha₀, rfl⟩, ?_⟩)⟩
    exact hfA₁ ⟨⟨a₀, Or.inl ha₀⟩, ha₀, rfl⟩
  have hseq : ∀ (x : ℕ → ↥(A₁ ∪ A₂)) (z : ↥(A₁ ∪ A₂)),
      (∀ n, 1 ≤ α (g (x n)) (g (x (n + 1)))) →
      Tendsto (fun n ↦ g (x n)) atTop (nhds (g z)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ α (g (x (φ k))) (g z) := by
    intro x z hchain htend
    let P : Set (↥(A₁ ∪ A₂) × ↥(A₁ ∪ A₂)) :=
      ((g '' S₁) ×ˢ (g '' S₂)) ∪ ((g '' S₂) ×ˢ (g '' S₁))
    have hP_closed : IsClosed P := (hgA₁.prod hgA₂).union (hgA₂.prod hgA₁)
    have hmem_seq : ∀ n, (g (x n), g (x (n + 1))) ∈ P := fun n ↦ by
      simpa [P, mem_union, mem_prod] using (hα_iff (g (x n)) (g (x (n + 1)))).mp (hchain n)
    have hpair_tend : Tendsto (fun n ↦ (g (x n), g (x (n + 1)))) atTop (nhds (g z, g z)) :=
      htend.prodMk_nhds ((tendsto_add_atTop_iff_nat 1).mpr htend)
    have hgz_P : (g z, g z) ∈ P :=
      hP_closed.mem_of_tendsto hpair_tend (Eventually.of_forall hmem_seq)
    have hgz_inter : g z ∈ g '' S₁ ∧ g z ∈ g '' S₂ := by
      rcases hgz_P with ⟨hz₁, hz₂⟩ | ⟨hz₂, hz₁⟩ <;> exact ⟨hz₁, hz₂⟩
    refine ⟨id, strictMono_id, fun k ↦ (hα_iff _ _).mpr ?_⟩
    rcases (hα_iff (g (x k)) (g (x (k + 1)))).mp (hchain k) with ⟨hk₁, _⟩ | ⟨hk₂, _⟩
    · exact Or.inl ⟨hk₁, hgz_inter.2⟩
    · exact Or.inr ⟨hk₂, hgz_inter.1⟩
  refine ⟨?_, fun hcomm ↦ ?_⟩
  · obtain ⟨z, hz⟩ :=
      exists_coincidencePt_of_generalizedAlphaPsiContractivePair hrange hpair hadm hx₀ hseq hclosed
    exact ⟨z, mem_inter_of_coincidencePt_cyclic hfA₁ hfA₂ hginj hz, hz⟩
  · have hupper : ∀ u ∈ coincidenceSet g f, ∀ v ∈ coincidenceSet g f,
        ∃ w : ↥(A₁ ∪ A₂), 1 ≤ α (g u) (g w) ∧ 1 ≤ α (g v) (g w) := by
      intro u hu v hv
      have hu_mem := mem_inter_of_coincidencePt_cyclic hfA₁ hfA₂ hginj hu
      have hv_mem := mem_inter_of_coincidencePt_cyclic hfA₁ hfA₂ hginj hv
      refine ⟨u, (hα_iff _ _).mpr (Or.inl ⟨⟨u, hu_mem.1, rfl⟩, ⟨u, hu_mem.2, rfl⟩⟩),
        (hα_iff _ _).mpr (Or.inl ⟨⟨v, hv_mem.1, rfl⟩, ⟨u, hu_mem.2, rfl⟩⟩)⟩
    obtain ⟨z, ⟨hfz, hgz⟩, huniq⟩ :=
      existsUnique_commonFixedPt_of_generalizedAlphaPsiContractivePair
        hrange hpair hadm hx₀ hseq hclosed hupper hcomm
    have hz_coinc : z ∈ coincidenceSet g f := mem_coincidenceSet_iff.mpr (hgz.trans hfz.symm)
    exact ⟨z, ⟨mem_inter_of_coincidencePt_cyclic hfA₁ hfA₂ hginj hz_coinc, hfz, hgz⟩, huniq⟩

/-- Coincidence point theorem for cyclic generalized $\psi$-contractive pairs $(f, g)$ on a
union $Y = A_1 \cup A_2$ of two nonempty closed subsets of a complete metric space: $f$ and $g$
admit a coincidence point $z \in A_1 \cap A_2$. -/
theorem exists_coincidencePt_cyclic_of_psi_pairM
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ ψ (pairM f g x y)) :
    ∃ z : ↥(A₁ ∪ A₂), (z : X) ∈ A₁ ∩ A₂ ∧ z ∈ coincidenceSet g f :=
  (cyclic_pair_aux hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂ hginj hψ hcontr).1

/-- Unique common fixed-point theorem for cyclic generalized $\psi$-contractive pairs $(f, g)$ on
a union $Y = A_1 \cup A_2$ of two nonempty closed subsets of a complete metric space, assuming
$f$ and $g$ are weakly compatible. -/
theorem existsUnique_commonFixedPt_cyclic_of_psi_pairM
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ ψ (pairM f g x y))
    (hcomm : WeaklyCompatible f g) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z ∧ g z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w ∧ g w = w → w = z :=
  (cyclic_pair_aux hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂ hginj hψ hcontr).2 hcomm

/-- Coincidence point theorem for cyclic $\psi$-contractive pairs satisfying
$d(fx, fy) \le \psi(d(gx, gy))$ on $A_1 \times A_2$. -/
theorem exists_coincidencePt_cyclic_of_psi_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ ψ (dist (g x) (g y))) :
    ∃ z : ↥(A₁ ∪ A₂), (z : X) ∈ A₁ ∩ A₂ ∧ z ∈ coincidenceSet g f :=
  exists_coincidencePt_cyclic_of_psi_pairM hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj hψ fun x y hx hy ↦ (hcontr x y hx hy).trans
      (hψ.monotoneOn dist_nonneg (pairM_nonneg f g x y) (dist_le_pairM f g x y))

/-- Unique common fixed-point theorem for weakly compatible cyclic $\psi$-contractive pairs
satisfying $d(fx, fy) \le \psi(d(gx, gy))$ on $A_1 \times A_2$. -/
theorem existsUnique_commonFixedPt_cyclic_of_psi_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ ψ (dist (g x) (g y)))
    (hcomm : WeaklyCompatible f g) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z ∧ g z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w ∧ g w = w → w = z :=
  existsUnique_commonFixedPt_cyclic_of_psi_pairM hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj hψ (fun x y hx hy ↦ (hcontr x y hx hy).trans
      (hψ.monotoneOn dist_nonneg (pairM_nonneg f g x y) (dist_le_pairM f g x y))) hcomm

/-- Coincidence point theorem for cyclic Ćirić-type contractive pairs satisfying
$d(fx, fy) \le \lambda \, M(gx, gy)$ on $A_1 \times A_2$ with $0 \le \lambda < 1$. -/
theorem exists_coincidencePt_cyclic_of_mul_pairM
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ lam * pairM f g x y) :
    ∃ z : ↥(A₁ ∪ A₂), (z : X) ∈ A₁ ∩ A₂ ∧ z ∈ coincidenceSet g f :=
  exists_coincidencePt_cyclic_of_psi_pairM hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj (isCComparisonFunction_const_mul hlam0 hlam1) hcontr

/-- Unique common fixed-point theorem for weakly compatible cyclic Ćirić-type contractive pairs
satisfying $d(fx, fy) \le \lambda \, M(gx, gy)$ on $A_1 \times A_2$ with $0 \le \lambda < 1$. -/
theorem existsUnique_commonFixedPt_cyclic_of_mul_pairM
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ lam * pairM f g x y)
    (hcomm : WeaklyCompatible f g) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z ∧ g z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w ∧ g w = w → w = z :=
  existsUnique_commonFixedPt_cyclic_of_psi_pairM hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj (isCComparisonFunction_const_mul hlam0 hlam1) hcontr hcomm

/-- Coincidence point theorem for cyclic Hardy–Rogers contractive pairs on $A_1 \times A_2$
with $A, B, C \ge 0$ and $A + 2B + 2C < 1$. -/
theorem exists_coincidencePt_cyclic_of_hardyRogers
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hsum : A + 2 * B + 2 * C < 1)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂), (x : X) ∈ A₁ → (y : X) ∈ A₂ →
      dist (f x) (f y) ≤ A * dist (g x) (g y) + B * (dist (g x) (f x) + dist (g y) (f y)) +
        C * (dist (g x) (f y) + dist (g y) (f x))) :
    ∃ z : ↥(A₁ ∪ A₂), (z : X) ∈ A₁ ∩ A₂ ∧ z ∈ coincidenceSet g f :=
  exists_coincidencePt_cyclic_of_mul_pairM hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj (by linarith) hsum fun x y hx hy ↦
      (hcontr x y hx hy).trans (hardyRogers_le_mul_pairM f g hA hB hC x y)

/-- Unique common fixed-point theorem for weakly compatible cyclic Hardy–Rogers contractive pairs
on $A_1 \times A_2$ with $A, B, C \ge 0$ and $A + 2B + 2C < 1$. -/
theorem existsUnique_commonFixedPt_cyclic_of_hardyRogers
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hsum : A + 2 * B + 2 * C < 1)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂), (x : X) ∈ A₁ → (y : X) ∈ A₂ →
      dist (f x) (f y) ≤ A * dist (g x) (g y) + B * (dist (g x) (f x) + dist (g y) (f y)) +
        C * (dist (g x) (f y) + dist (g y) (f x)))
    (hcomm : WeaklyCompatible f g) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z ∧ g z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w ∧ g w = w → w = z :=
  existsUnique_commonFixedPt_cyclic_of_mul_pairM hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj (by linarith) hsum (fun x y hx hy ↦
      (hcontr x y hx hy).trans (hardyRogers_le_mul_pairM f g hA hB hC x y)) hcomm

/-- Coincidence point theorem for cyclic Banach-type contractive pairs satisfying
$d(fx, fy) \le \lambda \, d(gx, gy)$ on $A_1 \times A_2$ with $0 \le \lambda < 1$. -/
theorem exists_coincidencePt_cyclic_of_mul_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ lam * dist (g x) (g y)) :
    ∃ z : ↥(A₁ ∪ A₂), (z : X) ∈ A₁ ∩ A₂ ∧ z ∈ coincidenceSet g f :=
  exists_coincidencePt_cyclic_of_mul_pairM hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj hlam0 hlam1 fun x y hx hy ↦
      (hcontr x y hx hy).trans (mul_le_mul_of_nonneg_left (dist_le_pairM f g x y) hlam0)

/-- Unique common fixed-point theorem for weakly compatible cyclic Banach-type contractive pairs
satisfying $d(fx, fy) \le \lambda \, d(gx, gy)$ on $A_1 \times A_2$ with $0 \le \lambda < 1$. -/
theorem existsUnique_commonFixedPt_cyclic_of_mul_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ lam * dist (g x) (g y))
    (hcomm : WeaklyCompatible f g) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z ∧ g z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w ∧ g w = w → w = z :=
  existsUnique_commonFixedPt_cyclic_of_mul_pairM hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj hlam0 hlam1 (fun x y hx hy ↦
      (hcontr x y hx hy).trans (mul_le_mul_of_nonneg_left (dist_le_pairM f g x y) hlam0)) hcomm

/-- Coincidence point theorem for cyclic Kannan-type contractive pairs satisfying
$d(fx, fy) \le \lambda (d(gx, fx) + d(gy, fy))$ on $A_1 \times A_2$ with
$0 \le \lambda < 1 / 2$. -/
theorem exists_coincidencePt_cyclic_of_kannan
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam < 1 / 2)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂), (x : X) ∈ A₁ → (y : X) ∈ A₂ →
      dist (f x) (f y) ≤ lam * (dist (g x) (f x) + dist (g y) (f y))) :
    ∃ z : ↥(A₁ ∪ A₂), (z : X) ∈ A₁ ∩ A₂ ∧ z ∈ coincidenceSet g f :=
  exists_coincidencePt_cyclic_of_hardyRogers hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj le_rfl hlam0 le_rfl (by linarith) fun x y hx hy ↦ by
      simpa only [zero_mul, zero_add, add_zero] using hcontr x y hx hy

/-- Unique common fixed-point theorem for weakly compatible cyclic Kannan-type contractive pairs
satisfying $d(fx, fy) \le \lambda (d(gx, fx) + d(gy, fy))$ on $A_1 \times A_2$ with
$0 \le \lambda < 1 / 2$. -/
theorem existsUnique_commonFixedPt_cyclic_of_kannan
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam < 1 / 2)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂), (x : X) ∈ A₁ → (y : X) ∈ A₂ →
      dist (f x) (f y) ≤ lam * (dist (g x) (f x) + dist (g y) (f y)))
    (hcomm : WeaklyCompatible f g) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z ∧ g z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w ∧ g w = w → w = z :=
  existsUnique_commonFixedPt_cyclic_of_hardyRogers hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂
    hfA₁ hfA₂ hginj le_rfl hlam0 le_rfl (by linarith)
    (fun x y hx hy ↦ by simpa only [zero_mul, zero_add, add_zero] using hcontr x y hx hy) hcomm

/-- Coincidence point theorem for cyclic Chatterjea-type contractive pairs satisfying
$d(fx, fy) \le \lambda (d(gx, fy) + d(gy, fx))$ on $A_1 \times A_2$ with
$0 \le \lambda < 1 / 2$. -/
theorem exists_coincidencePt_cyclic_of_chatterjea
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam < 1 / 2)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂), (x : X) ∈ A₁ → (y : X) ∈ A₂ →
      dist (f x) (f y) ≤ lam * (dist (g x) (f y) + dist (g y) (f x))) :
    ∃ z : ↥(A₁ ∪ A₂), (z : X) ∈ A₁ ∩ A₂ ∧ z ∈ coincidenceSet g f :=
  exists_coincidencePt_cyclic_of_hardyRogers hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂ hfA₁ hfA₂
    hginj le_rfl le_rfl hlam0 (by linarith) fun x y hx hy ↦ by
      simpa only [zero_mul, zero_add] using hcontr x y hx hy

/-- Unique common fixed-point theorem for weakly compatible cyclic Chatterjea-type contractive
pairs satisfying $d(fx, fy) \le \lambda (d(gx, fy) + d(gy, fx))$ on $A_1 \times A_2$ with
$0 \le \lambda < 1 / 2$. -/
theorem existsUnique_commonFixedPt_cyclic_of_chatterjea
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hgA₁ : IsClosed (g '' (Subtype.val ⁻¹' A₁)))
    (hgA₂ : IsClosed (g '' (Subtype.val ⁻¹' A₂)))
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂))
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁))
    (hginj : Injective g)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam < 1 / 2)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂), (x : X) ∈ A₁ → (y : X) ∈ A₂ →
      dist (f x) (f y) ≤ lam * (dist (g x) (f y) + dist (g y) (f x)))
    (hcomm : WeaklyCompatible f g) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z ∧ g z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w ∧ g w = w → w = z :=
  existsUnique_commonFixedPt_cyclic_of_hardyRogers hA_ne hA₁_cl hA₂_cl hgA₁ hgA₂
    hfA₁ hfA₂ hginj le_rfl le_rfl hlam0 (by linarith)
    (fun x y hx hy ↦ by simpa only [zero_mul, zero_add] using hcontr x y hx hy) hcomm

end CyclicPairResults

section CyclicIdentityRemarks

open Set Function

/-- Single-map specialization ($g = \mathrm{id}$) for cyclic $\psi$-contractions with
$d(fx, fy) \le \psi(d(x, y))$ on $A_1 \times A_2$. -/
theorem existsUnique_fixedPt_cyclic_of_psi_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ Subtype.val ⁻¹' A₂)
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ Subtype.val ⁻¹' A₁)
    {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ ψ (dist x y)) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w → w = z := by
  obtain ⟨z, ⟨hz_mem, hfz, _⟩, huniq⟩ :=
    existsUnique_commonFixedPt_cyclic_of_psi_dist hA_ne hA₁_cl hA₂_cl
      (by simpa only [image_id] using hA₁_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hA₂_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hfA₁)
      (by simpa only [image_id] using hfA₂)
      injective_id hψ hcontr (weaklyCompatible_id_right f)
  exact ⟨z, ⟨hz_mem, hfz⟩, fun w hw ↦ huniq w ⟨hw, rfl⟩⟩

/-- Single-map specialization ($g = \mathrm{id}$) for cyclic Ćirić-type contractions with
$d(fx, fy) \le \lambda \, M(x, y)$ on $A_1 \times A_2$ and $0 \le \lambda < 1$. -/
theorem existsUnique_fixedPt_cyclic_of_mul_karapinarSametM
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ Subtype.val ⁻¹' A₂)
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ Subtype.val ⁻¹' A₁)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ lam * karapinarSametM f x y) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w → w = z := by
  obtain ⟨z, ⟨hz_mem, hfz, _⟩, huniq⟩ :=
    existsUnique_commonFixedPt_cyclic_of_mul_pairM hA_ne hA₁_cl hA₂_cl
      (by simpa only [image_id] using hA₁_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hA₂_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hfA₁)
      (by simpa only [image_id] using hfA₂)
      injective_id hlam0 hlam1
      (fun x y hx hy ↦ (hcontr x y hx hy).trans_eq (congr_arg (lam * ·)
        (pairM_id_eq_karapinarSametM f x y).symm))
      (weaklyCompatible_id_right f)
  exact ⟨z, ⟨hz_mem, hfz⟩, fun w hw ↦ huniq w ⟨hw, rfl⟩⟩

/-- Single-map specialization ($g = \mathrm{id}$) for cyclic Hardy–Rogers contractions on
$A_1 \times A_2$ with $A, B, C \ge 0$ and $A + 2B + 2C < 1$. -/
theorem existsUnique_fixedPt_cyclic_of_hardyRogers
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ Subtype.val ⁻¹' A₂)
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ Subtype.val ⁻¹' A₁)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hsum : A + 2 * B + 2 * C < 1)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂), (x : X) ∈ A₁ → (y : X) ∈ A₂ →
      dist (f x) (f y) ≤ A * dist x y + B * (dist x (f x) + dist y (f y)) +
        C * (dist x (f y) + dist y (f x))) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w → w = z := by
  obtain ⟨z, ⟨hz_mem, hfz, _⟩, huniq⟩ :=
    existsUnique_commonFixedPt_cyclic_of_hardyRogers hA_ne hA₁_cl hA₂_cl
      (by simpa only [image_id] using hA₁_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hA₂_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hfA₁)
      (by simpa only [image_id] using hfA₂)
      injective_id hA hB hC hsum hcontr (weaklyCompatible_id_right f)
  exact ⟨z, ⟨hz_mem, hfz⟩, fun w hw ↦ huniq w ⟨hw, rfl⟩⟩

/-- Single-map specialization ($g = \mathrm{id}$) for cyclic Banach-type contractions with
$d(fx, fy) \le \lambda \, d(x, y)$ on $A_1 \times A_2$ and $0 \le \lambda < 1$. -/
theorem existsUnique_fixedPt_cyclic_of_mul_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ Subtype.val ⁻¹' A₂)
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ Subtype.val ⁻¹' A₁)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ lam * dist x y) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w → w = z := by
  obtain ⟨z, ⟨hz_mem, hfz, _⟩, huniq⟩ :=
    existsUnique_commonFixedPt_cyclic_of_mul_dist hA_ne hA₁_cl hA₂_cl
      (by simpa only [image_id] using hA₁_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hA₂_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hfA₁)
      (by simpa only [image_id] using hfA₂)
      injective_id hlam0 hlam1 hcontr (weaklyCompatible_id_right f)
  exact ⟨z, ⟨hz_mem, hfz⟩, fun w hw ↦ huniq w ⟨hw, rfl⟩⟩

/-- Single-map specialization ($g = \mathrm{id}$) for cyclic Kannan-type contractions with
$d(fx, fy) \le \lambda (d(x, fx) + d(y, fy))$ on $A_1 \times A_2$ and $0 \le \lambda < 1 / 2$. -/
theorem existsUnique_fixedPt_cyclic_of_kannan
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ Subtype.val ⁻¹' A₂)
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ Subtype.val ⁻¹' A₁)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam < 1 / 2)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ lam * (dist x (f x) + dist y (f y))) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w → w = z := by
  obtain ⟨z, ⟨hz_mem, hfz, _⟩, huniq⟩ :=
    existsUnique_commonFixedPt_cyclic_of_kannan hA_ne hA₁_cl hA₂_cl
      (by simpa only [image_id] using hA₁_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hA₂_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hfA₁)
      (by simpa only [image_id] using hfA₂)
      injective_id hlam0 hlam_half hcontr (weaklyCompatible_id_right f)
  exact ⟨z, ⟨hz_mem, hfz⟩, fun w hw ↦ huniq w ⟨hw, rfl⟩⟩

/-- Single-map specialization ($g = \mathrm{id}$) for cyclic Chatterjea-type contractions with
$d(fx, fy) \le \lambda (d(x, fy) + d(y, fx))$ on $A_1 \times A_2$ and $0 \le \lambda < 1 / 2$. -/
theorem existsUnique_fixedPt_cyclic_of_chatterjea
    {X : Type*} [MetricSpace X] [CompleteSpace X] {A₁ A₂ : Set X}
    (hA_ne : A₁.Nonempty ∧ A₂.Nonempty) (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    {f : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)}
    (hfA₁ : f '' (Subtype.val ⁻¹' A₁) ⊆ Subtype.val ⁻¹' A₂)
    (hfA₂ : f '' (Subtype.val ⁻¹' A₂) ⊆ Subtype.val ⁻¹' A₁)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam < 1 / 2)
    (hcontr : ∀ x y : ↥(A₁ ∪ A₂),
      (x : X) ∈ A₁ → (y : X) ∈ A₂ → dist (f x) (f y) ≤ lam * (dist x (f y) + dist y (f x))) :
    ∃ z : ↥(A₁ ∪ A₂), ((z : X) ∈ A₁ ∩ A₂ ∧ f z = z) ∧
      ∀ w : ↥(A₁ ∪ A₂), f w = w → w = z := by
  obtain ⟨z, ⟨hz_mem, hfz, _⟩, huniq⟩ :=
    existsUnique_commonFixedPt_cyclic_of_chatterjea hA_ne hA₁_cl hA₂_cl
      (by simpa only [image_id] using hA₁_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hA₂_cl.preimage continuous_subtype_val)
      (by simpa only [image_id] using hfA₁)
      (by simpa only [image_id] using hfA₂)
      injective_id hlam0 hlam_half hcontr (weaklyCompatible_id_right f)
  exact ⟨z, ⟨hz_mem, hfz⟩, fun w hw ↦ huniq w ⟨hw, rfl⟩⟩

/-- Kirk–Srinivasan–Veeramani cyclic contraction theorem: on a complete metric space, every
two-set Kirk cyclic contraction on closed sets $A, B \subseteq X$ has a unique fixed point in
$A \cup B$, and that fixed point belongs to $A \cap B$. -/
theorem IsKirkCyclicContraction.existsUnique_fixedPt
    {X : Type*} [MetricSpace X] [CompleteSpace X] {k : ℝ} {A B : Set X} {T : X → X}
    (h : IsKirkCyclicContraction k A B T) (hA : IsClosed A) (hB : IsClosed B) :
    ∃ p : X, (p ∈ A ∩ B ∧ IsFixedPt T p) ∧ ∀ q ∈ A ∪ B, IsFixedPt T q → q = p := by
  let f : ↥(A ∪ B) → ↥(A ∪ B) := h.isKirkCyclicMap.mapsTo_union.restrict T (A ∪ B) (A ∪ B)
  have hfA : f '' (Subtype.val ⁻¹' A) ⊆ Subtype.val ⁻¹' B := by
    rintro _ ⟨x, hxA, rfl⟩
    exact h.isKirkCyclicMap.mapsTo_left_right hxA
  have hfB : f '' (Subtype.val ⁻¹' B) ⊆ Subtype.val ⁻¹' A := by
    rintro _ ⟨x, hxB, rfl⟩
    exact h.isKirkCyclicMap.mapsTo_right_left hxB
  obtain ⟨z, ⟨hz_inter, hfz⟩, huniq⟩ :=
    existsUnique_fixedPt_cyclic_of_mul_dist
      ⟨h.isKirkCyclicMap.left_nonempty, h.isKirkCyclicMap.right_nonempty⟩
      hA hB hfA hfB h.k_pos.le h.k_lt_one fun x y hx hy ↦ by
        change dist (T x.1) (T y.1) ≤ k * dist x.1 y.1
        exact h.dist_le hx hy
  refine ⟨z.1, ⟨hz_inter, congr_arg Subtype.val hfz⟩, fun q hq_mem hq ↦ ?_⟩
  have hfq : f ⟨q, hq_mem⟩ = ⟨q, hq_mem⟩ := Subtype.ext hq
  exact congr_arg Subtype.val (huniq ⟨q, hq_mem⟩ hfq)

end CyclicIdentityRemarks

section CyclicCounterexamples

open Set Function

/-- Two-point swap $y \mapsto -y$ on $\{-1, 1\} \subseteq \mathbb{R}$, serving as a cyclic pair
counterexample on $A_1 = \{-1\}$, $A_2 = \{1\}$ with $g = \mathrm{id}$. -/
def cyclicNegSwap (y : ↥(({(-1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ))) :
    ↥(({(-1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ)) :=
  ⟨-(y : ℝ), by
    rcases y.2 with hy | hy
    · rw [mem_singleton_iff] at hy
      exact Or.inr (by rw [mem_singleton_iff, hy]; norm_num)
    · rw [mem_singleton_iff] at hy
      exact Or.inl (by rw [mem_singleton_iff, hy])⟩

lemma cyclicNegSwap_def :
    cyclicNegSwap = fun y : ↥(({(-1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ)) ↦
      ⟨-(y : ℝ), by
        rcases y.2 with hy | hy
        · rw [mem_singleton_iff] at hy
          exact Or.inr (by rw [mem_singleton_iff, hy]; norm_num)
        · rw [mem_singleton_iff] at hy
          exact Or.inl (by rw [mem_singleton_iff, hy])⟩ :=
  rfl

@[simp, grind =]
lemma coe_cyclicNegSwap (y : ↥(({(-1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ))) :
    (cyclicNegSwap y : ℝ) = -(y : ℝ) :=
  rfl

private lemma cyclicNegSwap_maps_left :
    cyclicNegSwap '' (Subtype.val ⁻¹' ({(-1 : ℝ)} : Set ℝ)) ⊆
      (id : ↥(({(-1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ)) →
          ↥(({(-1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ))) ''
        (Subtype.val ⁻¹' ({(1 : ℝ)} : Set ℝ)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_preimage, mem_singleton_iff] at hx
  rw [image_id, mem_preimage, mem_singleton_iff, coe_cyclicNegSwap, hx]
  norm_num

private lemma cyclicNegSwap_maps_right :
    cyclicNegSwap '' (Subtype.val ⁻¹' ({(1 : ℝ)} : Set ℝ)) ⊆
      (id : ↥(({(-1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ)) →
          ↥(({(-1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ))) ''
        (Subtype.val ⁻¹' ({(-1 : ℝ)} : Set ℝ)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_preimage, mem_singleton_iff] at hx
  rw [image_id, mem_preimage, mem_singleton_iff, coe_cyclicNegSwap, hx]

private lemma cyclicNegSwap_no_coincidence
    (z : ↥(({(-1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ))) :
    id z ≠ cyclicNegSwap z := by
  intro hz
  have hval := congr_arg Subtype.val hz
  rw [id_eq, coe_cyclicNegSwap] at hval
  rcases z.2 with hz' | hz' <;> rw [mem_singleton_iff] at hz' <;> linarith

/-- Counterexample for unconstrained cyclic Hardy–Rogers constants: on $X = \mathbb{R}$ with
$A_1 = \{-1\}$, $A_2 = \{1\}$, $g = \mathrm{id}_Y$, $f(x) = -x$, $\lambda = 1 / 2 \in (0, 1)$,
$A = 1$, $B = 0$, $C = 0$, all stated hypotheses hold while $f$ and $g$ have no coincidence point
and no common fixed point. -/
theorem counterexample_cor420_unconstrained :
    ∃ (A₁ A₂ : Set ℝ) (f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)) (lam A B C : ℝ),
      A₁.Nonempty ∧ A₂.Nonempty ∧ IsClosed A₁ ∧ IsClosed A₂ ∧
        IsClosed (g '' (Subtype.val ⁻¹' A₁)) ∧ IsClosed (g '' (Subtype.val ⁻¹' A₂)) ∧
        f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂) ∧
        f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁) ∧
        Injective g ∧ 0 < lam ∧ lam < 1 ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
        (∀ x y : ↥(A₁ ∪ A₂), (x : ℝ) ∈ A₁ → (y : ℝ) ∈ A₂ →
          dist (f x) (f y) ≤
            A * dist (g x) (g y) + B * (dist (g x) (f x) + dist (g y) (f y)) +
              C * (dist (g x) (f y) + dist (g y) (f x))) ∧
        WeaklyCompatible f g ∧
        (¬ ∃ z : ↥(A₁ ∪ A₂), z ∈ coincidenceSet g f) ∧
        (¬ ∃ z : ↥(A₁ ∪ A₂), f z = z ∧ g z = z) := by
  refine ⟨({(-1 : ℝ)} : Set ℝ), ({(1 : ℝ)} : Set ℝ), cyclicNegSwap, id, 1 / 2, 1, 0, 0,
    ⟨-1, rfl⟩, ⟨1, rfl⟩, isClosed_singleton, isClosed_singleton,
    by simpa only [image_id] using isClosed_singleton.preimage continuous_subtype_val,
    by simpa only [image_id] using isClosed_singleton.preimage continuous_subtype_val,
    cyclicNegSwap_maps_left, cyclicNegSwap_maps_right, injective_id,
    by norm_num, by norm_num, by norm_num, le_rfl, le_rfl, ?_,
    weaklyCompatible_id_right cyclicNegSwap, ?_, ?_⟩
  · intro x y hx hy
    rw [mem_singleton_iff] at hx hy
    simp only [Subtype.dist_eq, id_eq, coe_cyclicNegSwap, hx, hy, zero_mul, add_zero, one_mul]
    norm_num [Real.dist_eq]
  · rintro ⟨z, hz⟩
    rw [mem_coincidenceSet_iff] at hz
    exact cyclicNegSwap_no_coincidence z hz
  · rintro ⟨z, hfz, hgz⟩
    exact cyclicNegSwap_no_coincidence z (hgz.trans hfz.symm)

/-- Counterexample for cyclic Kannan pairs with $\lambda \ge 1 / 2$: for every $\lambda \ge 1 / 2$
(including every $\lambda \in [1 / 2, 1)$), the two-point swap on $A_1 = \{-1\}$, $A_2 = \{1\}$ in
$\mathbb{R}$ with $g = \mathrm{id}_Y$ satisfies all cyclic Kannan hypotheses while admitting neither
a coincidence point nor a common fixed point. -/
theorem counterexample_cor422_ge_half {lam : ℝ} (hlam : 1 / 2 ≤ lam) :
    ∃ (A₁ A₂ : Set ℝ) (f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)),
      A₁.Nonempty ∧ A₂.Nonempty ∧ IsClosed A₁ ∧ IsClosed A₂ ∧
        IsClosed (g '' (Subtype.val ⁻¹' A₁)) ∧ IsClosed (g '' (Subtype.val ⁻¹' A₂)) ∧
        f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂) ∧
        f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁) ∧
        Injective g ∧
        (∀ x y : ↥(A₁ ∪ A₂), (x : ℝ) ∈ A₁ → (y : ℝ) ∈ A₂ →
          dist (f x) (f y) ≤ lam * (dist (g x) (f x) + dist (g y) (f y))) ∧
        WeaklyCompatible f g ∧
        (¬ ∃ z : ↥(A₁ ∪ A₂), z ∈ coincidenceSet g f) ∧
        (¬ ∃ z : ↥(A₁ ∪ A₂), f z = z ∧ g z = z) := by
  refine ⟨({(-1 : ℝ)} : Set ℝ), ({(1 : ℝ)} : Set ℝ), cyclicNegSwap, id,
    ⟨-1, rfl⟩, ⟨1, rfl⟩, isClosed_singleton, isClosed_singleton,
    by simpa only [image_id] using isClosed_singleton.preimage continuous_subtype_val,
    by simpa only [image_id] using isClosed_singleton.preimage continuous_subtype_val,
    cyclicNegSwap_maps_left, cyclicNegSwap_maps_right, injective_id, ?_,
    weaklyCompatible_id_right cyclicNegSwap, ?_, ?_⟩
  · intro x y hx hy
    rw [mem_singleton_iff] at hx hy
    simp only [Subtype.dist_eq, id_eq, coe_cyclicNegSwap, hx, hy]
    norm_num [Real.dist_eq]
    linarith
  · rintro ⟨z, hz⟩
    rw [mem_coincidenceSet_iff] at hz
    exact cyclicNegSwap_no_coincidence z hz
  · rintro ⟨z, hfz, hgz⟩
    exact cyclicNegSwap_no_coincidence z (hgz.trans hfz.symm)

/-- Translation $y \mapsto y + 2$ on $[-1, \infty) \cup [0, \infty) \subseteq \mathbb{R}$, serving
as a cyclic Chatterjea counterexample for $\lambda \ge 1 / 2$. -/
def cyclicShiftTwo (y : ↥(Ici (-1 : ℝ) ∪ Ici (0 : ℝ))) :
    ↥(Ici (-1 : ℝ) ∪ Ici (0 : ℝ)) :=
  ⟨(y : ℝ) + 2, Or.inr (by
    rcases y.2 with hy | hy
    · rw [mem_Ici] at hy ⊢; linarith
    · rw [mem_Ici] at hy ⊢; linarith)⟩

lemma cyclicShiftTwo_def :
    cyclicShiftTwo = fun y : ↥(Ici (-1 : ℝ) ∪ Ici (0 : ℝ)) ↦
      ⟨(y : ℝ) + 2, Or.inr (by
        rcases y.2 with hy | hy
        · rw [mem_Ici] at hy ⊢; linarith
        · rw [mem_Ici] at hy ⊢; linarith)⟩ :=
  rfl

@[simp, grind =]
lemma coe_cyclicShiftTwo (y : ↥(Ici (-1 : ℝ) ∪ Ici (0 : ℝ))) :
    (cyclicShiftTwo y : ℝ) = (y : ℝ) + 2 :=
  rfl

/-- Counterexample for cyclic Chatterjea pairs with $\lambda \ge 1 / 2$: for every
$\lambda \ge 1 / 2$ (including every $\lambda \in [1 / 2, 1)$), the translation $f(x) = x + 2$ on
distinct intersecting closed sets $A_1 = [-1, \infty)$ and $A_2 = [0, \infty)$ in $\mathbb{R}$
with $g = \mathrm{id}_Y$ satisfies all cyclic Chatterjea hypotheses while admitting neither a
coincidence point nor a common fixed point. -/
theorem counterexample_cor423_ge_half {lam : ℝ} (hlam : 1 / 2 ≤ lam) :
    ∃ (A₁ A₂ : Set ℝ) (f g : ↥(A₁ ∪ A₂) → ↥(A₁ ∪ A₂)),
      A₁ ≠ A₂ ∧ (A₁ ∩ A₂).Nonempty ∧ A₁.Nonempty ∧ A₂.Nonempty ∧ IsClosed A₁ ∧ IsClosed A₂ ∧
        IsClosed (g '' (Subtype.val ⁻¹' A₁)) ∧ IsClosed (g '' (Subtype.val ⁻¹' A₂)) ∧
        f '' (Subtype.val ⁻¹' A₁) ⊆ g '' (Subtype.val ⁻¹' A₂) ∧
        f '' (Subtype.val ⁻¹' A₂) ⊆ g '' (Subtype.val ⁻¹' A₁) ∧
        Injective g ∧
        (∀ x y : ↥(A₁ ∪ A₂), (x : ℝ) ∈ A₁ → (y : ℝ) ∈ A₂ →
          dist (f x) (f y) ≤ lam * (dist (g x) (f y) + dist (g y) (f x))) ∧
        WeaklyCompatible f g ∧
        (¬ ∃ z : ↥(A₁ ∪ A₂), z ∈ coincidenceSet g f) ∧
        (¬ ∃ z : ↥(A₁ ∪ A₂), f z = z ∧ g z = z) := by
  refine ⟨Ici (-1 : ℝ), Ici (0 : ℝ), cyclicShiftTwo, id,
    fun h ↦ by have : (-1 : ℝ) ∈ Ici (0 : ℝ) := h ▸ mem_Ici.mpr le_rfl; norm_num at this,
    ⟨0, le_rfl.trans' (by norm_num), le_rfl⟩, ⟨0, by norm_num⟩, ⟨0, le_rfl⟩,
    isClosed_Ici, isClosed_Ici,
    by simpa only [image_id] using isClosed_Ici.preimage continuous_subtype_val,
    by simpa only [image_id] using isClosed_Ici.preimage continuous_subtype_val,
    ?_, ?_, injective_id, ?_, weaklyCompatible_id_right cyclicShiftTwo, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_Ici] at hx
    rw [image_id, mem_preimage, mem_Ici, coe_cyclicShiftTwo]
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_Ici] at hx
    rw [image_id, mem_preimage, mem_Ici, coe_cyclicShiftTwo]
    linarith
  · intro x y _ _
    simp only [Subtype.dist_eq, id_eq, coe_cyclicShiftTwo, Real.dist_eq]
    have hadd : ((x : ℝ) + 2 - ((y : ℝ) + 2)) = (x : ℝ) - (y : ℝ) := by ring
    have htri : 2 * |(x : ℝ) - (y : ℝ)| ≤
        |(x : ℝ) - ((y : ℝ) + 2)| + |(y : ℝ) - ((x : ℝ) + 2)| := by
      have heq : 2 * ((x : ℝ) - (y : ℝ)) =
          ((x : ℝ) - ((y : ℝ) + 2)) + (((x : ℝ) + 2) - (y : ℝ)) := by ring
      calc 2 * |(x : ℝ) - (y : ℝ)|
          = |2 * ((x : ℝ) - (y : ℝ))| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = |((x : ℝ) - ((y : ℝ) + 2)) + (((x : ℝ) + 2) - (y : ℝ))| := by rw [heq]
        _ ≤ |(x : ℝ) - ((y : ℝ) + 2)| + |((x : ℝ) + 2) - (y : ℝ)| := abs_add_le _ _
        _ = |(x : ℝ) - ((y : ℝ) + 2)| + |(y : ℝ) - ((x : ℝ) + 2)| := by
            rw [abs_sub_comm ((x : ℝ) + 2) (y : ℝ)]
    have hhalf : |(x : ℝ) - (y : ℝ)| ≤
        (1 / 2) * (|(x : ℝ) - ((y : ℝ) + 2)| + |(y : ℝ) - ((x : ℝ) + 2)|) := by
      linarith
    rw [hadd]
    exact hhalf.trans (mul_le_mul_of_nonneg_right hlam (by positivity))
  · rintro ⟨z, hz⟩
    rw [mem_coincidenceSet_iff] at hz
    have hval := congr_arg Subtype.val hz
    rw [id_eq, coe_cyclicShiftTwo] at hval
    linarith
  · rintro ⟨z, hfz, _⟩
    have hval := congr_arg Subtype.val hfz
    rw [coe_cyclicShiftTwo] at hval
    linarith

end CyclicCounterexamples

section CyclicDiscontinuousWitness

open Set Filter Function

/-- Piecewise discontinuous cyclic self-mapping on $[-2, 2] = [-2, 0] \cup [0, 2]$ defined by
$1/4$ for $y < -1$, $-y/6$ for $-1 \le y \le 1$, and $-1/4$ for $y > 1$. -/
noncomputable def cyclicWitnessF (y : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2)) :
    ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2) :=
  ⟨if (y : ℝ) < -1 then 1 / 4 else if (y : ℝ) ≤ 1 then -(y : ℝ) / 6 else -1 / 4, by
    have hy : -2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 := by
      rcases y.2 with h | h <;> rw [mem_Icc] at h <;> constructor <;> linarith
    split_ifs with h₁ h₂
    · exact Or.inr ⟨by norm_num, by norm_num⟩
    · rcases le_or_gt (-(y : ℝ) / 6) 0 with h0 | h0
      · exact Or.inl ⟨by linarith, h0⟩
      · exact Or.inr ⟨h0.le, by linarith⟩
    · exact Or.inl ⟨by norm_num, by norm_num⟩⟩

lemma cyclicWitnessF_def :
    cyclicWitnessF = fun y : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2) ↦
      ⟨if (y : ℝ) < -1 then 1 / 4 else if (y : ℝ) ≤ 1 then -(y : ℝ) / 6 else -1 / 4, by
        have hy : -2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 := by
          rcases y.2 with h | h <;> rw [mem_Icc] at h <;> constructor <;> linarith
        split_ifs with h₁ h₂
        · exact Or.inr ⟨by norm_num, by norm_num⟩
        · rcases le_or_gt (-(y : ℝ) / 6) 0 with h0 | h0
          · exact Or.inl ⟨by linarith, h0⟩
          · exact Or.inr ⟨h0.le, by linarith⟩
        · exact Or.inl ⟨by norm_num, by norm_num⟩⟩ :=
  rfl

@[simp, grind =]
lemma coe_cyclicWitnessF (y : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2)) :
    (cyclicWitnessF y : ℝ) =
      if (y : ℝ) < -1 then 1 / 4 else if (y : ℝ) ≤ 1 then -(y : ℝ) / 6 else -1 / 4 :=
  rfl

/-- Halving self-mapping $g(y) = y / 2$ on $[-2, 2] = [-2, 0] \cup [0, 2]$. -/
noncomputable def cyclicWitnessG (y : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2)) :
    ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2) :=
  ⟨(y : ℝ) / 2, by
    rcases y.2 with h | h <;> rw [mem_Icc] at h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩⟩

lemma cyclicWitnessG_def :
    cyclicWitnessG = fun y : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2) ↦
      ⟨(y : ℝ) / 2, by
        rcases y.2 with h | h <;> rw [mem_Icc] at h
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩⟩ :=
  rfl

@[simp, grind =]
lemma coe_cyclicWitnessG (y : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2)) :
    (cyclicWitnessG y : ℝ) = (y : ℝ) / 2 :=
  rfl

/-- `cyclicWitnessF` is discontinuous on $[-2, 2]$ (jumping from $-1/6$ to $-1/4$ at $y = 1$). -/
theorem not_continuous_cyclicWitnessF : ¬ Continuous cyclicWitnessF := by
  intro hcont
  let u : ℕ → ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2) := fun n ↦
    ⟨1 + 1 / ((n : ℝ) + 2), Or.inr <| by
      rw [mem_Icc]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      constructor <;> linarith⟩
  let y₁ : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2) := ⟨1, Or.inr (by norm_num)⟩
  have hu_tend : Tendsto u atTop (nhds y₁) := by
    rw [tendsto_subtype_rng]
    have hshift : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : (fun n : ℕ ↦ (u n : ℝ)) =
        fun n : ℕ ↦ 1 + 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      ext n
      change 1 + 1 / ((n : ℝ) + 2) = 1 + 1 / (((n + 1 : ℕ) : ℝ) + 1)
      push_cast
      ring
    rw [heq]
    simpa [y₁] using (tendsto_const_nhds (x := (1 : ℝ))).add hshift
  have hf_tend1 : Tendsto (fun n ↦ (cyclicWitnessF (u n) : ℝ)) atTop (nhds (-1 / 6)) := by
    have hc : Tendsto (fun n ↦ (cyclicWitnessF (u n) : ℝ)) atTop
        (nhds (cyclicWitnessF y₁ : ℝ)) :=
      (continuous_subtype_val.comp hcont).tendsto y₁ |>.comp hu_tend
    have hy₁_val : (cyclicWitnessF y₁ : ℝ) = -1 / 6 := by
      rw [coe_cyclicWitnessF]
      change (if (1 : ℝ) < -1 then 1 / 4 else if (1 : ℝ) ≤ 1 then -(1 : ℝ) / 6 else -1 / 4) =
        -1 / 6
      norm_num
    rwa [hy₁_val] at hc
  have hf_eq : (fun n ↦ (cyclicWitnessF (u n) : ℝ)) = fun _ ↦ (-1 / 4 : ℝ) := by
    ext n
    have hgt : (1 : ℝ) < (u n : ℝ) := by
      change (1 : ℝ) < 1 + 1 / ((n : ℝ) + 2)
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    rw [coe_cyclicWitnessF]
    split_ifs <;> linarith
  have hf_tend2 : Tendsto (fun n ↦ (cyclicWitnessF (u n) : ℝ)) atTop (nhds (-1 / 4)) := by
    rw [hf_eq]
    exact tendsto_const_nhds
  linarith [tendsto_nhds_unique hf_tend1 hf_tend2]

/-- `cyclicWitnessF` and `cyclicWitnessG` do not commute globally on $[-2, 2]$. -/
theorem not_commute_cyclicWitnessF_cyclicWitnessG :
    ¬ Function.Commute cyclicWitnessF cyclicWitnessG := by
  intro hcomm
  let x₂ : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2) := ⟨2, Or.inr (by norm_num)⟩
  have h2 := congr_arg Subtype.val (hcomm x₂)
  have hl : (cyclicWitnessF (cyclicWitnessG x₂) : ℝ) = -1 / 6 := by
    rw [coe_cyclicWitnessF, coe_cyclicWitnessG]
    change (if (2 : ℝ) / 2 < -1 then 1 / 4 else
      if (2 : ℝ) / 2 ≤ 1 then -((2 : ℝ) / 2) / 6 else -1 / 4) = -1 / 6
    norm_num
  have hr : (cyclicWitnessG (cyclicWitnessF x₂) : ℝ) = -1 / 8 := by
    rw [coe_cyclicWitnessG, coe_cyclicWitnessF]
    change (if (2 : ℝ) < -1 then 1 / 4 else
      if (2 : ℝ) ≤ 1 then -(2 : ℝ) / 6 else -1 / 4) / 2 = -1 / 8
    norm_num
  linarith

/-- `cyclicWitnessG` is not the identity map on $[-2, 2]$. -/
theorem cyclicWitnessG_ne_id : cyclicWitnessG ≠ id := by
  intro heq
  let x₂ : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2) := ⟨2, Or.inr (by norm_num)⟩
  have h2 := congr_arg (fun h ↦ (h x₂ : ℝ)) heq
  rw [coe_cyclicWitnessG] at h2
  change (2 : ℝ) / 2 = 2 at h2
  norm_num at h2

theorem image_cyclicWitnessG_left :
    cyclicWitnessG '' (Subtype.val ⁻¹' Icc (-2 : ℝ) 0) = Subtype.val ⁻¹' Icc (-1 : ℝ) 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_Icc] at hx
    rw [mem_preimage, coe_cyclicWitnessG, mem_Icc]
    constructor <;> linarith
  · intro hy
    rw [mem_preimage, mem_Icc] at hy
    refine ⟨⟨2 * (y : ℝ), Or.inl ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
    · rw [mem_preimage, mem_Icc]
      constructor <;> linarith
    · ext
      rw [coe_cyclicWitnessG]
      ring

theorem image_cyclicWitnessG_right :
    cyclicWitnessG '' (Subtype.val ⁻¹' Icc (0 : ℝ) 2) = Subtype.val ⁻¹' Icc (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_Icc] at hx
    rw [mem_preimage, coe_cyclicWitnessG, mem_Icc]
    constructor <;> linarith
  · intro hy
    rw [mem_preimage, mem_Icc] at hy
    refine ⟨⟨2 * (y : ℝ), Or.inr ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
    · rw [mem_preimage, mem_Icc]
      constructor <;> linarith
    · ext
      rw [coe_cyclicWitnessG]
      ring

theorem mapsTo_cyclicWitnessF_left :
    cyclicWitnessF '' (Subtype.val ⁻¹' Icc (-2 : ℝ) 0) ⊆
      cyclicWitnessG '' (Subtype.val ⁻¹' Icc (0 : ℝ) 2) := by
  rw [image_cyclicWitnessG_right]
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_preimage, mem_Icc] at hx
  rw [mem_preimage, coe_cyclicWitnessF, mem_Icc]
  split_ifs <;> constructor <;> linarith

theorem mapsTo_cyclicWitnessF_right :
    cyclicWitnessF '' (Subtype.val ⁻¹' Icc (0 : ℝ) 2) ⊆
      cyclicWitnessG '' (Subtype.val ⁻¹' Icc (-2 : ℝ) 0) := by
  rw [image_cyclicWitnessG_left]
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_preimage, mem_Icc] at hx
  rw [mem_preimage, coe_cyclicWitnessF, mem_Icc]
  split_ifs <;> constructor <;> linarith

theorem injective_cyclicWitnessG : Injective cyclicWitnessG := by
  intro x y hxy
  have hval := congr_arg Subtype.val hxy
  rw [coe_cyclicWitnessG, coe_cyclicWitnessG] at hval
  exact Subtype.ext (by linarith)

theorem dist_cyclicWitnessF_le :
    ∀ x y : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2),
      (x : ℝ) ∈ Icc (-2 : ℝ) 0 → (y : ℝ) ∈ Icc (0 : ℝ) 2 →
      dist (cyclicWitnessF x) (cyclicWitnessF y) ≤
        (3 / 4 : ℝ) * dist (cyclicWitnessG x) (cyclicWitnessG y) := by
  intro x y hx hy
  rw [mem_Icc] at hx hy
  have hdg : dist (cyclicWitnessG x) (cyclicWitnessG y) = ((y : ℝ) - (x : ℝ)) / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq, coe_cyclicWitnessG, coe_cyclicWitnessG, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    ring
  have hx_le : (x : ℝ) ≤ 1 := by linarith
  have hy_nlt : ¬ (y : ℝ) < -1 := by linarith
  rw [hdg, Subtype.dist_eq, Real.dist_eq, coe_cyclicWitnessF, coe_cyclicWitnessF]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_nlt]
  by_cases hx₁ : (x : ℝ) < -1 <;> by_cases hy₂ : (y : ℝ) ≤ 1
  · simp only [hx₁, hy₂, ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · simp only [hx₁, hy₂, ↓reduceIte]
    rw [abs_of_nonneg (by norm_num)]
    linarith
  · simp only [hx₁, hx_le, hy₂, ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · simp only [hx₁, hx_le, hy₂, ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem coincidenceSet_cyclicWitness_eq_singleton_zero :
    coincidenceSet cyclicWitnessG cyclicWitnessF =
      {⟨0, Or.inl (by norm_num)⟩} := by
  ext z
  rw [mem_coincidenceSet_iff, mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff,
    coe_cyclicWitnessG, coe_cyclicWitnessF]
  constructor
  · intro hz
    split_ifs at hz <;> linarith
  · intro hz
    rw [hz]
    norm_num

theorem weaklyCompatible_cyclicWitness : WeaklyCompatible cyclicWitnessF cyclicWitnessG := by
  intro z hz
  have hz0 : z = ⟨0, Or.inl (by norm_num)⟩ := by
    have hmem : z ∈ coincidenceSet cyclicWitnessG cyclicWitnessF :=
      mem_coincidenceSet_iff.mpr hz.symm
    rwa [coincidenceSet_cyclicWitness_eq_singleton_zero, mem_singleton_iff] at hmem
  subst hz0
  ext
  simp only [coe_cyclicWitnessF, coe_cyclicWitnessG]
  norm_num

/-- Direct application of the cyclic Banach-type common fixed-point theorem to the discontinuous,
globally non-commuting cyclic pair `(cyclicWitnessF, cyclicWitnessG)` on $[-2, 2]$. -/
theorem existsUnique_commonFixedPt_cyclicWitness :
    ∃ z : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2),
      ((z : ℝ) ∈ Icc (-2 : ℝ) 0 ∩ Icc (0 : ℝ) 2 ∧
        cyclicWitnessF z = z ∧ cyclicWitnessG z = z) ∧
      ∀ w : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2),
        cyclicWitnessF w = w ∧ cyclicWitnessG w = w → w = z :=
  existsUnique_commonFixedPt_cyclic_of_mul_dist
    ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
    isClosed_Icc
    isClosed_Icc
    (image_cyclicWitnessG_left ▸ isClosed_Icc.preimage continuous_subtype_val)
    (image_cyclicWitnessG_right ▸ isClosed_Icc.preimage continuous_subtype_val)
    mapsTo_cyclicWitnessF_left
    mapsTo_cyclicWitnessF_right
    injective_cyclicWitnessG
    (by norm_num) (by norm_num)
    dist_cyclicWitnessF_le
    weaklyCompatible_cyclicWitness

/-- Zero is the unique common fixed point of `cyclicWitnessF` and `cyclicWitnessG` on $[-2, 2]$.
-/
theorem commonFixedPt_cyclicWitness_iff (z : ↥(Icc (-2 : ℝ) 0 ∪ Icc (0 : ℝ) 2)) :
    (cyclicWitnessF z = z ∧ cyclicWitnessG z = z) ↔
      z = ⟨0, Or.inl (by norm_num)⟩ := by
  obtain ⟨u, ⟨_, hfu, hgu⟩, huniq⟩ := existsUnique_commonFixedPt_cyclicWitness
  have h0f : cyclicWitnessF ⟨0, Or.inl (by norm_num)⟩ = ⟨0, Or.inl (by norm_num)⟩ := by
    ext
    rw [coe_cyclicWitnessF]
    change (if (0 : ℝ) < -1 then 1 / 4 else if (0 : ℝ) ≤ 1 then -(0 : ℝ) / 6 else -1 / 4) = 0
    norm_num
  have h0g : cyclicWitnessG ⟨0, Or.inl (by norm_num)⟩ = ⟨0, Or.inl (by norm_num)⟩ := by
    ext
    rw [coe_cyclicWitnessG]
    norm_num
  have hu0 : u = ⟨0, Or.inl (by norm_num)⟩ := (huniq _ ⟨h0f, h0g⟩).symm
  constructor
  · intro hz
    exact (huniq z hz).trans hu0
  · rintro rfl
    exact ⟨h0f, h0g⟩

end CyclicDiscontinuousWitness

end Papers.arxiv_1306_3498
