module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K Befekadu, "On a connection
   between the reliability of multi-channel systems and the notion of controlled-invariance
   entropy", arXiv:1302.2386, https://arxiv.org/abs/1302.2386. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1302_2386.System
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Controlled-Invariance Entropy and Spanning Control Sets

Formalization of Section 2.3 and the general monotonicity remark in Section 3 of
*On a connection between the reliability of multi-channel systems and the notion of
controlled-invariance entropy* (`arXiv:1302.2386`):

1. **Spanning control sets (Definition 2, Eq. 13)**: `IsSpanningControlSet` (parameterized over
   an arbitrary initial set `F` and target subspace `Q`, with orthogonal-projection equivalence
   `isSpanningControlSet_iff_starProjection`), monotonicity/anti-monotonicity properties, and
   union closure.
2. **Minimum spanning cardinality $r_{\mathrm{inv}}$**: `rInv` in `ℕ∞`, lower bound
   `one_le_rInv_of_nonempty`, anti-monotonicity in $\epsilon$, monotonicity in initial set $F$,
   anti-monotonicity in target $Q$ and admissible control class $U_{\mathrm{adm}}$, and finite
   subadditivity `rInv_iUnion_le`.
3. **Controlled-invariance entropy $h_{\mathrm{inv}}$ (Definition 3, Eq. 15)**: `logENat`,
   `timeRateInv`, and `hInv` in `ℝ≥0∞`, $\epsilon \searrow 0$ limit existence
   `tendsto_timeRateInv_hInv` (Remark L274), nonnegativity (Property (i)), finite union identity
   `hInv_biUnion_finset` (Property (ii)), and the sound target/control monotonicity
   `hInv_anti_target_anti_controls` (Remark L320–322).
4. **Witnesses and boundary diagnostics**: zero entropy for $(A)$-invariant subspaces
   (`hInv_eq_zero_of_isAInvariant`), infinite entropy for an unstable autonomous system
   (`hInv_eq_top_of_unstable_zeroInput`), empty interior of proper subspaces
   (`interior_submodule_eq_empty_of_ne_top` and `interior_subtype_preimage_eq_empty_of_lt`), and
   failure of the finite-union identity under the literal quantifier order
   (`literal_quantifier_order_breaks_union`).

## Main declarations

- `Papers.arxiv_1302_2386.IsSpanningControlSet`,
  `Papers.arxiv_1302_2386.isSpanningControlSet_iff_starProjection`,
  `Papers.arxiv_1302_2386.isSpanningControlSet_biUnion`.
- `Papers.arxiv_1302_2386.rInv`, `Papers.arxiv_1302_2386.one_le_rInv_of_nonempty`,
  `Papers.arxiv_1302_2386.rInv_antitone_eps`, `Papers.arxiv_1302_2386.rInv_iUnion_le`.
- `Papers.arxiv_1302_2386.logENat`, `Papers.arxiv_1302_2386.timeRateInv`,
  `Papers.arxiv_1302_2386.hInv`, `Papers.arxiv_1302_2386.tendsto_timeRateInv_hInv`,
  `Papers.arxiv_1302_2386.hInv_biUnion_finset`,
  `Papers.arxiv_1302_2386.hInv_anti_target_anti_controls`.
- `Papers.arxiv_1302_2386.hInv_eq_zero_of_isAInvariant`,
  `Papers.arxiv_1302_2386.hInv_eq_top_of_unstable_zeroInput`,
  `Papers.arxiv_1302_2386.interior_submodule_eq_empty_of_ne_top`,
  `Papers.arxiv_1302_2386.literal_quantifier_order_breaks_union`.

## Source correspondence

- `main.tex` (`\label{sec:Prelim}`, lines 241–286;
  `\label{sec:main}`, lines 320–322):
  - Definition 2, Eq. (13) (lines 243–248): `IsSpanningControlSet`.
  - Properties (i)–(ii) of $r_{\mathrm{inv}}$ (lines 260–264): `rInv`,
    `one_le_rInv_of_nonempty`, `rInv_antitone_eps`.
  - Definition 3, Eq. (15) and Remark (lines 266–275): `timeRateInv`, `hInv`,
    `tendsto_timeRateInv_hInv`.
  - Properties (i)–(ii) of $h_{\mathrm{inv}}$ (lines 277–281): `hInv_nonneg`,
    `hInv_biUnion_finset`.
  - Remark on admissible control classes and target subspaces (lines 320–322):
    `hInv_anti_target_anti_controls`.

## Formalization Notes

- `main.tex:244` describes $\mathscr{F} \subset \tilde{\mathscr{V}}^*$ as a subspace with
  nonempty interior and places $\forall x_0 \in \mathscr{F}$ after Eq. (13). As shown by
  `interior_submodule_eq_empty_of_ne_top` and `interior_subtype_preimage_eq_empty_of_lt`, no
  proper subspace has nonempty interior, and as shown by `literal_quantifier_order_breaks_union`,
  quantifying $\exists u \in \mathscr{C}$ outside $\forall x_0 \in \mathscr{F}$ breaks the
  finite-union law at `main.tex:280`. Accordingly, `IsSpanningControlSet` uses an arbitrary
  initial set `F` and the Colonius–Kawan quantifier order `∀ x₀ ∈ F, ∃ u ∈ C`.
-/

public section

namespace Papers.arxiv_1302_2386

open Filter MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Spanning control sets -/

section SpanningSets

/-- A set `C` of multi-channel control functions is `(T, eps, F, Q)`-spanning within `U_adm` if
`C ⊆ U_adm` and every initial state `x₀ ∈ F` admits a control `u ∈ C` whose mode-`some j`
trajectory remains within Euclidean distance `eps` of `Q` over `[0, T]` for every `j : Fin N`.

Here `F` is an arbitrary set and the quantifier order is `∀ x₀ ∈ F, ∃ u ∈ C`, matching the
Colonius–Kawan invariance entropy convention. -/
def IsSpanningControlSet {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) : Prop :=
  C ⊆ U_adm ∧ ∀ x₀ ∈ F, ∃ u ∈ C, ∀ j : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
    Metric.infDist (toEuclidean n (multiChannelFlow A B (some j) 0 (ofEuclidean n x₀) u t))
      (Q : Set (EuclideanSpace ℝ (Fin n))) ≤ eps

/-- Definitional formula for `IsSpanningControlSet`. -/
theorem isSpanningControlSet_def {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) :
    IsSpanningControlSet A B U_adm T eps F Q C =
      (C ⊆ U_adm ∧ ∀ x₀ ∈ F, ∃ u ∈ C, ∀ j : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Metric.infDist (toEuclidean n (multiChannelFlow A B (some j) 0 (ofEuclidean n x₀) u t))
          (Q : Set (EuclideanSpace ℝ (Fin n))) ≤ eps) := by
  rw [IsSpanningControlSet]

/-- Characterization of `IsSpanningControlSet`. -/
@[simp]
lemma isSpanningControlSet_iff {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} :
    IsSpanningControlSet A B U_adm T eps F Q C ↔
      C ⊆ U_adm ∧ ∀ x₀ ∈ F, ∃ u ∈ C, ∀ j : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Metric.infDist (toEuclidean n (multiChannelFlow A B (some j) 0 (ofEuclidean n x₀) u t))
          (Q : Set (EuclideanSpace ℝ (Fin n))) ≤ eps := by
  rw [isSpanningControlSet_def]

/-- Orthogonal-projection characterization of `IsSpanningControlSet` using `Q.starProjection`.
-/
theorem isSpanningControlSet_iff_starProjection {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    [Q.HasOrthogonalProjection] {C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} :
    IsSpanningControlSet A B U_adm T eps F Q C ↔
      C ⊆ U_adm ∧ ∀ x₀ ∈ F, ∃ u ∈ C, ∀ j : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖toEuclidean n (multiChannelFlow A B (some j) 0 (ofEuclidean n x₀) u t) -
          Q.starProjection
            (toEuclidean n (multiChannelFlow A B (some j) 0 (ofEuclidean n x₀) u t))‖ ≤ eps := by
  rw [isSpanningControlSet_iff]
  simp only [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]

/-- The empty control set spans the empty initial set. -/
theorem isSpanningControlSet_empty_init {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsSpanningControlSet A B U_adm T eps ∅ Q ∅ := by
  rw [isSpanningControlSet_iff]
  exact ⟨Set.empty_subset _, fun _ hx ↦ hx.elim⟩

/-- Monotonicity of `IsSpanningControlSet` with respect to the error tolerance `eps`. -/
theorem IsSpanningControlSet.mono_eps {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps₁ eps₂ : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (heps : eps₁ ≤ eps₂)
    (hC : IsSpanningControlSet A B U_adm T eps₁ F Q C) :
    IsSpanningControlSet A B U_adm T eps₂ F Q C := by
  rw [isSpanningControlSet_iff] at hC ⊢
  refine ⟨hC.1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨u, huC, hu⟩ := hC.2 x₀ hx₀
  exact ⟨u, huC, fun j t ht ↦ (hu j t ht).trans heps⟩

/-- Anti-monotonicity of `IsSpanningControlSet` with respect to the initial set `F`. -/
theorem IsSpanningControlSet.anti_init {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ}
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (hF : F₁ ⊆ F₂)
    (hC : IsSpanningControlSet A B U_adm T eps F₂ Q C) :
    IsSpanningControlSet A B U_adm T eps F₁ Q C := by
  rw [isSpanningControlSet_iff] at hC ⊢
  exact ⟨hC.1, fun x₀ hx₀ ↦ hC.2 x₀ (hF hx₀)⟩

/-- Monotonicity of `IsSpanningControlSet` with respect to the target subspace `Q`. -/
theorem IsSpanningControlSet.mono_target {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q₁ Q₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (hQ : Q₁ ≤ Q₂)
    (hC : IsSpanningControlSet A B U_adm T eps F Q₁ C) :
    IsSpanningControlSet A B U_adm T eps F Q₂ C := by
  rw [isSpanningControlSet_iff] at hC ⊢
  refine ⟨hC.1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨u, huC, hu⟩ := hC.2 x₀ hx₀
  refine ⟨u, huC, fun j t ht ↦ ?_⟩
  have hne : (Q₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨0, Q₁.zero_mem⟩
  exact (Metric.infDist_le_infDist_of_subset hQ hne).trans (hu j t ht)

/-- Monotonicity of `IsSpanningControlSet` with respect to the admissible control class `U_adm`.
-/
theorem IsSpanningControlSet.mono_controls {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U₁ U₂ : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (hU : U₁ ⊆ U₂)
    (hC : IsSpanningControlSet A B U₁ T eps F Q C) :
    IsSpanningControlSet A B U₂ T eps F Q C := by
  rw [isSpanningControlSet_iff] at hC ⊢
  exact ⟨hC.1.trans hU, hC.2⟩

/-- Monotonicity of `IsSpanningControlSet` with respect to enlarging `C` inside `U_adm`. -/
theorem IsSpanningControlSet.mono_set {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C₁ C₂ : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (hsub : C₁ ⊆ C₂) (hU : C₂ ⊆ U_adm)
    (hC : IsSpanningControlSet A B U_adm T eps F Q C₁) :
    IsSpanningControlSet A B U_adm T eps F Q C₂ := by
  rw [isSpanningControlSet_iff] at hC ⊢
  refine ⟨hU, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨u, huC, hu⟩ := hC.2 x₀ hx₀
  exact ⟨u, hsub huC, hu⟩

/-- Anti-monotonicity of `IsSpanningControlSet` with respect to the time horizon `T`. -/
theorem IsSpanningControlSet.anti_time {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T₁ T₂ eps : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (hT : T₁ ≤ T₂)
    (hC : IsSpanningControlSet A B U_adm T₂ eps F Q C) :
    IsSpanningControlSet A B U_adm T₁ eps F Q C := by
  rw [isSpanningControlSet_iff] at hC ⊢
  refine ⟨hC.1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨u, huC, hu⟩ := hC.2 x₀ hx₀
  exact ⟨u, huC, fun j t ht ↦ hu j t ⟨ht.1, ht.2.trans hT⟩⟩

/-- Indexed union closure for `IsSpanningControlSet` over any set of indices `s : Set ι`. -/
theorem isSpanningControlSet_biUnion {n N : ℕ} {r : Fin N → ℕ} {ι : Type*}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ} {s : Set ι}
    {F : ι → Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C : ι → Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))}
    (h : ∀ l ∈ s, IsSpanningControlSet A B U_adm T eps (F l) Q (C l)) :
    IsSpanningControlSet A B U_adm T eps (⋃ l ∈ s, F l) Q (⋃ l ∈ s, C l) := by
  rw [isSpanningControlSet_iff]
  refine ⟨Set.iUnion₂_subset fun l hl ↦ (isSpanningControlSet_iff.mp (h l hl)).1, fun x₀ hx₀ ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hx₀ with ⟨l, hl, hxl⟩
  obtain ⟨u, huC, hu⟩ := (isSpanningControlSet_iff.mp (h l hl)).2 x₀ hxl
  exact ⟨u, Set.mem_biUnion hl huC, hu⟩

/-- Finite indexed union closure for `IsSpanningControlSet` over `s : Finset ι`. -/
theorem isSpanningControlSet_finset_biUnion {n N : ℕ} {r : Fin N → ℕ} {ι : Type*}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ} {s : Finset ι}
    {F : ι → Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C : ι → Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))}
    (h : ∀ l ∈ s, IsSpanningControlSet A B U_adm T eps (F l) Q (C l)) :
    IsSpanningControlSet A B U_adm T eps (⋃ l ∈ s, F l) Q (⋃ l ∈ s, C l) :=
  isSpanningControlSet_biUnion (s := (s : Set ι)) fun l hl ↦ h l hl

end SpanningSets

/-! ### 2. Minimum spanning cardinality `rInv` -/

section MinimumCardinality

/-- Minimum cardinality $r_{\mathrm{inv}}(T, \epsilon, F, Q)$ in `ℕ∞` among all
`(T, eps, F, Q)`-spanning control sets inside `U_adm`. -/
noncomputable def rInv {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℕ∞ :=
  ⨅ (C : Set _) (_ : IsSpanningControlSet A B U_adm T eps F Q C), C.encard

/-- Definitional formula for `rInv`. -/
theorem rInv_def {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    rInv A B U_adm T eps F Q =
      ⨅ (C : Set _) (_ : IsSpanningControlSet A B U_adm T eps F Q C), C.encard := by
  rw [rInv]

/-- Any `(T, eps, F, Q)`-spanning control set `C` upper-bounds `rInv` by `C.encard`. -/
theorem rInv_le_encard {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))}
    (hC : IsSpanningControlSet A B U_adm T eps F Q C) :
    rInv A B U_adm T eps F Q ≤ C.encard := by
  rw [rInv_def]
  exact iInf₂_le C hC

/-- When the initial set is empty, `rInv` vanishes. -/
@[simp]
lemma rInv_empty {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    rInv A B U_adm T eps ∅ Q = 0 := by
  refine le_antisymm ?_ zero_le
  calc
    rInv A B U_adm T eps ∅ Q ≤ (∅ : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))).encard :=
      rInv_le_encard (isSpanningControlSet_empty_init A B U_adm T eps Q)
    _ = 0 := Set.encard_empty

/-- If `F` is nonempty, then at least one control function is required to span `F`. -/
theorem one_le_rInv_of_nonempty {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : F.Nonempty)
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    1 ≤ rInv A B U_adm T eps F Q := by
  rw [rInv_def]
  refine le_iInf₂ fun C hC ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hF
  obtain ⟨u, huC, -⟩ := (isSpanningControlSet_iff.mp hC).2 x₀ hx₀
  exact Set.one_le_encard_iff_nonempty.mpr ⟨u, huC⟩

/-- Anti-monotonicity of `rInv` with respect to the tolerance `eps`. -/
theorem rInv_antitone_eps {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T : ℝ) {eps₁ eps₂ : ℝ}
    (heps : eps₁ ≤ eps₂) (F : Set (EuclideanSpace ℝ (Fin n)))
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    rInv A B U_adm T eps₂ F Q ≤ rInv A B U_adm T eps₁ F Q := by
  rw [rInv_def]
  exact le_iInf₂ fun _ hC ↦ rInv_le_encard (hC.mono_eps heps)

/-- Monotonicity of `rInv` with respect to the initial set `F`. -/
theorem rInv_mono_init {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))} (hF : F₁ ⊆ F₂)
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    rInv A B U_adm T eps F₁ Q ≤ rInv A B U_adm T eps F₂ Q := by
  rw [rInv_def]
  exact le_iInf₂ fun _ hC ↦ rInv_le_encard (hC.anti_init hF)

/-- Anti-monotonicity of `rInv` with respect to the target subspace `Q`. -/
theorem rInv_anti_target {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n)))
    {Q₁ Q₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hQ : Q₁ ≤ Q₂) :
    rInv A B U_adm T eps F Q₂ ≤ rInv A B U_adm T eps F Q₁ := by
  rw [rInv_def]
  exact le_iInf₂ fun _ hC ↦ rInv_le_encard (hC.mono_target hQ)

/-- Anti-monotonicity of `rInv` with respect to the admissible control class `U_adm`. -/
theorem rInv_anti_controls {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    {U₁ U₂ : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (hU : U₁ ⊆ U₂) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    rInv A B U₂ T eps F Q ≤ rInv A B U₁ T eps F Q := by
  rw [rInv_def]
  exact le_iInf₂ fun _ hC ↦ rInv_le_encard (hC.mono_controls hU)

/-- Monotonicity of `rInv` with respect to the time horizon `T`. -/
theorem rInv_mono_time {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    rInv A B U_adm T₁ eps F Q ≤ rInv A B U_adm T₂ eps F Q := by
  rw [rInv_def]
  exact le_iInf₂ fun _ hC ↦ rInv_le_encard (hC.anti_time hT)

private lemma exists_spanning_encard_eq_of_ne_top {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} {T eps : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hfin : rInv A B U_adm T eps F Q ≠ ⊤) :
    ∃ C, IsSpanningControlSet A B U_adm T eps F Q C ∧
      C.encard = rInv A B U_adm T eps F Q := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  by_contra hnone
  push Not at hnone
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ rInv A B U_adm T eps F Q := by
    rw [rInv_def]
    refine le_iInf₂ fun C hC ↦ ?_
    have hlt : (k : ℕ∞) < C.encard := by
      rw [hk]
      exact lt_of_not_ge (fun hle ↦ (hnone C hC) (le_antisymm hle (rInv_le_encard hC)))
    exact Order.add_one_le_of_lt hlt
  rw [← hk] at hle
  have hk_lt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)
  exact (not_le_of_gt hk_lt) hle

/-- Finite subadditivity of `rInv` over a finite union of initial sets. -/
theorem rInv_iUnion_le {n N : ℕ} {r : Fin N → ℕ} {ι : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ) (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    rInv A B U_adm T eps (⋃ l ∈ s, F l) Q ≤ ∑ l ∈ s, rInv A B U_adm T eps (F l) Q := by
  classical
  by_cases htop : ∃ l ∈ s, rInv A B U_adm T eps (F l) Q = ⊤
  · obtain ⟨l, hl, hlt⟩ := htop
    calc
      rInv A B U_adm T eps (⋃ l ∈ s, F l) Q ≤ ⊤ := le_top
      _ = rInv A B U_adm T eps (F l) Q := hlt.symm
      _ ≤ ∑ m ∈ s, rInv A B U_adm T eps (F m) Q :=
        Finset.single_le_sum (f := fun m ↦ rInv A B U_adm T eps (F m) Q)
          (fun _ _ ↦ zero_le) hl
  · push Not at htop
    choose C hC_span hC_card using fun l (hl : l ∈ s) ↦
      exists_spanning_encard_eq_of_ne_top (htop l hl)
    let Ctot : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) :=
      ⋃ l ∈ s, if hl : l ∈ s then C l hl else ∅
    have hspan_tot : IsSpanningControlSet A B U_adm T eps (⋃ l ∈ s, F l) Q Ctot := by
      refine isSpanningControlSet_finset_biUnion fun l hl ↦ ?_
      simpa [hl] using hC_span l hl
    calc
      rInv A B U_adm T eps (⋃ l ∈ s, F l) Q ≤ Ctot.encard := rInv_le_encard hspan_tot
      _ ≤ ∑ l ∈ s, (if hl : l ∈ s then C l hl else ∅).encard :=
        Finset.set_encard_biUnion_le s _
      _ = ∑ l ∈ s, rInv A B U_adm T eps (F l) Q := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp [hl, hC_card l hl]

end MinimumCardinality

/-! ### 3. Logarithm on `ℕ∞`, time rate, and invariance entropy -/

section Entropy

/-- Natural logarithm on `ℕ∞` taking values in `ℝ≥0∞`, sending `0, 1 ↦ 0` and `⊤ ↦ ⊤`. -/
noncomputable def logENat (k : ℕ∞) : ℝ≥0∞ :=
  k.recTopCoe ⊤ (fun n ↦ ENNReal.ofReal (Real.log n))

/-- Definitional formula for `logENat`. -/
theorem logENat_def (k : ℕ∞) :
    logENat k = k.recTopCoe ⊤ (fun n ↦ ENNReal.ofReal (Real.log n)) := by
  rw [logENat]

/-- `logENat ⊤ = ⊤`. -/
@[simp]
lemma logENat_top : logENat ⊤ = ⊤ := by
  rw [logENat_def]; rfl

/-- `logENat` on a finite natural number `n : ℕ`. -/
@[simp]
lemma logENat_natCast (n : ℕ) : logENat (n : ℕ∞) = ENNReal.ofReal (Real.log n) := by
  rw [logENat_def]; rfl

/-- `logENat 0 = 0`. -/
@[simp]
lemma logENat_zero : logENat 0 = 0 := by
  rw [logENat_def, ENat.recTopCoe_zero]
  simp

/-- `logENat 1 = 0`. -/
@[simp]
lemma logENat_one : logENat 1 = 0 := by
  rw [logENat_def, ENat.recTopCoe_one]
  simp

/-- `logENat` is monotone on all of `ℕ∞`. -/
theorem logENat_mono : Monotone logENat := by
  intro a b hab
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have hnm : n ≤ m := ENat.natCast_le_natCast.mp hab
    rw [logENat_natCast, logENat_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact ENNReal.ofReal_le_ofReal
        (Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnm))

/-- Subadditivity of `logENat` under multiplication in `ℕ∞`. -/
theorem logENat_mul_le (a b : ℕ∞) : logENat (a * b) ≤ logENat a + logENat b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · rw [ENat.top_mul hb0, logENat_top, top_add]
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · rw [ENat.mul_top ha0, logENat_top, add_top]
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha_top
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb_top
  have hm : m ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hn : n ≠ 0 := fun h ↦ hb0 (by simp [h])
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmul_cast : ((m : ℕ∞) * (n : ℕ∞)) = ((m * n : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hmul_cast, logENat_natCast, logENat_natCast, logENat_natCast]
  have hlog : Real.log ((m * n : ℕ) : ℝ) = Real.log (m : ℝ) + Real.log (n : ℝ) := by
    push_cast
    exact Real.log_mul (by positivity) (by positivity)
  rw [hlog, ENNReal.ofReal_add (Real.log_nonneg hm1) (Real.log_nonneg hn1)]

/-- For `2 ≤ a` and `2 ≤ b`, `logENat (a + b) ≤ logENat a + logENat b`. -/
theorem logENat_add_le_of_two_le {a b : ℕ∞} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    logENat (a + b) ≤ logENat a + logENat b := by
  have hadd : a + b ≤ a * b := by
    rcases le_total a b with hab | hba
    · calc
        a + b ≤ b + b := add_le_add hab le_rfl
        _ = 2 * b := (two_mul b).symm
        _ ≤ a * b := mul_le_mul_of_nonneg_right ha zero_le
    · calc
        a + b ≤ a + a := add_le_add le_rfl hba
        _ = 2 * a := (two_mul a).symm
        _ ≤ b * a := mul_le_mul_of_nonneg_right hb zero_le
        _ = a * b := mul_comm b a
  exact (logENat_mono hadd).trans (logENat_mul_le a b)

/-- General addition bound for `logENat` on `ℕ∞`. -/
theorem logENat_add_le (a b : ℕ∞) :
    logENat (a + b) ≤ ENNReal.ofReal (Real.log 2) + max (logENat a) (logENat b) := by
  have hadd : a + b ≤ (2 : ℕ∞) * (a ⊔ b) := by
    calc
      a + b ≤ (a ⊔ b) + (a ⊔ b) := add_le_add le_sup_left le_sup_right
      _ = 2 * (a ⊔ b) := (two_mul (a ⊔ b)).symm
  calc
    logENat (a + b) ≤ logENat ((2 : ℕ∞) * (a ⊔ b)) := logENat_mono hadd
    _ ≤ logENat (2 : ℕ∞) + logENat (a ⊔ b) := logENat_mul_le 2 (a ⊔ b)
    _ = ENNReal.ofReal (Real.log 2) + max (logENat a) (logENat b) := by
      have h2 : logENat (2 : ℕ∞) = ENNReal.ofReal (Real.log 2) := by
        simpa using logENat_natCast 2
      rw [h2, logENat_mono.map_max]

/-- Fixed-tolerance growth rate $\varlimsup_{T \to \infty} \frac{1}{T} \log r_{\mathrm{inv}}(T,
\epsilon, F, Q)$ in `ℝ≥0∞`. -/
noncomputable def timeRateInv {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℝ ↦ (ENNReal.ofReal T)⁻¹ * logENat (rInv A B U_adm T eps F Q))
    Filter.atTop

/-- Definitional formula for `timeRateInv`. -/
theorem timeRateInv_def {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    timeRateInv A B U_adm eps F Q =
      Filter.limsup
        (fun T : ℝ ↦ (ENNReal.ofReal T)⁻¹ * logENat (rInv A B U_adm T eps F Q))
        Filter.atTop := by
  rw [timeRateInv]

/-- Anti-monotonicity of `timeRateInv` with respect to `eps`. -/
theorem timeRateInv_antitone {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Antitone (fun eps ↦ timeRateInv A B U_adm eps F Q) := by
  intro eps₁ eps₂ heps
  dsimp only
  rw [timeRateInv_def, timeRateInv_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun T ↦ ?_)
  exact mul_le_mul_of_nonneg_left (logENat_mono (rInv_antitone_eps A B U_adm T heps F Q)) zero_le

/-- Anti-monotonicity of `timeRateInv` on `Set.Ioi 0`. -/
theorem timeRateInv_antitoneOn {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    AntitoneOn (fun eps ↦ timeRateInv A B U_adm eps F Q) (Set.Ioi 0) :=
  (timeRateInv_antitone A B U_adm F Q).antitoneOn _

/-- Monotonicity of `timeRateInv` with respect to the initial set `F`. -/
theorem timeRateInv_mono_init {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (eps : ℝ)
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))} (hF : F₁ ⊆ F₂)
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    timeRateInv A B U_adm eps F₁ Q ≤ timeRateInv A B U_adm eps F₂ Q := by
  rw [timeRateInv_def, timeRateInv_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun T ↦ ?_)
  exact mul_le_mul_of_nonneg_left (logENat_mono (rInv_mono_init A B U_adm T eps hF Q)) zero_le

/-- Anti-monotonicity of `timeRateInv` with respect to the target subspace `Q`. -/
theorem timeRateInv_anti_target {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n)))
    {Q₁ Q₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hQ : Q₁ ≤ Q₂) :
    timeRateInv A B U_adm eps F Q₂ ≤ timeRateInv A B U_adm eps F Q₁ := by
  rw [timeRateInv_def, timeRateInv_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun T ↦ ?_)
  exact mul_le_mul_of_nonneg_left (logENat_mono (rInv_anti_target A B U_adm T eps F hQ)) zero_le

/-- Anti-monotonicity of `timeRateInv` with respect to the admissible control class `U_adm`. -/
theorem timeRateInv_anti_controls {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    {U₁ U₂ : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (hU : U₁ ⊆ U₂) (eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    timeRateInv A B U₂ eps F Q ≤ timeRateInv A B U₁ eps F Q := by
  rw [timeRateInv_def, timeRateInv_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun T ↦ ?_)
  exact mul_le_mul_of_nonneg_left (logENat_mono (rInv_anti_controls A B hU T eps F Q)) zero_le

/-- When the initial set is empty, `timeRateInv` vanishes. -/
@[simp]
lemma timeRateInv_empty {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (eps : ℝ)
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    timeRateInv A B U_adm eps ∅ Q = 0 := by
  rw [timeRateInv_def]
  simp

/-- Controlled-invariance entropy $h_{\mathrm{inv}}(F, Q)$ in `ℝ≥0∞`, defined as the supremum over
`eps > 0` of `timeRateInv A B U_adm eps F Q`. -/
noncomputable def hInv {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (eps : ℝ) (_ : 0 < eps), timeRateInv A B U_adm eps F Q

/-- Definitional formula for `hInv`. -/
theorem hInv_def {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    hInv A B U_adm F Q =
      ⨆ (eps : ℝ) (_ : 0 < eps), timeRateInv A B U_adm eps F Q := by
  rw [hInv]

/-- Every positive-`eps` time rate lower-bounds `hInv`. -/
theorem timeRateInv_le_hInv {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) {eps : ℝ} (heps : 0 < eps)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    timeRateInv A B U_adm eps F Q ≤ hInv A B U_adm F Q := by
  rw [hInv_def]
  exact le_iSup_of_le eps (le_iSup_of_le heps le_rfl)

/-- Existence and identification of the $\epsilon \searrow 0$ limit defining `hInv` from
anti-monotonicity of `timeRateInv` with respect to `eps`. -/
theorem tendsto_timeRateInv_hInv {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Filter.Tendsto (fun eps ↦ timeRateInv A B U_adm eps F Q)
      (𝓝[>] (0 : ℝ)) (𝓝 (hInv A B U_adm F Q)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rw [hInv_def] at ha
    obtain ⟨eps₀, ha'⟩ := lt_iSup_iff.mp ha
    obtain ⟨heps₀_pos, heps₀⟩ := lt_iSup_iff.mp ha'
    filter_upwards [Ioo_mem_nhdsGT heps₀_pos] with eps heps
    exact heps₀.trans_le (timeRateInv_antitone A B U_adm F Q heps.2.le)
  · filter_upwards [self_mem_nhdsWithin] with eps heps
    exact (timeRateInv_le_hInv A B U_adm heps F Q).trans_lt ha

/-- Nonnegativity of `hInv` in `ℝ≥0∞`. -/
theorem hInv_nonneg {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ hInv A B U_adm F Q :=
  zero_le

/-- Invariance entropy of the empty initial set vanishes. -/
@[simp]
lemma hInv_empty {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    hInv A B U_adm ∅ Q = 0 := by
  rw [hInv_def]
  simp

/-- Monotonicity of `hInv` with respect to the initial set `F`. -/
theorem hInv_mono_init {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))} (hF : F₁ ⊆ F₂)
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    hInv A B U_adm F₁ Q ≤ hInv A B U_adm F₂ Q := by
  rw [hInv_def]
  refine iSup₂_le fun eps heps ↦ ?_
  exact (timeRateInv_mono_init A B U_adm eps hF Q).trans
    (timeRateInv_le_hInv A B U_adm heps F₂ Q)

/-- Anti-monotonicity of `hInv` with respect to the target subspace `Q`. -/
theorem hInv_anti_target {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    {Q₁ Q₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hQ : Q₁ ≤ Q₂) :
    hInv A B U_adm F Q₂ ≤ hInv A B U_adm F Q₁ := by
  rw [hInv_def]
  refine iSup₂_le fun eps heps ↦ ?_
  exact (timeRateInv_anti_target A B U_adm eps F hQ).trans
    (timeRateInv_le_hInv A B U_adm heps F Q₁)

/-- Anti-monotonicity of `hInv` with respect to the admissible control class `U_adm`. -/
theorem hInv_anti_controls {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    {U₁ U₂ : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (hU : U₁ ⊆ U₂)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    hInv A B U₂ F Q ≤ hInv A B U₁ F Q := by
  rw [hInv_def]
  refine iSup₂_le fun eps heps ↦ ?_
  exact (timeRateInv_anti_controls A B hU eps F Q).trans
    (timeRateInv_le_hInv A B U₁ heps F Q)

/-- Joint anti-monotonicity of `hInv` in target subspace `Q` and admissible control class `U_adm`.

This captures the sound hypotheses behind the comparison between unrestricted admissible controls
and feedback-restricted controls: shrinking the admissible control class (`U₁ ⊆ U₂`) and the
target subspace (`Q₁ ≤ Q₂`) increases invariance entropy (`hInv A B U₂ F Q₂ ≤ hInv A B U₁ F Q₁`).
-/
theorem hInv_anti_target_anti_controls {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    {U₁ U₂ : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))} (hU : U₁ ⊆ U₂)
    (F : Set (EuclideanSpace ℝ (Fin n)))
    {Q₁ Q₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hQ : Q₁ ≤ Q₂) :
    hInv A B U₂ F Q₂ ≤ hInv A B U₁ F Q₁ :=
  (hInv_anti_controls A B hU F Q₂).trans (hInv_anti_target A B U₁ F hQ)

private lemma tendsto_inv_ofReal_mul_const_zero (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Filter.Tendsto (fun T : ℝ ↦ (ENNReal.ofReal T)⁻¹ * c) Filter.atTop (𝓝 0) := by
  have hof : Filter.Tendsto (fun T : ℝ ↦ ENNReal.ofReal T⁻¹) Filter.atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_inv_atTop_zero
  have hinv : Filter.Tendsto (fun T : ℝ ↦ (ENNReal.ofReal T)⁻¹) Filter.atTop (𝓝 0) := by
    refine hof.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    exact ENNReal.ofReal_inv_of_pos hT
  simpa [zero_mul] using ENNReal.Tendsto.mul_const hinv (Or.inr hc)

private lemma mul_finset_sup_ennreal {ι : Type*} (a : ℝ≥0∞) (s : Finset ι) (f : ι → ℝ≥0∞) :
    a * s.sup f = s.sup (fun l ↦ a * f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert l s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    have hmono : Monotone (fun x : ℝ≥0∞ ↦ a * x) :=
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h zero_le
    exact hmono.map_sup (f l) (s.sup f)

/-- Finite union identity for `hInv`: over any nonempty finite family of sets `F l`,
`hInv` of `⋃ l ∈ s, F l` equals the supremum of `hInv` over `l ∈ s`. -/
theorem hInv_biUnion_finset {n N : ℕ} {r : Fin N → ℕ} {ι : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) {s : Finset ι} (hs : s.Nonempty)
    (F : ι → Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    hInv A B U_adm (⋃ l ∈ s, F l) Q = s.sup (fun l ↦ hInv A B U_adm (F l) Q) := by
  refine le_antisymm ?_ ?_
  · rw [hInv_def]
    refine iSup₂_le fun eps heps ↦ ?_
    have hrate : timeRateInv A B U_adm eps (⋃ l ∈ s, F l) Q ≤
        s.sup (fun l ↦ timeRateInv A B U_adm eps (F l) Q) := by
      let g : ι → ℝ → ℝ≥0∞ := fun l T ↦
        (ENNReal.ofReal T)⁻¹ * logENat (rInv A B U_adm T eps (F l) Q)
      have hpw : ∀ T : ℝ,
          (ENNReal.ofReal T)⁻¹ * logENat (rInv A B U_adm T eps (⋃ l ∈ s, F l) Q) ≤
            (ENNReal.ofReal T)⁻¹ * logENat (s.card : ℕ∞) + s.sup (fun l ↦ g l T) := by
        intro T
        have hr_sum :
            rInv A B U_adm T eps (⋃ l ∈ s, F l) Q ≤
              (s.card : ℕ∞) * s.sup (fun l ↦ rInv A B U_adm T eps (F l) Q) := by
          calc
            rInv A B U_adm T eps (⋃ l ∈ s, F l) Q
                ≤ ∑ l ∈ s, rInv A B U_adm T eps (F l) Q :=
              rInv_iUnion_le A B U_adm T eps s F Q
            _ ≤ ∑ _l ∈ s, s.sup (fun l ↦ rInv A B U_adm T eps (F l) Q) :=
              Finset.sum_le_sum fun l hl ↦
                Finset.le_sup (f := fun l ↦ rInv A B U_adm T eps (F l) Q) hl
            _ = (s.card : ℕ∞) * s.sup (fun l ↦ rInv A B U_adm T eps (F l) Q) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        have hlog_sup :
            logENat (s.sup (fun l ↦ rInv A B U_adm T eps (F l) Q)) =
              s.sup (fun l ↦ logENat (rInv A B U_adm T eps (F l) Q)) := by
          obtain ⟨l₀, hl₀, hl₀_eq⟩ :=
            Finset.exists_mem_eq_sup s hs (fun l ↦ rInv A B U_adm T eps (F l) Q)
          refine le_antisymm ?_ ?_
          · rw [hl₀_eq]
            exact Finset.le_sup (f := fun l ↦ logENat (rInv A B U_adm T eps (F l) Q)) hl₀
          · exact Finset.sup_le fun l hl ↦
              logENat_mono (Finset.le_sup (f := fun l ↦ rInv A B U_adm T eps (F l) Q) hl)
        calc
          (ENNReal.ofReal T)⁻¹ * logENat (rInv A B U_adm T eps (⋃ l ∈ s, F l) Q)
              ≤ (ENNReal.ofReal T)⁻¹ *
                  logENat ((s.card : ℕ∞) * s.sup (fun l ↦ rInv A B U_adm T eps (F l) Q)) :=
            mul_le_mul_of_nonneg_left (logENat_mono hr_sum) zero_le
          _ ≤ (ENNReal.ofReal T)⁻¹ *
                (logENat (s.card : ℕ∞) +
                  logENat (s.sup (fun l ↦ rInv A B U_adm T eps (F l) Q))) :=
            mul_le_mul_of_nonneg_left (logENat_mul_le _ _) zero_le
          _ = (ENNReal.ofReal T)⁻¹ * logENat (s.card : ℕ∞) + s.sup (fun l ↦ g l T) := by
            rw [mul_add, hlog_sup, mul_finset_sup_ennreal]
      calc
        timeRateInv A B U_adm eps (⋃ l ∈ s, F l) Q
            ≤ Filter.limsup
                (fun T : ℝ ↦
                  (ENNReal.ofReal T)⁻¹ * logENat (s.card : ℕ∞) + s.sup (fun l ↦ g l T))
                Filter.atTop := by
              rw [timeRateInv_def]
              exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hpw)
        _ = Filter.limsup (fun T : ℝ ↦ s.sup (fun l ↦ g l T)) Filter.atTop := by
          have hc : logENat (s.card : ℕ∞) ≠ ⊤ := by
            rw [logENat_natCast]
            exact ENNReal.ofReal_ne_top
          exact ENNReal.limsup_add_of_left_tendsto_zero
            (tendsto_inv_ofReal_mul_const_zero _ hc) _
        _ = s.sup (fun l ↦ timeRateInv A B U_adm eps (F l) Q) := by
          simp_rw [timeRateInv_def]
          exact limsup_finset_sup (F := g)
            (fun _ _ ↦ Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ zero_le)
            (fun _ _ ↦ Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
    exact hrate.trans (Finset.sup_mono_fun fun l _ ↦ timeRateInv_le_hInv A B U_adm heps (F l) Q)
  · exact Finset.sup_le fun l hl ↦
      hInv_mono_init A B U_adm (Set.subset_biUnion_of_mem hl) Q

end Entropy

/-! ### 4. Positive/negative witnesses and boundary diagnostics -/

section WitnessesAndDiagnostics

private lemma pow_smul_mulVec_mem_of_isAInvariant {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {V : Submodule ℝ (Fin n → ℝ)}
    (hA : IsAInvariant A V) {v : Fin n → ℝ} (hv : v ∈ V) (s : ℝ) :
    ∀ k : ℕ, (s • A) ^ k *ᵥ v ∈ V
  | 0 => by simpa using hv
  | k + 1 => by
    have ih := pow_smul_mulVec_mem_of_isAInvariant hA hv s k
    have hstep : (s • A) ^ (k + 1) *ᵥ v = s • (A *ᵥ ((s • A) ^ k *ᵥ v)) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    rw [hstep]
    exact V.smul_mem s ((isAInvariant_iff_forall.mp hA) _ ih)

private lemma exp_smul_mulVec_mem_of_isAInvariant {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {V : Submodule ℝ (Fin n → ℝ)}
    (hA : IsAInvariant A V) {v : Fin n → ℝ} (hv : v ∈ V) (s : ℝ) :
    NormedSpace.exp (s • A) *ᵥ v ∈ V := by
  let L0 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) := L0.toContinuousLinearMap
  have hsum :
      HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (s • A) ^ k) (NormedSpace.exp (s • A)) := by
    have hts :
        NormedSpace.exp (s • A) = ∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • (s • A) ^ k :=
      congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)) (s • A)
    rw [hts]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (s • A)).hasSum
  have hsumL :
      HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • ((s • A) ^ k *ᵥ v))
        (NormedSpace.exp (s • A) *ᵥ v) := by
    have hmap := hsum.map L L.continuous
    simpa [Function.comp_def, L, L0, Matrix.smul_mulVec] using hmap
  have hmem :
      ∀ S : Finset ℕ, ∑ k ∈ S, (Nat.factorial k : ℝ)⁻¹ • ((s • A) ^ k *ᵥ v) ∈ V := fun S ↦
    V.sum_mem fun k _ ↦ V.smul_mem _ (pow_smul_mulVec_mem_of_isAInvariant hA hv s k)
  exact (Submodule.isClosed_of_finiteDimensional V).mem_of_tendsto hsumL
    (Filter.Eventually.of_forall hmem)

/-- For an `(A)`-invariant target subspace `Q` with `0 ∈ U_adm` and nonempty `F ⊆ Q`,
a single zero control spans `F`, giving `rInv = 1` for all `eps ≥ 0`. -/
theorem rInv_eq_one_of_isAInvariant {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hA : IsAInvariant A (ofEuclideanSubmodule Q))
    (h0 : (0 : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) ∈ U_adm)
    (hFQ : F ⊆ (Q : Set (EuclideanSpace ℝ (Fin n)))) (hF : F.Nonempty)
    {T eps : ℝ} (heps : 0 ≤ eps) :
    rInv A B U_adm T eps F Q = 1 := by
  refine le_antisymm ?_ (one_le_rInv_of_nonempty A B U_adm T eps hF Q)
  let C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) := {0}
  have hC : IsSpanningControlSet A B U_adm T eps F Q C := by
    rw [isSpanningControlSet_iff]
    refine ⟨Set.singleton_subset_iff.mpr h0, fun x₀ hx₀ ↦ ?_⟩
    refine ⟨0, Set.mem_singleton 0, fun j t _ ↦ ?_⟩
    have hx₀_mem : ofEuclidean n x₀ ∈ ofEuclideanSubmodule Q :=
      mem_ofEuclideanSubmodule_iff.mpr (by simpa using hFQ hx₀)
    have hflow :
        toEuclidean n (multiChannelFlow A B (some j) 0 (ofEuclidean n x₀) 0 t) ∈ Q := by
      rw [multiChannelFlow_zero_control, sub_zero, ← mem_ofEuclideanSubmodule_iff]
      exact exp_smul_mulVec_mem_of_isAInvariant hA hx₀_mem t
    rw [Metric.infDist_zero_of_mem hflow]
    exact heps
  simpa [C] using rInv_le_encard hC

/-- Positive witness: an `(A)`-invariant target subspace `Q` containing a nonempty initial set
`F` with `0 ∈ U_adm` has invariance entropy `hInv = 0`. -/
theorem hInv_eq_zero_of_isAInvariant {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    {U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))}
    {F : Set (EuclideanSpace ℝ (Fin n))} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hA : IsAInvariant A (ofEuclideanSubmodule Q))
    (h0 : (0 : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) ∈ U_adm)
    (hFQ : F ⊆ (Q : Set (EuclideanSpace ℝ (Fin n)))) (hF : F.Nonempty) :
    hInv A B U_adm F Q = 0 := by
  rw [hInv_def]
  have heq : ∀ eps : ℝ, 0 < eps → timeRateInv A B U_adm eps F Q = 0 := by
    intro eps heps
    rw [timeRateInv_def]
    have hr1 : ∀ T : ℝ,
        (ENNReal.ofReal T)⁻¹ * logENat (rInv A B U_adm T eps F Q) = 0 := by
      intro T
      rw [rInv_eq_one_of_isAInvariant B hA h0 hFQ hF heps.le, logENat_one, mul_zero]
    simp_rw [hr1]
    exact Filter.limsup_const 0
  refine le_antisymm ?_ zero_le
  exact iSup₂_le fun eps heps ↦ (heq eps heps).le

private lemma unstable_oneD_flow_eq_exp {r : Fin 1 → ℕ} (j : Option (Fin 1))
    {t : ℝ} (ht : 0 ≤ t) :
    multiChannelFlow (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun i ↦ (0 : Matrix (Fin 1) (Fin (r i)) ℝ)) j 0 (fun _ ↦ 1) 0 t =
      fun _ ↦ Real.exp t := by
  have hsol :
      ∀ s ∈ Set.Icc (0 : ℝ) t,
        (fun τ (_ : Fin 1) ↦ Real.exp τ) s =
          multiChannelFlow (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (fun i ↦ (0 : Matrix (Fin 1) (Fin (r i)) ℝ))
            j 0 ((fun τ (_ : Fin 1) ↦ Real.exp τ) 0) 0 s := by
    refine eq_multiChannelFlow_of_hasDerivAt _ _ j ht ?_ (fun _ ↦ MeasureTheory.MemLp.zero)
      fun τ _ ↦ ?_
    · exact (continuous_pi fun _ ↦ Real.continuous_exp).continuousOn
    · have hder : HasDerivAt (fun τ (_ : Fin 1) ↦ Real.exp τ) (fun _ ↦ Real.exp τ) τ := by
        simpa using hasDerivAt_pi.mpr fun _ ↦ Real.hasDerivAt_exp τ
      have hrhs :
          (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ Real.exp τ) +
              channelForcing (fun i ↦ (0 : Matrix (Fin 1) (Fin (r i)) ℝ)) j 0 τ =
            fun _ ↦ Real.exp τ := by
        ext k
        simp
      rwa [hrhs]
  have h0 : (fun τ (_ : Fin 1) ↦ Real.exp τ) 0 = fun _ ↦ 1 := by
    ext k
    simp
  have ht_mem : t ∈ Set.Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  simpa [h0] using (hsol t ht_mem).symm

/-- For the unstable 1D zero-input system `A = !![1]`, `B = 0`, `U_adm = {0}`, `Q = ⊥`, and
`F = {e₀}`, no admissible control set spans `F` for any `T ≥ 0` and `eps < 1`, so `rInv = ⊤`. -/
theorem rInv_eq_top_of_unstable_zeroInput {T eps : ℝ} (hT : 0 ≤ T) (heps : eps < 1) :
    rInv !![(1 : ℝ)] (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      {(0 : ∀ _ : Fin 1, ℝ → (Fin 1 → ℝ))} T eps
      {toEuclidean 1 (fun _ ↦ 1)} (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) = ⊤ := by
  have hA_eq : !![(1 : ℝ)] = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [rInv_def, iInf₂_eq_top]
  intro C hC
  exfalso
  rw [isSpanningControlSet_iff] at hC
  obtain ⟨u, huC, hu⟩ := hC.2 (toEuclidean 1 (fun _ ↦ 1)) (Set.mem_singleton _)
  have hu0 : u = 0 := Set.mem_singleton_iff.mp (hC.1 huC)
  have hdist := hu 0 T ⟨hT, le_rfl⟩
  rw [hu0, hA_eq, ofEuclidean_toEuclidean, unstable_oneD_flow_eq_exp (some 0) hT] at hdist
  have hbot :
      ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))) = {0} :=
    Submodule.bot_coe
  rw [hbot, Metric.infDist_singleton, dist_zero_right] at hdist
  have hnorm : Real.exp T ≤ ‖toEuclidean 1 (fun _ ↦ Real.exp T)‖ := by
    have hle := PiLp.norm_apply_le (toEuclidean 1 (fun _ ↦ Real.exp T)) 0
    have hval : (toEuclidean 1 (fun _ ↦ Real.exp T)).ofLp 0 = Real.exp T := by
      rw [toEuclidean_apply]
    rw [hval, Real.norm_of_nonneg (Real.exp_pos T).le] at hle
    exact hle
  have hexp1 : 1 ≤ Real.exp T := Real.one_le_exp hT
  linarith

/-- Negative infinite-entropy witness: the unstable 1D zero-input system `A = !![1]`, `B = 0`,
`U_adm = {0}`, `Q = ⊥`, `F = {e₀}` satisfies `hInv = ⊤`. -/
theorem hInv_eq_top_of_unstable_zeroInput :
    hInv !![(1 : ℝ)] (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      {(0 : ∀ _ : Fin 1, ℝ → (Fin 1 → ℝ))}
      {toEuclidean 1 (fun _ ↦ 1)} (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) = ⊤ := by
  have hrate :
      timeRateInv !![(1 : ℝ)] (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        {(0 : ∀ _ : Fin 1, ℝ → (Fin 1 → ℝ))} (1 / 2)
        {toEuclidean 1 (fun _ ↦ 1)} (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) = ⊤ := by
    rw [timeRateInv_def]
    have hev :
        ∀ᶠ T : ℝ in Filter.atTop,
          (ENNReal.ofReal T)⁻¹ *
            logENat (rInv !![(1 : ℝ)] (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
              {(0 : ∀ _ : Fin 1, ℝ → (Fin 1 → ℝ))} T (1 / 2)
              {toEuclidean 1 (fun _ ↦ 1)}
              (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1)))) = ⊤ := by
      refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
      rw [rInv_eq_top_of_unstable_zeroInput (by linarith) (by norm_num), logENat_top]
      refine ENNReal.mul_top ?_
      simp [ENNReal.inv_eq_zero, ENNReal.ofReal_ne_top]
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  exact eq_top_iff.mpr
    (hrate.symm.le.trans (timeRateInv_le_hInv _ _ _ (by norm_num) _ _))

/-- Boundary diagnostic for `main.tex:244`: every proper linear subspace `F ≠ ⊤` of a real
normed space `E` has empty topological interior. -/
theorem interior_submodule_eq_empty_of_ne_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Submodule ℝ E) (hF : F ≠ ⊤) :
    interior (F : Set E) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hxF : x ∈ F := interior_subset hx
  have hex : ∃ y : E, y ∉ F := by
    by_contra hnone
    push Not at hnone
    exact hF (eq_top_iff.mpr fun y _ ↦ hnone y)
  obtain ⟨y, hyF⟩ := hex
  have hy0 : y ≠ 0 := fun h ↦ hyF (h ▸ F.zero_mem)
  let t : ℝ := ε / (2 * ‖y‖)
  have ht_pos : 0 < t := div_pos hε_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hy0))
  have hdist : dist (x + t • y) x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖y‖ = ε / 2 := by
      dsimp [t]
      field_simp [norm_ne_zero_iff.mpr hy0]
    rw [hmul]
    linarith
  have hmem : x + t • y ∈ F := interior_subset (hball (Metric.mem_ball.mpr hdist))
  have hsmul : t • y ∈ F := by
    simpa [add_sub_cancel_left] using F.sub_mem hmem hxF
  exact hyF (by simpa [ht_pos.ne'] using F.smul_mem t⁻¹ hsmul)

/-- Relative-topology diagnostic for `main.tex:244`: if `F < Q` are subspaces of a real normed
space `E`, then `F` has empty interior in the subspace topology of `Q`. -/
theorem interior_subtype_preimage_eq_empty_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F Q : Submodule ℝ E} (hFQ : F < Q) :
    interior ((Subtype.val : Q → E) ⁻¹' (F : Set E)) = ∅ := by
  let Fq : Submodule ℝ Q := F.comap Q.subtype
  have hFq_ne : Fq ≠ ⊤ := by
    intro htop
    apply hFQ.not_ge
    intro y hyQ
    have hy_top : (⟨y, hyQ⟩ : Q) ∈ (⊤ : Submodule ℝ Q) := Submodule.mem_top
    rw [← htop, Submodule.mem_comap] at hy_top
    exact hy_top
  change interior (Fq : Set Q) = ∅
  exact interior_submodule_eq_empty_of_ne_top Fq hFq_ne

/-- Literal quantifier-reversed spanning predicate (`∃ u ∈ C, ∀ x₀ ∈ F`) matching the syntactic
order in `main.tex:244–247`. -/
def IsLiteralSpanningControlSet {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) : Prop :=
  C ⊆ U_adm ∧ ∃ u ∈ C, ∀ x₀ ∈ F, ∀ j : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
    Metric.infDist (toEuclidean n (multiChannelFlow A B (some j) 0 (ofEuclidean n x₀) u t))
      (Q : Set (EuclideanSpace ℝ (Fin n))) ≤ eps

/-- Definitional formula for `IsLiteralSpanningControlSet`. -/
theorem isLiteralSpanningControlSet_def {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (C : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) :
    IsLiteralSpanningControlSet A B U_adm T eps F Q C =
      (C ⊆ U_adm ∧ ∃ u ∈ C, ∀ x₀ ∈ F, ∀ j : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Metric.infDist (toEuclidean n (multiChannelFlow A B (some j) 0 (ofEuclidean n x₀) u t))
          (Q : Set (EuclideanSpace ℝ (Fin n))) ≤ eps) := by
  rw [IsLiteralSpanningControlSet]

/-- Minimum cardinality `rInvLiteral` under the literal quantifier-reversed predicate. -/
noncomputable def rInvLiteral {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℕ∞ :=
  ⨅ (C : Set _) (_ : IsLiteralSpanningControlSet A B U_adm T eps F Q C), C.encard

/-- Definitional formula for `rInvLiteral`. -/
theorem rInvLiteral_def {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (T eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    rInvLiteral A B U_adm T eps F Q =
      ⨅ (C : Set _) (_ : IsLiteralSpanningControlSet A B U_adm T eps F Q C), C.encard := by
  rw [rInvLiteral]

/-- Time rate `timeRateInvLiteral` under the literal quantifier-reversed predicate. -/
noncomputable def timeRateInvLiteral {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℝ ↦ (ENNReal.ofReal T)⁻¹ * logENat (rInvLiteral A B U_adm T eps F Q))
    Filter.atTop

/-- Definitional formula for `timeRateInvLiteral`. -/
theorem timeRateInvLiteral_def {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ))) (eps : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    timeRateInvLiteral A B U_adm eps F Q =
      Filter.limsup
        (fun T : ℝ ↦ (ENNReal.ofReal T)⁻¹ * logENat (rInvLiteral A B U_adm T eps F Q))
        Filter.atTop := by
  rw [timeRateInvLiteral]

/-- Invariance entropy `hInvLiteral` under the literal quantifier-reversed predicate. -/
noncomputable def hInvLiteral {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (eps : ℝ) (_ : 0 < eps), timeRateInvLiteral A B U_adm eps F Q

/-- Definitional formula for `hInvLiteral`. -/
theorem hInvLiteral_def {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (U_adm : Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    hInvLiteral A B U_adm F Q =
      ⨆ (eps : ℝ) (_ : 0 < eps), timeRateInvLiteral A B U_adm eps F Q := by
  rw [hInvLiteral]

private lemma shear_flow_const_eq {c : ℝ} {t : ℝ} (ht : 0 ≤ t) (x₀ : Fin 2 → ℝ)
    (hc : c = -(x₀ 0)) (j : Fin 2) :
    multiChannelFlow !![(0 : ℝ), 0; 1, 0] (fun _ : Fin 2 ↦ !![(0 : ℝ); 1]) (some j)
      0 x₀ (fun _ _ _ ↦ c) t = x₀ := by
  have hmem : ∀ _ : Fin 2, MeasureTheory.MemLp (fun (_ : ℝ) (_ : Fin 1) ↦ c) ⊤ volume :=
    fun _ ↦ MeasureTheory.memLp_top_const _
  have hsol :
      ∀ s ∈ Set.Icc (0 : ℝ) t,
        (fun _ : ℝ ↦ x₀) s =
          multiChannelFlow !![(0 : ℝ), 0; 1, 0] (fun _ : Fin 2 ↦ !![(0 : ℝ); 1]) (some j)
            0 x₀ (fun _ _ _ ↦ c) s := by
    refine eq_multiChannelFlow_of_hasDerivAt _ _ (some j) ht continuousOn_const hmem
      fun τ _ ↦ ?_
    have hrhs :
        !![(0 : ℝ), 0; 1, 0] *ᵥ x₀ +
            channelForcing (fun _ : Fin 2 ↦ !![(0 : ℝ); 1]) (some j)
              (fun _ _ _ ↦ c) τ = 0 := by
      have hact : (activeChannels 2 (some j)).card = 1 := by
        fin_cases j <;> simp
      ext k
      fin_cases k
      · simp [dotProduct]
      · have hsum :
            (∑ _i ∈ activeChannels 2 (some j),
              (!![(0 : ℝ); 1] *ᵥ (fun _ : Fin 1 ↦ c)) 1) = c := by
          rw [Finset.sum_const, hact, one_nsmul]
          simp [Matrix.mulVec, dotProduct]
        rw [Pi.add_apply, channelForcing_def, Finset.sum_apply]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc]
    rw [hrhs]
    exact hasDerivAt_const τ x₀
  exact (hsol t ⟨ht, le_rfl⟩).symm

private lemma shear_flow_zero_e0_eq {t : ℝ} (ht : 0 ≤ t) (j : Fin 2) :
    multiChannelFlow !![(0 : ℝ), 0; 1, 0] (fun _ : Fin 2 ↦ !![(0 : ℝ); 1]) (some j)
      0 (Pi.single 0 1) 0 t = ![1, t] := by
  have hsol :
      ∀ s ∈ Set.Icc (0 : ℝ) t,
        (fun τ : ℝ ↦ ![1, τ]) s =
          multiChannelFlow !![(0 : ℝ), 0; 1, 0] (fun _ : Fin 2 ↦ !![(0 : ℝ); 1]) (some j)
            0 ((fun τ : ℝ ↦ ![1, τ]) 0) 0 s := by
    refine eq_multiChannelFlow_of_hasDerivAt _ _ (some j) ht ?_
      (fun _ ↦ MeasureTheory.MemLp.zero) fun τ _ ↦ ?_
    · refine (continuous_pi fun k ↦ ?_).continuousOn
      fin_cases k
      · exact continuous_const
      · exact continuous_id
    · have hder : HasDerivAt (fun τ : ℝ ↦ ![1, τ]) ![0, 1] τ := by
        refine hasDerivAt_pi.mpr fun k ↦ ?_
        fin_cases k
        · simpa using hasDerivAt_const τ (1 : ℝ)
        · exact hasDerivAt_id τ
      have hrhs :
          !![(0 : ℝ), 0; 1, 0] *ᵥ ![1, τ] +
              channelForcing (fun _ : Fin 2 ↦ !![(0 : ℝ); 1]) (some j) 0 τ = ![0, 1] := by
        ext k
        fin_cases k
        · simp
        · simp
      rwa [hrhs]
  have h0 : (fun τ : ℝ ↦ ![1, τ]) 0 = Pi.single 0 1 := by
    ext k
    fin_cases k <;> simp
  simpa [h0] using (hsol t ⟨ht, le_rfl⟩).symm

private lemma infDist_span_e0_lower_bound (v : Fin 2 → ℝ) :
    |v 1| ≤
      Metric.infDist (toEuclidean 2 v)
        (Submodule.span ℝ {toEuclidean 2 (Pi.single 0 1)} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  have hne :
      (Submodule.span ℝ {toEuclidean 2 (Pi.single 0 (1 : ℝ))} :
        Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, Submodule.zero_mem _⟩
  refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  have hle := PiLp.norm_apply_le (toEuclidean 2 v - c • toEuclidean 2 (Pi.single 0 1)) 1
  have hval :
      (toEuclidean 2 v - c • toEuclidean 2 (Pi.single 0 (1 : ℝ))).ofLp 1 = v 1 := by
    have hdiff :
        toEuclidean 2 v - c • toEuclidean 2 (Pi.single 0 (1 : ℝ)) =
          toEuclidean 2 (v - c • Pi.single 0 1) := by
      simp [map_sub, map_smul]
    rw [hdiff, toEuclidean_apply]
    simp
  rw [hval, Real.norm_eq_abs] at hle
  simpa [dist_eq_norm] using hle

/-- Quantifier-order diagnostic for `main.tex:244` and `main.tex:280`: under the literal
quantifier order `∃ u ∈ C, ∀ x₀ ∈ F`, the two-channel double integrator `A = [[0, 0], [1, 0]]`,
`B₀ = B₁ = [[0], [1]]` (two identical channels so single-channel failure `some j` retains
the single active input `[0; 1]`) admits compact singletons `F₁, F₂ ⊆ Q` with `hInvLiteral F₁ = 0`
and `hInvLiteral F₂ = 0`, yet `rInvLiteral (F₁ ∪ F₂) = ⊤` for all `eps < T` (`0 ≤ T`) and
`hInvLiteral (F₁ ∪ F₂) = ⊤`, breaking the finite-union law. By contrast, under the proper
Colonius–Kawan quantifier order `hInv (F₁ ∪ F₂) = 0`. -/
theorem literal_quantifier_order_breaks_union :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let B : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![0; 1]
    let U_adm := AdmissibleControlSet (fun _ : Fin 2 ↦ (Set.univ : Set (Fin 1 → ℝ)))
    let e₀ : Fin 2 → ℝ := Pi.single 0 1
    let Q : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {toEuclidean 2 e₀}
    let F₁ : Set (EuclideanSpace ℝ (Fin 2)) := {toEuclidean 2 e₀}
    let F₂ : Set (EuclideanSpace ℝ (Fin 2)) := {toEuclidean 2 (-e₀)}
    F₁ ⊆ (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
      F₂ ⊆ (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCompact F₁ ∧ IsCompact F₂ ∧
      hInvLiteral A B U_adm F₁ Q = 0 ∧
      hInvLiteral A B U_adm F₂ Q = 0 ∧
      (∀ T eps : ℝ, 0 ≤ T → eps < T → rInvLiteral A B U_adm T eps (F₁ ∪ F₂) Q = ⊤) ∧
      hInvLiteral A B U_adm (F₁ ∪ F₂) Q = ⊤ ∧
      hInvLiteral A B U_adm (F₁ ∪ F₂) Q ≠
        max (hInvLiteral A B U_adm F₁ Q) (hInvLiteral A B U_adm F₂ Q) ∧
      hInv A B U_adm (F₁ ∪ F₂) Q = 0 := by
  intro A B U_adm e₀ Q F₁ F₂
  have hF₁Q : F₁ ⊆ (Q : Set (EuclideanSpace ℝ (Fin 2))) :=
    Set.singleton_subset_iff.mpr (Submodule.subset_span (Set.mem_singleton _))
  have hF₂Q : F₂ ⊆ (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine Set.singleton_subset_iff.mpr ?_
    have hneg : toEuclidean 2 (-e₀) = -toEuclidean 2 e₀ := map_neg _ _
    rw [SetLike.mem_coe, hneg]
    exact Q.neg_mem (Submodule.subset_span (Set.mem_singleton _))
  let uMinus : ∀ _ : Fin 2, ℝ → (Fin 1 → ℝ) := fun _ _ _ ↦ -1
  let uPlus : ∀ _ : Fin 2, ℝ → (Fin 1 → ℝ) := fun _ _ _ ↦ 1
  have huMinus_adm : uMinus ∈ U_adm :=
    const_mem_admissibleControlSet (fun _ _ ↦ -1) fun _ ↦ Set.mem_univ _
  have huPlus_adm : uPlus ∈ U_adm :=
    const_mem_admissibleControlSet (fun _ _ ↦ 1) fun _ ↦ Set.mem_univ _
  have hrLit₁ : ∀ T eps : ℝ, 0 ≤ eps → rInvLiteral A B U_adm T eps F₁ Q ≤ 1 := by
    intro T eps heps
    have hC : IsLiteralSpanningControlSet A B U_adm T eps F₁ Q {uMinus} := by
      rw [isLiteralSpanningControlSet_def]
      refine ⟨Set.singleton_subset_iff.mpr huMinus_adm, uMinus, Set.mem_singleton _, ?_⟩
      intro x₀ hx₀ j t ht
      rcases Set.mem_singleton_iff.mp hx₀ with rfl
      rw [ofEuclidean_toEuclidean]
      have hflow : multiChannelFlow A B (some j) 0 e₀ uMinus t = e₀ :=
        shear_flow_const_eq ht.1 e₀ (by simp [e₀]) j
      rw [hflow, Metric.infDist_zero_of_mem (hF₁Q (Set.mem_singleton _))]
      exact heps
    exact ((rInvLiteral_def A B U_adm T eps F₁ Q).symm ▸ iInf₂_le {uMinus} hC).trans (by simp)
  have hrLit₂ : ∀ T eps : ℝ, 0 ≤ eps → rInvLiteral A B U_adm T eps F₂ Q ≤ 1 := by
    intro T eps heps
    have hC : IsLiteralSpanningControlSet A B U_adm T eps F₂ Q {uPlus} := by
      rw [isLiteralSpanningControlSet_def]
      refine ⟨Set.singleton_subset_iff.mpr huPlus_adm, uPlus, Set.mem_singleton _, ?_⟩
      intro x₀ hx₀ j t ht
      rcases Set.mem_singleton_iff.mp hx₀ with rfl
      rw [ofEuclidean_toEuclidean]
      have hflow : multiChannelFlow A B (some j) 0 (-e₀) uPlus t = -e₀ :=
        shear_flow_const_eq ht.1 (-e₀) (by simp [e₀]) j
      rw [hflow, Metric.infDist_zero_of_mem (hF₂Q (Set.mem_singleton _))]
      exact heps
    exact ((rInvLiteral_def A B U_adm T eps F₂ Q).symm ▸ iInf₂_le {uPlus} hC).trans (by simp)
  have hhLit₁ : hInvLiteral A B U_adm F₁ Q = 0 := by
    rw [hInvLiteral_def]
    refine le_antisymm (iSup₂_le fun eps heps ↦ ?_) zero_le
    rw [timeRateInvLiteral_def]
    have h0 : ∀ T : ℝ, (ENNReal.ofReal T)⁻¹ * logENat (rInvLiteral A B U_adm T eps F₁ Q) = 0 := by
      intro T
      have hle := logENat_mono (hrLit₁ T eps heps.le)
      rw [logENat_one] at hle
      rw [le_zero_iff.mp hle, mul_zero]
    simp_rw [h0]
    exact (Filter.limsup_const (0 : ℝ≥0∞)).le
  have hhLit₂ : hInvLiteral A B U_adm F₂ Q = 0 := by
    rw [hInvLiteral_def]
    refine le_antisymm (iSup₂_le fun eps heps ↦ ?_) zero_le
    rw [timeRateInvLiteral_def]
    have h0 : ∀ T : ℝ, (ENNReal.ofReal T)⁻¹ * logENat (rInvLiteral A B U_adm T eps F₂ Q) = 0 := by
      intro T
      have hle := logENat_mono (hrLit₂ T eps heps.le)
      rw [logENat_one] at hle
      rw [le_zero_iff.mp hle, mul_zero]
    simp_rw [h0]
    exact (Filter.limsup_const (0 : ℝ≥0∞)).le
  have hrLitUnion :
      ∀ T eps : ℝ, 0 ≤ T → eps < T → rInvLiteral A B U_adm T eps (F₁ ∪ F₂) Q = ⊤ := by
    intro T eps hT hepsT
    rw [rInvLiteral_def, iInf₂_eq_top]
    intro C hC
    exfalso
    rw [isLiteralSpanningControlSet_def] at hC
    obtain ⟨hCU, u, huC, hu⟩ := hC
    have hu_adm : u ∈ U_adm := hCU huC
    have hu_lp : ∀ i : Fin 2, MeasureTheory.MemLp (u i) ⊤ volume :=
      (mem_admissibleControlSet_iff_none.mp hu_adm).1
    have h1 := hu (toEuclidean 2 e₀) (Or.inl (Set.mem_singleton _)) 0 T ⟨hT, le_rfl⟩
    have h2 := hu (toEuclidean 2 (-e₀)) (Or.inr (Set.mem_singleton _)) 0 T ⟨hT, le_rfl⟩
    rw [ofEuclidean_toEuclidean] at h1 h2
    let v₁ := multiChannelFlow A B (some 0) 0 e₀ u T
    let v₂ := multiChannelFlow A B (some 0) 0 (-e₀) u T
    have hv_diff : v₁ - v₂ = (2 : ℝ) • ![1, T] := by
      have hv₁ := multiChannelFlow_eq_sum A B (some 0) 0 e₀ hu_lp T
      have hv₂ := multiChannelFlow_eq_sum A B (some 0) 0 (-e₀) hu_lp T
      have hexp : NormedSpace.exp ((T - 0) • A) *ᵥ e₀ = ![1, T] := by
        have hzero := shear_flow_zero_e0_eq hT 0
        rw [multiChannelFlow_zero_control] at hzero
        exact hzero
      dsimp [v₁, v₂]
      rw [hv₁, hv₂, Matrix.mulVec_neg, add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℝ,
        hexp]
    have hcoord : (v₁ - v₂) 1 = 2 * T := by
      rw [hv_diff]
      simp
    have hd1 : |v₁ 1| ≤ eps := (infDist_span_e0_lower_bound v₁).trans h1
    have hd2 : |v₂ 1| ≤ eps := (infDist_span_e0_lower_bound v₂).trans h2
    have htri : 2 * T ≤ |v₁ 1| + |v₂ 1| := by
      have h2T_nn : 0 ≤ 2 * T := by linarith
      calc
        2 * T = |(v₁ - v₂) 1| := by rw [hcoord, abs_of_nonneg h2T_nn]
        _ = |v₁ 1 - v₂ 1| := rfl
        _ ≤ |v₁ 1| + |v₂ 1| := abs_sub _ _
    linarith
  have hhLitUnion : hInvLiteral A B U_adm (F₁ ∪ F₂) Q = ⊤ := by
    have hrate : timeRateInvLiteral A B U_adm (1 / 2) (F₁ ∪ F₂) Q = ⊤ := by
      rw [timeRateInvLiteral_def]
      have hev :
          ∀ᶠ T : ℝ in Filter.atTop,
            (ENNReal.ofReal T)⁻¹ * logENat (rInvLiteral A B U_adm T (1 / 2) (F₁ ∪ F₂) Q) = ⊤ := by
        refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
        rw [hrLitUnion T (1 / 2) (by linarith) (by linarith), logENat_top]
        refine ENNReal.mul_top ?_
        simp [ENNReal.inv_eq_zero, ENNReal.ofReal_ne_top]
      rw [Filter.limsup_congr hev, Filter.limsup_const]
    refine eq_top_iff.mpr (hrate.symm.le.trans ?_)
    rw [hInvLiteral_def]
    exact le_iSup_of_le (1 / 2 : ℝ) (le_iSup_of_le (by norm_num : (0 : ℝ) < 1 / 2) le_rfl)
  have hProper : hInv A B U_adm (F₁ ∪ F₂) Q = 0 := by
    rw [hInv_def]
    refine le_antisymm (iSup₂_le fun eps heps ↦ ?_) zero_le
    rw [timeRateInv_def]
    have hr_le : ∀ T : ℝ, rInv A B U_adm T eps (F₁ ∪ F₂) Q ≤ 2 := by
      intro T
      have hC : IsSpanningControlSet A B U_adm T eps (F₁ ∪ F₂) Q {uMinus, uPlus} := by
        rw [isSpanningControlSet_iff]
        refine ⟨Set.insert_subset_iff.mpr ⟨huMinus_adm, Set.singleton_subset_iff.mpr huPlus_adm⟩,
          fun x₀ hx₀ ↦ ?_⟩
        rcases hx₀ with hx₁ | hx₂
        · rcases Set.mem_singleton_iff.mp hx₁ with rfl
          refine ⟨uMinus, Set.mem_insert _ _, fun j t ht ↦ ?_⟩
          rw [ofEuclidean_toEuclidean, shear_flow_const_eq ht.1 e₀ (by simp [e₀]) j,
            Metric.infDist_zero_of_mem (hF₁Q (Set.mem_singleton _))]
          exact heps.le
        · rcases Set.mem_singleton_iff.mp hx₂ with rfl
          refine ⟨uPlus, Set.mem_insert_of_mem _ (Set.mem_singleton _), fun j t ht ↦ ?_⟩
          rw [ofEuclidean_toEuclidean, shear_flow_const_eq ht.1 (-e₀) (by simp [e₀]) j,
            Metric.infDist_zero_of_mem (hF₂Q (Set.mem_singleton _))]
          exact heps.le
      exact (rInv_le_encard hC).trans
        (by simpa [one_add_one_eq_two] using Set.encard_insert_le {uPlus} uMinus)
    have hrate_le :
        Filter.limsup
            (fun T : ℝ ↦ (ENNReal.ofReal T)⁻¹ * logENat (rInv A B U_adm T eps (F₁ ∪ F₂) Q))
            Filter.atTop ≤ 0 := by
      calc
        Filter.limsup
            (fun T : ℝ ↦ (ENNReal.ofReal T)⁻¹ * logENat (rInv A B U_adm T eps (F₁ ∪ F₂) Q))
            Filter.atTop
            ≤ Filter.limsup (fun T : ℝ ↦ (ENNReal.ofReal T)⁻¹ * logENat 2) Filter.atTop := by
              refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun T ↦ ?_)
              exact mul_le_mul_of_nonneg_left (logENat_mono (hr_le T)) zero_le
        _ = 0 := by
          have hc : logENat (2 : ℕ∞) ≠ ⊤ := by
            simpa using (by rw [logENat_natCast]; exact ENNReal.ofReal_ne_top :
              logENat ((2 : ℕ) : ℕ∞) ≠ ⊤)
          exact (tendsto_inv_ofReal_mul_const_zero _ hc).limsup_eq
    exact hrate_le
  refine ⟨hF₁Q, hF₂Q, isCompact_singleton, isCompact_singleton, hhLit₁, hhLit₂, hrLitUnion,
    hhLitUnion, ?_, hProper⟩
  rw [hhLitUnion, hhLit₁, hhLit₂, max_self]
  exact ENNReal.top_ne_zero

end WitnessesAndDiagnostics

end Papers.arxiv_1302_2386
