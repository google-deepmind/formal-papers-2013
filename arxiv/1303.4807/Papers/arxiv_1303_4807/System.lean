/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmadjan Muhammadhaji, Zhidong Teng,
   Mehbuba Rehim, "Global attractivity of almost periodic solutions for competitive
   Lotka-Volterra diffusion system", arXiv:1303.4807v1, https://arxiv.org/abs/1303.4807v1. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AlmostPeriodic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.Compact

/-!
# Two-Species Two-Patch Competitive Lotka-Volterra Diffusion System

Defines the nonautonomous two-species two-patch competitive Lotka-Volterra ODE system with
patch diffusion, the standing almost-periodicity and nonnegativity hypothesis `(H_1)`, the
infimum/supremum bounds `f^L` and `f^M` on `[0, ∞)`, the adjoint product system, the
positively invariant compact box `Ω`, and the diagonal-dominance parameter conditions.

## Main declarations

* **Bounds on `[0, ∞)`**: `infNonneg`, `supNonneg`, `infNonneg_le_of_isAlmostPeriodic`,
  `le_supNonneg_of_isAlmostPeriodic`, `infNonneg_nonneg_of_isAlmostPeriodic`,
  `infNonneg_le_supNonneg_of_isAlmostPeriodic`.
* **System & standing assumptions**: `State`, `nonnegOrthant`, `posOrthant`,
  `CompetitivePatchParams`, `CompetitivePatchParams.H1`, `patchField`, `adjointField`,
  `IsSolutionOn`, `IsGlobalSolution`.
* **Invariant box & conditions**: `PositiveBox`, `PositiveBox.toSet`,
  `CompetitivePatchParams.IsPositivelyInvariantOn`, `CompetitivePatchParams.IsAttractingSet`,
  `CompetitivePatchParams.IsDiagonalDominantOn`, `CompetitivePatchParams.IsPrintedConditionOn`.

## Source correspondence

* Source file in `arXiv:1303.4807v1`:
  - System `(1.2)` (Section 1, lines 84–92): `State`, `CompetitivePatchParams`, `patchField`,
    `IsSolutionOn`, `IsGlobalSolution`.
  - Assumption `(H_1)` and `f^L, f^M` (Section 2, lines 125–145): `CompetitivePatchParams.H1`,
    `infNonneg`, `supNonneg`.
  - Positive orthant `ℝ^4_{+0}` and region `Ω` (Section 2, lines 148–190): `nonnegOrthant`,
    `posOrthant`, `PositiveBox`, `PositiveBox.toSet`.
  - Adjoint system `(2.1)` (Section 2, lines 195–212): `adjointField`.
  - Coefficient inequalities (Section 3, lines 221–226):
    `CompetitivePatchParams.IsDiagonalDominantOn` (repaired) and
    `CompetitivePatchParams.IsPrintedConditionOn` (as printed).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the sign discrepancy in the
upper-right derivative bound (Section 3, line 297) requiring `IsDiagonalDominantOn` rather than
`IsPrintedConditionOn`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1303_4807

/-! ### 1. Infimum and Supremum Bounds on `[0, ∞)` -/

section Bounds

/-- Infimum `f^L = inf_{t ∈ [0, ∞)} f(t)` of a real-valued function on `[0, ∞)`. -/
@[expose] noncomputable def infNonneg (f : ℝ → ℝ) : ℝ :=
  sInf (f '' Set.Ici 0)

/-- Supremum `f^M = sup_{t ∈ [0, ∞)} f(t)` of a real-valued function on `[0, ∞)`. -/
@[expose] noncomputable def supNonneg (f : ℝ → ℝ) : ℝ :=
  sSup (f '' Set.Ici 0)

/-- Definitional unfolding of `infNonneg`. -/
theorem infNonneg_def (f : ℝ → ℝ) : infNonneg f = sInf (f '' Set.Ici 0) := rfl

/-- Definitional unfolding of `supNonneg`. -/
theorem supNonneg_def (f : ℝ → ℝ) : supNonneg f = sSup (f '' Set.Ici 0) := rfl

/-- A Bohr almost periodic function `ℝ → ℝ` is bounded above on `[0, ∞)`. -/
theorem bddAbove_image_Ici_of_isAlmostPeriodic {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) :
    BddAbove (f '' Set.Ici 0) := by
  obtain ⟨C, hC⟩ := hf.bddAbove_range_dist
  refine ⟨f 0 + C, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  have hd : |f t - f 0| ≤ C := by simpa [Real.dist_eq] using hC t 0
  linarith [(abs_le.mp hd).2]

/-- A Bohr almost periodic function `ℝ → ℝ` is bounded below on `[0, ∞)`. -/
theorem bddBelow_image_Ici_of_isAlmostPeriodic {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) :
    BddBelow (f '' Set.Ici 0) := by
  obtain ⟨C, hC⟩ := hf.bddAbove_range_dist
  refine ⟨f 0 - C, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  have hd : |f t - f 0| ≤ C := by simpa [Real.dist_eq] using hC t 0
  linarith [(abs_le.mp hd).1]

/-- For a Bohr almost periodic function `f`, `infNonneg f ≤ f t` for every `t ≥ 0`. -/
theorem infNonneg_le_of_isAlmostPeriodic {f : ℝ → ℝ} (hf : IsAlmostPeriodic f)
    {t : ℝ} (ht : 0 ≤ t) :
    infNonneg f ≤ f t :=
  csInf_le (bddBelow_image_Ici_of_isAlmostPeriodic hf) ⟨t, ht, rfl⟩

/-- For a Bohr almost periodic function `f`, `f t ≤ supNonneg f` for every `t ≥ 0`. -/
theorem le_supNonneg_of_isAlmostPeriodic {f : ℝ → ℝ} (hf : IsAlmostPeriodic f)
    {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ supNonneg f :=
  le_csSup (bddAbove_image_Ici_of_isAlmostPeriodic hf) ⟨t, ht, rfl⟩

/-- If `f` is nonnegative on `[0, ∞)`, then `0 ≤ infNonneg f`. -/
theorem infNonneg_nonneg {f : ℝ → ℝ} (hnonneg : ∀ t ≥ 0, 0 ≤ f t) :
    0 ≤ infNonneg f := by
  refine le_csInf ⟨f 0, ⟨0, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hnonneg t ht

/-- For any Bohr almost periodic function `f : ℝ → ℝ`, `infNonneg f ≤ supNonneg f`. -/
theorem infNonneg_le_supNonneg_of_isAlmostPeriodic {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) :
    infNonneg f ≤ supNonneg f :=
  (infNonneg_le_of_isAlmostPeriodic hf le_rfl).trans (le_supNonneg_of_isAlmostPeriodic hf le_rfl)

/-- If `f` is Bohr almost periodic and nonnegative on `[0, ∞)`, then `0 ≤ supNonneg f`. -/
theorem supNonneg_nonneg_of_isAlmostPeriodic {f : ℝ → ℝ} (hf : IsAlmostPeriodic f)
    (hnonneg : ∀ t ≥ 0, 0 ≤ f t) :
    0 ≤ supNonneg f :=
  (infNonneg_nonneg hnonneg).trans (infNonneg_le_supNonneg_of_isAlmostPeriodic hf)

/-- Lower bound characterization for `infNonneg f`. -/
theorem le_infNonneg {f : ℝ → ℝ} {m : ℝ} (hm : ∀ t ≥ 0, m ≤ f t) :
    m ≤ infNonneg f := by
  refine le_csInf ⟨f 0, ⟨0, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hm t ht

/-- Upper bound characterization for `supNonneg f`. -/
theorem supNonneg_le {f : ℝ → ℝ} {M : ℝ} (hM : ∀ t ≥ 0, f t ≤ M) :
    supNonneg f ≤ M := by
  refine csSup_le ⟨f 0, ⟨0, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hM t ht

end Bounds

/-! ### 2. State Space, Orthants, and Two-Patch Lotka-Volterra System -/

section SystemDefs

/-- State space `ℝ⁴` for the two-species two-patch system, ordered as
`z 0 = x₁`, `z 1 = y₁`, `z 2 = x₂`, `z 3 = y₂`. -/
abbrev State := Fin 4 → ℝ

/-- Closed nonnegative orthant `ℝ^4_{+0} = {z ∈ ℝ⁴ | ∀ i, 0 ≤ z i}`. -/
@[expose] def nonnegOrthant : Set State :=
  {z | ∀ i, 0 ≤ z i}

/-- Open positive orthant `(0, ∞)^4 = {z ∈ ℝ⁴ | ∀ i, 0 < z i}`. -/
@[expose] def posOrthant : Set State :=
  {z | ∀ i, 0 < z i}

/-- Definitional characterization of membership in `nonnegOrthant`. -/
@[simp]
theorem mem_nonnegOrthant_iff {z : State} : z ∈ nonnegOrthant ↔ ∀ i, 0 ≤ z i :=
  Iff.rfl

/-- Definitional characterization of membership in `posOrthant`. -/
@[simp]
theorem mem_posOrthant_iff {z : State} : z ∈ posOrthant ↔ ∀ i, 0 < z i :=
  Iff.rfl

/-- Every point of `posOrthant` belongs to `nonnegOrthant`. -/
theorem posOrthant_subset_nonnegOrthant : posOrthant ⊆ nonnegOrthant :=
  fun _ hz i ↦ (hz i).le

/-- Time-dependent coefficient family `(rᵢ, sᵢ, aᵢⱼ, bᵢⱼ, Dᵢ)` for the two-species two-patch
competitive Lotka-Volterra diffusion system. -/
@[ext]
structure CompetitivePatchParams where
  /-- Intrinsic growth rate `r₁(t)` of species `x` in patch 1. -/
  r₁ : ℝ → ℝ
  /-- Intrinsic growth rate `r₂(t)` of species `y` in patch 1. -/
  r₂ : ℝ → ℝ
  /-- Intrinsic growth rate `s₁(t)` of species `x` in patch 2. -/
  s₁ : ℝ → ℝ
  /-- Intrinsic growth rate `s₂(t)` of species `y` in patch 2. -/
  s₂ : ℝ → ℝ
  /-- Intraspecific competition coefficient `a₁₁(t)` of species `x` in patch 1. -/
  a₁₁ : ℝ → ℝ
  /-- Interspecific competition coefficient `a₁₂(t)` of species `y` on `x` in patch 1. -/
  a₁₂ : ℝ → ℝ
  /-- Interspecific competition coefficient `a₂₁(t)` of species `x` on `y` in patch 1. -/
  a₂₁ : ℝ → ℝ
  /-- Intraspecific competition coefficient `a₂₂(t)` of species `y` in patch 1. -/
  a₂₂ : ℝ → ℝ
  /-- Intraspecific competition coefficient `b₁₁(t)` of species `x` in patch 2. -/
  b₁₁ : ℝ → ℝ
  /-- Interspecific competition coefficient `b₁₂(t)` of species `y` on `x` in patch 2. -/
  b₁₂ : ℝ → ℝ
  /-- Interspecific competition coefficient `b₂₁(t)` of species `x` on `y` in patch 2. -/
  b₂₁ : ℝ → ℝ
  /-- Intraspecific competition coefficient `b₂₂(t)` of species `y` in patch 2. -/
  b₂₂ : ℝ → ℝ
  /-- Interpatch diffusion rate `D₁(t)` of species `x`. -/
  D₁ : ℝ → ℝ
  /-- Interpatch diffusion rate `D₂(t)` of species `y`. -/
  D₂ : ℝ → ℝ

/-- Standing assumption `(H_1)`: all 14 coefficient functions are nonnegative and Bohr almost
periodic (hence continuous and bounded). -/
@[expose] def CompetitivePatchParams.H1 (P : CompetitivePatchParams) : Prop :=
  (∀ t, 0 ≤ P.r₁ t) ∧ IsAlmostPeriodic P.r₁ ∧
  (∀ t, 0 ≤ P.r₂ t) ∧ IsAlmostPeriodic P.r₂ ∧
  (∀ t, 0 ≤ P.s₁ t) ∧ IsAlmostPeriodic P.s₁ ∧
  (∀ t, 0 ≤ P.s₂ t) ∧ IsAlmostPeriodic P.s₂ ∧
  (∀ t, 0 ≤ P.a₁₁ t) ∧ IsAlmostPeriodic P.a₁₁ ∧
  (∀ t, 0 ≤ P.a₁₂ t) ∧ IsAlmostPeriodic P.a₁₂ ∧
  (∀ t, 0 ≤ P.a₂₁ t) ∧ IsAlmostPeriodic P.a₂₁ ∧
  (∀ t, 0 ≤ P.a₂₂ t) ∧ IsAlmostPeriodic P.a₂₂ ∧
  (∀ t, 0 ≤ P.b₁₁ t) ∧ IsAlmostPeriodic P.b₁₁ ∧
  (∀ t, 0 ≤ P.b₁₂ t) ∧ IsAlmostPeriodic P.b₁₂ ∧
  (∀ t, 0 ≤ P.b₂₁ t) ∧ IsAlmostPeriodic P.b₂₁ ∧
  (∀ t, 0 ≤ P.b₂₂ t) ∧ IsAlmostPeriodic P.b₂₂ ∧
  (∀ t, 0 ≤ P.D₁ t) ∧ IsAlmostPeriodic P.D₁ ∧
  (∀ t, 0 ≤ P.D₂ t) ∧ IsAlmostPeriodic P.D₂

/-- Vector field of the two-species two-patch competitive Lotka-Volterra diffusion system. -/
@[expose] def patchField (P : CompetitivePatchParams) (t : ℝ) (z : State) : State :=
  ![z 0 * (P.r₁ t - P.a₁₁ t * z 0 - P.a₁₂ t * z 1) + P.D₁ t * (z 2 - z 0),
    z 1 * (P.r₂ t - P.a₂₁ t * z 0 - P.a₂₂ t * z 1) + P.D₂ t * (z 3 - z 1),
    z 2 * (P.s₁ t - P.b₁₁ t * z 2 - P.b₁₂ t * z 3) + P.D₁ t * (z 0 - z 2),
    z 3 * (P.s₂ t - P.b₂₁ t * z 2 - P.b₂₂ t * z 3) + P.D₂ t * (z 1 - z 3)]

/-- Definitional unfolding of `patchField`. -/
theorem patchField_def (P : CompetitivePatchParams) (t : ℝ) (z : State) :
    patchField P t z =
      ![z 0 * (P.r₁ t - P.a₁₁ t * z 0 - P.a₁₂ t * z 1) + P.D₁ t * (z 2 - z 0),
        z 1 * (P.r₂ t - P.a₂₁ t * z 0 - P.a₂₂ t * z 1) + P.D₂ t * (z 3 - z 1),
        z 2 * (P.s₁ t - P.b₁₁ t * z 2 - P.b₁₂ t * z 3) + P.D₁ t * (z 0 - z 2),
        z 3 * (P.s₂ t - P.b₂₁ t * z 2 - P.b₂₂ t * z 3) + P.D₂ t * (z 1 - z 3)] := rfl

/-- First component `dx₁/dt` of `patchField`. -/
@[simp]
theorem patchField_zero (P : CompetitivePatchParams) (t : ℝ) (z : State) :
    patchField P t z 0 =
      z 0 * (P.r₁ t - P.a₁₁ t * z 0 - P.a₁₂ t * z 1) + P.D₁ t * (z 2 - z 0) := rfl

/-- Second component `dy₁/dt` of `patchField`. -/
@[simp]
theorem patchField_one (P : CompetitivePatchParams) (t : ℝ) (z : State) :
    patchField P t z 1 =
      z 1 * (P.r₂ t - P.a₂₁ t * z 0 - P.a₂₂ t * z 1) + P.D₂ t * (z 3 - z 1) := rfl

/-- Third component `dx₂/dt` of `patchField`. -/
@[simp]
theorem patchField_two (P : CompetitivePatchParams) (t : ℝ) (z : State) :
    patchField P t z 2 =
      z 2 * (P.s₁ t - P.b₁₁ t * z 2 - P.b₁₂ t * z 3) + P.D₁ t * (z 0 - z 2) := rfl

/-- Fourth component `dy₂/dt` of `patchField`. -/
@[simp]
theorem patchField_three (P : CompetitivePatchParams) (t : ℝ) (z : State) :
    patchField P t z 3 =
      z 3 * (P.s₂ t - P.b₂₁ t * z 2 - P.b₂₂ t * z 3) + P.D₂ t * (z 1 - z 3) := rfl

/-- Adjoint product vector field `(patchField P t z, patchField P t z̃)` on `ℝ⁴ × ℝ⁴`. -/
@[expose] def adjointField (P : CompetitivePatchParams) (t : ℝ) (w : State × State) :
    State × State :=
  (patchField P t w.1, patchField P t w.2)

/-- Definitional unfolding of `adjointField`. -/
theorem adjointField_def (P : CompetitivePatchParams) (t : ℝ) (w : State × State) :
    adjointField P t w = (patchField P t w.1, patchField P t w.2) := rfl

/-- First projection of `adjointField`. -/
@[simp]
theorem adjointField_fst (P : CompetitivePatchParams) (t : ℝ) (w : State × State) :
    (adjointField P t w).1 = patchField P t w.1 := rfl

/-- Second projection of `adjointField`. -/
@[simp]
theorem adjointField_snd (P : CompetitivePatchParams) (t : ℝ) (w : State × State) :
    (adjointField P t w).2 = patchField P t w.2 := rfl

/-- A trajectory `z : ℝ → State` solves the system on an interval `I ⊆ ℝ` within `I`. -/
@[expose] def IsSolutionOn (P : CompetitivePatchParams) (I : Set ℝ) (z : ℝ → State) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt z (patchField P t (z t)) I t

/-- A trajectory `z : ℝ → State` solves the system globally for all `t ∈ ℝ`. -/
@[expose] def IsGlobalSolution (P : CompetitivePatchParams) (z : ℝ → State) : Prop :=
  ∀ t : ℝ, HasDerivAt z (patchField P t (z t)) t

/-- Every global solution restricts to a within-interval solution on any subset `I ⊆ ℝ`. -/
theorem IsGlobalSolution.isSolutionOn {P : CompetitivePatchParams} {z : ℝ → State}
    (hz : IsGlobalSolution P z) (I : Set ℝ) :
    IsSolutionOn P I z :=
  fun t _ ↦ (hz t).hasDerivWithinAt

/-- Joint continuity of `(t, z) ↦ patchField P t z` under `(H_1)`. -/
theorem CompetitivePatchParams.continuous_uncurry_patchField {P : CompetitivePatchParams}
    (hH1 : P.H1) :
    Continuous (Function.uncurry (patchField P)) := by
  rcases hH1 with ⟨_, hr₁, _, hr₂, _, hs₁, _, hs₂, _, ha₁₁, _, ha₁₂, _, ha₂₁, _, ha₂₂,
    _, hb₁₁, _, hb₁₂, _, hb₂₁, _, hb₂₂, _, hD₁, _, hD₂⟩
  have hcr₁ := hr₁.continuous
  have hcr₂ := hr₂.continuous
  have hcs₁ := hs₁.continuous
  have hcs₂ := hs₂.continuous
  have hca₁₁ := ha₁₁.continuous
  have hca₁₂ := ha₁₂.continuous
  have hca₂₁ := ha₂₁.continuous
  have hca₂₂ := ha₂₂.continuous
  have hcb₁₁ := hb₁₁.continuous
  have hcb₁₂ := hb₁₂.continuous
  have hcb₂₁ := hb₂₁.continuous
  have hcb₂₂ := hb₂₂.continuous
  have hcD₁ := hD₁.continuous
  have hcD₂ := hD₂.continuous
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · dsimp [Function.uncurry, patchField]
    fun_prop
  · dsimp [Function.uncurry, patchField]
    fun_prop
  · dsimp [Function.uncurry, patchField]
    fun_prop
  · dsimp [Function.uncurry, patchField]
    fun_prop

end SystemDefs

/-! ### 3. Compact Positive Box `Ω` and Coefficient Conditions -/

section BoxAndConditions

/-- Compact coordinate box `[x₁L, x₁M] × [y₁L, y₁M] × [x₂L, x₂M] × [y₂L, y₂M]` strictly inside
the open positive orthant `(0, ∞)^4`. -/
@[ext]
structure PositiveBox where
  /-- Lower bound `x₁^L > 0` for `x₁`. -/
  x₁L : ℝ
  /-- Upper bound `x₁^M ≥ x₁^L` for `x₁`. -/
  x₁M : ℝ
  /-- Lower bound `y₁^L > 0` for `y₁`. -/
  y₁L : ℝ
  /-- Upper bound `y₁^M ≥ y₁^L` for `y₁`. -/
  y₁M : ℝ
  /-- Lower bound `x₂^L > 0` for `x₂`. -/
  x₂L : ℝ
  /-- Upper bound `x₂^M ≥ x₂^L` for `x₂`. -/
  x₂M : ℝ
  /-- Lower bound `y₂^L > 0` for `y₂`. -/
  y₂L : ℝ
  /-- Upper bound `y₂^M ≥ y₂^L` for `y₂`. -/
  y₂M : ℝ
  /-- Positivity of `x₁L`. -/
  x₁L_pos : 0 < x₁L
  /-- Ordering `x₁L ≤ x₁M`. -/
  x₁L_le : x₁L ≤ x₁M
  /-- Positivity of `y₁L`. -/
  y₁L_pos : 0 < y₁L
  /-- Ordering `y₁L ≤ y₁M`. -/
  y₁L_le : y₁L ≤ y₁M
  /-- Positivity of `x₂L`. -/
  x₂L_pos : 0 < x₂L
  /-- Ordering `x₂L ≤ x₂M`. -/
  x₂L_le : x₂L ≤ x₂M
  /-- Positivity of `y₂L`. -/
  y₂L_pos : 0 < y₂L
  /-- Ordering `y₂L ≤ y₂M`. -/
  y₂L_le : y₂L ≤ y₂M

/-- Subset `Ω ⊆ ℝ⁴` defined by a `PositiveBox`. -/
@[expose] def PositiveBox.toSet (B : PositiveBox) : Set State :=
  {z | z 0 ∈ Set.Icc B.x₁L B.x₁M ∧ z 1 ∈ Set.Icc B.y₁L B.y₁M ∧
       z 2 ∈ Set.Icc B.x₂L B.x₂M ∧ z 3 ∈ Set.Icc B.y₂L B.y₂M}

/-- Definitional membership characterization for `PositiveBox.toSet`. -/
theorem PositiveBox.mem_toSet_iff {B : PositiveBox} {z : State} :
    z ∈ B.toSet ↔
      z 0 ∈ Set.Icc B.x₁L B.x₁M ∧ z 1 ∈ Set.Icc B.y₁L B.y₁M ∧
      z 2 ∈ Set.Icc B.x₂L B.x₂M ∧ z 3 ∈ Set.Icc B.y₂L B.y₂M :=
  Iff.rfl

/-- Every state in `B.toSet` lies in the open positive orthant `(0, ∞)^4`. -/
theorem PositiveBox.toSet_subset_posOrthant (B : PositiveBox) : B.toSet ⊆ posOrthant := by
  intro z hz i
  rcases hz with ⟨hx₁, hy₁, hx₂, hy₂⟩
  fin_cases i
  · exact B.x₁L_pos.trans_le hx₁.1
  · exact B.y₁L_pos.trans_le hy₁.1
  · exact B.x₂L_pos.trans_le hx₂.1
  · exact B.y₂L_pos.trans_le hy₂.1

/-- The lower-left corner `(x₁L, y₁L, x₂L, y₂L)` belongs to `B.toSet`. -/
theorem PositiveBox.lowerCorner_mem (B : PositiveBox) :
    ![B.x₁L, B.y₁L, B.x₂L, B.y₂L] ∈ B.toSet := by
  simp [PositiveBox.mem_toSet_iff, B.x₁L_le, B.y₁L_le, B.x₂L_le, B.y₂L_le]

/-- `B.toSet` is nonempty. -/
theorem PositiveBox.nonempty_toSet (B : PositiveBox) : B.toSet.Nonempty :=
  ⟨![B.x₁L, B.y₁L, B.x₂L, B.y₂L], B.lowerCorner_mem⟩

/-- `B.toSet` is convex. -/
theorem PositiveBox.convex_toSet (B : PositiveBox) : Convex ℝ B.toSet := by
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨hu0, hu1, hu2, hu3⟩
  rcases hv with ⟨hv0, hv1, hv2, hv3⟩
  exact ⟨convex_Icc B.x₁L B.x₁M hu0 hv0 ha hb hab,
    convex_Icc B.y₁L B.y₁M hu1 hv1 ha hb hab,
    convex_Icc B.x₂L B.x₂M hu2 hv2 ha hb hab,
    convex_Icc B.y₂L B.y₂M hu3 hv3 ha hb hab⟩

/-- `B.toSet` is compact in `State = Fin 4 → ℝ`. -/
theorem PositiveBox.isCompact_toSet (B : PositiveBox) : IsCompact B.toSet := by
  let box : Set State := Set.pi Set.univ fun i : Fin 4 ↦
    match i with
    | 0 => Set.Icc B.x₁L B.x₁M
    | 1 => Set.Icc B.y₁L B.y₁M
    | 2 => Set.Icc B.x₂L B.x₂M
    | 3 => Set.Icc B.y₂L B.y₂M
  have hcomp : IsCompact box := by
    refine isCompact_univ_pi fun i ↦ ?_
    fin_cases i <;> exact isCompact_Icc
  have heq : B.toSet = box := by
    ext z
    simp [PositiveBox.mem_toSet_iff, box, Fin.forall_fin_succ]
  rw [heq]
  exact hcomp

/-- Minimum lower coordinate bound `min(x₁L, y₁L, x₂L, y₂L)` of a `PositiveBox`. -/
@[expose] def PositiveBox.minLower (B : PositiveBox) : ℝ :=
  min (min B.x₁L B.y₁L) (min B.x₂L B.y₂L)

/-- `B.minLower` is strictly positive. -/
theorem PositiveBox.minLower_pos (B : PositiveBox) : 0 < B.minLower := by
  simp [PositiveBox.minLower, B.x₁L_pos, B.y₁L_pos, B.x₂L_pos, B.y₂L_pos]

/-- Each coordinate of any state in `B.toSet` is bounded below by `B.minLower`. -/
theorem PositiveBox.minLower_le_of_mem {B : PositiveBox} {z : State} (hz : z ∈ B.toSet)
    (i : Fin 4) :
    B.minLower ≤ z i := by
  rcases hz with ⟨hx₁, hy₁, hx₂, hy₂⟩
  dsimp [PositiveBox.minLower]
  fin_cases i
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans hx₁.1
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans hy₁.1
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans hx₂.1
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans hy₂.1

/-- Forward positive invariance of a set `S ⊆ State` for trajectories starting at any `t₀ ∈ ℝ`. -/
@[expose] def CompetitivePatchParams.IsPositivelyInvariantOn (P : CompetitivePatchParams)
    (S : Set State) : Prop :=
  ∀ t₀ z₀, z₀ ∈ S → ∀ z : ℝ → State, z t₀ = z₀ → IsSolutionOn P (Set.Ici t₀) z →
    ∀ t ≥ t₀, z t ∈ S

/-- Global forward attraction of all positive-initial-value trajectories into `S ⊆ State`. -/
@[expose] def CompetitivePatchParams.IsAttractingSet (P : CompetitivePatchParams) (S : Set State) :
    Prop :=
  ∀ z₀ ∈ posOrthant, ∀ z : ℝ → State, z 0 = z₀ → IsSolutionOn P (Set.Ici 0) z →
    ∃ T ≥ 0, ∀ t ≥ T, z t ∈ S

/-- Sharp diagonal-dominance inequalities on `B`:
`a₁₁^L > a₂₁^M + D₁^M / x₂^L`, `b₁₁^L > b₂₁^M + D₁^M / x₁^L`,
`a₂₂^L > a₁₂^M + D₂^M / y₂^L`, `b₂₂^L > b₁₂^M + D₂^M / y₁^L`. -/
@[expose] noncomputable def CompetitivePatchParams.IsDiagonalDominantOn
    (P : CompetitivePatchParams) (B : PositiveBox) : Prop :=
  infNonneg P.a₁₁ > supNonneg P.a₂₁ + supNonneg P.D₁ / B.x₂L ∧
  infNonneg P.b₁₁ > supNonneg P.b₂₁ + supNonneg P.D₁ / B.x₁L ∧
  infNonneg P.a₂₂ > supNonneg P.a₁₂ + supNonneg P.D₂ / B.y₂L ∧
  infNonneg P.b₂₂ > supNonneg P.b₁₂ + supNonneg P.D₂ / B.y₁L

/-- Unfolding equivalence for `CompetitivePatchParams.IsDiagonalDominantOn`. -/
theorem CompetitivePatchParams.IsDiagonalDominantOn_iff
    (P : CompetitivePatchParams) (B : PositiveBox) :
    P.IsDiagonalDominantOn B ↔
      infNonneg P.a₁₁ > supNonneg P.a₂₁ + supNonneg P.D₁ / B.x₂L ∧
      infNonneg P.b₁₁ > supNonneg P.b₂₁ + supNonneg P.D₁ / B.x₁L ∧
      infNonneg P.a₂₂ > supNonneg P.a₁₂ + supNonneg P.D₂ / B.y₂L ∧
      infNonneg P.b₂₂ > supNonneg P.b₁₂ + supNonneg P.D₂ / B.y₁L :=
  Iff.rfl

/-- Printed sum inequalities from the source manuscript:
`a₁₁^L + a₂₁^L > D₁^M / x₂^L`, `b₁₁^L + b₂₁^L > D₁^M / x₁^L`,
`a₁₂^L + a₂₂^L > D₂^M / y₂^L`, `b₁₂^L + b₂₂^L > D₂^M / y₁^L`. -/
@[expose] noncomputable def CompetitivePatchParams.IsPrintedConditionOn
    (P : CompetitivePatchParams) (B : PositiveBox) : Prop :=
  infNonneg P.a₁₁ + infNonneg P.a₂₁ > supNonneg P.D₁ / B.x₂L ∧
  infNonneg P.b₁₁ + infNonneg P.b₂₁ > supNonneg P.D₁ / B.x₁L ∧
  infNonneg P.a₁₂ + infNonneg P.a₂₂ > supNonneg P.D₂ / B.y₂L ∧
  infNonneg P.b₁₂ + infNonneg P.b₂₂ > supNonneg P.D₂ / B.y₁L

/-- Unfolding equivalence for `CompetitivePatchParams.IsPrintedConditionOn`. -/
theorem CompetitivePatchParams.IsPrintedConditionOn_iff
    (P : CompetitivePatchParams) (B : PositiveBox) :
    P.IsPrintedConditionOn B ↔
      infNonneg P.a₁₁ + infNonneg P.a₂₁ > supNonneg P.D₁ / B.x₂L ∧
      infNonneg P.b₁₁ + infNonneg P.b₂₁ > supNonneg P.D₁ / B.x₁L ∧
      infNonneg P.a₁₂ + infNonneg P.a₂₂ > supNonneg P.D₂ / B.y₂L ∧
      infNonneg P.b₁₂ + infNonneg P.b₂₂ > supNonneg P.D₂ / B.y₁L :=
  Iff.rfl

/-- Every diagonal-dominant parameter family satisfies the weaker printed sum inequalities
whenever `a₂₁, b₂₁, a₁₂, b₁₂` are nonnegative almost periodic functions. -/
theorem CompetitivePatchParams.IsDiagonalDominantOn.isPrintedConditionOn
    {P : CompetitivePatchParams} {B : PositiveBox} (hH1 : P.H1)
    (hdiag : P.IsDiagonalDominantOn B) :
    P.IsPrintedConditionOn B := by
  rcases hH1 with ⟨_, _, _, _, _, _, _, _, _, _, ha₁₂_nn, ha₁₂_ap,
    ha₂₁_nn, ha₂₁_ap, _, _, _, _, hb₁₂_nn, hb₁₂_ap, hb₂₁_nn, hb₂₁_ap, _, _, _, _, _, _⟩
  rcases hdiag with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := infNonneg_nonneg (fun t _ ↦ ha₂₁_nn t)
    have := infNonneg_le_supNonneg_of_isAlmostPeriodic ha₂₁_ap
    linarith
  · have := infNonneg_nonneg (fun t _ ↦ hb₂₁_nn t)
    have := infNonneg_le_supNonneg_of_isAlmostPeriodic hb₂₁_ap
    linarith
  · have := infNonneg_nonneg (fun t _ ↦ ha₁₂_nn t)
    have := infNonneg_le_supNonneg_of_isAlmostPeriodic ha₁₂_ap
    linarith
  · have := infNonneg_nonneg (fun t _ ↦ hb₁₂_nn t)
    have := infNonneg_le_supNonneg_of_isAlmostPeriodic hb₁₂_ap
    linarith

end BoxAndConditions

end Papers.arxiv_1303_4807
