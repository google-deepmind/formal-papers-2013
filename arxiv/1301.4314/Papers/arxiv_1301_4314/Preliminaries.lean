module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jianbing Cao and Yifeng Xue,
"Perturbation analysis for the generalized inverses with prescribed idempotents in Banach
algebras", arXiv:1301.4314 (v1), https://arxiv.org/abs/1301.4314.
Original paper copyright (c) 2013 Jianbing Cao and Yifeng Xue, licensed under Creative Commons
Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Preliminaries on Prescribed-Idempotent Generalized Inverses and Subspace Gaps

This module formalizes the algebraic and analytic preliminaries for `arXiv:1301.4314v1` (Sections 1
and 2, plus the $(1, 5)$-inverse and generalized condition number used in Section 4):

1. **One-sided multiplier kernels and ranges (`namespace Ring`)**: `Ring.rightKer`,
   `Ring.rightRange`, `Ring.leftKer`, `Ring.leftRange`, scalar-ring independence, mapped-range
   identities, unit invariance, Peirce decompositions, closedness, and idempotent characterizations.
2. **Prescribed-idempotent and $(1, 5)$-inverses (`namespace Ring`)**: $(p, q)$-outer,
   $(p, q)$-generalized, $(p, q, l)$-outer, and $(p, q, l)$-generalized inverses with unconditional
   uniqueness, subsumption, Peirce/direct-sum `List.TFAE` characterizations, monoid
   $(1, 5)$-inverses and group-inverse bridges, and `Ring.pqlConditionNumber`.
3. **Kato's directed and symmetric subspace gaps (`namespace Submodule`)**: `Submodule.directedGap`
   and `Submodule.subspaceGap`, vanishing criteria on closed subspaces, symmetry, $[0, 1]$ bounds,
   homogeneous infimum-distance inequalities, and approximate-realizer witnesses.

## Main declarations

- `Ring.rightKer`, `Ring.rightRange`, `Ring.leftKer`, `Ring.leftRange`,
  `IsIdempotentElem.isCompl_rightKer_rightRange`, `IsIdempotentElem.isCompl_leftKer_leftRange`,
  `IsIdempotentElem.rightKer_eq_rightRange_one_sub`,
  `IsIdempotentElem.mul_eq_self_iff_rightRange_le`,
  `IsIdempotentElem.mul_right_eq_self_iff_rightKer_le`.
- `Ring.IsPQOuterInverse`, `Ring.IsPQGenInverse`, `Ring.IsPQLOuterInverse`, `Ring.IsPQLGenInverse`,
  `Ring.pqOuterInverse`, `Ring.pqGenInverse`, `Ring.pqlOuterInverse`, `Ring.pqlGenInverse`,
  `Ring.IsOneFiveInverse`, `Ring.oneFiveInverse`, `Ring.pqlConditionNumber`.
- `Ring.hasPQLOuterInverse_tfae`, `Ring.isPQLOuterInverse_iff_peirce_eqns`,
  `Ring.hasPQLGenInverse_tfae`, `Ring.hasPQLGenInverse_iff_hasPQLOuterInverse_and_inf_eq_bot`.
- `Submodule.directedGap`, `Submodule.subspaceGap`, `Submodule.directedGap_eq_zero_iff`,
  `Submodule.subspaceGap_eq_zero_iff`, `Submodule.infDist_le_directedGap_mul_norm`.

## Source correspondence

- `main.tex` (`arXiv:1301.4314v1`):
  - Section 1 (lines 69–76): `Ring.IsPQOuterInverse`, `Ring.pqOuterInverse`,
    `Ring.IsPQOuterInverse.unique`, `Ring.IsPQGenInverse`, `Ring.pqGenInverse`,
    `Ring.IsPQGenInverse.unique`.
  - Definition 1.1 (`\label{mdef1.2}`, lines 83–91): `Ring.IsPQLOuterInverse`,
    `Ring.pqlOuterInverse`, `Ring.IsPQLOuterInverse.unique`, `Ring.IsPQLGenInverse`,
    `Ring.pqlGenInverse`, `Ring.IsPQLGenInverse.unique`.
  - Section 2 (lines 122–127): `Ring.rightKer`, `Ring.rightRange`, `Ring.leftKer`,
    `Ring.leftRange`, `IsIdempotentElem.isCompl_rightKer_rightRange`,
    `IsIdempotentElem.isCompl_leftKer_leftRange`.
  - Lemma 2.1 (`\label{mlem1.1}`, lines 130–137): `IsIdempotentElem.isClosed_rightKer`,
    `IsIdempotentElem.isClosed_rightRange`, `IsIdempotentElem.rightKer_eq_rightRange_one_sub`,
    `Ring.mul_mem_rightRange_of_mem`, `IsIdempotentElem.mul_eq_self_iff_rightRange_le`,
    `IsIdempotentElem.mul_eq_self_iff_leftKer_le`,
    `IsIdempotentElem.mul_right_eq_self_iff_rightKer_le`,
    `IsIdempotentElem.mul_right_eq_self_iff_leftRange_le`.
  - Lemma 2.2 (`\label{mlem1.3}`, lines 144–154): `Ring.hasPQLOuterInverse_tfae`,
    `Ring.hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl`,
    `Ring.isPQLOuterInverse_iff_peirce_eqns`.
  - Lemma 2.3 (`\label{mlem1.4}`, lines 159–169): `Ring.hasPQLGenInverse_tfae`,
    `Ring.hasPQLGenInverse_iff_isCompl`,
    `Ring.hasPQLGenInverse_iff_hasPQLOuterInverse_and_inf_eq_bot`.
  - Proposition 2.4 (`\label{2P1}`, lines 171–188): `Submodule.directedGap`,
    `Submodule.subspaceGap`, `Submodule.directedGap_eq_zero_iff`,
    `Submodule.subspaceGap_eq_zero_iff`, `Submodule.subspaceGap_comm`,
    `Submodule.directedGap_nonneg`, `Submodule.directedGap_le_one`,
    `Submodule.subspaceGap_nonneg`, `Submodule.subspaceGap_le_one`.
  - Section 4 (lines 432–433, 565–574): `Ring.pqlConditionNumber`, `Ring.IsOneFiveInverse`,
    `Ring.HasOneFiveInverse`, `Ring.oneFiveInverse`.
-/

@[expose] public section

namespace Papers.arxiv_1301_4314

namespace Ring

/-! ### 1. Kernel and range submodules of left and right multipliers -/

section KerRangeDefs

variable (𝕜 : Type*) {A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Right kernel $K_r(a) = \{x \in A \mid a x = 0\}$ as a `Submodule 𝕜 A`. -/
def rightKer (a : A) : Submodule 𝕜 A := LinearMap.ker (LinearMap.mulLeft 𝕜 a)
lemma rightKer_def (a : A) : rightKer 𝕜 a = LinearMap.ker (LinearMap.mulLeft 𝕜 a) := rfl
/-- Right range $R_r(a) = \{a x \mid x \in A\}$ as a `Submodule 𝕜 A`. -/
def rightRange (a : A) : Submodule 𝕜 A := LinearMap.range (LinearMap.mulLeft 𝕜 a)
lemma rightRange_def (a : A) : rightRange 𝕜 a = LinearMap.range (LinearMap.mulLeft 𝕜 a) := rfl
/-- Left kernel $K_l(a) = \{x \in A \mid x a = 0\}$ as a `Submodule 𝕜 A`. -/
def leftKer (a : A) : Submodule 𝕜 A := LinearMap.ker (LinearMap.mulRight 𝕜 a)
lemma leftKer_def (a : A) : leftKer 𝕜 a = LinearMap.ker (LinearMap.mulRight 𝕜 a) := rfl
/-- Left range $R_l(a) = \{x a \mid x \in A\}$ as a `Submodule 𝕜 A`. -/
def leftRange (a : A) : Submodule 𝕜 A := LinearMap.range (LinearMap.mulRight 𝕜 a)
lemma leftRange_def (a : A) : leftRange 𝕜 a = LinearMap.range (LinearMap.mulRight 𝕜 a) := rfl

end KerRangeDefs

section KerRangeAlgebraic

variable {𝕜 A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]

@[simp, grind =] theorem mem_rightKer_iff {a x : A} : x ∈ rightKer 𝕜 a ↔ a * x = 0 := Iff.rfl
@[simp, grind =] theorem mem_rightRange_iff {a x : A} :
    x ∈ rightRange 𝕜 a ↔ ∃ y : A, a * y = x := Iff.rfl
@[simp, grind =] theorem mem_leftKer_iff {a x : A} : x ∈ leftKer 𝕜 a ↔ x * a = 0 := Iff.rfl
@[simp, grind =] theorem mem_leftRange_iff {a x : A} :
    x ∈ leftRange 𝕜 a ↔ ∃ y : A, y * a = x := Iff.rfl

@[simp, grind =] theorem rightKer_zero : rightKer 𝕜 (0 : A) = ⊤ := by ext x; simp
@[simp, grind =] theorem rightRange_zero : rightRange 𝕜 (0 : A) = ⊥ := by ext x; simp [eq_comm]
@[simp, grind =] theorem rightKer_one : rightKer 𝕜 (1 : A) = ⊥ := by ext x; simp
@[simp, grind =] theorem rightRange_one : rightRange 𝕜 (1 : A) = ⊤ := by ext x; simp
@[simp, grind =] theorem leftKer_zero : leftKer 𝕜 (0 : A) = ⊤ := by ext x; simp
@[simp, grind =] theorem leftRange_zero : leftRange 𝕜 (0 : A) = ⊥ := by ext x; simp [eq_comm]
@[simp, grind =] theorem leftKer_one : leftKer 𝕜 (1 : A) = ⊥ := by ext x; simp
@[simp, grind =] theorem leftRange_one : leftRange 𝕜 (1 : A) = ⊤ := by ext x; simp
/-- Every element $a$ belongs to its own right range `rightRange 𝕜 a`. -/
theorem self_mem_rightRange (a : A) : a ∈ rightRange 𝕜 a := ⟨1, mul_one a⟩
/-- Every element $a$ belongs to its own left range `leftRange 𝕜 a`. -/
theorem self_mem_leftRange (a : A) : a ∈ leftRange 𝕜 a := ⟨1, one_mul a⟩
/-- Every right multiple $a x$ belongs to `rightRange 𝕜 a`. -/
theorem mul_mem_rightRange (a x : A) : a * x ∈ rightRange 𝕜 a := ⟨x, rfl⟩
/-- Every left multiple $x a$ belongs to `leftRange 𝕜 a`. -/
theorem mul_mem_leftRange (x a : A) : x * a ∈ leftRange 𝕜 a := ⟨x, rfl⟩

/-- Right-ideal stability of `rightRange`: $R_r(p) A \subseteq R_r(p)$. -/
theorem mul_mem_rightRange_of_mem {p y : A} (hy : y ∈ rightRange 𝕜 p) (z : A) :
    y * z ∈ rightRange 𝕜 p := by
  rcases mem_rightRange_iff.mp hy with ⟨w, rfl⟩
  exact mem_rightRange_iff.mpr ⟨w * z, (mul_assoc p w z).symm⟩
/-- Left-ideal stability of `leftRange`: $A R_l(p) \subseteq R_l(p)$. -/
theorem mul_mem_leftRange_of_mem {p y : A} (hy : y ∈ leftRange 𝕜 p) (z : A) :
    z * y ∈ leftRange 𝕜 p := by
  rcases mem_leftRange_iff.mp hy with ⟨w, rfl⟩
  exact mem_leftRange_iff.mpr ⟨z * w, mul_assoc z w p⟩

/-- Monotonicity of `rightRange` under right multiplication: $R_r(a b) \le R_r(a)$. -/
theorem rightRange_mul_le (a b : A) : rightRange 𝕜 (a * b) ≤ rightRange 𝕜 a := fun _ hx ↦ by
  rcases mem_rightRange_iff.mp hx with ⟨y, rfl⟩
  exact mem_rightRange_iff.mpr ⟨b * y, (mul_assoc a b y).symm⟩
/-- Monotonicity of `leftRange` under left multiplication: $R_l(a b) \le R_l(b)$. -/
theorem leftRange_mul_le (a b : A) : leftRange 𝕜 (a * b) ≤ leftRange 𝕜 b := fun _ hx ↦ by
  rcases mem_leftRange_iff.mp hx with ⟨y, rfl⟩
  exact mem_leftRange_iff.mpr ⟨y * a, mul_assoc y a b⟩
/-- Monotonicity of `rightKer` under left multiplication: $K_r(b) \le K_r(a b)$. -/
theorem rightKer_le_rightKer_mul (a b : A) : rightKer 𝕜 b ≤ rightKer 𝕜 (a * b) := fun _ hx ↦ by
  rw [mem_rightKer_iff] at hx ⊢; rw [mul_assoc, hx, mul_zero]
/-- Monotonicity of `leftKer` under right multiplication: $K_l(a) \le K_l(a b)$. -/
theorem leftKer_le_leftKer_mul (a b : A) : leftKer 𝕜 a ≤ leftKer 𝕜 (a * b) := fun _ hx ↦ by
  rw [mem_leftKer_iff] at hx ⊢; rw [← mul_assoc, hx, zero_mul]

theorem rightKer_le_iff {a b : A} :
    rightKer 𝕜 a ≤ rightKer 𝕜 b ↔ ∀ x : A, a * x = 0 → b * x = 0 := Iff.rfl
theorem rightKer_eq_iff {a b : A} :
    rightKer 𝕜 a = rightKer 𝕜 b ↔ ∀ x : A, a * x = 0 ↔ b * x = 0 := SetLike.ext_iff
theorem rightRange_le_iff {a b : A} :
    rightRange 𝕜 a ≤ rightRange 𝕜 b ↔ ∃ c : A, b * c = a :=
  ⟨fun h ↦ mem_rightRange_iff.mp (h (self_mem_rightRange a)), fun ⟨c, hc⟩ _ hx ↦ by
    rcases mem_rightRange_iff.mp hx with ⟨y, rfl⟩
    exact mem_rightRange_iff.mpr ⟨c * y, by rw [← mul_assoc, hc]⟩⟩
theorem rightRange_eq_iff {a b : A} :
    rightRange 𝕜 a = rightRange 𝕜 b ↔ (∃ c : A, b * c = a) ∧ (∃ d : A, a * d = b) := by
  rw [le_antisymm_iff, rightRange_le_iff, rightRange_le_iff]
theorem leftKer_le_iff {a b : A} :
    leftKer 𝕜 a ≤ leftKer 𝕜 b ↔ ∀ x : A, x * a = 0 → x * b = 0 := Iff.rfl
theorem leftKer_eq_iff {a b : A} :
    leftKer 𝕜 a = leftKer 𝕜 b ↔ ∀ x : A, x * a = 0 ↔ x * b = 0 := SetLike.ext_iff
theorem leftRange_le_iff {a b : A} :
    leftRange 𝕜 a ≤ leftRange 𝕜 b ↔ ∃ c : A, c * b = a :=
  ⟨fun h ↦ mem_leftRange_iff.mp (h (self_mem_leftRange a)), fun ⟨c, hc⟩ _ hx ↦ by
    rcases mem_leftRange_iff.mp hx with ⟨y, rfl⟩
    exact mem_leftRange_iff.mpr ⟨y * c, by rw [mul_assoc, hc]⟩⟩
theorem leftRange_eq_iff {a b : A} :
    leftRange 𝕜 a = leftRange 𝕜 b ↔ (∃ c : A, c * b = a) ∧ (∃ d : A, d * a = b) := by
  rw [le_antisymm_iff, leftRange_le_iff, leftRange_le_iff]
theorem rightKer_eq_rightRange_iff {a b : A} :
    rightKer 𝕜 a = rightRange 𝕜 b ↔ ∀ x : A, a * x = 0 ↔ ∃ y : A, b * y = x := SetLike.ext_iff
theorem leftKer_eq_leftRange_iff {a b : A} :
    leftKer 𝕜 a = leftRange 𝕜 b ↔ ∀ x : A, x * a = 0 ↔ ∃ y : A, y * b = x := SetLike.ext_iff

/-- Pushing `rightRange 𝕜 b` along left multiplication by $a$ yields `rightRange 𝕜 (a * b)`. -/
theorem map_mulLeft_rightRange (a b : A) :
    (rightRange 𝕜 b).map (LinearMap.mulLeft 𝕜 a) = rightRange 𝕜 (a * b) := by
  ext x; simp only [Submodule.mem_map, mem_rightRange_iff, LinearMap.mulLeft_apply]
  refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨b * z, ⟨z, rfl⟩, by rw [← mul_assoc, hz]⟩⟩
  rintro ⟨y, ⟨z, rfl⟩, rfl⟩
  exact ⟨z, mul_assoc a b z⟩
/-- Pushing `leftRange 𝕜 b` along right multiplication by $a$ yields `leftRange 𝕜 (b * a)`. -/
theorem map_mulRight_leftRange (a b : A) :
    (leftRange 𝕜 b).map (LinearMap.mulRight 𝕜 a) = leftRange 𝕜 (b * a) := by
  ext x; simp only [Submodule.mem_map, mem_leftRange_iff, LinearMap.mulRight_apply]
  refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨z * b, ⟨z, rfl⟩, by rw [mul_assoc, hz]⟩⟩
  rintro ⟨y, ⟨z, rfl⟩, rfl⟩
  exact ⟨z, (mul_assoc z b a).symm⟩

/-- Right multiplication by a unit preserves `rightRange`: $R_r(a u) = R_r(a)$. -/
theorem rightRange_mul_of_isUnit {a u : A} (hu : IsUnit u) :
    rightRange 𝕜 (a * u) = rightRange 𝕜 a := by
  rcases hu with ⟨u, rfl⟩
  exact le_antisymm (rightRange_mul_le a (u : A))
    (rightRange_le_iff.mpr ⟨↑u⁻¹, by rw [mul_assoc, Units.mul_inv, mul_one]⟩)
/-- Left multiplication by a unit preserves `leftRange`: $R_l(u a) = R_l(a)$. -/
theorem leftRange_mul_of_isUnit {u a : A} (hu : IsUnit u) :
    leftRange 𝕜 (u * a) = leftRange 𝕜 a := by
  rcases hu with ⟨u, rfl⟩
  exact le_antisymm (leftRange_mul_le (u : A) a)
    (leftRange_le_iff.mpr ⟨↑u⁻¹, by rw [← mul_assoc, Units.inv_mul, one_mul]⟩)
/-- Left multiplication by a unit preserves `rightKer`: $K_r(u a) = K_r(a)$. -/
theorem rightKer_mul_of_isUnit {u a : A} (hu : IsUnit u) :
    rightKer 𝕜 (u * a) = rightKer 𝕜 a := by
  rcases hu with ⟨u, rfl⟩; ext x; simp [mul_assoc]
/-- Right multiplication by a unit preserves `leftKer`: $K_l(a u) = K_l(a)$. -/
theorem leftKer_mul_of_isUnit {a u : A} (hu : IsUnit u) :
    leftKer 𝕜 (a * u) = leftKer 𝕜 a := by
  rcases hu with ⟨u, rfl⟩; ext x; simp [← mul_assoc]
/-- Pulling `rightKer 𝕜 a` back along left multiplication by $b$ yields `rightKer 𝕜 (a * b)`. -/
theorem comap_mulLeft_rightKer (a b : A) :
    (rightKer 𝕜 a).comap (LinearMap.mulLeft 𝕜 b) = rightKer 𝕜 (a * b) := by
  ext x; simp [mul_assoc]

end KerRangeAlgebraic

section KerRangeScalarChange

variable (𝕜 𝕜' : Type*) {A : Type*} [CommSemiring 𝕜] [CommSemiring 𝕜'] [Ring A]
  [Algebra 𝕜 A] [Algebra 𝕜' A]

theorem rightKer_le_iff_rightKer {a b : A} :
    rightKer 𝕜 a ≤ rightKer 𝕜 b ↔ rightKer 𝕜' a ≤ rightKer 𝕜' b :=
  rightKer_le_iff.trans rightKer_le_iff.symm
theorem rightKer_eq_iff_rightKer {a b : A} :
    rightKer 𝕜 a = rightKer 𝕜 b ↔ rightKer 𝕜' a = rightKer 𝕜' b :=
  rightKer_eq_iff.trans rightKer_eq_iff.symm
theorem rightRange_le_iff_rightRange {a b : A} :
    rightRange 𝕜 a ≤ rightRange 𝕜 b ↔ rightRange 𝕜' a ≤ rightRange 𝕜' b :=
  rightRange_le_iff.trans rightRange_le_iff.symm
theorem rightRange_eq_iff_rightRange {a b : A} :
    rightRange 𝕜 a = rightRange 𝕜 b ↔ rightRange 𝕜' a = rightRange 𝕜' b :=
  rightRange_eq_iff.trans rightRange_eq_iff.symm
theorem leftKer_le_iff_leftKer {a b : A} :
    leftKer 𝕜 a ≤ leftKer 𝕜 b ↔ leftKer 𝕜' a ≤ leftKer 𝕜' b :=
  leftKer_le_iff.trans leftKer_le_iff.symm
theorem leftKer_eq_iff_leftKer {a b : A} :
    leftKer 𝕜 a = leftKer 𝕜 b ↔ leftKer 𝕜' a = leftKer 𝕜' b :=
  leftKer_eq_iff.trans leftKer_eq_iff.symm
theorem leftRange_le_iff_leftRange {a b : A} :
    leftRange 𝕜 a ≤ leftRange 𝕜 b ↔ leftRange 𝕜' a ≤ leftRange 𝕜' b :=
  leftRange_le_iff.trans leftRange_le_iff.symm
theorem leftRange_eq_iff_leftRange {a b : A} :
    leftRange 𝕜 a = leftRange 𝕜 b ↔ leftRange 𝕜' a = leftRange 𝕜' b :=
  leftRange_eq_iff.trans leftRange_eq_iff.symm
theorem rightKer_eq_rightRange_iff_scalar {a b : A} :
    rightKer 𝕜 a = rightRange 𝕜 b ↔ rightKer 𝕜' a = rightRange 𝕜' b :=
  rightKer_eq_rightRange_iff.trans rightKer_eq_rightRange_iff.symm
theorem leftKer_eq_leftRange_iff_scalar {a b : A} :
    leftKer 𝕜 a = leftRange 𝕜 b ↔ leftKer 𝕜' a = leftRange 𝕜' b :=
  leftKer_eq_leftRange_iff.trans leftKer_eq_leftRange_iff.symm

end KerRangeScalarChange

section KerRangeTopological

variable {𝕜 A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]
  [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

/-- In a Hausdorff topological ring, `rightKer 𝕜 a` is closed for every $a \in A$. -/
theorem isClosed_rightKer (a : A) : IsClosed (rightKer 𝕜 a : Set A) :=
  isClosed_singleton.preimage (continuous_const_mul a)
/-- In a Hausdorff topological ring, `leftKer 𝕜 a` is closed for every $a \in A$. -/
theorem isClosed_leftKer (a : A) : IsClosed (leftKer 𝕜 a : Set A) :=
  isClosed_singleton.preimage (continuous_mul_const a)

end KerRangeTopological

end Ring

section KerRangeIdempotentAndInner

open Papers.arxiv_1301_4314.Ring

variable {𝕜 A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]

/-- If $y$ is an inner inverse of $a$, then $R_r(a y) = R_r(a)$. -/
theorem IsInnerInverse.rightRange_mul_right {a y : A} (h : IsInnerInverse a y) :
    rightRange 𝕜 (a * y) = rightRange 𝕜 a :=
  le_antisymm (rightRange_mul_le a y) (rightRange_le_iff.mpr ⟨a, h.eq⟩)
/-- If $y$ is an inner inverse of $a$, then $R_l(y a) = R_l(a)$. -/
theorem IsInnerInverse.leftRange_mul_left {a y : A} (h : IsInnerInverse a y) :
    leftRange 𝕜 (y * a) = leftRange 𝕜 a :=
  le_antisymm (leftRange_mul_le y a) (leftRange_le_iff.mpr ⟨a, (mul_assoc a y a).symm.trans h.eq⟩)
/-- If $y$ is an inner inverse of $a$, then $K_r(y a) = K_r(a)$. -/
theorem IsInnerInverse.rightKer_mul_left {a y : A} (h : IsInnerInverse a y) :
    rightKer 𝕜 (y * a) = rightKer 𝕜 a := by
  refine le_antisymm (fun x hx ↦ ?_) (rightKer_le_rightKer_mul y a)
  rw [mem_rightKer_iff] at hx ⊢
  calc a * x = (a * y * a) * x := by rw [h.eq]
    _ = a * (y * a * x) := by simp only [mul_assoc]
    _ = 0 := by rw [hx, mul_zero]
/-- If $y$ is an inner inverse of $a$, then $K_l(a y) = K_l(a)$. -/
theorem IsInnerInverse.leftKer_mul_right {a y : A} (h : IsInnerInverse a y) :
    leftKer 𝕜 (a * y) = leftKer 𝕜 a := by
  refine le_antisymm (fun x hx ↦ ?_) (leftKer_le_leftKer_mul a y)
  rw [mem_leftKer_iff] at hx ⊢
  calc x * a = x * (a * y * a) := by rw [h.eq]
    _ = (x * (a * y)) * a := by simp only [mul_assoc]
    _ = 0 := by rw [hx, zero_mul]

/-- Fixed-point characterization of `rightRange` for an idempotent: $x \in R_r(p) \iff p x = x$. -/
theorem IsIdempotentElem.mem_rightRange_iff {p x : A} (hp : IsIdempotentElem p) :
    x ∈ rightRange 𝕜 p ↔ p * x = x := by
  rw [Ring.mem_rightRange_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, ← mul_assoc, hp.eq], fun h ↦ ⟨x, h⟩⟩
/-- Fixed-point characterization of `leftRange` for an idempotent: $x \in R_l(p) \iff x p = x$. -/
theorem IsIdempotentElem.mem_leftRange_iff {p x : A} (hp : IsIdempotentElem p) :
    x ∈ leftRange 𝕜 p ↔ x * p = x := by
  rw [Ring.mem_leftRange_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, mul_assoc, hp.eq], fun h ↦ ⟨x, h⟩⟩

/-- For an idempotent $p \in A$, $K_r(p) = R_r(1 - p)$. -/
theorem IsIdempotentElem.rightKer_eq_rightRange_one_sub {p : A} (hp : IsIdempotentElem p) :
    rightKer 𝕜 p = rightRange 𝕜 (1 - p) := by
  ext x; rw [mem_rightKer_iff, IsIdempotentElem.mem_rightRange_iff hp.one_sub, sub_mul, one_mul,
    sub_eq_self]
/-- For an idempotent $p \in A$, $R_r(p) = K_r(1 - p)$. -/
theorem IsIdempotentElem.rightRange_eq_rightKer_one_sub {p : A} (hp : IsIdempotentElem p) :
    rightRange 𝕜 p = rightKer 𝕜 (1 - p) := by
  simpa only [sub_sub_cancel] using
    (IsIdempotentElem.rightKer_eq_rightRange_one_sub (𝕜 := 𝕜) hp.one_sub).symm
/-- For an idempotent $p \in A$, $K_l(p) = R_l(1 - p)$. -/
theorem IsIdempotentElem.leftKer_eq_leftRange_one_sub {p : A} (hp : IsIdempotentElem p) :
    leftKer 𝕜 p = leftRange 𝕜 (1 - p) := by
  ext x; rw [mem_leftKer_iff, IsIdempotentElem.mem_leftRange_iff hp.one_sub, mul_sub, mul_one,
    sub_eq_self]
/-- For an idempotent $p \in A$, $R_l(p) = K_l(1 - p)$. -/
theorem IsIdempotentElem.leftRange_eq_leftKer_one_sub {p : A} (hp : IsIdempotentElem p) :
    leftRange 𝕜 p = leftKer 𝕜 (1 - p) := by
  simpa only [sub_sub_cancel] using
    (IsIdempotentElem.leftKer_eq_leftRange_one_sub (𝕜 := 𝕜) hp.one_sub).symm

/-- Peirce direct-sum decomposition $A = K_r(p) \dotplus R_r(p)$ for an idempotent $p \in A$. -/
theorem IsIdempotentElem.isCompl_rightKer_rightRange {p : A} (hp : IsIdempotentElem p) :
    IsCompl (rightKer 𝕜 p) (rightRange 𝕜 p) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxk hxr ↦ ?_,
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · rw [mem_rightKer_iff] at hxk
    exact ((IsIdempotentElem.mem_rightRange_iff hp).mp hxr).symm.trans hxk
  · have hsum : (1 - p) * x + p * x = x := by rw [sub_mul, one_mul, sub_add_cancel]
    exact hsum ▸ Submodule.add_mem_sup
      ((IsIdempotentElem.rightKer_eq_rightRange_one_sub (𝕜 := 𝕜) hp).symm ▸
        mul_mem_rightRange (1 - p) x)
      (mul_mem_rightRange p x)
/-- Symmetric Peirce decomposition $A = R_r(p) \dotplus K_r(p)$ for an idempotent $p \in A$. -/
theorem IsIdempotentElem.isCompl_rightRange_rightKer {p : A} (hp : IsIdempotentElem p) :
    IsCompl (rightRange 𝕜 p) (rightKer 𝕜 p) :=
  (IsIdempotentElem.isCompl_rightKer_rightRange hp).symm
/-- Peirce direct-sum decomposition $A = K_l(p) \dotplus R_l(p)$ for an idempotent $p \in A$. -/
theorem IsIdempotentElem.isCompl_leftKer_leftRange {p : A} (hp : IsIdempotentElem p) :
    IsCompl (leftKer 𝕜 p) (leftRange 𝕜 p) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxk hxr ↦ ?_,
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · rw [mem_leftKer_iff] at hxk
    exact ((IsIdempotentElem.mem_leftRange_iff hp).mp hxr).symm.trans hxk
  · have hsum : x * (1 - p) + x * p = x := by rw [mul_sub, mul_one, sub_add_cancel]
    exact hsum ▸ Submodule.add_mem_sup
      ((IsIdempotentElem.leftKer_eq_leftRange_one_sub (𝕜 := 𝕜) hp).symm ▸
        mul_mem_leftRange x (1 - p))
      (mul_mem_leftRange x p)
/-- Symmetric Peirce decomposition $A = R_l(p) \dotplus K_l(p)$ for an idempotent $p \in A$. -/
theorem IsIdempotentElem.isCompl_leftRange_leftKer {p : A} (hp : IsIdempotentElem p) :
    IsCompl (leftRange 𝕜 p) (leftKer 𝕜 p) :=
  (IsIdempotentElem.isCompl_leftKer_leftRange hp).symm

/-- For an idempotent $p \in A$, $p x = x$ if and only if $R_r(x) \le R_r(p)$. -/
theorem IsIdempotentElem.mul_eq_self_iff_rightRange_le {p x : A} (hp : IsIdempotentElem p) :
    p * x = x ↔ rightRange 𝕜 x ≤ rightRange 𝕜 p := by
  rw [rightRange_le_iff, ← Ring.mem_rightRange_iff (𝕜 := 𝕜),
    IsIdempotentElem.mem_rightRange_iff hp]
/-- For an idempotent $p \in A$, $p x = x$ if and only if $K_l(p) \le K_l(x)$. -/
theorem IsIdempotentElem.mul_eq_self_iff_leftKer_le {p x : A} (hp : IsIdempotentElem p) :
    p * x = x ↔ leftKer 𝕜 p ≤ leftKer 𝕜 x := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_leftKer_iff] at hy ⊢; rw [← h, ← mul_assoc, hy, zero_mul]
  · have hmem : 1 - p ∈ leftKer 𝕜 p := by rw [mem_leftKer_iff, sub_mul, one_mul, hp.eq, sub_self]
    have hx : (1 - p) * x = 0 := mem_leftKer_iff.mp (h hmem)
    rw [sub_mul, one_mul, sub_eq_zero] at hx; exact hx.symm
/-- For an idempotent $p \in A$, $x p = x$ if and only if $K_r(p) \le K_r(x)$. -/
theorem IsIdempotentElem.mul_right_eq_self_iff_rightKer_le {p x : A}
    (hp : IsIdempotentElem p) : x * p = x ↔ rightKer 𝕜 p ≤ rightKer 𝕜 x := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_rightKer_iff] at hy ⊢; rw [← h, mul_assoc, hy, mul_zero]
  · have hmem : 1 - p ∈ rightKer 𝕜 p := by rw [mem_rightKer_iff, mul_sub, mul_one, hp.eq, sub_self]
    have hx : x * (1 - p) = 0 := mem_rightKer_iff.mp (h hmem)
    rw [mul_sub, mul_one, sub_eq_zero] at hx; exact hx.symm
/-- For an idempotent $p \in A$, $x p = x$ if and only if $R_l(x) \le R_l(p)$. -/
theorem IsIdempotentElem.mul_right_eq_self_iff_leftRange_le {p x : A}
    (hp : IsIdempotentElem p) : x * p = x ↔ leftRange 𝕜 x ≤ leftRange 𝕜 p := by
  rw [leftRange_le_iff, ← Ring.mem_leftRange_iff (𝕜 := 𝕜), IsIdempotentElem.mem_leftRange_iff hp]

section Topological

variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

/-- In a Hausdorff topological ring, `rightRange 𝕜 p` is closed for every idempotent $p \in A$. -/
theorem IsIdempotentElem.isClosed_rightRange {p : A} (hp : IsIdempotentElem p) :
    IsClosed (rightRange 𝕜 p : Set A) := by
  have heq : (rightRange 𝕜 p : Set A) = {x : A | p * x = x} := by
    ext x; exact IsIdempotentElem.mem_rightRange_iff hp
  rw [heq]; exact isClosed_eq (continuous_const_mul p) continuous_id
/-- In a Hausdorff topological ring, `rightKer 𝕜 p` is closed for every idempotent $p \in A$. -/
theorem IsIdempotentElem.isClosed_rightKer {p : A} (hp : IsIdempotentElem p) :
    IsClosed (rightKer 𝕜 p : Set A) := by
  rw [IsIdempotentElem.rightKer_eq_rightRange_one_sub hp]
  exact IsIdempotentElem.isClosed_rightRange hp.one_sub
/-- In a Hausdorff topological ring, `leftRange 𝕜 p` is closed for every idempotent $p \in A$. -/
theorem IsIdempotentElem.isClosed_leftRange {p : A} (hp : IsIdempotentElem p) :
    IsClosed (leftRange 𝕜 p : Set A) := by
  have heq : (leftRange 𝕜 p : Set A) = {x : A | x * p = x} := by
    ext x; exact IsIdempotentElem.mem_leftRange_iff hp
  rw [heq]; exact isClosed_eq (continuous_mul_const p) continuous_id
/-- In a Hausdorff topological ring, `leftKer 𝕜 p` is closed for every idempotent $p \in A$. -/
theorem IsIdempotentElem.isClosed_leftKer {p : A} (hp : IsIdempotentElem p) :
    IsClosed (leftKer 𝕜 p : Set A) := by
  rw [IsIdempotentElem.leftKer_eq_leftRange_one_sub hp]
  exact IsIdempotentElem.isClosed_leftRange hp.one_sub

end Topological

end KerRangeIdempotentAndInner

namespace Ring

/-! ### 2. Prescribed-idempotent generalized inverses, $(1, 5)$-inverses, and condition number -/

section PQInverses

variable {A : Type*} [Ring A]

/-- An element $b \in A$ is the *$(p, q)$-outer generalized inverse* ($a^{(2)}_{p, q}$) of $a \in A$
if $b a b = b$, $b a = p$, and $1 - a b = q$. -/
def IsPQOuterInverse (a p q b : A) : Prop := b * a * b = b ∧ b * a = p ∧ 1 - a * b = q

lemma isPQOuterInverse_def (a p q b : A) :
    IsPQOuterInverse a p q b = (b * a * b = b ∧ b * a = p ∧ 1 - a * b = q) := rfl
@[simp, grind =] theorem isPQOuterInverse_iff {a p q b : A} :
    IsPQOuterInverse a p q b ↔ b * a * b = b ∧ b * a = p ∧ 1 - a * b = q := Iff.rfl
lemma IsPQOuterInverse.mul_self {a p q b : A} (h : IsPQOuterInverse a p q b) : b * a * b = b := h.1
lemma IsPQOuterInverse.mul_left {a p q b : A} (h : IsPQOuterInverse a p q b) : b * a = p := h.2.1
lemma IsPQOuterInverse.one_sub_mul_right {a p q b : A} (h : IsPQOuterInverse a p q b) :
    1 - a * b = q := h.2.2

/-- If $b$ is a $(p, q)$-outer inverse of $a$, then $a b = 1 - q$. -/
theorem IsPQOuterInverse.mul_right_eq_one_sub {a p q b : A} (h : IsPQOuterInverse a p q b) :
    a * b = 1 - q := by rw [← h.one_sub_mul_right, sub_sub_cancel]
/-- If $b$ is a $(p, q)$-outer inverse of $a$, then $p$ is idempotent. -/
theorem IsPQOuterInverse.isIdempotentElem_left {a p q b : A} (h : IsPQOuterInverse a p q b) :
    IsIdempotentElem p := by rw [← h.mul_left, IsIdempotentElem, ← mul_assoc, h.mul_self]
/-- If $b$ is a $(p, q)$-outer inverse of $a$, then $q$ is idempotent. -/
theorem IsPQOuterInverse.isIdempotentElem_right {a p q b : A} (h : IsPQOuterInverse a p q b) :
    IsIdempotentElem q := by
  rw [← h.one_sub_mul_right]; exact (isIdempotentElem_mul_of_mul_self h.mul_self).one_sub
/-- If $b$ is a $(p, q)$-outer inverse of $a$, then $p b = b$. -/
theorem IsPQOuterInverse.mul_idempotent_left {a p q b : A} (h : IsPQOuterInverse a p q b) :
    p * b = b := by rw [← h.mul_left, h.mul_self]
/-- If $b$ is a $(p, q)$-outer inverse of $a$, then $b (1 - q) = b$. -/
theorem IsPQOuterInverse.mul_idempotent_right {a p q b : A} (h : IsPQOuterInverse a p q b) :
    b * (1 - q) = b := by rw [← h.mul_right_eq_one_sub, ← mul_assoc, h.mul_self]
/-- If $b$ is a $(p, q)$-outer inverse of $a$, then $b q = 0$. -/
theorem IsPQOuterInverse.mul_idempotent_right_eq_zero {a p q b : A} (h : IsPQOuterInverse a p q b) :
    b * q = 0 := by rw [← h.one_sub_mul_right, mul_sub, mul_one, ← mul_assoc, h.mul_self, sub_self]
/-- Intertwining identity $(1 - q) a = a p$ for a $(p, q)$-outer inverse of $a$. -/
theorem IsPQOuterInverse.commute_intertwine {a p q b : A} (h : IsPQOuterInverse a p q b) :
    (1 - q) * a = a * p := by rw [← h.mul_right_eq_one_sub, mul_assoc, h.mul_left]
/-- **Uniqueness of the $(p, q)$-outer generalized inverse**. -/
theorem IsPQOuterInverse.unique {a p q b₁ b₂ : A}
    (h₁ : IsPQOuterInverse a p q b₁) (h₂ : IsPQOuterInverse a p q b₂) : b₁ = b₂ := by
  calc b₁ = b₁ * (1 - q) := h₁.mul_idempotent_right.symm
    _ = b₁ * (a * b₂) := by rw [h₂.mul_right_eq_one_sub]
    _ = p * b₂ := by rw [← mul_assoc, h₁.mul_left]
    _ = b₂ := h₂.mul_idempotent_left

/-- Existence predicate for the $(p, q)$-outer generalized inverse $a^{(2)}_{p, q}$. -/
def HasPQOuterInverse (a p q : A) : Prop := ∃ b : A, IsPQOuterInverse a p q b
lemma hasPQOuterInverse_def (a p q : A) :
    HasPQOuterInverse a p q = (∃ b : A, IsPQOuterInverse a p q b) := rfl
@[grind =] theorem hasPQOuterInverse_iff {a p q : A} :
    HasPQOuterInverse a p q ↔ ∃ b : A, IsPQOuterInverse a p q b := Iff.rfl
lemma IsPQOuterInverse.hasPQOuterInverse {a p q b : A} (h : IsPQOuterInverse a p q b) :
    HasPQOuterInverse a p q := ⟨b, h⟩

/-- The $(p, q)$-outer generalized inverse $a^{(2)}_{p, q}$ when it exists, and $0$ otherwise. -/
noncomputable def pqOuterInverse (a p q : A) : A := by
  classical exact if h : HasPQOuterInverse a p q then Classical.choose h else 0
lemma pqOuterInverse_def (a p q : A) : pqOuterInverse a p q =
    (by classical exact if h : HasPQOuterInverse a p q then Classical.choose h else 0) := rfl
/-- When $a^{(2)}_{p, q}$ exists, `pqOuterInverse a p q` satisfies `IsPQOuterInverse`. -/
theorem HasPQOuterInverse.isPQOuterInverse_pqOuterInverse {a p q : A}
    (h : HasPQOuterInverse a p q) : IsPQOuterInverse a p q (pqOuterInverse a p q) := by
  simp only [pqOuterInverse, h, ↓reduceDIte]; exact Classical.choose_spec h
/-- Any $(p, q)$-outer generalized inverse of $a$ equals `pqOuterInverse a p q`. -/
theorem IsPQOuterInverse.eq_pqOuterInverse {a p q b : A} (h : IsPQOuterInverse a p q b) :
    b = pqOuterInverse a p q :=
  h.unique h.hasPQOuterInverse.isPQOuterInverse_pqOuterInverse
/-- When `HasPQOuterInverse a p q` fails, `pqOuterInverse a p q = 0`. -/
theorem pqOuterInverse_eq_zero_of_not_hasPQOuterInverse {a p q : A}
    (h : ¬ HasPQOuterInverse a p q) : pqOuterInverse a p q = 0 := by
  simp only [pqOuterInverse, h, ↓reduceDIte]

/-- An element $b \in A$ is the *$(p, q)$-generalized inverse* ($a^{(1, 2)}_{p, q}$) of $a \in A$ if
it is a $(p, q)$-outer generalized inverse of $a$ and satisfies $a b a = a$. -/
def IsPQGenInverse (a p q b : A) : Prop := IsPQOuterInverse a p q b ∧ a * b * a = a
lemma isPQGenInverse_def (a p q b : A) :
    IsPQGenInverse a p q b = (IsPQOuterInverse a p q b ∧ a * b * a = a) := rfl
@[simp, grind =] theorem isPQGenInverse_iff {a p q b : A} :
    IsPQGenInverse a p q b ↔ IsPQOuterInverse a p q b ∧ a * b * a = a := Iff.rfl
lemma IsPQGenInverse.isPQOuterInverse {a p q b : A} (h : IsPQGenInverse a p q b) :
    IsPQOuterInverse a p q b := h.1
lemma IsPQGenInverse.inner_eq {a p q b : A} (h : IsPQGenInverse a p q b) : a * b * a = a := h.2
lemma IsPQGenInverse.isInnerInverse {a p q b : A} (h : IsPQGenInverse a p q b) :
    IsInnerInverse a b := h.2
lemma IsPQGenInverse.isSemigroupInverse {a p q b : A} (h : IsPQGenInverse a p q b) :
    IsSemigroupInverse a b :=
  isSemigroupInverse_iff.mpr ⟨h.inner_eq, h.isPQOuterInverse.mul_self⟩
/-- If $b$ is a $(p, q)$-generalized inverse of $a$, then $a p = a$. -/
theorem IsPQGenInverse.mul_idempotent_eq_self {a p q b : A} (h : IsPQGenInverse a p q b) :
    a * p = a := by rw [← h.isPQOuterInverse.mul_left, ← mul_assoc, h.inner_eq]
/-- If $b$ is a $(p, q)$-generalized inverse of $a$, then $(1 - q) a = a$. -/
theorem IsPQGenInverse.one_sub_idempotent_mul_eq_self {a p q b : A} (h : IsPQGenInverse a p q b) :
    (1 - q) * a = a := by rw [h.isPQOuterInverse.commute_intertwine, h.mul_idempotent_eq_self]
/-- **Uniqueness of the $(p, q)$-generalized inverse**. -/
theorem IsPQGenInverse.unique {a p q b₁ b₂ : A}
    (h₁ : IsPQGenInverse a p q b₁) (h₂ : IsPQGenInverse a p q b₂) : b₁ = b₂ :=
  h₁.isPQOuterInverse.unique h₂.isPQOuterInverse

/-- Existence predicate for the $(p, q)$-generalized inverse $a^{(1, 2)}_{p, q}$. -/
def HasPQGenInverse (a p q : A) : Prop := ∃ b : A, IsPQGenInverse a p q b
lemma hasPQGenInverse_def (a p q : A) :
    HasPQGenInverse a p q = (∃ b : A, IsPQGenInverse a p q b) := rfl
@[grind =] theorem hasPQGenInverse_iff {a p q : A} :
    HasPQGenInverse a p q ↔ ∃ b : A, IsPQGenInverse a p q b := Iff.rfl
lemma IsPQGenInverse.hasPQGenInverse {a p q b : A} (h : IsPQGenInverse a p q b) :
    HasPQGenInverse a p q := ⟨b, h⟩
lemma HasPQGenInverse.hasPQOuterInverse {a p q : A} (h : HasPQGenInverse a p q) :
    HasPQOuterInverse a p q := let ⟨b, hb⟩ := h; ⟨b, hb.isPQOuterInverse⟩

/-- The $(p, q)$-generalized inverse $a^{(1, 2)}_{p, q}$ when it exists, and $0$ otherwise. -/
noncomputable def pqGenInverse (a p q : A) : A := by
  classical exact if h : HasPQGenInverse a p q then Classical.choose h else 0
lemma pqGenInverse_def (a p q : A) : pqGenInverse a p q =
    (by classical exact if h : HasPQGenInverse a p q then Classical.choose h else 0) := rfl
/-- When $a^{(1, 2)}_{p, q}$ exists, `pqGenInverse a p q` satisfies `IsPQGenInverse`. -/
theorem HasPQGenInverse.isPQGenInverse_pqGenInverse {a p q : A} (h : HasPQGenInverse a p q) :
    IsPQGenInverse a p q (pqGenInverse a p q) := by
  simp only [pqGenInverse, h, ↓reduceDIte]; exact Classical.choose_spec h
/-- Any $(p, q)$-generalized inverse of $a$ equals `pqGenInverse a p q`. -/
theorem IsPQGenInverse.eq_pqGenInverse {a p q b : A} (h : IsPQGenInverse a p q b) :
    b = pqGenInverse a p q :=
  h.unique h.hasPQGenInverse.isPQGenInverse_pqGenInverse
/-- When `HasPQGenInverse a p q` fails, `pqGenInverse a p q = 0`. -/
theorem pqGenInverse_eq_zero_of_not_hasPQGenInverse {a p q : A} (h : ¬ HasPQGenInverse a p q) :
    pqGenInverse a p q = 0 := by simp only [pqGenInverse, h, ↓reduceDIte]
/-- When $a^{(1, 2)}_{p, q}$ exists, it coincides with $a^{(2)}_{p, q}$. -/
theorem HasPQGenInverse.pqGenInverse_eq_pqOuterInverse {a p q : A} (h : HasPQGenInverse a p q) :
    pqGenInverse a p q = pqOuterInverse a p q :=
  (IsPQGenInverse.isPQOuterInverse h.isPQGenInverse_pqGenInverse).eq_pqOuterInverse

/-- An element $b \in A$ is the *$(p, q, l)$-outer generalized inverse* ($a^{(2, l)}_{p, q}$) of
$a \in A$ if $b a b = b$, $R_r(b) = R_r(p)$, and $K_r(b) = R_r(q)$. -/
def IsPQLOuterInverse (a p q b : A) : Prop :=
  b * a * b = b ∧ rightRange ℤ b = rightRange ℤ p ∧ rightKer ℤ b = rightRange ℤ q

lemma isPQLOuterInverse_def (a p q b : A) :
    IsPQLOuterInverse a p q b =
      (b * a * b = b ∧ rightRange ℤ b = rightRange ℤ p ∧ rightKer ℤ b = rightRange ℤ q) := rfl
@[grind =] theorem isPQLOuterInverse_iff {a p q b : A} :
    IsPQLOuterInverse a p q b ↔
      b * a * b = b ∧ rightRange ℤ b = rightRange ℤ p ∧ rightKer ℤ b = rightRange ℤ q := Iff.rfl

/-- Characterization of `IsPQLOuterInverse` over an arbitrary scalar base semiring `𝕜`. -/
theorem isPQLOuterInverse_iff_submodule (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] {a p q b : A} :
    IsPQLOuterInverse a p q b ↔
      b * a * b = b ∧ rightRange 𝕜 b = rightRange 𝕜 p ∧ rightKer 𝕜 b = rightRange 𝕜 q := by
  rw [isPQLOuterInverse_iff, rightRange_eq_iff_rightRange ℤ 𝕜,
    rightKer_eq_rightRange_iff_scalar ℤ 𝕜]

lemma IsPQLOuterInverse.mul_self {a p q b : A} (h : IsPQLOuterInverse a p q b) : b * a * b = b :=
  h.1

/-- Range identity $R_r(b) = R_r(p)$ over any scalar semiring `𝕜`. -/
theorem IsPQLOuterInverse.rightRange_eq (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] {a p q b : A}
    (h : IsPQLOuterInverse a p q b) : rightRange 𝕜 b = rightRange 𝕜 p :=
  ((isPQLOuterInverse_iff_submodule 𝕜).mp h).2.1
/-- Kernel identity $K_r(b) = R_r(q)$ over any scalar semiring `𝕜`. -/
theorem IsPQLOuterInverse.rightKer_eq (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] {a p q b : A}
    (h : IsPQLOuterInverse a p q b) : rightKer 𝕜 b = rightRange 𝕜 q :=
  ((isPQLOuterInverse_iff_submodule 𝕜).mp h).2.2
/-- If $b$ is a $(p, q, l)$-outer inverse of $a$, then $b a$ is idempotent. -/
theorem IsPQLOuterInverse.isIdempotentElem_mul_left {a p q b : A} (h : IsPQLOuterInverse a p q b) :
    IsIdempotentElem (b * a) := by rw [IsIdempotentElem, ← mul_assoc, h.mul_self]
/-- If $b$ is a $(p, q, l)$-outer inverse of $a$, then $a b$ is idempotent. -/
theorem IsPQLOuterInverse.isIdempotentElem_mul_right {a p q b : A} (h : IsPQLOuterInverse a p q b) :
    IsIdempotentElem (a * b) := isIdempotentElem_mul_of_mul_self h.mul_self
/-- If $b$ is a $(p, q, l)$-outer inverse of $a$, then $1 - b a$ is idempotent. -/
theorem IsPQLOuterInverse.isIdempotentElem_one_sub_mul_left {a p q b : A}
    (h : IsPQLOuterInverse a p q b) : IsIdempotentElem (1 - b * a) :=
  h.isIdempotentElem_mul_left.one_sub
/-- If $b$ is a $(p, q, l)$-outer inverse of $a$, then $1 - a b$ is idempotent. -/
theorem IsPQLOuterInverse.isIdempotentElem_one_sub_mul_right {a p q b : A}
    (h : IsPQLOuterInverse a p q b) : IsIdempotentElem (1 - a * b) :=
  h.isIdempotentElem_mul_right.one_sub
/-- For $b = a^{(2, l)}_{p, q}$, $R_r(b a) = R_r(p)$ over any scalar semiring `𝕜`. -/
theorem IsPQLOuterInverse.rightRange_mul_left (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a p q b : A} (h : IsPQLOuterInverse a p q b) : rightRange 𝕜 (b * a) = rightRange 𝕜 p :=
  (IsInnerInverse.rightRange_mul_right (𝕜 := 𝕜) h.mul_self).trans (h.rightRange_eq 𝕜)
/-- For $b = a^{(2, l)}_{p, q}$, $K_r(a b) = R_r(q)$ over any scalar semiring `𝕜`. -/
theorem IsPQLOuterInverse.rightKer_mul_right (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a p q b : A} (h : IsPQLOuterInverse a p q b) : rightKer 𝕜 (a * b) = rightRange 𝕜 q :=
  (IsInnerInverse.rightKer_mul_left (𝕜 := 𝕜) h.mul_self).trans (h.rightKer_eq 𝕜)
/-- For $b = a^{(2, l)}_{p, q}$, $R_r(1 - a b) = R_r(q)$ over any scalar semiring `𝕜`. -/
theorem IsPQLOuterInverse.rightRange_one_sub_mul_right (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a p q b : A} (h : IsPQLOuterInverse a p q b) :
    rightRange 𝕜 (1 - a * b) = rightRange 𝕜 q := by
  rw [← IsIdempotentElem.rightKer_eq_rightRange_one_sub h.isIdempotentElem_mul_right,
    h.rightKer_mul_right 𝕜]
/-- For $b = a^{(2, l)}_{p, q}$, $R_r(a b) = a R_r(p)$ over any scalar semiring `𝕜`. -/
theorem IsPQLOuterInverse.rightRange_mul_right (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a p q b : A} (h : IsPQLOuterInverse a p q b) :
    rightRange 𝕜 (a * b) = (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 a) := by
  rw [← h.rightRange_eq 𝕜, map_mulLeft_rightRange]
/-- For $b = a^{(2, l)}_{p, q}$, $K_l(b a) = K_l(b)$ over any scalar semiring `𝕜`. -/
theorem IsPQLOuterInverse.leftKer_mul_left (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a p q b : A} (h : IsPQLOuterInverse a p q b) : leftKer 𝕜 (b * a) = leftKer 𝕜 b :=
  IsInnerInverse.leftKer_mul_right (𝕜 := 𝕜) h.mul_self
/-- For $b = a^{(2, l)}_{p, q}$, $R_l(a b) = R_l(b)$ over any scalar semiring `𝕜`. -/
theorem IsPQLOuterInverse.leftRange_mul_right (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a p q b : A} (h : IsPQLOuterInverse a p q b) : leftRange 𝕜 (a * b) = leftRange 𝕜 b :=
  IsInnerInverse.leftRange_mul_left (𝕜 := 𝕜) h.mul_self
/-- For $b = a^{(2, l)}_{p, q}$ and any $t \in R_r(p)$, $b a t = t$. -/
theorem IsPQLOuterInverse.mul_left_mul_eq_of_mem_rightRange {𝕜 : Type*} [CommSemiring 𝕜]
    [Algebra 𝕜 A] {a p q b t : A} (h : IsPQLOuterInverse a p q b) (ht : t ∈ rightRange 𝕜 p) :
    b * a * t = t := by
  rw [← h.rightRange_mul_left 𝕜,
    IsIdempotentElem.mem_rightRange_iff h.isIdempotentElem_mul_left] at ht
  exact ht
/-- For $b = a^{(2, l)}_{p, q}$, $b q = 0$. -/
theorem IsPQLOuterInverse.mul_idempotent_right_eq_zero {a p q b : A}
    (h : IsPQLOuterInverse a p q b) : b * q = 0 :=
  mem_rightKer_iff.mp ((h.rightKer_eq ℤ).symm ▸ self_mem_rightRange q)
/-- For $b = a^{(2, l)}_{p, q}$, $b (1 - q) = b$. -/
theorem IsPQLOuterInverse.mul_one_sub_idempotent_right {a p q b : A}
    (h : IsPQLOuterInverse a p q b) : b * (1 - q) = b := by
  rw [mul_sub, mul_one, h.mul_idempotent_right_eq_zero, sub_zero]

/-- **Unconditional uniqueness of the $(p, q, l)$-outer generalized inverse**. -/
theorem IsPQLOuterInverse.unique {a p q b₁ b₂ : A}
    (h₁ : IsPQLOuterInverse a p q b₁) (h₂ : IsPQLOuterInverse a p q b₂) : b₁ = b₂ := by
  have hb₁_mem : b₁ ∈ rightRange ℤ b₂ :=
    (h₁.rightRange_eq ℤ).trans (h₂.rightRange_eq ℤ).symm ▸ self_mem_rightRange b₁
  rcases mem_rightRange_iff.mp hb₁_mem with ⟨u, hu⟩
  have h_left : b₂ * a * b₁ = b₁ := by rw [← hu, ← mul_assoc, h₂.mul_self, hu]
  have h_ker₁ : 1 - a * b₁ ∈ rightKer ℤ b₁ := by
    rw [mem_rightKer_iff, mul_sub, mul_one, ← mul_assoc, h₁.mul_self, sub_self]
  have h_ker₂ : 1 - a * b₁ ∈ rightKer ℤ b₂ :=
    (h₁.rightKer_eq ℤ).trans (h₂.rightKer_eq ℤ).symm ▸ h_ker₁
  rw [mem_rightKer_iff, mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at h_ker₂
  exact h_left.symm.trans h_ker₂.symm

/-- Peirce-equation characterization of `IsPQLOuterInverse` for idempotents $p, q \in A$. -/
theorem isPQLOuterInverse_iff_peirce_eqns {a p q b : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    IsPQLOuterInverse a p q b ↔
      b = p * b ∧ p = b * a * p ∧ b * (1 - q) = b ∧ 1 - q = (1 - q) * a * b := by
  refine ⟨fun h ↦ ⟨?_, ?_, h.mul_one_sub_idempotent_right, ?_⟩,
    fun ⟨hb1, hb2, hb3, hb4⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ((IsIdempotentElem.mem_rightRange_iff hp).mp
      (h.rightRange_eq ℤ ▸ self_mem_rightRange b)).symm
  · exact (h.mul_left_mul_eq_of_mem_rightRange (self_mem_rightRange (𝕜 := ℤ) p)).symm
  · have hmem : 1 - a * b ∈ rightRange ℤ q :=
      h.rightRange_one_sub_mul_right ℤ ▸ self_mem_rightRange (1 - a * b)
    have hqab : q * (1 - a * b) = 1 - a * b := (IsIdempotentElem.mem_rightRange_iff hq).mp hmem
    have hzero : (1 - q) * (1 - a * b) = 0 := by rw [sub_mul, one_mul, hqab, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at hzero; exact hzero
  · calc b * a * b = b * a * (p * b) := congrArg (b * a * ·) hb1
      _ = (b * a * p) * b := by simp only [mul_assoc]
      _ = b := by rw [← hb2, ← hb1]
  · rw [rightRange_eq_iff]
    exact ⟨⟨b, hb1.symm⟩, ⟨a * p, by rw [← mul_assoc, ← hb2]⟩⟩
  · have hbq : b * q = 0 := sub_eq_self.mp (by simpa only [mul_sub, mul_one] using hb3)
    ext x; rw [mem_rightKer_iff, mem_rightRange_iff]
    refine ⟨fun hbx ↦ ⟨x, ?_⟩, fun ⟨y, hy⟩ ↦ by rw [← hy, ← mul_assoc, hbq, zero_mul]⟩
    have h1qx : (1 - q) * x = 0 := by rw [hb4, mul_assoc, mul_assoc, hbx, mul_zero, mul_zero]
    rw [sub_mul, one_mul, sub_eq_zero] at h1qx; exact h1qx.symm

/-- Upgrade criterion: if $b = a^{(2, l)}_{p, q}$ for idempotents $p, q$ with $a p = a$ and
$(1 - q) a = a$, then $b = a^{(1, 2)}_{p, q}$. -/
theorem IsPQLOuterInverse.isPQGenInverse_of_mul_eq {a p q b : A}
    (hb : IsPQLOuterInverse a p q b) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hap : a * p = a) (hqa : (1 - q) * a = a) : IsPQGenInverse a p q b := by
  rcases (isPQLOuterInverse_iff_peirce_eqns hp hq).mp hb with ⟨_, hb2, _, hb4⟩
  have hba : b * a = p := by rw [← hap, ← mul_assoc, ← hb2]
  have hab : a * b = 1 - q := by rw [hqa] at hb4; exact hb4.symm
  exact ⟨⟨hb.mul_self, hba, by rw [hab, sub_sub_cancel]⟩, by rw [hab, hqa]⟩

/-- Existence predicate for the $(p, q, l)$-outer generalized inverse $a^{(2, l)}_{p, q}$. -/
def HasPQLOuterInverse (a p q : A) : Prop := ∃ b : A, IsPQLOuterInverse a p q b
lemma hasPQLOuterInverse_def (a p q : A) :
    HasPQLOuterInverse a p q = (∃ b : A, IsPQLOuterInverse a p q b) := rfl
@[grind =] theorem hasPQLOuterInverse_iff {a p q : A} :
    HasPQLOuterInverse a p q ↔ ∃ b : A, IsPQLOuterInverse a p q b := Iff.rfl
lemma IsPQLOuterInverse.hasPQLOuterInverse {a p q b : A} (h : IsPQLOuterInverse a p q b) :
    HasPQLOuterInverse a p q := ⟨b, h⟩

/-- The $(p, q, l)$-outer inverse $a^{(2, l)}_{p, q}$ when it exists, and $0$ otherwise. -/
noncomputable def pqlOuterInverse (a p q : A) : A := by
  classical exact if h : HasPQLOuterInverse a p q then Classical.choose h else 0
lemma pqlOuterInverse_def (a p q : A) : pqlOuterInverse a p q =
    (by classical exact if h : HasPQLOuterInverse a p q then Classical.choose h else 0) := rfl
/-- When $a^{(2, l)}_{p, q}$ exists, `pqlOuterInverse a p q` satisfies `IsPQLOuterInverse`. -/
theorem HasPQLOuterInverse.isPQLOuterInverse_pqlOuterInverse {a p q : A}
    (h : HasPQLOuterInverse a p q) : IsPQLOuterInverse a p q (pqlOuterInverse a p q) := by
  simp only [pqlOuterInverse, h, ↓reduceDIte]; exact Classical.choose_spec h
/-- Any $(p, q, l)$-outer generalized inverse of $a$ equals `pqlOuterInverse a p q`. -/
theorem IsPQLOuterInverse.eq_pqlOuterInverse {a p q b : A} (h : IsPQLOuterInverse a p q b) :
    b = pqlOuterInverse a p q :=
  h.unique h.hasPQLOuterInverse.isPQLOuterInverse_pqlOuterInverse
/-- When `HasPQLOuterInverse a p q` fails, `pqlOuterInverse a p q = 0`. -/
theorem pqlOuterInverse_eq_zero_of_not_hasPQLOuterInverse {a p q : A}
    (h : ¬ HasPQLOuterInverse a p q) : pqlOuterInverse a p q = 0 := by
  simp only [pqlOuterInverse, h, ↓reduceDIte]

/-- Every $(p, q)$-outer inverse of $a$ is also its $(p, q, l)$-outer inverse. -/
theorem IsPQOuterInverse.isPQLOuterInverse {a p q b : A} (h : IsPQOuterInverse a p q b) :
    IsPQLOuterInverse a p q b := by
  refine ⟨h.mul_self, ?_, ?_⟩
  · rw [rightRange_eq_iff]; exact ⟨⟨b, h.mul_idempotent_left⟩, ⟨a, h.mul_left⟩⟩
  · rw [← IsInnerInverse.rightKer_mul_left (𝕜 := ℤ) h.mul_self,
      IsIdempotentElem.rightKer_eq_rightRange_one_sub
        (isIdempotentElem_mul_of_mul_self h.mul_self),
      h.one_sub_mul_right]
/-- Existence of $a^{(2)}_{p, q}$ implies existence of $a^{(2, l)}_{p, q}$. -/
theorem HasPQOuterInverse.hasPQLOuterInverse {a p q : A} (h : HasPQOuterInverse a p q) :
    HasPQLOuterInverse a p q := let ⟨b, hb⟩ := h; ⟨b, hb.isPQLOuterInverse⟩
/-- When $a^{(2)}_{p, q}$ exists, $a^{(2, l)}_{p, q} = a^{(2)}_{p, q}$. -/
theorem HasPQOuterInverse.pqlOuterInverse_eq_pqOuterInverse {a p q : A}
    (h : HasPQOuterInverse a p q) : pqlOuterInverse a p q = pqOuterInverse a p q :=
  h.isPQOuterInverse_pqOuterInverse.isPQLOuterInverse.eq_pqlOuterInverse.symm

/-- An element $b \in A$ is the *$(p, q, l)$-generalized inverse* ($a^{(l)}_{p, q}$) of $a \in A$ if
it is a $(p, q, l)$-outer generalized inverse of $a$ and satisfies $a b a = a$. -/
def IsPQLGenInverse (a p q b : A) : Prop := IsPQLOuterInverse a p q b ∧ a * b * a = a
lemma isPQLGenInverse_def (a p q b : A) :
    IsPQLGenInverse a p q b = (IsPQLOuterInverse a p q b ∧ a * b * a = a) := rfl
@[simp, grind =] theorem isPQLGenInverse_iff {a p q b : A} :
    IsPQLGenInverse a p q b ↔ IsPQLOuterInverse a p q b ∧ a * b * a = a := Iff.rfl
/-- Characterization of `IsPQLGenInverse` over an arbitrary scalar semiring `𝕜`. -/
theorem isPQLGenInverse_iff_submodule (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] {a p q b : A} :
    IsPQLGenInverse a p q b ↔
      b * a * b = b ∧ rightRange 𝕜 b = rightRange 𝕜 p ∧ rightKer 𝕜 b = rightRange 𝕜 q ∧
        a * b * a = a := by
  rw [isPQLGenInverse_iff, isPQLOuterInverse_iff_submodule 𝕜, and_assoc, and_assoc]
lemma IsPQLGenInverse.isPQLOuterInverse {a p q b : A} (h : IsPQLGenInverse a p q b) :
    IsPQLOuterInverse a p q b := h.1
lemma IsPQLGenInverse.inner_eq {a p q b : A} (h : IsPQLGenInverse a p q b) : a * b * a = a := h.2
lemma IsPQLGenInverse.isInnerInverse {a p q b : A} (h : IsPQLGenInverse a p q b) :
    IsInnerInverse a b := h.2
lemma IsPQLGenInverse.isSemigroupInverse {a p q b : A} (h : IsPQLGenInverse a p q b) :
    IsSemigroupInverse a b :=
  isSemigroupInverse_iff.mpr ⟨h.inner_eq, h.isPQLOuterInverse.mul_self⟩
/-- For $b = a^{(l)}_{p, q}$, $R_r(a b) = R_r(a)$ over any scalar semiring `𝕜`. -/
theorem IsPQLGenInverse.rightRange_mul_right_eq_rightRange (𝕜 : Type*) [CommSemiring 𝕜]
    [Algebra 𝕜 A] {a p q b : A} (h : IsPQLGenInverse a p q b) :
    rightRange 𝕜 (a * b) = rightRange 𝕜 a :=
  IsInnerInverse.rightRange_mul_right (𝕜 := 𝕜) h.inner_eq
/-- For $b = a^{(l)}_{p, q}$, $K_r(b a) = K_r(a)$ over any scalar semiring `𝕜`. -/
theorem IsPQLGenInverse.rightKer_mul_left_eq_rightKer (𝕜 : Type*) [CommSemiring 𝕜]
    [Algebra 𝕜 A] {a p q b : A} (h : IsPQLGenInverse a p q b) :
    rightKer 𝕜 (b * a) = rightKer 𝕜 a :=
  IsInnerInverse.rightKer_mul_left (𝕜 := 𝕜) h.inner_eq
/-- For $b = a^{(l)}_{p, q}$, $A = R_r(a) \dotplus R_r(q)$ over any scalar semiring `𝕜`. -/
theorem IsPQLGenInverse.isCompl_rightRange_rightRange (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a p q b : A} (h : IsPQLGenInverse a p q b) :
    IsCompl (rightRange 𝕜 a) (rightRange 𝕜 q) := by
  rw [← h.rightRange_mul_right_eq_rightRange 𝕜, ← h.isPQLOuterInverse.rightKer_mul_right 𝕜]
  exact IsIdempotentElem.isCompl_rightRange_rightKer
    h.isPQLOuterInverse.isIdempotentElem_mul_right
/-- For $b = a^{(l)}_{p, q}$, $A = K_r(a) \dotplus R_r(p)$ over any scalar semiring `𝕜`. -/
theorem IsPQLGenInverse.isCompl_rightKer_rightRange (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a p q b : A} (h : IsPQLGenInverse a p q b) :
    IsCompl (rightKer 𝕜 a) (rightRange 𝕜 p) := by
  rw [← h.rightKer_mul_left_eq_rightKer 𝕜, ← h.isPQLOuterInverse.rightRange_mul_left 𝕜]
  exact IsIdempotentElem.isCompl_rightKer_rightRange
    h.isPQLOuterInverse.isIdempotentElem_mul_left
/-- **Uniqueness of the $(p, q, l)$-generalized inverse**. -/
theorem IsPQLGenInverse.unique {a p q b₁ b₂ : A}
    (h₁ : IsPQLGenInverse a p q b₁) (h₂ : IsPQLGenInverse a p q b₂) : b₁ = b₂ :=
  h₁.isPQLOuterInverse.unique h₂.isPQLOuterInverse

/-- Existence predicate for the $(p, q, l)$-generalized inverse $a^{(l)}_{p, q}$. -/
def HasPQLGenInverse (a p q : A) : Prop := ∃ b : A, IsPQLGenInverse a p q b
lemma hasPQLGenInverse_def (a p q : A) :
    HasPQLGenInverse a p q = (∃ b : A, IsPQLGenInverse a p q b) := rfl
@[grind =] theorem hasPQLGenInverse_iff {a p q : A} :
    HasPQLGenInverse a p q ↔ ∃ b : A, IsPQLGenInverse a p q b := Iff.rfl
lemma IsPQLGenInverse.hasPQLGenInverse {a p q b : A} (h : IsPQLGenInverse a p q b) :
    HasPQLGenInverse a p q := ⟨b, h⟩
lemma HasPQLGenInverse.hasPQLOuterInverse {a p q : A} (h : HasPQLGenInverse a p q) :
    HasPQLOuterInverse a p q := let ⟨b, hb⟩ := h; ⟨b, hb.isPQLOuterInverse⟩

/-- The $(p, q, l)$-generalized inverse $a^{(l)}_{p, q}$ when it exists, and $0$ otherwise. -/
noncomputable def pqlGenInverse (a p q : A) : A := by
  classical exact if h : HasPQLGenInverse a p q then Classical.choose h else 0
lemma pqlGenInverse_def (a p q : A) : pqlGenInverse a p q =
    (by classical exact if h : HasPQLGenInverse a p q then Classical.choose h else 0) := rfl
/-- When $a^{(l)}_{p, q}$ exists, `pqlGenInverse a p q` satisfies `IsPQLGenInverse`. -/
theorem HasPQLGenInverse.isPQLGenInverse_pqlGenInverse {a p q : A} (h : HasPQLGenInverse a p q) :
    IsPQLGenInverse a p q (pqlGenInverse a p q) := by
  simp only [pqlGenInverse, h, ↓reduceDIte]; exact Classical.choose_spec h
/-- Any $(p, q, l)$-generalized inverse of $a$ equals `pqlGenInverse a p q`. -/
theorem IsPQLGenInverse.eq_pqlGenInverse {a p q b : A} (h : IsPQLGenInverse a p q b) :
    b = pqlGenInverse a p q :=
  h.unique h.hasPQLGenInverse.isPQLGenInverse_pqlGenInverse
/-- When `HasPQLGenInverse a p q` fails, `pqlGenInverse a p q = 0`. -/
theorem pqlGenInverse_eq_zero_of_not_hasPQLGenInverse {a p q : A}
    (h : ¬ HasPQLGenInverse a p q) : pqlGenInverse a p q = 0 := by
  simp only [pqlGenInverse, h, ↓reduceDIte]
/-- When $a^{(l)}_{p, q}$ exists, it coincides with $a^{(2, l)}_{p, q}$. -/
theorem HasPQLGenInverse.pqlGenInverse_eq_pqlOuterInverse {a p q : A}
    (h : HasPQLGenInverse a p q) : pqlGenInverse a p q = pqlOuterInverse a p q :=
  (IsPQLGenInverse.isPQLOuterInverse h.isPQLGenInverse_pqlGenInverse).eq_pqlOuterInverse
/-- Every $(p, q)$-generalized inverse of $a$ is also its $(p, q, l)$-generalized inverse. -/
theorem IsPQGenInverse.isPQLGenInverse {a p q b : A} (h : IsPQGenInverse a p q b) :
    IsPQLGenInverse a p q b :=
  ⟨h.isPQOuterInverse.isPQLOuterInverse, h.inner_eq⟩
/-- Existence of $a^{(1, 2)}_{p, q}$ implies existence of $a^{(l)}_{p, q}$. -/
theorem HasPQGenInverse.hasPQLGenInverse {a p q : A} (h : HasPQGenInverse a p q) :
    HasPQLGenInverse a p q := let ⟨b, hb⟩ := h; ⟨b, hb.isPQLGenInverse⟩
/-- When $a^{(1, 2)}_{p, q}$ exists, $a^{(1, 2)}_{p, q} = a^{(l)}_{p, q}$. -/
theorem HasPQGenInverse.pqGenInverse_eq_pqlGenInverse {a p q : A} (h : HasPQGenInverse a p q) :
    pqGenInverse a p q = pqlGenInverse a p q :=
  (IsPQGenInverse.isPQLGenInverse h.isPQGenInverse_pqGenInverse).eq_pqlGenInverse
/-- When $a^{(1, 2)}_{p, q}$ exists, $a^{(1, 2)}_{p, q} = a^{(2, l)}_{p, q}$. -/
theorem HasPQGenInverse.pqGenInverse_eq_pqlOuterInverse {a p q : A} (h : HasPQGenInverse a p q) :
    pqGenInverse a p q = pqlOuterInverse a p q :=
  h.pqGenInverse_eq_pqlGenInverse.trans h.hasPQLGenInverse.pqlGenInverse_eq_pqlOuterInverse

end PQInverses

section OneFiveInverseMonoid

variable {M : Type*} [Monoid M]

/-- An element $x \in M$ is a *$(1, 5)$-inverse* ($a^{(1, 5)}$) of $a \in M$ if $a x a = a$ and
$a x = x a$. -/
def IsOneFiveInverse (a x : M) : Prop := a * x * a = a ∧ Commute a x

lemma isOneFiveInverse_def (a x : M) : IsOneFiveInverse a x = (a * x * a = a ∧ Commute a x) := rfl
@[simp, grind =] theorem isOneFiveInverse_iff {a x : M} :
    IsOneFiveInverse a x ↔ a * x * a = a ∧ Commute a x := Iff.rfl
lemma IsOneFiveInverse.inner_eq {a x : M} (h : IsOneFiveInverse a x) : a * x * a = a := h.1
lemma IsOneFiveInverse.isInnerInverse {a x : M} (h : IsOneFiveInverse a x) : IsInnerInverse a x :=
  h.1
lemma IsOneFiveInverse.commute {a x : M} (h : IsOneFiveInverse a x) : Commute a x := h.2

/-- If $x$ is a $(1, 5)$-inverse of $a$, then $a x$ is idempotent. -/
theorem IsOneFiveInverse.isIdempotentElem_mul {a x : M} (h : IsOneFiveInverse a x) :
    IsIdempotentElem (a * x) := IsInnerInverse.isIdempotentElem_mul_right h.inner_eq

/-- If $x$ is a $(1, 5)$-inverse of $a$, then $a a x = a$. -/
theorem IsOneFiveInverse.sq_mul_eq_self {a x : M} (h : IsOneFiveInverse a x) :
    a * a * x = a := by rw [mul_assoc, h.commute.eq, ← mul_assoc, h.inner_eq]

/-- Any two $(1, 5)$-inverses $x, y$ of $a \in M$ induce the same idempotent $a x = a y$. -/
theorem IsOneFiveInverse.mul_eq_mul {a x y : M}
    (hx : IsOneFiveInverse a x) (hy : IsOneFiveInverse a y) : a * x = a * y := by
  calc a * x = (a * y * a) * x := by rw [hy.inner_eq]
    _ = y * (a * a * x) := by rw [hy.commute.eq]; simp only [mul_assoc]
    _ = a * y := by rw [hx.sq_mul_eq_self, hy.commute.symm.eq]

/-- If $x$ is a $(1, 5)$-inverse of $a$, then $x a x$ is the group inverse of $a$. -/
theorem IsOneFiveInverse.isDrazinInverseOf_mul_self {a x : M} (h : IsOneFiveInverse a x) :
    IsDrazinInverseOf a (x * a * x) 1 := by
  refine ⟨(h.commute.mul_right (Commute.refl a)).mul_right h.commute,
    IsInnerInverse.mul_self_mul_eq h.inner_eq, ?_⟩
  rw [pow_one]; exact (IsInnerInverse.isInnerInverse_mul_self h.inner_eq).eq

/-- Existence predicate for a $(1, 5)$-inverse of $a \in M$. -/
def HasOneFiveInverse (a : M) : Prop := ∃ x : M, IsOneFiveInverse a x

lemma hasOneFiveInverse_def (a : M) : HasOneFiveInverse a = (∃ x : M, IsOneFiveInverse a x) := rfl
@[grind =] theorem hasOneFiveInverse_iff {a : M} :
    HasOneFiveInverse a ↔ ∃ x : M, IsOneFiveInverse a x := Iff.rfl
lemma IsOneFiveInverse.hasOneFiveInverse {a x : M} (h : IsOneFiveInverse a x) :
    HasOneFiveInverse a := ⟨x, h⟩

/-- Every element admitting a $(1, 5)$-inverse $x$ is group invertible via $x a x$. -/
theorem HasOneFiveInverse.isGroupInvertible {a : M} (h : HasOneFiveInverse a) :
    IsGroupInvertible a := let ⟨x, hx⟩ := h; ⟨x * a * x, hx.isDrazinInverseOf_mul_self⟩

end OneFiveInverseMonoid

end Ring

section OneFiveInverseBridges

open Papers.arxiv_1301_4314.Ring

variable {M : Type*} [Monoid M]

/-- Every group inverse (index-$1$ Drazin inverse) of $a \in M$ is a $(1, 5)$-inverse of $a$. -/
theorem IsDrazinInverseOf.isOneFiveInverse_of_one {a x : M} (h : IsDrazinInverseOf a x 1) :
    IsOneFiveInverse a x :=
  ⟨by simpa only [pow_one] using h.pow_mul_self, h.commute⟩

/-- Every group-invertible element of a monoid $M$ admits a $(1, 5)$-inverse. -/
theorem IsGroupInvertible.hasOneFiveInverse {a : M} (h : IsGroupInvertible a) :
    HasOneFiveInverse a :=
  let ⟨x, hx⟩ := h; ⟨x, IsDrazinInverseOf.isOneFiveInverse_of_one hx⟩

end OneFiveInverseBridges

namespace Ring

/-- An element of a monoid $M$ admits a $(1, 5)$-inverse if and only if it is group invertible. -/
theorem hasOneFiveInverse_iff_isGroupInvertible {M : Type*} [Monoid M] {a : M} :
    HasOneFiveInverse a ↔ IsGroupInvertible a :=
  ⟨HasOneFiveInverse.isGroupInvertible, IsGroupInvertible.hasOneFiveInverse⟩

section OneFiveInverseMonoidWithZero

variable {M : Type*} [MonoidWithZero M]

/-- Chosen $(1, 5)$-inverse $a^{(1, 5)}$ when one exists, and $0$ otherwise. -/
noncomputable def oneFiveInverse (a : M) : M := by
  classical exact if h : HasOneFiveInverse a then Classical.choose h else 0

lemma oneFiveInverse_def (a : M) :
    oneFiveInverse a =
      (by classical exact if h : HasOneFiveInverse a then Classical.choose h else 0) := rfl

/-- When $a$ admits a $(1, 5)$-inverse, `oneFiveInverse a` satisfies `IsOneFiveInverse a`. -/
theorem HasOneFiveInverse.isOneFiveInverse_oneFiveInverse {a : M} (ha : HasOneFiveInverse a) :
    IsOneFiveInverse a (oneFiveInverse a) := by
  simp only [oneFiveInverse, ha, ↓reduceDIte]; exact Classical.choose_spec ha

/-- When $a$ does not admit a $(1, 5)$-inverse, `oneFiveInverse a = 0`. -/
theorem oneFiveInverse_eq_zero_of_not_hasOneFiveInverse {a : M} (ha : ¬ HasOneFiveInverse a) :
    oneFiveInverse a = 0 := by simp only [oneFiveInverse, ha, ↓reduceDIte]

/-- Unconditional commutation $a \cdot a^{(1, 5)} = a^{(1, 5)} \cdot a$ in a monoid with zero. -/
theorem commute_oneFiveInverse (a : M) : Commute a (oneFiveInverse a) := by
  by_cases ha : HasOneFiveInverse a
  · exact ha.isOneFiveInverse_oneFiveInverse.commute
  · rw [oneFiveInverse_eq_zero_of_not_hasOneFiveInverse ha]; exact Commute.zero_right a

/-- When $a$ admits a $(1, 5)$-inverse, $a \cdot a^{(1, 5)} = a \cdot a^d$. -/
theorem HasOneFiveInverse.mul_oneFiveInverse_eq_mul_drazinInverse {a : M}
    (ha : HasOneFiveInverse a) : a * oneFiveInverse a = a * drazinInverse a := by
  rcases ha.isGroupInvertible with ⟨g, hg⟩
  rw [← hg.eq_drazinInverse]
  exact ha.isOneFiveInverse_oneFiveInverse.mul_eq_mul
    (IsDrazinInverseOf.isOneFiveInverse_of_one hg)

end OneFiveInverseMonoidWithZero

section ConditionNumber

variable {A : Type*} [NormedRing A]

/-- Generalized condition number $\kappa = \|a\| \|a^{(2, l)}_{p, q}\|$ of $a^{(2, l)}_{p, q}$. -/
noncomputable def pqlConditionNumber (a p q : A) : ℝ := ‖a‖ * ‖pqlOuterInverse a p q‖

lemma pqlConditionNumber_def (a p q : A) :
    pqlConditionNumber a p q = ‖a‖ * ‖pqlOuterInverse a p q‖ := rfl

/-- Nonnegativity of `pqlConditionNumber`. -/
theorem pqlConditionNumber_nonneg (a p q : A) : 0 ≤ pqlConditionNumber a p q :=
  mul_nonneg (norm_nonneg a) (norm_nonneg (pqlOuterInverse a p q))

/-- Submultiplicative upper bound $\|a \, a^{(2, l)}_{p, q}\| \le \kappa$. -/
theorem norm_mul_pqlOuterInverse_le_pqlConditionNumber (a p q : A) :
    ‖a * pqlOuterInverse a p q‖ ≤ pqlConditionNumber a p q :=
  norm_mul_le a (pqlOuterInverse a p q)

/-- Submultiplicative upper bound $\|a^{(2, l)}_{p, q} \, a\| \le \kappa$. -/
theorem norm_pqlOuterInverse_mul_le_pqlConditionNumber (a p q : A) :
    ‖pqlOuterInverse a p q * a‖ ≤ pqlConditionNumber a p q :=
  (norm_mul_le (pqlOuterInverse a p q) a).trans_eq (mul_comm _ ‖a‖)

end ConditionNumber

/-! ### 3. Existence characterizations for $a^{(2, l)}_{p, q}$ and $a^{(l)}_{p, q}$ -/

section PQLCharacterizations

variable {𝕜 A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Six-way `List.TFAE` equivalence characterizing the existence of the $(p, q, l)$-outer
generalized inverse $a^{(2, l)}_{p, q}$ for idempotents $p, q \in A$. -/
theorem hasPQLOuterInverse_tfae {a p q : A} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    List.TFAE [
      HasPQLOuterInverse a p q,
      ∃ b : A, b * a * b = b ∧ rightRange 𝕜 b = rightRange 𝕜 p ∧ rightKer 𝕜 b = rightRange 𝕜 q,
      rightKer 𝕜 a ⊓ rightRange 𝕜 p = ⊥ ∧
        IsCompl ((rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 a)) (rightRange 𝕜 q),
      ∃ b : A, b = p * b ∧ p = b * a * p ∧ b * (1 - q) = b ∧ 1 - q = (1 - q) * a * b,
      p ∈ leftRange 𝕜 ((1 - q) * a * p) ∧ 1 - q ∈ rightRange 𝕜 ((1 - q) * a * p),
      ∃ s t : A, p = t * ((1 - q) * a * p) ∧ 1 - q = (1 - q) * a * p * s] := by
  tfae_have 1 → 2 := fun ⟨b, hb⟩ ↦ ⟨b, (isPQLOuterInverse_iff_submodule 𝕜).mp hb⟩
  tfae_have 2 → 3 := by
    rintro ⟨b, hbab, hrb, hkb⟩
    have hb : IsPQLOuterInverse a p q b := (isPQLOuterInverse_iff_submodule 𝕜).mpr ⟨hbab, hrb, hkb⟩
    refine ⟨(Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, ?_⟩
    · rcases Submodule.mem_inf.mp hx with ⟨hax, hxp⟩
      rw [mem_rightKer_iff] at hax
      rw [← hb.mul_left_mul_eq_of_mem_rightRange hxp, mul_assoc, hax, mul_zero]
    · rw [← hb.rightRange_mul_right 𝕜, ← hb.rightKer_mul_right 𝕜]
      exact IsIdempotentElem.isCompl_rightRange_rightKer hb.isIdempotentElem_mul_right
  tfae_have 3 → 4 := by
    rintro ⟨hker, hcompl⟩
    have h1 : (1 : A) ∈ (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 a) ⊔ rightRange 𝕜 q :=
      hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp h1 with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_map.mp hu with ⟨w, hw, rfl⟩
    rcases mem_rightRange_iff.mp hw with ⟨s, rfl⟩
    rcases mem_rightRange_iff.mp hv with ⟨z, rfl⟩
    simp only [LinearMap.mulLeft_apply] at huv
    set b : A := p * s
    have hb1 : b = p * b := by rw [← mul_assoc, hp.eq]
    have hb4 : 1 - q = (1 - q) * a * b := by
      have hmul := congrArg ((1 - q) * ·) huv
      have hqz : (1 - q) * (q * z) = 0 := by
        rw [← mul_assoc, sub_mul, one_mul, hq.eq, sub_self, zero_mul]
      rw [mul_add, hqz, add_zero, mul_one, ← mul_assoc] at hmul; exact hmul.symm
    have hbq : b * q = 0 := by
      have hmul := congrArg (· * q) huv
      rw [add_mul, one_mul, mul_assoc a b q, mul_assoc q z q] at hmul
      have hsub : a * (b * q) = q * (1 - z * q) := by
        rw [mul_sub, mul_one]; exact eq_sub_of_add_eq hmul
      have hbq_mem : b * q ∈ rightRange 𝕜 p :=
        mem_rightRange_iff.mpr ⟨s * q, (mul_assoc p s q).symm⟩
      have habq_left : a * (b * q) ∈ (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 a) :=
        Submodule.mem_map_of_mem hbq_mem
      have habq_right : a * (b * q) ∈ rightRange 𝕜 q := hsub ▸ mul_mem_rightRange q (1 - z * q)
      have habq_zero : a * (b * q) = 0 :=
        Submodule.disjoint_def.mp hcompl.disjoint _ habq_left habq_right
      have hmem_bot : b * q ∈ (⊥ : Submodule 𝕜 A) :=
        hker ▸ Submodule.mem_inf.mpr ⟨mem_rightKer_iff.mpr habq_zero, hbq_mem⟩
      exact (Submodule.mem_bot 𝕜).mp hmem_bot
    have hb3 : b * (1 - q) = b := by rw [mul_sub, mul_one, hbq, sub_zero]
    have hb2 : p = b * a * p := by
      have hmul := congrArg (· * (a * p)) huv
      rw [add_mul, one_mul, mul_assoc a b (a * p), mul_assoc q z (a * p)] at hmul
      have hdiff : a * (p - b * a * p) = q * (z * (a * p)) := by
        rw [mul_sub, mul_assoc b a p]; exact sub_eq_of_eq_add' hmul.symm
      have hp_mem : p - b * a * p ∈ rightRange 𝕜 p :=
        mem_rightRange_iff.mpr ⟨1 - s * a * p, by rw [mul_sub, mul_one]; simp only [b, mul_assoc]⟩
      have hleft : a * (p - b * a * p) ∈ (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 a) :=
        Submodule.mem_map_of_mem hp_mem
      have hright : a * (p - b * a * p) ∈ rightRange 𝕜 q :=
        hdiff ▸ mul_mem_rightRange q (z * (a * p))
      have hzero : a * (p - b * a * p) = 0 :=
        Submodule.disjoint_def.mp hcompl.disjoint _ hleft hright
      have hmem_bot : p - b * a * p ∈ (⊥ : Submodule 𝕜 A) :=
        hker ▸ Submodule.mem_inf.mpr ⟨mem_rightKer_iff.mpr hzero, hp_mem⟩
      exact sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp hmem_bot)
    exact ⟨b, hb1, hb2, hb3, hb4⟩
  tfae_have 4 → 5 := by
    rintro ⟨b, hb1, hb2, hb3, hb4⟩
    refine ⟨mem_leftRange_iff.mpr ⟨b, ?_⟩, mem_rightRange_iff.mpr ⟨b, ?_⟩⟩
    · calc b * ((1 - q) * a * p) = (b * (1 - q)) * a * p := by simp only [mul_assoc]
        _ = p := by rw [hb3, ← hb2]
    · calc (1 - q) * a * p * b = (1 - q) * a * (p * b) := by simp only [mul_assoc]
        _ = 1 - q := by rw [← hb1, ← hb4]
  tfae_have 5 → 6 := by
    rintro ⟨ht', hs'⟩
    rcases mem_leftRange_iff.mp ht' with ⟨t, ht⟩
    rcases mem_rightRange_iff.mp hs' with ⟨s, hs⟩
    exact ⟨s, t, ht.symm, hs.symm⟩
  tfae_have 6 → 1 := by
    rintro ⟨s, t, ht, hs⟩
    set c : A := (1 - q) * a * p
    set b : A := p * s * (1 - q)
    set b' : A := p * t * (1 - q)
    have hqc : (1 - q) * c = c := by simp only [c, ← mul_assoc, hq.one_sub.eq]
    have hcp : c * p = c := by simp only [c, mul_assoc, hp.eq]
    have hb'c : b' * c = p := by
      calc b' * c = p * t * ((1 - q) * c) := by simp only [b', mul_assoc]
        _ = p * (t * c) := by rw [hqc, mul_assoc]
        _ = p := by rw [← ht, hp.eq]
    have hcb : c * b = 1 - q := by
      calc c * b = (c * p) * s * (1 - q) := by simp only [b, mul_assoc]
        _ = (c * s) * (1 - q) := by rw [hcp, mul_assoc]
        _ = 1 - q := by rw [← hs, hq.one_sub.eq]
    have hbb' : b = b' := by
      have h1 : (b' * c) * b = b := by rw [hb'c]; simp only [b, ← mul_assoc, hp.eq]
      have h2 : b' * (c * b) = b' := by rw [hcb]; simp only [b', mul_assoc, hq.one_sub.eq]
      exact h1.symm.trans ((mul_assoc b' c b).trans h2)
    refine ⟨b, (isPQLOuterInverse_iff_peirce_eqns hp hq).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [b, ← mul_assoc, hp.eq]
    · calc p = b' * c := hb'c.symm
        _ = b * ((1 - q) * a * p) := by rw [← hbb']
        _ = (p * s * ((1 - q) * (1 - q))) * a * p := by simp only [b, mul_assoc]
        _ = b * a * p := by rw [hq.one_sub.eq]
    · simp only [b, mul_assoc, hq.one_sub.eq]
    · calc 1 - q = c * b := hcb.symm
        _ = (1 - q) * a * (p * (p * s * (1 - q))) := by simp only [c, b, mul_assoc]
        _ = (1 - q) * a * b := by simp only [b, ← mul_assoc, hp.eq]
  tfae_finish

/-- Direct-sum characterization of `HasPQLOuterInverse` for idempotents $p, q \in A$:
$a^{(2, l)}_{p, q}$ exists iff $K_r(a) \cap R_r(p) = \{0\}$ and $A = a R_r(p) \dotplus R_r(q)$. -/
theorem hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl {a p q : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    HasPQLOuterInverse a p q ↔
      rightKer 𝕜 a ⊓ rightRange 𝕜 p = ⊥ ∧
        IsCompl ((rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 a)) (rightRange 𝕜 q) :=
  (hasPQLOuterInverse_tfae (𝕜 := 𝕜) hp hq).out 1 3

/-- Upgrade characterization: $a^{(l)}_{p, q}$ exists iff $a^{(2, l)}_{p, q}$ exists and
$R_r(a) \cap R_r(q) = \{0\}$. -/
theorem hasPQLGenInverse_iff_hasPQLOuterInverse_and_inf_eq_bot {a p q : A} :
    HasPQLGenInverse a p q ↔ HasPQLOuterInverse a p q ∧ rightRange 𝕜 a ⊓ rightRange 𝕜 q = ⊥ := by
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨hb.isPQLOuterInverse.hasPQLOuterInverse,
      (hb.isCompl_rightRange_rightRange 𝕜).disjoint.eq_bot⟩,
    fun ⟨⟨b, hb⟩, hinf⟩ ↦ ⟨b, hb, ?_⟩⟩
  have hdiff_q : (1 - a * b) * a ∈ rightRange 𝕜 q :=
    hb.rightRange_one_sub_mul_right 𝕜 ▸ mul_mem_rightRange (1 - a * b) a
  have hdiff_a : (1 - a * b) * a ∈ rightRange 𝕜 a :=
    mem_rightRange_iff.mpr ⟨1 - b * a, by rw [mul_sub, mul_one, sub_mul, one_mul, mul_assoc]⟩
  have hzero : (1 - a * b) * a = 0 :=
    (Submodule.mem_bot 𝕜).mp (hinf ▸ Submodule.mem_inf.mpr ⟨hdiff_a, hdiff_q⟩)
  rw [sub_mul, one_mul, sub_eq_zero] at hzero; exact hzero.symm

/-- Three-way `List.TFAE` equivalence characterizing the existence of the $(p, q, l)$-generalized
inverse $a^{(l)}_{p, q}$ for idempotents $p, q \in A$. -/
theorem hasPQLGenInverse_tfae {a p q : A} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    List.TFAE [
      HasPQLGenInverse a p q,
      IsCompl (rightRange 𝕜 a) (rightRange 𝕜 q) ∧ IsCompl (rightKer 𝕜 a) (rightRange 𝕜 p),
      IsCompl ((rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 a)) (rightRange 𝕜 q) ∧
        rightRange 𝕜 a ⊓ rightRange 𝕜 q = ⊥ ∧ rightKer 𝕜 a ⊓ rightRange 𝕜 p = ⊥] := by
  tfae_have 1 → 2 := fun ⟨b, hb⟩ ↦
    ⟨hb.isCompl_rightRange_rightRange 𝕜, hb.isCompl_rightKer_rightRange 𝕜⟩
  tfae_have 2 → 3 := by
    rintro ⟨h1, h2⟩
    have hmap : (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 a) = rightRange 𝕜 a := by
      refine le_antisymm (by rw [map_mulLeft_rightRange]; exact rightRange_mul_le a p) fun y hy ↦ ?_
      rcases mem_rightRange_iff.mp hy with ⟨x, rfl⟩
      have hx : x ∈ rightKer 𝕜 a ⊔ rightRange 𝕜 p :=
        h2.codisjoint.eq_top.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [mem_rightKer_iff] at hu; rw [mul_add, hu, zero_add]
      exact Submodule.mem_map_of_mem hv
    exact ⟨hmap.symm ▸ h1, h1.disjoint.eq_bot, h2.disjoint.eq_bot⟩
  tfae_have 3 → 1 := by
    rintro ⟨hcompl, hra, hka⟩
    exact (hasPQLGenInverse_iff_hasPQLOuterInverse_and_inf_eq_bot (𝕜 := 𝕜)).mpr
      ⟨(hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl (𝕜 := 𝕜) hp hq).mpr ⟨hka, hcompl⟩, hra⟩
  tfae_finish

/-- Double direct-sum characterization of `HasPQLGenInverse` for idempotents $p, q \in A$:
$a^{(l)}_{p, q}$ exists iff $A = R_r(a) \dotplus R_r(q)$ and $A = K_r(a) \dotplus R_r(p)$. -/
theorem hasPQLGenInverse_iff_isCompl {a p q : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    HasPQLGenInverse a p q ↔
      IsCompl (rightRange 𝕜 a) (rightRange 𝕜 q) ∧ IsCompl (rightKer 𝕜 a) (rightRange 𝕜 p) :=
  (hasPQLGenInverse_tfae (𝕜 := 𝕜) hp hq).out 1 2

end PQLCharacterizations

end Ring

/-! ### 4. Kato's directed and symmetric subspace gaps -/

namespace Submodule

section GapDefs

variable {𝕜 X : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- Kato's directed gap $\delta(M, N)$ from a submodule $M$ to a submodule $N$: $0$ when
$M = \bot$, and $\sup \{\mathrm{dist}(x, N) \mid x \in M,\, \|x\| = 1\}$ otherwise. -/
noncomputable def directedGap (M N : Submodule 𝕜 X) : ℝ := by
  classical
  exact if M = ⊥ then 0
    else sSup ((fun x : X ↦ Metric.infDist x (N : Set X)) '' {x ∈ (M : Set X) | ‖x‖ = 1})

lemma directedGap_def (M N : Submodule 𝕜 X) :
    directedGap M N = (by
      classical
      exact if M = ⊥ then 0
        else sSup ((fun x : X ↦ Metric.infDist x (N : Set X)) '' {x ∈ (M : Set X) | ‖x‖ = 1})) :=
  rfl

/-- Kato's symmetric subspace gap $\hat{\delta}(M, N) = \max\{\delta(M, N), \delta(N, M)\}$. -/
noncomputable def subspaceGap (M N : Submodule 𝕜 X) : ℝ :=
  max (directedGap M N) (directedGap N M)

lemma subspaceGap_def (M N : Submodule 𝕜 X) :
    subspaceGap M N = max (directedGap M N) (directedGap N M) := rfl

@[simp, grind =] theorem bot_directedGap (N : Submodule 𝕜 X) :
    directedGap (⊥ : Submodule 𝕜 X) N = 0 := by classical simp [directedGap]

/-- For $M \ne \bot$, `directedGap M N` equals the supremum of `Metric.infDist x N` over unit
vectors $x \in M$. -/
theorem directedGap_eq_sSup_of_ne_bot {M N : Submodule 𝕜 X} (hM : M ≠ ⊥) :
    directedGap M N =
      sSup ((fun x : X ↦ Metric.infDist x (N : Set X)) '' {x ∈ (M : Set X) | ‖x‖ = 1}) := by
  classical simp [directedGap, hM]

/-- Symmetry of the subspace gap: $\hat{\delta}(M, N) = \hat{\delta}(N, M)$. -/
theorem subspaceGap_comm (M N : Submodule 𝕜 X) : subspaceGap M N = subspaceGap N M :=
  max_comm (directedGap M N) (directedGap N M)

/-- Left directed-gap bound $\delta(M, N) \le \hat{\delta}(M, N)$. -/
theorem directedGap_le_subspaceGap_left (M N : Submodule 𝕜 X) :
    directedGap M N ≤ subspaceGap M N := le_max_left _ _

/-- Right directed-gap bound $\delta(N, M) \le \hat{\delta}(M, N)$. -/
theorem directedGap_le_subspaceGap_right (M N : Submodule 𝕜 X) :
    directedGap N M ≤ subspaceGap M N := le_max_right _ _

@[simp, grind =] theorem subspaceGap_le_iff {M N : Submodule 𝕜 X} {C : ℝ} :
    subspaceGap M N ≤ C ↔ directedGap M N ≤ C ∧ directedGap N M ≤ C := max_le_iff

@[simp, grind =] theorem subspaceGap_lt_iff {M N : Submodule 𝕜 X} {C : ℝ} :
    subspaceGap M N < C ↔ directedGap M N < C ∧ directedGap N M < C := max_lt_iff

/-- Every vector $x \in X$ and $\varepsilon > 0$ admit $y \in N$ with
$\|x - y\| < \mathrm{dist}(x, N) + \varepsilon$. -/
theorem exists_mem_norm_sub_lt_of_mem (N : Submodule 𝕜 X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ N, ‖x - y‖ < Metric.infDist x (N : Set X) + ε := by
  have hlt : Metric.infDist x (N : Set X) < Metric.infDist x (N : Set X) + ε :=
    lt_add_of_pos_right _ hε
  rcases (Metric.infDist_lt_iff ⟨0, N.zero_mem⟩).mp hlt with ⟨y, hy, hdist⟩
  rw [dist_eq_norm] at hdist; exact ⟨y, hy, hdist⟩

end GapDefs

section GapNormedSpace

open scoped Pointwise

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma unitSphere_nonempty_of_ne_bot {M : Submodule 𝕜 X} (hM : M ≠ ⊥) :
    {x ∈ (M : Set X) | ‖x‖ = 1}.Nonempty := by
  rcases (Submodule.ne_bot_iff M).mp hM with ⟨y, hyM, hy0⟩
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  set c : 𝕜 := algebraMap ℝ 𝕜 ‖y‖
  refine ⟨c⁻¹ • y, M.smul_mem c⁻¹ hyM, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y),
    inv_mul_cancel₀ hny]

private lemma bddAbove_image_infDist_unitSphere (M N : Submodule 𝕜 X) :
    BddAbove ((fun x : X ↦ Metric.infDist x (N : Set X)) '' {x ∈ (M : Set X) | ‖x‖ = 1}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, ⟨-, hx1⟩, rfl⟩
  exact (Metric.infDist_le_dist_of_mem N.zero_mem).trans_eq (by rw [dist_zero_right, hx1])

private lemma smul_coe_submodule_of_ne_zero {c : 𝕜} (hc : c ≠ 0) (N : Submodule 𝕜 X) :
    c • (N : Set X) = (N : Set X) := by
  ext y; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc]
  exact ⟨fun h ↦ SetLike.mem_coe.mpr (by simpa only [smul_inv_smul₀ hc] using N.smul_mem c h),
    fun h ↦ N.smul_mem c⁻¹ h⟩

/-- Upper bound criterion for `directedGap` from unit vectors in $M$. -/
theorem directedGap_le_of_forall_unit {M N : Submodule 𝕜 X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ M, ‖x‖ = 1 → Metric.infDist x (N : Set X) ≤ C) : directedGap M N ≤ C := by
  by_cases hM : M = ⊥
  · rw [hM, bot_directedGap]; exact hC
  · rw [directedGap_eq_sSup_of_ne_bot hM]
    refine csSup_le ((unitSphere_nonempty_of_ne_bot hM).image _) ?_
    rintro _ ⟨x, ⟨hxM, hx1⟩, rfl⟩; exact h x hxM hx1

/-- Upper bound criterion for `directedGap` from homogeneous distance bounds on $M$. -/
theorem directedGap_le_of_infDist_le_mul_norm {M N : Submodule 𝕜 X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ M, Metric.infDist x (N : Set X) ≤ C * ‖x‖) : directedGap M N ≤ C :=
  directedGap_le_of_forall_unit hC fun x hxM hx1 ↦ (h x hxM).trans_eq (by rw [hx1, mul_one])

/-- Nonnegativity of Kato's directed gap: $0 \le \delta(M, N)$. -/
theorem directedGap_nonneg (M N : Submodule 𝕜 X) : 0 ≤ directedGap M N := by
  by_cases hM : M = ⊥
  · rw [hM, bot_directedGap]
  · rw [directedGap_eq_sSup_of_ne_bot hM]
    rcases unitSphere_nonempty_of_ne_bot hM with ⟨u, hu⟩
    exact Metric.infDist_nonneg.trans
      (le_csSup (bddAbove_image_infDist_unitSphere M N) ⟨u, hu, rfl⟩)

/-- Kato's directed gap is bounded above by $1$: $\delta(M, N) \le 1$. -/
theorem directedGap_le_one (M N : Submodule 𝕜 X) : directedGap M N ≤ 1 :=
  directedGap_le_of_forall_unit zero_le_one fun _ _ hx1 ↦
    (Metric.infDist_le_dist_of_mem N.zero_mem).trans_eq (by rw [dist_zero_right, hx1])

/-- Nonnegativity of Kato's symmetric subspace gap: $0 \le \hat{\delta}(M, N)$. -/
theorem subspaceGap_nonneg (M N : Submodule 𝕜 X) : 0 ≤ subspaceGap M N :=
  le_max_of_le_left (directedGap_nonneg M N)

/-- Kato's symmetric subspace gap is bounded above by $1$: $\hat{\delta}(M, N) \le 1$. -/
theorem subspaceGap_le_one (M N : Submodule 𝕜 X) : subspaceGap M N ≤ 1 :=
  max_le (directedGap_le_one M N) (directedGap_le_one N M)

/-- Homogeneous distance inequality $\mathrm{dist}(x, N) \le \delta(M, N) \|x\|$ for $x \in M$. -/
theorem infDist_le_directedGap_mul_norm {M N : Submodule 𝕜 X} {x : X} (hx : x ∈ M) :
    Metric.infDist x (N : Set X) ≤ directedGap M N * ‖x‖ := by
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero, mul_zero, Metric.infDist_zero_of_mem N.zero_mem]
  · have hM : M ≠ ⊥ := fun hbot ↦ hx0 ((Submodule.mem_bot 𝕜).mp (hbot ▸ hx))
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    set c : 𝕜 := algebraMap ℝ 𝕜 ‖x‖
    have hc : c ≠ 0 := by
      intro hc0; apply hnx
      have hn0 := congrArg norm hc0
      simpa only [c, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x), norm_zero] using hn0
    set u : X := c⁻¹ • x
    have huM : u ∈ M := M.smul_mem c⁻¹ hx
    have hu1 : ‖u‖ = 1 := by
      simp only [u, c, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x),
        inv_mul_cancel₀ hnx]
    have hcu : c • u = x := smul_inv_smul₀ hc x
    have hdist : Metric.infDist x (N : Set X) = Metric.infDist u (N : Set X) * ‖x‖ := by
      calc Metric.infDist x (N : Set X)
          = Metric.infDist (c • u) (c • (N : Set X)) := by
              rw [hcu, smul_coe_submodule_of_ne_zero hc N]
        _ = ‖c‖ * Metric.infDist u (N : Set X) := infDist_smul₀ c (N : Set X) u
        _ = Metric.infDist u (N : Set X) * ‖x‖ := by
              simp only [c, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x), mul_comm]
    rw [hdist, directedGap_eq_sSup_of_ne_bot hM]
    exact mul_le_mul_of_nonneg_right
      (le_csSup (bddAbove_image_infDist_unitSphere M N) ⟨u, ⟨huM, hu1⟩, rfl⟩) (norm_nonneg x)

/-- Homogeneous distance inequality $\mathrm{dist}(x, N) \le \hat{\delta}(M, N) \|x\|$ for
$x \in M$. -/
theorem infDist_le_subspaceGap_mul_norm {M N : Submodule 𝕜 X} {x : X} (hx : x ∈ M) :
    Metric.infDist x (N : Set X) ≤ subspaceGap M N * ‖x‖ :=
  (infDist_le_directedGap_mul_norm hx).trans
    (mul_le_mul_of_nonneg_right (directedGap_le_subspaceGap_left M N) (norm_nonneg x))

/-- If $M \le N$, then $\delta(M, N) = 0$. -/
theorem directedGap_eq_zero_of_le {M N : Submodule 𝕜 X} (hle : M ≤ N) :
    directedGap M N = 0 :=
  le_antisymm
    (directedGap_le_of_forall_unit le_rfl fun _ hxM _ ↦
      (Metric.infDist_zero_of_mem (hle hxM)).le)
    (directedGap_nonneg M N)

@[simp] theorem directedGap_self (M : Submodule 𝕜 X) : directedGap M M = 0 :=
  directedGap_eq_zero_of_le le_rfl

@[simp] theorem subspaceGap_self (M : Submodule 𝕜 X) : subspaceGap M M = 0 := by
  simp [subspaceGap]

/-- For a closed subspace $N \subseteq X$, $\delta(M, N) = 0$ if and only if $M \le N$. -/
theorem directedGap_eq_zero_iff {M N : Submodule 𝕜 X} (hN : IsClosed (N : Set X)) :
    directedGap M N = 0 ↔ M ≤ N := by
  refine ⟨fun h0 x hxM ↦ ?_, directedGap_eq_zero_of_le⟩
  have hle : Metric.infDist x (N : Set X) ≤ 0 := by
    simpa only [h0, zero_mul] using infDist_le_directedGap_mul_norm (N := N) hxM
  have hdist0 : Metric.infDist x (N : Set X) = 0 := le_antisymm hle Metric.infDist_nonneg
  exact (hN.mem_iff_infDist_zero ⟨0, N.zero_mem⟩).mpr hdist0

/-- For closed subspaces $M, N \subseteq X$, $\hat{\delta}(M, N) = 0$ if and only if $M = N$. -/
theorem subspaceGap_eq_zero_iff {M N : Submodule 𝕜 X}
    (hM : IsClosed (M : Set X)) (hN : IsClosed (N : Set X)) :
    subspaceGap M N = 0 ↔ M = N := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ subspaceGap_self M⟩
  have hle : subspaceGap M N ≤ 0 := h0.le
  rw [subspaceGap_le_iff] at hle
  have hMN : directedGap M N = 0 := le_antisymm hle.1 (directedGap_nonneg M N)
  have hNM : directedGap N M = 0 := le_antisymm hle.2 (directedGap_nonneg N M)
  exact le_antisymm ((directedGap_eq_zero_iff hN).mp hMN) ((directedGap_eq_zero_iff hM).mp hNM)

end GapNormedSpace

end Submodule

end Papers.arxiv_1301_4314
