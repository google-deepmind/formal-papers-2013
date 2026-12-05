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
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Controlled-Invariant Subspace Families, Feedback Friends, and the Gap Metric

Formalization of the geometric control foundations in Section 2.2 of *On a connection between the
reliability of multi-channel systems and the notion of controlled-invariance entropy*
(`arXiv:1302.2386`):

1. **Controlled-invariant subspace families and supremal element**: `controlledInvariantFamily`,
   closure under `⊥`, finite joins `⊔`, and arbitrary suprema `⨆`, the supremal
   controlled-invariant subspace `supremalControlledInvariant`, Wonham's decreasing
   invariance-subspace algorithm `isaStep` stabilizing at `Fintype.card n`, and Lemma 1
   (`lemma1_supremal_channelInvariant`) giving the unique greatest $(A, B_{\neg j})$-invariant
   subspace `supremalChannelInvariant`.
2. **Feedback-friend characterization**: `IsABFriend` and `IsChannelFriend`,
   `isControlledInvariant_iff_exists_friend` via `Matrix.isControlledInvariant_iff_exists_friend`
   (`PaperLib.Optimization.Control.DisturbanceDecoupling`), and Theorem 1
   (`theorem1_channelInvariant_iff_friend` and `theorem1_joint_channels`).
3. **Simultaneous invariance inclusion**: `remark_simultaneous_le_iInf` showing that a subspace
   $(A, B_{\neg j})$-invariant for every channel mode lies in the intersection of the channelwise
   supremal subspaces.
4. **Gap metric on Euclidean subspaces**: `euclideanSubspaceGap` via
   `Submodule.projectionGap`, nonnegativity, symmetry, identity of indiscernibles, triangle
   inequality, unit upper bound, and exact calculations for `⊥` vs. `⊤` and orthogonal coordinate
   axes in `Fin 2`.

## Main declarations

- `Papers.arxiv_1302_2386.controlledInvariantFamily`,
  `Papers.arxiv_1302_2386.supremalControlledInvariant`,
  `Papers.arxiv_1302_2386.isGreatest_supremalControlledInvariant`,
  `Papers.arxiv_1302_2386.existsUnique_supremalControlledInvariant`,
  `Papers.arxiv_1302_2386.isaStep`,
  `Papers.arxiv_1302_2386.isaStep_card_eq_supremalControlledInvariant`.
- `Papers.arxiv_1302_2386.supremalChannelInvariant`,
  `Papers.arxiv_1302_2386.lemma1_supremal_channelInvariant`.
- `Papers.arxiv_1302_2386.IsABFriend`, `Papers.arxiv_1302_2386.IsChannelFriend`,
  `Papers.arxiv_1302_2386.isControlledInvariant_iff_exists_friend`,
  `Papers.arxiv_1302_2386.theorem1_channelInvariant_iff_friend`,
  `Papers.arxiv_1302_2386.theorem1_joint_channels`.
- `Papers.arxiv_1302_2386.remark_simultaneous_le_iInf`.
- `Papers.arxiv_1302_2386.euclideanSubspaceGap`,
  `Papers.arxiv_1302_2386.euclideanSubspaceGap_triangle`,
  `Papers.arxiv_1302_2386.euclideanSubspaceGap_fin_two_axes`.

## Source correspondence

- `main.tex` (`\label{sec:Prelim}`, lines 178–230):
  - Lemma 1 (`\label{L1}`, lines 179–181): `supremalControlledInvariant`,
    `supremalChannelInvariant`, `lemma1_supremal_channelInvariant`.
  - Theorem 1 (`\label{T1}`, Eqs. (3)–(7), lines 184–207): `IsABFriend`, `IsChannelFriend`,
    `isControlledInvariant_iff_exists_friend`, `theorem1_channelInvariant_iff_friend`,
    `theorem1_joint_channels`.
  - Remark (lines 214–216): `remark_simultaneous_le_iInf`.
  - Gap metric (Eq. (10), lines 226–230): `euclideanSubspaceGap` and its metric properties.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1302_2386

open scoped Matrix

/-! ### 1. Controlled-invariant subspace families and supremal element -/

section ControlledInvariantFamily

section FieldFamily
variable {K n m : Type*} [Field K] [Fintype n] [Fintype m]

/-- Family $\mathfrak{I}(A, B; \mathscr{F})$ of $(A, B)$-controlled-invariant subspaces contained
in `F`. -/
def controlledInvariantFamily (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) : Set (Submodule K (n → K)) :=
  { V | V ≤ F ∧ A.IsControlledInvariant B V }

/-- Defining set-comprehension formula for `controlledInvariantFamily`. -/
theorem controlledInvariantFamily_def (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) :
    controlledInvariantFamily A B F = { V | V ≤ F ∧ A.IsControlledInvariant B V } := by
  rw [controlledInvariantFamily]

/-- Membership characterization for `controlledInvariantFamily`. -/
@[simp, grind =]
lemma mem_controlledInvariantFamily_iff {A : Matrix n n K} {B : Matrix n m K}
    {F V : Submodule K (n → K)} :
    V ∈ controlledInvariantFamily A B F ↔ V ≤ F ∧ A.IsControlledInvariant B V := by
  rw [controlledInvariantFamily_def]
  rfl

/-- The zero subspace belongs to `controlledInvariantFamily A B F`. -/
theorem bot_mem_controlledInvariantFamily (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) :
    (⊥ : Submodule K (n → K)) ∈ controlledInvariantFamily A B F :=
  ⟨bot_le, Matrix.IsControlledInvariant.bot A B⟩

/-- Arbitrary suprema of $(A, B)$-controlled-invariant subspaces contained in `F` remain in
`controlledInvariantFamily A B F`. -/
theorem iSup_mem_controlledInvariantFamily {ι : Type*} {A : Matrix n n K} {B : Matrix n m K}
    {F : Submodule K (n → K)} {V : ι → Submodule K (n → K)}
    (hV : ∀ i, V i ∈ controlledInvariantFamily A B F) :
    (⨆ i, V i) ∈ controlledInvariantFamily A B F := by
  rw [mem_controlledInvariantFamily_iff]
  refine ⟨iSup_le fun i ↦ (mem_controlledInvariantFamily_iff.mp (hV i)).1, ?_⟩
  exact LinearMap.IsControlledInvariant.iSup fun i ↦
    (mem_controlledInvariantFamily_iff.mp (hV i)).2

/-- Binary joins of $(A, B)$-controlled-invariant subspaces contained in `F` remain in
`controlledInvariantFamily A B F`. -/
theorem sup_mem_controlledInvariantFamily {A : Matrix n n K} {B : Matrix n m K}
    {F V₁ V₂ : Submodule K (n → K)} (h₁ : V₁ ∈ controlledInvariantFamily A B F)
    (h₂ : V₂ ∈ controlledInvariantFamily A B F) :
    V₁ ⊔ V₂ ∈ controlledInvariantFamily A B F :=
  ⟨sup_le h₁.1 h₂.1, Matrix.IsControlledInvariant.sup h₁.2 h₂.2⟩

/-- The supremal $(A, B)$-controlled-invariant subspace contained in `F`. -/
def supremalControlledInvariant (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) : Submodule K (n → K) :=
  sSup (controlledInvariantFamily A B F)

/-- Defining supremum formula for `supremalControlledInvariant`. -/
theorem supremalControlledInvariant_def (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) :
    supremalControlledInvariant A B F = sSup (controlledInvariantFamily A B F) := by
  rw [supremalControlledInvariant]

/-- `supremalControlledInvariant A B F` is the greatest element of
`controlledInvariantFamily A B F`. -/
theorem isGreatest_supremalControlledInvariant (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) :
    IsGreatest (controlledInvariantFamily A B F) (supremalControlledInvariant A B F) := by
  refine ⟨?_, fun V hV ↦ ?_⟩
  · rw [supremalControlledInvariant_def, sSup_eq_iSup']
    exact iSup_mem_controlledInvariantFamily (V := fun V : controlledInvariantFamily A B F ↦ V.1)
      fun V ↦ V.2
  · rw [supremalControlledInvariant_def]
    exact le_sSup hV

/-- Uniqueness of the greatest element of `controlledInvariantFamily A B F`. -/
theorem existsUnique_supremalControlledInvariant (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) :
    ∃! V, IsGreatest (controlledInvariantFamily A B F) V :=
  ⟨supremalControlledInvariant A B F, isGreatest_supremalControlledInvariant A B F,
    fun _ hV ↦ hV.unique (isGreatest_supremalControlledInvariant A B F)⟩

/-- The supremal controlled-invariant subspace contained in `F` is a submodule of `F`. -/
theorem supremalControlledInvariant_le (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) :
    supremalControlledInvariant A B F ≤ F :=
  (mem_controlledInvariantFamily_iff.mp
    (isGreatest_supremalControlledInvariant A B F).1).1

/-- The supremal controlled-invariant subspace contained in `F` is $(A, B)$-controlled invariant.
-/
theorem isControlledInvariant_supremalControlledInvariant (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) :
    A.IsControlledInvariant B (supremalControlledInvariant A B F) :=
  (mem_controlledInvariantFamily_iff.mp
    (isGreatest_supremalControlledInvariant A B F).1).2

/-- Every $(A, B)$-controlled-invariant subspace contained in `F` lies in
`supremalControlledInvariant A B F`. -/
theorem le_supremalControlledInvariant {A : Matrix n n K} {B : Matrix n m K}
    {F V : Submodule K (n → K)} (hVF : V ≤ F) (hV : A.IsControlledInvariant B V) :
    V ≤ supremalControlledInvariant A B F :=
  (isGreatest_supremalControlledInvariant A B F).2
    (mem_controlledInvariantFamily_iff.mpr ⟨hVF, hV⟩)

/-- Monotonicity of `supremalControlledInvariant` in the ambient constraint subspace `F`. -/
theorem supremalControlledInvariant_mono {A : Matrix n n K} {B : Matrix n m K}
    {F₁ F₂ : Submodule K (n → K)} (hF : F₁ ≤ F₂) :
    supremalControlledInvariant A B F₁ ≤ supremalControlledInvariant A B F₂ :=
  le_supremalControlledInvariant ((supremalControlledInvariant_le A B F₁).trans hF)
    (isControlledInvariant_supremalControlledInvariant A B F₁)

/-- Decreasing invariant-subspace algorithm (ISA) iteration starting from `F` and intersecting
with the preimage of the previous iterate under `(A, B)`. -/
def isaStep (A : Matrix n n K) (B : Matrix n m K) (F : Submodule K (n → K)) :
    ℕ → Submodule K (n → K)
  | 0 => F
  | k + 1 =>
    F ⊓ Matrix.outputNullingPreimage A B (0 : Matrix Empty n K) (0 : Matrix Empty m K)
      (isaStep A B F k)

/-- Structural `Nat.rec` formula for `isaStep`. -/
theorem isaStep_def (A : Matrix n n K) (B : Matrix n m K) (F : Submodule K (n → K)) :
    isaStep A B F =
      Nat.rec F (fun _ V ↦
        F ⊓ Matrix.outputNullingPreimage A B
          (0 : Matrix Empty n K) (0 : Matrix Empty m K) V) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [isaStep, ih]

/-- Initial step of the ISA iteration equals `F`. -/
@[simp, grind =]
lemma isaStep_zero (A : Matrix n n K) (B : Matrix n m K) (F : Submodule K (n → K)) :
    isaStep A B F 0 = F := by
  rw [isaStep_def]
  rfl

/-- Inductive step of the ISA iteration. -/
@[simp, grind =]
lemma isaStep_succ (A : Matrix n n K) (B : Matrix n m K) (F : Submodule K (n → K)) (k : ℕ) :
    isaStep A B F (k + 1) =
      F ⊓ Matrix.outputNullingPreimage A B (0 : Matrix Empty n K) (0 : Matrix Empty m K)
        (isaStep A B F k) := by
  rw [isaStep_def]

/-- Antitonicity of `isaStep A B F` in the iteration step `k`. -/
theorem isaStep_antitone (A : Matrix n n K) (B : Matrix n m K) (F : Submodule K (n → K)) :
    Antitone (isaStep A B F) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero =>
    rw [isaStep_succ, isaStep_zero]
    exact inf_le_left
  | succ k ih =>
    rw [isaStep_succ, isaStep_succ]
    exact inf_le_inf_left F (Matrix.outputNullingPreimage_mono ih)

/-- Once `isaStep A B F` stabilizes at step `k`, all subsequent steps `N ≥ k` coincide with
step `k`. -/
theorem isaStep_eq_of_succ_eq {A : Matrix n n K} {B : Matrix n m K} {F : Submodule K (n → K)}
    {k : ℕ} (hfix : isaStep A B F (k + 1) = isaStep A B F k) {N : ℕ} (hN : k ≤ N) :
    isaStep A B F N = isaStep A B F k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, isaStep_succ, ih, ← isaStep_succ, hfix]

/-- Every $(A, B)$-controlled-invariant subspace contained in `F` lies in every iterate
`isaStep A B F k`. -/
theorem le_isaStep_of_mem_controlledInvariantFamily {A : Matrix n n K} {B : Matrix n m K}
    {F V : Submodule K (n → K)} (hV : V ∈ controlledInvariantFamily A B F) (k : ℕ) :
    V ≤ isaStep A B F k := by
  rw [mem_controlledInvariantFamily_iff] at hV
  induction k with
  | zero =>
    rw [isaStep_zero]
    exact hV.1
  | succ k ih =>
    rw [isaStep_succ]
    refine le_inf hV.1 ?_
    exact (isControlledInvariant_iff_le_outputNullingPreimage.mp hV.2).trans
      (Matrix.outputNullingPreimage_mono ih)

end FieldFamily

section FieldISA
variable {K n m : Type*} [Field K] [Fintype n] [Fintype m]

private lemma isaStep_card_add_one (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) :
    isaStep A B F (Fintype.card n + 1) = isaStep A B F (Fintype.card n) := by
  let V := isaStep A B F
  let d := Fintype.card n
  by_contra hne
  have hstrict : ∀ j ≤ d, V (j + 1) < V j := by
    intro j hj
    refine lt_of_le_of_ne (isaStep_antitone A B F (Nat.le_succ j)) fun heq ↦ ?_
    exact hne ((isaStep_eq_of_succ_eq heq (by omega)).trans (isaStep_eq_of_succ_eq heq hj).symm)
  have hfin : ∀ j ≤ d + 1, Module.finrank K (V j) + j ≤ d := by
    intro j
    induction j with
    | zero =>
      intro _
      have hle : Module.finrank K (V 0) ≤ d :=
        (Submodule.finrank_le (V 0)).trans_eq (Module.finrank_fintype_fun_eq_card K)
      omega
    | succ j ih =>
      intro hj
      have hj' : j ≤ d := by omega
      have hlt : Module.finrank K (V (j + 1)) < Module.finrank K (V j) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict j hj')
      have ihj := ih (by omega)
      omega
  have hcontra := hfin (d + 1) le_rfl
  omega

/-- For every step `N ≥ Fintype.card n`, `isaStep A B F N` stabilizes at step `Fintype.card n`.
-/
theorem isaStep_eq_of_card_le {A : Matrix n n K} {B : Matrix n m K} {F : Submodule K (n → K)}
    {N : ℕ} (hN : Fintype.card n ≤ N) :
    isaStep A B F N = isaStep A B F (Fintype.card n) :=
  isaStep_eq_of_succ_eq (isaStep_card_add_one A B F) hN

/-- Over a field, Wonham's decreasing ISA iteration reaches `supremalControlledInvariant A B F`
at step `Fintype.card n`. -/
theorem isaStep_card_eq_supremalControlledInvariant (A : Matrix n n K) (B : Matrix n m K)
    (F : Submodule K (n → K)) :
    isaStep A B F (Fintype.card n) = supremalControlledInvariant A B F := by
  have hfix : isaStep A B F (Fintype.card n + 1) = isaStep A B F (Fintype.card n) :=
    isaStep_card_add_one A B F
  have hmem : isaStep A B F (Fintype.card n) ∈ controlledInvariantFamily A B F := by
    rw [mem_controlledInvariantFamily_iff, isControlledInvariant_iff_le_outputNullingPreimage]
    have hle : isaStep A B F (Fintype.card n) ≤
        F ⊓ Matrix.outputNullingPreimage A B (0 : Matrix Empty n K) (0 : Matrix Empty m K)
          (isaStep A B F (Fintype.card n)) := by
      rw [← isaStep_succ, hfix]
    exact ⟨hle.trans inf_le_left, hle.trans inf_le_right⟩
  refine le_antisymm ((isGreatest_supremalControlledInvariant A B F).2 hmem) ?_
  exact le_isaStep_of_mem_controlledInvariantFamily
    (isGreatest_supremalControlledInvariant A B F).1 (Fintype.card n)

end FieldISA

section ChannelSupremal
variable {K n : Type*} [Field K] [Fintype n] {N : ℕ} {r : Fin N → ℕ}

/-- Supremal $(A, B_{\neg j})$-invariant subspace contained in `F` for channel mode
`j : Option (Fin N)`. -/
def supremalChannelInvariant (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (F : Submodule K (n → K)) : Submodule K (n → K) :=
  supremalControlledInvariant A (negBlockMatrix B j) F

/-- Defining formula for `supremalChannelInvariant`. -/
theorem supremalChannelInvariant_def (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (F : Submodule K (n → K)) :
    supremalChannelInvariant A B j F = supremalControlledInvariant A (negBlockMatrix B j) F := by
  rw [supremalChannelInvariant]

private lemma channelInvariantSet_eq (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (F : Submodule K (n → K)) :
    { V : Submodule K (n → K) | V ≤ F ∧ IsNegChannelInvariant A B j V } =
      controlledInvariantFamily A (negBlockMatrix B j) F := by
  ext V
  rw [Set.mem_ofPred_eq, mem_controlledInvariantFamily_iff,
    isNegChannelInvariant_iff_isControlledInvariant]

/-- `supremalChannelInvariant A B j F` is the greatest $(A, B_{\neg j})$-invariant subspace
contained in `F`. -/
theorem isGreatest_supremalChannelInvariant (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (F : Submodule K (n → K)) :
    IsGreatest { V : Submodule K (n → K) | V ≤ F ∧ IsNegChannelInvariant A B j V }
      (supremalChannelInvariant A B j F) := by
  rw [channelInvariantSet_eq, supremalChannelInvariant_def]
  exact isGreatest_supremalControlledInvariant A (negBlockMatrix B j) F

/-- Uniqueness of the greatest $(A, B_{\neg j})$-invariant subspace contained in `F`. -/
theorem existsUnique_supremalChannelInvariant (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (F : Submodule K (n → K)) :
    ∃! V, IsGreatest { V : Submodule K (n → K) | V ≤ F ∧ IsNegChannelInvariant A B j V } V := by
  rw [channelInvariantSet_eq]
  exact existsUnique_supremalControlledInvariant A (negBlockMatrix B j) F

/-- For every channel mode `j : Option (Fin N)` and every subspace `F ≤ X`, `F` contains a unique
greatest $(A, B_{\neg j})$-invariant subspace `supremalChannelInvariant A B j F`, which also lies
inside `X`. -/
theorem lemma1_supremal_channelInvariant (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    {X F : Submodule K (n → K)} (hFX : F ≤ X) :
    IsGreatest { V : Submodule K (n → K) | V ≤ F ∧ IsNegChannelInvariant A B j V }
      (supremalChannelInvariant A B j F) ∧
      (∃! V, IsGreatest { V : Submodule K (n → K) | V ≤ F ∧ IsNegChannelInvariant A B j V } V) ∧
      supremalChannelInvariant A B j F ≤ X :=
  ⟨isGreatest_supremalChannelInvariant A B j F,
    existsUnique_supremalChannelInvariant A B j F,
    (isGreatest_supremalChannelInvariant A B j F).1.1.trans hFX⟩

/-- Channelwise specialization of `lemma1_supremal_channelInvariant` for every single-channel
failure mode `some j` with `j : Fin N`. -/
theorem lemma1_supremal_channelInvariant_channels (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) {X F : Submodule K (n → K)} (hFX : F ≤ X) :
    ∀ j : Fin N,
      IsGreatest { V : Submodule K (n → K) | V ≤ F ∧ IsNegChannelInvariant A B (some j) V }
        (supremalChannelInvariant A B (some j) F) ∧
        (∃! V, IsGreatest
          { V : Submodule K (n → K) | V ≤ F ∧ IsNegChannelInvariant A B (some j) V } V) ∧
        supremalChannelInvariant A B (some j) F ≤ X :=
  fun j ↦ lemma1_supremal_channelInvariant A B (some j) hFX

end ChannelSupremal

end ControlledInvariantFamily

/-! ### 2. Feedback-friend characterization -/

section FeedbackFriend

section FriendDefs
variable {K n m : Type*} [CommRing K] [Fintype n]

/-- State-feedback friend predicate: `F` renders `V` $(A + B F)$-invariant. -/
def IsABFriend [Fintype m] (A : Matrix n n K) (B : Matrix n m K)
    (V : Submodule K (n → K)) (F : Matrix m n K) : Prop :=
  V.map (A + B * F).mulVecLin ≤ V

/-- Defining submodule containment formula for `IsABFriend`. -/
theorem isABFriend_def [Fintype m] (A : Matrix n n K) (B : Matrix n m K)
    (V : Submodule K (n → K)) (F : Matrix m n K) :
    IsABFriend A B V F = (V.map (A + B * F).mulVecLin ≤ V) := by
  rw [IsABFriend]

/-- Characterization of `IsABFriend` as submodule containment. -/
@[simp, grind =]
lemma isABFriend_iff [Fintype m] {A : Matrix n n K} {B : Matrix n m K}
    {V : Submodule K (n → K)} {F : Matrix m n K} :
    IsABFriend A B V F ↔ V.map (A + B * F).mulVecLin ≤ V := by
  rw [isABFriend_def]

/-- Elementwise characterization of `IsABFriend`. -/
theorem isABFriend_iff_forall [Fintype m] {A : Matrix n n K} {B : Matrix n m K}
    {V : Submodule K (n → K)} {F : Matrix m n K} :
    IsABFriend A B V F ↔ ∀ v ∈ V, (A + B * F) *ᵥ v ∈ V := by
  rw [isABFriend_iff]
  refine ⟨fun h v hv ↦ h (Submodule.mem_map_of_mem hv), fun h y hy ↦ ?_⟩
  rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
  exact h v hv

/-- Channelwise state-feedback friend predicate for mode `j : Option (Fin N)`: the active channel
feedback tuple `Kmat` renders `V` invariant under $A + \sum_{i \in \mathcal{N}_{\neg j}} B_i K_i$.
-/
def IsChannelFriend {N : ℕ} {r : Fin N → ℕ} (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (V : Submodule K (n → K)) (Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K) : Prop :=
  V.map (A + ∑ i ∈ activeChannels N j, B i * Kmat i).mulVecLin ≤ V

/-- Defining submodule containment formula for `IsChannelFriend`. -/
theorem isChannelFriend_def {N : ℕ} {r : Fin N → ℕ} (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (V : Submodule K (n → K)) (Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K) :
    IsChannelFriend A B j V Kmat =
      (V.map (A + ∑ i ∈ activeChannels N j, B i * Kmat i).mulVecLin ≤ V) := by
  rw [IsChannelFriend]

/-- Characterization of `IsChannelFriend` as submodule containment. -/
@[simp, grind =]
lemma isChannelFriend_iff {N : ℕ} {r : Fin N → ℕ} {A : Matrix n n K}
    {B : ∀ i : Fin N, Matrix n (Fin (r i)) K} {j : Option (Fin N)}
    {V : Submodule K (n → K)} {Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K} :
    IsChannelFriend A B j V Kmat ↔
      V.map (A + ∑ i ∈ activeChannels N j, B i * Kmat i).mulVecLin ≤ V := by
  rw [isChannelFriend_def]

/-- Elementwise characterization of `IsChannelFriend`. -/
theorem isChannelFriend_iff_forall {N : ℕ} {r : Fin N → ℕ} {A : Matrix n n K}
    {B : ∀ i : Fin N, Matrix n (Fin (r i)) K} {j : Option (Fin N)}
    {V : Submodule K (n → K)} {Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K} :
    IsChannelFriend A B j V Kmat ↔
      ∀ v ∈ V, (A + ∑ i ∈ activeChannels N j, B i * Kmat i) *ᵥ v ∈ V := by
  rw [isChannelFriend_iff]
  refine ⟨fun h v hv ↦ h (Submodule.mem_map_of_mem hv), fun h y hy ↦ ?_⟩
  rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
  exact h v hv

end FriendDefs

section FriendBlockMul
variable {K n : Type*} [CommRing K]

private lemma negBlockMatrix_mul_of {N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K) :
    negBlockMatrix B j *
        Matrix.of (fun (p : NegChannelIdx N r j) (col : n) ↦ Kmat p.1.1 p.2 col) =
      ∑ i ∈ activeChannels N j, B i * Kmat i := by
  classical
  ext row col
  simp only [Matrix.mul_apply, negBlockMatrix_apply, Matrix.of_apply, Matrix.sum_apply]
  rw [Fintype.sum_sigma]
  dsimp only
  rw [Finset.sum_coe_sort (activeChannels N j) (fun i ↦ ∑ k, B i row k * Kmat i k col)]

private lemma negBlockMatrix_mul_split {N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (F : Matrix (NegChannelIdx N r j) n K) :
    negBlockMatrix B j * F =
      ∑ i ∈ activeChannels N j,
        B i * Matrix.of (fun (row : Fin (r i)) (col : n) ↦
          if hi : i ∈ activeChannels N j then F ⟨⟨i, hi⟩, row⟩ col else 0) := by
  classical
  ext a b
  simp only [Matrix.mul_apply, negBlockMatrix_apply, Matrix.sum_apply, Matrix.of_apply]
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (activeChannels N j)
    (fun i ↦ ∑ k, B i a k *
      (if hi : i ∈ activeChannels N j then F ⟨⟨i, hi⟩, k⟩ b else 0))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [i.2]

end FriendBlockMul

section FriendBridge
variable {K n : Type*} [CommRing K] [Fintype n]

private lemma exists_negBlockFriend_iff_exists_channelFriend {N : ℕ} {r : Fin N → ℕ}
    {A : Matrix n n K} {B : ∀ i : Fin N, Matrix n (Fin (r i)) K} {j : Option (Fin N)}
    {V : Submodule K (n → K)} :
    (∃ F : Matrix (NegChannelIdx N r j) n K, IsABFriend A (negBlockMatrix B j) V F) ↔
      (∃ Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K, IsChannelFriend A B j V Kmat) := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    let Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K := fun i ↦
      Matrix.of fun row col ↦
        if hi : i ∈ activeChannels N j then F ⟨⟨i, hi⟩, row⟩ col else 0
    refine ⟨Kmat, ?_⟩
    rw [isChannelFriend_iff, ← negBlockMatrix_mul_split B j F]
    exact isABFriend_iff.mp hF
  · rintro ⟨Kmat, hK⟩
    let F : Matrix (NegChannelIdx N r j) n K :=
      Matrix.of fun p col ↦ Kmat p.1.1 p.2 col
    refine ⟨F, ?_⟩
    rw [isABFriend_iff, negBlockMatrix_mul_of B j Kmat]
    exact isChannelFriend_iff.mp hK

end FriendBridge

section FriendField
variable {K n m : Type*} [Field K] [Fintype n]

/-- Over a field, canonical $(A, B)$-controlled invariance of `V` is equivalent to the existence of
a state-feedback friend `F` rendering `V` $(A + B F)$-invariant (derived directly from
`Matrix.isControlledInvariant_iff_exists_friend`). -/
theorem isControlledInvariant_iff_exists_friend [Fintype m] {A : Matrix n n K} {B : Matrix n m K}
    {V : Submodule K (n → K)} :
    A.IsControlledInvariant B V ↔ ∃ F : Matrix m n K, IsABFriend A B V F := by
  rw [Matrix.isControlledInvariant_iff_exists_friend]
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨-F, ?_⟩, fun ⟨F, hF⟩ ↦ ⟨-F, ?_⟩⟩
  · rw [isABFriend_iff]
    simpa [Matrix.mul_neg, sub_eq_add_neg] using hF
  · simpa [Matrix.mul_neg, sub_neg_eq_add] using isABFriend_iff.mp hF

/-- Over a field, $(A, B_{\neg j})$-invariance of `V` is equivalent to the existence of
channelwise feedback matrices `Kmat` rendering `V` invariant under the closed-loop mode-$j$
dynamics. -/
theorem isNegChannelInvariant_iff_exists_channelFriend {N : ℕ} {r : Fin N → ℕ}
    {A : Matrix n n K} {B : ∀ i : Fin N, Matrix n (Fin (r i)) K} {j : Option (Fin N)}
    {V : Submodule K (n → K)} :
    IsNegChannelInvariant A B j V ↔
      ∃ Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K, IsChannelFriend A B j V Kmat := by
  rw [isNegChannelInvariant_iff_isControlledInvariant, isControlledInvariant_iff_exists_friend,
    exists_negBlockFriend_iff_exists_channelFriend]

/-- Feedback-friend characterization for channel mode `j : Option (Fin N)`: membership of `V` in
`controlledInvariantFamily A (negBlockMatrix B j) X`, $(A, B_{\neg j})$-invariance inside `X`,
and existence of a channel feedback friend inside `X` are equivalent. -/
theorem theorem1_channelInvariant_iff_friend {N : ℕ} {r : Fin N → ℕ} (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (X V : Submodule K (n → K)) :
    (V ∈ controlledInvariantFamily A (negBlockMatrix B j) X ↔
      V ≤ X ∧ IsNegChannelInvariant A B j V) ∧
    (V ≤ X ∧ IsNegChannelInvariant A B j V ↔
      V ≤ X ∧ ∃ Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K,
        IsChannelFriend A B j V Kmat) := by
  constructor
  · rw [mem_controlledInvariantFamily_iff, isNegChannelInvariant_iff_isControlledInvariant]
  · exact and_congr_right fun _ ↦ isNegChannelInvariant_iff_exists_channelFriend

/-- Joint-channel feedback-friend equivalence across all fault modes `j : Fin N` for families of
subspaces `V j ≤ X`. -/
theorem theorem1_joint_channels {N : ℕ} {r : Fin N → ℕ} (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) {X : Submodule K (n → K)}
    {V : Fin N → Submodule K (n → K)} (hVX : ∀ j : Fin N, V j ≤ X) :
    (∀ j : Fin N, V j ∈ controlledInvariantFamily A (negBlockMatrix B (some j)) X) ↔
      (∀ j : Fin N, IsNegChannelInvariant A B (some j) (V j)) ∧
        (∀ j : Fin N, ∃ Kmat : ∀ i : Fin N, Matrix (Fin (r i)) n K,
          IsChannelFriend A B (some j) (V j) Kmat) := by
  constructor
  · intro h
    have hinv : ∀ j : Fin N, IsNegChannelInvariant A B (some j) (V j) := fun j ↦
      ((theorem1_channelInvariant_iff_friend A B (some j) X (V j)).1.mp (h j)).2
    exact ⟨hinv, fun j ↦ isNegChannelInvariant_iff_exists_channelFriend.mp (hinv j)⟩
  · intro ⟨hinv, _⟩ j
    exact (theorem1_channelInvariant_iff_friend A B (some j) X (V j)).1.mpr ⟨hVX j, hinv j⟩

end FriendField

end FeedbackFriend

/-! ### 3. Simultaneous invariance inclusion -/

section SimultaneousInclusion

/-- Any subspace `V ≤ X` that is $(A, B_{\neg j})$-invariant for every single-channel failure
mode `j : Fin N` lies in the intersection of the channelwise supremal subspaces
`supremalChannelInvariant A B (some j) X`. -/
theorem remark_simultaneous_le_iInf {K n : Type*} [Field K] [Fintype n]
    {N : ℕ} {r : Fin N → ℕ} (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) {X V : Submodule K (n → K)}
    (hVX : V ≤ X) (hinv : ∀ j : Fin N, IsNegChannelInvariant A B (some j) V) :
    V ≤ ⨅ j : Fin N, supremalChannelInvariant A B (some j) X :=
  le_iInf fun j ↦ (isGreatest_supremalChannelInvariant A B (some j) X).2 ⟨hVX, hinv j⟩

end SimultaneousInclusion

/-! ### 4. Gap metric on Euclidean subspaces -/

section GapMetric

/-- Gap metric $\varrho(U, V) = \| P_U - P_V \|$ between two subspaces of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanSubspaceGap {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Submodule.projectionGap U V

/-- Defining formula identifying `euclideanSubspaceGap` with `Submodule.projectionGap`. -/
theorem euclideanSubspaceGap_def {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    euclideanSubspaceGap U V = Submodule.projectionGap U V := by
  rw [euclideanSubspaceGap]

/-- Orthogonal-projection norm formula $\varrho(U, V) = \| P_U - P_V \|$ for
`euclideanSubspaceGap`. -/
theorem euclideanSubspaceGap_eq_norm_sub {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    euclideanSubspaceGap U V = ‖U.starProjection - V.starProjection‖ := by
  rw [euclideanSubspaceGap_def, Submodule.projectionGap_def]

/-- Nonnegativity of `euclideanSubspaceGap`. -/
theorem euclideanSubspaceGap_nonneg {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ euclideanSubspaceGap U V := by
  rw [euclideanSubspaceGap_def]
  exact Submodule.projectionGap_nonneg U V

/-- Symmetry of `euclideanSubspaceGap`. -/
theorem euclideanSubspaceGap_comm {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    euclideanSubspaceGap U V = euclideanSubspaceGap V U := by
  rw [euclideanSubspaceGap_def, euclideanSubspaceGap_def]
  exact Submodule.projectionGap_comm U V

/-- Zero self-distance for `euclideanSubspaceGap`. -/
@[simp]
theorem euclideanSubspaceGap_self {n : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    euclideanSubspaceGap U U = 0 := by
  rw [euclideanSubspaceGap_def]
  exact Submodule.projectionGap_self U

/-- Identity of indiscernibles for `euclideanSubspaceGap`. -/
@[simp]
theorem euclideanSubspaceGap_eq_zero_iff {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    euclideanSubspaceGap U V = 0 ↔ U = V := by
  rw [euclideanSubspaceGap_def]
  exact Submodule.projectionGap_eq_zero_iff U V

/-- Triangle inequality for `euclideanSubspaceGap`. -/
theorem euclideanSubspaceGap_triangle {n : ℕ}
    (U V W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    euclideanSubspaceGap U W ≤ euclideanSubspaceGap U V + euclideanSubspaceGap V W := by
  rw [euclideanSubspaceGap_eq_norm_sub, euclideanSubspaceGap_eq_norm_sub,
    euclideanSubspaceGap_eq_norm_sub]
  exact norm_sub_le_norm_sub_add_norm_sub U.starProjection V.starProjection W.starProjection

/-- Unit upper bound `euclideanSubspaceGap U V ≤ 1`. -/
theorem euclideanSubspaceGap_le_one {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    euclideanSubspaceGap U V ≤ 1 := by
  rw [euclideanSubspaceGap_def]
  exact Submodule.projectionGap_le_one U V

private lemma norm_toEuclidean_single {n : ℕ} (i : Fin n) :
    ‖toEuclidean n (Pi.single i (1 : ℝ))‖ = 1 := by
  rw [toEuclidean_apply, EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin n, ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      simp [hij]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsum, Real.sqrt_one]

/-- In positive dimension `0 < n`, the gap between `⊥` and `⊤` equals `1`. -/
theorem euclideanSubspaceGap_bot_top {n : ℕ} (hn : 0 < n) :
    euclideanSubspaceGap (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ⊤ = 1 := by
  refine le_antisymm (euclideanSubspaceGap_le_one _ _) ?_
  let e₀ : EuclideanSpace ℝ (Fin n) := toEuclidean n (Pi.single ⟨0, hn⟩ (1 : ℝ))
  have he₀ : ‖e₀‖ = 1 := norm_toEuclidean_single ⟨0, hn⟩
  have hbot : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).starProjection e₀ = 0 := by
    rw [Submodule.starProjection_bot]; rfl
  have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).starProjection e₀ = e₀ :=
    Submodule.starProjection_eq_self_iff.mpr trivial
  have hdiff :
      ‖((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).starProjection -
          (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).starProjection) e₀‖ = 1 := by
    rw [sub_apply, hbot, htop, zero_sub, norm_neg, he₀]
  have hle := ContinuousLinearMap.le_opNorm
    ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).starProjection -
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).starProjection) e₀
  rw [hdiff, he₀, mul_one, ← euclideanSubspaceGap_eq_norm_sub] at hle
  exact hle

/-- Exact gap calculation on `Fin 2`: the coordinate lines spanned by $e_0$ and $e_1$ have gap
`1`. -/
theorem euclideanSubspaceGap_fin_two_axes :
    euclideanSubspaceGap (Submodule.span ℝ {toEuclidean 2 (Pi.single 0 1)})
      (Submodule.span ℝ {toEuclidean 2 (Pi.single 1 1)}) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := toEuclidean 2 (Pi.single 0 (1 : ℝ))
  let e₁ : EuclideanSpace ℝ (Fin 2) := toEuclidean 2 (Pi.single 1 (1 : ℝ))
  let U₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let U₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  change euclideanSubspaceGap U₀ U₁ = 1
  refine le_antisymm (euclideanSubspaceGap_le_one U₀ U₁) ?_
  have he₀ : ‖e₀‖ = 1 := norm_toEuclidean_single 0
  have hU₀ : U₀.starProjection e₀ = e₀ :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span rfl)
  have horth : e₀ ∈ U₁ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [e₀, e₁, toEuclidean_apply, star_trivial, dotProduct, Fin.sum_univ_two,
      Pi.single_apply]
    norm_num
  have hU₁ortho : U₁ᗮ.starProjection e₀ = e₀ :=
    Submodule.starProjection_eq_self_iff.mpr horth
  rw [Submodule.starProjection_orthogonal_val] at hU₁ortho
  have hU₁ : U₁.starProjection e₀ = 0 := sub_eq_self.mp hU₁ortho
  have hdiff : ‖(U₀.starProjection - U₁.starProjection) e₀‖ = 1 := by
    rw [sub_apply, hU₀, hU₁, sub_zero, he₀]
  have hle := ContinuousLinearMap.le_opNorm (U₀.starProjection - U₁.starProjection) e₀
  rw [hdiff, he₀, mul_one, ← euclideanSubspaceGap_eq_norm_sub] at hle
  exact hle

end GapMetric

end Papers.arxiv_1302_2386
