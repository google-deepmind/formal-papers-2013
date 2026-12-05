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

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.DisturbanceDecoupling
public import PaperLib.Optimization.Control.StronglyControllable
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multi-Channel Linear Control Systems, Controlled Invariance, and Variation-of-Constants Flow

Foundational definitions and flow properties for Section 2 of *On a connection between the
reliability of multi-channel systems and the notion of controlled-invariance entropy*
(`arXiv:1302.2386`):

1. **Channel subsets and block input operators**: `activeChannels`, `negInputRange`,
   `NegChannelIdx`, and `negBlockMatrix`, together with `range_negBlockMatrix_eq_negInputRange`
   identifying $\mathrm{Im} B_{\neg j}$ with $\sum_{i \in \mathcal{N}_{\neg j}}
   \mathrm{Im} B_i$.
2. **Euclidean state-space bridges**: `toEuclidean`, `ofEuclidean`, `toEuclideanSubmodule`, and
   `ofEuclideanSubmodule` linking coordinate vectors `Fin n → ℝ` with `EuclideanSpace ℝ (Fin n)`.
3. **Invariance predicates (Definition 1)**: `IsAInvariant` and `IsNegChannelInvariant`, reusing
   canonical `Matrix.IsControlledInvariant`
   (`PaperLib.Optimization.Control.DisturbanceDecoupling`) and bridged directly to
   `Matrix.outputNullingPreimage`.
4. **Admissible $L_\infty$ controls and continuous-time trajectories (Eqs. 1–2, Eq. 14)**:
   `AdmissibleControlSet`, `channelForcing`, `multiChannelFlow` via
   `Matrix.linearVariationOfConstants`, ODE uniqueness, and the time-shift cocycle property.

## Main declarations

- `Papers.arxiv_1302_2386.activeChannels`, `Papers.arxiv_1302_2386.negInputRange`,
  `Papers.arxiv_1302_2386.negBlockMatrix`,
  `Papers.arxiv_1302_2386.range_negBlockMatrix_eq_negInputRange`.
- `Papers.arxiv_1302_2386.toEuclidean`, `Papers.arxiv_1302_2386.ofEuclidean`,
  `Papers.arxiv_1302_2386.toEuclideanSubmodule`, `Papers.arxiv_1302_2386.ofEuclideanSubmodule`.
- `Papers.arxiv_1302_2386.IsAInvariant`, `Papers.arxiv_1302_2386.IsNegChannelInvariant`,
  `Papers.arxiv_1302_2386.isControlledInvariant_iff_le_outputNullingPreimage`,
  `Papers.arxiv_1302_2386.isNegChannelInvariant_iff_isControlledInvariant`.
- `Papers.arxiv_1302_2386.AdmissibleControlSet`,
  `Papers.arxiv_1302_2386.channelForcing`, `Papers.arxiv_1302_2386.multiChannelFlow`,
  `Papers.arxiv_1302_2386.multiChannelFlow_eq_sum`,
  `Papers.arxiv_1302_2386.multiChannelFlow_shift`.

## Source correspondence

- `main.tex` (`\label{sec:Prelim}`, lines 155–176, 249–258):
  - Eq. (1)–(2) (lines 156–166): `AdmissibleControlSet`, `channelForcing`, `multiChannelFlow`,
    `eq_multiChannelFlow_of_hasDerivAt`.
  - Definition 1 (lines 170–176): `IsAInvariant`, `Matrix.IsControlledInvariant`,
    `IsNegChannelInvariant`, `negBlockMatrix`, `negInputRange`.
  - Eq. (14) and semigroup remark (lines 249–258): `multiChannelFlow_eq_sum`,
    `multiChannelFlow_cocycle`, `multiChannelFlow_shift`.

## Formalization Notes

- Remark at `main.tex:257` writes $\phi_{\neg j}(t + t_0, x_0, u_{\neg j}(t)) =
  \phi_{\neg j}(t, \phi_{\neg j}(t, x_0, u_{\neg j}(t)), u_{\neg j}(t_0 + \cdot))$ with swapped
  initial/duration arguments; `multiChannelFlow_cocycle` and `multiChannelFlow_shift` state the
  exact variation-of-constants semigroup identity.
-/

public section

namespace Papers.arxiv_1302_2386

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Active channel index sets and block input matrices -/

section Channels

/-- Set of active control channels for mode `j : Option (Fin N)`: `none` represents nominal mode
$0$ ($\mathcal{N}_{\neg 0} = \mathcal{N}$), and `some i` represents loss of channel $i$
($\mathcal{N}_{\neg i} = \mathcal{N} \setminus \{i\}$). -/
def activeChannels (N : ℕ) (j : Option (Fin N)) : Finset (Fin N) :=
  Option.elim j Finset.univ Finset.univ.erase

/-- Defining formula for `activeChannels`. -/
theorem activeChannels_def (N : ℕ) (j : Option (Fin N)) :
    activeChannels N j = Option.elim j Finset.univ Finset.univ.erase := by
  rw [activeChannels]

/-- In nominal mode `none`, all channels are active. -/
@[simp, grind =]
lemma activeChannels_none (N : ℕ) :
    activeChannels N none = (Finset.univ : Finset (Fin N)) := by
  rw [activeChannels_def]; rfl

/-- Under failure of channel `i`, all channels except `i` remain active. -/
@[simp, grind =]
lemma activeChannels_some (N : ℕ) (i : Fin N) :
    activeChannels N (some i) = Finset.univ.erase i := by
  rw [activeChannels_def]; rfl

/-- Membership characterization for `activeChannels`. -/
@[simp, grind =]
lemma mem_activeChannels_iff {N : ℕ} {j : Option (Fin N)} {k : Fin N} :
    k ∈ activeChannels N j ↔ j ≠ some k := by
  cases j with
  | none => simp
  | some i => simp [eq_comm]

/-- Subspace sum $\mathscr{B}_{\neg j} = \sum_{i \in \mathcal{N}_{\neg j}} \mathrm{Im} B_i$
for an `N`-channel input family `B`. -/
def negInputRange {K n : Type*} [CommRing K] {N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N)) :
    Submodule K (n → K) :=
  ⨆ i ∈ activeChannels N j, LinearMap.range (B i).mulVecLin

/-- Defining lattice formula for `negInputRange`. -/
theorem negInputRange_def {K n : Type*} [CommRing K] {N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N)) :
    negInputRange B j = ⨆ i ∈ activeChannels N j, LinearMap.range (B i).mulVecLin := by
  rw [negInputRange]

/-- Each active channel range lies inside `negInputRange B j`. -/
theorem range_le_negInputRange {K n : Type*} [CommRing K] {N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) {j : Option (Fin N)} {i : Fin N}
    (hi : i ∈ activeChannels N j) :
    LinearMap.range (B i).mulVecLin ≤ negInputRange B j := by
  rw [negInputRange_def]
  exact le_biSup (fun k ↦ LinearMap.range (B k).mulVecLin) hi

/-- Column index type for the concatenated channel matrix $B_{\neg j}$. -/
abbrev NegChannelIdx (N : ℕ) (r : Fin N → ℕ) (j : Option (Fin N)) : Type :=
  (i : { i : Fin N // i ∈ activeChannels N j }) × Fin (r i.1)

/-- Concatenated input matrix $B_{\neg j}$ retaining all channels in `activeChannels N j`. -/
def negBlockMatrix {K n : Type*} {N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N)) :
    Matrix n (NegChannelIdx N r j) K :=
  Matrix.of fun row col ↦ B col.1.1 row col.2

/-- Defining formula for `negBlockMatrix`. -/
theorem negBlockMatrix_def {K n : Type*} {N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N)) :
    negBlockMatrix B j = Matrix.of fun row col ↦ B col.1.1 row col.2 := by
  rw [negBlockMatrix]

/-- Entry evaluation for `negBlockMatrix`. -/
@[simp, grind =]
lemma negBlockMatrix_apply {K n : Type*} {N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (row : n) (col : NegChannelIdx N r j) :
    negBlockMatrix B j row col = B col.1.1 row col.2 := by
  rw [negBlockMatrix_def]; rfl

/-- The range of the concatenated block matrix $B_{\neg j}$ coincides with `negInputRange B j`. -/
theorem range_negBlockMatrix_eq_negInputRange {K n : Type*} [CommRing K]
    {N : ℕ} {r : Fin N → ℕ} (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N)) :
    LinearMap.range (negBlockMatrix B j).mulVecLin = negInputRange B j := by
  classical
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦ ?_)
  · rintro y ⟨u, rfl⟩
    have hsum : (negBlockMatrix B j) *ᵥ u =
        ∑ i : { i : Fin N // i ∈ activeChannels N j },
          (B i.1) *ᵥ (fun k ↦ u ⟨i, k⟩) := by
      ext row
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, negBlockMatrix_apply]
      rw [Fintype.sum_sigma]
    change (negBlockMatrix B j) *ᵥ u ∈ negInputRange B j
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ range_le_negInputRange B i.2 ⟨fun k ↦ u ⟨i, k⟩, rfl⟩
  · rintro y ⟨v, rfl⟩
    let u : NegChannelIdx N r j → K := fun col ↦
      if h : col.1.1 = i then v (Fin.cast (congrArg r h) col.2) else 0
    refine ⟨u, ?_⟩
    change (negBlockMatrix B j) *ᵥ u = (B i) *ᵥ v
    ext row
    simp only [Matrix.mulVec, dotProduct, negBlockMatrix_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨i, hi⟩]
    · simp [u]
    · intro p _ hne
      have hp : p.1 ≠ i := fun h ↦ hne (Subtype.ext h)
      simp [u, hp]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim

end Channels

/-! ### 2. Euclidean realization and subspace bridges -/

section EuclideanBridge

/-- Linear equivalence from coordinate space `Fin n → ℝ` to `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def toEuclidean (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

/-- Linear equivalence from `EuclideanSpace ℝ (Fin n)` to coordinate space `Fin n → ℝ`. -/
noncomputable def ofEuclidean (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin n → ℝ)

/-- Defining formula for `toEuclidean`. -/
theorem toEuclidean_def (n : ℕ) :
    toEuclidean n = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm := by
  rw [toEuclidean]

/-- Defining formula for `ofEuclidean`. -/
theorem ofEuclidean_def (n : ℕ) :
    ofEuclidean n = WithLp.linearEquiv 2 ℝ (Fin n → ℝ) := by
  rw [ofEuclidean]

/-- Pointwise evaluation of `toEuclidean`. -/
lemma toEuclidean_apply {n : ℕ} (x : Fin n → ℝ) :
    toEuclidean n x = WithLp.toLp 2 x := by
  rw [toEuclidean_def]; rfl

/-- Pointwise evaluation of `ofEuclidean`. -/
lemma ofEuclidean_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean n x = x.ofLp := by
  rw [ofEuclidean_def]; rfl

/-- Left-inverse cancellation `ofEuclidean n (toEuclidean n x) = x`. -/
@[simp]
lemma ofEuclidean_toEuclidean {n : ℕ} (x : Fin n → ℝ) :
    ofEuclidean n (toEuclidean n x) = x := by
  rw [toEuclidean_apply, ofEuclidean_apply]

/-- Right-inverse cancellation `toEuclidean n (ofEuclidean n x) = x`. -/
@[simp]
lemma toEuclidean_ofEuclidean {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    toEuclidean n (ofEuclidean n x) = x := by
  rw [ofEuclidean_apply, toEuclidean_apply, WithLp.toLp_ofLp]

/-- Transport a coordinate submodule `V : Submodule ℝ (Fin n → ℝ)` to
`Submodule ℝ (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def toEuclideanSubmodule {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  V.map (toEuclidean n).toLinearMap

/-- Transport a Euclidean submodule `V : Submodule ℝ (EuclideanSpace ℝ (Fin n))` to
`Submodule ℝ (Fin n → ℝ)`. -/
noncomputable def ofEuclideanSubmodule {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (Fin n → ℝ) :=
  V.map (ofEuclidean n).toLinearMap

/-- Defining `Submodule.map` formula for `toEuclideanSubmodule`. -/
theorem toEuclideanSubmodule_def {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) :
    toEuclideanSubmodule V = V.map (toEuclidean n).toLinearMap := by
  rw [toEuclideanSubmodule]

/-- Defining `Submodule.map` formula for `ofEuclideanSubmodule`. -/
theorem ofEuclideanSubmodule_def {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ofEuclideanSubmodule V = V.map (ofEuclidean n).toLinearMap := by
  rw [ofEuclideanSubmodule]

/-- Membership characterization for `toEuclideanSubmodule`. -/
@[simp, grind =]
lemma mem_toEuclideanSubmodule_iff {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ toEuclideanSubmodule V ↔ ofEuclidean n x ∈ V := by
  rw [toEuclideanSubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy,
    fun hx ↦ ⟨ofEuclidean n x, hx, toEuclidean_ofEuclidean x⟩⟩

/-- Membership characterization for `ofEuclideanSubmodule`. -/
@[simp, grind =]
lemma mem_ofEuclideanSubmodule_iff {n : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {x : Fin n → ℝ} :
    x ∈ ofEuclideanSubmodule V ↔ toEuclidean n x ∈ V := by
  rw [ofEuclideanSubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy,
    fun hx ↦ ⟨toEuclidean n x, hx, ofEuclidean_toEuclidean x⟩⟩

/-- Order-preservation for `toEuclideanSubmodule`. -/
theorem toEuclideanSubmodule_mono {n : ℕ} {V W : Submodule ℝ (Fin n → ℝ)} (h : V ≤ W) :
    toEuclideanSubmodule V ≤ toEuclideanSubmodule W := by
  rw [toEuclideanSubmodule_def, toEuclideanSubmodule_def]
  exact Submodule.map_mono h

/-- `ofEuclideanSubmodule` is a left inverse to `toEuclideanSubmodule`. -/
@[simp]
lemma ofEuclideanSubmodule_toEuclideanSubmodule {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) :
    ofEuclideanSubmodule (toEuclideanSubmodule V) = V := by
  ext x; simp

/-- `toEuclideanSubmodule` is a left inverse to `ofEuclideanSubmodule`. -/
@[simp]
lemma toEuclideanSubmodule_ofEuclideanSubmodule {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    toEuclideanSubmodule (ofEuclideanSubmodule V) = V := by
  ext x; simp

end EuclideanBridge

/-! ### 3. Controlled invariance predicates (Definition 1) -/

section InvarianceDefs

variable {K n m : Type*} [CommRing K] [Fintype n]

/-- Definition 1(i): a subspace `V` is $(A)$-invariant if $A \mathscr{V} \subseteq \mathscr{V}$. -/
def IsAInvariant (A : Matrix n n K) (V : Submodule K (n → K)) : Prop :=
  V.map A.mulVecLin ≤ V

/-- Definitional formula for `IsAInvariant`. -/
theorem isAInvariant_def (A : Matrix n n K) (V : Submodule K (n → K)) :
    IsAInvariant A V = (V.map A.mulVecLin ≤ V) := by
  rw [IsAInvariant]

/-- Characterization of `IsAInvariant` as submodule containment. -/
@[simp, grind =]
lemma isAInvariant_iff {A : Matrix n n K} {V : Submodule K (n → K)} :
    IsAInvariant A V ↔ V.map A.mulVecLin ≤ V := by
  rw [isAInvariant_def]

/-- Elementwise characterization of `IsAInvariant`. -/
theorem isAInvariant_iff_forall {A : Matrix n n K} {V : Submodule K (n → K)} :
    IsAInvariant A V ↔ ∀ v ∈ V, A *ᵥ v ∈ V := by
  rw [isAInvariant_iff]
  refine ⟨fun h v hv ↦ h (Submodule.mem_map_of_mem hv), fun h y hy ↦ ?_⟩
  rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
  exact h v hv

/-- Definition 1(ii): $(A, B_{\neg j})$-invariance for channel mode `j : Option (Fin N)`:
$A \mathscr{V} \subseteq \mathscr{V} + \mathscr{B}_{\neg j}$. -/
def IsNegChannelInvariant {N : ℕ} {r : Fin N → ℕ} (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (V : Submodule K (n → K)) : Prop :=
  V.map A.mulVecLin ≤ V ⊔ negInputRange B j

/-- Definitional formula for `IsNegChannelInvariant`. -/
theorem isNegChannelInvariant_def {N : ℕ} {r : Fin N → ℕ} (A : Matrix n n K)
    (B : ∀ i : Fin N, Matrix n (Fin (r i)) K) (j : Option (Fin N))
    (V : Submodule K (n → K)) :
    IsNegChannelInvariant A B j V = (V.map A.mulVecLin ≤ V ⊔ negInputRange B j) := by
  rw [IsNegChannelInvariant]

/-- Characterization of `IsNegChannelInvariant` as submodule containment. -/
@[simp, grind =]
lemma isNegChannelInvariant_iff {N : ℕ} {r : Fin N → ℕ} {A : Matrix n n K}
    {B : ∀ i : Fin N, Matrix n (Fin (r i)) K} {j : Option (Fin N)}
    {V : Submodule K (n → K)} :
    IsNegChannelInvariant A B j V ↔ V.map A.mulVecLin ≤ V ⊔ negInputRange B j := by
  rw [isNegChannelInvariant_def]

/-- $(A)$-invariance implies $(A, B_{\neg j})$-invariance for every channel mode `j`. -/
theorem IsAInvariant.isNegChannelInvariant {N : ℕ} {r : Fin N → ℕ} {A : Matrix n n K}
    {B : ∀ i : Fin N, Matrix n (Fin (r i)) K} {V : Submodule K (n → K)} (hA : IsAInvariant A V)
    (j : Option (Fin N)) :
    IsNegChannelInvariant A B j V :=
  (isAInvariant_iff.mp hA).trans le_sup_left

end InvarianceDefs

section ControlledInvarianceBridges

variable {K n m : Type*} [Field K] [Fintype n]

/-- Additive elementwise characterization of canonical `Matrix.IsControlledInvariant`: every
$v \in V$ admits $u$ with $A v + B u \in V$. -/
theorem isControlledInvariant_iff_forall [Fintype m] {A : Matrix n n K} {B : Matrix n m K}
    {V : Submodule K (n → K)} :
    A.IsControlledInvariant B V ↔ ∀ v ∈ V, ∃ u : m → K, A *ᵥ v + B *ᵥ u ∈ V := by
  rw [Matrix.isControlledInvariant_def, LinearMap.isControlledInvariant_iff_forall_exists]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h v hv
    refine ⟨-u, ?_⟩
    simpa [Matrix.mulVec_neg, sub_eq_add_neg] using hu
  · obtain ⟨u, hu⟩ := h v hv
    refine ⟨-u, ?_⟩
    simpa [Matrix.mulVec_neg, sub_eq_add_neg] using hu

/-- Exact bridge from canonical `Matrix.IsControlledInvariant` to `Matrix.outputNullingPreimage`
(with empty outputs) in `PaperLib.Optimization.Control.StronglyControllable`. -/
theorem isControlledInvariant_iff_le_outputNullingPreimage [Fintype m] {A : Matrix n n K}
    {B : Matrix n m K} {V : Submodule K (n → K)} :
    A.IsControlledInvariant B V ↔
      V ≤ Matrix.outputNullingPreimage A B (0 : Matrix Empty n K) (0 : Matrix Empty m K) V := by
  rw [isControlledInvariant_iff_forall]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h v hv
    exact Matrix.mem_outputNullingPreimage_iff.mpr ⟨u, hu, by simp⟩
  · obtain ⟨u, hu, -⟩ := Matrix.mem_outputNullingPreimage_iff.mp (h hv)
    exact ⟨u, hu⟩

/-- `IsNegChannelInvariant A B j V` coincides with canonical `Matrix.IsControlledInvariant` for the
concatenated block matrix `negBlockMatrix B j`. -/
theorem isNegChannelInvariant_iff_isControlledInvariant {N : ℕ} {r : Fin N → ℕ} {A : Matrix n n K}
    {B : ∀ i : Fin N, Matrix n (Fin (r i)) K} {j : Option (Fin N)}
    {V : Submodule K (n → K)} :
    IsNegChannelInvariant A B j V ↔ A.IsControlledInvariant (negBlockMatrix B j) V := by
  rw [isNegChannelInvariant_iff, Matrix.isControlledInvariant_iff,
    range_negBlockMatrix_eq_negInputRange]

end ControlledInvarianceBridges

/-! ### 4. Admissible $L_\infty$ controls and continuous-time flow (Eqs. 1–2, Eq. 14) -/

section Flow

/-- Eq. (2): admissible multi-channel control functions $u \in \prod_{i \in \mathcal{N}}
L_\infty(\mathbb{R}, \mathbb{R}^{r_i})$ satisfying $u_{\neg j}(t) \in \mathscr{U}_{\neg j}$
for almost all $t \in [0, \infty)$ and all $j \in \mathcal{N} \cup \{0\}$. -/
def AdmissibleControlSet {N : ℕ} {r : Fin N → ℕ} (U : ∀ i : Fin N, Set (Fin (r i) → ℝ)) :
    Set (∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) :=
  { u | (∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume) ∧
      ∀ j : Option (Fin N), ∀ᵐ t ∂(volume.restrict (Set.Ici 0)),
        ∀ i ∈ activeChannels N j, u i t ∈ U i }

/-- Membership characterization for `AdmissibleControlSet`. -/
@[simp, grind =]
lemma mem_admissibleControlSet_iff {N : ℕ} {r : Fin N → ℕ}
    {U : ∀ i : Fin N, Set (Fin (r i) → ℝ)} {u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)} :
    u ∈ AdmissibleControlSet U ↔
      (∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume) ∧
        ∀ j : Option (Fin N), ∀ᵐ t ∂(volume.restrict (Set.Ici 0)),
          ∀ i ∈ activeChannels N j, u i t ∈ U i := by
  rw [AdmissibleControlSet]; rfl

/-- Since `activeChannels N none = Finset.univ`, checking Eq. (2) for all $j \in \mathcal{N} \cup
\{0\}$ reduces to nominal mode `none`. -/
theorem mem_admissibleControlSet_iff_none {N : ℕ} {r : Fin N → ℕ}
    {U : ∀ i : Fin N, Set (Fin (r i) → ℝ)} {u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)} :
    u ∈ AdmissibleControlSet U ↔
      (∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), ∀ i : Fin N, u i t ∈ U i := by
  rw [mem_admissibleControlSet_iff]
  refine ⟨fun ⟨hlp, hU⟩ ↦ ⟨hlp, by simpa using hU none⟩, fun ⟨hlp, hU⟩ ↦ ⟨hlp, fun j ↦ ?_⟩⟩
  filter_upwards [hU] with t ht i _
  exact ht i

/-- The zero control belongs to `AdmissibleControlSet U` whenever `0 ∈ U i` for all channels. -/
theorem zero_mem_admissibleControlSet {N : ℕ} {r : Fin N → ℕ}
    {U : ∀ i : Fin N, Set (Fin (r i) → ℝ)} (h0 : ∀ i : Fin N, (0 : Fin (r i) → ℝ) ∈ U i) :
    (0 : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) ∈ AdmissibleControlSet U := by
  rw [mem_admissibleControlSet_iff_none]
  exact ⟨fun i ↦ MeasureTheory.MemLp.zero, Filter.Eventually.of_forall fun t i ↦ h0 i⟩

/-- Constant multi-channel controls belong to `AdmissibleControlSet U` whenever their values lie
in `U`. -/
theorem const_mem_admissibleControlSet {N : ℕ} {r : Fin N → ℕ}
    {U : ∀ i : Fin N, Set (Fin (r i) → ℝ)} (v : ∀ i : Fin N, Fin (r i) → ℝ)
    (hv : ∀ i : Fin N, v i ∈ U i) :
    (fun i _ ↦ v i) ∈ AdmissibleControlSet U := by
  rw [mem_admissibleControlSet_iff_none]
  exact ⟨fun i ↦ MeasureTheory.memLp_top_const (v i), Filter.Eventually.of_forall fun _ i ↦ hv i⟩

/-- Combined forcing vector $\sum_{i \in \mathcal{N}_{\neg j}} B_i u_i(t)$ for channel mode `j`. -/
def channelForcing {n N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ) (j : Option (Fin N))
    (u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) (t : ℝ) : Fin n → ℝ :=
  ∑ i ∈ activeChannels N j, B i *ᵥ u i t

/-- Defining sum formula for `channelForcing`. -/
theorem channelForcing_def {n N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ) (j : Option (Fin N))
    (u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) (t : ℝ) :
    channelForcing B j u t = ∑ i ∈ activeChannels N j, B i *ᵥ u i t := by
  rw [channelForcing]

/-- Pointwise evaluation of `channelForcing`. -/
@[simp, grind =]
lemma channelForcing_apply {n N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ) (j : Option (Fin N))
    (u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) (t : ℝ) :
    channelForcing B j u t = ∑ i ∈ activeChannels N j, B i *ᵥ u i t :=
  channelForcing_def B j u t

private lemma integrableOn_uIoc_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MeasureTheory.MemLp f ⊤ volume) (a b : ℝ) :
    IntegrableOn f (Set.uIoc a b) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact MeasureTheory.memLp_one_iff_integrable.mp
    ((hf.restrict (Set.uIoc a b)).mono_exponent le_top)

private lemma intervalIntegrable_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MeasureTheory.MemLp f ⊤ volume) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, ← Set.uIoc_of_le hab]
    exact integrableOn_uIoc_of_memLp_top hf a b
  · have h : IntervalIntegrable f volume b a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hba, ← Set.uIoc_of_le hba]
      exact integrableOn_uIoc_of_memLp_top hf b a
    exact h.symm

private lemma continuous_exp_smul_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma exp_smul_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A)
    (((Commute.refl A).smul_left s).smul_right t)

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_continuous_mulVec {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {f : ℝ → (Fin n → ℝ)}
    (hM : Continuous M) (hf : ∀ a b, IntervalIntegrable f volume a b) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ M s *ᵥ f s) volume a b := by
  have heq : (fun s ↦ M s *ᵥ f s) =
      ∑ i : Fin n, ∑ k : Fin n, fun s ↦ M s i k • Pi.single i (f s k) := by
    ext s i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun k _ ↦ ?_
  have hMik : ContinuousOn (fun s ↦ M s i k) (Set.uIcc a b) :=
    ((continuous_apply k).comp ((continuous_apply i).comp hM)).continuousOn
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (LinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) k)
  have hfik : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) i (f s k))
      volume a b :=
    intervalIntegrable_clm_comp L (hf a b)
  exact hfik.continuousOn_smul hMik

private lemma intervalIntegrable_exp_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → (Fin n → ℝ)}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (t a b : ℝ) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) volume a b :=
  intervalIntegrable_continuous_mulVec
    ((continuous_exp_smul_mat A).comp (continuous_const.sub continuous_id)) hf a b

/-- Every $L_\infty$ channel control yields an interval-integrable forcing function on `[a, b]`.
-/
theorem intervalIntegrable_channelForcing {n N : ℕ} {r : Fin N → ℕ}
    (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ) (j : Option (Fin N))
    {u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)}
    (hu : ∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume) (a b : ℝ) :
    IntervalIntegrable (channelForcing B j u) volume a b := by
  classical
  have heq : channelForcing B j u =
      ∑ i ∈ activeChannels N j, fun t ↦ (B i).mulVecLin.toContinuousLinearMap (u i t) := by
    ext t k
    simp [Finset.sum_apply]
  rw [heq]
  refine IntervalIntegrable.sum (activeChannels N j) fun i _ ↦ ?_
  exact intervalIntegrable_clm_comp (B i).mulVecLin.toContinuousLinearMap
    (intervalIntegrable_of_memLp_top (hu i) a b)

/-- Eq. (14): continuous-time variation-of-constants trajectory $\phi_{\neg j}(t, t_0, x_0, u)$ for
channel mode `j : Option (Fin N)`. -/
noncomputable def multiChannelFlow {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) (t : ℝ) : Fin n → ℝ :=
  Matrix.linearVariationOfConstants A (channelForcing B j u) t₀ x₀ t

/-- Defining variation-of-constants formula for `multiChannelFlow`. -/
theorem multiChannelFlow_def {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) (t : ℝ) :
    multiChannelFlow A B j t₀ x₀ u t =
      Matrix.linearVariationOfConstants A (channelForcing B j u) t₀ x₀ t := by
  rw [multiChannelFlow]

/-- Initial condition at `t = t₀` for `multiChannelFlow`. -/
@[simp, grind =]
lemma multiChannelFlow_self {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) :
    multiChannelFlow A B j t₀ x₀ u t₀ = x₀ := by
  rw [multiChannelFlow_def]
  exact Matrix.linearVariationOfConstants_self A (channelForcing B j u) t₀ x₀

/-- Under zero control `u = 0`, `multiChannelFlow` reduces to the homogeneous exponential flow. -/
@[simp, grind =]
lemma multiChannelFlow_zero_control {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) (t₀ : ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    multiChannelFlow A B j t₀ x₀ 0 t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ := by
  have hf0 : channelForcing B j (0 : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) = 0 := by
    ext s k
    simp
  rw [multiChannelFlow_def, hf0, Matrix.linearVariationOfConstants_zero_forcing]

/-- Expanded channel-sum representation matching Eq. (14) of `arXiv:1302.2386`. -/
theorem multiChannelFlow_eq_sum {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) (t₀ : ℝ) (x₀ : Fin n → ℝ)
    {u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)}
    (hu : ∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume) (t : ℝ) :
    multiChannelFlow A B j t₀ x₀ u t =
      NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ +
        ∑ i ∈ activeChannels N j,
          ∫ s in t₀..t, NormedSpace.exp ((t - s) • A) *ᵥ (B i *ᵥ u i s) := by
  rw [multiChannelFlow_def, Matrix.linearVariationOfConstants_def]
  congr 1
  have heq : (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ channelForcing B j u s) =
      fun s ↦ ∑ i ∈ activeChannels N j,
        NormedSpace.exp ((t - s) • A) *ᵥ (B i *ᵥ u i s) := by
    funext s
    rw [channelForcing_def, Matrix.mulVec_sum]
  rw [heq]
  refine intervalIntegral.integral_finsetSum fun i _ ↦ ?_
  exact intervalIntegrable_exp_mulVec A
    (fun a b ↦ intervalIntegrable_clm_comp (B i).mulVecLin.toContinuousLinearMap
      (intervalIntegrable_of_memLp_top (hu i) a b))
    t t₀ t

/-- Continuity of `multiChannelFlow` on `[t₀, T]` for $L_\infty$ controls. -/
theorem continuousOn_multiChannelFlow {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) {t₀ T : ℝ} (ht : t₀ ≤ T) (x₀ : Fin n → ℝ)
    {u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)}
    (hu : ∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume) :
    ContinuousOn (multiChannelFlow A B j t₀ x₀ u) (Set.Icc t₀ T) := by
  have heq : multiChannelFlow A B j t₀ x₀ u =
      Matrix.linearVariationOfConstants A (channelForcing B j u) t₀ x₀ :=
    funext fun t ↦ multiChannelFlow_def A B j t₀ x₀ u t
  rw [heq]
  exact Matrix.continuousOn_linearVariationOfConstants A x₀ ht
    (intervalIntegrable_channelForcing B j hu t₀ T)

/-- Integral-equation form of Eq. (1) satisfied by `multiChannelFlow` on `[t₀, T]`. -/
theorem integralEq_multiChannelFlow {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) {t₀ T : ℝ} (ht : t₀ ≤ T) (x₀ : Fin n → ℝ)
    {u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)}
    (hu : ∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume) :
    ∀ t ∈ Set.Icc t₀ T,
      multiChannelFlow A B j t₀ x₀ u t =
        x₀ + ∫ s in t₀..t,
          (A *ᵥ multiChannelFlow A B j t₀ x₀ u s + channelForcing B j u s) := by
  intro t ht_mem
  have heq : multiChannelFlow A B j t₀ x₀ u =
      Matrix.linearVariationOfConstants A (channelForcing B j u) t₀ x₀ :=
    funext fun s ↦ multiChannelFlow_def A B j t₀ x₀ u s
  rw [heq]
  exact Matrix.integralEq_linearVariationOfConstants A x₀ ht
    (intervalIntegrable_channelForcing B j hu t₀ T) t ht_mem

/-- ODE uniqueness for the multi-channel linear system (Eq. 1). -/
theorem eq_multiChannelFlow_of_hasDerivAt {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) {x : ℝ → (Fin n → ℝ)} {t₀ T : ℝ} (ht : t₀ ≤ T)
    (hx : ContinuousOn x (Set.Icc t₀ T))
    {u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)}
    (hu : ∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume)
    (hderiv : ∀ t ∈ Set.Ioo t₀ T, HasDerivAt x (A *ᵥ x t + channelForcing B j u t) t) :
    ∀ t ∈ Set.Icc t₀ T, x t = multiChannelFlow A B j t₀ (x t₀) u t := by
  intro t ht_mem
  rw [multiChannelFlow_def]
  exact Matrix.eq_linearVariationOfConstants_of_hasDerivAt ht hx
    (intervalIntegrable_channelForcing B j hu t₀ T) hderiv t ht_mem

/-- Cocycle (two-stage semigroup) property for `multiChannelFlow` across times `t₀, t₁, t₂`. -/
theorem multiChannelFlow_cocycle {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) (t₀ t₁ t₂ : ℝ) (x₀ : Fin n → ℝ)
    {u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)}
    (hu : ∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume) :
    multiChannelFlow A B j t₀ x₀ u t₂ =
      multiChannelFlow A B j t₁ (multiChannelFlow A B j t₀ x₀ u t₁) u t₂ := by
  have hf_int : ∀ a b, IntervalIntegrable (channelForcing B j u) volume a b :=
    intervalIntegrable_channelForcing B j hu
  have h1 : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t₁ - s) • A) *ᵥ channelForcing B j u s) volume t₀ t₁ :=
    intervalIntegrable_exp_mulVec A hf_int t₁ t₀ t₁
  have h2a : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t₂ - s) • A) *ᵥ channelForcing B j u s) volume t₀ t₁ :=
    intervalIntegrable_exp_mulVec A hf_int t₂ t₀ t₁
  have h2b : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t₂ - s) • A) *ᵥ channelForcing B j u s) volume t₁ t₂ :=
    intervalIntegrable_exp_mulVec A hf_int t₂ t₁ t₂
  have hcomm :
      NormedSpace.exp ((t₂ - t₁) • A) *ᵥ
        (∫ s in t₀..t₁, NormedSpace.exp ((t₁ - s) • A) *ᵥ channelForcing B j u s) =
      ∫ s in t₀..t₁, NormedSpace.exp ((t₂ - t₁) • A) *ᵥ
        (NormedSpace.exp ((t₁ - s) • A) *ᵥ channelForcing B j u s) :=
    ((NormedSpace.exp ((t₂ - t₁) • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
      h1).symm
  have hpart :
      (∫ s in t₀..t₁, NormedSpace.exp ((t₂ - t₁) • A) *ᵥ
        (NormedSpace.exp ((t₁ - s) • A) *ᵥ channelForcing B j u s)) =
      ∫ s in t₀..t₁, NormedSpace.exp ((t₂ - s) • A) *ᵥ channelForcing B j u s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Matrix.mulVec_mulVec, ← exp_smul_add, sub_add_sub_cancel]
  rw [multiChannelFlow_def, multiChannelFlow_def, multiChannelFlow_def,
    Matrix.linearVariationOfConstants_def, Matrix.linearVariationOfConstants_def,
    Matrix.linearVariationOfConstants_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    ← exp_smul_add, sub_add_sub_cancel, hcomm, hpart, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals h2a h2b]

/-- Time-translation invariance of `multiChannelFlow`. -/
theorem multiChannelFlow_shift {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) (t₀ τ : ℝ) (x₀ : Fin n → ℝ)
    (u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)) :
    multiChannelFlow A B j t₀ x₀ u (t₀ + τ) =
      multiChannelFlow A B j 0 x₀ (fun i s ↦ u i (t₀ + s)) τ := by
  rw [multiChannelFlow_def, multiChannelFlow_def, Matrix.linearVariationOfConstants_def,
    Matrix.linearVariationOfConstants_def, add_sub_cancel_left, sub_zero]
  congr 1
  have hcomp :
      (∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) *ᵥ
        channelForcing B j (fun i r ↦ u i (t₀ + r)) s) =
      ∫ s in (0 + t₀)..(τ + t₀),
        NormedSpace.exp ((τ - (s - t₀)) • A) *ᵥ
          channelForcing B j (fun i r ↦ u i (t₀ + r)) (s - t₀) := by
    have h := (intervalIntegral.integral_comp_sub_right
      (fun s ↦ NormedSpace.exp ((τ - s) • A) *ᵥ
        channelForcing B j (fun i r ↦ u i (t₀ + r)) s)
      (a := 0 + t₀) (b := τ + t₀) t₀).symm
    simpa [add_sub_cancel_right] using h
  rw [hcomp, zero_add, add_comm τ t₀]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hfor : channelForcing B j (fun i r ↦ u i (t₀ + r)) (s - t₀) =
      channelForcing B j u s := by
    ext k
    simp [add_sub_cancel]
  rw [hfor, show τ - (s - t₀) = t₀ + τ - s by ring]

/-- Autonomous semigroup identity repairing the remark at `main.tex:257`:
$\phi_{\neg j}(t_1 + t_2, 0, x_0, u) = \phi_{\neg j}(t_2, 0, \phi_{\neg j}(t_1, 0, x_0, u),
u(t_1 + \cdot))$. -/
theorem multiChannelFlow_semigroup {n N : ℕ} {r : Fin N → ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
    (j : Option (Fin N)) (t₁ t₂ : ℝ) (x₀ : Fin n → ℝ)
    {u : ∀ i : Fin N, ℝ → (Fin (r i) → ℝ)}
    (hu : ∀ i : Fin N, MeasureTheory.MemLp (u i) ⊤ volume) :
    multiChannelFlow A B j 0 x₀ u (t₁ + t₂) =
      multiChannelFlow A B j 0 (multiChannelFlow A B j 0 x₀ u t₁)
        (fun i s ↦ u i (t₁ + s)) t₂ := by
  rw [multiChannelFlow_cocycle A B j 0 t₁ (t₁ + t₂) x₀ hu, multiChannelFlow_shift]

end Flow

end Papers.arxiv_1302_2386
