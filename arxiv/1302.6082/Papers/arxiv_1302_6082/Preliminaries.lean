module

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.ParallelFrame

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minkowski $n$-Space, Moving Frenet Frames, and Curve Flow Preliminaries

Ambient Lorentzian geometry, moving Frenet frames, and curve-evolution calculus in $n$-dimensional
Minkowski space $E_1^n$ (`Fin n → ℝ` with signature $(-, +, \dots, +)$) for the formalization of
Önder Gökmen Yıldız and Murat Tosun, *A Note on Inextensible Flows of Curves in $E_1^n$*,
`arXiv:1302.6082v1`:

1. **Ambient Minkowski $n$-space $E_1^n$**: bilinear form `Papers.arxiv_1302_6082.minkowski1Bilin`,
   indefinite inner product `Papers.arxiv_1302_6082.minkowski1Inner`, pseudo-Euclidean norm
   `Papers.arxiv_1302_6082.minkowski1Norm`, coordinate expansion
   `Papers.arxiv_1302_6082.minkowski1Inner_succ`, nondegeneracy, curve product rules, and
   four-dimensional bridges to `PseudoEuclidean.minkowskiInner`.
2. **Causal character and Lorentzian orthogonality**: O'Neill vector causal predicates
   (`Papers.arxiv_1302_6082.IsSpacelikeMinkowskiVec`,
   `Papers.arxiv_1302_6082.IsTimelikeMinkowskiVec`,
   `Papers.arxiv_1302_6082.IsLightlikeMinkowskiVec`), bridges to `TauCeti.Manifold` causal
   predicates, mutually-exclusive causal trichotomy, Lorentzian orthogonal-complement positivity
   (`Papers.arxiv_1302_6082.minkowski1Inner_self_pos_of_timelike_orthog`), frame causal-sign laws
   (`Papers.arxiv_1302_6082.normal_sign_eq_one_of_timelike`,
   `Papers.arxiv_1302_6082.exists_normal_sign_eq_neg_one_of_spacelike`), and curve causal predicates
   (`Papers.arxiv_1302_6082.IsSpacelikeCurveOn`, `Papers.arxiv_1302_6082.IsTimelikeCurveOn`,
   `Papers.arxiv_1302_6082.IsLightlikeCurveOn`, `Papers.arxiv_1302_6082.IsNonNullCurveOn`).
3. **Moving Frenet frames in $E_1^{m+2}$**: unit-speed Frenet equations
   (`Papers.arxiv_1302_6082.HasUnitFrenetFrameAt`, `Papers.arxiv_1302_6082.HasUnitFrenetFrameOn`),
   automatic derivation of the terminal Frenet equation
   (`Papers.arxiv_1302_6082.hasDerivAt_last_of_unitFrenet`), general-speed Frenet equations
   (`Papers.arxiv_1302_6082.HasFrenetFrameAt`, `Papers.arxiv_1302_6082.HasFrenetFrameOn`), and
   unit-speed equivalence (`Papers.arxiv_1302_6082.hasFrenetFrameAt_iff_hasUnitFrenetFrameAt`).
4. **Curve flows, arclength, inextensibility, connection $\Psi$, and Schwarz commutation**:
   curve speed `Papers.arxiv_1302_6082.flowSpeed`, arclength variation
   `Papers.arxiv_1302_6082.arcLengthVar`, arclength derivative operators
   (`Papers.arxiv_1302_6082.arcDerivScalar`, `Papers.arxiv_1302_6082.arcDerivVec`),
   inextensibility (`Papers.arxiv_1302_6082.IsInextensibleFlowOn`), time-evolution connection
   coefficients `Papers.arxiv_1302_6082.frenetPsi` and skew-symmetry
   (`Papers.arxiv_1302_6082.frenetPsi_add_swap_eq_zero`, `Papers.arxiv_1302_6082.frenetPsi_swap`,
   `Papers.arxiv_1302_6082.frenetPsi_self_eq_zero`), curve-flow predicates
   (`Papers.arxiv_1302_6082.IsCurveFlowOn`, `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn`),
   Schwarz mixed-partial commutation (`Papers.arxiv_1302_6082.deriv_u_deriv_t_eq_scalar`,
   `Papers.arxiv_1302_6082.deriv_u_deriv_t_eq_vec`), partial-derivative smoothness helpers
   (`Papers.arxiv_1302_6082.contDiffAt_deriv_u`, `Papers.arxiv_1302_6082.contDiffAt_deriv_t`,
   `Papers.arxiv_1302_6082.differentiableAt_u_of_contDiffAt`,
   `Papers.arxiv_1302_6082.differentiableAt_t_of_contDiffAt`), and a curved inextensible smooth
   Frenet flow witness in $E_1^3$.

## Main declarations

- `Papers.arxiv_1302_6082.minkowski1Bilin`, `Papers.arxiv_1302_6082.minkowski1Inner`,
  `Papers.arxiv_1302_6082.minkowski1Norm`, `Papers.arxiv_1302_6082.minkowski1Inner_succ`,
  `Papers.arxiv_1302_6082.eq_zero_of_forall_minkowski1Inner`,
  `Papers.arxiv_1302_6082.hasDerivAt_minkowski1Inner`,
  `Papers.arxiv_1302_6082.minkowski1Inner_fin4_eq_minkowskiInner`
- `Papers.arxiv_1302_6082.IsSpacelikeMinkowskiVec`,
  `Papers.arxiv_1302_6082.IsTimelikeMinkowskiVec`,
  `Papers.arxiv_1302_6082.IsLightlikeMinkowskiVec`,
  `isSpacelikeMinkowskiVec_or_isTimelikeMinkowskiVec_or_isLightlikeMinkowskiVec`,
  `Papers.arxiv_1302_6082.minkowski1Inner_self_pos_of_timelike_orthog`,
  `Papers.arxiv_1302_6082.normal_sign_eq_one_of_timelike`,
  `Papers.arxiv_1302_6082.exists_normal_sign_eq_neg_one_of_spacelike`,
  `Papers.arxiv_1302_6082.IsSpacelikeCurveOn`, `Papers.arxiv_1302_6082.IsTimelikeCurveOn`,
  `Papers.arxiv_1302_6082.IsLightlikeCurveOn`, `Papers.arxiv_1302_6082.IsNonNullCurveOn`
- `Papers.arxiv_1302_6082.HasUnitFrenetFrameAt`, `Papers.arxiv_1302_6082.HasUnitFrenetFrameOn`,
  `Papers.arxiv_1302_6082.hasDerivAt_last_of_unitFrenet`,
  `Papers.arxiv_1302_6082.HasFrenetFrameAt`, `Papers.arxiv_1302_6082.HasFrenetFrameOn`,
  `Papers.arxiv_1302_6082.hasFrenetFrameAt_iff_hasUnitFrenetFrameAt`
- `Papers.arxiv_1302_6082.flowSpeed`, `Papers.arxiv_1302_6082.arcLengthVar`,
  `Papers.arxiv_1302_6082.arcDerivScalar`, `Papers.arxiv_1302_6082.arcDerivVec`,
  `Papers.arxiv_1302_6082.IsInextensibleFlowOn`, `Papers.arxiv_1302_6082.frenetPsi`,
  `Papers.arxiv_1302_6082.IsCurveFlowOn`, `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn`,
  `Papers.arxiv_1302_6082.frenetPsi_add_swap_eq_zero`, `Papers.arxiv_1302_6082.frenetPsi_swap`,
  `Papers.arxiv_1302_6082.frenetPsi_self_eq_zero`, `Papers.arxiv_1302_6082.contDiffAt_deriv_u`,
  `Papers.arxiv_1302_6082.contDiffAt_deriv_t`,
  `Papers.arxiv_1302_6082.differentiableAt_u_of_contDiffAt`,
  `Papers.arxiv_1302_6082.differentiableAt_t_of_contDiffAt`,
  `Papers.arxiv_1302_6082.deriv_u_deriv_t_eq_scalar`,
  `Papers.arxiv_1302_6082.deriv_u_deriv_t_eq_vec`,
  `Papers.arxiv_1302_6082.exists_isSmoothFrenetFlowOn_and_inextensible`

## Source correspondence

- `arXiv:1302.6082v1`, Section 2 (`Preliminaries and Notations`, lines 106–117):
  `Papers.arxiv_1302_6082.minkowski1Bilin`, `Papers.arxiv_1302_6082.minkowski1Inner`,
  `Papers.arxiv_1302_6082.minkowski1Inner_succ`, `Papers.arxiv_1302_6082.minkowski1Norm`.
- `arXiv:1302.6082v1`, Section 2 (lines 118–127):
  `Papers.arxiv_1302_6082.IsSpacelikeMinkowskiVec`,
  `Papers.arxiv_1302_6082.IsTimelikeMinkowskiVec`,
  `Papers.arxiv_1302_6082.IsLightlikeMinkowskiVec`, `Papers.arxiv_1302_6082.IsSpacelikeCurveOn`,
  `Papers.arxiv_1302_6082.IsTimelikeCurveOn`, `Papers.arxiv_1302_6082.IsLightlikeCurveOn`,
  `Papers.arxiv_1302_6082.IsNonNullCurveOn`.
- `arXiv:1302.6082v1`, Section 2 (lines 128–146):
  `Papers.arxiv_1302_6082.HasUnitFrenetFrameAt`, `Papers.arxiv_1302_6082.HasUnitFrenetFrameOn`,
  `Papers.arxiv_1302_6082.hasDerivAt_last_of_unitFrenet`,
  `Papers.arxiv_1302_6082.HasFrenetFrameAt`, `Papers.arxiv_1302_6082.HasFrenetFrameOn`.
- `arXiv:1302.6082v1`, Section 3 (`Inextensible Flows of Curve in E_1^n`, lines 150–224 and 364):
  `Papers.arxiv_1302_6082.flowSpeed`, `Papers.arxiv_1302_6082.arcLengthVar`,
  `Papers.arxiv_1302_6082.arcDerivScalar`, `Papers.arxiv_1302_6082.arcDerivVec`,
  `Papers.arxiv_1302_6082.IsCurveFlowOn`, `Papers.arxiv_1302_6082.IsInextensibleFlowOn`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn`, `Papers.arxiv_1302_6082.frenetPsi`.

## Formalization notes

1. In `arXiv:1302.6082v1`, Section 2 (line 143 of `main.tex`), the last Frenet formula for $V_n'$ is
   printed as $V_n' = -\varepsilon_{n-2}\varepsilon_{n-1} k_{n-1} V_{n-1} + k_i V_{i+1}$. In an
   $n$-dimensional space $E_1^n$ with frame $\{V_1, \dots, V_n\}$ and $n - 1$ curvatures
   $k_1, \dots, k_{n-1}$, there is no $(n+1)$-st frame leg; differentiating pseudo-orthonormality
   along the preceding $n - 1$ Frenet equations uniquely forces
   $V_n' = -\varepsilon_{n-2}\varepsilon_{n-1} k_{n-1} V_{n-1}$
   (`Papers.arxiv_1302_6082.hasDerivAt_last_of_unitFrenet`), which is also the form used in the
   subsequent calculations of Section 3 (`main.tex`, lines 273 and 397).
2. In `arXiv:1302.6082v1`, Section 3, Definition 3.1 (`main.tex`, line 181), the prose writes
   "Euclidean n-space" for the ambient space of the non-null curve $\alpha$, whereas throughout the
   paper the ambient space is Minkowski $n$-space $E_1^n$.
-/

@[expose] public section

open scoped BigOperators Topology

namespace Papers.arxiv_1302_6082

open PseudoEuclidean

/-! ### 1. Ambient Minkowski $n$-Space $E_1^n$ -/

section Minkowski1Space

section GeneralDim
variable {n : ℕ} [NeZero n]

/-- Standard Minkowski bilinear form of index `1` on `Fin n → ℝ` with timelike coordinate `0`,
defined as `signedBilinForm (singleTimelikeSign (0 : Fin n))`. -/
def minkowski1Bilin : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  signedBilinForm (singleTimelikeSign (0 : Fin n))
theorem minkowski1Bilin_def :
    minkowski1Bilin (n := n) = signedBilinForm (singleTimelikeSign (0 : Fin n)) := rfl

/-- Indefinite Minkowski inner product `⟨X, Y⟩ = -X 0 * Y 0 + ∑_{i > 0} X i * Y i` on
`Fin n → ℝ`. -/
def minkowski1Inner (X Y : Fin n → ℝ) : ℝ := signedInner (singleTimelikeSign (0 : Fin n)) X Y
theorem minkowski1Inner_def (X Y : Fin n → ℝ) :
    minkowski1Inner X Y = signedInner (singleTimelikeSign (0 : Fin n)) X Y := rfl
@[grind =] theorem minkowski1Bilin_apply (X Y : Fin n → ℝ) :
    minkowski1Bilin X Y = minkowski1Inner X Y := rfl

/-- Symmetry of `Papers.arxiv_1302_6082.minkowski1Bilin`. -/
theorem isSymm_minkowski1Bilin : (minkowski1Bilin (n := n)).IsSymm :=
  isSymm_signedBilinForm (singleTimelikeSign (0 : Fin n))
/-- Nondegeneracy of `Papers.arxiv_1302_6082.minkowski1Bilin`. -/
theorem nondegenerate_minkowski1Bilin : (minkowski1Bilin (n := n)).Nondegenerate :=
  nondegenerate_signedBilinForm (isCausalSignVec_singleTimelikeSign (0 : Fin n))
/-- Bijectivity of `Papers.arxiv_1302_6082.minkowski1Bilin` into the algebraic dual of
`Fin n → ℝ`. -/
theorem bijective_minkowski1Bilin : Function.Bijective (minkowski1Bilin (n := n)) :=
  bijective_signedBilinForm (isCausalSignVec_singleTimelikeSign (0 : Fin n))

/-- Symmetry `⟨X, Y⟩ = ⟨Y, X⟩` of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_comm (X Y : Fin n → ℝ) : minkowski1Inner X Y = minkowski1Inner Y X :=
  signedInner_comm (singleTimelikeSign (0 : Fin n)) X Y
/-- Left zero vanishing of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_zero_left (Y : Fin n → ℝ) : minkowski1Inner 0 Y = 0 :=
  signedInner_zero_left (singleTimelikeSign (0 : Fin n)) Y
/-- Right zero vanishing of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_zero_right (X : Fin n → ℝ) : minkowski1Inner X 0 = 0 :=
  signedInner_zero_right (singleTimelikeSign (0 : Fin n)) X
/-- Left additivity of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_add_left (X₁ X₂ Y : Fin n → ℝ) :
    minkowski1Inner (X₁ + X₂) Y = minkowski1Inner X₁ Y + minkowski1Inner X₂ Y :=
  signedInner_add_left (singleTimelikeSign (0 : Fin n)) X₁ X₂ Y
/-- Right additivity of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_add_right (X Y₁ Y₂ : Fin n → ℝ) :
    minkowski1Inner X (Y₁ + Y₂) = minkowski1Inner X Y₁ + minkowski1Inner X Y₂ :=
  signedInner_add_right (singleTimelikeSign (0 : Fin n)) X Y₁ Y₂
/-- Left subtractivity of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_sub_left (X₁ X₂ Y : Fin n → ℝ) :
    minkowski1Inner (X₁ - X₂) Y = minkowski1Inner X₁ Y - minkowski1Inner X₂ Y :=
  signedInner_sub_left (singleTimelikeSign (0 : Fin n)) X₁ X₂ Y
/-- Right subtractivity of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_sub_right (X Y₁ Y₂ : Fin n → ℝ) :
    minkowski1Inner X (Y₁ - Y₂) = minkowski1Inner X Y₁ - minkowski1Inner X Y₂ :=
  signedInner_sub_right (singleTimelikeSign (0 : Fin n)) X Y₁ Y₂
/-- Left negation compatibility of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_neg_left (X Y : Fin n → ℝ) :
    minkowski1Inner (-X) Y = -minkowski1Inner X Y :=
  signedInner_neg_left (singleTimelikeSign (0 : Fin n)) X Y
/-- Right negation compatibility of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_neg_right (X Y : Fin n → ℝ) :
    minkowski1Inner X (-Y) = -minkowski1Inner X Y :=
  signedInner_neg_right (singleTimelikeSign (0 : Fin n)) X Y
/-- Left scalar homogeneity of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_smul_left (c : ℝ) (X Y : Fin n → ℝ) :
    minkowski1Inner (c • X) Y = c * minkowski1Inner X Y :=
  signedInner_smul_left (singleTimelikeSign (0 : Fin n)) c X Y
/-- Right scalar homogeneity of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_smul_right (c : ℝ) (X Y : Fin n → ℝ) :
    minkowski1Inner X (c • Y) = c * minkowski1Inner X Y :=
  signedInner_smul_right (singleTimelikeSign (0 : Fin n)) c X Y
/-- Left finite-sum additivity of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_sum_left {ι : Type*} (s : Finset ι) (g : ι → Fin n → ℝ) (Y : Fin n → ℝ) :
    minkowski1Inner (∑ a ∈ s, g a) Y = ∑ a ∈ s, minkowski1Inner (g a) Y :=
  signedInner_sum_left (singleTimelikeSign (0 : Fin n)) s g Y
/-- Right finite-sum additivity of `Papers.arxiv_1302_6082.minkowski1Inner`. -/
theorem minkowski1Inner_sum_right {ι : Type*} (X : Fin n → ℝ) (s : Finset ι) (g : ι → Fin n → ℝ) :
    minkowski1Inner X (∑ a ∈ s, g a) = ∑ a ∈ s, minkowski1Inner X (g a) :=
  signedInner_sum_right (singleTimelikeSign (0 : Fin n)) X s g
/-- Pairing a standard coordinate vector `Pi.single i 1` on the left with `Y` in $E_1^n$. -/
theorem minkowski1Inner_single_left (i : Fin n) (Y : Fin n → ℝ) :
    minkowski1Inner (Pi.single i 1) Y = singleTimelikeSign (0 : Fin n) i * Y i :=
  signedInner_single_left (singleTimelikeSign (0 : Fin n)) i Y
/-- Pairing `X` with a standard coordinate vector `Pi.single i 1` on the right in $E_1^n$. -/
theorem minkowski1Inner_single_right (X : Fin n → ℝ) (i : Fin n) :
    minkowski1Inner X (Pi.single i 1) = singleTimelikeSign (0 : Fin n) i * X i :=
  signedInner_single_right (singleTimelikeSign (0 : Fin n)) X i

/-- Nondegeneracy of `Papers.arxiv_1302_6082.minkowski1Inner`: a vector orthogonal to all of
`Fin n → ℝ` vanishes. -/
theorem eq_zero_of_forall_minkowski1Inner {X : Fin n → ℝ}
    (hX : ∀ Y : Fin n → ℝ, minkowski1Inner X Y = 0) : X = 0 :=
  eq_zero_of_forall_signedInner (isCausalSignVec_singleTimelikeSign (0 : Fin n)) hX
/-- Characterization of the zero vector by vanishing `minkowski1Inner` against all vectors. -/
theorem minkowski1Inner_eq_zero_forall_iff (X : Fin n → ℝ) :
    (∀ Y : Fin n → ℝ, minkowski1Inner X Y = 0) ↔ X = 0 :=
  signedInner_eq_zero_forall_iff (isCausalSignVec_singleTimelikeSign (0 : Fin n)) X

/-- Product rule for differentiating `Papers.arxiv_1302_6082.minkowski1Inner` along two curves. -/
theorem hasDerivAt_minkowski1Inner {X Y : ℝ → Fin n → ℝ} {X' Y' : Fin n → ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ minkowski1Inner (X s) (Y s))
      (minkowski1Inner X' (Y t) + minkowski1Inner (X t) Y') t :=
  hasDerivAt_signedInner (singleTimelikeSign (0 : Fin n)) hX hY

/-- Pseudo-Euclidean norm `‖X‖ = √|⟨X, X⟩|` on Minkowski `n`-space `Fin n → ℝ`. -/
noncomputable def minkowski1Norm (X : Fin n → ℝ) : ℝ :=
  signedNorm (singleTimelikeSign (0 : Fin n)) X
theorem minkowski1Norm_def (X : Fin n → ℝ) :
    minkowski1Norm X = signedNorm (singleTimelikeSign (0 : Fin n)) X := rfl
/-- Expression of `Papers.arxiv_1302_6082.minkowski1Norm` as `√|minkowski1Inner X X|`. -/
theorem minkowski1Norm_eq_sqrt (X : Fin n → ℝ) :
    minkowski1Norm X = Real.sqrt |minkowski1Inner X X| :=
  signedNorm_def (singleTimelikeSign (0 : Fin n)) X
/-- Nonnegativity `0 ≤ minkowski1Norm X` of the Minkowski norm. -/
theorem minkowski1Norm_nonneg (X : Fin n → ℝ) : 0 ≤ minkowski1Norm X :=
  signedNorm_nonneg (singleTimelikeSign (0 : Fin n)) X
/-- Squared Minkowski norm identity `minkowski1Norm X ^ 2 = |minkowski1Inner X X|`. -/
theorem sq_minkowski1Norm (X : Fin n → ℝ) : minkowski1Norm X ^ 2 = |minkowski1Inner X X| :=
  sq_signedNorm (singleTimelikeSign (0 : Fin n)) X
/-- Absolute scalar homogeneity `minkowski1Norm (c • X) = |c| * minkowski1Norm X`. -/
theorem minkowski1Norm_smul (c : ℝ) (X : Fin n → ℝ) :
    minkowski1Norm (c • X) = |c| * minkowski1Norm X :=
  signedNorm_smul (singleTimelikeSign (0 : Fin n)) X c
@[simp, grind =] theorem minkowski1Norm_neg (X : Fin n → ℝ) :
    minkowski1Norm (-X) = minkowski1Norm X := signedNorm_neg (singleTimelikeSign (0 : Fin n)) X
@[simp, grind =] theorem minkowski1Norm_zero : minkowski1Norm (0 : Fin n → ℝ) = 0 :=
  signedNorm_zero (singleTimelikeSign (0 : Fin n))
/-- Strict positivity characterization `0 < minkowski1Norm X ↔ minkowski1Inner X X ≠ 0`. -/
theorem minkowski1Norm_pos_iff (X : Fin n → ℝ) :
    0 < minkowski1Norm X ↔ minkowski1Inner X X ≠ 0 :=
  signedNorm_pos_iff (singleTimelikeSign (0 : Fin n)) X
/-- Vanishing characterization `minkowski1Norm X = 0 ↔ minkowski1Inner X X = 0`. -/
theorem minkowski1Norm_eq_zero_iff (X : Fin n → ℝ) :
    minkowski1Norm X = 0 ↔ minkowski1Inner X X = 0 := by
  rw [minkowski1Norm_eq_sqrt, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero]

end GeneralDim

/-- Coordinate formula `minkowski1Inner X Y = -X 0 * Y 0 + ∑ i : Fin m, X i.succ * Y i.succ`
matching $\langle X, Y \rangle = -x_1 y_1 + \sum_{i=2}^n x_i y_i$ on `Fin (m + 1) → ℝ`. -/
@[simp, grind =] theorem minkowski1Inner_succ {m : ℕ} (X Y : Fin (m + 1) → ℝ) :
    minkowski1Inner X Y = -X 0 * Y 0 + ∑ i : Fin m, X i.succ * Y i.succ := by
  rw [minkowski1Inner_def, signedInner_apply, Fin.sum_univ_succ]; simp [singleTimelikeSign_apply]

/-- Four-dimensional bridge identifying `minkowski1Inner` on `Fin 4 → ℝ` with `minkowskiInner`. -/
theorem minkowski1Inner_fin4_eq_minkowskiInner (X Y : Fin 4 → ℝ) :
    minkowski1Inner X Y = minkowskiInner X Y := by
  rw [minkowski1Inner_succ, Fin.sum_univ_three, minkowskiInner_apply]; dsimp; ring

/-- Four-dimensional bridge identifying `minkowski1Bilin` on `Fin 4 → ℝ` with `minkowskiBilin`. -/
theorem minkowski1Bilin_fin4_eq_minkowskiBilin : minkowski1Bilin (n := 4) = minkowskiBilin := by
  refine LinearMap.ext₂ fun X Y ↦ ?_
  rw [minkowski1Bilin_apply, minkowski1Inner_fin4_eq_minkowskiInner, minkowskiInner_def,
    minkowskiBilin_def]; rfl

/-- Four-dimensional bridge identifying `minkowski1Norm` on `Fin 4 → ℝ` with `minkowskiNorm`. -/
theorem minkowski1Norm_fin4_eq_minkowskiNorm (X : Fin 4 → ℝ) :
    minkowski1Norm X = minkowskiNorm X := by
  rw [minkowski1Norm_eq_sqrt, minkowski1Inner_fin4_eq_minkowskiInner, minkowskiInner_apply,
    minkowskiNorm_apply]

end Minkowski1Space

/-! ### 2. Causal Character & Lorentzian Orthogonality -/

section CausalCharacter

section VectorCausal
variable {n : ℕ} [NeZero n]

/-- A vector `X : Fin n → ℝ` in $E_1^n$ is spacelike (in the convention of O'Neill and
`arXiv:1302.6082v1`, Section 2) if `0 < minkowski1Inner X X` or `X = 0`. -/
def IsSpacelikeMinkowskiVec (X : Fin n → ℝ) : Prop := 0 < minkowski1Inner X X ∨ X = 0
/-- A vector `X : Fin n → ℝ` in $E_1^n$ is timelike if `minkowski1Inner X X < 0`. -/
def IsTimelikeMinkowskiVec (X : Fin n → ℝ) : Prop := minkowski1Inner X X < 0
/-- A vector `X : Fin n → ℝ` in $E_1^n$ is lightlike (null) if `minkowski1Inner X X = 0` and
`X ≠ 0`. -/
def IsLightlikeMinkowskiVec (X : Fin n → ℝ) : Prop := minkowski1Inner X X = 0 ∧ X ≠ 0

theorem isSpacelikeMinkowskiVec_def (X : Fin n → ℝ) :
    IsSpacelikeMinkowskiVec X = (0 < minkowski1Inner X X ∨ X = 0) := rfl
theorem isTimelikeMinkowskiVec_def (X : Fin n → ℝ) :
    IsTimelikeMinkowskiVec X = (minkowski1Inner X X < 0) := rfl
theorem isLightlikeMinkowskiVec_def (X : Fin n → ℝ) :
    IsLightlikeMinkowskiVec X = (minkowski1Inner X X = 0 ∧ X ≠ 0) := rfl

@[simp, grind =] theorem isSpacelikeMinkowskiVec_iff {X : Fin n → ℝ} :
    IsSpacelikeMinkowskiVec X ↔ 0 < minkowski1Inner X X ∨ X = 0 := Iff.rfl
@[simp, grind =] theorem isTimelikeMinkowskiVec_iff {X : Fin n → ℝ} :
    IsTimelikeMinkowskiVec X ↔ minkowski1Inner X X < 0 := Iff.rfl
@[simp, grind =] theorem isLightlikeMinkowskiVec_iff {X : Fin n → ℝ} :
    IsLightlikeMinkowskiVec X ↔ minkowski1Inner X X = 0 ∧ X ≠ 0 := Iff.rfl

/-- The zero vector in $E_1^n$ is spacelike under `IsSpacelikeMinkowskiVec`. -/
theorem isSpacelikeMinkowskiVec_zero : IsSpacelikeMinkowskiVec (0 : Fin n → ℝ) := Or.inr rfl

/-- Bridge between `IsSpacelikeMinkowskiVec` and `TauCeti.Manifold.IsSpacelikeVec` on $E_1^n$. -/
theorem isSpacelikeMinkowskiVec_iff_isSpacelikeVec_or_eq_zero (X : Fin n → ℝ) :
    IsSpacelikeMinkowskiVec X ↔ TauCeti.Manifold.IsSpacelikeVec minkowski1Bilin X ∨ X = 0 := by
  rw [isSpacelikeMinkowskiVec_iff, TauCeti.Manifold.isSpacelikeVec_iff, minkowski1Bilin_apply]
/-- For `X ≠ 0`, `IsSpacelikeMinkowskiVec X` coincides with `TauCeti.Manifold.IsSpacelikeVec`. -/
theorem isSpacelikeMinkowskiVec_iff_isSpacelikeVec_of_ne_zero {X : Fin n → ℝ} (hX : X ≠ 0) :
    IsSpacelikeMinkowskiVec X ↔ TauCeti.Manifold.IsSpacelikeVec minkowski1Bilin X := by
  rw [isSpacelikeMinkowskiVec_iff_isSpacelikeVec_or_eq_zero]; simp [hX]
/-- Exact bridge between `IsTimelikeMinkowskiVec` and `TauCeti.Manifold.IsTimelikeVec`. -/
theorem isTimelikeMinkowskiVec_iff_isTimelikeVec (X : Fin n → ℝ) :
    IsTimelikeMinkowskiVec X ↔ TauCeti.Manifold.IsTimelikeVec minkowski1Bilin X := by
  rw [isTimelikeMinkowskiVec_iff, TauCeti.Manifold.isTimelikeVec_iff, minkowski1Bilin_apply]
/-- Bridge between `IsLightlikeMinkowskiVec` and `TauCeti.Manifold.IsNullVec` with `X ≠ 0`. -/
theorem isLightlikeMinkowskiVec_iff_isNullVec_and_ne_zero (X : Fin n → ℝ) :
    IsLightlikeMinkowskiVec X ↔ TauCeti.Manifold.IsNullVec minkowski1Bilin X ∧ X ≠ 0 := by
  rw [isLightlikeMinkowskiVec_iff, TauCeti.Manifold.isNullVec_iff, minkowski1Bilin_apply]
/-- For `X ≠ 0`, `IsLightlikeMinkowskiVec X` coincides with `TauCeti.Manifold.IsNullVec`. -/
theorem isLightlikeMinkowskiVec_iff_isNullVec_of_ne_zero {X : Fin n → ℝ} (hX : X ≠ 0) :
    IsLightlikeMinkowskiVec X ↔ TauCeti.Manifold.IsNullVec minkowski1Bilin X := by
  rw [isLightlikeMinkowskiVec_iff_isNullVec_and_ne_zero]; simp [hX]
/-- Bridge characterizing `TauCeti.Manifold.IsNonNullVec minkowski1Bilin X`. -/
theorem isNonNullVec_minkowski1Bilin_iff (X : Fin n → ℝ) :
    TauCeti.Manifold.IsNonNullVec minkowski1Bilin X ↔ minkowski1Inner X X ≠ 0 := by
  rw [TauCeti.Manifold.isNonNullVec_iff, minkowski1Bilin_apply]

/-- A vector in $E_1^n$ is non-null if and only if it is either nonzero spacelike or timelike. -/
theorem isNonNullVec_minkowski1Bilin_iff_spacelike_ne_zero_or_timelike (X : Fin n → ℝ) :
    TauCeti.Manifold.IsNonNullVec minkowski1Bilin X ↔
      (IsSpacelikeMinkowskiVec X ∧ X ≠ 0) ∨ IsTimelikeMinkowskiVec X := by
  rw [isNonNullVec_minkowski1Bilin_iff, isSpacelikeMinkowskiVec_iff, isTimelikeMinkowskiVec_iff]
  refine ⟨fun hne ↦ ?_, fun h h0 ↦ ?_⟩
  · have hX : X ≠ 0 := fun h0 ↦ hne (by rw [h0, minkowski1Inner_zero_left])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl ⟨Or.inl hgt, hX⟩
  · rcases h with ⟨hsp | rfl, hX⟩ | htl
    · exact hsp.ne' h0
    · exact hX rfl
    · exact htl.ne h0

/-- Exhaustive causal trichotomy in $E_1^n$: every vector is spacelike, timelike, or lightlike. -/
theorem isSpacelikeMinkowskiVec_or_isTimelikeMinkowskiVec_or_isLightlikeMinkowskiVec
    (X : Fin n → ℝ) :
    IsSpacelikeMinkowskiVec X ∨ IsTimelikeMinkowskiVec X ∨ IsLightlikeMinkowskiVec X := by
  rcases lt_trichotomy (minkowski1Inner X X) 0 with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases eq_or_ne X 0 with rfl | hX
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr ⟨heq, hX⟩)
  · exact Or.inl (Or.inl hgt)

/-- Mutual exclusivity of `IsSpacelikeMinkowskiVec` and `IsTimelikeMinkowskiVec`. -/
theorem not_isSpacelikeMinkowskiVec_and_isTimelikeMinkowskiVec (X : Fin n → ℝ) :
    ¬ (IsSpacelikeMinkowskiVec X ∧ IsTimelikeMinkowskiVec X) := by
  rintro ⟨hsp | rfl, htl⟩
  · exact lt_asymm hsp htl
  · rw [isTimelikeMinkowskiVec_iff, minkowski1Inner_zero_left] at htl; exact lt_irrefl 0 htl

/-- Mutual exclusivity of `IsSpacelikeMinkowskiVec` and `IsLightlikeMinkowskiVec`. -/
theorem not_isSpacelikeMinkowskiVec_and_isLightlikeMinkowskiVec (X : Fin n → ℝ) :
    ¬ (IsSpacelikeMinkowskiVec X ∧ IsLightlikeMinkowskiVec X) := by
  rintro ⟨hsp | rfl, h0, hne⟩
  · exact hsp.ne' h0
  · exact hne rfl

/-- Mutual exclusivity of `IsTimelikeMinkowskiVec` and `IsLightlikeMinkowskiVec`. -/
theorem not_isTimelikeMinkowskiVec_and_isLightlikeMinkowskiVec (X : Fin n → ℝ) :
    ¬ (IsTimelikeMinkowskiVec X ∧ IsLightlikeMinkowskiVec X) :=
  fun ⟨htl, h0, _⟩ ↦ htl.ne h0

end VectorCausal

section CausalWitnesses

/-- Nonzero spacelike vector witness in two-dimensional Minkowski plane $E_1^2$. -/
theorem exists_spacelike_ne_zero_fin2 : ∃ X : Fin 2 → ℝ, X ≠ 0 ∧ IsSpacelikeMinkowskiVec X :=
  ⟨![0, 1], fun h ↦ by have h1 := congr_fun h 1; norm_num at h1, Or.inl (by simp)⟩
/-- Timelike vector witness in two-dimensional Minkowski plane $E_1^2$. -/
theorem exists_timelike_fin2 : ∃ X : Fin 2 → ℝ, IsTimelikeMinkowskiVec X := ⟨![1, 0], by simp⟩
/-- Lightlike vector witness in two-dimensional Minkowski plane $E_1^2$. -/
theorem exists_lightlike_fin2 : ∃ X : Fin 2 → ℝ, IsLightlikeMinkowskiVec X :=
  ⟨![1, 1], by simp, fun h ↦ by have h0 := congr_fun h 0; norm_num at h0⟩

/-- Simultaneous witnesses for all three nontrivial causal characters in $E_1^3$. -/
theorem exists_causal_witnesses_fin3 :
    (∃ X : Fin 3 → ℝ, X ≠ 0 ∧ IsSpacelikeMinkowskiVec X) ∧
      (∃ X : Fin 3 → ℝ, IsTimelikeMinkowskiVec X) ∧
      (∃ X : Fin 3 → ℝ, IsLightlikeMinkowskiVec X) :=
  ⟨⟨![0, 1, 0], fun h ↦ by have h1 := congr_fun h 1; norm_num at h1,
      Or.inl (by simp [Fin.sum_univ_two])⟩,
    ⟨![1, 0, 0], by simp [Fin.sum_univ_two]⟩,
    ⟨![1, 1, 0], by simp [Fin.sum_univ_two],
      fun h ↦ by have h0 := congr_fun h 0; norm_num at h0⟩⟩

end CausalWitnesses

section LorentzOrthogonality

/-- Lorentzian orthogonal-complement positivity in $E_1^{m+1}$: every nonzero vector `Y` orthogonal
to a timelike vector `X` satisfies `0 < minkowski1Inner Y Y`. -/
theorem minkowski1Inner_self_pos_of_timelike_orthog {m : ℕ} {X Y : Fin (m + 1) → ℝ}
    (hX : minkowski1Inner X X < 0) (hXY : minkowski1Inner X Y = 0) (hY : Y ≠ 0) :
    0 < minkowski1Inner Y Y := by
  rw [minkowski1Inner_succ] at hX hXY ⊢
  have hXsq : (∑ i : Fin m, X i.succ ^ 2) < X 0 ^ 2 := by
    have heq : ∑ i : Fin m, X i.succ * X i.succ = ∑ i : Fin m, X i.succ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq (X i.succ)).symm
    linarith
  have hYsq_eq : ∑ i : Fin m, Y i.succ * Y i.succ = ∑ i : Fin m, Y i.succ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (Y i.succ)).symm
  have hX0_pos : 0 < X 0 ^ 2 :=
    lt_of_le_of_lt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hXsq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin m ↦ X i.succ)
    (fun i : Fin m ↦ Y i.succ)
  have hprod_eq : X 0 * Y 0 = ∑ i : Fin m, X i.succ * Y i.succ := by linarith
  have hmul_le : X 0 ^ 2 * Y 0 ^ 2 ≤
      (∑ i : Fin m, X i.succ ^ 2) * (∑ i : Fin m, Y i.succ ^ 2) := by
    calc X 0 ^ 2 * Y 0 ^ 2 = (X 0 * Y 0) ^ 2 := by ring
      _ = (∑ i : Fin m, X i.succ * Y i.succ) ^ 2 := by rw [hprod_eq]
      _ ≤ (∑ i : Fin m, X i.succ ^ 2) * (∑ i : Fin m, Y i.succ ^ 2) := hcs
  have hSY_pos : 0 < ∑ i : Fin m, Y i.succ ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) fun h0 ↦ hY ?_
    have hSY0 : ∑ i : Fin m, Y i.succ ^ 2 = 0 := h0.symm
    have hY0_sq : Y 0 ^ 2 ≤ 0 := by
      have hle0 : X 0 ^ 2 * Y 0 ^ 2 ≤ 0 := by rw [hSY0, mul_zero] at hmul_le; exact hmul_le
      nlinarith
    have hY0 : Y 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hY0_sq (sq_nonneg _))
    have hYi : ∀ i : Fin m, Y i.succ = 0 := fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (Y j.succ)).mp hSY0 i
        (Finset.mem_univ i))
    ext k; exact Fin.cases hY0 hYi k
  have hlt : X 0 ^ 2 * Y 0 ^ 2 < X 0 ^ 2 * ∑ i : Fin m, Y i.succ ^ 2 :=
    lt_of_le_of_lt hmul_le (mul_lt_mul_of_pos_right hXsq hSY_pos)
  have hY0_lt : Y 0 ^ 2 < ∑ i : Fin m, Y i.succ ^ 2 := lt_of_mul_lt_mul_left hlt hX0_pos.le
  linarith

/-- In a pseudo-orthonormal frame of $E_1^{m+2}$ whose initial leg is timelike (`ε 0 = -1`), every
normal leg is spacelike (`ε r.succ = 1`). -/
theorem normal_sign_eq_one_of_timelike {m : ℕ} {ε : Fin (m + 2) → ℝ}
    {e : Fin (m + 2) → Fin (m + 2) → ℝ}
    (he : IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε e) (h0 : ε 0 = -1)
    (r : Fin (m + 1)) : ε r.succ = 1 := by
  have htl : minkowski1Inner (e 0) (e 0) < 0 := by
    rw [minkowski1Inner_def, he.signedInner_self 0, h0]; norm_num
  have horth : minkowski1Inner (e 0) (e r.succ) = 0 := by
    rw [minkowski1Inner_def, he.signedInner_of_ne (Fin.succ_ne_zero r).symm]
  have hne : e r.succ ≠ 0 := fun hz ↦ he.isCausalSignVec.ne_zero r.succ (by
    rw [← he.signedInner_self r.succ, hz, signedInner_zero_left])
  have hpos : 0 < ε r.succ := by
    rw [← he.signedInner_self r.succ, ← minkowski1Inner_def]
    exact minkowski1Inner_self_pos_of_timelike_orthog htl horth hne
  rcases isCausalSignVec_iff_eq_one_or_neg_one.mp he.isCausalSignVec r.succ with h1 | hneg1
  · exact h1
  · linarith

/-- In a pseudo-orthonormal frame of $E_1^{m+2}$ whose initial leg is spacelike (`ε 0 = 1`), at
least one normal leg is timelike (`ε r.succ = -1`). -/
theorem exists_normal_sign_eq_neg_one_of_spacelike {m : ℕ} {ε : Fin (m + 2) → ℝ}
    {e : Fin (m + 2) → Fin (m + 2) → ℝ}
    (he : IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε e) (h0 : ε 0 = 1) :
    ∃ r : Fin (m + 1), ε r.succ = -1 := by
  by_contra! hall
  have hones : ∀ r : Fin (m + 1), ε r.succ = 1 := fun r ↦
    (isCausalSignVec_iff_eq_one_or_neg_one.mp he.isCausalSignVec r.succ).resolve_right (hall r)
  have hprod := prod_eq_of_isPseudoOrthonormalFrame (isCausalSignVec_singleTimelikeSign 0) he
  rw [prod_singleTimelikeSign, Fin.prod_univ_succ, h0, one_mul,
    Finset.prod_eq_one fun r _ ↦ hones r] at hprod
  norm_num at hprod

end LorentzOrthogonality

section CurveCausal
variable {n : ℕ} [NeZero n]

/-- A curve `α : ℝ → Fin n → ℝ` in $E_1^n$ is spacelike on `I` if `deriv α u` is spacelike at
every `u ∈ I`. -/
def IsSpacelikeCurveOn (α : ℝ → Fin n → ℝ) (I : Set ℝ) : Prop :=
  ∀ u ∈ I, IsSpacelikeMinkowskiVec (deriv α u)
/-- A curve `α : ℝ → Fin n → ℝ` in $E_1^n$ is timelike on `I` if `deriv α u` is timelike at
every `u ∈ I`. -/
def IsTimelikeCurveOn (α : ℝ → Fin n → ℝ) (I : Set ℝ) : Prop :=
  ∀ u ∈ I, IsTimelikeMinkowskiVec (deriv α u)
/-- A curve `α : ℝ → Fin n → ℝ` in $E_1^n$ is lightlike (null) on `I` if `deriv α u` is lightlike
at every `u ∈ I`. -/
def IsLightlikeCurveOn (α : ℝ → Fin n → ℝ) (I : Set ℝ) : Prop :=
  ∀ u ∈ I, IsLightlikeMinkowskiVec (deriv α u)
/-- A curve `α : ℝ → Fin n → ℝ` in $E_1^n$ is non-null on `I` if
`minkowski1Inner (deriv α u) (deriv α u) ≠ 0` for all `u ∈ I`. -/
def IsNonNullCurveOn (α : ℝ → Fin n → ℝ) (I : Set ℝ) : Prop :=
  ∀ u ∈ I, minkowski1Inner (deriv α u) (deriv α u) ≠ 0

theorem isSpacelikeCurveOn_def (α : ℝ → Fin n → ℝ) (I : Set ℝ) :
    IsSpacelikeCurveOn α I = ∀ u ∈ I, IsSpacelikeMinkowskiVec (deriv α u) := rfl
theorem isTimelikeCurveOn_def (α : ℝ → Fin n → ℝ) (I : Set ℝ) :
    IsTimelikeCurveOn α I = ∀ u ∈ I, IsTimelikeMinkowskiVec (deriv α u) := rfl
theorem isLightlikeCurveOn_def (α : ℝ → Fin n → ℝ) (I : Set ℝ) :
    IsLightlikeCurveOn α I = ∀ u ∈ I, IsLightlikeMinkowskiVec (deriv α u) := rfl
theorem isNonNullCurveOn_def (α : ℝ → Fin n → ℝ) (I : Set ℝ) :
    IsNonNullCurveOn α I = ∀ u ∈ I, minkowski1Inner (deriv α u) (deriv α u) ≠ 0 := rfl

@[simp, grind =] theorem isSpacelikeCurveOn_iff {α : ℝ → Fin n → ℝ} {I : Set ℝ} :
    IsSpacelikeCurveOn α I ↔ ∀ u ∈ I, IsSpacelikeMinkowskiVec (deriv α u) := Iff.rfl
@[simp, grind =] theorem isTimelikeCurveOn_iff {α : ℝ → Fin n → ℝ} {I : Set ℝ} :
    IsTimelikeCurveOn α I ↔ ∀ u ∈ I, IsTimelikeMinkowskiVec (deriv α u) := Iff.rfl
@[simp, grind =] theorem isLightlikeCurveOn_iff {α : ℝ → Fin n → ℝ} {I : Set ℝ} :
    IsLightlikeCurveOn α I ↔ ∀ u ∈ I, IsLightlikeMinkowskiVec (deriv α u) := Iff.rfl
@[simp, grind =] theorem isNonNullCurveOn_iff {α : ℝ → Fin n → ℝ} {I : Set ℝ} :
    IsNonNullCurveOn α I ↔ ∀ u ∈ I, minkowski1Inner (deriv α u) (deriv α u) ≠ 0 := Iff.rfl

/-- Every timelike curve on `I` is non-null on `I`. -/
theorem IsTimelikeCurveOn.isNonNullCurveOn {α : ℝ → Fin n → ℝ} {I : Set ℝ}
    (h : IsTimelikeCurveOn α I) : IsNonNullCurveOn α I := fun u hu ↦ (h u hu).ne
/-- Every spacelike curve on `I` with nowhere-vanishing velocity on `I` is non-null on `I`. -/
theorem IsSpacelikeCurveOn.isNonNullCurveOn_of_deriv_ne_zero {α : ℝ → Fin n → ℝ} {I : Set ℝ}
    (h : IsSpacelikeCurveOn α I) (hreg : ∀ u ∈ I, deriv α u ≠ 0) : IsNonNullCurveOn α I :=
  fun u hu ↦ ((h u hu).resolve_right (hreg u hu)).ne'

end CurveCausal

end CausalCharacter

/-! ### 3. Moving Frenet Frames in $E_1^{m+2}$ -/

section FrenetFrames

section UnitSpeedDefs
variable {m : ℕ} (ε : Fin (m + 2) → ℝ) (α : ℝ → Fin (m + 2) → ℝ)
  (V : ℝ → Fin (m + 2) → Fin (m + 2) → ℝ) (k : Fin (m + 1) → ℝ → ℝ)

/-- Pointwise unit-speed moving Frenet frame predicate along `α : ℝ → Fin (m + 2) → ℝ` in
$E_1^{m+2}$ at arclength parameter `s : ℝ`. -/
def HasUnitFrenetFrameAt (s : ℝ) : Prop :=
  IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V s) ∧
    HasDerivAt α (V s 0) s ∧
    HasDerivAt (fun τ ↦ V τ 0) (k 0 s • V s 1) s ∧
    (∀ j : Fin m, HasDerivAt (fun τ ↦ V τ j.castSucc.succ)
      (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc s) • V s j.castSucc.castSucc +
        k j.succ s • V s j.succ.succ) s) ∧
    HasDerivAt (fun τ ↦ V τ (Fin.last (m + 1)))
      (-(ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) * k (Fin.last m) s) •
        V s (Fin.last m).castSucc) s

/-- Moving unit-speed Frenet frame predicate along `α` across a parameter domain `I ⊆ ℝ`. -/
def HasUnitFrenetFrameOn (I : Set ℝ) : Prop := ∀ s ∈ I, HasUnitFrenetFrameAt ε α V k s

theorem hasUnitFrenetFrameAt_def (s : ℝ) :
    HasUnitFrenetFrameAt ε α V k s =
      (IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V s) ∧
        HasDerivAt α (V s 0) s ∧
        HasDerivAt (fun τ ↦ V τ 0) (k 0 s • V s 1) s ∧
        (∀ j : Fin m, HasDerivAt (fun τ ↦ V τ j.castSucc.succ)
          (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc s) •
              V s j.castSucc.castSucc +
            k j.succ s • V s j.succ.succ) s) ∧
        HasDerivAt (fun τ ↦ V τ (Fin.last (m + 1)))
          (-(ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) * k (Fin.last m) s) •
            V s (Fin.last m).castSucc) s) := rfl
theorem hasUnitFrenetFrameOn_def (I : Set ℝ) :
    HasUnitFrenetFrameOn ε α V k I = ∀ s ∈ I, HasUnitFrenetFrameAt ε α V k s := rfl

end UnitSpeedDefs

section UnitSpeedAPI
variable {m : ℕ} {ε : Fin (m + 2) → ℝ} {α : ℝ → Fin (m + 2) → ℝ}
  {V : ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {k : Fin (m + 1) → ℝ → ℝ} {s : ℝ} {I : Set ℝ}

@[simp, grind =] theorem hasUnitFrenetFrameAt_iff :
    HasUnitFrenetFrameAt ε α V k s ↔
      IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V s) ∧
        HasDerivAt α (V s 0) s ∧
        HasDerivAt (fun τ ↦ V τ 0) (k 0 s • V s 1) s ∧
        (∀ j : Fin m, HasDerivAt (fun τ ↦ V τ j.castSucc.succ)
          (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc s) •
              V s j.castSucc.castSucc +
            k j.succ s • V s j.succ.succ) s) ∧
        HasDerivAt (fun τ ↦ V τ (Fin.last (m + 1)))
          (-(ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) * k (Fin.last m) s) •
            V s (Fin.last m).castSucc) s := Iff.rfl
@[simp, grind =] theorem hasUnitFrenetFrameOn_iff :
    HasUnitFrenetFrameOn ε α V k I ↔ ∀ s ∈ I, HasUnitFrenetFrameAt ε α V k s := Iff.rfl

namespace HasUnitFrenetFrameAt
variable (h : HasUnitFrenetFrameAt ε α V k s)
include h

/-- Pseudo-orthonormality of `V s` in $E_1^{m+2}$. -/
theorem isPseudoOrthonormalFrame : IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V s) := h.1
/-- Causal-sign property `∀ i, ε i ^ 2 = 1` of the frame signs `ε`. -/
theorem isCausalSignVec : IsCausalSignVec ε := h.1.isCausalSignVec
/-- Unit-speed tangent relation `HasDerivAt α (V s 0) s`. -/
theorem hasDerivAt_curve : HasDerivAt α (V s 0) s := h.2.1
/-- Tangent vector identity `deriv α s = V s 0`. -/
theorem deriv_curve : deriv α s = V s 0 := h.hasDerivAt_curve.deriv
/-- Unit-speed inner product identity `minkowski1Inner (deriv α s) (deriv α s) = ε 0`. -/
theorem minkowski1Inner_deriv_self : minkowski1Inner (deriv α s) (deriv α s) = ε 0 := by
  rw [h.deriv_curve, minkowski1Inner_def, h.isPseudoOrthonormalFrame.signedInner_self 0]
/-- Unit-speed norm identity `minkowski1Norm (deriv α s) = 1`. -/
theorem minkowski1Norm_deriv_eq_one : minkowski1Norm (deriv α s) = 1 := by
  rw [minkowski1Norm_eq_sqrt, h.minkowski1Inner_deriv_self]
  rcases isCausalSignVec_iff_eq_one_or_neg_one.mp h.isCausalSignVec 0 with h0 | h0 <;> simp [h0]
/-- First Frenet equation `HasDerivAt (fun τ ↦ V τ 0) (k 0 s • V s 1) s`. -/
theorem hasDerivAt_zero : HasDerivAt (fun τ ↦ V τ 0) (k 0 s • V s 1) s := h.2.2.1
/-- Derivative form of the first Frenet equation. -/
theorem deriv_zero : deriv (fun τ ↦ V τ 0) s = k 0 s • V s 1 := h.hasDerivAt_zero.deriv
/-- Interior Frenet equation for `V τ j.castSucc.succ` (`j : Fin m`). -/
theorem hasDerivAt_interior (j : Fin m) :
    HasDerivAt (fun τ ↦ V τ j.castSucc.succ)
      (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc s) • V s j.castSucc.castSucc +
        k j.succ s • V s j.succ.succ) s := h.2.2.2.1 j
/-- Derivative form of the interior Frenet equation (`j : Fin m`). -/
theorem deriv_interior (j : Fin m) :
    deriv (fun τ ↦ V τ j.castSucc.succ) s =
      (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc s) • V s j.castSucc.castSucc +
        k j.succ s • V s j.succ.succ) := (h.hasDerivAt_interior j).deriv
/-- Terminal Frenet equation for `V τ (Fin.last (m + 1))`. -/
theorem hasDerivAt_last :
    HasDerivAt (fun τ ↦ V τ (Fin.last (m + 1)))
      (-(ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) * k (Fin.last m) s) •
        V s (Fin.last m).castSucc) s := h.2.2.2.2
/-- Derivative form of the terminal Frenet equation. -/
theorem deriv_last :
    deriv (fun τ ↦ V τ (Fin.last (m + 1))) s =
      (-(ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) * k (Fin.last m) s) •
        V s (Fin.last m).castSucc) := h.hasDerivAt_last.deriv

end HasUnitFrenetFrameAt

/-- Pointwise projection from `HasUnitFrenetFrameOn` at `hs : s ∈ I`. -/
theorem HasUnitFrenetFrameOn.at (h : HasUnitFrenetFrameOn ε α V k I) (hs : s ∈ I) :
    HasUnitFrenetFrameAt ε α V k s := h s hs
/-- Domain monotonicity of `HasUnitFrenetFrameOn`. -/
theorem HasUnitFrenetFrameOn.mono {J : Set ℝ} (h : HasUnitFrenetFrameOn ε α V k I) (hJI : J ⊆ I) :
    HasUnitFrenetFrameOn ε α V k J := fun τ hτ ↦ h τ (hJI hτ)

/-- Along any pointwise pseudo-orthonormal frame `V` in $E_1^{m+2}$ whose legs are differentiable
at `s` and satisfy the initial and interior unit-speed Frenet equations at `s`, the terminal leg
`V (Fin.last (m + 1))` automatically satisfies
`HasDerivAt (fun τ ↦ V τ (Fin.last (m + 1)))
  (-(ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) * k (Fin.last m) s) •
    V s (Fin.last m).castSucc) s`
with zero trailing term (justifying from first principles why the dangling `+ k_i V_{i+1}` printed
in `arXiv:1302.6082v1`, Section 2 vanishes). -/
theorem hasDerivAt_last_of_unitFrenet
    (hdiff : ∀ a : Fin (m + 2), DifferentiableAt ℝ (fun τ ↦ V τ a) s)
    (hframe : ∀ τ : ℝ, IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V τ))
    (h0 : HasDerivAt (fun τ ↦ V τ 0) (k 0 s • V s 1) s)
    (hint : ∀ j : Fin m, HasDerivAt (fun τ ↦ V τ j.castSucc.succ)
      (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc s) • V s j.castSucc.castSucc +
        k j.succ s • V s j.succ.succ) s) :
    HasDerivAt (fun τ ↦ V τ (Fin.last (m + 1)))
      (-(ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) * k (Fin.last m) s) •
        V s (Fin.last m).castSucc) s := by
  let L : Fin (m + 2) := Fin.last (m + 1)
  let P : Fin (m + 2) := (Fin.last m).castSucc
  let rhs : Fin (m + 2) → ℝ := -(ε P * ε L * k (Fin.last m) s) • V s P
  suffices hderiv_eq : deriv (fun τ ↦ V τ L) s = rhs from
    (hdiff L).hasDerivAt.congr_deriv hderiv_eq
  have hskew : ∀ a : Fin (m + 2),
      signedInner (singleTimelikeSign 0) (deriv (fun τ ↦ V τ L) s) (V s a) =
        -signedInner (singleTimelikeSign 0) (V s L) (deriv (fun τ ↦ V τ a) s) := fun a ↦ by
    have hprod := hasDerivAt_signedInner (singleTimelikeSign 0) (hdiff L).hasDerivAt
      (hdiff a).hasDerivAt
    have hconst : HasDerivAt
        (fun τ ↦ signedInner (singleTimelikeSign 0) (V τ L) (V τ a)) 0 s :=
      (hasDerivAt_const s (if L = a then ε L else 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (hframe τ).signedInner_eq L a)
    linarith [hprod.unique hconst]
  have hpair : ∀ a : Fin (m + 2),
      signedInner (singleTimelikeSign 0) (deriv (fun τ ↦ V τ L) s) (V s a) =
        signedInner (singleTimelikeSign 0) rhs (V s a) := fun a ↦ by
    rcases eq_or_ne a L with rfl | haL
    · have hself : signedInner (singleTimelikeSign 0) (deriv (fun τ ↦ V τ L) s) (V s L) = 0 := by
        have h1 := hskew L; rw [signedInner_comm (singleTimelikeSign 0) (V s L)] at h1; linarith
      have hPL : P ≠ L := by intro h; have hv := congr_arg Fin.val h; simp [P, L] at hv
      rw [hself, signedInner_smul_left, (hframe s).signedInner_of_ne hPL, mul_zero]
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [hskew 0, h0.deriv, signedInner_smul_right]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hL1 : L = (1 : Fin 2) := rfl
          have hP0 : P = (0 : Fin 2) := rfl
          have hlast0 : Fin.last 0 = (0 : Fin 1) := rfl
          dsimp only [rhs]
          rw [hL1, hP0, hlast0, signedInner_smul_left, (hframe s).signedInner_self 1,
            (hframe s).signedInner_self 0,
            show -(ε 0 * ε 1 * k 0 s) * ε 0 = -(ε 0 * ε 0) * (ε 1 * k 0 s) by ring,
            (hframe s).isCausalSignVec.mul_self 0]; ring
        · have hL1 : L ≠ (1 : Fin (m + 2)) := by
            intro h; have hv := congr_arg Fin.val h; simp [L] at hv; omega
          have hP0 : P ≠ (0 : Fin (m + 2)) := by
            intro h; have hv := congr_arg Fin.val h; simp [P] at hv; omega
          rw [(hframe s).signedInner_of_ne hL1, mul_zero, neg_zero, signedInner_smul_left,
            (hframe s).signedInner_of_ne hP0, mul_zero]
      · have ha_lt : a.val < m + 1 :=
          lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) fun hv ↦ haL (Fin.ext hv)
        have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun hv ↦ ha0 (Fin.ext hv)
        let j : Fin m := ⟨a.val - 1, by omega⟩
        have hj_eq : j.castSucc.succ = a := Fin.ext (by simp [j]; omega)
        have hL_ne_prev : L ≠ j.castSucc.castSucc := by
          intro h; have hv := congr_arg Fin.val h; simp [L, j] at hv; omega
        rw [← hj_eq, hskew j.castSucc.succ, (hint j).deriv, signedInner_add_right,
          signedInner_smul_right, signedInner_smul_right,
          (hframe s).signedInner_of_ne hL_ne_prev, mul_zero, zero_add]
        by_cases hjm : j.val + 1 = m
        · have hjP : j.castSucc.succ = P := Fin.ext (by simp [P, hjm])
          have hjsucc : j.succ = Fin.last m := Fin.ext (by simp [hjm])
          have hjL : j.succ.succ = L := Fin.ext (by simp [L, hjm])
          dsimp only [rhs]
          rw [hjP, hjL, hjsucc, signedInner_smul_left, (hframe s).signedInner_self L,
            (hframe s).signedInner_self P,
            show -(ε P * ε L * k (Fin.last m) s) * ε P =
              -(ε P * ε P) * (ε L * k (Fin.last m) s) by ring,
            (hframe s).isCausalSignVec.mul_self P]; ring
        · have hP_ne : P ≠ j.castSucc.succ := by
            intro h; have hv := congr_arg Fin.val h; simp [P] at hv; omega
          have hL_ne_next : L ≠ j.succ.succ := by
            intro h; have hv := congr_arg Fin.val h; simp [L] at hv; omega
          rw [(hframe s).signedInner_of_ne hL_ne_next, mul_zero, neg_zero, signedInner_smul_left,
            (hframe s).signedInner_of_ne hP_ne, mul_zero]
  rw [eq_sum_dualOneForm_smul (isCausalSignVec_singleTimelikeSign 0) (hframe s)
      (deriv (fun τ ↦ V τ L) s),
    eq_sum_dualOneForm_smul (isCausalSignVec_singleTimelikeSign 0) (hframe s) rhs]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [dualOneForm_apply, dualOneForm_apply, hpair a]

end UnitSpeedAPI

section GeneralSpeedDefs
variable {m : ℕ} (ε : Fin (m + 2) → ℝ) (α : ℝ → Fin (m + 2) → ℝ)
  (V : ℝ → Fin (m + 2) → Fin (m + 2) → ℝ) (k : Fin (m + 1) → ℝ → ℝ)

/-- Pointwise general-speed moving Frenet frame predicate along a regular non-null curve
`α : ℝ → Fin (m + 2) → ℝ` in $E_1^{m+2}$ at curve parameter `u : ℝ`. -/
def HasFrenetFrameAt (u : ℝ) : Prop :=
  IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u) ∧
    0 < minkowski1Norm (deriv α u) ∧
    HasDerivAt α (minkowski1Norm (deriv α u) • V u 0) u ∧
    HasDerivAt (fun ξ ↦ V ξ 0) ((minkowski1Norm (deriv α u) * k 0 u) • V u 1) u ∧
    (∀ j : Fin m, HasDerivAt (fun ξ ↦ V ξ j.castSucc.succ)
      (minkowski1Norm (deriv α u) •
        (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc u) • V u j.castSucc.castSucc +
          k j.succ u • V u j.succ.succ)) u) ∧
    HasDerivAt (fun ξ ↦ V ξ (Fin.last (m + 1)))
      (-(minkowski1Norm (deriv α u) * ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) *
          k (Fin.last m) u) • V u (Fin.last m).castSucc) u

/-- Moving general-speed Frenet frame predicate along `α` across a parameter domain `I ⊆ ℝ`. -/
def HasFrenetFrameOn (I : Set ℝ) : Prop := ∀ u ∈ I, HasFrenetFrameAt ε α V k u

theorem hasFrenetFrameAt_def (u : ℝ) :
    HasFrenetFrameAt ε α V k u =
      (IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u) ∧
        0 < minkowski1Norm (deriv α u) ∧
        HasDerivAt α (minkowski1Norm (deriv α u) • V u 0) u ∧
        HasDerivAt (fun ξ ↦ V ξ 0) ((minkowski1Norm (deriv α u) * k 0 u) • V u 1) u ∧
        (∀ j : Fin m, HasDerivAt (fun ξ ↦ V ξ j.castSucc.succ)
          (minkowski1Norm (deriv α u) •
            (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc u) •
                V u j.castSucc.castSucc +
              k j.succ u • V u j.succ.succ)) u) ∧
        HasDerivAt (fun ξ ↦ V ξ (Fin.last (m + 1)))
          (-(minkowski1Norm (deriv α u) * ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) *
              k (Fin.last m) u) • V u (Fin.last m).castSucc) u) := rfl
theorem hasFrenetFrameOn_def (I : Set ℝ) :
    HasFrenetFrameOn ε α V k I = ∀ u ∈ I, HasFrenetFrameAt ε α V k u := rfl

end GeneralSpeedDefs

section GeneralSpeedAPI
variable {m : ℕ} {ε : Fin (m + 2) → ℝ} {α : ℝ → Fin (m + 2) → ℝ}
  {V : ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {k : Fin (m + 1) → ℝ → ℝ} {u : ℝ} {I : Set ℝ}

@[simp, grind =] theorem hasFrenetFrameAt_iff :
    HasFrenetFrameAt ε α V k u ↔
      IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u) ∧
        0 < minkowski1Norm (deriv α u) ∧
        HasDerivAt α (minkowski1Norm (deriv α u) • V u 0) u ∧
        HasDerivAt (fun ξ ↦ V ξ 0) ((minkowski1Norm (deriv α u) * k 0 u) • V u 1) u ∧
        (∀ j : Fin m, HasDerivAt (fun ξ ↦ V ξ j.castSucc.succ)
          (minkowski1Norm (deriv α u) •
            (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc u) •
                V u j.castSucc.castSucc +
              k j.succ u • V u j.succ.succ)) u) ∧
        HasDerivAt (fun ξ ↦ V ξ (Fin.last (m + 1)))
          (-(minkowski1Norm (deriv α u) * ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) *
              k (Fin.last m) u) • V u (Fin.last m).castSucc) u := Iff.rfl
@[simp, grind =] theorem hasFrenetFrameOn_iff :
    HasFrenetFrameOn ε α V k I ↔ ∀ u ∈ I, HasFrenetFrameAt ε α V k u := Iff.rfl

namespace HasFrenetFrameAt
variable (h : HasFrenetFrameAt ε α V k u)
include h

/-- Pseudo-orthonormality of `V u` in $E_1^{m+2}$. -/
theorem isPseudoOrthonormalFrame : IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u) := h.1
/-- Causal-sign property `∀ i, ε i ^ 2 = 1` of the frame signs `ε`. -/
theorem isCausalSignVec : IsCausalSignVec ε := h.1.isCausalSignVec
/-- Strict positivity `0 < minkowski1Norm (deriv α u)` of the curve speed at `u`. -/
theorem norm_pos : 0 < minkowski1Norm (deriv α u) := h.2.1
/-- Nonvanishing `minkowski1Norm (deriv α u) ≠ 0` of the curve speed at `u`. -/
theorem norm_ne_zero : minkowski1Norm (deriv α u) ≠ 0 := h.norm_pos.ne'
/-- Velocity decomposition `HasDerivAt α (minkowski1Norm (deriv α u) • V u 0) u`. -/
theorem hasDerivAt_curve : HasDerivAt α (minkowski1Norm (deriv α u) • V u 0) u := h.2.2.1
/-- Velocity identity `deriv α u = minkowski1Norm (deriv α u) • V u 0`. -/
theorem deriv_curve : deriv α u = minkowski1Norm (deriv α u) • V u 0 := h.hasDerivAt_curve.deriv

/-- Signed squared-speed identity
`minkowski1Inner (deriv α u) (deriv α u) = ε 0 * minkowski1Norm (deriv α u) ^ 2`. -/
theorem minkowski1Inner_deriv_self :
    minkowski1Inner (deriv α u) (deriv α u) = ε 0 * minkowski1Norm (deriv α u) ^ 2 := by
  conv_lhs => rw [h.deriv_curve]
  rw [minkowski1Inner_smul_left, minkowski1Inner_smul_right, minkowski1Inner_def,
    h.isPseudoOrthonormalFrame.signedInner_self 0]; ring

/-- General-speed first Frenet equation at `u`. -/
theorem hasDerivAt_zero :
    HasDerivAt (fun ξ ↦ V ξ 0) ((minkowski1Norm (deriv α u) * k 0 u) • V u 1) u := h.2.2.2.1
/-- Derivative form of the general-speed first Frenet equation at `u`. -/
theorem deriv_zero :
    deriv (fun ξ ↦ V ξ 0) u = (minkowski1Norm (deriv α u) * k 0 u) • V u 1 :=
  h.hasDerivAt_zero.deriv
/-- General-speed interior Frenet equation at `u` (`j : Fin m`). -/
theorem hasDerivAt_interior (j : Fin m) :
    HasDerivAt (fun ξ ↦ V ξ j.castSucc.succ)
      (minkowski1Norm (deriv α u) •
        (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc u) • V u j.castSucc.castSucc +
          k j.succ u • V u j.succ.succ)) u := h.2.2.2.2.1 j
/-- Derivative form of the general-speed interior Frenet equation at `u` (`j : Fin m`). -/
theorem deriv_interior (j : Fin m) :
    deriv (fun ξ ↦ V ξ j.castSucc.succ) u =
      minkowski1Norm (deriv α u) •
        (-(ε j.castSucc.castSucc * ε j.castSucc.succ * k j.castSucc u) • V u j.castSucc.castSucc +
          k j.succ u • V u j.succ.succ) := (h.hasDerivAt_interior j).deriv
/-- General-speed terminal Frenet equation at `u`. -/
theorem hasDerivAt_last :
    HasDerivAt (fun ξ ↦ V ξ (Fin.last (m + 1)))
      (-(minkowski1Norm (deriv α u) * ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) *
          k (Fin.last m) u) • V u (Fin.last m).castSucc) u := h.2.2.2.2.2
/-- Derivative form of the general-speed terminal Frenet equation at `u`. -/
theorem deriv_last :
    deriv (fun ξ ↦ V ξ (Fin.last (m + 1))) u =
      (-(minkowski1Norm (deriv α u) * ε (Fin.last m).castSucc * ε (Fin.last (m + 1)) *
          k (Fin.last m) u) • V u (Fin.last m).castSucc) := h.hasDerivAt_last.deriv

/-- Pointwise differentiability of every frame leg `ξ ↦ V ξ a` at `u`. -/
theorem differentiableAt_frame (a : Fin (m + 2)) : DifferentiableAt ℝ (fun ξ ↦ V ξ a) u := by
  rcases eq_or_ne a (Fin.last (m + 1)) with rfl | haL
  · exact h.hasDerivAt_last.differentiableAt
  · rcases eq_or_ne a 0 with rfl | ha0
    · exact h.hasDerivAt_zero.differentiableAt
    · have ha_lt : a.val < m + 1 :=
        lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) fun hv ↦ haL (Fin.ext hv)
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun hv ↦ ha0 (Fin.ext hv)
      let j : Fin m := ⟨a.val - 1, by omega⟩
      have hj_eq : j.castSucc.succ = a := Fin.ext (by simp [j]; omega)
      exact hj_eq ▸ (h.hasDerivAt_interior j).differentiableAt

end HasFrenetFrameAt

/-- Pointwise projection from `HasFrenetFrameOn` at `hu : u ∈ I`. -/
theorem HasFrenetFrameOn.at (h : HasFrenetFrameOn ε α V k I) (hu : u ∈ I) :
    HasFrenetFrameAt ε α V k u := h u hu
/-- Domain monotonicity of `HasFrenetFrameOn`. -/
theorem HasFrenetFrameOn.mono {J : Set ℝ} (h : HasFrenetFrameOn ε α V k I) (hJI : J ⊆ I) :
    HasFrenetFrameOn ε α V k J := fun ξ hξ ↦ h ξ (hJI hξ)
/-- Every curve admitting a general-speed Frenet frame on `I` is non-null on `I`. -/
theorem HasFrenetFrameOn.isNonNullCurveOn (h : HasFrenetFrameOn ε α V k I) :
    IsNonNullCurveOn α I :=
  fun ξ hξ ↦ (minkowski1Norm_pos_iff (deriv α ξ)).mp (h ξ hξ).norm_pos

/-- Equivalence between `HasFrenetFrameAt` and `HasUnitFrenetFrameAt` when
`minkowski1Norm (deriv α s) = 1`. -/
theorem hasFrenetFrameAt_iff_hasUnitFrenetFrameAt {s : ℝ} (hv : minkowski1Norm (deriv α s) = 1) :
    HasFrenetFrameAt ε α V k s ↔ HasUnitFrenetFrameAt ε α V k s := by
  simp [hasFrenetFrameAt_iff, hasUnitFrenetFrameAt_iff, hv]
/-- Every unit-speed Frenet frame at `s` satisfies the general-speed Frenet equations at `s`. -/
theorem HasUnitFrenetFrameAt.hasFrenetFrameAt {s : ℝ} (h : HasUnitFrenetFrameAt ε α V k s) :
    HasFrenetFrameAt ε α V k s :=
  (hasFrenetFrameAt_iff_hasUnitFrenetFrameAt h.minkowski1Norm_deriv_eq_one).mpr h
/-- Every unit-speed Frenet frame on `I` satisfies `HasFrenetFrameOn` on `I`. -/
theorem HasUnitFrenetFrameOn.hasFrenetFrameOn (h : HasUnitFrenetFrameOn ε α V k I) :
    HasFrenetFrameOn ε α V k I := fun s hs ↦ (h s hs).hasFrenetFrameAt
/-- Equivalence between `HasFrenetFrameOn` and `HasUnitFrenetFrameOn` on unit-speed domains. -/
theorem hasFrenetFrameOn_iff_hasUnitFrenetFrameOn
    (hv : ∀ s ∈ I, minkowski1Norm (deriv α s) = 1) :
    HasFrenetFrameOn ε α V k I ↔ HasUnitFrenetFrameOn ε α V k I :=
  ⟨fun h s hs ↦ (hasFrenetFrameAt_iff_hasUnitFrenetFrameAt (hv s hs)).mp (h s hs),
    HasUnitFrenetFrameOn.hasFrenetFrameOn⟩

end GeneralSpeedAPI

end FrenetFrames

/-! ### 4. Curve Flow, Arclength, Inextensibility, Connection $\Psi$, & Schwarz Commutation -/

section CurveFlows

section GeneralAmbientFlow
variable {n : ℕ} [NeZero n]

/-- Parametric speed `v(u, t) = ‖∂α/∂u (u, t)‖` of a family of curves `α : ℝ → ℝ → Fin n → ℝ` in
$E_1^n$. -/
noncomputable def flowSpeed (α : ℝ → ℝ → Fin n → ℝ) (u t : ℝ) : ℝ :=
  minkowski1Norm (deriv (fun u' ↦ α u' t) u)
@[grind =] theorem flowSpeed_def (α : ℝ → ℝ → Fin n → ℝ) (u t : ℝ) :
    flowSpeed α u t = minkowski1Norm (deriv (fun u' ↦ α u' t) u) := rfl
/-- Nonnegativity `0 ≤ flowSpeed α u t` of the curve speed. -/
theorem flowSpeed_nonneg (α : ℝ → ℝ → Fin n → ℝ) (u t : ℝ) : 0 ≤ flowSpeed α u t :=
  minkowski1Norm_nonneg _
/-- Squared-speed identity for `flowSpeed α u t ^ 2` via `minkowski1Inner`. -/
theorem sq_flowSpeed (α : ℝ → ℝ → Fin n → ℝ) (u t : ℝ) :
    flowSpeed α u t ^ 2 =
      |minkowski1Inner (deriv (fun u' ↦ α u' t) u) (deriv (fun u' ↦ α u' t) u)| :=
  sq_minkowski1Norm _
/-- Strict positivity characterization of `Papers.arxiv_1302_6082.flowSpeed`. -/
theorem flowSpeed_pos_iff (α : ℝ → ℝ → Fin n → ℝ) (u t : ℝ) :
    0 < flowSpeed α u t ↔
      minkowski1Inner (deriv (fun u' ↦ α u' t) u) (deriv (fun u' ↦ α u' t) u) ≠ 0 :=
  minkowski1Norm_pos_iff _

/-- Arclength variation `s(u, t) = ∫ ξ in 0..u, flowSpeed α ξ t` of a family of curves in
$E_1^n$. -/
noncomputable def arcLengthVar (α : ℝ → ℝ → Fin n → ℝ) (u t : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..u, flowSpeed α ξ t
@[grind =] theorem arcLengthVar_def (α : ℝ → ℝ → Fin n → ℝ) (u t : ℝ) :
    arcLengthVar α u t = ∫ ξ in (0 : ℝ)..u, flowSpeed α ξ t := rfl
@[simp, grind =] theorem arcLengthVar_zero (α : ℝ → ℝ → Fin n → ℝ) (t : ℝ) :
    arcLengthVar α 0 t = 0 := intervalIntegral.integral_same
/-- Fundamental theorem of calculus `ds/du = v` for `arcLengthVar` when `ξ ↦ flowSpeed α ξ t` is
continuous. -/
theorem hasDerivAt_arcLengthVar {α : ℝ → ℝ → Fin n → ℝ} {u t : ℝ}
    (hcont : Continuous fun ξ ↦ flowSpeed α ξ t) :
    HasDerivAt (fun u' ↦ arcLengthVar α u' t) (flowSpeed α u t) u :=
  intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 u)) hcont.continuousAt

/-- Intrinsic arclength derivative `(∂g/∂s)(u, t) = v(u, t)⁻¹ * (∂g/∂u)(u, t)` of a scalar field
`g : ℝ → ℝ → ℝ` along `α`. -/
noncomputable def arcDerivScalar (α : ℝ → ℝ → Fin n → ℝ) (g : ℝ → ℝ → ℝ) (u t : ℝ) : ℝ :=
  (flowSpeed α u t)⁻¹ * deriv (fun u' ↦ g u' t) u
@[grind =] theorem arcDerivScalar_def (α : ℝ → ℝ → Fin n → ℝ) (g : ℝ → ℝ → ℝ) (u t : ℝ) :
    arcDerivScalar α g u t = (flowSpeed α u t)⁻¹ * deriv (fun u' ↦ g u' t) u := rfl
/-- At unit speed `flowSpeed α u t = 1`, `arcDerivScalar α g u t = deriv (fun u' ↦ g u' t) u`. -/
theorem arcDerivScalar_of_flowSpeed_eq_one {α : ℝ → ℝ → Fin n → ℝ} (g : ℝ → ℝ → ℝ) {u t : ℝ}
    (hv : flowSpeed α u t = 1) : arcDerivScalar α g u t = deriv (fun u' ↦ g u' t) u := by
  rw [arcDerivScalar_def, hv, inv_one, one_mul]
/-- Additivity of `arcDerivScalar` for scalar fields differentiable in `u'` at `u`. -/
theorem arcDerivScalar_add (α : ℝ → ℝ → Fin n → ℝ) {g₁ g₂ : ℝ → ℝ → ℝ} {u t : ℝ}
    (hg₁ : DifferentiableAt ℝ (fun u' ↦ g₁ u' t) u)
    (hg₂ : DifferentiableAt ℝ (fun u' ↦ g₂ u' t) u) :
    arcDerivScalar α (fun u' t' ↦ g₁ u' t' + g₂ u' t') u t =
      arcDerivScalar α g₁ u t + arcDerivScalar α g₂ u t := by
  have hd : deriv (fun u' ↦ g₁ u' t + g₂ u' t) u =
      deriv (fun u' ↦ g₁ u' t) u + deriv (fun u' ↦ g₂ u' t) u :=
    (hg₁.hasDerivAt.add hg₂.hasDerivAt).deriv
  rw [arcDerivScalar_def, arcDerivScalar_def, arcDerivScalar_def, hd, mul_add]
/-- Constant-multiple linearity of `arcDerivScalar`. -/
theorem arcDerivScalar_const_mul (α : ℝ → ℝ → Fin n → ℝ) (c : ℝ) (g : ℝ → ℝ → ℝ) (u t : ℝ) :
    arcDerivScalar α (fun u' t' ↦ c * g u' t') u t = c * arcDerivScalar α g u t := by
  rw [arcDerivScalar_def, arcDerivScalar_def, deriv_const_mul_field, mul_left_comm]
/-- Product rule for `arcDerivScalar` on scalar fields differentiable in `u'` at `u`. -/
theorem arcDerivScalar_mul (α : ℝ → ℝ → Fin n → ℝ) {g₁ g₂ : ℝ → ℝ → ℝ} {u t : ℝ}
    (hg₁ : DifferentiableAt ℝ (fun u' ↦ g₁ u' t) u)
    (hg₂ : DifferentiableAt ℝ (fun u' ↦ g₂ u' t) u) :
    arcDerivScalar α (fun u' t' ↦ g₁ u' t' * g₂ u' t') u t =
      arcDerivScalar α g₁ u t * g₂ u t + g₁ u t * arcDerivScalar α g₂ u t := by
  have hd : deriv (fun u' ↦ g₁ u' t * g₂ u' t) u =
      deriv (fun u' ↦ g₁ u' t) u * g₂ u t + g₁ u t * deriv (fun u' ↦ g₂ u' t) u :=
    (hg₁.hasDerivAt.mul hg₂.hasDerivAt).deriv
  rw [arcDerivScalar_def, arcDerivScalar_def, arcDerivScalar_def, hd]; ring

/-- Intrinsic arclength derivative `(∂W/∂s)(u, t) = v(u, t)⁻¹ • (∂W/∂u)(u, t)` of an ambient
vector field `W : ℝ → ℝ → Fin n → ℝ` along `α`. -/
noncomputable def arcDerivVec (α : ℝ → ℝ → Fin n → ℝ) (W : ℝ → ℝ → Fin n → ℝ) (u t : ℝ) :
    Fin n → ℝ := (flowSpeed α u t)⁻¹ • deriv (fun u' ↦ W u' t) u
theorem arcDerivVec_def (α : ℝ → ℝ → Fin n → ℝ) (W : ℝ → ℝ → Fin n → ℝ) (u t : ℝ) :
    arcDerivVec α W u t = (flowSpeed α u t)⁻¹ • deriv (fun u' ↦ W u' t) u := rfl
@[simp, grind =] theorem arcDerivVec_apply (α : ℝ → ℝ → Fin n → ℝ) (W : ℝ → ℝ → Fin n → ℝ)
    (u t : ℝ) (i : Fin n) :
    arcDerivVec α W u t i = (flowSpeed α u t)⁻¹ * deriv (fun u' ↦ W u' t) u i := rfl
/-- At unit speed `flowSpeed α u t = 1`, `arcDerivVec α W u t = deriv (fun u' ↦ W u' t) u`. -/
theorem arcDerivVec_of_flowSpeed_eq_one {α : ℝ → ℝ → Fin n → ℝ}
    (W : ℝ → ℝ → Fin n → ℝ) {u t : ℝ} (hv : flowSpeed α u t = 1) :
    arcDerivVec α W u t = deriv (fun u' ↦ W u' t) u := by
  rw [arcDerivVec_def, hv, inv_one, one_smul]
/-- Additivity of `arcDerivVec` for vector fields differentiable in `u'` at `u`. -/
theorem arcDerivVec_add (α : ℝ → ℝ → Fin n → ℝ) {W₁ W₂ : ℝ → ℝ → Fin n → ℝ} {u t : ℝ}
    (hW₁ : DifferentiableAt ℝ (fun u' ↦ W₁ u' t) u)
    (hW₂ : DifferentiableAt ℝ (fun u' ↦ W₂ u' t) u) :
    arcDerivVec α (fun u' t' ↦ W₁ u' t' + W₂ u' t') u t =
      arcDerivVec α W₁ u t + arcDerivVec α W₂ u t := by
  have hd : deriv (fun u' ↦ W₁ u' t + W₂ u' t) u =
      deriv (fun u' ↦ W₁ u' t) u + deriv (fun u' ↦ W₂ u' t) u :=
    (hW₁.hasDerivAt.add hW₂.hasDerivAt).deriv
  rw [arcDerivVec_def, arcDerivVec_def, arcDerivVec_def, hd, smul_add]
/-- Leibniz rule for `arcDerivVec` of a scalar-multiplied vector field `g • W`. -/
theorem arcDerivVec_smul (α : ℝ → ℝ → Fin n → ℝ) {g : ℝ → ℝ → ℝ} {W : ℝ → ℝ → Fin n → ℝ}
    {u t : ℝ} (hg : DifferentiableAt ℝ (fun u' ↦ g u' t) u)
    (hW : DifferentiableAt ℝ (fun u' ↦ W u' t) u) :
    arcDerivVec α (fun u' t' ↦ g u' t' • W u' t') u t =
      arcDerivScalar α g u t • W u t + g u t • arcDerivVec α W u t := by
  have hd : deriv (fun u' ↦ g u' t • W u' t) u =
      g u t • deriv (fun u' ↦ W u' t) u + deriv (fun u' ↦ g u' t) u • W u t :=
    (hg.hasDerivAt.smul hW.hasDerivAt).deriv
  ext i
  simp only [arcDerivVec_apply, arcDerivScalar_def, hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
/-- Finite-sum linearity of `arcDerivVec` for families differentiable in `u'` at `u`. -/
theorem arcDerivVec_sum {ι : Type*} (α : ℝ → ℝ → Fin n → ℝ) (s : Finset ι)
    {W : ι → ℝ → ℝ → Fin n → ℝ} {u t : ℝ}
    (hW : ∀ a ∈ s, DifferentiableAt ℝ (fun u' ↦ W a u' t) u) :
    arcDerivVec α (fun u' t' ↦ ∑ a ∈ s, W a u' t') u t =
      ∑ a ∈ s, arcDerivVec α (W a) u t := by
  have hsum : HasDerivAt (fun u' ↦ ∑ a ∈ s, W a u' t)
      (∑ a ∈ s, deriv (fun u' ↦ W a u' t) u) u :=
    HasDerivAt.fun_sum fun a ha ↦ (hW a ha).hasDerivAt
  rw [arcDerivVec_def, hsum.deriv, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (arcDerivVec_def α (W a) u t).symm

/-- A curve evolution `α` on `[0, l] × [0, w)` in $E_1^n$ is inextensible if
`(∂/∂t) ‖∂α/∂u‖ = 0` for all `u ∈ [0, l]` and `t ∈ [0, w)`. -/
def IsInextensibleFlowOn (α : ℝ → ℝ → Fin n → ℝ) (l w : ℝ) : Prop :=
  ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, deriv (fun t' ↦ flowSpeed α u t') t = 0
theorem isInextensibleFlowOn_def (α : ℝ → ℝ → Fin n → ℝ) (l w : ℝ) :
    IsInextensibleFlowOn α l w =
      ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, deriv (fun t' ↦ flowSpeed α u t') t = 0 := rfl
@[simp, grind =] theorem isInextensibleFlowOn_iff {α : ℝ → ℝ → Fin n → ℝ} {l w : ℝ} :
    IsInextensibleFlowOn α l w ↔
      ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, deriv (fun t' ↦ flowSpeed α u t') t = 0 := Iff.rfl

/-- Time-evolution connection matrix entry `Ψ_{ab}(u, t) = ⟨(∂V_b/∂t)(u, t), V_a(u, t)⟩` of a
moving frame `V : ℝ → ℝ → Fin n → Fin n → ℝ` in $E_1^n$. -/
noncomputable def frenetPsi (V : ℝ → ℝ → Fin n → Fin n → ℝ) (u t : ℝ) (a b : Fin n) : ℝ :=
  minkowski1Inner (deriv (fun t' ↦ V u t' b) t) (V u t a)
@[grind =] theorem frenetPsi_def (V : ℝ → ℝ → Fin n → Fin n → ℝ) (u t : ℝ) (a b : Fin n) :
    frenetPsi V u t a b = minkowski1Inner (deriv (fun t' ↦ V u t' b) t) (V u t a) := rfl

/-- Skew-symmetry identity `frenetPsi V u t a b + frenetPsi V u t b a = 0` obtained by
differentiating `⟨V u t' a, V u t' b⟩ = const` on `Set.Ico 0 w` via `uniqueDiffOn_Ico`. -/
theorem frenetPsi_add_swap_eq_zero {ε : Fin n → ℝ} {V : ℝ → ℝ → Fin n → Fin n → ℝ}
    {u t w : ℝ} {a b : Fin n} (ht : t ∈ Set.Ico 0 w)
    (hframe : ∀ t' ∈ Set.Ico 0 w, IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u t'))
    (ha : DifferentiableAt ℝ (fun t' ↦ V u t' a) t)
    (hb : DifferentiableAt ℝ (fun t' ↦ V u t' b) t) :
    frenetPsi V u t a b + frenetPsi V u t b a = 0 := by
  have hud : UniqueDiffWithinAt ℝ (Set.Ico 0 w) t := uniqueDiffOn_Ico 0 w t ht
  have hprod : HasDerivWithinAt (fun t' ↦ minkowski1Inner (V u t' a) (V u t' b))
      (minkowski1Inner (deriv (fun t' ↦ V u t' a) t) (V u t b) +
        minkowski1Inner (V u t a) (deriv (fun t' ↦ V u t' b) t)) (Set.Ico 0 w) t :=
    (hasDerivAt_minkowski1Inner ha.hasDerivAt hb.hasDerivAt).hasDerivWithinAt
  have hconst : HasDerivWithinAt (fun t' ↦ minkowski1Inner (V u t' a) (V u t' b)) 0
      (Set.Ico 0 w) t :=
    (hasDerivWithinAt_const t (Set.Ico 0 w) (if a = b then ε a else 0)).congr
      (fun t' ht' ↦ (hframe t' ht').signedInner_eq a b) ((hframe t ht).signedInner_eq a b)
  have hsum := hud.eq_deriv (Set.Ico 0 w) hprod hconst
  rw [minkowski1Inner_comm (V u t a) (deriv (fun t' ↦ V u t' b) t)] at hsum
  dsimp only [frenetPsi]; linarith

/-- Antisymmetry `frenetPsi V u t b a = -frenetPsi V u t a b` on `Set.Ico 0 w`. -/
theorem frenetPsi_swap {ε : Fin n → ℝ} {V : ℝ → ℝ → Fin n → Fin n → ℝ}
    {u t w : ℝ} {a b : Fin n} (ht : t ∈ Set.Ico 0 w)
    (hframe : ∀ t' ∈ Set.Ico 0 w, IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u t'))
    (ha : DifferentiableAt ℝ (fun t' ↦ V u t' a) t)
    (hb : DifferentiableAt ℝ (fun t' ↦ V u t' b) t) :
    frenetPsi V u t b a = -frenetPsi V u t a b :=
  eq_neg_of_add_eq_zero_left (frenetPsi_add_swap_eq_zero ht hframe hb ha)

/-- Diagonal vanishing `frenetPsi V u t a a = 0` on `Set.Ico 0 w`. -/
theorem frenetPsi_self_eq_zero {ε : Fin n → ℝ} {V : ℝ → ℝ → Fin n → Fin n → ℝ}
    {u t w : ℝ} {a : Fin n} (ht : t ∈ Set.Ico 0 w)
    (hframe : ∀ t' ∈ Set.Ico 0 w, IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u t'))
    (ha : DifferentiableAt ℝ (fun t' ↦ V u t' a) t) :
    frenetPsi V u t a a = 0 := by
  linarith [frenetPsi_add_swap_eq_zero ht hframe ha ha]

end GeneralAmbientFlow

section SchwarzAndSmoothness

private lemma eventually_partial_deriv_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → ℝ → E} {u t : ℝ}
    (hg : ContDiffAt ℝ ⊤ (Function.uncurry g) (u, t)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (u, t),
      deriv (fun ξ ↦ g ξ p.2) p.1 = fderiv ℝ (Function.uncurry g) p (1, 0) ∧
        deriv (fun τ ↦ g p.1 τ) p.2 = fderiv ℝ (Function.uncurry g) p (0, 1) := by
  obtain ⟨U, hU, hUcd⟩ : ∃ U ∈ 𝓝 (u, t), ContDiffOn ℝ 1 (Function.uncurry g) U :=
    (hg.of_le le_top).contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨O, hOU, hOopen, hutO⟩
  filter_upwards [hOopen.mem_nhds hutO] with ⟨u', t'⟩ hp
  have hdiff : DifferentiableAt ℝ (Function.uncurry g) (u', t') :=
    ((hUcd.mono hOU (u', t') hp).contDiffAt (hOopen.mem_nhds hp)).differentiableAt one_ne_zero
  have hd1 := hdiff.hasFDerivAt.comp_hasDerivAt u'
    ((hasDerivAt_id' u').prodMk (hasDerivAt_const u' t'))
  have hd2 := hdiff.hasFDerivAt.comp_hasDerivAt t'
    ((hasDerivAt_const t' u').prodMk (hasDerivAt_id' t'))
  exact ⟨(hd1 : HasDerivAt (fun ξ ↦ g ξ t') _ u').deriv,
    (hd2 : HasDerivAt (fun τ ↦ g u' τ) _ t').deriv⟩

/-- If `Function.uncurry g` is `ContDiffAt ℝ ⊤` at `(u, t)`, then its `u`-partial derivative
`(u', t') ↦ deriv (fun ξ ↦ g ξ t') u'` is also `ContDiffAt ℝ ⊤` at `(u, t)`. -/
theorem contDiffAt_deriv_u {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} (hg : ContDiffAt ℝ ⊤ (Function.uncurry g) (u, t)) :
    ContDiffAt ℝ ⊤ (Function.uncurry fun u' t' ↦ deriv (fun ξ ↦ g ξ t') u') (u, t) := by
  have hclm : ContDiffAt ℝ ⊤
      (fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ (Function.uncurry g) p)) (u, t) :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (u, t)
      (hg.fderiv_right (m := ⊤) le_top)
  exact hclm.congr_of_eventuallyEq
    ((eventually_partial_deriv_eq_fderiv hg).mono fun _ hp ↦ hp.1)

/-- If `Function.uncurry g` is `ContDiffAt ℝ ⊤` at `(u, t)`, then its `t`-partial derivative
`(u', t') ↦ deriv (fun τ ↦ g u' τ) t'` is also `ContDiffAt ℝ ⊤` at `(u, t)`. -/
theorem contDiffAt_deriv_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} (hg : ContDiffAt ℝ ⊤ (Function.uncurry g) (u, t)) :
    ContDiffAt ℝ ⊤ (Function.uncurry fun u' t' ↦ deriv (fun τ ↦ g u' τ) t') (u, t) := by
  have hclm : ContDiffAt ℝ ⊤
      (fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ)))
        (fderiv ℝ (Function.uncurry g) p)) (u, t) :=
    (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp (u, t)
      (hg.fderiv_right (m := ⊤) le_top)
  exact hclm.congr_of_eventuallyEq
    ((eventually_partial_deriv_eq_fderiv hg).mono fun _ hp ↦ hp.2)

/-- Differentiability of the `u`-slice `u' ↦ g u' t` at `u` from joint smoothness at `(u, t)`. -/
theorem differentiableAt_u_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} (hg : ContDiffAt ℝ ⊤ (Function.uncurry g) (u, t)) :
    DifferentiableAt ℝ (fun u' ↦ g u' t) u := by
  have hslice : ContDiffAt ℝ ⊤ (fun u' : ℝ ↦ (Function.uncurry g) (u', t)) u :=
    hg.comp u (contDiffAt_id.prodMk contDiffAt_const)
  exact hslice.differentiableAt (by simp)

/-- Differentiability of the `t`-slice `t' ↦ g u t'` at `t` from joint smoothness at `(u, t)`. -/
theorem differentiableAt_t_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} (hg : ContDiffAt ℝ ⊤ (Function.uncurry g) (u, t)) :
    DifferentiableAt ℝ (fun t' ↦ g u t') t := by
  have hslice : ContDiffAt ℝ ⊤ (fun t' : ℝ ↦ (Function.uncurry g) (u, t')) t :=
    hg.comp t (contDiffAt_const.prodMk contDiffAt_id)
  exact hslice.differentiableAt (by simp)

private lemma deriv_u_deriv_t_eq_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {u t : ℝ} (hg : ContDiffAt ℝ ⊤ (Function.uncurry g) (u, t)) :
    deriv (fun u' ↦ deriv (fun t' ↦ g u' t') t) u =
      deriv (fun t' ↦ deriv (fun u' ↦ g u' t') u) t := by
  let G := Function.uncurry g
  have hev := eventually_partial_deriv_eq_fderiv hg
  have hdf : DifferentiableAt ℝ (fderiv ℝ G) (u, t) :=
    (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hev_u : (fun u' : ℝ ↦ deriv (fun t' ↦ g u' t') t) =ᶠ[𝓝 u]
      (fun u' : ℝ ↦ (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))) (fderiv ℝ G (u', t))) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually hev).mono fun _ hu' ↦ hu'.2
  have hev_t : (fun t' : ℝ ↦ deriv (fun u' ↦ g u' t') u) =ᶠ[𝓝 t]
      (fun t' : ℝ ↦ (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))) (fderiv ℝ G (u, t'))) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hev).mono fun _ ht' ↦ ht'.1
  have hdu : HasDerivAt (fun u' : ℝ ↦ deriv (fun t' ↦ g u' t') t)
      (fderiv ℝ (fderiv ℝ G) (u, t) (1, 0) (0, 1)) u := by
    have h1 := hdf.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u t))
    exact ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt u
      (h1 : HasDerivAt (fun u' : ℝ ↦ fderiv ℝ G (u', t)) _ u)).congr_of_eventuallyEq hev_u
  have hdt : HasDerivAt (fun t' : ℝ ↦ deriv (fun u' ↦ g u' t') u)
      (fderiv ℝ (fderiv ℝ G) (u, t) (0, 1) (1, 0)) t := by
    have h1 := hdf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t))
    exact ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (h1 : HasDerivAt (fun t' : ℝ ↦ fderiv ℝ G (u, t')) _ t)).congr_of_eventuallyEq hev_t
  rw [hdu.deriv, hdt.deriv]
  exact hg.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- Schwarz mixed-partial commutation `(∂/∂u)(∂g/∂t) = (∂/∂t)(∂g/∂u)` for a smooth scalar field
`g : ℝ → ℝ → ℝ` at `(u, t)`. -/
theorem deriv_u_deriv_t_eq_scalar {g : ℝ → ℝ → ℝ} {u t : ℝ}
    (hg : ContDiffAt ℝ ⊤ (Function.uncurry g) (u, t)) :
    deriv (fun u' ↦ deriv (fun t' ↦ g u' t') t) u =
      deriv (fun t' ↦ deriv (fun u' ↦ g u' t') u) t :=
  deriv_u_deriv_t_eq_normed hg

/-- Schwarz mixed-partial commutation `(∂/∂u)(∂W/∂t) = (∂/∂t)(∂W/∂u)` for a smooth vector field
`W : ℝ → ℝ → Fin n → ℝ` at `(u, t)`. -/
theorem deriv_u_deriv_t_eq_vec {n : ℕ} {W : ℝ → ℝ → Fin n → ℝ} {u t : ℝ}
    (hW : ContDiffAt ℝ ⊤ (Function.uncurry W) (u, t)) :
    deriv (fun u' ↦ deriv (fun t' ↦ W u' t') t) u =
      deriv (fun t' ↦ deriv (fun u' ↦ W u' t') u) t :=
  deriv_u_deriv_t_eq_normed hW

end SchwarzAndSmoothness

section FrenetCurveFlow
variable {m : ℕ}

/-- Curve evolution law `∂α/∂t = ∑ i : Fin (m + 2), f i u t • V u t i` on `[0, l] × [0, w)` in
$E_1^{m+2}$ with scalar speeds `f i`. -/
def IsCurveFlowOn (α : ℝ → ℝ → Fin (m + 2) → ℝ) (V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ)
    (f : Fin (m + 2) → ℝ → ℝ → ℝ) (l w : ℝ) : Prop :=
  ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
    HasDerivAt (fun t' ↦ α u t') (∑ i : Fin (m + 2), f i u t • V u t i) t
theorem isCurveFlowOn_def (α : ℝ → ℝ → Fin (m + 2) → ℝ)
    (V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ) (f : Fin (m + 2) → ℝ → ℝ → ℝ) (l w : ℝ) :
    IsCurveFlowOn α V f l w = ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
      HasDerivAt (fun t' ↦ α u t') (∑ i : Fin (m + 2), f i u t • V u t i) t := rfl
@[simp, grind =] theorem isCurveFlowOn_iff {α : ℝ → ℝ → Fin (m + 2) → ℝ}
    {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w : ℝ} :
    IsCurveFlowOn α V f l w ↔ ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
      HasDerivAt (fun t' ↦ α u t') (∑ i : Fin (m + 2), f i u t • V u t i) t := Iff.rfl

/-- Time-derivative `HasDerivAt` projection of `IsCurveFlowOn` at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem IsCurveFlowOn.hasDerivAt {α : ℝ → ℝ → Fin (m + 2) → ℝ}
    {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w u t : ℝ}
    (hflow : IsCurveFlowOn α V f l w) (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    HasDerivAt (fun t' ↦ α u t') (∑ i : Fin (m + 2), f i u t • V u t i) t := hflow u hu t ht
/-- Time-derivative `deriv` expansion of `IsCurveFlowOn` at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem IsCurveFlowOn.deriv_eq {α : ℝ → ℝ → Fin (m + 2) → ℝ}
    {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w u t : ℝ}
    (hflow : IsCurveFlowOn α V f l w) (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ α u t') t = ∑ i : Fin (m + 2), f i u t • V u t i :=
  (hflow.hasDerivAt hu ht).deriv

/-- Coordinate extraction `f i u t = ε i * ⟨(∂α/∂t)(u, t), V u t i⟩` of the `i`-th scalar speed
against a pseudo-orthonormal frame `V u t` in $E_1^{m+2}$. -/
theorem IsCurveFlowOn.scalarSpeed_eq {ε : Fin (m + 2) → ℝ} {α : ℝ → ℝ → Fin (m + 2) → ℝ}
    {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w u t : ℝ}
    (hflow : IsCurveFlowOn α V f l w) (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    (hframe : IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u t)) (i : Fin (m + 2)) :
    f i u t = ε i * minkowski1Inner (deriv (fun t' ↦ α u t') t) (V u t i) := by
  rw [hflow.deriv_eq hu ht, minkowski1Inner_sum_left, Finset.sum_eq_single i]
  · rw [minkowski1Inner_smul_left, minkowski1Inner_def, hframe.signedInner_self i]
    linear_combination -f i u t * hframe.isCausalSignVec.mul_self i
  · intro j _ hji
    rw [minkowski1Inner_smul_left, minkowski1Inner_def, hframe.signedInner_of_ne hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Smooth moving-Frenet curve flow on `[0, l] × [0, w)` in $E_1^{m+2}$, combining spatial moving
Frenet equations at each time `t ∈ [0, w)`, the evolution equation `IsCurveFlowOn α V f l w`, and
joint smoothness (`ContDiffAt ℝ ⊤`) of `α`, `V`, `k`, and `f` on `[0, l] × [0, w)`. -/
def IsSmoothFrenetFlowOn (ε : Fin (m + 2) → ℝ) (α : ℝ → ℝ → Fin (m + 2) → ℝ)
    (V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ) (k : Fin (m + 1) → ℝ → ℝ → ℝ)
    (f : Fin (m + 2) → ℝ → ℝ → ℝ) (l w : ℝ) : Prop :=
  (∀ t ∈ Set.Ico 0 w,
      HasFrenetFrameOn ε (fun u ↦ α u t) (fun u ↦ V u t) (fun j u ↦ k j u t) (Set.Icc 0 l)) ∧
    IsCurveFlowOn α V f l w ∧
    ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
      ContDiffAt ℝ ⊤ (Function.uncurry α) (u, t) ∧
        (∀ i : Fin (m + 2), ContDiffAt ℝ ⊤ (Function.uncurry fun u' t' ↦ V u' t' i) (u, t)) ∧
        (∀ j : Fin (m + 1), ContDiffAt ℝ ⊤ (Function.uncurry (k j)) (u, t)) ∧
        (∀ i : Fin (m + 2), ContDiffAt ℝ ⊤ (Function.uncurry (f i)) (u, t))

theorem isSmoothFrenetFlowOn_def (ε : Fin (m + 2) → ℝ) (α : ℝ → ℝ → Fin (m + 2) → ℝ)
    (V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ) (k : Fin (m + 1) → ℝ → ℝ → ℝ)
    (f : Fin (m + 2) → ℝ → ℝ → ℝ) (l w : ℝ) :
    IsSmoothFrenetFlowOn ε α V k f l w =
      ((∀ t ∈ Set.Ico 0 w,
          HasFrenetFrameOn ε (fun u ↦ α u t) (fun u ↦ V u t) (fun j u ↦ k j u t) (Set.Icc 0 l)) ∧
        IsCurveFlowOn α V f l w ∧
        ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
          ContDiffAt ℝ ⊤ (Function.uncurry α) (u, t) ∧
            (∀ i : Fin (m + 2), ContDiffAt ℝ ⊤ (Function.uncurry fun u' t' ↦ V u' t' i) (u, t)) ∧
            (∀ j : Fin (m + 1), ContDiffAt ℝ ⊤ (Function.uncurry (k j)) (u, t)) ∧
            (∀ i : Fin (m + 2), ContDiffAt ℝ ⊤ (Function.uncurry (f i)) (u, t))) := rfl
@[simp, grind =] theorem isSmoothFrenetFlowOn_iff {ε : Fin (m + 2) → ℝ}
    {α : ℝ → ℝ → Fin (m + 2) → ℝ} {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ}
    {k : Fin (m + 1) → ℝ → ℝ → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w : ℝ} :
    IsSmoothFrenetFlowOn ε α V k f l w ↔
      (∀ t ∈ Set.Ico 0 w,
          HasFrenetFrameOn ε (fun u ↦ α u t) (fun u ↦ V u t) (fun j u ↦ k j u t) (Set.Icc 0 l)) ∧
        IsCurveFlowOn α V f l w ∧
        ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
          ContDiffAt ℝ ⊤ (Function.uncurry α) (u, t) ∧
            (∀ i : Fin (m + 2), ContDiffAt ℝ ⊤ (Function.uncurry fun u' t' ↦ V u' t' i) (u, t)) ∧
            (∀ j : Fin (m + 1), ContDiffAt ℝ ⊤ (Function.uncurry (k j)) (u, t)) ∧
            (∀ i : Fin (m + 2), ContDiffAt ℝ ⊤ (Function.uncurry (f i)) (u, t)) := Iff.rfl

namespace IsSmoothFrenetFlowOn
variable {ε : Fin (m + 2) → ℝ} {α : ℝ → ℝ → Fin (m + 2) → ℝ}
  {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {k : Fin (m + 1) → ℝ → ℝ → ℝ}
  {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w u t : ℝ}
  (h : IsSmoothFrenetFlowOn ε α V k f l w)
include h

/-- Spatial `HasFrenetFrameOn` projection at fixed time `t ∈ [0, w)`. -/
theorem hasFrenetFrameOn (ht : t ∈ Set.Ico 0 w) :
    HasFrenetFrameOn ε (fun u' ↦ α u' t) (fun u' ↦ V u' t) (fun j u' ↦ k j u' t) (Set.Icc 0 l) :=
  h.1 t ht
/-- Pointwise `HasFrenetFrameAt` projection at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem hasFrenetFrameAt (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    HasFrenetFrameAt ε (fun u' ↦ α u' t) (fun u' ↦ V u' t) (fun j u' ↦ k j u' t) u :=
  h.1 t ht u hu
/-- Pointwise pseudo-orthonormality of `V u t` at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem isPseudoOrthonormalFrame (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u t) :=
  (h.hasFrenetFrameAt hu ht).isPseudoOrthonormalFrame
/-- Causal-sign property `IsCausalSignVec ε` from any point `(u, t) ∈ [0, l] × [0, w)`. -/
theorem isCausalSignVec (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) : IsCausalSignVec ε :=
  (h.hasFrenetFrameAt hu ht).isCausalSignVec
/-- Strict positivity `0 < flowSpeed α u t` at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem flowSpeed_pos (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) : 0 < flowSpeed α u t :=
  (h.hasFrenetFrameAt hu ht).norm_pos
/-- Nonvanishing `flowSpeed α u t ≠ 0` at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem flowSpeed_ne_zero (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) : flowSpeed α u t ≠ 0 :=
  (h.flowSpeed_pos hu ht).ne'
/-- Spatial curve derivative `HasDerivAt (fun u' ↦ α u' t) (flowSpeed α u t • V u t 0) u`. -/
theorem hasDerivAt_curve_u (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    HasDerivAt (fun u' ↦ α u' t) (flowSpeed α u t • V u t 0) u :=
  (h.hasFrenetFrameAt hu ht).hasDerivAt_curve
/-- Spatial tangent formula `deriv (fun u' ↦ α u' t) u = flowSpeed α u t • V u t 0`. -/
theorem deriv_curve_u (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun u' ↦ α u' t) u = flowSpeed α u t • V u t 0 := (h.hasDerivAt_curve_u hu ht).deriv
/-- Signed squared-speed identity along `IsSmoothFrenetFlowOn`. -/
theorem minkowski1Inner_deriv_u_self (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    minkowski1Inner (deriv (fun u' ↦ α u' t) u) (deriv (fun u' ↦ α u' t) u) =
      ε 0 * flowSpeed α u t ^ 2 :=
  (h.hasFrenetFrameAt hu ht).minkowski1Inner_deriv_self
/-- Underlying `IsCurveFlowOn` projection. -/
theorem isCurveFlowOn : IsCurveFlowOn α V f l w := h.2.1
/-- Time-evolution `HasDerivAt` projection at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem hasDerivAt_curve_t (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    HasDerivAt (fun t' ↦ α u t') (∑ i : Fin (m + 2), f i u t • V u t i) t :=
  h.2.1.hasDerivAt hu ht
/-- Time-evolution `deriv` formula at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem deriv_curve_t (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ α u t') t = ∑ i : Fin (m + 2), f i u t • V u t i :=
  h.2.1.deriv_eq hu ht
/-- Coordinate extraction of `f i u t` along `IsSmoothFrenetFlowOn`. -/
theorem scalarSpeed_eq (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (i : Fin (m + 2)) :
    f i u t = ε i * minkowski1Inner (deriv (fun t' ↦ α u t') t) (V u t i) :=
  h.isCurveFlowOn.scalarSpeed_eq hu ht (h.isPseudoOrthonormalFrame hu ht) i
/-- Joint smoothness `ContDiffAt ℝ ⊤ (Function.uncurry α) (u, t)` of the evolving curve. -/
theorem contDiffAt_curve (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    ContDiffAt ℝ ⊤ (Function.uncurry α) (u, t) := (h.2.2 u hu t ht).1
/-- Joint smoothness of the `i`-th Frenet frame leg at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem contDiffAt_frame (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (i : Fin (m + 2)) :
    ContDiffAt ℝ ⊤ (Function.uncurry fun u' t' ↦ V u' t' i) (u, t) := (h.2.2 u hu t ht).2.1 i
/-- Joint smoothness of the `j`-th curvature function at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem contDiffAt_curv (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (j : Fin (m + 1)) :
    ContDiffAt ℝ ⊤ (Function.uncurry (k j)) (u, t) := (h.2.2 u hu t ht).2.2.1 j
/-- Joint smoothness of the `i`-th scalar speed at `(u, t) ∈ [0, l] × [0, w)`. -/
theorem contDiffAt_speed (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (i : Fin (m + 2)) :
    ContDiffAt ℝ ⊤ (Function.uncurry (f i)) (u, t) := (h.2.2 u hu t ht).2.2.2 i
/-- Differentiability of `u' ↦ α u' t` at `u`. -/
theorem differentiableAt_curve_u (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    DifferentiableAt ℝ (fun u' ↦ α u' t) u :=
  differentiableAt_u_of_contDiffAt (h.contDiffAt_curve hu ht)
/-- Differentiability of `t' ↦ α u t'` at `t`. -/
theorem differentiableAt_curve_t (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    DifferentiableAt ℝ (fun t' ↦ α u t') t :=
  differentiableAt_t_of_contDiffAt (h.contDiffAt_curve hu ht)
/-- Differentiability of `u' ↦ V u' t i` at `u`. -/
theorem differentiableAt_frame_u (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    (i : Fin (m + 2)) : DifferentiableAt ℝ (fun u' ↦ V u' t i) u :=
  differentiableAt_u_of_contDiffAt (h.contDiffAt_frame hu ht i)
/-- Differentiability of `t' ↦ V u t' i` at `t`. -/
theorem differentiableAt_frame_t (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    (i : Fin (m + 2)) : DifferentiableAt ℝ (fun t' ↦ V u t' i) t :=
  differentiableAt_t_of_contDiffAt (h.contDiffAt_frame hu ht i)
/-- Differentiability of `u' ↦ k j u' t` at `u`. -/
theorem differentiableAt_curv_u (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    (j : Fin (m + 1)) : DifferentiableAt ℝ (fun u' ↦ k j u' t) u :=
  differentiableAt_u_of_contDiffAt (h.contDiffAt_curv hu ht j)
/-- Differentiability of `t' ↦ k j u t'` at `t`. -/
theorem differentiableAt_curv_t (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    (j : Fin (m + 1)) : DifferentiableAt ℝ (fun t' ↦ k j u t') t :=
  differentiableAt_t_of_contDiffAt (h.contDiffAt_curv hu ht j)
/-- Differentiability of `u' ↦ f i u' t` at `u`. -/
theorem differentiableAt_speed_u (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    (i : Fin (m + 2)) : DifferentiableAt ℝ (fun u' ↦ f i u' t) u :=
  differentiableAt_u_of_contDiffAt (h.contDiffAt_speed hu ht i)
/-- Differentiability of `t' ↦ f i u t'` at `t`. -/
theorem differentiableAt_speed_t (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    (i : Fin (m + 2)) : DifferentiableAt ℝ (fun t' ↦ f i u t') t :=
  differentiableAt_t_of_contDiffAt (h.contDiffAt_speed hu ht i)
/-- Skew-symmetry `frenetPsi V u t a b + frenetPsi V u t b a = 0` along `IsSmoothFrenetFlowOn`. -/
theorem frenetPsi_add_swap_eq_zero (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    (a b : Fin (m + 2)) : frenetPsi V u t a b + frenetPsi V u t b a = 0 :=
  Papers.arxiv_1302_6082.frenetPsi_add_swap_eq_zero ht
    (fun _ ht' ↦ h.isPseudoOrthonormalFrame hu ht')
    (h.differentiableAt_frame_t hu ht a) (h.differentiableAt_frame_t hu ht b)
/-- Antisymmetry `frenetPsi V u t b a = -frenetPsi V u t a b` along `IsSmoothFrenetFlowOn`. -/
theorem frenetPsi_swap (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (a b : Fin (m + 2)) :
    frenetPsi V u t b a = -frenetPsi V u t a b :=
  Papers.arxiv_1302_6082.frenetPsi_swap ht (fun _ ht' ↦ h.isPseudoOrthonormalFrame hu ht')
    (h.differentiableAt_frame_t hu ht a) (h.differentiableAt_frame_t hu ht b)
/-- Diagonal vanishing `frenetPsi V u t a a = 0` along `IsSmoothFrenetFlowOn`. -/
theorem frenetPsi_self_eq_zero (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    (a : Fin (m + 2)) : frenetPsi V u t a a = 0 :=
  Papers.arxiv_1302_6082.frenetPsi_self_eq_zero ht
    (fun _ ht' ↦ h.isPseudoOrthonormalFrame hu ht')
    (h.differentiableAt_frame_t hu ht a)

end IsSmoothFrenetFlowOn

end FrenetCurveFlow

section FlowWitness

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s]) ![d₀, d₁, d₂] x := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁, h₂]

private lemma contDiff_vec3 {f₀ f₁ f₂ : ℝ × ℝ → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) (h₂ : ContDiff ℝ ⊤ f₂) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ![f₀ p, f₁ p, f₂ p]) := by
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁, h₂]

/-- Non-vacuity witness in three-dimensional Minkowski space $E_1^3$ (`m = 1`): a translating
hyperbolic catenary has nonzero first curvature `k 0 = 1`, nonzero normal speed `f 2 = 1`, and
satisfies both `IsSmoothFrenetFlowOn` and `IsInextensibleFlowOn` on `[0, 1] × [0, 1)`. -/
theorem exists_isSmoothFrenetFlowOn_and_inextensible :
    ∃ (ε : Fin 3 → ℝ) (α : ℝ → ℝ → Fin 3 → ℝ) (V : ℝ → ℝ → Fin 3 → Fin 3 → ℝ)
      (k : Fin 2 → ℝ → ℝ → ℝ) (f : Fin 3 → ℝ → ℝ → ℝ),
      (∀ u t, k 0 u t = 1) ∧ (∀ u t, f 2 u t = 1) ∧
        IsSmoothFrenetFlowOn ε α V k f 1 1 ∧ IsInextensibleFlowOn α 1 1 := by
  let ε : Fin 3 → ℝ := singleTimelikeSign 0
  let α : ℝ → ℝ → Fin 3 → ℝ := fun u t ↦ ![Real.sinh u, Real.cosh u, t]
  let V : ℝ → ℝ → Fin 3 → Fin 3 → ℝ := fun u _ ↦
    ![![Real.cosh u, Real.sinh u, 0], ![Real.sinh u, Real.cosh u, 0], ![0, 0, 1]]
  let k : Fin 2 → ℝ → ℝ → ℝ := fun j _ _ ↦ if j = 0 then 1 else 0
  let f : Fin 3 → ℝ → ℝ → ℝ := fun i _ _ ↦ if i = 2 then 1 else 0
  have hframe : ∀ u t, IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u t) := fun u _ ↦ by
    refine ⟨isCausalSignVec_singleTimelikeSign 0, fun a b ↦ ?_⟩
    have hcs := Real.cosh_sq_sub_sinh_sq u
    fin_cases a <;> fin_cases b <;>
      simp only [V, ε, signedInner_apply, Fin.sum_univ_three, singleTimelikeSign_apply] <;>
      norm_num <;> linarith
  have hunit : ∀ u t, HasUnitFrenetFrameAt ε (fun u' ↦ α u' t) (fun u' ↦ V u' t)
      (fun j u' ↦ k j u' t) u := fun u t ↦ by
    refine ⟨hframe u t,
      hasDerivAt_vec3 (Real.hasDerivAt_sinh u) (Real.hasDerivAt_cosh u) (hasDerivAt_const u t),
      ?_, ?_, ?_⟩
    · simpa [V, k] using
        hasDerivAt_vec3 (Real.hasDerivAt_cosh u) (Real.hasDerivAt_sinh u) (hasDerivAt_const u 0)
    · intro j; fin_cases j
      refine (hasDerivAt_vec3 (Real.hasDerivAt_sinh u) (Real.hasDerivAt_cosh u)
        (hasDerivAt_const u 0)).congr_deriv ?_
      ext i; fin_cases i <;> simp [V, ε, k]
    · simpa [V, ε, k, Fin.last] using hasDerivAt_const u (![0, 0, 1] : Fin 3 → ℝ)
  have hspeed : ∀ u t, flowSpeed α u t = 1 := fun u t ↦ (hunit u t).minkowski1Norm_deriv_eq_one
  refine ⟨ε, α, V, k, f, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t _ u _; exact (hunit u t).hasFrenetFrameAt
  · intro u _ t _
    refine (hasDerivAt_vec3 (hasDerivAt_const t (Real.sinh u))
      (hasDerivAt_const t (Real.cosh u)) (hasDerivAt_id t)).congr_deriv ?_
    ext i; fin_cases i <;> simp [V, f, Fin.sum_univ_three]
  · intro u _ t _
    refine ⟨(contDiff_vec3 (Real.contDiff_sinh.comp contDiff_fst)
        (Real.contDiff_cosh.comp contDiff_fst) contDiff_snd).contDiffAt,
      fun i ↦ ?_, fun _ ↦ contDiffAt_const, fun _ ↦ contDiffAt_const⟩
    fin_cases i
    · exact (contDiff_vec3 (Real.contDiff_cosh.comp contDiff_fst)
        (Real.contDiff_sinh.comp contDiff_fst) contDiff_const).contDiffAt
    · exact (contDiff_vec3 (Real.contDiff_sinh.comp contDiff_fst)
        (Real.contDiff_cosh.comp contDiff_fst) contDiff_const).contDiffAt
    · exact contDiffAt_const
  · intro u _ t _; simp [hspeed]

end FlowWitness

end CurveFlows

end Papers.arxiv_1302_6082
