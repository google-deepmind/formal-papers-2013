module

public import PaperLib.Dynamics.CenterManifoldReduction.JetApproximation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1307_7581.CenterManifold
public import Papers.arxiv_1307_7581.Duffing

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Degree-4 Center Manifold Truncation, Jet Approximation, and Perturbative `O(ε²)` Action Expansion

Formalization of the degree-4 damped Duffing center manifold truncation
(Eqs. `(41)`–`(42)`, Section 4, lines 691–712), Carr's local `C¹` center
manifold jet approximation theorem for the 5D damped Duffing layer system, and the perturbative
`O(ε²)` optimal-path action expansion for general `C³` 1D slow-fast oscillators, specialized to
damped Duffing (Eq. `(43)`, Section 4, lines 747–776) and unsymmetric Duffing (Section 6,
lines 889–917) in Christoffer R. Heckman and Ira B. Schwartz, *Stochastic switching in slow-fast
systems: a large fluctuation approach* (`arXiv:1307.7581v2`).

## Main declarations

### Damped Duffing degree-4 center manifold truncation (Eqs. `(41)`–`(42)`)
- `Papers.arxiv_1307_7581.duffingH4`, `duffingK4`, `duffingH4_zero_eps`, `duffingK4_zero_eps`,
  `duffingH4_duffingK4_zero_eps_slowSystemField`: degree-4 `α`-truncation polynomials and critical
  limit Eqs. `(28)`–`(29)` at `ε = 0`.
- `Papers.arxiv_1307_7581.cmPdeDefectH`, `cmPdeDefectK`, `cmPdeDefectH_duffingH4_isBigO`,
  `cmPdeDefectK_duffingK4_isBigO`: PDE invariance residuals via `deriv` and `O(α ^ 5)` bounds.
- `Papers.arxiv_1307_7581.paperHComp`, `paperKComp`, `duffingH4_sub_paperHComp`,
  `cmPdeDefectH_paperHComp_leading`, `not_isBigO_cmPdeDefectH_paperHComp`,
  `paperKComp_sub_duffingK4`, `cmPdeDefectK_paperKComp_quintic_coeff`,
  `cmPdeDefectK_paperKComp_witness`: printed Eqs. `(41)`–`(42)` and discrepancy analysis.
- `Papers.arxiv_1307_7581.duffingShiftedApprox4`,
  `Papers.arxiv_1307_7581.exists_local_c1_duffing_centerManifold_jet`: existence of an exact
  local `C¹` center manifold `(h, k)` for the 5D damped Duffing layer system solving
  `cmResidualH = 0` and `cmResidualK = 0` on an open neighborhood of `(0, 0, 0)` and agreeing with
  `(duffingH4, duffingK4)` to `O(‖(x, λ₁, ε)‖ ^ 5)` (and `(paperHComp, paperKComp)` to
  `(O(‖z‖ ^ 4), O(‖z‖ ^ 5))`) via Carr's jet approximation theorem.

### General `O(ε²)` action expansion and Duffing specializations (Section 4 & Section 6)
- `Papers.arxiv_1307_7581.expandedHam1D`, `expandedHam1D_eq_slowHam_add`: 1D expanded
  Hamiltonian and factorization around `slowHam`.
- `Papers.arxiv_1307_7581.fluctuationL1Approx2`, `fluctuationYApprox2`, `fluctuationL2Approx2`,
  `fluctuationApprox2_cmSeries_isBigO`, `expandedHam1D_fluctuationApprox2_isBigO`,
  `fluctuationL1Approx2_coeff_unique`, `fluctuationL1Approx2_cmSeries_unique`,
  `fluctuationODE_defect_isBigO`: `O(ε²)` fluctuation branch, `O(ε³)` Hamiltonian and ODE
  consistency, and coefficient uniqueness (vanishing `O(ε)` term).
- `Papers.arxiv_1307_7581.reducedActionApprox2`, `reducedActionApprox2_eq_timeIntegral`,
  `reducedActionApprox2_expansion`, `reducedActionApprox2_sub_isBigO`: reduced Maupertuis action,
  `C¹` time-integral bridge, and general `O(ε²)` expansion for `C³` forces `f` between equilibria.
- `Papers.arxiv_1307_7581.duffing_singularAction_left`, `duffing_singularAction_right`,
  `duffing_action_quad_coeff`, `duffing_action_quad_coeff_right`,
  `duffing_reducedActionApprox2_isBigO`, `duffing_reducedActionApprox2_right_isBigO`:
  `1 / 2 - (1 / 4) * ε ^ 2 + O(ε ^ 3)` expansion for damped Duffing (Eq. `(43)`).
- `Papers.arxiv_1307_7581.unsymDuffing_action_quad_coeff_left`,
  `unsymDuffing_reducedActionApprox2_left_isBigO`, `unsymDuffing_action_quad_coeff_right`,
  `unsymDuffing_reducedActionApprox2_right_isBigO`: `5 / 6 - (13 / 12) * ε ^ 2 + O(ε ^ 3)` (left)
  and `16 / 3 - (64 / 3) * ε ^ 2 + O(ε ^ 3)` (right) expansions for unsymmetric Duffing.

## Source correspondence

- Section 4, Eqs. `(41)`–`(42)` and `(28)`–`(29)`
  (lines 691–712 of `arXiv:1307.7581v2`); Eq. `(43)` (lines 747–776).
- Section 6, Eqs. `(44)`–`(45)` and action expansion (lines 889–917 of `arXiv:1307.7581v2`).

## Formalization notes

- In Section 4, Eqs. `(41)`–`(42)` (`arXiv:1307.7581v2`, lines 696–701),
  expanding Eqs. `(40)` and `(39)` in `(α * x, α * λ₁, α * ε)` to degree `4`
  gives `duffingH4` and `duffingK4`. The printed `paperHComp` omits `-(5 * x + 2 * λ₁) * ε ^ 3`,
  leaving a degree-4 residual `(5 * x + 2 * λ₁) * ε ^ 3 * α ^ 4` (`duffingH4_sub_paperHComp`,
  `cmPdeDefectH_paperHComp_leading`, `not_isBigO_cmPdeDefectH_paperHComp`). In `paperKComp`,
  `6 * x * λ₁ ^ 2 * ε ^ 2` has degree `5` while `-6 * x ^ 2 * λ₁ * ε ^ 2` and `14 * λ₁ * ε ^ 4`
  are omitted, leaving residual `(-6 * x ^ 2 * λ₁ * ε ^ 2 + 14 * λ₁ * ε ^ 4) * α ^ 5`
  (`paperKComp_sub_duffingK4`, `cmPdeDefectK_paperKComp_quintic_coeff`,
  `cmPdeDefectK_paperKComp_witness`).
-/

@[expose] public section

namespace Papers.arxiv_1307_7581

open Asymptotics Filter MeasureTheory Topology

/-! ### Private analytic and asymptotic helpers -/

private lemma isBigO_pow_mul_of_continuousAt {p : ℝ → ℝ} (k : ℕ) (hp : ContinuousAt p 0) :
    (fun t : ℝ ↦ t ^ k * p t) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ k) := by
  refine Asymptotics.isBigO_iff.mpr ⟨‖p 0‖ + 1, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hp.tendsto 1 zero_lt_one] with t ht
  have hd : ‖p t - p 0‖ < 1 := by simpa [Real.dist_eq] using ht
  have htri : ‖p t‖ ≤ ‖p t - p 0‖ + ‖p 0‖ := by simpa using norm_add_le (p t - p 0) (p 0)
  have hle : ‖p t‖ ≤ ‖p 0‖ + 1 := by linarith
  rw [norm_mul, mul_comm (‖p 0‖ + 1) ‖t ^ k‖]
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg (t ^ k))

private lemma tendsto_mul_pow_div_nhdsNE {g p : ℝ → ℝ} (k : ℕ) {L : ℝ}
    (hlim : Tendsto p (𝓝 (0 : ℝ)) (𝓝 L)) (hg : ∀ t : ℝ, g t = t ^ k * p t) :
    Tendsto (fun t : ℝ ↦ g t / t ^ k) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [hg t, mul_div_cancel_left₀ _ (pow_ne_zero k ht)]

private lemma not_isBigO_pow_succ_of_tendsto_div {g : ℝ → ℝ} (k : ℕ) {L : ℝ}
    (hlim : Tendsto (fun t : ℝ ↦ g t / t ^ k) (𝓝[≠] (0 : ℝ)) (𝓝 L)) (hL : L ≠ 0) :
    ¬ (g =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ (k + 1))) := by
  intro hbig
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  have hdiv_big : (fun t : ℝ ↦ g t / t ^ k) =O[𝓝[≠] (0 : ℝ)] (fun t : ℝ ↦ t) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with t ht hne
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero k hne))]
    calc ‖g t‖ ≤ C * ‖t ^ (k + 1)‖ := ht
      _ = C * ‖t‖ * ‖t ^ k‖ := by rw [pow_succ', norm_mul]; ring
  exact hL (tendsto_nhds_unique hlim
    (hdiv_big.trans_tendsto (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)))

private lemma poly_quad_coeff_eq_zero_of_isBigO_cube {a₀ a₁ a₂ : ℝ} {q : ℝ → ℝ}
    (hq_cont : ContinuousAt q 0)
    (hq : (fun eps : ℝ ↦ a₀ + eps * a₁ + eps ^ 2 * a₂ + eps ^ 3 * q eps) =O[𝓝 (0 : ℝ)]
      (fun eps : ℝ ↦ eps ^ 3)) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  have ha0 : a₀ = 0 := by
    have h0 := hq.bound.choose_spec.self_of_nhds
    simp only [zero_mul, zero_pow (by decide : 3 ≠ 0), add_zero, norm_zero, mul_zero,
      norm_le_zero_iff] at h0
    simpa using h0
  subst ha0
  have ha1 : a₁ = 0 := by
    by_contra hne
    let p1 : ℝ → ℝ := fun eps ↦ a₁ + eps * a₂ + eps ^ 2 * q eps
    have hcont : ContinuousAt p1 0 := (continuousAt_const.add
      (continuousAt_id.mul continuousAt_const)).add ((continuousAt_id.pow 2).mul hq_cont)
    have hlim : Tendsto (fun eps : ℝ ↦ (eps * p1 eps) / eps ^ 1) (𝓝[≠] (0 : ℝ)) (𝓝 a₁) :=
      tendsto_mul_pow_div_nhdsNE 1 (by simpa [p1] using hcont.tendsto) fun eps ↦ by ring
    have hcube : (fun eps : ℝ ↦ eps ^ 3) =O[𝓝 (0 : ℝ)] (fun eps : ℝ ↦ eps ^ 2) := by
      simpa [pow_succ] using (isBigO_pow_mul_of_continuousAt 2 continuousAt_id)
    exact not_isBigO_pow_succ_of_tendsto_div 1 hlim hne
      ((hq.congr_left fun eps ↦ by simp only [p1]; ring).trans hcube)
  subst ha1
  refine ⟨rfl, rfl, ?_⟩
  by_contra hne
  let p2 : ℝ → ℝ := fun eps ↦ a₂ + eps * q eps
  have hcont : ContinuousAt p2 0 := continuousAt_const.add (continuousAt_id.mul hq_cont)
  have hlim : Tendsto (fun eps : ℝ ↦ (eps ^ 2 * p2 eps) / eps ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 a₂) :=
    tendsto_mul_pow_div_nhdsNE 2 (by simpa [p2] using hcont.tendsto) fun _ ↦ rfl
  exact not_isBigO_pow_succ_of_tendsto_div 2 hlim hne
    (hq.congr_left fun eps ↦ by simp only [p2]; ring)

private lemma deriv_cubic_poly (a b c d x : ℝ) :
    deriv (fun u : ℝ ↦ a * u ^ 3 + b * u ^ 2 + c * u + d) x =
      3 * a * x ^ 2 + 2 * b * x + c := by
  have hx := hasDerivAt_id x
  have h3 : HasDerivAt (fun u : ℝ ↦ a * u ^ 3) (3 * a * x ^ 2) x :=
    ((hx.pow 3).const_mul a).congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ b * u ^ 2) (2 * b * x) x :=
    ((hx.pow 2).const_mul b).congr_deriv (by norm_num; ring)
  exact (((h3.add h2).add ((hx.const_mul c).congr_deriv (by norm_num))).add_const d).deriv

private lemma contDiff_three_derivs {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      Differentiable ℝ (deriv (deriv f)) ∧ Continuous (deriv (deriv (deriv f))) := by
  have hf'2 : ContDiff ℝ 2 (deriv f) := ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2
  have hf''1 : ContDiff ℝ 1 (deriv (deriv f)) := ((contDiff_succ_iff_deriv (n := 1)).mp hf'2).2.2
  have hf'''0 : ContDiff ℝ 0 (deriv (deriv (deriv f))) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hf''1).2.2
  exact ⟨hf.differentiable (by norm_num), hf'2.differentiable (by norm_num),
    hf''1.differentiable (by norm_num), hf'''0.continuous⟩

private lemma deriv_duffingF_eq : deriv duffingF = duffingF' :=
  funext fun x ↦ (hasDerivAt_duffingF x).deriv

private lemma contDiff_duffingF : ContDiff ℝ 3 duffingF := by
  rw [show duffingF = fun x : ℝ ↦ x - x ^ 3 from funext duffingF_def]
  exact contDiff_id.sub (contDiff_id.pow 3)

private lemma deriv_unsymDuffingF_eq : deriv unsymDuffingF = unsymDuffingF' :=
  funext fun x ↦ (hasDerivAt_unsymDuffingF x).deriv

private lemma contDiff_unsymDuffingF : ContDiff ℝ 3 unsymDuffingF := by
  rw [show unsymDuffingF = fun x : ℝ ↦ x * (1 + x) * (2 - x) from funext unsymDuffingF_def]
  exact (contDiff_id.mul (contDiff_const.add contDiff_id)).mul (contDiff_const.sub contDiff_id)

/-! ### 1. Damped Duffing Degree-4 Center Manifold Polynomials and Printed Formula Analysis -/

section DuffingTruncation

/-- Exact degree-4 `α`-truncation polynomial `h₄(x, λ₁, ε)` for the fast variable `y` in the
damped Duffing layer equations. -/
def duffingH4 (x l1 eps : ℝ) : ℝ :=
  (x - x ^ 3) - (x + l1 - 4 * x ^ 3 - 3 * x ^ 2 * l1) * eps +
    (2 * x + l1) * eps ^ 2 - (5 * x + 2 * l1) * eps ^ 3

lemma duffingH4_def (x l1 eps : ℝ) :
    duffingH4 x l1 eps = (x - x ^ 3) - (x + l1 - 4 * x ^ 3 - 3 * x ^ 2 * l1) * eps +
      (2 * x + l1) * eps ^ 2 - (5 * x + 2 * l1) * eps ^ 3 := rfl

/-- Exact degree-4 `α`-truncation polynomial `k₄(x, λ₁, ε)` for the fast multiplier `λ₂` in the
damped Duffing layer equations. -/
def duffingK4 (x l1 eps : ℝ) : ℝ :=
  l1 + (-l1 + 3 * x ^ 2 * l1) * eps + 2 * l1 * eps ^ 2 - 5 * l1 * eps ^ 3

lemma duffingK4_def (x l1 eps : ℝ) :
    duffingK4 x l1 eps =
      l1 + (-l1 + 3 * x ^ 2 * l1) * eps + 2 * l1 * eps ^ 2 - 5 * l1 * eps ^ 3 := rfl

@[simp, grind =]
lemma duffingH4_zero_eps (x l1 : ℝ) : duffingH4 x l1 0 = duffingF x := by
  rw [duffingH4_def, duffingF_def]; ring

@[simp, grind =]
lemma duffingK4_zero_eps (x l1 : ℝ) : duffingK4 x l1 0 = l1 := by
  rw [duffingK4_def]; ring

/-- At `ε = 0`, `(duffingH4 x l1 0, duffingK4 x l1 0)` recovers the critical slow-system
vector field `slowSystemField duffingF duffingF' x l1` (Eqs. `(28)`–`(29)`). -/
theorem duffingH4_duffingK4_zero_eps_slowSystemField (x l1 : ℝ) :
    (duffingH4 x l1 0 + l1, -(duffingF' x) * duffingK4 x l1 0) =
      slowSystemField duffingF duffingF' x l1 := by
  rw [duffingH4_zero_eps, duffingK4_zero_eps, slowSystemField_def]

/-- Center manifold invariance PDE residual for `y = h(x, λ₁, ε)` specialized to 3-variable
functions via `deriv`: `(∂_x h) ε (h + λ₁) + (∂_{λ₁} h) (-ε f'(x) k) - (f(x) - h)`. -/
noncomputable def cmPdeDefectH (f : ℝ → ℝ) (h k : ℝ → ℝ → ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  deriv (fun u ↦ h u l1 eps) x * (eps * (h x l1 eps + l1)) +
    deriv (fun v ↦ h x v eps) l1 * (-eps * deriv f x * k x l1 eps) - (f x - h x l1 eps)

lemma cmPdeDefectH_def (f : ℝ → ℝ) (h k : ℝ → ℝ → ℝ → ℝ) (x l1 eps : ℝ) :
    cmPdeDefectH f h k x l1 eps =
      deriv (fun u ↦ h u l1 eps) x * (eps * (h x l1 eps + l1)) +
        deriv (fun v ↦ h x v eps) l1 * (-eps * deriv f x * k x l1 eps) - (f x - h x l1 eps) := rfl

/-- Center manifold invariance PDE residual for `λ₂ = k(x, λ₁, ε)` specialized to 3-variable
functions via `deriv`: `(∂_x k) ε (h + λ₁) + (∂_{λ₁} k) (-ε f'(x) k) - (k - λ₁)`. -/
noncomputable def cmPdeDefectK (f : ℝ → ℝ) (h k : ℝ → ℝ → ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  deriv (fun u ↦ k u l1 eps) x * (eps * (h x l1 eps + l1)) +
    deriv (fun v ↦ k x v eps) l1 * (-eps * deriv f x * k x l1 eps) - (k x l1 eps - l1)

lemma cmPdeDefectK_def (f : ℝ → ℝ) (h k : ℝ → ℝ → ℝ → ℝ) (x l1 eps : ℝ) :
    cmPdeDefectK f h k x l1 eps =
      deriv (fun u ↦ k u l1 eps) x * (eps * (h x l1 eps + l1)) +
        deriv (fun v ↦ k x v eps) l1 * (-eps * deriv f x * k x l1 eps) - (k x l1 eps - l1) := rfl

private lemma deriv_duffingH4_x (x l1 eps : ℝ) :
    deriv (fun u ↦ duffingH4 u l1 eps) x =
      (1 - 3 * x ^ 2) - (-12 * x ^ 2 - 6 * x * l1 + 1) * eps + 2 * eps ^ 2 - 5 * eps ^ 3 := by
  rw [show (fun u ↦ duffingH4 u l1 eps) = fun u : ℝ ↦ (-1 + 4 * eps) * u ^ 3 +
      (3 * l1 * eps) * u ^ 2 + (1 - eps + 2 * eps ^ 2 - 5 * eps ^ 3) * u +
      (-l1 * eps + l1 * eps ^ 2 - 2 * l1 * eps ^ 3) from by ext u; rw [duffingH4_def]; ring,
    deriv_cubic_poly]; ring

private lemma deriv_duffingH4_l1 (x l1 eps : ℝ) :
    deriv (fun v ↦ duffingH4 x v eps) l1 = -(1 - 3 * x ^ 2) * eps + eps ^ 2 - 2 * eps ^ 3 := by
  rw [show (fun v ↦ duffingH4 x v eps) = fun v : ℝ ↦ 0 * v ^ 3 + 0 * v ^ 2 +
      (-(1 - 3 * x ^ 2) * eps + eps ^ 2 - 2 * eps ^ 3) * v + (x - x ^ 3 - (x - 4 * x ^ 3) * eps +
        2 * x * eps ^ 2 - 5 * x * eps ^ 3) from by ext v; rw [duffingH4_def]; ring,
    deriv_cubic_poly]; ring

private lemma deriv_duffingK4_x (x l1 eps : ℝ) :
    deriv (fun u ↦ duffingK4 u l1 eps) x = 6 * x * l1 * eps := by
  rw [show (fun u ↦ duffingK4 u l1 eps) = fun u : ℝ ↦ 0 * u ^ 3 + (3 * l1 * eps) * u ^ 2 +
      0 * u + (l1 - l1 * eps + 2 * l1 * eps ^ 2 - 5 * l1 * eps ^ 3) from by
      ext u; rw [duffingK4_def]; ring, deriv_cubic_poly]; ring

private lemma deriv_duffingK4_l1 (x l1 eps : ℝ) :
    deriv (fun v ↦ duffingK4 x v eps) l1 =
      1 + (-1 + 3 * x ^ 2) * eps + 2 * eps ^ 2 - 5 * eps ^ 3 := by
  rw [show (fun v ↦ duffingK4 x v eps) = fun v : ℝ ↦ 0 * v ^ 3 + 0 * v ^ 2 +
      (1 + (-1 + 3 * x ^ 2) * eps + 2 * eps ^ 2 - 5 * eps ^ 3) * v + 0 from by
      ext v; rw [duffingK4_def]; ring, deriv_cubic_poly]; ring

/-- **Exact `O(|α|⁵)` PDE residual for `duffingH4`.** Under the joint scaling
`(α * x, α * λ₁, α * ε)`, `cmPdeDefectH duffingF duffingH4 duffingK4` vanishes through degree 4
in `α`. -/
theorem cmPdeDefectH_duffingH4_isBigO (x l1 eps : ℝ) :
    (fun α : ℝ ↦ cmPdeDefectH duffingF duffingH4 duffingK4 (α * x) (α * l1) (α * eps)) =O[𝓝 0]
      (fun α : ℝ ↦ α ^ 5) := by
  let p : ℝ → ℝ := fun t ↦
    (-5 * l1 * eps ^ 4 - 14 * x * eps ^ 4 + 6 * x * l1 ^ 2 * eps ^ 2 + 18 * x ^ 2 * l1 * eps ^ 2 +
      20 * x ^ 3 * eps ^ 2) +
    t * (14 * x * eps ^ 5 - 6 * x * l1 ^ 2 * eps ^ 3 - 12 * x ^ 2 * l1 * eps ^ 3 -
      24 * x ^ 3 * eps ^ 3 + 3 * x ^ 5 * eps) +
    t ^ 2 * (-20 * x * eps ^ 6 + 6 * x * l1 ^ 2 * eps ^ 4 + 12 * x ^ 2 * l1 * eps ^ 4 +
      52 * x ^ 3 * eps ^ 4 - 6 * x ^ 4 * l1 * eps ^ 2 - 24 * x ^ 5 * eps ^ 2) +
    t ^ 3 * (25 * x * eps ^ 7 - 12 * x * l1 ^ 2 * eps ^ 5 - 21 * x ^ 2 * l1 * eps ^ 5 -
      80 * x ^ 3 * eps ^ 5 + 18 * x ^ 3 * l1 ^ 2 * eps ^ 3 + 33 * x ^ 4 * l1 * eps ^ 3 +
      48 * x ^ 5 * eps ^ 3) +
    t ^ 4 * (-27 * x ^ 2 * l1 * eps ^ 6 + 27 * x ^ 4 * l1 * eps ^ 4) +
    t ^ 5 * (30 * x ^ 2 * l1 * eps ^ 7 - 63 * x ^ 4 * l1 * eps ^ 5 + 27 * x ^ 6 * l1 * eps ^ 3)
  refine (isBigO_pow_mul_of_continuousAt 5 (by fun_prop : ContinuousAt p 0)).congr_left
    fun α ↦ ?_
  rw [cmPdeDefectH_def, deriv_duffingH4_x, deriv_duffingH4_l1, deriv_duffingF_eq, duffingF'_def,
    duffingF_def, duffingH4_def, duffingK4_def]; simp only [p]; ring

/-- **Exact `O(|α|⁵)` PDE residual for `duffingK4`.** Under the joint scaling
`(α * x, α * λ₁, α * ε)`, `cmPdeDefectK duffingF duffingH4 duffingK4` vanishes through degree 4
in `α`. -/
theorem cmPdeDefectK_duffingK4_isBigO (x l1 eps : ℝ) :
    (fun α : ℝ ↦ cmPdeDefectK duffingF duffingH4 duffingK4 (α * x) (α * l1) (α * eps)) =O[𝓝 0]
      (fun α : ℝ ↦ α ^ 5) := by
  let p : ℝ → ℝ := fun t ↦
    (14 * l1 * eps ^ 4 + 6 * x * l1 ^ 2 * eps ^ 2 - 6 * x ^ 2 * l1 * eps ^ 2) +
    t * (-14 * l1 * eps ^ 5 - 6 * x * l1 ^ 2 * eps ^ 3 + 15 * x ^ 2 * l1 * eps ^ 3) +
    t ^ 2 * (20 * l1 * eps ^ 6 + 6 * x * l1 ^ 2 * eps ^ 4 - 42 * x ^ 2 * l1 * eps ^ 4 +
      12 * x ^ 4 * l1 * eps ^ 2) +
    t ^ 3 * (-25 * l1 * eps ^ 7 - 12 * x * l1 ^ 2 * eps ^ 5 + 42 * x ^ 2 * l1 * eps ^ 5 +
      18 * x ^ 3 * l1 ^ 2 * eps ^ 3 - 3 * x ^ 4 * l1 * eps ^ 3) +
    t ^ 4 * (-60 * x ^ 2 * l1 * eps ^ 6 + 36 * x ^ 4 * l1 * eps ^ 4) +
    t ^ 5 * (75 * x ^ 2 * l1 * eps ^ 7 - 90 * x ^ 4 * l1 * eps ^ 5 + 27 * x ^ 6 * l1 * eps ^ 3)
  refine (isBigO_pow_mul_of_continuousAt 5 (by fun_prop : ContinuousAt p 0)).congr_left
    fun α ↦ ?_
  rw [cmPdeDefectK_def, deriv_duffingK4_x, deriv_duffingK4_l1, deriv_duffingF_eq, duffingF'_def,
    duffingH4_def, duffingK4_def]; simp only [p]; ring

/-- Printed expression `h_comp` from Eq. `(41)` (Section 4, `arXiv:1307.7581v2`). -/
def paperHComp (x l1 eps : ℝ) : ℝ :=
  (x - x ^ 3) - (x + l1 - 4 * x ^ 3 - 3 * x ^ 2 * l1) * eps + (2 * x + l1) * eps ^ 2

lemma paperHComp_def (x l1 eps : ℝ) :
    paperHComp x l1 eps =
      (x - x ^ 3) - (x + l1 - 4 * x ^ 3 - 3 * x ^ 2 * l1) * eps + (2 * x + l1) * eps ^ 2 := rfl

/-- Printed expression `k_comp` from Eq. `(42)` (Section 4, `arXiv:1307.7581v2`). -/
def paperKComp (x l1 eps : ℝ) : ℝ :=
  l1 + (-l1 + 3 * x ^ 2 * l1) * eps + (2 * l1 + 6 * x * l1 ^ 2) * eps ^ 2 - 5 * l1 * eps ^ 3

lemma paperKComp_def (x l1 eps : ℝ) :
    paperKComp x l1 eps = l1 + (-l1 + 3 * x ^ 2 * l1) * eps +
      (2 * l1 + 6 * x * l1 ^ 2) * eps ^ 2 - 5 * l1 * eps ^ 3 := rfl

@[simp, grind =]
lemma paperHComp_zero_eps (x l1 : ℝ) : paperHComp x l1 0 = duffingF x := by
  rw [paperHComp_def, duffingF_def]; ring

@[simp, grind =]
lemma paperKComp_zero_eps (x l1 : ℝ) : paperKComp x l1 0 = l1 := by
  rw [paperKComp_def]; ring

/-- Exact difference between `duffingH4` and the printed expression `paperHComp`: `paperHComp`
omits `-(5 * x + 2 * l1) * eps ^ 3`. -/
theorem duffingH4_sub_paperHComp (x l1 eps : ℝ) :
    duffingH4 x l1 eps - paperHComp x l1 eps = -(5 * x + 2 * l1) * eps ^ 3 := by
  rw [duffingH4_def, paperHComp_def]; ring

private lemma deriv_paperHComp_x (x l1 eps : ℝ) :
    deriv (fun u ↦ paperHComp u l1 eps) x =
      (1 - 3 * x ^ 2) - (-12 * x ^ 2 - 6 * x * l1 + 1) * eps + 2 * eps ^ 2 := by
  rw [show (fun u ↦ paperHComp u l1 eps) = fun u : ℝ ↦ (-1 + 4 * eps) * u ^ 3 +
      (3 * l1 * eps) * u ^ 2 + (1 - eps + 2 * eps ^ 2) * u + (-l1 * eps + l1 * eps ^ 2) from by
      ext u; rw [paperHComp_def]; ring, deriv_cubic_poly]; ring

private lemma deriv_paperHComp_l1 (x l1 eps : ℝ) :
    deriv (fun v ↦ paperHComp x v eps) l1 = -(1 - 3 * x ^ 2) * eps + eps ^ 2 := by
  rw [show (fun v ↦ paperHComp x v eps) = fun v : ℝ ↦ 0 * v ^ 3 + 0 * v ^ 2 +
      (-(1 - 3 * x ^ 2) * eps + eps ^ 2) * v + (x - x ^ 3 - (x - 4 * x ^ 3) * eps +
        2 * x * eps ^ 2) from by ext v; rw [paperHComp_def]; ring, deriv_cubic_poly]; ring

private lemma deriv_paperKComp_x (x l1 eps : ℝ) :
    deriv (fun u ↦ paperKComp u l1 eps) x = 6 * x * l1 * eps + 6 * l1 ^ 2 * eps ^ 2 := by
  rw [show (fun u ↦ paperKComp u l1 eps) = fun u : ℝ ↦ 0 * u ^ 3 + (3 * l1 * eps) * u ^ 2 +
      (6 * l1 ^ 2 * eps ^ 2) * u + (l1 - l1 * eps + 2 * l1 * eps ^ 2 - 5 * l1 * eps ^ 3) from by
      ext u; rw [paperKComp_def]; ring, deriv_cubic_poly]; ring

private lemma deriv_paperKComp_l1 (x l1 eps : ℝ) :
    deriv (fun v ↦ paperKComp x v eps) l1 =
      1 + (-1 + 3 * x ^ 2) * eps + 2 * eps ^ 2 + 12 * x * l1 * eps ^ 2 - 5 * eps ^ 3 := by
  rw [show (fun v ↦ paperKComp x v eps) = fun v : ℝ ↦ 0 * v ^ 3 + (6 * x * eps ^ 2) * v ^ 2 +
      (1 + (-1 + 3 * x ^ 2) * eps + 2 * eps ^ 2 - 5 * eps ^ 3) * v + 0 from by
      ext v; rw [paperKComp_def]; ring, deriv_cubic_poly]; ring

/-- **Degree-4 PDE residual of `(paperHComp, paperKComp)`.** Under `(α * x, α * λ₁, α * ε)`,
`cmPdeDefectH duffingF paperHComp paperKComp` has leading order `α ^ 4` with coefficient
`(5 * x + 2 * λ₁) * ε ^ 3`. -/
theorem cmPdeDefectH_paperHComp_leading (x l1 eps : ℝ) :
    Tendsto
      (fun α : ℝ ↦
        cmPdeDefectH duffingF paperHComp paperKComp (α * x) (α * l1) (α * eps) / α ^ 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((5 * x + 2 * l1) * eps ^ 3)) := by
  let p : ℝ → ℝ := fun t ↦
    (2 * l1 * eps ^ 3 + 5 * x * eps ^ 3) +
    t * (-4 * x * eps ^ 4 + 6 * x * l1 ^ 2 * eps ^ 2 + 18 * x ^ 2 * l1 * eps ^ 2 +
      20 * x ^ 3 * eps ^ 2) +
    t ^ 2 * (-5 * l1 * eps ^ 5 + 4 * x * eps ^ 5 - 6 * x * l1 ^ 2 * eps ^ 3 -
      12 * x ^ 2 * l1 * eps ^ 3 - 24 * x ^ 3 * eps ^ 3 + 3 * x ^ 5 * eps) +
    t ^ 3 * (5 * l1 * eps ^ 6 + 12 * x * l1 ^ 2 * eps ^ 4 + 12 * x ^ 2 * l1 * eps ^ 4 +
      32 * x ^ 3 * eps ^ 4 - 6 * x ^ 4 * l1 * eps ^ 2 - 24 * x ^ 5 * eps ^ 2) +
    t ^ 4 * (-6 * x * l1 ^ 2 * eps ^ 5 + 36 * x ^ 2 * l1 * eps ^ 5 + 18 * x ^ 3 * l1 ^ 2 * eps ^ 3 +
      33 * x ^ 4 * l1 * eps ^ 3 + 48 * x ^ 5 * eps ^ 3) +
    t ^ 5 * (-15 * x ^ 2 * l1 * eps ^ 6 - 36 * x ^ 3 * l1 ^ 2 * eps ^ 4 +
      27 * x ^ 4 * l1 * eps ^ 4) +
    t ^ 6 * (18 * x ^ 3 * l1 ^ 2 * eps ^ 5 - 45 * x ^ 4 * l1 * eps ^ 5 +
      27 * x ^ 6 * l1 * eps ^ 3) + t ^ 7 * (54 * x ^ 5 * l1 ^ 2 * eps ^ 4)
  have hcont : Tendsto p (𝓝 (0 : ℝ)) (𝓝 ((5 * x + 2 * l1) * eps ^ 3)) := by
    simpa [show p 0 = (5 * x + 2 * l1) * eps ^ 3 by simp only [p]; ring] using
      (by fun_prop : Continuous p).tendsto 0
  refine tendsto_mul_pow_div_nhdsNE 4 hcont fun t ↦ ?_
  rw [cmPdeDefectH_def, deriv_paperHComp_x, deriv_paperHComp_l1, deriv_duffingF_eq, duffingF'_def,
    duffingF_def, paperHComp_def, paperKComp_def]; simp only [p]; ring

/-- Along the diagonal `(α, 0, α)`, the normalized PDE residual of `paperHComp` tends to `5 ≠ 0`. -/
theorem cmPdeDefectH_paperHComp_tendsto_witness :
    Tendsto (fun α : ℝ ↦ cmPdeDefectH duffingF paperHComp paperKComp α 0 α / α ^ 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 (5 : ℝ)) := by
  simpa using cmPdeDefectH_paperHComp_leading 1 0 1

/-- The printed expression `paperHComp` fails to satisfy `cmPdeDefectH = O(α ^ 5)` along
`(α, 0, α)`. -/
theorem not_isBigO_cmPdeDefectH_paperHComp :
    ¬ ((fun α : ℝ ↦ cmPdeDefectH duffingF paperHComp paperKComp α 0 α) =O[𝓝 (0 : ℝ)]
      (fun α : ℝ ↦ α ^ 5)) :=
  not_isBigO_pow_succ_of_tendsto_div 4 cmPdeDefectH_paperHComp_tendsto_witness (by norm_num)

/-- Exact difference between `paperKComp` and `duffingK4`: `6 * x * l1 ^ 2 * eps ^ 2`. -/
theorem paperKComp_sub_duffingK4 (x l1 eps : ℝ) :
    paperKComp x l1 eps - duffingK4 x l1 eps = 6 * x * l1 ^ 2 * eps ^ 2 := by
  rw [paperKComp_def, duffingK4_def]; ring

/-- Under `(α * x, α * λ₁, α * ε)`, the extra term in `paperKComp` scales as `α ^ 5`. -/
theorem paperKComp_sub_duffingK4_scaling (x l1 eps α : ℝ) :
    paperKComp (α * x) (α * l1) (α * eps) - duffingK4 (α * x) (α * l1) (α * eps) =
      α ^ 5 * (6 * x * l1 ^ 2 * eps ^ 2) := by
  rw [paperKComp_sub_duffingK4]; ring

/-- **Quintic PDE residual of `(paperHComp, paperKComp)`.** Under `(α * x, α * λ₁, α * ε)`,
`cmPdeDefectK duffingF paperHComp paperKComp` has leading order `α ^ 5` with coefficient
`-6 * x ^ 2 * l1 * eps ^ 2 + 14 * l1 * eps ^ 4`. -/
theorem cmPdeDefectK_paperKComp_quintic_coeff (x l1 eps : ℝ) :
    Tendsto
      (fun α : ℝ ↦
        cmPdeDefectK duffingF paperHComp paperKComp (α * x) (α * l1) (α * eps) / α ^ 5)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-6 * x ^ 2 * l1 * eps ^ 2 + 14 * l1 * eps ^ 4)) := by
  let p : ℝ → ℝ := fun t ↦
    (14 * l1 * eps ^ 4 - 6 * x ^ 2 * l1 * eps ^ 2) +
    t * (-14 * l1 * eps ^ 5 + 6 * l1 ^ 3 * eps ^ 3 - 18 * x * l1 ^ 2 * eps ^ 3 +
      15 * x ^ 2 * l1 * eps ^ 3) +
    t ^ 2 * (20 * l1 * eps ^ 6 - 6 * l1 ^ 3 * eps ^ 4 + 18 * x * l1 ^ 2 * eps ^ 4 -
      42 * x ^ 2 * l1 * eps ^ 4 + 12 * x ^ 4 * l1 * eps ^ 2) +
    t ^ 3 * (-25 * l1 * eps ^ 7 + 6 * l1 ^ 3 * eps ^ 5 - 24 * x * l1 ^ 2 * eps ^ 5 +
      72 * x ^ 2 * l1 * eps ^ 5 + 66 * x ^ 3 * l1 ^ 2 * eps ^ 3 - 3 * x ^ 4 * l1 * eps ^ 3) +
    t ^ 4 * (90 * x * l1 ^ 2 * eps ^ 6 - 60 * x ^ 2 * l1 * eps ^ 6 +
      18 * x ^ 2 * l1 ^ 3 * eps ^ 4 - 84 * x ^ 3 * l1 ^ 2 * eps ^ 4 + 36 * x ^ 4 * l1 * eps ^ 4) +
    t ^ 5 * (75 * x ^ 2 * l1 * eps ^ 7 - 72 * x ^ 2 * l1 ^ 3 * eps ^ 5 +
      108 * x ^ 3 * l1 ^ 2 * eps ^ 5 - 90 * x ^ 4 * l1 * eps ^ 5 + 27 * x ^ 6 * l1 * eps ^ 3) +
    t ^ 6 * (-270 * x ^ 3 * l1 ^ 2 * eps ^ 6 + 162 * x ^ 5 * l1 ^ 2 * eps ^ 4) +
    t ^ 7 * (216 * x ^ 4 * l1 ^ 3 * eps ^ 5)
  have hcont : Tendsto p (𝓝 (0 : ℝ)) (𝓝 (-6 * x ^ 2 * l1 * eps ^ 2 + 14 * l1 * eps ^ 4)) := by
    simpa [show p 0 = -6 * x ^ 2 * l1 * eps ^ 2 + 14 * l1 * eps ^ 4 by simp only [p]; ring] using
      (by fun_prop : Continuous p).tendsto 0
  refine tendsto_mul_pow_div_nhdsNE 5 hcont fun t ↦ ?_
  rw [cmPdeDefectK_def, deriv_paperKComp_x, deriv_paperKComp_l1, deriv_duffingF_eq, duffingF'_def,
    paperHComp_def, paperKComp_def]; simp only [p]; ring

/-- At `(x, l1, eps) = (1, 1, 1)`, the normalized quintic defect of `(paperHComp, paperKComp)`
converges to `8 ≠ 0` (not `O(α ^ 6)`), and at `(1, 1, 1 / 2)` to `-5 / 8 ≠ 0`. -/
theorem cmPdeDefectK_paperKComp_witness :
    Tendsto (fun α : ℝ ↦ cmPdeDefectK duffingF paperHComp paperKComp α α α / α ^ 5)
      (𝓝[≠] (0 : ℝ)) (𝓝 (8 : ℝ)) ∧
    ¬ ((fun α : ℝ ↦ cmPdeDefectK duffingF paperHComp paperKComp α α α) =O[𝓝 (0 : ℝ)]
      (fun α : ℝ ↦ α ^ 6)) ∧
    Tendsto (fun α : ℝ ↦ cmPdeDefectK duffingF paperHComp paperKComp α α (α / 2) / α ^ 5)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-5 / 8 : ℝ)) := by
  have h1 := cmPdeDefectK_paperKComp_quintic_coeff 1 1 1; norm_num at h1
  have h2 := cmPdeDefectK_paperKComp_quintic_coeff 1 1 (1 / 2)
  rw [show (-6 * (1 : ℝ) ^ 2 * 1 * (1 / 2) ^ 2 + 14 * 1 * (1 / 2) ^ 4 : ℝ) = -5 / 8 by norm_num]
    at h2
  refine ⟨h1, not_isBigO_pow_succ_of_tendsto_div 5 h1 (by norm_num),
    h2.congr fun α ↦ by simp only [mul_one, mul_one_div]⟩

end DuffingTruncation

/-! ### 2. Perturbative `O(ε²)` Action Expansion for General `C³` 1D Systems -/

section ActionPerturbation

/-- Expanded 1D slow-fast Hamiltonian
`H̃(x, y, λ₁, λ₂) = y * λ₁ + (1 / 2) * λ₁ ^ 2 + (f(x) - y) * λ₂` corresponding to the
variational action functional of Eqs. `(11)` and `(43)`. -/
noncomputable def expandedHam1D (f : ℝ → ℝ) (x y l1 l2 : ℝ) : ℝ :=
  y * l1 + (1 / 2) * l1 ^ 2 + (f x - y) * l2

lemma expandedHam1D_def (f : ℝ → ℝ) (x y l1 l2 : ℝ) :
    expandedHam1D f x y l1 l2 = y * l1 + (1 / 2) * l1 ^ 2 + (f x - y) * l2 := rfl

/-- Exact algebraic factorization of `expandedHam1D` around the singular slow Hamiltonian
`slowHam f x l1 = (1 / 2) * l1 ^ 2 + f x * l1`. -/
theorem expandedHam1D_eq_slowHam_add (f : ℝ → ℝ) (x y l1 l2 : ℝ) :
    expandedHam1D f x y l1 l2 =
      (1 / 2) * l1 ^ 2 + f x * l1 + (f x - y) * (l2 - l1) := by
  rw [expandedHam1D_def]; ring

/-- Equivalence of `expandedHam1D` with `slowHam f x l1 + (f x - y) * (l2 - l1)`. -/
theorem expandedHam1D_eq_add_slowHam (f : ℝ → ℝ) (x y l1 l2 : ℝ) :
    expandedHam1D f x y l1 l2 = slowHam f x l1 + (f x - y) * (l2 - l1) := by
  rw [expandedHam1D_eq_slowHam_add, slowHam_def]; ring

/-- Order-`ε²` fluctuation-branch conjugate momentum `λ₁(x, ε) = -2 f(x) - 2 ε² f(x) f'(x)²`
along the zero-Hamiltonian curve. -/
noncomputable def fluctuationL1Approx2 (f : ℝ → ℝ) (x eps : ℝ) : ℝ :=
  -2 * f x - 2 * eps ^ 2 * f x * deriv f x ^ 2

lemma fluctuationL1Approx2_def (f : ℝ → ℝ) (x eps : ℝ) :
    fluctuationL1Approx2 f x eps = -2 * f x - 2 * eps ^ 2 * f x * deriv f x ^ 2 := rfl

/-- Order-`ε²` center-manifold fast coordinate
`y(x, ε) = f(x) + ε f'(x) f(x) + ε² f''(x) f(x)²` along the fluctuation branch. -/
noncomputable def fluctuationYApprox2 (f : ℝ → ℝ) (x eps : ℝ) : ℝ :=
  f x + eps * (deriv f x * f x) + eps ^ 2 * (deriv (deriv f) x * f x ^ 2)

lemma fluctuationYApprox2_def (f : ℝ → ℝ) (x eps : ℝ) :
    fluctuationYApprox2 f x eps =
      f x + eps * (deriv f x * f x) + eps ^ 2 * (deriv (deriv f) x * f x ^ 2) := rfl

/-- Order-`ε²` center-manifold fast multiplier `λ₂(x, ε)` along the fluctuation branch. -/
noncomputable def fluctuationL2Approx2 (f : ℝ → ℝ) (x eps : ℝ) : ℝ :=
  fluctuationL1Approx2 f x eps + eps * (2 * deriv f x * f x) +
    eps ^ 2 * (-2 * deriv (deriv f) x * f x ^ 2 - 4 * deriv f x ^ 2 * f x)

lemma fluctuationL2Approx2_def (f : ℝ → ℝ) (x eps : ℝ) :
    fluctuationL2Approx2 f x eps =
      fluctuationL1Approx2 f x eps + eps * (2 * deriv f x * f x) +
        eps ^ 2 * (-2 * deriv (deriv f) x * f x ^ 2 - 4 * deriv f x ^ 2 * f x) := rfl

@[simp, grind =]
lemma fluctuationL1Approx2_zero (f : ℝ → ℝ) (x : ℝ) : fluctuationL1Approx2 f x 0 = -2 * f x := by
  rw [fluctuationL1Approx2_def]; ring

@[simp, grind =]
lemma fluctuationYApprox2_zero (f : ℝ → ℝ) (x : ℝ) : fluctuationYApprox2 f x 0 = f x := by
  rw [fluctuationYApprox2_def]; ring

@[simp, grind =]
lemma fluctuationL2Approx2_zero (f : ℝ → ℝ) (x : ℝ) : fluctuationL2Approx2 f x 0 = -2 * f x := by
  rw [fluctuationL2Approx2_def, fluctuationL1Approx2_zero]; ring

/-- Substituting `λ₁ = fluctuationL1Approx2 f x ε` into the general `O(ε²)` center manifold
expansion agrees with `(fluctuationYApprox2 f x ε, fluctuationL2Approx2 f x ε)` up to `O(ε³)`. -/
theorem fluctuationApprox2_cmSeries_isBigO (f : ℝ → ℝ) (x : ℝ) :
    let hCM : ℝ → ℝ := fun eps ↦
      let l1 := fluctuationL1Approx2 f x eps
      f x + eps * (-deriv f x * (f x + l1)) +
        eps ^ 2 * (deriv (deriv f) x * (f x + l1) ^ 2 + deriv f x ^ 2 * (2 * f x + l1))
    let kCM : ℝ → ℝ := fun eps ↦
      let l1 := fluctuationL1Approx2 f x eps
      l1 + eps * (-deriv f x * l1) +
        eps ^ 2 * (-deriv (deriv f) x * l1 * (f x + l1) + 2 * deriv f x ^ 2 * l1)
    (fun eps : ℝ ↦ hCM eps - fluctuationYApprox2 f x eps) =O[𝓝 (0 : ℝ)] (fun eps ↦ eps ^ 3) ∧
    (fun eps : ℝ ↦ kCM eps - fluctuationL2Approx2 f x eps) =O[𝓝 (0 : ℝ)] (fun eps ↦ eps ^ 3) := by
  dsimp only
  let ph : ℝ → ℝ := fun eps ↦ 2 * f x * deriv f x ^ 3 +
    eps * (4 * deriv (deriv f) x * f x ^ 2 * deriv f x ^ 2 - 2 * f x * deriv f x ^ 4) +
    eps ^ 3 * (4 * deriv (deriv f) x * f x ^ 2 * deriv f x ^ 4)
  let pk : ℝ → ℝ := fun eps ↦ 2 * f x * deriv f x ^ 3 +
    eps * (-6 * deriv (deriv f) x * f x ^ 2 * deriv f x ^ 2 - 4 * f x * deriv f x ^ 4) +
    eps ^ 3 * (-4 * deriv (deriv f) x * f x ^ 2 * deriv f x ^ 4)
  refine ⟨(isBigO_pow_mul_of_continuousAt 3 (by fun_prop : ContinuousAt ph 0)).congr_left
      fun eps ↦ by rw [fluctuationL1Approx2_def, fluctuationYApprox2_def]; simp only [ph]; ring,
    (isBigO_pow_mul_of_continuousAt 3 (by fun_prop : ContinuousAt pk 0)).congr_left
      fun eps ↦ by rw [fluctuationL2Approx2_def, fluctuationL1Approx2_def]; simp only [pk]; ring⟩

/-- **Exact `O(ε³)` factorization of `expandedHam1D`** evaluated on the order-`ε²` fluctuation
branch `(fluctuationYApprox2, fluctuationL1Approx2, fluctuationL2Approx2)`. -/
theorem expandedHam1D_fluctuationApprox2_eq_mul_eps_cube (f : ℝ → ℝ) (x eps : ℝ) :
    expandedHam1D f x (fluctuationYApprox2 f x eps) (fluctuationL1Approx2 f x eps)
        (fluctuationL2Approx2 f x eps) =
      eps ^ 3 * (4 * f x ^ 2 * deriv f x ^ 3 +
        eps * (2 * f x ^ 2 * deriv f x ^ 4 + 2 * deriv (deriv f) x ^ 2 * f x ^ 4 +
          4 * deriv (deriv f) x * f x ^ 3 * deriv f x ^ 2)) := by
  rw [expandedHam1D_def, fluctuationYApprox2_def, fluctuationL2Approx2_def,
    fluctuationL1Approx2_def]; ring

/-- Along the `O(ε²)` fluctuation curve, `expandedHam1D` vanishes to order `O(ε³)`. -/
theorem expandedHam1D_fluctuationApprox2_isBigO (f : ℝ → ℝ) (x : ℝ) :
    (fun eps : ℝ ↦ expandedHam1D f x (fluctuationYApprox2 f x eps)
      (fluctuationL1Approx2 f x eps) (fluctuationL2Approx2 f x eps)) =O[𝓝 (0 : ℝ)]
      (fun eps : ℝ ↦ eps ^ 3) := by
  let p : ℝ → ℝ := fun eps ↦ 4 * f x ^ 2 * deriv f x ^ 3 +
    eps * (2 * f x ^ 2 * deriv f x ^ 4 + 2 * deriv (deriv f) x ^ 2 * f x ^ 4 +
      4 * deriv (deriv f) x * f x ^ 3 * deriv f x ^ 2)
  exact (isBigO_pow_mul_of_continuousAt 3 (by fun_prop : ContinuousAt p 0)).congr_left
    fun eps ↦ (expandedHam1D_fluctuationApprox2_eq_mul_eps_cube f x eps).symm

private lemma solve_fluctuation_quad_coeffs {fx d c₀ c₁ c₂ : ℝ} (hc0 : c₀ ≠ 0) (hfx : fx ≠ 0)
    (ha0 : (1 / 2) * c₀ ^ 2 + fx * c₀ = 0) (ha1 : c₀ = -2 * fx → c₁ * (c₀ + fx) = 0)
    (ha2 : c₀ = -2 * fx → c₁ = 0 → (c₂ + 2 * fx * d ^ 2) * fx = 0) :
    c₀ = -2 * fx ∧ c₁ = 0 ∧ c₂ = -2 * fx * d ^ 2 := by
  have hc0_eq : c₀ = -2 * fx := by
    have h := (mul_eq_zero.mp (show c₀ * (c₀ + 2 * fx) = 0 by linarith)).resolve_left hc0; linarith
  have hc1_eq : c₁ = 0 :=
    (mul_eq_zero.mp (by have h := ha1 hc0_eq; rw [hc0_eq] at h; linarith)).resolve_right hfx
  have hc2_eq : c₂ = -2 * fx * d ^ 2 := by
    have := (mul_eq_zero.mp (ha2 hc0_eq hc1_eq)).resolve_right hfx; linarith
  exact ⟨hc0_eq, hc1_eq, hc2_eq⟩

/-- **Uniqueness of the `O(ε²)` momentum expansion (explaining the absent `O(ε)` term).**
For any force `f` at a non-equilibrium point `f x ≠ 0`, any nontrivial (`c₀ ≠ 0`) quadratic curve
`l1(ε) = c₀ + ε c₁ + ε² c₂` annihilating `expandedHam1D` to `O(ε³)` against
`(fluctuationYApprox2, fluctuationL2Approx2)` necessarily has `c₀ = -2 f(x)`, `c₁ = 0`, and
`c₂ = -2 f(x) f'(x)²`. -/
theorem fluctuationL1Approx2_coeff_unique (f : ℝ → ℝ) {x c₀ c₁ c₂ : ℝ}
    (hc0 : c₀ ≠ 0) (hfx : f x ≠ 0)
    (hH : (fun eps : ℝ ↦ expandedHam1D f x (fluctuationYApprox2 f x eps)
      (c₀ + eps * c₁ + eps ^ 2 * c₂) (fluctuationL2Approx2 f x eps)) =O[𝓝 (0 : ℝ)]
      (fun eps : ℝ ↦ eps ^ 3)) :
    c₀ = -2 * f x ∧ c₁ = 0 ∧ c₂ = -2 * f x * deriv f x ^ 2 := by
  let a₀ : ℝ := (1 / 2) * c₀ ^ 2 + f x * c₀
  let a₁ : ℝ := c₁ * (c₀ + f x) - deriv f x * f x * (-2 * f x - c₀)
  let a₂ : ℝ := c₂ * (c₀ + f x) + (1 / 2) * c₁ ^ 2 -
    deriv f x * f x * (2 * deriv f x * f x - c₁) - deriv (deriv f) x * f x ^ 2 * (-2 * f x - c₀)
  let q : ℝ → ℝ := fun eps ↦
    c₁ * c₂ - deriv f x * f x * (-2 * deriv (deriv f) x * f x ^ 2 - 6 * deriv f x ^ 2 * f x - c₂) -
      deriv (deriv f) x * f x ^ 2 * (2 * deriv f x * f x - c₁) + eps * ((1 / 2) * c₂ ^ 2 -
      deriv (deriv f) x * f x ^ 2 *
        (-2 * deriv (deriv f) x * f x ^ 2 - 6 * deriv f x ^ 2 * f x - c₂))
  have hpoly : (fun eps : ℝ ↦ a₀ + eps * a₁ + eps ^ 2 * a₂ + eps ^ 3 * q eps) =O[𝓝 (0 : ℝ)]
      (fun eps : ℝ ↦ eps ^ 3) := hH.congr_left fun eps ↦ by
    rw [expandedHam1D_def, fluctuationYApprox2_def, fluctuationL2Approx2_def,
      fluctuationL1Approx2_def]; simp only [a₀, a₁, a₂, q]; ring
  obtain ⟨ha0, ha1, ha2⟩ := poly_quad_coeff_eq_zero_of_isBigO_cube (by fun_prop) hpoly
  exact solve_fluctuation_quad_coeffs hc0 hfx ha0
    (fun h ↦ by simp only [a₁, h] at ha1; rw [h]; linarith)
    (fun h0 h1 ↦ by simp only [a₂, h0, h1] at ha2; linarith)

/-- Uniqueness of the `O(ε²)` fluctuation momentum directly inside the `O(ε²)` center manifold
parameterization: if `l1(ε) = c₀ + ε c₁ + ε² c₂` (`c₀ ≠ 0`) substituted into the `O(ε²)` center
manifold series for `(y, λ₂)` solves `expandedHam1D = O(ε³)`, then `(c₀, c₁, c₂)` equals
`(-2 f(x), 0, -2 f(x) f'(x)²)`. -/
theorem fluctuationL1Approx2_cmSeries_unique (f : ℝ → ℝ) {x c₀ c₁ c₂ : ℝ}
    (hc0 : c₀ ≠ 0) (hfx : f x ≠ 0)
    (hH : (fun eps : ℝ ↦
      let l1 := c₀ + eps * c₁ + eps ^ 2 * c₂
      let y := f x + eps * (-deriv f x * (f x + l1)) +
        eps ^ 2 * (deriv (deriv f) x * (f x + l1) ^ 2 + deriv f x ^ 2 * (2 * f x + l1))
      let l2 := l1 + eps * (-deriv f x * l1) +
        eps ^ 2 * (-deriv (deriv f) x * l1 * (f x + l1) + 2 * deriv f x ^ 2 * l1)
      expandedHam1D f x y l1 l2) =O[𝓝 (0 : ℝ)] (fun eps : ℝ ↦ eps ^ 3)) :
    c₀ = -2 * f x ∧ c₁ = 0 ∧ c₂ = -2 * f x * deriv f x ^ 2 := by
  let l1 : ℝ → ℝ := fun eps ↦ c₀ + eps * c₁ + eps ^ 2 * c₂
  let u0 : ℝ := deriv f x * (f x + c₀)
  let u1 : ℝ → ℝ := fun eps ↦ deriv f x * (c₁ + eps * c₂) -
    (deriv (deriv f) x * (f x + l1 eps) ^ 2 + deriv f x ^ 2 * (2 * f x + l1 eps))
  let v0 : ℝ := -deriv f x * c₀
  let v1 : ℝ → ℝ := fun eps ↦ -deriv f x * (c₁ + eps * c₂) +
    (-deriv (deriv f) x * l1 eps * (f x + l1 eps) + 2 * deriv f x ^ 2 * l1 eps)
  let a₀ : ℝ := (1 / 2) * c₀ ^ 2 + f x * c₀
  let a₁ : ℝ := c₁ * (c₀ + f x)
  let a₂ : ℝ := c₂ * (c₀ + f x) + (1 / 2) * c₁ ^ 2 + u0 * v0
  let q : ℝ → ℝ := fun eps ↦
    c₁ * c₂ + eps * ((1 / 2) * c₂ ^ 2) + (u0 * v1 eps + u1 eps * v0 + eps * u1 eps * v1 eps)
  have hpoly : (fun eps : ℝ ↦ a₀ + eps * a₁ + eps ^ 2 * a₂ + eps ^ 3 * q eps) =O[𝓝 (0 : ℝ)]
      (fun eps : ℝ ↦ eps ^ 3) := hH.congr_left fun eps ↦ by
    dsimp only; rw [expandedHam1D_eq_slowHam_add]
    simp only [a₀, a₁, a₂, q, u0, u1, v0, v1, l1]; ring
  obtain ⟨ha0, ha1, ha2⟩ := poly_quad_coeff_eq_zero_of_isBigO_cube (by fun_prop) hpoly
  exact solve_fluctuation_quad_coeffs hc0 hfx ha0 (fun _ ↦ by simpa only [a₁] using ha1)
    (fun h0 h1 ↦ by simp only [a₂, u0, v0, h0, h1] at ha2; linarith)

private lemma hasDerivAt_fluctuationL1Approx2 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x eps : ℝ) :
    HasDerivAt (fun u ↦ fluctuationL1Approx2 f u eps)
      (-2 * deriv f x - 2 * eps ^ 2 *
        (deriv f x ^ 3 + 2 * f x * deriv f x * deriv (deriv f) x)) x := by
  obtain ⟨hf1, hf'1, _, _⟩ := contDiff_three_derivs hf
  rw [show (fun u ↦ fluctuationL1Approx2 f u eps) = fun u ↦ -2 * f u - 2 * eps ^ 2 *
    (f u * deriv f u ^ 2) from funext fun u ↦ by rw [fluctuationL1Approx2_def]; ring]
  exact (((hf1 x).hasDerivAt.const_mul (-2 : ℝ)).sub (((hf1 x).hasDerivAt.mul
    ((hf'1 x).hasDerivAt.pow 2)).const_mul (2 * eps ^ 2))).congr_deriv
    (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

private lemma hasDerivAt_fluctuationYApprox2 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x eps : ℝ) :
    HasDerivAt (fun u ↦ fluctuationYApprox2 f u eps)
      (deriv f x + eps * (deriv (deriv f) x * f x + deriv f x ^ 2) +
        eps ^ 2 * (deriv (deriv (deriv f)) x * f x ^ 2 +
          2 * deriv (deriv f) x * f x * deriv f x)) x := by
  obtain ⟨hf1, hf'1, hf''1, _⟩ := contDiff_three_derivs hf
  rw [show (fun u ↦ fluctuationYApprox2 f u eps) = fun u ↦
    f u + eps * (deriv f u * f u) + eps ^ 2 * (deriv (deriv f) u * f u ^ 2) from
    funext fun u ↦ fluctuationYApprox2_def f u eps]
  exact (((hf1 x).hasDerivAt.add (((hf'1 x).hasDerivAt.mul (hf1 x).hasDerivAt).const_mul eps)).add
    (((hf''1 x).hasDerivAt.mul ((hf1 x).hasDerivAt.pow 2)).const_mul (eps ^ 2))).congr_deriv
    (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

/-- **Exact `O(ε³)` reduced-ODE invariance defect** along the `O(ε²)` fluctuation branch:
`(dλ₁/dx) (y + λ₁) + f'(x) λ₂` vanishes identically through order `ε²`. -/
theorem fluctuationODE_defect_eq_mul_eps_cube (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x eps : ℝ) :
    let f' := deriv f
    let f'' := deriv f'
    let dl1 := f' x ^ 3 + 2 * f x * f' x * f'' x
    deriv (fun u ↦ fluctuationL1Approx2 f u eps) x *
        (fluctuationYApprox2 f x eps + fluctuationL1Approx2 f x eps) +
      f' x * fluctuationL2Approx2 f x eps =
      eps ^ 3 * (-2 * dl1 * (f' x * f x) +
        eps * (-2 * dl1 * (f'' x * f x ^ 2 - 2 * f x * f' x ^ 2))) := by
  dsimp only
  rw [(hasDerivAt_fluctuationL1Approx2 hf x eps).deriv,
    fluctuationYApprox2_def, fluctuationL2Approx2_def, fluctuationL1Approx2_def]; ring

/-- The reduced center-manifold ODE invariance defect along the `O(ε²)` fluctuation curve is
`O(ε³)` for any `C³` force `f`. -/
theorem fluctuationODE_defect_isBigO (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun eps : ℝ ↦
      deriv (fun u ↦ fluctuationL1Approx2 f u eps) x *
          (fluctuationYApprox2 f x eps + fluctuationL1Approx2 f x eps) +
        deriv f x * fluctuationL2Approx2 f x eps) =O[𝓝 (0 : ℝ)]
      (fun eps : ℝ ↦ eps ^ 3) := by
  let dl1 := deriv f x ^ 3 + 2 * f x * deriv f x * deriv (deriv f) x
  let p : ℝ → ℝ := fun eps ↦ -2 * dl1 * (deriv f x * f x) +
    eps * (-2 * dl1 * (deriv (deriv f) x * f x ^ 2 - 2 * f x * deriv f x ^ 2))
  exact (isBigO_pow_mul_of_continuousAt 3 (by fun_prop : ContinuousAt p 0)).congr_left
    fun eps ↦ (fluctuationODE_defect_eq_mul_eps_cube f hf x eps).symm

/-- Order-`ε²` reduced Maupertuis action integral from `x₀` to `x₁` along the fluctuation curve:
`∫_{x₀}^{x₁} (λ₁(x, ε) + ε λ₂(x, ε) dy/dx) dx`. -/
noncomputable def reducedActionApprox2 (f : ℝ → ℝ) (x₀ x₁ eps : ℝ) : ℝ :=
  ∫ x in x₀..x₁, (fluctuationL1Approx2 f x eps +
    eps * fluctuationL2Approx2 f x eps * deriv (fun u ↦ fluctuationYApprox2 f u eps) x)

lemma reducedActionApprox2_def (f : ℝ → ℝ) (x₀ x₁ eps : ℝ) :
    reducedActionApprox2 f x₀ x₁ eps =
      ∫ x in x₀..x₁, (fluctuationL1Approx2 f x eps +
        eps * fluctuationL2Approx2 f x eps * deriv (fun u ↦ fluctuationYApprox2 f u eps) x) := rfl

@[simp, grind =]
lemma reducedActionApprox2_zero (f : ℝ → ℝ) (x₀ x₁ : ℝ) :
    reducedActionApprox2 f x₀ x₁ 0 = ∫ x in x₀..x₁, (-2 * f x) := by
  rw [reducedActionApprox2_def]; simp

/-- **Change-of-variables bridge for `C¹` trajectories.** Along any `C¹` path `x(t)` on
`Set.uIcc a b` with `y(t) = fluctuationYApprox2 f (x t) ε`,
`l₁(t) = fluctuationL1Approx2 f (x t) ε`, `l₂(t) = fluctuationL2Approx2 f (x t) ε`, the time
integral `∫ a..b (l₁(t) x'(t) + ε l₂(t) y'(t)) dt` equals `reducedActionApprox2 f (x a) (x b) ε`. -/
theorem reducedActionApprox2_eq_timeIntegral {f x : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {a b : ℝ} (hx_diff : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ x t)
    (hx_cont : ContinuousOn (deriv x) (Set.uIcc a b)) (eps : ℝ) :
    ∫ t in a..b, (fluctuationL1Approx2 f (x t) eps * deriv x t +
      eps * fluctuationL2Approx2 f (x t) eps *
        deriv (fun s ↦ fluctuationYApprox2 f (x s) eps) t) =
      reducedActionApprox2 f (x a) (x b) eps := by
  obtain ⟨hf1, hf'1, hf''1, hf'''c⟩ := contDiff_three_derivs hf
  have hc0 := hf1.continuous; have hc1 := hf'1.continuous; have hc2 := hf''1.continuous
  let g : ℝ → ℝ := fun u ↦ fluctuationL1Approx2 f u eps +
    eps * fluctuationL2Approx2 f u eps * deriv (fun w ↦ fluctuationYApprox2 f w eps) u
  have hg_cont : Continuous g := by
    rw [show g = fun u ↦ (-2 * f u - 2 * eps ^ 2 * f u * deriv f u ^ 2) +
        eps * ((-2 * f u - 2 * eps ^ 2 * f u * deriv f u ^ 2) + eps * (2 * deriv f u * f u) +
          eps ^ 2 * (-2 * deriv (deriv f) u * f u ^ 2 - 4 * deriv f u ^ 2 * f u)) *
          (deriv f u + eps * (deriv (deriv f) u * f u + deriv f u ^ 2) + eps ^ 2 *
            (deriv (deriv (deriv f)) u * f u ^ 2 + 2 * deriv (deriv f) u * f u * deriv f u))
      from by ext u; simp only [g, fluctuationL1Approx2_def, fluctuationL2Approx2_def]
              rw [(hasDerivAt_fluctuationYApprox2 hf u eps).deriv]]
    fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun t ht ↦ (hx_diff t ht).hasDerivAt) hx_cont hg_cont
  rw [reducedActionApprox2_def, show (∫ u in x a..x b, _) = ∫ u in x a..x b, g u from rfl, ← hsub]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hy0 : HasDerivAt (fun u ↦ fluctuationYApprox2 f u eps)
      (deriv (fun u ↦ fluctuationYApprox2 f u eps) (x t)) (x t) := by
    have h := hasDerivAt_fluctuationYApprox2 hf (x t) eps; rwa [← h.deriv] at h
  have hy_comp : HasDerivAt (fun s ↦ fluctuationYApprox2 f (x s) eps)
      (deriv (fun u ↦ fluctuationYApprox2 f u eps) (x t) * deriv x t) t :=
    hy0.comp t (hx_diff t ht).hasDerivAt
  rw [hy_comp.deriv]; simp only [Function.comp_apply, g]; ring

/-- **Master General `O(ε²)` Action Perturbation Formula.** For any `C³` force `f : ℝ → ℝ` and
any equilibria `x₀, x₁ : ℝ` (`f x₀ = 0`, `f x₁ = 0`), the reduced action
`reducedActionApprox2 f x₀ x₁ ε` expands exactly as
`∫_{x₀}^{x₁} (-2 f(x)) dx + (2 ∫_{x₀}^{x₁} f(x) f'(x)² dx) ε² + ε³ (I₃ + ε I₄ + ε² I₅)`, with
the `O(ε)` term vanishing identically. -/
theorem reducedActionApprox2_expansion (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    {x₀ x₁ : ℝ} (hx₀ : f x₀ = 0) (hx₁ : f x₁ = 0) (eps : ℝ) :
    let f' := deriv f
    let f'' := deriv f'
    let f''' := deriv f''
    let dy2 := fun x ↦ f''' x * f x ^ 2 + 2 * f'' x * f x * f' x
    let dy1 := fun x ↦ f'' x * f x + f' x ^ 2
    let c3 := fun x ↦ (-2 * f x) * dy2 x + (2 * f' x * f x) * dy1 x +
      (-2 * f'' x * f x ^ 2 - 6 * f' x ^ 2 * f x) * f' x
    let c4 := fun x ↦ (2 * f' x * f x) * dy2 x +
      (-2 * f'' x * f x ^ 2 - 6 * f' x ^ 2 * f x) * dy1 x
    let c5 := fun x ↦ (-2 * f'' x * f x ^ 2 - 6 * f' x ^ 2 * f x) * dy2 x
    reducedActionApprox2 f x₀ x₁ eps =
      (∫ x in x₀..x₁, (-2 * f x)) +
      (2 * ∫ x in x₀..x₁, f x * f' x ^ 2) * eps ^ 2 +
      eps ^ 3 * ((∫ x in x₀..x₁, c3 x) + eps * (∫ x in x₀..x₁, c4 x) +
        eps ^ 2 * (∫ x in x₀..x₁, c5 x)) := by
  dsimp only
  obtain ⟨hf1, hf'1, hf''1, hf'''c⟩ := contDiff_three_derivs hf
  have hc0 := hf1.continuous; have hc1 := hf'1.continuous; have hc2 := hf''1.continuous
  let c0 : ℝ → ℝ := fun x ↦ -2 * f x; let c1 : ℝ → ℝ := fun x ↦ -2 * f x * deriv f x
  let c2 : ℝ → ℝ := fun x ↦ -2 * f x * deriv f x ^ 2 - 2 * f x ^ 2 * deriv (deriv f) x
  let dy1 : ℝ → ℝ := fun x ↦ deriv (deriv f) x * f x + deriv f x ^ 2
  let dy2 : ℝ → ℝ := fun x ↦
    deriv (deriv (deriv f)) x * f x ^ 2 + 2 * deriv (deriv f) x * f x * deriv f x
  let c3 : ℝ → ℝ := fun x ↦ (-2 * f x) * dy2 x + (2 * deriv f x * f x) * dy1 x +
    (-2 * deriv (deriv f) x * f x ^ 2 - 6 * deriv f x ^ 2 * f x) * deriv f x
  let c4 : ℝ → ℝ := fun x ↦ (2 * deriv f x * f x) * dy2 x +
    (-2 * deriv (deriv f) x * f x ^ 2 - 6 * deriv f x ^ 2 * f x) * dy1 x
  let c5 : ℝ → ℝ := fun x ↦ (-2 * deriv (deriv f) x * f x ^ 2 - 6 * deriv f x ^ 2 * f x) * dy2 x
  have hi : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume x₀ x₁ :=
    fun hg ↦ hg.intervalIntegrable _ _
  have hi0 := hi (by fun_prop : Continuous c0); have hi1 := hi (by fun_prop : Continuous c1)
  have hi2 := hi (by fun_prop : Continuous c2); have hi3 := hi (by fun_prop : Continuous c3)
  have hi4 := hi (by fun_prop : Continuous c4); have hi5 := hi (by fun_prop : Continuous c5)
  have h01 := hi0.add (hi1.const_mul eps); have h02 := h01.add (hi2.const_mul (eps ^ 2))
  have h03 := h02.add (hi3.const_mul (eps ^ 3)); have h04 := h03.add (hi4.const_mul (eps ^ 4))
  have hcongr : reducedActionApprox2 f x₀ x₁ eps =
      ∫ x in x₀..x₁, (c0 x + eps * c1 x + eps ^ 2 * c2 x +
        eps ^ 3 * c3 x + eps ^ 4 * c4 x + eps ^ 5 * c5 x) := by
    rw [reducedActionApprox2_def]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [fluctuationL1Approx2_def, fluctuationL2Approx2_def, fluctuationL1Approx2_def,
      (hasDerivAt_fluctuationYApprox2 hf x eps).deriv]
    simp only [c0, c1, c2, dy1, dy2, c3, c4, c5]; ring
  have hc1_zero : ∫ x in x₀..x₁, c1 x = 0 := by
    have hd : ∀ x ∈ Set.uIcc x₀ x₁, HasDerivAt (fun u ↦ -(f u ^ 2)) (c1 x) x := fun x _ ↦
      ((hf1 x).hasDerivAt.pow 2).neg.congr_deriv (by simp only [c1]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1, hx₀, hx₁]; ring
  have hc2_eq : ∫ x in x₀..x₁, c2 x = 2 * ∫ x in x₀..x₁, f x * deriv f x ^ 2 := by
    let p2 : ℝ → ℝ := fun x ↦ -4 * f x * deriv f x ^ 2 - 2 * f x ^ 2 * deriv (deriv f) x
    let q2 : ℝ → ℝ := fun x ↦ 2 * f x * deriv f x ^ 2
    have hip2 := hi (by fun_prop : Continuous p2); have hiq2 := hi (by fun_prop : Continuous q2)
    have hp2_zero : ∫ x in x₀..x₁, p2 x = 0 := by
      have hd : ∀ x ∈ Set.uIcc x₀ x₁, HasDerivAt (fun u ↦ -2 * f u ^ 2 * deriv f u) (p2 x) x :=
        fun x _ ↦
          ((((hf1 x).hasDerivAt.pow 2).const_mul (-2 : ℝ)).mul (hf'1 x).hasDerivAt).congr_deriv
            (by simp only [p2, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hip2, hx₀, hx₁]; ring
    rw [show ∫ x in x₀..x₁, c2 x = (∫ x in x₀..x₁, p2 x) + ∫ x in x₀..x₁, q2 x from by
      rw [← intervalIntegral.integral_add hip2 hiq2]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [c2, p2, q2]; ring,
      hp2_zero, zero_add, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp only [q2]; ring
  rw [hcongr, intervalIntegral.integral_add h04 (hi5.const_mul (eps ^ 5)),
    intervalIntegral.integral_add h03 (hi4.const_mul (eps ^ 4)),
    intervalIntegral.integral_add h02 (hi3.const_mul (eps ^ 3)),
    intervalIntegral.integral_add h01 (hi2.const_mul (eps ^ 2)),
    intervalIntegral.integral_add hi0 (hi1.const_mul eps)]
  simp only [intervalIntegral.integral_const_mul, hc1_zero, hc2_eq, c0, dy1, dy2, c3, c4, c5]
  ring

/-- **Master `O(ε³)` Action Error Estimate.** For any `C³` force `f` and any equilibria `x₀, x₁`
(`f x₀ = 0`, `f x₁ = 0`), `reducedActionApprox2 f x₀ x₁ ε` agrees with
`∫_{x₀}^{x₁} (-2 f(x)) dx + (2 ∫_{x₀}^{x₁} f(x) f'(x)² dx) ε²` up to `O(ε³)` as `ε → 0`. -/
theorem reducedActionApprox2_sub_isBigO (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    {x₀ x₁ : ℝ} (hx₀ : f x₀ = 0) (hx₁ : f x₁ = 0) :
    (fun eps : ℝ ↦ reducedActionApprox2 f x₀ x₁ eps -
      ((∫ x in x₀..x₁, (-2 * f x)) +
        (2 * ∫ x in x₀..x₁, f x * deriv f x ^ 2) * eps ^ 2)) =O[𝓝 (0 : ℝ)]
      (fun eps : ℝ ↦ eps ^ 3) := by
  obtain ⟨I3, I4, I5, h⟩ : ∃ I3 I4 I5 : ℝ, ∀ eps : ℝ,
      reducedActionApprox2 f x₀ x₁ eps = (∫ x in x₀..x₁, (-2 * f x)) +
        (2 * ∫ x in x₀..x₁, f x * deriv f x ^ 2) * eps ^ 2 +
        eps ^ 3 * (I3 + eps * I4 + eps ^ 2 * I5) :=
    ⟨_, _, _, fun eps ↦ reducedActionApprox2_expansion f hf hx₀ hx₁ eps⟩
  let p : ℝ → ℝ := fun eps ↦ I3 + eps * I4 + eps ^ 2 * I5
  exact (isBigO_pow_mul_of_continuousAt 3 (by fun_prop : ContinuousAt p 0)).congr_left
    fun eps ↦ by rw [h eps]; simp only [p]; ring

/-! #### Damped Duffing action specialization (Eq. `(43)`, line 771) -/

private lemma duffing_singular_antideriv (x₀ : ℝ) :
    ∫ x in x₀..0, (-2 * duffingF x) = -(x₀ ^ 4 / 2 - x₀ ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ x ^ 4 / 2 - x ^ 2
  have hderiv : ∀ x ∈ Set.uIcc x₀ 0, HasDerivAt F (-2 * duffingF x) x := fun x _ ↦
    ((((hasDerivAt_id x).pow 4).div_const 2).sub ((hasDerivAt_id x).pow 2)).congr_deriv
      (by rw [duffingF_def]; norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_duffingF).intervalIntegrable _ _)]
  simp only [F]; ring

/-- Left-well leading singular action for damped Duffing:
`∫_{-1}^0 (-2 * duffingF x) dx = 1 / 2`. -/
theorem duffing_singularAction_left : ∫ x in (-1 : ℝ)..0, (-2 * duffingF x) = 1 / 2 := by
  rw [duffing_singular_antideriv]; norm_num

/-- Right-well leading singular action for damped Duffing:
`∫_1^0 (-2 * duffingF x) dx = 1 / 2`. -/
theorem duffing_singularAction_right : ∫ x in (1 : ℝ)..0, (-2 * duffingF x) = 1 / 2 := by
  rw [duffing_singular_antideriv]; norm_num

private lemma duffing_quad_antideriv (x₀ : ℝ) :
    2 * ∫ x in x₀..0, duffingF x * duffingF' x ^ 2 =
      -2 * (x₀ ^ 2 / 2 - 7 / 4 * x₀ ^ 4 + 5 / 2 * x₀ ^ 6 - 9 / 8 * x₀ ^ 8) := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - 7 / 4 * x ^ 4 + 5 / 2 * x ^ 6 - 9 / 8 * x ^ 8
  have hderiv : ∀ x ∈ Set.uIcc x₀ 0, HasDerivAt F (duffingF x * duffingF' x ^ 2) x := fun x _ ↦
    ((((hasDerivAt_id x).pow 2).div_const 2).sub (((hasDerivAt_id x).pow 4).const_mul (7 / 4))
      |>.add (((hasDerivAt_id x).pow 6).const_mul (5 / 2)) |>.sub
      (((hasDerivAt_id x).pow 8).const_mul (9 / 8))).congr_deriv
      (by rw [duffingF_def, duffingF'_def]; norm_num; ring)
  have hcont : Continuous (fun x : ℝ ↦ duffingF x * duffingF' x ^ 2) := by
    rw [show (fun x : ℝ ↦ duffingF x * duffingF' x ^ 2) = fun x ↦ (x - x ^ 3) * (1 - 3 * x ^ 2) ^ 2
      from funext fun x ↦ by rw [duffingF_def, duffingF'_def]]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F]; ring

/-- Quadratic `ε²` action coefficient for damped Duffing (left well `-1` to `0`): `-1 / 4`. -/
theorem duffing_action_quad_coeff :
    2 * ∫ x in (-1 : ℝ)..0, duffingF x * duffingF' x ^ 2 = -1 / 4 := by
  rw [duffing_quad_antideriv]; norm_num

/-- Quadratic `ε²` action coefficient for damped Duffing (right well `1` to `0`): `-1 / 4`. -/
theorem duffing_action_quad_coeff_right :
    2 * ∫ x in (1 : ℝ)..0, duffingF x * duffingF' x ^ 2 = -1 / 4 := by
  rw [duffing_quad_antideriv]; norm_num

/-- **Damped Duffing `O(ε²)` action expansion (Eq. `(43)`, line 771, left well).**
`reducedActionApprox2 duffingF (-1) 0 ε = 1 / 2 - (1 / 4) * ε ^ 2 + O(ε ^ 3)`. -/
theorem duffing_reducedActionApprox2_isBigO :
    (fun eps : ℝ ↦ reducedActionApprox2 duffingF (-1) 0 eps - (1 / 2 - (1 / 4) * eps ^ 2)) =O[𝓝 0]
      (fun eps : ℝ ↦ eps ^ 3) := by
  have h := reducedActionApprox2_sub_isBigO duffingF contDiff_duffingF
    duffingF_neg_one duffingF_zero
  rw [deriv_duffingF_eq, duffing_singularAction_left, duffing_action_quad_coeff] at h
  exact h.congr_left fun eps ↦ by ring

/-- **Damped Duffing `O(ε²)` action expansion (Eq. `(43)`, right well `1` to `0`).**
`reducedActionApprox2 duffingF 1 0 ε = 1 / 2 - (1 / 4) * ε ^ 2 + O(ε ^ 3)`. -/
theorem duffing_reducedActionApprox2_right_isBigO :
    (fun eps : ℝ ↦ reducedActionApprox2 duffingF 1 0 eps - (1 / 2 - (1 / 4) * eps ^ 2)) =O[𝓝 0]
      (fun eps : ℝ ↦ eps ^ 3) := by
  have h := reducedActionApprox2_sub_isBigO duffingF contDiff_duffingF duffingF_one duffingF_zero
  rw [deriv_duffingF_eq, duffing_singularAction_right, duffing_action_quad_coeff_right] at h
  exact h.congr_left fun eps ↦ by ring

/-- Time-integral realization of `reducedActionApprox2` along the explicit damped Duffing optimal
path `duffingOptimalX A` (`A < 0`) over any finite interval `[a, b]`. -/
theorem duffingOptimalX_reducedActionApprox2_eq {A : ℝ} (hA : A < 0) (a b eps : ℝ) :
    ∫ t in a..b,
      (fluctuationL1Approx2 duffingF (duffingOptimalX A t) eps * deriv (duffingOptimalX A) t +
        eps * fluctuationL2Approx2 duffingF (duffingOptimalX A t) eps *
          deriv (fun s ↦ fluctuationYApprox2 duffingF (duffingOptimalX A s) eps) t) =
      reducedActionApprox2 duffingF (duffingOptimalX A a) (duffingOptimalX A b) eps := by
  have hx_cont : Continuous (duffingOptimalX A) := continuous_iff_continuousAt.mpr
    fun t ↦ (hasDerivAt_duffingOptimalX_neg_duffingF hA t).continuousAt
  have hx'_cont : ContinuousOn (deriv (duffingOptimalX A)) (Set.uIcc a b) := by
    rw [show deriv (duffingOptimalX A) = fun t ↦ -duffingF (duffingOptimalX A t) from
      funext fun t ↦ (hasDerivAt_duffingOptimalX_neg_duffingF hA t).deriv]
    exact (continuous_duffingF.comp hx_cont).neg.continuousOn
  exact reducedActionApprox2_eq_timeIntegral contDiff_duffingF
    (fun t _ ↦ (hasDerivAt_duffingOptimalX_neg_duffingF hA t).differentiableAt) hx'_cont eps

/-! #### Unsymmetric Duffing action specialization (Section 6, line 906) -/

private lemma unsymDuffing_quad_antideriv (x₀ : ℝ) :
    2 * ∫ x in x₀..0, unsymDuffingF x * unsymDuffingF' x ^ 2 =
      -(8 * x₀ ^ 2 + 40 / 3 * x₀ ^ 3 - 6 * x₀ ^ 4 - 16 * x₀ ^ 5 +
        14 / 3 * x₀ ^ 6 + 6 * x₀ ^ 7 - 9 / 4 * x₀ ^ 8) := by
  let G : ℝ → ℝ := fun x ↦ 8 * x ^ 2 + 40 / 3 * x ^ 3 - 6 * x ^ 4 - 16 * x ^ 5 +
    14 / 3 * x ^ 6 + 6 * x ^ 7 - 9 / 4 * x ^ 8
  have hderiv : ∀ x ∈ Set.uIcc x₀ 0,
      HasDerivAt G (2 * (unsymDuffingF x * unsymDuffingF' x ^ 2)) x := fun x _ ↦ by
    have hx := hasDerivAt_id x
    exact (((((((hx.pow 2).const_mul 8).add ((hx.pow 3).const_mul (40 / 3 : ℝ))).sub
      ((hx.pow 4).const_mul 6)).sub ((hx.pow 5).const_mul 16)).add
      ((hx.pow 6).const_mul (14 / 3 : ℝ))).add ((hx.pow 7).const_mul 6) |>.sub
      ((hx.pow 8).const_mul (9 / 4 : ℝ))).congr_deriv
      (by rw [unsymDuffingF_def, unsymDuffingF'_def]; norm_num; ring)
  have hcont : Continuous (fun x : ℝ ↦ 2 * (unsymDuffingF x * unsymDuffingF' x ^ 2)) := by
    rw [show (fun x : ℝ ↦ 2 * (unsymDuffingF x * unsymDuffingF' x ^ 2)) =
      fun x ↦ 2 * (x * (1 + x) * (2 - x) * (2 + 2 * x - 3 * x ^ 2) ^ 2) from
      funext fun x ↦ by rw [unsymDuffingF_def, unsymDuffingF'_def]]; fun_prop
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hval; rw [hval]; simp only [G]; ring

/-- Quadratic `ε²` action coefficient for the unsymmetric Duffing oscillator (left well `-1` to
`0`): `-13 / 12`. -/
theorem unsymDuffing_action_quad_coeff_left :
    2 * ∫ x in (-1 : ℝ)..0, unsymDuffingF x * unsymDuffingF' x ^ 2 = -13 / 12 := by
  rw [unsymDuffing_quad_antideriv]; norm_num

/-- **Unsymmetric Duffing `O(ε²)` action expansion (Section 6, line 906, left well `-1` to `0`).**
`reducedActionApprox2 unsymDuffingF (-1) 0 ε = 5 / 6 - (13 / 12) * ε ^ 2 + O(ε ^ 3)`. -/
theorem unsymDuffing_reducedActionApprox2_left_isBigO :
    (fun eps : ℝ ↦
      reducedActionApprox2 unsymDuffingF (-1) 0 eps - (5 / 6 - (13 / 12) * eps ^ 2)) =O[𝓝 0]
      (fun eps : ℝ ↦ eps ^ 3) := by
  have h := reducedActionApprox2_sub_isBigO unsymDuffingF contDiff_unsymDuffingF
    unsymDuffingF_neg_one unsymDuffingF_zero
  rw [deriv_unsymDuffingF_eq, unsymDuffing_singularAction_left,
    unsymDuffing_action_quad_coeff_left] at h; exact h.congr_left fun eps ↦ by ring

/-- Quadratic `ε²` action coefficient for the unsymmetric Duffing oscillator (right well `2` to
`0`): `-64 / 3`. -/
theorem unsymDuffing_action_quad_coeff_right :
    2 * ∫ x in (2 : ℝ)..0, unsymDuffingF x * unsymDuffingF' x ^ 2 = -64 / 3 := by
  rw [unsymDuffing_quad_antideriv]; norm_num

/-- **Unsymmetric Duffing `O(ε²)` action expansion (right well `2` to `0`).**
`reducedActionApprox2 unsymDuffingF 2 0 ε = 16 / 3 - (64 / 3) * ε ^ 2 + O(ε ^ 3)`. -/
theorem unsymDuffing_reducedActionApprox2_right_isBigO :
    (fun eps : ℝ ↦
      reducedActionApprox2 unsymDuffingF 2 0 eps - (16 / 3 - (64 / 3) * eps ^ 2)) =O[𝓝 0]
      (fun eps : ℝ ↦ eps ^ 3) := by
  have h := reducedActionApprox2_sub_isBigO unsymDuffingF contDiff_unsymDuffingF
    unsymDuffingF_two unsymDuffingF_zero
  rw [deriv_unsymDuffingF_eq, unsymDuffing_singularAction_right,
    unsymDuffing_action_quad_coeff_right] at h; exact h.congr_left fun eps ↦ by ring

end ActionPerturbation

/-! ### 3. Local `C¹` Duffing Center Manifold Existence and `O(‖z‖⁵)` Jet Approximation -/

section DuffingJetApproximation

/-- Shifted graph map `z = (x, λ₁, ε) ↦ (duffingH4 x λ₁ ε - x, duffingK4 x λ₁ ε - λ₁)` on
`LayerCenterSpace` representing the degree-4 damped Duffing center manifold truncation in
shifted coordinates. -/
noncomputable def duffingShiftedApprox4 (z : LayerCenterSpace) : LayerHyperbolicSpace :=
  cmShiftedGraph 1 duffingH4 duffingK4 z

lemma duffingShiftedApprox4_def (z : LayerCenterSpace) :
    duffingShiftedApprox4 z = cmShiftedGraph 1 duffingH4 duffingK4 z := rfl

@[simp, grind =]
lemma duffingShiftedApprox4_zero : duffingShiftedApprox4 0 = 0 := by
  ext i
  fin_cases i <;> simp [duffingShiftedApprox4_def, cmShiftedGraph_def, duffingH4_def, duffingK4_def]

private lemma contDiff_duffingH4_comp :
    ContDiff ℝ ⊤ (fun w : LayerCenterSpace ↦ duffingH4 (w 0) (w 1) (w 2)) := by
  have hx : ContDiff ℝ ⊤ (fun w : LayerCenterSpace ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hl : ContDiff ℝ ⊤ (fun w : LayerCenterSpace ↦ w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have he : ContDiff ℝ ⊤ (fun w : LayerCenterSpace ↦ w 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  rw [show (fun w : LayerCenterSpace ↦ duffingH4 (w 0) (w 1) (w 2)) = fun w ↦
      (w 0 - w 0 ^ 3) - (w 0 + w 1 - 4 * w 0 ^ 3 - 3 * w 0 ^ 2 * w 1) * w 2 +
        (2 * w 0 + w 1) * w 2 ^ 2 - (5 * w 0 + 2 * w 1) * w 2 ^ 3 from
    funext fun w ↦ duffingH4_def (w 0) (w 1) (w 2)]
  exact (((hx.sub (hx.pow 3)).sub
    ((((hx.add hl).sub (contDiff_const.mul (hx.pow 3))).sub
      ((contDiff_const.mul (hx.pow 2)).mul hl)).mul he)).add
    (((contDiff_const.mul hx).add hl).mul (he.pow 2))).sub
    (((contDiff_const.mul hx).add (contDiff_const.mul hl)).mul (he.pow 3))

private lemma contDiff_duffingK4_comp :
    ContDiff ℝ ⊤ (fun w : LayerCenterSpace ↦ duffingK4 (w 0) (w 1) (w 2)) := by
  have hx : ContDiff ℝ ⊤ (fun w : LayerCenterSpace ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hl : ContDiff ℝ ⊤ (fun w : LayerCenterSpace ↦ w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have he : ContDiff ℝ ⊤ (fun w : LayerCenterSpace ↦ w 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  rw [show (fun w : LayerCenterSpace ↦ duffingK4 (w 0) (w 1) (w 2)) = fun w ↦
      w 1 + (-w 1 + 3 * w 0 ^ 2 * w 1) * w 2 + 2 * w 1 * w 2 ^ 2 - 5 * w 1 * w 2 ^ 3 from
    funext fun w ↦ duffingK4_def (w 0) (w 1) (w 2)]
  exact ((hl.add ((hl.neg.add ((contDiff_const.mul (hx.pow 2)).mul hl)).mul he)).add
    ((contDiff_const.mul hl).mul (he.pow 2))).sub
    ((contDiff_const.mul hl).mul (he.pow 3))

private lemma contDiff_duffingShiftedApprox4 : ContDiff ℝ ⊤ duffingShiftedApprox4 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [duffingShiftedApprox4_def, cmShiftedGraph_apply_0] using
      contDiff_duffingH4_comp.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · simpa [duffingShiftedApprox4_def, cmShiftedGraph_apply_1] using
      contDiff_duffingK4_comp.sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff

private def evalMonomSum (z : LayerCenterSpace) (L : List (ℝ × ℕ × ℕ × ℕ)) : ℝ :=
  (L.map fun t ↦ t.1 * z 0 ^ t.2.1 * z 1 ^ t.2.2.1 * z 2 ^ t.2.2.2).sum

private lemma abs_monomial_le_pow {k : ℕ} {z : LayerCenterSpace} (hz : ‖z‖ ≤ 1)
    (a b c : ℕ) (hk : k ≤ a + b + c) :
    |z 0 ^ a * z 1 ^ b * z 2 ^ c| ≤ ‖z‖ ^ k := by
  have h0 : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
  have h1 : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1
  have h2 : |z 2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2
  have hpow : ‖z‖ ^ (a + b + c) ≤ ‖z‖ ^ k := pow_le_pow_of_le_one (norm_nonneg z) hz hk
  calc |z 0 ^ a * z 1 ^ b * z 2 ^ c|
      = |z 0| ^ a * |z 1| ^ b * |z 2| ^ c := by simp [abs_mul, abs_pow]
    _ ≤ ‖z‖ ^ a * ‖z‖ ^ b * ‖z‖ ^ c := by gcongr
    _ = ‖z‖ ^ (a + b + c) := by ring
    _ ≤ ‖z‖ ^ k := hpow

private lemma abs_evalMonomSum_le {k : ℕ} {z : LayerCenterSpace} (hz : ‖z‖ ≤ 1)
    (L : List (ℝ × ℕ × ℕ × ℕ))
    (hdeg : List.Forall (fun t ↦ k ≤ t.2.1 + t.2.2.1 + t.2.2.2) L) :
    |evalMonomSum z L| ≤ (L.map fun t ↦ |t.1|).sum * ‖z‖ ^ k := by
  induction L with
  | nil => simp [evalMonomSum]
  | cons hd tl ih =>
    rw [List.forall_cons] at hdeg
    obtain ⟨hhd, htl⟩ := hdeg
    have hmon : |hd.1 * z 0 ^ hd.2.1 * z 1 ^ hd.2.2.1 * z 2 ^ hd.2.2.2| ≤
        |hd.1| * ‖z‖ ^ k := by
      rw [show hd.1 * z 0 ^ hd.2.1 * z 1 ^ hd.2.2.1 * z 2 ^ hd.2.2.2 =
          hd.1 * (z 0 ^ hd.2.1 * z 1 ^ hd.2.2.1 * z 2 ^ hd.2.2.2) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_monomial_le_pow hz hd.2.1 hd.2.2.1 hd.2.2.2 hhd)
        (abs_nonneg hd.1)
    have hsum : evalMonomSum z (hd :: tl) =
        hd.1 * z 0 ^ hd.2.1 * z 1 ^ hd.2.2.1 * z 2 ^ hd.2.2.2 + evalMonomSum z tl := rfl
    rw [hsum, List.map_cons, List.sum_cons, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hmon (ih htl))

private def duffingH4DefectTerms : List (ℝ × ℕ × ℕ × ℕ) :=
  [ (-5, 0, 1, 4), (-14, 1, 0, 4), (6, 1, 2, 2), (18, 2, 1, 2), (20, 3, 0, 2),
    (14, 1, 0, 5), (-6, 1, 2, 3), (-12, 2, 1, 3), (-24, 3, 0, 3), (3, 5, 0, 1),
    (-20, 1, 0, 6), (6, 1, 2, 4), (12, 2, 1, 4), (52, 3, 0, 4), (-6, 4, 1, 2),
    (-24, 5, 0, 2), (25, 1, 0, 7), (-12, 1, 2, 5), (-21, 2, 1, 5), (-80, 3, 0, 5),
    (18, 3, 2, 3), (33, 4, 1, 3), (48, 5, 0, 3), (-27, 2, 1, 6), (27, 4, 1, 4),
    (30, 2, 1, 7), (-63, 4, 1, 5), (27, 6, 1, 3) ]

private def duffingK4DefectTerms : List (ℝ × ℕ × ℕ × ℕ) :=
  [ (14, 0, 1, 4), (6, 1, 2, 2), (-6, 2, 1, 2), (-14, 0, 1, 5), (-6, 1, 2, 3),
    (15, 2, 1, 3), (20, 0, 1, 6), (6, 1, 2, 4), (-42, 2, 1, 4), (12, 4, 1, 2),
    (-25, 0, 1, 7), (-12, 1, 2, 5), (42, 2, 1, 5), (18, 3, 2, 3), (-3, 4, 1, 3),
    (-60, 2, 1, 6), (36, 4, 1, 4), (75, 2, 1, 7), (-90, 4, 1, 5), (27, 6, 1, 3) ]

private lemma norm_invarianceDefect_duffingShiftedApprox4_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : LayerCenterSpace, ‖z‖ ≤ 1 →
      ‖Dynamics.invarianceDefect layerCenterCLM layerHyperbolicCLM
          (layerCenterNL duffingF' 1) (layerHyperbolicNL duffingF duffingF' 1)
          duffingShiftedApprox4 (fderiv ℝ duffingShiftedApprox4 z) z‖ ≤
        M * ‖z‖ ^ 5 := by
  let MH : ℝ := (duffingH4DefectTerms.map fun t ↦ |t.1|).sum
  let MK : ℝ := (duffingK4DefectTerms.map fun t ↦ |t.1|).sum
  have hMH0 : 0 ≤ MH := List.sum_nonneg fun y hy ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _
  have hMK0 : 0 ≤ MK := List.sum_nonneg fun y hy ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _
  refine ⟨MH + MK, add_nonneg hMH0 hMK0, fun z hz ↦ ?_⟩
  have hhx : HasDerivAt (fun s ↦ duffingH4 s (z 1) (z 2))
      (deriv (fun u ↦ duffingH4 u (z 1) (z 2)) (z 0)) (z 0) :=
    ((by simp only [duffingH4_def]; fun_prop :
      Differentiable ℝ (fun s ↦ duffingH4 s (z 1) (z 2))) (z 0)).hasDerivAt
  have hhl : HasDerivAt (fun s ↦ duffingH4 (z 0) s (z 2))
      (deriv (fun v ↦ duffingH4 (z 0) v (z 2)) (z 1)) (z 1) :=
    ((by simp only [duffingH4_def]; fun_prop :
      Differentiable ℝ (fun s ↦ duffingH4 (z 0) s (z 2))) (z 1)).hasDerivAt
  have hkx : HasDerivAt (fun s ↦ duffingK4 s (z 1) (z 2))
      (deriv (fun u ↦ duffingK4 u (z 1) (z 2)) (z 0)) (z 0) :=
    ((by simp only [duffingK4_def]; fun_prop :
      Differentiable ℝ (fun s ↦ duffingK4 s (z 1) (z 2))) (z 0)).hasDerivAt
  have hkl : HasDerivAt (fun s ↦ duffingK4 (z 0) s (z 2))
      (deriv (fun v ↦ duffingK4 (z 0) v (z 2)) (z 1)) (z 1) :=
    ((by simp only [duffingK4_def]; fun_prop :
      Differentiable ℝ (fun s ↦ duffingK4 (z 0) s (z 2))) (z 1)).hasDerivAt
  have heq := invarianceDefect_cmShiftedGraph_eq (f := duffingF) (f' := duffingF') (a := 1)
    (h := duffingH4) (h_x := fun x l1 eps ↦ deriv (fun u ↦ duffingH4 u l1 eps) x)
    (h_l1 := fun x l1 eps ↦ deriv (fun v ↦ duffingH4 x v eps) l1)
    (k := duffingK4) (k_x := fun x l1 eps ↦ deriv (fun u ↦ duffingK4 u l1 eps) x)
    (k_l1 := fun x l1 eps ↦ deriv (fun v ↦ duffingK4 x v eps) l1)
    (contDiff_duffingH4_comp.differentiable (by simp) z)
    (contDiff_duffingK4_comp.differentiable (by simp) z) hhx hhl hkx hkl
  change Dynamics.invarianceDefect layerCenterCLM layerHyperbolicCLM
      (layerCenterNL duffingF' 1) (layerHyperbolicNL duffingF duffingF' 1)
      duffingShiftedApprox4 (fderiv ℝ duffingShiftedApprox4 z) z =
    WithLp.toLp 2 ![cmResidualH duffingF duffingF' duffingH4
        (fun x l1 eps ↦ deriv (fun u ↦ duffingH4 u l1 eps) x)
        (fun x l1 eps ↦ deriv (fun v ↦ duffingH4 x v eps) l1) duffingK4 (z 0) (z 1) (z 2),
      cmResidualK duffingF' duffingH4 duffingK4
        (fun x l1 eps ↦ deriv (fun u ↦ duffingK4 u l1 eps) x)
        (fun x l1 eps ↦ deriv (fun v ↦ duffingK4 x v eps) l1) (z 0) (z 1) (z 2)] at heq
  have hresH_eq :
      cmResidualH duffingF duffingF' duffingH4
          (fun x l1 eps ↦ deriv (fun u ↦ duffingH4 u l1 eps) x)
          (fun x l1 eps ↦ deriv (fun v ↦ duffingH4 x v eps) l1) duffingK4 (z 0) (z 1) (z 2) =
        evalMonomSum z duffingH4DefectTerms := by
    rw [cmResidualH_def, deriv_duffingH4_x, deriv_duffingH4_l1, duffingF_def, duffingF'_def,
      duffingH4_def, duffingK4_def]
    simp only [evalMonomSum, duffingH4DefectTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  have hresK_eq :
      cmResidualK duffingF' duffingH4 duffingK4
          (fun x l1 eps ↦ deriv (fun u ↦ duffingK4 u l1 eps) x)
          (fun x l1 eps ↦ deriv (fun v ↦ duffingK4 x v eps) l1) (z 0) (z 1) (z 2) =
        evalMonomSum z duffingK4DefectTerms := by
    rw [cmResidualK_def, deriv_duffingK4_x, deriv_duffingK4_l1, duffingF'_def, duffingH4_def,
      duffingK4_def]
    simp only [evalMonomSum, duffingK4DefectTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  have hdegH : List.Forall (fun t ↦ 5 ≤ t.2.1 + t.2.2.1 + t.2.2.2) duffingH4DefectTerms := by
    dsimp [duffingH4DefectTerms]; repeat' constructor <;> omega
  have hdegK : List.Forall (fun t ↦ 5 ≤ t.2.1 + t.2.2.1 + t.2.2.2) duffingK4DefectTerms := by
    dsimp [duffingK4DefectTerms]; repeat' constructor <;> omega
  have hbH := abs_evalMonomSum_le hz duffingH4DefectTerms hdegH
  have hbK := abs_evalMonomSum_le hz duffingK4DefectTerms hdegK
  rw [heq, hresH_eq, hresK_eq]
  have hnorm_le :
      ‖(WithLp.toLp 2 ![evalMonomSum z duffingH4DefectTerms,
          evalMonomSum z duffingK4DefectTerms] : LayerHyperbolicSpace)‖ ≤
        |evalMonomSum z duffingH4DefectTerms| + |evalMonomSum z duffingK4DefectTerms| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp
    nlinarith [abs_nonneg (evalMonomSum z duffingH4DefectTerms),
      abs_nonneg (evalMonomSum z duffingK4DefectTerms),
      sq_abs (evalMonomSum z duffingH4DefectTerms),
      sq_abs (evalMonomSum z duffingK4DefectTerms)]
  calc ‖(WithLp.toLp 2 ![evalMonomSum z duffingH4DefectTerms,
          evalMonomSum z duffingK4DefectTerms] : LayerHyperbolicSpace)‖
      ≤ |evalMonomSum z duffingH4DefectTerms| + |evalMonomSum z duffingK4DefectTerms| := hnorm_le
    _ ≤ MH * ‖z‖ ^ 5 + MK * ‖z‖ ^ 5 := add_le_add hbH hbK
    _ = (MH + MK) * ‖z‖ ^ 5 := by ring

private lemma deriv_slice_eq_fderiv {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (fun w : LayerCenterSpace ↦ g (w 0) (w 1) (w 2)))
    (z : LayerCenterSpace) :
    HasDerivAt (fun s ↦ g s (z 1) (z 2))
        (deriv (fun s ↦ g s (z 1) (z 2)) (z 0)) (z 0) ∧
      HasDerivAt (fun s ↦ g (z 0) s (z 2))
        (deriv (fun s ↦ g (z 0) s (z 2)) (z 1)) (z 1) := by
  have hx_map : ContDiff ℝ 1 (fun s : ℝ ↦ (WithLp.toLp 2 ![s, z 1, z 2] : LayerCenterSpace)) :=
    (contDiff_euclidean.2 fun i ↦ by fin_cases i <;> [exact contDiff_id; exact contDiff_const;
      exact contDiff_const])
  have hl_map : ContDiff ℝ 1 (fun s : ℝ ↦ (WithLp.toLp 2 ![z 0, s, z 2] : LayerCenterSpace)) :=
    (contDiff_euclidean.2 fun i ↦ by fin_cases i <;> [exact contDiff_const; exact contDiff_id;
      exact contDiff_const])
  have hdx : DifferentiableAt ℝ (fun s ↦ g s (z 1) (z 2)) (z 0) :=
    ((hg.comp hx_map).differentiable one_ne_zero).differentiableAt
  have hdl : DifferentiableAt ℝ (fun s ↦ g (z 0) s (z 2)) (z 1) :=
    ((hg.comp hl_map).differentiable one_ne_zero).differentiableAt
  exact ⟨hdx.hasDerivAt, hdl.hasDerivAt⟩

/-- **Carr's `O(‖z‖⁵)` center manifold jet theorem for the 5D damped Duffing layer system.**
Applying `Dynamics.exists_local_c1_centerManifold_approx` to `duffingShiftedApprox4` yields an exact
globally `C¹` local center manifold `(h, k)` for the damped Duffing layer equations that vanishes at
`(0, 0, 0)`, satisfies both exact invariance PDEs `cmResidualH = 0` and `cmResidualK = 0` on an
open neighborhood `U` of `0 : LayerCenterSpace`, and agrees with `(duffingH4, duffingK4)` to
`O(‖z‖ ^ 5)` — as well as with the printed truncation `(paperHComp, paperKComp)` to orders
`O(‖z‖ ^ 4)` in `h` and `O(‖z‖ ^ 5)` in `k` — near the origin. -/
theorem exists_local_c1_duffing_centerManifold_jet :
    ∃ (h k : ℝ → ℝ → ℝ → ℝ) (U : Set LayerCenterSpace) (r' C : ℝ),
      ContDiff ℝ 1 (fun z : LayerCenterSpace ↦ h (z 0) (z 1) (z 2)) ∧
      ContDiff ℝ 1 (fun z : LayerCenterSpace ↦ k (z 0) (z 1) (z 2)) ∧
      h 0 0 0 = 0 ∧ k 0 0 0 = 0 ∧
      HasFDerivAt (cmShiftedGraph 1 h k)
        (0 : LayerCenterSpace →L[ℝ] LayerHyperbolicSpace) 0 ∧
      IsOpen U ∧ (0 : LayerCenterSpace) ∈ U ∧ 0 < r' ∧ 0 ≤ C ∧
      (∀ z ∈ U,
        cmResidualH duffingF duffingF' h
          (fun x l1 eps ↦ deriv (fun u ↦ h u l1 eps) x)
          (fun x l1 eps ↦ deriv (fun v ↦ h x v eps) l1) k (z 0) (z 1) (z 2) = 0 ∧
        cmResidualK duffingF' h k
          (fun x l1 eps ↦ deriv (fun u ↦ k u l1 eps) x)
          (fun x l1 eps ↦ deriv (fun v ↦ k x v eps) l1) (z 0) (z 1) (z 2) = 0) ∧
      (∀ z : LayerCenterSpace, ‖z‖ ≤ r' →
        |h (z 0) (z 1) (z 2) - duffingH4 (z 0) (z 1) (z 2)| ≤ C * ‖z‖ ^ 5 ∧
        |k (z 0) (z 1) (z 2) - duffingK4 (z 0) (z 1) (z 2)| ≤ C * ‖z‖ ^ 5) ∧
      (∀ z : LayerCenterSpace, ‖z‖ ≤ min r' 1 →
        |h (z 0) (z 1) (z 2) - paperHComp (z 0) (z 1) (z 2)| ≤ (C * r' + 7) * ‖z‖ ^ 4 ∧
        |k (z 0) (z 1) (z 2) - paperKComp (z 0) (z 1) (z 2)| ≤ (C + 6) * ‖z‖ ^ 5) := by
  have hc : ∀ t : ℝ, ‖NormedSpace.exp (t • layerCenterCLM)‖ ≤ (1 : ℝ) * Real.exp (0 * |t|) := by
    intro t
    rw [exp_smul_layerCenterCLM, zero_mul, Real.exp_zero, one_mul, norm_one]
  have hs : ∀ t : ℝ, 0 ≤ t → ∀ w : LayerHyperbolicSpace,
      ‖NormedSpace.exp (t • layerHyperbolicCLM) (layerStableProj w)‖ ≤
        (1 : ℝ) * Real.exp (-1 * t) * ‖w‖ := by
    intro t _ w
    rw [exp_smul_layerHyperbolicCLM_stable, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      one_mul, neg_one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [sq_nonneg]
  have hu : ∀ t : ℝ, t ≤ 0 → ∀ w : LayerHyperbolicSpace,
      ‖NormedSpace.exp (t • layerHyperbolicCLM) (w - layerStableProj w)‖ ≤
        (1 : ℝ) * Real.exp (1 * t) * ‖w‖ := by
    intro t _ w
    rw [exp_smul_layerHyperbolicCLM_unstable, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      one_mul, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [sq_nonneg]
  obtain ⟨hc_c1, hh_c1, hc0, hh0, hc', hh'⟩ := duffing_layer_centerManifold_hypotheses
  obtain ⟨M, hM, hdef⟩ := norm_invarianceDefect_duffingShiftedApprox4_le
  obtain ⟨φ, U, r', C, hφ_c1, hφ0, hφ', hU_open, h0U, hr', hC, hU_pde, hφ_err⟩ :=
    Dynamics.exists_local_c1_centerManifold_approx layerCenterCLM layerHyperbolicCLM
      layerStableProj commute_layerHyperbolicCLM_layerStableProj (Kc := 1) (Kh := 1)
      (γ := 0) (α := 1) one_pos one_pos le_rfl hc hs hu isOpen_univ (Set.mem_univ _)
      (ContDiff.contDiffOn (hc_c1.of_le le_top)) (ContDiff.contDiffOn (hh_c1.of_le le_top))
      hc0 hh0 hc' hh' 5 (by decide) (by norm_num) duffingShiftedApprox4
      isOpen_univ (Set.mem_univ _)
      (ContDiff.contDiffOn (contDiff_duffingShiftedApprox4.of_le le_top))
      duffingShiftedApprox4_zero (r₀ := 1) one_pos hM
      (fun z hz ↦ ⟨Set.mem_univ _, hdef z hz⟩)
  let h : ℝ → ℝ → ℝ → ℝ := fun x l1 eps ↦ x + φ (WithLp.toLp 2 ![x, l1, eps]) 0
  let k : ℝ → ℝ → ℝ → ℝ := fun x l1 eps ↦ l1 + φ (WithLp.toLp 2 ![x, l1, eps]) 1
  have hcomp_eq (z : LayerCenterSpace) : WithLp.toLp 2 ![z 0, z 1, z 2] = z := by
    ext i; fin_cases i <;> rfl
  have hcm_eq : cmShiftedGraph 1 h k = φ := by
    ext z i
    fin_cases i
    · simp [cmShiftedGraph_apply_0, h, hcomp_eq]
    · simp [cmShiftedGraph_apply_1, k, hcomp_eq]
  have hφ0_c1 : ContDiff ℝ 1 (fun z : LayerCenterSpace ↦ φ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hφ_c1
  have hφ1_c1 : ContDiff ℝ 1 (fun z : LayerCenterSpace ↦ φ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hφ_c1
  have hh_comp_c1 : ContDiff ℝ 1 (fun z : LayerCenterSpace ↦ h (z 0) (z 1) (z 2)) := by
    have : (fun z : LayerCenterSpace ↦ h (z 0) (z 1) (z 2)) =
        fun z ↦ z 0 + φ z 0 := funext fun z ↦ by simp [h, hcomp_eq]
    rw [this]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.add hφ0_c1
  have hk_comp_c1 : ContDiff ℝ 1 (fun z : LayerCenterSpace ↦ k (z 0) (z 1) (z 2)) := by
    have : (fun z : LayerCenterSpace ↦ k (z 0) (z 1) (z 2)) =
        fun z ↦ z 1 + φ z 1 := funext fun z ↦ by simp [k, hcomp_eq]
    rw [this]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add hφ1_c1
  have hh_zero : h 0 0 0 = 0 := by
    have h0' : (WithLp.toLp 2 ![(0 : ℝ), 0, 0] : LayerCenterSpace) = 0 := by
      ext i; fin_cases i <;> rfl
    simp [h, h0', hφ0]
  have hk_zero : k 0 0 0 = 0 := by
    have h0' : (WithLp.toLp 2 ![(0 : ℝ), 0, 0] : LayerCenterSpace) = 0 := by
      ext i; fin_cases i <;> rfl
    simp [k, h0', hφ0]
  refine ⟨h, k, U, r', C, hh_comp_c1, hk_comp_c1, hh_zero, hk_zero, hcm_eq ▸ hφ',
    hU_open, h0U, hr', hC, ?_, ?_, ?_⟩
  · intro z hzU
    obtain ⟨hx_h, hl_h⟩ := deriv_slice_eq_fderiv hh_comp_c1 z
    obtain ⟨hx_k, hl_k⟩ := deriv_slice_eq_fderiv hk_comp_c1 z
    have hpde := (hU_pde z hzU).2
    rw [← hcm_eq] at hpde
    exact (invarianceDefect_layer_eq_zero_iff (hh_comp_c1.differentiable one_ne_zero z)
      (hk_comp_c1.differentiable one_ne_zero z) hx_h hl_h hx_k hl_k).1 hpde
  · intro z hz
    have herr := hφ_err z hz
    rw [← hcm_eq, duffingShiftedApprox4_def] at herr
    have h0 : |h (z 0) (z 1) (z 2) - duffingH4 (z 0) (z 1) (z 2)| ≤ C * ‖z‖ ^ 5 := by
      have hcoord : |((cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z) 0)| ≤
          ‖cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
          (cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z) 0
      simpa [cmShiftedGraph_apply_0] using hcoord.trans herr
    have h1 : |k (z 0) (z 1) (z 2) - duffingK4 (z 0) (z 1) (z 2)| ≤ C * ‖z‖ ^ 5 := by
      have hcoord : |((cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z) 1)| ≤
          ‖cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
          (cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z) 1
      simpa [cmShiftedGraph_apply_1] using hcoord.trans herr
    exact ⟨h0, h1⟩
  · intro z hz
    have hzr : ‖z‖ ≤ r' := hz.trans (min_le_left _ _)
    have hz1 : ‖z‖ ≤ 1 := hz.trans (min_le_right _ _)
    have herr := hφ_err z hzr
    rw [← hcm_eq, duffingShiftedApprox4_def] at herr
    have h0_diff : |h (z 0) (z 1) (z 2) - duffingH4 (z 0) (z 1) (z 2)| ≤ C * ‖z‖ ^ 5 := by
      have hcoord : |((cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z) 0)| ≤
          ‖cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
          (cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z) 0
      simpa [cmShiftedGraph_apply_0] using hcoord.trans herr
    have h1_diff : |k (z 0) (z 1) (z 2) - duffingK4 (z 0) (z 1) (z 2)| ≤ C * ‖z‖ ^ 5 := by
      have hcoord : |((cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z) 1)| ≤
          ‖cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
          (cmShiftedGraph 1 h k z - cmShiftedGraph 1 duffingH4 duffingK4 z) 1
      simpa [cmShiftedGraph_apply_1] using hcoord.trans herr
    have hH_rem : |duffingH4 (z 0) (z 1) (z 2) - paperHComp (z 0) (z 1) (z 2)| ≤ 7 * ‖z‖ ^ 4 := by
      rw [duffingH4_sub_paperHComp, show -(5 * z 0 + 2 * z 1) * z 2 ^ 3 =
          (-5 * (z 0 ^ 1 * z 1 ^ 0 * z 2 ^ 3) + -2 * (z 0 ^ 0 * z 1 ^ 1 * z 2 ^ 3)) by ring]
      have ha : |-5 * (z 0 ^ 1 * z 1 ^ 0 * z 2 ^ 3)| ≤ 5 * ‖z‖ ^ 4 := by
        rw [abs_mul, show |(-5 : ℝ)| = 5 by norm_num]
        exact mul_le_mul_of_nonneg_left (abs_monomial_le_pow hz1 1 0 3 (by omega)) (by norm_num)
      have hb : |-2 * (z 0 ^ 0 * z 1 ^ 1 * z 2 ^ 3)| ≤ 2 * ‖z‖ ^ 4 := by
        rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (abs_monomial_le_pow hz1 0 1 3 (by omega)) (by norm_num)
      exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    have hK_rem : |paperKComp (z 0) (z 1) (z 2) - duffingK4 (z 0) (z 1) (z 2)| ≤ 6 * ‖z‖ ^ 5 := by
      rw [paperKComp_sub_duffingK4, show 6 * z 0 * z 1 ^ 2 * z 2 ^ 2 =
          6 * (z 0 ^ 1 * z 1 ^ 2 * z 2 ^ 2) by ring, abs_mul,
        show |(6 : ℝ)| = 6 by norm_num]
      exact mul_le_mul_of_nonneg_left (abs_monomial_le_pow hz1 1 2 2 (by omega)) (by norm_num)
    refine ⟨?_, ?_⟩
    · have htri := abs_add_le
        (h (z 0) (z 1) (z 2) - duffingH4 (z 0) (z 1) (z 2))
        (duffingH4 (z 0) (z 1) (z 2) - paperHComp (z 0) (z 1) (z 2))
      rw [sub_add_sub_cancel] at htri
      have h54 : C * ‖z‖ ^ 5 ≤ C * r' * ‖z‖ ^ 4 := by
        calc C * ‖z‖ ^ 5 = C * ‖z‖ * ‖z‖ ^ 4 := by ring
          _ ≤ C * r' * ‖z‖ ^ 4 := by gcongr
      linarith
    · have htri := abs_sub_le
        (k (z 0) (z 1) (z 2)) (duffingK4 (z 0) (z 1) (z 2)) (paperKComp (z 0) (z 1) (z 2))
      rw [abs_sub_comm (duffingK4 (z 0) (z 1) (z 2)) (paperKComp (z 0) (z 1) (z 2))] at htri
      linarith

end DuffingJetApproximation

end Papers.arxiv_1307_7581
