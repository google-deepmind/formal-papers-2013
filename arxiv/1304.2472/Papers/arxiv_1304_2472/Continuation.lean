module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobushige Kurokawa and Hiroyuki Ochiai,
   "Dualities for absolute zeta functions and multiple gamma functions", arXiv:1304.2472 (v1),
   https://arxiv.org/abs/1304.2472v1. Original paper copyright (c) 2013 Nobushige Kurokawa and
   Hiroyuki Ochiai, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Right-Half-Plane Analytic Continuation and Euler–Logarithmic Gamma Integrals

This module develops the analytic continuation and integral infrastructure underlying the
canonical Riemann–Hurwitz normalization of absolute zeta functions and multiple gamma functions in
Kurokawa and Ochiai (`arXiv:1304.2472v1`):

1. **Rightward domains and meromorphic continuation from right half-planes**:
   `Complex.IsRightwardDomain` characterizes open subsets `U ⊆ ℂ` invariant under non-negative
   real translations `z ↦ z + t` (`t ≥ 0`) that contain an open right half-plane
   `{s : ℂ | M < s.re}`. Puncturing any rightward domain by a finite polar set `P` preserves
   openness (`Complex.IsRightwardDomain.isOpen_diff_finite`), path-connectedness
   (`Complex.IsRightwardDomain.isPathConnected_diff_finite`), and preconnectedness
   (`Complex.IsRightwardDomain.isPreconnected_diff_finite`). From this identity-principle geometry,
   `Complex.HasRhpContinuation` and `Complex.rhpContinuation` assign a canonical analytic
   continuation from `{s : ℂ | M < s.re}` with uniqueness (`Complex.HasRhpContinuation.unique`),
   algebraic closure laws, and local analyticity and derivative transfer.
2. **Complex-rate Euler Gamma integral and logarithmic integral on `(1, ∞)`**:
   holomorphic continuation of Euler's integral `∫_(0, ∞) t^(w - 1) e^(-z t) dt = z^(-w) Γ(w)` to
   all `w, z ∈ ℂ` with `0 < w.re` and `0 < z.re`
   (`Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi_complex`,
   `Complex.integral_cpow_mul_exp_neg_mul_Ioi_complex`), together with the general logarithmic
   change of variables `u = e^t` between `(1, ∞)` and `(0, ∞)`
   (`Complex.integrableOn_mul_cpow_mul_log_cpow_Ioi_one_iff`,
   `Complex.integral_mul_cpow_mul_log_cpow_Ioi_one`,
   `Complex.integrableOn_cpow_mul_log_cpow_Ioi_one`,
   `Complex.integral_cpow_mul_log_cpow_Ioi_one`).
3. **Reciprocal Gamma derivative at `w = 0`**:
   `Complex.hasDerivAt_inv_Gamma_zero`, `Complex.hasDerivAt_inv_Gamma_mul_zero`,
   `Complex.deriv_inv_Gamma_zero`, and `Complex.deriv_inv_Gamma_mul_zero` evaluate
   `∂_w (Γ(w)⁻¹ F(w))|_{w = 0} = F(0)` for any function `F` continuous at `0`.

## Main declarations

- `Complex.IsRightwardDomain`, `Complex.isRightwardDomain_def`,
  `Complex.isRightwardDomain_univ`, `Complex.isRightwardDomain_re_gt`,
  `Complex.isRightwardDomain_slitPlane_sub`, `Complex.IsRightwardDomain.inter`,
  `Complex.IsRightwardDomain.isOpen_diff_finite`,
  `Complex.IsRightwardDomain.isPathConnected_diff_finite`,
  `Complex.IsRightwardDomain.isPreconnected_diff_finite`.
- `Complex.HasRhpContinuation`, `Complex.hasRhpContinuation_def`,
  `Complex.HasRhpContinuation.unique`, `Complex.rhpContinuation`, `Complex.rhpContinuation_def`,
  `Complex.HasRhpContinuation.rhpContinuation_eq`, `Complex.hasRhpContinuation_of_analyticOnNhd`,
  `Complex.rhpContinuation_eq_of_analyticOnNhd`, `Complex.eqOn_rhpContinuation_of_analyticOnNhd`,
  `Complex.rhpContinuation_eq_self_of_analyticOnNhd`, `Complex.HasRhpContinuation.congr_re_gt`,
  `Complex.HasRhpContinuation.rhpContinuation_congr_re_gt`.
- Algebraic, exponential, finite-operator, and derivative laws for `Complex.HasRhpContinuation`
  and `Complex.rhpContinuation`: `Complex.hasRhpContinuation_const`,
  `Complex.rhpContinuation_const`, `Complex.HasRhpContinuation.add`,
  `Complex.HasRhpContinuation.sub`, `Complex.HasRhpContinuation.neg`,
  `Complex.HasRhpContinuation.const_mul`, `Complex.HasRhpContinuation.mul`,
  `Complex.hasRhpContinuation_inv_of_analyticOnNhd`,
  `Complex.rhpContinuation_inv_of_analyticOnNhd`, `Complex.HasRhpContinuation.exp`,
  `Complex.hasRhpContinuation_finset_sum`, `Complex.rhpContinuation_finset_sum`,
  `Complex.hasRhpContinuation_finset_prod`, `Complex.rhpContinuation_finset_prod`,
  `Complex.hasDerivAt_rhpContinuation_of_analyticOnNhd`,
  `Complex.hasDerivAt_rhpContinuation_deriv_of_analyticOnNhd`,
  `Complex.deriv_rhpContinuation_of_analyticOnNhd`,
  `Complex.HasRhpContinuation.analyticAt`, `Complex.HasRhpContinuation.differentiableAt`,
  `Complex.deriv_rhpContinuation_const`, `Complex.HasRhpContinuation.deriv_add`,
  `Complex.HasRhpContinuation.deriv_const_mul`, `Complex.HasRhpContinuation.deriv_neg`,
  `Complex.HasRhpContinuation.deriv_sub`, `Complex.deriv_rhpContinuation_finset_sum`.
- `Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi_complex`,
  `Complex.integral_cpow_mul_exp_neg_mul_Ioi_complex`,
  `Complex.integrableOn_mul_cpow_mul_log_cpow_Ioi_one_iff`,
  `Complex.integral_mul_cpow_mul_log_cpow_Ioi_one`,
  `Complex.integrableOn_cpow_mul_log_cpow_Ioi_one`,
  `Complex.integral_cpow_mul_log_cpow_Ioi_one`.
- `Complex.hasDerivAt_inv_Gamma_mul_zero`, `Complex.hasDerivAt_inv_Gamma_zero`,
  `Complex.deriv_inv_Gamma_mul_zero`, `Complex.deriv_inv_Gamma_zero`.

## Source correspondence

Corresponds to the analytic continuation, integral substitution, and `w = 0` normalization steps in
`arXiv:1304.2472v1`:
- Section 1 (pp. 1–4): analytic continuation in `w` from right half-planes and evaluation of
  `exp(∂_w Z(w; s)|_{w = 0})` for absolute Hurwitz zeta functions `Z_N(w; s)` and multiple Hurwitz
  zeta functions `ζ_r(w; x)`.
- Section 2 (pp. 5–7): evaluation at `w = 0` of `Γ(w)⁻¹ F(w)` when the integral factor `F(w)`
  converges around `w = 0`.
- Section 3 (pp. 7–8): substitution `u = e^t` (`t = log u`) between `(1, ∞)` and `(0, ∞)` and
  complex-rate Laplace–Gamma evaluation `(s - α)^(-w)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1304_2472

namespace Complex

open _root_.Complex

/-! ### Rightward domains and connectivity of finitely punctured rightward domains -/

/-- An open subset `U ⊆ ℂ` is a *rightward domain* if it is invariant under non-negative real
translations `z ↦ z + t` (`t ≥ 0`) and contains an open right half-plane `{s : ℂ | M < s.re}`. -/
def IsRightwardDomain (U : Set ℂ) : Prop :=
  IsOpen U ∧ (∀ z ∈ U, ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) ∈ U) ∧ ∃ M : ℝ, {s : ℂ | M < s.re} ⊆ U

theorem isRightwardDomain_def (U : Set ℂ) :
    IsRightwardDomain U ↔
      IsOpen U ∧ (∀ z ∈ U, ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) ∈ U) ∧ ∃ M : ℝ, {s : ℂ | M < s.re} ⊆ U :=
  Iff.rfl

/-- A rightward domain is open in `ℂ`. -/
theorem IsRightwardDomain.isOpen {U : Set ℂ} (hU : IsRightwardDomain U) : IsOpen U :=
  hU.1

/-- A rightward domain is closed under non-negative real shifts `z ↦ z + t`. -/
theorem IsRightwardDomain.add_ofReal_mem {U : Set ℂ} (hU : IsRightwardDomain U) {z : ℂ}
    (hz : z ∈ U) {t : ℝ} (ht : 0 ≤ t) : z + (t : ℂ) ∈ U :=
  hU.2.1 z hz t ht

/-- Every rightward domain contains an open right half-plane `{s : ℂ | M < s.re}`. -/
theorem IsRightwardDomain.exists_re_gt_subset {U : Set ℂ} (hU : IsRightwardDomain U) :
    ∃ M : ℝ, {s : ℂ | M < s.re} ⊆ U :=
  hU.2.2

/-- The full complex plane `Set.univ` is a rightward domain. -/
@[simp]
theorem isRightwardDomain_univ : IsRightwardDomain Set.univ :=
  ⟨isOpen_univ, fun _ _ _ _ ↦ mem_univ _, 0, subset_univ _⟩

/-- Every open right half-plane `{s : ℂ | M < s.re}` is a rightward domain. -/
theorem isRightwardDomain_re_gt (M : ℝ) : IsRightwardDomain {s : ℂ | M < s.re} := by
  refine ⟨isOpen_lt continuous_const continuous_re, fun z hz t ht ↦ ?_, M, Subset.rfl⟩
  simp only [mem_ofPred_eq, add_re, ofReal_re] at hz ⊢
  linarith

/-- For any finite set `S : Finset ℂ`, the slit-plane domain
`{s : ℂ | ∀ α ∈ S, s - α ∈ Complex.slitPlane}` is a rightward domain. -/
theorem isRightwardDomain_slitPlane_sub (S : Finset ℂ) :
    IsRightwardDomain {s : ℂ | ∀ α ∈ S, s - α ∈ Complex.slitPlane} := by
  refine ⟨?_, ?_, ∑ α ∈ S, ‖α‖, ?_⟩
  · have heq : {s : ℂ | ∀ α ∈ S, s - α ∈ Complex.slitPlane} =
        ⋂ α ∈ (S : Set ℂ), (fun s : ℂ ↦ s - α) ⁻¹' Complex.slitPlane := by
      ext s
      simp
    rw [heq]
    exact S.finite_toSet.isOpen_biInter fun α _ ↦
      isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
  · intro z hz t ht α hα
    have hzα : 0 < (z - α).re ∨ (z - α).im ≠ 0 := mem_slitPlane_iff.mp (hz α hα)
    rw [mem_slitPlane_iff]
    rcases hzα with hre | him
    · left
      have hcalc : (z + (t : ℂ) - α).re = (z - α).re + t := by
        simp only [add_re, sub_re, ofReal_re]
        ring
      linarith
    · right
      have hcalc : (z + (t : ℂ) - α).im = (z - α).im := by
        simp only [add_im, sub_im, ofReal_im]
        ring
      rwa [hcalc]
  · intro s hs α hα
    rw [mem_ofPred_eq] at hs
    have hle : α.re ≤ ∑ β ∈ S, ‖β‖ :=
      (re_le_norm α).trans (Finset.single_le_sum (fun β _ ↦ norm_nonneg β) hα)
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re]
    linarith

/-- The intersection of two rightward domains is a rightward domain. -/
theorem IsRightwardDomain.inter {U₁ U₂ : Set ℂ} (h₁ : IsRightwardDomain U₁)
    (h₂ : IsRightwardDomain U₂) : IsRightwardDomain (U₁ ∩ U₂) := by
  obtain ⟨M₁, hM₁⟩ := h₁.exists_re_gt_subset
  obtain ⟨M₂, hM₂⟩ := h₂.exists_re_gt_subset
  refine ⟨h₁.isOpen.inter h₂.isOpen,
    fun z hz t ht ↦ ⟨h₁.add_ofReal_mem hz.1 ht, h₂.add_ofReal_mem hz.2 ht⟩, max M₁ M₂, ?_⟩
  intro s hs
  rw [mem_ofPred_eq, max_lt_iff] at hs
  exact ⟨hM₁ hs.1, hM₂ hs.2⟩

/-- Removing a finite set `P` from a rightward domain `U` yields an open set `U \ P`. -/
theorem IsRightwardDomain.isOpen_diff_finite {U P : Set ℂ} (hU : IsRightwardDomain U)
    (hP : P.Finite) : IsOpen (U \ P) :=
  hU.isOpen.sdiff hP.isClosed

private lemma exists_im_shift_notMem_of_pos {P : Set ℂ} (hP : P.Finite) (z : ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ y : ℝ, |y| < ε ∧ z.im + y ∉ Complex.im '' P := by
  have hfin : {y : ℝ | z.im + y ∈ Complex.im '' P}.Finite :=
    (hP.image Complex.im).preimage (add_right_injective z.im).injOn
  have hinf : (Ioo (-ε) ε \ {y : ℝ | z.im + y ∈ Complex.im '' P}).Infinite :=
    (Ioo_infinite (by linarith)).sdiff hfin
  obtain ⟨y, hy_Ioo, hy_not⟩ := hinf.nonempty
  exact ⟨y, abs_lt.mpr hy_Ioo, hy_not⟩

/-- Removing a finite set `P` from a rightward domain `U` yields a path-connected set `U \ P`. -/
theorem IsRightwardDomain.isPathConnected_diff_finite {U P : Set ℂ} (hU : IsRightwardDomain U)
    (hP : P.Finite) : IsPathConnected (U \ P) := by
  obtain ⟨M, hMU⟩ := hU.exists_re_gt_subset
  obtain ⟨B, hBP⟩ := (hP.image Complex.re).bddAbove
  let M₀ : ℝ := max M B
  let H : Set ℂ := {s : ℂ | M₀ < s.re}
  have hH_sub : H ⊆ U \ P := by
    intro s hs
    have hs_re : M₀ < s.re := hs
    refine ⟨hMU (lt_of_le_of_lt (le_max_left M B) hs_re), fun hsP ↦ ?_⟩
    have hle : s.re ≤ B := hBP ⟨s, hsP, rfl⟩
    linarith [le_max_right M B]
  let w₀ : ℂ := ((M₀ + 1 : ℝ) : ℂ)
  have hw₀H : w₀ ∈ H := by simp [H, w₀]
  refine ⟨w₀, hH_sub hw₀H, fun z hz ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.isOpen_diff_finite hP) z hz
  obtain ⟨y, hy_abs, hy_im⟩ := exists_im_shift_notMem_of_pos hP z hε
  let z' : ℂ := z + (y : ℂ) * I
  have hz'_ball : z' ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖z' - z‖ = |y| := by
      simp [z', Real.norm_eq_abs]
    linarith
  have hj₁ : JoinedIn (U \ P) z z' :=
    JoinedIn.of_segment_subset (((convex_ball z ε).segment_subset
      (Metric.mem_ball_self hε) hz'_ball).trans hball)
  have hz'_ray : ∀ t : ℝ, 0 ≤ t → z' + (t : ℂ) ∈ U \ P := by
    intro t ht
    refine ⟨hU.add_ofReal_mem (hball hz'_ball).1 ht, fun hmem ↦ hy_im ?_⟩
    refine ⟨z' + (t : ℂ), hmem, ?_⟩
    simp [z']
  let T : ℝ := max 0 (M₀ + 1 - z'.re)
  have hT_nonneg : 0 ≤ T := le_max_left 0 _
  have hz'T_H : z' + (T : ℂ) ∈ H := by
    simp only [H, mem_ofPred_eq, add_re, ofReal_re]
    have hle : M₀ + 1 - z'.re ≤ T := le_max_right 0 _
    linarith
  have hj₂ : JoinedIn (U \ P) z' (z' + (T : ℂ)) := by
    refine JoinedIn.of_segment_subset ?_
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have hrew : a • z' + b • (z' + (T : ℂ)) = z' + (((b * T : ℝ) : ℂ)) := by
      calc
        a • z' + b • (z' + (T : ℂ)) = (a + b) • z' + b • (T : ℂ) := by module
        _ = z' + (((b * T : ℝ) : ℂ)) := by simp [hab, real_smul, ofReal_mul]
    rw [hrew]
    exact hz'_ray (b * T) (mul_nonneg hb hT_nonneg)
  have hj₃ : JoinedIn (U \ P) (z' + (T : ℂ)) w₀ :=
    JoinedIn.of_segment_subset (((convex_halfSpace_re_gt M₀).segment_subset hz'T_H hw₀H).trans
      hH_sub)
  exact (hj₁.trans (hj₂.trans hj₃)).symm

/-- Removing a finite set `P` from a rightward domain `U` yields a preconnected set `U \ P`. -/
theorem IsRightwardDomain.isPreconnected_diff_finite {U P : Set ℂ} (hU : IsRightwardDomain U)
    (hP : P.Finite) : IsPreconnected (U \ P) :=
  (hU.isPathConnected_diff_finite hP).isConnected.isPreconnected

/-! ### Meromorphic/analytic continuation from right half-planes -/

/-- `HasRhpContinuation f z v` means `f` admits an analytic continuation `g` on `U \ P` for some
rightward domain `U` and finite polar set `P` with `z ∈ U \ P`, agreeing with `f` on an open right
half-plane `{s : ℂ | M < s.re}` and taking the value `g z = v`. -/
def HasRhpContinuation (f : ℂ → ℂ) (z v : ℂ) : Prop :=
  ∃ (U P : Set ℂ) (M : ℝ) (g : ℂ → ℂ),
    IsRightwardDomain U ∧ P.Finite ∧ z ∈ U \ P ∧ AnalyticOnNhd ℂ g (U \ P) ∧
      (∀ s : ℂ, M < s.re → g s = f s) ∧ g z = v

theorem hasRhpContinuation_def (f : ℂ → ℂ) (z v : ℂ) :
    HasRhpContinuation f z v ↔
      ∃ (U P : Set ℂ) (M : ℝ) (g : ℂ → ℂ),
        IsRightwardDomain U ∧ P.Finite ∧ z ∈ U \ P ∧ AnalyticOnNhd ℂ g (U \ P) ∧
          (∀ s : ℂ, M < s.re → g s = f s) ∧ g z = v :=
  Iff.rfl

/-- Uniqueness of analytic continuation from an open right half-plane along finitely punctured
rightward domains. -/
theorem HasRhpContinuation.unique {f : ℂ → ℂ} {z v₁ v₂ : ℂ} (h₁ : HasRhpContinuation f z v₁)
    (h₂ : HasRhpContinuation f z v₂) : v₁ = v₂ := by
  obtain ⟨U₁, P₁, M₁, g₁, hU₁, hP₁, hz₁, hg₁, heq₁, rfl⟩ := h₁
  obtain ⟨U₂, P₂, M₂, g₂, hU₂, hP₂, hz₂, hg₂, heq₂, rfl⟩ := h₂
  let U : Set ℂ := U₁ ∩ U₂
  let P : Set ℂ := P₁ ∪ P₂
  have hU : IsRightwardDomain U := hU₁.inter hU₂
  have hP : P.Finite := hP₁.union hP₂
  have hsub₁ : U \ P ⊆ U₁ \ P₁ := fun w hw ↦ ⟨hw.1.1, fun h ↦ hw.2 (Or.inl h)⟩
  have hsub₂ : U \ P ⊆ U₂ \ P₂ := fun w hw ↦ ⟨hw.1.2, fun h ↦ hw.2 (Or.inr h)⟩
  have hz : z ∈ U \ P := ⟨⟨hz₁.1, hz₂.1⟩, fun h ↦ h.elim hz₁.2 hz₂.2⟩
  obtain ⟨M₀, hM₀⟩ := hU.exists_re_gt_subset
  obtain ⟨B, hBP⟩ := (hP.image Complex.re).bddAbove
  let R : ℝ := max (max M₁ M₂) (max M₀ B)
  let s₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hs₀ : s₀ ∈ U \ P := by
    have hR₀ : M₀ < s₀.re := by
      simp only [s₀, ofReal_re]
      linarith [le_max_left M₀ B, le_max_right (max M₁ M₂) (max M₀ B)]
    refine ⟨hM₀ hR₀, fun hsP ↦ ?_⟩
    have hle : s₀.re ≤ B := hBP ⟨s₀, hsP, rfl⟩
    simp only [s₀, ofReal_re] at hle
    linarith [le_max_right M₀ B, le_max_right (max M₁ M₂) (max M₀ B)]
  have hev : g₁ =ᶠ[𝓝 s₀] g₂ := by
    have hopen : IsOpen {s : ℂ | R < s.re} := isOpen_lt continuous_const continuous_re
    have hmem : {s : ℂ | R < s.re} ∈ 𝓝 s₀ := hopen.mem_nhds (by simp [s₀])
    filter_upwards [hmem] with s hs
    have hM₁_lt : M₁ < s.re :=
      lt_of_le_of_lt ((le_max_left M₁ M₂).trans (le_max_left _ _)) hs
    have hM₂_lt : M₂ < s.re :=
      lt_of_le_of_lt ((le_max_right M₁ M₂).trans (le_max_left _ _)) hs
    exact (heq₁ s hM₁_lt).trans (heq₂ s hM₂_lt).symm
  exact (hg₁.mono hsub₁).eqOn_of_preconnected_of_eventuallyEq (hg₂.mono hsub₂)
    (hU.isPreconnected_diff_finite hP) hs₀ hev hz

/-- Canonical analytic continuation of `f : ℂ → ℂ` from a right half-plane along rightward
domains, defaulting to `f z` outside the domain of continuation. -/
noncomputable def rhpContinuation (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  @dite ℂ (∃ v, HasRhpContinuation f z v) (Classical.propDecidable _) (fun h ↦ h.choose)
    (fun _ ↦ f z)

theorem rhpContinuation_def (f : ℂ → ℂ) (z : ℂ) :
    rhpContinuation f z =
      @dite ℂ (∃ v, HasRhpContinuation f z v) (Classical.propDecidable _) (fun h ↦ h.choose)
        (fun _ ↦ f z) :=
  rfl

/-- If `HasRhpContinuation f z v` holds, `rhpContinuation f z` evaluates to `v`. -/
theorem HasRhpContinuation.rhpContinuation_eq {f : ℂ → ℂ} {z v : ℂ}
    (h : HasRhpContinuation f z v) : rhpContinuation f z = v := by
  have hex : ∃ w, HasRhpContinuation f z w := ⟨v, h⟩
  rw [rhpContinuation_def, dite_eq_left hex]
  exact hex.choose_spec.unique h

/-- Any function `g` analytic on `U \ P` for a rightward domain `U` and finite `P` that agrees
with `f` on `{s : ℂ | M < s.re}` witnesses `HasRhpContinuation f z (g z)` at every `z ∈ U \ P`. -/
theorem hasRhpContinuation_of_analyticOnNhd {f g : ℂ → ℂ} {U P : Set ℂ} {M : ℝ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hg : AnalyticOnNhd ℂ g (U \ P))
    (heq : ∀ s : ℂ, M < s.re → g s = f s) {z : ℂ} (hz : z ∈ U \ P) :
    HasRhpContinuation f z (g z) :=
  ⟨U, P, M, g, hU, hP, hz, hg, heq, rfl⟩

/-- If `g` is analytic on `U \ P` and agrees with `f` on `{s : ℂ | M < s.re}`, then
`rhpContinuation f z = g z` at every `z ∈ U \ P`. -/
theorem rhpContinuation_eq_of_analyticOnNhd {f g : ℂ → ℂ} {U P : Set ℂ} {M : ℝ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hg : AnalyticOnNhd ℂ g (U \ P))
    (heq : ∀ s : ℂ, M < s.re → g s = f s) {z : ℂ} (hz : z ∈ U \ P) :
    rhpContinuation f z = g z :=
  (hasRhpContinuation_of_analyticOnNhd hU hP hg heq hz).rhpContinuation_eq

/-- `rhpContinuation f` agrees with any analytic continuation `g` throughout `U \ P`. -/
theorem eqOn_rhpContinuation_of_analyticOnNhd {f g : ℂ → ℂ} {U P : Set ℂ} {M : ℝ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hg : AnalyticOnNhd ℂ g (U \ P))
    (heq : ∀ s : ℂ, M < s.re → g s = f s) :
    EqOn (rhpContinuation f) g (U \ P) :=
  fun _ hz ↦ rhpContinuation_eq_of_analyticOnNhd hU hP hg heq hz

/-- If `f` itself is analytic on `U \ P`, then `rhpContinuation f` agrees with `f` at every
`z ∈ U \ P`. -/
theorem rhpContinuation_eq_self_of_analyticOnNhd {f : ℂ → ℂ} {U P : Set ℂ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hf : AnalyticOnNhd ℂ f (U \ P))
    {z : ℂ} (hz : z ∈ U \ P) :
    rhpContinuation f z = f z :=
  rhpContinuation_eq_of_analyticOnNhd (M := 0) hU hP hf (fun _ _ ↦ rfl) hz

/-- `HasRhpContinuation` depends only on the values of `f` on an open right half-plane. -/
theorem HasRhpContinuation.congr_re_gt {f₁ f₂ : ℂ → ℂ} {z v : ℂ} {M : ℝ}
    (h : HasRhpContinuation f₁ z v) (heq : ∀ s : ℂ, M < s.re → f₁ s = f₂ s) :
    HasRhpContinuation f₂ z v := by
  obtain ⟨U, P, M₁, g, hU, hP, hz, hg, heq₁, hgz⟩ := h
  refine ⟨U, P, max M₁ M, g, hU, hP, hz, hg, fun s hs ↦ ?_, hgz⟩
  rw [max_lt_iff] at hs
  exact (heq₁ s hs.1).trans (heq s hs.2)

theorem hasRhpContinuation_congr_re_gt {f₁ f₂ : ℂ → ℂ} {z v : ℂ} {M : ℝ}
    (heq : ∀ s : ℂ, M < s.re → f₁ s = f₂ s) :
    HasRhpContinuation f₁ z v ↔ HasRhpContinuation f₂ z v :=
  ⟨fun h ↦ h.congr_re_gt heq, fun h ↦ h.congr_re_gt fun s hs ↦ (heq s hs).symm⟩

/-- If `f₁` has a right-half-plane continuation at `z` and agrees with `f₂` for `M < s.re`, then
`rhpContinuation f₁ z = rhpContinuation f₂ z`. -/
theorem HasRhpContinuation.rhpContinuation_congr_re_gt {f₁ f₂ : ℂ → ℂ} {z v : ℂ} {M : ℝ}
    (h : HasRhpContinuation f₁ z v) (heq : ∀ s : ℂ, M < s.re → f₁ s = f₂ s) :
    rhpContinuation f₁ z = rhpContinuation f₂ z :=
  h.rhpContinuation_eq.trans (h.congr_re_gt heq).rhpContinuation_eq.symm

/-- If `f₁` and `f₂` agree on `{s : ℂ | M < s.re}`, then
`rhpContinuation f₁ z = rhpContinuation f₂ z` at every point `z` with `M < z.re` (even if no
analytic continuation exists). -/
theorem rhpContinuation_congr_re_gt_of_re_gt {f₁ f₂ : ℂ → ℂ} {z : ℂ} {M : ℝ}
    (heq : ∀ s : ℂ, M < s.re → f₁ s = f₂ s) (hz : M < z.re) :
    rhpContinuation f₁ z = rhpContinuation f₂ z := by
  by_cases hex : ∃ v, HasRhpContinuation f₁ z v
  · obtain ⟨v, hv⟩ := hex
    exact hv.rhpContinuation_congr_re_gt heq
  · have hex₂ : ¬ ∃ v, HasRhpContinuation f₂ z v := by
      rintro ⟨v, hv⟩
      exact hex ⟨v, (hasRhpContinuation_congr_re_gt heq).mpr hv⟩
    rw [rhpContinuation_def, dite_eq_right hex, rhpContinuation_def, dite_eq_right hex₂, heq z hz]

/-! ### Algebraic, exponential, finite-operator, and derivative laws -/

/-- A constant function `s ↦ c` has right-half-plane continuation `c` everywhere on `ℂ`. -/
theorem hasRhpContinuation_const (c z : ℂ) : HasRhpContinuation (fun _ ↦ c) z c :=
  ⟨Set.univ, ∅, 0, fun _ ↦ c, isRightwardDomain_univ, finite_empty, ⟨mem_univ z, notMem_empty z⟩,
    analyticOnNhd_const, fun _ _ ↦ rfl, rfl⟩

@[simp]
theorem rhpContinuation_const (c z : ℂ) : rhpContinuation (fun _ ↦ c) z = c :=
  (hasRhpContinuation_const c z).rhpContinuation_eq

/-- Addition of right-half-plane continuations. -/
theorem HasRhpContinuation.add {f₁ f₂ : ℂ → ℂ} {z v₁ v₂ : ℂ}
    (h₁ : HasRhpContinuation f₁ z v₁) (h₂ : HasRhpContinuation f₂ z v₂) :
    HasRhpContinuation (fun s ↦ f₁ s + f₂ s) z (v₁ + v₂) := by
  obtain ⟨U₁, P₁, M₁, g₁, hU₁, hP₁, hz₁, hg₁, heq₁, rfl⟩ := h₁
  obtain ⟨U₂, P₂, M₂, g₂, hU₂, hP₂, hz₂, hg₂, heq₂, rfl⟩ := h₂
  have hsub₁ : (U₁ ∩ U₂) \ (P₁ ∪ P₂) ⊆ U₁ \ P₁ := fun _ hw ↦ ⟨hw.1.1, fun h ↦ hw.2 (Or.inl h)⟩
  have hsub₂ : (U₁ ∩ U₂) \ (P₁ ∪ P₂) ⊆ U₂ \ P₂ := fun _ hw ↦ ⟨hw.1.2, fun h ↦ hw.2 (Or.inr h)⟩
  refine ⟨U₁ ∩ U₂, P₁ ∪ P₂, max M₁ M₂, fun s ↦ g₁ s + g₂ s, hU₁.inter hU₂, hP₁.union hP₂,
    ⟨⟨hz₁.1, hz₂.1⟩, fun h ↦ h.elim hz₁.2 hz₂.2⟩, (hg₁.mono hsub₁).add (hg₂.mono hsub₂),
    fun s hs ↦ ?_, rfl⟩
  rw [max_lt_iff] at hs
  dsimp only
  rw [heq₁ s hs.1, heq₂ s hs.2]

theorem HasRhpContinuation.rhpContinuation_add {f₁ f₂ : ℂ → ℂ} {z v₁ v₂ : ℂ}
    (h₁ : HasRhpContinuation f₁ z v₁) (h₂ : HasRhpContinuation f₂ z v₂) :
    rhpContinuation (fun s ↦ f₁ s + f₂ s) z = rhpContinuation f₁ z + rhpContinuation f₂ z := by
  rw [(h₁.add h₂).rhpContinuation_eq, h₁.rhpContinuation_eq, h₂.rhpContinuation_eq]

/-- Multiplication of right-half-plane continuations. -/
theorem HasRhpContinuation.mul {f₁ f₂ : ℂ → ℂ} {z v₁ v₂ : ℂ}
    (h₁ : HasRhpContinuation f₁ z v₁) (h₂ : HasRhpContinuation f₂ z v₂) :
    HasRhpContinuation (fun s ↦ f₁ s * f₂ s) z (v₁ * v₂) := by
  obtain ⟨U₁, P₁, M₁, g₁, hU₁, hP₁, hz₁, hg₁, heq₁, rfl⟩ := h₁
  obtain ⟨U₂, P₂, M₂, g₂, hU₂, hP₂, hz₂, hg₂, heq₂, rfl⟩ := h₂
  have hsub₁ : (U₁ ∩ U₂) \ (P₁ ∪ P₂) ⊆ U₁ \ P₁ := fun _ hw ↦ ⟨hw.1.1, fun h ↦ hw.2 (Or.inl h)⟩
  have hsub₂ : (U₁ ∩ U₂) \ (P₁ ∪ P₂) ⊆ U₂ \ P₂ := fun _ hw ↦ ⟨hw.1.2, fun h ↦ hw.2 (Or.inr h)⟩
  refine ⟨U₁ ∩ U₂, P₁ ∪ P₂, max M₁ M₂, fun s ↦ g₁ s * g₂ s, hU₁.inter hU₂, hP₁.union hP₂,
    ⟨⟨hz₁.1, hz₂.1⟩, fun h ↦ h.elim hz₁.2 hz₂.2⟩, (hg₁.mono hsub₁).mul (hg₂.mono hsub₂),
    fun s hs ↦ ?_, rfl⟩
  rw [max_lt_iff] at hs
  dsimp only
  rw [heq₁ s hs.1, heq₂ s hs.2]

theorem HasRhpContinuation.rhpContinuation_mul {f₁ f₂ : ℂ → ℂ} {z v₁ v₂ : ℂ}
    (h₁ : HasRhpContinuation f₁ z v₁) (h₂ : HasRhpContinuation f₂ z v₂) :
    rhpContinuation (fun s ↦ f₁ s * f₂ s) z = rhpContinuation f₁ z * rhpContinuation f₂ z := by
  rw [(h₁.mul h₂).rhpContinuation_eq, h₁.rhpContinuation_eq, h₂.rhpContinuation_eq]

/-- Left scalar multiplication of a right-half-plane continuation. -/
theorem HasRhpContinuation.const_mul {f : ℂ → ℂ} {z v : ℂ} (c : ℂ)
    (h : HasRhpContinuation f z v) :
    HasRhpContinuation (fun s ↦ c * f s) z (c * v) :=
  (hasRhpContinuation_const c z).mul h

theorem HasRhpContinuation.rhpContinuation_const_mul {f : ℂ → ℂ} {z v : ℂ} (c : ℂ)
    (h : HasRhpContinuation f z v) :
    rhpContinuation (fun s ↦ c * f s) z = c * rhpContinuation f z := by
  rw [(h.const_mul c).rhpContinuation_eq, h.rhpContinuation_eq]

/-- Negation of a right-half-plane continuation. -/
theorem HasRhpContinuation.neg {f : ℂ → ℂ} {z v : ℂ} (h : HasRhpContinuation f z v) :
    HasRhpContinuation (fun s ↦ -f s) z (-v) := by
  simpa using h.const_mul (-1 : ℂ)

theorem HasRhpContinuation.rhpContinuation_neg {f : ℂ → ℂ} {z v : ℂ}
    (h : HasRhpContinuation f z v) :
    rhpContinuation (fun s ↦ -f s) z = -rhpContinuation f z := by
  rw [h.neg.rhpContinuation_eq, h.rhpContinuation_eq]

/-- Subtraction of right-half-plane continuations. -/
theorem HasRhpContinuation.sub {f₁ f₂ : ℂ → ℂ} {z v₁ v₂ : ℂ}
    (h₁ : HasRhpContinuation f₁ z v₁) (h₂ : HasRhpContinuation f₂ z v₂) :
    HasRhpContinuation (fun s ↦ f₁ s - f₂ s) z (v₁ - v₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasRhpContinuation.rhpContinuation_sub {f₁ f₂ : ℂ → ℂ} {z v₁ v₂ : ℂ}
    (h₁ : HasRhpContinuation f₁ z v₁) (h₂ : HasRhpContinuation f₂ z v₂) :
    rhpContinuation (fun s ↦ f₁ s - f₂ s) z = rhpContinuation f₁ z - rhpContinuation f₂ z := by
  rw [(h₁.sub h₂).rhpContinuation_eq, h₁.rhpContinuation_eq, h₂.rhpContinuation_eq]

/-- Pointwise reciprocal of an analytic continuation `g` that is nonvanishing on `U \ P`. -/
theorem hasRhpContinuation_inv_of_analyticOnNhd {f g : ℂ → ℂ} {U P : Set ℂ} {M : ℝ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hg : AnalyticOnNhd ℂ g (U \ P))
    (hne : ∀ w ∈ U \ P, g w ≠ 0) (heq : ∀ s : ℂ, M < s.re → g s = f s) {z : ℂ} (hz : z ∈ U \ P) :
    HasRhpContinuation (fun s ↦ (f s)⁻¹) z (g z)⁻¹ := by
  have hinv : AnalyticOnNhd ℂ (fun w ↦ (g w)⁻¹) (U \ P) :=
    (hg.differentiableOn.inv hne).analyticOnNhd (hU.isOpen_diff_finite hP)
  exact ⟨U, P, M, fun w ↦ (g w)⁻¹, hU, hP, hz, hinv,
    fun s hs ↦ by dsimp only; rw [heq s hs], rfl⟩

/-- Evaluation of `rhpContinuation` on the pointwise reciprocal when `g` is nonvanishing on
`U \ P`. -/
theorem rhpContinuation_inv_of_analyticOnNhd {f g : ℂ → ℂ} {U P : Set ℂ} {M : ℝ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hg : AnalyticOnNhd ℂ g (U \ P))
    (hne : ∀ w ∈ U \ P, g w ≠ 0) (heq : ∀ s : ℂ, M < s.re → g s = f s) {z : ℂ} (hz : z ∈ U \ P) :
    rhpContinuation (fun s ↦ (f s)⁻¹) z = (g z)⁻¹ :=
  (hasRhpContinuation_inv_of_analyticOnNhd hU hP hg hne heq hz).rhpContinuation_eq

/-- Post-composition of a right-half-plane continuation with `Complex.exp`. -/
theorem HasRhpContinuation.exp {f : ℂ → ℂ} {z v : ℂ} (h : HasRhpContinuation f z v) :
    HasRhpContinuation (fun s ↦ Complex.exp (f s)) z (Complex.exp v) := by
  obtain ⟨U, P, M, g, hU, hP, hz, hg, heq, rfl⟩ := h
  have hexp : AnalyticOnNhd ℂ (fun w ↦ Complex.exp (g w)) (U \ P) :=
    (differentiable_exp.comp_differentiableOn hg.differentiableOn).analyticOnNhd
      (hU.isOpen_diff_finite hP)
  exact ⟨U, P, M, fun w ↦ Complex.exp (g w), hU, hP, hz, hexp,
    fun s hs ↦ by dsimp only; rw [heq s hs], rfl⟩

theorem HasRhpContinuation.rhpContinuation_exp {f : ℂ → ℂ} {z v : ℂ}
    (h : HasRhpContinuation f z v) :
    rhpContinuation (fun s ↦ Complex.exp (f s)) z = Complex.exp (rhpContinuation f z) := by
  rw [h.exp.rhpContinuation_eq, h.rhpContinuation_eq]

/-- Finite sums commute with `HasRhpContinuation`. -/
theorem hasRhpContinuation_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    {v : ι → ℂ} (h : ∀ i ∈ S, HasRhpContinuation (f i) z (v i)) :
    HasRhpContinuation (fun s ↦ ∑ i ∈ S, f i s) z (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasRhpContinuation_const 0 z
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite sums commute with `rhpContinuation`. -/
theorem rhpContinuation_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    {v : ι → ℂ} (h : ∀ i ∈ S, HasRhpContinuation (f i) z (v i)) :
    rhpContinuation (fun s ↦ ∑ i ∈ S, f i s) z = ∑ i ∈ S, rhpContinuation (f i) z := by
  rw [(hasRhpContinuation_finset_sum S h).rhpContinuation_eq]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi).rhpContinuation_eq.symm

/-- Finite products commute with `HasRhpContinuation`. -/
theorem hasRhpContinuation_finset_prod {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    {v : ι → ℂ} (h : ∀ i ∈ S, HasRhpContinuation (f i) z (v i)) :
    HasRhpContinuation (fun s ↦ ∏ i ∈ S, f i s) z (∏ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasRhpContinuation_const 1 z
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite products commute with `rhpContinuation`. -/
theorem rhpContinuation_finset_prod {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    {v : ι → ℂ} (h : ∀ i ∈ S, HasRhpContinuation (f i) z (v i)) :
    rhpContinuation (fun s ↦ ∏ i ∈ S, f i s) z = ∏ i ∈ S, rhpContinuation (f i) z := by
  rw [(hasRhpContinuation_finset_prod S h).rhpContinuation_eq]
  exact Finset.prod_congr rfl fun i hi ↦ (h i hi).rhpContinuation_eq.symm

/-- If `g` witnesses the right-half-plane continuation of `f` on `U \ P`, then
`rhpContinuation f` is analytic on `U \ P`. -/
theorem analyticOnNhd_rhpContinuation_of_analyticOnNhd {f g : ℂ → ℂ} {U P : Set ℂ} {M : ℝ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hg : AnalyticOnNhd ℂ g (U \ P))
    (heq : ∀ s : ℂ, M < s.re → g s = f s) :
    AnalyticOnNhd ℂ (rhpContinuation f) (U \ P) :=
  hg.congr (hU.isOpen_diff_finite hP) (eqOn_rhpContinuation_of_analyticOnNhd hU hP hg heq).symm

/-- Derivative transfer from a witnessing analytic continuation `g` on `U \ P` to
`rhpContinuation f` at any `z₀ ∈ U \ P`. -/
theorem hasDerivAt_rhpContinuation_of_analyticOnNhd {f g : ℂ → ℂ} {U P : Set ℂ} {M : ℝ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hg : AnalyticOnNhd ℂ g (U \ P))
    (heq : ∀ s : ℂ, M < s.re → g s = f s) {z₀ d : ℂ} (hz₀ : z₀ ∈ U \ P)
    (hd : HasDerivAt g d z₀) :
    HasDerivAt (rhpContinuation f) d z₀ := by
  have hev : rhpContinuation f =ᶠ[𝓝 z₀] g :=
    eventuallyEq_of_mem ((hU.isOpen_diff_finite hP).mem_nhds hz₀)
      (eqOn_rhpContinuation_of_analyticOnNhd hU hP hg heq)
  exact hd.congr_of_eventuallyEq hev

/-- `HasDerivAt` of `rhpContinuation f` in terms of `deriv g z₀` for any analytic witness `g` on
`U \ P`. -/
theorem hasDerivAt_rhpContinuation_deriv_of_analyticOnNhd {f g : ℂ → ℂ} {U P : Set ℂ} {M : ℝ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hg : AnalyticOnNhd ℂ g (U \ P))
    (heq : ∀ s : ℂ, M < s.re → g s = f s) {z₀ : ℂ} (hz₀ : z₀ ∈ U \ P) :
    HasDerivAt (rhpContinuation f) (deriv g z₀) z₀ :=
  hasDerivAt_rhpContinuation_of_analyticOnNhd hU hP hg heq hz₀
    (hg z₀ hz₀).differentiableAt.hasDerivAt

/-- Equality `deriv (rhpContinuation f) z₀ = deriv g z₀` for any analytic witness `g` on `U \ P`. -/
theorem deriv_rhpContinuation_of_analyticOnNhd {f g : ℂ → ℂ} {U P : Set ℂ} {M : ℝ}
    (hU : IsRightwardDomain U) (hP : P.Finite) (hg : AnalyticOnNhd ℂ g (U \ P))
    (heq : ∀ s : ℂ, M < s.re → g s = f s) {z₀ : ℂ} (hz₀ : z₀ ∈ U \ P) :
    deriv (rhpContinuation f) z₀ = deriv g z₀ :=
  (hasDerivAt_rhpContinuation_deriv_of_analyticOnNhd hU hP hg heq hz₀).deriv

/-- Existence of a right-half-plane continuation at `z₀` implies `rhpContinuation f` is analytic
at `z₀`. -/
theorem HasRhpContinuation.analyticAt {f : ℂ → ℂ} {z₀ v : ℂ} (h : HasRhpContinuation f z₀ v) :
    AnalyticAt ℂ (rhpContinuation f) z₀ := by
  obtain ⟨U, P, M, g, hU, hP, hz₀, hg, heq, -⟩ := h
  exact analyticOnNhd_rhpContinuation_of_analyticOnNhd hU hP hg heq z₀ hz₀

/-- Existence of a right-half-plane continuation at `z₀` implies `rhpContinuation f` is complex
differentiable at `z₀`. -/
theorem HasRhpContinuation.differentiableAt {f : ℂ → ℂ} {z₀ v : ℂ}
    (h : HasRhpContinuation f z₀ v) :
    DifferentiableAt ℂ (rhpContinuation f) z₀ :=
  h.analyticAt.differentiableAt

/-- If `f₁` has a right-half-plane continuation at `z₀` and agrees with `f₂` for `M < s.re`, then
`rhpContinuation f₁` and `rhpContinuation f₂` have equal derivatives at `z₀`. -/
theorem HasRhpContinuation.deriv_congr_re_gt {f₁ f₂ : ℂ → ℂ} {z₀ v : ℂ} {M : ℝ}
    (h : HasRhpContinuation f₁ z₀ v) (heq : ∀ s : ℂ, M < s.re → f₁ s = f₂ s) :
    deriv (rhpContinuation f₁) z₀ = deriv (rhpContinuation f₂) z₀ := by
  obtain ⟨U, P, M₁, g, hU, hP, hz₀, hg, heq₁, -⟩ := h
  have heq₂ : ∀ s : ℂ, max M₁ M < s.re → g s = f₂ s := fun s hs ↦ by
    rw [max_lt_iff] at hs
    exact (heq₁ s hs.1).trans (heq s hs.2)
  rw [deriv_rhpContinuation_of_analyticOnNhd hU hP hg heq₁ hz₀,
    deriv_rhpContinuation_of_analyticOnNhd hU hP hg heq₂ hz₀]

/-- Linearity of `deriv (rhpContinuation ·) z₀` under addition of continuable functions. -/
theorem HasRhpContinuation.deriv_add {f₁ f₂ : ℂ → ℂ} {z₀ v₁ v₂ : ℂ}
    (h₁ : HasRhpContinuation f₁ z₀ v₁) (h₂ : HasRhpContinuation f₂ z₀ v₂) :
    deriv (rhpContinuation (fun s ↦ f₁ s + f₂ s)) z₀ =
      deriv (rhpContinuation f₁) z₀ + deriv (rhpContinuation f₂) z₀ := by
  have hd₁ : HasDerivAt (rhpContinuation f₁) (deriv (rhpContinuation f₁) z₀) z₀ :=
    h₁.differentiableAt.hasDerivAt
  have hd₂ : HasDerivAt (rhpContinuation f₂) (deriv (rhpContinuation f₂) z₀) z₀ :=
    h₂.differentiableAt.hasDerivAt
  obtain ⟨U₁, P₁, M₁, g₁, hU₁, hP₁, hz₁, hg₁, heq₁, -⟩ := h₁
  obtain ⟨U₂, P₂, M₂, g₂, hU₂, hP₂, hz₂, hg₂, heq₂, -⟩ := h₂
  let W : Set ℂ := (U₁ ∩ U₂) \ (P₁ ∪ P₂)
  have hW_open : IsOpen W := (hU₁.inter hU₂).isOpen_diff_finite (hP₁.union hP₂)
  have hzW : z₀ ∈ W := ⟨⟨hz₁.1, hz₂.1⟩, fun h ↦ h.elim hz₁.2 hz₂.2⟩
  have hev : rhpContinuation (fun s ↦ f₁ s + f₂ s) =ᶠ[𝓝 z₀]
      fun s ↦ rhpContinuation f₁ s + rhpContinuation f₂ s := by
    filter_upwards [hW_open.mem_nhds hzW] with w hw
    have hw₁ : HasRhpContinuation f₁ w (g₁ w) :=
      hasRhpContinuation_of_analyticOnNhd hU₁ hP₁ hg₁ heq₁ ⟨hw.1.1, fun h ↦ hw.2 (Or.inl h)⟩
    have hw₂ : HasRhpContinuation f₂ w (g₂ w) :=
      hasRhpContinuation_of_analyticOnNhd hU₂ hP₂ hg₂ heq₂ ⟨hw.1.2, fun h ↦ hw.2 (Or.inr h)⟩
    exact hw₁.rhpContinuation_add hw₂
  exact ((hd₁.add hd₂).congr_of_eventuallyEq hev).deriv

@[simp]
theorem deriv_rhpContinuation_const (c z₀ : ℂ) :
    deriv (rhpContinuation (fun _ ↦ c)) z₀ = 0 := by
  have heq : rhpContinuation (fun _ ↦ c) = fun _ ↦ c := funext (rhpContinuation_const c)
  rw [heq, deriv_const]

/-- Linearity of `deriv (rhpContinuation ·) z₀` under scalar multiplication. -/
theorem HasRhpContinuation.deriv_const_mul {f : ℂ → ℂ} {z₀ v : ℂ} (c : ℂ)
    (h : HasRhpContinuation f z₀ v) :
    deriv (rhpContinuation (fun s ↦ c * f s)) z₀ = c * deriv (rhpContinuation f) z₀ := by
  have hd : HasDerivAt (rhpContinuation f) (deriv (rhpContinuation f) z₀) z₀ :=
    h.differentiableAt.hasDerivAt
  obtain ⟨U, P, M, g, hU, hP, hz₀, hg, heq, -⟩ := h
  have hev : rhpContinuation (fun s ↦ c * f s) =ᶠ[𝓝 z₀] fun s ↦ c * rhpContinuation f s := by
    filter_upwards [(hU.isOpen_diff_finite hP).mem_nhds hz₀] with w hw
    exact (hasRhpContinuation_of_analyticOnNhd hU hP hg heq hw).rhpContinuation_const_mul c
  exact ((hd.const_mul c).congr_of_eventuallyEq hev).deriv

/-- Negation commutes with `deriv (rhpContinuation ·) z₀`. -/
theorem HasRhpContinuation.deriv_neg {f : ℂ → ℂ} {z₀ v : ℂ} (h : HasRhpContinuation f z₀ v) :
    deriv (rhpContinuation (fun s ↦ -f s)) z₀ = -deriv (rhpContinuation f) z₀ := by
  simpa using h.deriv_const_mul (-1 : ℂ)

/-- Subtraction commutes with `deriv (rhpContinuation ·) z₀`. -/
theorem HasRhpContinuation.deriv_sub {f₁ f₂ : ℂ → ℂ} {z₀ v₁ v₂ : ℂ}
    (h₁ : HasRhpContinuation f₁ z₀ v₁) (h₂ : HasRhpContinuation f₂ z₀ v₂) :
    deriv (rhpContinuation (fun s ↦ f₁ s - f₂ s)) z₀ =
      deriv (rhpContinuation f₁) z₀ - deriv (rhpContinuation f₂) z₀ := by
  simpa only [sub_eq_add_neg, h₂.deriv_neg] using h₁.deriv_add h₂.neg

/-- Finite sums commute with `deriv (rhpContinuation ·) z₀`. -/
theorem deriv_rhpContinuation_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    {v : ι → ℂ} (h : ∀ i ∈ S, HasRhpContinuation (f i) z₀ (v i)) :
    deriv (rhpContinuation (fun s ↦ ∑ i ∈ S, f i s)) z₀ =
      ∑ i ∈ S, deriv (rhpContinuation (f i)) z₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : HasRhpContinuation (fun w ↦ ∑ i ∈ s, f i w) z₀ (∑ i ∈ s, v i) :=
      hasRhpContinuation_finset_sum s fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hcongr : deriv (rhpContinuation (fun w ↦ ∑ i ∈ insert a s, f i w)) z₀ =
        deriv (rhpContinuation (fun w ↦ f a w + ∑ i ∈ s, f i w)) z₀ := by
      congr 2
      ext w
      exact Finset.sum_insert ha
    rw [hcongr, (h a (Finset.mem_insert_self a s)).deriv_add hsum,
      ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-! ### Complex-rate Euler Gamma integral and logarithmic integral on `(1, ∞)` -/

/-- For all `w, z ∈ ℂ` with `0 < w.re` and `0 < z.re`, the Euler–Laplace integrand
`t ↦ (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ))` is Bochner integrable on `Set.Ioi (0 : ℝ)`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_Ioi_complex {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ))) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦
      Or.inl (by simpa using ht)).mul (by fun_prop)
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hw hz).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, norm_exp]
  have hre : (-z * (t : ℂ)).re = -(z.re * t) := by simp
  rw [hre]

/-- Complex-rate Euler Gamma integral: for all `w, z ∈ ℂ` with `0 < w.re` and `0 < z.re`,
`∫ t in Set.Ioi 0, (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ)) = z ^ (-w) * Complex.Gamma w`. -/
theorem integral_cpow_mul_exp_neg_mul_Ioi_complex {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ))) =
      z ^ (-w) * Complex.Gamma w := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℂ → ℝ → ℂ := fun s t ↦ (t : ℂ) ^ (w - 1) * Complex.exp (-s * (t : ℂ))
  let F : ℂ → ℂ := fun s ↦ ∫ t : ℝ, K s t ∂μ
  let G : ℂ → ℂ := fun s ↦ s ^ (-w) * Complex.Gamma w
  have hU_open : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (K s) μ := fun s ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦
      Or.inl (by simpa using ht)).mul (by fun_prop)
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re} := by
    intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    let S : Set ℂ := {s : ℂ | z₀.re / 2 < s.re}
    have hS_nhds : S ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz₀_pos)
    let bound : ℝ → ℝ := fun t ↦ t ^ ((w.re + 1) - 1) * Real.exp (-(z₀.re / 2 * t))
    have hbound_int : Integrable bound μ :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (half_pos hz₀_pos)
    have hint₀ : Integrable (K z₀) μ := integrableOn_cpow_mul_exp_neg_mul_Ioi_complex hw hz₀_pos
    let F' : ℂ → ℝ → ℂ := fun s t ↦ -(t : ℂ) ^ w * Complex.exp (-s * (t : ℂ))
    have hmeas' : AEStronglyMeasurable (F' z₀) μ := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦
        Or.inl (by simpa using ht)).neg.mul (by fun_prop)
    have hderiv_le : ∀ᵐ t ∂μ, ∀ s ∈ S, ‖F' s t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s
        (hs : z₀.re / 2 < s.re)
      dsimp only [F', bound]
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht, norm_exp, add_sub_cancel_right]
      have hre : (-s * (t : ℂ)).re = -(s.re * t) := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_pos_of_pos ht w.re).le
    have hderiv : ∀ᵐ t ∂μ, ∀ s ∈ S, HasDerivAt (fun s : ℂ ↦ K s t) (F' s t) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s _
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
      have hlin : HasDerivAt (fun y : ℂ ↦ -y * (t : ℂ)) (-(t : ℂ)) s :=
        (((hasDerivAt_id s).neg).mul_const (t : ℂ)).congr_deriv (by ring)
      refine (hlin.cexp.const_mul ((t : ℂ) ^ (w - 1))).congr_deriv ?_
      dsimp only [F']
      have hpow : (t : ℂ) ^ (w - 1) * (t : ℂ) = (t : ℂ) ^ w := by
        nth_rw 2 [← cpow_one (t : ℂ)]
        rw [← cpow_add _ _ ht_ne, sub_add_cancel]
      linear_combination -Complex.exp (-s * (t : ℂ)) * hpow
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := F') hS_nhds
      (Eventually.of_forall hmeas) hint₀ hmeas' hderiv_le hbound_int
      hderiv).2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 0 < s.re} := fun s hs ↦
    ((differentiableAt_id.cpow_const (Or.inl hs)).mul_const
      (Complex.Gamma w)).differentiableWithinAt
  have hF_anal : AnalyticOnNhd ℂ F {s : ℂ | 0 < s.re} := hF_diff.analyticOnNhd hU_open
  have hG_anal : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} := hG_diff.analyticOnNhd hU_open
  have hreal : ∀ r : ℝ, 0 < r → F r = G r := by
    intro r hr
    dsimp only [F, G, K, μ]
    have hcongr : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (w - 1) * Complex.exp (-(r : ℂ) * (t : ℂ))) =
        ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (w - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
    rw [hcongr, integral_cpow_mul_exp_neg_mul_Ioi hw hr, one_div]
    congr 1
    rw [cpow_neg, inv_cpow_eq_ite]
    have harg : (r : ℂ).arg ≠ Real.pi := by
      rw [arg_ofReal_of_nonneg hr.le]
      exact Real.pi_ne_zero.symm
    simp [harg]
  have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = G s := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
        simpa [Function.comp_def] using (continuous_ofReal.tendsto 1).comp h1
      · simp only [mem_compl_iff, mem_singleton_iff, ← _root_.Complex.ofReal_one,
          _root_.Complex.ofReal_inj]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦ hreal _ (by positivity))
  exact hF_anal.eqOn_of_preconnected_of_frequently_eq hG_anal
    (convex_halfSpace_re_gt 0).isPreconnected (by simp : (1 : ℂ) ∈ {s : ℂ | 0 < s.re}) hfreq hz

private lemma exp_smul_mul_cpow_mul_log_cpow (N : ℝ → ℂ) (w s : ℂ) (t : ℝ) :
    Real.exp t • (N (Real.exp t) * (Real.exp t : ℂ) ^ (-s - 1) *
        (Real.log (Real.exp t) : ℂ) ^ (w - 1)) =
      N (Real.exp t) * Complex.exp (-s * (t : ℂ)) * (t : ℂ) ^ (w - 1) := by
  have hexp_ne : ((Real.exp t : ℝ) : ℂ) ≠ 0 :=
    _root_.Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  have hlog : Complex.log ((Real.exp t : ℝ) : ℂ) = (t : ℂ) := by
    rw [← _root_.Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  have hpow : ((Real.exp t : ℝ) : ℂ) * ((Real.exp t : ℝ) : ℂ) ^ (-s - 1) =
      Complex.exp (-s * (t : ℂ)) := by
    rw [_root_.Complex.cpow_def_of_ne_zero hexp_ne, hlog, _root_.Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    ring
  rw [_root_.Complex.real_smul, Real.log_exp]
  calc
    ((Real.exp t : ℝ) : ℂ) *
        (N (Real.exp t) * ((Real.exp t : ℝ) : ℂ) ^ (-s - 1) * (t : ℂ) ^ (w - 1))
      = N (Real.exp t) * (((Real.exp t : ℝ) : ℂ) * ((Real.exp t : ℝ) : ℂ) ^ (-s - 1)) *
          (t : ℂ) ^ (w - 1) := by ring
    _ = N (Real.exp t) * Complex.exp (-s * (t : ℂ)) * (t : ℂ) ^ (w - 1) := by rw [hpow]

/-- Logarithmic change of variables `u = Real.exp t` for Bochner integrability between
`Set.Ioi (1 : ℝ)` and `Set.Ioi (0 : ℝ)`. -/
theorem integrableOn_mul_cpow_mul_log_cpow_Ioi_one_iff (N : ℝ → ℂ) (w s : ℂ) :
    IntegrableOn (fun u : ℝ ↦ N u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) (Ioi 1) ↔
      IntegrableOn
        (fun t : ℝ ↦ N (Real.exp t) * Complex.exp (-s * (t : ℂ)) * (t : ℂ) ^ (w - 1)) (Ioi 0) := by
  have h := (MeasureTheory.integrableOn_comp_exp_Ioi
    (fun u : ℝ ↦ N u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) 0).symm
  simpa only [Real.exp_zero, exp_smul_mul_cpow_mul_log_cpow] using h

/-- Logarithmic change of variables `u = Real.exp t` equating integrals over `Set.Ioi (1 : ℝ)` and
`Set.Ioi (0 : ℝ)`. -/
theorem integral_mul_cpow_mul_log_cpow_Ioi_one (N : ℝ → ℂ) (w s : ℂ) :
    (∫ u : ℝ in Ioi 1, N u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) =
      ∫ t : ℝ in Ioi 0, N (Real.exp t) * Complex.exp (-s * (t : ℂ)) * (t : ℂ) ^ (w - 1) := by
  have h := (MeasureTheory.integral_comp_exp_Ioi
    (fun u : ℝ ↦ N u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) 0).symm
  simpa only [Real.exp_zero, exp_smul_mul_cpow_mul_log_cpow] using h

/-- For `0 < w.re` and `0 < z.re`, `u ↦ (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ) ^ (w - 1)` is
Bochner integrable on `Set.Ioi (1 : ℝ)`. -/
theorem integrableOn_cpow_mul_log_cpow_Ioi_one {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ) ^ (w - 1)) (Ioi 1) := by
  have h := (integrableOn_mul_cpow_mul_log_cpow_Ioi_one_iff (fun _ ↦ 1) w z).mpr
    ((integrableOn_cpow_mul_exp_neg_mul_Ioi_complex hw hz).congr_fun
      (fun t _ ↦ by ring) measurableSet_Ioi)
  simpa only [one_mul] using h

/-- Logarithmic Euler Gamma integral on `(1, ∞)`: for `0 < w.re` and `0 < z.re`,
`∫ u in Set.Ioi 1, (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ) ^ (w - 1) = z ^ (-w) * Complex.Gamma w`. -/
theorem integral_cpow_mul_log_cpow_Ioi_one {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) :
    (∫ u : ℝ in Ioi 1, (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ) ^ (w - 1)) =
      z ^ (-w) * Complex.Gamma w := by
  have h := integral_mul_cpow_mul_log_cpow_Ioi_one (fun _ ↦ 1) w z
  simp only [one_mul] at h
  rw [h, ← integral_cpow_mul_exp_neg_mul_Ioi_complex hw hz]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-! ### Derivative of the reciprocal Gamma function at `w = 0` -/

/-- If `F : ℂ → ℂ` is continuous at `0`, then `w ↦ (Complex.Gamma w)⁻¹ * F w` has complex
derivative `F 0` at `0`. -/
theorem hasDerivAt_inv_Gamma_mul_zero {F : ℂ → ℂ} (hF : ContinuousAt F 0) :
    HasDerivAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹ * F w) (F 0) 0 := by
  let G : ℂ → ℂ := fun w ↦ (Complex.Gamma (w + 1))⁻¹ * F w
  have hG_cont : ContinuousAt G 0 :=
    ((_root_.Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const (1 : ℂ))).continuous.continuousAt).mul hF
  have hG_zero : G 0 = F 0 := by
    simp [G]
  have heq : (fun w : ℂ ↦ (Complex.Gamma w)⁻¹ * F w) = fun w : ℂ ↦ w * G w := by
    ext w
    rw [_root_.Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, mul_assoc]
  rw [heq, ← hG_zero, hasDerivAt_iff_tendsto_slope_zero]
  refine (hG_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp [inv_mul_cancel_left₀ ht]

/-- The reciprocal Gamma function `w ↦ (Complex.Gamma w)⁻¹` has complex derivative `1` at `0`. -/
theorem hasDerivAt_inv_Gamma_zero : HasDerivAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) 1 0 := by
  simpa using hasDerivAt_inv_Gamma_mul_zero (F := fun _ ↦ (1 : ℂ)) continuousAt_const

/-- Value of `deriv (fun w : ℂ ↦ (Complex.Gamma w)⁻¹ * F w) 0` for `F` continuous at `0`. -/
theorem deriv_inv_Gamma_mul_zero {F : ℂ → ℂ} (hF : ContinuousAt F 0) :
    deriv (fun w : ℂ ↦ (Complex.Gamma w)⁻¹ * F w) 0 = F 0 :=
  (hasDerivAt_inv_Gamma_mul_zero hF).deriv

/-- Value of `deriv (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) 0 = 1`. -/
@[simp]
theorem deriv_inv_Gamma_zero : deriv (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) 0 = 1 :=
  hasDerivAt_inv_Gamma_zero.deriv

end Complex

end Papers.arxiv_1304_2472
