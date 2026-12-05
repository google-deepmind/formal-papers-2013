module

public import Papers.arxiv_1302_6082.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Explicit Minkowski Curve Flow Models, Intended-Domain Witnesses, and Counterexamples

Explicit smooth moving-Frenet curve flows in Minkowski spaces $E_1^2$, $E_1^3$, and $E_1^4$,
including genuinely non-congruent evolving curves with strictly positive time-varying curvatures
for both causal characters as well as explicit counterexamples to printed formulas in Önder Gökmen
Yıldız and Murat Tosun, *A Note on Inextensible Flows of Curves in $E_1^n$*, `arXiv:1302.6082v1`:

1. **Non-congruent 4D evolving timelike bi-helix (`evolvingBiHelix4`)**: unit-speed timelike curve
   flow in $E_1^4$ on $[0, 1] \times [0, 1)$ with strictly positive curvatures `k 0`, `k 1`, `k 2`
   and strictly positive time derivative `∂_t k 0 > 0`.
2. **Non-congruent 3D evolving spacelike helix (`spacelikeHelixFlow3`)**: unit-speed spacelike curve
   flow in $E_1^3$ on $[0, 1] \times [0, 1)$ with strictly positive curvatures `k 0`, `k 1` and
   strictly positive time derivatives `∂_t k 0 > 0` and `∂_t k 1 > 0`.
3. **Counterexamples to printed statements in `arXiv:1302.6082v1`**:
   - `exists_counterexample_printed_lemma_3_3`: timelike hyperbola dilation in $E_1^2$ refuting the
     printed speed-variation equation `(3.3)`.
   - `exists_counterexample_printed_lemma_3_5`: Lorentz-boosted unit-speed spacelike helix in
     $E_1^3$ refuting the printed frame-evolution equation without causal signs on $\Psi_{kj}$.
   - `exists_counterexample_printed_thm_3_6_first`, `..._second`, `..._third`: translating,
     spatially rotating, and Lorentz-boosted unit-speed timelike bi-helices in $E_1^4$ refuting the
     first three printed curvature-evolution PDEs.
   - `exists_counterexample_printed_thm_3_6_fourth`: non-congruent evolving unit-speed timelike
     helix in $E_1^3$ refuting the fourth printed curvature-evolution PDE.

## Main declarations

- `Papers.arxiv_1302_6082.evolvingBiHelixSign4`, `Papers.arxiv_1302_6082.evolvingBiHelixRad4`,
  `Papers.arxiv_1302_6082.evolvingBiHelixCurve4`, `Papers.arxiv_1302_6082.evolvingBiHelixFrame4`,
  `Papers.arxiv_1302_6082.evolvingBiHelixCurv4`, `Papers.arxiv_1302_6082.evolvingBiHelixSpeed4`,
  `Papers.arxiv_1302_6082.isSmoothFrenetFlowOn_evolvingBiHelix4`,
  `Papers.arxiv_1302_6082.isInextensibleFlowOn_evolvingBiHelix4`,
  `Papers.arxiv_1302_6082.flowSpeed_evolvingBiHelix4`,
  `Papers.arxiv_1302_6082.evolvingBiHelixCurv4_pos`,
  `Papers.arxiv_1302_6082.deriv_t_evolvingBiHelixCurv4_zero_pos`
- `Papers.arxiv_1302_6082.spacelikeHelixSign3`, `Papers.arxiv_1302_6082.spacelikeHelixCurve3`,
  `Papers.arxiv_1302_6082.spacelikeHelixFrame3`, `Papers.arxiv_1302_6082.spacelikeHelixCurv3`,
  `Papers.arxiv_1302_6082.spacelikeHelixSpeed3`,
  `Papers.arxiv_1302_6082.isSmoothFrenetFlowOn_spacelikeHelixFlow3`,
  `Papers.arxiv_1302_6082.isInextensibleFlowOn_spacelikeHelixFlow3`,
  `Papers.arxiv_1302_6082.flowSpeed_spacelikeHelixFlow3`,
  `Papers.arxiv_1302_6082.spacelikeHelixCurv3_pos`,
  `Papers.arxiv_1302_6082.deriv_t_spacelikeHelixCurv3_zero_pos`,
  `Papers.arxiv_1302_6082.deriv_t_spacelikeHelixCurv3_one_pos`
- `Papers.arxiv_1302_6082.exists_counterexample_printed_lemma_3_3`,
  `Papers.arxiv_1302_6082.exists_counterexample_printed_lemma_3_5`,
  `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_first`,
  `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_second`,
  `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_third`,
  `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_fourth`

## Source correspondence

- `arXiv:1302.6082v1`, Section 3 (`main.tex`, lines 150–224 and 287–302): intended-domain
  smooth inextensible Frenet flows (`Papers.arxiv_1302_6082.evolvingBiHelixCurve4`,
  `Papers.arxiv_1302_6082.spacelikeHelixCurve3`).
- `arXiv:1302.6082v1`, Section 3, Lemma 3.3, Eq. `(3.3)` (`main.tex`, lines 227–284):
  `Papers.arxiv_1302_6082.exists_counterexample_printed_lemma_3_3`.
- `arXiv:1302.6082v1`, Section 3, Lemma 3.5 (`main.tex`, lines 335–366):
  `Papers.arxiv_1302_6082.exists_counterexample_printed_lemma_3_5`.
- `arXiv:1302.6082v1`, Section 3, Theorem 3.6 (`main.tex`, lines 443–468):
  `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_first`,
  `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_second`,
  `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_third`,
  `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_fourth`.

## Formalization notes

1. In `arXiv:1302.6082v1`, Lemma 3.3, Eq. `(3.3)` (`main.tex`, lines 237–239), the derivation
   uses $v^2 = \langle \alpha_u, \alpha_u \rangle$ instead of $\varepsilon_0 v^2 =
   \langle \alpha_u, \alpha_u \rangle$, reversing the sign on timelike curves ($\varepsilon_0 = -1$)
   (`Papers.arxiv_1302_6082.exists_counterexample_printed_lemma_3_3`).
2. In `arXiv:1302.6082v1`, Lemma 3.5 (`main.tex`, lines 348–366), expanding $\partial_t V_j$ in
   the pseudo-orthonormal frame $\{V_1, \dots, V_n\}$ omits the causal sign factors
   $\varepsilon_{k-1}$ in front of $\Psi_{kj} V_k$
   (`Papers.arxiv_1302_6082.exists_counterexample_printed_lemma_3_5`).
3. In `arXiv:1302.6082v1`, Theorem 3.6 (`main.tex`, lines 452–466), all four printed curvature
   evolution equations reflect sign discrepancies and omitted connection terms:
   the $k_1$ equation reverses the sign on $+\varepsilon_1 \varepsilon_3 f_4 k_2 k_3$
   (printed as $-\varepsilon_1 \varepsilon_3 f_4 k_2 k_3$,
   `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_first`), the interior $k_{i-1}$
   equation omits the $+\varepsilon_{i-1}\Psi_{(i-1)(i+1)} k_i$ coupling and carries an unadjusted
   causal prefactor (`..._second`), the interior $k_i$ equation omits the
   $+\varepsilon_{i-2}\varepsilon_{i-1}\varepsilon_i \Psi_{(i+1)(i-1)} k_{i-1}$ coupling and
   carries unadjusted causal prefactors (`..._third`), and the terminal $k_{n-1}$ equation
   carries unadjusted causal prefactors ($-\varepsilon_{n-2}\varepsilon_{n-1}$ in place of
   $-\varepsilon_{n-1}$ and $-\varepsilon_{n-3}\varepsilon_{n-2}\varepsilon_{n-1}$,
   `..._fourth`).
-/

@[expose] public section

open scoped BigOperators Topology

namespace Papers.arxiv_1302_6082

open PseudoEuclidean

/-! ### 1. General Calculus, Frame, and Isometric-Flow Helpers -/

section Helpers

private lemma cosh_sq_eq (x : ℝ) : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma cosh_pow_three (x : ℝ) :
    Real.cosh x ^ 3 = (1 + Real.sinh x ^ 2) * Real.cosh x := by
  rw [pow_succ', cosh_sq_eq]; ring

private lemma cos_sq_eq (x : ℝ) : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
  linarith [Real.cos_sq_add_sin_sq x]

private lemma hasDerivAt_cosh_add_one (t : ℝ) :
    HasDerivAt (fun t' ↦ Real.cosh (t' + 1)) (Real.sinh (t + 1)) t := by
  have h := (Real.hasDerivAt_cosh (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
  rw [Function.comp_def] at h
  simpa only [id_eq, mul_one] using h

private lemma hasDerivAt_sinh_add_one (t : ℝ) :
    HasDerivAt (fun t' ↦ Real.sinh (t' + 1)) (Real.cosh (t + 1)) t := by
  have h := (Real.hasDerivAt_sinh (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
  rw [Function.comp_def] at h
  simpa only [id_eq, mul_one] using h

private lemma hasDerivAt_vec2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s]) ![d₀, d₁] x := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁]

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s]) ![d₀, d₁, d₂] x := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁, h₂]

private lemma hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x)
    (h₂ : HasDerivAt f₂ d₂ x) (h₃ : HasDerivAt f₃ d₃ x) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s, f₃ s]) ![d₀, d₁, d₂, d₃] x := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁, h₂, h₃]

private lemma contDiff_vec2 {f₀ f₁ : ℝ × ℝ → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ![f₀ p, f₁ p]) := by
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁]

private lemma contDiff_vec3 {f₀ f₁ f₂ : ℝ × ℝ → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) (h₂ : ContDiff ℝ ⊤ f₂) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ![f₀ p, f₁ p, f₂ p]) := by
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁, h₂]

private lemma contDiff_vec4 {f₀ f₁ f₂ f₃ : ℝ × ℝ → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁)
    (h₂ : ContDiff ℝ ⊤ f₂) (h₃ : ContDiff ℝ ⊤ f₃) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ![f₀ p, f₁ p, f₂ p, f₃ p]) := by
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁, h₂, h₃]

private lemma linearMap_eq_sum_single {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (Y : Fin n → ℝ) : L Y = ∑ a : Fin n, Y a • L (Pi.single a 1) := by
  have hY : Y = ∑ a : Fin n, Y a • Pi.single a (1 : ℝ) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hY, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ map_smul L (Y a) (Pi.single a 1)

private lemma hasDerivAt_linearMap {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {X : ℝ → Fin n → ℝ} {X' : Fin n → ℝ} {s : ℝ} (hX : HasDerivAt X X' s) :
    HasDerivAt (fun τ ↦ L (X τ)) (L X') s := by
  have hX_c : ∀ a : Fin n, HasDerivAt (fun τ ↦ X τ a) (X' a) s := hasDerivAt_pi.mp hX
  have hsum : HasDerivAt (fun τ ↦ ∑ a : Fin n, X τ a • L (Pi.single a 1))
      (∑ a : Fin n, X' a • L (Pi.single a 1)) s :=
    HasDerivAt.fun_sum fun a _ ↦ (hX_c a).smul_const (L (Pi.single a 1))
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    linearMap_eq_sum_single L (X τ))).congr_deriv (linearMap_eq_sum_single L X').symm

private lemma contDiff_linearMap_apply {n : ℕ}
    {L : ℝ → (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {X : ℝ → Fin n → ℝ}
    (hL : ∀ v, ContDiff ℝ ⊤ (fun t ↦ L t v)) (hX : ContDiff ℝ ⊤ X) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ L p.2 (X p.1)) := by
  have hsum : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ ∑ a : Fin n, X p.1 a • L p.2 (Pi.single a 1)) :=
    ContDiff.sum fun a _ ↦
      ((contDiff_pi.mp hX a).comp contDiff_fst).smul ((hL (Pi.single a 1)).comp contDiff_snd)
  have hfun : (fun p : ℝ × ℝ ↦ L p.2 (X p.1)) =
      fun p : ℝ × ℝ ↦ ∑ a : Fin n, X p.1 a • L p.2 (Pi.single a 1) :=
    funext fun p ↦ linearMap_eq_sum_single (L p.2) (X p.1)
  rwa [hfun]

private lemma contDiffAt_minkowski1Inner {m : ℕ} {A B : ℝ × ℝ → Fin (m + 1) → ℝ} {p : ℝ × ℝ}
    (hA : ContDiffAt ℝ ⊤ A p) (hB : ContDiffAt ℝ ⊤ B p) :
    ContDiffAt ℝ ⊤ (fun q ↦ minkowski1Inner (A q) (B q)) p := by
  have hAc : ∀ i : Fin (m + 1), ContDiffAt ℝ ⊤ (fun q ↦ A q i) p := contDiffAt_pi.mp hA
  have hBc : ∀ i : Fin (m + 1), ContDiffAt ℝ ⊤ (fun q ↦ B q i) p := contDiffAt_pi.mp hB
  have hfun : (fun q ↦ minkowski1Inner (A q) (B q)) =
      fun q ↦ -(A q 0) * B q 0 + ∑ i : Fin m, A q i.succ * B q i.succ := by
    ext q; exact minkowski1Inner_succ (A q) (B q)
  rw [hfun]
  exact (((hAc 0).neg).mul (hBc 0)).add (ContDiffAt.sum fun i _ ↦ (hAc i.succ).mul (hBc i.succ))

private lemma isSmoothFrenetFlowOn_of_unitFrenet {m : ℕ} {ε : Fin (m + 2) → ℝ}
    {α : ℝ → ℝ → Fin (m + 2) → ℝ} {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ}
    {k : Fin (m + 1) → ℝ → ℝ → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w : ℝ}
    (hunit : ∀ s t : ℝ,
      HasUnitFrenetFrameAt ε (fun s' ↦ α s' t) (fun s' ↦ V s' t) (fun j s' ↦ k j s' t) s)
    (hflow : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
      HasDerivAt (fun t' ↦ α s t') (∑ i : Fin (m + 2), f i s t • V s t i) t)
    (hα : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, ContDiffAt ℝ ⊤ (Function.uncurry α) (s, t))
    (hV : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, ∀ i : Fin (m + 2),
      ContDiffAt ℝ ⊤ (Function.uncurry fun s' t' ↦ V s' t' i) (s, t))
    (hk : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, ∀ j : Fin (m + 1),
      ContDiffAt ℝ ⊤ (Function.uncurry (k j)) (s, t))
    (hf : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, ∀ i : Fin (m + 2),
      ContDiffAt ℝ ⊤ (Function.uncurry (f i)) (s, t)) :
    IsSmoothFrenetFlowOn ε α V k f l w ∧
      IsInextensibleFlowOn α l w ∧
      (∀ s t : ℝ, flowSpeed α s t = 1) := by
  have hspd : ∀ s t : ℝ, flowSpeed α s t = 1 := fun s t ↦ by
    rw [flowSpeed_def]; exact (hunit s t).minkowski1Norm_deriv_eq_one
  refine ⟨?_, ?_, hspd⟩
  · rw [isSmoothFrenetFlowOn_iff]
    refine ⟨fun t _ s _ ↦ (hunit s t).hasFrenetFrameAt, ?_,
      fun s hs t ht ↦ ⟨hα s hs t ht, hV s hs t ht, hk s hs t ht, hf s hs t ht⟩⟩
    rw [isCurveFlowOn_iff]; exact hflow
  · rw [isInextensibleFlowOn_iff]
    intro s _ t _
    have hconst : (fun t' ↦ flowSpeed α s t') = fun _ ↦ (1 : ℝ) := funext (hspd s)
    rw [hconst, deriv_const]

private lemma isometricFlow_props {m : ℕ} {ε : Fin (m + 2) → ℝ}
    {α₀ : ℝ → Fin (m + 2) → ℝ} {V₀ : ℝ → Fin (m + 2) → Fin (m + 2) → ℝ}
    {k₀ : Fin (m + 1) → ℝ → ℝ}
    (L : ℝ → (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 2) → ℝ))
    (c : ℝ → Fin (m + 2) → ℝ)
    (hunit₀ : ∀ s : ℝ, HasUnitFrenetFrameAt ε α₀ V₀ k₀ s)
    (hα₀ : ContDiff ℝ ⊤ α₀)
    (hV₀ : ∀ i : Fin (m + 2), ContDiff ℝ ⊤ (fun s ↦ V₀ s i))
    (hk₀ : ∀ j : Fin (m + 1), ContDiff ℝ ⊤ (k₀ j))
    (hL_iso : ∀ t X Y, minkowski1Inner (L t X) (L t Y) = minkowski1Inner X Y)
    (hL_sm : ∀ v, ContDiff ℝ ⊤ (fun t ↦ L t v))
    (hc : ContDiff ℝ ⊤ c)
    (l w : ℝ) :
    let α : ℝ → ℝ → Fin (m + 2) → ℝ := fun s t ↦ L t (α₀ s) + c t
    let V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ := fun s t i ↦ L t (V₀ s i)
    let k : Fin (m + 1) → ℝ → ℝ → ℝ := fun j s _ ↦ k₀ j s
    let f : Fin (m + 2) → ℝ → ℝ → ℝ :=
      fun i s t ↦ ε i * minkowski1Inner (deriv (fun t' ↦ α s t') t) (V s t i)
    IsSmoothFrenetFlowOn ε α V k f l w ∧
      IsInextensibleFlowOn α l w ∧
      (∀ s t : ℝ, flowSpeed α s t = 1) ∧
      (∀ j : Fin (m + 1), ∀ s t : ℝ, deriv (fun t' ↦ k j s t') t = 0) := by
  intro α V k f
  have hframe : ∀ s t : ℝ, IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V s t) := fun s t ↦ by
    rw [isPseudoOrthonormalFrame_iff]
    refine ⟨(hunit₀ s).isCausalSignVec, fun a b ↦ ?_⟩
    rw [← minkowski1Inner_def, show V s t a = L t (V₀ s a) from rfl,
      show V s t b = L t (V₀ s b) from rfl, hL_iso t (V₀ s a) (V₀ s b), minkowski1Inner_def]
    exact (hunit₀ s).isPseudoOrthonormalFrame.signedInner_eq a b
  have hunit : ∀ s t : ℝ,
      HasUnitFrenetFrameAt ε (fun s' ↦ α s' t) (fun s' ↦ V s' t) (fun j s' ↦ k j s' t) s :=
    fun s t ↦ by
      rw [hasUnitFrenetFrameAt_iff]
      refine ⟨hframe s t, ?_, ?_, fun j ↦ ?_, ?_⟩
      · exact (hasDerivAt_linearMap (L t) (hunit₀ s).hasDerivAt_curve).add_const (c t)
      · have h := hasDerivAt_linearMap (L t) (hunit₀ s).hasDerivAt_zero; rwa [map_smul] at h
      · have h := hasDerivAt_linearMap (L t) ((hunit₀ s).hasDerivAt_interior j)
        rwa [map_add, map_smul, map_smul] at h
      · have h := hasDerivAt_linearMap (L t) (hunit₀ s).hasDerivAt_last; rwa [map_smul] at h
  have hα_cd : ContDiff ℝ ⊤ (Function.uncurry α) :=
    (contDiff_linearMap_apply hL_sm hα₀).add (hc.comp contDiff_snd)
  have hV_cd : ∀ i : Fin (m + 2), ContDiff ℝ ⊤ (Function.uncurry fun s t ↦ V s t i) := fun i ↦
    contDiff_linearMap_apply hL_sm (hV₀ i)
  have hflow : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
      HasDerivAt (fun t' ↦ α s t') (∑ i : Fin (m + 2), f i s t • V s t i) t := fun s _ t _ ↦ by
    have hdiff : DifferentiableAt ℝ (fun t' ↦ α s t') t :=
      differentiableAt_t_of_contDiffAt hα_cd.contDiffAt
    have hexp := eq_sum_dualOneForm_smul (isCausalSignVec_singleTimelikeSign 0) (hframe s t)
      (deriv (fun t' ↦ α s t') t)
    have hsum : deriv (fun t' ↦ α s t') t = ∑ i : Fin (m + 2), f i s t • V s t i := by
      conv_lhs => rw [hexp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dualOneForm_apply, ← minkowski1Inner_def]
    exact hdiff.hasDerivAt.congr_deriv hsum
  obtain ⟨hsmooth, hinext, hspd⟩ := isSmoothFrenetFlowOn_of_unitFrenet hunit hflow
    (fun _ _ _ _ ↦ hα_cd.contDiffAt) (fun _ _ _ _ i ↦ (hV_cd i).contDiffAt)
    (fun _ _ _ _ j ↦ ((hk₀ j).comp contDiff_fst).contDiffAt)
    (fun _ _ _ _ i ↦ contDiffAt_const.mul
      (contDiffAt_minkowski1Inner (contDiffAt_deriv_t hα_cd.contDiffAt) (hV_cd i).contDiffAt))
  exact ⟨hsmooth, hinext, hspd, fun j s t ↦ deriv_const t (k₀ j s)⟩

private noncomputable def planeRotLM {n : ℕ} [NeZero n] (e₁ e₂ : Fin n → ℝ) (t : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun X := X +
    ((Real.cos t - 1) * minkowski1Inner X e₁ - Real.sin t * minkowski1Inner X e₂) • e₁ +
    (Real.sin t * minkowski1Inner X e₁ + (Real.cos t - 1) * minkowski1Inner X e₂) • e₂
  map_add' X Y := by
    ext i; simp only [minkowski1Inner_add_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' r X := by
    ext i
    simp only [minkowski1Inner_smul_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring

private lemma minkowski1Inner_planeRotLM {m : ℕ} {e₁ e₂ : Fin (m + 1) → ℝ}
    (h11 : minkowski1Inner e₁ e₁ = 1) (h22 : minkowski1Inner e₂ e₂ = 1)
    (h12 : minkowski1Inner e₁ e₂ = 0) (t : ℝ) (X Y : Fin (m + 1) → ℝ) :
    minkowski1Inner (planeRotLM e₁ e₂ t X) (planeRotLM e₁ e₂ t Y) = minkowski1Inner X Y := by
  have h21 : minkowski1Inner e₂ e₁ = 0 := by rw [minkowski1Inner_comm, h12]
  dsimp only [planeRotLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [minkowski1Inner_add_left, minkowski1Inner_add_right,
    minkowski1Inner_smul_left, minkowski1Inner_smul_right, h11, h22, h12, h21]
  rw [minkowski1Inner_comm e₁ Y, minkowski1Inner_comm e₂ Y]
  set a₁ := minkowski1Inner X e₁; set a₂ := minkowski1Inner X e₂
  set b₁ := minkowski1Inner Y e₁; set b₂ := minkowski1Inner Y e₂
  linear_combination (a₁ * b₁ + a₂ * b₂) * Real.cos_sq_add_sin_sq t

private lemma contDiff_planeRotLM {n : ℕ} [NeZero n] (e₁ e₂ v : Fin n → ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ planeRotLM e₁ e₂ t v) := by
  dsimp only [planeRotLM, LinearMap.coe_mk, AddHom.coe_mk]
  exact (contDiff_const.add
    ((((Real.contDiff_cos.sub contDiff_const).mul contDiff_const).sub
      (Real.contDiff_sin.mul contDiff_const)).smul contDiff_const)).add
    (((Real.contDiff_sin.mul contDiff_const).add
      ((Real.contDiff_cos.sub contDiff_const).mul contDiff_const)).smul contDiff_const)

private lemma hasDerivAt_planeRotLM_zero {n : ℕ} [NeZero n] (e₁ e₂ X : Fin n → ℝ) :
    HasDerivAt (fun t ↦ planeRotLM e₁ e₂ t X)
      ((-minkowski1Inner X e₂) • e₁ + minkowski1Inner X e₁ • e₂) 0 := by
  dsimp only [planeRotLM, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 := (((Real.hasDerivAt_cos 0).sub_const 1).mul_const (minkowski1Inner X e₁)).sub
    ((Real.hasDerivAt_sin 0).mul_const (minkowski1Inner X e₂))
  have h2 := ((Real.hasDerivAt_sin 0).mul_const (minkowski1Inner X e₁)).add
    (((Real.hasDerivAt_cos 0).sub_const 1).mul_const (minkowski1Inner X e₂))
  have h := ((hasDerivAt_const 0 X).fun_add (h1.smul_const e₁)).fun_add (h2.smul_const e₂)
  exact h.congr_deriv (by simp)

private noncomputable def planeBoostLM {n : ℕ} [NeZero n] (e₀ e₁ : Fin n → ℝ) (t : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun X := X +
    (-(Real.cosh t - 1) * minkowski1Inner X e₀ + Real.sinh t * minkowski1Inner X e₁) • e₀ +
    (-Real.sinh t * minkowski1Inner X e₀ + (Real.cosh t - 1) * minkowski1Inner X e₁) • e₁
  map_add' X Y := by
    ext i; simp only [minkowski1Inner_add_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' r X := by
    ext i
    simp only [minkowski1Inner_smul_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring

private lemma minkowski1Inner_planeBoostLM {m : ℕ} {e₀ e₁ : Fin (m + 1) → ℝ}
    (h00 : minkowski1Inner e₀ e₀ = -1) (h11 : minkowski1Inner e₁ e₁ = 1)
    (h01 : minkowski1Inner e₀ e₁ = 0) (t : ℝ) (X Y : Fin (m + 1) → ℝ) :
    minkowski1Inner (planeBoostLM e₀ e₁ t X) (planeBoostLM e₀ e₁ t Y) = minkowski1Inner X Y := by
  have h10 : minkowski1Inner e₁ e₀ = 0 := by rw [minkowski1Inner_comm, h01]
  dsimp only [planeBoostLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [minkowski1Inner_add_left, minkowski1Inner_add_right,
    minkowski1Inner_smul_left, minkowski1Inner_smul_right, h00, h11, h01, h10]
  rw [minkowski1Inner_comm e₀ Y, minkowski1Inner_comm e₁ Y]
  set a₀ := minkowski1Inner X e₀; set a₁ := minkowski1Inner X e₁
  set b₀ := minkowski1Inner Y e₀; set b₁ := minkowski1Inner Y e₁
  linear_combination (-a₀ * b₀ + a₁ * b₁) * Real.cosh_sq_sub_sinh_sq t

private lemma contDiff_planeBoostLM {n : ℕ} [NeZero n] (e₀ e₁ v : Fin n → ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ planeBoostLM e₀ e₁ t v) := by
  dsimp only [planeBoostLM, LinearMap.coe_mk, AddHom.coe_mk]
  exact (contDiff_const.add
    ((((Real.contDiff_cosh.sub contDiff_const).neg.mul contDiff_const).add
      (Real.contDiff_sinh.mul contDiff_const)).smul contDiff_const)).add
    (((Real.contDiff_sinh.neg.mul contDiff_const).add
      ((Real.contDiff_cosh.sub contDiff_const).mul contDiff_const)).smul contDiff_const)

private lemma hasDerivAt_planeBoostLM_zero {n : ℕ} [NeZero n] (e₀ e₁ X : Fin n → ℝ) :
    HasDerivAt (fun t ↦ planeBoostLM e₀ e₁ t X)
      (minkowski1Inner X e₁ • e₀ + (-minkowski1Inner X e₀) • e₁) 0 := by
  dsimp only [planeBoostLM, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 := (((Real.hasDerivAt_cosh 0).sub_const 1).neg.mul_const (minkowski1Inner X e₀)).add
    ((Real.hasDerivAt_sinh 0).mul_const (minkowski1Inner X e₁))
  have h2 := ((Real.hasDerivAt_sinh 0).neg.mul_const (minkowski1Inner X e₀)).add
    (((Real.hasDerivAt_cosh 0).sub_const 1).mul_const (minkowski1Inner X e₁))
  have h := ((hasDerivAt_const 0 X).fun_add (h1.smul_const e₀)).fun_add (h2.smul_const e₁)
  exact h.congr_deriv (by simp)

end Helpers

/-! ### 2. Non-Congruent Intended-Domain Evolving Curve Flows -/

section EvolvingBiHelix4

/-- Signature vector `![-1, 1, 1, 1]` for the evolving timelike bi-helix in $E_1^4$. -/
def evolvingBiHelixSign4 : Fin 4 → ℝ := ![-1, 1, 1, 1]

theorem evolvingBiHelixSign4_def : evolvingBiHelixSign4 = ![-1, 1, 1, 1] := rfl

/-- Radial scale factor `√(cosh (t + 1) ^ 2 + sinh (t + 1) ^ 2)` for the 4D evolving timelike
bi-helix. -/
noncomputable def evolvingBiHelixRad4 (t : ℝ) : ℝ :=
  Real.sqrt (Real.cosh (t + 1) ^ 2 + Real.sinh (t + 1) ^ 2)

theorem evolvingBiHelixRad4_def (t : ℝ) :
    evolvingBiHelixRad4 t = Real.sqrt (Real.cosh (t + 1) ^ 2 + Real.sinh (t + 1) ^ 2) := rfl

private lemma evolvingBiHelixRad4_pos (t : ℝ) : 0 < evolvingBiHelixRad4 t := by
  rw [evolvingBiHelixRad4_def, Real.sqrt_pos]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.cosh_pos (t + 1))) (sq_nonneg _)

private lemma evolvingBiHelixRad4_sq (t : ℝ) :
    evolvingBiHelixRad4 t ^ 2 = Real.cosh (t + 1) ^ 2 + Real.sinh (t + 1) ^ 2 := by
  rw [evolvingBiHelixRad4_def, Real.sq_sqrt (by positivity)]

private lemma contDiff_evolvingBiHelixRad4 : ContDiff ℝ ⊤ evolvingBiHelixRad4 := by
  have hch : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cosh (t + 1)) :=
    Real.contDiff_cosh.comp (contDiff_id.add contDiff_const)
  have hsh : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.sinh (t + 1)) :=
    Real.contDiff_sinh.comp (contDiff_id.add contDiff_const)
  exact ((hch.pow 2).add (hsh.pow 2)).sqrt fun t ↦
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.cosh_pos (t + 1))) (sq_nonneg _)).ne'

/-- Smooth unit-speed timelike evolving bi-helix in $E_1^4$:
`(cosh (t + 1) * sinh s, cosh (t + 1) * cosh s, sinh (t + 1) * cos s, sinh (t + 1) * sin s)`. -/
noncomputable def evolvingBiHelixCurve4 (s t : ℝ) : Fin 4 → ℝ :=
  ![Real.cosh (t + 1) * Real.sinh s, Real.cosh (t + 1) * Real.cosh s,
    Real.sinh (t + 1) * Real.cos s, Real.sinh (t + 1) * Real.sin s]

theorem evolvingBiHelixCurve4_def (s t : ℝ) :
    evolvingBiHelixCurve4 s t =
      ![Real.cosh (t + 1) * Real.sinh s, Real.cosh (t + 1) * Real.cosh s,
        Real.sinh (t + 1) * Real.cos s, Real.sinh (t + 1) * Real.sin s] := rfl

/-- Moving pseudo-orthonormal Frenet frame along
`Papers.arxiv_1302_6082.evolvingBiHelixCurve4`. -/
noncomputable def evolvingBiHelixFrame4 (s t : ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  match i with
  | 0 => ![Real.cosh (t + 1) * Real.cosh s, Real.cosh (t + 1) * Real.sinh s,
      -(Real.sinh (t + 1) * Real.sin s), Real.sinh (t + 1) * Real.cos s]
  | 1 => (evolvingBiHelixRad4 t)⁻¹ •
      ![Real.cosh (t + 1) * Real.sinh s, Real.cosh (t + 1) * Real.cosh s,
        -(Real.sinh (t + 1) * Real.cos s), -(Real.sinh (t + 1) * Real.sin s)]
  | 2 => ![-(Real.sinh (t + 1) * Real.cosh s), -(Real.sinh (t + 1) * Real.sinh s),
      Real.cosh (t + 1) * Real.sin s, -(Real.cosh (t + 1) * Real.cos s)]
  | 3 => (evolvingBiHelixRad4 t)⁻¹ •
      ![Real.sinh (t + 1) * Real.sinh s, Real.sinh (t + 1) * Real.cosh s,
        Real.cosh (t + 1) * Real.cos s, Real.cosh (t + 1) * Real.sin s]

theorem evolvingBiHelixFrame4_def (s t : ℝ) (i : Fin 4) :
    evolvingBiHelixFrame4 s t i = match i with
      | 0 => ![Real.cosh (t + 1) * Real.cosh s, Real.cosh (t + 1) * Real.sinh s,
          -(Real.sinh (t + 1) * Real.sin s), Real.sinh (t + 1) * Real.cos s]
      | 1 => (evolvingBiHelixRad4 t)⁻¹ •
          ![Real.cosh (t + 1) * Real.sinh s, Real.cosh (t + 1) * Real.cosh s,
            -(Real.sinh (t + 1) * Real.cos s), -(Real.sinh (t + 1) * Real.sin s)]
      | 2 => ![-(Real.sinh (t + 1) * Real.cosh s), -(Real.sinh (t + 1) * Real.sinh s),
          Real.cosh (t + 1) * Real.sin s, -(Real.cosh (t + 1) * Real.cos s)]
      | 3 => (evolvingBiHelixRad4 t)⁻¹ •
          ![Real.sinh (t + 1) * Real.sinh s, Real.sinh (t + 1) * Real.cosh s,
            Real.cosh (t + 1) * Real.cos s, Real.cosh (t + 1) * Real.sin s] := rfl

/-- Time-varying Frenet curvatures `(k₀, k₁, k₂)` along
`Papers.arxiv_1302_6082.evolvingBiHelixCurve4`. -/
noncomputable def evolvingBiHelixCurv4 (j : Fin 3) (_ t : ℝ) : ℝ :=
  match j with
  | 0 => evolvingBiHelixRad4 t
  | 1 => 2 * Real.cosh (t + 1) * Real.sinh (t + 1) / evolvingBiHelixRad4 t
  | 2 => (evolvingBiHelixRad4 t)⁻¹

theorem evolvingBiHelixCurv4_def (j : Fin 3) (s t : ℝ) :
    evolvingBiHelixCurv4 j s t = match j with
      | 0 => evolvingBiHelixRad4 t
      | 1 => 2 * Real.cosh (t + 1) * Real.sinh (t + 1) / evolvingBiHelixRad4 t
      | 2 => (evolvingBiHelixRad4 t)⁻¹ := rfl

/-- Normal evolution scalar speeds `f i` for `Papers.arxiv_1302_6082.evolvingBiHelixCurve4`,
supported solely on the third normal leg `i = 3`. -/
noncomputable def evolvingBiHelixSpeed4 (i : Fin 4) (_ t : ℝ) : ℝ :=
  match i with
  | 3 => evolvingBiHelixRad4 t
  | _ => 0

theorem evolvingBiHelixSpeed4_def (i : Fin 4) (s t : ℝ) :
    evolvingBiHelixSpeed4 i s t = match i with
      | 3 => evolvingBiHelixRad4 t
      | _ => 0 := rfl

private lemma evolvingBiHelix4_frame_orthonormal (s t : ℝ) :
    IsPseudoOrthonormalFrame (singleTimelikeSign 0) evolvingBiHelixSign4
      (evolvingBiHelixFrame4 s t) := by
  rw [isPseudoOrthonormalFrame_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp [evolvingBiHelixSign4_def], fun a b ↦ ?_⟩
  have hr_ne : evolvingBiHelixRad4 t ≠ 0 := (evolvingBiHelixRad4_pos t).ne'
  have hrsq := evolvingBiHelixRad4_sq t
  rw [← minkowski1Inner_def]
  fin_cases a <;> fin_cases b <;>
    simp [evolvingBiHelixFrame4_def, evolvingBiHelixSign4_def, minkowski1Inner_succ,
      Fin.sum_univ_three] <;>
    field_simp [hr_ne] <;> (try simp only [hrsq]) <;> ring_nf <;>
    simp only [cosh_sq_eq, cos_sq_eq] <;> ring

private lemma evolvingBiHelix4_unitFrenet (s t : ℝ) :
    HasUnitFrenetFrameAt evolvingBiHelixSign4 (fun s' ↦ evolvingBiHelixCurve4 s' t)
      (fun s' ↦ evolvingBiHelixFrame4 s' t) (fun j s' ↦ evolvingBiHelixCurv4 j s' t) s := by
  rw [hasUnitFrenetFrameAt_iff]
  have hr_ne : evolvingBiHelixRad4 t ≠ 0 := (evolvingBiHelixRad4_pos t).ne'
  have hrsq := evolvingBiHelixRad4_sq t
  refine ⟨evolvingBiHelix4_frame_orthonormal s t, ?_, ?_, fun j ↦ ?_, ?_⟩
  · exact hasDerivAt_vec4
      ((Real.hasDerivAt_sinh s).const_mul (Real.cosh (t + 1)))
      ((Real.hasDerivAt_cosh s).const_mul (Real.cosh (t + 1)))
      (((Real.hasDerivAt_cos s).const_mul (Real.sinh (t + 1))).congr_deriv (mul_neg _ _))
      ((Real.hasDerivAt_sin s).const_mul (Real.sinh (t + 1)))
  · refine (hasDerivAt_vec4
      ((Real.hasDerivAt_cosh s).const_mul _) ((Real.hasDerivAt_sinh s).const_mul _)
      ((Real.hasDerivAt_sin s).const_mul _).neg ((Real.hasDerivAt_cos s).const_mul _)).congr_deriv
      ?_
    ext i; fin_cases i <;>
      simp [evolvingBiHelixCurv4_def, evolvingBiHelixFrame4_def] <;> field_simp [hr_ne]
  · fin_cases j
    · refine ((hasDerivAt_vec4
        ((Real.hasDerivAt_sinh s).const_mul _) ((Real.hasDerivAt_cosh s).const_mul _)
        ((Real.hasDerivAt_cos s).const_mul _).neg
        ((Real.hasDerivAt_sin s).const_mul _).neg).const_smul
        (evolvingBiHelixRad4 t)⁻¹).congr_deriv ?_
      ext i; fin_cases i <;>
        simp [evolvingBiHelixFrame4_def, evolvingBiHelixSign4_def, evolvingBiHelixCurv4_def] <;>
        field_simp [hr_ne] <;> simp only [hrsq] <;> ring_nf <;>
        simp only [cosh_sq_eq] <;> ring
    · refine (hasDerivAt_vec4
        ((Real.hasDerivAt_cosh s).const_mul _).neg ((Real.hasDerivAt_sinh s).const_mul _).neg
        ((Real.hasDerivAt_sin s).const_mul _)
        ((Real.hasDerivAt_cos s).const_mul _).neg).congr_deriv ?_
      ext i; fin_cases i <;>
        simp [evolvingBiHelixFrame4_def, evolvingBiHelixSign4_def, evolvingBiHelixCurv4_def] <;>
        field_simp [hr_ne] <;> simp only [hrsq] <;> ring_nf <;>
        simp only [cosh_sq_eq] <;> ring
  · refine ((hasDerivAt_vec4
      ((Real.hasDerivAt_sinh s).const_mul _) ((Real.hasDerivAt_cosh s).const_mul _)
      ((Real.hasDerivAt_cos s).const_mul _) ((Real.hasDerivAt_sin s).const_mul _)).const_smul
      (evolvingBiHelixRad4 t)⁻¹).congr_deriv ?_
    ext i; fin_cases i <;>
      simp [evolvingBiHelixFrame4_def, evolvingBiHelixSign4_def, evolvingBiHelixCurv4_def]

private lemma evolvingBiHelix4_flow_bundle :
    IsSmoothFrenetFlowOn evolvingBiHelixSign4 evolvingBiHelixCurve4 evolvingBiHelixFrame4
      evolvingBiHelixCurv4 evolvingBiHelixSpeed4 1 1 ∧
      IsInextensibleFlowOn evolvingBiHelixCurve4 1 1 ∧
      (∀ s t : ℝ, flowSpeed evolvingBiHelixCurve4 s t = 1) := by
  have hch : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cosh (p.2 + 1)) :=
    Real.contDiff_cosh.comp (contDiff_snd.add contDiff_const)
  have hsh : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sinh (p.2 + 1)) :=
    Real.contDiff_sinh.comp (contDiff_snd.add contDiff_const)
  have hcs : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cosh p.1) := Real.contDiff_cosh.comp contDiff_fst
  have hss : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sinh p.1) := Real.contDiff_sinh.comp contDiff_fst
  have hco : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have hsn : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
  have hrad : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ evolvingBiHelixRad4 p.2) :=
    contDiff_evolvingBiHelixRad4.comp contDiff_snd
  have hrinv : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (evolvingBiHelixRad4 p.2)⁻¹) :=
    hrad.inv fun p ↦ (evolvingBiHelixRad4_pos p.2).ne'
  refine isSmoothFrenetFlowOn_of_unitFrenet evolvingBiHelix4_unitFrenet ?_ ?_ ?_ ?_ ?_
  · intro s _ t _
    have hd := hasDerivAt_vec4
      ((hasDerivAt_cosh_add_one t).mul_const (Real.sinh s))
      ((hasDerivAt_cosh_add_one t).mul_const (Real.cosh s))
      ((hasDerivAt_sinh_add_one t).mul_const (Real.cos s))
      ((hasDerivAt_sinh_add_one t).mul_const (Real.sin s))
    refine hd.congr_deriv ?_
    have hr_ne : evolvingBiHelixRad4 t ≠ 0 := (evolvingBiHelixRad4_pos t).ne'
    ext i; fin_cases i <;>
      simp [evolvingBiHelixSpeed4_def, evolvingBiHelixFrame4_def, Fin.sum_univ_four] <;>
      field_simp [hr_ne]
  · intro _ _ _ _
    exact (contDiff_vec4 (hch.mul hss) (hch.mul hcs) (hsh.mul hco) (hsh.mul hsn)).contDiffAt
  · intro _ _ _ _ i; fin_cases i
    · exact (contDiff_vec4 (hch.mul hcs) (hch.mul hss) (hsh.mul hsn).neg
        (hsh.mul hco)).contDiffAt
    · exact (hrinv.smul (contDiff_vec4 (hch.mul hss) (hch.mul hcs) (hsh.mul hco).neg
        (hsh.mul hsn).neg)).contDiffAt
    · exact (contDiff_vec4 (hsh.mul hcs).neg (hsh.mul hss).neg (hch.mul hsn)
        (hch.mul hco).neg).contDiffAt
    · exact (hrinv.smul (contDiff_vec4 (hsh.mul hss) (hsh.mul hcs) (hch.mul hco)
        (hch.mul hsn))).contDiffAt
  · intro _ _ _ _ j; fin_cases j
    · exact hrad.contDiffAt
    · exact (((contDiff_const.mul hch).mul hsh).div hrad
        fun p ↦ (evolvingBiHelixRad4_pos p.2).ne').contDiffAt
    · exact hrinv.contDiffAt
  · intro _ _ _ _ i; fin_cases i <;> first | exact contDiffAt_const | exact hrad.contDiffAt

/-- `Papers.arxiv_1302_6082.evolvingBiHelixCurve4` is a smooth moving-Frenet curve flow on
`[0, 1] × [0, 1)` in $E_1^4$. -/
theorem isSmoothFrenetFlowOn_evolvingBiHelix4 :
    IsSmoothFrenetFlowOn evolvingBiHelixSign4 evolvingBiHelixCurve4 evolvingBiHelixFrame4
      evolvingBiHelixCurv4 evolvingBiHelixSpeed4 1 1 :=
  evolvingBiHelix4_flow_bundle.1

/-- `Papers.arxiv_1302_6082.evolvingBiHelixCurve4` is inextensible on `[0, 1] × [0, 1)`. -/
theorem isInextensibleFlowOn_evolvingBiHelix4 :
    IsInextensibleFlowOn evolvingBiHelixCurve4 1 1 :=
  evolvingBiHelix4_flow_bundle.2.1

/-- `Papers.arxiv_1302_6082.evolvingBiHelixCurve4` is globally unit-speed in `s` (`flowSpeed = 1`).
-/
theorem flowSpeed_evolvingBiHelix4 (s t : ℝ) :
    flowSpeed evolvingBiHelixCurve4 s t = 1 :=
  evolvingBiHelix4_flow_bundle.2.2 s t

/-- All three Frenet curvatures of `Papers.arxiv_1302_6082.evolvingBiHelixCurve4` are strictly
positive throughout `[0, 1] × [0, 1)`. -/
theorem evolvingBiHelixCurv4_pos (j : Fin 3) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    0 < evolvingBiHelixCurv4 j s t := by
  have ht1 : 0 < t + 1 := by linarith [ht.1]
  fin_cases j
  · exact evolvingBiHelixRad4_pos t
  · exact div_pos (mul_pos (mul_pos (by norm_num) (Real.cosh_pos (t + 1)))
      (Real.sinh_pos_iff.mpr ht1)) (evolvingBiHelixRad4_pos t)
  · exact inv_pos.mpr (evolvingBiHelixRad4_pos t)

/-- The first curvature of `Papers.arxiv_1302_6082.evolvingBiHelixCurve4` has strictly positive
time derivative on `t ∈ [0, 1)`, witnessing genuine non-congruent evolution. -/
theorem deriv_t_evolvingBiHelixCurv4_zero_pos (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    0 < deriv (fun t' ↦ evolvingBiHelixCurv4 0 s t') t := by
  have ht1 : 0 < t + 1 := by linarith [ht.1]
  have hsum : HasDerivAt (fun t' ↦ Real.cosh (t' + 1) ^ 2 + Real.sinh (t' + 1) ^ 2)
      (4 * Real.cosh (t + 1) * Real.sinh (t + 1)) t :=
    (((hasDerivAt_cosh_add_one t).pow 2).add ((hasDerivAt_sinh_add_one t).pow 2)).congr_deriv
      (by ring)
  have hrad_d : HasDerivAt evolvingBiHelixRad4
      (2 * Real.cosh (t + 1) * Real.sinh (t + 1) / evolvingBiHelixRad4 t) t := by
    have hs := hsum.sqrt (add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (Real.cosh_pos (t + 1))) (sq_nonneg _)).ne'
    refine hs.congr_deriv ?_
    change (4 * Real.cosh (t + 1) * Real.sinh (t + 1)) / (2 * evolvingBiHelixRad4 t) = _
    have hr_ne : evolvingBiHelixRad4 t ≠ 0 := (evolvingBiHelixRad4_pos t).ne'
    field_simp [hr_ne]; ring
  rw [show (fun t' ↦ evolvingBiHelixCurv4 0 s t') = evolvingBiHelixRad4 from rfl, hrad_d.deriv]
  exact div_pos (mul_pos (mul_pos (by norm_num) (Real.cosh_pos (t + 1)))
    (Real.sinh_pos_iff.mpr ht1)) (evolvingBiHelixRad4_pos t)

end EvolvingBiHelix4

section SpacelikeHelixFlow3

/-- Signature vector `![1, 1, -1]` for the evolving spacelike helix in $E_1^3$. -/
def spacelikeHelixSign3 : Fin 3 → ℝ := ![1, 1, -1]

theorem spacelikeHelixSign3_def : spacelikeHelixSign3 = ![1, 1, -1] := rfl

/-- Smooth unit-speed spacelike evolving circular helix in $E_1^3$:
`(sinh (t + 1) * s, cosh (t + 1) * cos s, cosh (t + 1) * sin s)`. -/
noncomputable def spacelikeHelixCurve3 (s t : ℝ) : Fin 3 → ℝ :=
  ![Real.sinh (t + 1) * s, Real.cosh (t + 1) * Real.cos s, Real.cosh (t + 1) * Real.sin s]

theorem spacelikeHelixCurve3_def (s t : ℝ) :
    spacelikeHelixCurve3 s t =
      ![Real.sinh (t + 1) * s, Real.cosh (t + 1) * Real.cos s,
        Real.cosh (t + 1) * Real.sin s] := rfl

/-- Moving pseudo-orthonormal Frenet frame along
`Papers.arxiv_1302_6082.spacelikeHelixCurve3`. -/
noncomputable def spacelikeHelixFrame3 (s t : ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  match i with
  | 0 => ![Real.sinh (t + 1), -(Real.cosh (t + 1) * Real.sin s), Real.cosh (t + 1) * Real.cos s]
  | 1 => ![0, -Real.cos s, -Real.sin s]
  | 2 => ![Real.cosh (t + 1), -(Real.sinh (t + 1) * Real.sin s), Real.sinh (t + 1) * Real.cos s]

theorem spacelikeHelixFrame3_def (s t : ℝ) (i : Fin 3) :
    spacelikeHelixFrame3 s t i = match i with
      | 0 => ![Real.sinh (t + 1), -(Real.cosh (t + 1) * Real.sin s),
          Real.cosh (t + 1) * Real.cos s]
      | 1 => ![0, -Real.cos s, -Real.sin s]
      | 2 => ![Real.cosh (t + 1), -(Real.sinh (t + 1) * Real.sin s),
          Real.sinh (t + 1) * Real.cos s] := rfl

/-- Time-varying Frenet curvatures `(cosh (t + 1), sinh (t + 1))` along
`Papers.arxiv_1302_6082.spacelikeHelixCurve3`. -/
noncomputable def spacelikeHelixCurv3 (j : Fin 2) (_ t : ℝ) : ℝ :=
  match j with
  | 0 => Real.cosh (t + 1)
  | 1 => Real.sinh (t + 1)

theorem spacelikeHelixCurv3_def (j : Fin 2) (s t : ℝ) :
    spacelikeHelixCurv3 j s t = match j with
      | 0 => Real.cosh (t + 1)
      | 1 => Real.sinh (t + 1) := rfl

/-- Evolution scalar speeds `f i` for `Papers.arxiv_1302_6082.spacelikeHelixCurve3`. -/
noncomputable def spacelikeHelixSpeed3 (i : Fin 3) (s t : ℝ) : ℝ :=
  match i with
  | 0 => -(Real.cosh (t + 1) * Real.sinh (t + 1) * s)
  | 1 => -Real.sinh (t + 1)
  | 2 => Real.cosh (t + 1) ^ 2 * s

theorem spacelikeHelixSpeed3_def (i : Fin 3) (s t : ℝ) :
    spacelikeHelixSpeed3 i s t = match i with
      | 0 => -(Real.cosh (t + 1) * Real.sinh (t + 1) * s)
      | 1 => -Real.sinh (t + 1)
      | 2 => Real.cosh (t + 1) ^ 2 * s := rfl

private lemma spacelikeHelix3_frame_orthonormal (s t : ℝ) :
    IsPseudoOrthonormalFrame (singleTimelikeSign 0) spacelikeHelixSign3
      (spacelikeHelixFrame3 s t) := by
  rw [isPseudoOrthonormalFrame_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp [spacelikeHelixSign3_def], fun a b ↦ ?_⟩
  rw [← minkowski1Inner_def]
  fin_cases a <;> fin_cases b <;>
    simp [spacelikeHelixFrame3_def, spacelikeHelixSign3_def, minkowski1Inner_succ,
      Fin.sum_univ_two] <;>
    ring_nf <;> simp only [cosh_sq_eq, cos_sq_eq] <;> ring

private lemma spacelikeHelix3_unitFrenet (s t : ℝ) :
    HasUnitFrenetFrameAt spacelikeHelixSign3 (fun s' ↦ spacelikeHelixCurve3 s' t)
      (fun s' ↦ spacelikeHelixFrame3 s' t) (fun j s' ↦ spacelikeHelixCurv3 j s' t) s := by
  rw [hasUnitFrenetFrameAt_iff]
  refine ⟨spacelikeHelix3_frame_orthonormal s t, ?_, ?_, fun j ↦ ?_, ?_⟩
  · refine (hasDerivAt_vec3 ((hasDerivAt_id s).const_mul _)
      ((Real.hasDerivAt_cos s).const_mul _) ((Real.hasDerivAt_sin s).const_mul _)).congr_deriv ?_
    ext i; fin_cases i <;> simp [spacelikeHelixFrame3_def]
  · refine (hasDerivAt_vec3 (hasDerivAt_const s _)
      ((Real.hasDerivAt_sin s).const_mul _).neg ((Real.hasDerivAt_cos s).const_mul _)).congr_deriv
      ?_
    ext i; fin_cases i <;> simp [spacelikeHelixFrame3_def, spacelikeHelixCurv3_def]
  · fin_cases j
    refine (hasDerivAt_vec3 (hasDerivAt_const s (0 : ℝ))
      (Real.hasDerivAt_cos s).neg (Real.hasDerivAt_sin s).neg).congr_deriv ?_
    ext i; fin_cases i <;>
      simp [spacelikeHelixFrame3_def, spacelikeHelixSign3_def, spacelikeHelixCurv3_def] <;>
      ring_nf <;> simp only [cosh_sq_eq] <;> ring
  · refine (hasDerivAt_vec3 (hasDerivAt_const s _)
      ((Real.hasDerivAt_sin s).const_mul _).neg ((Real.hasDerivAt_cos s).const_mul _)).congr_deriv
      ?_
    ext i; fin_cases i <;>
      simp [spacelikeHelixFrame3_def, spacelikeHelixSign3_def, spacelikeHelixCurv3_def]

private lemma spacelikeHelix3_flow_bundle :
    IsSmoothFrenetFlowOn spacelikeHelixSign3 spacelikeHelixCurve3 spacelikeHelixFrame3
      spacelikeHelixCurv3 spacelikeHelixSpeed3 1 1 ∧
      IsInextensibleFlowOn spacelikeHelixCurve3 1 1 ∧
      (∀ s t : ℝ, flowSpeed spacelikeHelixCurve3 s t = 1) := by
  have hch : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cosh (p.2 + 1)) :=
    Real.contDiff_cosh.comp (contDiff_snd.add contDiff_const)
  have hsh : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sinh (p.2 + 1)) :=
    Real.contDiff_sinh.comp (contDiff_snd.add contDiff_const)
  have hco : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have hsn : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
  refine isSmoothFrenetFlowOn_of_unitFrenet spacelikeHelix3_unitFrenet ?_ ?_ ?_ ?_ ?_
  · intro s _ t _
    have hd := hasDerivAt_vec3
      ((hasDerivAt_sinh_add_one t).mul_const s)
      ((hasDerivAt_cosh_add_one t).mul_const (Real.cos s))
      ((hasDerivAt_cosh_add_one t).mul_const (Real.sin s))
    refine hd.congr_deriv ?_
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spacelikeHelixSpeed3_def,
      spacelikeHelixFrame3_def]
    rw [Fin.sum_univ_three]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      ring_nf; simp only [cosh_pow_three]; ring1
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring1
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      ring1
  · intro _ _ _ _
    exact (contDiff_vec3 (hsh.mul contDiff_fst) (hch.mul hco) (hch.mul hsn)).contDiffAt
  · intro _ _ _ _ i; fin_cases i
    · exact (contDiff_vec3 hsh (hch.mul hsn).neg (hch.mul hco)).contDiffAt
    · exact (contDiff_vec3 contDiff_const hco.neg hsn.neg).contDiffAt
    · exact (contDiff_vec3 hch (hsh.mul hsn).neg (hsh.mul hco)).contDiffAt
  · intro _ _ _ _ j; fin_cases j <;> [exact hch.contDiffAt; exact hsh.contDiffAt]
  · intro _ _ _ _ i; fin_cases i
    · exact ((hch.mul hsh).mul contDiff_fst).neg.contDiffAt
    · exact hsh.neg.contDiffAt
    · exact ((hch.pow 2).mul contDiff_fst).contDiffAt

/-- `Papers.arxiv_1302_6082.spacelikeHelixCurve3` is a smooth moving-Frenet curve flow on
`[0, 1] × [0, 1)` in $E_1^3$. -/
theorem isSmoothFrenetFlowOn_spacelikeHelixFlow3 :
    IsSmoothFrenetFlowOn spacelikeHelixSign3 spacelikeHelixCurve3 spacelikeHelixFrame3
      spacelikeHelixCurv3 spacelikeHelixSpeed3 1 1 :=
  spacelikeHelix3_flow_bundle.1

/-- `Papers.arxiv_1302_6082.spacelikeHelixCurve3` is inextensible on `[0, 1] × [0, 1)`. -/
theorem isInextensibleFlowOn_spacelikeHelixFlow3 :
    IsInextensibleFlowOn spacelikeHelixCurve3 1 1 :=
  spacelikeHelix3_flow_bundle.2.1

/-- `Papers.arxiv_1302_6082.spacelikeHelixCurve3` is globally unit-speed in `s` (`flowSpeed = 1`).
-/
theorem flowSpeed_spacelikeHelixFlow3 (s t : ℝ) :
    flowSpeed spacelikeHelixCurve3 s t = 1 :=
  spacelikeHelix3_flow_bundle.2.2 s t

/-- Both Frenet curvatures of `Papers.arxiv_1302_6082.spacelikeHelixCurve3` are strictly positive
throughout `[0, 1] × [0, 1)`. -/
theorem spacelikeHelixCurv3_pos (j : Fin 2) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    0 < spacelikeHelixCurv3 j s t := by
  have ht1 : 0 < t + 1 := by linarith [ht.1]
  fin_cases j
  · exact Real.cosh_pos (t + 1)
  · exact Real.sinh_pos_iff.mpr ht1

/-- The first curvature of `Papers.arxiv_1302_6082.spacelikeHelixCurve3` has strictly positive
time derivative on `t ∈ [0, 1)`, witnessing non-congruent spacelike evolution. -/
theorem deriv_t_spacelikeHelixCurv3_zero_pos (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    0 < deriv (fun t' ↦ spacelikeHelixCurv3 0 s t') t := by
  have ht1 : 0 < t + 1 := by linarith [ht.1]
  change 0 < deriv (fun t' ↦ Real.cosh (t' + 1)) t
  rw [(hasDerivAt_cosh_add_one t).deriv]
  exact Real.sinh_pos_iff.mpr ht1

/-- The second curvature of `Papers.arxiv_1302_6082.spacelikeHelixCurve3` has strictly positive
time derivative everywhere on `ℝ`. -/
theorem deriv_t_spacelikeHelixCurv3_one_pos (s t : ℝ) :
    0 < deriv (fun t' ↦ spacelikeHelixCurv3 1 s t') t := by
  change 0 < deriv (fun t' ↦ Real.sinh (t' + 1)) t
  rw [(hasDerivAt_sinh_add_one t).deriv]
  exact Real.cosh_pos (t + 1)

end SpacelikeHelixFlow3

/-! ### 3. Counterexamples to Printed Formulas in `arXiv:1302.6082v1` -/

section CounterexampleLemma33

/-- Refutes the printed speed-variation equality `∂_t v = ε₀ ∂_u f₀ - ε₁ f₁ v k₀` in $E_1^2$: a
dilating timelike hyperbola satisfies `IsSmoothFrenetFlowOn`, `IsTimelikeCurveOn`, and `0 < k₀`
everywhere on `[0, 1] × [0, 1)`, yet `∂_t v = 1 ≠ -1` at every point `(u, t) ∈ [0, 1] × [0, 1)`. -/
theorem exists_counterexample_printed_lemma_3_3 :
    ∃ (ε : Fin 2 → ℝ) (α : ℝ → ℝ → Fin 2 → ℝ) (V : ℝ → ℝ → Fin 2 → Fin 2 → ℝ)
      (k : Fin 1 → ℝ → ℝ → ℝ) (f : Fin 2 → ℝ → ℝ → ℝ),
      IsSmoothFrenetFlowOn ε α V k f 1 1 ∧
        (∀ t ∈ Set.Ico 0 1, IsTimelikeCurveOn (fun u ↦ α u t) (Set.Icc 0 1)) ∧
        (∀ u ∈ Set.Icc 0 1, ∀ t ∈ Set.Ico 0 1,
          0 < k 0 u t ∧
            deriv (fun t' ↦ flowSpeed α u t') t ≠
              ε 0 * deriv (fun u' ↦ f 0 u' t) u - ε 1 * f 1 u t * flowSpeed α u t * k 0 u t) := by
  let ε : Fin 2 → ℝ := ![-1, 1]
  let α : ℝ → ℝ → Fin 2 → ℝ := fun u t ↦ ![(1 + t) * Real.sinh u, (1 + t) * Real.cosh u]
  let V : ℝ → ℝ → Fin 2 → Fin 2 → ℝ := fun u _ i ↦ match i with
    | 0 => ![Real.cosh u, Real.sinh u]
    | 1 => ![Real.sinh u, Real.cosh u]
  let k : Fin 1 → ℝ → ℝ → ℝ := fun _ _ t ↦ (1 + t)⁻¹
  let f : Fin 2 → ℝ → ℝ → ℝ := fun i _ _ ↦ match i with | 0 => 0 | 1 => 1
  have hderiv_u : ∀ u t : ℝ, HasDerivAt (fun u' ↦ α u' t) ((1 + t) • V u t 0) u := fun u t ↦ by
    refine (hasDerivAt_vec2 ((Real.hasDerivAt_sinh u).const_mul _)
      ((Real.hasDerivAt_cosh u).const_mul _)).congr_deriv ?_
    ext i; fin_cases i <;> simp [V]
  have hspeed_of_pos : ∀ u : ℝ, ∀ {t : ℝ}, 0 < 1 + t → flowSpeed α u t = 1 + t := by
    intro u t ht
    rw [flowSpeed_def, (hderiv_u u t).deriv, minkowski1Norm_smul, abs_of_pos ht,
      minkowski1Norm_eq_sqrt]
    have hin : minkowski1Inner (V u t 0) (V u t 0) = -1 := by
      rw [minkowski1Inner_succ, Fin.sum_univ_one]; simp [V]; linarith [cosh_sq_eq u]
    rw [hin]; norm_num
  have hframe : ∀ u t : ℝ, IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V u t) := fun u t ↦ by
    rw [isPseudoOrthonormalFrame_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ε], fun a b ↦ ?_⟩
    rw [← minkowski1Inner_def]
    fin_cases a <;> fin_cases b <;> simp [V, ε, minkowski1Inner_succ] <;> linarith [cosh_sq_eq u]
  have htl : ∀ t ∈ Set.Ico (0 : ℝ) 1, IsTimelikeCurveOn (fun u ↦ α u t) (Set.Icc 0 1) := by
    intro t ht; rw [isTimelikeCurveOn_iff]; intro u _
    rw [isTimelikeMinkowskiVec_iff, (hderiv_u u t).deriv, minkowski1Inner_smul_left,
      minkowski1Inner_smul_right, minkowski1Inner_def, (hframe u t).signedInner_self 0]
    have hsq : 0 < (1 + t) ^ 2 := sq_pos_of_pos (by linarith [ht.1])
    simp [ε]; linarith
  have hsmooth : IsSmoothFrenetFlowOn ε α V k f 1 1 := by
    rw [isSmoothFrenetFlowOn_iff]
    refine ⟨fun t ht u _ ↦ ?_, ?_, fun u _ t ht ↦ ?_⟩
    · have ht1 : 0 < 1 + t := by linarith [ht.1]
      have hv : minkowski1Norm (deriv (fun u' ↦ α u' t) u) = 1 + t := by
        simpa [flowSpeed_def] using hspeed_of_pos u ht1
      rw [hasFrenetFrameAt_iff]
      refine ⟨hframe u t, hv.symm ▸ ht1, hv.symm ▸ hderiv_u u t, ?_, fun j ↦ Fin.elim0 j, ?_⟩
      · refine (hasDerivAt_vec2 (Real.hasDerivAt_cosh u) (Real.hasDerivAt_sinh u)).congr_deriv ?_
        rw [hv, mul_inv_cancel₀ ht1.ne', one_smul]
      · refine (hasDerivAt_vec2 (Real.hasDerivAt_sinh u) (Real.hasDerivAt_cosh u)).congr_deriv ?_
        ext i; fin_cases i <;> simp [V, ε, k, hv, Fin.last] <;> field_simp [ht1.ne'] <;> ring
    · rw [isCurveFlowOn_iff]; intro u _ t _
      have hd := hasDerivAt_vec2
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).mul_const (Real.sinh u))
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).mul_const (Real.cosh u))
      refine hd.congr_deriv ?_
      ext i; fin_cases i <;> simp [V, f, Fin.sum_univ_two]
    · have ht_ne : 1 + t ≠ 0 := by linarith [ht.1]
      have hch : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cosh p.1) :=
        Real.contDiff_cosh.comp contDiff_fst
      have hsh : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sinh p.1) :=
        Real.contDiff_sinh.comp contDiff_fst
      have h1t : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ 1 + p.2) := contDiff_const.add contDiff_snd
      refine ⟨(contDiff_vec2 (h1t.mul hsh) (h1t.mul hch)).contDiffAt, fun i ↦ ?_,
        fun _ ↦ h1t.contDiffAt.inv ht_ne, fun i ↦ by fin_cases i <;> exact contDiffAt_const⟩
      fin_cases i <;> [exact (contDiff_vec2 hch hsh).contDiffAt;
        exact (contDiff_vec2 hsh hch).contDiffAt]
  refine ⟨ε, α, V, k, f, hsmooth, htl, fun u _ t ht ↦ ?_⟩
  have ht1 : 0 < 1 + t := by linarith [ht.1]
  have h1t_mem : Set.Ioi (-1 : ℝ) ∈ 𝓝 t :=
    isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith [ht.1]))
  have hev : (fun t' ↦ flowSpeed α u t') =ᶠ[𝓝 t] fun t' ↦ 1 + t' :=
    Filter.eventually_of_mem h1t_mem fun t' ht' ↦ hspeed_of_pos u (by linarith [Set.mem_Ioi.mp ht'])
  have hdt : HasDerivAt (fun t' ↦ flowSpeed α u t') 1 t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv
      (by ring)).congr_of_eventuallyEq hev
  refine ⟨inv_pos.mpr ht1, ?_⟩
  rw [hdt.deriv, hspeed_of_pos u ht1]
  have hf0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) u = 0 := deriv_const u 0
  simp only [f, ε, k, hf0, mul_zero, zero_sub]
  norm_num; field_simp [ht1.ne']; norm_num

end CounterexampleLemma33

section SpacelikeHelix3AndLemma35

private noncomputable def helix3Sign : Fin 3 → ℝ := ![1, 1, -1]

private noncomputable def helix3Curve (s : ℝ) : Fin 3 → ℝ :=
  ![Real.sinh 1 * s, Real.cosh 1 * Real.cos s, Real.cosh 1 * Real.sin s]

private noncomputable def helix3Frame (s : ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  match i with
  | 0 => ![Real.sinh 1, -(Real.cosh 1 * Real.sin s), Real.cosh 1 * Real.cos s]
  | 1 => ![0, -Real.cos s, -Real.sin s]
  | 2 => ![Real.cosh 1, -(Real.sinh 1 * Real.sin s), Real.sinh 1 * Real.cos s]

private noncomputable def helix3Curv (j : Fin 2) (_ : ℝ) : ℝ :=
  match j with | 0 => Real.cosh 1 | 1 => Real.sinh 1

private lemma helix3_unitFrenet (s : ℝ) :
    HasUnitFrenetFrameAt helix3Sign helix3Curve helix3Frame helix3Curv s := by
  rw [hasUnitFrenetFrameAt_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [helix3Sign], fun a b ↦ ?_⟩, ?_, ?_, fun j ↦ ?_, ?_⟩
  · rw [← minkowski1Inner_def]
    fin_cases a <;> fin_cases b <;>
      simp [helix3Frame, helix3Sign, minkowski1Inner_succ, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [cosh_sq_eq, cos_sq_eq] <;> ring
  · refine (hasDerivAt_vec3 ((hasDerivAt_id s).const_mul _)
      ((Real.hasDerivAt_cos s).const_mul _) ((Real.hasDerivAt_sin s).const_mul _)).congr_deriv ?_
    ext i; fin_cases i <;> simp [helix3Frame]
  · refine (hasDerivAt_vec3 (hasDerivAt_const s _)
      ((Real.hasDerivAt_sin s).const_mul _).neg ((Real.hasDerivAt_cos s).const_mul _)).congr_deriv
      ?_
    ext i; fin_cases i <;> simp [helix3Frame, helix3Curv]
  · fin_cases j
    refine (hasDerivAt_vec3 (hasDerivAt_const s (0 : ℝ))
      (Real.hasDerivAt_cos s).neg (Real.hasDerivAt_sin s).neg).congr_deriv ?_
    ext i; fin_cases i <;> simp [helix3Frame, helix3Sign, helix3Curv] <;>
      ring_nf <;> simp only [cosh_sq_eq] <;> ring
  · refine (hasDerivAt_vec3 (hasDerivAt_const s _)
      ((Real.hasDerivAt_sin s).const_mul _).neg ((Real.hasDerivAt_cos s).const_mul _)).congr_deriv
      ?_
    ext i; fin_cases i <;> simp [helix3Frame, helix3Sign, helix3Curv]

/-- Refutes the printed time-derivative formula for interior Frenet frame vectors in $E_1^3$: a
Lorentz-boosted unit-speed spacelike helix satisfies `IsSmoothFrenetFlowOn`, `IsInextensibleFlowOn`,
unit speed, and strictly positive curvatures on `[0, 1] × [0, 1)`, yet pairing both sides of the
printed `∂_t V₁` identity against `V₂` at `(0, 0)` yields `cosh 1 ≠ -cosh 1`. -/
theorem exists_counterexample_printed_lemma_3_5 :
    ∃ (ε : Fin 3 → ℝ) (α : ℝ → ℝ → Fin 3 → ℝ) (V : ℝ → ℝ → Fin 3 → Fin 3 → ℝ)
      (k : Fin 2 → ℝ → ℝ → ℝ) (f : Fin 3 → ℝ → ℝ → ℝ),
      IsSmoothFrenetFlowOn ε α V k f 1 1 ∧
        IsInextensibleFlowOn α 1 1 ∧
        (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Ico 0 1, flowSpeed α s t = 1 ∧ 0 < k 0 s t ∧ 0 < k 1 s t) ∧
        deriv (fun t' ↦ V 0 t' 1) 0 ≠
          -(ε 0 * (ε 1 * f 0 0 0 * k 0 0 0 + ε 1 * arcDerivScalar α (f 1) 0 0 -
            ε 2 * f 2 0 0 * k 1 0 0)) • V 0 0 0 +
            ∑ r ∈ Finset.univ.erase (0 : Fin 2), frenetPsi V 0 0 r.succ 1 • V 0 0 r.succ := by
  let e₀ : Fin 3 → ℝ := Pi.single 0 1
  let e₁ : Fin 3 → ℝ := Pi.single 1 1
  have h00 : minkowski1Inner e₀ e₀ = -1 := by
    rw [minkowski1Inner_single_left, singleTimelikeSign_self]; dsimp [e₀]
    rw [Pi.single_eq_same, mul_one]
  have h11 : minkowski1Inner e₁ e₁ = 1 := by
    rw [minkowski1Inner_single_left, singleTimelikeSign_of_ne (by decide)]; dsimp [e₁]
    rw [Pi.single_eq_same, mul_one]
  have h01 : minkowski1Inner e₀ e₁ = 0 := by
    rw [minkowski1Inner_single_left]; dsimp [e₁]; rw [Pi.single_eq_of_ne (by decide), mul_zero]
  let L : ℝ → (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := planeBoostLM e₀ e₁
  have hα₀ : ContDiff ℝ ⊤ helix3Curve :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_const.mul contDiff_id
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.mul Real.contDiff_sin
  have hV₀ : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun s ↦ helix3Frame s i) := fun i ↦
    contDiff_pi.mpr fun j ↦ by
      fin_cases i <;> fin_cases j <;>
        first
        | exact contDiff_const | exact (contDiff_const.mul Real.contDiff_sin).neg
        | exact contDiff_const.mul Real.contDiff_cos
        | exact Real.contDiff_cos.neg | exact Real.contDiff_sin.neg
  have hk₀ : ∀ j : Fin 2, ContDiff ℝ ⊤ (helix3Curv j) := fun j ↦ by
    fin_cases j <;> exact contDiff_const
  obtain ⟨hsmooth, hinext, hspd, _⟩ := isometricFlow_props L (fun _ ↦ 0) helix3_unitFrenet hα₀ hV₀
    hk₀ (minkowski1Inner_planeBoostLM h00 h11 h01) (contDiff_planeBoostLM e₀ e₁) contDiff_const 1 1
  let α : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ L t (helix3Curve s) + 0
  let V : ℝ → ℝ → Fin 3 → Fin 3 → ℝ := fun s t i ↦ L t (helix3Frame s i)
  let k : Fin 2 → ℝ → ℝ → ℝ := fun j s _ ↦ helix3Curv j s
  let f : Fin 3 → ℝ → ℝ → ℝ :=
    fun i s t ↦ helix3Sign i * minkowski1Inner (deriv (fun t' ↦ α s t') t) (V s t i)
  refine ⟨helix3Sign, α, V, k, f, hsmooth, hinext,
    fun s _ t _ ↦ ⟨hspd s t, Real.cosh_pos 1, Real.sinh_pos_iff.mpr one_pos⟩, ?_⟩
  intro heq
  have hL0 : ∀ X, L 0 X = X := fun X ↦ by
    dsimp only [L, planeBoostLM, LinearMap.coe_mk, AddHom.coe_mk]; simp
  have hframe0 : IsPseudoOrthonormalFrame (singleTimelikeSign 0) helix3Sign (V 0 0) :=
    hsmooth.isPseudoOrthonormalFrame ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_lt_one⟩
  have hpair := congrArg (fun X ↦ minkowski1Inner X (V 0 0 2)) heq
  have hv02 : minkowski1Inner (V 0 0 0) (V 0 0 2) = 0 := by
    rw [minkowski1Inner_def]; exact hframe0.signedInner_of_ne (by decide)
  have hv22 : minkowski1Inner (V 0 0 2) (V 0 0 2) = -1 := by
    rw [minkowski1Inner_def, hframe0.signedInner_self 2]; rfl
  have hsum_erase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hpsi : frenetPsi V 0 0 2 1 = Real.cosh 1 := by
    rw [frenetPsi_def, show (fun t' ↦ V 0 t' 1) = (fun t' ↦ L t' (helix3Frame 0 1)) from rfl,
      (hasDerivAt_planeBoostLM_zero e₀ e₁ (helix3Frame 0 1)).deriv,
      show V 0 0 2 = helix3Frame 0 2 from hL0 _]
    have hin1 : minkowski1Inner (helix3Frame 0 1) e₀ = 0 := by
      rw [minkowski1Inner_single_right, singleTimelikeSign_self]; simp [helix3Frame]
    have hin2 : minkowski1Inner (helix3Frame 0 1) e₁ = -1 := by
      rw [minkowski1Inner_single_right, singleTimelikeSign_of_ne (by decide)]; simp [helix3Frame]
    have he02 : minkowski1Inner e₀ (helix3Frame 0 2) = -Real.cosh 1 := by
      rw [minkowski1Inner_single_left, singleTimelikeSign_self]; simp [helix3Frame]
    rw [hin1, hin2, neg_zero, zero_smul, add_zero, minkowski1Inner_smul_left, he02]; ring
  have hrhs : minkowski1Inner
      (-(helix3Sign 0 * (helix3Sign 1 * f 0 0 0 * k 0 0 0 +
          helix3Sign 1 * arcDerivScalar α (f 1) 0 0 - helix3Sign 2 * f 2 0 0 * k 1 0 0)) •
          V 0 0 0 +
        ∑ r ∈ Finset.univ.erase (0 : Fin 2), frenetPsi V 0 0 r.succ 1 • V 0 0 r.succ)
      (V 0 0 2) = -Real.cosh 1 := by
    rw [hsum_erase, Finset.sum_singleton, minkowski1Inner_add_left, minkowski1Inner_smul_left,
      minkowski1Inner_smul_left, hv02, mul_zero, zero_add]
    change frenetPsi V 0 0 2 1 * minkowski1Inner (V 0 0 2) (V 0 0 2) = -Real.cosh 1
    rw [hv22, hpsi]; ring
  have hlhs : minkowski1Inner (deriv (fun t' ↦ V 0 t' 1) 0) (V 0 0 2) = Real.cosh 1 := by
    rw [← frenetPsi_def]; exact hpsi
  rw [hlhs, hrhs] at hpair
  linarith [Real.cosh_pos 1]

end SpacelikeHelix3AndLemma35

section BiHelix4AndThm36FirstThree

private noncomputable def biHelix4Sign : Fin 4 → ℝ := ![-1, 1, 1, 1]

private noncomputable def biHelix4Curve (s : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt 2 * Real.sinh s, Real.sqrt 2 * Real.cosh s, Real.cos s, Real.sin s]

private noncomputable def biHelix4Frame (s : ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  match i with
  | 0 => ![Real.sqrt 2 * Real.cosh s, Real.sqrt 2 * Real.sinh s, -Real.sin s, Real.cos s]
  | 1 => (Real.sqrt 3)⁻¹ •
      ![Real.sqrt 2 * Real.sinh s, Real.sqrt 2 * Real.cosh s, -Real.cos s, -Real.sin s]
  | 2 => ![-Real.cosh s, -Real.sinh s, Real.sqrt 2 * Real.sin s, -(Real.sqrt 2 * Real.cos s)]
  | 3 => (Real.sqrt 3)⁻¹ •
      ![Real.sinh s, Real.cosh s, Real.sqrt 2 * Real.cos s, Real.sqrt 2 * Real.sin s]

private noncomputable def biHelix4Curv (j : Fin 3) (_ : ℝ) : ℝ :=
  match j with
  | 0 => Real.sqrt 3
  | 1 => 2 * Real.sqrt 2 / Real.sqrt 3
  | 2 => (Real.sqrt 3)⁻¹

private lemma biHelix4_unitFrenet (s : ℝ) :
    HasUnitFrenetFrameAt biHelix4Sign biHelix4Curve biHelix4Frame biHelix4Curv s := by
  rw [hasUnitFrenetFrameAt_iff]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [biHelix4Sign], fun a b ↦ ?_⟩, ?_, ?_,
    fun j ↦ ?_, ?_⟩
  · rw [← minkowski1Inner_def]
    fin_cases a <;> fin_cases b <;>
      simp [biHelix4Frame, biHelix4Sign, minkowski1Inner_succ, Fin.sum_univ_three] <;>
      field_simp [h3ne] <;> ring_nf <;> simp only [cosh_sq_eq, cos_sq_eq, hsq2, hsq3] <;> ring
  · refine (hasDerivAt_vec4 ((Real.hasDerivAt_sinh s).const_mul _)
      ((Real.hasDerivAt_cosh s).const_mul _) (Real.hasDerivAt_cos s)
      (Real.hasDerivAt_sin s)).congr_deriv ?_
    ext i; fin_cases i <;> simp [biHelix4Frame]
  · refine (hasDerivAt_vec4 ((Real.hasDerivAt_cosh s).const_mul _)
      ((Real.hasDerivAt_sinh s).const_mul _) (Real.hasDerivAt_sin s).neg
      (Real.hasDerivAt_cos s)).congr_deriv ?_
    ext i; fin_cases i <;> simp [biHelix4Curv, biHelix4Frame]
  · fin_cases j
    · refine ((hasDerivAt_vec4 ((Real.hasDerivAt_sinh s).const_mul _)
        ((Real.hasDerivAt_cosh s).const_mul _) (Real.hasDerivAt_cos s).neg
        (Real.hasDerivAt_sin s).neg).const_smul (Real.sqrt 3)⁻¹).congr_deriv ?_
      ext i; fin_cases i <;> simp [biHelix4Frame, biHelix4Sign, biHelix4Curv] <;>
        field_simp [h3ne] <;> ring_nf <;> simp only [hsq2, hsq3] <;> ring
    · refine (hasDerivAt_vec4 (Real.hasDerivAt_cosh s).neg (Real.hasDerivAt_sinh s).neg
        ((Real.hasDerivAt_sin s).const_mul _)
        ((Real.hasDerivAt_cos s).const_mul _).neg).congr_deriv ?_
      ext i; fin_cases i <;> simp [biHelix4Frame, biHelix4Sign, biHelix4Curv] <;>
        field_simp [h3ne] <;> ring_nf <;> simp only [hsq2, hsq3] <;> ring
  · refine ((hasDerivAt_vec4 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s)
      ((Real.hasDerivAt_cos s).const_mul _)
      ((Real.hasDerivAt_sin s).const_mul _)).const_smul (Real.sqrt 3)⁻¹).congr_deriv ?_
    ext i; fin_cases i <;> simp [biHelix4Frame, biHelix4Sign, biHelix4Curv]

private lemma contDiff_biHelix4Curve : ContDiff ℝ ⊤ biHelix4Curve :=
  contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const.mul Real.contDiff_sinh
    · exact contDiff_const.mul Real.contDiff_cosh
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin

private lemma contDiff_biHelix4Frame (i : Fin 4) : ContDiff ℝ ⊤ (fun s ↦ biHelix4Frame s i) := by
  have hraw : ∀ i : Fin 4, ContDiff ℝ ⊤ (fun s ↦
      match i with
      | 0 => ![Real.sqrt 2 * Real.cosh s, Real.sqrt 2 * Real.sinh s, -Real.sin s, Real.cos s]
      | 1 => ![Real.sqrt 2 * Real.sinh s, Real.sqrt 2 * Real.cosh s, -Real.cos s, -Real.sin s]
      | 2 => ![-Real.cosh s, -Real.sinh s, Real.sqrt 2 * Real.sin s, -(Real.sqrt 2 * Real.cos s)]
      | 3 => ![Real.sinh s, Real.cosh s, Real.sqrt 2 * Real.cos s, Real.sqrt 2 * Real.sin s]) :=
    fun i ↦ contDiff_pi.mpr fun j ↦ by
      fin_cases i <;> fin_cases j <;>
        first
        | exact contDiff_const.mul Real.contDiff_cosh
        | exact contDiff_const.mul Real.contDiff_sinh
        | exact contDiff_const.mul Real.contDiff_cos
        | exact contDiff_const.mul Real.contDiff_sin
        | exact (contDiff_const.mul Real.contDiff_cos).neg
        | exact Real.contDiff_cosh.neg | exact Real.contDiff_sinh.neg
        | exact Real.contDiff_cos.neg | exact Real.contDiff_sin.neg
        | exact Real.contDiff_cosh | exact Real.contDiff_sinh | exact Real.contDiff_cos
  fin_cases i
  · exact hraw 0
  · exact (contDiff_const (c := (Real.sqrt 3)⁻¹)).smul (hraw 1)
  · exact hraw 2
  · exact (contDiff_const (c := (Real.sqrt 3)⁻¹)).smul (hraw 3)

private lemma contDiff_biHelix4Curv (j : Fin 3) : ContDiff ℝ ⊤ (biHelix4Curv j) := by
  fin_cases j <;> exact contDiff_const

private lemma biHelix4Curv_pos (j : Fin 3) (s : ℝ) : 0 < biHelix4Curv j s := by
  fin_cases j <;> dsimp [biHelix4Curv] <;> positivity

private noncomputable def bh4Curve (L : ℝ → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (c : ℝ → Fin 4 → ℝ) (s t : ℝ) : Fin 4 → ℝ := L t (biHelix4Curve s) + c t

private noncomputable def bh4Frame (L : ℝ → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (s t : ℝ) (i : Fin 4) : Fin 4 → ℝ := L t (biHelix4Frame s i)

private noncomputable def bh4Curv (j : Fin 3) (s _ : ℝ) : ℝ := biHelix4Curv j s

private noncomputable def bh4Speed (L : ℝ → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (c : ℝ → Fin 4 → ℝ) (i : Fin 4) (s t : ℝ) : ℝ :=
  biHelix4Sign i * minkowski1Inner (deriv (fun t' ↦ bh4Curve L c s t') t) (bh4Frame L s t i)

private lemma biHelix4_ce_witness
    (L : ℝ → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (c : ℝ → Fin 4 → ℝ)
    (hL_iso : ∀ t X Y, minkowski1Inner (L t X) (L t Y) = minkowski1Inner X Y)
    (hL_sm : ∀ v, ContDiff ℝ ⊤ (fun t ↦ L t v)) (hc : ContDiff ℝ ⊤ c)
    {P : (Fin 4 → ℝ) → (ℝ → ℝ → Fin 4 → ℝ) → (ℝ → ℝ → Fin 4 → Fin 4 → ℝ) →
      (Fin 3 → ℝ → ℝ → ℝ) → (Fin 4 → ℝ → ℝ → ℝ) → Prop}
    (hP : (∀ s t : ℝ, flowSpeed (bh4Curve L c) s t = 1) →
      (∀ j : Fin 3, ∀ s t : ℝ, deriv (fun t' ↦ bh4Curv j s t') t = 0) →
      P biHelix4Sign (bh4Curve L c) (bh4Frame L) bh4Curv (bh4Speed L c)) :
    ∃ (ε : Fin 4 → ℝ) (α : ℝ → ℝ → Fin 4 → ℝ) (V : ℝ → ℝ → Fin 4 → Fin 4 → ℝ)
      (k : Fin 3 → ℝ → ℝ → ℝ) (f : Fin 4 → ℝ → ℝ → ℝ),
      IsSmoothFrenetFlowOn ε α V k f 1 1 ∧
        IsInextensibleFlowOn α 1 1 ∧
        (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Ico 0 1, flowSpeed α s t = 1 ∧ ∀ j : Fin 3, 0 < k j s t) ∧
        P ε α V k f := by
  obtain ⟨hsmooth, hinext, hspd, hdk⟩ := isometricFlow_props L c biHelix4_unitFrenet
    contDiff_biHelix4Curve contDiff_biHelix4Frame contDiff_biHelix4Curv hL_iso hL_sm hc 1 1
  exact ⟨biHelix4Sign, bh4Curve L c, bh4Frame L, bh4Curv, bh4Speed L c, hsmooth, hinext,
    fun s _ t _ ↦ ⟨hspd s t, fun j ↦ biHelix4Curv_pos j s⟩, hP hspd hdk⟩

/-- Refutes the first printed curvature-evolution equation (for `∂_t k₀`) in $E_1^4$: a rigid
unit-speed translation of the timelike bi-helix along `V₀(0, 3)` satisfies `IsSmoothFrenetFlowOn`,
`IsInextensibleFlowOn`, unit speed, and strictly positive curvatures on `[0, 1] × [0, 1)`, yet
evaluating both sides at `(0, 0)` yields `0 ≠ -4 √2 / 3`. -/
theorem exists_counterexample_printed_thm_3_6_first :
    ∃ (ε : Fin 4 → ℝ) (α : ℝ → ℝ → Fin 4 → ℝ) (V : ℝ → ℝ → Fin 4 → Fin 4 → ℝ)
      (k : Fin 3 → ℝ → ℝ → ℝ) (f : Fin 4 → ℝ → ℝ → ℝ),
      IsSmoothFrenetFlowOn ε α V k f 1 1 ∧
        IsInextensibleFlowOn α 1 1 ∧
        (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Ico 0 1, flowSpeed α s t = 1 ∧ ∀ j : Fin 3, 0 < k j s t) ∧
        deriv (fun t' ↦ k 0 0 t') 0 ≠
          ε 0 * ε 1 * f 1 0 0 * k 0 0 0 ^ 2 +
            f 0 0 0 * arcDerivScalar α (k 0) 0 0 +
            arcDerivScalar α (arcDerivScalar α (f 1)) 0 0 -
            2 * ε 1 * ε 2 * arcDerivScalar α (f 2) 0 0 * k 1 0 0 -
            ε 1 * ε 2 * f 2 0 0 * arcDerivScalar α (k 1) 0 0 -
            ε 1 * ε 2 * f 1 0 0 * k 1 0 0 ^ 2 -
            ε 1 * ε 3 * f 3 0 0 * k 1 0 0 * k 2 0 0 := by
  let w₀ : Fin 4 → ℝ := biHelix4Frame 0 3
  let L : ℝ → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := fun _ ↦ LinearMap.id
  let c : ℝ → Fin 4 → ℝ := fun t ↦ t • w₀
  refine biHelix4_ce_witness L c (fun _ _ _ ↦ rfl) (fun _ ↦ contDiff_const)
    (contDiff_id.smul contDiff_const) fun hspd hdk ↦ ?_
  have hdt_α : ∀ s t : ℝ, deriv (fun t' ↦ bh4Curve L c s t') t = w₀ := fun s t ↦ by
    have hid : HasDerivAt (fun t' : ℝ ↦ t' • w₀) w₀ t := by
      simpa using (hasDerivAt_id t).smul_const w₀
    exact (hid.const_add (biHelix4Curve s)).deriv
  have hf_eq : ∀ i : Fin 4, ∀ s t : ℝ,
      bh4Speed L c i s t = biHelix4Sign i * minkowski1Inner w₀ (biHelix4Frame s i) :=
    fun i s t ↦ by rw [bh4Speed, hdt_α s t]; rfl
  have hf_val : ∀ i : Fin 4, bh4Speed L c i 0 0 = if i = 3 then 1 else 0 := fun i ↦ by
    rw [hf_eq i 0 0]
    have hp := (biHelix4_unitFrenet 0).isPseudoOrthonormalFrame
    rw [minkowski1Inner_def, hp.signedInner_eq 3 i]; fin_cases i <;> simp [biHelix4Sign]
  let φ : Fin 4 → ℝ → ℝ := fun i s ↦ minkowski1Inner w₀ (biHelix4Frame s i)
  have hd_φ0 : ∀ s : ℝ, HasDerivAt (φ 0) (biHelix4Curv 0 s * φ 1 s) s := fun s ↦ by
    have h := hasDerivAt_minkowski1Inner (hasDerivAt_const s w₀)
      (biHelix4_unitFrenet s).hasDerivAt_zero
    rw [minkowski1Inner_zero_left, zero_add, minkowski1Inner_smul_right] at h; exact h
  have hd_φ1 : ∀ s : ℝ,
      HasDerivAt (φ 1) (biHelix4Curv 0 s * φ 0 s + biHelix4Curv 1 s * φ 2 s) s := fun s ↦ by
    have h := hasDerivAt_minkowski1Inner (hasDerivAt_const s w₀)
      ((biHelix4_unitFrenet s).hasDerivAt_interior 0)
    rw [minkowski1Inner_zero_left, zero_add, minkowski1Inner_add_right,
      minkowski1Inner_smul_right, minkowski1Inner_smul_right] at h
    simpa [biHelix4Sign, φ] using h
  have hd_φ2 : ∀ s : ℝ,
      HasDerivAt (φ 2) (-(biHelix4Curv 1 s * φ 1 s) + biHelix4Curv 2 s * φ 3 s) s := fun s ↦ by
    have h := hasDerivAt_minkowski1Inner (hasDerivAt_const s w₀)
      ((biHelix4_unitFrenet s).hasDerivAt_interior 1)
    rw [minkowski1Inner_zero_left, zero_add, minkowski1Inner_add_right,
      minkowski1Inner_smul_right, minkowski1Inner_smul_right] at h
    simpa [biHelix4Sign, φ] using h
  have hφ_at0 : ∀ i : Fin 4, φ i 0 = if i = 3 then 1 else 0 := fun i ↦ by
    have hp := (biHelix4_unitFrenet 0).isPseudoOrthonormalFrame
    change minkowski1Inner (biHelix4Frame 0 3) (biHelix4Frame 0 i) = _
    rw [minkowski1Inner_def, hp.signedInner_eq 3 i]; fin_cases i <;> simp [biHelix4Sign]
  have hdf2 : arcDerivScalar (bh4Curve L c) (bh4Speed L c 2) 0 0 = biHelix4Curv 2 0 := by
    rw [arcDerivScalar_of_flowSpeed_eq_one _ (hspd 0 0)]
    have hfun : (fun s' ↦ bh4Speed L c 2 s' 0) = φ 2 := funext fun s' ↦ by
      rw [hf_eq 2 s' 0]; simp [biHelix4Sign, φ]
    rw [hfun, (hd_φ2 0).deriv, hφ_at0 1, hφ_at0 3]; norm_num
  have hdf1_fn : (fun s' ↦ arcDerivScalar (bh4Curve L c) (bh4Speed L c 1) s' 0) =
      fun s' ↦ biHelix4Curv 0 0 * φ 0 s' + biHelix4Curv 1 0 * φ 2 s' := funext fun s' ↦ by
    rw [arcDerivScalar_of_flowSpeed_eq_one _ (hspd s' 0)]
    have hfun : (fun x ↦ bh4Speed L c 1 x 0) = φ 1 := funext fun x ↦ by
      rw [hf_eq 1 x 0]; simp [biHelix4Sign, φ]
    rw [hfun, (hd_φ1 s').deriv]; rfl
  have hddf1 : arcDerivScalar (bh4Curve L c)
      (arcDerivScalar (bh4Curve L c) (bh4Speed L c 1)) 0 0 =
      biHelix4Curv 1 0 * biHelix4Curv 2 0 := by
    rw [arcDerivScalar_of_flowSpeed_eq_one _ (hspd 0 0), hdf1_fn]
    have hd := (((hd_φ0 0).const_mul (biHelix4Curv 0 0)).fun_add
      ((hd_φ2 0).const_mul (biHelix4Curv 1 0))).deriv
    rw [hd, hφ_at0 1, hφ_at0 3]; norm_num
  have hdk0 : arcDerivScalar (bh4Curve L c) (bh4Curv 0) 0 0 = 0 := by
    rw [arcDerivScalar_of_flowSpeed_eq_one _ (hspd 0 0)]; exact deriv_const 0 _
  have hdk1 : arcDerivScalar (bh4Curve L c) (bh4Curv 1) 0 0 = 0 := by
    rw [arcDerivScalar_of_flowSpeed_eq_one _ (hspd 0 0)]; exact deriv_const 0 _
  rw [hdk 0 0 0, hf_val 0, hf_val 1, hf_val 2, hf_val 3, hdk0, hdk1, hdf2, hddf1]
  simp [biHelix4Sign, bh4Curv, biHelix4Curv]

/-- Refutes the second printed curvature-evolution equation (for interior `∂_t k_{i-1}`) in
$E_1^4$: rotating the unit-speed timelike bi-helix in the `(V₁, V₃)` plane yields a smooth
inextensible unit-speed flow with strictly positive curvatures on `[0, 1] × [0, 1)`, yet at
`(0, 0)` with `i = 2` (`k₁`), `∂_t k₁ = 0 ≠ (√3)⁻¹`. -/
theorem exists_counterexample_printed_thm_3_6_second :
    ∃ (ε : Fin 4 → ℝ) (α : ℝ → ℝ → Fin 4 → ℝ) (V : ℝ → ℝ → Fin 4 → Fin 4 → ℝ)
      (k : Fin 3 → ℝ → ℝ → ℝ) (f : Fin 4 → ℝ → ℝ → ℝ),
      IsSmoothFrenetFlowOn ε α V k f 1 1 ∧
        IsInextensibleFlowOn α 1 1 ∧
        (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Ico 0 1, flowSpeed α s t = 1 ∧ ∀ j : Fin 3, 0 < k j s t) ∧
        deriv (fun t' ↦ k 1 0 t') 0 ≠
          -(ε 1 * ε 2) * arcDerivScalar α (fun s' t' ↦ frenetPsi V s' t' 1 2) 0 0 -
            (ε 1 * ε 2) * frenetPsi V 0 0 0 2 * k 0 0 0 := by
  let e₁ : Fin 4 → ℝ := biHelix4Frame 0 1
  let e₃ : Fin 4 → ℝ := biHelix4Frame 0 3
  have hp0 := (biHelix4_unitFrenet 0).isPseudoOrthonormalFrame
  have h11 : minkowski1Inner e₁ e₁ = 1 := by
    rw [minkowski1Inner_def, hp0.signedInner_self 1]; rfl
  have h33 : minkowski1Inner e₃ e₃ = 1 := by
    rw [minkowski1Inner_def, hp0.signedInner_self 3]; rfl
  have h13 : minkowski1Inner e₁ e₃ = 0 := by
    rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
  have h31 : minkowski1Inner e₃ e₁ = 0 := by rw [minkowski1Inner_comm, h13]
  let L : ℝ → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := planeRotLM e₁ e₃
  refine biHelix4_ce_witness L (fun _ ↦ 0) (minkowski1Inner_planeRotLM h11 h33 h13)
    (contDiff_planeRotLM e₁ e₃) contDiff_const fun hspd hdk ↦ ?_
  have hL0 : ∀ X, L 0 X = X := fun X ↦ by
    dsimp only [L, planeRotLM, LinearMap.coe_mk, AddHom.coe_mk]; simp
  have hpsi_fn : ∀ (a b : Fin 4) (s : ℝ), frenetPsi (bh4Frame L) s 0 a b =
      -(minkowski1Inner (biHelix4Frame s b) e₃ * minkowski1Inner e₁ (biHelix4Frame s a)) +
        minkowski1Inner (biHelix4Frame s b) e₁ * minkowski1Inner e₃ (biHelix4Frame s a) :=
    fun a b s ↦ by
      rw [frenetPsi_def, show (fun t' ↦ bh4Frame L s t' b) = (fun t' ↦ L t' (biHelix4Frame s b))
        from rfl, (hasDerivAt_planeRotLM_zero e₁ e₃ (biHelix4Frame s b)).deriv,
        show bh4Frame L s 0 a = biHelix4Frame s a from hL0 _,
        minkowski1Inner_add_left, minkowski1Inner_smul_left, minkowski1Inner_smul_left]; ring
  have hpsi02 : frenetPsi (bh4Frame L) 0 0 0 2 = 0 := by
    rw [hpsi_fn]
    have h23 : minkowski1Inner (biHelix4Frame 0 2) e₃ = 0 := by
      rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
    have h21 : minkowski1Inner (biHelix4Frame 0 2) e₁ = 0 := by
      rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
    rw [h23, h21]; ring
  have hd_psi12 : deriv (fun s' ↦ frenetPsi (bh4Frame L) s' 0 1 2) 0 = -(biHelix4Curv 2 0) := by
    have hda2 : HasDerivAt (fun s' ↦ biHelix4Frame s' 2)
        (-(biHelix4Curv 1 0) • e₁ + biHelix4Curv 2 0 • e₃) 0 := by
      simpa [biHelix4Sign, e₁, e₃] using (biHelix4_unitFrenet 0).hasDerivAt_interior 1
    have hda1 : HasDerivAt (fun s' ↦ biHelix4Frame s' 1)
        (biHelix4Curv 0 0 • biHelix4Frame 0 0 + biHelix4Curv 1 0 • biHelix4Frame 0 2) 0 := by
      simpa [biHelix4Sign] using (biHelix4_unitFrenet 0).hasDerivAt_interior 0
    have hd_23 := hasDerivAt_minkowski1Inner hda2 (hasDerivAt_const 0 e₃)
    have hd_21 := hasDerivAt_minkowski1Inner hda2 (hasDerivAt_const 0 e₁)
    rw [minkowski1Inner_zero_right, add_zero, minkowski1Inner_add_left,
      minkowski1Inner_smul_left, minkowski1Inner_smul_left, h13, h33, mul_zero, mul_one, zero_add]
      at hd_23
    rw [minkowski1Inner_zero_right, add_zero, minkowski1Inner_add_left,
      minkowski1Inner_smul_left, minkowski1Inner_smul_left, h11, h31, mul_zero, mul_one, add_zero]
      at hd_21
    have hprod :=
      ((hd_23.fun_mul (hasDerivAt_minkowski1Inner (hasDerivAt_const 0 e₁) hda1)).fun_neg).fun_add
        (hd_21.fun_mul (hasDerivAt_minkowski1Inner (hasDerivAt_const 0 e₃) hda1))
    have h23_0 : minkowski1Inner (biHelix4Frame 0 2) e₃ = 0 := by
      rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
    have h21_0 : minkowski1Inner (biHelix4Frame 0 2) e₁ = 0 := by
      rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
    rw [funext (hpsi_fn 1 2), hprod.deriv, h23_0, h21_0, h11, h31]; ring
  rw [hdk 1 0 0, arcDerivScalar_of_flowSpeed_eq_one _ (hspd 0 0), hd_psi12, hpsi02]
  simp only [biHelix4Sign, Matrix.cons_val_one, Matrix.cons_val_two, biHelix4Curv,
    mul_zero, zero_mul, sub_zero, ne_eq]
  norm_num; positivity

/-- Refutes the third printed curvature-evolution equation (for interior `∂_t k_i`) in $E_1^4$:
applying a Lorentz boost in the `(V₀, V₂)` plane to the unit-speed timelike bi-helix yields a
smooth inextensible unit-speed flow with strictly positive curvatures on `[0, 1] × [0, 1)`, yet at
`(0, 0)` with `i = 1` (`k₁`), `∂_t k₁ = 0 ≠ √3`. -/
theorem exists_counterexample_printed_thm_3_6_third :
    ∃ (ε : Fin 4 → ℝ) (α : ℝ → ℝ → Fin 4 → ℝ) (V : ℝ → ℝ → Fin 4 → Fin 4 → ℝ)
      (k : Fin 3 → ℝ → ℝ → ℝ) (f : Fin 4 → ℝ → ℝ → ℝ),
      IsSmoothFrenetFlowOn ε α V k f 1 1 ∧
        IsInextensibleFlowOn α 1 1 ∧
        (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Ico 0 1, flowSpeed α s t = 1 ∧ ∀ j : Fin 3, 0 < k j s t) ∧
        deriv (fun t' ↦ k 1 0 t') 0 ≠
          arcDerivScalar α (fun s' t' ↦ frenetPsi V s' t' 2 1) 0 0 -
            (ε 2 * ε 3) * frenetPsi V 0 0 3 1 * k 2 0 0 := by
  let e₀ : Fin 4 → ℝ := biHelix4Frame 0 0
  let e₂ : Fin 4 → ℝ := biHelix4Frame 0 2
  have hp0 := (biHelix4_unitFrenet 0).isPseudoOrthonormalFrame
  have h00 : minkowski1Inner e₀ e₀ = -1 := by
    rw [minkowski1Inner_def, hp0.signedInner_self 0]; rfl
  have h22 : minkowski1Inner e₂ e₂ = 1 := by
    rw [minkowski1Inner_def, hp0.signedInner_self 2]; rfl
  have h02 : minkowski1Inner e₀ e₂ = 0 := by
    rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
  have h20 : minkowski1Inner e₂ e₀ = 0 := by rw [minkowski1Inner_comm, h02]
  let L : ℝ → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := planeBoostLM e₀ e₂
  refine biHelix4_ce_witness L (fun _ ↦ 0) (minkowski1Inner_planeBoostLM h00 h22 h02)
    (contDiff_planeBoostLM e₀ e₂) contDiff_const fun hspd hdk ↦ ?_
  have hL0 : ∀ X, L 0 X = X := fun X ↦ by
    dsimp only [L, planeBoostLM, LinearMap.coe_mk, AddHom.coe_mk]; simp
  have hpsi_fn : ∀ (a b : Fin 4) (s : ℝ), frenetPsi (bh4Frame L) s 0 a b =
      minkowski1Inner (biHelix4Frame s b) e₂ * minkowski1Inner e₀ (biHelix4Frame s a) -
        minkowski1Inner (biHelix4Frame s b) e₀ * minkowski1Inner e₂ (biHelix4Frame s a) :=
    fun a b s ↦ by
      rw [frenetPsi_def, show (fun t' ↦ bh4Frame L s t' b) = (fun t' ↦ L t' (biHelix4Frame s b))
        from rfl, (hasDerivAt_planeBoostLM_zero e₀ e₂ (biHelix4Frame s b)).deriv,
        show bh4Frame L s 0 a = biHelix4Frame s a from hL0 _,
        minkowski1Inner_add_left, minkowski1Inner_smul_left, minkowski1Inner_smul_left]; ring
  have hpsi31 : frenetPsi (bh4Frame L) 0 0 3 1 = 0 := by
    rw [hpsi_fn]
    have h12 : minkowski1Inner (biHelix4Frame 0 1) e₂ = 0 := by
      rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
    have h10 : minkowski1Inner (biHelix4Frame 0 1) e₀ = 0 := by
      rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
    rw [h12, h10]; ring
  have hd_psi21 : deriv (fun s' ↦ frenetPsi (bh4Frame L) s' 0 2 1) 0 = biHelix4Curv 0 0 := by
    have hda1 : HasDerivAt (fun s' ↦ biHelix4Frame s' 1)
        (biHelix4Curv 0 0 • e₀ + biHelix4Curv 1 0 • e₂) 0 := by
      simpa [biHelix4Sign, e₀, e₂] using (biHelix4_unitFrenet 0).hasDerivAt_interior 0
    have hda2 : HasDerivAt (fun s' ↦ biHelix4Frame s' 2)
        (-(biHelix4Curv 1 0) • biHelix4Frame 0 1 + biHelix4Curv 2 0 • biHelix4Frame 0 3) 0 := by
      simpa [biHelix4Sign] using (biHelix4_unitFrenet 0).hasDerivAt_interior 1
    have hd_12 := hasDerivAt_minkowski1Inner hda1 (hasDerivAt_const 0 e₂)
    have hd_10 := hasDerivAt_minkowski1Inner hda1 (hasDerivAt_const 0 e₀)
    rw [minkowski1Inner_zero_right, add_zero, minkowski1Inner_add_left,
      minkowski1Inner_smul_left, minkowski1Inner_smul_left, h02, h22, mul_zero, mul_one, zero_add]
      at hd_12
    rw [minkowski1Inner_zero_right, add_zero, minkowski1Inner_add_left,
      minkowski1Inner_smul_left, minkowski1Inner_smul_left, h00, h20, mul_zero, add_zero]
      at hd_10
    have hprod := (hd_12.fun_mul (hasDerivAt_minkowski1Inner (hasDerivAt_const 0 e₀) hda2)).fun_sub
      (hd_10.fun_mul (hasDerivAt_minkowski1Inner (hasDerivAt_const 0 e₂) hda2))
    have h12_0 : minkowski1Inner (biHelix4Frame 0 1) e₂ = 0 := by
      rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
    have h10_0 : minkowski1Inner (biHelix4Frame 0 1) e₀ = 0 := by
      rw [minkowski1Inner_def, hp0.signedInner_of_ne (by decide)]
    rw [funext (hpsi_fn 2 1), hprod.deriv, h12_0, h10_0, h02, h22]; ring
  rw [hdk 1 0 0, arcDerivScalar_of_flowSpeed_eq_one _ (hspd 0 0), hd_psi21, hpsi31]
  simp only [mul_zero, zero_mul, sub_zero, biHelix4Curv, ne_eq]
  exact ne_of_lt (by positivity)

end BiHelix4AndThm36FirstThree

section CounterexampleThm36Fourth

/-- Refutes the fourth printed curvature-evolution equation (for terminal `∂_t k_{n-1}`) in
$E_1^3$: a non-congruent evolving unit-speed timelike helix satisfies `IsSmoothFrenetFlowOn`,
`IsInextensibleFlowOn`, unit speed, and strictly positive curvatures on `[0, 1] × [0, 1)`, yet at
`(0, 0)` its LHS is `cosh 1 > 0` while its printed RHS is `-cosh 1 < 0`. -/
theorem exists_counterexample_printed_thm_3_6_fourth :
    ∃ (ε : Fin 3 → ℝ) (α : ℝ → ℝ → Fin 3 → ℝ) (V : ℝ → ℝ → Fin 3 → Fin 3 → ℝ)
      (k : Fin 2 → ℝ → ℝ → ℝ) (f : Fin 3 → ℝ → ℝ → ℝ),
      IsSmoothFrenetFlowOn ε α V k f 1 1 ∧
        IsInextensibleFlowOn α 1 1 ∧
        (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Ico 0 1, flowSpeed α s t = 1 ∧ 0 < k 0 s t ∧ 0 < k 1 s t) ∧
        deriv (fun t' ↦ k 1 0 t') 0 ≠
          -(ε 1 * ε 2) * arcDerivScalar α (fun s' t' ↦ frenetPsi V s' t' 1 2) 0 0 -
            (ε 1 * ε 2) * frenetPsi V 0 0 0 2 * k 0 0 0 := by
  let ε : Fin 3 → ℝ := ![-1, 1, 1]
  let α : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦
    ![Real.cosh (t + 1) * Real.sinh s, Real.cosh (t + 1) * Real.cosh s, Real.sinh (t + 1) * s]
  let V : ℝ → ℝ → Fin 3 → Fin 3 → ℝ := fun s t i ↦ match i with
    | 0 => ![Real.cosh (t + 1) * Real.cosh s, Real.cosh (t + 1) * Real.sinh s, Real.sinh (t + 1)]
    | 1 => ![Real.sinh s, Real.cosh s, 0]
    | 2 => ![-(Real.sinh (t + 1) * Real.cosh s), -(Real.sinh (t + 1) * Real.sinh s),
        -Real.cosh (t + 1)]
  let k : Fin 2 → ℝ → ℝ → ℝ := fun j _ t ↦ match j with
    | 0 => Real.cosh (t + 1) | 1 => Real.sinh (t + 1)
  let f : Fin 3 → ℝ → ℝ → ℝ :=
    fun i s t ↦ ε i * minkowski1Inner (deriv (fun t' ↦ α s t') t) (V s t i)
  have hframe : ∀ s t : ℝ, IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V s t) := fun s t ↦ by
    rw [isPseudoOrthonormalFrame_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ε], fun a b ↦ ?_⟩
    rw [← minkowski1Inner_def]
    fin_cases a <;> fin_cases b <;>
      simp [V, ε, minkowski1Inner_succ, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [cosh_sq_eq] <;> ring
  have hunit : ∀ s t : ℝ,
      HasUnitFrenetFrameAt ε (fun s' ↦ α s' t) (fun s' ↦ V s' t) (fun j s' ↦ k j s' t) s :=
    fun s t ↦ by
      rw [hasUnitFrenetFrameAt_iff]
      refine ⟨hframe s t, ?_, ?_, fun j ↦ ?_, ?_⟩
      · refine (hasDerivAt_vec3 ((Real.hasDerivAt_sinh s).const_mul _)
          ((Real.hasDerivAt_cosh s).const_mul _) ((hasDerivAt_id s).const_mul _)).congr_deriv ?_
        ext i; fin_cases i <;> simp [V]
      · refine (hasDerivAt_vec3 ((Real.hasDerivAt_cosh s).const_mul _)
          ((Real.hasDerivAt_sinh s).const_mul _) (hasDerivAt_const s _)).congr_deriv ?_
        ext i; fin_cases i <;> simp [V, k]
      · fin_cases j
        refine (hasDerivAt_vec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s)
          (hasDerivAt_const s (0 : ℝ))).congr_deriv ?_
        ext i; fin_cases i <;> simp [V, ε, k] <;> ring_nf <;> simp only [cosh_sq_eq] <;> ring
      · refine (hasDerivAt_vec3 ((Real.hasDerivAt_cosh s).const_mul _).neg
          ((Real.hasDerivAt_sinh s).const_mul _).neg (hasDerivAt_const s _)).congr_deriv ?_
        ext i; fin_cases i <;> simp [V, ε, k]
  have hch : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cosh (p.2 + 1)) :=
    Real.contDiff_cosh.comp (contDiff_snd.add contDiff_const)
  have hsh : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sinh (p.2 + 1)) :=
    Real.contDiff_sinh.comp (contDiff_snd.add contDiff_const)
  have hcs : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cosh p.1) := Real.contDiff_cosh.comp contDiff_fst
  have hss : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sinh p.1) := Real.contDiff_sinh.comp contDiff_fst
  have hα_cd : ContDiff ℝ ⊤ (Function.uncurry α) :=
    contDiff_vec3 (hch.mul hss) (hch.mul hcs) (hsh.mul contDiff_fst)
  have hV_cd : ∀ i : Fin 3, ContDiff ℝ ⊤ (Function.uncurry fun s t ↦ V s t i) := fun i ↦ by
    fin_cases i
    · exact contDiff_vec3 (hch.mul hcs) (hch.mul hss) hsh
    · exact contDiff_vec3 hss hcs contDiff_const
    · exact contDiff_vec3 (hsh.mul hcs).neg (hsh.mul hss).neg hch.neg
  have hflow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun t' ↦ α s t') (∑ i : Fin 3, f i s t • V s t i) t := fun s _ t _ ↦ by
    have hdiff : DifferentiableAt ℝ (fun t' ↦ α s t') t :=
      differentiableAt_t_of_contDiffAt hα_cd.contDiffAt
    have hexp := eq_sum_dualOneForm_smul (isCausalSignVec_singleTimelikeSign 0) (hframe s t)
      (deriv (fun t' ↦ α s t') t)
    have hsum : deriv (fun t' ↦ α s t') t = ∑ i : Fin 3, f i s t • V s t i := by
      conv_lhs => rw [hexp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dualOneForm_apply, ← minkowski1Inner_def]
    exact hdiff.hasDerivAt.congr_deriv hsum
  obtain ⟨hsmooth, hinext, hspd⟩ := isSmoothFrenetFlowOn_of_unitFrenet hunit hflow
    (fun _ _ _ _ ↦ hα_cd.contDiffAt) (fun _ _ _ _ i ↦ (hV_cd i).contDiffAt)
    (fun _ _ _ _ j ↦ by fin_cases j <;> [exact hch.contDiffAt; exact hsh.contDiffAt])
    (fun _ _ _ _ i ↦ contDiffAt_const.mul
      (contDiffAt_minkowski1Inner (contDiffAt_deriv_t hα_cd.contDiffAt) (hV_cd i).contDiffAt))
  refine ⟨ε, α, V, k, f, hsmooth, hinext,
    fun s _ t ht ↦ ⟨hspd s t, Real.cosh_pos (t + 1), Real.sinh_pos_iff.mpr (by linarith [ht.1])⟩,
    ?_⟩
  have hdt_V2 : ∀ s : ℝ, HasDerivAt (fun t' ↦ V s t' 2)
      ![-(Real.cosh 1 * Real.cosh s), -(Real.cosh 1 * Real.sinh s), -Real.sinh 1] 0 := fun s ↦ by
    simpa using hasDerivAt_vec3
      ((hasDerivAt_sinh_add_one 0).mul_const (Real.cosh s)).neg
      ((hasDerivAt_sinh_add_one 0).mul_const (Real.sinh s)).neg
      (hasDerivAt_cosh_add_one 0).neg
  have hpsi12 : (fun s' ↦ frenetPsi V s' 0 1 2) = fun _ ↦ 0 := funext fun s' ↦ by
    rw [frenetPsi_def, (hdt_V2 s').deriv, minkowski1Inner_succ, Fin.sum_univ_two]
    dsimp [V]; ring
  have hpsi02 : frenetPsi V 0 0 0 2 = 1 := by
    rw [frenetPsi_def, (hdt_V2 0).deriv, minkowski1Inner_succ, Fin.sum_univ_two]
    dsimp [V]; simp only [zero_add, Real.cosh_zero, Real.sinh_zero]; linarith [cosh_sq_eq 1]
  have hdt_k1 : deriv (fun t' ↦ k 1 0 t') 0 = Real.cosh 1 := by
    change deriv (fun t' ↦ Real.sinh (t' + 1)) 0 = Real.cosh 1
    rw [(hasDerivAt_sinh_add_one 0).deriv, zero_add]
  rw [hdt_k1, arcDerivScalar_of_flowSpeed_eq_one _ (hspd 0 0), hpsi12, deriv_const 0 0, hpsi02]
  simp [ε, k]; linarith [Real.cosh_pos 1]

end CounterexampleThm36Fourth

end Papers.arxiv_1302_6082
