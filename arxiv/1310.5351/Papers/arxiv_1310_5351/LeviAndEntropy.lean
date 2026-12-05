module

public import Papers.arxiv_1310_5351.Defs

import PaperLib.Algebra.Lie.SemisimpleProduct
import PaperLib.Analysis.ODE.PeanoBaker.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normed

/-!
# Levi–Malcev Evolution Factorization, Semisimple Trace Vanishing, and Topological Entropy

Proves Lemma 1 (the Levi–Malcev evolution decomposition $\Phi(t) = \Phi^{\mathfrak{h}}(t)
\Phi^{\mathfrak{m}}(t)$), the semisimple trace-vanishing identity making
${\lambda_p^{\mathfrak{h}}}^* = 0$ identically, and the basic properties of spanning cardinality
and topological entropy stated in Section 2 of G. K. Befekadu,
*A brief remark on the topological entropy for linear switched systems* (`arXiv:1310.5351`).

## Main declarations

- `Papers.arxiv_1310_5351.hasDerivAt_leviMalcev_prod_of_eventuallyEq_const`:
  piecewise differentiation formula (`Eq2.8`) for $\Phi^{\mathfrak{h}}(t)\Phi^{\mathfrak{m}}(t)$.
- `Papers.arxiv_1310_5351.evolOp_eq_mul_of_add`,
  `Papers.arxiv_1310_5351.evolOp_eq_mul_leviMalcev`: Lemma 1 (`lem:L1`, `Eq2.5`), proving
  $\Phi(t) = \Phi^{\mathfrak{h}}(t)\Phi^{\mathfrak{m}}(t)$ for every admissible switching signal.
- `Papers.arxiv_1310_5351.trace_eq_zero_of_isSemisimple_lieHom`,
  `Papers.arxiv_1310_5351.trace_eq_zero_of_leviMalcev`,
  `Papers.arxiv_1310_5351.det_evolOp_semisimple_eq_one`,
  `Papers.arxiv_1310_5351.charLyapunovExp_semisimple_eq_zero`: every element of a semisimple
  matrix Lie subalgebra has trace zero, so $\det\Phi^{\mathfrak{h}}(t) = 1$ and
  ${\lambda_p^{\mathfrak{h}}}^* = 0$ identically.
- `Papers.arxiv_1310_5351.spanningMincard_lt_top`,
  `Papers.arxiv_1310_5351.spanningMincard_antitone_eps`,
  `Papers.arxiv_1310_5351.topologicalEntropy_nonneg`,
  `Papers.arxiv_1310_5351.topologicalEntropy_union`,
  `Papers.arxiv_1310_5351.topologicalEntropy_biUnion`: Properties (i)–(ii) of minimal spanning
  cardinality (`Eq2.10`) and topological entropy (`Eq2.11`), plus the monotone right-limit
  characterization `Papers.arxiv_1310_5351.tendsto_entropyAtScale`.

## Source correspondence

Corresponds to Lemma 1 (`lem:L1`, `Eq2.5`–`Eq2.8`) and the stated properties of
(`Eq2.10`)–(`Eq2.11`) in Section 2 (`sec:prelim`) of `main.tex`
(`arXiv:1310.5351`), along with the semisimple trace identity underlying (`Eq3.4`)–(`Eq3.5`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3.
-/

public section

namespace Papers.arxiv_1310_5351

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Lemma 1: Levi–Malcev factorization of the evolution operator -/

section LeviMalcevFactorization

open scoped Matrix.Norms.Operator

variable {P ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Differentiation identity (`Eq2.8`) for $\Phi^{\mathfrak{h}}(t)\Phi^{\mathfrak{m}}(t)$ at
any interior point `t ∈ (0, b)` where `σ` is locally constant. -/
theorem hasDerivAt_leviMalcev_prod_of_eventuallyEq_const [Finite P]
    (A_m A_h : P → Matrix ι ι ℝ) {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ)
    {b t : ℝ} (ht : t ∈ Ioo 0 b) (hloc : σ =ᶠ[nhds t] Function.const ℝ (σ t)) :
    HasDerivAt (fun s ↦ evolOp A_h σ s * evolOpM A_m A_h σ s)
      ((A_h (σ t) + A_m (σ t)) * (evolOp A_h σ t * evolOpM A_m A_h σ t)) t := by
  have hd_h := hasDerivAt_evolOp_of_eventuallyEq_const A_h hσ ht hloc
  have hd_m := hasDerivAt_evolOpM_of_eventuallyEq_const A_m A_h hσ ht hloc
  refine (hd_h.mul hd_m).congr_deriv ?_
  have hinv := evolOp_mul_inv A_h hσ ht.1.le
  simp only [conjRadicalPath_apply]
  calc A_h (σ t) * evolOp A_h σ t * evolOpM A_m A_h σ t +
        evolOp A_h σ t *
          ((evolOp A_h σ t)⁻¹ * A_m (σ t) * evolOp A_h σ t * evolOpM A_m A_h σ t)
    _ = A_h (σ t) * (evolOp A_h σ t * evolOpM A_m A_h σ t) +
        (evolOp A_h σ t * (evolOp A_h σ t)⁻¹) *
          (A_m (σ t) * (evolOp A_h σ t * evolOpM A_m A_h σ t)) := by noncomm_ring
    _ = (A_h (σ t) + A_m (σ t)) * (evolOp A_h σ t * evolOpM A_m A_h σ t) := by
        rw [hinv, one_mul, add_mul]

/-- Additive evolution factorization: whenever `∀ p, A p = A_m p + A_h p`, every admissible
switching signal `σ` satisfies `evolOp A σ t = evolOp A_h σ t * evolOpM A_m A_h σ t` for `t ≥ 0`.
-/
theorem evolOp_eq_mul_of_add [Finite P] (A A_m A_h : P → Matrix ι ι ℝ)
    (hadd : ∀ p, A p = A_m p + A_h p) {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ)
    {t : ℝ} (ht : 0 ≤ t) :
    evolOp A σ t = evolOp A_h σ t * evolOpM A_m A_h σ t := by
  let _ : TopologicalSpace (Matrix ι ι ℝ) := Matrix.linftyOpTopologicalSpace ι ι ℝ
  have hbp_A := isBoundedIntegrableOn_switchedMatrixPath A hσ ht
  have hcont_A : ContinuousOn (evolOp A σ) (Icc 0 t) := by
    have heq : evolOp A σ = TauCeti.dysonSeriesLeft (switchedMatrixPath A σ) :=
      funext (evolOp_def A σ)
    rw [heq]
    exact PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hbp_A
  have hcont_h : ContinuousOn (evolOp A_h σ) (Icc 0 t) := by
    have heq : evolOp A_h σ = TauCeti.dysonSeriesLeft (switchedMatrixPath A_h σ) :=
      funext (evolOp_def A_h σ)
    rw [heq]
    exact PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn
      (isBoundedIntegrableOn_switchedMatrixPath A_h hσ ht)
  have hcont_m : ContinuousOn (evolOpM A_m A_h σ) (Icc 0 t) := by
    have heq : evolOpM A_m A_h σ = TauCeti.dysonSeriesLeft (conjRadicalPath A_m A_h σ) :=
      funext (evolOpM_def A_m A_h σ)
    rw [heq]
    exact PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn
      (isBoundedIntegrableOn_conjRadicalPath A_m A_h hσ ht)
  let Z : ℝ → Matrix ι ι ℝ := fun s ↦ evolOp A_h σ s * evolOpM A_m A_h σ s
  have hcont_Z : ContinuousOn Z (Icc 0 t) := hcont_h.mul hcont_m
  have hZ_bp := PeanoBaker.isBoundedIntegrableOn_of_continuousOn ht hcont_Z
  have hAZ_bp := hbp_A.mul hZ_bp
  have h0 : evolOp A σ 0 = Z 0 := by simp [Z]
  have hA_int : ∀ r ∈ Icc 0 t,
      evolOp A σ r =
        evolOp A σ 0 + ∫ s in (0 : ℝ)..r, switchedMatrixPath A σ s * evolOp A σ s :=
    fun r hr ↦ by
      simpa only [evolOp_zero, switchedMatrixPath_apply] using evolOp_eq_one_add_integral A hσ ht hr
  have hZ_int : ∀ r ∈ Icc 0 t,
      Z r = Z 0 + ∫ s in (0 : ℝ)..r, switchedMatrixPath A σ s * Z s := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp
    obtain ⟨Q, hQ⟩ := (isAdmissibleSwitching_iff.mp hσ) r hr.1
    have hcont_Zr : ContinuousOn Z (Icc 0 r) :=
      hcont_Z.mono (Icc_subset_Icc_right hr.2)
    have hint_r : IntervalIntegrable (fun s ↦ switchedMatrixPath A σ s * Z s) volume 0 r :=
      hAZ_bp.intervalIntegrable_of_mem (left_mem_Icc.mpr ht) hr
    have hderiv_r : ∀ s ∈ Ioo 0 r \ (Q : Set ℝ),
        HasDerivAt Z (switchedMatrixPath A σ s * Z s) s := by
      intro s hs
      have hds := hasDerivAt_leviMalcev_prod_of_eventuallyEq_const A_m A_h hσ hs.1 (hQ s hs)
      refine hds.congr_deriv ?_
      rw [switchedMatrixPath_apply, hadd (σ s), add_comm (A_m (σ s)) (A_h (σ s))]
    have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le Z
      (fun s ↦ switchedMatrixPath A σ s * Z s) hr0.le Q.countable_toSet hcont_Zr hderiv_r
      hint_r
    rw [hftc]
    abel
  exact PeanoBaker.eqOn_of_hasDeriv_mul_left_of_isBoundedIntegrableOn hbp_A hcont_A hcont_Z h0
    hA_int hZ_int ⟨ht, le_rfl⟩

/-- **Lemma 1 (Levi–Malcev evolution decomposition, `lem:L1`, `Eq2.5`)**: given a Levi–Malcev
decomposition $A_p = A_p^{\mathfrak{m}} + A_p^{\mathfrak{h}}$ and any admissible switching signal
$\sigma$, the evolution operator factors as $\Phi(t) = \Phi^{\mathfrak{h}}(t)\Phi^{\mathfrak{m}}(t)$
for all $t \ge 0$. -/
theorem evolOp_eq_mul_leviMalcev [Finite P] {A A_m A_h : P → Matrix ι ι ℝ}
    (hdecomp : IsLeviMalcevDecomp A A_m A_h) {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ)
    {t : ℝ} (ht : 0 ≤ t) :
    evolOp A σ t = evolOp A_h σ t * evolOpM A_m A_h σ t := by
  rw [isLeviMalcevDecomp_def] at hdecomp
  rcases hdecomp with ⟨_, _, _, hadd, _⟩
  exact evolOp_eq_mul_of_add A A_m A_h hadd hσ ht

end LeviMalcevFactorization

/-! ### 2. Semisimple trace vanishing and Lyapunov determinant exponent -/

section SemisimpleTrace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {P ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any Lie algebra homomorphism from a semisimple real Lie algebra into `Matrix ι ι ℝ` lands in
trace-zero matrices (`sl`), since a semisimple Lie algebra equals its own derived ideal. -/
theorem trace_eq_zero_of_isSemisimple_lieHom {h : Type*} [LieRing h] [LieAlgebra ℝ h]
    [LieAlgebra.IsSemisimple ℝ h] (φ : h →ₗ⁅ℝ⁆ Matrix ι ι ℝ) (y : h) :
    (φ y).trace = 0 := by
  have htop : LieAlgebra.derivedSeries ℝ h 1 = ⊤ :=
    LieAlgebra.IsSemisimple.derivedSeries_one_eq_top ℝ h
  have hy : y ∈ (LieAlgebra.derivedSeries ℝ h 1 : Submodule ℝ h) := by
    rw [htop]
    exact Submodule.mem_top
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨u, v, rfl⟩
    change (φ ⁅u, v⁆).trace = 0
    rw [φ.map_lie, LieRing.of_associative_ring_bracket, Matrix.trace_sub,
      Matrix.trace_mul_comm (φ u), sub_self]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [map_add, Matrix.trace_add, ih1, ih2]
  | smul r _ _ ih => simp [map_smul, Matrix.trace_smul, ih]

/-- In every Levi–Malcev decomposition of a matrix Lie algebra, the semisimple summands $A_p^h$
have trace zero for all $p \in \mathcal{P}$. -/
theorem trace_eq_zero_of_leviMalcev {A A_m A_h : P → Matrix ι ι ℝ}
    (hdecomp : IsLeviMalcevDecomp A A_m A_h) (p : P) :
    (A_h p).trace = 0 := by
  rw [isLeviMalcevDecomp_def] at hdecomp
  rcases hdecomp with ⟨h, hss, _, _, _, hy⟩
  obtain ⟨y, hy_eq⟩ := hy p
  let _ : LieAlgebra.IsSemisimple ℝ h := hss
  let φ : h →ₗ⁅ℝ⁆ Matrix ι ι ℝ := (generatedLieAlgebra A).incl.comp h.incl
  have htr := trace_eq_zero_of_isSemisimple_lieHom φ y
  simpa [φ, hy_eq] using htr

/-- For any trace-zero mode family `A_h` and admissible switching `σ`, `det (evolOp A_h σ t) = 1`
for all `t ≥ 0`. -/
theorem det_evolOp_semisimple_eq_one [Finite P] {A_h : P → Matrix ι ι ℝ}
    (htr : ∀ p, (A_h p).trace = 0) {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ)
    {t : ℝ} (ht : 0 ≤ t) :
    (evolOp A_h σ t).det = 1 := by
  rw [det_evolOp_eq_exp_integral_trace A_h hσ ht]
  simp [htr]

/-- Along any admissible switching signal `σ`, the characteristic Lyapunov determinant exponent
(`Eq3.4`) of a trace-zero (in particular, semisimple) evolution $\Phi^{\mathfrak{h}}(t)$ vanishes
identically. -/
theorem charLyapunovExp_semisimple_eq_zero [Finite P] {A_h : P → Matrix ι ι ℝ}
    (htr : ∀ p, (A_h p).trace = 0) {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ) :
    charLyapunovExp (evolOp A_h σ) = 0 := by
  rw [charLyapunovExp_def]
  have hev :
      (fun t : ℝ ↦ if (evolOp A_h σ t).det = 0 then ⊥
        else ((Real.log |(evolOp A_h σ t).det| / t : ℝ) : EReal)) =ᶠ[atTop]
      fun _ ↦ (0 : EReal) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [det_evolOp_semisimple_eq_one htr hσ (zero_le_one.trans ht)]
    simp
  rw [Filter.limsup_congr hev, Filter.limsup_const]

end SemisimpleTrace

/-! ### 3. Spanning cardinality and topological entropy properties (`Eq2.10`–`Eq2.11`) -/

section EntropyProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Property (i) of $r(T, \epsilon, \mathscr{K}, \Phi_t)$ (`Eq2.10`)**: when $\Phi$ is
continuous on $[0, T]$ ($T \ge 0$), $K \subseteq X$ is compact, and $\epsilon > 0$, there exists a
finite $(T, \epsilon)$-spanning subset of $X$ for $K$, so `spanningMincard Φ X K T ε < ⊤`. -/
theorem spanningMincard_lt_top {Φ : ℝ → Matrix ι ι ℝ} {X K : Set (EuclideanSpace ℝ ι)}
    {T ε : ℝ} (hT : 0 ≤ T) (hΦ : ContinuousOn Φ (Icc 0 T))
    (hKX : K ⊆ X) (hK : IsCompact K) (hε : 0 < ε) :
    spanningMincard Φ X K T ε < ⊤ := by
  classical
  let g : ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t)
  have hg_cont : ContinuousOn (fun t ↦ ‖g t‖) (Icc 0 T) :=
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn hΦ).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hC_nonneg : 0 ≤ C := by
    have h0 := hC 0 ⟨le_rfl, hT⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact (norm_nonneg _).trans h0
  have hC_bound : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ C := fun t ht ↦ by
    have h := hC t ht
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨S, hSK, hSfin, hScov⟩ := finite_cover_balls_of_compact hK hδ
  let F : Finset (EuclideanSpace ℝ ι) := hSfin.toFinset
  have hFX : (F : Set (EuclideanSpace ℝ ι)) ⊆ X := by
    simpa [F, hSfin.coe_toFinset] using hSK.trans hKX
  have hspan : IsSpanningSet Φ X K T ε (F : Set (EuclideanSpace ℝ ι)) := by
    rw [isSpanningSet_iff]
    refine ⟨hFX, fun x hx ↦ ?_⟩
    obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hScov hx)
    refine ⟨y, ?_, fun t ht ↦ ?_⟩
    · simpa [F, hSfin.mem_toFinset] using hyS
    · have hdiff : Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) y = g t (x - y) := by
        simp [g, map_sub]
      rw [hdiff]
      have hdist : ‖x - y‖ < δ := by simpa [dist_eq_norm] using hxy
      calc ‖g t (x - y)‖
        _ ≤ ‖g t‖ * ‖x - y‖ := (g t).le_opNorm (x - y)
        _ ≤ C * δ := mul_le_mul (hC_bound t ht) hdist.le (norm_nonneg _) hC_nonneg
        _ ≤ ε := by
            dsimp [δ]
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
  exact lt_of_le_of_lt (spanningMincard_le_card hspan) (WithTop.coe_lt_top F.card)

/-- Any spanning set for a nonempty set `K` is nonempty, so `1 ≤ spanningMincard Φ X K T ε`. -/
theorem one_le_spanningMincard {Φ : ℝ → Matrix ι ι ℝ} {X K : Set (EuclideanSpace ℝ ι)}
    (hKne : K.Nonempty) (T ε : ℝ) :
    1 ≤ spanningMincard Φ X K T ε := by
  rw [spanningMincard_def]
  refine le_iInf₂ fun F hF ↦ ?_
  obtain ⟨x, hx⟩ := hKne
  obtain ⟨y, hyF, _⟩ := (isSpanningSet_iff.mp hF).2 x hx
  exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨y, hyF⟩)

/-- For `K = ∅`, `∅` is a `(T, ε)`-spanning set so `spanningMincard Φ X ∅ T ε = 0`. -/
@[simp]
theorem spanningMincard_empty (Φ : ℝ → Matrix ι ι ℝ) (X : Set (EuclideanSpace ℝ ι))
    (T ε : ℝ) :
    spanningMincard Φ X ∅ T ε = 0 := by
  have hspan : IsSpanningSet Φ X ∅ T ε ((∅ : Finset (EuclideanSpace ℝ ι)) : Set _) :=
    isSpanningSet_iff.mpr ⟨by simp, fun _ hx ↦ hx.elim⟩
  exact le_antisymm (by simpa using spanningMincard_le_card hspan) bot_le

/-- **Property (ii) of $r(T, \epsilon, \mathscr{K}, \Phi_t)$ (`Eq2.10`)**: `spanningMincard` is
antitone in $\epsilon$. -/
theorem spanningMincard_antitone_eps (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι))
    (T : ℝ) :
    Antitone (fun ε ↦ spanningMincard Φ X K T ε) := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [spanningMincard_def, spanningMincard_def]
  refine le_iInf₂ fun F hF ↦ iInf₂_le F ?_
  rw [isSpanningSet_iff]
  obtain ⟨hFX, hcov⟩ := isSpanningSet_iff.mp hF
  refine ⟨hFX, fun x hx ↦ ?_⟩
  obtain ⟨y, hyF, hyb⟩ := hcov x hx
  exact ⟨y, hyF, fun t ht ↦ (hyb t ht).trans hε⟩

/-- Strict-inequality form of Property (ii): `ε₁ < ε₂ → r(T, ε₂) ≤ r(T, ε₁)`. -/
theorem spanningMincard_le_of_lt {Φ : ℝ → Matrix ι ι ℝ} {X K : Set (EuclideanSpace ℝ ι)}
    {T ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) :
    spanningMincard Φ X K T ε₂ ≤ spanningMincard Φ X K T ε₁ :=
  spanningMincard_antitone_eps Φ X K T hε.le

private lemma log_nat_mono_of_pos {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    Real.log (k₁ : ℝ) ≤ Real.log (k₂ : ℝ) :=
  Real.log_le_log (Nat.cast_pos.mpr hk₁) (Nat.cast_le.mpr hk)

/-- Monotonicity of `enatLogDiv r T` in `r : ℕ∞` when `0 < T`. -/
theorem enatLogDiv_mono {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂) {T : ℝ} (hT : 0 < T) :
    enatLogDiv r₁ T ≤ enatLogDiv r₂ T := by
  cases r₂ with
  | top => simp [enatLogDiv_top]
  | coe k₂ =>
    cases r₁ with
    | top => exact absurd hr (not_le_of_gt (WithTop.coe_lt_top k₂))
    | coe k₁ =>
      have hk : k₁ ≤ k₂ := Nat.cast_le.mp hr
      rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
      · rw [Nat.cast_zero, enatLogDiv_zero]
        exact bot_le
      · have hk₂ : 0 < k₂ := hk₁.trans_le hk
        rw [enatLogDiv_natCast_of_pos hk₁, enatLogDiv_natCast_of_pos hk₂, EReal.coe_le_coe_iff]
        exact div_le_div_of_nonneg_right (log_nat_mono_of_pos hk₁ hk) hT.le

private lemma zero_le_enatLogDiv_of_one_le {r : ℕ∞} (hr : 1 ≤ r) {T : ℝ} (hT : 0 < T) :
    (0 : EReal) ≤ enatLogDiv r T := by
  have h1 : (0 : EReal) = enatLogDiv (1 : ℕ∞) T := by
    rw [← Nat.cast_one, enatLogDiv_natCast_of_pos one_pos, Nat.cast_one, Real.log_one,
      zero_div, EReal.coe_zero]
  exact h1.trans_le (enatLogDiv_mono hr hT)

/-- `entropyAtScale Φ X K ε` is antitone in the resolution parameter `ε`. -/
theorem entropyAtScale_antitone (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι)) :
    Antitone (fun ε ↦ entropyAtScale Φ X K ε) := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [entropyAtScale_def, entropyAtScale_def]
  refine Filter.limsup_le_limsup ?_ isCobounded_le_of_bot isBounded_le_of_top
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact enatLogDiv_mono (spanningMincard_antitone_eps Φ X K T hε) hT

/-- **Right-limit identity (`Eq2.11`)**: because `entropyAtScale Φ X K ε` is antitone in `ε`, its
supremum `topologicalEntropy Φ X K` equals the limit as $\epsilon \searrow 0$ (`𝓝[>] 0`). -/
theorem tendsto_entropyAtScale (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι)) :
    Tendsto (entropyAtScale Φ X K) (𝓝[>] 0) (𝓝 (topologicalEntropy Φ X K)) := by
  have heq : sSup ((fun ε : ℝ ↦ entropyAtScale Φ X K ε) '' Ioi 0) =
      topologicalEntropy Φ X K := by
    rw [topologicalEntropy_def, sSup_image]
    simp [Set.mem_Ioi]
  rw [← heq]
  exact (entropyAtScale_antitone Φ X K).tendsto_nhdsGT 0

/-- **Property (i) of topological entropy (`Eq2.11`)**: for any nonempty subset
$\mathscr{K} \subseteq \mathscr{X}$, $h(\mathscr{K}, \Phi_t) \in [0, \infty]$,
i.e., `0 ≤ topologicalEntropy Φ X K`. -/
theorem topologicalEntropy_nonneg (Φ : ℝ → Matrix ι ι ℝ) (X : Set (EuclideanSpace ℝ ι))
    {K : Set (EuclideanSpace ℝ ι)} (hKne : K.Nonempty) :
    0 ≤ topologicalEntropy Φ X K := by
  have h0 : (0 : EReal) ≤ entropyAtScale Φ X K 1 := by
    rw [entropyAtScale_def]
    have hconst : (0 : EReal) = Filter.limsup (fun _ : ℝ ↦ (0 : EReal)) atTop :=
      (Filter.limsup_const (0 : EReal)).symm
    rw [hconst]
    refine Filter.limsup_le_limsup ?_ isCobounded_le_of_bot isBounded_le_of_top
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact zero_le_enatLogDiv_of_one_le (one_le_spanningMincard hKne T 1) hT
  rw [topologicalEntropy_def]
  exact h0.trans (le_iSup₂ (f := fun ε (_ : 0 < ε) ↦ entropyAtScale Φ X K ε) 1 one_pos)

/-- Topological entropy is monotone in the subset `K`. -/
theorem topologicalEntropy_mono {Φ : ℝ → Matrix ι ι ℝ} {X K₁ K₂ : Set (EuclideanSpace ℝ ι)}
    (hK : K₁ ⊆ K₂) :
    topologicalEntropy Φ X K₁ ≤ topologicalEntropy Φ X K₂ := by
  rw [topologicalEntropy_def, topologicalEntropy_def]
  refine iSup₂_mono fun ε _ ↦ ?_
  rw [entropyAtScale_def, entropyAtScale_def]
  refine Filter.limsup_le_limsup ?_ isCobounded_le_of_bot isBounded_le_of_top
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  refine enatLogDiv_mono ?_ hT
  rw [spanningMincard_def, spanningMincard_def]
  refine le_iInf₂ fun F hF ↦ iInf₂_le F ?_
  obtain ⟨hFX, hcov⟩ := isSpanningSet_iff.mp hF
  exact isSpanningSet_iff.mpr ⟨hFX, fun x hx ↦ hcov x (hK hx)⟩

/-- Topological entropy of the empty set is `⊥` (since $r(T, \epsilon, \emptyset, \Phi_t) = 0$
and $\log 0 = -\infty$). -/
@[simp]
theorem topologicalEntropy_empty (Φ : ℝ → Matrix ι ι ℝ) (X : Set (EuclideanSpace ℝ ι)) :
    topologicalEntropy Φ X ∅ = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [topologicalEntropy_def]
  refine iSup₂_le fun ε _ ↦ ?_
  rw [entropyAtScale_def]
  have hev : (fun T : ℝ ↦ enatLogDiv (spanningMincard Φ X ∅ T ε) T) =ᶠ[atTop]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [spanningMincard_empty, enatLogDiv_zero]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

private lemma spanningMincard_union_le (Φ : ℝ → Matrix ι ι ℝ)
    (X K₁ K₂ : Set (EuclideanSpace ℝ ι)) (T ε : ℝ) :
    spanningMincard Φ X (K₁ ∪ K₂) T ε ≤
      spanningMincard Φ X K₁ T ε + spanningMincard Φ X K₂ T ε := by
  classical
  by_cases h1 : ∃ F₁ : Finset (EuclideanSpace ℝ ι),
      IsSpanningSet Φ X K₁ T ε (F₁ : Set (EuclideanSpace ℝ ι))
  · by_cases h2 : ∃ F₂ : Finset (EuclideanSpace ℝ ι),
        IsSpanningSet Φ X K₂ T ε (F₂ : Set (EuclideanSpace ℝ ι))
    · have hS1 : ∃ n : ℕ, ∃ F₁ : Finset (EuclideanSpace ℝ ι),
          IsSpanningSet Φ X K₁ T ε (F₁ : Set (EuclideanSpace ℝ ι)) ∧ F₁.card = n :=
        let ⟨F₁, hF₁⟩ := h1; ⟨F₁.card, F₁, hF₁, rfl⟩
      have hS2 : ∃ n : ℕ, ∃ F₂ : Finset (EuclideanSpace ℝ ι),
          IsSpanningSet Φ X K₂ T ε (F₂ : Set (EuclideanSpace ℝ ι)) ∧ F₂.card = n :=
        let ⟨F₂, hF₂⟩ := h2; ⟨F₂.card, F₂, hF₂, rfl⟩
      obtain ⟨F₁, hF₁, hF₁c⟩ := Nat.find_spec hS1
      obtain ⟨F₂, hF₂, hF₂c⟩ := Nat.find_spec hS2
      have hm1 : (Nat.find hS1 : ℕ∞) ≤ spanningMincard Φ X K₁ T ε := by
        rw [spanningMincard_def]
        exact le_iInf₂ fun F hF ↦ Nat.cast_le.mpr (Nat.find_min' hS1 ⟨F, hF, rfl⟩)
      have hm2 : (Nat.find hS2 : ℕ∞) ≤ spanningMincard Φ X K₂ T ε := by
        rw [spanningMincard_def]
        exact le_iInf₂ fun F hF ↦ Nat.cast_le.mpr (Nat.find_min' hS2 ⟨F, hF, rfl⟩)
      obtain ⟨hF1X, hcov1⟩ := isSpanningSet_iff.mp hF₁
      obtain ⟨hF2X, hcov2⟩ := isSpanningSet_iff.mp hF₂
      have hspan12 : IsSpanningSet Φ X (K₁ ∪ K₂) T ε
          ((F₁ ∪ F₂ : Finset (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) := by
        rw [isSpanningSet_iff]
        refine ⟨by simpa [Finset.coe_union] using union_subset hF1X hF2X, ?_⟩
        rintro x (hx1 | hx2)
        · obtain ⟨y, hy, hyb⟩ := hcov1 x hx1
          exact ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left F₂ (Finset.mem_coe.mp hy)), hyb⟩
        · obtain ⟨y, hy, hyb⟩ := hcov2 x hx2
          exact ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right F₁ (Finset.mem_coe.mp hy)), hyb⟩
      have hle_card : spanningMincard Φ X (K₁ ∪ K₂) T ε ≤ ((F₁ ∪ F₂).card : ℕ∞) :=
        spanningMincard_le_card hspan12
      have hcard_le : (F₁ ∪ F₂).card ≤ Nat.find hS1 + Nat.find hS2 :=
        (Finset.card_union_le F₁ F₂).trans (by rw [hF₁c, hF₂c])
      exact hle_card.trans ((Nat.cast_le.mpr hcard_le).trans (by
        push_cast; exact add_le_add hm1 hm2))
    · have htop : spanningMincard Φ X K₂ T ε = ⊤ := by
        rw [spanningMincard_def]
        simp only [iInf_eq_top, ENat.natCast_ne_top]
        intro F hF
        exact absurd ⟨F, hF⟩ h2
      rw [htop, add_top]
      exact le_top
  · have htop : spanningMincard Φ X K₁ T ε = ⊤ := by
      rw [spanningMincard_def]
      simp only [iInf_eq_top, ENat.natCast_ne_top]
      intro F hF
      exact absurd ⟨F, hF⟩ h1
    rw [htop, top_add]
    exact le_top

private lemma ereal_coe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (EReal.coe_le_coe_iff.mpr hab)]
  · rw [max_eq_left hba, max_eq_left (EReal.coe_le_coe_iff.mpr hba)]

private lemma enatLogDiv_add_le {r₁ r₂ : ℕ∞} {T : ℝ} (hT : 0 < T) :
    enatLogDiv (r₁ + r₂) T ≤
      ((Real.log 2 / T : ℝ) : EReal) + max (enatLogDiv r₁ T) (enatLogDiv r₂ T) := by
  have hlog2_nonneg : (0 : EReal) ≤ ((Real.log 2 / T : ℝ) : EReal) := by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact div_nonneg (Real.log_nonneg (by norm_num)) hT.le
  cases r₁ with
  | top => simp [enatLogDiv_top]
  | coe k₁ =>
    cases r₂ with
    | top => simp [enatLogDiv_top]
    | coe k₂ =>
      change enatLogDiv ((k₁ + k₂ : ℕ) : ℕ∞) T ≤
        ((Real.log 2 / T : ℝ) : EReal) +
          max (enatLogDiv (k₁ : ℕ∞) T) (enatLogDiv (k₂ : ℕ∞) T)
      rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
      · rw [zero_add, Nat.cast_zero, enatLogDiv_zero, max_eq_right bot_le]
        simpa [zero_add] using add_le_add hlog2_nonneg (le_refl (enatLogDiv (k₂ : ℕ∞) T))
      rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
      · rw [add_zero, Nat.cast_zero, enatLogDiv_zero, max_eq_left bot_le]
        simpa [zero_add] using add_le_add hlog2_nonneg (le_refl (enatLogDiv (k₁ : ℕ∞) T))
      let m : ℕ := max k₁ k₂
      have hm_pos : 0 < m := lt_of_lt_of_le hk₁ (le_max_left k₁ k₂)
      have hsum_pos_nat : 0 < k₁ + k₂ := hk₁.trans (Nat.lt_add_of_pos_right hk₂)
      rw [enatLogDiv_natCast_of_pos hsum_pos_nat, enatLogDiv_natCast_of_pos hk₁,
        enatLogDiv_natCast_of_pos hk₂, ← ereal_coe_max, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hsum : (k₁ + k₂ : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast (by dsimp [m]; omega : k₁ + k₂ ≤ 2 * m)
      have hmax_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hsum_pos : (0 : ℝ) < (k₁ : ℝ) + (k₂ : ℝ) :=
        add_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)
      have hlog : Real.log (k₁ + k₂ : ℝ) ≤ Real.log 2 + Real.log (m : ℝ) := by
        calc Real.log (k₁ + k₂ : ℝ)
          _ ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hsum_pos hsum
          _ = Real.log 2 + Real.log (m : ℝ) :=
              Real.log_mul (by norm_num) hmax_pos.ne'
      have hdiv : Real.log (k₁ + k₂ : ℝ) / T ≤
          Real.log 2 / T + Real.log (m : ℝ) / T := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hlog hT.le
      have hlog_max : Real.log (m : ℝ) / T =
          max (Real.log (k₁ : ℝ) / T) (Real.log (k₂ : ℝ) / T) := by
        rcases le_total k₁ k₂ with h12 | h21
        · have hm : m = k₂ := max_eq_right h12
          rw [hm]
          symm
          exact max_eq_right (div_le_div_of_nonneg_right (log_nat_mono_of_pos hk₁ h12) hT.le)
        · have hm : m = k₁ := max_eq_left h21
          rw [hm]
          symm
          exact max_eq_left (div_le_div_of_nonneg_right (log_nat_mono_of_pos hk₂ h21) hT.le)
      rw [← hlog_max, Nat.cast_add]
      exact hdiv

private lemma ereal_le_of_forall_pos_le_add {x y : EReal}
    (h : ∀ δ : ℝ, 0 < δ → x ≤ (δ : EReal) + y) : x ≤ y := by
  cases y using EReal.rec with
  | bot =>
    simpa using h 1 one_pos
  | top =>
    exact le_top
  | coe r =>
    cases x using EReal.rec with
    | bot => exact bot_le
    | top =>
      have h1 := h 1 one_pos
      rw [← EReal.coe_add] at h1
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top (1 + r)))
    | coe q =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hq := h δ hδ
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hq
      linarith

/-- Finite binary union formula for topological entropy:
$h(\mathscr{K}_1 \cup \mathscr{K}_2, \Phi_t) = \max(h(\mathscr{K}_1, \Phi_t),
h(\mathscr{K}_2, \Phi_t))$. -/
theorem topologicalEntropy_union (Φ : ℝ → Matrix ι ι ℝ)
    (X K₁ K₂ : Set (EuclideanSpace ℝ ι)) :
    topologicalEntropy Φ X (K₁ ∪ K₂) =
      max (topologicalEntropy Φ X K₁) (topologicalEntropy Φ X K₂) := by
  rcases K₁.eq_empty_or_nonempty with rfl | _
  · simp [topologicalEntropy_empty]
  rcases K₂.eq_empty_or_nonempty with rfl | _
  · simp [topologicalEntropy_empty]
  refine le_antisymm ?_ (max_le (topologicalEntropy_mono subset_union_left)
    (topologicalEntropy_mono subset_union_right))
  rw [topologicalEntropy_def]
  refine iSup₂_le fun ε hε ↦ ?_
  have hent_le : entropyAtScale Φ X (K₁ ∪ K₂) ε ≤
      max (entropyAtScale Φ X K₁ ε) (entropyAtScale Φ X K₂ ε) := by
    refine ereal_le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let u : ℝ → EReal := fun T ↦ ((Real.log 2 / T : ℝ) : EReal)
    let v : ℝ → EReal := fun T ↦
      max (enatLogDiv (spanningMincard Φ X K₁ T ε) T)
          (enatLogDiv (spanningMincard Φ X K₂ T ε) T)
    have hle_pt : ∀ᶠ T in atTop,
        enatLogDiv (spanningMincard Φ X (K₁ ∪ K₂) T ε) T ≤ u T + v T := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hm := enatLogDiv_mono (spanningMincard_union_le Φ X K₁ K₂ T ε) hT
      exact hm.trans (enatLogDiv_add_le hT)
    have hu_lim : Filter.limsup u atTop = 0 := by
      have htend : Tendsto (fun T : ℝ ↦ Real.log 2 / T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      exact ((EReal.tendsto_coe.mpr htend).limsup_eq).trans EReal.coe_zero
    have hv_lim : Filter.limsup v atTop ≤
        max (entropyAtScale Φ X K₁ ε) (entropyAtScale Φ X K₂ ε) := by
      change Filter.limsup (fun T ↦
        max (enatLogDiv (spanningMincard Φ X K₁ T ε) T)
            (enatLogDiv (spanningMincard Φ X K₂ T ε) T)) atTop ≤ _
      rw [limsup_max, entropyAtScale_def, entropyAtScale_def]
    have hsum_le := EReal.limsup_add_le_of_le (u := u) (v := v) (f := atTop)
      (a := (δ : EReal)) (b := max (entropyAtScale Φ X K₁ ε) (entropyAtScale Φ X K₂ ε))
      (by rw [hu_lim, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hδ) hv_lim
    rw [entropyAtScale_def]
    exact (Filter.limsup_le_limsup hle_pt isCobounded_le_of_bot isBounded_le_of_top).trans hsum_le
  rw [topologicalEntropy_def, topologicalEntropy_def]
  refine hent_le.trans (max_le ?_ ?_)
  · exact le_max_of_le_left
      (le_iSup₂ (f := fun ε (_ : 0 < ε) ↦ entropyAtScale Φ X K₁ ε) ε hε)
  · exact le_max_of_le_right
      (le_iSup₂ (f := fun ε (_ : 0 < ε) ↦ entropyAtScale Φ X K₂ ε) ε hε)

/-- **Property (ii) of topological entropy (`Eq2.11`)**: for any nonempty finite family of subsets
`K : α → Set (EuclideanSpace ℝ ι)` indexed by `s : Finset α`,
$h(\bigcup_{l \in s} \mathscr{K}_l, \Phi_t) = \sup_{l \in s} h(\mathscr{K}_l, \Phi_t)$. -/
theorem topologicalEntropy_biUnion {α : Type*} (Φ : ℝ → Matrix ι ι ℝ)
    (X : Set (EuclideanSpace ℝ ι)) (K : α → Set (EuclideanSpace ℝ ι))
    {s : Finset α} (hs : s.Nonempty) :
    topologicalEntropy Φ X (⋃ l ∈ s, K l) =
      s.sup' hs (fun l ↦ topologicalEntropy Φ X (K l)) := by
  classical
  refine Finset.Nonempty.cons_induction (fun a ↦ by simp) (fun a t ha ht ih ↦ ?_) hs
  have hU : (⋃ l ∈ Finset.cons a t ha, K l) = K a ∪ ⋃ l ∈ t, K l := by
    ext x
    simp
  rw [hU, Finset.sup'_cons, topologicalEntropy_union, ih]

/-- Indexed `Fin (L + 1)` specialization of Property (ii) (`main.tex:236`) over $\{0, \dots, L\}$:
$h(\bigcup_{l} \mathscr{K}_l, \Phi_t) = \sup_{l} h(\mathscr{K}_l, \Phi_t)$. -/
theorem topologicalEntropy_iUnion_fin (Φ : ℝ → Matrix ι ι ℝ)
    (X : Set (EuclideanSpace ℝ ι)) {L : ℕ} (K : Fin (L + 1) → Set (EuclideanSpace ℝ ι)) :
    topologicalEntropy Φ X (⋃ l, K l) = ⨆ l, topologicalEntropy Φ X (K l) := by
  have h1 : (⋃ l, K l) = ⋃ l ∈ (Finset.univ : Finset (Fin (L + 1))), K l := by simp
  rw [h1, topologicalEntropy_biUnion Φ X K Finset.univ_nonempty]
  exact le_antisymm
    (Finset.sup'_le _ _ fun l _ ↦ le_iSup (fun j ↦ topologicalEntropy Φ X (K j)) l)
    (iSup_le fun l ↦ Finset.le_sup' (fun j ↦ topologicalEntropy Φ X (K j)) (Finset.mem_univ l))

end EntropyProperties

end Papers.arxiv_1310_5351
