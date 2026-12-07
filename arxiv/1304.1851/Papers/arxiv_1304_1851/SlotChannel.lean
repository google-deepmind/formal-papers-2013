module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhong, Wenyi Zhang, Martin Haenggi,
   "Managing Interference Correlation Through Random Medium Access", arXiv:1304.1851 (v2),
   https://arxiv.org/abs/1304.1851, DOI: https://doi.org/10.1109/TWC.2013.122313.131613.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1304_1851.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Single-Slot Interference, SINR, Rayleigh Fading, and MAC Averaging

Formalizes the single-slot physical-layer interference and SINR expressions (Eqs. 1–4 and
Section III-E) together with explicit Rayleigh fading and random-MAC product probability laws on
finite interferer sets (`configOfFinset s`), proving exact agreement with `fhmaCondSuccessProb`
(Eq. 6), `alohaCondSuccessProb` (Eq. 15), and `boundedFhmaCondSuccessProb` (Section III-E).
See `Papers.arxiv_1304_1851.SlotChannelInfinite` for the extension to arbitrary infinite
locally finite `PointConfig` realizations and the two-stage local delay mixture identifications.

## Main declarations

- Deterministic single-slot interference and SINR:
  `fhmaInterference`, `fhmaSINR`, `alohaInterference`, `alohaSINR`,
  `boundedFhmaInterference`, `boundedFhmaSINR`.
- Finite-configuration Rayleigh-MAC slot laws and capture probabilities:
  `configOfFinset`, `fhmaFiniteSlotMeasure`, `fhmaSlotFading`, `fhmaSlotSubband`,
  `fhmaFiniteSlotMeasure_real_capture`, `fhmaFiniteSlotMeasure_real_sinr_gt`,
  `boundedFhmaFiniteSlotMeasure_real_capture`, `toReal_boundedFhmaCondSuccessProb_configOfFinset`,
  `alohaFiniteSlotMeasure`, `alohaSlotFading`, `alohaSlotActive`,
  `alohaFiniteSlotMeasure_real_capture`, `alohaFiniteSlotMeasure_real_sinr_gt`,
  `toReal_fhmaCondSuccessProb_configOfFinset`, `toReal_alohaCondSuccessProb_configOfFinset`.

## Source correspondence

- `paper.tex`, Section II-B (L227–242): `fhmaInterference` (Eq. 1), `fhmaSINR` (Eq. 2).
- Section II-C (L243–255): `alohaInterference` (Eq. 3), `alohaSINR` (Eq. 4).
- Section III-A-1 (Eq. 6, L281–294): `fhmaFiniteSlotMeasure_real_capture`,
  `fhmaFiniteSlotMeasure_real_sinr_gt`, `toReal_fhmaCondSuccessProb_configOfFinset`.
- Section III-B-1 (Eq. 15, L486–499): `alohaFiniteSlotMeasure_real_capture`,
  `alohaFiniteSlotMeasure_real_sinr_gt`, `toReal_alohaCondSuccessProb_configOfFinset`.
- Section III-E (L654–683): `boundedFhmaInterference`, `boundedFhmaSINR`,
  `boundedFhmaFiniteSlotMeasure_real_capture`, `toReal_boundedFhmaCondSuccessProb_configOfFinset`.
-/


noncomputable section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_1304_1851

/-! ### 1. Deterministic single-slot interference and SINR -/

/-- Deterministic single-slot FHMA interference `I_k` at the origin given point configuration `ω`,
desired transmitter `x₀`, fading realization `h`, and sub-band assignment `S`. -/
@[expose] public def fhmaInterference {d : ℕ} (κ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (S : EuclideanSpace ℝ (Fin d) → Fin N) : ℝ :=
  ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * κ * ‖x.1‖ ^ (-α) else 0

/-- Unapplied definitional equation for `fhmaInterference`. -/
public theorem fhmaInterference_def {d : ℕ} (κ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    fhmaInterference κ α x₀ ω N = fun h S ↦
      ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * κ * ‖x.1‖ ^ (-α) else 0 :=
  rfl

/-- Pointwise evaluation of `fhmaInterference`. -/
@[simp, grind =]
public theorem fhmaInterference_apply {d : ℕ} (κ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (S : EuclideanSpace ℝ (Fin d) → Fin N) :
    fhmaInterference κ α x₀ ω N h S =
      ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * κ * ‖x.1‖ ^ (-α) else 0 :=
  rfl

/-- Deterministic single-slot FHMA signal-to-interference-plus-noise ratio at the origin. -/
@[expose] public def fhmaSINR {d : ℕ} (α r₀ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (S : EuclideanSpace ℝ (Fin d) → Fin N) : ℝ :=
  h x₀ * r₀ ^ (-α) /
    (W * N₀ / (N : ℝ) +
      ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * ‖x.1‖ ^ (-α) else 0)

/-- Unapplied definitional equation for `fhmaSINR`. -/
public theorem fhmaSINR_def {d : ℕ} (α r₀ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    fhmaSINR α r₀ W N₀ x₀ ω N = fun h S ↦
      h x₀ * r₀ ^ (-α) /
        (W * N₀ / (N : ℝ) +
          ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * ‖x.1‖ ^ (-α) else 0) :=
  rfl

/-- Pointwise evaluation of `fhmaSINR`. -/
@[simp, grind =]
public theorem fhmaSINR_apply {d : ℕ} (α r₀ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (S : EuclideanSpace ℝ (Fin d) → Fin N) :
    fhmaSINR α r₀ W N₀ x₀ ω N h S =
      h x₀ * r₀ ^ (-α) /
        (W * N₀ / (N : ℝ) +
          ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * ‖x.1‖ ^ (-α) else 0) :=
  rfl

/-- Deterministic single-slot ALOHA interference `I_k` at the origin given point configuration `ω`,
desired transmitter `x₀`, fading realization `h`, and active-transmitter indicator `active`. -/
@[expose] public def alohaInterference {d : ℕ} (κ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (active : EuclideanSpace ℝ (Fin d) → Bool) : ℝ :=
  ∑' x : (ω.erasePt x₀).pts, if active x.1 then h x.1 * κ * ‖x.1‖ ^ (-α) else 0

/-- Unapplied definitional equation for `alohaInterference`. -/
public theorem alohaInterference_def {d : ℕ} :
    alohaInterference (d := d) = fun κ α x₀ ω h active ↦
      ∑' x : (ω.erasePt x₀).pts, if active x.1 then h x.1 * κ * ‖x.1‖ ^ (-α) else 0 :=
  rfl

/-- Pointwise evaluation of `alohaInterference`. -/
@[simp, grind =]
public theorem alohaInterference_apply {d : ℕ} (κ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (active : EuclideanSpace ℝ (Fin d) → Bool) :
    alohaInterference κ α x₀ ω h active =
      ∑' x : (ω.erasePt x₀).pts, if active x.1 then h x.1 * κ * ‖x.1‖ ^ (-α) else 0 :=
  rfl

/-- Deterministic single-slot ALOHA signal-to-interference-plus-noise ratio at the origin. -/
@[expose] public def alohaSINR {d : ℕ} (α r₀ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (active : EuclideanSpace ℝ (Fin d) → Bool) : ℝ :=
  h x₀ * r₀ ^ (-α) /
    (W * N₀ + ∑' x : (ω.erasePt x₀).pts, if active x.1 then h x.1 * ‖x.1‖ ^ (-α) else 0)

/-- Unapplied definitional equation for `alohaSINR`. -/
public theorem alohaSINR_def {d : ℕ} :
    alohaSINR (d := d) = fun α r₀ W N₀ x₀ ω h active ↦
      h x₀ * r₀ ^ (-α) /
        (W * N₀ + ∑' x : (ω.erasePt x₀).pts, if active x.1 then h x.1 * ‖x.1‖ ^ (-α) else 0) :=
  rfl

/-- Pointwise evaluation of `alohaSINR`. -/
@[simp, grind =]
public theorem alohaSINR_apply {d : ℕ} (α r₀ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (active : EuclideanSpace ℝ (Fin d) → Bool) :
    alohaSINR α r₀ W N₀ x₀ ω h active =
      h x₀ * r₀ ^ (-α) /
        (W * N₀ + ∑' x : (ω.erasePt x₀).pts, if active x.1 then h x.1 * ‖x.1‖ ^ (-α) else 0) :=
  rfl

/-- Deterministic single-slot FHMA interference under bounded path loss
`l_ε(r) = κ (r^α + ε)^{-1}`. -/
@[expose] public def boundedFhmaInterference {d : ℕ} (κ α ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (S : EuclideanSpace ℝ (Fin d) → Fin N) : ℝ :=
  ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * κ * (‖x.1‖ ^ α + ε)⁻¹ else 0

/-- Unapplied definitional equation for `boundedFhmaInterference`. -/
public theorem boundedFhmaInterference_def {d : ℕ} (κ α ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    boundedFhmaInterference κ α ε x₀ ω N = fun h S ↦
      ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * κ * (‖x.1‖ ^ α + ε)⁻¹ else 0 :=
  rfl

/-- Pointwise evaluation of `boundedFhmaInterference`. -/
@[simp, grind =]
public theorem boundedFhmaInterference_apply {d : ℕ} (κ α ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (S : EuclideanSpace ℝ (Fin d) → Fin N) :
    boundedFhmaInterference κ α ε x₀ ω N h S =
      ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * κ * (‖x.1‖ ^ α + ε)⁻¹ else 0 :=
  rfl

/-- Deterministic single-slot FHMA SINR under bounded path loss `l_ε(r) = κ (r^α + ε)^{-1}`. -/
@[expose] public def boundedFhmaSINR {d : ℕ} (α ε r₀ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (S : EuclideanSpace ℝ (Fin d) → Fin N) : ℝ :=
  h x₀ * (r₀ ^ α + ε)⁻¹ /
    (W * N₀ / (N : ℝ) +
      ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * (‖x.1‖ ^ α + ε)⁻¹ else 0)

/-- Unapplied definitional equation for `boundedFhmaSINR`. -/
public theorem boundedFhmaSINR_def {d : ℕ} (α ε r₀ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    boundedFhmaSINR α ε r₀ W N₀ x₀ ω N = fun h S ↦
      h x₀ * (r₀ ^ α + ε)⁻¹ /
        (W * N₀ / (N : ℝ) +
          ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * (‖x.1‖ ^ α + ε)⁻¹ else 0) :=
  rfl

/-- Pointwise evaluation of `boundedFhmaSINR`. -/
@[simp, grind =]
public theorem boundedFhmaSINR_apply {d : ℕ} (α ε r₀ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (S : EuclideanSpace ℝ (Fin d) → Fin N) :
    boundedFhmaSINR α ε r₀ W N₀ x₀ ω N h S =
      h x₀ * (r₀ ^ α + ε)⁻¹ /
        (W * N₀ / (N : ℝ) +
          ∑' x : (ω.erasePt x₀).pts, if S x.1 = S x₀ then h x.1 * (‖x.1‖ ^ α + ε)⁻¹ else 0) :=
  rfl

/-! ### 2. Rayleigh fading and MAC Laplace identities -/

/-- Desired-link Rayleigh tail identity: for unit-mean exponential fading `h₀ ~ expMeasure 1`,
`ℙ(θ * Y < h₀ * r₀^{-α}) = exp(-θ r₀^α Y)` whenever `r₀ > 0`, `θ ≥ 0`, and `Y ≥ 0`. -/
public theorem expMeasure_one_real_signal_gt {α r₀ θ Y : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hY : 0 ≤ Y) :
    (expMeasure 1).real {h₀ : ℝ | θ * Y < h₀ * r₀ ^ (-α)} = Real.exp (-(θ * r₀ ^ α * Y)) := by
  have hrp : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr₀ α
  have hset : {h₀ : ℝ | θ * Y < h₀ * r₀ ^ (-α)} = Ioi (θ * r₀ ^ α * Y) := by
    ext h₀
    simp only [Set.mem_ofPred_eq, mem_Ioi, Real.rpow_neg hr₀.le, ← div_eq_mul_inv,
      lt_div_iff₀ hrp]
    ring_nf
  rw [hset, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one,
    ite_eq_left_iff.mpr fun h ↦ absurd (by positivity : 0 ≤ θ * r₀ ^ α * Y) h, one_mul]

/-- Desired-link Rayleigh SINR tail identity when the noise-plus-interference denominator `Y` is
strictly positive. -/
public theorem expMeasure_one_real_div_gt {α r₀ θ Y : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hY : 0 < Y) :
    (expMeasure 1).real {h₀ : ℝ | θ < h₀ * r₀ ^ (-α) / Y} = Real.exp (-(θ * r₀ ^ α * Y)) := by
  have hset : {h₀ : ℝ | θ < h₀ * r₀ ^ (-α) / Y} = {h₀ : ℝ | θ * Y < h₀ * r₀ ^ (-α)} := by
    ext h₀
    simp [lt_div_iff₀ hY]
  rw [hset, expMeasure_one_real_signal_gt hr₀ hθ hY.le]

/-- Laplace transform of unit-mean exponential Rayleigh fading:
`∫ h, exp(-(s * h)) ∂(expMeasure 1) = (1 + s)⁻¹` for `s ≥ 0`. -/
public theorem integral_exp_neg_mul_expMeasure_one {s : ℝ} (hs : 0 ≤ s) :
    ∫ h : ℝ, Real.exp (-(s * h)) ∂expMeasure 1 = (1 + s)⁻¹ := by
  have ht : -s < 1 := by linarith
  have hmgf := TauCeti.Probability.mgf_id_expMeasure zero_lt_one ht
  simp only [mgf, id_eq, neg_mul, sub_neg_eq_add, one_div] at hmgf
  exact hmgf

private lemma uniformOn_univ_fin_singleton_real (N : ℕ) (b₀ : Fin N) :
    (uniformOn (univ : Set (Fin N))).real {b₀} = 1 / (N : ℝ) := by
  have hb : ({b₀} : Set (Fin N)) = (({b₀} : Finset (Fin N)) : Set (Fin N)) := by simp
  have hu : (univ : Set (Fin N)) = ((Finset.univ : Finset (Fin N)) : Set (Fin N)) := by simp
  rw [measureReal_def, hb, hu, uniformOn_apply_finset]
  simp

/-- Single-interferer FHMA Laplace factor averaged over unit-mean exponential fading and a uniform
sub-band choice on `Fin N` (`N ≥ 1`). -/
public theorem integral_fhma_link_laplace (N : ℕ) [NeZero N] (b₀ : Fin N) {s : ℝ} (hs : 0 ≤ s) :
    ∫ q : ℝ × Fin N, Real.exp (-(if q.2 = b₀ then s * q.1 else 0))
        ∂((expMeasure 1).prod (uniformOn univ)) =
      (1 / (N : ℝ)) * (1 / (1 + s)) + ((N : ℝ) - 1) / (N : ℝ) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have hexp_int : Integrable (fun h : ℝ ↦ Real.exp (-(s * h))) (expMeasure 1) := by
    simpa only [neg_mul] using
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one (t := -s)).mpr
        (by linarith)
  have heq : (fun q : ℝ × Fin N ↦ Real.exp (-(if q.2 = b₀ then s * q.1 else 0))) =
      fun q ↦ Real.exp (-(s * q.1)) * ({b₀} : Set (Fin N)).indicator 1 q.2 +
        (fun _ : ℝ ↦ (1 : ℝ)) q.1 * ({b₀}ᶜ : Set (Fin N)).indicator 1 q.2 := by
    ext ⟨h, b⟩
    by_cases hb : b = b₀ <;> simp [hb]
  have hi1 : Integrable
      (fun q : ℝ × Fin N ↦ Real.exp (-(s * q.1)) * ({b₀} : Set (Fin N)).indicator 1 q.2)
      ((expMeasure 1).prod (uniformOn univ)) :=
    hexp_int.mul_prod (Integrable.of_finite)
  have hi2 : Integrable
      (fun q : ℝ × Fin N ↦ (fun _ : ℝ ↦ (1 : ℝ)) q.1 * ({b₀}ᶜ : Set (Fin N)).indicator 1 q.2)
      ((expMeasure 1).prod (uniformOn univ)) :=
    (integrable_const (1 : ℝ)).mul_prod (Integrable.of_finite)
  rw [heq, integral_add hi1 hi2,
    integral_prod_mul (fun h : ℝ ↦ Real.exp (-(s * h))) (({b₀} : Set (Fin N)).indicator 1),
    integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (({b₀}ᶜ : Set (Fin N)).indicator 1),
    integral_exp_neg_mul_expMeasure_one hs, integral_const, probReal_univ, one_smul, one_mul,
    integral_indicator_one (measurableSet_singleton b₀),
    integral_indicator_one (measurableSet_singleton b₀).compl,
    measureReal_compl (measurableSet_singleton b₀), probReal_univ,
    uniformOn_univ_fin_singleton_real]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN0]

/-- Single-interferer ALOHA Laplace factor averaged over unit-mean exponential fading and a
Bernoulli transmit indicator of parameter `p`. -/
public theorem integral_aloha_link_laplace (p : unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    ∫ q : ℝ × Bool, Real.exp (-(if q.2 then s * q.1 else 0))
        ∂((expMeasure 1).prod (bernoulliMeasure true false p)) =
      (p : ℝ) / (1 + s) + 1 - (p : ℝ) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have hexp_int : Integrable (fun h : ℝ ↦ Real.exp (-(s * h))) (expMeasure 1) := by
    simpa only [neg_mul] using
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one (t := -s)).mpr
        (by linarith)
  have heq : (fun q : ℝ × Bool ↦ Real.exp (-(if q.2 then s * q.1 else 0))) =
      fun q ↦ Real.exp (-(s * q.1)) * (if q.2 then (1 : ℝ) else 0) +
        (fun _ : ℝ ↦ (1 : ℝ)) q.1 * (if q.2 then (0 : ℝ) else 1) := by
    ext ⟨h, b⟩
    cases b <;> simp
  have hi1 : Integrable (fun q : ℝ × Bool ↦ Real.exp (-(s * q.1)) * (if q.2 then (1 : ℝ) else 0))
      ((expMeasure 1).prod (bernoulliMeasure true false p)) :=
    hexp_int.mul_prod (integrable_bernoulliMeasure true false p (fun b : Bool ↦ if b then 1 else 0))
  have hi2 : Integrable
      (fun q : ℝ × Bool ↦ (fun _ : ℝ ↦ (1 : ℝ)) q.1 * (if q.2 then (0 : ℝ) else 1))
      ((expMeasure 1).prod (bernoulliMeasure true false p)) :=
    (integrable_const (1 : ℝ)).mul_prod
      (integrable_bernoulliMeasure true false p (fun b : Bool ↦ if b then 0 else 1))
  rw [heq, integral_add hi1 hi2,
    integral_prod_mul (fun h : ℝ ↦ Real.exp (-(s * h))) (fun b : Bool ↦ if b then (1 : ℝ) else 0),
    integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun b : Bool ↦ if b then (0 : ℝ) else 1),
    integral_exp_neg_mul_expMeasure_one hs, integral_const, probReal_univ, one_smul, one_mul,
    integral_bernoulliMeasure, integral_bernoulliMeasure]
  simp [div_eq_mul_inv, mul_comm]
  ring

/-! ### 3. Finite-configuration product laws and exact conditional capture probabilities -/

/-- Point configuration associated to a finite point set `s : Finset S`. -/
@[expose] public def configOfFinset {S : Type*} [Bornology S] (s : Finset S) : PointConfig S :=
  ⟨(s : Set S), IsLocallyFiniteSet.of_finite s.finite_toSet⟩

/-- Definitional expansion of `configOfFinset`. -/
public theorem configOfFinset_def {S : Type*} [Bornology S] (s : Finset S) :
    configOfFinset s = ⟨(s : Set S), IsLocallyFiniteSet.of_finite s.finite_toSet⟩ :=
  rfl

/-- Underlying point set of `configOfFinset s`. -/
@[simp, grind =]
public theorem pts_configOfFinset {S : Type*} [Bornology S] (s : Finset S) :
    (configOfFinset s).pts = (s : Set S) :=
  rfl

/-- Explicit product probability law of i.i.d. unit-mean exponential fadings and i.i.d. uniform
`Fin N` sub-band choices for the desired transmitter and a finite interferer set `s`. -/
@[expose] public def fhmaFiniteSlotMeasure {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    Measure (ℝ × Fin N × (↥s → ℝ × Fin N)) :=
  (expMeasure 1).prod
    ((uniformOn univ).prod (Measure.pi fun _ : ↥s ↦ (expMeasure 1).prod (uniformOn univ)))

/-- Definitional expansion of `fhmaFiniteSlotMeasure`. -/
public theorem fhmaFiniteSlotMeasure_def {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    fhmaFiniteSlotMeasure s N =
      (expMeasure 1).prod
        ((uniformOn univ).prod (Measure.pi fun _ : ↥s ↦ (expMeasure 1).prod (uniformOn univ))) :=
  rfl

/-- `fhmaFiniteSlotMeasure s N` is a probability measure whenever `N ≥ 1`. -/
public instance instIsProbabilityMeasureFhmaFiniteSlotMeasure {d : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (fhmaFiniteSlotMeasure s N) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  rw [fhmaFiniteSlotMeasure_def]
  infer_instance

/-- Fading field on `ℝ^d` induced by an outcome of `fhmaFiniteSlotMeasure s N` and `x₀`. -/
@[expose] public def fhmaSlotFading {d N : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (s : Finset (EuclideanSpace ℝ (Fin d))) (ω : ℝ × Fin N × (↥s → ℝ × Fin N))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if z = x₀ then ω.1 else if hz : z ∈ s then (ω.2.2 ⟨z, hz⟩).1 else 0

/-- Sub-band field on `ℝ^d` induced by an outcome of `fhmaFiniteSlotMeasure s N` and `x₀`. -/
@[expose] public def fhmaSlotSubband {d N : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (s : Finset (EuclideanSpace ℝ (Fin d))) (ω : ℝ × Fin N × (↥s → ℝ × Fin N))
    (z : EuclideanSpace ℝ (Fin d)) : Fin N := by
  classical
  exact if z = x₀ then ω.2.1 else if hz : z ∈ s then (ω.2.2 ⟨z, hz⟩).2 else ω.2.1

/-- Unapplied definitional equation for `fhmaSlotFading`. -/
public theorem fhmaSlotFading_def {d N : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    fhmaSlotFading (N := N) x₀ s = fun ω z ↦ by
      classical
      exact if z = x₀ then ω.1 else if hz : z ∈ s then (ω.2.2 ⟨z, hz⟩).1 else 0 :=
  rfl

/-- Unapplied definitional equation for `fhmaSlotSubband`. -/
public theorem fhmaSlotSubband_def {d N : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    fhmaSlotSubband (N := N) x₀ s = fun ω z ↦ by
      classical
      exact if z = x₀ then ω.2.1 else if hz : z ∈ s then (ω.2.2 ⟨z, hz⟩).2 else ω.2.1 :=
  rfl

private def configOfFinsetEraseEquiv {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {s : Finset (EuclideanSpace ℝ (Fin d))} (hx₀ : x₀ ∉ s) :
    ((configOfFinset s).erasePt x₀).pts ≃ ↥s :=
  have hpts : ((configOfFinset s).erasePt x₀).pts = (s : Set (EuclideanSpace ℝ (Fin d))) := by
    ext z
    simp only [PointConfig.pts_erasePt, pts_configOfFinset, Set.mem_sdiff, Finset.mem_coe,
      mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun hzx ↦ hx₀ (hzx ▸ hz)⟩⟩
  Equiv.ofBijective (fun x ↦ ⟨x.1, by rw [← Finset.mem_coe, ← hpts]; exact x.2⟩)
    ⟨fun a b h ↦ Subtype.ext (congrArg (fun z : ↥s ↦ z.1) h),
     fun b ↦ ⟨⟨b.1, by rw [hpts, Finset.mem_coe]; exact b.2⟩, Subtype.ext rfl⟩⟩

private lemma configOfFinsetEraseEquiv_symm_val {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {s : Finset (EuclideanSpace ℝ (Fin d))} (hx₀ : x₀ ∉ s) (x : ↥s) :
    (((configOfFinsetEraseEquiv hx₀).symm x).1 : EuclideanSpace ℝ (Fin d)) = x.1 :=
  congrArg (fun z : ↥s ↦ z.1) ((configOfFinsetEraseEquiv hx₀).apply_symm_apply x)

private lemma fhma_tsum_configOfFinset_pathLoss_eq {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {s : Finset (EuclideanSpace ℝ (Fin d))} (hx₀ : x₀ ∉ s) (N : ℕ)
    (l : EuclideanSpace ℝ (Fin d) → ℝ) (ω : ℝ × Fin N × (↥s → ℝ × Fin N)) :
    (∑' x : ((configOfFinset s).erasePt x₀).pts,
        if fhmaSlotSubband x₀ s ω x.1 = fhmaSlotSubband x₀ s ω x₀ then
          fhmaSlotFading x₀ s ω x.1 * l x.1 else 0) =
      ∑ x : ↥s, if (ω.2.2 x).2 = ω.2.1 then (ω.2.2 x).1 * l x.1 else 0 := by
  let e := configOfFinsetEraseEquiv hx₀
  rw [← e.symm.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hne : x.1 ≠ x₀ := fun h ↦ hx₀ (h ▸ x.2)
  have hx0_sub : fhmaSlotSubband x₀ s ω x₀ = ω.2.1 := by simp [fhmaSlotSubband]
  have hx_sub : fhmaSlotSubband x₀ s ω x.1 = (ω.2.2 x).2 := by
    simp [fhmaSlotSubband, hne, x.2]
  have hx_fad : fhmaSlotFading x₀ s ω x.1 = (ω.2.2 x).1 := by
    simp [fhmaSlotFading, hne, x.2]
  rw [configOfFinsetEraseEquiv_symm_val hx₀ x, hx0_sub, hx_sub, hx_fad]

private lemma fhma_tsum_configOfFinset_eq {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {s : Finset (EuclideanSpace ℝ (Fin d))} (hx₀ : x₀ ∉ s) (N : ℕ) (α : ℝ)
    (ω : ℝ × Fin N × (↥s → ℝ × Fin N)) :
    (∑' x : ((configOfFinset s).erasePt x₀).pts,
        if fhmaSlotSubband x₀ s ω x.1 = fhmaSlotSubband x₀ s ω x₀ then
          fhmaSlotFading x₀ s ω x.1 * ‖x.1‖ ^ (-α) else 0) =
      ∑ x : ↥s, if (ω.2.2 x).2 = ω.2.1 then (ω.2.2 x).1 * ‖x.1‖ ^ (-α) else 0 :=
  fhma_tsum_configOfFinset_pathLoss_eq hx₀ N (fun x ↦ ‖x‖ ^ (-α)) ω

private lemma fhmaFiniteSlotMeasure_real_capture_pathLoss {d : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ s)
    (N : ℕ) [NeZero N] {l₀ θ W N₀ : ℝ} (hl₀ : 0 < l₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (l : EuclideanSpace ℝ (Fin d) → ℝ) (hl : ∀ x, 0 ≤ l x) :
    (fhmaFiniteSlotMeasure s N).real
        {ω | θ * (W * N₀ / (N : ℝ) +
            ∑' x : ((configOfFinset s).erasePt x₀).pts,
              if fhmaSlotSubband x₀ s ω x.1 = fhmaSlotSubband x₀ s ω x₀ then
                fhmaSlotFading x₀ s ω x.1 * l x.1 else 0) <
          fhmaSlotFading x₀ s ω x₀ * l₀} =
      Real.exp (-(θ * l₀⁻¹ * W * N₀ / (N : ℝ))) *
        ∏ x ∈ s, ((1 / (N : ℝ)) * (1 / (1 + θ * l₀⁻¹ * l x)) +
          ((N : ℝ) - 1) / (N : ℝ)) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  let μ₁ : Measure (ℝ × Fin N) := (expMeasure 1).prod (uniformOn univ)
  let ν : Measure (Fin N × (↥s → ℝ × Fin N)) :=
    (uniformOn univ).prod (Measure.pi fun _ : ↥s ↦ μ₁)
  let Y : Fin N × (↥s → ℝ × Fin N) → ℝ := fun y ↦
    W * N₀ / (N : ℝ) + ∑ x : ↥s, if (y.2 x).2 = y.1 then (y.2 x).1 * l x.1 else 0
  have hY_meas : Measurable Y := by
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun x _ ↦ ?_)
    have hev : Measurable fun y : Fin N × (↥s → ℝ × Fin N) ↦ y.2 x :=
      (measurable_pi_apply x).comp measurable_snd
    exact Measurable.ite (measurableSet_eq_fun (measurable_snd.comp hev) measurable_fst)
      ((measurable_fst.comp hev).mul measurable_const) measurable_const
  let E : Set (ℝ × Fin N × (↥s → ℝ × Fin N)) := {ω | θ * Y ω.2 < ω.1 * l₀}
  have hE_eq :
      {ω : ℝ × Fin N × (↥s → ℝ × Fin N) |
        θ * (W * N₀ / (N : ℝ) +
          ∑' x : ((configOfFinset s).erasePt x₀).pts,
            if fhmaSlotSubband x₀ s ω x.1 = fhmaSlotSubband x₀ s ω x₀ then
              fhmaSlotFading x₀ s ω x.1 * l x.1 else 0) <
        fhmaSlotFading x₀ s ω x₀ * l₀} = E := by
    ext ω
    have hf0 : fhmaSlotFading x₀ s ω x₀ = ω.1 := by simp [fhmaSlotFading]
    simp only [Set.mem_ofPred_eq, fhma_tsum_configOfFinset_pathLoss_eq hx₀ N l ω, hf0, E, Y]
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (measurable_const.mul (hY_meas.comp measurable_snd))
      (measurable_fst.mul measurable_const)
  have hae_pos : ∀ᵐ y ∂ν, ∀ x : ↥s, 0 < (y.2 x).1 := by
    rw [eventually_all]
    intro x
    have hmp : MeasurePreserving (fun y : Fin N × (↥s → ℝ × Fin N) ↦ (y.2 x).1) ν (expMeasure 1) :=
      (measurePreserving_fst (μ := expMeasure 1) (ν := uniformOn univ)).comp
        ((measurePreserving_eval (fun _ : ↥s ↦ μ₁) x).comp
          (measurePreserving_snd (μ := uniformOn univ)))
    exact hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)
  let g : Fin N → ↥s → ℝ × Fin N → ℝ := fun b₀ x q ↦
    Real.exp (-(if q.2 = b₀ then θ * l₀⁻¹ * l x.1 * max q.1 0 else 0))
  let F : Fin N × (↥s → ℝ × Fin N) → ℝ := fun y ↦
    Real.exp (-(θ * l₀⁻¹ * W * N₀ / (N : ℝ))) * ∏ x : ↥s, g y.1 x (y.2 x)
  have hprod_meas : Measurable fun y : Fin N × (↥s → ℝ × Fin N) ↦ ∏ x : ↥s, g y.1 x (y.2 x) := by
    refine Finset.measurable_prod Finset.univ fun x _ ↦ ?_
    have hev : Measurable fun y : Fin N × (↥s → ℝ × Fin N) ↦ y.2 x :=
      (measurable_pi_apply x).comp measurable_snd
    refine Real.continuous_exp.measurable.comp (Measurable.neg ?_)
    exact Measurable.ite (measurableSet_eq_fun (measurable_snd.comp hev) measurable_fst)
      (measurable_const.mul ((measurable_fst.comp hev).max measurable_const)) measurable_const
  have hprod1 : ∀ y : Fin N × (↥s → ℝ × Fin N), (∏ x : ↥s, g y.1 x (y.2 x)) ≤ 1 := fun y ↦ by
    dsimp only [g]
    rw [← Real.exp_sum]
    refine Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun x _ ↦ ?_)
    by_cases hb : (y.2 x).2 = y.1
    · simp only [hb, ↓reduceIte, Left.neg_nonpos_iff]
      have : 0 ≤ max (y.2 x).1 0 := le_max_right _ _
      have := hl x.1
      positivity
    · simp [hb]
  have hprod_int : Integrable (fun y : Fin N × (↥s → ℝ × Fin N) ↦ ∏ x : ↥s, g y.1 x (y.2 x)) ν := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
    exact hprod1 y
  have hF_nonneg : ∀ y, 0 ≤ F y := fun y ↦
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hF_int : Integrable F ν := hprod_int.const_mul _
  have hslice : ∀ᵐ y ∂ν, (expMeasure 1) ((fun h₀ : ℝ ↦ (h₀, y)) ⁻¹' E) = ENNReal.ofReal (F y) := by
    filter_upwards [hae_pos] with y hy
    have hsum_nn : 0 ≤ ∑ x : ↥s, if (y.2 x).2 = y.1 then (y.2 x).1 * l x.1 else 0 :=
      Finset.sum_nonneg fun x _ ↦ by
        by_cases hb : (y.2 x).2 = y.1
        · simp only [hb, ↓reduceIte]; have := (hy x).le; exact mul_nonneg this (hl x.1)
        · simp [hb]
    have hY_nn : 0 ≤ Y y := add_nonneg (by positivity) hsum_nn
    have hfin : (expMeasure 1) ((fun h₀ : ℝ ↦ (h₀, y)) ⁻¹' E) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    congr 1
    change (expMeasure 1).real {h₀ : ℝ | θ * Y y < h₀ * l₀} = F y
    have hsub : {h₀ : ℝ | θ * Y y < h₀ * l₀} = {h₀ : ℝ | θ * l₀⁻¹ * Y y < h₀} := by
      ext h₀; change θ * Y y < h₀ * l₀ ↔ θ * l₀⁻¹ * Y y < h₀
      rw [← div_lt_iff₀ hl₀, div_eq_mul_inv, mul_right_comm]
    have htail := expMeasure_one_real_signal_gt (α := 0) (r₀ := 1) zero_lt_one
      (mul_nonneg hθ (inv_nonneg.mpr hl₀.le)) hY_nn
    simp only [neg_zero, Real.rpow_zero, mul_one] at htail
    rw [hsub, htail]
    simp only [Y, F, g, mul_add, neg_add, Real.exp_add, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    congr 1
    · ring_nf
    · refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [max_eq_left (hy x).le]
      by_cases hb : (y.2 x).2 = y.1 <;> simp [hb, mul_assoc, mul_left_comm, mul_comm]
  rw [hE_eq, fhmaFiniteSlotMeasure_def, measureReal_def, Measure.prod_apply_symm hE_meas,
    lintegral_congr_ae hslice, ← ofReal_integral_eq_lintegral_ofReal hF_int
      (ae_of_all _ hF_nonneg), ENNReal.toReal_ofReal (integral_nonneg hF_nonneg)]
  simp only [F]
  rw [integral_const_mul, integral_prod _ hprod_int]
  congr 1
  have hinner : ∀ b₀ : Fin N,
      ∫ η : ↥s → ℝ × Fin N, (∏ x : ↥s, g b₀ x (η x)) ∂(Measure.pi fun _ : ↥s ↦ μ₁) =
        ∏ x ∈ s, ((1 / (N : ℝ)) * (1 / (1 + θ * l₀⁻¹ * l x)) +
          ((N : ℝ) - 1) / (N : ℝ)) := fun b₀ ↦ by
    rw [integral_fintype_prod_eq_prod, ← Finset.prod_coe_sort s]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hae_q : g b₀ x =ᵐ[μ₁]
        fun q : ℝ × Fin N ↦
          Real.exp (-(if q.2 = b₀ then (θ * l₀⁻¹ * l x.1) * q.1 else 0)) := by
      have hmp : MeasurePreserving Prod.fst μ₁ (expMeasure 1) := measurePreserving_fst
      filter_upwards [hmp.quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure 1)] with q hq
      simp [g, max_eq_left (le_of_lt hq), mul_assoc]
    rw [integral_congr_ae hae_q]
    exact integral_fhma_link_laplace N b₀ (mul_nonneg (mul_nonneg hθ (inv_nonneg.mpr hl₀.le))
      (hl x.1))
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

/-- Exact FHMA slot capture probability (Eq. 6) for any finite interferer configuration `s`
(`x₀ ∉ s`), valid including the noise-free regime `W * N₀ = 0`. -/
public theorem fhmaFiniteSlotMeasure_real_capture {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ s) (N : ℕ) [NeZero N]
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (fhmaFiniteSlotMeasure s N).real
        {ω | θ * (W * N₀ / (N : ℝ) +
            ∑' x : ((configOfFinset s).erasePt x₀).pts,
              if fhmaSlotSubband x₀ s ω x.1 = fhmaSlotSubband x₀ s ω x₀ then
                fhmaSlotFading x₀ s ω x.1 * ‖x.1‖ ^ (-α) else 0) <
          fhmaSlotFading x₀ s ω x₀ * r₀ ^ (-α)} =
      Real.exp (-(θ * r₀ ^ α * W * N₀ / (N : ℝ))) *
        ∏ x ∈ s, ((1 / (N : ℝ)) * (1 / (1 + θ * r₀ ^ α * ‖x‖ ^ (-α))) +
          ((N : ℝ) - 1) / (N : ℝ)) := by
  have hrp : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀ _
  have hinv : (r₀ ^ (-α))⁻¹ = r₀ ^ α := by rw [← Real.rpow_neg hr₀.le, neg_neg]
  simpa [hinv] using fhmaFiniteSlotMeasure_real_capture_pathLoss s hx₀ N hrp hθ hW hN₀
    (fun x ↦ ‖x‖ ^ (-α)) (fun x ↦ Real.rpow_nonneg (norm_nonneg x) _)

/-- Exact FHMA `{SINR > θ}` probability for any finite interferer configuration `s` (`x₀ ∉ s`) under
strictly positive thermal noise (`W > 0`, `N₀ > 0`). -/
public theorem fhmaFiniteSlotMeasure_real_sinr_gt {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ s) (N : ℕ) [NeZero N]
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 < W) (hN₀ : 0 < N₀) :
    (fhmaFiniteSlotMeasure s N).real
        {ω | θ < fhmaSINR α r₀ W N₀ x₀ (configOfFinset s) N
          (fhmaSlotFading x₀ s ω) (fhmaSlotSubband x₀ s ω)} =
      Real.exp (-(θ * r₀ ^ α * W * N₀ / (N : ℝ))) *
        ∏ x ∈ s, ((1 / (N : ℝ)) * (1 / (1 + θ * r₀ ^ α * ‖x‖ ^ (-α))) +
          ((N : ℝ) - 1) / (N : ℝ)) := by
  rw [← fhmaFiniteSlotMeasure_real_capture s hx₀ N hr₀ hθ hW.le hN₀.le]
  refine measureReal_congr ?_
  have hae_pos : ∀ᵐ ω ∂fhmaFiniteSlotMeasure s N, ∀ x : ↥s, 0 < (ω.2.2 x).1 := by
    rw [eventually_all]
    intro x
    have := isProbabilityMeasure_expMeasure zero_lt_one
    rw [fhmaFiniteSlotMeasure_def]
    have hmp : MeasurePreserving (fun ω : ℝ × Fin N × (↥s → ℝ × Fin N) ↦ (ω.2.2 x).1)
        ((expMeasure 1).prod
          ((uniformOn univ).prod (Measure.pi fun _ : ↥s ↦ (expMeasure 1).prod (uniformOn univ))))
        (expMeasure 1) :=
      (measurePreserving_fst (μ := expMeasure 1) (ν := uniformOn univ)).comp
        ((measurePreserving_eval _ x).comp
          ((measurePreserving_snd (μ := uniformOn univ)).comp
            (measurePreserving_snd (μ := expMeasure 1))))
    exact hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)
  filter_upwards [hae_pos] with ω hω
  have hden : 0 < W * N₀ / (N : ℝ) +
      ∑' x : ((configOfFinset s).erasePt x₀).pts,
        if fhmaSlotSubband x₀ s ω x.1 = fhmaSlotSubband x₀ s ω x₀ then
          fhmaSlotFading x₀ s ω x.1 * ‖x.1‖ ^ (-α) else 0 := by
    rw [fhma_tsum_configOfFinset_eq hx₀ N α ω]
    have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    refine add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ ?_)
    by_cases hb : (ω.2.2 x).2 = ω.2.1
    · simp only [hb, ↓reduceIte]; have := (hω x).le; positivity
    · simp [hb]
  simp only [fhmaSINR_apply, lt_div_iff₀ hden]

/-- On a finite interferer configuration `s` (`x₀ ∉ s`, `0 ∉ s`), `fhmaCondSuccessProb.toReal`
coincides with the exact FHMA slot capture probability on `fhmaFiniteSlotMeasure s N`. -/
public theorem toReal_fhmaCondSuccessProb_configOfFinset {d : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin d)))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ s) (h0 : ∀ x ∈ s, x ≠ 0) (N : ℕ) [NeZero N]
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ (configOfFinset s)).toReal =
      (fhmaFiniteSlotMeasure s N).real
        {ω | θ * (W * N₀ / (N : ℝ) +
            ∑' x : ((configOfFinset s).erasePt x₀).pts,
              if fhmaSlotSubband x₀ s ω x.1 = fhmaSlotSubband x₀ s ω x₀ then
                fhmaSlotFading x₀ s ω x.1 * ‖x.1‖ ^ (-α) else 0) <
          fhmaSlotFading x₀ s ω x₀ * r₀ ^ (-α)} := by
  rw [fhmaFiniteSlotMeasure_real_capture s hx₀ N hr₀ hθ hW hN₀, fhmaCondSuccessProb_def]
  let e := configOfFinsetEraseEquiv hx₀
  rw [← e.symm.tprod_eq, tprod_fintype, ← ENNReal.ofReal_prod_of_nonneg fun x _ ↦
    (fhmaInterfererFactor_mem_Icc N hr₀ hθ (e.symm x).1).1,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ ↦
      (fhmaInterfererFactor_mem_Icc N hr₀ hθ (e.symm x).1).1))]
  congr 1
  rw [← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [configOfFinsetEraseEquiv_symm_val hx₀ x]
  exact fhmaInterfererFactor_eq_of_ne_zero N hr₀ hθ (h0 x.1 x.2)

/-- Exact FHMA slot capture probability under bounded path loss `l_ε(r) = κ (r^α + ε)^{-1}`
for any finite interferer configuration `s` (`x₀ ∉ s`), `ε > 0`, `r₀ ≥ 0` (Section III-E). -/
public theorem boundedFhmaFiniteSlotMeasure_real_capture {d : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ s)
    (N : ℕ) [NeZero N] {α ε r₀ θ W N₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (fhmaFiniteSlotMeasure s N).real
        {ω | θ * (W * N₀ / (N : ℝ) +
            ∑' x : ((configOfFinset s).erasePt x₀).pts,
              if fhmaSlotSubband x₀ s ω x.1 = fhmaSlotSubband x₀ s ω x₀ then
                fhmaSlotFading x₀ s ω x.1 * (‖x.1‖ ^ α + ε)⁻¹ else 0) <
          fhmaSlotFading x₀ s ω x₀ * (r₀ ^ α + ε)⁻¹} =
      Real.exp (-(θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ))) *
        ∏ x ∈ s, ((1 / (N : ℝ)) * (1 / (1 + θ * (r₀ ^ α + ε) * (‖x‖ ^ α + ε)⁻¹)) +
          ((N : ℝ) - 1) / (N : ℝ)) := by
  have hl₀ : 0 < (r₀ ^ α + ε)⁻¹ := inv_pos.mpr (by positivity [Real.rpow_nonneg hr₀ α])
  have hinv : ((r₀ ^ α + ε)⁻¹)⁻¹ = r₀ ^ α + ε := inv_inv _
  simpa [hinv] using fhmaFiniteSlotMeasure_real_capture_pathLoss s hx₀ N hl₀ hθ hW hN₀
    (fun x ↦ (‖x‖ ^ α + ε)⁻¹)
    (fun x ↦ inv_nonneg.mpr (by positivity [Real.rpow_nonneg (norm_nonneg x) α]))

/-- On a finite interferer configuration `s` (`x₀ ∉ s`), `boundedFhmaCondSuccessProb.toReal`
coincides with the exact bounded-path-loss FHMA slot capture probability (Section III-E). -/
public theorem toReal_boundedFhmaCondSuccessProb_configOfFinset {d : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ s)
    (N : ℕ) [NeZero N] {α ε r₀ θ W N₀ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀)
    (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ (configOfFinset s)).toReal =
      (fhmaFiniteSlotMeasure s N).real
        {ω | θ * (W * N₀ / (N : ℝ) +
            ∑' x : ((configOfFinset s).erasePt x₀).pts,
              if fhmaSlotSubband x₀ s ω x.1 = fhmaSlotSubband x₀ s ω x₀ then
                fhmaSlotFading x₀ s ω x.1 * (‖x.1‖ ^ α + ε)⁻¹ else 0) <
          fhmaSlotFading x₀ s ω x₀ * (r₀ ^ α + ε)⁻¹} := by
  rw [boundedFhmaFiniteSlotMeasure_real_capture s hx₀ N hε hr₀ hθ hW hN₀,
    boundedFhmaCondSuccessProb_def]
  let e := configOfFinsetEraseEquiv hx₀
  rw [← e.symm.tprod_eq, tprod_fintype, ← ENNReal.ofReal_prod_of_nonneg fun x _ ↦
    (boundedFhmaInterfererFactor_pos_and_le_one N hα hε hr₀ hθ (e.symm x).1).1.le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ ↦
      (boundedFhmaInterfererFactor_pos_and_le_one N hα hε hr₀ hθ (e.symm x).1).1.le))]
  congr 1
  rw [← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [configOfFinsetEraseEquiv_symm_val hx₀ x, boundedFhmaInterfererFactor_def]
  have hden1 : 0 < (‖x.1‖ ^ α + ε) + θ * (r₀ ^ α + ε) :=
    add_pos_of_pos_of_nonneg (by positivity [Real.rpow_nonneg (norm_nonneg x.1) α])
      (mul_nonneg hθ (by positivity [Real.rpow_nonneg hr₀ α]))
  have hden2 : 0 < ‖x.1‖ ^ α + ε := by positivity [Real.rpow_nonneg (norm_nonneg x.1) α]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hden3 : 0 < 1 + θ * (r₀ ^ α + ε) * (‖x.1‖ ^ α + ε)⁻¹ := by
    have : 0 ≤ θ * (r₀ ^ α + ε) * (‖x.1‖ ^ α + ε)⁻¹ :=
      mul_nonneg (mul_nonneg hθ (by positivity [Real.rpow_nonneg hr₀ α])) (inv_nonneg.mpr hden2.le)
    linarith
  field_simp [hden1.ne', hden2.ne', hden3.ne', hN0]
  ring

/-- Explicit product probability law of i.i.d. unit-mean exponential fadings and i.i.d. Bernoulli
`p` transmission indicators for the desired transmitter and a finite interferer set `s`. -/
@[expose] public def alohaFiniteSlotMeasure {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (p : unitInterval) : Measure (ℝ × Bool × (↥s → ℝ × Bool)) :=
  (expMeasure 1).prod ((bernoulliMeasure true false p).prod
    (Measure.pi fun _ : ↥s ↦ (expMeasure 1).prod (bernoulliMeasure true false p)))

/-- Definitional expansion of `alohaFiniteSlotMeasure`. -/
public theorem alohaFiniteSlotMeasure_def {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (p : unitInterval) :
    alohaFiniteSlotMeasure s p =
      (expMeasure 1).prod ((bernoulliMeasure true false p).prod
        (Measure.pi fun _ : ↥s ↦ (expMeasure 1).prod (bernoulliMeasure true false p))) :=
  rfl

/-- `alohaFiniteSlotMeasure s p` is a probability measure. -/
public instance instIsProbabilityMeasureAlohaFiniteSlotMeasure {d : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin d))) (p : unitInterval) :
    IsProbabilityMeasure (alohaFiniteSlotMeasure s p) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  rw [alohaFiniteSlotMeasure_def]
  infer_instance

/-- Fading field on `ℝ^d` induced by an outcome of `alohaFiniteSlotMeasure s p` and `x₀`. -/
@[expose] public def alohaSlotFading {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (s : Finset (EuclideanSpace ℝ (Fin d))) (ω : ℝ × Bool × (↥s → ℝ × Bool))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if z = x₀ then ω.1 else if hz : z ∈ s then (ω.2.2 ⟨z, hz⟩).1 else 0

/-- Active-transmission indicator on `ℝ^d` induced by an outcome of `alohaFiniteSlotMeasure s p`
and `x₀`. -/
@[expose] public def alohaSlotActive {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (s : Finset (EuclideanSpace ℝ (Fin d))) (ω : ℝ × Bool × (↥s → ℝ × Bool))
    (z : EuclideanSpace ℝ (Fin d)) : Bool := by
  classical
  exact if z = x₀ then ω.2.1 else if hz : z ∈ s then (ω.2.2 ⟨z, hz⟩).2 else false

/-- Unapplied definitional equation for `alohaSlotFading`. -/
public theorem alohaSlotFading_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    alohaSlotFading x₀ s = fun ω z ↦ by
      classical
      exact if z = x₀ then ω.1 else if hz : z ∈ s then (ω.2.2 ⟨z, hz⟩).1 else 0 :=
  rfl

/-- Unapplied definitional equation for `alohaSlotActive`. -/
public theorem alohaSlotActive_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    alohaSlotActive x₀ s = fun ω z ↦ by
      classical
      exact if z = x₀ then ω.2.1 else if hz : z ∈ s then (ω.2.2 ⟨z, hz⟩).2 else false :=
  rfl

private lemma aloha_tsum_configOfFinset_eq {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {s : Finset (EuclideanSpace ℝ (Fin d))} (hx₀ : x₀ ∉ s) (α : ℝ)
    (ω : ℝ × Bool × (↥s → ℝ × Bool)) :
    (∑' x : ((configOfFinset s).erasePt x₀).pts,
        if alohaSlotActive x₀ s ω x.1 then
          alohaSlotFading x₀ s ω x.1 * ‖x.1‖ ^ (-α) else 0) =
      ∑ x : ↥s, if (ω.2.2 x).2 then (ω.2.2 x).1 * ‖x.1‖ ^ (-α) else 0 := by
  let e := configOfFinsetEraseEquiv hx₀
  rw [← e.symm.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hne : x.1 ≠ x₀ := fun h ↦ hx₀ (h ▸ x.2)
  have hx_act : alohaSlotActive x₀ s ω x.1 = (ω.2.2 x).2 := by
    simp [alohaSlotActive, hne, x.2]
  have hx_fad : alohaSlotFading x₀ s ω x.1 = (ω.2.2 x).1 := by
    simp [alohaSlotFading, hne, x.2]
  rw [configOfFinsetEraseEquiv_symm_val hx₀ x, hx_act, hx_fad]

/-- Exact ALOHA slot capture probability (Eq. 15) for any finite interferer configuration `s`
(`x₀ ∉ s`), valid including the noise-free regime `W * N₀ = 0`. -/
public theorem alohaFiniteSlotMeasure_real_capture {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ s) (p : unitInterval)
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (alohaFiniteSlotMeasure s p).real
        {ω | alohaSlotActive x₀ s ω x₀ = true ∧
          θ * (W * N₀ +
            ∑' x : ((configOfFinset s).erasePt x₀).pts,
              if alohaSlotActive x₀ s ω x.1 then
                alohaSlotFading x₀ s ω x.1 * ‖x.1‖ ^ (-α) else 0) <
          alohaSlotFading x₀ s ω x₀ * r₀ ^ (-α)} =
      (p : ℝ) * Real.exp (-(θ * r₀ ^ α * W * N₀)) *
        ∏ x ∈ s, ((p : ℝ) / (1 + θ * r₀ ^ α * ‖x‖ ^ (-α)) + 1 - (p : ℝ)) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  let μ₁ : Measure (ℝ × Bool) := (expMeasure 1).prod (bernoulliMeasure true false p)
  let ν : Measure (Bool × (↥s → ℝ × Bool)) :=
    (bernoulliMeasure true false p).prod (Measure.pi fun _ : ↥s ↦ μ₁)
  let Y : Bool × (↥s → ℝ × Bool) → ℝ := fun y ↦
    W * N₀ + ∑ x : ↥s, if (y.2 x).2 then (y.2 x).1 * ‖x.1‖ ^ (-α) else 0
  have hY_meas : Measurable Y := by
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun x _ ↦ ?_)
    have hev : Measurable fun y : Bool × (↥s → ℝ × Bool) ↦ y.2 x :=
      (measurable_pi_apply x).comp measurable_snd
    exact Measurable.ite (measurableSet_eq_fun (measurable_snd.comp hev) measurable_const)
      ((measurable_fst.comp hev).mul measurable_const) measurable_const
  let E : Set (ℝ × Bool × (↥s → ℝ × Bool)) := {ω | ω.2.1 = true ∧ θ * Y ω.2 < ω.1 * r₀ ^ (-α)}
  have hE_eq :
      {ω : ℝ × Bool × (↥s → ℝ × Bool) |
        alohaSlotActive x₀ s ω x₀ = true ∧
          θ * (W * N₀ +
            ∑' x : ((configOfFinset s).erasePt x₀).pts,
              if alohaSlotActive x₀ s ω x.1 then
                alohaSlotFading x₀ s ω x.1 * ‖x.1‖ ^ (-α) else 0) <
          alohaSlotFading x₀ s ω x₀ * r₀ ^ (-α)} = E := by
    ext ω
    have ha0 : alohaSlotActive x₀ s ω x₀ = ω.2.1 := by simp [alohaSlotActive]
    have hf0 : alohaSlotFading x₀ s ω x₀ = ω.1 := by simp [alohaSlotFading]
    simp only [Set.mem_ofPred_eq, aloha_tsum_configOfFinset_eq hx₀ α ω, ha0, hf0, E, Y]
  have hE_meas : MeasurableSet E :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_lt (measurable_const.mul (hY_meas.comp measurable_snd))
        (measurable_fst.mul measurable_const))
  have hae_pos : ∀ᵐ y ∂ν, ∀ x : ↥s, 0 < (y.2 x).1 := by
    rw [eventually_all]
    intro x
    have hmp : MeasurePreserving (fun y : Bool × (↥s → ℝ × Bool) ↦ (y.2 x).1) ν (expMeasure 1) :=
      (measurePreserving_fst (μ := expMeasure 1) (ν := bernoulliMeasure true false p)).comp
        ((measurePreserving_eval (fun _ : ↥s ↦ μ₁) x).comp
          (measurePreserving_snd (μ := bernoulliMeasure true false p)))
    exact hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)
  let g : ↥s → ℝ × Bool → ℝ := fun x q ↦
    Real.exp (-(if q.2 then θ * r₀ ^ α * ‖x.1‖ ^ (-α) * max q.1 0 else 0))
  let F : Bool × (↥s → ℝ × Bool) → ℝ := fun y ↦
    (if y.1 then Real.exp (-(θ * r₀ ^ α * W * N₀)) else 0) * ∏ x : ↥s, g x (y.2 x)
  have hprod_int :
      Integrable (fun η : ↥s → ℝ × Bool ↦ ∏ x : ↥s, g x (η x))
        (Measure.pi fun _ : ↥s ↦ μ₁) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun η ↦ ?_)
    · refine (Finset.measurable_prod Finset.univ fun x _ ↦ ?_).aestronglyMeasurable
      have hev : Measurable fun η : ↥s → ℝ × Bool ↦ η x := measurable_pi_apply x
      refine Real.continuous_exp.measurable.comp (Measurable.neg ?_)
      exact Measurable.ite (measurableSet_eq_fun (measurable_snd.comp hev) measurable_const)
        (measurable_const.mul ((measurable_fst.comp hev).max measurable_const)) measurable_const
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
        ← Real.exp_sum]
      refine Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun x _ ↦ ?_)
      cases (η x).2
      · simp
      · simp only [↓reduceIte, Left.neg_nonpos_iff]
        have : 0 ≤ max (η x).1 0 := le_max_right _ _
        positivity
  have hF_int : Integrable F ν :=
    (integrable_bernoulliMeasure true false p
      (fun b : Bool ↦ if b then Real.exp (-(θ * r₀ ^ α * W * N₀)) else 0)).mul_prod hprod_int
  have hF_nonneg : ∀ y, 0 ≤ F y := fun y ↦ by
    refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    cases y.1 <;> simp [(Real.exp_pos _).le]
  have hslice : ∀ᵐ y ∂ν, (expMeasure 1) ((fun h₀ : ℝ ↦ (h₀, y)) ⁻¹' E) = ENNReal.ofReal (F y) := by
    filter_upwards [hae_pos] with y hy
    cases hy1 : y.1
    · have hemp : ((fun h₀ : ℝ ↦ (h₀, y)) ⁻¹' E) = ∅ := by ext h₀; simp [E, hy1]
      simp [hemp, F, hy1]
    · have hsum_nn : 0 ≤ ∑ x : ↥s, if (y.2 x).2 then (y.2 x).1 * ‖x.1‖ ^ (-α) else 0 :=
        Finset.sum_nonneg fun x _ ↦ by
          cases (y.2 x).2
          · simp
          · simp only [↓reduceIte]; have := (hy x).le; positivity
      have hY_nn : 0 ≤ Y y := add_nonneg (by positivity) hsum_nn
      have hpre : ((fun h₀ : ℝ ↦ (h₀, y)) ⁻¹' E) = {h₀ : ℝ | θ * Y y < h₀ * r₀ ^ (-α)} := by
        ext h₀; simp [E, hy1]
      have hfin : (expMeasure 1) ((fun h₀ : ℝ ↦ (h₀, y)) ⁻¹' E) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin]
      congr 1
      change (expMeasure 1).real ((fun h₀ : ℝ ↦ (h₀, y)) ⁻¹' E) = F y
      rw [hpre, expMeasure_one_real_signal_gt hr₀ hθ hY_nn]
      simp only [Y, F, hy1, ↓reduceIte, g, mul_add, neg_add, Real.exp_add, Finset.mul_sum,
        ← Finset.sum_neg_distrib, Real.exp_sum]
      congr 1
      · ring_nf
      · refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [max_eq_left (hy x).le]
        cases (y.2 x).2 <;> simp [mul_assoc, mul_left_comm, mul_comm]
  rw [hE_eq, alohaFiniteSlotMeasure_def, measureReal_def, Measure.prod_apply_symm hE_meas,
    lintegral_congr_ae hslice, ← ofReal_integral_eq_lintegral_ofReal hF_int
      (ae_of_all _ hF_nonneg), ENNReal.toReal_ofReal (integral_nonneg hF_nonneg)]
  dsimp only [F, ν]
  rw [integral_prod_mul (fun b : Bool ↦ if b then Real.exp (-(θ * r₀ ^ α * W * N₀)) else 0)
      (fun η : ↥s → ℝ × Bool ↦ ∏ x : ↥s, g x (η x)),
    integral_bernoulliMeasure]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_zero, add_zero]
  congr 1
  rw [integral_fintype_prod_eq_prod, ← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hae_q : g x =ᵐ[μ₁]
      fun q : ℝ × Bool ↦
        Real.exp (-(if q.2 then (θ * r₀ ^ α * ‖x.1‖ ^ (-α)) * q.1 else 0)) := by
    have hmp : MeasurePreserving Prod.fst μ₁ (expMeasure 1) := measurePreserving_fst
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)] with q hq
    simp [g, max_eq_left (le_of_lt hq), mul_assoc]
  rw [integral_congr_ae hae_q]
  exact integral_aloha_link_laplace p (by positivity)

/-- Exact ALOHA `{tx_x₀ ∧ SINR > θ}` probability for any finite interferer configuration `s`
(`x₀ ∉ s`) under strictly positive thermal noise (`W > 0`, `N₀ > 0`). -/
public theorem alohaFiniteSlotMeasure_real_sinr_gt {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ s) (p : unitInterval)
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 < W) (hN₀ : 0 < N₀) :
    (alohaFiniteSlotMeasure s p).real
        {ω | alohaSlotActive x₀ s ω x₀ = true ∧
          θ < alohaSINR α r₀ W N₀ x₀ (configOfFinset s)
            (alohaSlotFading x₀ s ω) (alohaSlotActive x₀ s ω)} =
      (p : ℝ) * Real.exp (-(θ * r₀ ^ α * W * N₀)) *
        ∏ x ∈ s, ((p : ℝ) / (1 + θ * r₀ ^ α * ‖x‖ ^ (-α)) + 1 - (p : ℝ)) := by
  rw [← alohaFiniteSlotMeasure_real_capture s hx₀ p hr₀ hθ hW.le hN₀.le]
  refine measureReal_congr ?_
  have hae_pos : ∀ᵐ ω ∂alohaFiniteSlotMeasure s p, ∀ x : ↥s, 0 < (ω.2.2 x).1 := by
    rw [eventually_all]
    intro x
    have := isProbabilityMeasure_expMeasure zero_lt_one
    rw [alohaFiniteSlotMeasure_def]
    have hmp : MeasurePreserving (fun ω : ℝ × Bool × (↥s → ℝ × Bool) ↦ (ω.2.2 x).1)
        ((expMeasure 1).prod ((bernoulliMeasure true false p).prod
          (Measure.pi fun _ : ↥s ↦ (expMeasure 1).prod (bernoulliMeasure true false p))))
        (expMeasure 1) :=
      (measurePreserving_fst (μ := expMeasure 1) (ν := bernoulliMeasure true false p)).comp
        ((measurePreserving_eval _ x).comp
          ((measurePreserving_snd (μ := bernoulliMeasure true false p)).comp
            (measurePreserving_snd (μ := expMeasure 1))))
    exact hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)
  filter_upwards [hae_pos] with ω hω
  have hden : 0 < W * N₀ +
      ∑' x : ((configOfFinset s).erasePt x₀).pts,
        if alohaSlotActive x₀ s ω x.1 then
          alohaSlotFading x₀ s ω x.1 * ‖x.1‖ ^ (-α) else 0 := by
    rw [aloha_tsum_configOfFinset_eq hx₀ α ω]
    refine add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ ?_)
    cases hbx : (ω.2.2 x).2
    · simp
    · simp only [↓reduceIte]; have := (hω x).le; positivity
  simp only [alohaSINR_apply, lt_div_iff₀ hden]

/-- On a finite interferer configuration `s` (`x₀ ∉ s`, `0 ∉ s`), `alohaCondSuccessProb.toReal`
coincides with the exact ALOHA slot capture probability on `alohaFiniteSlotMeasure s p`. -/
public theorem toReal_alohaCondSuccessProb_configOfFinset {d : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin d)))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ s) (h0 : ∀ x ∈ s, x ≠ 0) (p : unitInterval)
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (alohaCondSuccessProb d α r₀ θ W N₀ (p : ℝ) x₀ (configOfFinset s)).toReal =
      (alohaFiniteSlotMeasure s p).real
        {ω | alohaSlotActive x₀ s ω x₀ = true ∧
          θ * (W * N₀ +
            ∑' x : ((configOfFinset s).erasePt x₀).pts,
              if alohaSlotActive x₀ s ω x.1 then
                alohaSlotFading x₀ s ω x.1 * ‖x.1‖ ^ (-α) else 0) <
          alohaSlotFading x₀ s ω x₀ * r₀ ^ (-α)} := by
  rw [alohaFiniteSlotMeasure_real_capture s hx₀ p hr₀ hθ hW hN₀, alohaCondSuccessProb_def]
  let e := configOfFinsetEraseEquiv hx₀
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  rw [← e.symm.tprod_eq, tprod_fintype, ← ENNReal.ofReal_prod_of_nonneg fun x _ ↦
    (alohaInterfererFactor_mem_Icc hr₀ hθ hp0 hp1 (e.symm x).1).1,
    ← ENNReal.ofReal_mul (mul_nonneg hp0 (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hp0 (Real.exp_pos _).le)
      (Finset.prod_nonneg fun x _ ↦
        (alohaInterfererFactor_mem_Icc hr₀ hθ hp0 hp1 (e.symm x).1).1))]
  congr 1
  rw [← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [configOfFinsetEraseEquiv_symm_val hx₀ x]
  exact alohaInterfererFactor_eq_of_ne_zero hr₀ hθ (h0 x.1 x.2)

end Papers.arxiv_1304_1851
