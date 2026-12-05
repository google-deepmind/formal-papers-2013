module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John
   D. Matyjas, Zhi Ding, "Linear Precoder Design for MIMO Interference Channels with
   Finite-Alphabet Signaling", arXiv:1307.4815 (v1), https://arxiv.org/abs/1307.4815, DOI:
   https://doi.org/10.1109/TCOMM.2013.072213.130132. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# MIMO Interference Channel Model, Gaussian Rates, and Finite-Alphabet Constellation Signaling

This module defines the $K$-user Multiple-Input Multiple-Output (MIMO) interference channel model,
the transmit power constraints, the Gaussian-input achievable rate and weighted sum-rate (WSR),
and the finite-alphabet discrete constellation signaling model of Yongpeng Wu, Chengshan Xiao,
Xiqi Gao, John D. Matyjas, and Zhi Ding, *Linear Precoder Design for MIMO Interference Channels
with Finite-Alphabet Signaling*, `arXiv:1307.4815v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1307_4815.MIMOICChannel`: $K$-user MIMO interference channel matrices
  $\mathbf{H}_{ji} \in \mathbb{C}^{N_{r_j} \times N_{t_i}}$.
- `Papers.arxiv_1307_4815.IsChannelNormalized`, `Papers.arxiv_1307_4815.IsPowerFeasible`,
  `Papers.arxiv_1307_4815.powerFeasibleSet`: channel trace normalization
  $\mathrm{tr}(\mathbf{H}_{ji}\mathbf{H}_{ji}^H) = N_{r_j}$ and per-user transmit power constraint
  $\mathrm{tr}(\mathbf{G}_j\mathbf{G}_j^H) \le P_j$.
- `Papers.arxiv_1307_4815.complexNormSq`, `Papers.arxiv_1307_4815.frobeniusNormSq`:
  complex Euclidean vector norm squared $\|\mathbf{z}\|^2 = \sum_r \|z_r\|^2$ and Frobenius matrix
  norm squared $\|\mathbf{A}\|_F^2 = \mathrm{Re}\,\mathrm{tr}(\mathbf{A}\mathbf{A}^H)$.
- `Papers.arxiv_1307_4815.noiseMeasure`, `Papers.arxiv_1307_4815.receivedMean`:
  proper circularly symmetric complex Gaussian noise $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$
  via `TauCeti.Probability.properComplexGaussianMeasure` and noiseless received signal vector.
- `Papers.arxiv_1307_4815.gaussianTotalCov`, `Papers.arxiv_1307_4815.gaussianInterfCov`,
  `Papers.arxiv_1307_4815.gaussianUserRate`, `Papers.arxiv_1307_4815.gaussianWSR`:
  Gaussian-input covariance matrices, user achievable rate, and weighted sum-rate.
- `Papers.arxiv_1307_4815.FiniteConstellation`, `Papers.arxiv_1307_4815.IsUnitCovSymmetric`:
  product constellation $I_j = S_j^{N_{t_j}}$ of cardinality $M_j = Q_j^{N_{t_j}}$ and symmetric
  unit-covariance discrete input condition.
- `Papers.arxiv_1307_4815.finiteUserOutputMeasure`, `Papers.arxiv_1307_4815.finiteJointLaw`,
  `Papers.arxiv_1307_4815.finiteMutualInfoRate`, `Papers.arxiv_1307_4815.finiteH1`,
  `Papers.arxiv_1307_4815.finiteH2`, `Papers.arxiv_1307_4815.finiteUserRate`,
  `Papers.arxiv_1307_4815.finiteWSR`, `Papers.arxiv_1307_4815.finiteSumRate`:
  canonical mutual information $I(\mathbf{x}_j; \mathbf{y}_j)$ in bits and explicit expectation
  formulas $H_{1,j}$, $H_{2,j}$, $R_{j,\mathrm{finite}}$, and $R_{\mathrm{wsum,finite}}$.
- `Papers.arxiv_1307_4815.extrinsicLLR`, `Papers.arxiv_1307_4815.finiteLikelihood`:
  soft MAP detector likelihood and extrinsic log-likelihood ratio.

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section II, `\label{eqn:power_constraint}`:
  `MIMOICChannel`, `receivedMean`, `receivedSignal`, `IsChannelNormalized`, `IsPowerFeasible`,
  `powerFeasibleSet`, `noiseCovMatrix`, `noiseMeasure`.
- Section II, `\label{eqn:RWSR}`:
  `gaussianTotalCov`, `gaussianInterfCov`, `gaussianUserRate`, `gaussianWSR`.
- Section III-A, `\label{eqn:achievable_H_2}`:
  `FiniteConstellation`, `finiteH1`, `finiteH2`, `finiteUserRate`, `finiteMutualInfoRate`.
- Section III-B, `\label{eqn:WSR_2}`: `finiteWSR`, `finiteSumRate`.
- Section III-D, `\label{li_funtion}`:
  `gaussianInterfCov`, `whitenedSignal`, `finiteLikelihood`, `extrinsicLLR`.

## Formalization Notes

See `README.md#formalization-notes` for minor typographical discrepancies in intermediate proof
displays (`\label{eqn:H_yx_4}` and `\label{eqn:nec_cod_1}`).
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix TauCeti TauCeti.Probability InformationTheory
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_1307_4815

/-! ### Complex Euclidean Vector Norm and Frobenius Matrix Norm -/

/-- Squared Euclidean norm $\|\mathbf{z}\|^2 = \sum_r \|z_r\|^2$ of a complex vector
$\mathbf{z} \in \mathbb{C}^\iota$. -/
noncomputable def complexNormSq {ι : Type*} [Fintype ι] (z : ι → ℂ) : ℝ :=
  ∑ r : ι, ‖z r‖ ^ 2

theorem complexNormSq_def {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    complexNormSq z = ∑ r : ι, ‖z r‖ ^ 2 := by
  rfl

@[simp]
theorem complexNormSq_zero {ι : Type*} [Fintype ι] :
    complexNormSq (0 : ι → ℂ) = 0 := by
  simp [complexNormSq]

theorem complexNormSq_nonneg {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    0 ≤ complexNormSq z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem complexNormSq_eq_zero_iff {ι : Type*} [Fintype ι] {z : ι → ℂ} :
    complexNormSq z = 0 ↔ z = 0 := by
  rw [complexNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

theorem complexNormSq_pos_of_ne_zero {ι : Type*} [Fintype ι] {z : ι → ℂ} (hz : z ≠ 0) :
    0 < complexNormSq z :=
  lt_of_le_of_ne (complexNormSq_nonneg z) (Ne.symm (mt complexNormSq_eq_zero_iff.mp hz))

@[simp]
theorem complexNormSq_neg {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    complexNormSq (-z) = complexNormSq z := by
  simp [complexNormSq]

theorem complexNormSq_eq_re_dotProduct {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    complexNormSq z = (star z ⬝ᵥ z).re := by
  rw [complexNormSq_def, dotProduct]
  simp only [Pi.star_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Squared Frobenius norm $\|\mathbf{A}\|_F^2 = \sum_{r,c} \|A_{r,c}\|^2$ of a complex matrix
$\mathbf{A} \in \mathbb{C}^{\rho \times \kappa}$. -/
noncomputable def frobeniusNormSq {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (A : Matrix ρ κ ℂ) : ℝ :=
  ∑ r : ρ, ∑ c : κ, ‖A r c‖ ^ 2

theorem frobeniusNormSq_def {ρ κ : Type*} [Fintype ρ] [Fintype κ] (A : Matrix ρ κ ℂ) :
    frobeniusNormSq A = ∑ r : ρ, ∑ c : κ, ‖A r c‖ ^ 2 := by
  rfl

@[simp]
theorem frobeniusNormSq_zero {ρ κ : Type*} [Fintype ρ] [Fintype κ] :
    frobeniusNormSq (0 : Matrix ρ κ ℂ) = 0 := by
  simp [frobeniusNormSq]

theorem frobeniusNormSq_nonneg {ρ κ : Type*} [Fintype ρ] [Fintype κ] (A : Matrix ρ κ ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusNormSq_eq_re_trace_mul_conjTranspose {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (A : Matrix ρ κ ℂ) :
    frobeniusNormSq A = (A * Aᴴ).trace.re := by
  rw [frobeniusNormSq_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_comm (A r c), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem frobeniusNormSq_eq_re_trace_conjTranspose_mul {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (A : Matrix ρ κ ℂ) :
    frobeniusNormSq A = (Aᴴ * A).trace.re := by
  rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, Matrix.trace_mul_comm]

theorem frobeniusNormSq_eq_zero_iff {ρ κ : Type*} [Fintype ρ] [Fintype κ] {A : Matrix ρ κ ℂ} :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), ← Matrix.ext_iff]

theorem frobeniusNormSq_smul {ρ κ : Type*} [Fintype ρ] [Fintype κ] (c : ℂ) (A : Matrix ρ κ ℂ) :
    frobeniusNormSq (c • A) = ‖c‖ ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Finset.mul_sum]

/-! ### K-User MIMO Interference Channel System Model -/

/-- A $K$-user MIMO interference channel with $N_{t_i}$ transmit antennas at transmitter $i$ and
$N_{r_j}$ receive antennas at receiver $j$, specified by channel response matrices
$\mathbf{H}_{ji} \in \mathbb{C}^{N_{r_j} \times N_{t_i}}$. -/
@[ext]
structure MIMOICChannel (K : ℕ) (Nt Nr : Fin K → ℕ) where
  /-- Channel response matrix $\mathbf{H}_{ji} \in \mathbb{C}^{N_{r_j} \times N_{t_i}}$ from
  transmitter $i$ to receiver $j$. -/
  H : ∀ (j i : Fin K), Matrix (Fin (Nr j)) (Fin (Nt i)) ℂ

/-- Profile of linear precoding matrices
$\mathbf{G}_i \in \mathbb{C}^{N_{t_i} \times N_{t_i}}$ across all $K$ transmitters. -/
abbrev PrecoderProfile (K : ℕ) (Nt : Fin K → ℕ) : Type :=
  ∀ i : Fin K, Matrix (Fin (Nt i)) (Fin (Nt i)) ℂ

/-- Channel normalization condition $\mathrm{tr}(\mathbf{H}_{ji}\mathbf{H}_{ji}^H) = N_{r_j}$ for
all $i, j \in \{1, \dots, K\}$. -/
def IsChannelNormalized {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr) : Prop :=
  ∀ j i : Fin K, frobeniusNormSq (ch.H j i) = (Nr j : ℝ)

@[simp]
theorem isChannelNormalized_iff {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr) :
    IsChannelNormalized ch ↔ ∀ j i : Fin K, frobeniusNormSq (ch.H j i) = (Nr j : ℝ) := by
  rfl

/-- Per-transmitter average power constraint $\mathrm{tr}(\mathbf{G}_j \mathbf{G}_j^H) \le P_j$
for all $j \in \{1, \dots, K\}$. -/
def IsPowerFeasible {K : ℕ} {Nt : Fin K → ℕ} (P : Fin K → ℝ) (G : PrecoderProfile K Nt) : Prop :=
  ∀ j : Fin K, frobeniusNormSq (G j) ≤ P j

@[simp]
theorem isPowerFeasible_iff {K : ℕ} {Nt : Fin K → ℕ} (P : Fin K → ℝ) (G : PrecoderProfile K Nt) :
    IsPowerFeasible P G ↔ ∀ j : Fin K, frobeniusNormSq (G j) ≤ P j := by
  rfl

/-- The compact convex feasible set of precoding matrix profiles satisfying
$\mathrm{tr}(\mathbf{G}_j^H \mathbf{G}_j) \le P_j$ for every user $j$. -/
def powerFeasibleSet {K : ℕ} {Nt : Fin K → ℕ} (P : Fin K → ℝ) : Set (PrecoderProfile K Nt) :=
  {G | IsPowerFeasible P G}

@[simp]
theorem mem_powerFeasibleSet_iff {K : ℕ} {Nt : Fin K → ℕ} {P : Fin K → ℝ}
    {G : PrecoderProfile K Nt} :
    G ∈ powerFeasibleSet P ↔ IsPowerFeasible P G := by
  rfl

/-- Noiseless received signal $\sum_{i=1}^K \mathbf{H}_{ji}\mathbf{G}_i\mathbf{x}_i$ at receiver
$j$. -/
def receivedMean {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (j : Fin K) (x : ∀ i : Fin K, Fin (Nt i) → ℂ) :
    Fin (Nr j) → ℂ :=
  ∑ i : Fin K, (ch.H j i * G i) *ᵥ x i

theorem receivedMean_def {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (j : Fin K) (x : ∀ i : Fin K, Fin (Nt i) → ℂ) :
    receivedMean ch G j x = ∑ i : Fin K, (ch.H j i * G i) *ᵥ x i := by
  rfl

/-- Observed received signal $\mathbf{y}_j = \mathbf{H}_{jj}\mathbf{G}_j\mathbf{x}_j +
\sum_{i \neq j} \mathbf{H}_{ji}\mathbf{G}_i\mathbf{x}_i + \mathbf{n}_j$ at receiver $j$. -/
def receivedSignal {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (j : Fin K) (x : ∀ i : Fin K, Fin (Nt i) → ℂ)
    (n : Fin (Nr j) → ℂ) : Fin (Nr j) → ℂ :=
  receivedMean ch G j x + n

theorem receivedSignal_def {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (j : Fin K) (x : ∀ i : Fin K, Fin (Nt i) → ℂ)
    (n : Fin (Nr j) → ℂ) :
    receivedSignal ch G j x n = receivedMean ch G j x + n := by
  rfl

theorem receivedSignal_eq_desired_add_interf {K : ℕ} {Nt Nr : Fin K → ℕ}
    (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt) (j : Fin K)
    (x : ∀ i : Fin K, Fin (Nt i) → ℂ) (n : Fin (Nr j) → ℂ) :
    receivedSignal ch G j x n =
      (ch.H j j * G j) *ᵥ x j +
        (∑ i ∈ Finset.univ.erase j, (ch.H j i * G i) *ᵥ x i) + n := by
  rw [receivedSignal, receivedMean, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]

/-- Isotropic complex Gaussian noise covariance matrix $\sigma^2 \mathbf{I}_d$. -/
def noiseCovMatrix (d : ℕ) (σSq : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  (σSq : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

theorem noiseCovMatrix_def (d : ℕ) (σSq : ℝ) :
    noiseCovMatrix d σSq = (σSq : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rfl

theorem posDef_noiseCovMatrix {d : ℕ} {σSq : ℝ} (hσ : 0 < σSq) :
    (noiseCovMatrix d σSq).PosDef := by
  rw [noiseCovMatrix]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).PosDef := Matrix.PosDef.one
  rw [show (σSq : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
    σSq • (1 : Matrix (Fin d) (Fin d) ℂ) from by ext; simp [Algebra.smul_def]]
  exact h1.smul hσ

/-- Proper circularly symmetric complex Gaussian noise law $\mathcal{CN}(\mathbf{0}, \sigma^2
\mathbf{I}_d)$ on $\mathbb{C}^d$, built directly from
`TauCeti.Probability.properComplexGaussianMeasure`. -/
noncomputable def noiseMeasure (d : ℕ) (σSq : ℝ) : Measure (Fin d → ℂ) :=
  properComplexGaussianMeasure 0 (noiseCovMatrix d σSq)

theorem noiseMeasure_def (d : ℕ) (σSq : ℝ) :
    noiseMeasure d σSq = properComplexGaussianMeasure 0 (noiseCovMatrix d σSq) := by
  rfl

instance instIsProbabilityMeasureNoiseMeasure (d : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (noiseMeasure d σSq) := by
  rw [noiseMeasure]
  infer_instance

/-! ### Gaussian-Input Achievable Rate and Weighted Sum-Rate -/

/-- Total received covariance matrix $\sigma^2 \mathbf{I}_{N_{r_j}} +
\sum_{i=1}^K \mathbf{H}_{ji}\mathbf{G}_i\mathbf{G}_i^H\mathbf{H}_{ji}^H$ at receiver $j$ under
unit-covariance Gaussian inputs. -/
def gaussianTotalCov {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ :=
  noiseCovMatrix (Nr j) σSq +
    ∑ i : Fin K, (ch.H j i * G i) * (ch.H j i * G i)ᴴ

theorem gaussianTotalCov_def {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    gaussianTotalCov ch G σSq j =
      noiseCovMatrix (Nr j) σSq + ∑ i : Fin K, (ch.H j i * G i) * (ch.H j i * G i)ᴴ := by
  rfl

/-- Interference-plus-noise covariance matrix $\mathbf{C}_j = \sigma^2 \mathbf{I}_{N_{r_j}} +
\sum_{i \neq j} \mathbf{H}_{ji}\mathbf{G}_i\mathbf{G}_i^H\mathbf{H}_{ji}^H$ at receiver $j$. -/
def gaussianInterfCov {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ :=
  noiseCovMatrix (Nr j) σSq +
    ∑ i ∈ Finset.univ.erase j, (ch.H j i * G i) * (ch.H j i * G i)ᴴ

theorem gaussianInterfCov_def {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    gaussianInterfCov ch G σSq j =
      noiseCovMatrix (Nr j) σSq +
        ∑ i ∈ Finset.univ.erase j, (ch.H j i * G i) * (ch.H j i * G i)ᴴ := by
  rfl

theorem gaussianTotalCov_eq_interf_add {K : ℕ} {Nt Nr : Fin K → ℕ}
    (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    gaussianTotalCov ch G σSq j =
      gaussianInterfCov ch G σSq j + (ch.H j j * G j) * (ch.H j j * G j)ᴴ := by
  rw [gaussianTotalCov, gaussianInterfCov, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  abel

/-- Achievable rate $R_j$ (in bits/s/Hz) for user $j$ under $\mathcal{CN}(\mathbf{0}, \mathbf{I})$
inputs: $\log_2 \det \mathbf{\Sigma}_{\mathrm{tot},j} -
\log_2 \det \mathbf{\Sigma}_{\mathrm{int},j}$. -/
noncomputable def gaussianUserRate {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) : ℝ :=
  Real.logb 2 (gaussianTotalCov ch G σSq j).det.re -
    Real.logb 2 (gaussianInterfCov ch G σSq j).det.re

theorem gaussianUserRate_def {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    gaussianUserRate ch G σSq j =
      Real.logb 2 (gaussianTotalCov ch G σSq j).det.re -
        Real.logb 2 (gaussianInterfCov ch G σSq j).det.re := by
  rfl

/-- Weighted sum-rate $R_{\mathrm{wsum}} = \sum_{j=1}^K \mu_j R_j$ under Gaussian inputs. -/
noncomputable def gaussianWSR {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) (σSq : ℝ) : ℝ :=
  ∑ j : Fin K, μ j * gaussianUserRate ch G σSq j

theorem gaussianWSR_def {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) (σSq : ℝ) :
    gaussianWSR ch μ G σSq = ∑ j : Fin K, μ j * gaussianUserRate ch G σSq j := by
  rfl

/-- Complex matrix gradient expression $\nabla_{\mathbf{G}_k} R_{\mathrm{wsum}}$ for the Gaussian
weighted sum-rate (Section II). -/
noncomputable def gaussianWSRGrad {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) (σSq : ℝ) (k : Fin K) :
    Matrix (Fin (Nt k)) (Fin (Nt k)) ℂ :=
  ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
    ((∑ j : Fin K, ((μ j : ℂ) • ((ch.H j k)ᴴ * (gaussianTotalCov ch G σSq j)⁻¹ * ch.H j k * G k))) -
      ∑ j ∈ Finset.univ.erase k,
        ((μ j : ℂ) • ((ch.H j k)ᴴ * (gaussianInterfCov ch G σSq j)⁻¹ * ch.H j k * G k)))

theorem gaussianWSRGrad_def {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) (σSq : ℝ) (k : Fin K) :
    gaussianWSRGrad ch μ G σSq k =
      ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
        ((∑ j : Fin K,
            ((μ j : ℂ) • ((ch.H j k)ᴴ * (gaussianTotalCov ch G σSq j)⁻¹ * ch.H j k * G k))) -
          ∑ j ∈ Finset.univ.erase k,
            ((μ j : ℂ) • ((ch.H j k)ᴴ * (gaussianInterfCov ch G σSq j)⁻¹ * ch.H j k * G k))) := by
  rfl

/-! ### Finite-Alphabet Discrete Constellation Model -/

/-- Finite scalar modulation alphabet $S_j \subset \mathbb{C}$ of size $Q_j \ge 1$ for each user
$j$, generating the product vector constellation $I_j = S_j^{N_{t_j}}$ of cardinality
$M_j = Q_j^{N_{t_j}}$. -/
structure FiniteConstellation (K : ℕ) (Nt : Fin K → ℕ) where
  /-- Scalar constellation size $Q_j$ for user $j$. -/
  Q : Fin K → ℕ
  /-- Nonemptiness $Q_j \ge 1$ of each scalar constellation. -/
  hQ_pos : ∀ j : Fin K, 0 < Q j
  /-- Injective map encoding the $Q_j$ distinct scalar modulation symbols in $\mathbb{C}$. -/
  sym : ∀ j : Fin K, Fin (Q j) ↪ ℂ

namespace FiniteConstellation

variable {K : ℕ} {Nt : Fin K → ℕ} (fc : FiniteConstellation K Nt)

/-- Type of transmit symbol vectors $I_j = S_j^{N_{t_j}}$ for user $j$, indexed by
`Fin (Nt j) → Fin (fc.Q j)`. -/
abbrev CodebookIdx (j : Fin K) : Type :=
  Fin (Nt j) → Fin (fc.Q j)

/-- Cardinality $M_j = Q_j^{N_{t_j}}$ of the $N_{t_j}$-dimensional product constellation $I_j$. -/
def M (j : Fin K) : ℕ :=
  (fc.Q j) ^ (Nt j)

theorem M_def (j : Fin K) : fc.M j = (fc.Q j) ^ (Nt j) := by
  rfl

/-- The cardinality of the product constellation `fc.CodebookIdx j` is `fc.M j`. -/
theorem card_codebookIdx (j : Fin K) :
    Fintype.card (fc.CodebookIdx j) = fc.M j := by
  simp [CodebookIdx, M]

/-- Every product constellation `fc.CodebookIdx j` has positive cardinality. -/
theorem M_pos (j : Fin K) : 0 < fc.M j :=
  pow_pos (fc.hQ_pos j) (Nt j)

/-- Every product constellation `fc.CodebookIdx j` is nonempty. -/
instance instNonemptyCodebookIdx (j : Fin K) : Nonempty (fc.CodebookIdx j) := by
  have : Nonempty (Fin (fc.Q j)) := Fin.pos_iff_nonempty.mp (fc.hQ_pos j)
  infer_instance

/-- Joint constellation index tuple $(m_1, \dots, m_K) \in \prod_{i=1}^K I_i$ across all $K$
users. -/
abbrev JointIdx : Type :=
  ∀ i : Fin K, fc.CodebookIdx i

/-- Leave-one-out constellation index tuple $(m_i)_{i \neq j}$ for interference users relative to
receiver $j$. -/
abbrev InterfIdx (j : Fin K) : Type :=
  ∀ i : {i : Fin K // i ≠ j}, fc.CodebookIdx i.1

/-- The cardinality of the joint constellation `fc.JointIdx` is $\prod_i M_i$. -/
theorem card_jointIdx :
    Fintype.card fc.JointIdx = ∏ i : Fin K, fc.M i := by
  simp [JointIdx, M]

/-- The cardinality of the leave-one-out interference constellation `fc.InterfIdx j` is
$\prod_{i \neq j} M_i$. -/
theorem card_interfIdx (j : Fin K) :
    Fintype.card (fc.InterfIdx j) = ∏ i ∈ Finset.univ.erase j, fc.M i := by
  change Fintype.card (∀ i : {i : Fin K // i ≠ j}, fc.CodebookIdx i.1) = _
  rw [Fintype.card_pi]
  simp only [card_codebookIdx]
  refine Finset.prod_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

theorem prod_M_pos : 0 < ∏ i : Fin K, fc.M i :=
  Finset.prod_pos fun i _ ↦ fc.M_pos i

theorem prod_erase_M_pos (j : Fin K) : 0 < ∏ i ∈ Finset.univ.erase j, fc.M i :=
  Finset.prod_pos fun i _ ↦ fc.M_pos i

instance instNonemptyJointIdx : Nonempty fc.JointIdx :=
  Fintype.card_pos_iff.mp (by rw [fc.card_jointIdx]; exact fc.prod_M_pos)

instance instNonemptyInterfIdx (j : Fin K) : Nonempty (fc.InterfIdx j) :=
  Fintype.card_pos_iff.mp (by rw [fc.card_interfIdx]; exact fc.prod_erase_M_pos j)

/-- Transmitted complex vector $\mathbf{x}_{j,m} \in \mathbb{C}^{N_{t_j}}$ corresponding to
product constellation index $m \in I_j$. -/
def xVec (j : Fin K) (m : fc.CodebookIdx j) : Fin (Nt j) → ℂ :=
  fun t ↦ fc.sym j (m t)

theorem xVec_def (j : Fin K) (m : fc.CodebookIdx j) :
    fc.xVec j m = fun t ↦ fc.sym j (m t) := by
  rfl

@[simp]
theorem xVec_apply (j : Fin K) (m : fc.CodebookIdx j) (t : Fin (Nt j)) :
    fc.xVec j m t = fc.sym j (m t) := by
  rfl

theorem xVec_injective (j : Fin K) : Function.Injective (fc.xVec j) := by
  intro m₁ m₂ h
  funext t
  exact (fc.sym j).injective (congr_fun h t)

/-- Difference vector $\mathbf{d}_{j, m_j, n_j} = \mathbf{x}_{j,m_j} - \mathbf{x}_{j,n_j}$. -/
def diffVec (j : Fin K) (m n : fc.CodebookIdx j) : Fin (Nt j) → ℂ :=
  fc.xVec j m - fc.xVec j n

theorem diffVec_def (j : Fin K) (m n : fc.CodebookIdx j) :
    fc.diffVec j m n = fc.xVec j m - fc.xVec j n := by
  rfl

@[simp]
theorem diffVec_self (j : Fin K) (m : fc.CodebookIdx j) :
    fc.diffVec j m m = 0 :=
  sub_self _

theorem diffVec_neg (j : Fin K) (m n : fc.CodebookIdx j) :
    fc.diffVec j n m = -fc.diffVec j m n := by
  simp [diffVec]

theorem diffVec_eq_zero_iff (j : Fin K) {m n : fc.CodebookIdx j} :
    fc.diffVec j m n = 0 ↔ m = n := by
  rw [diffVec, sub_eq_zero, (fc.xVec_injective j).eq_iff]

/-- Combine a desired user index $m_j \in I_j$ with an interference index tuple
$m_{-j} \in \prod_{i \neq j} I_i$ into a full joint index tuple in $\prod_{i=1}^K I_i$. -/
def joinInterf (j : Fin K) (mj : fc.CodebookIdx j) (mRest : fc.InterfIdx j) : fc.JointIdx :=
  fun i ↦ if h : i = j then h ▸ mj else mRest ⟨i, h⟩

/-- Restrict a joint index tuple $m \in \prod_{i=1}^K I_i$ to the interference users $i \neq j$. -/
def projInterf (j : Fin K) (m : fc.JointIdx) : fc.InterfIdx j :=
  fun i ↦ m i.1

@[simp]
theorem projInterf_apply (j : Fin K) (m : fc.JointIdx) (i : {i : Fin K // i ≠ j}) :
    fc.projInterf j m i = m i.1 := by
  rfl

@[simp]
theorem joinInterf_self (j : Fin K) (mj : fc.CodebookIdx j) (mRest : fc.InterfIdx j) :
    fc.joinInterf j mj mRest j = mj := by
  simp [joinInterf]

@[simp]
theorem joinInterf_ne (j : Fin K) (mj : fc.CodebookIdx j) (mRest : fc.InterfIdx j)
    {i : Fin K} (hi : i ≠ j) :
    fc.joinInterf j mj mRest i = mRest ⟨i, hi⟩ := by
  simp [joinInterf, hi]

@[simp]
theorem projInterf_joinInterf (j : Fin K) (mj : fc.CodebookIdx j) (mRest : fc.InterfIdx j) :
    fc.projInterf j (fc.joinInterf j mj mRest) = mRest := by
  funext i
  exact fc.joinInterf_ne j mj mRest i.2

@[simp]
theorem joinInterf_projInterf (j : Fin K) (m : fc.JointIdx) :
    fc.joinInterf j (m j) (fc.projInterf j m) = m := by
  funext i
  by_cases h : i = j
  · subst h; simp [joinInterf]
  · simp [joinInterf, projInterf, h]

/-- Equivalence $\prod_{i=1}^K I_i \simeq I_j \times \prod_{i \neq j} I_i$ splitting out user
$j$. -/
@[expose] def splitJointEquiv (j : Fin K) :
    fc.JointIdx ≃ fc.CodebookIdx j × fc.InterfIdx j where
  toFun m := (m j, fc.projInterf j m)
  invFun p := fc.joinInterf j p.1 p.2
  left_inv m := fc.joinInterf_projInterf j m
  right_inv p := Prod.ext (fc.joinInterf_self j p.1 p.2) (fc.projInterf_joinInterf j p.1 p.2)

@[simp]
theorem splitJointEquiv_apply (j : Fin K) (m : fc.JointIdx) :
    fc.splitJointEquiv j m = (m j, fc.projInterf j m) := by
  rfl

@[simp]
theorem splitJointEquiv_symm_apply (j : Fin K) (p : fc.CodebookIdx j × fc.InterfIdx j) :
    (fc.splitJointEquiv j).symm p = fc.joinInterf j p.1 p.2 := by
  rfl

/-- Zero-mean and unit-covariance symmetry condition on the discrete constellation:
$\sum_{m \in I_j} \mathbf{x}_{j,m}\mathbf{x}_{j,m}^H = M_j \mathbf{I}_{N_{t_j}}$ and
$\sum_{m \in I_j} \mathbf{x}_{j,m} = \mathbf{0}$ (equivalently
$\sum_{m, n \in I_j} \mathbf{x}_{j,m}\mathbf{x}_{j,n}^H = \mathbf{0}$). -/
def IsUnitCovSymmetric : Prop :=
  (∀ j : Fin K, ∑ m : fc.CodebookIdx j, fc.xVec j m = 0) ∧
    (∀ j : Fin K,
      ∑ m : fc.CodebookIdx j, vecMulVec (fc.xVec j m) (star (fc.xVec j m)) =
        (fc.M j : ℂ) • (1 : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ))

theorem isUnitCovSymmetric_iff :
    fc.IsUnitCovSymmetric ↔
      (∀ j : Fin K, ∑ m : fc.CodebookIdx j, fc.xVec j m = 0) ∧
        (∀ j : Fin K,
          ∑ m : fc.CodebookIdx j, vecMulVec (fc.xVec j m) (star (fc.xVec j m)) =
            (fc.M j : ℂ) • (1 : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ)) := by
  rfl

end FiniteConstellation

/-! ### Finite-Alphabet Mutual Information and Explicit Rate Expressions -/

section FiniteAlphabetRate

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Inner sum $H_{1,j}(m_1, \dots, m_K, \mathbf{n})$ in Proposition 1. -/
noncomputable def finiteH1 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (m : fc.JointIdx)
    (nVec : Fin (Nr j) → ℂ) : ℝ :=
  ∑ n : fc.JointIdx,
    Real.exp
      (-complexNormSq ((∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i)) + nVec) / σSq)

theorem finiteH1_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (m : fc.JointIdx)
    (nVec : Fin (Nr j) → ℂ) :
    finiteH1 ch fc G σSq j m nVec =
      ∑ n : fc.JointIdx,
        Real.exp (-complexNormSq
          ((∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i)) + nVec) / σSq) := by
  rfl

/-- Inner interference sum $H_{2,j}(m_{-j}, \mathbf{n})$ in Proposition 1. -/
noncomputable def finiteH2 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (mRest : fc.InterfIdx j)
    (nVec : Fin (Nr j) → ℂ) : ℝ :=
  ∑ nRest : fc.InterfIdx j,
    Real.exp
      (-complexNormSq
        ((∑ i : {i : Fin K // i ≠ j},
          (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i)) + nVec) / σSq)

theorem finiteH2_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (mRest : fc.InterfIdx j)
    (nVec : Fin (Nr j) → ℂ) :
    finiteH2 ch fc G σSq j mRest nVec =
      ∑ nRest : fc.InterfIdx j,
        Real.exp (-complexNormSq
          ((∑ i : {i : Fin K // i ≠ j},
            (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i)) + nVec) / σSq) := by
  rfl

/-- Explicit closed-form finite-alphabet achievable rate $R_{j,\mathrm{finite}}$ for user $j$
in Proposition 1. -/
noncomputable def finiteUserRate (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) : ℝ :=
  Real.logb 2 (fc.M j) -
    (1 / (∏ i : Fin K, (fc.M i : ℝ))) *
      ∑ m : fc.JointIdx,
        ∫ nVec,
          Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
            finiteH2 ch fc G σSq j (fc.projInterf j m) nVec)
          ∂noiseMeasure (Nr j) σSq

theorem finiteUserRate_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    finiteUserRate ch fc G σSq j =
      Real.logb 2 (fc.M j) -
        (1 / (∏ i : Fin K, (fc.M i : ℝ))) *
          ∑ m : fc.JointIdx,
            ∫ nVec,
              Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
                finiteH2 ch fc G σSq j (fc.projInterf j m) nVec)
              ∂noiseMeasure (Nr j) σSq := by
  rfl

/-- Weighted sum-rate $R_{\mathrm{wsum,finite}}(\mathbf{G}_1, \dots, \mathbf{G}_K) =
\sum_{j=1}^K \mu_j R_{j,\mathrm{finite}}$. -/
noncomputable def finiteWSR (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) (σSq : ℝ) : ℝ :=
  ∑ j : Fin K, μ j * finiteUserRate ch fc G σSq j

theorem finiteWSR_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) (σSq : ℝ) :
    finiteWSR ch fc μ G σSq = ∑ j : Fin K, μ j * finiteUserRate ch fc G σSq j := by
  rfl

/-- Unweighted finite-alphabet sum-rate $\sum_{j=1}^K R_{j,\mathrm{finite}}$. -/
noncomputable def finiteSumRate (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) : ℝ :=
  ∑ j : Fin K, finiteUserRate ch fc G σSq j

theorem finiteSumRate_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) :
    finiteSumRate ch fc G σSq = ∑ j : Fin K, finiteUserRate ch fc G σSq j := by
  rfl

theorem finiteSumRate_eq_finiteWSR_one (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) :
    finiteSumRate ch fc G σSq = finiteWSR ch fc (fun _ ↦ 1) G σSq := by
  simp [finiteSumRate, finiteWSR]

/-- Conditional channel output measure $W_j(m_j)$ on $\mathbb{C}^{N_{r_j}}$ given desired user
input $m_j \in I_j$, averaging the complex Gaussian received laws uniformly over all interference
inputs $m_{-j} \in \prod_{i \neq j} I_i$. -/
noncomputable def finiteUserOutputMeasure (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (mj : fc.CodebookIdx j) : Measure (Fin (Nr j) → ℂ) :=
  ((∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ≥0∞))⁻¹) •
    ∑ mRest : fc.InterfIdx j,
      properComplexGaussianMeasure
        (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
        (noiseCovMatrix (Nr j) σSq)

theorem finiteUserOutputMeasure_def (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (mj : fc.CodebookIdx j) :
    finiteUserOutputMeasure ch fc G σSq j mj =
      ((∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ≥0∞))⁻¹) •
        ∑ mRest : fc.InterfIdx j,
          properComplexGaussianMeasure
            (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
            (noiseCovMatrix (Nr j) σSq) := by
  rfl

/-- Unconditional marginal output measure of $\mathbf{y}_j$ at receiver $j$ under independent
uniform inputs across all $K$ users. -/
noncomputable def finiteMarginalOutputMeasure (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    Measure (Fin (Nr j) → ℂ) :=
  ((∏ i : Fin K, (fc.M i : ℝ≥0∞))⁻¹) •
    ∑ m : fc.JointIdx,
      properComplexGaussianMeasure
        (receivedMean ch G j (fun i ↦ fc.xVec i (m i)))
        (noiseCovMatrix (Nr j) σSq)

theorem finiteMarginalOutputMeasure_def (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    finiteMarginalOutputMeasure ch fc G σSq j =
      ((∏ i : Fin K, (fc.M i : ℝ≥0∞))⁻¹) •
        ∑ m : fc.JointIdx,
          properComplexGaussianMeasure
            (receivedMean ch G j (fun i ↦ fc.xVec i (m i)))
            (noiseCovMatrix (Nr j) σSq) := by
  rfl

/-- Uniform prior probability measure on user $j$'s finite product constellation
`fc.CodebookIdx j`. -/
noncomputable def uniformCodebookMeasure (fc : FiniteConstellation K Nt) (j : Fin K) :
    Measure (fc.CodebookIdx j) :=
  ((fc.M j : ℝ≥0∞)⁻¹) • Measure.count

theorem uniformCodebookMeasure_def (fc : FiniteConstellation K Nt) (j : Fin K) :
    uniformCodebookMeasure fc j = ((fc.M j : ℝ≥0∞)⁻¹) • Measure.count := by
  rfl

/-- Joint input-output law of $(\mathbf{x}_j, \mathbf{y}_j)$ on $I_j \times \mathbb{C}^{N_{r_j}}$
under independent uniform constellation inputs and $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$
noise. -/
noncomputable def finiteJointLaw (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    Measure (fc.CodebookIdx j × (Fin (Nr j) → ℂ)) :=
  ((fc.M j : ℝ≥0∞)⁻¹) •
    ∑ mj : fc.CodebookIdx j,
      (Measure.dirac mj).prod (finiteUserOutputMeasure ch fc G σSq j mj)

theorem finiteJointLaw_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    finiteJointLaw ch fc G σSq j =
      ((fc.M j : ℝ≥0∞)⁻¹) •
        ∑ mj : fc.CodebookIdx j,
          (Measure.dirac mj).prod (finiteUserOutputMeasure ch fc G σSq j mj) := by
  rfl

/-- Information-theoretic mutual information $I(\mathbf{x}_j; \mathbf{y}_j)$ in bits/s/Hz, defined
canonically from `InformationTheory.mutualInfo` of the joint input-output measure divided by
$\ln 2$. -/
noncomputable def finiteMutualInfoRate (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) : ℝ :=
  (InformationTheory.mutualInfo (finiteJointLaw ch fc G σSq j)).toReal / Real.log 2

theorem finiteMutualInfoRate_def (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    finiteMutualInfoRate ch fc G σSq j =
      (InformationTheory.mutualInfo (finiteJointLaw ch fc G σSq j)).toReal / Real.log 2 := by
  rfl

end FiniteAlphabetRate

/-! ### Soft MAP Multiuser Detector Likelihood and Extrinsic LLR (Section III-D) -/

section SoftDetector

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Interference-plus-noise whitened observation $\widetilde{\mathbf{y}}_j =
\mathbf{C}_j^{-1/2} \mathbf{y}_j$ under the colored-Gaussian interference model. -/
noncomputable def whitenedSignal (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    (σSq : ℝ) (j : Fin K) (y : Fin (Nr j) → ℂ) : Fin (Nr j) → ℂ :=
  (CFC.sqrt (gaussianInterfCov ch G σSq j))⁻¹ *ᵥ y

theorem whitenedSignal_def (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    (σSq : ℝ) (j : Fin K) (y : Fin (Nr j) → ℂ) :
    whitenedSignal ch G σSq j y =
      (CFC.sqrt (gaussianInterfCov ch G σSq j))⁻¹ *ᵥ y := by
  rfl

/-- Exact non-Gaussian interference conditional likelihood density
$p(\mathbf{y}_j \mid \mathbf{x}_j)$ at receiver $j$:
$\frac{1}{(\pi \sigma^2)^{N_{r_j}} \prod_{t \neq j} M_t}
\sum_{m_{-j}} \exp(-\|\mathbf{y}_j - \mathbf{H}_{jj}\mathbf{G}_j\mathbf{x}_j -
\sum_{t \neq j} \mathbf{H}_{jt}\mathbf{G}_t\mathbf{x}_{t,m_t}\|^2 / \sigma^2)$. -/
noncomputable def finiteLikelihood (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (xj : Fin (Nt j) → ℂ)
    (y : Fin (Nr j) → ℂ) : ℝ :=
  (1 / ((Real.pi * σSq) ^ (Nr j) * ∏ t ∈ Finset.univ.erase j, (fc.M t : ℝ))) *
    ∑ mRest : fc.InterfIdx j,
      Real.exp
        (-complexNormSq
          (y - (ch.H j j * G j) *ᵥ xj -
            ∑ t : {t : Fin K // t ≠ j}, (ch.H j t.1 * G t.1) *ᵥ fc.xVec t.1 (mRest t)) / σSq)

theorem finiteLikelihood_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (xj : Fin (Nt j) → ℂ)
    (y : Fin (Nr j) → ℂ) :
    finiteLikelihood ch fc G σSq j xj y =
      (1 / ((Real.pi * σSq) ^ (Nr j) * ∏ t ∈ Finset.univ.erase j, (fc.M t : ℝ))) *
        ∑ mRest : fc.InterfIdx j,
          Real.exp
            (-complexNormSq
              (y - (ch.H j j * G j) *ᵥ xj -
                ∑ t : {t : Fin K // t ≠ j},
                  (ch.H j t.1 * G t.1) *ᵥ fc.xVec t.1 (mRest t)) / σSq) := by
  rfl

/-- Extrinsic log-likelihood ratio $L_E(s_{j,i})$ of bit $i$ at receiver $j$ for a bipolar bit
mapping $\mathrm{map} : \{\pm 1\}^B \to \mathbb{C}^{N_{t_j}}$ and a priori bit LLR vector
$\mathbf{L}_A$. -/
noncomputable def extrinsicLLR {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) : ℝ :=
  let num := ∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = true),
    finiteLikelihood ch fc G σSq j (bitMap s) y *
      Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
        (if s b then (1 : ℝ) else -1) * LA b)
  let den := ∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = false),
    finiteLikelihood ch fc G σSq j (bitMap s) y *
      Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
        (if s b then (1 : ℝ) else -1) * LA b)
  Real.logb 2 (num / den)

theorem extrinsicLLR_def {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) :
    extrinsicLLR ch fc G σSq j bitMap LA y bitIdx =
      Real.logb 2
        ((∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = true),
            finiteLikelihood ch fc G σSq j (bitMap s) y *
              Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
                (if s b then (1 : ℝ) else -1) * LA b)) /
          (∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = false),
            finiteLikelihood ch fc G σSq j (bitMap s) y *
              Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
                (if s b then (1 : ℝ) else -1) * LA b))) := by
  rfl

/-- The detector likelihood formula in `\label{li_funtion}` equals the exact mixture density of
the conditional received law `finiteUserOutputMeasure` relative to Lebesgue product volume on
$\mathbb{C}^{N_{r_j}}$. -/
theorem finiteLikelihood_eq_outputDensity (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (mj : fc.CodebookIdx j) (y : Fin (Nr j) → ℂ) :
    finiteLikelihood ch fc G σSq j (fc.xVec j mj) y =
      (1 / ∏ t ∈ Finset.univ.erase j, (fc.M t : ℝ)) *
        ∑ mRest : fc.InterfIdx j,
          properComplexGaussianPDFReal
            (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
            (noiseCovMatrix (Nr j) σSq) y := by
  have hC : (noiseCovMatrix (Nr j) σSq).PosDef := posDef_noiseCovMatrix hσ
  have hdet : (noiseCovMatrix (Nr j) σSq).det.re = σSq ^ (Nr j) := by
    rw [noiseCovMatrix, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hinv : (noiseCovMatrix (Nr j) σSq)⁻¹ =
      ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [noiseCovMatrix, smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hσ.ne', Complex.ofReal_one, one_smul]
  rw [finiteLikelihood, mul_pow, mul_comm ((Real.pi ^ Nr j) * (σSq ^ Nr j)), ← div_div,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun mRest _ ↦ ?_
  rw [properComplexGaussianPDFReal_of_posDef _ _ hC, Fintype.card_fin, hdet, hinv]
  have hmean : y - receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)) =
      y - (ch.H j j * G j) *ᵥ fc.xVec j mj -
        ∑ t : {t : Fin K // t ≠ j}, (ch.H j t.1 * G t.1) *ᵥ fc.xVec t.1 (mRest t) := by
    rw [receivedMean, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), fc.joinInterf_self]
    have hsum : (∑ i ∈ Finset.univ.erase j,
        (ch.H j i * G i) *ᵥ fc.xVec i (fc.joinInterf j mj mRest i)) =
        ∑ t : {t : Fin K // t ≠ j}, (ch.H j t.1 * G t.1) *ᵥ fc.xVec t.1 (mRest t) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩) ?_
      intro i hi
      rw [fc.joinInterf_ne j mj mRest (Finset.mem_erase.mp hi).1]
    rw [hsum, sub_sub]
  rw [hmean]
  set v := y - (ch.H j j * G j) *ᵥ fc.xVec j mj -
    ∑ t : {t : Fin K // t ≠ j}, (ch.H j t.1 * G t.1) *ᵥ fc.xVec t.1 (mRest t)
  have hquad : (star v ⬝ᵥ (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ)) *ᵥ v).re =
      complexNormSq v / σSq := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← complexNormSq_eq_re_dotProduct, div_eq_inv_mul]
  rw [hquad, neg_div]
  ring

end SoftDetector

end Papers.arxiv_1307_4815
