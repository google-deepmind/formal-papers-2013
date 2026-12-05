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

public import Papers.arxiv_1307_4815.HighSNR
public import Papers.arxiv_1307_4815.Optimization

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Concrete Witnesses, Intended-Domain Non-Vacuity, and Formal Errata

Canonical BPSK and QPSK constellations, non-diagonal normalized MIMO interference channels,
joint intended-domain non-vacuity witnesses, and a formal Case-1 counterexample refuting
`\label{eqn:nec_cod_1}` (`paperTypoFiniteWSRGrad`) at an actual global WSR maximizer for
`arXiv:1307.4815v1`, proved strictly under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Matrix TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder Topology Matrix.Norms.Elementwise

namespace Papers.arxiv_1307_4815

/-! ### 1. Canonical Concrete Constellations and Joint Non-Vacuity Witnesses -/

section ConstellationsAndNonVacuity

private def splitCodebookEquiv {K : ℕ} {Nt : Fin K → ℕ} (fc : FiniteConstellation K Nt)
    (j : Fin K) (r : Fin (Nt j)) :
    fc.CodebookIdx j ≃ Fin (fc.Q j) × ({s : Fin (Nt j) // s ≠ r} → Fin (fc.Q j)) :=
  ⟨fun m ↦ (m r, fun s ↦ m s.1), fun p s ↦ if h : s = r then p.1 else p.2 ⟨s, h⟩,
   fun _ ↦ funext fun s ↦ by by_cases h : s = r <;> simp [h],
   fun _ ↦ Prod.ext (by simp) (funext fun ⟨_, hs⟩ ↦ by simp [hs])⟩

private lemma sum_cast_eq {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n) (f : Fin n → α) :
    ∑ q : Fin m, f (Fin.cast h q) = ∑ q : Fin n, f q :=
  Fintype.sum_equiv (Fin.castOrderIso h).toEquiv _ _ fun _ ↦ rfl

/-- Sufficient single-letter zero-mean and unit-energy condition for `IsUnitCovSymmetric`. -/
theorem isUnitCovSymmetric_of_sum_zero_of_sum_norm_sq {K : ℕ} {Nt : Fin K → ℕ}
    (fc : FiniteConstellation K Nt) (hNt : ∀ j, 0 < Nt j)
    (h0 : ∀ j, ∑ q : Fin (fc.Q j), fc.sym j q = 0)
    (h1 : ∀ j, ∑ q : Fin (fc.Q j), ‖fc.sym j q‖ ^ 2 = (fc.Q j : ℝ)) :
    fc.IsUnitCovSymmetric := by
  rw [fc.isUnitCovSymmetric_iff]
  refine ⟨fun j ↦ funext fun r ↦ ?_, fun j ↦ Matrix.ext fun r c ↦ ?_⟩
  · simp only [Finset.sum_apply, Pi.zero_apply, fc.xVec_apply]
    rw [Fintype.sum_equiv (splitCodebookEquiv fc j r) _ (fun p ↦ fc.sym j p.1)
      fun _ ↦ by simp [splitCodebookEquiv], Fintype.sum_prod_type, Finset.sum_comm]; simp [h0 j]
  · simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      fc.xVec_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, mul_one]
      have hcard : Fintype.card ({s : Fin (Nt j) // s ≠ r} → Fin (fc.Q j)) =
          fc.Q j ^ (Nt j - 1) := by simp [Fintype.card_subtype_compl]
      have hsq : ∑ q, fc.sym j q * starRingEnd ℂ (fc.sym j q) = (fc.Q j : ℂ) := by
        simpa [Complex.mul_conj', ← Complex.ofReal_pow] using
          (by exact_mod_cast h1 j : ∑ q : Fin (fc.Q j), ((‖fc.sym j q‖ ^ 2 : ℝ) : ℂ) = _)
      rw [Fintype.sum_equiv (splitCodebookEquiv fc j r) _
        (fun p ↦ fc.sym j p.1 * starRingEnd ℂ (fc.sym j p.1))
        fun _ ↦ by simp [splitCodebookEquiv], Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Finset.mul_sum, hsq,
        ← Nat.cast_mul, ← pow_succ, Nat.sub_add_cancel (hNt j), fc.M_def]
    · simp only [hrc, ↓reduceIte, mul_zero]
      rw [Fintype.sum_equiv (splitCodebookEquiv fc j r) _
        (fun p ↦ fc.sym j p.1 * starRingEnd ℂ (fc.sym j (p.2 ⟨c, Ne.symm hrc⟩)))
        fun _ ↦ by simp [splitCodebookEquiv], Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h0 j, zero_mul]

/-- Canonical unit-energy BPSK constellation $S_j = \{-1, 1\}$ ($Q_j = 2$) for $K$ users. -/
def bpskConstellation (K : ℕ) (Nt : Fin K → ℕ) : FiniteConstellation K Nt where
  Q := fun _ ↦ 2; hQ_pos := fun _ ↦ by norm_num
  sym := fun _ ↦ ⟨![(-1 : ℂ), 1], fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> norm_num at h⟩

theorem bpskConstellation_Q (K : ℕ) (Nt : Fin K → ℕ) (j : Fin K) :
    (bpskConstellation K Nt).Q j = 2 := by rfl

@[simp] theorem bpskConstellation_sym (K : ℕ) (Nt : Fin K → ℕ) (j : Fin K)
    (q : Fin ((bpskConstellation K Nt).Q j)) :
    (bpskConstellation K Nt).sym j q =
      ![(-1 : ℂ), 1] (Fin.cast (bpskConstellation_Q K Nt j) q) := by rfl

/-- `bpskConstellation K Nt` satisfies `IsUnitCovSymmetric` whenever `∀ j, 0 < Nt j`. -/
theorem isUnitCovSymmetric_bpskConstellation {K : ℕ} {Nt : Fin K → ℕ} (hNt : ∀ j, 0 < Nt j) :
    (bpskConstellation K Nt).IsUnitCovSymmetric :=
  isUnitCovSymmetric_of_sum_zero_of_sum_norm_sq _ hNt
    (fun _ ↦ by simp [sum_cast_eq, Fin.sum_univ_two]) (fun _ ↦ by
      simp only [bpskConstellation_sym, bpskConstellation_Q]
      rw [sum_cast_eq (bpskConstellation_Q K Nt _) (fun q ↦ ‖![(-1 : ℂ), 1] q‖ ^ 2)]
      simp [Fin.sum_univ_two]; norm_num)

/-- Canonical unit-energy QPSK constellation $S_j = \{1, i, -1, -i\}$ ($Q_j = 4$). -/
def qpskConstellation (K : ℕ) (Nt : Fin K → ℕ) : FiniteConstellation K Nt where
  Q := fun _ ↦ 4; hQ_pos := fun _ ↦ by norm_num
  sym := fun _ ↦ ⟨![1, Complex.I, -1, -Complex.I], fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [Complex.ext_iff] <;> norm_num at h⟩

theorem qpskConstellation_Q (K : ℕ) (Nt : Fin K → ℕ) (j : Fin K) :
    (qpskConstellation K Nt).Q j = 4 := by rfl

@[simp] theorem qpskConstellation_sym (K : ℕ) (Nt : Fin K → ℕ) (j : Fin K)
    (q : Fin ((qpskConstellation K Nt).Q j)) :
    (qpskConstellation K Nt).sym j q =
      ![1, Complex.I, -1, -Complex.I] (Fin.cast (qpskConstellation_Q K Nt j) q) := by rfl

/-- `qpskConstellation K Nt` satisfies `IsUnitCovSymmetric` whenever `∀ j, 0 < Nt j`. -/
theorem isUnitCovSymmetric_qpskConstellation {K : ℕ} {Nt : Fin K → ℕ} (hNt : ∀ j, 0 < Nt j) :
    (qpskConstellation K Nt).IsUnitCovSymmetric :=
  isUnitCovSymmetric_of_sum_zero_of_sum_norm_sq _ hNt
    (fun _ ↦ by simp [sum_cast_eq, Fin.sum_univ_four]) (fun _ ↦ by
      simp only [qpskConstellation_sym, qpskConstellation_Q]
      rw [sum_cast_eq (qpskConstellation_Q K Nt _)
        (fun q ↦ ‖![(1 : ℂ), Complex.I, -1, -Complex.I] q‖ ^ 2)]
      simp [Fin.sum_univ_four]; norm_num)

private noncomputable def witnessH {K : ℕ} (j i : Fin K) : Matrix (Fin 2) (Fin 2) ℂ :=
  if j = i then !![(3 / 5 : ℂ), 4 / 5; -(4 / 5), 3 / 5]
  else !![(3 / 5 : ℂ), 4 / 5 * Complex.I; 4 / 5 * Complex.I, 3 / 5]

private lemma witnessH_unitary {K : ℕ} (j i : Fin K) : (witnessH j i)ᴴ * witnessH j i = 1 := by
  dsimp only [witnessH]; split_ifs <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, -map_div₀] <;> norm_num

/-- Non-diagonal unitary-link $2$-user $2 \times 2$ normalized MIMO interference channel. -/
noncomputable def twoUserWitnessChannel : MIMOICChannel 2 (fun _ ↦ 2) (fun _ ↦ 2) := ⟨witnessH⟩

theorem twoUserWitnessChannel_H (j i : Fin 2) :
    twoUserWitnessChannel.H j i = if j = i then !![(3 / 5 : ℂ), 4 / 5; -(4 / 5), 3 / 5]
      else !![(3 / 5 : ℂ), 4 / 5 * Complex.I; 4 / 5 * Complex.I, 3 / 5] := by rfl

/-- Non-diagonal unitary-link $3$-user $2 \times 2$ normalized MIMO interference channel. -/
noncomputable def threeUserWitnessChannel : MIMOICChannel 3 (fun _ ↦ 2) (fun _ ↦ 2) := ⟨witnessH⟩

theorem threeUserWitnessChannel_H (j i : Fin 3) :
    threeUserWitnessChannel.H j i = if j = i then !![(3 / 5 : ℂ), 4 / 5; -(4 / 5), 3 / 5]
      else !![(3 / 5 : ℂ), 4 / 5 * Complex.I; 4 / 5 * Complex.I, 3 / 5] := by rfl

private theorem nonvacuity_witness_aux {K : ℕ} (hK : 0 < K)
    (ch : MIMOICChannel K (fun _ ↦ 2) (fun _ ↦ 2))
    (hunit : ∀ j i : Fin K, (ch.H j i)ᴴ * ch.H j i = 1)
    (fc : FiniteConstellation K (fun _ ↦ 2)) (hsym : fc.IsUnitCovSymmetric)
    (hM : ∀ j, 1 < fc.M j) (hne : ch.H ⟨0, hK⟩ ⟨1 % K, Nat.mod_lt _ hK⟩ 0 1 ≠ 0) :
    ∃ (σSq : ℝ) (ch' : MIMOICChannel K (fun _ ↦ 2) (fun _ ↦ 2))
      (fc' : FiniteConstellation K (fun _ ↦ 2)) (μ P ε : Fin K → ℝ)
      (G : PrecoderProfile K (fun _ ↦ 2)),
      0 < σSq ∧ (∀ _ : Fin K, 0 < (2 : ℕ)) ∧ (∀ j : Fin K, 0 < P j) ∧
      (∀ j : Fin K, 0 < μ j) ∧ ∑ j : Fin K, μ j = (K : ℝ) ∧ IsChannelNormalized ch' ∧
      fc'.IsUnitCovSymmetric ∧ IsNonCollision ch' fc' ∧ IsPowerFeasible P G ∧
      (∀ j, 0 < ε j ∧ ε j ≤ 1) ∧ IsHighSnrEps ch' fc' P ε ∧
      ch'.H ⟨0, hK⟩ ⟨1 % K, Nat.mod_lt _ hK⟩ 0 1 ≠ 0 := by
  have hnc : IsNonCollision ch fc := (isNonCollision_iff _ _).mpr fun j i m n hmn hz ↦ hmn <|
    (fc.diffVec_eq_zero_iff i).mp <| by
      rw [← Matrix.one_mulVec (fc.diffVec i m n), ← hunit j i, ← Matrix.mulVec_mulVec, hz,
        Matrix.mulVec_zero]
  obtain ⟨ε, _, hε, hEps⟩ := exists_highSnrEps hK ch fc hnc (P := fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun _ ↦ by norm_num) hM
  exact ⟨1, ch, fc, fun _ ↦ 1, fun _ ↦ 1, ε, highSnrPrecoder (fun _ ↦ 1) ε, one_pos,
    fun _ ↦ by norm_num, fun _ ↦ one_pos, fun _ ↦ one_pos, by simp,
    (isChannelNormalized_iff _).mpr fun j i ↦ by
      rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul, hunit j i]; simp, hsym, hnc,
    isPowerFeasible_highSnrPrecoder (fun _ ↦ zero_le_one) (fun j ↦ ⟨(hε j).1.le, (hε j).2⟩)
      fun _ ↦ by norm_num, hε, hEps, hne⟩

/-- Intended-domain joint non-vacuity witness for $2$-user $2 \times 2$ MIMO-IC with BPSK. -/
theorem nonvacuity_twoUser_twoByTwo_bpsk :
    ∃ (σSq : ℝ) (ch : MIMOICChannel 2 (fun _ ↦ 2) (fun _ ↦ 2))
      (fc : FiniteConstellation 2 (fun _ ↦ 2)) (μ P ε : Fin 2 → ℝ)
      (G : PrecoderProfile 2 (fun _ ↦ 2)),
      0 < σSq ∧ (∀ _ : Fin 2, 0 < (2 : ℕ)) ∧ (∀ j : Fin 2, 0 < P j) ∧
      (∀ j : Fin 2, 0 < μ j) ∧ ∑ j : Fin 2, μ j = (2 : ℝ) ∧ IsChannelNormalized ch ∧
      fc.IsUnitCovSymmetric ∧ IsNonCollision ch fc ∧ IsPowerFeasible P G ∧
      (∀ j, 0 < ε j ∧ ε j ≤ 1) ∧ IsHighSnrEps ch fc P ε ∧ ch.H 0 1 0 1 ≠ 0 := by
  simpa using nonvacuity_witness_aux (by norm_num) twoUserWitnessChannel witnessH_unitary
    (bpskConstellation 2 (fun _ ↦ 2)) (isUnitCovSymmetric_bpskConstellation fun _ ↦ by norm_num)
    (fun _ ↦ by rw [FiniteConstellation.M_def, bpskConstellation_Q]; norm_num)
    (by rw [twoUserWitnessChannel_H]; simp [Complex.ext_iff])

/-- Intended-domain joint non-vacuity witness for $3$-user $2 \times 2$ MIMO-IC with QPSK. -/
theorem nonvacuity_threeUser_twoByTwo_qpsk :
    ∃ (σSq : ℝ) (ch : MIMOICChannel 3 (fun _ ↦ 2) (fun _ ↦ 2))
      (fc : FiniteConstellation 3 (fun _ ↦ 2)) (μ P ε : Fin 3 → ℝ)
      (G : PrecoderProfile 3 (fun _ ↦ 2)),
      0 < σSq ∧ (∀ _ : Fin 3, 0 < (2 : ℕ)) ∧ (∀ j : Fin 3, 0 < P j) ∧
      (∀ j : Fin 3, 0 < μ j) ∧ ∑ j : Fin 3, μ j = (3 : ℝ) ∧ IsChannelNormalized ch ∧
      fc.IsUnitCovSymmetric ∧ IsNonCollision ch fc ∧ IsPowerFeasible P G ∧
      (∀ j, 0 < ε j ∧ ε j ≤ 1) ∧ IsHighSnrEps ch fc P ε ∧ ch.H 0 1 0 1 ≠ 0 := by
  simpa using nonvacuity_witness_aux (by norm_num) threeUserWitnessChannel witnessH_unitary
    (qpskConstellation 3 (fun _ ↦ 2)) (isUnitCovSymmetric_qpskConstellation fun _ ↦ by norm_num)
    (fun _ ↦ by rw [FiniteConstellation.M_def, qpskConstellation_Q]; norm_num)
    (by rw [threeUserWitnessChannel_H]; simp [Complex.ext_iff])

end ConstellationsAndNonVacuity

/-! ### 2. Scalar Low-SNR Expansion and Formal Refutation of `\label{eqn:nec_cod_1}` -/

section ErratumCounterexample

private noncomputable def TGen1 {ι : Type*} [Fintype ι] (u x : ι → ℂ) (σSq : ℝ) : ℂ :=
  ((Fintype.card ι : ℝ)⁻¹ : ℂ) * ∑ m : ι, ∫ nVec : Fin 1 → ℂ,
    ((∑ n : ι, Real.exp (-‖u m - u n + nVec 0‖ ^ 2 / σSq) : ℝ) : ℂ)⁻¹ *
      ∑ n : ι, (Real.exp (-‖u m - u n + nVec 0‖ ^ 2 / σSq) : ℂ) *
        ((u m - u n + nVec 0) * star (x m - x n)) ∂noiseMeasure 1 σSq

private theorem TGen1_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (u x : ι → ℂ) (σSq : ℝ) : TGen1 (u ∘ e) (x ∘ e) σSq = TGen1 u x σSq := by
  rw [TGen1, TGen1, Fintype.card_congr e]; congr 1
  refine Fintype.sum_equiv e _ _ fun m ↦ integral_congr_ae (ae_of_all _ fun nVec ↦ ?_)
  have hs {α : Type} [AddCommMonoid α] (f : ι → α) : ∑ n, f (e n) = ∑ n, f n :=
    Fintype.sum_equiv e _ f fun _ ↦ rfl
  simp only [Function.comp_apply, hs (fun n ↦ Real.exp (-‖u (e m) - u n + nVec 0‖ ^ 2 / σSq)),
    hs (fun n ↦ (Real.exp (-‖u (e m) - u n + nVec 0‖ ^ 2 / σSq) : ℂ) *
      ((u (e m) - u n + nVec 0) * star (x (e m) - x n)))]

private noncomputable def tProb1 {ι : Type*} [Fintype ι] (u : ι → ℂ) (t : ℝ) (k n : ι)
    (z : ℂ) : ℝ :=
  Real.exp (2 * t * (star z * (u n - u k)).re - t ^ 2 * ‖u n - u k‖ ^ 2) /
    ∑ m : ι, Real.exp (2 * t * (star z * (u m - u k)).re - t ^ 2 * ‖u m - u k‖ ^ 2)

private lemma continuous_tProb1 {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℂ) (t : ℝ)
    (k n : ι) : Continuous (fun z : Fin 1 → ℂ ↦ (tProb1 u t k n (z 0) : ℂ)) :=
  Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (by fun_prop)).div
    (continuous_finsetSum Finset.univ fun _ _ ↦ Real.continuous_exp.comp (by fun_prop))
    fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')

private lemma norm_tProb1_le_one {ι : Type*} [Fintype ι] (u : ι → ℂ) (t : ℝ) (k n : ι)
    (z : ℂ) : ‖(tProb1 u t k n z : ℂ)‖ ≤ 1 := by
  let e : ι → ℝ := fun m ↦ Real.exp (2 * t * (star z * (u m - u k)).re - t ^ 2 * ‖u m - u k‖ ^ 2)
  have hS : 0 < ∑ m : ι, e m := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨n, Finset.mem_univ _⟩
  rw [Complex.norm_real]; change ‖e n / ∑ m : ι, e m‖ ≤ 1
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hS.le), div_le_one hS]
  exact Finset.single_le_sum (f := e) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ n)

private noncomputable def gpdf (σSq : ℝ) (c : ℂ) (y : Fin 1 → ℂ) : ℂ :=
  (properComplexGaussianPDFReal (fun _ ↦ c) (noiseCovMatrix 1 σSq) y : ℂ)

private theorem gpdf_one {σSq : ℝ} (hσ : 0 < σSq) (c : ℂ) (y : Fin 1 → ℂ) :
    properComplexGaussianPDFReal (fun _ ↦ c) (noiseCovMatrix 1 σSq) y =
      (Real.pi * σSq)⁻¹ * Real.exp (-‖y 0 - c‖ ^ 2 / σSq) := by
  have hinv : (noiseCovMatrix 1 σSq)⁻¹ = ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    Matrix.inv_eq_right_inv <| by rw [noiseCovMatrix_def, smul_mul_smul_comm, one_mul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hσ.ne', Complex.ofReal_one, one_smul]
  rw [properComplexGaussianPDFReal_of_posDef _ _ (posDef_noiseCovMatrix hσ), Fintype.card_fin,
    pow_one, show (noiseCovMatrix 1 σSq).det.re = σSq by simp [noiseCovMatrix_def], hinv,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← complexNormSq_eq_re_dotProduct,
    complexNormSq_def, Fin.sum_univ_one, Pi.sub_apply]; ring_nf

private lemma integrable_gpdf_mul_linear {σSq : ℝ} (hσ : 0 < σSq) (c : ℂ)
    {f : (Fin 1 → ℂ) → ℂ} (hf_c : Continuous f) {C₁ C₂ : ℝ} (hf_le : ∀ y, ‖f y‖ ≤ C₁ * ‖y 0‖ + C₂) :
    Integrable (fun y ↦ gpdf σSq c y * f y) volume := by
  let uV : Fin 1 → ℂ := fun _ ↦ c
  have hnorm : Integrable (fun y : Fin 1 → ℂ ↦
      properComplexGaussianPDFReal uV (noiseCovMatrix 1 σSq) y * ‖y 0‖) volume := by
    have hmem := (memLp_apply_properComplexGaussianMeasure uV (noiseCovMatrix 1 σSq) 0 1
      (by simp)).integrable le_rfl |>.norm
    rw [properComplexGaussianMeasure_eq_withDensity uV (posDef_noiseCovMatrix hσ),
      integrable_withDensity_iff (measurable_properComplexGaussianPDF uV _)
        (ae_of_all _ fun y ↦ (properComplexGaussianPDF_ne_top uV _ y).lt_top)] at hmem
    exact hmem.congr (ae_of_all _ fun y ↦ by simp [uV, toReal_properComplexGaussianPDF, mul_comm])
  refine ((hnorm.const_mul C₁).add ((integrable_properComplexGaussianPDFReal uV
    (noiseCovMatrix 1 σSq)).const_mul C₂)).mono' ((Complex.continuous_ofReal.comp <| by
      rw [funext (gpdf_one hσ c)]; fun_prop).mul hf_c).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, gpdf, Complex.norm_real,
    Real.norm_of_nonneg (properComplexGaussianPDFReal_nonneg _ _ _)]
  exact (mul_le_mul_of_nonneg_left (hf_le y) (properComplexGaussianPDFReal_nonneg _ _ _)).trans_eq
    (by dsimp only [Pi.add_apply, uV]; ring)

private noncomputable def gaussW {ι : Type*} (u : ι → ℂ) (σSq : ℝ) (m : ι) (y : Fin 1 → ℂ) : ℝ :=
  Real.exp (-‖y 0 - u m‖ ^ 2 / σSq)
private noncomputable def gaussP {ι : Type*} [Fintype ι] (u : ι → ℂ) (σSq : ℝ) (n : ι)
    (y : Fin 1 → ℂ) : ℂ := ((gaussW u σSq n y / ∑ m : ι, gaussW u σSq m y : ℝ) : ℂ)
private noncomputable def tgenF {ι : Type*} [Fintype ι] (u x : ι → ℂ) (σSq : ℝ) (m : ι)
    (y : Fin 1 → ℂ) : ℂ :=
  gpdf σSq (u m) y * ∑ n : ι, gaussP u σSq n y * ((y 0 - u n) * star (x m - x n))
private lemma sum_gaussW_pos {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℂ) (σSq : ℝ)
    (y : Fin 1 → ℂ) : 0 < ∑ m : ι, gaussW u σSq m y :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
private lemma continuous_gaussP {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℂ) (σSq : ℝ)
    (n : ι) : Continuous (gaussP u σSq n) := by
  refine Complex.continuous_ofReal.comp ((Real.continuous_exp.comp ?_).div
    (continuous_finsetSum Finset.univ fun _ _ ↦ Real.continuous_exp.comp ?_)
    fun y ↦ (sum_gaussW_pos u σSq y).ne') <;> fun_prop
private lemma norm_gaussP_le_one {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℂ) (σSq : ℝ)
    (n : ι) (y : Fin 1 → ℂ) : ‖gaussP u σSq n y‖ ≤ 1 := by
  have hw (m : ι) : 0 < gaussW u σSq m y := Real.exp_pos _
  rw [gaussP, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hw n).le
    (sum_gaussW_pos u σSq y).le), div_le_one (sum_gaussW_pos u σSq y)]
  exact Finset.single_le_sum (fun m _ ↦ (hw m).le) (Finset.mem_univ n)
private lemma sum_gaussP {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℂ) (σSq : ℝ)
    (y : Fin 1 → ℂ) : ∑ n : ι, gaussP u σSq n y = 1 := by
  simp only [gaussP, ← Complex.ofReal_sum, ← Finset.sum_div]
  rw [div_self (sum_gaussW_pos u σSq y).ne', Complex.ofReal_one]
private lemma integral_noiseMeasure_one_volume {σSq : ℝ} (hσ : 0 < σSq) (f : (Fin 1 → ℂ) → ℂ) :
    (∫ nVec, f nVec ∂noiseMeasure 1 σSq) = ∫ nVec, gpdf σSq 0 nVec * f nVec ∂volume := by
  rw [noiseMeasure_def, properComplexGaussianMeasure_eq_withDensity 0 (posDef_noiseCovMatrix hσ),
    integral_withDensity_eq_integral_toReal_smul (measurable_properComplexGaussianPDF 0 _)
      (ae_of_all _ fun y ↦ (properComplexGaussianPDF_ne_top 0 _ y).lt_top)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only [gpdf]; rw [show (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 from rfl]
    simp [toReal_properComplexGaussianPDF, Complex.real_smul])

private theorem TGen1_shift_and_integrable {ι : Type*} [Fintype ι] [Nonempty ι] (u x : ι → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (m : ι) :
    (∫ nVec : Fin 1 → ℂ, ((∑ n : ι, Real.exp (-‖u m - u n + nVec 0‖ ^ 2 / σSq) : ℝ) : ℂ)⁻¹ *
        ∑ n : ι, (Real.exp (-‖u m - u n + nVec 0‖ ^ 2 / σSq) : ℂ) *
          ((u m - u n + nVec 0) * star (x m - x n)) ∂noiseMeasure 1 σSq) =
      ∫ y, tgenF u x σSq m y ∂volume ∧ Integrable (tgenF u x σSq m) volume := by
  refine ⟨?_, ?_⟩
  · rw [integral_noiseMeasure_one_volume hσ, ← integral_sub_right_eq_self _ (fun _ ↦ u m)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hg : gpdf σSq 0 (y - fun _ ↦ u m) = gpdf σSq (u m) y := by
      simp only [gpdf, gpdf_one hσ, Pi.sub_apply, sub_zero]
    have h0 (n : ι) : u m - u n + (y - (fun _ : Fin 1 ↦ u m)) 0 = y 0 - u n := by simp
    dsimp only; rw [hg]; simp only [tgenF, gaussP, gaussW, h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by push_cast [div_eq_mul_inv]; ring
  · refine integrable_gpdf_mul_linear hσ (u m) (continuous_finsetSum Finset.univ fun n _ ↦
        (continuous_gaussP u σSq n).mul (((continuous_apply 0).sub continuous_const).mul
          continuous_const)) (C₁ := ∑ n : ι, ‖x m - x n‖)
        (C₂ := ∑ n : ι, ‖u n‖ * ‖x m - x n‖) fun y ↦ ?_
    have hle : ‖∑ n : ι, gaussP u σSq n y * ((y 0 - u n) * star (x m - x n))‖ ≤
        ∑ n : ι, (‖y 0‖ + ‖u n‖) * ‖x m - x n‖ :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, norm_mul, norm_star]
        exact (mul_le_of_le_one_left (by positivity) (norm_gaussP_le_one u σSq n y)).trans
          (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
    exact hle.trans_eq <| by
      simp only [add_mul, Finset.sum_add_distrib]; rw [← Finset.mul_sum, mul_comm]

private theorem sum_tgenF_eq {ι : Type*} [Fintype ι] [Nonempty ι] (u x : ι → ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) (y : Fin 1 → ℂ) :
    (∑ m : ι, tgenF u x σSq m y) = (∑ n : ι, gpdf σSq (u n) y * (u n * star (x n))) -
      ∑ k : ι, gpdf σSq (u k) y *
        ((∑ n : ι, gaussP u σSq n y * u n) * (∑ n : ι, gaussP u σSq n y * star (x n))) := by
  let g := fun m ↦ gpdf σSq (u m) y; let p := fun n ↦ gaussP u σSq n y
  have hp1 : ∑ n : ι, p n = 1 := sum_gaussP u σSq y
  have hsym (m n : ι) : g m * p n = g n * p m := by
    simp only [g, gpdf, gpdf_one hσ, p, gaussP, gaussW]; push_cast; ring
  have hleft (f : ι → ℂ) : (∑ m : ι, ∑ n : ι, g m * p n * f m) = ∑ m : ι, g m * f m :=
    Finset.sum_congr rfl fun m _ ↦ by
      simp_rw [mul_right_comm (g m) (p _) (f m), ← Finset.mul_sum, hp1, mul_one]
  have hright (f : ι → ℂ) : (∑ m : ι, ∑ n : ι, g m * p n * f n) = ∑ n : ι, g n * f n := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [hsym _ n, mul_right_comm (g n) (p _) (f n), ← Finset.mul_sum, hp1, mul_one]
  have h2 : (∑ m : ι, ∑ n : ι, g m * p n * (u n * star (x m))) =
      ∑ k : ι, g k * ((∑ n : ι, p n * u n) * (∑ m : ι, p m * star (x m))) := by
    have hgk (m : ι) : g m = ∑ k : ι, g k * p m := by
      simp_rw [hsym _ m, ← Finset.mul_sum, hp1, mul_one]
    have hs1 : (∑ m : ι, ∑ n : ι, g m * p n * (u n * star (x m))) =
        ∑ m : ι, (∑ k : ι, g k * p m) * ((∑ n : ι, p n * u n) * star (x m)) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [← hgk m, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit : (∑ m : ι, tgenF u x σSq m y) = (∑ m : ι, ∑ n : ι, g m * p n * (y 0 * star (x m))) -
      (∑ m : ι, ∑ n : ι, g m * p n * (y 0 * star (x n))) - (∑ m : ι, ∑ n : ι, g m * p n *
        (u n * star (x m))) + (∑ m : ι, ∑ n : ι, g m * p n * (u n * star (x n))) := by
    simp only [tgenF, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [g, p, star_sub]; ring
  rw [hsplit, hleft, hright, sub_self, zero_sub, hright, h2, neg_add_eq_sub]

private theorem TGen1_piece2_eq_and_int {ι : Type*} [Fintype ι] [Nonempty ι] (u x : ι → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (k : ι) :
    (∫ y : Fin 1 → ℂ, gpdf σSq (u k) y *
        ((∑ n : ι, gaussP u σSq n y * u n) * (∑ n : ι, gaussP u σSq n y * star (x n))) ∂volume) =
      (∫ z : Fin 1 → ℂ, (∑ n : ι, (tProb1 u (Real.sqrt σSq)⁻¹ k n (z 0) : ℂ) * u n) *
          (∑ n : ι, (tProb1 u (Real.sqrt σSq)⁻¹ k n (z 0) : ℂ) * star (x n)) ∂noiseMeasure 1 1) ∧
      Integrable (fun y : Fin 1 → ℂ ↦ gpdf σSq (u k) y *
        ((∑ n : ι, gaussP u σSq n y * u n) * (∑ n : ι, gaussP u σSq n y * star (x n)))) volume := by
  let uV : Fin 1 → ℂ := fun _ ↦ u k
  have hgp_c (f : ι → ℂ) : Continuous (fun y : Fin 1 → ℂ ↦ ∑ n : ι, gaussP u σSq n y * f n) :=
    continuous_finsetSum Finset.univ fun n _ ↦ (continuous_gaussP u σSq n).mul continuous_const
  refine ⟨?_, ?_⟩
  · rw [← integral_add_right_eq_self _ uV]
    simp_rw [show ∀ y : Fin 1 → ℂ, gpdf σSq (u k) (y + uV) = gpdf σSq 0 y from fun y ↦ by
      simp only [gpdf, gpdf_one hσ]; simp [uV]]
    have hcm : Continuous (fun nVec : Fin 1 → ℂ ↦ (∑ n : ι, gaussP u σSq n (nVec + uV) * u n) *
        (∑ n : ι, gaussP u σSq n (nVec + uV) * star (x n))) :=
      ((hgp_c u).mul (hgp_c _)).comp (by fun_prop)
    rw [← integral_noiseMeasure_one_volume hσ, noiseMeasure_eq_map_sqrt hσ.le,
      integral_map (by fun_prop) hcm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hns (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (star a * b).re + ‖b‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hratio (m : ι) : gaussW u σSq m (((Real.sqrt σSq : ℝ) : ℂ) • z + uV) /
        gaussW u σSq k (((Real.sqrt σSq : ℝ) : ℂ) • z + uV) = Real.exp (2 * (Real.sqrt σSq)⁻¹ *
          (star (z 0) * (u m - u k)).re - ((Real.sqrt σSq)⁻¹) ^ 2 * ‖u m - u k‖ ^ 2) := by
      dsimp only [gaussW]; rw [← Real.exp_sub]; congr 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uV, add_sub_cancel_right]
      rw [show (Real.sqrt σSq : ℂ) * z 0 + u k - u m = (Real.sqrt σSq : ℂ) * z 0 - (u m - u k) by
        ring, hns, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg σSq), mul_pow,
        Real.sq_sqrt hσ.le, star_mul, Complex.star_def, Complex.conj_ofReal, mul_assoc,
        mul_left_comm (starRingEnd ℂ (z 0)), Complex.re_ofReal_mul]
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hσ).ne']; rw [Real.sq_sqrt hσ.le]; ring
    simp_rw [show ∀ n : ι, gaussP u σSq n (((Real.sqrt σSq : ℝ) : ℂ) • z + uV) =
        (tProb1 u (Real.sqrt σSq)⁻¹ k n (z 0) : ℂ) from fun n ↦ by
      rw [gaussP, tProb1, ← div_div_div_cancel_right₀ (Real.exp_pos _).ne', Finset.sum_div]
      exact congrArg (fun r : ℝ ↦ (r : ℂ)) (congrArg₂ (· / ·) (hratio n)
        (Finset.sum_congr rfl fun m _ ↦ hratio m))]
  · have hbd (y : Fin 1 → ℂ) (f : ι → ℂ) : ‖∑ n : ι, gaussP u σSq n y * f n‖ ≤ ∑ n : ι, ‖f n‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_gaussP_le_one u σSq n y))
    refine integrable_gpdf_mul_linear hσ (u k) ((hgp_c u).mul (hgp_c _)) (C₁ := 0)
      (C₂ := (∑ n : ι, ‖u n‖) * (∑ n : ι, ‖x n‖)) fun y ↦ ?_
    rw [zero_mul, zero_add, norm_mul]; exact mul_le_mul (hbd y u)
      (by simpa using hbd y (fun n ↦ star (x n))) (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

private theorem TGen1_eq {ι : Type*} [Fintype ι] [Nonempty ι] (u x : ι → ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) :
    TGen1 u x σSq = ((Fintype.card ι : ℝ)⁻¹ : ℂ) * ∑ n : ι, u n * star (x n) -
      ((Fintype.card ι : ℝ)⁻¹ : ℂ) * ∑ k : ι,
        ∫ z : Fin 1 → ℂ, (∑ n : ι, (tProb1 u (Real.sqrt σSq)⁻¹ k n (z 0) : ℂ) * u n) *
          (∑ n : ι, (tProb1 u (Real.sqrt σSq)⁻¹ k n (z 0) : ℂ) * star (x n))
          ∂noiseMeasure 1 1 := by
  have hsh := fun m ↦ TGen1_shift_and_integrable u x hσ m
  have hp2 := fun k ↦ TGen1_piece2_eq_and_int u x hσ k
  have hp1 (n : ι) :
      Integrable (fun y : Fin 1 → ℂ ↦ gpdf σSq (u n) y * (u n * star (x n))) volume :=
    (integrable_properComplexGaussianPDFReal _ _).ofReal.mul_const _
  have hpiece1 : (∫ y : Fin 1 → ℂ, ∑ n : ι, gpdf σSq (u n) y * (u n * star (x n)) ∂volume) =
      ∑ n : ι, u n * star (x n) := by
    rw [integral_finsetSum Finset.univ fun n _ ↦ hp1 n]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [integral_mul_const, gpdf, integral_complex_ofReal,
      integral_properComplexGaussianPDFReal_eq_one _ (posDef_noiseCovMatrix hσ),
      Complex.ofReal_one, one_mul]
  have hdiff_int : (∫ y, ∑ m : ι, tgenF u x σSq m y ∂volume) =
      (∫ y, ∑ n : ι, gpdf σSq (u n) y * (u n * star (x n)) ∂volume) -
        ∫ y, ∑ k : ι, gpdf σSq (u k) y * ((∑ n : ι, gaussP u σSq n y * u n) *
          (∑ n : ι, gaussP u σSq n y * star (x n))) ∂volume := by
    rw [← integral_sub (integrable_finsetSum Finset.univ fun n _ ↦ hp1 n)
      (integrable_finsetSum Finset.univ fun k _ ↦ (hp2 k).2)]
    exact integral_congr_ae (ae_of_all _ (sum_tgenF_eq u x hσ))
  rw [TGen1]; simp_rw [fun m ↦ (hsh m).1, ← integral_finsetSum Finset.univ fun m _ ↦ (hsh m).2]
  rw [hdiff_int, hpiece1, integral_finsetSum Finset.univ fun k _ ↦ (hp2 k).2]
  simp_rw [fun k ↦ (hp2 k).1, mul_sub]

private lemma abs_exp_sub_one_le_global (a : ℝ) :
    |Real.exp a - 1| ≤ 2 * |a| * (1 + Real.exp a) := by
  by_cases ha : |a| ≤ 1
  · exact (Real.abs_exp_sub_one_le ha).trans (le_mul_of_one_le_right (by positivity)
      (by linarith [Real.exp_pos a]))
  · have := abs_sub (Real.exp a) 1; rw [abs_of_pos (Real.exp_pos a), abs_one] at this
    nlinarith [Real.exp_pos a, (not_le.mp ha).le]

private lemma abs_exp_sub_one_sub_id_le_global (a : ℝ) :
    |Real.exp a - 1 - a| ≤ 2 * a ^ 2 * (1 + Real.exp a) := by
  by_cases ha : |a| ≤ 1
  · exact (Real.abs_exp_sub_one_sub_id_le ha).trans (by nlinarith [sq_nonneg a, Real.exp_pos a])
  · have ha2 : |a| ≤ a ^ 2 := by rw [← sq_abs]; exact le_self_pow₀ (not_le.mp ha).le (by norm_num)
    have h1 := abs_sub (Real.exp a - 1) a; have h2 := abs_sub (Real.exp a) 1
    rw [abs_of_pos (Real.exp_pos a), abs_one] at h2; nlinarith [Real.exp_pos a, sq_nonneg a]

private theorem tProb1_weighted_sum_bounds {ι : Type*} [Fintype ι] (u y : ι → ℂ) {t : ℝ}
    (ht_pos : 0 < t) (ht_le1 : t ≤ 1) (hu_le : ∀ m, ‖u m‖ ≤ 2) (hy0 : ∑ n : ι, y n = 0)
    {C : ℝ} (_hC : 0 ≤ C) (hy_le : ∀ n, ‖y n‖ ≤ C) (k : ι) (z : ℂ) :
    let M : ℝ := Fintype.card ι
    let β : ι → ℂ := fun n ↦ ((2 * t * (star z * u n).re : ℝ) : ℂ)
    ‖∑ n : ι, (tProb1 u t k n z : ℂ) * y n‖ ≤ C * M * (64 * t * (1 + ‖z‖)) ∧
      ‖(∑ n : ι, (tProb1 u t k n z : ℂ) * y n) - ((M⁻¹ : ℝ) : ℂ) * ∑ n : ι, β n * y n‖ ≤
        C * M * (9 * 16 ^ 2 * t ^ 2 * (1 + ‖z‖) ^ 2) := by
  intro M β; let A : ℝ := 16 * t * (1 + ‖z‖); let B : ℝ := 16 * t ^ 2
  let b : ι → ℝ := fun m ↦ 2 * t * (star z * (u m - u k)).re
  let a : ι → ℝ := fun m ↦ b m - t ^ 2 * ‖u m - u k‖ ^ 2
  let w : ι → ℝ := fun m ↦ Real.exp (a m); let S : ℝ := ∑ m : ι, w m
  have hw_pos (m : ι) : 0 < w m := Real.exp_pos _
  have hS_ge : 1 ≤ S := (by simp [w, a, b] : w k = 1) ▸
    Finset.single_le_sum (fun m _ ↦ (hw_pos m).le) (Finset.mem_univ k)
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k⟩)
  have hnsq (m : ι) : ‖u m - u k‖ ^ 2 ≤ 16 := by
    nlinarith [norm_sub_le (u m) (u k), hu_le m, hu_le k, norm_nonneg (u m - u k)]
  have hb_le (m : ι) : |b m| ≤ 8 * t * ‖z‖ := by
    have hd : |(star z * (u m - u k)).re| ≤ 4 * ‖z‖ := (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, norm_star]; nlinarith [norm_sub_le (u m) (u k), hu_le m, hu_le k, norm_nonneg z]
    dsimp only [b]; rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht_pos]; nlinarith
  have ha_le (m : ι) : |a m| ≤ A := (abs_sub _ _).trans <| by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg _))]
    nlinarith [hb_le m, ht_le1, ht_pos, hnsq m, norm_nonneg z]
  have hfrac (m : ι) : (1 + w m) / S ≤ 2 := (div_le_iff₀ hS_pos).mpr <| by
    linarith [Finset.single_le_sum (f := w) (fun i _ ↦ (hw_pos i).le) (Finset.mem_univ m), hS_ge]
  have hw_sub (m : ι) : |w m - 1| / S ≤ 4 * A :=
    (div_le_div_of_nonneg_right (abs_exp_sub_one_le_global (a m)) hS_pos.le).trans <| by
      rw [show 2 * |a m| * (1 + w m) / S = 2 * |a m| * ((1 + w m) / S) by ring]
      nlinarith [hfrac m, ha_le m, abs_nonneg (a m), (by positivity : 0 ≤ (1 + w m) / S)]
  have hL : (∑ n : ι, (tProb1 u t k n z : ℂ) * y n) = ∑ n : ι, (((w n - 1) / S : ℝ) : ℂ) * y n := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [show ∀ n, (tProb1 u t k n z : ℂ) * y n - (((w n - 1) / S : ℝ) : ℂ) * y n =
        ((S⁻¹ : ℝ) : ℂ) * y n from fun n ↦ by
      rw [← sub_mul, ← Complex.ofReal_sub]; congr 2; change w n / S - (w n - 1) / S = S⁻¹
      field_simp [hS_pos.ne']; ring, ← Finset.mul_sum, hy0, mul_zero]
  have hR : ((M⁻¹ : ℝ) : ℂ) * ∑ n : ι, β n * y n = ∑ n : ι, ((b n / M : ℝ) : ℂ) * y n := by
    rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [show ∀ n, ((M⁻¹ : ℝ) : ℂ) * (β n * y n) - ((b n / M : ℝ) : ℂ) * y n =
        ((M⁻¹ * (2 * t * (star z * u k).re) : ℝ) : ℂ) * y n from fun n ↦ by
      dsimp only [β, b]; rw [← mul_assoc, ← Complex.ofReal_mul, ← sub_mul, ← Complex.ofReal_sub]
      congr 2; rw [mul_sub, Complex.sub_re]; ring, ← Finset.mul_sum, hy0, mul_zero]
  have hsum_bd {f : ι → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hf : ∀ n, |f n| ≤ R) :
      ‖∑ n : ι, (f n : ℂ) * y n‖ ≤ C * M * R :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
      simpa [norm_mul] using mul_le_mul (hf n) (hy_le n) (norm_nonneg _) hR0)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [M]; ring)
  refine ⟨?_, ?_⟩
  · rw [hL]; exact (hsum_bd (R := 4 * A) (by positivity) fun n ↦ by
      rw [abs_div, abs_of_pos hS_pos]; exact hw_sub n).trans_eq (by dsimp only [A]; ring)
  · have hMS : |M - S| / (M * S) ≤ 4 * A := by
      have hs : |M - S| ≤ ∑ m : ι, |w m - 1| := by
        rw [show M - S = -∑ m : ι, (w m - 1) by simp [S, M, Finset.sum_sub_distrib], abs_neg]
        exact Finset.abs_sum_le_sum_abs _ _
      refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
      rw [mul_comm M S, ← div_div, div_le_iff₀ hM_pos, Finset.sum_div]
      exact (Finset.sum_le_sum fun m _ ↦ hw_sub m).trans_eq (by simp [M, mul_comm])
    rw [hL, hR, ← Finset.sum_sub_distrib]; simp_rw [← sub_mul, ← Complex.ofReal_sub]
    refine hsum_bd (by positivity) fun n ↦ ?_
    have hr1 : |(w n - 1 - a n) / S| ≤ 4 * A ^ 2 := by
      rw [abs_div, abs_of_pos hS_pos]
      refine (div_le_div_of_nonneg_right
        (abs_exp_sub_one_sub_id_le_global (a n)) hS_pos.le).trans ?_
      rw [show 2 * a n ^ 2 * (1 + w n) / S = 2 * a n ^ 2 * ((1 + w n) / S) by ring]
      have hasq : a n ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; gcongr; exact ha_le n
      nlinarith [hfrac n, sq_nonneg (a n), hasq, (by positivity : 0 ≤ (1 + w n) / S)]
    have hr2 : |(a n - b n) / S| ≤ B := by
      rw [show a n - b n = -(t ^ 2 * ‖u n - u k‖ ^ 2) by dsimp only [a]; ring, abs_div, abs_neg,
        abs_of_nonneg (by positivity), abs_of_pos hS_pos, div_le_iff₀ hS_pos]
      exact ((mul_le_mul_of_nonneg_left (hnsq n) (sq_nonneg t)).trans
        (le_mul_of_one_le_right (by positivity) hS_ge)).trans_eq (by dsimp only [B]; ring)
    have hr3 : |b n * ((M - S) / (M * S))| ≤ 4 * A ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hM_pos hS_pos)]
      exact (mul_le_mul (by have := hb_le n; dsimp only [A]; nlinarith [ht_pos, norm_nonneg z] :
        |b n| ≤ A) hMS (by positivity) (by positivity)).trans_eq (by ring)
    rw [show (w n - 1) / S - b n / M = (w n - 1 - a n) / S + (a n - b n) / S +
      b n * ((M - S) / (M * S)) by field_simp [hS_pos.ne', hM_pos.ne']; ring]
    have htri :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hr1 hr2)) hr3)
    have h8A : 8 * A ^ 2 + B ≤ 9 * 16 ^ 2 * t ^ 2 * (1 + ‖z‖) ^ 2 := by
      dsimp only [A, B]; nlinarith [sq_nonneg t, norm_nonneg z,
        (by nlinarith [norm_nonneg z] : 1 ≤ (1 + ‖z‖) ^ 2)]
    linarith

private lemma integrable_one_add_norm_pow_one (k : ℕ) (hk : 0 < k) :
    Integrable (fun z : Fin 1 → ℂ ↦ (1 + ‖z 0‖) ^ k) (noiseMeasure 1 1) := by
  have hk_int : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ k) (noiseMeasure 1 1) := by
    rw [noiseMeasure_def]
    exact (memLp_apply_properComplexGaussianMeasure 0 (noiseCovMatrix 1 1) 0 (k : ℝ≥0∞)
      (by simp)).integrable_norm_pow hk.ne'
  refine (((integrable_const (1 : ℝ)).add hk_int).const_mul ((2 : ℝ) ^ (k - 1))).mono'
    ((continuous_const.add (continuous_apply 0).norm).pow k).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (by positivity) k)]
  simpa [one_pow] using add_pow_le (a := (1 : ℝ)) (b := ‖z 0‖) zero_le_one (norm_nonneg _) k

private lemma integral_re_mul_re_noiseMeasure_one (a b : ℂ) :
    ∫ z : Fin 1 → ℂ, ((star (z 0) * a).re : ℂ) * ((star (z 0) * b).re : ℂ) ∂noiseMeasure 1 1 =
      (1 / 4 : ℂ) * (star a * b + a * star b) := by
  have hC1 : (noiseCovMatrix 1 1).PosSemidef := (posDef_noiseCovMatrix zero_lt_one).posSemidef
  have hint_zz : Integrable (fun z : Fin 1 → ℂ ↦ z 0 * z 0) (noiseMeasure 1 1) := by
    rw [noiseMeasure_def]; simpa using integrable_mul_sub_properComplexGaussianMeasure 0 _ 0 0
  have hint_zst : Integrable (fun z : Fin 1 → ℂ ↦ z 0 * star (z 0)) (noiseMeasure 1 1) := by
    rw [noiseMeasure_def]; simpa using integrable_mul_conj_sub_properComplexGaussianMeasure 0 _ 0 0
  have hint_stst : Integrable (fun z : Fin 1 → ℂ ↦ star (z 0) * star (z 0)) (noiseMeasure 1 1) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_zz).congr
      (ae_of_all _ fun _ ↦ by simp [RCLike.star_def, map_mul])
  have hzz : ∫ z : Fin 1 → ℂ, z 0 * z 0 ∂noiseMeasure 1 1 = 0 := by
    rw [noiseMeasure_def]; simpa using integral_mul_sub_properComplexGaussianMeasure 0 hC1 0 0
  have hstst : ∫ z : Fin 1 → ℂ, star (z 0) * star (z 0) ∂noiseMeasure 1 1 = 0 := by
    rw [show (fun z : Fin 1 → ℂ ↦ star (z 0) * star (z 0)) = fun z ↦ starRingEnd ℂ (z 0 * z 0) from
      funext fun _ ↦ by simp [RCLike.star_def, map_mul], integral_conj, hzz, map_zero]
  have hzst : ∫ z : Fin 1 → ℂ, z 0 * star (z 0) ∂noiseMeasure 1 1 = 1 := by
    rw [noiseMeasure_def]
    simpa [noiseCovMatrix_def] using integral_mul_conj_sub_properComplexGaussianMeasure 0 hC1 0 0
  rw [show (fun z : Fin 1 → ℂ ↦ ((star (z 0) * a).re : ℂ) * ((star (z 0) * b).re : ℂ)) =
      fun z ↦ (1 / 4 : ℂ) * ((star (z 0) * star (z 0) * (a * b) + z 0 * z 0 * (star a * star b)) +
        z 0 * star (z 0) * (star a * b + a * star b)) from funext fun z ↦ by
      have hre (w : ℂ) : (w.re : ℂ) = (1 / 2 : ℂ) * (w + star w) := by
        rw [RCLike.star_def, Complex.add_conj]; push_cast; ring
      rw [hre (star (z 0) * a), hre (star (z 0) * b)]; simp only [star_mul, star_star]; ring,
    integral_const_mul, integral_add (f := fun z : Fin 1 → ℂ ↦ star (z 0) * star (z 0) * (a * b) +
      z 0 * z 0 * (star a * star b)) (g := fun z : Fin 1 → ℂ ↦ z 0 * star (z 0) * (star a * b +
        a * star b)) ((hint_stst.mul_const _).add (hint_zz.mul_const _)) (hint_zst.mul_const _),
    integral_add (f := fun z : Fin 1 → ℂ ↦ star (z 0) * star (z 0) * (a * b))
      (g := fun z : Fin 1 → ℂ ↦ z 0 * z 0 * (star a * star b)) (hint_stst.mul_const _)
      (hint_zz.mul_const _), integral_mul_const, integral_mul_const, integral_mul_const, hstst,
    hzz, hzst]; ring

private theorem TGen1_expansion {ι : Type*} [Fintype ι] [Nonempty ι] (u x : ι → ℂ)
    (hu0 : ∑ n : ι, u n = 0) (hx0 : ∑ n : ι, x n = 0) (hu2 : ∑ n : ι, u n ^ 2 = 0)
    (hu_le : ∀ n, ‖u n‖ ≤ 2) (hx_le : ∀ n, ‖x n‖ ≤ 1) {σSq : ℝ} (hσ1 : 1 ≤ σSq) :
    let M : ℝ := Fintype.card ι
    let Cerr : ℝ := 3456 * M ^ 2 * 16 ^ 2 * ∫ z : Fin 1 → ℂ, (1 + ‖z 0‖) ^ 3 ∂noiseMeasure 1 1
    ‖(TGen1 u x σSq - ((M⁻¹ : ℝ) : ℂ) * ∑ n : ι, u n * star (x n)) +
        ((M⁻¹ ^ 2 * σSq⁻¹ : ℝ) : ℂ) *
          ((∑ n : ι, ((‖u n‖ ^ 2 : ℝ) : ℂ)) * (∑ n : ι, u n * star (x n)))‖ ≤
      Cerr * (Real.sqrt σSq)⁻¹ ^ 3 := by
  intro M Cerr
  have hσ := zero_lt_one.trans_le hσ1; have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ge : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr Fintype.card_pos
  let t : ℝ := (Real.sqrt σSq)⁻¹; have ht_pos : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hσ)
  have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hσ1)
  have ht_sq : t ^ 2 = σSq⁻¹ := by dsimp only [t]; rw [inv_pow, Real.sq_sqrt hσ.le]
  have hx0s : ∑ n : ι, star (x n) = 0 := by rw [← star_sum, hx0, star_zero]
  let β : ι → (Fin 1 → ℂ) → ℂ := fun n z ↦ ((2 * t * (star (z 0) * u n).re : ℝ) : ℂ)
  let A1 : (Fin 1 → ℂ) → ℂ := fun z ↦ ((M⁻¹ : ℝ) : ℂ) * ∑ n : ι, β n z * u n
  let B1 : (Fin 1 → ℂ) → ℂ := fun z ↦ ((M⁻¹ : ℝ) : ℂ) * ∑ n : ι, β n z * star (x n)
  have hβ_cont (m : ι) : Continuous (β m) := Complex.continuous_ofReal.comp <| continuous_const.mul
    (Complex.continuous_re.comp ((continuous_apply 0).star.mul continuous_const))
  have hβ_bound (m : ι) (z : Fin 1 → ℂ) : ‖β m z‖ ≤ 4 * (1 + ‖z 0‖) * t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos ht_pos]
    have h1 : |(star (z 0) * u m).re| ≤ 2 * ‖z 0‖ := (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, norm_star]; nlinarith [hu_le m, norm_nonneg (z 0)]
    nlinarith [norm_nonneg (z 0), ht_pos]
  have hint_z (n n' : ι) : Integrable (fun z : Fin 1 → ℂ ↦
      (u n * star (x n')) * (β n z * β n' z)) (noiseMeasure 1 1) := by
    refine ((integrable_one_add_norm_pow_one 2 (by norm_num)).const_mul 32).mono'
      (continuous_const.mul ((hβ_cont n).mul (hβ_cont n'))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hβ1 (m : ι) : ‖β m z‖ ≤ 4 * (1 + ‖z 0‖) :=
      (hβ_bound m z).trans (by nlinarith [ht_le1, norm_nonneg (z 0)])
    rw [norm_mul, norm_mul, norm_mul, norm_star]
    exact (mul_le_mul (mul_le_mul (hu_le n) (hx_le n') (norm_nonneg _) (by norm_num))
      (mul_le_mul (hβ1 n) (hβ1 n') (norm_nonneg _) (by positivity))
      (by positivity) (by norm_num)).trans_eq (by ring)
  have hAB_eq : (fun z : Fin 1 → ℂ ↦ A1 z * B1 z) = fun z ↦
      ((M⁻¹ ^ 2 : ℝ) : ℂ) * ∑ n : ι, ∑ n' : ι, (u n * star (x n')) * (β n z * β n' z) := by
    ext z; dsimp only [A1, B1]; simp only [Finset.sum_mul, Finset.mul_sum, Complex.ofReal_pow]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hAB1_int : Integrable (fun z ↦ A1 z * B1 z) (noiseMeasure 1 1) := by
    rw [hAB_eq]; exact (integrable_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun n' _ ↦ hint_z n n').const_mul _
  have hA1B1_int : (∫ z : Fin 1 → ℂ, A1 z * B1 z ∂noiseMeasure 1 1) = ((M⁻¹ ^ 2 * σSq⁻¹ : ℝ) : ℂ) *
      ((∑ n : ι, ((‖u n‖ ^ 2 : ℝ) : ℂ)) * (∑ n : ι, u n * star (x n))) := by
    rw [hAB_eq, integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun n' _ ↦ hint_z n n']
    simp_rw [integral_finsetSum Finset.univ fun n' _ ↦ hint_z _ n', integral_const_mul,
      show ∀ n n' : ι, (∫ z : Fin 1 → ℂ, β n z * β n' z ∂noiseMeasure 1 1) =
          ((t ^ 2 : ℝ) : ℂ) * (star (u n) * u n' + u n * star (u n')) from fun n n' ↦ by
        rw [show (fun z : Fin 1 → ℂ ↦ β n z * β n' z) = fun z ↦ ((4 * t ^ 2 : ℝ) : ℂ) *
            (((star (z 0) * u n).re : ℂ) * ((star (z 0) * u n').re : ℂ)) from
          funext fun z ↦ by dsimp only [β]; push_cast; ring, integral_const_mul,
          integral_re_mul_re_noiseMeasure_one]; push_cast; ring, ← ht_sq]
    have hfact : (∑ n : ι, ∑ n' : ι, (u n * star (x n')) * (((t ^ 2 : ℝ) : ℂ) *
        (star (u n) * u n' + u n * star (u n')))) = ((t ^ 2 : ℝ) : ℂ) * ((∑ n : ι,
        ((‖u n‖ ^ 2 : ℝ) : ℂ)) * (∑ n : ι, u n * star (x n)) + (∑ n : ι, u n ^ 2) *
        (∑ n : ι, star (u n) * star (x n))) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]; congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← (by rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow] :
          u n * star (u n) = ((‖u n‖ ^ 2 : ℝ) : ℂ))]; ring
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfact, hu2, zero_mul, add_zero]; push_cast; ring
  have hk_bound (k : ι) : ‖∫ z : Fin 1 → ℂ, (∑ n : ι, (tProb1 u t k n (z 0) : ℂ) * u n) *
        (∑ n : ι, (tProb1 u t k n (z 0) : ℂ) * star (x n)) ∂noiseMeasure 1 1 -
        ∫ z : Fin 1 → ℂ, A1 z * B1 z ∂noiseMeasure 1 1‖ ≤ Cerr * t ^ 3 := by
    let Ak : (Fin 1 → ℂ) → ℂ := fun z ↦ ∑ n : ι, (tProb1 u t k n (z 0) : ℂ) * u n
    let Bk : (Fin 1 → ℂ) → ℂ := fun z ↦ ∑ n : ι, (tProb1 u t k n (z 0) : ℂ) * star (x n)
    have hAk_int : Integrable (fun z ↦ Ak z * Bk z) (noiseMeasure 1 1) := by
      refine (integrable_const ((∑ _n : ι, (2 : ℝ)) * (∑ _n : ι, (1 : ℝ)))).mono'
        ((continuous_finsetSum Finset.univ fun n _ ↦ (continuous_tProb1 u t k n).mul
          continuous_const).mul (continuous_finsetSum Finset.univ fun n _ ↦
          (continuous_tProb1 u t k n).mul continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [norm_mul]; exact mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
          (norm_tProb1_le_one u t k n (z 0))).trans (hu_le n)))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
          rw [norm_mul, norm_star]; exact (mul_le_of_le_one_left (norm_nonneg _)
            (norm_tProb1_le_one u t k n (z 0))).trans (hx_le n))) (norm_nonneg _) (by positivity)
    have hpt (z : Fin 1 → ℂ) : ‖Ak z * Bk z - A1 z * B1 z‖ ≤
        3456 * M ^ 2 * 16 ^ 2 * t ^ 3 * (1 + ‖z 0‖) ^ 3 := by
      obtain ⟨hAk_norm, hAk_diff⟩ :=
        tProb1_weighted_sum_bounds u u ht_pos ht_le1 hu_le hu0 (by norm_num) hu_le k (z 0)
      obtain ⟨_, hBk_diff⟩ := tProb1_weighted_sum_bounds u (fun n ↦ star (x n)) ht_pos ht_le1
        hu_le hx0s zero_le_one (fun n ↦ by simpa using hx_le n) k (z 0)
      have hB1_norm : ‖B1 z‖ ≤ 2 * M * (64 * t * (1 + ‖z 0‖)) := by
        have hb1 : ‖B1 z‖ ≤ 4 * (1 + ‖z 0‖) * t := by
          have hs : ‖∑ n : ι, β n z * star (x n)‖ ≤ ∑ _n : ι, (4 * (1 + ‖z 0‖) * t) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ ↦ by
              rw [norm_mul, norm_star]; exact (mul_le_mul (hβ_bound n z) (hx_le n)
                (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
          rw [show B1 z = ((M⁻¹ : ℝ) : ℂ) * ∑ n : ι, β n z * star (x n) from rfl, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
          refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hM_pos.le)).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; change M⁻¹ * (M * _) = _
          rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
        nlinarith [hM_ge, (by positivity : 0 ≤ t * (1 + ‖z 0‖))]
      rw [show Ak z * Bk z - A1 z * B1 z = (Ak z - A1 z) * B1 z + Ak z * (Bk z - B1 z) by ring]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hAk_diff
        hB1_norm (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans (mul_le_mul hAk_norm
        hBk_diff (norm_nonneg _) (by positivity))))).trans_eq (by ring)
    rw [← integral_sub hAk_int hAB1_int]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) ((integrable_one_add_norm_pow_one 3
        (by norm_num)).const_mul _) (ae_of_all _ hpt)).trans_eq ?_)
    rw [integral_const_mul]; dsimp only [Cerr]; ring
  have hsum_const : ((M⁻¹ : ℝ) : ℂ) * ∑ _k : ι, ∫ z : Fin 1 → ℂ, A1 z * B1 z ∂noiseMeasure 1 1 =
      ∫ z : Fin 1 → ℂ, A1 z * B1 z ∂noiseMeasure 1 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    change ((M⁻¹ : ℝ) : ℂ) * (M : ℂ) * _ = _
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hM_pos.ne', Complex.ofReal_one, one_mul]
  have hsub : (TGen1 u x σSq - ((M⁻¹ : ℝ) : ℂ) * ∑ n : ι, u n * star (x n)) +
      ((M⁻¹ ^ 2 * σSq⁻¹ : ℝ) : ℂ) * ((∑ n : ι, ((‖u n‖ ^ 2 : ℝ) : ℂ)) * ∑ n : ι, u n * star (x n)) =
      -((M⁻¹ : ℝ) : ℂ) * ∑ k : ι, (∫ z : Fin 1 → ℂ, (∑ n : ι, (tProb1 u t k n (z 0) : ℂ) * u n) *
          (∑ n : ι, (tProb1 u t k n (z 0) : ℂ) * star (x n)) ∂noiseMeasure 1 1 -
        ∫ z : Fin 1 → ℂ, A1 z * B1 z ∂noiseMeasure 1 1) := by
    rw [TGen1_eq u x hσ, show (Real.sqrt σSq)⁻¹ = t from rfl,
      show (Fintype.card ι : ℝ) = M from rfl, ← Complex.ofReal_inv]
    conv_lhs => rw [← hA1B1_int, ← hsum_const]
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
    hk_bound k)) (inv_nonneg.mpr hM_pos.le)).trans_eq (by simp [M, hM_pos.ne', t])

private noncomputable def typoChannel : MIMOICChannel 2 (fun _ ↦ 1) (fun _ ↦ 1) where
  H j i := if j = 1 ∧ i = 1 then !![Complex.I] else !![(1 : ℂ)]

private lemma isChannelNormalized_typoChannel : IsChannelNormalized typoChannel :=
  (isChannelNormalized_iff _).mpr fun j i ↦ by
    fin_cases j <;> fin_cases i <;> simp [typoChannel, frobeniusNormSq_def]

private abbrev qpsk1 : FiniteConstellation 2 (fun _ ↦ 1) := qpskConstellation 2 (fun _ ↦ 1)
private abbrev P21 := PrecoderProfile 2 (fun _ ↦ 1)
private abbrev u21 : Fin 2 → ℝ := fun _ ↦ 1
private def s4Vec : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
private lemma s4Vec_sum : ∑ q : Fin 4, s4Vec q = 0 := by simp [s4Vec, Fin.sum_univ_four]
private lemma s4Vec_norm (q : Fin 4) : ‖s4Vec q‖ = 1 := by fin_cases q <;> simp [s4Vec]

private def qpskJointEquiv : qpsk1.JointIdx ≃ Fin 4 × Fin 4 :=
  ⟨fun m ↦ (Fin.cast (qpskConstellation_Q 2 _ 0) (m 0 0),
      Fin.cast (qpskConstellation_Q 2 _ 1) (m 1 0)),
   fun p j _ ↦ Fin.cast (qpskConstellation_Q 2 _ j).symm (if j = 0 then p.1 else p.2),
   fun _ ↦ funext fun j ↦ funext fun s ↦ by fin_cases s; fin_cases j <;> exact Fin.ext rfl,
   fun _ ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩

private def qpskInterfEquiv (i j : Fin 2) (hij : j ≠ i) : qpsk1.InterfIdx i ≃ Fin 4 :=
  ⟨fun m ↦ Fin.cast (qpskConstellation_Q 2 _ j) (m ⟨j, hij⟩ 0),
   fun q _ _ ↦ Fin.cast (qpskConstellation_Q 2 _ _).symm q,
   fun _ ↦ funext fun ⟨t, ht⟩ ↦ funext fun s ↦ by
     fin_cases s; obtain rfl : t = j := by revert i j t hij ht; decide
     exact Fin.ext rfl,
   fun _ ↦ Fin.ext rfl⟩

private theorem finiteT1_typoChannel_eq (G : P21) (σSq : ℝ) (i j : Fin 2) :
    finiteT1 typoChannel qpsk1 G σSq i j 0 0 = TGen1 (fun p : Fin 4 × Fin 4 ↦
      (typoChannel.H i 0 * G 0) 0 0 * s4Vec p.1 + (typoChannel.H i 1 * G 1) 0 0 * s4Vec p.2)
      (fun p ↦ s4Vec (if j = 0 then p.1 else p.2)) σSq := by
  let E := qpskJointEquiv
  rw [← TGen1_equiv E, finiteT1_apply, TGen1, show ((1 / ∏ t : Fin 2, (qpsk1.M t : ℝ)) : ℂ) =
    ((Fintype.card qpsk1.JointIdx : ℝ)⁻¹ : ℂ) by rw [qpsk1.card_jointIdx, Nat.cast_prod, one_div]]
  refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ ?_))
  simp only [finiteH1_def, complexNormSq_def, Fin.sum_univ_one, Pi.add_apply, Function.comp_apply,
    show ∀ n, (∑ t : Fin 2, (typoChannel.H i t * G t) *ᵥ qpsk1.diffVec t (m t) (n t)) 0 =
      ((typoChannel.H i 0 * G 0) 0 0 * s4Vec (E m).1 + (typoChannel.H i 1 * G 1) 0 0 *
        s4Vec (E m).2) - ((typoChannel.H i 0 * G 0) 0 0 * s4Vec (E n).1 +
        (typoChannel.H i 1 * G 1) 0 0 * s4Vec (E n).2) from fun n ↦ by
      simp [Fin.sum_univ_two, mulVec, dotProduct, qpsk1.diffVec_def, E, qpskJointEquiv, s4Vec]
      ring,
    show ∀ n, qpsk1.diffVec j (m j) (n j) 0 = s4Vec (if j = 0 then (E m).1 else (E m).2) -
      s4Vec (if j = 0 then (E n).1 else (E n).2) from fun n ↦ by
      fin_cases j <;> simp [qpsk1.diffVec_def, E, qpskJointEquiv, s4Vec]]

private theorem finiteT2_typoChannel_eq (G : P21) (σSq : ℝ) {i j : Fin 2} (hij : j ≠ i) :
    finiteT2 typoChannel qpsk1 G σSq i j 0 0 =
      TGen1 (fun q : Fin 4 ↦ (typoChannel.H i j * G j) 0 0 * s4Vec q) s4Vec σSq := by
  let E := qpskInterfEquiv i j hij
  rw [← TGen1_equiv E, finiteT2_apply_of_ne typoChannel qpsk1 G σSq hij, TGen1, show ((1 /
    ∏ t ∈ Finset.univ.erase i, (qpsk1.M t : ℝ)) : ℂ) = ((Fintype.card (qpsk1.InterfIdx i) : ℝ)⁻¹
      : ℂ) by rw [qpsk1.card_interfIdx i, Nat.cast_prod, one_div]]
  have hu : (Finset.univ : Finset {t : Fin 2 // t ≠ i}) = {⟨j, hij⟩} :=
    Finset.ext fun ⟨t, ht⟩ ↦ by
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      revert i j t hij ht; decide
  refine congrArg _ (Finset.sum_congr rfl fun mR _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ ?_))
  simp only [finiteH2_def, complexNormSq_def, Fin.sum_univ_one, Pi.add_apply, Function.comp_apply,
    show ∀ nR, (∑ t : {t : Fin 2 // t ≠ i}, (typoChannel.H i t.1 * G t.1) *ᵥ
      qpsk1.diffVec t.1 (mR t) (nR t)) 0 = (typoChannel.H i j * G j) 0 0 * s4Vec (E mR) -
        (typoChannel.H i j * G j) 0 0 * s4Vec (E nR) from fun nR ↦ by
      simp [hu, mulVec, dotProduct, qpsk1.diffVec_def, E, qpskInterfEquiv, s4Vec]; ring,
    show ∀ nR, qpsk1.diffVec j (mR ⟨j, hij⟩) (nR ⟨j, hij⟩) 0 = s4Vec (E mR) - s4Vec (E nR) from
      fun nR ↦ by simp [qpsk1.diffVec_def, E, qpskInterfEquiv, s4Vec]]

private lemma qpsk_joint_sums (a b : ℂ) (j : Fin 2) :
    let u : Fin 4 × Fin 4 → ℂ := fun p ↦ a * s4Vec p.1 + b * s4Vec p.2
    let x : Fin 4 × Fin 4 → ℂ := fun p ↦ s4Vec (if j = 0 then p.1 else p.2)
    (∑ p, u p = 0) ∧ (∑ p, x p = 0) ∧ (∑ p, u p * star (x p)) = 16 * (if j = 0 then a else b) ∧
    (∑ p, ((‖u p‖ ^ 2 : ℝ) : ℂ)) = 16 * ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) ∧ (∑ p, u p ^ 2) = 0 := by
  refine ⟨by simp [Fintype.sum_prod_type, Fin.sum_univ_four, s4Vec]; ring,
    by fin_cases j <;> simp [Fintype.sum_prod_type, Fin.sum_univ_four, s4Vec],
    by fin_cases j <;> (simp [Fintype.sum_prod_type, Fin.sum_univ_four, s4Vec]; ring_nf
                        simp [Complex.I_sq]; ring),
    ?_, by simp [Fintype.sum_prod_type, Fin.sum_univ_four, s4Vec]; ring_nf; simp [Complex.I_sq]⟩
  simp only [show ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w from fun _ ↦ by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow], Complex.ofReal_add, star_add,
    star_mul, Fintype.sum_prod_type, Fin.sum_univ_four, s4Vec]
  simp; ring_nf; simp [Complex.I_sq]; ring

private theorem qpsk_typo_bounds :
    (∃ CT : ℝ, 0 ≤ CT ∧ ∀ G : P21, IsPowerFeasible u21 G → ∀ σSq : ℝ, 1 ≤ σSq →
      (∀ i j : Fin 2, ‖finiteT1 typoChannel qpsk1 G σSq i j 0 0 -
          (typoChannel.H i j * G j) 0 0‖ ≤ CT * σSq⁻¹) ∧
      (∀ i j : Fin 2, j ≠ i → ‖finiteT2 typoChannel qpsk1 G σSq i j 0 0 -
          (typoChannel.H i j * G j) 0 0‖ ≤ CT * σSq⁻¹)) ∧
    (∃ CE : ℝ, 0 ≤ CE ∧ ∀ G : P21, IsPowerFeasible u21 G → ∀ σSq : ℝ, 1 ≤ σSq →
      ‖(finiteT1 typoChannel qpsk1 G σSq 1 0 0 0 - finiteT2 typoChannel qpsk1 G σSq 1 0 0 0) -
          (-((‖G 1 0 0‖ ^ 2 / σSq : ℝ) : ℂ) * G 0 0 0)‖ ≤ CE * (Real.sqrt σSq)⁻¹ ^ 3) := by
  let I3 := ∫ z : Fin 1 → ℂ, (1 + ‖z 0‖) ^ 3 ∂noiseMeasure 1 1
  have hI3 : 0 ≤ I3 := integral_nonneg fun _ ↦ pow_nonneg (by positivity) 3
  let C1 : ℝ := 3456 * 16 ^ 2 * 16 ^ 2 * I3; let C2 : ℝ := 3456 * 4 ^ 2 * 16 ^ 2 * I3
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hGij (G : P21) (hf : IsPowerFeasible u21 G) (a b : Fin 2) :
      ‖(typoChannel.H a b * G b) 0 0‖ ≤ 1 := by
    have hH : ‖typoChannel.H a b 0 0‖ = 1 := by fin_cases a <;> fin_cases b <;> simp [typoChannel]
    simpa [Matrix.mul_apply, hH, frobeniusNormSq_def] using (isPowerFeasible_iff _ _).mp hf b
  have hT1 (G : P21) (hf : IsPowerFeasible u21 G) {σSq : ℝ} (hσ1 : 1 ≤ σSq) (i j : Fin 2) :
      ‖(finiteT1 typoChannel qpsk1 G σSq i j 0 0 - (typoChannel.H i j * G j) 0 0) +
        ((σSq⁻¹ * (‖(typoChannel.H i 0 * G 0) 0 0‖ ^ 2 + ‖(typoChannel.H i 1 * G 1) 0 0‖ ^ 2) : ℝ)
          : ℂ) * (typoChannel.H i j * G j) 0 0‖ ≤ C1 * (Real.sqrt σSq)⁻¹ ^ 3 := by
    let a := (typoChannel.H i 0 * G 0) 0 0; let b := (typoChannel.H i 1 * G 1) 0 0
    obtain ⟨hu0, hx0, havg, hunorm, husq⟩ := qpsk_joint_sums a b j
    have hexp := TGen1_expansion (fun p : Fin 4 × Fin 4 ↦ a * s4Vec p.1 + b * s4Vec p.2)
      (fun p ↦ s4Vec (if j = 0 then p.1 else p.2)) hu0 hx0 husq (fun p ↦ (norm_add_le _ _).trans <|
        by simpa [norm_mul, s4Vec_norm] using (add_le_add (hGij G hf i 0)
          (hGij G hf i 1)).trans_eq (by norm_num)) (fun _ ↦ by rw [s4Vec_norm]) hσ1
    rw [finiteT1_typoChannel_eq G σSq i j]; dsimp only at hexp
    rw [show (Fintype.card (Fin 4 × Fin 4) : ℝ) = 16 by norm_num, havg, hunorm,
      show (if j = 0 then a else b) = (typoChannel.H i j * G j) 0 0 by fin_cases j <;> rfl] at hexp
    exact hexp.trans_eq' (congrArg norm (by push_cast; ring))
  have hT2 (G : P21) (hf : IsPowerFeasible u21 G) {σSq : ℝ} (hσ1 : 1 ≤ σSq) {i j : Fin 2}
      (hij : j ≠ i) : ‖(finiteT2 typoChannel qpsk1 G σSq i j 0 0 - (typoChannel.H i j * G j) 0 0) +
        ((σSq⁻¹ * ‖(typoChannel.H i j * G j) 0 0‖ ^ 2 : ℝ) : ℂ) * (typoChannel.H i j * G j) 0 0‖ ≤
        C2 * (Real.sqrt σSq)⁻¹ ^ 3 := by
    let a := (typoChannel.H i j * G j) 0 0
    have hexp := TGen1_expansion (fun q : Fin 4 ↦ a * s4Vec q) s4Vec
      (by rw [← Finset.mul_sum, s4Vec_sum, mul_zero]) s4Vec_sum
      (by simp [mul_pow, ← Finset.mul_sum, s4Vec, Fin.sum_univ_four]) (fun _ ↦ by
        rw [norm_mul, s4Vec_norm, mul_one]; exact (hGij G hf i j).trans (by norm_num))
      (fun _ ↦ by rw [s4Vec_norm]) hσ1
    have h4a : ∑ q : Fin 4, a * s4Vec q * star (s4Vec q) = 4 * a := by
      simp_rw [mul_assoc, ← Finset.mul_sum, s4Vec, Fin.sum_univ_four]; norm_num; ring
    have h4n : ∑ q : Fin 4, ((‖a * s4Vec q‖ ^ 2 : ℝ) : ℂ) = 4 * ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      simp [s4Vec_norm]
    rw [finiteT2_typoChannel_eq G σSq hij]; dsimp only at hexp
    rw [show (Fintype.card (Fin 4) : ℝ) = 4 by norm_num, h4a, h4n] at hexp
    exact hexp.trans_eq' (congrArg norm (by push_cast; ring))
  have htri {σSq r : ℝ} (hσ1 : 1 ≤ σSq) (a : ℂ) (G : P21) (hf : IsPowerFeasible u21 G)
      (i j : Fin 2) (h1 : ‖a + ((σSq⁻¹ * r : ℝ) : ℂ) * (typoChannel.H i j * G j) 0 0‖ ≤
        C1 * (Real.sqrt σSq)⁻¹ ^ 3) (_hr0 : 0 ≤ r) (hr2 : r ≤ 2) : ‖a‖ ≤ (C1 + 2) * σSq⁻¹ := by
    have hσ := zero_lt_one.trans_le hσ1
    have hinv : (Real.sqrt σSq)⁻¹ ^ 3 ≤ σSq⁻¹ := by
      have := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hσ1)
      rw [pow_succ, inv_pow, Real.sq_sqrt hσ.le]; nlinarith [inv_nonneg.mpr hσ.le]
    have h2 : ‖((σSq⁻¹ * r : ℝ) : ℂ) * (typoChannel.H i j * G j) 0 0‖ ≤ 2 * σSq⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hr2 (inv_nonneg.mpr hσ.le)) (hGij G hf i j)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have := (norm_sub_le (a + _) _).trans (add_le_add h1 h2); rw [add_sub_cancel_right] at this
    exact this.trans (by nlinarith [inv_nonneg.mpr hσ.le])
  refine ⟨⟨C1 + 2, by positivity, fun G hf σSq hσ1 ↦ ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩⟩,
    ⟨C1 + C2, by dsimp only [C1, C2]; positivity, fun G hf σSq hσ1 ↦ ?_⟩⟩
  · exact htri hσ1 _ G hf i j (hT1 G hf hσ1 i j) (by positivity)
      (by nlinarith [hGij G hf i 0, hGij G hf i 1, norm_nonneg ((typoChannel.H i 0 * G 0) 0 0),
        norm_nonneg ((typoChannel.H i 1 * G 1) 0 0)])
  · exact htri hσ1 _ G hf i j ((hT2 G hf hσ1 hij).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C1, C2]; nlinarith [hI3]) (by positivity))) (by positivity)
      (by nlinarith [hGij G hf i j, norm_nonneg ((typoChannel.H i j * G j) 0 0)])
  · have h1 := hT1 G hf hσ1 1 0; have h2 := hT2 G hf hσ1 (by decide : (0 : Fin 2) ≠ 1)
    simp only [show (typoChannel.H 1 0 * G 0) 0 0 = G 0 0 0 by simp [typoChannel, Matrix.mul_apply],
      show ‖(typoChannel.H 1 1 * G 1) 0 0‖ ^ 2 = ‖G 1 0 0‖ ^ 2 by
        simp [typoChannel, Matrix.mul_apply]] at h1 h2
    exact le_of_eq_of_le (congrArg norm (by push_cast [div_eq_mul_inv]; ring))
      (((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring))

/-- Exact difference between the corrected conjugate Wirtinger gradient `finiteWSRGrad` and the
literal printed expression `paperTypoFiniteWSRGrad`. -/
theorem finiteWSRGrad_sub_paperTypoFiniteWSRGrad {K nt : ℕ} {Nr : Fin K → ℕ}
    (ch : MIMOICChannel K (fun _ ↦ nt) Nr) (fc : FiniteConstellation K (fun _ ↦ nt))
    (μ : Fin K → ℝ) (G : PrecoderProfile K (fun _ ↦ nt)) (σSq : ℝ) (j : Fin K) :
    finiteWSRGrad ch fc μ G σSq j - paperTypoFiniteWSRGrad ch fc μ G σSq j =
      ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) • ∑ i ∈ Finset.univ.erase j,
        (μ i : ℂ) • (((ch.H i j)ᴴ - (ch.H i i)ᴴ) *
          (finiteT1 ch fc G σSq i j - finiteT2 ch fc G σSq i j)) := by
  rw [finiteWSRGrad_def, paperTypoFiniteWSRGrad_def, ← smul_sub]; congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (μ i : ℂ) • ((ch.H i j)ᴴ *
      finiteT1 ch fc G σSq i j)) (Finset.mem_univ j), ← Finset.add_sum_erase Finset.univ
      (fun i ↦ (μ i : ℂ) • ((ch.H i i)ᴴ * finiteT1 ch fc G σSq i j)) (Finset.mem_univ j),
    sub_sub_sub_comm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub]

private lemma finiteWSR_zero {K : ℕ} {Nt Nr : Fin K → ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) (σSq : ℝ) : finiteWSR ch fc μ 0 σSq = 0 := by
  rw [finiteWSR_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [finiteUserRate_def]
  have hpe : (∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)).ne'
  have hp : (∏ i : Fin K, (fc.M i : ℝ)) = (fc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ)) (Finset.mem_univ j)).symm
  simp_rw [show ∀ (m : fc.JointIdx) (nVec : Fin (Nr j) → ℂ), Real.logb 2 (finiteH1 ch fc 0 σSq j m
    nVec / finiteH2 ch fc 0 σSq j (fc.projInterf j m) nVec) = Real.logb 2 (fc.M j : ℝ) by
    intro _ _; simp [finiteH1_def, finiteH2_def, fc.card_jointIdx, fc.card_interfIdx j, hp]
    field_simp [hpe, (Real.exp_pos _).ne'], integral_const, smul_eq_mul, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_mul, Finset.sum_const, Finset.card_univ, fc.card_jointIdx,
    nsmul_eq_mul, Nat.cast_prod, hp]
  field_simp [hpe, (Nat.cast_pos.mpr (fc.M_pos j)).ne']; ring

private theorem finiteWSR_typoChannel_bound {CT σSq : ℝ} (_hCT0 : 0 ≤ CT) (hσ1 : 1 ≤ σSq)
    (hCT : ∀ G : P21, IsPowerFeasible u21 G →
      (∀ i j : Fin 2, ‖finiteT1 typoChannel qpsk1 G σSq i j 0 0 -
          (typoChannel.H i j * G j) 0 0‖ ≤ CT * σSq⁻¹) ∧
      (∀ i j : Fin 2, j ≠ i → ‖finiteT2 typoChannel qpsk1 G σSq i j 0 0 -
          (typoChannel.H i j * G j) 0 0‖ ≤ CT * σSq⁻¹))
    (X : P21) (hXfeas : IsPowerFeasible u21 X) :
    |finiteWSR typoChannel qpsk1 u21 X σSq - (Real.logb 2 (Real.exp 1) / σSq) *
        (‖X 0 0 0‖ ^ 2 + ‖X 1 0 0‖ ^ 2)| ≤ (12 * Real.logb 2 (Real.exp 1) * CT) * σSq⁻¹ ^ 2 := by
  have hσ := zero_lt_one.trans_le hσ1; let l2 := Real.logb 2 (Real.exp 1)
  have hl2 : 0 ≤ l2 := (Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr one_pos)).le
  let c := (l2 / σSq) * (‖X 0 0 0‖ ^ 2 + ‖X 1 0 0‖ ^ 2)
  let g : ℝ → ℝ := fun s ↦ finiteWSR typoChannel qpsk1 u21 (s • X) σSq - c * s ^ 2
  let g' : ℝ → ℝ := fun s ↦
    frobeniusGradCLM (finiteWSRGrad typoChannel qpsk1 u21 (s • X) σSq) X - 2 * c * s
  have hX_le (j : Fin 2) : ‖X j 0 0‖ ≤ 1 := by
    simpa [frobeniusNormSq_def] using (isPowerFeasible_iff _ X).mp hXfeas j
  have hg_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s _ ↦
    (((hasFDerivAt_finiteWSR hσ typoChannel qpsk1 u21 (s • X)).comp_hasDerivAt s
      ((hasDerivAt_id' s).smul_const X)).congr_deriv (by rw [one_smul]; rfl)).sub
      (by simpa [mul_comm, mul_assoc] using (hasDerivAt_pow 2 s).const_mul c)
  have hg'_le : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ‖g' s‖ ≤ (12 * l2 * CT) * σSq⁻¹ ^ 2 := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    obtain ⟨hT1_b, hT2_b⟩ := hCT (s • X) ((isPowerFeasible_iff _ _).mpr fun j ↦ by
      rw [show (s • X) j = (s : ℂ) • X j by ext; simp, frobeniusNormSq_smul, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (frobeniusNormSq_nonneg _)
        (pow_le_one₀ hs.1 hs.2)).trans ((isPowerFeasible_iff _ X).mp hXfeas j))
    let T1 (i j : Fin 2) := finiteT1 typoChannel qpsk1 (s • X) σSq i j 0 0
    let T2 (i j : Fin 2) := finiteT2 typoChannel qpsk1 (s • X) σSq i j 0 0
    let A0 := T1 0 0 + (T1 1 0 - T2 1 0); let A1 := (T1 0 1 - T2 0 1) + (-Complex.I) * T1 1 1
    have htri3 {u v w x : ℂ} (hu : ‖u - x‖ ≤ CT * σSq⁻¹) (hv : ‖v - x‖ ≤ CT * σSq⁻¹)
        (hw : ‖w - x‖ ≤ CT * σSq⁻¹) : ‖u + (v - w) - x‖ ≤ 3 * CT * σSq⁻¹ := by
      rw [show u + (v - w) - x = (u - x) + ((v - x) - (w - x)) by ring]
      linarith [(norm_add_le (u - x) ((v - x) - (w - x))).trans
        (add_le_add hu ((norm_sub_le _ _).trans (add_le_add hv hw)))]
    have hA0 : ‖A0 - (s : ℂ) * X 0 0 0‖ ≤ 3 * CT * σSq⁻¹ := htri3
      (by simpa [T1, Matrix.mul_apply, typoChannel, Complex.real_smul] using hT1_b 0 0)
      (by simpa [T1, Matrix.mul_apply, typoChannel, Complex.real_smul] using hT1_b 1 0)
      (by simpa [T2, Matrix.mul_apply, typoChannel, Complex.real_smul] using hT2_b 1 0 (by decide))
    have hA1 : ‖A1 - (s : ℂ) * X 1 0 0‖ ≤ 3 * CT * σSq⁻¹ := by
      rw [show A1 = (-Complex.I) * T1 1 1 + (T1 0 1 - T2 0 1) by dsimp only [A1]; ring]
      refine htri3 ?_
        (by simpa [T1, Matrix.mul_apply, typoChannel, Complex.real_smul] using hT1_b 0 1) (by
          simpa [T2, Matrix.mul_apply, typoChannel, Complex.real_smul] using hT2_b 0 1 (by decide))
      rw [show (-Complex.I) * T1 1 1 - (s : ℂ) * X 1 0 0 =
          (-Complex.I) * (T1 1 1 - Complex.I * ((s : ℂ) * X 1 0 0)) by
        linear_combination -(s : ℂ) * X 1 0 0 * Complex.I_sq, norm_mul, norm_neg,
        Complex.norm_I, one_mul]
      simpa [T1, Matrix.mul_apply, typoChannel, Complex.real_smul] using hT1_b 1 1
    have hgrad (j : Fin 2) : finiteWSRGrad typoChannel qpsk1 u21 (s • X) σSq j 0 0 =
        ((l2 / σSq : ℝ) : ℂ) * (if j = 0 then A0 else A1) := by
      rw [finiteWSRGrad_def, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.sum_apply, Fin.sum_univ_two]; congr 1
      fin_cases j <;> simp [show Finset.univ.erase (0 : Fin 2) = {1} by decide, show
        Finset.univ.erase (1 : Fin 2) = {0} by decide, Matrix.mul_apply, typoChannel, A0, A1, T1,
        T2] <;> ring
    rw [show g' s = 2 * (l2 / σSq) * ((star (A0 - (s : ℂ) * X 0 0 0) * X 0 0 0).re +
        (star (A1 - (s : ℂ) * X 1 0 0) * X 1 0 0).re) by
      simp [g', frobeniusGradCLM_apply, Fin.sum_univ_two, Matrix.trace, Matrix.mul_apply, hgrad 0,
        hgrad 1, c, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hb (A x : ℂ) (hA : ‖A‖ ≤ 3 * CT * σSq⁻¹) (hx : ‖x‖ ≤ 1) : |(star A * x).re| ≤
        3 * CT * σSq⁻¹ := (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, norm_star]; nlinarith [norm_nonneg A, norm_nonneg x]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hb _ _ hA0 (hX_le 0))
      (hb _ _ hA1 (hX_le 1)))) (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring)
  have hint : IntervalIntegrable g' volume 0 1 := (((continuous_frobeniusGradCLM.comp
    ((continuous_finiteWSRGrad hσ typoChannel qpsk1 u21).comp
      (continuous_id.smul continuous_const))).clm_apply continuous_const).sub
    (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := g') (a := 0) (b := 1)
    fun s hs ↦ hg'_le s (Set.uIoc_subset_uIcc hs)
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint, show g 1 =
    finiteWSR typoChannel qpsk1 u21 X σSq - c by simp [g], show g 0 = 0 by simp [g,
    finiteWSR_zero typoChannel qpsk1 u21 σSq], sub_zero, Real.norm_eq_abs, sub_zero,
    abs_one, mul_one] at hnorm

/-- **Formal Case-1 erratum**: the literal printed stationarity equation `\label{eqn:nec_cod_1}`
(`paperTypoFiniteWSRGrad`) fails at an actual global maximizer of `finiteWSR` over
`powerFeasibleSet P` under all standing and local hypotheses. -/
theorem erratum_paperTypoFiniteWSRGrad_false_at_globalMax :
    ∃ (K nt : ℕ) (Nr : Fin K → ℕ) (ch : MIMOICChannel K (fun _ ↦ nt) Nr)
      (fc : FiniteConstellation K (fun _ ↦ nt)) (μ P : Fin K → ℝ) (σSq : ℝ),
      0 < K ∧ 0 < nt ∧ (∀ j, 0 < Nr j) ∧ IsChannelNormalized ch ∧ fc.IsUnitCovSymmetric ∧
      0 < σSq ∧ (∀ j, 0 < P j) ∧ (∀ j, 0 < μ j) ∧ ∑ j, μ j = (K : ℝ) ∧
      ∃ G ∈ powerFeasibleSet P,
        IsMaxOn (fun X ↦ finiteWSR ch fc μ X σSq) (powerFeasibleSet P) G ∧
        ¬ ∃ κ : Fin K → ℝ, (∀ j, 0 ≤ κ j) ∧
          (∀ j, κ j * (frobeniusNormSq (G j) - P j) = 0) ∧
          (∀ j, (κ j : ℂ) • G j = paperTypoFiniteWSRGrad ch fc μ G σSq j) := by
  obtain ⟨⟨CT, hCT0, hCT⟩, ⟨CE, _, hCE⟩⟩ := qpsk_typo_bounds
  let μ := u21; let P := u21; let l2 := Real.logb 2 (Real.exp 1)
  have hl2 : 0 < l2 := Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr one_pos)
  let CW : ℝ := 12 * l2 * CT; let σSq : ℝ := max 1 (max (4 * CW / l2 + 1) ((16 * CE + 1) ^ 2))
  have hσ1 : 1 ≤ σSq := le_max_left _ _; have hσ := zero_lt_one.trans_le hσ1
  have hσ_CW : 4 * CW / l2 < σSq :=
    (lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hσ_CE : 16 * CE + 1 ≤ Real.sqrt σSq :=
    (Real.le_sqrt_of_sq_le ((le_max_right _ _).trans (le_max_right _ _))).trans' (by linarith)
  obtain ⟨G, hGmem, hGmax, κ₀, hstat₀, _, _, _⟩ :=
    exists_globalMax_finiteWSR_kkt hσ typoChannel qpsk1 μ P (fun _ ↦ one_pos)
  have hGfeas : IsPowerFeasible P G := mem_powerFeasibleSet_iff.mp hGmem
  have hwsr_bound := finiteWSR_typoChannel_bound hCT0 hσ1 (fun X hX ↦ hCT X hX σSq hσ1)
  let Gtest : P21 := fun _ ↦ 1
  have hGtest_mem : Gtest ∈ powerFeasibleSet P := mem_powerFeasibleSet_iff.mpr <|
    (isPowerFeasible_iff P Gtest).mpr fun j ↦ by simp [Gtest, P, frobeniusNormSq_def]
  have hG_lb : 3 / 2 ≤ ‖G 0 0 0‖ ^ 2 + ‖G 1 0 0‖ ^ 2 := by
    have ha1 := (abs_le.mp (hwsr_bound G hGfeas)).2
    have ha2 := (abs_le.mp (hwsr_bound Gtest (mem_powerFeasibleSet_iff.mp hGtest_mem))).1
    have hmax : finiteWSR typoChannel qpsk1 u21 Gtest σSq ≤
        finiteWSR typoChannel qpsk1 u21 G σSq := hGmax hGtest_mem
    have htest : ‖Gtest 0 0 0‖ ^ 2 + ‖Gtest 1 0 0‖ ^ 2 = 2 := by simp [Gtest]; norm_num
    rw [htest] at ha2; rw [div_eq_mul_inv] at ha1 ha2
    have hmul : CW < l2 / 4 * σSq := by linarith [(div_lt_iff₀ hl2).mp hσ_CW]
    have hCW_lt : CW * σSq⁻¹ ^ 2 < l2 / 4 * σSq⁻¹ := by
      calc CW * σSq⁻¹ ^ 2 < (l2 / 4 * σSq) * σSq⁻¹ ^ 2 :=
            mul_lt_mul_of_pos_right hmul (pow_pos (inv_pos.mpr hσ) 2)
        _ = l2 / 4 * σSq⁻¹ := by field_simp [hσ.ne']
    have hpos : 0 < l2 * σSq⁻¹ := mul_pos hl2 (inv_pos.mpr hσ)
    dsimp only [CW] at hCW_lt; dsimp only [l2] at ha1 ha2 hCW_lt hpos; nlinarith
  have hG_sq_le (j : Fin 2) : ‖G j 0 0‖ ^ 2 ≤ 1 := by
    simpa [P, frobeniusNormSq_def] using (isPowerFeasible_iff P G).mp hGfeas j
  have hG0_lb : 1 / 2 ≤ ‖G 0 0 0‖ ^ 2 := by linarith [hG_sq_le 1]
  have hG1_lb : 1 / 2 ≤ ‖G 1 0 0‖ ^ 2 := by linarith [hG_sq_le 0]
  refine ⟨2, 1, fun _ ↦ 1, typoChannel, qpsk1, μ, P, σSq, by norm_num, by norm_num,
    fun _ ↦ by norm_num, isChannelNormalized_typoChannel,
    isUnitCovSymmetric_qpskConstellation fun _ ↦ by norm_num, hσ, fun _ ↦ one_pos,
    fun _ ↦ one_pos, by norm_num, G, hGmem, hGmax, ?_⟩
  rintro ⟨κ₁, _, _, hstat₁⟩
  let ΔT := finiteT1 typoChannel qpsk1 G σSq 1 0 0 0 - finiteT2 typoChannel qpsk1 G σSq 1 0 0 0
  have hdiff := congr_arg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0 * star (G 0 0 0)).im)
    ((congrArg₂ (· - ·) (hstat₀ 0) (hstat₁ 0)).trans
      (finiteWSRGrad_sub_paperTypoFiniteWSRGrad typoChannel qpsk1 μ G σSq 0))
  have hlhs_im : (((κ₀ 0 : ℂ) • G 0 - (κ₁ 0 : ℂ) • G 0) 0 0 * star (G 0 0 0)).im = 0 := by
    simp [Complex.mul_im, Complex.mul_re]; ring
  have hrhs_eq : (((l2 / σSq : ℝ) : ℂ) • ∑ i ∈ Finset.univ.erase (0 : Fin 2),
      (μ i : ℂ) • (((typoChannel.H i 0)ᴴ - (typoChannel.H i i)ᴴ) *
        (finiteT1 typoChannel qpsk1 G σSq i 0 - finiteT2 typoChannel qpsk1 G σSq i 0))) 0 0 *
      star (G 0 0 0) = ((l2 / σSq : ℝ) : ℂ) * ((1 + Complex.I) * ΔT * star (G 0 0 0)) := by
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
    simp [Matrix.mul_apply, typoChannel, μ, ΔT]; ring
  have him0 : ((1 + Complex.I) * ΔT * star (G 0 0 0)).im = 0 := by
    rw [hlhs_im, hrhs_eq, Complex.im_ofReal_mul] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left (div_pos hl2 hσ).ne'
  let main := -((‖G 1 0 0‖ ^ 2 / σSq : ℝ) : ℂ) * G 0 0 0; let rem := ΔT - main
  have him_main : ((1 + Complex.I) * main * star (G 0 0 0)).im ≤ -(1 / 4) * σSq⁻¹ := by
    rw [show ((1 + Complex.I) * main * star (G 0 0 0)).im = -(‖G 1 0 0‖ ^ 2 * ‖G 0 0 0‖ ^ 2 * σSq⁻¹)
      by simp [main, Complex.mul_im, Complex.mul_re, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]; ring]
    nlinarith [show (1 / 4 : ℝ) ≤ ‖G 1 0 0‖ ^ 2 * ‖G 0 0 0‖ ^ 2 by nlinarith, inv_nonneg.mpr hσ.le]
  have him_rem : |((1 + Complex.I) * rem * star (G 0 0 0)).im| < (1 / 8) * σSq⁻¹ := by
    have h1I : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans_eq (by norm_num)
    have hG0 : ‖G 0 0 0‖ ≤ 1 := by nlinarith [hG_sq_le 0, norm_nonneg (G 0 0 0)]
    have hnbd : ‖(1 + Complex.I) * rem * star (G 0 0 0)‖ ≤ 2 * CE * (Real.sqrt σSq)⁻¹ ^ 3 := by
      rw [norm_mul, norm_mul, norm_star]
      exact (mul_le_mul (mul_le_mul h1I (hCE G hGfeas σSq hσ1) (norm_nonneg _) (by positivity))
        hG0 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hlt : 2 * CE * (Real.sqrt σSq)⁻¹ ^ 3 < (1 / 8) * σSq⁻¹ := by
      rw [show 2 * CE * (Real.sqrt σSq)⁻¹ ^ 3 = (2 * CE * (Real.sqrt σSq)⁻¹) * σSq⁻¹ by
        rw [pow_succ', inv_pow, Real.sq_sqrt hσ.le]; ring]
      exact mul_lt_mul_of_pos_right ((mul_inv_lt_iff₀ (Real.sqrt_pos.mpr hσ)).mpr (by linarith))
        (inv_pos.mpr hσ)
    exact (Complex.abs_im_le_norm _).trans_lt (hnbd.trans_lt hlt)
  rw [show ((1 + Complex.I) * ΔT * star (G 0 0 0)).im = ((1 + Complex.I) * main * star (G 0 0 0)).im
      + ((1 + Complex.I) * rem * star (G 0 0 0)).im by
    rw [← Complex.add_im]; congr 1; dsimp only [rem]; ring] at him0
  linarith [abs_lt.mp him_rem, inv_pos.mpr hσ]

/-- Discrepancy witness showing `paperTypoFiniteWSRGrad` differs from the exact gradient
`finiteWSRGrad` at a concrete normalized channel and symmetric constellation. -/
theorem paperTypoFiniteWSRGrad_ne_finiteWSRGrad :
    ∃ (K nt : ℕ) (Nr : Fin K → ℕ) (ch : MIMOICChannel K (fun _ ↦ nt) Nr)
      (fc : FiniteConstellation K (fun _ ↦ nt)) (μ : Fin K → ℝ)
      (G : PrecoderProfile K (fun _ ↦ nt)) (σSq : ℝ),
      0 < K ∧ 0 < nt ∧ (∀ j, 0 < Nr j) ∧ IsChannelNormalized ch ∧
      fc.IsUnitCovSymmetric ∧ 0 < σSq ∧ (∀ j, 0 < μ j) ∧ ∑ j, μ j = (K : ℝ) ∧
      paperTypoFiniteWSRGrad ch fc μ G σSq ≠ finiteWSRGrad ch fc μ G σSq := by
  obtain ⟨K, nt, Nr, ch, fc, μ, P, σSq, hK, hnt, hNr, hch, hfc, hσ, hP, hμ, hμsum,
    G, hGmem, hGmax, hnot⟩ := erratum_paperTypoFiniteWSRGrad_false_at_globalMax
  obtain ⟨κ₀, hstat₀, hcomp₀, _, hdual₀⟩ := isLocalMaxOn_finiteWSR_kkt hσ ch fc μ P hP
    (mem_powerFeasibleSet_iff.mp hGmem) hGmax.isLocalMaxOn
  exact ⟨K, nt, Nr, ch, fc, μ, G, σSq, hK, hnt, hNr, hch, hfc, hσ, hμ, hμsum, fun heq ↦
    hnot ⟨κ₀, hdual₀, hcomp₀, fun j ↦ by rw [heq]; exact hstat₀ j⟩⟩

end ErratumCounterexample

end Papers.arxiv_1307_4815

