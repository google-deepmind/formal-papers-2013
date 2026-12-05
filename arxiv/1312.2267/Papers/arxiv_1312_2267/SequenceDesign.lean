module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xian Zhang, Xiang-Gen Xia, Lingjiang
   Kong, "IRCI Free Range Reconstruction for SAR Imaging with Arbitrary Length OFDM Pulse",
   arXiv:1312.2267 (v1), https://arxiv.org/abs/1312.2267, DOI:
   https://doi.org/10.1109/TSP.2014.2339796. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1312_2267.NoiseAndSINR
public import Papers.arxiv_1312_2267.RangeReconstruction
public import Papers.arxiv_1312_2267.SignalModel

/-!
# Iterative Clipping and Filtering OFDM Sequence Design

Formalizes Section IV (eqs. (29)–(34)) of Zhang, Xia, and Kong (`arXiv:1312.2267v1`), covering
`L`-times oversampled OFDM sequences, peak-to-average power ratio (PAPR) bounds (`1 ≤ PAPR ≤ N`),
the iterative clipping and filtering (ICF) time- and frequency-domain iteration operator, and the
post-iteration zero-head projection and unit-energy normalization that yields an arbitrary-length
IRCI-free OFDM pulse.

## Main declarations

* `Papers.«arxiv-1312.2267».zeroPadFreq`, `Papers.«arxiv-1312.2267».oversampledOFDMSeq`:
  `(L - 1) N`-zero-padded subcarrier vector and its `L N`-point inverse DFT
  (`oversampledOFDMSeq_energy`).
* `Papers.«arxiv-1312.2267».seqPeakPower`, `Papers.«arxiv-1312.2267».seqAvgPower`,
  `Papers.«arxiv-1312.2267».ofdmPAPR`: discrete oversampled PAPR and its universal bounds
  `one_le_ofdmPAPR` and `ofdmPAPR_le_subcarrierCount`.
* `Papers.«arxiv-1312.2267».icfTimeFilter`, `Papers.«arxiv-1312.2267».icfTimeClip`,
  `Papers.«arxiv-1312.2267».icfFreqFilter`, `Papers.«arxiv-1312.2267».icfFreqClip`,
  `Papers.«arxiv-1312.2267».icfStep`, `Papers.«arxiv-1312.2267».icfIterate`: the iterative
  clipping and filtering algorithm (`norm_icfTimeClip_le`, `norm_icfFreqClip_mem_Icc`).
* `Papers.«arxiv-1312.2267».icfPostFilter`, `Papers.«arxiv-1312.2267».icfDesignTimeSeq`,
  `Papers.«arxiv-1312.2267».icfDesignFreqSeq`: post-iteration zero-head filtering and energy
  normalization (`icfDesignTimeSeq_hasZeroHead`, `icfDesignTimeSeq_energy_eq_one`,
  `icfDesignFreqSeq_energy_eq_one`).

## Source correspondence

* Oversampled OFDM time sequence and PAPR (`paper.tex`, Section IV, eqs. (29)–(30)).
* Iterative clipping and filtering (`paper.tex`, Section IV, Fig. 2, eqs. (31)–(34): time-domain
  zero-head filter, eqs. (32a)–(32b) envelope clipping, in-band frequency filter, and two-sided
  frequency-domain amplitude clipping).
* Post-iteration zero-head filtering and unit-energy normalization (`paper.tex`, Section IV).
-/

@[expose] public section

namespace Papers.arxiv_1312_2267

open Complex Finset Matrix

section ParsevalHelpers

/-- Unitary forward DFT preserves Euclidean energy:
`\sum_{i=0}^{K-1} \|(F_K x)_i\|^2 = \sum_{n=0}^{K-1} \|x_n\|^2`. -/
private theorem sum_norm_sq_dftMatrix_mulVec {K : ℕ} [NeZero K] (x : Fin K → ℂ) :
    ∑ i : Fin K, ‖(dftMatrix K *ᵥ x) i‖ ^ 2 = ∑ n : Fin K, ‖x n‖ ^ 2 := by
  have hunit' : (dftMatrix K)ᴴ * dftMatrix K = 1 :=
    dftMatrix_conjTranspose_mul_self K
  have hsq (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re]
  simp_rw [hsq]
  rw [← Complex.re_sum, ← Complex.re_sum]
  congr 1
  calc
    ∑ i : Fin K, star ((dftMatrix K *ᵥ x) i) * (dftMatrix K *ᵥ x) i
        = ∑ i : Fin K, (∑ n : Fin K, star (dftMatrix K i n) * star (x n)) *
            (∑ m : Fin K, dftMatrix K i m * x m) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, mul_comm]
    _ = ∑ n : Fin K, ∑ m : Fin K,
          star (x n) * x m * (∑ i : Fin K, ((dftMatrix K)ᴴ n i) * dftMatrix K i m) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.conjTranspose_apply]
          ring
    _ = ∑ n : Fin K, ∑ m : Fin K, star (x n) * x m * ((1 : Matrix (Fin K) (Fin K) ℂ) n m) := by
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          have hentry :
              (∑ i : Fin K, (dftMatrix K)ᴴ n i * dftMatrix K i m) =
                ((dftMatrix K)ᴴ * dftMatrix K) n m := by
            simp [Matrix.mul_apply]
          rw [hentry, hunit']
    _ = ∑ n : Fin K, star (x n) * x n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hmn
            simp [Ne.symm hmn]
          · intro hn
            exact absurd (Finset.mem_univ n) hn

/-- Unitary inverse DFT preserves Euclidean energy:
`\sum_{n=0}^{K-1} \|(F_K^H v)_n\|^2 = \sum_{j=0}^{K-1} \|v_j\|^2`. -/
private theorem sum_norm_sq_dftMatrix_conjTranspose_mulVec {K : ℕ} [NeZero K] (v : Fin K → ℂ) :
    ∑ n : Fin K, ‖((dftMatrix K)ᴴ *ᵥ v) n‖ ^ 2 = ∑ j : Fin K, ‖v j‖ ^ 2 := by
  have hinv : dftMatrix K *ᵥ ((dftMatrix K)ᴴ *ᵥ v) = v := by
    have hunit : dftMatrix K * (dftMatrix K)ᴴ = 1 :=
      Unitary.coe_mul_star_self ⟨dftMatrix K, dftMatrix_mem_unitaryGroup K⟩
    rw [Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
  calc
    ∑ n : Fin K, ‖((dftMatrix K)ᴴ *ᵥ v) n‖ ^ 2
        = ∑ i : Fin K, ‖(dftMatrix K *ᵥ ((dftMatrix K)ᴴ *ᵥ v)) i‖ ^ 2 :=
          (sum_norm_sq_dftMatrix_mulVec ((dftMatrix K)ᴴ *ᵥ v)).symm
    _ = ∑ j : Fin K, ‖v j‖ ^ 2 := by rw [hinv]

end ParsevalHelpers

section OversampledPAPR

/-- Frequency-domain zero-padding `[S_0, \ldots, S_{N-1}, 0, \ldots, 0]^T \in \mathbb{C}^{L N}`
appending `(L - 1) N` zeros to `S : Fin N → ℂ`. -/
def zeroPadFreq {N : ℕ} (L : ℕ) (S : Fin N → ℂ) : Fin (L * N) → ℂ :=
  fun i ↦ if h : i.1 < N then S ⟨i.1, h⟩ else 0

theorem zeroPadFreq_def {N : ℕ} (L : ℕ) (S : Fin N → ℂ) :
    zeroPadFreq L S = fun i : Fin (L * N) ↦ if h : i.1 < N then S ⟨i.1, h⟩ else 0 :=
  rfl

@[simp]
theorem zeroPadFreq_apply {N : ℕ} (L : ℕ) (S : Fin N → ℂ) (i : Fin (L * N)) :
    zeroPadFreq L S i = if h : i.1 < N then S ⟨i.1, h⟩ else 0 :=
  rfl

/-- `L`-times oversampled discrete-time OFDM sequence
`\tilde{s} = (F_{LN})^H [S^T, 0^T]^T` of length `L * N`. -/
noncomputable def oversampledOFDMSeq {N : ℕ} (L : ℕ) (S : Fin N → ℂ) :
    Fin (L * N) → ℂ :=
  (dftMatrix (L * N))ᴴ *ᵥ zeroPadFreq L S

theorem oversampledOFDMSeq_def {N : ℕ} (L : ℕ) (S : Fin N → ℂ) :
    oversampledOFDMSeq L S = (dftMatrix (L * N))ᴴ *ᵥ zeroPadFreq L S :=
  rfl

/-- Explicit exponential-sum representation of the `L`-times oversampled OFDM sequence:
`\tilde{s}_n = \frac{1}{\sqrt{LN}} \sum_{i=0}^{N-1} S_i \exp(j 2\pi n i / (LN))`. -/
theorem oversampledOFDMSeq_apply {N : ℕ} (L : ℕ) [NeZero L] (S : Fin N → ℂ) (n : Fin (L * N)) :
    oversampledOFDMSeq L S n =
      ((Real.sqrt ((L * N : ℕ)) : ℂ)⁻¹) *
        ∑ i : Fin N, S i *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / ((L * N : ℕ) : ℂ)) := by
  have hNL : N ≤ L * N := Nat.le_mul_of_pos_left N (NeZero.pos L)
  rw [oversampledOFDMSeq_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hsplit :
      (∑ j : Fin (L * N), (dftMatrix (L * N))ᴴ n j * zeroPadFreq L S j) =
        ∑ i : Fin N, (dftMatrix (L * N))ᴴ n ⟨i.1, Nat.lt_of_lt_of_le i.2 hNL⟩ * S i := by
    let emb : Fin N ↪ Fin (L * N) :=
      ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hNL⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
    have hmap :
        (Finset.univ.map emb).sum
          (fun j : Fin (L * N) ↦ (dftMatrix (L * N))ᴴ n j * zeroPadFreq L S j) =
        ∑ i : Fin N, (dftMatrix (L * N))ᴴ n ⟨i.1, Nat.lt_of_lt_of_le i.2 hNL⟩ * S i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hemb : emb i = ⟨i.1, Nat.lt_of_lt_of_le i.2 hNL⟩ := rfl
      rw [hemb, zeroPadFreq_apply]
      dsimp only
      split_ifs with hlt
      · rfl
      · exact absurd i.2 hlt
    rw [← hmap]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjmem ↦ ?_
    have hjge : ¬ j.1 < N := by
      intro hjlt
      apply hjmem
      rw [Finset.mem_map]
      exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [zeroPadFreq_apply, hjge]
  rw [hsplit]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ (-2 * Real.pi * Complex.I * (i : ℂ) * (n : ℂ) / ((L * N : ℕ) : ℂ)) =
        2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / ((L * N : ℕ) : ℂ) := by
    simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      map_natCast]
    ring
  rw [hconj]
  ring

/-- Parseval energy identity for the `L`-times oversampled OFDM sequence:
`\sum_{n=0}^{LN-1} \|\tilde{s}_n\|^2 = \sum_{i=0}^{N-1} \|S_i\|^2`. -/
theorem oversampledOFDMSeq_energy {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] (S : Fin N → ℂ) :
    ∑ n : Fin (L * N), ‖oversampledOFDMSeq L S n‖ ^ 2 = ∑ i : Fin N, ‖S i‖ ^ 2 := by
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  have hNL : N ≤ L * N := Nat.le_mul_of_pos_left N (NeZero.pos L)
  rw [oversampledOFDMSeq_def, sum_norm_sq_dftMatrix_conjTranspose_mulVec]
  let emb : Fin N ↪ Fin (L * N) :=
    ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hNL⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  have hmap :
      (Finset.univ.map emb).sum (fun j : Fin (L * N) ↦ ‖zeroPadFreq L S j‖ ^ 2) =
        ∑ i : Fin N, ‖S i‖ ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hemb : emb i = ⟨i.1, Nat.lt_of_lt_of_le i.2 hNL⟩ := rfl
    rw [hemb, zeroPadFreq_apply]
    dsimp only
    split_ifs with hlt
    · rfl
    · exact absurd i.2 hlt
  rw [← hmap]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjmem ↦ ?_
  have hjge : ¬ j.1 < N := by
    intro hjlt
    apply hjmem
    rw [Finset.mem_map]
    exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [zeroPadFreq_apply, hjge]

/-- Peak instantaneous sample power `\max_{0 \le n \le K-1} \|x_n\|^2` of a length-`K` sequence. -/
noncomputable def seqPeakPower {K : ℕ} [NeZero K] (x : Fin K → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖x n‖ ^ 2

theorem seqPeakPower_def {K : ℕ} [NeZero K] (x : Fin K → ℂ) :
    seqPeakPower x = Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖x n‖ ^ 2 :=
  rfl

/-- Average sample power `\frac{1}{K} \sum_{n=0}^{K-1} \|x_n\|^2` of a length-`K` sequence. -/
noncomputable def seqAvgPower {K : ℕ} (x : Fin K → ℂ) : ℝ :=
  (∑ n : Fin K, ‖x n‖ ^ 2) / (K : ℝ)

theorem seqAvgPower_def {K : ℕ} (x : Fin K → ℂ) :
    seqAvgPower x = (∑ n : Fin K, ‖x n‖ ^ 2) / (K : ℝ) :=
  rfl

/-- Peak-to-average power ratio (PAPR) of the `L`-times oversampled OFDM sequence:
`\mathrm{PAPR} = \frac{\max_{n} \|\tilde{s}_n\|^2}{\frac{1}{LN} \sum_{n} \|\tilde{s}_n\|^2}`. -/
noncomputable def ofdmPAPR {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] (S : Fin N → ℂ) : ℝ :=
  seqPeakPower (oversampledOFDMSeq L S) / seqAvgPower (oversampledOFDMSeq L S)

theorem ofdmPAPR_def {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] (S : Fin N → ℂ) :
    ofdmPAPR L S = seqPeakPower (oversampledOFDMSeq L S) / seqAvgPower (oversampledOFDMSeq L S) :=
  rfl

private theorem seqAvgPower_oversampledOFDMSeq_pos {N : ℕ} [NeZero N] (L : ℕ) [NeZero L]
    {S : Fin N → ℂ} (hS : S ≠ 0) :
    0 < seqAvgPower (oversampledOFDMSeq L S) := by
  have hne : ∃ i : Fin N, S i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  have hE_pos : 0 < ∑ i : Fin N, ‖S i‖ ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  rw [seqAvgPower_def, oversampledOFDMSeq_energy]
  have hLN_pos : (0 : ℝ) < ((L * N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos L) (NeZero.pos N))
  exact div_pos hE_pos hLN_pos

/-- Lower bound `1 ≤ \mathrm{PAPR}` for any non-zero OFDM subcarrier vector `S`. -/
theorem one_le_ofdmPAPR {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] {S : Fin N → ℂ} (hS : S ≠ 0) :
    1 ≤ ofdmPAPR L S := by
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  have havg_pos : 0 < seqAvgPower (oversampledOFDMSeq L S) :=
    seqAvgPower_oversampledOFDMSeq_pos L hS
  rw [ofdmPAPR_def, one_le_div havg_pos, seqAvgPower_def]
  have hLN_pos : (0 : ℝ) < ((L * N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos L) (NeZero.pos N))
  rw [div_le_iff₀ hLN_pos]
  calc
    ∑ n : Fin (L * N), ‖oversampledOFDMSeq L S n‖ ^ 2
        ≤ ∑ _n : Fin (L * N), seqPeakPower (oversampledOFDMSeq L S) :=
          Finset.sum_le_sum fun n _ ↦ Finset.le_sup' (fun k ↦ ‖oversampledOFDMSeq L S k‖ ^ 2)
            (Finset.mem_univ n)
    _ = seqPeakPower (oversampledOFDMSeq L S) * ((L * N : ℕ) : ℝ) := by
          simp [mul_comm]

/-- Upper bound `\mathrm{PAPR} ≤ N` for any non-zero OFDM subcarrier vector `S`, independent of
the oversampling factor `L`. -/
theorem ofdmPAPR_le_subcarrierCount {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] {S : Fin N → ℂ}
    (hS : S ≠ 0) :
    ofdmPAPR L S ≤ (N : ℝ) := by
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  have havg_pos : 0 < seqAvgPower (oversampledOFDMSeq L S) :=
    seqAvgPower_oversampledOFDMSeq_pos L hS
  rw [ofdmPAPR_def, div_le_iff₀ havg_pos, seqAvgPower_def, oversampledOFDMSeq_energy]
  have hLN_pos : (0 : ℝ) < ((L * N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos L) (NeZero.pos N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hrhs :
      (N : ℝ) * ((∑ i : Fin N, ‖S i‖ ^ 2) / ((L * N : ℕ) : ℝ)) =
        (∑ i : Fin N, ‖S i‖ ^ 2) / (L : ℝ) := by
    rw [Nat.cast_mul]
    field_simp [hN_pos.ne', hL_pos.ne']
  rw [hrhs]
  refine Finset.sup'_le _ _ fun n _ ↦ ?_
  rw [oversampledOFDMSeq_apply, norm_mul, mul_pow]
  have hinv_sq : ‖((Real.sqrt ((L * N : ℕ)) : ℂ)⁻¹)‖ ^ 2 = (((L * N : ℕ) : ℝ))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hinv_sq]
  have htri :
      ‖∑ i : Fin N, S i *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / ((L * N : ℕ) : ℂ))‖ ≤
        ∑ i : Fin N, ‖S i‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul]
    have hexp_norm :
        ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / ((L * N : ℕ) : ℂ))‖ = 1 := by
      have harg :
          2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / ((L * N : ℕ) : ℂ) =
            ((2 * Real.pi * (n : ℝ) * (i : ℝ) / ((L * N : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]
  have hcs :
      (∑ i : Fin N, ‖S i‖) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖S i‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ : Fin N ↦ (1 : ℝ)) (fun i : Fin N ↦ ‖S i‖)
    simpa using h
  have hsum_sq :
      ‖∑ i : Fin N, S i *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / ((L * N : ℕ) : ℂ))‖ ^ 2 ≤
        (N : ℝ) * ∑ i : Fin N, ‖S i‖ ^ 2 :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
  calc
    (((L * N : ℕ) : ℝ))⁻¹ *
        ‖∑ i : Fin N, S i *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / ((L * N : ℕ) : ℂ))‖ ^ 2
        ≤ (((L * N : ℕ) : ℝ))⁻¹ * ((N : ℝ) * ∑ i : Fin N, ‖S i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr hLN_pos.le)
    _ = (∑ i : Fin N, ‖S i‖ ^ 2) / (L : ℝ) := by
          rw [Nat.cast_mul]
          field_simp [hN_pos.ne', hL_pos.ne']

end OversampledPAPR

section ICFIteration

/-- Oversampled time-domain zero-head projection `\check{s}_n = \tilde{s}_n h(n)`, zeroing out
the first `L * (M - 1)` samples (`0 ≤ n < L * (M - 1)`). -/
def icfTimeFilter {N : ℕ} (M L : ℕ) (s_tilde : Fin (L * N) → ℂ) : Fin (L * N) → ℂ :=
  fun n ↦ if n.1 < L * (M - 1) then 0 else s_tilde n

theorem icfTimeFilter_def {N : ℕ} (M L : ℕ) (s_tilde : Fin (L * N) → ℂ) :
    icfTimeFilter M L s_tilde = fun n : Fin (L * N) ↦ if n.1 < L * (M - 1) then 0 else s_tilde n :=
  rfl

@[simp]
theorem icfTimeFilter_apply {N : ℕ} (M L : ℕ) (s_tilde : Fin (L * N) → ℂ) (n : Fin (L * N)) :
    icfTimeFilter M L s_tilde n = if n.1 < L * (M - 1) then 0 else s_tilde n :=
  rfl

/-- Average power `P_{tav}^{(q)} = \frac{1}{L(N-M+1)} \sum_{n=L(M-1)}^{LN-1} \|\check{s}_n\|^2`
over the active time-domain segment. -/
noncomputable def icfTimeNonzeroAvgPower {N : ℕ} (M L : ℕ) (s_check : Fin (L * N) → ℂ) : ℝ :=
  (∑ n : Fin (L * N), if L * (M - 1) ≤ n.1 then ‖s_check n‖ ^ 2 else 0) /
    ((L * (N - M + 1) : ℕ) : ℝ)

theorem icfTimeNonzeroAvgPower_def {N : ℕ} (M L : ℕ) (s_check : Fin (L * N) → ℂ) :
    icfTimeNonzeroAvgPower M L s_check =
      (∑ n : Fin (L * N), if L * (M - 1) ≤ n.1 then ‖s_check n‖ ^ 2 else 0) /
        ((L * (N - M + 1) : ℕ) : ℝ) :=
  rfl

theorem icfTimeNonzeroAvgPower_nonneg {N : ℕ} (M L : ℕ) (s_check : Fin (L * N) → ℂ) :
    0 ≤ icfTimeNonzeroAvgPower M L s_check := by
  rw [icfTimeNonzeroAvgPower_def]
  refine div_nonneg (Finset.sum_nonneg fun n _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Time-domain envelope clipping `\hat{s}^{(q)}_n`: zero on the head `n < L * (M - 1)` and
clipped in magnitude to `T_q = \sqrt{\mathrm{PAPR}_d P_{tav}^{(q)}}` on the active segment. -/
noncomputable def icfTimeClip {N : ℕ} (M L : ℕ) (papr_d : ℝ)
    (s_check : Fin (L * N) → ℂ) : Fin (L * N) → ℂ :=
  let T_q := Real.sqrt (papr_d * icfTimeNonzeroAvgPower M L s_check)
  fun n ↦
    if n.1 < L * (M - 1) then 0
    else if T_q < ‖s_check n‖ then
      (T_q : ℂ) * (s_check n / (‖s_check n‖ : ℂ))
    else s_check n

theorem icfTimeClip_def {N : ℕ} (M L : ℕ) (papr_d : ℝ) (s_check : Fin (L * N) → ℂ) :
    icfTimeClip M L papr_d s_check =
      let T_q := Real.sqrt (papr_d * icfTimeNonzeroAvgPower M L s_check)
      fun n : Fin (L * N) ↦
        if n.1 < L * (M - 1) then 0
        else if T_q < ‖s_check n‖ then
          (T_q : ℂ) * (s_check n / (‖s_check n‖ : ℂ))
        else s_check n :=
  rfl

@[simp]
theorem icfTimeClip_apply {N : ℕ} (M L : ℕ) (papr_d : ℝ) (s_check : Fin (L * N) → ℂ)
    (n : Fin (L * N)) :
    icfTimeClip M L papr_d s_check n =
      if n.1 < L * (M - 1) then 0
      else if Real.sqrt (papr_d * icfTimeNonzeroAvgPower M L s_check) < ‖s_check n‖ then
        (Real.sqrt (papr_d * icfTimeNonzeroAvgPower M L s_check) : ℂ) *
          (s_check n / (‖s_check n‖ : ℂ))
      else s_check n :=
  rfl

/-- Time-domain clipping preserves the zero-head property `n < L * (M - 1)`. -/
theorem icfTimeClip_zero_head {N : ℕ} (M L : ℕ) (papr_d : ℝ) (s_check : Fin (L * N) → ℂ)
    (n : Fin (L * N)) (hn : n.1 < L * (M - 1)) :
    icfTimeClip M L papr_d s_check n = 0 := by
  rw [icfTimeClip_apply, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Every sample of `icfTimeClip` is bounded in magnitude by both `‖s_check n‖` and the clipping
threshold `T_q = \sqrt{\mathrm{PAPR}_d P_{tav}^{(q)}}`. -/
theorem norm_icfTimeClip_le {N : ℕ} (M L : ℕ) {papr_d : ℝ} (hpapr : 0 ≤ papr_d)
    (s_check : Fin (L * N) → ℂ) (n : Fin (L * N)) :
    ‖icfTimeClip M L papr_d s_check n‖ ≤
      min ‖s_check n‖ (Real.sqrt (papr_d * icfTimeNonzeroAvgPower M L s_check)) := by
  have _ := mul_nonneg hpapr (icfTimeNonzeroAvgPower_nonneg M L s_check)
  set T_q := Real.sqrt (papr_d * icfTimeNonzeroAvgPower M L s_check)
  have hT0 : 0 ≤ T_q := Real.sqrt_nonneg _
  rw [icfTimeClip_apply]
  split_ifs with hhead hclip
  · rw [norm_zero]
    exact le_min (norm_nonneg _) hT0
  · have hsn_pos : 0 < ‖s_check n‖ := lt_of_le_of_lt hT0 hclip
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hT0,
      Real.norm_of_nonneg hsn_pos.le, div_self hsn_pos.ne', mul_one]
    exact le_min hclip.le le_rfl
  · exact le_min le_rfl (le_of_not_gt hclip)

/-- Frequency-domain in-band rectangular filter extracting the `N` active subcarriers
`0 ≤ i < N` from an `L N`-point spectrum. -/
def icfFreqFilter {N : ℕ} (L : ℕ) [NeZero L] (S_tilde : Fin (L * N) → ℂ) : Fin N → ℂ :=
  fun i ↦ S_tilde ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left N (NeZero.pos L))⟩

theorem icfFreqFilter_def {N : ℕ} (L : ℕ) [NeZero L] (S_tilde : Fin (L * N) → ℂ) :
    icfFreqFilter L S_tilde =
      fun i : Fin N ↦
        S_tilde ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left N (NeZero.pos L))⟩ :=
  rfl

@[simp]
theorem icfFreqFilter_apply {N : ℕ} (L : ℕ) [NeZero L] (S_tilde : Fin (L * N) → ℂ) (i : Fin N) :
    icfFreqFilter L S_tilde i =
      S_tilde ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left N (NeZero.pos L))⟩ :=
  rfl

/-- Average in-band frequency power
`P_{fav}^{(q)} = \frac{1}{N} \sum_{i=0}^{N-1} \|\check{S}_i\|^2`. -/
noncomputable def icfFreqAvgPower {N : ℕ} (S_check : Fin N → ℂ) : ℝ :=
  (∑ i : Fin N, ‖S_check i‖ ^ 2) / (N : ℝ)

theorem icfFreqAvgPower_def {N : ℕ} (S_check : Fin N → ℂ) :
    icfFreqAvgPower S_check = (∑ i : Fin N, ‖S_check i‖ ^ 2) / (N : ℝ) :=
  rfl

theorem icfFreqAvgPower_nonneg {N : ℕ} (S_check : Fin N → ℂ) :
    0 ≤ icfFreqAvgPower S_check := by
  rw [icfFreqAvgPower_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Two-sided frequency-domain amplitude clipping constraining `\|S^{(q+1)}_i\|` to the band
`[\sqrt{P_{fav}^{(q)}}(1 - G_f), \sqrt{P_{fav}^{(q)}}(1 + G_f)]`. -/
noncomputable def icfFreqClip {N : ℕ} (G_f : ℝ) (S_check : Fin N → ℂ) : Fin N → ℂ :=
  let P_fav := icfFreqAvgPower S_check
  let hi := Real.sqrt P_fav * (1 + G_f)
  let lo := Real.sqrt P_fav * (1 - G_f)
  fun i ↦
    if hi < ‖S_check i‖ then (hi : ℂ) * (S_check i / (‖S_check i‖ : ℂ))
    else if ‖S_check i‖ < lo then (lo : ℂ) * (S_check i / (‖S_check i‖ : ℂ))
    else S_check i

theorem icfFreqClip_def {N : ℕ} (G_f : ℝ) (S_check : Fin N → ℂ) :
    icfFreqClip G_f S_check =
      let P_fav := icfFreqAvgPower S_check
      let hi := Real.sqrt P_fav * (1 + G_f)
      let lo := Real.sqrt P_fav * (1 - G_f)
      fun i : Fin N ↦
        if hi < ‖S_check i‖ then (hi : ℂ) * (S_check i / (‖S_check i‖ : ℂ))
        else if ‖S_check i‖ < lo then (lo : ℂ) * (S_check i / (‖S_check i‖ : ℂ))
        else S_check i :=
  rfl

@[simp]
theorem icfFreqClip_apply {N : ℕ} (G_f : ℝ) (S_check : Fin N → ℂ) (i : Fin N) :
    icfFreqClip G_f S_check i =
      if Real.sqrt (icfFreqAvgPower S_check) * (1 + G_f) < ‖S_check i‖ then
        ((Real.sqrt (icfFreqAvgPower S_check) * (1 + G_f) : ℝ) : ℂ) *
          (S_check i / (‖S_check i‖ : ℂ))
      else if ‖S_check i‖ < Real.sqrt (icfFreqAvgPower S_check) * (1 - G_f) then
        ((Real.sqrt (icfFreqAvgPower S_check) * (1 - G_f) : ℝ) : ℂ) *
          (S_check i / (‖S_check i‖ : ℂ))
      else S_check i :=
  rfl

/-- For `0 ≤ G_f ≤ 1` and any non-zero in-band component `S_check i ≠ 0`, two-sided frequency
clipping places `‖icfFreqClip G_f S_check i‖` inside the amplitude interval
`[\sqrt{P_{fav}}(1 - G_f), \sqrt{P_{fav}}(1 + G_f)]`. -/
theorem norm_icfFreqClip_mem_Icc {N : ℕ} {G_f : ℝ} (hGf0 : 0 ≤ G_f) (hGf1 : G_f ≤ 1)
    {S_check : Fin N → ℂ} {i : Fin N} (hi_nz : S_check i ≠ 0) :
    Real.sqrt (icfFreqAvgPower S_check) * (1 - G_f) ≤ ‖icfFreqClip G_f S_check i‖ ∧
      ‖icfFreqClip G_f S_check i‖ ≤ Real.sqrt (icfFreqAvgPower S_check) * (1 + G_f) := by
  set sqP := Real.sqrt (icfFreqAvgPower S_check)
  have hsqP : 0 ≤ sqP := Real.sqrt_nonneg _
  have hlo0 : 0 ≤ sqP * (1 - G_f) := mul_nonneg hsqP (sub_nonneg.mpr hGf1)
  have hhi0 : 0 ≤ sqP * (1 + G_f) := mul_nonneg hsqP (by linarith)
  have hlo_le_hi : sqP * (1 - G_f) ≤ sqP * (1 + G_f) :=
    mul_le_mul_of_nonneg_left (by linarith) hsqP
  have hnorm_pos : 0 < ‖S_check i‖ := norm_pos_iff.mpr hi_nz
  rw [icfFreqClip_apply]
  split_ifs with hgt hlt
  · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hhi0,
      Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne', mul_one]
    exact ⟨hlo_le_hi, le_rfl⟩
  · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hlo0,
      Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne', mul_one]
    exact ⟨le_rfl, hlo_le_hi⟩
  · exact ⟨le_of_not_gt hlt, le_of_not_gt hgt⟩

/-- Single iteration `S^{(q)} \mapsto S^{(q+1)}` of the ICF algorithm: `L N`-point IFFT,
time-domain zero-head projection and PAPR clipping, `L N`-point FFT, in-band filtering, and
two-sided frequency-domain amplitude clipping. -/
noncomputable def icfStep {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (S : Fin N → ℂ) : Fin N → ℂ :=
  let s_tilde := oversampledOFDMSeq L S
  let s_check := icfTimeFilter M L s_tilde
  let s_hat := icfTimeClip M L papr_d s_check
  let S_tilde := dftMatrix (L * N) *ᵥ s_hat
  let S_check := icfFreqFilter L S_tilde
  icfFreqClip G_f S_check

theorem icfStep_def {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ) (S : Fin N → ℂ) :
    icfStep M L papr_d G_f S =
      icfFreqClip G_f
        (icfFreqFilter L
          (dftMatrix (L * N) *ᵥ
            icfTimeClip M L papr_d (icfTimeFilter M L (oversampledOFDMSeq L S)))) :=
  rfl

/-- `Q`-iteration ICF sequence `S^{(Q)}` obtained by iterating `icfStep` `Q` times from `S₀`. -/
noncomputable def icfIterate {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ) : Fin N → ℂ :=
  (icfStep M L papr_d G_f)^[Q] S₀

theorem icfIterate_def {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ) :
    icfIterate M L papr_d G_f Q S₀ = (icfStep M L papr_d G_f)^[Q] S₀ :=
  rfl

@[simp]
theorem icfIterate_zero {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ) (S₀ : Fin N → ℂ) :
    icfIterate M L papr_d G_f 0 S₀ = S₀ :=
  rfl

theorem icfIterate_succ {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ) :
    icfIterate M L papr_d G_f (Q + 1) S₀ =
      icfStep M L papr_d G_f (icfIterate M L papr_d G_f Q S₀) :=
  Function.iterate_succ_apply' (icfStep M L papr_d G_f) Q S₀

end ICFIteration

section PostSynthesis

/-- Post-iteration `N`-point time-domain zero-head filter `\check{s}_n = \tilde{s}_n \tilde{h}(n)`,
zeroing indices `0 ≤ n < M - 1`. -/
def icfPostFilter {N : ℕ} (M : ℕ) (s_tilde : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ if n.1 < M - 1 then 0 else s_tilde n

theorem icfPostFilter_def {N : ℕ} (M : ℕ) (s_tilde : Fin N → ℂ) :
    icfPostFilter M s_tilde = fun n : Fin N ↦ if n.1 < M - 1 then 0 else s_tilde n :=
  rfl

@[simp]
theorem icfPostFilter_apply {N : ℕ} (M : ℕ) (s_tilde : Fin N → ℂ) (n : Fin N) :
    icfPostFilter M s_tilde n = if n.1 < M - 1 then 0 else s_tilde n :=
  rfl

/-- Active-segment energy `\sum_{k=M-1}^{N-1} \|\check{s}_k\|^2` after post-iteration filtering. -/
noncomputable def icfPostEnergy {N : ℕ} (M : ℕ) (s_check : Fin N → ℂ) : ℝ :=
  ∑ k : Fin N, if M - 1 ≤ k.1 then ‖s_check k‖ ^ 2 else 0

theorem icfPostEnergy_def {N : ℕ} (M : ℕ) (s_check : Fin N → ℂ) :
    icfPostEnergy M s_check = ∑ k : Fin N, if M - 1 ≤ k.1 then ‖s_check k‖ ^ 2 else 0 :=
  rfl

private theorem sum_norm_sq_icfPostFilter_eq_icfPostEnergy {N : ℕ} (M : ℕ) (s_tilde : Fin N → ℂ) :
    ∑ k : Fin N, ‖icfPostFilter M s_tilde k‖ ^ 2 = icfPostEnergy M (icfPostFilter M s_tilde) := by
  rw [icfPostEnergy_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : M - 1 ≤ k.1
  · simp [hk]
  · have hlt : k.1 < M - 1 := Nat.lt_of_not_ge hk
    simp [hk, hlt]

/-- Synthesized time-domain arbitrary-length OFDM sequence `s` obtained from `S^{(Q)}` via
`N`-point IFFT, zero-head filtering `\tilde{h}`, and unit-energy normalization. -/
noncomputable def icfDesignTimeSeq {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ) : Fin N → ℂ :=
  let s_tilde := ofdmDiscreteSeq (icfIterate M L papr_d G_f Q S₀)
  let s_check := icfPostFilter M s_tilde
  let denom := Real.sqrt (icfPostEnergy M s_check)
  fun n ↦ s_check n / (denom : ℂ)

theorem icfDesignTimeSeq_def {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ) :
    icfDesignTimeSeq M L papr_d G_f Q S₀ =
      let s_tilde := ofdmDiscreteSeq (icfIterate M L papr_d G_f Q S₀)
      let s_check := icfPostFilter M s_tilde
      let denom := Real.sqrt (icfPostEnergy M s_check)
      fun n : Fin N ↦ s_check n / (denom : ℂ) :=
  rfl

/-- Synthesized frequency-domain subcarrier weight vector `S = F_N s` corresponding to the
designed zero-head time-domain sequence `icfDesignTimeSeq`. -/
noncomputable def icfDesignFreqSeq {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ) : Fin N → ℂ :=
  dftMatrix N *ᵥ icfDesignTimeSeq M L papr_d G_f Q S₀

theorem icfDesignFreqSeq_def {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ) :
    icfDesignFreqSeq M L papr_d G_f Q S₀ =
      dftMatrix N *ᵥ icfDesignTimeSeq M L papr_d G_f Q S₀ :=
  rfl

/-- The synthesized time-domain sequence `icfDesignTimeSeq` satisfies the zero-head condition
`HasZeroHead M`, ensuring IRCI-free range reconstruction. -/
theorem icfDesignTimeSeq_hasZeroHead {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ) :
    HasZeroHead M (icfDesignTimeSeq M L papr_d G_f Q S₀) := by
  rw [hasZeroHead_def]
  intro n hn
  rw [icfDesignTimeSeq_def]
  dsimp only
  rw [icfPostFilter_apply, ite_eq_left_iff.mpr fun h ↦ absurd hn h, zero_div]

/-- Under non-vanishing post-filter active energy, the synthesized time-domain sequence
`icfDesignTimeSeq` has unit total energy `\sum_{n=0}^{N-1} \|s_n\|^2 = 1`. -/
theorem icfDesignTimeSeq_energy_eq_one {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ)
    (hpos : 0 < icfPostEnergy M
      (icfPostFilter M (ofdmDiscreteSeq (icfIterate M L papr_d G_f Q S₀)))) :
    ∑ n : Fin N, ‖icfDesignTimeSeq M L papr_d G_f Q S₀ n‖ ^ 2 = 1 := by
  set s_tilde := ofdmDiscreteSeq (icfIterate M L papr_d G_f Q S₀)
  set s_check := icfPostFilter M s_tilde
  set E := icfPostEnergy M s_check
  have hE_pos : 0 < E := hpos
  have hsqrt_pos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE_pos
  have hsqrt_sq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE_pos.le
  calc
    ∑ n : Fin N, ‖icfDesignTimeSeq M L papr_d G_f Q S₀ n‖ ^ 2
        = ∑ n : Fin N, ‖s_check n‖ ^ 2 / E := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [icfDesignTimeSeq_def]
          dsimp only
          rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hsqrt_sq]
    _ = (∑ n : Fin N, ‖s_check n‖ ^ 2) / E := (Finset.sum_div _ _ _).symm
    _ = E / E := by rw [sum_norm_sq_icfPostFilter_eq_icfPostEnergy]
    _ = 1 := div_self hE_pos.ne'

/-- Under non-vanishing post-filter active energy, the synthesized frequency-domain weight vector
`icfDesignFreqSeq` has unit energy `\sum_{i=0}^{N-1} \|S_i\|^2 = 1` and its `N`-point inverse
DFT recovers `icfDesignTimeSeq`. -/
theorem icfDesignFreqSeq_energy_eq_one {N : ℕ} (M L : ℕ) [NeZero L] (papr_d G_f : ℝ)
    (Q : ℕ) (S₀ : Fin N → ℂ)
    (hpos : 0 < icfPostEnergy M
      (icfPostFilter M (ofdmDiscreteSeq (icfIterate M L papr_d G_f Q S₀)))) :
    (∑ i : Fin N, ‖icfDesignFreqSeq M L papr_d G_f Q S₀ i‖ ^ 2 = 1) ∧
      ofdmDiscreteSeq (icfDesignFreqSeq M L papr_d G_f Q S₀) =
        icfDesignTimeSeq M L papr_d G_f Q S₀ := by
  have : NeZero N := ⟨by
    rintro rfl
    simp [icfPostEnergy_def] at hpos⟩
  have htime : ∑ n : Fin N, ‖icfDesignTimeSeq M L papr_d G_f Q S₀ n‖ ^ 2 = 1 :=
    icfDesignTimeSeq_energy_eq_one M L papr_d G_f Q S₀ hpos
  refine ⟨?_, ?_⟩
  · rw [icfDesignFreqSeq_def, sum_norm_sq_dftMatrix_mulVec, htime]
  · rw [ofdmDiscreteSeq_def, icfDesignFreqSeq_def, Matrix.mulVec_mulVec,
      dftMatrix_conjTranspose_mul_self N, Matrix.one_mulVec]

/-- End-to-end arbitrary-length OFDM SAR synthesis theorem: when `1 ≤ M ≤ N` and the ICF
designed sequence `(s, S)` has positive active energy and non-vanishing frequency bins, the
transmitted sequence of length `N - M + 1` carries unit energy with zero redundancy, achieves
exact noiseless IRCI-free range reconstruction `\hat{d}_m = \sqrt{N} d_m`, and has SNR
degradation factor `\xi \in (0, 1]`. -/
theorem icfDesign_end_to_end_irci_free {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (L : ℕ) [NeZero L] (papr_d G_f : ℝ) (Q : ℕ) (S₀ : Fin N → ℂ)
    (hpos : 0 < icfPostEnergy M
      (icfPostFilter M (ofdmDiscreteSeq (icfIterate M L papr_d G_f Q S₀))))
    (hSnz : ∀ i : Fin N, icfDesignFreqSeq M L papr_d G_f Q S₀ i ≠ 0) :
    let s := icfDesignTimeSeq M L papr_d G_f Q S₀
    let S := icfDesignFreqSeq M L papr_d G_f Q S₀
    (∑ c : Fin (N - M + 1), ‖transmittedSeq M hM1 hMN s c‖ ^ 2 = 1) ∧
    (∀ (d : Fin M → ℂ) (m : Fin M),
      reconstructedRCS hM1 hMN (receivedWindow d s 0) s ⟨m.1, by omega⟩ =
        (Real.sqrt N : ℂ) * d m) ∧
    snrDegradationFactor S ∈ Set.Ioc 0 1 := by
  dsimp only
  set s := icfDesignTimeSeq M L papr_d G_f Q S₀
  set S := icfDesignFreqSeq M L papr_d G_f Q S₀
  have hzh : HasZeroHead M s := icfDesignTimeSeq_hasZeroHead M L papr_d G_f Q S₀
  obtain ⟨hS_energy, hs_eq⟩ := icfDesignFreqSeq_energy_eq_one M L papr_d G_f Q S₀ hpos
  refine ⟨?_, ?_, ?_⟩
  · exact transmittedSeq_energy_eq_one hM1 hMN hs_eq.symm hzh hS_energy
  · intro d m
    exact reconstructedRCS_noiseless hM1 hMN hs_eq.symm hzh hSnz d rfl m
  · exact snrDegradationFactor_mem_Ioc hS_energy hSnz

end PostSynthesis

end Papers.arxiv_1312_2267
