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

public import Papers.arxiv_1312_2267.SignalModel

/-!
# IRCI-Free Range Reconstruction for Arbitrary-Length OFDM SAR

Formalizes Section III.B (`paper.tex`, eqs. (8)–(16)) of Zhang, Xia, and Kong (`arXiv:1312.2267v1`),
developing the banded Toeplitz channel matrix formulation, cyclic-shift DFT diagonalization,
frequency-domain zero-forcing range channel estimation, exact IRCI-free range profile and azimuth
RCS reconstruction, and zero transmitted energy redundancy under Parseval's identity.

## Main declarations

* `Papers.«arxiv-1312.2267».rangeToeplitzMatrix`: the `N × (N - M + 1)` banded Toeplitz range
  channel matrix `\mathbf{H}` (eq. (9)).
* `Papers.«arxiv-1312.2267».receivedWindow_eq_mulVec`: matrix-vector received window model
  `\mathbf{u} = \mathbf{H}\mathbf{s}_t + \mathbf{w}` (eq. (8)).
* `Papers.«arxiv-1312.2267».zeroPaddedTransmittedSeq_eq_cyclicShift`,
  `Papers.«arxiv-1312.2267».dft_zeroPaddedTransmittedSeq`: cyclic-shift representation of
  `[\mathbf{s}_t^T, \mathbf{0}^T]^T` and its DFT `S'_i = S_i \exp(j 2\pi i (M - 1) / N)`
  (eq. (11)).
* `Papers.«arxiv-1312.2267».zeroPaddedRCS`, `Papers.«arxiv-1312.2267».dft_zeroPaddedRCS_eq`,
  `Papers.«arxiv-1312.2267».dft_receivedWindow`: zero-padded range profile `\boldsymbol{\gamma}`
  (eq. (14)), its DFT relation to `D_i` (eq. (12)), and frequency-domain received signal
  `U_i = D_i S'_i + W_i` (eq. (10)).
* `Papers.«arxiv-1312.2267».rangeChannelEst`, `Papers.«arxiv-1312.2267».reconstructedRCS`,
  `Papers.«arxiv-1312.2267».reconstructedAzimuthRCS`: frequency-domain range channel estimate
  `\hat{D}_i` (eq. (13)), reconstructed azimuth-weighted RCS `\hat{d}_m` (eq. (15)), and
  reconstructed RCS `\hat{g}_m`.
* `Papers.«arxiv-1312.2267».reconstructedRCS_eq`,
  `Papers.«arxiv-1312.2267».reconstructedRCS_noiseless`,
  `Papers.«arxiv-1312.2267».reconstructedAzimuthRCS_noiseless`: closed-form noise decomposition
  (eq. (16)) and exact IRCI-free recovery in the noiseless regime.
* `Papers.«arxiv-1312.2267».transmittedSeq_energy_eq_one`: unit transmitted energy conservation
  `\sum_{c=0}^{N-M} |s_{t,c}|^2 = 1` without cyclic-prefix energy redundancy.

## Source correspondence

* Matrix-vector received signal model (`paper.tex`, Section III.B, eqs. (8)–(9)).
* Frequency-domain received signal, cyclic shift, and range channel transfer function
  (`paper.tex`, Section III.B, eqs. (10)–(12)).
* Range channel estimation, zero-padded RCS vector, and IFFT reconstruction
  (`paper.tex`, Section III.B, eqs. (13)–(16)).
-/

@[expose] public section

namespace Papers.arxiv_1312_2267

open Complex Finset Matrix

section ToeplitzChannel

/-- The `N × (N - M + 1)` banded lower-triangular Toeplitz channel matrix `\mathbf{H}` whose
`(n, c)` entry is `d_{n - c}` when `0 ≤ n - c < M` and `0` otherwise. -/
def rangeToeplitzMatrix {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N) (d : Fin M → ℂ) :
    Matrix (Fin N) (Fin (N - M + 1)) ℂ :=
  Matrix.of fun (n : Fin N) (c : Fin (N - M + 1)) ↦
    if h : c.1 ≤ n.1 ∧ n.1 - c.1 < M then
      d ⟨n.1 - c.1, by have := hM1; have := hMN; exact h.2⟩
    else 0

theorem rangeToeplitzMatrix_def {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N) (d : Fin M → ℂ) :
    rangeToeplitzMatrix hM1 hMN d = Matrix.of fun (n : Fin N) (c : Fin (N - M + 1)) ↦
      if h : c.1 ≤ n.1 ∧ n.1 - c.1 < M then
        d ⟨n.1 - c.1, by have := hM1; have := hMN; exact h.2⟩
      else 0 :=
  rfl

@[simp]
theorem rangeToeplitzMatrix_apply {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N) (d : Fin M → ℂ)
    (n : Fin N) (c : Fin (N - M + 1)) :
    rangeToeplitzMatrix hM1 hMN d n c =
      if h : c.1 ≤ n.1 ∧ n.1 - c.1 < M then d ⟨n.1 - c.1, h.2⟩ else 0 :=
  rfl

/-- Matrix-vector equivalence `\mathbf{u} = \mathbf{H}\mathbf{s}_t + \mathbf{w}` for the
shifted `N`-sample receiver window `receivedWindow d s w` when `1 ≤ M ≤ N` and
`HasZeroHead M s`. -/
theorem receivedWindow_eq_mulVec {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (d : Fin M → ℂ) {s : Fin N → ℂ} (hzh : HasZeroHead M s) (w : Fin N → ℂ) :
    receivedWindow d s w = rangeToeplitzMatrix hM1 hMN d *ᵥ transmittedSeq M hM1 hMN s + w := by
  ext n
  simp only [receivedWindow_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    rangeToeplitzMatrix_apply, transmittedSeq_apply]
  congr 1
  simp_rw [zeroExtendInt_ofdmExtendedSeq_eq_of_hasZeroHead hM1 hMN hzh]
  have hcast_idx (m : Fin M) :
      ((n.1 : ℤ) - (m.1 : ℤ) + ((M - 1 : ℕ) : ℤ)) = ((n.1 + (M - 1) - m.1 : ℕ) : ℤ) := by
    have hm := m.2
    omega
  simp_rw [hcast_idx, zeroExtendInt_ofNat]
  have hleft_filter :
      (∑ m : Fin M,
          d m * if hN : n.1 + (M - 1) - m.1 < N then s ⟨n.1 + (M - 1) - m.1, hN⟩ else 0) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 ≤ n.1 ∧ n.1 + (M - 1) - m.1 < N),
          if hN : n.1 + (M - 1) - m.1 < N then d m * s ⟨n.1 + (M - 1) - m.1, hN⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hcond : m.1 ≤ n.1 ∧ n.1 + (M - 1) - m.1 < N
    · simp [hcond]
    · simp only [hcond, ↓reduceIte]
      by_cases hN : n.1 + (M - 1) - m.1 < N
      · have hmn : ¬ (m.1 ≤ n.1) := fun hle ↦ hcond ⟨hle, hN⟩
        have hhead : n.1 + (M - 1) - m.1 < M - 1 := by omega
        simp [hN, hzh ⟨n.1 + (M - 1) - m.1, hN⟩ hhead]
      · simp [hN]
  have hright_filter :
      (∑ c : Fin (N - M + 1),
          (if h : c.1 ≤ n.1 ∧ n.1 - c.1 < M then d ⟨n.1 - c.1, h.2⟩ else 0) *
            s ⟨M - 1 + c.1, by have hc := c.2; omega⟩) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin (N - M + 1) ↦ c.1 ≤ n.1 ∧ n.1 - c.1 < M),
          if h : c.1 ≤ n.1 ∧ n.1 - c.1 < M then
            d ⟨n.1 - c.1, h.2⟩ * s ⟨M - 1 + c.1, by have hc := c.2; omega⟩
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  rw [hleft_filter, hright_filter]
  symm
  refine Finset.sum_bij
    (fun (c : Fin (N - M + 1)) (hc : c ∈ Finset.univ.filter _) ↦
      (⟨n.1 - c.1, (Finset.mem_filter.mp hc).2.2⟩ : Fin M))
    ?_ ?_ ?_ ?_
  · intro c hc
    have hcond := (Finset.mem_filter.mp hc).2
    have hc2 := c.2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 := (Finset.mem_filter.mp hc₁).2.1
    have h2 := (Finset.mem_filter.mp hc₂).2.1
    have hval : n.1 - c₁.1 = n.1 - c₂.1 := congr_arg Fin.val heq
    ext
    omega
  · intro m hm
    have hcond := (Finset.mem_filter.mp hm).2
    have hm2 := m.2
    refine ⟨⟨n.1 - m.1, by omega⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · ext
      dsimp only
      omega
  · intro c hc
    have hcond := (Finset.mem_filter.mp hc).2
    have hN : n.1 + (M - 1) - (n.1 - c.1) < N := by
      have hc2 := c.2
      omega
    simp only [hcond, hN, ↓reduceDIte]
    exact congr_arg (fun idx : Fin N ↦ d ⟨n.1 - c.1, hcond.2⟩ * s idx)
      (Fin.ext (by dsimp only; omega))

end ToeplitzChannel

section CyclicShiftAndDFT

/-- Under `1 ≤ M ≤ N` and `HasZeroHead M s`, the zero-padded transmitted vector
`[\mathbf{s}_t^T, \mathbf{0}^T]^T` coincides with the cyclic shift
`n \mapsto s((n + M - 1) mod N)`. -/
theorem zeroPaddedTransmittedSeq_eq_cyclicShift {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {s : Fin N → ℂ} (hzh : HasZeroHead M s) (n : Fin N) :
    zeroPaddedTransmittedSeq M hM1 hMN s n =
      s ⟨(n.1 + (M - 1)) % N, Nat.mod_lt _ (by omega)⟩ := by
  rw [zeroPaddedTransmittedSeq_apply]
  split_ifs with hlt
  · rw [transmittedSeq_apply]
    congr 1
    ext
    dsimp only
    have hsum_lt : n.1 + (M - 1) < N := by omega
    rw [Nat.mod_eq_of_lt hsum_lt]
    omega
  · symm
    apply hzh
    dsimp only
    have hn := n.2
    have hge : N ≤ n.1 + (M - 1) := by omega
    have hsub_lt : n.1 + (M - 1) - N < M - 1 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    exact hsub_lt

/-- Right-inverse property `dftMatrix N * (dftMatrix N)ᴴ = 1` for `N ≠ 0`. -/
theorem dftMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    dftMatrix N * (dftMatrix N)ᴴ = 1 :=
  mul_eq_one_comm.mp (dftMatrix_conjTranspose_mul_self N)

/-- Applying the `N`-point DFT `dftMatrix N` to `ofdmDiscreteSeq S` recovers `S`. -/
@[simp]
theorem dftMatrix_mulVec_ofdmDiscreteSeq {N : ℕ} [NeZero N] (S : Fin N → ℂ) :
    dftMatrix N *ᵥ ofdmDiscreteSeq S = S := by
  rw [ofdmDiscreteSeq_def, Matrix.mulVec_mulVec, dftMatrix_mul_conjTranspose_self,
    Matrix.one_mulVec]

/-- DFT of a cyclic left-shift `n \mapsto x((n + k) mod N)` acquires the linear phase factor
`\exp(j 2\pi i k / N)`. -/
private lemma dftMatrix_mulVec_cyclicShift {N : ℕ} [NeZero N] (x : Fin N → ℂ) (k : ℕ)
    (hk : k < N) (i : Fin N) :
    (dftMatrix N *ᵥ fun n : Fin N ↦ x ⟨(n.1 + k) % N, Nat.mod_lt _ (NeZero.pos N)⟩) i =
      (dftMatrix N *ᵥ x) i *
        Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ)) := by
  have hNpos : 0 < N := NeZero.pos N
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let σ : Fin N ≃ Fin N :=
    { toFun := fun n ↦ ⟨(n.1 + k) % N, Nat.mod_lt _ hNpos⟩
      invFun := fun r ↦ ⟨(r.1 + (N - k)) % N, Nat.mod_lt _ hNpos⟩
      left_inv := fun n ↦ by
        ext
        dsimp only
        have hn := n.2
        rw [Nat.mod_add_mod, show n.1 + k + (N - k) = n.1 + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hn]
      right_inv := fun r ↦ by
        ext
        dsimp only
        have hr := r.2
        rw [Nat.mod_add_mod, show r.1 + (N - k) + k = r.1 + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr] }
  simp only [Matrix.mulVec, dotProduct]
  have hreindex :
      (∑ n : Fin N, dftMatrix N i n * x (σ n)) = ∑ r : Fin N, dftMatrix N i (σ.symm r) * x r :=
    Fintype.sum_equiv σ (fun n ↦ dftMatrix N i n * x (σ n))
      (fun r ↦ dftMatrix N i (σ.symm r) * x r) (fun n ↦ by simp)
  change (∑ n : Fin N, dftMatrix N i n * x (σ n)) = _
  rw [hreindex, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hphase :
      dftMatrix N i (σ.symm r) =
        dftMatrix N i r * Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ)) := by
    simp only [dftMatrix_apply, σ, Equiv.coe_fn_symm_mk]
    have hexp :
        Complex.exp
            (-2 * Real.pi * Complex.I * (i : ℂ) * (((r.1 + (N - k)) % N : ℕ) : ℂ) / (N : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (r.1 : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ)) := by
      have hr := r.2
      by_cases hlt : r.1 + (N - k) < N
      · have hmod : ((r.1 + (N - k)) % N : ℕ) = r.1 + (N - k) := Nat.mod_eq_of_lt hlt
        have hcast : (((r.1 + (N - k)) % N : ℕ) : ℂ) = (r.1 : ℂ) + (N : ℂ) - (k : ℂ) := by
          rw [hmod]
          have hsub : ((N - k : ℕ) : ℂ) = (N : ℂ) - (k : ℂ) := Nat.cast_sub (by omega)
          push_cast
          rw [hsub]
          ring
        rw [hcast]
        have heq :
            -2 * Real.pi * Complex.I * (i : ℂ) * ((r.1 : ℂ) + (N : ℂ) - (k : ℂ)) / (N : ℂ) =
              (-2 * Real.pi * Complex.I * (i : ℂ) * (r.1 : ℂ) / (N : ℂ) +
                2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ)) +
                ((-(i.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hNne]
          ring
        rw [← Complex.exp_add, heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · have hge : N ≤ r.1 + (N - k) := by omega
        have hsub_lt : r.1 + (N - k) - N < N := by omega
        have hmod : ((r.1 + (N - k)) % N : ℕ) = r.1 + (N - k) - N := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
        have hcast : (((r.1 + (N - k)) % N : ℕ) : ℂ) = (r.1 : ℂ) - (k : ℂ) := by
          rw [hmod]
          have hsub1 : ((r.1 + (N - k) - N : ℕ) : ℂ) = ((r.1 + (N - k) : ℕ) : ℂ) - (N : ℂ) :=
            Nat.cast_sub hge
          have hsub2 : ((N - k : ℕ) : ℂ) = (N : ℂ) - (k : ℂ) := Nat.cast_sub (by omega)
          rw [hsub1]
          push_cast
          rw [hsub2]
          ring
        rw [← Complex.exp_add]
        congr 1
        rw [hcast]
        field_simp [hNne]
        ring
    rw [hexp]
    ring
  rw [hphase]
  ring

/-- Frequency-domain representation of the zero-padded transmitted OFDM sequence (eq. (11)):
`S'_i = S_i \exp(j 2\pi i (M - 1) / N)`. -/
theorem dft_zeroPaddedTransmittedSeq {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {S : Fin N → ℂ} {s : Fin N → ℂ} (hs : s = ofdmDiscreteSeq S)
    (hzh : HasZeroHead M s) (i : Fin N) :
    (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i =
      S i * Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) := by
  have hvec :
      zeroPaddedTransmittedSeq M hM1 hMN s =
        fun n : Fin N ↦ s ⟨(n.1 + (M - 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ :=
    funext (zeroPaddedTransmittedSeq_eq_cyclicShift hM1 hMN hzh)
  rw [hvec, dftMatrix_mulVec_cyclicShift s (M - 1) (by omega) i, hs,
    dftMatrix_mulVec_ofdmDiscreteSeq]

/-- Non-vanishing of `S'_i` whenever all subcarrier weights `S_i` are non-zero. -/
theorem dft_zeroPaddedTransmittedSeq_ne_zero {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {S : Fin N → ℂ} {s : Fin N → ℂ} (hs : s = ofdmDiscreteSeq S)
    (hzh : HasZeroHead M s) (hS : ∀ i : Fin N, S i ≠ 0) (i : Fin N) :
    (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i ≠ 0 := by
  rw [dft_zeroPaddedTransmittedSeq hM1 hMN hs hzh i]
  exact mul_ne_zero (hS i) (Complex.exp_ne_zero _)

end CyclicShiftAndDFT

section RangeFrequencyResponse

/-- Zero-padded range profile vector `\boldsymbol{\gamma} = [d_0, \ldots, d_{M-1}, 0, \ldots, 0]^T`
of length `N` (eq. (14)). -/
def zeroPaddedRCS {N M : ℕ} (hMN : M ≤ N) (d : Fin M → ℂ) : Fin N → ℂ :=
  fun n ↦ if h : n.1 < M then d ⟨n.1, by have := hMN; exact h⟩ else 0

theorem zeroPaddedRCS_def {N M : ℕ} (hMN : M ≤ N) (d : Fin M → ℂ) :
    zeroPaddedRCS hMN d = fun n : Fin N ↦ if h : n.1 < M then d ⟨n.1, h⟩ else 0 :=
  rfl

@[simp]
theorem zeroPaddedRCS_apply {N M : ℕ} (hMN : M ≤ N) (d : Fin M → ℂ) (n : Fin N) :
    zeroPaddedRCS hMN d n = if h : n.1 < M then d ⟨n.1, h⟩ else 0 :=
  rfl

/-- Equivalence between the scaled `N`-point DFT `\sqrt{N} (F_N \boldsymbol{\gamma})_i` and the
range channel frequency response `D_i = \sum_{m=0}^{M-1} d_m \exp(-j 2\pi m i / N)`
(eqs. (12) and (14)). -/
theorem dft_zeroPaddedRCS_eq {N M : ℕ} [NeZero N] (hMN : M ≤ N) (d : Fin M → ℂ) (i : Fin N) :
    (Real.sqrt N : ℂ) * (dftMatrix N *ᵥ zeroPaddedRCS hMN d) i =
      ∑ m : Fin M, d m * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (i : ℂ) / (N : ℂ)) := by
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  simp only [Matrix.mulVec, dotProduct, dftMatrix_apply, zeroPaddedRCS_apply]
  rw [Finset.mul_sum]
  have hrewrite :
      (∑ n : Fin N,
        (Real.sqrt N : ℂ) *
          (((Real.sqrt N : ℂ)⁻¹) *
              Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (n : ℂ) / (N : ℂ)) *
            if h : n.1 < M then d ⟨n.1, h⟩ else 0)) =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 < M),
        if h : n.1 < M then
          d ⟨n.1, h⟩ * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / (N : ℂ))
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hlt
    · calc
        (Real.sqrt N : ℂ) *
            (((Real.sqrt N : ℂ)⁻¹) *
                Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (n : ℂ) / (N : ℂ)) *
              d ⟨n.1, hlt⟩)
        _ = ((Real.sqrt N : ℂ) * ((Real.sqrt N : ℂ)⁻¹)) *
              (d ⟨n.1, hlt⟩ *
                Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / (N : ℂ))) := by
            have hexp :
                -2 * Real.pi * Complex.I * (i : ℂ) * (n : ℂ) / (N : ℂ) =
                  -2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / (N : ℂ) := by ring
            rw [hexp]
            ring
        _ = d ⟨n.1, hlt⟩ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (i : ℂ) / (N : ℂ)) := by
            rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
    · simp
  rw [hrewrite]
  symm
  refine Finset.sum_bij
    (fun (m : Fin M) (_ : m ∈ Finset.univ) ↦ Fin.castLE hMN m)
    ?_ ?_ ?_ ?_
  · intro m _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, m.2⟩
  · intro m₁ _ m₂ _ heq
    exact Fin.castLE_injective hMN heq
  · intro n hn
    have hlt : n.1 < M := (Finset.mem_filter.mp hn).2
    refine ⟨⟨n.1, hlt⟩, Finset.mem_univ _, ?_⟩
    ext
    rfl
  · intro m _
    simp [m.2]

/-- Circular convolution theorem for the `N`-point DFT `dftMatrix N`. -/
private lemma dftMatrix_mulVec_circConv {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (i : Fin N) :
    (dftMatrix N *ᵥ fun n : Fin N ↦
        ∑ k : Fin N, a ⟨(n.1 + N - k.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ * b k) i =
      (Real.sqrt N : ℂ) * (dftMatrix N *ᵥ a) i * (dftMatrix N *ᵥ b) i := by
  have hNpos : 0 < N := NeZero.pos N
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hNpos))
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (k : Fin N) :
      (∑ n : Fin N, dftMatrix N i n * (a ⟨(n.1 + N - k.1) % N, Nat.mod_lt _ hNpos⟩ * b k)) =
        (Real.sqrt N : ℂ) * (∑ m : Fin N, dftMatrix N i m * a m) * (dftMatrix N i k * b k) := by
    let τ : Fin N ≃ Fin N :=
      { toFun := fun n ↦ ⟨(n.1 + N - k.1) % N, Nat.mod_lt _ hNpos⟩
        invFun := fun m ↦ ⟨(m.1 + k.1) % N, Nat.mod_lt _ hNpos⟩
        left_inv := fun n ↦ by
          ext
          dsimp only
          have hn := n.2
          have hk := k.2
          have heq : n.1 + N - k.1 + k.1 = n.1 + N := by omega
          have hmod1 : (n.1 + N - k.1) % N + k.1 ≡ n.1 + N - k.1 + k.1 [MOD N] :=
            Nat.ModEq.add_right k.1 (Nat.mod_modEq _ N)
          rw [Nat.ModEq] at hmod1
          rw [hmod1, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hn]
        right_inv := fun m ↦ by
          ext
          dsimp only
          have hm := m.2
          have hk := k.2
          have hmod1 : (m.1 + k.1) % N + N - k.1 = (m.1 + k.1) % N + (N - k.1) := by omega
          have hmod2 : (m.1 + k.1) % N + (N - k.1) ≡ m.1 + k.1 + (N - k.1) [MOD N] :=
            Nat.ModEq.add_right (N - k.1) (Nat.mod_modEq _ N)
          rw [Nat.ModEq] at hmod2
          rw [hmod1, hmod2, show m.1 + k.1 + (N - k.1) = m.1 + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hm] }
    have hreindex :
        (∑ n : Fin N, dftMatrix N i n * (a (τ n) * b k)) =
          ∑ m : Fin N, dftMatrix N i (τ.symm m) * (a m * b k) :=
      Fintype.sum_equiv τ (fun n ↦ dftMatrix N i n * (a (τ n) * b k))
        (fun m ↦ dftMatrix N i (τ.symm m) * (a m * b k)) (fun n ↦ by simp)
    change (∑ n : Fin N, dftMatrix N i n * (a (τ n) * b k)) = _
    rw [hreindex, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsplit :
        dftMatrix N i (τ.symm m) =
          (Real.sqrt N : ℂ) * dftMatrix N i m * dftMatrix N i k := by
      simp only [dftMatrix_apply, τ, Equiv.coe_fn_symm_mk]
      have hexp_split :
          Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (((m.1 + k.1) % N : ℕ) : ℂ) / (N : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (m.1 : ℂ) / (N : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (k.1 : ℂ) / (N : ℂ)) := by
        have hm := m.2
        have hk := k.2
        by_cases hlt : m.1 + k.1 < N
        · have hmod : ((m.1 + k.1) % N : ℕ) = m.1 + k.1 := Nat.mod_eq_of_lt hlt
          rw [← Complex.exp_add]
          congr 1
          rw [hmod]
          push_cast
          ring
        · have hge : N ≤ m.1 + k.1 := by omega
          have hsub_lt : m.1 + k.1 - N < N := by omega
          have hmod : ((m.1 + k.1) % N : ℕ) = m.1 + k.1 - N := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
          have hcast : (((m.1 + k.1) % N : ℕ) : ℂ) = (m.1 : ℂ) + (k.1 : ℂ) - (N : ℂ) := by
            rw [hmod, Nat.cast_sub hge]
            push_cast
            ring
          rw [hcast]
          have heq :
              -2 * Real.pi * Complex.I * (i : ℂ) * ((m.1 : ℂ) + (k.1 : ℂ) - (N : ℂ)) / (N : ℂ) =
                (-2 * Real.pi * Complex.I * (i : ℂ) * (m.1 : ℂ) / (N : ℂ) +
                  -2 * Real.pi * Complex.I * (i : ℂ) * (k.1 : ℂ) / (N : ℂ)) +
                  ((i.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            field_simp [hNne]
            ring
          rw [← Complex.exp_add, heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp_split]
      calc
        ((Real.sqrt N : ℂ)⁻¹) *
            (Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (m.1 : ℂ) / (N : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (k.1 : ℂ) / (N : ℂ)))
          = ((Real.sqrt N : ℂ) * ((Real.sqrt N : ℂ)⁻¹)) * ((Real.sqrt N : ℂ)⁻¹) *
              (Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (m.1 : ℂ) / (N : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (k.1 : ℂ) / (N : ℂ))) := by
            rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
        _ = (Real.sqrt N : ℂ) *
              (((Real.sqrt N : ℂ)⁻¹) *
                Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (m.1 : ℂ) / (N : ℂ))) *
              (((Real.sqrt N : ℂ)⁻¹) *
                Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (k.1 : ℂ) / (N : ℂ))) := by
            ring
    rw [hsplit]
    ring
  simp_rw [hinner, ← Finset.mul_sum]

/-- Circular-convolution representation of the noiseless part of `receivedWindow d s w`. -/
private lemma receivedWindow_eq_circConv_add {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (d : Fin M → ℂ) {s : Fin N → ℂ} (hzh : HasZeroHead M s) (w : Fin N → ℂ) (n : Fin N) :
    receivedWindow d s w n =
      (∑ k : Fin N,
          zeroPaddedRCS hMN d ⟨(n.1 + N - k.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
            zeroPaddedTransmittedSeq M hM1 hMN s k) + w n := by
  have hmul := congr_fun (receivedWindow_eq_mulVec hM1 hMN d hzh w) n
  rw [hmul]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, rangeToeplitzMatrix_apply,
    zeroPaddedRCS_apply, zeroPaddedTransmittedSeq_apply]
  congr 1
  have hright_filter :
      (∑ k : Fin N,
          (if h : (n.1 + N - k.1) % N < M then d ⟨(n.1 + N - k.1) % N, h⟩ else 0) *
            if hk : k.1 < N - M + 1 then transmittedSeq M hM1 hMN s ⟨k.1, hk⟩ else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < N - M + 1),
          if hk : k.1 < N - M + 1 then
            (if h : (n.1 + N - k.1) % N < M then d ⟨(n.1 + N - k.1) % N, h⟩ else 0) *
              transmittedSeq M hM1 hMN s ⟨k.1, hk⟩
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [hright_filter]
  refine Finset.sum_bij
    (fun (c : Fin (N - M + 1)) (_ : c ∈ Finset.univ) ↦
      (⟨c.1, by have hc := c.2; omega⟩ : Fin N))
    ?_ ?_ ?_ ?_
  · intro c _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, c.2⟩
  · intro c₁ _ c₂ _ heq
    exact Fin.ext (congr_arg (fun x : Fin N ↦ x.1) heq)
  · intro k hk
    have hlt : k.1 < N - M + 1 := (Finset.mem_filter.mp hk).2
    refine ⟨⟨k.1, hlt⟩, Finset.mem_univ _, ?_⟩
    ext
    rfl
  · intro c _
    have hc := c.2
    simp only [hc, ↓reduceDIte]
    congr 1
    have hn := n.2
    by_cases hcn : c.1 ≤ n.1
    · have hmod : (n.1 + N - c.1) % N = n.1 - c.1 := by
        rw [show n.1 + N - c.1 = (n.1 - c.1) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases hltM : n.1 - c.1 < M
      · have hmodM : (n.1 + N - c.1) % N < M := by omega
        simp only [hcn, hltM, and_self, ↓reduceDIte, hmodM]
        congr 1
        ext
        exact hmod.symm
      · have hmodM : ¬ ((n.1 + N - c.1) % N < M) := by omega
        have hnot : ¬ (c.1 ≤ n.1 ∧ n.1 - c.1 < M) := fun h ↦ hltM h.2
        simp [hnot, hmodM]
    · have hmod : (n.1 + N - c.1) % N = n.1 + N - c.1 :=
        Nat.mod_eq_of_lt (by omega)
      have hmodM : ¬ ((n.1 + N - c.1) % N < M) := by omega
      have hnot : ¬ (c.1 ≤ n.1 ∧ n.1 - c.1 < M) := fun h ↦ hcn h.1
      simp [hnot, hmodM]

/-- Frequency-domain received signal model (eq. (10)): `U_i = D_i S'_i + W_i`. -/
theorem dft_receivedWindow {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (d : Fin M → ℂ) {s : Fin N → ℂ} (hzh : HasZeroHead M s) (w : Fin N → ℂ) (i : Fin N) :
    (dftMatrix N *ᵥ receivedWindow d s w) i =
      (∑ m : Fin M, d m * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (i : ℂ) / (N : ℂ))) *
        (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i +
      (dftMatrix N *ᵥ w) i := by
  have hvec :
      receivedWindow d s w =
        (fun n : Fin N ↦
          ∑ k : Fin N,
            zeroPaddedRCS hMN d ⟨(n.1 + N - k.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
              zeroPaddedTransmittedSeq M hM1 hMN s k) + w :=
    funext (receivedWindow_eq_circConv_add hM1 hMN d hzh w)
  rw [hvec, Matrix.mulVec_add, Pi.add_apply,
    dftMatrix_mulVec_circConv (zeroPaddedRCS hMN d) (zeroPaddedTransmittedSeq M hM1 hMN s) i,
    dft_zeroPaddedRCS_eq hMN d i]

end RangeFrequencyResponse

section RangeReconstruction

/-- Frequency-domain range channel estimate `\hat{D}_i = U_i / S'_i` (eq. (13)). -/
noncomputable def rangeChannelEst {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (u s : Fin N → ℂ) (i : Fin N) : ℂ :=
  (dftMatrix N *ᵥ u) i / (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i

theorem rangeChannelEst_def {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (u s : Fin N → ℂ) :
    rangeChannelEst hM1 hMN u s = fun i : Fin N ↦
      (dftMatrix N *ᵥ u) i / (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i :=
  rfl

@[simp]
theorem rangeChannelEst_apply {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (u s : Fin N → ℂ) (i : Fin N) :
    rangeChannelEst hM1 hMN u s i =
      (dftMatrix N *ᵥ u) i / (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i :=
  rfl

/-- Reconstructed azimuth-weighted RCS vector `\hat{\mathbf{d}} = F_N^H \hat{\mathbf{D}}`
obtained by the `N`-point IFFT (eq. (15)). -/
noncomputable def reconstructedRCS {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (u s : Fin N → ℂ) : Fin N → ℂ :=
  (dftMatrix N)ᴴ *ᵥ rangeChannelEst hM1 hMN u s

theorem reconstructedRCS_def {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (u s : Fin N → ℂ) :
    reconstructedRCS hM1 hMN u s = (dftMatrix N)ᴴ *ᵥ rangeChannelEst hM1 hMN u s :=
  rfl

@[simp]
theorem reconstructedRCS_apply {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (u s : Fin N → ℂ) (n : Fin N) :
    reconstructedRCS hM1 hMN u s n = ((dftMatrix N)ᴴ *ᵥ rangeChannelEst hM1 hMN u s) n :=
  rfl

/-- Reconstructed target RCS coefficient
`\hat{g}_m = \hat{d}_m \exp(j 4\pi f_c R_m(\eta) / c)` after azimuth phase compensation. -/
noncomputable def reconstructedAzimuthRCS (d_hat_m : ℂ) (f_c R_m c : ℝ) : ℂ :=
  d_hat_m * Complex.exp (4 * Real.pi * Complex.I * (f_c : ℂ) * (R_m : ℂ) / (c : ℂ))

theorem reconstructedAzimuthRCS_def (d_hat_m : ℂ) (f_c R_m c : ℝ) :
    reconstructedAzimuthRCS d_hat_m f_c R_m c =
      d_hat_m * Complex.exp (4 * Real.pi * Complex.I * (f_c : ℂ) * (R_m : ℂ) / (c : ℂ)) :=
  rfl

/-- Frequency-domain zero-forcing channel estimate decomposition
`\hat{D}_i = \sqrt{N} (F_N \boldsymbol{\gamma})_i + W_i / S'_i` (eq. (13)). -/
theorem rangeChannelEst_eq {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {S : Fin N → ℂ} {s : Fin N → ℂ} (hs : s = ofdmDiscreteSeq S)
    (hzh : HasZeroHead M s) (hS : ∀ i : Fin N, S i ≠ 0)
    (d : Fin M → ℂ) (w : Fin N → ℂ) (i : Fin N) :
    rangeChannelEst hM1 hMN (receivedWindow d s w) s i =
      (Real.sqrt N : ℂ) * (dftMatrix N *ᵥ zeroPaddedRCS hMN d) i +
        (dftMatrix N *ᵥ w) i / (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i := by
  have hS'_ne : (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i ≠ 0 :=
    dft_zeroPaddedTransmittedSeq_ne_zero hM1 hMN hs hzh hS i
  rw [rangeChannelEst_apply, dft_receivedWindow hM1 hMN d hzh w i,
    ← dft_zeroPaddedRCS_eq hMN d i, add_div, mul_div_cancel_right₀ _ hS'_ne]

/-- Exact IRCI-free range reconstruction decomposition (eq. (16)): for every range cell
`m : Fin M`, `\hat{d}_m = \sqrt{N} d_m + \hat{w}'_m`, with zero inter-range-cell interference. -/
theorem reconstructedRCS_eq {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {S : Fin N → ℂ} {s : Fin N → ℂ} (hs : s = ofdmDiscreteSeq S)
    (hzh : HasZeroHead M s) (hS : ∀ i : Fin N, S i ≠ 0)
    (d : Fin M → ℂ) (w : Fin N → ℂ) (m : Fin M) :
    reconstructedRCS hM1 hMN (receivedWindow d s w) s ⟨m.1, by omega⟩ =
      (Real.sqrt N : ℂ) * d m +
        ((dftMatrix N)ᴴ *ᵥ fun i : Fin N ↦
          (dftMatrix N *ᵥ w) i / (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i)
          ⟨m.1, by omega⟩ := by
  have hD :
      rangeChannelEst hM1 hMN (receivedWindow d s w) s =
        (Real.sqrt N : ℂ) • (dftMatrix N *ᵥ zeroPaddedRCS hMN d) +
          fun i : Fin N ↦
            (dftMatrix N *ᵥ w) i / (dftMatrix N *ᵥ zeroPaddedTransmittedSeq M hM1 hMN s) i :=
    funext (rangeChannelEst_eq hM1 hMN hs hzh hS d w)
  rw [reconstructedRCS_apply, hD, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, dftMatrix_conjTranspose_mul_self, Matrix.one_mulVec]
  simp [zeroPaddedRCS_apply, m.2]

/-- Exact noiseless range recovery: when `w = 0`, `\hat{d}_m = \sqrt{N} d_m` for every
`m : Fin M`. -/
theorem reconstructedRCS_noiseless {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {S : Fin N → ℂ} {s : Fin N → ℂ} (hs : s = ofdmDiscreteSeq S)
    (hzh : HasZeroHead M s) (hS : ∀ i : Fin N, S i ≠ 0)
    (d : Fin M → ℂ) {w : Fin N → ℂ} (hw : w = 0) (m : Fin M) :
    reconstructedRCS hM1 hMN (receivedWindow d s w) s ⟨m.1, by omega⟩ =
      (Real.sqrt N : ℂ) * d m := by
  rw [reconstructedRCS_eq hM1 hMN hs hzh hS d w m, hw]
  simp [Matrix.mulVec, dotProduct]

/-- Exact noiseless azimuth-compensated RCS recovery: when `w = 0`, `c ≠ 0`, and
`d_m = g_m \exp(-j 4\pi f_c R_m / c)`, we recover `\hat{g}_m = \sqrt{N} g_m`. -/
theorem reconstructedAzimuthRCS_noiseless {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {S : Fin N → ℂ} {s : Fin N → ℂ} (hs : s = ofdmDiscreteSeq S)
    (hzh : HasZeroHead M s) (hS : ∀ i : Fin N, S i ≠ 0)
    (g : Fin M → ℂ) (f_c c : ℝ) (hc : c ≠ 0) (R : Fin M → ℝ)
    {w : Fin N → ℂ} (hw : w = 0) (m : Fin M) :
    reconstructedAzimuthRCS
      (reconstructedRCS hM1 hMN
        (receivedWindow (fun k : Fin M ↦ azimuthWeightedRCS (g k) f_c (R k) c) s w) s
        ⟨m.1, by omega⟩)
      f_c (R m) c = (Real.sqrt N : ℂ) * g m := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [reconstructedRCS_noiseless hM1 hMN hs hzh hS _ hw m,
    reconstructedAzimuthRCS_def, azimuthWeightedRCS_def]
  have hexp :
      -4 * Real.pi * Complex.I * (f_c : ℂ) * (R m : ℂ) / (c : ℂ) +
        4 * Real.pi * Complex.I * (f_c : ℂ) * (R m : ℂ) / (c : ℂ) = 0 := by
    field_simp [hcc]
    ring
  calc
    (Real.sqrt N : ℂ) *
        (g m * Complex.exp (-4 * Real.pi * Complex.I * (f_c : ℂ) * (R m : ℂ) / (c : ℂ))) *
        Complex.exp (4 * Real.pi * Complex.I * (f_c : ℂ) * (R m : ℂ) / (c : ℂ))
      = (Real.sqrt N : ℂ) * g m *
          (Complex.exp (-4 * Real.pi * Complex.I * (f_c : ℂ) * (R m : ℂ) / (c : ℂ)) *
            Complex.exp (4 * Real.pi * Complex.I * (f_c : ℂ) * (R m : ℂ) / (c : ℂ))) := by
        ring
    _ = (Real.sqrt N : ℂ) * g m * Complex.exp 0 := by
        rw [← Complex.exp_add, hexp]
    _ = (Real.sqrt N : ℂ) * g m := by
        rw [Complex.exp_zero, mul_one]

end RangeReconstruction

section TransmittedEnergy

/-- Parseval's identity for the unitary inverse DFT `ofdmDiscreteSeq`:
`\sum_{n=0}^{N-1} |s_n|^2 = \sum_{i=0}^{N-1} |S_i|^2`. -/
theorem ofdmDiscreteSeq_energy_eq {N : ℕ} [NeZero N] (S : Fin N → ℂ) :
    ∑ n : Fin N, ‖ofdmDiscreteSeq S n‖ ^ 2 = ∑ i : Fin N, ‖S i‖ ^ 2 := by
  have hdot :
      star (ofdmDiscreteSeq S) ⬝ᵥ ofdmDiscreteSeq S = star S ⬝ᵥ S := by
    rw [ofdmDiscreteSeq_def, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, dftMatrix_mul_conjTranspose_self,
      Matrix.vecMul_one]
  have hre := congr_arg Complex.re hdot
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum] at hre
  have hterm (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hterm] at hre
  exact hre

/-- Zero transmitted energy redundancy: when `1 ≤ M ≤ N`, `s = ofdmDiscreteSeq S` satisfies
`HasZeroHead M s`, and `\sum_{i=0}^{N-1} |S_i|^2 = 1`, the active transmitted sequence
`\mathbf{s}_t` of length `N - M + 1` carries the entire unit energy `\sum_c |s_{t,c}|^2 = 1`. -/
theorem transmittedSeq_energy_eq_one {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {S : Fin N → ℂ} {s : Fin N → ℂ} (hs : s = ofdmDiscreteSeq S)
    (hzh : HasZeroHead M s) (hS_energy : ∑ i : Fin N, ‖S i‖ ^ 2 = 1) :
    ∑ c : Fin (N - M + 1), ‖transmittedSeq M hM1 hMN s c‖ ^ 2 = 1 := by
  have htotal : ∑ n : Fin N, ‖s n‖ ^ 2 = 1 := by
    rw [hs, ofdmDiscreteSeq_energy_eq, hS_energy]
  let f : ℕ → ℝ := fun k ↦ if h : k < N then ‖s ⟨k, h⟩‖ ^ 2 else 0
  have hsum_all : (∑ n : Fin N, ‖s n‖ ^ 2) = ∑ k ∈ Finset.range N, f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [f, n.2]
  have hsum_tail :
      (∑ c : Fin (N - M + 1), ‖transmittedSeq M hM1 hMN s c‖ ^ 2) =
        ∑ c ∈ Finset.range (N - M + 1), f (M - 1 + c) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc := c.2
    simp [f, transmittedSeq_apply, show M - 1 + c.1 < N by omega]
  have hhead_zero : (∑ k ∈ Finset.range (M - 1), f k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < M - 1 := Finset.mem_range.mp hk
    have hkN : k < N := by omega
    simp only [f, hkN, ↓reduceDIte]
    rw [hzh ⟨k, hkN⟩ hklt]
    simp
  have hsplit :
      (∑ k ∈ Finset.range N, f k) =
        (∑ k ∈ Finset.range (M - 1), f k) + ∑ c ∈ Finset.range (N - M + 1), f (M - 1 + c) := by
    have hN_eq : N = (M - 1) + (N - M + 1) := by omega
    conv_lhs => rw [hN_eq]
    exact Finset.sum_range_add f (M - 1) (N - M + 1)
  linarith

end TransmittedEnergy

end Papers.arxiv_1312_2267
