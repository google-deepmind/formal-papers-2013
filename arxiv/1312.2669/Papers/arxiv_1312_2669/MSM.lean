module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R H Vishwanath, T V Samartha, K C
   Srikantaiah, K R Venugopal, L M Patnaik, "DRSP : Dimension Reduction For Similarity Matching
   And Pruning Of Time Series Data Streams", arXiv:1312.2669, https://arxiv.org/abs/1312.2669,
   DOI: https://doi.org/10.5121/ijdkp.2013.3607. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1312_2669.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-level Segment Mean (MSM) Analysis (`arXiv:1312.2669`, Section 6.A & Section 7)

Mathematical properties of the Multi-level Segment Mean (MSM) dimension reduction operator
defined in Section 6.A (Equations (2)–(8), `paper.md:112-185`) and analyzed in Section 7
(`paper.md:274-352`) of `arXiv:1312.2669`.

## Main definitions

- `streamMean`: Global arithmetic mean of a time series stream.
- `streamSqDist`, `streamL2Dist`: Squared and unsquared Euclidean/$L^2$ stream distances.
- `msmReconErrorSq`: Squared $L^2$ reconstruction error between a stream and its
  piecewise-constant MSM lifting `msmLift`.
- `streamTotalVarSq`: Total squared deviation of a stream about its global mean.

## Main results

- `msmLevel_length`, `msmLevel_length_le_drf_mul`, `msmLevel_length_eq_drf_mul`: Exact
  output length $m = |T| / s^l$ (Eq. (8), `paper.md:161`) and space reduction by $\mathrm{DRF}$.
- `msmLevel_one_indexed_eq`: Exact 1-indexed recurrence matching Eq. (6) (`paper.md:153`).
- `msmLevel_getElem_eq_blockMean`: Telescoping equivalence collapsing $l$-level MSM to a
  single block mean over blocks of size $s^l$.
- `msmLevel_sum_eq`, `msmLevel_mean_eq`: Conservation of scaled sum and global mean.
- `msmLevel_sq_dist_lower_bound`, `msmLevel_l2_dist_lower_bound`,
  `msmLevel_euclidean_l2_lower_bound`: Cauchy–Schwarz lower-bounding (contraction) property of
  MSM under Euclidean/$L^2$ distance.
- `msmLevel_pythagorean_variance`, `msmLevel_reconErrorSq_succ`, `msmLevel_reconErrorSq_mono`,
  `msmLevel_reconErrorSq_zero_iff`: Orthogonal variance decomposition and monotone
  reconstruction error across MSM levels (`paper.md:164, 288, 346, 352`).
-/

public section

namespace Papers.arxiv_1312_2669

/-! ### Private Indexing Helpers -/

private lemma block_index_lt {b len k j : ℕ} (hk : k < len / b) (hj : j < b) :
    k * b + j < len := by
  have hk1 : k + 1 ≤ len / b := hk
  calc
    k * b + j < k * b + b := Nat.add_lt_add_left hj _
    _ = (k + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (len / b) * b := Nat.mul_le_mul_right b hk1
    _ ≤ len := Nat.div_mul_le_self len b

private lemma sum_fin_congr {M : Type*} [AddCommMonoid M] {m n : ℕ} (h : m = n)
    (f : Fin m → M) (g : Fin n → M) (hfg : ∀ i : Fin m, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    ∑ i : Fin m, f i = ∑ j : Fin n, g j := by
  subst h
  exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma sum_fin_mul_eq_double_sum {M : Type*} [AddCommMonoid M] {m b : ℕ} (hb : 0 < b)
    (f : Fin (m * b) → M) :
    ∑ i : Fin (m * b), f i =
      ∑ k : Fin m, ∑ j : Fin b,
        f ⟨k.val * b + j.val, by
          calc
            k.val * b + j.val < k.val * b + b := Nat.add_lt_add_left j.isLt _
            _ = (k.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ m * b := Nat.mul_le_mul_right b k.isLt⟩ := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun (p : Fin m × Fin b) _ ↦
      ⟨p.1.val * b + p.2.val, by
        calc
          p.1.val * b + p.2.val < p.1.val * b + b := Nat.add_lt_add_left p.2.isLt _
          _ = (p.1.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ m * b := Nat.mul_le_mul_right b p.1.isLt⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro p₁ _ p₂ _ h
    have hval : p₁.1.val * b + p₁.2.val = p₂.1.val * b + p₂.2.val := congrArg Fin.val h
    have hq : p₁.1.val = p₂.1.val := by
      have h1 := congrArg (· / b) hval
      rw [Nat.mul_comm p₁.1.val b, Nat.mul_comm p₂.1.val b,
        Nat.mul_add_div hb, Nat.mul_add_div hb,
        Nat.div_eq_of_lt p₁.2.isLt, Nat.div_eq_of_lt p₂.2.isLt,
        Nat.add_zero, Nat.add_zero] at h1
      exact h1
    have hr : p₁.2.val = p₂.2.val := by
      rw [hq] at hval
      exact Nat.add_left_cancel hval
    exact Prod.ext (Fin.ext hq) (Fin.ext hr)
  · intro i _
    refine ⟨(⟨i.val / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm])⟩,
      ⟨i.val % b, Nat.mod_lt _ hb⟩), Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [Nat.mul_comm _ b, Nat.div_add_mod]

/-! ### Length, Space Reduction, and Level Composition (Eqs. (7)–(8)) -/

/-- Exact length of `msmLevel segSize levels stream` (Eq. (8), `paper.md:161`):
$m = \mathrm{length}(T) / \mathrm{seg\_size}^l$. -/
theorem msmLevel_length {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) (stream : List E) :
    (msmLevel segSize levels stream).length = stream.length / segSize ^ levels := by
  induction levels with
  | zero => simp
  | succ l ih =>
    rw [msmLevel_succ, msmStep_length hs, ih, Nat.div_div_eq_div_mul, pow_succ]

/-- Space complexity bound (`paper.md:166, 310, 379`): the length of the `levels`-level MSM
stream is at most `DRF * stream.length`. -/
theorem msmLevel_length_le_drf_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) (stream : List E) :
    ((msmLevel segSize levels stream).length : ℝ) ≤
      drf segSize levels * (stream.length : ℝ) := by
  rw [msmLevel_length hs, drf_eq_inv_natCast_pow]
  have hpow : (0 : ℝ) < ((segSize ^ levels : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos hs
  have hmul :
      ((stream.length / segSize ^ levels : ℕ) : ℝ) * ((segSize ^ levels : ℕ) : ℝ) ≤
        (stream.length : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self stream.length (segSize ^ levels)
  calc
    ((stream.length / segSize ^ levels : ℕ) : ℝ) =
        ((stream.length / segSize ^ levels : ℕ) : ℝ) * ((segSize ^ levels : ℕ) : ℝ) *
          ((segSize ^ levels : ℕ) : ℝ)⁻¹ := by
      rw [mul_inv_cancel_right₀ (ne_of_gt hpow)]
    _ ≤ (stream.length : ℝ) * ((segSize ^ levels : ℕ) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (le_of_lt hpow))
    _ = ((segSize ^ levels : ℕ) : ℝ)⁻¹ * (stream.length : ℝ) := mul_comm _ _

/-- Exact space reduction factor (`paper.md:166, 310`): when `segSize ^ levels ∣ stream.length`,
the reduced stream length equals `DRF * stream.length`. -/
theorem msmLevel_length_eq_drf_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize levels : ℕ} (hs : 0 < segSize) {stream : List E}
    (hdvd : segSize ^ levels ∣ stream.length) :
    ((msmLevel segSize levels stream).length : ℝ) =
      drf segSize levels * (stream.length : ℝ) := by
  rw [msmLevel_length hs, drf_eq_inv_natCast_pow]
  have hpow : (0 : ℝ) < ((segSize ^ levels : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos hs
  have hmul :
      ((stream.length / segSize ^ levels : ℕ) : ℝ) * ((segSize ^ levels : ℕ) : ℝ) =
        (stream.length : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  calc
    ((stream.length / segSize ^ levels : ℕ) : ℝ) =
        ((stream.length / segSize ^ levels : ℕ) : ℝ) * ((segSize ^ levels : ℕ) : ℝ) *
          ((segSize ^ levels : ℕ) : ℝ)⁻¹ := by
      rw [mul_inv_cancel_right₀ (ne_of_gt hpow)]
    _ = (stream.length : ℝ) * ((segSize ^ levels : ℕ) : ℝ)⁻¹ := by rw [hmul]
    _ = ((segSize ^ levels : ℕ) : ℝ)⁻¹ * (stream.length : ℝ) := mul_comm _ _

/-- Semigroup/composition law for MSM levels: applying `l₁` levels then `l₂` levels equals
applying `l₁ + l₂` levels. -/
theorem msmLevel_add_levels {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize l₁ l₂ : ℕ) (stream : List E) :
    msmLevel segSize (l₁ + l₂) stream =
      msmLevel segSize l₂ (msmLevel segSize l₁ stream) := by
  induction l₂ with
  | zero => simp
  | succ l₂ ih =>
    rw [← Nat.add_assoc, msmLevel_succ, msmLevel_succ, ih]

/-! ### Exact 1-Indexed Recurrence & Level Telescoping (Eqs. (2)–(6)) -/

/-- Exact 1-indexed recurrence matching Equation (6) (`paper.md:153`):
$\mathrm{MSM}_{l+1, k} = \frac{1}{s} \sum_{j = s(k-1)+1}^{s k} \mathrm{MSM}_{l, j}$
for $1 \le k \le \mathrm{length}(\mathrm{MSM}_l) / s$. -/
theorem msmLevel_one_indexed_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (l : ℕ) (stream : List E) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ (msmLevel segSize l stream).length / segSize) :
    (msmLevel segSize (l + 1) stream)[k - 1]'(by
      rw [msmLevel_succ, msmStep_length hs]
      omega) =
      (segSize : ℝ)⁻¹ •
        ∑ j ∈ Finset.Icc (segSize * (k - 1) + 1) (segSize * k),
          (msmLevel segSize l stream).getD (j - 1) 0 := by
  have hstep := msmStep_getElem hs (msmLevel segSize l stream) (k - 1) (by
    rw [msmStep_length hs]; omega)
  have hge :
      (msmLevel segSize (l + 1) stream)[k - 1]'(by
        rw [msmLevel_succ, msmStep_length hs]; omega) =
      (msmStep segSize (msmLevel segSize l stream))[k - 1]'(by
        rw [msmStep_length hs]; omega) := by
    simp only [msmLevel_succ]
  rw [hge, hstep]
  congr 1
  refine Finset.sum_bij (fun (j : Fin segSize) _ ↦ segSize * (k - 1) + j.val + 1)
    ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_Icc]
    have hmul : segSize * (k - 1) + segSize = segSize * k := by
      have : segSize * (k - 1) + segSize * 1 = segSize * (k - 1 + 1) := by
        rw [← Nat.mul_add]
      simpa [Nat.sub_add_cancel hk1] using this
    omega
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro b hb
    simp only [Finset.mem_Icc] at hb
    have hmul : segSize * (k - 1) + segSize = segSize * k := by
      have : segSize * (k - 1) + segSize * 1 = segSize * (k - 1 + 1) := by
        rw [← Nat.mul_add]
      simpa [Nat.sub_add_cancel hk1] using this
    refine ⟨⟨b - (segSize * (k - 1) + 1), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro j _
    have hlt : (k - 1) * segSize + j.val < (msmLevel segSize l stream).length :=
      block_index_lt (by omega) j.isLt
    have hidx : segSize * (k - 1) + j.val + 1 - 1 = (k - 1) * segSize + j.val := by
      rw [Nat.mul_comm]; omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl

/-- Telescoping / flattening theorem for Multi-level Segment Mean:
iterating `msmStep` for `levels` levels with segment size `segSize` computes the exact block
mean over contiguous blocks of size `segSize ^ levels`. -/
theorem msmLevel_getElem_eq_blockMean {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) (stream : List E) (k : ℕ)
    (hk : k < (msmLevel segSize levels stream).length) :
    (msmLevel segSize levels stream)[k] =
      ((segSize ^ levels : ℕ) : ℝ)⁻¹ •
        ∑ j : Fin (segSize ^ levels),
          stream[k * segSize ^ levels + j.val]'(by
            have hk1 : k + 1 ≤ stream.length / segSize ^ levels := by
              rwa [msmLevel_length hs] at hk
            calc
              k * segSize ^ levels + j.val < k * segSize ^ levels + segSize ^ levels :=
                Nat.add_lt_add_left j.isLt _
              _ = (k + 1) * segSize ^ levels := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ (stream.length / segSize ^ levels) * segSize ^ levels :=
                Nat.mul_le_mul_right _ hk1
              _ ≤ stream.length := Nat.div_mul_le_self _ _) := by
  induction levels generalizing k with
  | zero =>
    have hsum :
        ∑ j : Fin (segSize ^ 0),
          stream[k * segSize ^ 0 + j.val]'(by
            have hk' : k < stream.length := by simpa only [msmLevel_zero] using hk
            have hj : j.val = 0 := by
              have hlt : j.val < 1 := by simpa only [pow_zero] using j.isLt
              omega
            simp [hj, hk']) =
        ∑ j : Fin 1, stream[k * 1 + j.val]'(by
          have hk' : k < stream.length := by simpa only [msmLevel_zero] using hk
          simp [hk']) :=
      sum_fin_congr (pow_zero segSize) _ _ (fun _ ↦ by simp)
    rw [hsum, Fin.sum_univ_one]
    simp
  | succ l ih =>
    have hge :
        (msmLevel segSize (l + 1) stream)[k]'hk =
        (msmStep segSize (msmLevel segSize l stream))[k]'(by simpa only [msmLevel_succ] using hk) :=
      by simp only [msmLevel_succ]
    have h_step := msmStep_getElem hs (msmLevel segSize l stream) k
      (by simpa only [msmLevel_succ] using hk)
    rw [hge, h_step]
    have hk_div : k < stream.length / segSize ^ (l + 1) := by
      rwa [msmLevel_length hs] at hk
    have hinner :
        ∑ q : Fin segSize,
          (msmLevel segSize l stream)[k * segSize + q.val]'(by
            rw [msmLevel_length hs]
            have : k < (stream.length / segSize ^ l) / segSize := by
              rwa [Nat.div_div_eq_div_mul, ← pow_succ]
            exact block_index_lt this q.isLt) =
        ∑ q : Fin segSize,
          ((segSize ^ l : ℕ) : ℝ)⁻¹ •
            ∑ r : Fin (segSize ^ l),
              stream[(k * segSize + q.val) * segSize ^ l + r.val]'(by
                have hq : k * segSize + q.val < stream.length / segSize ^ l := by
                  have : k < (stream.length / segSize ^ l) / segSize := by
                    rwa [Nat.div_div_eq_div_mul, ← pow_succ]
                  exact block_index_lt this q.isLt
                exact block_index_lt hq r.isLt) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact ih (k * segSize + q.val) (by
        rw [msmLevel_length hs]
        have : k < (stream.length / segSize ^ l) / segSize := by
          rwa [Nat.div_div_eq_div_mul, ← pow_succ]
        exact block_index_lt this q.isLt)
    rw [hinner, ← Finset.smul_sum, smul_smul]
    have hscale :
        ((segSize : ℝ)⁻¹ * ((segSize ^ l : ℕ) : ℝ)⁻¹) =
          ((segSize ^ (l + 1) : ℕ) : ℝ)⁻¹ := by
      push_cast
      rw [pow_succ', mul_inv]
    rw [hscale]
    congr 1
    have hmul_pow : segSize * segSize ^ l = segSize ^ (l + 1) := (pow_succ' segSize l).symm
    have hdouble := sum_fin_mul_eq_double_sum (m := segSize) (b := segSize ^ l) (Nat.pow_pos hs)
      (fun j ↦ stream[k * segSize ^ (l + 1) + j.val]'(by
        have hj : j.val < segSize ^ (l + 1) := by omega
        exact block_index_lt hk_div hj))
    rw [← sum_fin_congr hmul_pow _ _ (fun _ ↦ rfl), hdouble]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    calc
      (k * segSize + q.val) * segSize ^ l + r.val
          = k * (segSize * segSize ^ l) + (q.val * segSize ^ l + r.val) := by ring
      _ = k * segSize ^ (l + 1) + (q.val * segSize ^ l + r.val) := by rw [pow_succ']

/-! ### Global Sum and Mean Preservation -/

/-- Global arithmetic mean of a stream (`0` for the empty stream). -/
noncomputable def streamMean {E : Type*} [AddCommMonoid E] [Module ℝ E] (stream : List E) : E :=
  (stream.length : ℝ)⁻¹ • stream.sum

/-- Global mean of the empty stream is `0`. -/
@[simp]
theorem streamMean_nil {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    streamMean ([] : List E) = 0 := by
  simp [streamMean]

/-- Global mean of a singleton stream `[x]` is `x`. -/
@[simp]
theorem streamMean_singleton {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : E) :
    streamMean [x] = x := by
  simp [streamMean]

/-- Scaling `streamMean stream` by `stream.length` recovers `stream.sum` for nonempty streams. -/
theorem length_smul_streamMean {E : Type*} [AddCommMonoid E] [Module ℝ E] {stream : List E}
    (hne : stream ≠ []) :
    (stream.length : ℝ) • streamMean stream = stream.sum := by
  unfold streamMean
  have hpos : 0 < stream.length := List.length_pos_of_ne_nil hne
  have hne' : (stream.length : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
  rw [smul_smul, mul_inv_cancel₀ hne', one_smul]

/-- When `segSize ^ levels ∣ stream.length`, scaling the sum of the reduced MSM stream by
`segSize ^ levels` recovers the exact sum of the original stream. -/
theorem msmLevel_sum_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize levels : ℕ} (hs : 0 < segSize) {stream : List E}
    (hdvd : segSize ^ levels ∣ stream.length) :
    ((segSize ^ levels : ℕ) : ℝ) • (msmLevel segSize levels stream).sum = stream.sum := by
  have hb : 0 < segSize ^ levels := Nat.pow_pos hs
  have hb_ne : ((segSize ^ levels : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  have hlen : (msmLevel segSize levels stream).length = stream.length / segSize ^ levels :=
    msmLevel_length hs levels stream
  have hmul : (msmLevel segSize levels stream).length * segSize ^ levels = stream.length := by
    rw [hlen, Nat.div_mul_cancel hdvd]
  rw [← Fin.sum_univ_getElem (msmLevel segSize levels stream),
    ← Fin.sum_univ_getElem stream, Finset.smul_sum]
  have hterm :
      ∑ k : Fin (msmLevel segSize levels stream).length,
        ((segSize ^ levels : ℕ) : ℝ) • (msmLevel segSize levels stream)[k.val] =
      ∑ k : Fin (msmLevel segSize levels stream).length,
        ∑ j : Fin (segSize ^ levels),
          stream[k.val * segSize ^ levels + j.val]'(
            block_index_lt (by rw [← hlen]; exact k.isLt) j.isLt) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [msmLevel_getElem_eq_blockMean hs levels stream k.val k.isLt, smul_smul,
      mul_inv_cancel₀ hb_ne, one_smul]
  rw [hterm]
  have hreindex :=
    sum_fin_mul_eq_double_sum (m := (msmLevel segSize levels stream).length)
      (b := segSize ^ levels) hb
      (fun i ↦ stream[i.val]'(by omega))
  rw [← hreindex]
  exact sum_fin_congr hmul _ _ (fun _ ↦ rfl)

/-- Exact global mean preservation: whenever `0 < segSize` and `segSize ^ levels ∣ stream.length`,
the MSM reduced stream has the exact same global mean as the original stream. -/
theorem msmLevel_mean_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize levels : ℕ} (hs : 0 < segSize) {stream : List E}
    (hdvd : segSize ^ levels ∣ stream.length) :
    streamMean (msmLevel segSize levels stream) = streamMean stream := by
  unfold streamMean
  have hb : 0 < segSize ^ levels := Nat.pow_pos hs
  have hmul : (msmLevel segSize levels stream).length * segSize ^ levels = stream.length := by
    rw [msmLevel_length hs, Nat.div_mul_cancel hdvd]
  by_cases hne : stream.length = 0
  · have hnil : stream = [] := List.eq_nil_of_length_eq_zero hne
    subst hnil
    simp
  · have hpow_ne : ((segSize ^ levels : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
    have hlen_cast :
        (stream.length : ℝ) =
          ((msmLevel segSize levels stream).length : ℝ) * ((segSize ^ levels : ℕ) : ℝ) := by
      exact_mod_cast hmul.symm
    rw [← msmLevel_sum_eq hs hdvd, smul_smul, hlen_cast, mul_inv, mul_assoc,
      inv_mul_cancel₀ hpow_ne, mul_one]

/-! ### Euclidean / $L^2$ Contraction (Lower-Bounding Property of MSM) -/

/-- Squared Euclidean/$L^2$ distance between two streams over their common prefix. -/
noncomputable def streamSqDist {E : Type*} [PseudoMetricSpace E] (T₁ T₂ : List E) : ℝ :=
  ∑ i : Fin (min T₁.length T₂.length),
    dist (T₁[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
      (T₂[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))) ^ 2

/-- Euclidean/$L^2$ distance between two streams:
$\sqrt{\sum_i \mathrm{dist}(T_{1,i}, T_{2,i})^2}$. -/
noncomputable def streamL2Dist {E : Type*} [PseudoMetricSpace E] (T₁ T₂ : List E) : ℝ :=
  Real.sqrt (streamSqDist T₁ T₂)

/-- `streamSqDist` is always nonnegative. -/
theorem streamSqDist_nonneg {E : Type*} [PseudoMetricSpace E] (T₁ T₂ : List E) :
    0 ≤ streamSqDist T₁ T₂ := by
  unfold streamSqDist
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `streamL2Dist` is always nonnegative. -/
theorem streamL2Dist_nonneg {E : Type*} [PseudoMetricSpace E] (T₁ T₂ : List E) :
    0 ≤ streamL2Dist T₁ T₂ :=
  Real.sqrt_nonneg _

/-- Squaring `streamL2Dist` recovers `streamSqDist`. -/
theorem streamL2Dist_sq {E : Type*} [PseudoMetricSpace E] (T₁ T₂ : List E) :
    streamL2Dist T₁ T₂ ^ 2 = streamSqDist T₁ T₂ :=
  Real.sq_sqrt (streamSqDist_nonneg T₁ T₂)

/-- `streamSqDist` of a stream with itself is `0`. -/
@[simp]
theorem streamSqDist_self {E : Type*} [PseudoMetricSpace E] (T : List E) :
    streamSqDist T T = 0 := by
  simp [streamSqDist]

/-- `streamSqDist` is symmetric. -/
theorem streamSqDist_comm {E : Type*} [PseudoMetricSpace E] (T₁ T₂ : List E) :
    streamSqDist T₁ T₂ = streamSqDist T₂ T₁ := by
  unfold streamSqDist
  exact sum_fin_congr (Nat.min_comm T₁.length T₂.length) _ _ fun _ ↦ by
    rw [dist_comm]

/-- `streamL2Dist` of a stream with itself is `0`. -/
@[simp]
theorem streamL2Dist_self {E : Type*} [PseudoMetricSpace E] (T : List E) :
    streamL2Dist T T = 0 := by
  simp [streamL2Dist]

/-- `streamL2Dist` is symmetric. -/
theorem streamL2Dist_comm {E : Type*} [PseudoMetricSpace E] (T₁ T₂ : List E) :
    streamL2Dist T₁ T₂ = streamL2Dist T₂ T₁ := by
  simp [streamL2Dist, streamSqDist_comm]

/-- Cauchy–Schwarz lower-bounding theorem for MSM in any real normed space:
$s^l \cdot \mathrm{streamSqDist}(\mathrm{MSM}_l(T_1), \mathrm{MSM}_l(T_2))
\le \mathrm{streamSqDist}(T_1, T_2)$
for any equal-length streams `T₁, T₂` and `0 < segSize`. -/
theorem msmLevel_sq_dist_lower_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) {T₁ T₂ : List E}
    (hlen : T₁.length = T₂.length) :
    ((segSize ^ levels : ℕ) : ℝ) *
        streamSqDist (msmLevel segSize levels T₁) (msmLevel segSize levels T₂) ≤
      streamSqDist T₁ T₂ := by
  set b := segSize ^ levels
  have hb : 0 < b := Nat.pow_pos hs
  have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  set m := T₁.length / b
  have hm1 : (msmLevel segSize levels T₁).length = m := msmLevel_length hs levels T₁
  have hm2 : (msmLevel segSize levels T₂).length = m := by
    rw [msmLevel_length hs levels T₂, ← hlen]
  have hmb : m * b ≤ T₁.length := Nat.div_mul_le_self T₁.length b
  unfold streamSqDist
  rw [Finset.mul_sum]
  have hmin_red :
      min (msmLevel segSize levels T₁).length (msmLevel segSize levels T₂).length = m := by omega
  have h_lhs := sum_fin_congr hmin_red
    (fun i ↦ (b : ℝ) *
      dist ((msmLevel segSize levels T₁)[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
        ((msmLevel segSize levels T₂)[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))) ^ 2)
    (fun k ↦ (b : ℝ) *
      dist ((msmLevel segSize levels T₁)[k.val]'(by omega))
        ((msmLevel segSize levels T₂)[k.val]'(by omega)) ^ 2)
    (fun _ ↦ rfl)
  rw [h_lhs]
  have h_block : ∀ k : Fin m,
      (b : ℝ) *
        dist ((msmLevel segSize levels T₁)[k.val]'(by omega))
          ((msmLevel segSize levels T₂)[k.val]'(by omega)) ^ 2 ≤
      ∑ j : Fin b,
        dist (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt))
          (T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega)) ^ 2 := by
    intro k
    rw [msmLevel_getElem_eq_blockMean hs levels T₁ k.val (by omega),
      msmLevel_getElem_eq_blockMean hs levels T₂ k.val (by omega)]
    rw [dist_eq_norm, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (le_of_lt hb_real))]
    have htri :
        ‖∑ j : Fin b,
          (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt) -
            T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega))‖ ≤
        ∑ j : Fin b,
          dist (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt))
            (T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega)) := by
      simpa [dist_eq_norm] using norm_sum_le (Finset.univ : Finset (Fin b))
        (fun j ↦ T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt) -
          T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega))
    have hcs :
        (∑ j : Fin b,
          dist (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt))
            (T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega))) ^ 2 ≤
        (b : ℝ) * ∑ j : Fin b,
          dist (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt))
            (T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega)) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin b)))
        (f := fun j ↦
          dist (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt))
            (T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega)))
    have hsq :
        ‖∑ j : Fin b,
          (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt) -
            T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega))‖ ^ 2 ≤
        (b : ℝ) * ∑ j : Fin b,
          dist (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt))
            (T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega)) ^ 2 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
    calc
      (b : ℝ) *
          ((b : ℝ)⁻¹ *
            ‖∑ j : Fin b,
              (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt) -
                T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega))‖) ^ 2
          = (b : ℝ)⁻¹ *
              ‖∑ j : Fin b,
                (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt) -
                  T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega))‖ ^ 2 := by
        field_simp [ne_of_gt hb_real]
      _ ≤ (b : ℝ)⁻¹ *
            ((b : ℝ) * ∑ j : Fin b,
              dist (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt))
                (T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hb_real))
      _ = ∑ j : Fin b,
            dist (T₁[k.val * b + j.val]'(block_index_lt k.isLt j.isLt))
              (T₂[k.val * b + j.val]'(by have := block_index_lt k.isLt j.isLt; omega)) ^ 2 := by
        rw [inv_mul_cancel_left₀ (ne_of_gt hb_real)]
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ h_block k
  have hreindex := sum_fin_mul_eq_double_sum (m := m) (b := b) hb
    (fun i ↦
      dist (T₁[i.val]'(lt_of_lt_of_le i.isLt hmb))
        (T₂[i.val]'(by omega)) ^ 2)
  rw [← hreindex] at hsum_le
  refine le_trans hsum_le ?_
  have hsub :
      ∑ i : Fin (m * b),
        dist (T₁[i.val]'(lt_of_lt_of_le i.isLt hmb)) (T₂[i.val]'(by omega)) ^ 2 =
      ∑ i ∈ (Finset.univ : Finset (Fin (min T₁.length T₂.length))).filter (fun i ↦ i.val < m * b),
        dist (T₁[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
          (T₂[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))) ^ 2 := by
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_ (fun _ _ ↦ rfl)
    intro i hi
    have hlt : i.val < m * b := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hsub]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- $L^2$ lower-bounding theorem for MSM:
$\sqrt{s^l} \cdot \mathrm{streamL2Dist}(\mathrm{MSM}_l(T_1), \mathrm{MSM}_l(T_2))
\le \mathrm{streamL2Dist}(T_1, T_2)$. -/
theorem msmLevel_l2_dist_lower_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) {T₁ T₂ : List E}
    (hlen : T₁.length = T₂.length) :
    Real.sqrt ((segSize ^ levels : ℕ) : ℝ) *
        streamL2Dist (msmLevel segSize levels T₁) (msmLevel segSize levels T₂) ≤
      streamL2Dist T₁ T₂ := by
  unfold streamL2Dist
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (msmLevel_sq_dist_lower_bound hs levels hlen)

/-- Zero false dismissals under scaled MSM $L^2$ distance: if the scaled reduced distance exceeds
`δ`, then the original Euclidean/$L^2$ stream distance strictly exceeds `δ`. -/
theorem msmLevel_l2_no_false_dismissals {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) {T₁ T₂ : List E}
    (hlen : T₁.length = T₂.length) {δ : ℝ}
    (hgt : Real.sqrt ((segSize ^ levels : ℕ) : ℝ) *
        streamL2Dist (msmLevel segSize levels T₁) (msmLevel segSize levels T₂) > δ) :
    streamL2Dist T₁ T₂ > δ :=
  lt_of_lt_of_le hgt (msmLevel_l2_dist_lower_bound hs levels hlen)

/-- Specialization of the MSM $L^2$ lower-bounding theorem to `EuclideanSpace ℝ (Fin d)`
(`paper.md:188`). -/
theorem msmLevel_euclidean_l2_lower_bound {d segSize : ℕ} (hs : 0 < segSize) (levels : ℕ)
    {T₁ T₂ : List (EuclideanSpace ℝ (Fin d))} (hlen : T₁.length = T₂.length) :
    Real.sqrt ((segSize ^ levels : ℕ) : ℝ) *
        streamL2Dist (msmLevel segSize levels T₁) (msmLevel segSize levels T₂) ≤
      streamL2Dist T₁ T₂ :=
  msmLevel_l2_dist_lower_bound hs levels hlen

/-! ### Orthogonal Variance Decomposition & Monotone Reconstruction Loss (Section 7) -/

/-- Squared $L^2$ reconstruction error between a stream and its piecewise-constant MSM lifting
`msmLift segSize levels stream` (`paper.md:164, 288, 346, 352`). -/
noncomputable def msmReconErrorSq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (segSize levels : ℕ) (stream : List E) : ℝ :=
  streamSqDist stream (msmLift segSize levels stream)

/-- Total squared deviation (unnormalized variance) of a stream around its global mean. -/
noncomputable def streamTotalVarSq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (stream : List E) : ℝ :=
  ∑ i : Fin stream.length, ‖stream[i.val] - streamMean stream‖ ^ 2

/-- `msmReconErrorSq` is always nonnegative. -/
theorem msmReconErrorSq_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (segSize levels : ℕ) (stream : List E) :
    0 ≤ msmReconErrorSq segSize levels stream :=
  streamSqDist_nonneg _ _

/-- `streamTotalVarSq` is always nonnegative. -/
theorem streamTotalVarSq_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (stream : List E) :
    0 ≤ streamTotalVarSq stream := by
  unfold streamTotalVarSq
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Key finite-block Pythagorean identity in any real inner product space:
if $\bar{x} = \frac{1}{|s|} \sum_{j \in s} x_j$ is the average over a nonempty finite index set,
then $\sum_{j \in s} \|x_j - y\|^2 = \sum_{j \in s} \|x_j - \bar{x}\|^2
+ |s| \cdot \|\bar{x} - y\|^2$. -/
private lemma sum_norm_sub_sq_eq_mean_decomp {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Finset ι} (hs : s.Nonempty) (x : ι → E) (y : E) :
    ∑ j ∈ s, ‖x j - y‖ ^ 2 =
      ∑ j ∈ s, ‖x j - ((s.card : ℝ)⁻¹ • ∑ i ∈ s, x i)‖ ^ 2 +
        (s.card : ℝ) * ‖((s.card : ℝ)⁻¹ • ∑ i ∈ s, x i) - y‖ ^ 2 := by
  set m : E := (s.card : ℝ)⁻¹ • ∑ i ∈ s, x i
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  have hzero : ∑ j ∈ s, (x j - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hcard, one_smul, sub_self]
  have hexpand : ∀ j ∈ s,
      ‖x j - y‖ ^ 2 =
        ‖x j - m‖ ^ 2 + 2 * inner ℝ (x j - m) (m - y) + ‖m - y‖ ^ 2 := by
    intro j _
    have hsplit : x j - y = (x j - m) + (m - y) := by abel
    rw [hsplit, norm_add_sq_real]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← sum_inner, hzero, inner_zero_left, mul_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]

/-- Orthogonal variance (ANOVA) decomposition for MSM (`paper.md:352`):
in any real inner product space (including `ℝ` and `EuclideanSpace ℝ (Fin d)`), when
`segSize ^ levels ∣ stream.length`, total squared variation splits orthogonally into
within-segment reconstruction error plus `segSize ^ levels` times the between-segment
squared variation of the MSM summary. -/
theorem msmLevel_pythagorean_variance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {segSize levels : ℕ} (hs : 0 < segSize) {stream : List E}
    (hdvd : segSize ^ levels ∣ stream.length) :
    streamTotalVarSq stream =
      msmReconErrorSq segSize levels stream +
        ((segSize ^ levels : ℕ) : ℝ) * streamTotalVarSq (msmLevel segSize levels stream) := by
  set b := segSize ^ levels
  have hb : 0 < b := Nat.pow_pos hs
  set m := stream.length / b
  have hred_len : (msmLevel segSize levels stream).length = m := msmLevel_length hs levels stream
  have hlift_len : (msmLift segSize levels stream).length = stream.length := by
    rw [msmLift_length hs, hred_len, Nat.div_mul_cancel hdvd]
  have hmb : m * b = stream.length := Nat.div_mul_cancel hdvd
  have hmean : streamMean (msmLevel segSize levels stream) = streamMean stream :=
    msmLevel_mean_eq hs hdvd
  unfold streamTotalVarSq msmReconErrorSq streamSqDist
  have h_lhs :
      ∑ i : Fin stream.length, ‖stream[i.val] - streamMean stream‖ ^ 2 =
      ∑ k : Fin m, ∑ j : Fin b,
        ‖stream[k.val * b + j.val]'(block_index_lt k.isLt j.isLt) - streamMean stream‖ ^ 2 := by
    rw [sum_fin_congr hmb.symm _ (fun i ↦ ‖stream[i.val]'(by omega) - streamMean stream‖ ^ 2)
      (fun _ ↦ rfl), sum_fin_mul_eq_double_sum (m := m) (b := b) hb]
  have h_recon :
      ∑ i : Fin (min stream.length (msmLift segSize levels stream).length),
        dist (stream[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
          ((msmLift segSize levels stream)[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))) ^
          2 =
      ∑ k : Fin m, ∑ j : Fin b,
        ‖stream[k.val * b + j.val]'(block_index_lt k.isLt j.isLt) -
          (msmLevel segSize levels stream)[k.val]'(by omega)‖ ^ 2 := by
    have hmin : min stream.length (msmLift segSize levels stream).length = m * b := by omega
    have h1 := sum_fin_congr hmin
      (fun i ↦
        dist (stream[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
          ((msmLift segSize levels stream)[i.val]'(
            lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))) ^ 2)
      (fun i ↦
        ‖stream[i.val]'(by omega) -
          (msmLevel segSize levels stream)[i.val / b]'(by
            have : i.val / b < m := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt)
            omega)‖ ^ 2)
      (fun i ↦ by
        rw [msmLift_getElem hs levels stream i.val (lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)),
          dist_eq_norm])
    rw [h1, sum_fin_mul_eq_double_sum (m := m) (b := b) hb]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiv : (k.val * b + j.val) / b = k.val := by
      rw [Nat.mul_comm k.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    simp only [hdiv]
  have h_between :
      (b : ℝ) *
        ∑ k : Fin (msmLevel segSize levels stream).length,
          ‖(msmLevel segSize levels stream)[k.val] -
            streamMean (msmLevel segSize levels stream)‖ ^ 2 =
      ∑ k : Fin m,
        (b : ℝ) * ‖(msmLevel segSize levels stream)[k.val]'(by omega) - streamMean stream‖ ^ 2 := by
    rw [hmean, Finset.mul_sum]
    exact sum_fin_congr hred_len _ _ (fun _ ↦ rfl)
  rw [h_lhs, h_recon, h_between, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  have hpyth := sum_norm_sub_sq_eq_mean_decomp hne
    (fun j : Fin b ↦ stream[k.val * b + j.val]'(block_index_lt k.isLt j.isLt))
    (streamMean stream)
  have hmean_k :
      ((b : ℝ)⁻¹ • ∑ j : Fin b, stream[k.val * b + j.val]'(block_index_lt k.isLt j.isLt)) =
      (msmLevel segSize levels stream)[k.val]'(by omega) := by
    rw [msmLevel_getElem_eq_blockMean hs levels stream k.val (by omega)]
  rw [Finset.card_univ, Fintype.card_fin, hmean_k] at hpyth
  exact hpyth

/-- Exact level-to-level increment of squared reconstruction error (`paper.md:164, 288, 346`):
going from level `l` to `l + 1` adds `segSize ^ l` times the single-step MSM reconstruction
error of level `l`. -/
theorem msmLevel_reconErrorSq_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {segSize levels : ℕ} (hs : 0 < segSize) {stream : List E}
    (hdvd : segSize ^ (levels + 1) ∣ stream.length) :
    msmReconErrorSq segSize (levels + 1) stream =
      msmReconErrorSq segSize levels stream +
        ((segSize ^ levels : ℕ) : ℝ) *
          msmReconErrorSq segSize 1 (msmLevel segSize levels stream) := by
  have hdvd_l : segSize ^ levels ∣ stream.length :=
    dvd_trans (pow_dvd_pow segSize (Nat.le_succ levels)) hdvd
  have hdvd_red : segSize ^ 1 ∣ (msmLevel segSize levels stream).length := by
    rw [msmLevel_length hs, pow_one]
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos hs)]
  have h1 := msmLevel_pythagorean_variance (levels := levels + 1) hs hdvd
  have h2 := msmLevel_pythagorean_variance (levels := levels) hs hdvd_l
  have h3 := msmLevel_pythagorean_variance (levels := 1) hs hdvd_red
  have hstep : msmLevel segSize 1 (msmLevel segSize levels stream) =
      msmLevel segSize (levels + 1) stream := by
    rw [← msmLevel_add_levels]
  rw [hstep, pow_one] at h3
  have hpow : ((segSize ^ (levels + 1) : ℕ) : ℝ) =
      ((segSize ^ levels : ℕ) : ℝ) * (segSize : ℝ) := by
    push_cast
    rw [pow_succ]
  rw [hpow] at h1
  nlinarith

/-- Monotonicity of reconstruction error with MSM level (`paper.md:164, 288, 346, 352`):
coarser MSM reductions have monotonically non-decreasing squared reconstruction error. -/
theorem msmLevel_reconErrorSq_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {segSize levels : ℕ} (hs : 0 < segSize) {stream : List E}
    (hdvd : segSize ^ (levels + 1) ∣ stream.length) :
    msmReconErrorSq segSize levels stream ≤ msmReconErrorSq segSize (levels + 1) stream := by
  rw [msmLevel_reconErrorSq_succ hs hdvd]
  have hnonneg :
      0 ≤ ((segSize ^ levels : ℕ) : ℝ) *
        msmReconErrorSq segSize 1 (msmLevel segSize levels stream) :=
    mul_nonneg (Nat.cast_nonneg _) (msmReconErrorSq_nonneg _ _ _)
  linarith

/-- Exact characterization of lossless MSM reduction (`paper.md:352`):
squared reconstruction error vanishes if and only if the original stream is constant on every
segment of size `segSize ^ levels`. -/
theorem msmLevel_reconErrorSq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {segSize levels : ℕ} (hs : 0 < segSize) {stream : List E}
    (hdvd : segSize ^ levels ∣ stream.length) :
    msmReconErrorSq segSize levels stream = 0 ↔
      ∀ (i : ℕ) (hi : i < stream.length),
        stream[i] =
          (msmLevel segSize levels stream)[i / segSize ^ levels]'(by
            rw [msmLevel_length hs]
            exact Nat.div_lt_of_lt_mul (by
              rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
              exact hi)) := by
  have hlift_len : (msmLift segSize levels stream).length = stream.length := by
    rw [msmLift_length hs, msmLevel_length hs, Nat.div_mul_cancel hdvd]
  unfold msmReconErrorSq streamSqDist
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h i hi
    have hi_min : i < min stream.length (msmLift segSize levels stream).length := by omega
    have hsq := h ⟨i, hi_min⟩ (Finset.mem_univ _)
    have hd :
        dist (stream[i]'hi)
          ((msmLift segSize levels stream)[i]'(by omega)) = 0 :=
      sq_eq_zero_iff.mp hsq
    rw [msmLift_getElem hs levels stream i (by omega)] at hd
    exact dist_eq_zero.mp hd
  · intro h i _
    have hi : i.val < stream.length := lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)
    rw [msmLift_getElem hs levels stream i.val (lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)),
      h i.val hi, dist_self, sq_eq_zero_iff]

end Papers.arxiv_1312_2669
