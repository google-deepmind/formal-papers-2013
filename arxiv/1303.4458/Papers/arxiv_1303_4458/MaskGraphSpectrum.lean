module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Yutong Chen, Dustin G.
   Mixon, "Phase retrieval from power spectra of masked signals", arXiv:1303.4458 (v2),
   https://arxiv.org/abs/1303.4458. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1303_4458.SpectralConnectivity

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Spectral Gap of the Circulant-Kronecker Mask Graph (`Lemma 5`)

This module diagonalizes the adjacency matrix $W = J_K \otimes_k \mathrm{circ}(\mathbf{1}_A)$ of
the mask graph $G(K, A)$ on $\mathrm{Fin}\,K \times \mathbb{Z}_M$ via tensor products of
all-ones/contrast vectors with discrete complex sinusoids, proving the exact identity
$\mathrm{spg}(G(K, A)) = 1 - \frac{M}{|A|} \|A\|_u$ (`Lemma 5` /
`\label{lemma.spectral gap vs fourier bias}`) from Section 2 of `arXiv:1303.4458v2`.

## Main declarations

- `spectralGap_maskGraph`: exact normalized spectral gap
  $\mathrm{spg}(G(K, A)) = 1 - \frac{M}{|A|} \|A\|_u$ (`Lemma 5`).
- `spectralGap_maskGraph_le_one`: upper bound $\mathrm{spg}(G(K, A)) \le 1$.

## Source correspondence

From `FourierMasks.tex` (`arXiv:1303.4458v2`, Section 2):
- `Lemma 5` (`\label{lemma.spectral gap vs fourier bias}`, lines 192–236):
  `spectralGap_maskGraph`, `spectralGap_maskGraph_le_one`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators ComplexConjugate Kronecker Polynomial

namespace Papers.arxiv_1303_4458

/-! ### 2. Spectral Gap of the Mask Graph (`Lemma 5`) -/

section MaskGraphSpectrum

private def maskJVec (K : ℕ) (hK : 1 ≤ K) (j : Fin K) : Fin K → ℂ :=
  if j = ⟨0, hK⟩ then fun _ ↦ 1
  else fun k ↦ if k = j then 1 else if k = ⟨0, hK⟩ then -1 else 0

private noncomputable def maskTensorVec (K M : ℕ) (hK : 1 ≤ K) (p : Fin K × ZMod M) :
    Fin K × ZMod M → ℂ :=
  fun q ↦ maskJVec K hK p.1 q.1 * sinusoid M p.2 q.2

private noncomputable def maskTensorEigval (K M : ℕ) (hK : 1 ≤ K) [NeZero M]
    (A : Finset (ZMod M)) (p : Fin K × ZMod M) : ℝ :=
  if p.1 = ⟨0, hK⟩ then (K : ℝ) * (M : ℝ) * (dftStar (indicatorVec A) p.2).re else 0

private lemma complex_exp_two_pi_mul_I_int (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]; exact ⟨n, by ring⟩

/-- Fourier character phase shift identity on $\mathbb{Z}_M$:
$e^{2\pi i k (x - a) / M} = e^{-2\pi i k a / M} e^{2\pi i k x / M}$. -/
theorem cexp_fourier_phase_sub {M : ℕ} [NeZero M] (k x a : ZMod M) :
    Complex.exp (2 * Real.pi * Complex.I * ((k.val * (x - a).val : ℕ) : ℂ) / (M : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((k.val * a.val : ℕ) : ℂ) / (M : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.val * x.val : ℕ) : ℂ) / (M : ℂ)) := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hcongr : (((x - a).val + a.val : ℤ) : ZMod M) = ((x.val : ℤ) : ZMod M) := by
    push_cast; simp
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp
    ((ZMod.intCast_eq_intCast_iff ((x - a).val + a.val) x.val M).mp hcongr)
  have hqC : (((x - a).val : ℂ) + (a.val : ℂ)) = (x.val : ℂ) - (M : ℂ) * (q : ℂ) := by
    have hqZ : (((x - a).val : ℤ) + (a.val : ℤ)) = (x.val : ℤ) - (M : ℤ) * q := by linarith
    exact_mod_cast hqZ
  have hnum :
      2 * (↑Real.pi : ℂ) * Complex.I * ((k.val * (x - a).val : ℕ) : ℂ) =
        -2 * (↑Real.pi : ℂ) * Complex.I * ((k.val * a.val : ℕ) : ℂ) +
          2 * (↑Real.pi : ℂ) * Complex.I * ((k.val * x.val : ℕ) : ℂ) +
          2 * (↑Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (-(M : ℂ) * (q : ℂ)) := by
    push_cast; linear_combination 2 * (↑Real.pi : ℂ) * Complex.I * (k.val : ℂ) * hqC
  have hexp :
      2 * (↑Real.pi : ℂ) * Complex.I * ((k.val * (x - a).val : ℕ) : ℂ) / (M : ℂ) =
        (-2 * (↑Real.pi : ℂ) * Complex.I * ((k.val * a.val : ℕ) : ℂ) / (M : ℂ) +
          2 * (↑Real.pi : ℂ) * Complex.I * ((k.val * x.val : ℕ) : ℂ) / (M : ℂ)) +
          2 * (↑Real.pi : ℂ) * Complex.I * ((-((k.val : ℤ) * q) : ℤ) : ℂ) := by
    rw [hnum]; field_simp [hMne]; push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_add, complex_exp_two_pi_mul_I_int, mul_one]

private lemma dftStar_indicatorVec_real_of_neg_mem {M : ℕ} [NeZero M]
    (A : Finset (ZMod M)) (hsym : ∀ a ∈ A, -a ∈ A) (m : ZMod M) :
    ((dftStar (indicatorVec A) m).re : ℂ) = dftStar (indicatorVec A) m := by
  rw [Complex.conj_eq_iff_re.symm]
  simp only [dftStar_def, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
  refine congrArg ((1 / (M : ℂ)) * ·) ?_
  calc ∑ a : ZMod M,
        starRingEnd ℂ (indicatorVec A a) *
          starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I *
            ((m.val * a.val : ℕ) : ℂ) / (M : ℂ)))
      = ∑ a : ZMod M,
          indicatorVec A (-a) *
            Complex.exp (-2 * Real.pi * Complex.I *
              ((m.val * (-a).val : ℕ) : ℂ) / (M : ℂ)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hind : starRingEnd ℂ (indicatorVec A a) = indicatorVec A (-a) := by
            by_cases ha : a ∈ A
            · simp [ha, hsym a ha]
            · have hna : -a ∉ A := fun h ↦ ha (by simpa using hsym (-a) h); simp [ha, hna]
          rw [hind, ← Complex.exp_conj]
          have hconj : starRingEnd ℂ (-2 * (↑Real.pi : ℂ) * Complex.I *
              ((m.val * a.val : ℕ) : ℂ) / (M : ℂ)) =
              2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ) := by
            simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
              map_natCast, map_ofNat]; ring
          rw [hconj]
          have hph := cexp_fourier_phase_sub m 0 (-a)
          rw [sub_neg_eq_add, zero_add, ZMod.val_zero, mul_zero, Nat.cast_zero, mul_zero,
            zero_div, Complex.exp_zero, mul_one] at hph
          rw [hph]
    _ = ∑ a : ZMod M, indicatorVec A a *
          Complex.exp (-2 * Real.pi * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ)) :=
          Equiv.sum_comp (Equiv.neg (ZMod M)) fun a : ZMod M ↦
            indicatorVec A a *
              Complex.exp (-2 * Real.pi * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ))

private lemma mulVec_sinusoid_circulant {M : ℕ} [NeZero M]
    (A : Finset (ZMod M)) (m : ZMod M) :
    (Matrix.circulant fun x : ZMod M ↦ if x ∈ A then (1 : ℂ) else 0) *ᵥ sinusoid M m =
      ((M : ℂ) * dftStar (indicatorVec A) m) • sinusoid M m := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, Pi.smul_apply, smul_eq_mul,
    dftStar_def, sinusoid_def]
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hcancel : (M : ℂ) * ((1 / (M : ℂ)) *
      ∑ a : ZMod M, indicatorVec A a *
        Complex.exp (-2 * Real.pi * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ))) =
      ∑ a : ZMod M, indicatorVec A a *
        Complex.exp (-2 * Real.pi * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ)) := by
    field_simp [hMne]
  rw [hcancel]
  have hsubst : ∑ y : ZMod M, (if x - y ∈ A then (1 : ℂ) else 0) *
      ((1 / (M : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((m.val * y.val : ℕ) : ℂ) / (M : ℂ))) =
      ∑ a : ZMod M, (if a ∈ A then (1 : ℂ) else 0) *
        ((1 / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((m.val * (x - a).val : ℕ) : ℂ) / (M : ℂ))) := by
    simpa [Equiv.subLeft_apply] using
      Equiv.sum_comp (Equiv.subLeft x) fun a : ZMod M ↦
        (if a ∈ A then (1 : ℂ) else 0) *
          ((1 / (M : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((m.val * (x - a).val : ℕ) : ℂ) / (M : ℂ)))
  rw [hsubst, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cexp_fourier_phase_sub, indicatorVec_def]; ring

private lemma mulVec_maskTensorVec {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    (A : Finset (ZMod M)) (h0 : (0 : ZMod M) ∉ A) (hsym : ∀ a ∈ A, -a ∈ A)
    [DecidableRel (maskGraph K M A h0 hsym).Adj] (p : Fin K × ZMod M) :
    ((maskGraph K M A h0 hsym).adjMatrix ℂ) *ᵥ maskTensorVec K M hK p =
      (maskTensorEigval K M hK A p : ℂ) • maskTensorVec K M hK p := by
  have hadjC : (maskGraph K M A h0 hsym).adjMatrix ℂ =
      (Matrix.of fun _ _ : Fin K ↦ (1 : ℂ)) ⊗ₖ
        Matrix.circulant fun x : ZMod M ↦ if x ∈ A then (1 : ℂ) else 0 := by
    ext q₁ q₂
    simp only [SimpleGraph.adjMatrix_apply, maskGraph_adj_iff]
    rw [Matrix.kronecker_apply, Matrix.of_apply, one_mul, Matrix.circulant_apply]
    have hiff : q₂.2 - q₁.2 ∈ A ↔ q₁.2 - q₂.2 ∈ A :=
      ⟨fun h ↦ by simpa [neg_sub] using hsym _ h, fun h ↦ by simpa [neg_sub] using hsym _ h⟩
    by_cases hmem : q₂.2 - q₁.2 ∈ A
    · simp [hmem, hiff.mp hmem]
    · have hmem' : q₁.2 - q₂.2 ∉ A := fun h ↦ hmem (hiff.mpr h); simp [hmem, hmem']
  rw [hadjC]
  ext ⟨k, x⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.of_apply, one_mul,
    maskTensorVec, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hsum_k : (∑ k' : Fin K, maskJVec K hK p.1 k') =
      if p.1 = ⟨0, hK⟩ then (K : ℂ) else 0 := by
    by_cases hp0 : p.1 = ⟨0, hK⟩
    · simp [maskJVec, hp0]
    · simp only [hp0, ↓reduceIte, maskJVec]
      rw [← Finset.sum_subset (Finset.subset_univ ({p.1, ⟨0, hK⟩} : Finset (Fin K)))]
      · rw [Finset.sum_pair hp0]; simp [Ne.symm hp0]
      · intro k' _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; push Not at hnot
        simp [hnot.1, hnot.2]
  have hsum_x : (∑ y : ZMod M,
      (Matrix.circulant fun z : ZMod M ↦ if z ∈ A then (1 : ℂ) else 0) x y * sinusoid M p.2 y) =
      ((M : ℂ) * dftStar (indicatorVec A) p.2) * sinusoid M p.2 x := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (mulVec_sinusoid_circulant A p.2) x
  have hfactor :
      (∑ k' : Fin K, ∑ y : ZMod M,
        (Matrix.circulant fun z : ZMod M ↦ if z ∈ A then (1 : ℂ) else 0) x y *
          (maskJVec K hK p.1 k' * sinusoid M p.2 y)) =
        (∑ k' : Fin K, maskJVec K hK p.1 k') *
          (∑ y : ZMod M,
            (Matrix.circulant fun z : ZMod M ↦ if z ∈ A then (1 : ℂ) else 0) x y *
              sinusoid M p.2 y) := by
    simp_rw [← mul_left_comm (maskJVec K hK p.1 _), ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfactor, hsum_k, hsum_x]; simp only [maskTensorEigval]
  by_cases hp0 : p.1 = ⟨0, hK⟩
  · have hJ0 : maskJVec K hK ⟨0, hK⟩ k = 1 := by simp [maskJVec]
    simp only [hp0, ↓reduceIte, hJ0, Complex.ofReal_mul, Complex.ofReal_natCast,
      dftStar_indicatorVec_real_of_neg_mem A hsym p.2]; ring
  · simp [hp0]

private lemma linearIndependent_maskJVec (K : ℕ) (hK : 1 ≤ K) :
    LinearIndependent ℂ (maskJVec K hK) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc_eq : ∀ j : Fin K, j ≠ ⟨0, hK⟩ → c j = -c ⟨0, hK⟩ := by
    intro j hj; have hval := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    have hsub : ∑ i : Fin K, c i * maskJVec K hK i j =
        ∑ i ∈ ({⟨0, hK⟩, j} : Finset (Fin K)), c i * maskJVec K hK i j := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]; intro i _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; push Not at hnot
      simp [maskJVec, hnot.1, hj, Ne.symm hnot.2]
    rw [hsub, Finset.sum_pair hj.symm] at hval
    simp only [maskJVec, ↓reduceIte, hj] at hval; linear_combination hval
  have h0val := congrFun hc ⟨0, hK⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0val
  have hsum0 : ∑ i : Fin K, c i * maskJVec K hK i ⟨0, hK⟩ =
      c ⟨0, hK⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hK⟩, c i * (-1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hK⟩)]
    refine congrArg₂ (· + ·) (by simp [maskJVec]) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hne : i ≠ ⟨0, hK⟩ := (Finset.mem_erase.mp hi).1; simp [maskJVec, hne, Ne.symm hne]
  rw [hsum0] at h0val
  have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hK⟩, c i * (-1) =
      ((K - 1 : ℕ) : ℂ) * c ⟨0, hK⟩ := by
    have hterm : ∀ i ∈ Finset.univ.erase ⟨0, hK⟩, c i * (-1) = c ⟨0, hK⟩ := fun i hi ↦ by
      rw [hc_eq i (Finset.mem_erase.mp hi).1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrest] at h0val
  have hKc : (K : ℂ) * c ⟨0, hK⟩ = 0 := by
    have hsub : ((K - 1 : ℕ) : ℂ) = (K : ℂ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
    rw [hsub] at h0val; linear_combination h0val
  have hc0 : c ⟨0, hK⟩ = 0 :=
    (mul_eq_zero.mp hKc).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  intro j; by_cases hj : j = ⟨0, hK⟩
  · subst hj; exact hc0
  · rw [hc_eq j hj, hc0, neg_zero]

private lemma linearIndependent_sinusoid (M : ℕ) [NeZero M] :
    LinearIndependent ℂ (sinusoid M) := by
  rw [Fintype.linearIndependent_iff]; intro c hc m₀
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdot : ∑ x : ZMod M, (∑ m : ZMod M, c m • sinusoid M m) x *
      starRingEnd ℂ (sinusoid M m₀ x) = 0 := by rw [hc]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hdot
  rw [Finset.sum_comm] at hdot
  have horth : ∀ m : ZMod M,
      ∑ x : ZMod M, c m * sinusoid M m x * starRingEnd ℂ (sinusoid M m₀ x) =
        if m = m₀ then c m₀ * (1 / (M : ℂ)) else 0 := by
    intro m; by_cases hm : m = m₀
    · subst hm
      simp only [↓reduceIte, sinusoid_def, map_mul, map_div₀, map_one, Complex.conj_natCast]
      have hterm : ∀ x : ZMod M,
          c m * ((1 / (M : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((m.val * x.val : ℕ) : ℂ) / (M : ℂ))) *
            ((1 / (M : ℂ)) *
              starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
                ((m.val * x.val : ℕ) : ℂ) / (M : ℂ)))) =
            c m * (1 / ((M : ℂ) * (M : ℂ))) := fun x ↦ by
        rw [← Complex.exp_conj]
        have hconj : starRingEnd ℂ (2 * (↑Real.pi : ℂ) * Complex.I *
            ((m.val * x.val : ℕ) : ℂ) / (M : ℂ)) =
            -(2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * x.val : ℕ) : ℂ) / (M : ℂ)) := by
          simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
            map_ofNat]; ring
        rw [hconj, mul_assoc (c m), mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero]; ring
      rw [Finset.sum_congr rfl (fun x _ ↦ hterm x), Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul]; field_simp [hMne]
    · simp only [hm, ↓reduceIte]
      let d : ZMod M := m - m₀
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hm
      have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h ↦ hd_ne ((ZMod.val_eq_zero d).mp h))
      have hd_lt : d.val < M := ZMod.val_lt d
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d.val : ℂ) / (M : ℂ))
      have hζ_pow : ζ ^ M = 1 := by
        rw [← Complex.exp_nat_mul]
        have hexp : (M : ℂ) * (2 * (↑Real.pi : ℂ) * Complex.I * (d.val : ℂ) / (M : ℂ)) =
            2 * (↑Real.pi : ℂ) * Complex.I * ((d.val : ℤ) : ℂ) := by
          field_simp [hMne]; push_cast; ring
        rw [hexp, complex_exp_two_pi_mul_I_int]
      have hζ_ne1 : ζ ≠ 1 := by
        rw [ne_eq, Complex.exp_eq_one_iff]; rintro ⟨n, hn⟩
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        have him : 2 * Real.pi * (d.val : ℝ) / (M : ℝ) = (n : ℝ) * (2 * Real.pi) := by
          have h1 := congrArg Complex.im hn
          have hnum : (2 * (↑Real.pi : ℂ) * Complex.I * (d.val : ℂ) / (M : ℂ)).im =
              2 * Real.pi * (d.val : ℝ) / (M : ℝ) := by
            simp only [div_eq_mul_inv, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
              Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.natCast_im, Complex.natCast_re,
              Complex.inv_im, Complex.inv_re, Complex.normSq_natCast, Complex.re_ofNat,
              Complex.im_ofNat]
            field_simp [hM_pos.ne']; ring
          rw [hnum] at h1; simpa [Complex.mul_im] using h1
        have heq_real : (d.val : ℝ) = (n : ℝ) * (M : ℝ) := by
          have h2 : 2 * Real.pi * (d.val : ℝ) = (n : ℝ) * (2 * Real.pi) * (M : ℝ) :=
            (div_eq_iff hM_pos.ne').mp him
          nlinarith
        have heq_int : (d.val : ℤ) = n * (M : ℤ) := by exact_mod_cast heq_real
        have hle := Nat.le_of_dvd hd_pos (Int.ofNat_dvd.mp ⟨n, by linarith⟩); omega
      have hgeom : ∑ x : ZMod M, ζ ^ x.val = 0 := by
        have hfin : ∑ x : ZMod M, ζ ^ x.val = ∑ k ∈ Finset.range M, ζ ^ k :=
          Finset.sum_bij (fun (x : ZMod M) _ ↦ x.val)
            (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
            (fun _ _ _ _ h ↦ ZMod.val_injective M h)
            (fun k hk ↦ ⟨(k : ZMod M), Finset.mem_univ _,
              ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
            (fun _ _ ↦ rfl)
        rw [hfin, geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div]
      have hterm : ∀ x : ZMod M,
          c m * sinusoid M m x * starRingEnd ℂ (sinusoid M m₀ x) =
            (c m * (1 / ((M : ℂ) * (M : ℂ)))) * ζ ^ x.val := fun x ↦ by
        simp only [sinusoid_def, map_mul, map_div₀, map_one, Complex.conj_natCast, ζ,
          ← Complex.exp_nat_mul]
        rw [← Complex.exp_conj]
        have hconj : starRingEnd ℂ (2 * (↑Real.pi : ℂ) * Complex.I *
            ((m₀.val * x.val : ℕ) : ℂ) / (M : ℂ)) =
            -(2 * (↑Real.pi : ℂ) * Complex.I * ((m₀.val * x.val : ℕ) : ℂ) / (M : ℂ)) := by
          simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
            map_ofNat]; ring
        rw [hconj]
        have hph := cexp_fourier_phase_sub x m d; rw [sub_sub_self] at hph
        have hcomm_m₀ : ((m₀.val * x.val : ℕ) : ℂ) = ((x.val * m₀.val : ℕ) : ℂ) := by
          push_cast; ring
        have hcomm_m : ((m.val * x.val : ℕ) : ℂ) = ((x.val * m.val : ℕ) : ℂ) := by
          push_cast; ring
        have hexp_sub :
            Complex.exp (2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * x.val : ℕ) : ℂ) / (M : ℂ) +
              -(2 * (↑Real.pi : ℂ) * Complex.I * ((m₀.val * x.val : ℕ) : ℂ) / (M : ℂ))) =
              Complex.exp (2 * (↑Real.pi : ℂ) * Complex.I * ((x.val * m.val : ℕ) : ℂ) / (M : ℂ)) *
                (Complex.exp (2 * (↑Real.pi : ℂ) * Complex.I *
                  ((x.val * m₀.val : ℕ) : ℂ) / (M : ℂ)))⁻¹ := by
          rw [← Complex.exp_neg, ← Complex.exp_add, hcomm_m, hcomm_m₀]
        have hexp_mul :
            (x.val : ℕ) * (2 * (↑Real.pi : ℂ) * Complex.I * (d.val : ℂ) / (M : ℂ)) =
              2 * (↑Real.pi : ℂ) * Complex.I * ((x.val * d.val : ℕ) : ℂ) / (M : ℂ) := by
          push_cast; ring
        have hneg : Complex.exp (-2 * (↑Real.pi : ℂ) * Complex.I *
            ((x.val * d.val : ℕ) : ℂ) / (M : ℂ)) *
            Complex.exp (2 * (↑Real.pi : ℂ) * Complex.I *
              ((x.val * d.val : ℕ) : ℂ) / (M : ℂ)) = 1 := by
          rw [← Complex.exp_add]
          have hz : -2 * (↑Real.pi : ℂ) * Complex.I * ((x.val * d.val : ℕ) : ℂ) / (M : ℂ) +
              2 * (↑Real.pi : ℂ) * Complex.I * ((x.val * d.val : ℕ) : ℂ) / (M : ℂ) = 0 := by ring
          rw [hz, Complex.exp_zero]
        have hexp_ne : Complex.exp (2 * (↑Real.pi : ℂ) * Complex.I *
            ((x.val * m.val : ℕ) : ℂ) / (M : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        have hinv : (Complex.exp (-2 * (↑Real.pi : ℂ) * Complex.I *
            ((x.val * d.val : ℕ) : ℂ) / (M : ℂ)))⁻¹ =
            Complex.exp (2 * (↑Real.pi : ℂ) * Complex.I *
              ((x.val * d.val : ℕ) : ℂ) / (M : ℂ)) := inv_eq_of_mul_eq_one_right hneg
        rw [hexp_mul, mul_assoc (c m), mul_mul_mul_comm, ← Complex.exp_add, hexp_sub, hph,
          mul_inv, mul_left_comm (Complex.exp _), mul_inv_cancel₀ hexp_ne, mul_one, hinv]; ring
      rw [Finset.sum_congr rfl (fun x _ ↦ hterm x), ← Finset.mul_sum, hgeom, mul_zero]
  rw [Finset.sum_congr rfl (fun m _ ↦ horth m), Finset.sum_ite_eq'] at hdot
  simp only [Finset.mem_univ, ↓reduceIte] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right (one_div_ne_zero hMne)

private lemma linearIndependent_maskTensorVec (K M : ℕ) (hK : 1 ≤ K) [NeZero M] :
    LinearIndependent ℂ (maskTensorVec K M hK) := by
  rw [Fintype.linearIndependent_iff]; intro c hc p
  have h1 := Fintype.linearIndependent_iff.mp (linearIndependent_maskJVec K hK)
  have h2 := Fintype.linearIndependent_iff.mp (linearIndependent_sinusoid M)
  have h_inner : ∑ m : ZMod M, c (p.1, m) • sinusoid M m = 0 := by
    ext x
    have hx : ∑ j : Fin K, (∑ m : ZMod M, c (j, m) * sinusoid M m x) • maskJVec K hK j = 0 := by
      ext k; have hkx := congrFun hc (k, x)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_prod_type, maskTensorVec, Finset.sum_mul] at hkx ⊢
      rw [← hkx]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have hp1 := h1 (fun j ↦ ∑ m : ZMod M, c (j, m) * sinusoid M m x) hx p.1
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hp1
  exact h2 (fun m ↦ c (p.1, m)) h_inner p.2

private lemma multiset_adjEigenvalues_maskGraph {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    (A : Finset (ZMod M)) (h0 : (0 : ZMod M) ∉ A) (hsym : ∀ a ∈ A, -a ∈ A)
    [DecidableRel (maskGraph K M A h0 hsym).Adj] :
    Multiset.map (maskGraph K M A h0 hsym).adjEigenvalues Finset.univ.val =
      Multiset.map (maskTensorEigval K M hK A) Finset.univ.val := by
  let G := maskGraph K M A h0 hsym
  let V := Fin K × ZMod M
  have hfin : Fintype.card V = Module.finrank ℂ (V → ℂ) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  let b : Module.Basis V ℂ (V → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' (maskTensorVec K M hK)
      (linearIndependent_maskTensorVec K M hK) hfin
  have hb_apply : ∀ p : V, b p = maskTensorVec K M hK p :=
    fun p ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (K := ℂ)
      (maskTensorVec K M hK) (linearIndependent_maskTensorVec K M hK) hfin) p
  let T : (V → ℂ) →ₗ[ℂ] (V → ℂ) := Matrix.toLin' (G.adjMatrix ℂ)
  have hdiag : LinearMap.toMatrix b b T =
      Matrix.diagonal fun p : V ↦ (maskTensorEigval K M hK A p : ℂ) := by
    ext q p; rw [LinearMap.toMatrix_apply, hb_apply p]
    have hTp : T (maskTensorVec K M hK p) =
        (maskTensorEigval K M hK A p : ℂ) • maskTensorVec K M hK p := by
      simpa [T, Matrix.toLin'_apply] using mulVec_maskTensorVec hK A h0 hsym p
    rw [hTp, ← hb_apply p, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hqp : p = q
    · subst hqp; simp
    · have hne : q ≠ p := Ne.symm hqp; simp [hqp, hne]
  have hcharC : (G.adjMatrix ℂ).charpoly =
      ∏ p : V, (Polynomial.X - Polynomial.C (maskTensorEigval K M hK A p : ℂ)) := by
    calc (G.adjMatrix ℂ).charpoly
        = T.charpoly := (Matrix.charpoly_toLin' (G.adjMatrix ℂ)).symm
      _ = (LinearMap.toMatrix b b T).charpoly := (LinearMap.charpoly_toMatrix (f := T) b).symm
      _ = ∏ p : V, (Polynomial.X - Polynomial.C (maskTensorEigval K M hK A p : ℂ)) := by
          rw [hdiag, Matrix.charpoly_diagonal]
  have hmap_adj : (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) = G.adjMatrix ℂ := by
    ext q₁ q₂; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hcharR_map : (G.adjMatrix ℂ).charpoly =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C ((G.adjEigenvalues i : ℝ) : ℂ)) := by
    rw [← hmap_adj, Matrix.charpoly_map, G.charpoly_adjMatrix_real_eq_prod, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hrootsC :
      Multiset.map (fun i : Fin (Fintype.card V) ↦ ((G.adjEigenvalues i : ℝ) : ℂ)) Finset.univ.val =
        Multiset.map (fun p : V ↦ (maskTensorEigval K M hK A p : ℂ)) Finset.univ.val := by
    rw [← Polynomial.roots_prod_X_sub_C_map, ← Polynomial.roots_prod_X_sub_C_map,
      ← hcharR_map, hcharC]
  have hrootsR :
      Multiset.map (algebraMap ℝ ℂ) (Multiset.map G.adjEigenvalues Finset.univ.val) =
        Multiset.map (algebraMap ℝ ℂ)
          (Multiset.map (maskTensorEigval K M hK A) Finset.univ.val) := by
    rw [Multiset.map_map, Multiset.map_map]; exact hrootsC
  exact Multiset.map_injective (RingHom.injective (algebraMap ℝ ℂ)) hrootsR

/-- **Lemma 5**: the normalized spectral gap of the mask graph $G(K, A)$ on $\mathrm{Fin}\,K \times
\mathbb{Z}_M$ equals $1 - \frac{M}{|A|} \|A\|_u$. -/
theorem spectralGap_maskGraph {K M : ℕ} (hK : 1 ≤ K) [NeZero M] (hKM : 1 < K * M)
    (A : Finset (ZMod M)) (hA : A.Nonempty) (h0 : (0 : ZMod M) ∉ A)
    (hsym : ∀ a ∈ A, -a ∈ A) [DecidableRel (maskGraph K M A h0 hsym).Adj] :
    spectralGap (maskGraph K M A h0 hsym) (K * A.card) =
      1 - (M : ℝ) / (A.card : ℝ) * fourierBias A := by
  let G := maskGraph K M A h0 hsym
  have hV : 1 < Fintype.card (Fin K × ZMod M) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]; exact hKM
  have hM_gt1 : 1 < M := by
    by_contra hM_le; have hM1 : M = 1 := by have := NeZero.pos M; omega
    subst hM1; obtain ⟨a, ha⟩ := hA; exact h0 (Subsingleton.elim a 0 ▸ ha)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hK)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hreg : G.IsRegularOfDegree (K * A.card) := isRegularOfDegree_maskGraph K M A h0 hsym
  let i₀ : Fin (Fintype.card (Fin K × ZMod M)) := ⟨0, lt_trans zero_lt_one hV⟩
  have hlam0 : G.adjEigenvalues i₀ = ((K * A.card : ℕ) : ℝ) :=
    adjEigenvalues_zero_eq_of_isRegularOfDegree G hreg hV
  have hroots := multiset_adjEigenvalues_maskGraph hK A h0 hsym
  have huniv_fin : Finset.univ.val = i₀ ::ₘ (Finset.univ.erase i₀).val :=
    (Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ i₀))).symm
  let p₀ : Fin K × ZMod M := (⟨0, hK⟩, 0)
  have huniv_prod : Finset.univ.val = p₀ ::ₘ (Finset.univ.erase p₀).val :=
    (Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ p₀))).symm
  have hp₀_val : maskTensorEigval K M hK A p₀ = ((K * A.card : ℕ) : ℝ) := by
    simp only [maskTensorEigval, p₀, ↓reduceIte, dftStar_def, ZMod.val_zero, CharP.cast_eq_zero,
      mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
    have hsumA : ∑ m' : ZMod M, indicatorVec A m' = (A.card : ℂ) := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · have h1 : ∑ m' ∈ A, indicatorVec A m' = ∑ _m' ∈ A, (1 : ℂ) :=
          Finset.sum_congr rfl fun m' hm' ↦ indicatorVec_of_mem hm'
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro m' _ hnm'; exact indicatorVec_of_notMem hnm'
    have hre_div : ((1 / (M : ℂ)) * (A.card : ℂ)).re = (A.card : ℝ) / (M : ℝ) := by
      have hcast : (1 / (M : ℂ)) * (A.card : ℂ) = Complex.ofReal ((A.card : ℝ) / (M : ℝ)) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [hsumA, hre_div]; field_simp [hM_pos.ne']; push_cast; ring
  rw [huniv_fin, huniv_prod, Multiset.map_cons, Multiset.map_cons, hlam0, hp₀_val] at hroots
  have hrest_roots :
      Multiset.map G.adjEigenvalues (Finset.univ.erase i₀).val =
        Multiset.map (maskTensorEigval K M hK A) (Finset.univ.erase p₀).val :=
    (Multiset.cons_inj_right _).mp hroots
  have habs_rest_roots :
      Multiset.map (fun i ↦ |G.adjEigenvalues i|) (Finset.univ.erase i₀).val =
        Multiset.map (fun p ↦ |maskTensorEigval K M hK A p|) (Finset.univ.erase p₀).val := by
    simpa [Multiset.map_map] using congrArg (Multiset.map abs) hrest_roots
  let M₂ : ℝ := (Finset.univ.erase i₀).sup' (fin_univ_erase_zero_nonempty hV)
    fun i ↦ |G.adjEigenvalues i|
  have hM₂_eq : M₂ = (K : ℝ) * (M : ℝ) * fourierBias A := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      have hmem : |G.adjEigenvalues i| ∈
          Multiset.map (fun p ↦ |maskTensorEigval K M hK A p|) (Finset.univ.erase p₀).val := by
        rw [← habs_rest_roots]; exact Multiset.mem_map.mpr ⟨i, hi, rfl⟩
      obtain ⟨p, hp, hpeq⟩ := Multiset.mem_map.mp hmem
      rw [← hpeq]; simp only [maskTensorEigval]
      split_ifs with hp1
      · have hp2_ne : p.2 ≠ 0 := fun hp2 ↦ (Finset.mem_erase.mp hp).1 (Prod.ext hp1 hp2)
        have hre_abs : |(dftStar (indicatorVec A) p.2).re| =
            ‖dftStar (indicatorVec A) p.2‖ := by
          have hreal := dftStar_indicatorVec_real_of_neg_mem A hsym p.2
          rw [← hreal, Complex.norm_real, Real.norm_eq_abs]; simp
        rw [abs_mul, abs_mul, abs_of_pos hK_pos, abs_of_pos hM_pos, hre_abs]
        exact mul_le_mul_of_nonneg_left (norm_dftStar_le_fourierBias A hp2_ne)
          (mul_nonneg (le_of_lt hK_pos) (le_of_lt hM_pos))
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg (le_of_lt hK_pos) (le_of_lt hM_pos)) (fourierBias_nonneg A)
    · rw [fourierBias_def_of_one_lt hM_gt1]
      have hKM_pos : 0 < (K : ℝ) * (M : ℝ) := mul_pos hK_pos hM_pos
      rw [← le_div_iff₀' hKM_pos]; refine Finset.sup'_le _ _ fun m hm ↦ ?_
      have hm_ne : m ≠ 0 := (Finset.mem_erase.mp hm).1
      let p : Fin K × ZMod M := (⟨0, hK⟩, m)
      have hp_mem : p ∈ Finset.univ.erase p₀ :=
        Finset.mem_erase.mpr ⟨fun h ↦ hm_ne (congrArg Prod.snd h), Finset.mem_univ _⟩
      have hmem : |maskTensorEigval K M hK A p| ∈
          Multiset.map (fun i ↦ |G.adjEigenvalues i|) (Finset.univ.erase i₀).val := by
        rw [habs_rest_roots]; exact Multiset.mem_map.mpr ⟨p, hp_mem, rfl⟩
      obtain ⟨i, hi, hieq⟩ := Multiset.mem_map.mp hmem
      have hre_abs : |(dftStar (indicatorVec A) m).re| =
          ‖dftStar (indicatorVec A) m‖ := by
        have hreal := dftStar_indicatorVec_real_of_neg_mem A hsym m
        rw [← hreal, Complex.norm_real, Real.norm_eq_abs]; simp
      have hp_val : |maskTensorEigval K M hK A p| =
          (K : ℝ) * (M : ℝ) * ‖dftStar (indicatorVec A) m‖ := by
        simp only [maskTensorEigval, p, ↓reduceIte, abs_mul, abs_of_pos hK_pos,
          abs_of_pos hM_pos, hre_abs]
      rw [le_div_iff₀' hKM_pos, ← hp_val, ← hieq]
      exact Finset.le_sup' (fun j ↦ |G.adjEigenvalues j|) hi
  rw [spectralGap_def hV, hlam0]
  change (1 / ((K * A.card : ℕ) : ℝ)) * (((K * A.card : ℕ) : ℝ) - M₂) = _
  rw [hM₂_eq]; push_cast; field_simp [hK_pos.ne', hA_pos.ne']

/-- The spectral gap of the mask graph $G(K, A)$ is always at most `1`. -/
theorem spectralGap_maskGraph_le_one {K M : ℕ} (hK : 1 ≤ K) [NeZero M] (hKM : 1 < K * M)
    (A : Finset (ZMod M)) (hA : A.Nonempty) (h0 : (0 : ZMod M) ∉ A)
    (hsym : ∀ a ∈ A, -a ∈ A) [DecidableRel (maskGraph K M A h0 hsym).Adj] :
    spectralGap (maskGraph K M A h0 hsym) (K * A.card) ≤ 1 := by
  rw [spectralGap_maskGraph hK hKM A hA h0 hsym]
  have hnonneg : 0 ≤ (M : ℝ) / (A.card : ℝ) * fourierBias A :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg A.card)) (fourierBias_nonneg A)
  linarith

end MaskGraphSpectrum

end Papers.arxiv_1303_4458
