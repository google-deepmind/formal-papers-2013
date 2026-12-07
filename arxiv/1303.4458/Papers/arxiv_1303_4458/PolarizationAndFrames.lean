module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Yutong Chen, Dustin G.
   Mixon, "Phase retrieval from power spectra of masked signals", arXiv:1303.4458 (v2),
   https://arxiv.org/abs/1303.4458. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_1303_4458.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Polarization Identity, Full-Spark Vertex Frames, and Modulation Trick

This module formalizes Section 2 of Bandeira, Chen, and Mixon (`arXiv:1303.4458v2`), establishing
the three-term cube-root polarization identity, phase propagation across connected components of
the induced mask graph, full-spark recovery from injective intensity measurements, the Vandermonde
characterization and deterministic construction of full-spark vertex frames, and the modulation
trick realizing polarized vertex combinations as masked discrete Fourier transforms.

## Main declarations

- `polarization_identity_complex`, `polarization_inner_eq`: three-term polarization identity
  (`Eq. (1)` / `\label{eq.polarization trick}`) expressing $\overline{\langle x, \varphi_i \rangle}
  \langle x, \varphi_j \rangle$ in terms of $|\langle x, \varphi_i + \omega^r \varphi_j \rangle|^2$.
- `orthogonal_vertex_card_lt_of_isFullSpark`, `hasInjectiveIntensities_maskEnsemble_of_isFullSpark`:
  at most $M - 1$ vertex vectors are orthogonal to any nonzero signal $x$, and a connected
  non-orthogonal component of size $\ge M$ yields `HasInjectiveIntensities` for `maskEnsemble`.
- `isFullSpark_vertexFrame_iff`, `deterministicMaskFreq`,
  `isFullSpark_vertexFrame_deterministicMaskFreq`: Vandermonde determinant characterization of
  full-spark vertex frames (`Lemma 2` / `\label{lemma.full spark phi_v}`) and the deterministic
  choice $\alpha_k = e^{2\pi i k / (KM)}$.
- `modulation_trick`, `modulation_mask_mem_maskEnsemble`: the modulation identity
  $D_k f_m + \omega^r D_{k'} f_{m'} = (D_k + \omega^r E^{m'-m} D_{k'}) f_m$ (`Lemma 3` /
  `\label{lemma.modulation trick}`) and membership of the resulting masks in `maskEnsemble`.

## Source correspondence

From `FourierMasks.tex` (`arXiv:1303.4458v2`, Section 2):
- `Eq. (1)` (`\label{eq.polarization trick}`, lines 102–106): `polarization_identity_complex`,
  `polarization_inner_eq`.
- Phase propagation & full-spark recovery (lines 108–112):
  `orthogonal_vertex_card_lt_of_isFullSpark`, `hasInjectiveIntensities_maskEnsemble_of_isFullSpark`.
- `Lemma 2` (`\label{lemma.full spark phi_v}`, lines 128–142): `isFullSpark_vertexFrame_iff`,
  `deterministicMaskFreq`, `isFullSpark_vertexFrame_deterministicMaskFreq`.
- `Lemma 3` (`\label{lemma.modulation trick}`, lines 146–166): `modulation_trick`,
  `modulation_mask_mem_maskEnsemble`.

## Formalization Notes

None (in `isFullSpark_vertexFrame_iff`, the standing non-degeneracy hypothesis `2 ≤ M` is stated
explicitly because for $M = 1$ the $1 \times K$ vertex frame is the all-ones row vector, which is
always full spark).
-/

public section

open Finset Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_1303_4458

/-! ### 1. Cube-Root Polarization Identity (Eq. 1) -/

section Polarization

private lemma omega3_mul_star : omega3 * starRingEnd ℂ omega3 = 1 := by
  rw [star_omega3, ← pow_succ', omega3_cube]

private lemma star_omega3_eq_inv : starRingEnd ℂ omega3 = omega3⁻¹ :=
  (inv_eq_of_mul_eq_one_right omega3_mul_star).symm

private lemma star_omega3_pow (r : ℕ) :
    starRingEnd ℂ (omega3 ^ r) = omega3 ^ (-(r : ℤ)) := by
  rw [map_pow, star_omega3_eq_inv, inv_pow, ← zpow_natCast, ← _root_.zpow_neg]

private lemma star_omega3_zpow_neg (r : ℕ) :
    starRingEnd ℂ (omega3 ^ (-(r : ℤ))) = omega3 ^ r := by
  rw [← star_omega3_pow r, starRingEnd_self_apply]

private lemma omega3_zpow_neg_one : omega3 ^ (-1 : ℤ) = omega3 ^ 2 := by
  rw [_root_.zpow_neg_one, ← star_omega3_eq_inv, star_omega3]

private lemma omega3_zpow_neg_two : omega3 ^ (-2 : ℤ) = omega3 := by
  have h : (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) := by norm_num
  rw [h, zpow_add₀ (mul_ne_zero_iff.mp (omega3_mul_star ▸ one_ne_zero)).1,
    omega3_zpow_neg_one]
  calc omega3 ^ 2 * omega3 ^ 2 = omega3 ^ 3 * omega3 := by ring
    _ = omega3 := by rw [omega3_cube, one_mul]

/-- The three-term polarization identity on $\mathbb{C}$ using the primitive cube root of unity
$\omega = e^{2\pi i / 3}$:
$\overline{a} b = \frac{1}{3} \sum_{r=0}^2 \omega^r |a + \omega^{-r} b|^2$. -/
theorem polarization_identity_complex (a b : ℂ) :
    starRingEnd ℂ a * b =
      (1 / 3 : ℂ) * ∑ r ∈ Finset.range 3,
        omega3 ^ r * ((‖a + omega3 ^ (-(r : ℤ)) * b‖ ^ 2 : ℝ) : ℂ) := by
  have hterm (r : ℕ) :
      ((‖a + omega3 ^ (-(r : ℤ)) * b‖ ^ 2 : ℝ) : ℂ) =
        (a + omega3 ^ (-(r : ℤ)) * b) *
          (starRingEnd ℂ a + omega3 ^ r * starRingEnd ℂ b) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    congr 1
    rw [map_add, map_mul, star_omega3_zpow_neg r]
  simp only [hterm, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, neg_zero, zpow_zero, pow_zero, Nat.cast_one, pow_one, Nat.cast_ofNat,
    omega3_zpow_neg_one, omega3_zpow_neg_two]
  have h4 : omega3 ^ 4 = omega3 := by
    calc omega3 ^ 4 = omega3 ^ 3 * omega3 := by ring
      _ = omega3 := by rw [omega3_cube, one_mul]
  have h5 : omega3 ^ 5 = omega3 ^ 2 := by
    calc omega3 ^ 5 = omega3 ^ 3 * omega3 ^ 2 := by ring
      _ = omega3 ^ 2 := by rw [omega3_cube, one_mul]
  have h1 :
      1 * ((a + 1 * b) * (starRingEnd ℂ a + 1 * starRingEnd ℂ b)) +
        omega3 * ((a + omega3 ^ 2 * b) * (starRingEnd ℂ a + omega3 * starRingEnd ℂ b)) +
        omega3 ^ 2 * ((a + omega3 * b) * (starRingEnd ℂ a + omega3 ^ 2 * starRingEnd ℂ b)) =
      (1 + omega3 + omega3 ^ 2) * (a * starRingEnd ℂ a) +
        (1 + omega3 ^ 2 + omega3 ^ 4) * (a * starRingEnd ℂ b) +
        (1 + omega3 ^ 3 + omega3 ^ 3) * (starRingEnd ℂ a * b) +
        (1 + omega3 ^ 4 + omega3 ^ 5) * (b * starRingEnd ℂ b) := by
    ring
  rw [h1, h4, h5, one_add_omega3_add_omega3_sq, omega3_cube]
  have hcyc : 1 + omega3 ^ 2 + omega3 = 0 := by
    linear_combination one_add_omega3_add_omega3_sq
  rw [hcyc]
  ring

/-- **Eq. (1)**: for any signal $x \in \mathbb{C}^{\mathbb{Z}_M}$
and vectors $\varphi_i, \varphi_j \in \mathbb{C}^{\mathbb{Z}_M}$,
$\overline{\langle x, \varphi_i \rangle} \langle x, \varphi_j \rangle
= \frac{1}{3} \sum_{r=0}^2 \omega^r
  |\langle x, \varphi_i \rangle + \omega^{-r} \langle x, \varphi_j \rangle|^2
= \frac{1}{3} \sum_{r=0}^2 \omega^r |\langle x, \varphi_i + \omega^r \varphi_j \rangle|^2$. -/
theorem polarization_inner_eq {M : ℕ} [NeZero M] (x φi φj : ZMod M → ℂ) :
    (starRingEnd ℂ (signalInner x φi) * signalInner x φj =
      (1 / 3 : ℂ) * ∑ r ∈ Finset.range 3,
        omega3 ^ r *
          ((‖signalInner x φi + omega3 ^ (-(r : ℤ)) * signalInner x φj‖ ^ 2 : ℝ) : ℂ)) ∧
    ((1 / 3 : ℂ) * ∑ r ∈ Finset.range 3,
        omega3 ^ r *
          ((‖signalInner x φi +
            omega3 ^ (-(r : ℤ)) * signalInner x φj‖ ^ 2 : ℝ) : ℂ) =
      (1 / 3 : ℂ) * ∑ r ∈ Finset.range 3,
        omega3 ^ r * ((‖signalInner x (φi + omega3 ^ r • φj)‖ ^ 2 : ℝ) : ℂ)) := by
  refine ⟨polarization_identity_complex (signalInner x φi) (signalInner x φj), ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [signalInner_add_right, signalInner_smul_right, star_omega3_pow]

end Polarization

/-! ### 2. Modulation Trick (Lemma 3) -/

section ModulationTrick

private lemma modulationMatrix_pow_eq_diagonal (M : ℕ) [NeZero M] (k : ℕ) :
    modulationMatrix M ^ k = Matrix.diagonal fun ℓ : ZMod M ↦
      Complex.exp (2 * Real.pi * Complex.I * ((k * ℓ.val : ℕ) : ℂ) / (M : ℂ)) := by
  rw [modulationMatrix_def, Matrix.diagonal_pow]
  congr 1
  ext ℓ
  rw [Pi.pow_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma modulationMatrix_pow_apply_self (M : ℕ) [NeZero M] (k : ℕ) (ℓ : ZMod M) :
    (modulationMatrix M ^ k) ℓ ℓ =
      Complex.exp (2 * Real.pi * Complex.I * ((k * ℓ.val : ℕ) : ℂ) / (M : ℂ)) := by
  rw [modulationMatrix_pow_eq_diagonal, Matrix.diagonal_apply_eq]

private lemma modulationMatrix_pow_apply_of_ne (M : ℕ) [NeZero M] (k : ℕ)
    {ℓ ℓ' : ZMod M} (h : ℓ ≠ ℓ') :
    (modulationMatrix M ^ k) ℓ ℓ' = 0 := by
  rw [modulationMatrix_pow_eq_diagonal, Matrix.diagonal_apply_ne _ h]

/-- **Lemma 3**: for any scalars
$\alpha_1, \alpha_2 \in \mathbb{C}$, frequencies $m, m' \in \mathbb{Z}_M$, and $r \in \mathbb{N}$,
$D_{\alpha_1} f_m + \omega^r D_{\alpha_2} f_{m'}
= (D_{\alpha_1} + \omega^r E^{m' - m} D_{\alpha_2}) f_m$. -/
theorem modulation_trick {M : ℕ} [NeZero M] (α₁ α₂ : ℂ) (m m' : ZMod M) (r : ℕ) :
    diagMask M α₁ *ᵥ sinusoid M m + omega3 ^ r • (diagMask M α₂ *ᵥ sinusoid M m') =
      (diagMask M α₁ + omega3 ^ r • (modulationMatrix M ^ (m' - m).val * diagMask M α₂)) *ᵥ
        sinusoid M m := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec]
  congr 2
  rw [modulationMatrix_pow_eq_diagonal, diagMask_def, Matrix.diagonal_mul_diagonal]
  ext ℓ
  simp only [Matrix.mulVec_diagonal, sinusoid_def]
  have hcomm (x y z w : ℂ) : x * y * (z * w) = y * z * (x * w) := by ring
  have hmod : ((m' - m).val + m.val) % M = m'.val := by
    have hcast : (((m' - m).val + m.val : ℕ) : ZMod M) = m' := by
      push_cast
      rw [ZMod.natCast_zmod_val (m' - m), ZMod.natCast_zmod_val m, sub_add_cancel]
    rw [← ZMod.val_natCast, hcast]
  have hdiv : ((m' - m).val + m.val) = M * (((m' - m).val + m.val) / M) + m'.val := by
    rw [← hmod]
    exact (Nat.div_add_mod _ _).symm
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmul : (((m' - m).val + m.val) * ℓ.val : ℕ) =
      M * (((m' - m).val + m.val) / M * ℓ.val) + m'.val * ℓ.val := by
    calc ((m' - m).val + m.val) * ℓ.val
        = (M * (((m' - m).val + m.val) / M) + m'.val) * ℓ.val := by
            conv_lhs => rw [hdiv]
      _ = M * (((m' - m).val + m.val) / M * ℓ.val) + m'.val * ℓ.val := by ring
  have hmulC : ((((m' - m).val + m.val) * ℓ.val : ℕ) : ℂ) =
      (M : ℂ) * ((((m' - m).val + m.val) / M * ℓ.val : ℕ) : ℂ) +
        ((m'.val * ℓ.val : ℕ) : ℂ) := by
    exact_mod_cast hmul
  have hexp :
      2 * (↑Real.pi : ℂ) * Complex.I * (((m' - m).val * ℓ.val : ℕ) : ℂ) / (M : ℂ) +
        2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * ℓ.val : ℕ) : ℂ) / (M : ℂ) =
      2 * (↑Real.pi : ℂ) * Complex.I * ((m'.val * ℓ.val : ℕ) : ℂ) / (M : ℂ) +
        ((((m' - m).val + m.val) / M * ℓ.val : ℕ) : ℂ) * (2 * (↑Real.pi : ℂ) * Complex.I) := by
    calc 2 * (↑Real.pi : ℂ) * Complex.I * (((m' - m).val * ℓ.val : ℕ) : ℂ) / (M : ℂ) +
          2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * ℓ.val : ℕ) : ℂ) / (M : ℂ)
        = 2 * (↑Real.pi : ℂ) * Complex.I *
            ((((m' - m).val + m.val) * ℓ.val : ℕ) : ℂ) / (M : ℂ) := by
          push_cast
          ring
      _ = 2 * (↑Real.pi : ℂ) * Complex.I *
            ((M : ℂ) * ((((m' - m).val + m.val) / M * ℓ.val : ℕ) : ℂ) +
              ((m'.val * ℓ.val : ℕ) : ℂ)) / (M : ℂ) := by
          rw [hmulC]
      _ = 2 * (↑Real.pi : ℂ) * Complex.I * ((m'.val * ℓ.val : ℕ) : ℂ) / (M : ℂ) +
            ((((m' - m).val + m.val) / M * ℓ.val : ℕ) : ℂ) *
              (2 * (↑Real.pi : ℂ) * Complex.I) := by
          field_simp [hM]
          ring
  rw [hcomm, ← Complex.exp_add, mul_assoc (α₂ ^ ℓ.val), hexp, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Every auxiliary mask $D_k + \omega^r E^a D_{k'}$ with $k' \le k$, $r \in \mathrm{Fin}\,3$, and
$a \in A$ belongs to `maskEnsemble K M α A`. -/
theorem modulation_mask_mem_maskEnsemble {K M : ℕ} [NeZero M] (α : Fin K → ℂ)
    {A : Finset (ZMod M)} {k k' : Fin K} (hk : k' ≤ k) (r : Fin 3) {a : ZMod M} (ha : a ∈ A) :
    diagMask M (α k) + omega3 ^ (r : ℕ) • (modulationMatrix M ^ a.val * diagMask M (α k')) ∈
      maskEnsemble K M α A := by
  rw [maskEnsemble_def, Finset.mem_union]
  refine Or.inr (Finset.mem_image.mpr ?_)
  refine ⟨((k, k'), (r, a)), ?_, ?_⟩
  · simp [hk, ha]
  · rw [modulationMatrix_pow_eq_diagonal]

end ModulationTrick

/-! ### 3. Phase Propagation and Full-Spark Recovery -/

section PhasePropagation

private lemma eq_zero_of_forall_mem_signalInner_eq_zero {M : ℕ} [NeZero M]
    {ι : Type*} (Φ : Matrix (Fin M) ι ℂ) {T : Finset ι}
    (hTcard : T.card = M) (hTli : LinearIndependent ℂ fun j : T ↦ Matrix.frameCol Φ j.1)
    {z : ZMod M → ℂ}
    (hz : ∀ j ∈ T, signalInner z (fun m' : ZMod M ↦ Φ ⟨m'.val, ZMod.val_lt m'⟩ j) = 0) :
    z = 0 := by
  have hfin : Fintype.card T = Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin, Fintype.card_coe, hTcard]
  have hspan : Submodule.span ℂ (Set.range fun j : T ↦ Matrix.frameCol Φ j.1) = ⊤ :=
    hTli.span_eq_top_of_card_eq_finrank' hfin
  let w : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 fun ℓ : Fin M ↦ z (ℓ.val : ZMod M)
  have horth_gen : ∀ j : T, inner ℂ (Matrix.frameCol Φ j.1) w = 0 := by
    intro j
    rw [PiLp.inner_apply]
    have hsum : (∑ ℓ : Fin M, inner ℂ (Matrix.frameCol Φ j.1 ℓ) (w ℓ)) =
        signalInner z (fun m' : ZMod M ↦ Φ ⟨m'.val, ZMod.val_lt m'⟩ j.1) := by
      rw [signalInner_def]
      refine (Fintype.sum_bijective (fun m' : ZMod M ↦ (⟨m'.val, ZMod.val_lt m'⟩ : Fin M))
        ⟨fun m₁ m₂ h ↦ ZMod.val_injective M (congrArg Fin.val h),
          fun ℓ ↦ ⟨(ℓ.val : ZMod M), Fin.ext (ZMod.val_natCast_of_lt ℓ.isLt)⟩⟩
        (fun m' : ZMod M ↦ z m' * starRingEnd ℂ (Φ ⟨m'.val, ZMod.val_lt m'⟩ j.1))
        (fun ℓ : Fin M ↦ inner ℂ (Matrix.frameCol Φ j.1 ℓ) (w ℓ))
        fun m' ↦ ?_).symm
      simp only [Matrix.frameCol_apply, RCLike.inner_apply, ZMod.natCast_zmod_val, w]
    rw [hsum]
    exact hz j.1 j.2
  have horth_all : ∀ v : EuclideanSpace ℂ (Fin M), inner ℂ v w = 0 := by
    intro v
    have hv : v ∈ Submodule.span ℂ (Set.range fun j : T ↦ Matrix.frameCol Φ j.1) := by
      rw [hspan]
      exact Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      exact horth_gen j
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [inner_smul_left, ih, mul_zero]
  have hw0 : w = 0 := inner_self_eq_zero.mp (horth_all w)
  ext m'
  have hm := congrArg (fun u : EuclideanSpace ℂ (Fin M) ↦ u ⟨m'.val, ZMod.val_lt m'⟩) hw0
  simpa [w, ZMod.natCast_zmod_val] using hm

/-- Any nonzero signal $x \in \mathbb{C}^{\mathbb{Z}_M}$ is orthogonal to at most $M - 1$ columns
of a full-spark matrix $\Phi \in \mathbb{C}^{M \times \iota}$. -/
theorem orthogonal_vertex_card_lt_of_isFullSpark {M : ℕ} [NeZero M]
    {ι : Type*} [Fintype ι] (Φ : Matrix (Fin M) ι ℂ) (hspark : Φ.IsFullSpark)
    {x : ZMod M → ℂ} (hx : x ≠ 0) :
    (Finset.univ.filter fun j : ι ↦
      signalInner x (fun m' : ZMod M ↦ Φ ⟨m'.val, ZMod.val_lt m'⟩ j) = 0).card < M := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hTle : T.card ≤ Fintype.card (Fin M) := by simp [hTcard]
  have hTli : LinearIndependent ℂ fun j : T ↦ Matrix.frameCol Φ j.1 := by
    have hnot := (Matrix.isFullSpark_iff_forall_card_le hspark.card_lt).mp hspark T hTle
    rwa [Matrix.isLinearlyDependentSubfamily_iff, not_not] at hnot
  have hx0 : x = 0 := eq_zero_of_forall_mem_signalInner_eq_zero Φ hTcard hTli fun j hj ↦
    (Finset.mem_filter.mp (hTsub hj)).2
  exact hx hx0

private lemma vertexFrame_col_eq {K M : ℕ} [NeZero M] (α : Fin K → ℂ) (p : Fin K × ZMod M) :
    (fun m' : ZMod M ↦ vertexFrame K M α ⟨m'.val, ZMod.val_lt m'⟩ p) =
      diagMask M (α p.1) *ᵥ sinusoid M p.2 := by
  ext m'
  rw [vertexFrame_def, Matrix.of_apply, ZMod.natCast_zmod_val]

private lemma signalInner_sq_eq_of_diag_mem {K M : ℕ} [NeZero M] {α : Fin K → ℂ}
    {A : Finset (ZMod M)} {x y : ZMod M → ℂ}
    (hmeas : ∀ D ∈ maskEnsemble K M α A, ∀ m : ZMod M,
      ‖dftStar (Dᴴ *ᵥ x) m‖ ^ 2 = ‖dftStar (Dᴴ *ᵥ y) m‖ ^ 2)
    {d : ZMod M → ℂ} (hd : Matrix.diagonal d ∈ maskEnsemble K M α A) (m : ZMod M) :
    ‖signalInner x ((Matrix.diagonal d) *ᵥ sinusoid M m)‖ ^ 2 =
      ‖signalInner y ((Matrix.diagonal d) *ᵥ sinusoid M m)‖ ^ 2 := by
  rw [← dftStar_conjTranspose_diagonal_mulVec, ← dftStar_conjTranspose_diagonal_mulVec]
  exact hmeas (Matrix.diagonal d) hd m

private lemma diagMask_mem_maskEnsemble {K M : ℕ} [NeZero M] (α : Fin K → ℂ)
    (A : Finset (ZMod M)) (k : Fin K) :
    diagMask M (α k) ∈ maskEnsemble K M α A := by
  rw [maskEnsemble_def, Finset.mem_union]
  exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ k))

private lemma phase_propagate_step {K M : ℕ} [NeZero M] {α : Fin K → ℂ}
    {A : Finset (ZMod M)} (h0 : (0 : ZMod M) ∉ A) (hsym : ∀ a ∈ A, -a ∈ A)
    {x y : ZMod M → ℂ}
    (hmeas : ∀ D ∈ maskEnsemble K M α A, ∀ m : ZMod M,
      ‖dftStar (Dᴴ *ᵥ x) m‖ ^ 2 = ‖dftStar (Dᴴ *ᵥ y) m‖ ^ 2)
    {p q : Fin K × ZMod M}
    (hp : signalInner x (diagMask M (α p.1) *ᵥ sinusoid M p.2) ≠ 0)
    (hadj : (maskGraph K M A h0 hsym).Adj p q)
    {θ : ℝ}
    (hphase_p : signalInner y (diagMask M (α p.1) *ᵥ sinusoid M p.2) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        signalInner x (diagMask M (α p.1) *ᵥ sinusoid M p.2)) :
    signalInner y (diagMask M (α q.1) *ᵥ sinusoid M q.2) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        signalInner x (diagMask M (α q.1) *ᵥ sinusoid M q.2) := by
  let φ : Fin K × ZMod M → ZMod M → ℂ := fun u ↦ diagMask M (α u.1) *ᵥ sinusoid M u.2
  have hcross_dir (u v : Fin K × ZMod M) (huv : v.2 - u.2 ∈ A) (hku : v.1 ≤ u.1) :
      starRingEnd ℂ (signalInner x (φ u)) * signalInner x (φ v) =
        starRingEnd ℂ (signalInner y (φ u)) * signalInner y (φ v) := by
    rw [(polarization_inner_eq x (φ u) (φ v)).1, (polarization_inner_eq x (φ u) (φ v)).2,
      (polarization_inner_eq y (φ u) (φ v)).1, (polarization_inner_eq y (φ u) (φ v)).2]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases lt_trichotomy r 3 with hr | hr | hr
    · let r3 : Fin 3 := ⟨r, hr⟩
      have hmod := modulation_trick (α u.1) (α v.1) u.2 v.2 r3
      have hmem := modulation_mask_mem_maskEnsemble α hku r3 huv
      have hdiag :
          diagMask M (α u.1) +
            omega3 ^ (r3 : ℕ) • (modulationMatrix M ^ (v.2 - u.2).val * diagMask M (α v.1)) =
          Matrix.diagonal fun ℓ : ZMod M ↦
            α u.1 ^ ℓ.val +
              omega3 ^ r *
                (Complex.exp ((2 : ℂ) * Real.pi * Complex.I *
                  (((v.2 - u.2).val * ℓ.val : ℕ) : ℂ) / (M : ℂ)) * α v.1 ^ ℓ.val) := by
        rw [modulationMatrix_pow_eq_diagonal, diagMask_def, diagMask_def,
          Matrix.diagonal_mul_diagonal]
        ext ℓ ℓ'
        by_cases hℓ : ℓ = ℓ'
        · subst hℓ
          rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
            Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
        · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hℓ,
            Matrix.diagonal_apply_ne _ hℓ, Matrix.diagonal_apply_ne _ hℓ, smul_eq_mul,
            mul_zero, add_zero]
      rw [hdiag] at hmod hmem
      have hsq := signalInner_sq_eq_of_diag_mem hmeas hmem u.2
      rw [← hmod] at hsq
      exact congrArg (fun t : ℝ ↦ omega3 ^ r * (t : ℂ)) hsq
    · simp at ‹r ∈ Finset.range 3›; omega
    · simp at ‹r ∈ Finset.range 3›; omega
  have hcross :
      starRingEnd ℂ (signalInner x (φ p)) * signalInner x (φ q) =
        starRingEnd ℂ (signalInner y (φ p)) * signalInner y (φ q) := by
    rw [maskGraph_adj_iff] at hadj
    by_cases hk : q.1 ≤ p.1
    · exact hcross_dir p q hadj hk
    · have hk' : p.1 ≤ q.1 := le_of_not_ge hk
      have hadj' : p.2 - q.2 ∈ A := by
        simpa [neg_sub] using hsym _ hadj
      have hrev := hcross_dir q p hadj' hk'
      have hconj := congrArg (starRingEnd ℂ) hrev
      simp only [map_mul, starRingEnd_self_apply] at hconj
      simpa [mul_comm] using hconj
  change signalInner y (φ p) = Complex.exp ((θ : ℂ) * Complex.I) * signalInner x (φ p) at hphase_p
  change signalInner y (φ q) = Complex.exp ((θ : ℂ) * Complex.I) * signalInner x (φ q)
  rw [hphase_p, map_mul] at hcross
  have hstar_exp :
      starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    have hexp : (θ : ℂ) * -Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
    rw [hexp, Complex.exp_zero]
  have hmul := congrArg (fun z : ℂ ↦ Complex.exp ((θ : ℂ) * Complex.I) * z) hcross
  have hcancel :
      Complex.exp ((θ : ℂ) * Complex.I) *
        (starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) *
          starRingEnd ℂ (signalInner x (φ p)) * signalInner y (φ q)) =
      starRingEnd ℂ (signalInner x (φ p)) * signalInner y (φ q) := by
    calc Complex.exp ((θ : ℂ) * Complex.I) *
          (starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) *
            starRingEnd ℂ (signalInner x (φ p)) * signalInner y (φ q))
        = (Complex.exp ((θ : ℂ) * Complex.I) *
            starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I))) *
            (starRingEnd ℂ (signalInner x (φ p)) * signalInner y (φ q)) := by ring
      _ = starRingEnd ℂ (signalInner x (φ p)) * signalInner y (φ q) := by
            rw [mul_comm (Complex.exp _), hstar_exp, one_mul]
  rw [hcancel] at hmul
  have hp_star : starRingEnd ℂ (signalInner x (φ p)) ≠ 0 := star_ne_zero.mpr hp
  refine mul_left_cancel₀ hp_star ?_
  calc starRingEnd ℂ (signalInner x (φ p)) * signalInner y (φ q)
      = Complex.exp ((θ : ℂ) * Complex.I) *
          (starRingEnd ℂ (signalInner x (φ p)) * signalInner x (φ q)) := hmul.symm
    _ = starRingEnd ℂ (signalInner x (φ p)) *
          (Complex.exp ((θ : ℂ) * Complex.I) * signalInner x (φ q)) := by ring

private lemma phase_propagate_reachable {K M : ℕ} [NeZero M] {α : Fin K → ℂ}
    {A : Finset (ZMod M)} (h0 : (0 : ZMod M) ∉ A) (hsym : ∀ a ∈ A, -a ∈ A)
    {x y : ZMod M → ℂ}
    (hmeas : ∀ D ∈ maskEnsemble K M α A, ∀ m : ZMod M,
      ‖dftStar (Dᴴ *ᵥ x) m‖ ^ 2 = ‖dftStar (Dᴴ *ᵥ y) m‖ ^ 2)
    {θ : ℝ}
    {u v : {p : Fin K × ZMod M |
      signalInner x (diagMask M (α p.1) *ᵥ sinusoid M p.2) ≠ 0}}
    (hreach : ((maskGraph K M A h0 hsym).induce
      {p : Fin K × ZMod M |
        signalInner x (diagMask M (α p.1) *ᵥ sinusoid M p.2) ≠ 0}).Reachable u v)
    (hu : signalInner y (diagMask M (α u.1.1) *ᵥ sinusoid M u.1.2) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        signalInner x (diagMask M (α u.1.1) *ᵥ sinusoid M u.1.2)) :
    signalInner y (diagMask M (α v.1.1) *ᵥ sinusoid M v.1.2) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        signalInner x (diagMask M (α v.1.1) *ᵥ sinusoid M v.1.2) := by
  obtain ⟨walk⟩ := hreach
  induction walk with
  | nil => exact hu
  | @cons a b c hadj _ ih =>
    exact ih (phase_propagate_step h0 hsym hmeas a.2 hadj hu)

/-- If the vertex frame $\Phi_V$ has full spark and, for every nonzero signal $x$, the induced
mask graph on non-orthogonal vertices contains a connected component of cardinality at least $M$,
then `maskEnsemble K M α A` lends injective intensity measurements up to global phase. -/
theorem hasInjectiveIntensities_maskEnsemble_of_isFullSpark
    {K M : ℕ} (hK : 2 ≤ K) [NeZero M] {α : Fin K → ℂ}
    (hspark : (vertexFrame K M α).IsFullSpark)
    {A : Finset (ZMod M)} (h0 : (0 : ZMod M) ∉ A) (hsym : ∀ a ∈ A, -a ∈ A)
    (hconn : ∀ x : ZMod M → ℂ, x ≠ 0 →
      ∃ C : ((maskGraph K M A h0 hsym).induce
        {p : Fin K × ZMod M |
          signalInner x (diagMask M (α p.1) *ᵥ sinusoid M p.2) ≠ 0}).ConnectedComponent,
        M ≤ Nat.card C) :
    HasInjectiveIntensities (maskEnsemble K M α A) := by
  classical
  rw [hasInjectiveIntensities_def]
  intro x y hmeas
  let φ : Fin K × ZMod M → ZMod M → ℂ := fun p ↦ diagMask M (α p.1) *ᵥ sinusoid M p.2
  have hnorm_eq (p : Fin K × ZMod M) : ‖signalInner x (φ p)‖ = ‖signalInner y (φ p)‖ := by
    have hsq := signalInner_sq_eq_of_diag_mem hmeas (diagMask_mem_maskEnsemble α A p.1) p.2
    rw [← diagMask_def, sq, sq] at hsq
    nlinarith [norm_nonneg (signalInner x (φ p)), norm_nonneg (signalInner y (φ p))]
  by_cases hx : x = 0
  · subst hx
    have hMle : M ≤ Fintype.card (Fin K × ZMod M) := by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
      have hMpos : 0 < M := NeZero.pos M
      nlinarith
    obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ) hMle
    have hTli : LinearIndependent ℂ fun j : T ↦ Matrix.frameCol (vertexFrame K M α) j.1 := by
      have hnot :=
        (Matrix.isFullSpark_iff_forall_card_le hspark.card_lt).mp hspark T (by simp [hTcard])
      rwa [Matrix.isLinearlyDependentSubfamily_iff, not_not] at hnot
    have hy0 : y = 0 :=
      eq_zero_of_forall_mem_signalInner_eq_zero (vertexFrame K M α) hTcard hTli fun p _ ↦ by
        rw [vertexFrame_col_eq]
        have hn := hnorm_eq p
        rw [signalInner_zero_left, norm_zero, eq_comm, norm_eq_zero] at hn
        exact hn
    refine ⟨0, ?_⟩
    simp [hy0]
  · obtain ⟨C, hCcard⟩ := hconn x hx
    let V := {p : Fin K × ZMod M | signalInner x (diagMask M (α p.1) *ᵥ sinusoid M p.2) ≠ 0}
    let G := (maskGraph K M A h0 hsym).induce V
    have hCpos : 0 < Fintype.card C := by
      have hcard : Nat.card C = Fintype.card C := Nat.card_eq_fintype_card
      have hMpos : 0 < M := NeZero.pos M
      omega
    have hCne : Nonempty C := Fintype.card_pos_iff.mp hCpos
    obtain ⟨u₀⟩ := hCne
    let v₀ : V := u₀.1
    have hv₀_ne : signalInner x (φ v₀.1) ≠ 0 := v₀.2
    let ratio : ℂ := signalInner y (φ v₀.1) / signalInner x (φ v₀.1)
    have hratio_norm : ‖ratio‖ = 1 := by
      rw [norm_div, ← hnorm_eq v₀.1, div_self (norm_ne_zero_iff.mpr hv₀_ne)]
    let θ : ℝ := Complex.arg ratio
    have hθ_ratio : Complex.exp ((θ : ℂ) * Complex.I) = ratio := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I ratio
      rw [hratio_norm, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar
    have hv₀_phase :
        signalInner y (φ v₀.1) = Complex.exp ((θ : ℂ) * Complex.I) * signalInner x (φ v₀.1) := by
      rw [hθ_ratio]
      exact (div_mul_cancel₀ _ hv₀_ne).symm
    have hC_phase : ∀ u : C,
        signalInner y (φ u.1.1) = Complex.exp ((θ : ℂ) * Complex.I) * signalInner x (φ u.1.1) := by
      intro u
      have hreach : G.Reachable v₀ u.1 :=
        SimpleGraph.ConnectedComponent.exact (u₀.2.trans u.2.symm)
      exact phase_propagate_reachable h0 hsym hmeas hreach hv₀_phase
    have hMleC : M ≤ Fintype.card C := by
      rwa [Nat.card_eq_fintype_card] at hCcard
    obtain ⟨SC, -, hSCcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ) hMleC
    let emb : C ↪ Fin K × ZMod M :=
      ⟨fun u ↦ u.1.1, fun u₁ u₂ h ↦ Subtype.ext (Subtype.ext h)⟩
    let T : Finset (Fin K × ZMod M) := SC.map emb
    have hTcard : T.card = M := by simp [T, hSCcard]
    have hTli : LinearIndependent ℂ fun j : T ↦ Matrix.frameCol (vertexFrame K M α) j.1 := by
      have hnot :=
        (Matrix.isFullSpark_iff_forall_card_le hspark.card_lt).mp hspark T (by simp [hTcard])
      rwa [Matrix.isLinearlyDependentSubfamily_iff, not_not] at hnot
    have hdiff0 : y - Complex.exp ((θ : ℂ) * Complex.I) • x = 0 :=
      eq_zero_of_forall_mem_signalInner_eq_zero (vertexFrame K M α) hTcard hTli fun p hp ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hp
        rw [vertexFrame_col_eq]
        have hsub : y - Complex.exp ((θ : ℂ) * Complex.I) • x =
            y + (-Complex.exp ((θ : ℂ) * Complex.I)) • x := by
          rw [sub_eq_add_neg, neg_smul]
        rw [hsub, signalInner_add_left, signalInner_smul_left]
        change signalInner y (φ u.1.1) +
            (-Complex.exp ((θ : ℂ) * Complex.I)) * signalInner x (φ u.1.1) = 0
        rw [hC_phase u]
        ring
    exact ⟨θ, sub_eq_zero.mp hdiff0⟩

end PhasePropagation

/-! ### 4. Full-Spark Vertex Frame Criterion and Deterministic Masks (Lemma 2) -/

section FullSparkFrames

private noncomputable def zmodUnitRoot (M : ℕ) (m : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (M : ℂ))

private lemma zmodUnitRoot_ne_zero (M : ℕ) (m : ZMod M) : zmodUnitRoot M m ≠ 0 :=
  Complex.exp_ne_zero _

private lemma zmodUnitRoot_pow_eq_one {M : ℕ} [NeZero M] (m : ZMod M) :
    zmodUnitRoot M m ^ M = 1 := by
  rw [zmodUnitRoot, ← Complex.exp_nat_mul]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hexp : (M : ℂ) * (2 * (↑Real.pi : ℂ) * Complex.I * (m.val : ℂ) / (M : ℂ)) =
      (m.val : ℂ) * (2 * (↑Real.pi : ℂ) * Complex.I) := by
    field_simp [hM]
  rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]

private lemma zmodUnitRoot_injective {M : ℕ} [NeZero M] : Function.Injective (zmodUnitRoot M) := by
  intro m₁ m₂ h
  rw [zmodUnitRoot, zmodUnitRoot, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2pi] at hn
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, Complex.natCast_im, Complex.natCast_re, Complex.intCast_im,
    Complex.intCast_re, Complex.div_natCast_im, mul_zero, zero_mul, add_zero, mul_one] at him
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hreal : (m₁.val : ℝ) = (m₂.val : ℝ) + (n : ℝ) * (M : ℝ) := by
    have hmul := congrArg (fun t : ℝ ↦ t * (M : ℝ) / (2 * Real.pi)) him
    have hpi2 : 2 * Real.pi ≠ 0 := by positivity
    have hM0 : (M : ℝ) ≠ 0 := hM.ne'
    field_simp [hpi2, hM0] at hmul
    nlinarith [Real.pi_pos]
  have hint : (m₁.val : ℤ) = (m₂.val : ℤ) + n * (M : ℤ) := by exact_mod_cast hreal
  have h1 : (m₁.val : ℤ) < M := by exact_mod_cast ZMod.val_lt m₁
  have h2 : (m₂.val : ℤ) < M := by exact_mod_cast ZMod.val_lt m₂
  have h1_nonneg : (0 : ℤ) ≤ m₁.val := Int.natCast_nonneg _
  have h2_nonneg : (0 : ℤ) ≤ m₂.val := Int.natCast_nonneg _
  have hMpos : (1 : ℤ) ≤ M := by exact_mod_cast NeZero.pos M
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have : n * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
      linarith
    · rfl
    · have : (M : ℤ) ≤ n * (M : ℤ) := by nlinarith
      linarith
  rw [hn0, zero_mul, add_zero] at hint
  have hval : m₁.val = m₂.val := by omega
  exact ZMod.val_injective M hval

private lemma exists_zmodUnitRoot_of_pow_eq_one {M : ℕ} [NeZero M] {z : ℂ} (hz : z ^ M = 1) :
    ∃ m : ZMod M, z = zmodUnitRoot M m := by
  have hnorm_pow : ‖z‖ ^ M = 1 := by
    rw [← norm_pow, hz, norm_one]
  have hnorm : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne M)).mp hnorm_pow
  have hpolar : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    have hp := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul] at hp
    exact hp
  have hexp_one : Complex.exp ((M : ℂ) * ((Complex.arg z : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hpolar, hz]
  rw [Complex.exp_eq_one_iff] at hexp_one
  obtain ⟨n, hn⟩ := hexp_one
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2pi] at hn
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    Complex.natCast_im, Complex.natCast_re, Complex.intCast_im, Complex.intCast_re,
    mul_zero, zero_mul, add_zero, mul_one] at him
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have harg : Complex.arg z = 2 * Real.pi * (n : ℝ) / (M : ℝ) := by
    field_simp [hM]
    linarith
  refine ⟨(n : ZMod M), ?_⟩
  rw [← hpolar, zmodUnitRoot]
  have hval : (((n : ZMod M).val : ℤ)) = n % (M : ℤ) := ZMod.val_intCast n
  have hdiv : n = (M : ℤ) * (n / (M : ℤ)) + (((n : ZMod M).val : ℤ)) := by
    rw [hval]
    exact (Int.mul_ediv_add_emod n M).symm
  have hdivC : (n : ℂ) = (M : ℂ) * ((n / (M : ℤ) : ℤ) : ℂ) + (((n : ZMod M).val : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hexp_eq :
      (Complex.arg z : ℂ) * Complex.I =
        2 * (↑Real.pi : ℂ) * Complex.I * (((n : ZMod M).val : ℕ) : ℂ) / (M : ℂ) +
          ((n / (M : ℤ) : ℤ) : ℂ) * (2 * (↑Real.pi : ℂ) * Complex.I) := by
    rw [harg]
    push_cast
    rw [hdivC]
    field_simp [hMC]
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma vertexFrame_submatrix_det_eq_zero_iff {K M : ℕ} [NeZero M] (α : Fin K → ℂ)
    (cols : Fin M ↪ Fin K × ZMod M) :
    ((vertexFrame K M α).submatrix id cols).det ≠ 0 ↔
      Function.Injective (fun j : Fin M ↦ α (cols j).1 * zmodUnitRoot M (cols j).2) := by
  let v : Fin M → ℂ := fun j ↦ α (cols j).1 * zmodUnitRoot M (cols j).2
  have hmat :
      (vertexFrame K M α).submatrix id cols = (1 / (M : ℂ)) • (Matrix.vandermonde v)ᵀ := by
    ext ℓ j
    rw [Matrix.submatrix_apply, id_eq, vertexFrame_apply]
    simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, smul_eq_mul,
      v, zmodUnitRoot]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose]
  have hM : (1 / (M : ℂ)) ^ M ≠ 0 :=
    pow_ne_zero M (one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M)))
  rw [mul_ne_zero_iff, and_iff_right hM, Matrix.det_vandermonde_ne_zero_iff]

private lemma isFullSpark_vertexFrame_of_cond {K M : ℕ} (hK : 2 ≤ K) [NeZero M] {α : Fin K → ℂ}
    (hα0 : ∀ k : Fin K, α k ≠ 0)
    (hαroot : ∀ k k' : Fin K, k ≠ k' → (α k * (α k')⁻¹) ^ M ≠ 1) :
    (vertexFrame K M α).IsFullSpark := by
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin K × ZMod M) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have hMpos : 0 < M := NeZero.pos M
    nlinarith
  rw [Matrix.isFullSpark_iff_forall_det_submatrix_ne_zero hcard]
  intro cols
  rw [vertexFrame_submatrix_det_eq_zero_iff]
  intro j₁ j₂ heq
  dsimp only at heq
  have hk : (cols j₁).1 = (cols j₂).1 := by
    by_contra hk
    have hquot : α (cols j₁).1 * (α (cols j₂).1)⁻¹ =
        zmodUnitRoot M (cols j₂).2 * (zmodUnitRoot M (cols j₁).2)⁻¹ := by
      have h1 : α (cols j₁).1 * zmodUnitRoot M (cols j₁).2 * (α (cols j₂).1)⁻¹ *
          (zmodUnitRoot M (cols j₁).2)⁻¹ =
          α (cols j₂).1 * zmodUnitRoot M (cols j₂).2 * (α (cols j₂).1)⁻¹ *
          (zmodUnitRoot M (cols j₁).2)⁻¹ := by
        rw [heq]
      have h2 := hα0 (cols j₂).1
      have h3 := zmodUnitRoot_ne_zero M (cols j₁).2
      calc α (cols j₁).1 * (α (cols j₂).1)⁻¹
          = α (cols j₁).1 * zmodUnitRoot M (cols j₁).2 * (α (cols j₂).1)⁻¹ *
              (zmodUnitRoot M (cols j₁).2)⁻¹ := by field_simp [h3]
        _ = α (cols j₂).1 * zmodUnitRoot M (cols j₂).2 * (α (cols j₂).1)⁻¹ *
              (zmodUnitRoot M (cols j₁).2)⁻¹ := h1
        _ = zmodUnitRoot M (cols j₂).2 * (zmodUnitRoot M (cols j₁).2)⁻¹ := by field_simp [h2]
    have hpow : (α (cols j₁).1 * (α (cols j₂).1)⁻¹) ^ M = 1 := by
      rw [hquot, mul_pow, inv_pow, zmodUnitRoot_pow_eq_one, zmodUnitRoot_pow_eq_one, inv_one,
        mul_one]
    exact hαroot (cols j₁).1 (cols j₂).1 hk hpow
  have hm : (cols j₁).2 = (cols j₂).2 := by
    rw [hk] at heq
    exact zmodUnitRoot_injective (mul_left_cancel₀ (hα0 (cols j₂).1) heq)
  exact cols.injective (Prod.ext hk hm)

/-- **Lemma 2**: for $K \ge 2$ and $M \ge 2$, the $M \times KM$
vertex frame $\Phi_V = \{D_k f_m\}_{k \in \mathrm{Fin}\,K,\, m \in \mathbb{Z}_M}$ has full spark
if and only if every $\alpha_k \neq 0$ and $\alpha_k \alpha_{k'}^{-1}$ is not an $M$-th root of
unity for any distinct $k \neq k'$. -/
theorem isFullSpark_vertexFrame_iff {K M : ℕ} (hK : 2 ≤ K) (hM : 2 ≤ M) [NeZero M]
    (α : Fin K → ℂ) :
    (vertexFrame K M α).IsFullSpark ↔
      (∀ k : Fin K, α k ≠ 0) ∧ ∀ k k' : Fin K, k ≠ k' → (α k * (α k')⁻¹) ^ M ≠ 1 := by
  refine ⟨fun hspark ↦ ?_, fun ⟨hα0, hαroot⟩ ↦ isFullSpark_vertexFrame_of_cond hK hα0 hαroot⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin K × ZMod M) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    nlinarith
  have hdet := (Matrix.isFullSpark_iff_forall_det_submatrix_ne_zero hcard).mp hspark
  have hinj : Function.Injective fun p : Fin K × ZMod M ↦ α p.1 * zmodUnitRoot M p.2 := by
    intro p₁ p₂ heq
    by_contra hne
    have hSub : M ≤ Fintype.card (Fin K × ZMod M) := by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
      nlinarith
    obtain ⟨S, hSp1, hSp2, hScard⟩ :
        ∃ S : Finset (Fin K × ZMod M), p₁ ∈ S ∧ p₂ ∈ S ∧ S.card = M := by
      have hpair : ({p₁, p₂} : Finset (Fin K × ZMod M)).card ≤ M := by
        rw [Finset.card_pair hne]
        exact hM
      obtain ⟨S, hsub, hScard⟩ := Finset.exists_superset_card_eq hpair hSub
      exact ⟨S, hsub (Finset.mem_insert_self _ _),
        hsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))), hScard⟩
    let e : Fin M ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hScard])
    let cols : Fin M ↪ Fin K × ZMod M := ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
    have hinj_cols := (vertexFrame_submatrix_det_eq_zero_iff α cols).mp (hdet cols)
    let i₁ : Fin M := e.symm ⟨p₁, hSp1⟩
    let i₂ : Fin M := e.symm ⟨p₂, hSp2⟩
    have hcols1 : cols i₁ = p₁ := congrArg Subtype.val (e.apply_symm_apply ⟨p₁, hSp1⟩)
    have hcols2 : cols i₂ = p₂ := congrArg Subtype.val (e.apply_symm_apply ⟨p₂, hSp2⟩)
    have hi_eq : i₁ = i₂ := hinj_cols (by simpa [hcols1, hcols2] using heq)
    exact hne (hcols1.symm.trans ((congrArg cols hi_eq).trans hcols2))
  refine ⟨fun k ↦ ?_, fun k k' hkk' hpow ↦ ?_⟩
  · intro hk0
    have : Fact (1 < M) := ⟨by omega⟩
    have h01 : (0 : ZMod M) ≠ (1 : ZMod M) := by
      intro h01
      have hval := congrArg ZMod.val h01
      rw [ZMod.val_zero, ZMod.val_one] at hval
      exact zero_ne_one hval
    have hp := hinj (a₁ := (k, 0)) (a₂ := (k, 1)) (by simp [hk0])
    exact h01 (congrArg Prod.snd hp)
  · obtain ⟨m, hm⟩ := exists_zmodUnitRoot_of_pow_eq_one hpow
    have hk'0 : α k' ≠ 0 := by
      intro hk'0
      rw [hk'0, _root_.inv_zero, mul_zero, zero_pow (NeZero.ne M)] at hpow
      exact zero_ne_one hpow
    have hcalc : α k * zmodUnitRoot M 0 = α k' * zmodUnitRoot M m := by
      calc α k * zmodUnitRoot M 0 = α k := by simp [zmodUnitRoot]
        _ = α k' * (α k * (α k')⁻¹) := by field_simp [hk'0]
        _ = α k' * zmodUnitRoot M m := by rw [hm]
    have hp := hinj (a₁ := (k, 0)) (a₂ := (k', m)) hcalc
    exact hkk' (congrArg Prod.fst hp)

/-- Deterministic full-spark mask generators $\alpha_k = e^{2\pi i k / (KM)}$ from Section 2. -/
noncomputable def deterministicMaskFreq (K M : ℕ) (k : Fin K) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((K * M : ℕ) : ℂ))

/-- Definitional equation for `deterministicMaskFreq`. -/
theorem deterministicMaskFreq_def (K M : ℕ) (k : Fin K) :
    deterministicMaskFreq K M k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((K * M : ℕ) : ℂ)) := by
  unfold deterministicMaskFreq
  rfl

/-- For any $K \ge 2$ and $M \ge 1$, the deterministic choice $\alpha_k = e^{2\pi i k / (KM)}$
produces a full-spark vertex frame $\Phi_V$. -/
theorem isFullSpark_vertexFrame_deterministicMaskFreq {K M : ℕ} (hK : 2 ≤ K) [NeZero M] :
    (vertexFrame K M (deterministicMaskFreq K M)).IsFullSpark := by
  refine isFullSpark_vertexFrame_of_cond hK (fun k ↦ Complex.exp_ne_zero _) fun k k' hkk' hpow ↦ ?_
  rw [deterministicMaskFreq_def, deterministicMaskFreq_def, ← Complex.exp_neg, ← Complex.exp_add,
    ← Complex.exp_nat_mul] at hpow
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp :
      (M : ℂ) *
        (2 * (↑Real.pi : ℂ) * Complex.I * (k : ℂ) / ((K * M : ℕ) : ℂ) +
          -(2 * (↑Real.pi : ℂ) * Complex.I * (k' : ℂ) / ((K * M : ℕ) : ℂ))) =
      2 * (↑Real.pi : ℂ) * Complex.I * ((k : ℂ) - (k' : ℂ)) / (K : ℂ) := by
    push_cast
    field_simp [hM, hK0]
    ring
  rw [hexp, Complex.exp_eq_one_iff] at hpow
  obtain ⟨n, hn⟩ := hpow
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2pi] at hn
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    Complex.natCast_im, Complex.natCast_re, Complex.intCast_im, Complex.intCast_re,
    Complex.div_natCast_im, Complex.sub_im, Complex.sub_re, sub_self, mul_zero, zero_mul,
    add_zero, mul_one] at him
  have hpi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreal : (k.val : ℝ) - (k'.val : ℝ) = (n : ℝ) * (K : ℝ) := by
    have hmul := congrArg (fun t : ℝ ↦ t * (K : ℝ) / (2 * Real.pi)) him
    field_simp [hpi, hKR] at hmul
    nlinarith [Real.pi_pos]
  have hint : (k.val : ℤ) - (k'.val : ℤ) = n * (K : ℤ) := by exact_mod_cast hreal
  have hk1 : (k.val : ℤ) < K := by exact_mod_cast k.isLt
  have hk2 : (k'.val : ℤ) < K := by exact_mod_cast k'.isLt
  have hk1_nonneg : (0 : ℤ) ≤ k.val := Int.natCast_nonneg _
  have hk2_nonneg : (0 : ℤ) ≤ k'.val := Int.natCast_nonneg _
  have hKpos : (1 : ℤ) ≤ K := by omega
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have : n * (K : ℤ) ≤ -(K : ℤ) := by nlinarith
      linarith
    · rfl
    · have : (K : ℤ) ≤ n * (K : ℤ) := by nlinarith
      linarith
  rw [hn0, zero_mul] at hint
  have hval : k.val = k'.val := by omega
  exact hkk' (Fin.ext hval)

end FullSparkFrames

end Papers.arxiv_1303_4458
