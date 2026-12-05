module

public import PaperLib.RingTheory.StanleyDepth.Uliczka
public import Papers.arxiv_1307_6084.RationalAlgorithm

/-!
# Correctness of the Hilbert Depth Algorithm on $\mathbb{Z}$-Graded Modules

Ambient Hilbert–Serre numerators $Q(X) = (1 - X)^{n - d} G(X)$, composite module-level Hilbert
depth procedures `moduleHDepthAlg` and `moduleHDepthAlgStrictPos`, shift-normalized numerators for
arbitrary finitely generated $\mathbb{Z}$-graded modules, and module-level correctness of
Popescu's descending rational algorithm (`hdepthAlg` and `hdepthAlgStrictPos`) against Uliczka's
positivity theorem on finitely generated $\mathbb{Z}$-graded `MvPolynomial σ K`-modules, together
with general Hilbert-series helpers for monomial ideals and graded quotients.

## Main declarations

All declarations reside in `Papers.«arxiv-1307.6084»`:

- `hilbertSerreAmbientNumerator`, `hilbertSerreAmbientNumerator_spec`: ambient numerator
  $Q(X) = (1 - X)^{|\sigma| - \dim M} G(X)$ satisfying
  $\mathrm{HP}_M(X) = Q(X) / (1 - X)^{|\sigma|} = G(X) / (1 - X)^{\dim M}$.
- `moduleHDepthAlg`, `moduleHDepthAlgStrictPos`, `lowerDegreeBound`,
  `eq_bot_of_lt_lowerDegreeBound`, `shiftedHilbertSerreNumerator`: module-level Hilbert depth
  procedures and canonical shift normalization.
- `zHilbertDepth_eq_hdepthAlg_of_mul_eq`, `zHilbertDepth_eq_hdepthAlgStrictPos_of_mul_eq`,
  `zHilbertDepth_eq_hdepthAlg`, `zHilbertDepth_eq_hdepthAlgStrictPos`,
  `moduleHDepthAlg_eq_zHilbertDepth`, `moduleHDepthAlgStrictPos_eq_zHilbertDepth`,
  `moduleHDepthAlg_eq_sSup_and_zHilbertDepth`, `zHilbertDepth_eq_hdepthAlg_shift`,
  `zHilbertDepth_eq_hdepthAlg_shifted`, `zHilbertDepth_eq_top_of_subsingleton`,
  `moduleHDepthAlg_le_zModuleDim`, `hdepthAlg_hilbertSerreNumerator_le_zModuleDim`: correctness of
  `hdepthAlg` and `hdepthAlgStrictPos` on finitely generated $\mathbb{Z}$-graded
  `MvPolynomial σ K`-modules and Krull-dimension upper bounds.
- `finrank_quotientZGradedPiece_of_isMonomialIdeal`, `zHilbertPowerSeries_add_quotient`:
  degree-wise dimension formula for monomial quotients and short-exact-sequence additivity of
  `zHilbertPowerSeries` for ideals.

## Source correspondence

- `main.tex` (`arXiv:1307.6084v2`, Section 1):
  - Rational Hilbert–Poincaré form (Eq. (1)): `hilbertSerreAmbientNumerator`,
    `hilbertSerreAmbientNumerator_spec`.
  - Algorithm 1.3: `moduleHDepthAlg`, `moduleHDepthAlgStrictPos`.
  - Theorem 1.4 and Eq. (2): `zHilbertDepth_eq_hdepthAlg`,
    `zHilbertDepth_eq_hdepthAlgStrictPos`, `moduleHDepthAlg_eq_zHilbertDepth`,
    `moduleHDepthAlg_eq_sSup_and_zHilbertDepth`, `zHilbertDepth_eq_hdepthAlg_shift`,
    `zHilbertDepth_eq_hdepthAlg_shifted`.
  - Remark 1.5: `moduleHDepthAlg_le_zModuleDim`,
    `hdepthAlg_hilbertSerreNumerator_le_zModuleDim`.
-/

@[expose] public section

open DirectSum MvPolynomial
open scoped LaurentSeries

namespace Papers.arxiv_1307_6084

/-! ### 1. Ambient Hilbert–Serre numerator and module-level algorithm wrappers -/

section ModuleWrappers

/-- Ambient Hilbert–Serre numerator polynomial
$Q(X) = (1 - X)^{|\sigma| - \dim M} G(X) \in \mathbb{Z}[X]$ satisfying
$(1 - X)^{|\sigma|} \mathrm{HP}_M(X) = Q(X)$ for $R = K[x_i]_{i \in \sigma}$. -/
noncomputable def hilbertSerreAmbientNumerator (K σ : Type*) [CommRing K] [Fintype σ]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) : Polynomial ℤ :=
  (1 - Polynomial.X) ^ (Fintype.card σ - zModuleDim K σ M) * hilbertSerreNumerator K σ ℳ

/-- Definitional unfolding of `hilbertSerreAmbientNumerator`. -/
lemma hilbertSerreAmbientNumerator_def (K σ : Type*) [CommRing K] [Fintype σ]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) :
    hilbertSerreAmbientNumerator K σ ℳ =
      (1 - Polynomial.X) ^ (Fintype.card σ - zModuleDim K σ M) * hilbertSerreNumerator K σ ℳ :=
  rfl

/-- Rational Hilbert–Poincaré representation
$\mathrm{HP}_M(X) = Q(X) / (1 - X)^{|\sigma|} = G(X) / (1 - X)^{\dim M}$ with $G(1) > 0$ for any
nontrivial finitely generated nonnegatively $\mathbb{Z}$-graded `MvPolynomial σ K`-module over a
field `K`. -/
theorem hilbertSerreAmbientNumerator_spec {K : Type*} (σ : Type*) {M : Type*} [Field K]
    [Fintype σ] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M] [Nontrivial M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥) :
    0 < (hilbertSerreNumerator K σ ℳ).eval 1 ∧
      ((1 - PowerSeries.X : PowerSeries ℤ) ^ Fintype.card σ) * zHilbertPowerSeries K ℳ =
        (hilbertSerreAmbientNumerator K σ ℳ : PowerSeries ℤ) ∧
      zHilbertPowerSeries K ℳ =
        (hilbertSerreAmbientNumerator K σ ℳ : PowerSeries ℤ) *
          (PowerSeries.mk 1) ^ Fintype.card σ ∧
      (hilbertSerreAmbientNumerator K σ ℳ : PowerSeries ℤ) *
          (PowerSeries.mk 1) ^ Fintype.card σ =
        (hilbertSerreNumerator K σ ℳ : PowerSeries ℤ) *
          (PowerSeries.mk 1) ^ zModuleDim K σ M := by
  have hd_le : zModuleDim K σ M ≤ Fintype.card σ := zModuleDim_le_card K σ M
  have hcard : Fintype.card σ = (Fintype.card σ - zModuleDim K σ M) + zModuleDim K σ M :=
    (Nat.sub_add_cancel hd_le).symm
  have hQ_mul :
      ((1 - PowerSeries.X : PowerSeries ℤ) ^ Fintype.card σ) * zHilbertPowerSeries K ℳ =
        (hilbertSerreAmbientNumerator K σ ℳ : PowerSeries ℤ) := by
    conv_lhs => rw [hcard, pow_add]
    rw [mul_assoc, hilbertSerreNumerator_spec σ hneg, hilbertSerreAmbientNumerator_def,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X]
  have hQ_eq :
      zHilbertPowerSeries K ℳ =
        (hilbertSerreAmbientNumerator K σ ℳ : PowerSeries ℤ) *
          (PowerSeries.mk 1) ^ Fintype.card σ := by
    rw [← one_mul (zHilbertPowerSeries K ℳ),
      ← PowerSeries.mk_one_pow_mul_one_sub_X_pow (Fintype.card σ), mul_assoc, hQ_mul, mul_comm]
  exact ⟨eval_one_hilbertSerreNumerator_pos σ hneg, hQ_mul, hQ_eq,
    hQ_eq.symm.trans (zHilbertPowerSeries_eq_hilbertSerreNumerator_mul_mk_one_pow σ hneg)⟩

/-- Composite module-level Hilbert depth procedure running `hdepthAlg` on
`hilbertSerreNumerator K σ ℳ` and `zModuleDim K σ M`. -/
noncomputable def moduleHDepthAlg (K σ : Type*) [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) : ℕ :=
  hdepthAlg (hilbertSerreNumerator K σ ℳ) (zModuleDim K σ M)

/-- Definitional unfolding of `moduleHDepthAlg`. -/
lemma moduleHDepthAlg_def (K σ : Type*) [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) :
    moduleHDepthAlg K σ ℳ = hdepthAlg (hilbertSerreNumerator K σ ℳ) (zModuleDim K σ M) := rfl

/-- Strict-positivity module-level Hilbert depth procedure running `hdepthAlgStrictPos` on
`hilbertSerreNumerator K σ ℳ` and `zModuleDim K σ M`. -/
noncomputable def moduleHDepthAlgStrictPos (K σ : Type*) [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) : ℕ :=
  hdepthAlgStrictPos (hilbertSerreNumerator K σ ℳ) (zModuleDim K σ M)

/-- Definitional unfolding of `moduleHDepthAlgStrictPos`. -/
lemma moduleHDepthAlgStrictPos_def (K σ : Type*) [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) :
    moduleHDepthAlgStrictPos K σ ℳ =
      hdepthAlgStrictPos (hilbertSerreNumerator K σ ℳ) (zModuleDim K σ M) := rfl

end ModuleWrappers

/-! ### 2. Module-level correctness of `hdepthAlg` -/

section ModuleCorrectness

/-- Every `zHilbertPowerSeries K ℳ` has nonnegative coefficients in `PowerSeries ℤ`. -/
theorem zHilbertPowerSeries_hasNonnegCoeffs {K : Type*} [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] (ℳ : ℤ → Submodule K M) :
    (zHilbertPowerSeries K ℳ).HasNonnegCoeffs :=
  PowerSeries.hasNonnegCoeffs_iff.mpr fun n ↦ by
    rw [coeff_zHilbertPowerSeries]
    exact Nat.cast_nonneg _

/-- Whenever a nonnegatively $\mathbb{Z}$-graded module `(M, ℳ)` satisfies
`((1 - X)^d) * zHilbertPowerSeries K ℳ = (G : PowerSeries ℤ)` with `0 < G.eval 1`,
`zHilbertDepth σ ℳ` equals `(hdepthAlg G d : ℕ∞)`. -/
theorem zHilbertDepth_eq_hdepthAlg_of_mul_eq {K : Type*} (σ : Type*) {M : Type*} [Field K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥)
    {G : Polynomial ℤ} {d : ℕ} (hG : 0 < G.eval 1)
    (hspec : ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) * zHilbertPowerSeries K ℳ =
      (G : PowerSeries ℤ)) :
    zHilbertDepth σ ℳ = (hdepthAlg G d : ℕ∞) := by
  have hhp_eq : zHilbertPowerSeries K ℳ = (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ d := by
    rw [← one_mul (zHilbertPowerSeries K ℳ), ← PowerSeries.mk_one_pow_mul_one_sub_X_pow d,
      mul_assoc, hspec, mul_comm]
  have hhp_nn : ((G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ d).HasNonnegCoeffs :=
    hhp_eq ▸ zHilbertPowerSeries_hasNonnegCoeffs ℳ
  rw [zHilbertDepth_eq_sSup_powerSeries σ hneg, hdepthAlg_eq_sSup hG hhp_nn, hhp_eq]

/-- Strict-positivity variant of `zHilbertDepth_eq_hdepthAlg_of_mul_eq`. -/
theorem zHilbertDepth_eq_hdepthAlgStrictPos_of_mul_eq {K : Type*} (σ : Type*) {M : Type*} [Field K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥)
    {G : Polynomial ℤ} {d : ℕ} (hG : 0 < G.eval 1)
    (hspec : ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) * zHilbertPowerSeries K ℳ =
      (G : PowerSeries ℤ)) :
    zHilbertDepth σ ℳ = (hdepthAlgStrictPos G d : ℕ∞) := by
  have hhp_eq : zHilbertPowerSeries K ℳ = (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ d := by
    rw [← one_mul (zHilbertPowerSeries K ℳ), ← PowerSeries.mk_one_pow_mul_one_sub_X_pow d,
      mul_assoc, hspec, mul_comm]
  have hhp_nn : ((G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ d).HasNonnegCoeffs :=
    hhp_eq ▸ zHilbertPowerSeries_hasNonnegCoeffs ℳ
  rw [zHilbertDepth_eq_hdepthAlg_of_mul_eq σ hneg hG hspec,
    hdepthAlgStrictPos_eq_hdepthAlg hG hhp_nn]

/-- **Correctness of `hdepthAlg` on nontrivial nonnegatively $\mathbb{Z}$-graded modules.**
For any nontrivial finitely generated nonnegatively $\mathbb{Z}$-graded `MvPolynomial σ K`-module
`(M, ℳ)` over `[Field K] [Finite σ]`,
`hdepthAlg (hilbertSerreNumerator K σ ℳ) (zModuleDim K σ M)` computes `zHilbertDepth σ ℳ`. -/
theorem zHilbertDepth_eq_hdepthAlg {K : Type*} (σ : Type*) {M : Type*} [Field K] [Finite σ]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M] [Nontrivial M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥) :
    zHilbertDepth σ ℳ =
      (hdepthAlg (hilbertSerreNumerator K σ ℳ) (zModuleDim K σ M) : ℕ∞) :=
  zHilbertDepth_eq_hdepthAlg_of_mul_eq σ hneg
    (eval_one_hilbertSerreNumerator_pos σ hneg) (hilbertSerreNumerator_spec σ hneg)

/-- Strict-positivity variant of `zHilbertDepth_eq_hdepthAlg`. -/
theorem zHilbertDepth_eq_hdepthAlgStrictPos {K : Type*} (σ : Type*) {M : Type*} [Field K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M] [Nontrivial M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥) :
    zHilbertDepth σ ℳ =
      (hdepthAlgStrictPos (hilbertSerreNumerator K σ ℳ) (zModuleDim K σ M) : ℕ∞) :=
  zHilbertDepth_eq_hdepthAlgStrictPos_of_mul_eq σ hneg
    (eval_one_hilbertSerreNumerator_pos σ hneg) (hilbertSerreNumerator_spec σ hneg)

/-- `moduleHDepthAlg K σ ℳ` equals `zHilbertDepth σ ℳ` for every nontrivial finitely generated
nonnegatively $\mathbb{Z}$-graded `MvPolynomial σ K`-module `(M, ℳ)` over `[Field K] [Finite σ]`. -/
theorem moduleHDepthAlg_eq_zHilbertDepth {K : Type*} (σ : Type*) {M : Type*} [Field K] [Finite σ]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M] [Nontrivial M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥) :
    (moduleHDepthAlg K σ ℳ : ℕ∞) = zHilbertDepth σ ℳ :=
  (zHilbertDepth_eq_hdepthAlg σ hneg).symm

/-- `moduleHDepthAlgStrictPos K σ ℳ` equals `zHilbertDepth σ ℳ` for every nontrivial finitely
generated nonnegatively $\mathbb{Z}$-graded `MvPolynomial σ K`-module `(M, ℳ)` over
`[Field K] [Finite σ]`. -/
theorem moduleHDepthAlgStrictPos_eq_zHilbertDepth {K : Type*} (σ : Type*) {M : Type*} [Field K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M] [Nontrivial M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥) :
    (moduleHDepthAlgStrictPos K σ ℳ : ℕ∞) = zHilbertDepth σ ℳ :=
  (zHilbertDepth_eq_hdepthAlgStrictPos σ hneg).symm

/-- `moduleHDepthAlg K σ ℳ` simultaneously computes the Laurent-series positivity supremum
$\sup\{e \in \mathbb{N} \mid (1 - X)^e \mathrm{HP}_M(X) \ge 0\}$ and `zHilbertDepth σ ℳ`. -/
theorem moduleHDepthAlg_eq_sSup_and_zHilbertDepth {K : Type*} (σ : Type*) {M : Type*} [Field K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M] [Nontrivial M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥) :
    (moduleHDepthAlg K σ ℳ : ℕ∞) =
      sSup {d : ℕ∞ | ∃ e : ℕ, d = e ∧
        LaurentSeries.HasNonnegCoeffs
          (((1 - HahnSeries.single 1 (1 : ℤ) : LaurentSeries ℤ) ^ e) *
            zHilbertPoincareSeries K ℳ)} ∧
      (moduleHDepthAlg K σ ℳ : ℕ∞) = zHilbertDepth σ ℳ := by
  have hhd := moduleHDepthAlg_eq_zHilbertDepth σ hneg
  exact ⟨hhd.trans (zHilbertDepth_eq_sSup_laurentSeries σ ℳ), hhd⟩

/-- **Correctness of `hdepthAlg` under degree shifting.** Shifting `ℳ` by `-d₀` for any lower
degree bound `∀ d < d₀, ℳ d = ⊥` yields a nonnegatively graded module with identical
`zHilbertDepth` and `zModuleDim`, computed by `hdepthAlg`. -/
theorem zHilbertDepth_eq_hdepthAlg_shift {K : Type*} (σ : Type*) {M : Type*} [Field K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M] [Nontrivial M]
    (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] {d₀ : ℤ} (hd₀ : ∀ d < d₀, ℳ d = ⊥) :
    zHilbertDepth σ ℳ =
      (hdepthAlg (hilbertSerreNumerator K σ (shiftZGradedPiece ℳ (-d₀)))
        (zModuleDim K σ M) : ℕ∞) := by
  let _ := shiftZDecomposition ℳ (-d₀)
  have hneg' : ∀ d < 0, shiftZGradedPiece ℳ (-d₀) d = ⊥ := fun d hd ↦ by
    rw [shiftZGradedPiece_apply]
    exact hd₀ (d - -d₀) (by omega)
  rw [← zHilbertDepth_shiftZGradedPiece σ ℳ (-d₀)]
  exact zHilbertDepth_eq_hdepthAlg σ hneg'

/-- Canonical lower degree bound `d₀ : ℤ` of a finitely generated $\mathbb{Z}$-graded
`MvPolynomial σ K`-module `(M, ℳ)` satisfying `∀ d < lowerDegreeBound σ ℳ, ℳ d = ⊥`. -/
noncomputable def lowerDegreeBound {K : Type*} (σ : Type*) {M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ] : ℤ :=
  (exists_zGradedPiece_eq_bot_of_lt σ ℳ).choose

/-- Definitional unfolding of `lowerDegreeBound`. -/
lemma lowerDegreeBound_def {K : Type*} (σ : Type*) {M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ] :
    lowerDegreeBound σ ℳ = (exists_zGradedPiece_eq_bot_of_lt σ ℳ).choose := rfl

/-- Every homogeneous piece of `ℳ` strictly below `lowerDegreeBound σ ℳ` is `⊥`. -/
theorem eq_bot_of_lt_lowerDegreeBound {K : Type*} (σ : Type*) {M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ] :
    ∀ d < lowerDegreeBound σ ℳ, ℳ d = ⊥ :=
  (exists_zGradedPiece_eq_bot_of_lt σ ℳ).choose_spec

/-- Shift-normalized Hilbert–Serre numerator of any finitely generated $\mathbb{Z}$-graded
`MvPolynomial σ K`-module `(M, ℳ)`, obtained by shifting `ℳ` by `-lowerDegreeBound σ ℳ`. -/
noncomputable def shiftedHilbertSerreNumerator (K σ : Type*) [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ] : Polynomial ℤ :=
  hilbertSerreNumerator K σ (shiftZGradedPiece ℳ (-lowerDegreeBound σ ℳ))

/-- Definitional unfolding of `shiftedHilbertSerreNumerator`. -/
lemma shiftedHilbertSerreNumerator_def (K σ : Type*) [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ] :
    shiftedHilbertSerreNumerator K σ ℳ =
      hilbertSerreNumerator K σ (shiftZGradedPiece ℳ (-lowerDegreeBound σ ℳ)) := rfl

/-- **Unconditional correctness of `hdepthAlg` for arbitrary nontrivial finitely generated
$\mathbb{Z}$-graded modules.** Without any nonnegativity restriction on the grading, running
`hdepthAlg` on `shiftedHilbertSerreNumerator K σ ℳ` and `zModuleDim K σ M` equals both Uliczka's
Laurent-series positivity supremum and `zHilbertDepth σ ℳ`. -/
theorem zHilbertDepth_eq_hdepthAlg_shifted {K : Type*} (σ : Type*) {M : Type*} [Field K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M] [Nontrivial M]
    (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] :
    (hdepthAlg (shiftedHilbertSerreNumerator K σ ℳ) (zModuleDim K σ M) : ℕ∞) =
      sSup {d : ℕ∞ | ∃ e : ℕ, d = e ∧
        LaurentSeries.HasNonnegCoeffs
          (((1 - HahnSeries.single 1 (1 : ℤ) : LaurentSeries ℤ) ^ e) *
            zHilbertPoincareSeries K ℳ)} ∧
      zHilbertDepth σ ℳ =
        (hdepthAlg (shiftedHilbertSerreNumerator K σ ℳ) (zModuleDim K σ M) : ℕ∞) := by
  have hhd : zHilbertDepth σ ℳ =
      (hdepthAlg (shiftedHilbertSerreNumerator K σ ℳ) (zModuleDim K σ M) : ℕ∞) := by
    rw [shiftedHilbertSerreNumerator_def]
    exact zHilbertDepth_eq_hdepthAlg_shift σ ℳ (eq_bot_of_lt_lowerDegreeBound σ ℳ)
  exact ⟨hhd.symm.trans (zHilbertDepth_eq_sSup_laurentSeries σ ℳ), hhd⟩

/-- Zero-module convention: when `M` is subsingleton (`M = 0`), `zHilbertDepth σ ℳ = ⊤`. -/
theorem zHilbertDepth_eq_top_of_subsingleton {K : Type*} (σ : Type*) {M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [Subsingleton M] (ℳ : ℤ → Submodule K M) :
    zHilbertDepth σ ℳ = ⊤ :=
  zHilbertDepth_of_subsingleton σ ℳ

/-- Krull-dimension upper bound on `moduleHDepthAlg`:
`moduleHDepthAlg K σ ℳ ≤ zModuleDim K σ M`. -/
theorem moduleHDepthAlg_le_zModuleDim {K : Type*} (σ : Type*) {M : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) :
    moduleHDepthAlg K σ ℳ ≤ zModuleDim K σ M :=
  hdepthAlg_le_dim _ _

/-- Krull-dimension upper bound on `hdepthAlg` applied to `hilbertSerreNumerator K σ ℳ` and
`zModuleDim K σ M`. -/
theorem hdepthAlg_hilbertSerreNumerator_le_zModuleDim {K : Type*} (σ : Type*) {M : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) :
    hdepthAlg (hilbertSerreNumerator K σ ℳ) (zModuleDim K σ M) ≤ zModuleDim K σ M :=
  hdepthAlg_le_dim _ _

end ModuleCorrectness

/-! ### 3. Monomial-quotient dimension and ideal/quotient Hilbert-series additivity -/

section MonomialQuotientHelpers

/-- Over `[Field K] [Fintype σ]`, the `n`-th standard $\mathbb{Z}$-graded piece of
`MvPolynomial σ K ⧸ J` for any monomial ideal `J` has `K`-dimension equal to the number of exponent
vectors `α : σ →₀ ℕ` of total degree `n` with `monomial α 1 ∉ J`. -/
theorem finrank_quotientZGradedPiece_of_isMonomialIdeal {K σ : Type*} [Field K] [Fintype σ]
    {J : Ideal (MvPolynomial σ K)} (hJ : IsMonomialIdeal J) (n : ℕ) :
    Module.finrank K (quotientZGradedPiece (zGradedPiece K σ) J (n : ℤ)) =
      Nat.card {α : σ →₀ ℕ // (∑ i : σ, α i = n) ∧ monomial α (1 : K) ∉ J} := by
  classical
  let S := MvPolynomial σ K
  let Bn := {α : σ →₀ ℕ // (∑ i : σ, α i = n) ∧ monomial α (1 : K) ∉ J}
  have hmem_deg : ∀ α : Bn, (monomial α.1 (1 : K) : S) ∈ zGradedPiece K σ (n : ℤ) := fun α ↦ by
    have hdeg : totalIntDegree (natToIntMultigrade α.1) = (n : ℤ) := by
      rw [totalIntDegree_natToIntMultigrade, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact_mod_cast α.2.1
    exact hdeg ▸ monomial_mem_zGradedPiece α.1 (1 : K)
  let Φ : (Bn →₀ K) →ₗ[K] quotientZGradedPiece (zGradedPiece K σ) J (n : ℤ) :=
    Finsupp.linearCombination K fun α : Bn ↦
      ⟨(Submodule.Quotient.mk (monomial α.1 (1 : K)) : S ⧸ J),
        mk_mem_quotientZGradedPiece J (hmem_deg α)⟩
  have hΦ_coe (c : Bn →₀ K) :
      ((Φ c : quotientZGradedPiece (zGradedPiece K σ) J (n : ℤ)) : S ⧸ J) =
        (Submodule.Quotient.mk (∑ α ∈ c.support, monomial α.1 (c α)) : S ⧸ J) := by
    simp only [Φ, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul]
    change ∑ x ∈ c.support, c x • (Submodule.Quotient.mk (monomial x.1 (1 : K)) : S ⧸ J) =
      (J : Submodule S S).mkQ (∑ α ∈ c.support, monomial α.1 (c α))
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change c α • (Submodule.Quotient.mk (monomial α.1 (1 : K)) : S ⧸ J) =
      Submodule.Quotient.mk (monomial α.1 (c α))
    rw [← algebraMap_smul S (c α), ← Submodule.Quotient.mk_smul, smul_eq_mul, algebraMap_eq,
      C_mul_monomial, mul_one]
  have hbij : Function.Bijective Φ := by
    refine ⟨fun c₁ c₂ hc ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hsub0 : Φ (c₁ - c₂) = 0 := by rw [map_sub, hc, sub_self]
      have hmemJ : (∑ α ∈ (c₁ - c₂).support, monomial α.1 ((c₁ - c₂) α)) ∈ J := by
        have hz : ((Φ (c₁ - c₂) : quotientZGradedPiece (zGradedPiece K σ) J (n : ℤ)) : S ⧸ J) =
            0 := congrArg Subtype.val hsub0
        rw [hΦ_coe, Submodule.Quotient.mk_eq_zero] at hz
        exact hz
      ext α
      by_contra hne
      have hne' : (c₁ - c₂) α ≠ 0 := sub_ne_zero.mpr hne
      have hα_supp : α ∈ (c₁ - c₂).support := Finsupp.mem_support_iff.mpr hne'
      have hcoeff : (∑ β ∈ (c₁ - c₂).support, monomial β.1 ((c₁ - c₂) β)).coeff α.1 =
          (c₁ - c₂) α := by
        rw [coeff_sum, Finset.sum_eq_single α]
        · simp [coeff_monomial]
        · intro β _ hβα
          have hval : β.1 ≠ α.1 := fun heq ↦ hβα (Subtype.ext heq)
          simp [coeff_monomial, hval]
        · intro hnot; exact absurd hα_supp hnot
      have hsupp : α.1 ∈ (∑ β ∈ (c₁ - c₂).support, monomial β.1 ((c₁ - c₂) β)).support :=
        mem_support_iff.mpr (hcoeff.symm ▸ hne')
      exact α.2.2 (isMonomialIdeal_iff.mp hJ hmemJ α.1 hsupp)
    · obtain ⟨p, hp, rfl⟩ := mem_quotientZGradedPiece_iff.mp hy
      have hp_deg : ∀ γ ∈ p.support, ∑ i : σ, γ i = n := fun γ hγ ↦ by
        have h := mem_zGradedPiece_iff.mp hp (mem_support_iff.mp hγ)
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
        exact_mod_cast h
      let c : Bn →₀ K :=
        ∑ γ ∈ p.support.attach,
          if hγ : monomial γ.1 (1 : K) ∈ J then 0
          else Finsupp.single ⟨γ.1, hp_deg γ.1 γ.2, hγ⟩ (p.coeff γ.1)
      refine ⟨c, Subtype.ext ?_⟩
      change ((Φ c : quotientZGradedPiece (zGradedPiece K σ) J (n : ℤ)) : S ⧸ J) =
        Submodule.Quotient.mk p
      have hc_eq : Φ c = ∑ γ ∈ p.support.attach,
          if hγ : monomial γ.1 (1 : K) ∈ J then 0
          else p.coeff γ.1 • (⟨(Submodule.Quotient.mk (monomial γ.1 (1 : K)) : S ⧸ J),
            mk_mem_quotientZGradedPiece J (hmem_deg ⟨γ.1, hp_deg γ.1 γ.2, hγ⟩)⟩ :
              quotientZGradedPiece (zGradedPiece K σ) J (n : ℤ)) := by
        dsimp only [c]
        rw [map_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        split_ifs with hγ
        · exact map_zero Φ
        · dsimp only [Φ]
          rw [Finsupp.linearCombination_single]
      rw [hc_eq, Submodule.coe_sum]
      have hpsum : (Submodule.Quotient.mk p : S ⧸ J) =
          ∑ γ ∈ p.support.attach,
            (Submodule.Quotient.mk (monomial γ.1 (p.coeff γ.1)) : S ⧸ J) := by
        conv_lhs => rw [← support_sum_monomial_coeff p]
        change (J : Submodule S S).mkQ (∑ γ ∈ p.support, monomial γ (p.coeff γ)) = _
        rw [map_sum, ← Finset.sum_attach p.support fun γ ↦
          (J : Submodule S S).mkQ (monomial γ (p.coeff γ))]
        rfl
      rw [hpsum]
      refine Finset.sum_congr rfl fun ⟨γ, hγ_supp⟩ _ ↦ ?_
      dsimp only
      split_ifs with hγJ
      · rw [Submodule.coe_zero, eq_comm, Submodule.Quotient.mk_eq_zero]
        have hmul : monomial γ (p.coeff γ) = C (p.coeff γ) * monomial γ 1 := by
          rw [C_mul_monomial, mul_one]
        exact hmul ▸ J.mul_mem_left _ hγJ
      · rw [Submodule.coe_smul]
        change p.coeff γ • (Submodule.Quotient.mk (monomial γ (1 : K)) : S ⧸ J) =
          Submodule.Quotient.mk (monomial γ (p.coeff γ))
        rw [← algebraMap_smul S (p.coeff γ), ← Submodule.Quotient.mk_smul, smul_eq_mul,
          algebraMap_eq, C_mul_monomial, mul_one]
  let e : (Bn →₀ K) ≃ₗ[K] quotientZGradedPiece (zGradedPiece K σ) J (n : ℤ) :=
    LinearEquiv.ofBijective Φ hbij
  rw [← e.finrank_eq, Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne]

/-- Additivity of `zHilbertPowerSeries` for any ideal `I : Ideal (MvPolynomial σ K)` over
`[Field K] [Finite σ]`. -/
theorem zHilbertPowerSeries_add_quotient {K σ : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    zHilbertPowerSeries K (zGradedPiece K σ) =
      zHilbertPowerSeries K (submoduleZGradedPiece (zGradedPiece K σ) I) +
        zHilbertPowerSeries K (quotientZGradedPiece (zGradedPiece K σ) I) := by
  ext n
  rw [map_add, coeff_zHilbertPowerSeries, coeff_zHilbertPowerSeries, coeff_zHilbertPowerSeries,
    ← Nat.cast_add]
  congr 1
  let g_n : zGradedPiece K σ (n : ℤ) →ₗ[K]
      quotientZGradedPiece (zGradedPiece K σ) I (n : ℤ) :=
    { toFun := fun x ↦ ⟨Submodule.Quotient.mk x.1, mk_mem_quotientZGradedPiece _ x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hg_surj : Function.Surjective g_n := fun ⟨y, hy⟩ ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_quotientZGradedPiece_iff.mp hy
    exact ⟨⟨p, hp⟩, rfl⟩
  let eker : LinearMap.ker g_n ≃ₗ[K]
      submoduleZGradedPiece (zGradedPiece K σ) I (n : ℤ) :=
    { toFun := fun ⟨⟨x, hx⟩, hker⟩ ↦
        ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hker)⟩, hx⟩
      invFun := fun ⟨⟨x, hxI⟩, hxdeg⟩ ↦
        ⟨⟨x, hxdeg⟩, Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr hxI)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdim := (LinearMap.finrank_range_add_finrank_ker g_n).symm
  rwa [LinearMap.range_eq_top.mpr hg_surj, finrank_top, eker.finrank_eq, add_comm] at hdim

end MonomialQuotientHelpers

end Papers.arxiv_1307_6084
