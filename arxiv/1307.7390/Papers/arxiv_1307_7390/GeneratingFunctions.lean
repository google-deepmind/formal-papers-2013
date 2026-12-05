module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, and
   Mark C. Wilson, "Congruence successions in compositions", arXiv:1307.7390 (v1),
   https://arxiv.org/abs/1307.7390. Original paper copyright (c) 2013 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1307_7390.PeriodicSystems
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generating-Function Specializations, Carlitz Limit, and Rational Forms (`arXiv:1307.7390v1`)

Bivariate and univariate generating-series specializations of the `(m, r)`-congruence succession
formulas: the Carlitz limiting formula (`q = 0`, `m → ∞`), `q = 1` specialization, Carlitz series
equivalence, `m = 1` identities, and the cleared-denominator rational generating-function
identities for `F_2(x, y, q)` and `F_m(x, 1, 0)`.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-1307.7390»`:

- **Bivariate and univariate series**: `gfX₂`, `gfY₂`, `carlitzSeries`, `compCountSeries`,
  `noMCongrPowerSeries`, and `parityAltPowerSeries`.
- **Carlitz limit**: `qZeroVec`, `qZeroVec_def`, `evalQZero`, `evalQZero_def`,
  `evalQZero_ringInverse`, `coeff_evalQZero_mCongrSeries`, `carlitzSeries_coeff_eq_mCongrSeries`,
  `carlitzSeries_coeff_eq_trunc_inverse`, `tendsto_evalQZero_mCongrSeries_eq_carlitzSeries`, and
  `carlitzSeries_eq_inverse_tsum`.
- **Specializations and rational identities**: `compCountSeries_eq`, `evalQOne_congrSeries`,
  `carlitz_sum_equiv`, `carlitzSeries_eq_carlitz_sum`, `mCongrSeries_one_mul_denom`,
  `mCongrSeries_one_alt`, `paritySeries_mul_denom`, `evalQZero_paritySeries_mul_denom`,
  `noMCongrPowerSeries_eq`, `noMCongrPowerSeries_mul_denom`, and
  `parityAltPowerSeries_mul_denom`.

## Source correspondence

Formalizes Corollary 4, Remarks 1–3, and the rational generating-function identities of Sections
2–4 in `arXiv:1307.7390v1` (`main.tex`, lines 147–188, 228–236,
266–270, 314, and 420–425):
- Corollary 4 (Eq. (5), lines 149–154): `carlitzSeries_coeff_eq_mCongrSeries`,
  `carlitzSeries_coeff_eq_trunc_inverse`, `tendsto_evalQZero_mCongrSeries_eq_carlitzSeries`,
  `carlitzSeries_eq_inverse_tsum`.
- Remarks 1–3 (Eq. (6), lines 159–179): `evalQOne_congrSeries`, `compCountSeries_eq`,
  `carlitz_sum_equiv`, `carlitzSeries_eq_carlitz_sum`, `mCongrSeries_one_mul_denom`,
  `mCongrSeries_one_alt`.
- Section 3 (Eq. (7), lines 185, 228–236, 266–270) & Section 4 (lines 314, 420–425):
  `paritySeries_mul_denom`, `evalQZero_paritySeries_mul_denom`, `noMCongrPowerSeries_eq`,
  `noMCongrPowerSeries_mul_denom`, `parityAltPowerSeries_mul_denom`.

## Formalization notes

Remark 3's second identity for `m = 1` is stated in cleared-denominator form
`gfQ K * mCongrSeries K 1 = ...` to avoid formal division by `q` at `q = 0`.
-/

public section

open scoped Finset MvPowerSeries.WithPiTopology

namespace Papers.arxiv_1307_7390

open Composition

/-! ### Bivariate and univariate formal generating series -/

section BivariateAndUnivariate

variable (K : Type*) [Semiring K]

/-- First indeterminate `x` in `MvPowerSeries (Fin 2) K`. -/
@[expose] noncomputable def gfX₂ : MvPowerSeries (Fin 2) K := MvPowerSeries.X 0

/-- Second indeterminate `y` in `MvPowerSeries (Fin 2) K`. -/
@[expose] noncomputable def gfY₂ : MvPowerSeries (Fin 2) K := MvPowerSeries.X 1

/-- Unfolding lemma for `gfX₂`. -/
theorem gfX₂_def : gfX₂ K = MvPowerSeries.X 0 := rfl

/-- Unfolding lemma for `gfY₂`. -/
theorem gfY₂_def : gfY₂ K = MvPowerSeries.X 1 := rfl

@[simp] theorem constantCoeff_gfX₂ : MvPowerSeries.constantCoeff (gfX₂ K) = 0 :=
  MvPowerSeries.constantCoeff_X 0
@[simp] theorem constantCoeff_gfY₂ : MvPowerSeries.constantCoeff (gfY₂ K) = 0 :=
  MvPowerSeries.constantCoeff_X 1

/-- Bivariate formal generating series for Carlitz compositions by size `n` and parts `d`. -/
@[expose] def carlitzSeries : MvPowerSeries (Fin 2) K := fun μ ↦ (carlitzCount (μ 0) (μ 1) : K)

/-- Unfolding lemma for `carlitzSeries`. -/
theorem carlitzSeries_def :
    carlitzSeries K = fun μ ↦ (carlitzCount (μ 0) (μ 1) : K) := rfl

@[simp] theorem coeff_carlitzSeries (μ : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff μ (carlitzSeries K) = (carlitzCount (μ 0) (μ 1) : K) := rfl

@[simp] theorem constantCoeff_carlitzSeries :
    MvPowerSeries.constantCoeff (carlitzSeries K) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_carlitzSeries]
  simp [carlitzCount_zero_left]

/-- Bivariate generating series counting all compositions of `n` into `d` parts. -/
@[expose] def compCountSeries : MvPowerSeries (Fin 2) K :=
  fun μ ↦ (#{c : Composition (μ 0) | c.length = μ 1} : K)

/-- Unfolding lemma for `compCountSeries`. -/
theorem compCountSeries_def :
    compCountSeries K = fun μ ↦ (#{c : Composition (μ 0) | c.length = μ 1} : K) := rfl

@[simp] theorem coeff_compCountSeries (μ : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff μ (compCountSeries K) =
      (#{c : Composition (μ 0) | c.length = μ 1} : K) := rfl

/-- Univariate formal generating series `F_m(x, 1, 0)` for compositions with no `m`-congruence
successions. -/
@[expose] def noMCongrPowerSeries (m : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (noMCongrCount m n : K)

/-- Unfolding lemma for `noMCongrPowerSeries`. -/
theorem noMCongrPowerSeries_def (m : ℕ) :
    noMCongrPowerSeries K m = PowerSeries.mk fun n ↦ (noMCongrCount m n : K) := rfl

@[simp] theorem coeff_noMCongrPowerSeries (m n : ℕ) :
    PowerSeries.coeff n (noMCongrPowerSeries K m) = (noMCongrCount m n : K) :=
  PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_noMCongrPowerSeries (m : ℕ) :
    PowerSeries.constantCoeff (noMCongrPowerSeries K m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_noMCongrPowerSeries,
    ← sum_countMCongr_eq_noMCongrCount, Finset.sum_range_one, countMCongr_def,
    countCongr_zero_left]
  simp

/-- Univariate formal generating series `F_2(x, 1, 0)` for parity-alternating compositions. -/
@[expose] def parityAltPowerSeries : PowerSeries K := noMCongrPowerSeries K 2

/-- Unfolding lemma for `parityAltPowerSeries`. -/
theorem parityAltPowerSeries_def : parityAltPowerSeries K = noMCongrPowerSeries K 2 := rfl

@[simp] theorem coeff_parityAltPowerSeries (n : ℕ) :
    PowerSeries.coeff n (parityAltPowerSeries K) = (parityAltCount n : K) := by
  rw [parityAltPowerSeries_def, coeff_noMCongrPowerSeries]; rfl

@[simp] theorem constantCoeff_parityAltPowerSeries :
    PowerSeries.constantCoeff (parityAltPowerSeries K) = 1 :=
  constantCoeff_noMCongrPowerSeries K 2

end BivariateAndUnivariate

/-! ### Private coefficient helpers -/

private lemma coeff_X_pow_mul_series {σ K : Type*} [Semiring K] (f : MvPowerSeries σ K)
    (i : σ) (k : ℕ) (μ : σ →₀ ℕ) :
    MvPowerSeries.coeff μ ((MvPowerSeries.X i : MvPowerSeries σ K) ^ k * f) =
      if k ≤ μ i then MvPowerSeries.coeff (μ - Finsupp.single i k) f else 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single i k ≤ μ ↔ k ≤ μ i := by
    rw [Finsupp.le_def]
    refine ⟨fun h ↦ by simpa using h i, fun hk j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; simp [hk]
    · simp [hj]
  simp only [hle]

private lemma coeff_X_mul_series {σ K : Type*} [Semiring K] (f : MvPowerSeries σ K)
    (i : σ) (μ : σ →₀ ℕ) :
    MvPowerSeries.coeff μ ((MvPowerSeries.X i : MvPowerSeries σ K) * f) =
      if 1 ≤ μ i then MvPowerSeries.coeff (μ - Finsupp.single i 1) f else 0 := by
  simpa using coeff_X_pow_mul_series f i 1 μ

private lemma isUnit_of_constantCoeff_eq_one {σ K : Type*} [CommRing K]
    {f : MvPowerSeries σ K} (hf : MvPowerSeries.constantCoeff f = 1) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)

/-! ### Carlitz specialization (`q = 0`, `m → ∞`) -/

section CarlitzLimit

/-- Substitution vector `(x, y, 0)` mapping `Fin 3` to `MvPowerSeries (Fin 2) K`. -/
@[expose] noncomputable def qZeroVec (K : Type*) [CommRing K] : Fin 3 → MvPowerSeries (Fin 2) K :=
  ![MvPowerSeries.X 0, MvPowerSeries.X 1, 0]

/-- Unfolding lemma for `qZeroVec`. -/
theorem qZeroVec_def (K : Type*) [CommRing K] :
    qZeroVec K = ![MvPowerSeries.X 0, MvPowerSeries.X 1, 0] := rfl

/-- Substitution validity for `qZeroVec`. -/
theorem hasSubst_qZeroVec (K : Type*) [CommRing K] :
    MvPowerSeries.HasSubst (qZeroVec K) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [qZeroVec]

/-- Ring homomorphism `MvPowerSeries (Fin 3) K →+* MvPowerSeries (Fin 2) K` evaluating
`q = 0` (`X 0 ↦ X 0`, `X 1 ↦ X 1`, `X 2 ↦ 0`). -/
@[expose] noncomputable def evalQZero (K : Type*) [CommRing K] :
    MvPowerSeries (Fin 3) K →+* MvPowerSeries (Fin 2) K :=
  (MvPowerSeries.substAlgHom (R := K) (hasSubst_qZeroVec K)).toRingHom

/-- Unfolding lemma for `evalQZero`. -/
theorem evalQZero_def (K : Type*) [CommRing K] :
    evalQZero K = (MvPowerSeries.substAlgHom (R := K) (hasSubst_qZeroVec K)).toRingHom := rfl

private lemma evalQZero_apply (K : Type*) [CommRing K] (f : MvPowerSeries (Fin 3) K) :
    evalQZero K f = MvPowerSeries.subst (qZeroVec K) f := by
  simp [evalQZero]

@[simp] theorem evalQZero_gfX (K : Type*) [CommRing K] : evalQZero K (gfX K) = gfX₂ K := by
  rw [evalQZero_apply, gfX_def, gfX₂_def, MvPowerSeries.subst_X (hasSubst_qZeroVec K)]; rfl

@[simp] theorem evalQZero_gfY (K : Type*) [CommRing K] : evalQZero K (gfY K) = gfY₂ K := by
  rw [evalQZero_apply, gfY_def, gfY₂_def, MvPowerSeries.subst_X (hasSubst_qZeroVec K)]; rfl

@[simp] theorem evalQZero_gfQ (K : Type*) [CommRing K] : evalQZero K (gfQ K) = 0 := by
  rw [evalQZero_apply, gfQ_def, MvPowerSeries.subst_X (hasSubst_qZeroVec K)]; rfl

@[simp] theorem coeff_evalQZero (K : Type*) [CommRing K] (f : MvPowerSeries (Fin 3) K)
    (μ : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff μ (evalQZero K f) =
      MvPowerSeries.coeff (Finsupp.single 0 (μ 0) + Finsupp.single 1 (μ 1)) f := by
  rw [evalQZero_apply, MvPowerSeries.coeff_subst (hasSubst_qZeroVec K)]
  have hprod : ∀ d : Fin 3 →₀ ℕ,
      (d.prod fun s e ↦ (qZeroVec K s) ^ e) =
        if d 2 = 0 then
          MvPowerSeries.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) (1 : K)
        else 0 := by
    intro d
    have hfin : d.prod (fun s e ↦ (qZeroVec K s) ^ e) =
        (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) ^ d 0 *
        (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) ^ d 1 *
        (0 : MvPowerSeries (Fin 2) K) ^ d 2 := by
      rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ d.support)
        (fun s _ hs ↦ by rw [Finsupp.notMem_support_iff] at hs; simp [hs]), Fin.prod_univ_three]
      rfl
    rw [hfin]; by_cases h2 : d 2 = 0
    · simp [h2, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial]
    · simp [h2]
  rw [finsum_eq_single _ (Finsupp.single (0 : Fin 3) (μ 0) + Finsupp.single (1 : Fin 3) (μ 1))]
  · have h2 : (Finsupp.single (0 : Fin 3) (μ 0) + Finsupp.single (1 : Fin 3) (μ 1)) 2 = 0 := by
      simp
    have h01 : Finsupp.single (0 : Fin 2)
        ((Finsupp.single (0 : Fin 3) (μ 0) + Finsupp.single (1 : Fin 3) (μ 1) :
          Fin 3 →₀ ℕ) 0) +
        Finsupp.single 1 ((Finsupp.single (0 : Fin 3) (μ 0) + Finsupp.single (1 : Fin 3) (μ 1) :
          Fin 3 →₀ ℕ) 1) = μ := by
      ext i; fin_cases i <;> simp
    rw [hprod, h01]
    simp [h2]
  · intro d hd; rw [hprod]
    split_ifs with h2
    · classical
      rw [MvPowerSeries.coeff_monomial, ite_eq_right (fun heq ↦ ?_), smul_zero]
      apply hd; ext i; fin_cases i
      · simpa using (congrArg (fun ν : Fin 2 →₀ ℕ ↦ ν 0) heq).symm
      · simpa using (congrArg (fun ν : Fin 2 →₀ ℕ ↦ ν 1) heq).symm
      · simp [h2]
    · simp

/-- `evalQZero K` commutes with `Ring.inverse` on units. -/
theorem evalQZero_ringInverse {K : Type*} [CommRing K] {f : MvPowerSeries (Fin 3) K}
    (hf : IsUnit f) :
    evalQZero K (Ring.inverse f) = Ring.inverse (evalQZero K f) := by
  have huf : IsUnit (evalQZero K f) := hf.map (evalQZero K)
  calc evalQZero K (Ring.inverse f)
      = evalQZero K (Ring.inverse f) * (evalQZero K f * Ring.inverse (evalQZero K f)) := by
        rw [Ring.mul_inverse_cancel _ huf, mul_one]
    _ = evalQZero K (Ring.inverse f * f) * Ring.inverse (evalQZero K f) := by
        rw [← mul_assoc, ← map_mul]
    _ = Ring.inverse (evalQZero K f) := by
        rw [Ring.inverse_mul_cancel _ hf, map_one, one_mul]

/-- Coefficient extraction for `evalQZero K (mCongrSeries K m)`. -/
theorem coeff_evalQZero_mCongrSeries (K : Type*) [CommRing K] (m : ℕ) (μ : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff μ (evalQZero K (mCongrSeries K m)) =
      (countMCongr m (μ 0) (μ 1) 0 : K) := by
  rw [coeff_evalQZero, coeff_mCongrSeries]; simp

/-- Finite-`m` stabilization: for `μ 0 < m`, the `μ`-th coefficient of
`evalQZero K (mCongrSeries K m)` equals `coeff μ (carlitzSeries K)`. -/
theorem carlitzSeries_coeff_eq_mCongrSeries (K : Type*) [CommRing K] {m : ℕ}
    {μ : Fin 2 →₀ ℕ} (hm : μ 0 < m) :
    MvPowerSeries.coeff μ (evalQZero K (mCongrSeries K m)) =
      MvPowerSeries.coeff μ (carlitzSeries K) := by
  rw [coeff_evalQZero_mCongrSeries, coeff_carlitzSeries,
    countMCongr_eq_carlitzCount_of_lt hm (μ 1)]

private lemma coeff_add_single_zero {K : Type*} [Semiring K] {f : MvPowerSeries (Fin 2) K}
    (μ : Fin 2 →₀ ℕ) {k : ℕ} (hk : μ 0 < k) :
    MvPowerSeries.coeff μ ((gfX₂ K) ^ k * f) = 0 := by
  rw [gfX₂_def, coeff_X_pow_mul_series, ite_eq_right (not_le.mpr hk)]

private lemma coeff_ringInverse_congr_of_coeff_eq {σ K : Type*} [CommRing K]
    {f g : MvPowerSeries σ K} (hf : MvPowerSeries.constantCoeff f = 1)
    (hg : MvPowerSeries.constantCoeff g = 1) (μ : σ →₀ ℕ)
    (hfg : ∀ ν ≤ μ, MvPowerSeries.coeff ν f = MvPowerSeries.coeff ν g) :
    MvPowerSeries.coeff μ (Ring.inverse f) = MvPowerSeries.coeff μ (Ring.inverse g) := by
  classical
  have huf : IsUnit f := isUnit_of_constantCoeff_eq_one hf
  have hug : IsUnit g := isUnit_of_constantCoeff_eq_one hg
  have hinv_f : Ring.inverse f = MvPowerSeries.invOfUnit f 1 := by
    calc Ring.inverse f = Ring.inverse f * (f * MvPowerSeries.invOfUnit f 1) := by
          rw [MvPowerSeries.mul_invOfUnit f 1 hf, mul_one]
      _ = (Ring.inverse f * f) * MvPowerSeries.invOfUnit f 1 := (mul_assoc _ _ _).symm
      _ = MvPowerSeries.invOfUnit f 1 := by rw [Ring.inverse_mul_cancel _ huf, one_mul]
  have hinv_g : Ring.inverse g = MvPowerSeries.invOfUnit g 1 := by
    calc Ring.inverse g = Ring.inverse g * (g * MvPowerSeries.invOfUnit g 1) := by
          rw [MvPowerSeries.mul_invOfUnit g 1 hg, mul_one]
      _ = (Ring.inverse g * g) * MvPowerSeries.invOfUnit g 1 := (mul_assoc _ _ _).symm
      _ = MvPowerSeries.invOfUnit g 1 := by rw [Ring.inverse_mul_cancel _ hug, one_mul]
  rw [hinv_f, hinv_g]
  let deg : (σ →₀ ℕ) → ℕ := fun ν ↦ ν.sum fun _ k ↦ k
  have hdeg_lt : ∀ {a b ν : σ →₀ ℕ}, a + b = ν → b < ν → deg b < deg ν := by
    intro a b ν hab hlt
    have hsum : deg ν = deg a + deg b := by
      dsimp only [deg]; rw [← hab, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have ha_ne : a ≠ 0 := fun ha0 ↦ by rw [ha0, zero_add] at hab; exact hlt.ne hab
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ha_ne
    have hpos : 0 < deg a :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi))
    omega
  have hmain : ∀ n : ℕ, ∀ ν : σ →₀ ℕ, deg ν = n →
      (∀ τ ≤ ν, MvPowerSeries.coeff τ f = MvPowerSeries.coeff τ g) →
      MvPowerSeries.coeff ν (MvPowerSeries.invOfUnit f 1) =
        MvPowerSeries.coeff ν (MvPowerSeries.invOfUnit g 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ν hν hfgν
      rw [MvPowerSeries.coeff_invOfUnit, MvPowerSeries.coeff_invOfUnit]
      split_ifs with h0
      · rfl
      · congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx
        split_ifs with hlt
        · rw [hfgν x.1 (hx ▸ le_self_add)]
          congr 1
          exact ih (deg x.2) (hν ▸ hdeg_lt hx hlt) x.2 rfl
            fun τ hτ ↦ hfgν τ (hτ.trans (hx ▸ le_add_self))
        · rfl
  exact hmain (deg μ) μ rfl hfg

/-- Finite truncation formula for `carlitzSeries K`: for any `μ : Fin 2 →₀ ℕ` and any `M ≥ μ 0`,
`coeff μ (carlitzSeries K)` equals the `μ`-th coefficient of the truncated inverse series. -/
theorem carlitzSeries_coeff_eq_trunc_inverse (K : Type*) [CommRing K] {M : ℕ}
    {μ : Fin 2 →₀ ℕ} (hM : μ 0 ≤ M) :
    MvPowerSeries.coeff μ (carlitzSeries K) =
      MvPowerSeries.coeff μ (Ring.inverse (1 - ∑ a ∈ Finset.Icc 1 M,
        (gfX₂ K) ^ a * gfY₂ K * Ring.inverse (1 + (gfX₂ K) ^ a * gfY₂ K))) := by
  classical
  let m := M + 1
  have hm : 1 ≤ m := by omega
  have hμm : μ 0 < m := by omega
  rw [← carlitzSeries_coeff_eq_mCongrSeries K hμm, mCongrSeries_eq K hm]
  have hden_unit : IsUnit (1 - ∑ a ∈ Finset.Icc 1 m,
      (gfX K) ^ a * gfY K * Ring.inverse (1 - (gfX K) ^ m - (gfX K) ^ a * gfY K * (gfQ K - 1))) :=
    isUnit_of_constantCoeff_eq_one (by
      rw [map_sub, map_one, map_sum, Finset.sum_eq_zero (fun _ _ ↦ by simp [map_mul]), sub_zero])
  rw [evalQZero_ringInverse hden_unit]
  have heval_den : evalQZero K (1 - ∑ a ∈ Finset.Icc 1 m,
      (gfX K) ^ a * gfY K * Ring.inverse (1 - (gfX K) ^ m - (gfX K) ^ a * gfY K * (gfQ K - 1))) =
      1 - ∑ a ∈ Finset.Icc 1 m,
        (gfX₂ K) ^ a * gfY₂ K * Ring.inverse (1 - (gfX₂ K) ^ m + (gfX₂ K) ^ a * gfY₂ K) := by
    rw [map_sub, map_one, map_sum]; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hunit_in : IsUnit (1 - (gfX K) ^ m - (gfX K) ^ a * gfY K * (gfQ K - 1)) :=
      isUnit_of_constantCoeff_eq_one (by
        rw [map_sub, map_sub, map_one, map_pow, constantCoeff_gfX, zero_pow (by omega : m ≠ 0)]
        simp [map_mul])
    rw [map_mul, map_mul, map_pow, evalQZero_gfX, evalQZero_gfY, evalQZero_ringInverse hunit_in,
      map_sub, map_sub, map_one, map_pow, map_mul, map_mul, map_pow, map_sub,
      evalQZero_gfX, evalQZero_gfY, evalQZero_gfQ, map_one]
    ring_nf
  rw [heval_den]
  refine coeff_ringInverse_congr_of_coeff_eq ?_ ?_ μ fun ν hν ↦ ?_
  · rw [map_sub, map_one, map_sum, Finset.sum_eq_zero (fun _ _ ↦ by simp [map_mul]), sub_zero]
  · rw [map_sub, map_one, map_sum, Finset.sum_eq_zero (fun _ _ ↦ by simp [map_mul]), sub_zero]
  · have hν0 : ν 0 < m := lt_of_le_of_lt (hν 0) hμm
    rw [map_sub, map_sub, map_sum, map_sum]; congr 1
    have hm_split : Finset.Icc 1 m = insert m (Finset.Icc 1 M) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hm_split, Finset.sum_insert (by simp [m]),
      show MvPowerSeries.coeff ν ((gfX₂ K) ^ m * gfY₂ K *
        Ring.inverse (1 - (gfX₂ K) ^ m + (gfX₂ K) ^ m * gfY₂ K)) = 0 by
        rw [mul_assoc]; exact coeff_add_single_zero ν hν0, zero_add]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [mul_assoc, mul_assoc, gfX₂_def, coeff_X_pow_mul_series, coeff_X_pow_mul_series]
    split_ifs with haν
    · rw [gfY₂_def, coeff_X_mul_series, coeff_X_mul_series]
      split_ifs with hyν
      · refine coeff_ringInverse_congr_of_coeff_eq ?_ ?_ _ fun τ hτ ↦ ?_
        · simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : a ≠ 0)]
        · simp [zero_pow (by omega : a ≠ 0)]
        · have hτ0 : τ 0 < m := by
            have h1 : τ 0 ≤ (ν - Finsupp.single (0 : Fin 2) a - Finsupp.single (1 : Fin 2) 1 :
                Fin 2 →₀ ℕ) 0 := hτ 0
            have h2 : (ν - Finsupp.single (0 : Fin 2) a - Finsupp.single (1 : Fin 2) 1 :
                Fin 2 →₀ ℕ) 0 ≤ ν 0 := by simp
            exact lt_of_le_of_lt (h1.trans h2) hν0
          have hm_term : MvPowerSeries.coeff τ ((gfX₂ K) ^ m) = 0 := by
            simpa [mul_one] using coeff_add_single_zero (f := (1 : MvPowerSeries (Fin 2) K)) τ hτ0
          rw [gfX₂_def] at hm_term; simp [hm_term]
      · rfl
    · rfl

/-- Limit as `m → ∞`: in `MvPowerSeries.WithPiTopology`, `evalQZero K (mCongrSeries K m)`
converges to `carlitzSeries K`. -/
theorem tendsto_evalQZero_mCongrSeries_eq_carlitzSeries (K : Type*) [CommRing K]
    [TopologicalSpace K] :
    Filter.Tendsto (fun m ↦ evalQZero K (mCongrSeries K m)) Filter.atTop
      (nhds (carlitzSeries K)) := by
  rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro μ
  exact tendsto_atTop_of_eventually_const (i₀ := μ 0 + 1) fun _ hm ↦
    carlitzSeries_coeff_eq_mCongrSeries K (by omega)

/-- Explicit infinite-sum inverse formula for `carlitzSeries K` in
`MvPowerSeries.WithPiTopology`:
`carlitzSeries K = (1 - ∑' a : ℕ+, (gfX₂ K)^a * gfY₂ K / (1 + (gfX₂ K)^a * gfY₂ K))⁻¹`. -/
theorem carlitzSeries_eq_inverse_tsum (K : Type*) [CommRing K] [TopologicalSpace K] [T2Space K] :
    carlitzSeries K =
      Ring.inverse (1 - ∑' a : ℕ+,
        (gfX₂ K) ^ (a : ℕ) * gfY₂ K * Ring.inverse (1 + (gfX₂ K) ^ (a : ℕ) * gfY₂ K)) := by
  classical
  let termN : ℕ → MvPowerSeries (Fin 2) K := fun a ↦
    (gfX₂ K) ^ a * gfY₂ K * Ring.inverse (1 + (gfX₂ K) ^ a * gfY₂ K)
  let term : ℕ+ → MvPowerSeries (Fin 2) K := fun a ↦ termN (a : ℕ)
  let limSer : MvPowerSeries (Fin 2) K := fun μ ↦
    ∑ a ∈ Finset.Icc 1 (μ 0), MvPowerSeries.coeff μ (termN a)
  have hsum : ∑' a : ℕ+, term a = limSer := by
    refine HasSum.tsum_eq ?_
    rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro μ
    let fPNat : ℕ ↪ ℕ+ := ⟨Nat.succPNat, fun _ _ h ↦ Nat.succPNat_inj.mp h⟩
    let s : Finset ℕ+ := (Finset.range (μ 0)).map fPNat
    have hfin : ∀ a ∉ s, MvPowerSeries.coeff μ (term a) = 0 := by
      intro a ha
      have ha1 : 1 ≤ (a : ℕ) := a.2
      have hlt : μ 0 < (a : ℕ) := by
        by_contra hle; push Not at hle
        apply ha; rw [Finset.mem_map]
        refine ⟨(a : ℕ) - 1, Finset.mem_range.mpr (by omega), PNat.coe_injective ?_⟩
        change (Nat.succPNat ((a : ℕ) - 1) : ℕ) = (a : ℕ)
        rw [Nat.succPNat_coe]; omega
      dsimp only [term, termN]; rw [mul_assoc]; exact coeff_add_single_zero μ hlt
    have hcoe : ∑ a ∈ s, MvPowerSeries.coeff μ (term a) =
        ∑ a ∈ Finset.Icc 1 (μ 0), MvPowerSeries.coeff μ (termN a) :=
      Finset.sum_bij (fun a _ ↦ (a : ℕ))
        (fun a ha ↦ by
          rw [Finset.mem_map] at ha; rcases ha with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          change (Nat.succPNat k : ℕ) ∈ Finset.Icc 1 (μ 0)
          rw [Nat.succPNat_coe]
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ PNat.coe_injective h)
        (fun a ha ↦ by
          have h1 := (Finset.mem_Icc.mp ha).1
          have h2 := (Finset.mem_Icc.mp ha).2
          refine ⟨⟨a, h1⟩, Finset.mem_map.mpr ⟨a - 1, Finset.mem_range.mpr (by omega),
            PNat.coe_injective ?_⟩, rfl⟩
          change (Nat.succPNat (a - 1) : ℕ) = a
          rw [Nat.succPNat_coe]; omega)
        (fun _ _ ↦ rfl)
    rw [show MvPowerSeries.coeff μ limSer = ∑ a ∈ s, MvPowerSeries.coeff μ (term a) from hcoe.symm]
    exact hasSum_sum_of_ne_finset_zero hfin
  ext μ; rw [carlitzSeries_coeff_eq_trunc_inverse K (le_refl (μ 0))]
  refine coeff_ringInverse_congr_of_coeff_eq ?_ ?_ μ fun ν hν ↦ ?_
  · rw [map_sub, map_one, map_sum, Finset.sum_eq_zero (fun _ _ ↦ by simp [map_mul]), sub_zero]
  · rw [map_sub, map_one, hsum]
    have h0 : MvPowerSeries.constantCoeff limSer = 0 := by
      change ∑ a ∈ Finset.Icc 1 ((0 : Fin 2 →₀ ℕ) 0), MvPowerSeries.coeff 0 (termN a) = 0
      simp
    rw [h0, sub_zero]
  · rw [map_sub, map_sub, MvPowerSeries.coeff_one, hsum]
    have hlhs : MvPowerSeries.coeff ν
        (∑ a ∈ Finset.Icc 1 (μ 0),
          (gfX₂ K) ^ a * gfY₂ K * Ring.inverse (1 + (gfX₂ K) ^ a * gfY₂ K)) =
        ∑ a ∈ Finset.Icc 1 (μ 0), MvPowerSeries.coeff ν (termN a) := map_sum _ _ _
    have hrhs : MvPowerSeries.coeff ν limSer =
        ∑ a ∈ Finset.Icc 1 (ν 0), MvPowerSeries.coeff ν (termN a) := rfl
    rw [hlhs, hrhs, ← Finset.sum_sdiff (Finset.Icc_subset_Icc_right (hν 0))]
    have hzero : ∑ a ∈ Finset.Icc 1 (μ 0) \ Finset.Icc 1 (ν 0),
        MvPowerSeries.coeff ν (termN a) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc, not_and_or, not_le, not_le] at ha
      rcases ha.2 with h1 | hlt
      · exact absurd ha.1.1 (not_le.mpr h1)
      · dsimp only [termN]; rw [mul_assoc]; exact coeff_add_single_zero ν hlt
    rw [hzero, zero_add]

end CarlitzLimit

/-! ### Specializations and rational generating-function identities -/

section RemarksAndRational

private lemma card_composition_length_eq_rec (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    #{c : Composition n | c.length = d} =
      #{c : Composition (n - 1) | c.length = d} +
        #{c : Composition (n - 1) | c.length = d - 1} := by
  rw [card_composition_length_eq, card_composition_length_eq, card_composition_length_eq]
  by_cases hn1 : n = 1
  · subst hn1
    by_cases hd1 : d = 1
    · subst hd1; simp
    · simp only [Nat.sub_self, ↓reduceIte, Nat.one_ne_zero, show d ≠ 0 by omega,
        show d - 1 ≠ 0 by omega, add_zero]
      exact Nat.choose_eq_zero_of_lt (by omega)
  · simp only [show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show d ≠ 0 by omega, ↓reduceIte]
    by_cases hd1 : d = 1
    · subst hd1; simp
    · simp only [show d - 1 ≠ 0 by omega, ↓reduceIte,
        show n - 1 - 1 = n - 2 by omega, show d - 1 - 1 = d - 2 by omega]
      rw [show n - 1 = (n - 2) + 1 by omega, show d - 1 = (d - 2) + 1 by omega,
        Nat.choose_succ_succ, add_comm]

/-- Closed form of the bivariate generating series for all compositions:
`compCountSeries K = (1 - x) * Ring.inverse (1 - x - x y)`. -/
theorem compCountSeries_eq (K : Type*) [CommRing K] :
    compCountSeries K =
      (1 - gfX₂ K) * Ring.inverse (1 - gfX₂ K - gfX₂ K * gfY₂ K) := by
  have hunit : IsUnit (1 - gfX₂ K - gfX₂ K * gfY₂ K) := isUnit_of_constantCoeff_eq_one (by simp)
  refine (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hunit).mpr ?_
  ext μ; rw [mul_sub, mul_sub, mul_one, map_sub, map_sub]
  have hx : MvPowerSeries.coeff μ (compCountSeries K * gfX₂ K) =
      if 1 ≤ μ 0 then (#{c : Composition (μ 0 - 1) | c.length = μ 1} : K) else 0 := by
    rw [mul_comm, gfX₂_def, coeff_X_mul_series]
    by_cases h0 : 1 ≤ μ 0
    · have h1' : (μ - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = μ 1 := by simp
      have h0' : (μ - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = μ 0 - 1 := by simp
      simp only [h0, ↓reduceIte, coeff_compCountSeries, h1']
      rw [h0']
    · simp [h0]
  have hxy : MvPowerSeries.coeff μ (compCountSeries K * (gfX₂ K * gfY₂ K)) =
      if 1 ≤ μ 0 ∧ 1 ≤ μ 1 then
        (#{c : Composition (μ 0 - 1) | c.length = μ 1 - 1} : K) else 0 := by
    rw [mul_comm (compCountSeries K), mul_assoc, gfX₂_def, coeff_X_mul_series]
    by_cases h0 : 1 ≤ μ 0
    · have h01 : (μ - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = μ 1 := by simp
      simp only [h0, ↓reduceIte, gfY₂_def, coeff_X_mul_series, h01]
      by_cases h1 : 1 ≤ μ 1
      · have hk0 : ((μ - Finsupp.single (0 : Fin 2) 1) - Finsupp.single (1 : Fin 2) 1 :
            Fin 2 →₀ ℕ) 0 = μ 0 - 1 := by simp
        have hk1 : ((μ - Finsupp.single (0 : Fin 2) 1) - Finsupp.single (1 : Fin 2) 1 :
            Fin 2 →₀ ℕ) 1 = μ 1 - 1 := by simp
        simp only [h1, ↓reduceIte, and_self, coeff_compCountSeries, hk1]
        rw [hk0]
      · simp [h1]
    · simp [h0]
  rw [hx, hxy, coeff_compCountSeries]
  have hrhs : MvPowerSeries.coeff μ (1 - gfX₂ K) =
      if μ = 0 then 1 else if μ = Finsupp.single 0 1 then -1 else 0 := by
    classical
    rw [map_sub, MvPowerSeries.coeff_one, gfX₂_def, MvPowerSeries.coeff_X]
    by_cases h0 : μ = 0
    · have hne : μ ≠ Finsupp.single 0 1 := fun heq ↦ by
        have := congrArg (fun ν : Fin 2 →₀ ℕ ↦ ν 0) heq; simp [h0] at this
      split_ifs; ring
    · simp only [h0, ↓reduceIte, zero_sub]
      split_ifs <;> ring
  rw [hrhs]
  by_cases hμ0 : μ 0 = 0
  · have hμ_ne_1 : μ ≠ Finsupp.single 0 1 := fun heq ↦ by
      have := congrArg (fun ν : Fin 2 →₀ ℕ ↦ ν 0) heq; simp [hμ0] at this
    have hzero : μ = 0 ↔ μ 1 = 0 :=
      ⟨fun h ↦ by simp [h], fun h1 ↦ by ext i; fin_cases i <;> simp [hμ0, h1]⟩
    have hnot0 : ¬ 1 ≤ μ 0 := by omega
    rw [ite_eq_right hnot0, ite_eq_right (fun h ↦ hnot0 h.1), ite_eq_right hμ_ne_1,
      card_composition_length_eq, hμ0]
    by_cases hμ1 : μ 1 = 0
    · have hμ_eq : μ = 0 := hzero.mpr hμ1
      simp [hμ_eq]
    · have hμ_ne : μ ≠ 0 := fun h ↦ hμ1 (hzero.mp h)
      simp [hμ_ne, hμ1]
  · have h0 : 1 ≤ μ 0 := Nat.pos_of_ne_zero hμ0
    have hμ_ne_0 : μ ≠ 0 := fun h ↦ hμ0 (by simp [h])
    by_cases hμ1 : μ 1 = 0
    · have hcard0 : #{c : Composition (μ 0) | c.length = μ 1} = 0 := by
        rw [card_composition_length_eq]; simp [hμ0, hμ1]
      have hnot1 : ¬ (1 ≤ μ 0 ∧ 1 ≤ μ 1) := by omega
      by_cases hμ01 : μ 0 = 1
      · have hμ_eq_1 : μ = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [hμ01, hμ1]
        have hcard1 : #{c : Composition (μ 0 - 1) | c.length = μ 1} = 1 := by
          rw [hμ01, Nat.sub_self, card_composition_length_eq]; simp [hμ1]
        rw [ite_eq_left h0, ite_eq_right hnot1, ite_eq_right hμ_ne_0, ite_eq_left hμ_eq_1,
          hcard0, hcard1]
        norm_num
      · have hμ_ne_1 : μ ≠ Finsupp.single 0 1 := fun heq ↦ by
          have heq0 := congrArg (fun ν : Fin 2 →₀ ℕ ↦ ν 0) heq
          simp only [Finsupp.single_eq_same] at heq0
          exact hμ01 heq0
        have hcard1 : #{c : Composition (μ 0 - 1) | c.length = μ 1} = 0 := by
          rw [card_composition_length_eq]; simp [hμ1, show μ 0 - 1 ≠ 0 by omega]
        rw [ite_eq_left h0, ite_eq_right hnot1, ite_eq_right hμ_ne_0, ite_eq_right hμ_ne_1,
          hcard0, hcard1]
        norm_num
    · have h1 : 1 ≤ μ 1 := Nat.pos_of_ne_zero hμ1
      have hμ_ne_1 : μ ≠ Finsupp.single 0 1 := fun heq ↦ by
        have heq1 := congrArg (fun ν : Fin 2 →₀ ℕ ↦ ν 1) heq
        simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at heq1
        exact hμ1 heq1
      simp only [hμ_ne_0, hμ_ne_1, h0, h1, and_self, ↓reduceIte]
      have hrec := congrArg (Nat.cast (R := K)) (card_composition_length_eq_rec (μ 0) (μ 1) h0 h1)
      push_cast at hrec; rw [hrec]; ring

/-- Specializing `q = 1` in `congrSeries K m r` (`1 ≤ m`) yields a coefficient sum equal to
`compCountSeries K = (1 - x) * Ring.inverse (1 - x - x y)`, and the inner coset sum
simplifies to `(1 - x - x y) * Ring.inverse (1 - x)`. -/
theorem evalQOne_congrSeries (K : Type*) [CommRing K] {m : ℕ} (r : ℕ) (hm : 1 ≤ m)
    (n d : ℕ) :
    (∑ a ∈ Finset.range (n + 1),
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 d + Finsupp.single 2 a)
        (congrSeries K m r)) =
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 d)
        ((1 - gfX₂ K) * Ring.inverse (1 - gfX₂ K - gfX₂ K * gfY₂ K)) ∧
    1 - gfY₂ K * Ring.inverse (1 - (gfX₂ K) ^ m) *
        ∑ j ∈ Finset.Icc 1 (Nat.gcd m r), ∑ l ∈ Finset.range (m / Nat.gcd m r),
          (gfX₂ K) ^ residueRep m (j + l * r) =
      (1 - gfX₂ K - gfX₂ K * gfY₂ K) * Ring.inverse (1 - gfX₂ K) := by
  constructor
  · rw [← compCountSeries_eq]
    have hidx0 : (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) d) 0 = n := by simp
    have hidx1 : (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) d) 1 = d := by simp
    have hrhs : MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 d)
        (compCountSeries K) = (#{c : Composition n | c.length = d} : K) := by
      rw [coeff_compCountSeries, hidx0, hidx1]
    rw [hrhs]
    simp only [coeff_congrSeries, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      add_zero, zero_add, ← Nat.cast_sum]
    congr 1
    let S : Finset (Composition n) := Finset.univ.filter fun c ↦ c.length = d
    have hmem : ∀ c ∈ S, congrSuccessions m r c ∈ Finset.range (n + 1) := fun c _ ↦ by
      rw [Finset.mem_range]; have h1 := congrSuccessions_le_length_sub_one m r c
      have h2 := c.length_le; omega
    have hpart := Finset.card_eq_sum_card_fiberwise hmem
    change #S = _ at hpart
    rw [show #S = #{c : Composition n | c.length = d} from rfl] at hpart
    rw [hpart]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [countCongr_def]; congr 1; ext c; dsimp only [S]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [sum_gcd_cosets_eq_sum_Icc hm r (fun a ↦ (gfX₂ K) ^ a)]
    have hunit1 : IsUnit (1 - gfX₂ K) := isUnit_of_constantCoeff_eq_one (by simp)
    have hunitm : IsUnit (1 - (gfX₂ K) ^ m) :=
      isUnit_of_constantCoeff_eq_one (by
        rw [map_sub, map_one, map_pow, constantCoeff_gfX₂, zero_pow (by omega : m ≠ 0), sub_zero])
    have hsum_shift : ∑ a ∈ Finset.Icc 1 m, (gfX₂ K) ^ a =
        gfX₂ K * ∑ a ∈ Finset.range m, (gfX₂ K) ^ a := by
      have hIcc : Finset.Icc 1 m =
          (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ha ↦ ⟨a - 1, by omega, by omega⟩, fun ⟨_, _, h⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hIcc, Finset.sum_map, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [pow_succ']
    have hgeom : (1 - gfX₂ K) * ∑ a ∈ Finset.Icc 1 m, (gfX₂ K) ^ a =
        gfX₂ K * (1 - (gfX₂ K) ^ m) := by
      rw [hsum_shift]
      have hgeo := geom_sum_mul (gfX₂ K) m
      calc (1 - gfX₂ K) * (gfX₂ K * ∑ a ∈ Finset.range m, (gfX₂ K) ^ a)
          = - (gfX₂ K * ((∑ a ∈ Finset.range m, (gfX₂ K) ^ a) * (gfX₂ K - 1))) := by ring
        _ = - (gfX₂ K * ((gfX₂ K) ^ m - 1)) := by rw [hgeo]
        _ = gfX₂ K * (1 - (gfX₂ K) ^ m) := by ring
    have hsum_eq : ∑ a ∈ Finset.Icc 1 m, (gfX₂ K) ^ a =
        gfX₂ K * (1 - (gfX₂ K) ^ m) * Ring.inverse (1 - gfX₂ K) :=
      (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hunit1).mpr (by rw [mul_comm, hgeom])
    rw [hsum_eq]
    have hc : gfY₂ K * Ring.inverse (1 - (gfX₂ K) ^ m) *
        (gfX₂ K * (1 - (gfX₂ K) ^ m) * Ring.inverse (1 - gfX₂ K)) =
        gfX₂ K * gfY₂ K * Ring.inverse (1 - gfX₂ K) := by
      calc gfY₂ K * Ring.inverse (1 - (gfX₂ K) ^ m) *
            (gfX₂ K * (1 - (gfX₂ K) ^ m) * Ring.inverse (1 - gfX₂ K))
          = gfX₂ K * gfY₂ K * ((1 - (gfX₂ K) ^ m) * Ring.inverse (1 - (gfX₂ K) ^ m)) *
            Ring.inverse (1 - gfX₂ K) := by ring
        _ = gfX₂ K * gfY₂ K * Ring.inverse (1 - gfX₂ K) := by
          rw [Ring.mul_inverse_cancel _ hunitm, mul_one]
    rw [hc]
    conv_lhs => arg 1; rw [← Ring.mul_inverse_cancel _ hunit1]
    ring

private def pnatRange (N : ℕ) : Finset ℕ+ :=
  (Finset.range N).map ⟨Nat.succPNat, fun _ _ h ↦ Nat.succPNat_inj.mp h⟩

private lemma mem_pnatRange_iff {N : ℕ} {x : ℕ+} : x ∈ pnatRange N ↔ (x : ℕ) ≤ N := by
  simp only [pnatRange, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    change (Nat.succPNat k : ℕ) ≤ N; rw [Nat.succPNat_coe]; omega
  · intro hx
    have hx1 : 1 ≤ (x : ℕ) := x.2
    refine ⟨(x : ℕ) - 1, by omega, PNat.coe_injective ?_⟩
    change (Nat.succPNat ((x : ℕ) - 1) : ℕ) = (x : ℕ); rw [Nat.succPNat_coe]; omega

private lemma coeff_mul_eq_zero_of_all_le_eq_zero {K : Type*} [CommRing K]
    (a b : MvPowerSeries (Fin 2) K) (μ : Fin 2 →₀ ℕ)
    (hb : ∀ ν ≤ μ, MvPowerSeries.coeff ν b = 0) :
    MvPowerSeries.coeff μ (a * b) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp; rw [hb p.2 (hp ▸ le_add_self), mul_zero]

/-- Equivalence between the limiting infinite series over `1 + x^a y` and the Carlitz sum over
`1 - x^j` in `MvPowerSeries (Fin 2) K`. -/
theorem carlitz_sum_equiv (K : Type*) [CommRing K] [TopologicalSpace K] [T2Space K] :
    (∑' a : ℕ+, (gfX₂ K) ^ (a : ℕ) * gfY₂ K * Ring.inverse (1 + (gfX₂ K) ^ (a : ℕ) * gfY₂ K)) =
      ∑' j : ℕ+, (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
        (gfX₂ K * gfY₂ K) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ)) := by
  let f : ℕ+ → MvPowerSeries (Fin 2) K := fun a ↦
    (gfX₂ K) ^ (a : ℕ) * gfY₂ K * Ring.inverse (1 + (gfX₂ K) ^ (a : ℕ) * gfY₂ K)
  let g : ℕ+ → MvPowerSeries (Fin 2) K := fun j ↦
    (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
      (gfX₂ K * gfY₂ K) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ))
  let c : ℕ+ × ℕ+ → MvPowerSeries (Fin 2) K := fun ⟨a, j⟩ ↦
    (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) * ((gfX₂ K) ^ (a : ℕ) * gfY₂ K) ^ (j : ℕ)
  have hc_coeff : ∀ μ : Fin 2 →₀ ℕ, ∀ p : ℕ+ × ℕ+,
      p.1 ∉ pnatRange (μ 0) ∨ p.2 ∉ pnatRange (μ 1) →
      MvPowerSeries.coeff μ (c p) = 0 := by
    intro μ ⟨a, j⟩ hp; dsimp only [c]
    rw [show ((gfX₂ K) ^ (a : ℕ) * gfY₂ K) ^ (j : ℕ) =
        (gfX₂ K) ^ ((a : ℕ) * (j : ℕ)) * (gfY₂ K) ^ (j : ℕ) by ring]
    rcases hp with ha | hj
    · rw [mem_pnatRange_iff, not_le] at ha
      have haj : μ 0 < (a : ℕ) * (j : ℕ) := lt_of_lt_of_le ha (Nat.le_mul_of_pos_right a.1 j.2)
      rw [show (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
            ((gfX₂ K) ^ ((a : ℕ) * (j : ℕ)) * (gfY₂ K) ^ (j : ℕ)) =
          (gfX₂ K) ^ ((a : ℕ) * (j : ℕ)) *
            ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) * (gfY₂ K) ^ (j : ℕ)) by ring]
      exact coeff_add_single_zero μ haj
    · rw [mem_pnatRange_iff, not_le] at hj
      rw [show (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
            ((gfX₂ K) ^ ((a : ℕ) * (j : ℕ)) * (gfY₂ K) ^ (j : ℕ)) =
            (gfY₂ K) ^ (j : ℕ) * ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
              (gfX₂ K) ^ ((a : ℕ) * (j : ℕ))) by ring,
          gfY₂_def, coeff_X_pow_mul_series, ite_eq_right (not_le.mpr hj)]
  have hhas_f : ∀ a : ℕ+, HasSum (fun j : ℕ+ ↦ c (a, j)) (f a) := by
    intro a; rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro μ
    have hfin : ∀ j ∉ pnatRange (μ 1), MvPowerSeries.coeff μ (c (a, j)) = 0 :=
      fun j hj ↦ hc_coeff μ (a, j) (Or.inr hj)
    have hIcc_sum : ∑ j ∈ pnatRange (μ 1), c (a, j) = ((gfX₂ K) ^ (a : ℕ) * gfY₂ K) *
        ∑ k ∈ Finset.range (μ 1), (- ((gfX₂ K) ^ (a : ℕ) * gfY₂ K)) ^ k := by
      rw [pnatRange, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (-1 : MvPowerSeries (Fin 2) K) ^ ((Nat.succPNat k : ℕ) - 1) *
          ((gfX₂ K) ^ (a : ℕ) * gfY₂ K) ^ (Nat.succPNat k : ℕ) = _
      rw [Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.add_sub_cancel, neg_pow, pow_succ']; ring
    have hgeo := geom_sum_mul (- ((gfX₂ K) ^ (a : ℕ) * gfY₂ K)) (μ 1)
    have hunit : IsUnit (1 + (gfX₂ K) ^ (a : ℕ) * gfY₂ K) :=
      isUnit_of_constantCoeff_eq_one (by
        simp [gfX₂_def, gfY₂_def])
    have hsum_eq : ∑ j ∈ pnatRange (μ 1), c (a, j) =
        f a - Ring.inverse (1 + (gfX₂ K) ^ (a : ℕ) * gfY₂ K) *
          ((-1 : MvPowerSeries (Fin 2) K) ^ (μ 1) *
            ((gfX₂ K) ^ (a : ℕ) * gfY₂ K) ^ (μ 1 + 1)) := by
      let d := 1 + (gfX₂ K) ^ (a : ℕ) * gfY₂ K
      have hlhs : d * ∑ j ∈ pnatRange (μ 1), c (a, j) =
          (gfX₂ K) ^ (a : ℕ) * gfY₂ K -
            (-1 : MvPowerSeries (Fin 2) K) ^ (μ 1) * ((gfX₂ K) ^ (a : ℕ) * gfY₂ K) ^ (μ 1 + 1) := by
        rw [hIcc_sum]
        calc d * (((gfX₂ K) ^ (a : ℕ) * gfY₂ K) *
              ∑ k ∈ Finset.range (μ 1), (- ((gfX₂ K) ^ (a : ℕ) * gfY₂ K)) ^ k)
            = - ((gfX₂ K) ^ (a : ℕ) * gfY₂ K *
                ((∑ k ∈ Finset.range (μ 1), (- ((gfX₂ K) ^ (a : ℕ) * gfY₂ K)) ^ k) *
                  ((- ((gfX₂ K) ^ (a : ℕ) * gfY₂ K)) - 1))) := by dsimp only [d]; ring
          _ = - ((gfX₂ K) ^ (a : ℕ) * gfY₂ K *
                ((- ((gfX₂ K) ^ (a : ℕ) * gfY₂ K)) ^ (μ 1) - 1)) := by rw [hgeo]
          _ = _ := by rw [neg_pow, pow_succ]; ring
      calc ∑ j ∈ pnatRange (μ 1), c (a, j)
          = (Ring.inverse d * d) * ∑ j ∈ pnatRange (μ 1), c (a, j) := by
            rw [Ring.inverse_mul_cancel _ hunit, one_mul]
        _ = Ring.inverse d * (d * ∑ j ∈ pnatRange (μ 1), c (a, j)) := mul_assoc _ _ _
        _ = _ := by rw [hlhs, mul_sub]; dsimp only [f, d]; ring
    have hrem_zero : MvPowerSeries.coeff μ
        (Ring.inverse (1 + (gfX₂ K) ^ (a : ℕ) * gfY₂ K) *
          ((-1 : MvPowerSeries (Fin 2) K) ^ (μ 1) *
            ((gfX₂ K) ^ (a : ℕ) * gfY₂ K) ^ (μ 1 + 1))) = 0 := by
      refine coeff_mul_eq_zero_of_all_le_eq_zero _ _ μ fun ν hν ↦ ?_
      rw [show (-1 : MvPowerSeries (Fin 2) K) ^ (μ 1) *
            ((gfX₂ K) ^ (a : ℕ) * gfY₂ K) ^ (μ 1 + 1) =
          (gfY₂ K) ^ (μ 1 + 1) * ((-1 : MvPowerSeries (Fin 2) K) ^ (μ 1) *
            (gfX₂ K) ^ ((a : ℕ) * (μ 1 + 1))) by ring,
        gfY₂_def, coeff_X_pow_mul_series, ite_eq_right (not_le.mpr (Nat.lt_succ_of_le (hν 1)))]
    have hsum_s : ∑ j ∈ pnatRange (μ 1), MvPowerSeries.coeff μ (c (a, j)) =
        MvPowerSeries.coeff μ (f a) := by
      rw [← map_sum, hsum_eq, map_sub, hrem_zero, sub_zero]
    rw [← hsum_s]; exact hasSum_sum_of_ne_finset_zero hfin
  have hhas_g : ∀ j : ℕ+, HasSum (fun a : ℕ+ ↦ c (a, j)) (g j) := by
    intro j; rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro μ
    have hfin : ∀ a ∉ pnatRange (μ 0), MvPowerSeries.coeff μ (c (a, j)) = 0 :=
      fun a ha ↦ hc_coeff μ (a, j) (Or.inl ha)
    have hbij : ∑ a ∈ pnatRange (μ 0), c (a, j) =
        (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) * (gfX₂ K * gfY₂ K) ^ (j : ℕ) *
          ∑ k ∈ Finset.range (μ 0), ((gfX₂ K) ^ (j : ℕ)) ^ k := by
      rw [pnatRange, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
          ((gfX₂ K) ^ (Nat.succPNat k : ℕ) * gfY₂ K) ^ (j : ℕ) = _
      rw [Nat.succPNat_coe, Nat.succ_eq_add_one, mul_pow, ← pow_mul, add_mul, one_mul, pow_add,
        ← pow_mul, mul_comm k (j : ℕ)]
      ring
    have hgeo := geom_sum_mul ((gfX₂ K) ^ (j : ℕ)) (μ 0)
    have hunit : IsUnit (1 - (gfX₂ K) ^ (j : ℕ)) :=
      isUnit_of_constantCoeff_eq_one (by
        simp [gfX₂_def, zero_pow j.ne_zero])
    have hsum_eq : ∑ a ∈ pnatRange (μ 0), c (a, j) =
        g j - Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ)) *
          ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
            (gfX₂ K * gfY₂ K) ^ (j : ℕ) * ((gfX₂ K) ^ (j : ℕ)) ^ (μ 0)) := by
      let d := 1 - (gfX₂ K) ^ (j : ℕ)
      have hlhs : d * ∑ a ∈ pnatRange (μ 0), c (a, j) =
          (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) * (gfX₂ K * gfY₂ K) ^ (j : ℕ) *
            (1 - ((gfX₂ K) ^ (j : ℕ)) ^ (μ 0)) := by
        rw [hbij]
        calc d * ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) * (gfX₂ K * gfY₂ K) ^ (j : ℕ) *
              ∑ k ∈ Finset.range (μ 0), ((gfX₂ K) ^ (j : ℕ)) ^ k)
            = - ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) * (gfX₂ K * gfY₂ K) ^ (j : ℕ) *
                ((∑ k ∈ Finset.range (μ 0), ((gfX₂ K) ^ (j : ℕ)) ^ k) *
                  ((gfX₂ K) ^ (j : ℕ) - 1))) := by dsimp only [d]; ring
          _ = - ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) * (gfX₂ K * gfY₂ K) ^ (j : ℕ) *
                (((gfX₂ K) ^ (j : ℕ)) ^ (μ 0) - 1)) := by rw [hgeo]
          _ = _ := by ring
      calc ∑ a ∈ pnatRange (μ 0), c (a, j)
          = (Ring.inverse d * d) * ∑ a ∈ pnatRange (μ 0), c (a, j) := by
            rw [Ring.inverse_mul_cancel _ hunit, one_mul]
        _ = Ring.inverse d * (d * ∑ a ∈ pnatRange (μ 0), c (a, j)) := mul_assoc _ _ _
        _ = _ := by rw [hlhs, mul_sub]; dsimp only [g, d]; ring
    have hrem_zero : MvPowerSeries.coeff μ
        (Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ)) *
          ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
            (gfX₂ K * gfY₂ K) ^ (j : ℕ) * ((gfX₂ K) ^ (j : ℕ)) ^ (μ 0))) = 0 := by
      refine coeff_mul_eq_zero_of_all_le_eq_zero _ _ μ fun ν hν ↦ ?_
      have hjν : ν 0 < (j : ℕ) + (j : ℕ) * (μ 0) := by
        have hj1 : 1 ≤ (j : ℕ) := j.2; have h0 := hν 0; nlinarith
      rw [show (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
            (gfX₂ K * gfY₂ K) ^ (j : ℕ) * ((gfX₂ K) ^ (j : ℕ)) ^ (μ 0) =
          (gfX₂ K) ^ ((j : ℕ) + (j : ℕ) * (μ 0)) *
            ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) * (gfY₂ K) ^ (j : ℕ)) by
          rw [mul_pow, ← pow_mul, pow_add]; ring]
      exact coeff_add_single_zero ν hjν
    have hsum_s : ∑ a ∈ pnatRange (μ 0), MvPowerSeries.coeff μ (c (a, j)) =
        MvPowerSeries.coeff μ (g j) := by
      rw [← map_sum, hsum_eq, map_sub, hrem_zero, sub_zero]
    rw [← hsum_s]; exact hasSum_sum_of_ne_finset_zero hfin
  have hsum_eq_coeff : ∀ μ : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff μ (∑' a : ℕ+, f a) = MvPowerSeries.coeff μ (∑' j : ℕ+, g j) := by
    intro μ
    have hf_zero : ∀ ν : Fin 2 →₀ ℕ, ∀ a ∉ pnatRange (ν 0), MvPowerSeries.coeff ν (f a) = 0 := by
      intro ν a ha; rw [mem_pnatRange_iff, not_le] at ha
      dsimp only [f]; rw [mul_assoc]; exact coeff_add_single_zero ν ha
    have hg_zero : ∀ ν : Fin 2 →₀ ℕ, ∀ j ∉ pnatRange (ν 1), MvPowerSeries.coeff ν (g j) = 0 := by
      intro ν j hj; rw [mem_pnatRange_iff, not_le] at hj; dsimp only [g]
      rw [show (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
          (gfX₂ K * gfY₂ K) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ)) =
          (gfY₂ K) ^ (j : ℕ) * ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
            (gfX₂ K) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ))) by rw [mul_pow]; ring,
        gfY₂_def, coeff_X_pow_mul_series, ite_eq_right (not_le.mpr hj)]
    have hf_summ : Summable f :=
      MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun ν ↦
        summable_of_hasFiniteSupport ((pnatRange (ν 0)).finite_toSet.subset
          fun a ha ↦ by by_contra hnot; exact ha (hf_zero ν a hnot))
    have hg_summ : Summable g :=
      MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun ν ↦
        summable_of_hasFiniteSupport ((pnatRange (ν 1)).finite_toSet.subset
          fun j hj ↦ by by_contra hnot; exact hj (hg_zero ν j hnot))
    have hcoeff_f : MvPowerSeries.coeff μ (∑' a : ℕ+, f a) =
        ∑ a ∈ pnatRange (μ 0), MvPowerSeries.coeff μ (f a) := by
      rw [← (hf_summ.hasSum.map (MvPowerSeries.coeff μ)
        (MvPowerSeries.WithPiTopology.continuous_coeff K μ)).tsum_eq]
      exact tsum_eq_sum fun a ha ↦ hf_zero μ a ha
    have hcoeff_g : MvPowerSeries.coeff μ (∑' j : ℕ+, g j) =
        ∑ j ∈ pnatRange (μ 1), MvPowerSeries.coeff μ (g j) := by
      rw [← (hg_summ.hasSum.map (MvPowerSeries.coeff μ)
        (MvPowerSeries.WithPiTopology.continuous_coeff K μ)).tsum_eq]
      exact tsum_eq_sum fun j hj ↦ hg_zero μ j hj
    have hf_exp : ∀ a : ℕ+, MvPowerSeries.coeff μ (f a) =
        ∑ j ∈ pnatRange (μ 1), MvPowerSeries.coeff μ (c (a, j)) := fun a ↦ by
      rw [← ((hhas_f a).map (MvPowerSeries.coeff μ)
        (MvPowerSeries.WithPiTopology.continuous_coeff K μ)).tsum_eq]
      exact tsum_eq_sum fun j hj ↦ hc_coeff μ (a, j) (Or.inr hj)
    have hg_exp : ∀ j : ℕ+, MvPowerSeries.coeff μ (g j) =
        ∑ a ∈ pnatRange (μ 0), MvPowerSeries.coeff μ (c (a, j)) := fun j ↦ by
      rw [← ((hhas_g j).map (MvPowerSeries.coeff μ)
        (MvPowerSeries.WithPiTopology.continuous_coeff K μ)).tsum_eq]
      exact tsum_eq_sum fun a ha ↦ hc_coeff μ (a, j) (Or.inl ha)
    rw [hcoeff_f, hcoeff_g]; simp_rw [hf_exp, hg_exp]; exact Finset.sum_comm
  exact MvPowerSeries.ext hsum_eq_coeff

/-- Carlitz's generating-function formula for `carlitzSeries K` in
`MvPowerSeries.WithPiTopology`:
`carlitzSeries K = (1 + ∑' j : ℕ+, (-gfX₂ K * gfY₂ K)^j / (1 - (gfX₂ K)^j))⁻¹`. -/
theorem carlitzSeries_eq_carlitz_sum (K : Type*) [CommRing K] [TopologicalSpace K] [T2Space K] :
    carlitzSeries K =
      Ring.inverse (1 + ∑' j : ℕ+,
        (- (gfX₂ K * gfY₂ K)) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ))) := by
  rw [carlitzSeries_eq_inverse_tsum K, carlitz_sum_equiv K, sub_eq_add_neg]
  congr 2
  ext μ
  let g : ℕ+ → MvPowerSeries (Fin 2) K := fun j ↦
    (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
      (gfX₂ K * gfY₂ K) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ))
  let h : ℕ+ → MvPowerSeries (Fin 2) K := fun j ↦
    (- (gfX₂ K * gfY₂ K)) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ))
  have hg_zero : ∀ ν : Fin 2 →₀ ℕ, ∀ j ∉ pnatRange (ν 1), MvPowerSeries.coeff ν (g j) = 0 := by
    intro ν j hj; rw [mem_pnatRange_iff, not_le] at hj; dsimp only [g]
    rw [show (-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
        (gfX₂ K * gfY₂ K) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ)) =
        (gfY₂ K) ^ (j : ℕ) * ((-1 : MvPowerSeries (Fin 2) K) ^ ((j : ℕ) - 1) *
          (gfX₂ K) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ))) by rw [mul_pow]; ring,
      gfY₂_def, coeff_X_pow_mul_series, ite_eq_right (not_le.mpr hj)]
  have hh_zero : ∀ ν : Fin 2 →₀ ℕ, ∀ j ∉ pnatRange (ν 1), MvPowerSeries.coeff ν (h j) = 0 := by
    intro ν j hj; rw [mem_pnatRange_iff, not_le] at hj; dsimp only [h]
    rw [show (- (gfX₂ K * gfY₂ K)) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ)) =
        (gfY₂ K) ^ (j : ℕ) * ((-1 : MvPowerSeries (Fin 2) K) ^ (j : ℕ) *
          (gfX₂ K) ^ (j : ℕ) * Ring.inverse (1 - (gfX₂ K) ^ (j : ℕ))) by
          rw [neg_pow, mul_pow]; ring,
      gfY₂_def, coeff_X_pow_mul_series, ite_eq_right (not_le.mpr hj)]
  have hg_summ : Summable g :=
    MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun ν ↦
      summable_of_hasFiniteSupport ((pnatRange (ν 1)).finite_toSet.subset
        fun j hj ↦ by by_contra hnot; exact hj (hg_zero ν j hnot))
  have hh_summ : Summable h :=
    MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun ν ↦
      summable_of_hasFiniteSupport ((pnatRange (ν 1)).finite_toSet.subset
        fun j hj ↦ by by_contra hnot; exact hj (hh_zero ν j hnot))
  have h1 : MvPowerSeries.coeff μ (- ∑' j : ℕ+, g j) =
      - ∑ j ∈ pnatRange (μ 1), MvPowerSeries.coeff μ (g j) := by
    rw [map_neg, ← (hg_summ.hasSum.map (MvPowerSeries.coeff μ)
      (MvPowerSeries.WithPiTopology.continuous_coeff K μ)).tsum_eq]
    congr 1; exact tsum_eq_sum fun j hj ↦ hg_zero μ j hj
  have h2 : MvPowerSeries.coeff μ (∑' j : ℕ+, h j) =
      ∑ j ∈ pnatRange (μ 1), MvPowerSeries.coeff μ (h j) := by
    rw [← (hh_summ.hasSum.map (MvPowerSeries.coeff μ)
      (MvPowerSeries.WithPiTopology.continuous_coeff K μ)).tsum_eq]
    exact tsum_eq_sum fun j hj ↦ hh_zero μ j hj
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_neg]
  congr 1
  dsimp only [g, h]
  have hj1 : 1 ≤ (j : ℕ) := j.2
  rw [neg_pow, show (j : ℕ) = ((j : ℕ) - 1) + 1 by omega, pow_succ]
  simp only [Nat.add_sub_cancel]; ring

/-- Cleared-denominator rational identity for `m = 1`:
`F_1(x, y, q) * (1 - x - x y q) = 1 - x - x y (q - 1)`. -/
theorem mCongrSeries_one_mul_denom (K : Type*) [CommRing K] :
    mCongrSeries K 1 * (1 - gfX K - gfX K * gfY K * gfQ K) =
      1 - gfX K - gfX K * gfY K * (gfQ K - 1) := by
  have hc1 := mCongrSeries_eq K (le_refl 1)
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, pow_one] at hc1
  have hinner : IsUnit (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) :=
    isUnit_of_constantCoeff_eq_one (by simp)
  have houter : IsUnit (1 - gfX K * gfY K *
      Ring.inverse (1 - gfX K - gfX K * gfY K * (gfQ K - 1))) :=
    isUnit_of_constantCoeff_eq_one (by simp)
  have hmul := Ring.mul_inverse_cancel _ houter
  rw [← hc1] at hmul
  have hcalc := congrArg (· * (1 - gfX K - gfX K * gfY K * (gfQ K - 1))) hmul
  rw [one_mul, sub_mul, one_mul] at hcalc
  have hcancel : mCongrSeries K 1 * (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) -
      gfX K * gfY K * mCongrSeries K 1 = 1 - gfX K - gfX K * gfY K * (gfQ K - 1) := by
    calc mCongrSeries K 1 * (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) -
          gfX K * gfY K * mCongrSeries K 1
        = mCongrSeries K 1 * (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) -
            gfX K * gfY K * (mCongrSeries K 1 *
              (Ring.inverse (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) *
                (1 - gfX K - gfX K * gfY K * (gfQ K - 1)))) := by
            rw [Ring.inverse_mul_cancel _ hinner, mul_one]
      _ = (mCongrSeries K 1 - gfX K * gfY K *
            Ring.inverse (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) * mCongrSeries K 1) *
            (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) := by ring
      _ = 1 - gfX K - gfX K * gfY K * (gfQ K - 1) := hcalc
  calc mCongrSeries K 1 * (1 - gfX K - gfX K * gfY K * gfQ K)
      = mCongrSeries K 1 * (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) -
          gfX K * gfY K * mCongrSeries K 1 := by ring
    _ = 1 - gfX K - gfX K * gfY K * (gfQ K - 1) := hcancel

/-- Cleared-denominator alternative identity for `m = 1`:
`q * F_1(x, y, q) = q + (1 - x) * (1 - x - x y q)⁻¹ - 1`. -/
theorem mCongrSeries_one_alt (K : Type*) [CommRing K] :
    gfQ K * mCongrSeries K 1 =
      gfQ K + (1 - gfX K) * Ring.inverse (1 - gfX K - gfX K * gfY K * gfQ K) - 1 := by
  have hunit : IsUnit (1 - gfX K - gfX K * gfY K * gfQ K) :=
    isUnit_of_constantCoeff_eq_one (by simp)
  have h2 : (gfQ K * mCongrSeries K 1) * (1 - gfX K - gfX K * gfY K * gfQ K) =
      gfQ K * (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) := by
    rw [mul_assoc, mCongrSeries_one_mul_denom K]
  have h3 : (gfQ K + (1 - gfX K) * Ring.inverse (1 - gfX K - gfX K * gfY K * gfQ K) - 1) *
      (1 - gfX K - gfX K * gfY K * gfQ K) =
      gfQ K * (1 - gfX K - gfX K * gfY K * (gfQ K - 1)) := by
    calc (gfQ K + (1 - gfX K) * Ring.inverse (1 - gfX K - gfX K * gfY K * gfQ K) - 1) *
          (1 - gfX K - gfX K * gfY K * gfQ K)
        = (gfQ K - 1) * (1 - gfX K - gfX K * gfY K * gfQ K) +
          (1 - gfX K) * (Ring.inverse (1 - gfX K - gfX K * gfY K * gfQ K) *
            (1 - gfX K - gfX K * gfY K * gfQ K)) := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ hunit, mul_one]; ring
  have h4 := congrArg (· * Ring.inverse (1 - gfX K - gfX K * gfY K * gfQ K)) (h2.trans h3.symm)
  rwa [mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one,
    mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one] at h4

/-- Cleared-denominator rational generating-series identity for `paritySeries K = F_2(x, y, q)` in
`MvPowerSeries (Fin 3) K`. -/
theorem paritySeries_mul_denom (K : Type*) [CommRing K] :
    paritySeries K *
        ((1 - (gfX K) ^ 2) ^ 2 - (gfX K) ^ 3 * (gfY K) ^ 2 -
          gfX K * gfY K * (1 - (gfX K) ^ 2) * (1 + gfX K) * gfQ K +
          (gfX K) ^ 3 * (gfY K) ^ 2 * (gfQ K) ^ 2) =
      (1 - (gfX K) ^ 2 - gfX K * gfY K * (gfQ K - 1)) *
        (1 - (gfX K) ^ 2 - (gfX K) ^ 2 * gfY K * (gfQ K - 1)) := by
  have hc1 := mCongrSeries_eq K (by decide : 1 ≤ 2)
  rw [← paritySeries_def, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), pow_one] at hc1
  let d₁ : MvPowerSeries (Fin 3) K := 1 - (gfX K) ^ 2 - gfX K * gfY K * (gfQ K - 1)
  let d₂ : MvPowerSeries (Fin 3) K := 1 - (gfX K) ^ 2 - (gfX K) ^ 2 * gfY K * (gfQ K - 1)
  have hu₁ : IsUnit d₁ := isUnit_of_constantCoeff_eq_one (by simp [d₁])
  have hu₂ : IsUnit d₂ := isUnit_of_constantCoeff_eq_one (by simp [d₂])
  have houter : IsUnit (1 - (gfX K * gfY K * Ring.inverse d₁ +
      (gfX K) ^ 2 * gfY K * Ring.inverse d₂)) :=
    isUnit_of_constantCoeff_eq_one (by simp)
  have hmul := Ring.mul_inverse_cancel _ houter
  rw [← hc1] at hmul
  have hcalc := congrArg (· * (d₁ * d₂)) hmul
  rw [one_mul, mul_assoc, mul_comm (paritySeries K) (d₁ * d₂), ← mul_assoc] at hcalc
  have hden : (1 - (gfX K * gfY K * Ring.inverse d₁ +
      (gfX K) ^ 2 * gfY K * Ring.inverse d₂)) * (d₁ * d₂) =
      d₁ * d₂ - gfX K * gfY K * d₂ - (gfX K) ^ 2 * gfY K * d₁ := by
    calc (1 - (gfX K * gfY K * Ring.inverse d₁ + (gfX K) ^ 2 * gfY K * Ring.inverse d₂)) * (d₁ * d₂)
        = d₁ * d₂ - gfX K * gfY K * (Ring.inverse d₁ * d₁) * d₂ -
          (gfX K) ^ 2 * gfY K * d₁ * (Ring.inverse d₂ * d₂) := by ring
      _ = d₁ * d₂ - gfX K * gfY K * d₂ - (gfX K) ^ 2 * gfY K * d₁ := by
        rw [Ring.inverse_mul_cancel _ hu₁, Ring.inverse_mul_cancel _ hu₂, mul_one, mul_one]
  rw [hden] at hcalc
  rw [show d₁ * d₂ - gfX K * gfY K * d₂ - (gfX K) ^ 2 * gfY K * d₁ =
      (1 - (gfX K) ^ 2) ^ 2 - (gfX K) ^ 3 * (gfY K) ^ 2 -
        gfX K * gfY K * (1 - (gfX K) ^ 2) * (1 + gfX K) * gfQ K +
        (gfX K) ^ 3 * (gfY K) ^ 2 * (gfQ K) ^ 2 by dsimp only [d₁, d₂]; ring] at hcalc
  rw [mul_comm] at hcalc
  exact hcalc

/-- Evaluation of `paritySeries` at `q = 0`:
`evalQZero K (paritySeries K) * ((1 - x^2)^2 - x^3 y^2) = (1 - x^2 + x^2 y)(1 - x^2 + x y)`. -/
theorem evalQZero_paritySeries_mul_denom (K : Type*) [CommRing K] :
    evalQZero K (paritySeries K) * ((1 - (gfX₂ K) ^ 2) ^ 2 - (gfX₂ K) ^ 3 * (gfY₂ K) ^ 2) =
      (1 - (gfX₂ K) ^ 2 + (gfX₂ K) ^ 2 * gfY₂ K) * (1 - (gfX₂ K) ^ 2 + gfX₂ K * gfY₂ K) := by
  have h := congrArg (evalQZero K) (paritySeries_mul_denom K)
  simp only [map_mul, map_sub, map_add, map_pow, map_one, evalQZero_gfX, evalQZero_gfY,
    evalQZero_gfQ] at h
  rw [show (1 - gfX₂ K ^ 2 - gfX₂ K * gfY₂ K * (0 - 1)) *
      (1 - gfX₂ K ^ 2 - gfX₂ K ^ 2 * gfY₂ K * (0 - 1)) =
      (1 - gfX₂ K ^ 2 + gfX₂ K ^ 2 * gfY₂ K) * (1 - gfX₂ K ^ 2 + gfX₂ K * gfY₂ K) by ring,
    show (1 - gfX₂ K ^ 2) ^ 2 - gfX₂ K ^ 3 * gfY₂ K ^ 2 -
      gfX₂ K * gfY₂ K * (1 - gfX₂ K ^ 2) * (1 + gfX₂ K) * 0 +
      gfX₂ K ^ 3 * gfY₂ K ^ 2 * 0 ^ 2 =
      (1 - gfX₂ K ^ 2) ^ 2 - gfX₂ K ^ 3 * gfY₂ K ^ 2 by ring] at h
  exact h

private noncomputable def evalYOne {K : Type*} [CommRing K]
    (f : MvPowerSeries (Fin 2) K) : PowerSeries K :=
  PowerSeries.mk fun n ↦
    ∑ d ∈ Finset.range (n + 1), MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 d) f

private lemma evalYOne_add_sub {K : Type*} [CommRing K] (f g : MvPowerSeries (Fin 2) K) :
    evalYOne (f + g) = evalYOne f + evalYOne g ∧ evalYOne (f - g) = evalYOne f - evalYOne g :=
  ⟨by ext n; simp [evalYOne, Finset.sum_add_distrib],
   by ext n; simp [evalYOne, Finset.sum_sub_distrib]⟩

private lemma evalYOne_sum {ι K : Type*} [CommRing K] (s : Finset ι)
    (f : ι → MvPowerSeries (Fin 2) K) :
    evalYOne (∑ i ∈ s, f i) = ∑ i ∈ s, evalYOne (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext n; simp [evalYOne]
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, (evalYOne_add_sub _ _).1, ih]

private lemma evalYOne_X_pow_mul {K : Type*} [CommRing K] (k : ℕ)
    {f : MvPowerSeries (Fin 2) K}
    (hf : ∀ μ : Fin 2 →₀ ℕ, μ 0 < μ 1 → MvPowerSeries.coeff μ f = 0) :
    evalYOne ((gfX₂ K) ^ k * f) = PowerSeries.X ^ k * evalYOne f := by
  ext n; simp only [evalYOne, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  split_ifs with hk
  · have hterm : ∀ d, MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 d)
        ((gfX₂ K) ^ k * f) =
        MvPowerSeries.coeff (Finsupp.single 0 (n - k) + Finsupp.single 1 d) f := fun d ↦ by
      rw [gfX₂_def, coeff_X_pow_mul_series]
      have hle : k ≤ (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) d) 0 := by
        simpa using hk
      simp only [hle, ↓reduceIte]
      have hsub : Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) d -
          Finsupp.single (0 : Fin 2) k =
          Finsupp.single (0 : Fin 2) (n - k) + Finsupp.single (1 : Fin 2) d := by
        ext i; fin_cases i <;> simp
      rw [hsub]
    simp_rw [hterm]
    refine (Finset.sum_subset (Finset.range_mono (by omega : n - k + 1 ≤ n + 1))
      fun d _ hd ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hd
    exact hf _ (by simp; omega)
  · refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [gfX₂_def, coeff_X_pow_mul_series, ite_eq_right (by simpa using hk)]

private lemma evalYOne_X_mul_Y_mul {K : Type*} [CommRing K] (f : MvPowerSeries (Fin 2) K) :
    evalYOne (gfX₂ K * gfY₂ K * f) = PowerSeries.X * evalYOne f := by
  ext n; simp only [evalYOne, PowerSeries.coeff_mk]
  rw [← pow_one (PowerSeries.X : PowerSeries K), PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero =>
    simp [mul_assoc, gfX₂_def, coeff_X_mul_series]
  | succ k =>
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel,
      PowerSeries.coeff_mk]
    have hterm : ∀ d, MvPowerSeries.coeff (Finsupp.single 0 (k + 1) + Finsupp.single 1 d)
        (gfX₂ K * gfY₂ K * f) =
        if 1 ≤ d then MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - 1)) f
        else 0 := fun d ↦ by
      rw [mul_assoc, gfX₂_def, coeff_X_mul_series]
      have h0 : (Finsupp.single (0 : Fin 2) (k + 1) + Finsupp.single (1 : Fin 2) d) 0 = k + 1 := by
        simp
      simp only [h0, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, gfY₂_def, coeff_X_mul_series]
      have h1 : (Finsupp.single (0 : Fin 2) (k + 1) + Finsupp.single (1 : Fin 2) d -
          Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = d := by simp
      rw [h1]
      split_ifs
      · refine congrArg (fun ν : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff ν f) ?_
        ext i; fin_cases i <;> simp
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_range_succ', ite_eq_right (by decide : ¬ 1 ≤ 0), add_zero]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp

private lemma evalYOne_X_pow_mul_Y_mul {K : Type*} [CommRing K] {a : ℕ} (ha : 1 ≤ a)
    {f : MvPowerSeries (Fin 2) K}
    (hf : ∀ μ : Fin 2 →₀ ℕ, μ 0 < μ 1 → MvPowerSeries.coeff μ f = 0) :
    evalYOne ((gfX₂ K) ^ a * gfY₂ K * f) = PowerSeries.X ^ a * evalYOne f := by
  have hxy : ∀ μ : Fin 2 →₀ ℕ, μ 0 < μ 1 →
      MvPowerSeries.coeff μ (gfX₂ K * gfY₂ K * f) = 0 := by
    intro μ hμ
    rw [mul_assoc, gfX₂_def, coeff_X_mul_series]
    split_ifs with h0
    · rw [gfY₂_def, coeff_X_mul_series]
      split_ifs with h1
      · have h1' : 1 ≤ μ 1 := by simpa using h1
        refine hf _ ?_
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero]
        omega
      · rfl
    · rfl
  have hfac : (gfX₂ K) ^ a * gfY₂ K * f = (gfX₂ K) ^ (a - 1) * (gfX₂ K * gfY₂ K * f) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    ring
  rw [hfac, evalYOne_X_pow_mul (a - 1) hxy, evalYOne_X_mul_Y_mul, ← mul_assoc, ← pow_succ,
    show (a - 1) + 1 = a by omega]

/-- Explicit inverse-sum formula for `noMCongrPowerSeries K m`:
`F_m(x, 1, 0) = (1 - ∑_{a=1}^m x^a / (1 + x^a - x^m))⁻¹` for `1 ≤ m`. -/
theorem noMCongrPowerSeries_eq (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    noMCongrPowerSeries K m =
      Ring.inverse (1 - ∑ a ∈ Finset.Icc 1 m,
        PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)) := by
  have hunit_inner : ∀ a ∈ Finset.Icc 1 m,
      IsUnit (1 + (PowerSeries.X : PowerSeries K) ^ a - PowerSeries.X ^ m) :=
    fun a ha ↦ PowerSeries.isUnit_iff_constantCoeff.mpr (by
      have ha1 := (Finset.mem_Icc.mp ha).1
      rw [map_sub, map_add, map_one, map_pow, map_pow,
        PowerSeries.constantCoeff_X (R := K),
        zero_pow (by omega : a ≠ 0), zero_pow (by omega : m ≠ 0), add_zero, sub_zero]
      exact isUnit_one)
  have hunit_den : IsUnit (1 - ∑ a ∈ Finset.Icc 1 m,
      (PowerSeries.X : PowerSeries K) ^ a *
        Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_sum,
      Finset.sum_eq_zero (fun a ha ↦ by
        have ha1 := (Finset.mem_Icc.mp ha).1
        rw [map_mul, map_pow, PowerSeries.constantCoeff_X (R := K),
          zero_pow (by omega : a ≠ 0), zero_mul]),
      sub_zero]
    exact isUnit_one
  rw [← one_mul (Ring.inverse _)]
  refine (Ring.eq_mul_inverse_iff_mul_eq (noMCongrPowerSeries K m) 1 _ hunit_den).mpr ?_
  change noMCongrPowerSeries K m * (1 - ∑ a ∈ Finset.Icc 1 m,
      PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)) = 1
  rw [mul_sub, mul_one]
  let G : ℕ → MvPowerSeries (Fin 2) K := fun a ↦ evalQZero K (congrGroupSeries K m a 0)
  let F : MvPowerSeries (Fin 2) K := evalQZero K (mCongrSeries K m)
  have hF_eval : evalYOne F = noMCongrPowerSeries K m := by
    ext n; simp only [evalYOne, PowerSeries.coeff_mk, F, coeff_evalQZero_mCongrSeries,
      coeff_noMCongrPowerSeries, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      add_zero, zero_add, ← Nat.cast_sum, sum_countMCongr_eq_noMCongrCount]
  have hG_bd : ∀ a, ∀ μ : Fin 2 →₀ ℕ, μ 0 < μ 1 → MvPowerSeries.coeff μ (G a) = 0 := by
    intro a μ hμ; simp only [G, coeff_evalQZero, coeff_congrGroupSeries]
    have h00 : (Finsupp.single (0 : Fin 3) (μ 0) + Finsupp.single (1 : Fin 3) (μ 1) :
        Fin 3 →₀ ℕ) 0 = μ 0 := by simp
    have h01 : (Finsupp.single (0 : Fin 3) (μ 0) + Finsupp.single (1 : Fin 3) (μ 1) :
        Fin 3 →₀ ℕ) 1 = μ 1 := by simp
    have h02 : (Finsupp.single (0 : Fin 3) (μ 0) + Finsupp.single (1 : Fin 3) (μ 1) :
        Fin 3 →₀ ℕ) 2 = 0 := by simp
    rw [h00, h01, h02]
    have hzero : #{c : Composition (μ 0) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
        fp ≡ a [MOD m] ∧ c.length = μ 1 ∧ congrSuccessions m 0 c = 0} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ ⟨_, _, _, _, hlen, _⟩
      have hle := c.length_le
      omega
    simp [hzero]
  have hF_bd : ∀ μ : Fin 2 →₀ ℕ, μ 0 < μ 1 → MvPowerSeries.coeff μ F = 0 := fun μ hμ ↦ by
    simp only [F, coeff_evalQZero_mCongrSeries, countMCongr_def]
    simp [countCongr_eq_zero_of_length_gt hμ]
  have hG_rec : ∀ a ∈ Finset.Icc 1 m,
      (1 + (gfX₂ K) ^ a * gfY₂ K - (gfX₂ K) ^ m) * G a = (gfX₂ K) ^ a * gfY₂ K * F := by
    intro a ha; have ha1 := (Finset.mem_Icc.mp ha).1; have ham := (Finset.mem_Icc.mp ha).2
    have hrec := congrArg (evalQZero K) (congrGroupSeries_one_sub_mul K 0 hm ha1 ham)
    rw [add_zero, residueRep_eq_self ha1 ham] at hrec
    simp only [map_mul, map_sub, map_add, map_pow, map_one, evalQZero_gfX, evalQZero_gfY,
      evalQZero_gfQ] at hrec
    change (1 - (gfX₂ K) ^ m) * G a =
        (gfX₂ K) ^ a * gfY₂ K * evalQZero K (congrSeries K m 0) +
          (gfX₂ K) ^ a * gfY₂ K * (0 - 1) * G a at hrec
    have hF0 : evalQZero K (congrSeries K m 0) = F := rfl
    rw [hF0] at hrec
    calc (1 + (gfX₂ K) ^ a * gfY₂ K - (gfX₂ K) ^ m) * G a
        = (1 - (gfX₂ K) ^ m) * G a + (gfX₂ K) ^ a * gfY₂ K * G a := by ring
      _ = (gfX₂ K) ^ a * gfY₂ K * F := by rw [hrec]; ring
  have hG_Y : ∀ a ∈ Finset.Icc 1 m,
      evalYOne (G a) = noMCongrPowerSeries K m *
        (PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)) := by
    intro a ha; have ha1 := (Finset.mem_Icc.mp ha).1
    have h := congrArg evalYOne (hG_rec a ha)
    rw [sub_mul, add_mul, one_mul, (evalYOne_add_sub _ _).2, (evalYOne_add_sub _ _).1,
      evalYOne_X_pow_mul m (hG_bd a), evalYOne_X_pow_mul_Y_mul ha1 (hG_bd a),
      evalYOne_X_pow_mul_Y_mul ha1 hF_bd, hF_eval] at h
    have h' : (1 + PowerSeries.X ^ a - PowerSeries.X ^ m) * evalYOne (G a) =
        PowerSeries.X ^ a * noMCongrPowerSeries K m := by
      calc (1 + PowerSeries.X ^ a - PowerSeries.X ^ m) * evalYOne (G a)
          = evalYOne (G a) + PowerSeries.X ^ a * evalYOne (G a) -
              PowerSeries.X ^ m * evalYOne (G a) := by
            ring
        _ = _ := h
    have hinv := (Ring.inverse_mul_eq_iff_eq_mul (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)
      (PowerSeries.X ^ a * noMCongrPowerSeries K m) (evalYOne (G a)) (hunit_inner a ha)).mpr h'.symm
    calc evalYOne (G a)
        = Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m) *
            (PowerSeries.X ^ a * noMCongrPowerSeries K m) := hinv.symm
      _ = noMCongrPowerSeries K m *
            (PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)) := by
          ring
  have hF_sum : F = 1 + ∑ a ∈ Finset.Icc 1 m, G a := by
    have h := congrArg (evalQZero K) (congrSeries_eq_one_add_sum_group K 0 hm)
    simpa [F, G, mCongrSeries_def] using h
  have hY_sum := congrArg evalYOne hF_sum
  have heval1 : evalYOne (1 : MvPowerSeries (Fin 2) K) = 1 := by
    classical
    ext n
    simp only [evalYOne, PowerSeries.coeff_mk, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [ite_eq_right hn]
      exact Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right (fun heq ↦ hn (by simpa using congrArg (fun ν : Fin 2 →₀ ℕ ↦ ν 0) heq))
  rw [hF_eval, (evalYOne_add_sub _ _).1, heval1, evalYOne_sum, Finset.sum_congr rfl hG_Y,
    ← Finset.mul_sum] at hY_sum
  calc noMCongrPowerSeries K m - noMCongrPowerSeries K m * ∑ a ∈ Finset.Icc 1 m,
        PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)
      = 1 + noMCongrPowerSeries K m * ∑ a ∈ Finset.Icc 1 m,
          PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m) -
        noMCongrPowerSeries K m * ∑ a ∈ Finset.Icc 1 m,
          PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m) := by
        conv_lhs => arg 1; rw [hY_sum]
    _ = 1 := add_sub_cancel_right _ _

/-- Cleared-denominator rational identity for `noMCongrPowerSeries K m` (`1 ≤ m`):
`noMCongrPowerSeries K m * Q_m = P_m`. -/
theorem noMCongrPowerSeries_mul_denom (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    let P : PowerSeries K := ∏ a ∈ Finset.Icc 1 m, (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)
    let Q : PowerSeries K := P - ∑ a ∈ Finset.Icc 1 m,
      PowerSeries.X ^ a * ∏ b ∈ (Finset.Icc 1 m).erase a,
        (1 + PowerSeries.X ^ b - PowerSeries.X ^ m)
    noMCongrPowerSeries K m * Q = P := by
  intro P Q
  have hmain := noMCongrPowerSeries_eq K hm
  have hunit_inner : ∀ a ∈ Finset.Icc 1 m,
      IsUnit (1 + (PowerSeries.X : PowerSeries K) ^ a - PowerSeries.X ^ m) :=
    fun a ha ↦ PowerSeries.isUnit_iff_constantCoeff.mpr (by
      have ha1 := (Finset.mem_Icc.mp ha).1
      rw [map_sub, map_add, map_one, map_pow, map_pow,
        PowerSeries.constantCoeff_X (R := K),
        zero_pow (by omega : a ≠ 0), zero_pow (by omega : m ≠ 0), add_zero, sub_zero]
      exact isUnit_one)
  have hunit_den : IsUnit (1 - ∑ a ∈ Finset.Icc 1 m,
      (PowerSeries.X : PowerSeries K) ^ a *
        Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_sum,
      Finset.sum_eq_zero (fun a ha ↦ by
        have ha1 := (Finset.mem_Icc.mp ha).1
        rw [map_mul, map_pow, PowerSeries.constantCoeff_X (R := K),
          zero_pow (by omega : a ≠ 0), zero_mul]),
      sub_zero]
    exact isUnit_one
  have hmul : noMCongrPowerSeries K m * (1 - ∑ a ∈ Finset.Icc 1 m,
      PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)) = 1 := by
    rw [hmain]; exact Ring.inverse_mul_cancel _ hunit_den
  have hQ_eq : (1 - ∑ a ∈ Finset.Icc 1 m,
      PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m)) * P = Q := by
    rw [sub_mul, one_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hP_fac : P = (1 + (PowerSeries.X : PowerSeries K) ^ a - PowerSeries.X ^ m) *
        ∏ b ∈ (Finset.Icc 1 m).erase a, (1 + PowerSeries.X ^ b - PowerSeries.X ^ m) :=
      (Finset.mul_prod_erase (Finset.Icc 1 m)
        (fun b ↦ 1 + (PowerSeries.X : PowerSeries K) ^ b - PowerSeries.X ^ m) ha).symm
    conv_lhs => rw [hP_fac]
    rw [← mul_assoc, mul_assoc (PowerSeries.X ^ a), Ring.inverse_mul_cancel _ (hunit_inner a ha),
      mul_one]
  calc noMCongrPowerSeries K m * Q
      = (noMCongrPowerSeries K m * (1 - ∑ a ∈ Finset.Icc 1 m,
          PowerSeries.X ^ a * Ring.inverse (1 + PowerSeries.X ^ a - PowerSeries.X ^ m))) * P := by
        rw [← hQ_eq]; ring
    _ = P := by rw [hmul, one_mul]

/-- Rational generating-function identity for `parityAltPowerSeries K = F_2(x, 1, 0)`:
`parityAltPowerSeries K * ((1 - X^2)^2 - X^3) = 1 + X - X^2`. -/
theorem parityAltPowerSeries_mul_denom (K : Type*) [CommRing K] :
    parityAltPowerSeries K * ((1 - PowerSeries.X ^ 2) ^ 2 - PowerSeries.X ^ 3) =
      1 + PowerSeries.X - PowerSeries.X ^ 2 := by
  have h := noMCongrPowerSeries_mul_denom K (by decide : 1 ≤ 2)
  dsimp only at h
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide),
    Finset.sum_pair (by decide), show ({1, 2} : Finset ℕ).erase 1 = {2} by decide,
    show ({1, 2} : Finset ℕ).erase 2 = {1} by decide, Finset.prod_singleton,
    Finset.prod_singleton, pow_one] at h
  have hP : (1 + (PowerSeries.X : PowerSeries K) - PowerSeries.X ^ 2) *
      (1 + PowerSeries.X ^ 2 - PowerSeries.X ^ 2) = 1 + PowerSeries.X - PowerSeries.X ^ 2 := by ring
  have hQ : 1 + (PowerSeries.X : PowerSeries K) - PowerSeries.X ^ 2 -
      (PowerSeries.X * (1 + PowerSeries.X ^ 2 - PowerSeries.X ^ 2) +
        PowerSeries.X ^ 2 * (1 + PowerSeries.X - PowerSeries.X ^ 2)) =
      (1 - PowerSeries.X ^ 2) ^ 2 - PowerSeries.X ^ 3 := by ring
  rwa [hP, hQ, ← parityAltPowerSeries_def] at h

end RemarksAndRational

end Papers.arxiv_1307_7390
