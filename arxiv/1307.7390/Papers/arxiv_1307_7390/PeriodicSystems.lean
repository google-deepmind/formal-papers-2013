module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, and
   Mark C. Wilson, "Congruence successions in compositions", arXiv:1307.7390 (v1),
   https://arxiv.org/abs/1307.7390. Original paper copyright (c) 2013 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1307_7390.Successions
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Periodic Generating-Series Systems for Congruence Successions (`arXiv:1307.7390v1`)

Formal multivariate generating series, GCD residue coset bijections, periodic linear recurrence
systems, and the general rational generating-function formulas for `(m, r)`-congruence successions
and `m`-congruence successions on `MvPowerSeries (Fin 3) K`.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-1307.7390»`:

- **Formal generating series and indeterminates**: `gfX`, `gfY`, `gfQ`, `congrFirstSeries`,
  `congrGroupSeries`, `congrSeries`, `mCongrSeries`, and `paritySeries`.
- **Residue cosets and periodic linear systems**: `residueRep`, `complete_residue_gcd_cosets`,
  `sum_gcd_cosets_eq_sum_Icc`, `lemma01_periodic_system_mul`, `lemma01_periodic_system`, and
  `lemma01_periodic_system_nonvacuous`.
- **Section 2 recurrences and main rational formulas**: `congrFirstSeries_add_mod`,
  `coeff_congrGroupSeries_eq_sum`, `congrGroupSeries_eq_tsum`, `congrGroupSeries_modEq`,
  `congrGroupSeries_residueRep`, `congrGroupSeries_add_mod`, `congrSeries_eq_one_add_sum_group`,
  `congrSeries_eq_one_add_tsum`, `congrFirstSeries_eq`, `congrGroupSeries_one_sub_mul_eq_first`,
  `congrGroupSeries_one_sub_mul`, `congrGroupSeries_rec_lo`, `congrGroupSeries_rec_hi`,
  `congrSeries_eq`, and `mCongrSeries_eq`.

## Source correspondence

Formalizes Section 2 (Lemma 1, Theorem 2, Corollary 3, lines 83–145) of
`arXiv:1307.7390v1` (`main.tex`):
- Lines 85–100 (Eq. (1)): `congrFirstSeries`, `congrGroupSeries`, `congrSeries`,
  `congrFirstSeries_add_mod`, `congrFirstSeries_eq`, `congrGroupSeries_one_sub_mul`,
  `congrGroupSeries_rec_lo`, `congrGroupSeries_rec_hi`.
- Lemma 1 (lines 103–118): `lemma01_periodic_system_mul`, `lemma01_periodic_system`.
- Line 125 & Theorem 2 (Eqs. (2)–(3), lines 123–132): `complete_residue_gcd_cosets`,
  `congrSeries_eq`.
- Corollary 3 (Eq. (4), lines 140–145): `mCongrSeries_eq`.
-/

public section

open scoped Finset MvPowerSeries.WithPiTopology

namespace Papers.arxiv_1307_7390

open Composition

/-! ### Formal generating series and indeterminates -/

section VariablesAndSeries

variable (K : Type*) [Semiring K]

/-- First indeterminate `x` in `MvPowerSeries (Fin 3) K` (marking composition size `n`). -/
@[expose] noncomputable def gfX : MvPowerSeries (Fin 3) K := MvPowerSeries.X 0

/-- Second indeterminate `y` in `MvPowerSeries (Fin 3) K` (marking number of parts `d`). -/
@[expose] noncomputable def gfY : MvPowerSeries (Fin 3) K := MvPowerSeries.X 1

/-- Third indeterminate `q` in `MvPowerSeries (Fin 3) K` (marking congruence successions `a`). -/
@[expose] noncomputable def gfQ : MvPowerSeries (Fin 3) K := MvPowerSeries.X 2

/-- Unfolding lemma for `gfX`. -/
theorem gfX_def : gfX K = MvPowerSeries.X 0 := rfl

/-- Unfolding lemma for `gfY`. -/
theorem gfY_def : gfY K = MvPowerSeries.X 1 := rfl

/-- Unfolding lemma for `gfQ`. -/
theorem gfQ_def : gfQ K = MvPowerSeries.X 2 := rfl

@[simp] theorem constantCoeff_gfX : MvPowerSeries.constantCoeff (gfX K) = 0 :=
  MvPowerSeries.constantCoeff_X 0
@[simp] theorem constantCoeff_gfY : MvPowerSeries.constantCoeff (gfY K) = 0 :=
  MvPowerSeries.constantCoeff_X 1
@[simp] theorem constantCoeff_gfQ : MvPowerSeries.constantCoeff (gfQ K) = 0 :=
  MvPowerSeries.constantCoeff_X 2

/-- Formal generating series `R_{m,r;a}(x, y, q)` counting compositions of `n` with `d` parts,
first part `a`, and `c` `(m, r)`-congruence successions. -/
@[expose] def congrFirstSeries (m r a : ℕ) : MvPowerSeries (Fin 3) K :=
  fun μ ↦ (countCongrFirst m r a (μ 0) (μ 1) (μ 2) : K)

/-- Unfolding lemma for `congrFirstSeries`. -/
theorem congrFirstSeries_def (m r a : ℕ) :
    congrFirstSeries K m r a = fun μ ↦ (countCongrFirst m r a (μ 0) (μ 1) (μ 2) : K) := rfl

@[simp] theorem coeff_congrFirstSeries (m r a : ℕ) (μ : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff μ (congrFirstSeries K m r a) =
      (countCongrFirst m r a (μ 0) (μ 1) (μ 2) : K) := rfl

@[simp] theorem constantCoeff_congrFirstSeries (m r a : ℕ) :
    MvPowerSeries.constantCoeff (congrFirstSeries K m r a) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_congrFirstSeries]
  simp [countCongrFirst_eq_zero_of_size_zero]

/-- Formal generating series `G_j(x, y, q)` summing `R_{m,r;a}(x, y, q)` over all first parts
`a ≥ 1` satisfying `a ≡ j [MOD m]`. -/
@[expose] def congrGroupSeries (m j r : ℕ) : MvPowerSeries (Fin 3) K :=
  fun μ ↦ (#{c : Composition (μ 0) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
    fp ≡ j [MOD m] ∧ c.length = μ 1 ∧ congrSuccessions m r c = μ 2} : K)

/-- Unfolding lemma for `congrGroupSeries`. -/
theorem congrGroupSeries_def (m j r : ℕ) :
    congrGroupSeries K m j r =
      fun μ ↦ (#{c : Composition (μ 0) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
        fp ≡ j [MOD m] ∧ c.length = μ 1 ∧ congrSuccessions m r c = μ 2} : K) := rfl

@[simp] theorem coeff_congrGroupSeries (m j r : ℕ) (μ : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff μ (congrGroupSeries K m j r) =
      (#{c : Composition (μ 0) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
        fp ≡ j [MOD m] ∧ c.length = μ 1 ∧ congrSuccessions m r c = μ 2} : K) := rfl

@[simp] theorem constantCoeff_congrGroupSeries (m j r : ℕ) :
    MvPowerSeries.constantCoeff (congrGroupSeries K m j r) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_congrGroupSeries]
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  have hempty : ({c : Composition 0 | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
      fp ≡ j [MOD m] ∧ c.length = 0 ∧ congrSuccessions m r c = 0} :
      Finset (Composition 0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro c _ ⟨fp, hhead, _⟩
    have hnil := (blocks_eq_nil c).mpr rfl
    rw [hnil] at hhead; simp at hhead
  rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Formal generating series `R_{m,r}(x, y, q)` counting compositions by size `n`, parts `d`,
and `(m, r)`-congruence successions `a`. -/
@[expose] def congrSeries (m r : ℕ) : MvPowerSeries (Fin 3) K :=
  fun μ ↦ (countCongr m r (μ 0) (μ 1) (μ 2) : K)

/-- Unfolding lemma for `congrSeries`. -/
theorem congrSeries_def (m r : ℕ) :
    congrSeries K m r = fun μ ↦ (countCongr m r (μ 0) (μ 1) (μ 2) : K) := rfl

@[simp] theorem coeff_congrSeries (m r : ℕ) (μ : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff μ (congrSeries K m r) = (countCongr m r (μ 0) (μ 1) (μ 2) : K) := rfl

@[simp] theorem constantCoeff_congrSeries (m r : ℕ) :
    MvPowerSeries.constantCoeff (congrSeries K m r) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_congrSeries]
  simp [countCongr_zero_left]

/-- Formal generating series `F_m(x, y, q)` for `m`-congruence successions (`r = 0`). -/
@[expose] def mCongrSeries (m : ℕ) : MvPowerSeries (Fin 3) K := congrSeries K m 0

/-- Unfolding lemma for `mCongrSeries`. -/
theorem mCongrSeries_def (m : ℕ) : mCongrSeries K m = congrSeries K m 0 := rfl

@[simp] theorem coeff_mCongrSeries (m : ℕ) (μ : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff μ (mCongrSeries K m) = (countMCongr m (μ 0) (μ 1) (μ 2) : K) := rfl

@[simp] theorem constantCoeff_mCongrSeries (m : ℕ) :
    MvPowerSeries.constantCoeff (mCongrSeries K m) = 1 := constantCoeff_congrSeries K m 0

/-- Formal generating series `F(x, y, q) = F_2(x, y, q)` for parity successions. -/
@[expose] def paritySeries : MvPowerSeries (Fin 3) K := mCongrSeries K 2

/-- Unfolding lemma for `paritySeries`. -/
theorem paritySeries_def : paritySeries K = mCongrSeries K 2 := rfl

@[simp] theorem coeff_paritySeries (μ : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff μ (paritySeries K) = (countParity (μ 0) (μ 1) (μ 2) : K) := rfl

@[simp] theorem constantCoeff_paritySeries :
    MvPowerSeries.constantCoeff (paritySeries K) = 1 := constantCoeff_mCongrSeries K 2

end VariablesAndSeries

/-! ### Residue representatives and GCD coset bijection -/

/-- Canonical residue representative `(t - 1) % m + 1` in `{1, ..., m}` for positive integers
`t` modulo `m`. -/
@[expose] def residueRep (m t : ℕ) : ℕ := (t - 1) % m + 1

/-- Unfolding lemma for `residueRep`. -/
theorem residueRep_def (m t : ℕ) : residueRep m t = (t - 1) % m + 1 := rfl

/-- `residueRep m t` is always at least `1`. -/
theorem one_le_residueRep (m t : ℕ) : 1 ≤ residueRep m t := by
  rw [residueRep_def]; omega

/-- For `1 ≤ m`, `residueRep m t ≤ m`. -/
theorem residueRep_le {m : ℕ} (hm : 1 ≤ m) (t : ℕ) : residueRep m t ≤ m := by
  rw [residueRep_def]; have := Nat.mod_lt (t - 1) hm; omega

/-- For `1 ≤ m`, `residueRep m t ∈ Finset.Icc 1 m`. -/
theorem residueRep_mem_Icc {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    residueRep m t ∈ Finset.Icc 1 m :=
  Finset.mem_Icc.mpr ⟨one_le_residueRep m t, residueRep_le hm t⟩

/-- For `1 ≤ t`, `residueRep m t ≡ t [MOD m]`. -/
theorem residueRep_modEq {m t : ℕ} (ht : 1 ≤ t) : residueRep m t ≡ t [MOD m] := by
  rw [residueRep_def, Nat.ModEq]
  rcases Nat.eq_zero_or_pos m with rfl | _
  · simp [Nat.sub_add_cancel ht]
  · conv_rhs => rw [← Nat.sub_add_cancel ht]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- For `1 ≤ t ≤ m`, `residueRep m t = t`. -/
theorem residueRep_eq_self {m t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) :
    residueRep m t = t := by
  rw [residueRep_def, Nat.mod_eq_of_lt (by omega)]; omega

/-- Shifting `t ≥ 1` by `k * m` preserves `residueRep m`. -/
theorem residueRep_add_mul_left (m k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    residueRep m (t + k * m) = residueRep m t := by
  rw [residueRep_def, residueRep_def, show t + k * m - 1 = (t - 1) + k * m by omega,
    Nat.add_mul_mod_self_right]

private lemma eq_of_modEq_of_mem_Icc {m a b : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (hb1 : 1 ≤ b) (hbm : b ≤ m) (hmod : a ≡ b [MOD m]) : a = b := by
  have h0 : (a - 1) + 1 ≡ (b - 1) + 1 [MOD m] := by
    rw [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1]; exact hmod
  have hmod' : a - 1 ≡ b - 1 [MOD m] := Nat.ModEq.add_right_cancel' 1 h0
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'; omega

/-- For `1 ≤ m` and `r : ℕ`, with `s = gcd m r` and `p = m / s`, the map
`(j, l) ↦ residueRep m (j + l * r)` restricts to a bijection from `Icc 1 s ×ˢ range p` onto
`Icc 1 m`. -/
theorem complete_residue_gcd_cosets {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    Set.BijOn (fun p : ℕ × ℕ ↦ residueRep m (p.1 + p.2 * r))
      (↑(Finset.Icc 1 (Nat.gcd m r) ×ˢ Finset.range (m / Nat.gcd m r)))
      (↑(Finset.Icc 1 m)) := by
  set s := Nat.gcd m r
  set p := m / s
  have hs_pos : 0 < s := Nat.gcd_pos_of_pos_left r hm
  have hsm : s ∣ m := Nat.gcd_dvd_left m r
  have hsr : s ∣ r := Nat.gcd_dvd_right m r
  have hsp : s * p = m := Nat.mul_div_cancel' hsm
  have hinj : Set.InjOn (fun q : ℕ × ℕ ↦ residueRep m (q.1 + q.2 * r))
      (↑(Finset.Icc 1 s ×ˢ Finset.range p)) := by
    intro ⟨j₁, l₁⟩ h1 ⟨j₂, l₂⟩ h2 heq
    dsimp only at heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
      Finset.mem_range] at h1 h2
    have hmod : j₁ + l₁ * r ≡ j₂ + l₂ * r [MOD m] := by
      have h1m := (@residueRep_modEq m (j₁ + l₁ * r) (by omega)).symm
      rw [heq] at h1m
      exact h1m.trans (residueRep_modEq (by omega : 1 ≤ j₂ + l₂ * r))
    have hmod_s : j₁ + l₁ * r ≡ j₂ + l₂ * r [MOD s] := hmod.of_dvd hsm
    have hj_mod : j₁ ≡ j₂ [MOD s] := by
      have hmul1 : l₁ * r ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hsr l₁)
      have hmul2 : l₂ * r ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hsr l₂)
      simpa using (hmod_s.symm.trans (hmul1.add_left j₁)).symm.trans (hmul2.add_left j₂)
    have hj_eq : j₁ = j₂ := eq_of_modEq_of_mem_Icc h1.1.1 h1.1.2 h2.1.1 h2.1.2 hj_mod
    subst hj_eq
    have hmul_m : l₁ * r ≡ l₂ * r [MOD m] := Nat.ModEq.add_left_cancel' j₁ hmod
    obtain ⟨r', hr'⟩ := hsr
    have hcop : Nat.Coprime p r' := by
      have hgcd : Nat.gcd m r = s := rfl
      rw [← hsp, hr', Nat.gcd_mul_left] at hgcd
      exact Nat.mul_left_cancel hs_pos (by simpa using hgcd)
    have hl_mod : l₁ * r' ≡ l₂ * r' [MOD p] := by
      rw [Nat.ModEq] at hmul_m ⊢
      rw [hr', show l₁ * (s * r') = s * (l₁ * r') by ring,
        show l₂ * (s * r') = s * (l₂ * r') by ring, ← hsp,
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul_m
      exact Nat.mul_left_cancel hs_pos hmul_m
    have hl_mod' : l₁ ≡ l₂ [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop hl_mod
    refine Prod.ext rfl ?_
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2] at hl_mod'; exact hl_mod'
  refine ⟨fun ⟨j, l⟩ _ ↦ Finset.mem_coe.mpr (residueRep_mem_Icc hm _), hinj, fun a ha ↦ ?_⟩
  have hcard : #(Finset.Icc 1 s ×ˢ Finset.range p) = #(Finset.Icc 1 m) := by
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.card_Icc]; simp [hsp]
  have himg : (Finset.Icc 1 s ×ˢ Finset.range p).image
      (fun q : ℕ × ℕ ↦ residueRep m (q.1 + q.2 * r)) = Finset.Icc 1 m := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injOn hinj, hcard])
    intro x hx; rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩; exact residueRep_mem_Icc hm _
  rcases Finset.mem_image.mp (himg.symm ▸ ha) with ⟨q, hq, hqa⟩
  exact ⟨q, hq, hqa⟩

/-- Summing a function over `a ∈ Icc 1 m` equals the double sum over the GCD coset indices. -/
theorem sum_gcd_cosets_eq_sum_Icc {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    (r : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 (Nat.gcd m r), ∑ l ∈ Finset.range (m / Nat.gcd m r),
      f (residueRep m (j + l * r)) = ∑ a ∈ Finset.Icc 1 m, f a := by
  rw [← Finset.sum_product']
  have hbij := complete_residue_gcd_cosets hm r
  refine Finset.sum_bij (fun p _ ↦ residueRep m (p.1 + p.2 * r))
    (fun p hp ↦ hbij.mapsTo hp) (fun p₁ h1 p₂ h2 h ↦ hbij.injOn h1 h2 h)
    (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨p, hp, hpa⟩ := hbij.surjOn ha; exact ⟨p, hp, hpa⟩

/-! ### Periodic linear recurrence system -/

section Lemma01

private lemma periodic_shift_eq {α : Type*} (f : ℕ → α) (m : ℕ)
    (hper : ∀ j, f (j + m) = f j) (j k : ℕ) : f (j + k * m) = f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]

private lemma periodic_unroll {K : Type*} [CommRing K] (r : ℕ) (x a b : ℕ → K)
    (hrec : ∀ t, 1 ≤ t → x t = a t + b t * x (t + r)) :
    ∀ n t, 1 ≤ t →
      x t = (∑ i ∈ Finset.range n, a (t + i * r) * ∏ k ∈ Finset.range i, b (t + k * r)) +
        (∏ k ∈ Finset.range n, b (t + k * r)) * x (t + n * r) := by
  intro n; induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    rw [ih t ht, Finset.sum_range_succ, Finset.prod_range_succ, hrec (t + n * r) (by omega)]
    rw [show t + n * r + r = t + (n + 1) * r by ring]; ring

/-- Cleared-denominator explicit formula for an `m`-periodic linear recurrence system with shift `r`
over any commutative ring `K`. -/
theorem lemma01_periodic_system_mul {K : Type*} [CommRing K] (m r : ℕ)
    (hm : 1 ≤ m) (hr : r ≤ m) (x a b : ℕ → K)
    (hx_rec_lo : ∀ j ∈ Finset.Icc 1 (m - r), x j = a j + b j * x (j + r))
    (hx_rec_hi : ∀ j ∈ Finset.Icc (m - r + 1) m, x j = a j + b j * x (j + r - m))
    (hx_per : ∀ j, x (j + m) = x j)
    (ha_per : ∀ j, a (j + m) = a j)
    (hb_per : ∀ j, b (j + m) = b j)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (Nat.gcd m r)) (l : ℕ) :
    (1 - ∏ k ∈ Finset.Ico l (l + m / Nat.gcd m r), b (j + k * r)) * x (j + l * r) =
      ∑ i ∈ Finset.Ico l (l + m / Nat.gcd m r),
        a (j + i * r) * ∏ k ∈ Finset.Ico l i, b (j + k * r) := by
  set s := Nat.gcd m r
  set p := m / s
  have hsm : s ∣ m := Nat.gcd_dvd_left m r
  have hsr : s ∣ r := Nat.gcd_dvd_right m r
  have hsp : s * p = m := Nat.mul_div_cancel' hsm
  have hrec_all : ∀ t, 1 ≤ t → x t = a t + b t * x (t + r) := by
    intro t ht
    let t₀ := residueRep m t
    have ht₀_ge : 1 ≤ t₀ := one_le_residueRep m t
    have ht₀_le : t₀ ≤ m := residueRep_le hm t
    have hmod : t₀ ≡ t [MOD m] := residueRep_modEq ht
    have ht_ge : t₀ ≤ t := by
      by_contra hlt; have hlt' : t < t₀ := Nat.lt_of_not_ge hlt
      have h0 : (t₀ - 1) + 1 ≡ (t - 1) + 1 [MOD m] := by
        rw [Nat.sub_add_cancel ht₀_ge, Nat.sub_add_cancel ht]; exact hmod
      have hmod' : (t₀ - 1) % m = (t - 1) % m := Nat.ModEq.add_right_cancel' 1 h0
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'; omega
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' ht_ge).mp hmod
    rw [mul_comm] at hq
    have hqt : t = t₀ + q * m := by omega
    rw [hqt, periodic_shift_eq x m hx_per, periodic_shift_eq a m ha_per,
      periodic_shift_eq b m hb_per, show t₀ + q * m + r = (t₀ + r) + q * m by ring,
      periodic_shift_eq x m hx_per]
    by_cases hlo : t₀ ≤ m - r
    · exact hx_rec_lo t₀ (Finset.mem_Icc.mpr ⟨ht₀_ge, hlo⟩)
    · have hrec_hi := hx_rec_hi t₀ (Finset.mem_Icc.mpr ⟨by omega, ht₀_le⟩)
      have hx_shift : x (t₀ + r - m) = x (t₀ + r) := by
        conv_rhs => rw [show t₀ + r = (t₀ + r - m) + m by omega, hx_per]
      rwa [hx_shift] at hrec_hi
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hunroll := periodic_unroll r x a b hrec_all p (j + l * r) (by omega)
  have hpr : p * r = (r / s) * m := by
    calc p * r = p * (s * (r / s)) := by rw [Nat.mul_div_cancel' hsr]
      _ = (r / s) * (s * p) := by ring
      _ = (r / s) * m := by rw [hsp]
  rw [hpr, periodic_shift_eq x m hx_per] at hunroll
  have hsum_shift :
      ∑ i ∈ Finset.range p,
        a (j + l * r + i * r) * ∏ k ∈ Finset.range i, b (j + l * r + k * r) =
      ∑ i ∈ Finset.Ico l (l + p), a (j + i * r) * ∏ k ∈ Finset.Ico l i, b (j + k * r) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show j + l * r + i * r = j + (l + i) * r by ring]; congr 1
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [show j + l * r + k * r = j + (l + k) * r by ring]
  have hprod_shift :
      ∏ k ∈ Finset.range p, b (j + l * r + k * r) = ∏ k ∈ Finset.Ico l (l + p), b (j + k * r) := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [show j + l * r + k * r = j + (l + k) * r by ring]
  rw [hsum_shift, hprod_shift] at hunroll
  calc (1 - ∏ k ∈ Finset.Ico l (l + p), b (j + k * r)) * x (j + l * r)
      = x (j + l * r) - (∏ k ∈ Finset.Ico l (l + p), b (j + k * r)) * x (j + l * r) := by ring
    _ = ∑ i ∈ Finset.Ico l (l + p), a (j + i * r) * ∏ k ∈ Finset.Ico l i, b (j + k * r) := by
      conv_lhs => arg 1; rw [hunroll]
      ring

/-- Explicit solution of an `m`-periodic linear recurrence system with shift `r` over any field
`K`. -/
theorem lemma01_periodic_system {K : Type*} [Field K] (m r : ℕ)
    (hm : 1 ≤ m) (hr : r ≤ m) (x a b : ℕ → K)
    (hx_rec_lo : ∀ j ∈ Finset.Icc 1 (m - r), x j = a j + b j * x (j + r))
    (hx_rec_hi : ∀ j ∈ Finset.Icc (m - r + 1) m, x j = a j + b j * x (j + r - m))
    (hx_per : ∀ j, x (j + m) = x j)
    (ha_per : ∀ j, a (j + m) = a j)
    (hb_per : ∀ j, b (j + m) = b j)
    (hdenom : ∀ j ∈ Finset.Icc 1 (Nat.gcd m r), ∀ l ∈ Finset.range (m / Nat.gcd m r),
      1 - ∏ k ∈ Finset.Ico l (l + m / Nat.gcd m r), b (j + k * r) ≠ 0) :
    ∀ j ∈ Finset.Icc 1 (Nat.gcd m r), ∀ l ∈ Finset.range (m / Nat.gcd m r),
      x (j + l * r) =
        ∑ i ∈ Finset.Ico l (l + m / Nat.gcd m r),
          (a (j + i * r) * ∏ k ∈ Finset.Ico l i, b (j + k * r)) /
            (1 - ∏ k ∈ Finset.Ico l (l + m / Nat.gcd m r), b (j + k * r)) := by
  intro j hj l hl
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  rw [eq_div_iff (hdenom j hj l hl), mul_comm]
  exact lemma01_periodic_system_mul m r hm hr x a b hx_rec_lo hx_rec_hi hx_per ha_per hb_per hj l

/-- Concrete non-vacuity check for `lemma01_periodic_system` with `m = 3, r = 2` over `ℚ`. -/
theorem lemma01_periodic_system_nonvacuous :
    let x : ℕ → ℚ := fun t ↦ if t % 3 = 1 then 18 / 7 else if t % 3 = 2 then 16 / 7 else 22 / 7
    let a : ℕ → ℚ := fun t ↦ if t % 3 = 1 then 1 else if t % 3 = 2 then 1 else 2
    let b : ℕ → ℚ := fun _ ↦ 1 / 2
    (∀ j ∈ Finset.Icc 1 (3 - 2), x j = a j + b j * x (j + 2)) ∧
    (∀ j ∈ Finset.Icc (3 - 2 + 1) 3, x j = a j + b j * x (j + 2 - 3)) ∧
    (∀ j, x (j + 3) = x j) ∧ (∀ j, a (j + 3) = a j) ∧ (∀ j, b (j + 3) = b j) ∧
    (∀ j ∈ Finset.Icc 1 (Nat.gcd 3 2), ∀ l ∈ Finset.range (3 / Nat.gcd 3 2),
      1 - ∏ k ∈ Finset.Ico l (l + 3 / Nat.gcd 3 2), b (j + k * 2) ≠ 0) := by
  dsimp only
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j ↦ by simp only [Nat.add_mod_right],
    fun j ↦ by simp only [Nat.add_mod_right], fun _ ↦ rfl, fun j hj l hl ↦ ?_⟩
  · simp only [Finset.mem_Icc] at hj
    have hj1 : j = 1 := by omega
    subst hj1; norm_num
  · simp only [Finset.mem_Icc] at hj
    have hj23 : j = 2 ∨ j = 3 := by omega
    rcases hj23 with rfl | rfl <;> norm_num
  · simp only [Finset.mem_Icc, Finset.mem_range, show Nat.gcd 3 2 = 1 by decide,
      show 3 / 1 = 3 by decide] at hj hl
    have hj1 : j = 1 := by omega
    have hl012 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    subst hj1
    rcases hl012 with rfl | rfl | rfl <;> norm_num

end Lemma01

/-! ### Fundamental generating-series recurrences -/

section Recurrences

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

/-- First-part shift identity: `R_{m,r;m+a}(x, y, q) = x^m R_{m,r;a}(x, y, q)` for `1 ≤ m` and
`1 ≤ a`. -/
theorem congrFirstSeries_add_mod (K : Type*) [CommRing K] {m : ℕ} (r : ℕ) {a : ℕ}
    (hm : 1 ≤ m) (ha : 1 ≤ a) :
    congrFirstSeries K m r (m + a) = (gfX K) ^ m * congrFirstSeries K m r a := by
  ext μ; rw [coeff_congrFirstSeries, gfX_def, coeff_X_pow_mul_series]
  split_ifs with hμ
  · rw [coeff_congrFirstSeries]
    have h0 : (μ - Finsupp.single (0 : Fin 3) m : Fin 3 →₀ ℕ) 0 = μ 0 - m := by simp
    have h1 : (μ - Finsupp.single (0 : Fin 3) m : Fin 3 →₀ ℕ) 1 = μ 1 := by simp
    have h2 : (μ - Finsupp.single (0 : Fin 3) m : Fin 3 →₀ ℕ) 2 = μ 2 := by simp
    rw [h0, h1, h2]
    conv_lhs => rw [show μ 0 = (μ 0 - m) + m by omega]
    rw [countCongrFirst_add_mod r (μ 0 - m) (μ 1) (μ 2) hm ha]
  · rw [countCongrFirst_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- For `1 ≤ m` and `1 ≤ j ≤ m`, `coeff μ (congrGroupSeries K m j r)` equals the finite sum of
`coeff μ (congrFirstSeries K m r (i * m + j))` over `i < μ 0 + 1`. -/
theorem coeff_congrGroupSeries_eq_sum (K : Type*) [Semiring K] {m j : ℕ} (r : ℕ)
    (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) (μ : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff μ (congrGroupSeries K m j r) =
      ∑ i ∈ Finset.range (μ 0 + 1),
        MvPowerSeries.coeff μ (congrFirstSeries K m r (i * m + j)) := by
  rw [coeff_congrGroupSeries]; simp only [coeff_congrFirstSeries, ← Nat.cast_sum]; congr 1
  let S : Finset (Composition (μ 0)) :=
    Finset.univ.filter fun c ↦ ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
      fp ≡ j [MOD m] ∧ c.length = μ 1 ∧ congrSuccessions m r c = μ 2
  have hmem : ∀ c ∈ S, (c.blocks.head?.getD 0 - j) / m ∈ Finset.range (μ 0 + 1) := by
    intro c _; rw [Finset.mem_range]
    have hle : c.blocks.head?.getD 0 ≤ μ 0 := by
      cases hb : c.blocks with
      | nil => simp
      | cons a t =>
          simp only [List.head?_cons, Option.getD_some]
          exact c.blocks_le (hb ▸ List.mem_cons_self)
    have hdiv := Nat.le_trans (Nat.div_le_self _ m) (Nat.sub_le (c.blocks.head?.getD 0) j)
    omega
  change #S = _
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [countCongrFirst_def]; congr 1; ext c; dsimp only [S]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨fp, hhead, hfp1, hmod, hlen, hcong⟩, hquot⟩
    have hgetD : c.blocks.head?.getD 0 = fp := by rw [hhead]; rfl
    rw [hgetD] at hquot
    have hge : j ≤ fp := by
      by_contra hlt; have hfp_lt : fp < j := Nat.lt_of_not_ge hlt
      have h0 : (fp - 1) + 1 ≡ (j - 1) + 1 [MOD m] := by
        rw [Nat.sub_add_cancel hfp1, Nat.sub_add_cancel hj1]; exact hmod
      have hmod' : fp - 1 ≡ j - 1 [MOD m] := Nat.ModEq.add_right_cancel' 1 h0
      have hjm_lt : j - 1 < m := Nat.sub_lt hj1 zero_lt_one |>.trans_le hjm
      rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) hjm_lt),
        Nat.mod_eq_of_lt hjm_lt] at hmod'
      omega
    have hm_mul := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hge).mp hmod.symm)
    rw [hquot] at hm_mul
    have hfp_eq : fp = i * m + j := by rw [mul_comm] at hm_mul; omega
    subst hfp_eq; exact ⟨hhead, hlen, hcong⟩
  · rintro ⟨hhead, hlen, hcong⟩
    have hgetD : c.blocks.head?.getD 0 = i * m + j := by rw [hhead]; rfl
    refine ⟨⟨i * m + j, hhead, by omega, ?_, hlen, hcong⟩, ?_⟩
    · simp [Nat.add_comm]
    · rw [hgetD, Nat.add_sub_cancel, Nat.mul_div_cancel _ hm]

/-- In `MvPowerSeries.WithPiTopology`, `congrGroupSeries K m j r` is the infinite sum
`∑' i : ℕ, congrFirstSeries K m r (i * m + j)` for `1 ≤ m` and `1 ≤ j ≤ m`. -/
theorem congrGroupSeries_eq_tsum (K : Type*) [Semiring K] [TopologicalSpace K] [T2Space K]
    {m j : ℕ} (r : ℕ) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    congrGroupSeries K m j r = ∑' i : ℕ, congrFirstSeries K m r (i * m + j) := by
  symm; refine HasSum.tsum_eq ?_
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro μ
  have hfin : ∀ i ∉ Finset.range (μ 0 + 1),
      MvPowerSeries.coeff μ (congrFirstSeries K m r (i * m + j)) = 0 := by
    intro i hi; rw [Finset.mem_range, not_lt] at hi; rw [coeff_congrFirstSeries]
    have him : i ≤ i * m := Nat.le_mul_of_pos_right i hm
    rw [countCongrFirst_eq_zero_of_lt (by omega : μ 0 < i * m + j), Nat.cast_zero]
  have hsum : HasSum (fun i ↦ MvPowerSeries.coeff μ (congrFirstSeries K m r (i * m + j)))
      (∑ i ∈ Finset.range (μ 0 + 1), MvPowerSeries.coeff μ (congrFirstSeries K m r (i * m + j))) :=
    hasSum_sum_of_ne_finset_zero hfin
  rwa [← coeff_congrGroupSeries_eq_sum K r hm hj1 hjm μ] at hsum

/-- `congrGroupSeries` depends on `j` only through its congruence class modulo `m`. -/
theorem congrGroupSeries_modEq (K : Type*) [Semiring K] (m r : ℕ) {j₁ j₂ : ℕ}
    (h : j₁ ≡ j₂ [MOD m]) :
    congrGroupSeries K m j₁ r = congrGroupSeries K m j₂ r := by
  ext μ; simp only [coeff_congrGroupSeries]; congr 2; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ⟨fun h1 ↦ h1.trans h, fun h2 ↦ h2.trans h.symm⟩

/-- Replacing `j` with `residueRep m j` preserves `congrGroupSeries` whenever `1 ≤ j`. -/
theorem congrGroupSeries_residueRep (K : Type*) [Semiring K] (m r : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    congrGroupSeries K m (residueRep m j) r = congrGroupSeries K m j r :=
  congrGroupSeries_modEq K m r (residueRep_modEq hj)

/-- Periodicity of `congrGroupSeries`: `congrGroupSeries K m (j + m) r = congrGroupSeries K m j r`.
-/
theorem congrGroupSeries_add_mod (K : Type*) [Semiring K] (m j r : ℕ) :
    congrGroupSeries K m (j + m) r = congrGroupSeries K m j r :=
  congrGroupSeries_modEq K m r (by simp)

/-- Decomposition `R_{m,r}(x, y, q) = 1 + ∑ a ∈ Icc 1 m, G_a(x, y, q)` for `1 ≤ m`. -/
theorem congrSeries_eq_one_add_sum_group (K : Type*) [Semiring K] {m : ℕ} (r : ℕ)
    (hm : 1 ≤ m) :
    congrSeries K m r = 1 + ∑ a ∈ Finset.Icc 1 m, congrGroupSeries K m a r := by
  ext μ; rw [map_add, map_sum, coeff_congrSeries]
  by_cases hμ0 : μ 0 = 0
  · have h1 : MvPowerSeries.coeff μ (1 : MvPowerSeries (Fin 3) K) =
        if μ 1 = 0 ∧ μ 2 = 0 then 1 else 0 := by
      classical
      rw [MvPowerSeries.coeff_one]
      have hzero : μ = 0 ↔ μ 1 = 0 ∧ μ 2 = 0 :=
        ⟨fun h ↦ by simp [h], fun ⟨h1', h2'⟩ ↦ by ext i; fin_cases i <;> simp [hμ0, h1', h2']⟩
      simp [hzero]
    have hsum0 : ∑ a ∈ Finset.Icc 1 m, MvPowerSeries.coeff μ (congrGroupSeries K m a r) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hcard0 : #{c : Composition (μ 0) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
          fp ≡ a [MOD m] ∧ c.length = μ 1 ∧ congrSuccessions m r c = μ 2} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ ⟨fp, hhead, _⟩
        have hnil := (blocks_eq_nil c).mpr hμ0; rw [hnil] at hhead; simp at hhead
      rw [coeff_congrGroupSeries, hcard0, Nat.cast_zero]
    rw [hμ0, countCongr_zero_left, h1, hsum0, add_zero]; split_ifs <;> simp
  · have hμ0_pos : 1 ≤ μ 0 := Nat.pos_of_ne_zero hμ0
    have h1_zero : MvPowerSeries.coeff μ (1 : MvPowerSeries (Fin 3) K) = 0 := by
      classical
      rw [MvPowerSeries.coeff_one, ite_eq_right (fun h0 ↦ hμ0 (by simp [h0]))]
    rw [h1_zero, zero_add]; simp only [coeff_congrGroupSeries, ← Nat.cast_sum]; congr 1
    rw [countCongr_def]
    let S : Finset (Composition (μ 0)) :=
      Finset.univ.filter fun c ↦ c.length = μ 1 ∧ congrSuccessions m r c = μ 2
    have hmem : ∀ c ∈ S, residueRep m (c.blocks.head?.getD 0) ∈ Finset.Icc 1 m :=
      fun _ _ ↦ residueRep_mem_Icc hm _
    change #S = _; rw [Finset.card_eq_sum_card_fiberwise hmem]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha; congr 1; ext c; dsimp only [S]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hlen, hcong⟩, hres⟩
      have hne : c.blocks ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, blocks_length]; exact c.length_pos_of_pos hμ0_pos
      obtain ⟨fp, _, hblocks⟩ := List.exists_cons_of_ne_nil hne
      have hhead : c.blocks.head? = some fp := by rw [hblocks]; rfl
      have hfp1 : 1 ≤ fp := c.one_le_blocks (hblocks ▸ List.mem_cons_self)
      have hgetD : c.blocks.head?.getD 0 = fp := by rw [hhead]; rfl
      rw [hgetD] at hres
      exact ⟨fp, hhead, hfp1, hres ▸ (residueRep_modEq hfp1).symm, hlen, hcong⟩
    · rintro ⟨fp, hhead, hfp1, hmod, hlen, hcong⟩
      refine ⟨⟨hlen, hcong⟩, ?_⟩
      have hgetD : c.blocks.head?.getD 0 = fp := by rw [hhead]; rfl
      rw [hgetD]
      exact eq_of_modEq_of_mem_Icc (one_le_residueRep m fp) (residueRep_le hm fp)
        ha.1 ha.2 ((residueRep_modEq hfp1).trans hmod)

/-- In `MvPowerSeries.WithPiTopology`, `R_{m,r}(x, y, q) = 1 + ∑' a : ℕ+, R_{m,r;a}(x, y, q)`. -/
theorem congrSeries_eq_one_add_tsum (K : Type*) [Semiring K] [TopologicalSpace K] [T2Space K]
    (m r : ℕ) :
    congrSeries K m r = 1 + ∑' a : ℕ+, congrFirstSeries K m r a := by
  let tail : MvPowerSeries (Fin 3) K :=
    fun μ ↦ if μ 0 = 0 then 0 else MvPowerSeries.coeff μ (congrSeries K m r)
  have hsplit : congrSeries K m r = 1 + tail := by
    ext μ; rw [map_add, coeff_congrSeries]
    by_cases hμ0 : μ 0 = 0
    · have h1 : MvPowerSeries.coeff μ (1 : MvPowerSeries (Fin 3) K) =
          if μ 1 = 0 ∧ μ 2 = 0 then 1 else 0 := by
        classical
        rw [MvPowerSeries.coeff_one]
        have hzero : μ = 0 ↔ μ 1 = 0 ∧ μ 2 = 0 :=
          ⟨fun h ↦ by simp [h], fun ⟨h1', h2'⟩ ↦ by ext i; fin_cases i <;> simp [hμ0, h1', h2']⟩
        simp [hzero]
      have htail : MvPowerSeries.coeff μ tail = 0 := by
        change (if μ 0 = 0 then 0 else MvPowerSeries.coeff μ (congrSeries K m r)) = 0
        simp [hμ0]
      rw [hμ0, countCongr_zero_left, h1, htail, add_zero]; split_ifs <;> simp
    · have h1 : MvPowerSeries.coeff μ (1 : MvPowerSeries (Fin 3) K) = 0 := by
        classical
        rw [MvPowerSeries.coeff_one, ite_eq_right (fun h0 ↦ hμ0 (by simp [h0]))]
      have htail : MvPowerSeries.coeff μ tail = MvPowerSeries.coeff μ (congrSeries K m r) := by
        change (if μ 0 = 0 then 0 else MvPowerSeries.coeff μ (congrSeries K m r)) = _
        rw [ite_eq_right (fun h ↦ absurd h hμ0)]
      rw [h1, zero_add, htail, coeff_congrSeries]
  have hhas : HasSum (fun a : ℕ+ ↦ congrFirstSeries K m r a) tail := by
    rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro μ
    let fPNat : ℕ ↪ ℕ+ := ⟨Nat.succPNat, fun _ _ h ↦ Nat.succPNat_inj.mp h⟩
    let s : Finset ℕ+ := (Finset.range (μ 0)).map fPNat
    have hfin : ∀ a ∉ s, MvPowerSeries.coeff μ (congrFirstSeries K m r a) = 0 := by
      intro a ha
      have ha1 : 1 ≤ (a : ℕ) := a.2
      have hlt : μ 0 < (a : ℕ) := by
        by_contra hle; push Not at hle
        apply ha; rw [Finset.mem_map]
        refine ⟨(a : ℕ) - 1, Finset.mem_range.mpr (by omega), PNat.coe_injective ?_⟩
        change (Nat.succPNat ((a : ℕ) - 1) : ℕ) = (a : ℕ)
        rw [Nat.succPNat_coe]; omega
      rw [coeff_congrFirstSeries, countCongrFirst_eq_zero_of_lt hlt, Nat.cast_zero]
    have hsum_eq : ∑ a ∈ s, MvPowerSeries.coeff μ (congrFirstSeries K m r a) =
        MvPowerSeries.coeff μ tail := by
      have hcoe : ∑ a ∈ s, MvPowerSeries.coeff μ (congrFirstSeries K m r a) =
          ∑ fp ∈ Finset.Icc 1 (μ 0), MvPowerSeries.coeff μ (congrFirstSeries K m r fp) :=
        Finset.sum_bij (fun a _ ↦ (a : ℕ))
          (fun a ha ↦ by
            rw [Finset.mem_map] at ha; rcases ha with ⟨k, hk, rfl⟩
            rw [Finset.mem_range] at hk
            change (Nat.succPNat k : ℕ) ∈ Finset.Icc 1 (μ 0)
            rw [Nat.succPNat_coe]
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h ↦ PNat.coe_injective h)
          (fun fp hfp ↦ by
            have h1 := (Finset.mem_Icc.mp hfp).1
            have h2 := (Finset.mem_Icc.mp hfp).2
            refine ⟨⟨fp, h1⟩, Finset.mem_map.mpr ⟨fp - 1, Finset.mem_range.mpr (by omega),
              PNat.coe_injective ?_⟩, rfl⟩
            change (Nat.succPNat (fp - 1) : ℕ) = fp
            rw [Nat.succPNat_coe]; omega)
          (fun _ _ ↦ rfl)
      rw [hcoe]
      by_cases hμ0 : μ 0 = 0
      · have htail0 : MvPowerSeries.coeff μ tail = 0 := by
          change (if μ 0 = 0 then 0 else MvPowerSeries.coeff μ (congrSeries K m r)) = 0
          simp [hμ0]
        simp [hμ0, htail0]
      · have hμ0_pos : 1 ≤ μ 0 := Nat.pos_of_ne_zero hμ0
        have htail_pos : MvPowerSeries.coeff μ tail = (countCongr m r (μ 0) (μ 1) (μ 2) : K) := by
          change (if μ 0 = 0 then 0 else MvPowerSeries.coeff μ (congrSeries K m r)) = _
          rw [ite_eq_right (fun h ↦ absurd h hμ0), coeff_congrSeries]
        rw [htail_pos]; simp only [coeff_congrFirstSeries, ← Nat.cast_sum]; congr 1
        by_cases hμ1 : μ 1 = 0
        · rw [hμ1, countCongr_zero_length]; simp [hμ0, countCongrFirst_eq_zero_of_length_zero]
        · exact sum_countCongrFirst_eq_countCongr m r (μ 2) hμ0_pos (Nat.pos_of_ne_zero hμ1)
    rw [← hsum_eq]; exact hasSum_sum_of_ne_finset_zero hfin
  rw [hsplit, hhas.tsum_eq]

/-- Fundamental recurrence for `R_{m,r;a}(x, y, q)`:
`R_{m,r;a}(x, y, q) = x^a y R_{m,r}(x, y, q) + x^a y (q - 1) G_{a+r}(x, y, q)` for `1 ≤ a`. -/
theorem congrFirstSeries_eq (K : Type*) [CommRing K] (m r : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    congrFirstSeries K m r a =
      (gfX K) ^ a * gfY K *
        (congrSeries K m r + (gfQ K - 1) * congrGroupSeries K m (a + r) r) := by
  ext μ
  rw [coeff_congrFirstSeries, gfX_def, gfY_def, gfQ_def, mul_assoc, coeff_X_pow_mul_series]
  split_ifs with ha_le
  · set μ' := μ - Finsupp.single 0 a
    have hμ'1 : μ' 1 = μ 1 := by simp [μ']
    rw [coeff_X_mul_series]
    split_ifs with hy_le
    · rw [hμ'1] at hy_le
      set ν := μ' - Finsupp.single 1 1
      have hν0 : ν 0 = μ 0 - a := by simp [ν, μ']
      have hν1 : ν 1 = μ 1 - 1 := by simp [ν, μ']
      have hν2 : ν 2 = μ 2 := by simp [ν, μ']
      rw [map_add, sub_mul, one_mul, map_sub, coeff_congrSeries, hν0, hν1, hν2]
      have hq : MvPowerSeries.coeff ν (MvPowerSeries.X 2 * congrGroupSeries K m (a + r) r) =
          if 1 ≤ μ 2 then
            (#{c : Composition (μ 0 - a) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
              fp ≡ a + r [MOD m] ∧ c.length = μ 1 - 1 ∧
              congrSuccessions m r c = μ 2 - 1} : K)
          else 0 := by
        rw [coeff_X_mul_series, hν2]
        split_ifs with hq_le
        · have hν'0 : (ν - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = μ 0 - a := by
            simp [hν0]
          have hν'1 : (ν - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 = μ 1 - 1 := by
            simp [hν1]
          have hν'2 : (ν - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 = μ 2 - 1 := by
            simp [hν2]
          rw [coeff_congrGroupSeries, hν'0, hν'1, hν'2]
        · rfl
      rw [hq]
      by_cases hd : μ 1 = 1
      · have hν1_0 : ν 1 = 0 := by omega
        have hG0 : MvPowerSeries.coeff ν (congrGroupSeries K m (a + r) r) = 0 := by
          have hcard0 : #{c : Composition (ν 0) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
              fp ≡ a + r [MOD m] ∧ c.length = 0 ∧ congrSuccessions m r c = ν 2} = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro c _ ⟨fp, hhead, _, _, hlen, _⟩
            have hnil : c.blocks = [] := List.length_eq_zero_iff.mp hlen
            rw [hnil] at hhead; simp at hhead
          rw [coeff_congrGroupSeries, hν1_0, hcard0, Nat.cast_zero]
        have hq0 : (if 1 ≤ μ 2 then
            (#{c : Composition (μ 0 - a) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
              fp ≡ a + r [MOD m] ∧ c.length = μ 1 - 1 ∧
              congrSuccessions m r c = μ 2 - 1} : K)
            else 0) = 0 := by
          split_ifs
          · have hcard0 : #{c : Composition (μ 0 - a) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
                fp ≡ a + r [MOD m] ∧ c.length = 0 ∧
                congrSuccessions m r c = μ 2 - 1} = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro c _ ⟨fp, hhead, _, _, hlen, _⟩
              have hnil : c.blocks = [] := List.length_eq_zero_iff.mp hlen
              rw [hnil] at hhead; simp at hhead
            rw [hd, Nat.sub_self, hcard0, Nat.cast_zero]
          · rfl
        have hd1 : μ 1 - 1 = 0 := by omega
        rw [hd1, hd, countCongrFirst_one_length, countCongr_zero_length, hG0]
        simp only [hd] at hq0
        rw [hq0]
        have hna : μ 0 - a = 0 ↔ μ 0 = a := by omega
        simp [ha, hna]
      · have hd2 : 1 ≤ μ 1 - 1 := by omega
        have hμ1_eq : μ 1 = (μ 1 - 1) + 1 := (Nat.sub_add_cancel hy_le).symm
        conv_lhs => rw [hμ1_eq]
        rw [countCongrFirst_succ_length m r (μ 2) ha ha_le hd2]
        have hfiber : ∀ (k : ℕ),
            (∑ t ∈ (Finset.Icc 1 (μ 0 - a)).filter (fun t ↦ t ≡ a + r [MOD m]),
              countCongrFirst m r t (μ 0 - a) (μ 1 - 1) k) =
            #{c : Composition (μ 0 - a) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
              fp ≡ a + r [MOD m] ∧ c.length = μ 1 - 1 ∧ congrSuccessions m r c = k} := by
          intro k
          let T : Finset (Composition (μ 0 - a)) :=
            Finset.univ.filter fun c ↦ ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
              fp ≡ a + r [MOD m] ∧ c.length = μ 1 - 1 ∧ congrSuccessions m r c = k
          have hmem : ∀ c ∈ T, c.blocks.head?.getD 0 ∈
              (Finset.Icc 1 (μ 0 - a)).filter (fun t ↦ t ≡ a + r [MOD m]) := by
            intro c hc; dsimp only [T] at hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            rcases hc with ⟨fp, hhead, hfp1, hmod, _⟩
            have hgetD : c.blocks.head?.getD 0 = fp := by rw [hhead]; rfl
            rw [hgetD, Finset.mem_Icc]
            exact ⟨⟨hfp1, c.blocks_le (List.mem_of_mem_head? hhead)⟩, hmod⟩
          change _ = #T
          rw [Finset.card_eq_sum_card_fiberwise hmem]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at ht
          rw [countCongrFirst_def]; congr 1; ext c; dsimp only [T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hhead, hlen, hcong⟩
            exact ⟨⟨t, hhead, ht.1.1, ht.2, hlen, hcong⟩, by rw [hhead]; rfl⟩
          · rintro ⟨⟨fp, hhead, _, _, hlen, hcong⟩, hgetD⟩
            have hfp_t : fp = t := by rw [hhead, Option.getD_some] at hgetD; exact hgetD
            subst hfp_t; exact ⟨hhead, hlen, hcong⟩
        have htotal : (∑ t ∈ (Finset.Icc 1 (μ 0 - a)).filter (fun t ↦ ¬ t ≡ a + r [MOD m]),
              countCongrFirst m r t (μ 0 - a) (μ 1 - 1) (μ 2)) +
            (∑ t ∈ (Finset.Icc 1 (μ 0 - a)).filter (fun t ↦ t ≡ a + r [MOD m]),
              countCongrFirst m r t (μ 0 - a) (μ 1 - 1) (μ 2)) =
            countCongr m r (μ 0 - a) (μ 1 - 1) (μ 2) := by
          rw [Finset.sum_filter_not_add_sum_filter]
          by_cases hna : μ 0 - a = 0
          · rw [hna, countCongr_zero_left, ite_eq_right (fun h ↦ by omega)]
            simp
          · exact sum_countCongrFirst_eq_countCongr m r (μ 2) (Nat.pos_of_ne_zero hna) hd2
        rw [coeff_congrGroupSeries, hν0, hν1, hν2]
        have hG_eq : (#{c : Composition (μ 0 - a) | ∃ fp, c.blocks.head? = some fp ∧ 1 ≤ fp ∧
            fp ≡ a + r [MOD m] ∧ c.length = μ 1 - 1 ∧
            congrSuccessions m r c = μ 2} : K) =
            ∑ t ∈ (Finset.Icc 1 (μ 0 - a)).filter (fun t ↦ t ≡ a + r [MOD m]),
              (countCongrFirst m r t (μ 0 - a) (μ 1 - 1) (μ 2) : K) := by
          rw [← Nat.cast_sum, hfiber (μ 2)]
        have htotal_K : (∑ t ∈ (Finset.Icc 1 (μ 0 - a)).filter (fun t ↦ ¬ t ≡ a + r [MOD m]),
              (countCongrFirst m r t (μ 0 - a) (μ 1 - 1) (μ 2) : K)) =
            (countCongr m r (μ 0 - a) (μ 1 - 1) (μ 2) : K) -
              ∑ t ∈ (Finset.Icc 1 (μ 0 - a)).filter (fun t ↦ t ≡ a + r [MOD m]),
                (countCongrFirst m r t (μ 0 - a) (μ 1 - 1) (μ 2) : K) := by
          have h := congrArg (Nat.cast (R := K)) htotal
          push_cast at h; exact eq_sub_of_add_eq h
        push_cast; rw [htotal_K, hG_eq]
        split_ifs
        · have hfib := congrArg (Nat.cast (R := K)) (hfiber (μ 2 - 1))
          push_cast at hfib; rw [← hfib]; ring
        · simp only [add_zero]; ring
    · rw [hμ'1] at hy_le
      rw [(by omega : μ 1 = 0), countCongrFirst_eq_zero_of_length_zero, Nat.cast_zero]
  · rw [countCongrFirst_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Fundamental identity `(1 - x^m) G_j(x, y, q) = R_{m,r;j}(x, y, q)` for `1 ≤ m`, `1 ≤ j ≤ m`.
-/
theorem congrGroupSeries_one_sub_mul_eq_first (K : Type*) [CommRing K] {m j : ℕ} (r : ℕ)
    (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (1 - (gfX K) ^ m) * congrGroupSeries K m j r = congrFirstSeries K m r j := by
  ext μ; rw [sub_mul, one_mul, map_sub, gfX_def, coeff_X_pow_mul_series]
  rw [coeff_congrGroupSeries_eq_sum K r hm hj1 hjm μ, Finset.sum_range_succ']
  simp only [Nat.zero_mul, zero_add]
  have hshift :
      ∑ i ∈ Finset.range (μ 0), MvPowerSeries.coeff μ (congrFirstSeries K m r ((i + 1) * m + j)) =
      if m ≤ μ 0 then MvPowerSeries.coeff (μ - Finsupp.single 0 m) (congrGroupSeries K m j r)
      else 0 := by
    split_ifs with hμ0
    · rw [coeff_congrGroupSeries_eq_sum K r hm hj1 hjm]
      have h0 : (μ - Finsupp.single (0 : Fin 3) m : Fin 3 →₀ ℕ) 0 = μ 0 - m := by simp
      rw [h0]
      have hterm : ∀ i, MvPowerSeries.coeff μ (congrFirstSeries K m r ((i + 1) * m + j)) =
          MvPowerSeries.coeff (μ - Finsupp.single 0 m) (congrFirstSeries K m r (i * m + j)) := by
        intro i; rw [show (i + 1) * m + j = m + (i * m + j) by ring,
          congrFirstSeries_add_mod K r hm (by omega), gfX_def, coeff_X_pow_mul_series]
        simp [hμ0]
      simp_rw [hterm]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : μ 0 - m + 1 ≤ μ 0)]
      have hzero : ∑ i ∈ Finset.Ico (μ 0 - m + 1) (μ 0),
          MvPowerSeries.coeff (μ - Finsupp.single 0 m)
            (congrFirstSeries K m r (i * m + j)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi; rw [coeff_congrFirstSeries, h0]
        have him : i ≤ i * m := Nat.le_mul_of_pos_right i hm
        rw [countCongrFirst_eq_zero_of_lt (by omega : μ 0 - m < i * m + j), Nat.cast_zero]
      rw [hzero, add_zero]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [coeff_congrFirstSeries]
      have hm1 : m ≤ (i + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos i)
      rw [countCongrFirst_eq_zero_of_lt (by omega : μ 0 < (i + 1) * m + j), Nat.cast_zero]
  rw [add_comm, hshift, add_sub_cancel_right]

/-- Fundamental recurrence for `G_j`:
`(1 - x^m) G_j(x, y, q) = x^j y R_{m,r}(x, y, q) + x^j y (q - 1) G_{residueRep m (j+r)}(x, y, q)`
for `1 ≤ m` and `1 ≤ j ≤ m`. -/
theorem congrGroupSeries_one_sub_mul (K : Type*) [CommRing K] {m j : ℕ} (r : ℕ)
    (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (1 - (gfX K) ^ m) * congrGroupSeries K m j r =
      (gfX K) ^ j * gfY K * congrSeries K m r +
        (gfX K) ^ j * gfY K * (gfQ K - 1) * congrGroupSeries K m (residueRep m (j + r)) r := by
  rw [congrGroupSeries_one_sub_mul_eq_first K r hm hj1 hjm, congrFirstSeries_eq K m r hj1,
    congrGroupSeries_residueRep K m r (by omega)]
  ring

/-- Low-index case of the periodic recurrence for `G_j` when `1 ≤ j ≤ m - r` (`r ≤ m`). -/
theorem congrGroupSeries_rec_lo (K : Type*) [CommRing K] {m r j : ℕ}
    (hm : 1 ≤ m) (hr : r ≤ m) (hj : j ∈ Finset.Icc 1 (m - r)) :
    (1 - (gfX K) ^ m) * congrGroupSeries K m j r =
      (gfX K) ^ j * gfY K * congrSeries K m r +
        (gfX K) ^ j * gfY K * (gfQ K - 1) * congrGroupSeries K m (j + r) r := by
  rw [Finset.mem_Icc] at hj
  have h := congrGroupSeries_one_sub_mul K r hm hj.1 (by omega)
  rwa [residueRep_eq_self (by omega) (by omega)] at h

/-- High-index case of the periodic recurrence for `G_j` when `m - r + 1 ≤ j ≤ m` (`r ≤ m`). -/
theorem congrGroupSeries_rec_hi (K : Type*) [CommRing K] {m r j : ℕ}
    (hm : 1 ≤ m) (hr : r ≤ m) (hj : j ∈ Finset.Icc (m - r + 1) m) :
    (1 - (gfX K) ^ m) * congrGroupSeries K m j r =
      (gfX K) ^ j * gfY K * congrSeries K m r +
        (gfX K) ^ j * gfY K * (gfQ K - 1) * congrGroupSeries K m (j + r - m) r := by
  rw [Finset.mem_Icc] at hj
  have h := congrGroupSeries_one_sub_mul K r hm (by omega) hj.2
  have hmod : j + r ≡ j + r - m [MOD m] := by
    conv_lhs => rw [show j + r = m * 1 + (j + r - m) by omega]
    exact Nat.ModEq.modulus_mul_add (m := m) (a := 1) (b := j + r - m)
  have hres : residueRep m (j + r) = j + r - m :=
    eq_of_modEq_of_mem_Icc (one_le_residueRep m _) (residueRep_le hm _)
      (by omega) (by omega) ((residueRep_modEq (by omega)).trans hmod)
  rwa [hres] at h

end Recurrences

/-! ### Explicit rational generating-series formulas -/

section MainTheorems

private lemma isUnit_of_constantCoeff_eq_one {σ K : Type*} [CommRing K]
    {f : MvPowerSeries σ K} (hf : MvPowerSeries.constantCoeff f = 1) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)

private lemma isUnit_one_sub_X_pow {K : Type*} [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (1 - (gfX K) ^ m) :=
  isUnit_of_constantCoeff_eq_one (by
    rw [map_sub, map_one, map_pow, constantCoeff_gfX, zero_pow (by omega : m ≠ 0), sub_zero])

private def residueRepZero (m t : ℕ) : ℕ := if t = 0 then m else residueRep m t

private lemma residueRepZero_of_pos {m t : ℕ} (ht : 1 ≤ t) :
    residueRepZero m t = residueRep m t := by
  simp [residueRepZero, Nat.pos_iff_ne_zero.mp ht]

private lemma residueRepZero_add {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    residueRepZero m (t + m) = residueRepZero m t := by
  by_cases ht : t = 0
  · subst ht; rw [zero_add, residueRepZero_of_pos hm, residueRep_eq_self hm le_rfl]; rfl
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    rw [residueRepZero_of_pos (by omega), residueRepZero_of_pos ht1]
    simpa [one_mul] using residueRep_add_mul_left m 1 ht1

/-- Explicit rational generating-series formula for `congrSeries K m r` (`R_{m,r}(x, y, q)`)
over any commutative ring `K` (`1 ≤ m`, `r < m`). -/
theorem congrSeries_eq (K : Type*) [CommRing K] {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    let s := Nat.gcd m r
    let p := m / s
    let denomX : MvPowerSeries (Fin 3) K := 1 - (gfX K) ^ m
    congrSeries K m r =
      Ring.inverse (1 -
        ∑ j ∈ Finset.Icc 1 s, ∑ l ∈ Finset.range p, ∑ i ∈ Finset.range p,
          (gfX K) ^ residueRep m (j + (i + l) * r) * (gfY K) ^ (i + 1) * (gfQ K - 1) ^ i *
            (∏ k ∈ Finset.Ico l (i + l), (gfX K) ^ residueRep m (j + k * r)) *
            Ring.inverse (denomX ^ (i + 1) *
              (1 - ((gfY K * (gfQ K - 1)) * Ring.inverse denomX) ^ p *
                ∏ k ∈ Finset.Ico l (l + p), (gfX K) ^ residueRep m (j + k * r)))) := by
  intro s p denomX
  have hs_pos : 0 < s := Nat.gcd_pos_of_pos_left r hm
  have hsp : s * p = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m r)
  have hp_pos : 0 < p := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · rw [hp0, mul_zero] at hsp; omega
    · exact hp0
  have hunitX : IsUnit denomX := isUnit_one_sub_X_pow hm
  let invX := Ring.inverse denomX
  have hmulX : invX * denomX = 1 := Ring.inverse_mul_cancel denomX hunitX
  let x : ℕ → MvPowerSeries (Fin 3) K := fun t ↦ congrGroupSeries K m (residueRepZero m t) r
  let a : ℕ → MvPowerSeries (Fin 3) K := fun t ↦
    (gfX K) ^ residueRepZero m t * gfY K * congrSeries K m r * invX
  let b : ℕ → MvPowerSeries (Fin 3) K := fun t ↦
    (gfX K) ^ residueRepZero m t * gfY K * (gfQ K - 1) * invX
  have hx_per : ∀ t, x (t + m) = x t := fun t ↦ by simp [x, residueRepZero_add hm t]
  have ha_per : ∀ t, a (t + m) = a t := fun t ↦ by simp [a, residueRepZero_add hm t]
  have hb_per : ∀ t, b (t + m) = b t := fun t ↦ by simp [b, residueRepZero_add hm t]
  have hx_rec_lo : ∀ j ∈ Finset.Icc 1 (m - r), x j = a j + b j * x (j + r) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hrec := congrGroupSeries_rec_lo K hm hr.le hj
    have h0 : x j = congrGroupSeries K m j r := by
      dsimp only [x]
      rw [residueRepZero_of_pos hj'.1, residueRep_eq_self hj'.1 (by omega : j ≤ m)]
    have h1 : x (j + r) = congrGroupSeries K m (j + r) r := by
      dsimp only [x]
      rw [residueRepZero_of_pos (by omega : 1 ≤ j + r),
        residueRep_eq_self (by omega : 1 ≤ j + r) (by omega : j + r ≤ m)]
    have ha0 : a j = invX * ((gfX K) ^ j * gfY K * congrSeries K m r) := by
      dsimp only [a]
      rw [residueRepZero_of_pos hj'.1, residueRep_eq_self hj'.1 (by omega : j ≤ m)]; ring
    have hb0 : b j = invX * ((gfX K) ^ j * gfY K * (gfQ K - 1)) := by
      dsimp only [b]
      rw [residueRepZero_of_pos hj'.1, residueRep_eq_self hj'.1 (by omega : j ≤ m)]; ring
    rw [h0, h1, ha0, hb0]
    calc congrGroupSeries K m j r = invX * (denomX * congrGroupSeries K m j r) := by
          rw [← mul_assoc, hmulX, one_mul]
      _ = _ := by rw [hrec]; ring
  have hx_rec_hi : ∀ j ∈ Finset.Icc (m - r + 1) m, x j = a j + b j * x (j + r - m) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj1 : 1 ≤ j := by omega
    have hrec := congrGroupSeries_rec_hi K hm hr.le hj
    have h0 : x j = congrGroupSeries K m j r := by
      dsimp only [x]; rw [residueRepZero_of_pos hj1, residueRep_eq_self hj1 hj'.2]
    have h1 : x (j + r - m) = congrGroupSeries K m (j + r - m) r := by
      dsimp only [x]
      rw [residueRepZero_of_pos (by omega : 1 ≤ j + r - m),
        residueRep_eq_self (by omega : 1 ≤ j + r - m) (by omega : j + r - m ≤ m)]
    have ha0 : a j = invX * ((gfX K) ^ j * gfY K * congrSeries K m r) := by
      dsimp only [a]; rw [residueRepZero_of_pos hj1, residueRep_eq_self hj1 hj'.2]; ring
    have hb0 : b j = invX * ((gfX K) ^ j * gfY K * (gfQ K - 1)) := by
      dsimp only [b]; rw [residueRepZero_of_pos hj1, residueRep_eq_self hj1 hj'.2]; ring
    rw [h0, h1, ha0, hb0]
    calc congrGroupSeries K m j r = invX * (denomX * congrGroupSeries K m j r) := by
          rw [← mul_assoc, hmulX, one_mul]
      _ = _ := by rw [hrec]; ring
  have hcoset : ∀ j ∈ Finset.Icc 1 s, ∀ l ∈ Finset.range p,
      congrGroupSeries K m (residueRep m (j + l * r)) r =
        congrSeries K m r *
          ∑ i ∈ Finset.range p,
            (gfX K) ^ residueRep m (j + (i + l) * r) * (gfY K) ^ (i + 1) * (gfQ K - 1) ^ i *
              (∏ k ∈ Finset.Ico l (i + l), (gfX K) ^ residueRep m (j + k * r)) *
              Ring.inverse (denomX ^ (i + 1) *
                (1 - ((gfY K * (gfQ K - 1)) * invX) ^ p *
                  ∏ k ∈ Finset.Ico l (l + p), (gfX K) ^ residueRep m (j + k * r))) := by
    intro j hj l _
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlem := lemma01_periodic_system_mul m r hm hr.le x a b
      hx_rec_lo hx_rec_hi hx_per ha_per hb_per hj l
    have hb_prod : ∏ k ∈ Finset.Ico l (l + p), b (j + k * r) =
        ((gfY K * (gfQ K - 1)) * invX) ^ p *
          ∏ k ∈ Finset.Ico l (l + p), (gfX K) ^ residueRep m (j + k * r) := by
      have hb_eq : ∀ k ∈ Finset.Ico l (l + p),
          b (j + k * r) = (gfY K * (gfQ K - 1) * invX) * (gfX K) ^ residueRep m (j + k * r) := by
        intro k _; simp only [b, residueRepZero_of_pos (by omega : 1 ≤ j + k * r)]; ring
      rw [Finset.prod_congr rfl hb_eq, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Ico, Nat.add_sub_cancel_left]
    set denomJL : MvPowerSeries (Fin 3) K :=
      1 - ((gfY K * (gfQ K - 1)) * invX) ^ p *
        ∏ k ∈ Finset.Ico l (l + p), (gfX K) ^ residueRep m (j + k * r)
    have hunitJL : IsUnit denomJL :=
      isUnit_of_constantCoeff_eq_one (by simp [denomJL, hp_pos.ne'])
    have hx_lhs : x (j + l * r) = congrGroupSeries K m (residueRep m (j + l * r)) r := by
      simp [x, residueRepZero_of_pos (by omega : 1 ≤ j + l * r)]
    rw [hb_prod, hx_lhs] at hlem
    have hsolve : congrGroupSeries K m (residueRep m (j + l * r)) r =
        Ring.inverse denomJL *
          ∑ i ∈ Finset.Ico l (l + p), a (j + i * r) * ∏ k ∈ Finset.Ico l i, b (j + k * r) := by
      calc congrGroupSeries K m (residueRep m (j + l * r)) r
          = (Ring.inverse denomJL * denomJL) *
              congrGroupSeries K m (residueRep m (j + l * r)) r := by
            rw [Ring.inverse_mul_cancel _ hunitJL, one_mul]
        _ = Ring.inverse denomJL *
              (denomJL * congrGroupSeries K m (residueRep m (j + l * r)) r) :=
            mul_assoc _ _ _
        _ = _ := by rw [hlem]
    rw [hsolve, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_comm : l + i = i + l := add_comm l i
    have hinv_mul : Ring.inverse (denomX ^ (i + 1) * denomJL) =
        invX ^ (i + 1) * Ring.inverse denomJL := by
      rw [Ring.inverse_mul (Or.inl (hunitX.pow (i + 1))), mul_comm (Ring.inverse denomJL)]
      congr 1; clear hsolve hlem
      induction (i + 1) with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, pow_succ, Ring.inverse_mul (Or.inl (hunitX.pow n)), ih, mul_comm invX]
    have ha_eq : a (j + (l + i) * r) =
        (gfX K) ^ residueRep m (j + (i + l) * r) * gfY K * congrSeries K m r * invX := by
      simp [a, hi_comm, residueRepZero_of_pos (by omega : 1 ≤ j + (i + l) * r)]
    have hb_prefix : ∏ k ∈ Finset.Ico l (l + i), b (j + k * r) =
        (gfY K) ^ i * (gfQ K - 1) ^ i * invX ^ i *
          ∏ k ∈ Finset.Ico l (i + l), (gfX K) ^ residueRep m (j + k * r) := by
      have hb_eq : ∀ k ∈ Finset.Ico l (l + i),
          b (j + k * r) = (gfY K * (gfQ K - 1) * invX) * (gfX K) ^ residueRep m (j + k * r) := by
        intro k _; simp only [b, residueRepZero_of_pos (by omega : 1 ≤ j + k * r)]; ring
      rw [Finset.prod_congr rfl hb_eq, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Ico, Nat.add_sub_cancel_left, hi_comm, mul_pow, mul_pow]
    rw [ha_eq, hb_prefix, hinv_mul]; ring
  set S : MvPowerSeries (Fin 3) K :=
    ∑ j ∈ Finset.Icc 1 s, ∑ l ∈ Finset.range p, ∑ i ∈ Finset.range p,
      (gfX K) ^ residueRep m (j + (i + l) * r) * (gfY K) ^ (i + 1) * (gfQ K - 1) ^ i *
        (∏ k ∈ Finset.Ico l (i + l), (gfX K) ^ residueRep m (j + k * r)) *
        Ring.inverse (denomX ^ (i + 1) *
          (1 - ((gfY K * (gfQ K - 1)) * invX) ^ p *
            ∏ k ∈ Finset.Ico l (l + p), (gfX K) ^ residueRep m (j + k * r)))
  have hsum : ∑ a ∈ Finset.Icc 1 m, congrGroupSeries K m a r = congrSeries K m r * S := by
    rw [← sum_gcd_cosets_eq_sum_Icc hm r (fun a ↦ congrGroupSeries K m a r)]
    dsimp only [S]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl ↦ hcoset j hj l hl
  have hR : congrSeries K m r * (1 - S) = 1 := by
    have h1 := congrSeries_eq_one_add_sum_group K r hm
    rw [hsum] at h1
    calc congrSeries K m r * (1 - S) = congrSeries K m r - congrSeries K m r * S := by ring
      _ = 1 := by
        conv_lhs => arg 1; rw [h1]
        ring
  have hunitS : IsUnit (1 - S) := isUnit_iff_exists_inv'.mpr ⟨congrSeries K m r, hR⟩
  calc congrSeries K m r = (congrSeries K m r * (1 - S)) * Ring.inverse (1 - S) := by
        rw [mul_assoc, Ring.mul_inverse_cancel _ hunitS, mul_one]
    _ = Ring.inverse (1 - S) := by rw [hR, one_mul]

/-- Explicit rational generating-series formula for `mCongrSeries K m` (`F_m(x, y, q)`) for
`1 ≤ m`. -/
theorem mCongrSeries_eq (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    mCongrSeries K m =
      Ring.inverse (1 - ∑ a ∈ Finset.Icc 1 m,
        (gfX K) ^ a * gfY K *
          Ring.inverse (1 - (gfX K) ^ m - (gfX K) ^ a * gfY K * (gfQ K - 1))) := by
  have ht1 := congrSeries_eq K hm hm
  dsimp only at ht1
  have hs : Nat.gcd m 0 = m := Nat.gcd_zero_right m
  have hp : m / Nat.gcd m 0 = 1 := by rw [hs, Nat.div_self hm]
  rw [hp, hs] at ht1
  simp only [Finset.sum_range_one, zero_add, Nat.mul_zero, add_zero, Finset.Ico_self,
    Finset.prod_empty, pow_one, mul_one, pow_zero] at ht1
  have hterm : ∀ a ∈ Finset.Icc 1 m,
      (gfX K) ^ residueRep m a * gfY K *
          Ring.inverse ((1 - (gfX K) ^ m) *
            (1 - gfY K * (gfQ K - 1) * Ring.inverse (1 - (gfX K) ^ m) *
              ∏ k ∈ Finset.Ico 0 1, (gfX K) ^ residueRep m a)) =
        (gfX K) ^ a * gfY K *
          Ring.inverse (1 - (gfX K) ^ m - (gfX K) ^ a * gfY K * (gfQ K - 1)) := by
    intro a ha; rw [Finset.mem_Icc] at ha
    rw [residueRep_eq_self ha.1 ha.2, show Finset.Ico 0 1 = {0} by decide, Finset.prod_singleton]
    have hunitX : IsUnit (1 - (gfX K) ^ m) := isUnit_one_sub_X_pow hm
    have hc : (1 - (gfX K) ^ m) *
        (gfY K * (gfQ K - 1) * Ring.inverse (1 - (gfX K) ^ m) * (gfX K) ^ a) =
        (1 - (gfX K) ^ m) * Ring.inverse (1 - (gfX K) ^ m) *
          ((gfX K) ^ a * gfY K * (gfQ K - 1)) := by
      ring
    rw [mul_sub, mul_one, hc, Ring.mul_inverse_cancel _ hunitX, one_mul]
  rw [mCongrSeries_def, ht1, Finset.sum_congr rfl hterm]

end MainTheorems

end Papers.arxiv_1307_7390
