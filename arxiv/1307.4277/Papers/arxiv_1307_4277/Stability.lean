module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, "Characterization of
   derivations through their actions on certain elementary functions", arXiv:1307.4277 (v1),
   https://arxiv.org/abs/1307.4277. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.HyersUlam
public import PaperLib.Topology.Semicontinuity.Envelope
public import Papers.arxiv_1307_4277.ElementaryCharacterization

import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Hyers–Ulam Stability of Real Derivations Along Elementary Functions (Section 3)

This module formalizes Section 3 of `main.tex` (`arXiv:1307.4277v1`):
Theorem 5 (Hyers' stability theorem on `ℝ`), Theorem 6 (stability of derivations along all ten
elementary functions `a ^ x`, `cos`, `sin`, `cosh`, `sinh`, `log`, `arccos`, `arcsin`, `arcosh`,
`arsinh`), a compiling counterexample for the omitted `a ≠ 1` side condition in Theorem 6(a), and
intended-domain non-vacuity witnesses.

## Main declarations

- `Papers.«arxiv-1307.4277».hyers_theorem_real`:
  Theorem 5 (Hyers' stability theorem for approximately additive functions `f : ℝ → ℝ`).
- `Papers.«arxiv-1307.4277».theorem6_rpow`, `theorem6_cos`, `theorem6_sin`, `theorem6_cosh`,
  `theorem6_sinh`, `theorem6_log`, `theorem6_arccos`, `theorem6_arcsin`, `theorem6_arcosh`,
  `theorem6_arsinh`, and combined `Papers.«arxiv-1307.4277».theorem6`:
  Theorem 6 (stability of derivations along each of the ten elementary functions).
- `Papers.«arxiv-1307.4277».counterexample_theorem6_rpow_one`:
  counterexample showing that `a = 1` violates the stability conclusion of Theorem 6(a) for
  `ξ(x) = a ^ x`.
- `Papers.«arxiv-1307.4277».exists_nontrivial_witness_theorem6`:
  non-additive intended-domain witness satisfying all hypotheses of Theorem 6.

## Source correspondence

- `main.tex` (`arXiv:1307.4277v1`), Section 3:
  - Theorem 5 (unlabelled in source, lines 535–547, Hyers 1941): `hyers_theorem_real`.
  - Theorem 6 (unlabelled in source, lines 564–599, proof lines 600–636): `theorem6` and the ten
    per-function theorems `theorem6_rpow` through `theorem6_arsinh`.

## Formalization notes

- In Theorem 6(a) (Section 3 stability theorem, `ξ(x) = a ^ x`, line 579), the statement omits the
  positivity and non-degeneracy hypotheses `a > 0` and `a ≠ 1` (stated in the proof of
  Theorem 2(a), line 283). At `a = 1`, `counterexample_theorem6_rpow_one` refutes the unrestricted
  statement.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1307_4277

/-! ### Theorem 5: Hyers' Stability Theorem on `ℝ` -/

/-- **Theorem 5 (Hyers' Theorem on `ℝ`, `arXiv:1307.4277v1`, Hyers 1941).** If `f : ℝ → ℝ`
satisfies `|f (x + y) - f x - f y| ≤ ε` for all `x, y : ℝ` (which automatically forces `0 ≤ ε`),
then there exists an additive homomorphism `a : ℝ →+ ℝ` such that `|f x - a x| ≤ ε` for all
`x : ℝ`. -/
theorem hyers_theorem_real {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε) :
    ∃ a : ℝ →+ ℝ, ∀ x : ℝ, |f x - a x| ≤ ε := by
  have hnorm : ∀ x y : ℝ, ‖f (x + y) - f x - f y‖ ≤ ε := fun x y ↦ by
    simpa [Real.norm_eq_abs] using hf x y
  obtain ⟨A, hA_add, hA_bound, _⟩ := NormedSpace.hyers_ulam_stability_add hnorm
  have hA0 : A 0 = 0 := by
    have h0 := hA_add 0 0
    rw [add_zero] at h0
    linarith
  refine ⟨⟨⟨A, hA0⟩, hA_add⟩, fun x ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hA_bound x

/-! ### Stability Bridge Lemmas -/

private lemma isLocallyBoundedOn_congr {f g : ℝ → ℝ} {D : Set ℝ}
    (hf : IsLocallyBoundedOn f D) (hfg : EqOn f g D) : IsLocallyBoundedOn g D := by
  intro x hx
  obtain ⟨U, hU, M, hM⟩ := hf x hx
  exact ⟨U, hU, M, fun y hy ↦ by rw [← hfg hy.2]; exact hM y hy⟩

private lemma isLocallyBoundedOn_of_bdd {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ C) (D : Set ℝ) : IsLocallyBoundedOn f D :=
  isLocallyBoundedOn_real_iff.mpr fun _ _ ↦ ⟨univ, univ_mem, C, fun y _ ↦ hf y⟩

private lemma isLocallyBoundedOn_of_continuousOn {f : ℝ → ℝ} {D : Set ℝ}
    (hf : ContinuousOn f D) : IsLocallyBoundedOn f D := by
  rw [isLocallyBoundedOn_real_iff]
  intro x hx
  have hev := (hf x hx).eventually (Metric.ball_mem_nhds (f x) zero_lt_one)
  rw [nhdsWithin, eventually_inf_principal] at hev
  refine ⟨{y : ℝ | dist (f y) (f x) < 1 ∨ y ∉ D}, ?_, |f x| + 1, fun y hy ↦ ?_⟩
  · filter_upwards [hev] with y hy
    by_cases hyD : y ∈ D
    · exact Or.inl (hy hyD)
    · exact Or.inr hyD
  · rcases hy.1 with hfy | hnotD
    · rw [Real.dist_eq] at hfy
      have htri : |f y| ≤ |f y - f x| + |f x| := by
        simpa [sub_add_cancel] using abs_add_le (f y - f x) (f x)
      linarith
    · exact (hnotD hy.2).elim

private lemma isLocallyBoundedOn_sub_hyers {f : ℝ → ℝ} {a : ℝ →+ ℝ} {ε : ℝ}
    (hb : ∀ x : ℝ, |f x - a x| ≤ ε) {ξ : ℝ → ℝ} {D : Set ℝ}
    (hξ' : ContinuousOn (deriv ξ) D)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (ξ x) - deriv ξ x * f x) D) :
    IsLocallyBoundedOn (fun x ↦ a (ξ x) - deriv ξ x * a x) D := by
  let b : ℝ → ℝ := fun x ↦ f x - a x
  have hb_bdd : ∀ x : ℝ, |b x| ≤ ε := hb
  have hb_comp : IsLocallyBoundedOn (fun x ↦ b (ξ x)) D :=
    isLocallyBoundedOn_of_bdd (fun x ↦ hb_bdd (ξ x)) D
  have hb_mul : IsLocallyBoundedOn (fun x ↦ deriv ξ x * b x) D :=
    isLocallyBoundedOn_congr
      ((isLocallyBoundedOn_of_continuousOn hξ').smul (isLocallyBoundedOn_of_bdd hb_bdd D))
      fun _ _ ↦ smul_eq_mul _ _
  refine isLocallyBoundedOn_congr (hlb.sub (hb_comp.sub hb_mul)) fun x _ ↦ ?_
  simp only [Pi.sub_apply, b]
  ring

private lemma stability_of_characterization {ε : ℝ} {f ξ : ℝ → ℝ} {D : Set ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hξ' : ContinuousOn (deriv ξ) D)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (ξ x) - deriv ξ x * f x) D)
    (hchar : ∀ a : ℝ →+ ℝ, IsRegularOn (fun x ↦ a (ξ x) - deriv ξ x * a x) D →
      ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, a x = χ x + a 1 * x) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  obtain ⟨a, ha⟩ := hyers_theorem_real hf
  have hlb_a := isLocallyBoundedOn_sub_hyers ha hξ' hlb
  obtain ⟨χ, hχ⟩ := hchar a (IsRegularOn.of_isLocallyBoundedOn hlb_a)
  refine ⟨a 1, χ, fun x ↦ ?_⟩
  simpa [hχ x] using ha x

/-! ### Stability of Derivations Along the Ten Elementary Functions -/

/-- Stability of derivations along `ξ(x) = a ^ x` (`a > 0`, `a ≠ 1`). -/
theorem theorem6_rpow {ε : ℝ} {f : ℝ → ℝ} {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (a ^ x) - deriv (fun t : ℝ ↦ a ^ t) x * f x) univ) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv (fun t : ℝ ↦ a ^ t)) univ := by
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.log a * a ^ x) univ :=
      continuousOn_const.mul (Real.continuous_const_rpow ha_pos.ne').continuousOn
    exact hcont.congr fun x _ ↦ deriv_const_rpow_id ha_pos
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦
    theorem2_rpow ha_pos ha_ne hreg

/-- Stability of derivations along `ξ(x) = cos x`. -/
theorem theorem6_cos {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (Real.cos x) - deriv Real.cos x * f x) univ) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv Real.cos) univ :=
    Real.continuous_sin.neg.continuousOn.congr fun x _ ↦ (Real.hasDerivAt_cos x).deriv
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦ theorem2_cos hreg

/-- Stability of derivations along `ξ(x) = sin x`. -/
theorem theorem6_sin {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (Real.sin x) - deriv Real.sin x * f x) univ) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv Real.sin) univ :=
    Real.continuous_cos.continuousOn.congr fun x _ ↦ (Real.hasDerivAt_sin x).deriv
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦ theorem2_sin hreg

/-- Stability of derivations along `ξ(x) = cosh x`. -/
theorem theorem6_cosh {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (Real.cosh x) - deriv Real.cosh x * f x) univ) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv Real.cosh) univ :=
    Real.continuous_sinh.continuousOn.congr fun x _ ↦ (Real.hasDerivAt_cosh x).deriv
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦ theorem2_cosh hreg

/-- Stability of derivations along `ξ(x) = sinh x`. -/
theorem theorem6_sinh {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (Real.sinh x) - deriv Real.sinh x * f x) univ) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv Real.sinh) univ :=
    Real.continuous_cosh.continuousOn.congr fun x _ ↦ (Real.hasDerivAt_sinh x).deriv
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦ theorem2_sinh hreg

/-- Stability of derivations along `ξ(x) = log x` on `(0, ∞)`. -/
theorem theorem6_log {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (Real.log x) - deriv Real.log x * f x) (Ioi 0)) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv Real.log) (Ioi 0) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Ioi 0) :=
      continuousOn_id.inv₀ fun x hx ↦ hx.ne'
    exact hcont.congr fun x hx ↦ (Real.hasDerivAt_log hx.ne').deriv
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦ corollary4_log hreg

/-- Stability of derivations along `ξ(x) = arccos x` on `(-1, 1)`. -/
theorem theorem6_arccos {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (Real.arccos x) - deriv Real.arccos x * f x)
      (Ioo (-1) 1)) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv Real.arccos) (Ioo (-1) 1) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ -(1 / √(1 - x ^ 2))) (Ioo (-1) 1) := by
      refine (continuousOn_const.div ?_ fun x hx ↦ ?_).neg
      · exact (continuousOn_const.sub (continuousOn_pow 2)).sqrt
      · have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        exact (Real.sqrt_pos.mpr hpos).ne'
    exact hcont.congr fun x hx ↦ (Real.hasDerivAt_arccos (by linarith [hx.1])
      (by linarith [hx.2])).deriv
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦ corollary4_arccos hreg

/-- Stability of derivations along `ξ(x) = arcsin x` on `(-1, 1)`. -/
theorem theorem6_arcsin {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (Real.arcsin x) - deriv Real.arcsin x * f x)
      (Ioo (-1) 1)) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv Real.arcsin) (Ioo (-1) 1) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 / √(1 - x ^ 2)) (Ioo (-1) 1) := by
      refine continuousOn_const.div ?_ fun x hx ↦ ?_
      · exact (continuousOn_const.sub (continuousOn_pow 2)).sqrt
      · have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        exact (Real.sqrt_pos.mpr hpos).ne'
    exact hcont.congr fun x hx ↦ (Real.hasDerivAt_arcsin (by linarith [hx.1])
      (by linarith [hx.2])).deriv
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦ corollary4_arcsin hreg

/-- Stability of derivations along `ξ(x) = arcosh x` on `(1, ∞)`. -/
theorem theorem6_arcosh {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (Real.arcosh x) - deriv Real.arcosh x * f x) (Ioi 1)) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv Real.arcosh) (Ioi 1) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (√(x ^ 2 - 1))⁻¹) (Ioi 1) := by
      refine ((continuousOn_pow 2).sub continuousOn_const).sqrt.inv₀ fun x hx ↦ ?_
      have hpos : 0 < x ^ 2 - 1 := by nlinarith [show (1 : ℝ) < x from hx]
      exact (Real.sqrt_pos.mpr hpos).ne'
    exact hcont.congr fun x hx ↦ Real.deriv_arcosh hx
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦ corollary4_arcosh hreg

/-- Stability of derivations along `ξ(x) = arsinh x` on `ℝ`. -/
theorem theorem6_arsinh {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : IsLocallyBoundedOn (fun x ↦ f (Real.arsinh x) - deriv Real.arsinh x * f x) univ) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  have hderiv : ContinuousOn (deriv Real.arsinh) univ := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (√(1 + x ^ 2))⁻¹) univ := by
      refine (continuousOn_const.add (continuousOn_pow 2)).sqrt.inv₀ fun x _ ↦ ?_
      have hpos : 0 < 1 + x ^ 2 := by nlinarith
      exact (Real.sqrt_pos.mpr hpos).ne'
    exact hcont.congr fun x _ ↦ (Real.hasDerivAt_arsinh x).deriv
  exact stability_of_characterization hf hderiv hlb fun _ hreg ↦ corollary4_arsinh hreg

/-- **Theorem 6 (Stability of Real Derivations Along Elementary Functions, `arXiv:1307.4277v1`).**
Let `f : ℝ → ℝ` satisfy `|f (x + y) - f x - f y| ≤ ε` for all `x, y : ℝ` (so `0 ≤ ε`), and
suppose `x ↦ f (ξ x) - deriv ξ x * f x` is locally bounded on the domain of `ξ` for any of the ten
elementary functions `ξ` in cases (a)–(j) (with `a > 0`, `a ≠ 1` in case (a)). Then there exist
`l : ℝ` and a `ℚ`-derivation `χ : Derivation ℚ ℝ ℝ` such that `|f x - (χ x + l * x)| ≤ ε` for all
`x : ℝ`. -/
theorem theorem6 {ε : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε)
    (hlb : (∃ a : ℝ, 0 < a ∧ a ≠ 1 ∧
              IsLocallyBoundedOn
                (fun x ↦ f (a ^ x) - deriv (fun t : ℝ ↦ a ^ t) x * f x) univ) ∨
           IsLocallyBoundedOn (fun x ↦ f (Real.cos x) - deriv Real.cos x * f x) univ ∨
           IsLocallyBoundedOn (fun x ↦ f (Real.sin x) - deriv Real.sin x * f x) univ ∨
           IsLocallyBoundedOn (fun x ↦ f (Real.cosh x) - deriv Real.cosh x * f x) univ ∨
           IsLocallyBoundedOn (fun x ↦ f (Real.sinh x) - deriv Real.sinh x * f x) univ ∨
           IsLocallyBoundedOn (fun x ↦ f (Real.log x) - deriv Real.log x * f x) (Ioi 0) ∨
           IsLocallyBoundedOn
             (fun x ↦ f (Real.arccos x) - deriv Real.arccos x * f x) (Ioo (-1) 1) ∨
           IsLocallyBoundedOn
             (fun x ↦ f (Real.arcsin x) - deriv Real.arcsin x * f x) (Ioo (-1) 1) ∨
           IsLocallyBoundedOn
             (fun x ↦ f (Real.arcosh x) - deriv Real.arcosh x * f x) (Ioi 1) ∨
           IsLocallyBoundedOn (fun x ↦ f (Real.arsinh x) - deriv Real.arsinh x * f x) univ) :
    ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  rcases hlb with ⟨a, ha_pos, ha_ne, h⟩ | h | h | h | h | h | h | h | h | h
  · exact theorem6_rpow ha_pos ha_ne hf h
  · exact theorem6_cos hf h
  · exact theorem6_sin hf h
  · exact theorem6_cosh hf h
  · exact theorem6_sinh hf h
  · exact theorem6_log hf h
  · exact theorem6_arccos hf h
  · exact theorem6_arcsin hf h
  · exact theorem6_arcosh hf h
  · exact theorem6_arsinh hf h

/-! ### Sharpness Counterexample (`a = 1`) and Intended-Domain Non-Vacuity Witnesses -/

/-- **Counterexample for `a = 1` in Theorem 6(a) (Section 3 Stability Theorem).** For every `ε ≥ 0`,
there exists an additive function `f : ℝ → ℝ` satisfying `|f (x + y) - f x - f y| ≤ ε` and local
boundedness of `x ↦ f (1 ^ x) - deriv (fun t ↦ 1 ^ t) x * f x` on `ℝ`, which is not within `ε` of
any `χ + l • id` with `χ : Derivation ℚ ℝ ℝ`. -/
theorem counterexample_theorem6_rpow_one {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ f : ℝ → ℝ,
      (∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε) ∧
      IsLocallyBoundedOn
        (fun x ↦ f ((1 : ℝ) ^ x) - deriv (fun t : ℝ ↦ (1 : ℝ) ^ t) x * f x) univ ∧
      ¬ ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  obtain ⟨d, hd1, _, hd_not⟩ := Real.exists_addMonoidHom_not_pow_two_eq
  refine ⟨d, ?_, ?_, ?_⟩
  · intro x y
    rw [map_add]
    simpa using hε
  · have hconst : EqOn (fun _ : ℝ ↦ (0 : ℝ))
        (fun x ↦ d ((1 : ℝ) ^ x) - deriv (fun t : ℝ ↦ (1 : ℝ) ^ t) x * d x) univ := by
      intro x _
      simp [hd1]
    exact isLocallyBoundedOn_congr (isLocallyBoundedOn_const (0 : ℝ) univ) hconst
  · rintro ⟨l, χ, hbound⟩
    let A : ℝ → ℝ := fun x ↦ d x - (χ x + l * x)
    have hA_add : ∀ x y : ℝ, A (x + y) = A x + A y := fun x y ↦ by
      dsimp [A]
      rw [map_add, map_add]
      ring
    have hA_zero : A = 0 := NormedSpace.eq_zero_of_add_of_norm_le hA_add
      ⟨ε, fun x ↦ by simpa [A, Real.norm_eq_abs] using hbound x⟩
    have hd_eq : ∀ x : ℝ, d x = χ x + l * x := fun x ↦ by
      have hx : A x = 0 := congrFun hA_zero x
      dsimp [A] at hx
      linarith
    have hl : l = 0 := by
      have h1 := hd_eq 1
      rw [hd1, χ.map_one_eq_zero, zero_add, mul_one] at h1
      exact h1.symm
    have hd_der : Real.IsAdditiveDerivation d :=
      (Real.isAdditiveDerivation_iff_exists_derivation d).mpr
        ⟨χ, fun x ↦ by rw [hd_eq x, hl, zero_mul, add_zero]⟩
    exact hd_not hd_der

/-- **Intended-Domain Non-Vacuity Witness for Theorem 6.** For every `ε > 0`, the non-additive,
non-linear function `f(x) = 2 * x + (ε / 3) * sin x` satisfies approximate additivity with bound
`ε`, local boundedness of `x ↦ f (cos x) - deriv cos x * f x` on `ℝ`, and the stability conclusion
with `l = 2` and `χ = 0`. -/
theorem exists_nontrivial_witness_theorem6 {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ,
      (∃ x y : ℝ, f (x + y) ≠ f x + f y) ∧
      (∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε) ∧
      IsLocallyBoundedOn (fun x ↦ f (Real.cos x) - deriv Real.cos x * f x) univ ∧
      ∃ l : ℝ, ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, |f x - (χ x + l * x)| ≤ ε := by
  let f : ℝ → ℝ := fun x ↦ 2 * x + (ε / 3) * Real.sin x
  have hnot_add : ∃ x y : ℝ, f (x + y) ≠ f x + f y := by
    refine ⟨Real.pi / 2, Real.pi / 2, ?_⟩
    dsimp [f]
    rw [add_halves, Real.sin_pi, Real.sin_pi_div_two]
    linarith
  have happ : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε := fun x y ↦ by
    have hrewrite :
        f (x + y) - f x - f y =
          (ε / 3) * (Real.sin (x + y) - Real.sin x - Real.sin y) := by
      dsimp [f]; ring
    rw [hrewrite, abs_mul, abs_of_pos (by linarith : 0 < ε / 3)]
    have htri : |Real.sin (x + y) - Real.sin x - Real.sin y| ≤ 3 := by
      calc |Real.sin (x + y) - Real.sin x - Real.sin y|
          ≤ |Real.sin (x + y) - Real.sin x| + |Real.sin y| := abs_sub _ _
        _ ≤ (|Real.sin (x + y)| + |Real.sin x|) + |Real.sin y| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (1 + 1) + 1 :=
            add_le_add (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
              (Real.abs_sin_le_one _)
        _ = 3 := by norm_num
    nlinarith
  have hlb : IsLocallyBoundedOn (fun x ↦ f (Real.cos x) - deriv Real.cos x * f x) univ := by
    have hf_cont : Continuous f :=
      (continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_sin)
    have hcont : ContinuousOn (fun x ↦ f (Real.cos x) + Real.sin x * f x) univ :=
      ((hf_cont.comp Real.continuous_cos).add (Real.continuous_sin.mul hf_cont)).continuousOn
    refine isLocallyBoundedOn_congr (isLocallyBoundedOn_of_continuousOn hcont) fun x _ ↦ ?_
    rw [(Real.hasDerivAt_cos x).deriv]
    ring
  exact ⟨f, hnot_add, happ, hlb, theorem6_cos happ hlb⟩

end Papers.arxiv_1307_4277
