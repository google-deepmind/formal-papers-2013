module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, Takao Komatsu,
   "Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials", arXiv:1312.7171 (v1),
   https://arxiv.org/abs/1312.7171. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.PolyBernoulli
public import PaperLib.RingTheory.PowerSeries.Polylog
public import PaperLib.RingTheory.PowerSeries.Umbral

import Mathlib.Algebra.Polynomial.Eval.Coeff
import TauCeti.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.SubstInv

/-!
# Definitions, Generating Series, and Sheffer Sequences for Barnes Mixed-Type Polynomials

This module defines the generating power series, polynomial sequences, and number sequences studied
in *Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials* (`arXiv:1312.7171v1`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers over an arbitrary field $K$
of characteristic zero (`[Field K] [Algebra ℚ K]`):
- poly-Bernoulli polynomials `polyBernoulli K k n` and numbers `polyBernoulliNum K k n`
  for $k \in \mathbb{Z}$;
- Barnes' multiple Bernoulli polynomials `barnesBernoulli a ha n` and numbers
  `barnesBernoulliNum a ha n`;
- Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials
  `barnesPolyBernoulli a ha k n` and numbers `barnesPolyBernoulliNum a ha k n`;
- higher-order Frobenius-Euler polynomials `frobeniusEuler lam hlam s n`;
- higher-order Bernoulli polynomials `higherOrderBernoulli K s n`.

## Main declarations

- `Papers.«arxiv-1312.7171».isShefferSeq_iff_generating_series`: generating-function
  characterization of Sheffer sequences.
- `Papers.«arxiv-1312.7171».appellSeq_mul`, `Papers.«arxiv-1312.7171».umbralOp_appellSeq`,
  `Papers.«arxiv-1312.7171».derivative_appellSeq`: algebraic API for Appell sequences.
- `Papers.«arxiv-1312.7171».polyBernoulli`, `Papers.«arxiv-1312.7171».polyBernoulliNum`,
  `Papers.«arxiv-1312.7171».polyBernoulli_eq_sum_binomial_diff`,
  `Papers.«arxiv-1312.7171».polyBernoulli_eq_sum_stirlingSecond`: poly-Bernoulli polynomials and
  their finite-difference and Stirling expansions.
- `Papers.«arxiv-1312.7171».barnesBernoulli`, `Papers.«arxiv-1312.7171».barnesBernoulliNum`:
  Barnes' multiple Bernoulli polynomials and numbers.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli`,
  `Papers.«arxiv-1312.7171».barnesPolyBernoulliNum`,
  `Papers.«arxiv-1312.7171».isShefferSeq_barnesPolyBernoulli`: Barnes' multiple Bernoulli and
  poly-Bernoulli mixed-type polynomials and Sheffer characterization.
- `Papers.«arxiv-1312.7171».frobeniusEuler`, `Papers.«arxiv-1312.7171».isShefferSeq_frobeniusEuler`:
  higher-order Frobenius-Euler polynomials.
- `Papers.«arxiv-1312.7171».higherOrderBernoulli`,
  `Papers.«arxiv-1312.7171».isShefferSeq_higherOrderBernoulli`: higher-order Bernoulli polynomials.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1312.7171v1`), Section 1
(Eqs. (1)–(3)), Section 2 (Lemma 1), and the opening of Section 3 (Eqs. (14)–(19)), plus cited
`[KKL]` expansions used in Theorem 1 (`main.tex:289`, `305`) and definitions in Subsections
3.8–3.9.

## Formalization notes

None in this module (the summation-limit adjustment in Theorem 1, Eq. (22) is formalized in
`ExplicitIdentities.lean`).
-/

public section

open Finset PowerSeries PaperLib.PowerSeries PaperLib.PowerSeries.Umbral
open scoped Polynomial

namespace Papers.arxiv_1312_7171

section AppellAndShefferHelpers

/-- Applying `umbralOp R f` to an Appell polynomial `appellSeq g n` produces
`appellSeq (f * g) n`. -/
theorem umbralOp_appellSeq {R : Type*} [CommRing R] (f g : R⟦X⟧) (n : ℕ) :
    umbralOp R f (appellSeq g n) = appellSeq (f * g) n := by
  rw [appellSeq_eq_umbralOp, appellSeq_eq_umbralOp, map_mul, Module.End.mul_eq_comp,
    LinearMap.comp_apply]

/-- Product convolution formula for Appell sequences:
`appellSeq (f * g) n = ∑ l=0..n, binom(n, l) * (appellSeq f (n - l)).eval 0 • appellSeq g l`. -/
theorem appellSeq_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) (n : ℕ) :
    appellSeq (f * g) n =
      ∑ l ∈ range (n + 1),
        ((n.choose l : R) * (appellSeq f (n - l)).eval 0) • appellSeq g l := by
  rw [mul_comm, ← umbralOp_appellSeq, appellSeq_def f n, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, eval_appellSeq_zero, ← appellSeq_eq_umbralOp]
  ring_nf

/-- The Appell sequence of `1` is the monomial basis `n ↦ Polynomial.X ^ n`. -/
theorem appellSeq_one {R : Type*} [CommRing R] (n : ℕ) :
    appellSeq (1 : R⟦X⟧) n = Polynomial.X ^ n := by
  rw [appellSeq_eq_umbralOp, map_one, Module.End.one_eq_id, LinearMap.id_apply]

/-- The monomial basis `n ↦ Polynomial.X ^ n` is the Sheffer sequence for `(1, X)`. -/
theorem isShefferSeq_X_pow {R : Type*} [CommRing R] [Nontrivial R] :
    IsShefferSeq (1 : R⟦X⟧) PowerSeries.X (fun n ↦ (Polynomial.X : R[X]) ^ n) := by
  have happ : appellSeq (1 : R⟦X⟧) = fun n ↦ (Polynomial.X : R[X]) ^ n := funext appellSeq_one
  rw [← happ]
  exact isShefferSeq_appellSeq (g := (1 : R⟦X⟧)) (gInv := 1) (mul_one 1)

/-- Formal derivative identity `(appellSeq gInv n).derivative = n • appellSeq gInv (n - 1)`
valid for all Appell sequences. -/
theorem derivative_appellSeq {R : Type*} [CommRing R] (gInv : R⟦X⟧) (n : ℕ) :
    Polynomial.derivative (appellSeq gInv n) = (n : R) • appellSeq gInv (n - 1) := by
  rw [← umbralOp_X, umbralOp_appellSeq, mul_comm PowerSeries.X gInv, ← umbralOp_appellSeq,
    appellSeq_eq_umbralOp PowerSeries.X n, umbralOp_X]
  cases n with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_X_pow, ← Polynomial.smul_eq_C_mul, map_smul,
      ← appellSeq_eq_umbralOp, Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul]

/-- Generating-function characterization of Sheffer sequences: `s` is Sheffer for `(g, f)` if and
only if `(g⁻¹ ∘ f⁻¹)(t) * exp(y * f⁻¹(t)) = ∑_{k ≥ 0} s_k(y) t^k / k!` for all `y : K`. -/
theorem isShefferSeq_iff_generating_series {K : Type*} [Field K] [Algebra ℚ K]
    {g f : K⟦X⟧} (hg : IsInvertibleSeries g) (hf : IsDeltaSeries f) (s : ℕ → K[X]) :
    IsShefferSeq g f s ↔
      ∀ y : K, (Ring.inverse g).subst (f.substInvOfIsUnit hf.2) *
          (exp K).subst (PowerSeries.C y * f.substInvOfIsUnit hf.2) =
        mk fun k ↦ algebraMap ℚ K (1 / (k.factorial : ℚ)) * (s k).eval y := by
  have hgInv : g * Ring.inverse g = 1 :=
    Ring.mul_inverse_cancel g (isUnit_iff_constantCoeff.mpr (isInvertibleSeries_def g ▸ hg))
  have hfInv0 : constantCoeff (f.substInvOfIsUnit hf.2) = 0 :=
    constantCoeff_substInvOfIsUnit f hf.2
  have hfInv : f.subst (f.substInvOfIsUnit hf.2) = PowerSeries.X :=
    subst_substInvOfIsUnit_right f hf.1 hf.2
  exact isShefferSeq_iff_generating hgInv hfInv0 hfInv s

end AppellAndShefferHelpers

section FieldHelpers

private lemma algebraMap_rat_zpow {K : Type*} [Field K] [Algebra ℚ K] (q : ℚ) (k : ℤ) :
    algebraMap ℚ K (q ^ k) = (algebraMap ℚ K q) ^ k :=
  map_zpow₀ (algebraMap ℚ K) q k

private lemma unit_inv_eq_inv {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    ((Ne.isUnit hx).unit⁻¹ : K) = x⁻¹ := by
  simp [IsUnit.unit_spec]

/-- Appends `1` to a nowhere-zero `Fin r → K` tuple while preserving nonvanishing of all
entries. -/
theorem ne_zero_snoc_one {K : Type*} [Field K] {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) :
    ∀ j : Fin (r + 1), (Fin.snoc a (1 : K) : Fin (r + 1) → K) j ≠ 0 := by
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · simpa using ha i

end FieldHelpers

section PolyBernoulli

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- Generating series $\mathrm{Li}_k(1 - e^{-t}) / (1 - e^{-t}) \in K\llbracket t \rrbracket$
for the poly-Bernoulli polynomials of integer index $k \in \mathbb{Z}$. -/
noncomputable def polyBernoulliSeries (k : ℤ) : K⟦X⟧ :=
  (polylogDivX K k).subst (1 - evalNegHom (exp K))

/-- Companion invertible series $(1 - e^{-t}) / \mathrm{Li}_k(1 - e^{-t}) \in
K\llbracket t \rrbracket$ whose reciprocal is `polyBernoulliSeries K k`. -/
noncomputable def polyBernoulliDualSeries (k : ℤ) : K⟦X⟧ :=
  ↑(isUnit_polylogDivX_subst (R := K) k).unit⁻¹

/-- The $n$-th poly-Bernoulli polynomial $B_n^{(k)}(X) \in K[X]$ for $k \in \mathbb{Z}$. -/
noncomputable def polyBernoulli (k : ℤ) (n : ℕ) : K[X] :=
  appellSeq (polyBernoulliSeries K k) n

/-- The $n$-th poly-Bernoulli number $B_n^{(k)} = B_n^{(k)}(0) \in K$ for $k \in \mathbb{Z}$. -/
noncomputable def polyBernoulliNum (k : ℤ) (n : ℕ) : K :=
  (polyBernoulli K k n).eval 0

variable {K}

/-- Definitional unfolding of `polyBernoulliSeries`. -/
theorem polyBernoulliSeries_def (k : ℤ) :
    polyBernoulliSeries K k = (polylogDivX K k).subst (1 - evalNegHom (exp K)) := by
  rw [polyBernoulliSeries]

/-- Definitional unfolding of `polyBernoulli`. -/
theorem polyBernoulli_def (k : ℤ) (n : ℕ) :
    polyBernoulli K k n = appellSeq (polyBernoulliSeries K k) n := by
  rw [polyBernoulli]

/-- Definitional unfolding of `polyBernoulliNum`. -/
theorem polyBernoulliNum_def (k : ℤ) (n : ℕ) :
    polyBernoulliNum K k n = (polyBernoulli K k n).eval 0 := by
  rw [polyBernoulliNum]

@[simp]
theorem constantCoeff_polyBernoulliSeries (k : ℤ) :
    constantCoeff (polyBernoulliSeries K k) = 1 := by
  rw [polyBernoulliSeries_def, constantCoeff_polylogDivX_subst]

/-- Multiplicative inverse relation between `polyBernoulliDualSeries K k` and
`polyBernoulliSeries K k`. -/
theorem polyBernoulliDualSeries_mul_polyBernoulliSeries (k : ℤ) :
    polyBernoulliDualSeries K k * polyBernoulliSeries K k = 1 := by
  rw [polyBernoulliDualSeries, polyBernoulliSeries_def]
  have hspec := (isUnit_polylogDivX_subst (R := K) k).unit_spec
  conv_lhs => rhs; rw [← hspec]
  exact_mod_cast Units.inv_mul (isUnit_polylogDivX_subst (R := K) k).unit

/-- Commuted multiplicative inverse relation between `polyBernoulliSeries K k` and
`polyBernoulliDualSeries K k`. -/
theorem polyBernoulliSeries_mul_polyBernoulliDualSeries (k : ℤ) :
    polyBernoulliSeries K k * polyBernoulliDualSeries K k = 1 := by
  rw [mul_comm, polyBernoulliDualSeries_mul_polyBernoulliSeries]

/-- Invertibility of `polyBernoulliDualSeries K k` in the umbral algebra. -/
theorem isInvertibleSeries_polyBernoulliDualSeries (k : ℤ) :
    IsInvertibleSeries (polyBernoulliDualSeries K k) :=
  (isInvertibleSeries_def _).mpr <| isUnit_iff_constantCoeff.mp <|
    .of_mul_eq_one _ (polyBernoulliDualSeries_mul_polyBernoulliSeries k)

/-- Coefficient formula `[X^n] polyBernoulliSeries K k = B_n^{(k)} / n!`. -/
theorem coeff_polyBernoulliSeries (k : ℤ) (n : ℕ) :
    coeff n (polyBernoulliSeries K k) =
      algebraMap ℚ K (1 / (n.factorial : ℚ)) * polyBernoulliNum K k n := by
  rw [polyBernoulliNum_def, polyBernoulli_def, eval_appellSeq_zero, ← mul_assoc,
    ← map_natCast (algebraMap ℚ K) n.factorial, ← map_mul,
    one_div_mul_cancel (by positivity : (n.factorial : ℚ) ≠ 0), map_one, one_mul]

/-- The poly-Bernoulli polynomial sequence `polyBernoulli K k` is Appell (Sheffer for
`(polyBernoulliDualSeries K k, X)`). -/
theorem isShefferSeq_polyBernoulli (k : ℤ) :
    IsShefferSeq (polyBernoulliDualSeries K k) PowerSeries.X (polyBernoulli K k) := by
  have hfun : polyBernoulli K k = appellSeq (polyBernoulliSeries K k) :=
    funext (polyBernoulli_def k)
  rw [hfun]
  exact isShefferSeq_appellSeq (polyBernoulliDualSeries_mul_polyBernoulliSeries (K := K) k)

/-- Exponential generating function identity for `polyBernoulli K k`. -/
theorem generating_polyBernoulli (k : ℤ) (x : K) :
    polyBernoulliSeries K k * rescale x (exp K) =
      mk fun n ↦ algebraMap ℚ K (1 / (n.factorial : ℚ)) * (polyBernoulli K k n).eval x := by
  simpa only [polyBernoulli_def] using generating_appellSeq (polyBernoulliSeries K k) x

/-- Derivative identity `(polyBernoulli K k n).derivative = n • polyBernoulli K k (n - 1)`. -/
theorem derivative_polyBernoulli (k : ℤ) (n : ℕ) :
    Polynomial.derivative (polyBernoulli K k n) = (n : K) • polyBernoulli K k (n - 1) := by
  simpa only [polyBernoulli_def] using derivative_appellSeq (polyBernoulliSeries K k) n

/-- For `k : ℕ`, `polyBernoulliNum K (k : ℤ) n` agrees with `Bernoulli.polyBernoulli k n`. -/
@[simp]
theorem polyBernoulliNum_natCast (k n : ℕ) :
    polyBernoulliNum K (k : ℤ) n = algebraMap ℚ K (Bernoulli.polyBernoulli k n) := by
  rw [polyBernoulliNum_def, polyBernoulli_def, eval_appellSeq_zero, polyBernoulliSeries_def,
    coeff_polylogDivX_subst_natCast, ← map_natCast (algebraMap ℚ K) n.factorial, ← map_mul]
  congr 1
  have hne : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- For `k : ℕ`, `polyBernoulli K (k : ℤ) n` agrees with `Polynomial.polyBernoulli k n`. -/
@[simp]
theorem polyBernoulli_natCast (k n : ℕ) :
    polyBernoulli K (k : ℤ) n = (Polynomial.polyBernoulli k n).map (algebraMap ℚ K) := by
  rw [polyBernoulli_def, appellSeq_def, Polynomial.polyBernoulli_def, Polynomial.map_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hjn, Polynomial.map_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← eval_appellSeq_zero, ← polyBernoulli_def,
    ← polyBernoulliNum_def, polyBernoulliNum_natCast, Nat.choose_symm hjn]
  simp only [← map_natCast (algebraMap ℚ K), ← map_mul]

/-- Cited binomial finite-difference expansion for poly-Bernoulli polynomials over any field `K`
of characteristic zero:
$B_n^{(k)}(X) = \sum_{m=0}^n (m + 1)^{-k} \sum_{j=0}^m (-1)^j \binom{m}{j} (X - j)^n$. -/
theorem polyBernoulli_eq_sum_binomial_diff (k : ℤ) (n : ℕ) :
    polyBernoulli K k n =
      ∑ m ∈ range (n + 1),
        ((m + 1 : K) ^ (-k)) •
          ∑ j ∈ range (m + 1),
            ((-1 : K) ^ j * (m.choose j : K)) • (Polynomial.X - Polynomial.C (j : K)) ^ n := by
  have hchar : CharZero K :=
    ⟨fun m p h ↦ Nat.cast_injective ((algebraMap ℚ K).injective (by simpa using h))⟩
  have hinf : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine Polynomial.funext fun x ↦ ?_
  have hgen := generating_polyBernoulli (K := K) k x
  have hcoeff := congrArg (fun φ ↦ (n.factorial : K) * coeff n φ) hgen
  rw [coeff_mk, ← mul_assoc, ← map_natCast (algebraMap ℚ K) n.factorial, ← map_mul,
    mul_one_div_cancel (by positivity : (n.factorial : ℚ) ≠ 0), map_one, one_mul,
    map_natCast] at hcoeff
  rw [polyBernoulliSeries_def, coeff_polylogDivX_subst_mul_rescale_exp] at hcoeff
  rw [← hcoeff]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [algebraMap_rat_zpow (m + 1 : ℚ) (-k)]
  simp only [map_add, map_natCast, map_one, mul_assoc]

/-- Stirling expansion for poly-Bernoulli numbers:
$B_n^{(k)} = \sum_{m=0}^n (-1)^{n-m} m!\, (m+1)^{-k} S_2(n, m)$. -/
theorem polyBernoulliNum_eq_sum_stirlingSecond (k : ℤ) (n : ℕ) :
    polyBernoulliNum K k n =
      ∑ m ∈ range (n + 1),
        (-1 : K) ^ (n - m) * (m.factorial : K) * ((m + 1 : K) ^ (-k)) *
          (Nat.stirlingSecond n m : K) := by
  rw [polyBernoulliNum_def, polyBernoulli_def, eval_appellSeq_zero, polyBernoulliSeries_def,
    coeff_polylogDivX_subst, ← map_natCast (algebraMap ℚ K) n.factorial, ← map_mul]
  have hcancel : (n.factorial : ℚ) *
      ((∑ m ∈ range (n + 1),
        (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) *
          (m + 1 : ℚ) ^ (-k)) / (n.factorial : ℚ)) =
      ∑ m ∈ range (n + 1),
        (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) * (m + 1 : ℚ) ^ (-k) *
          (Nat.stirlingSecond n m : ℚ) := by
    have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hfac]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hcancel, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [algebraMap_rat_zpow]
  simp only [map_add, map_natCast, map_one]

/-- Cited Stirling-monomial expansion for poly-Bernoulli polynomials:
$B_n^{(k)}(X) = \sum_{j=0}^n \bigl(\sum_{m=0}^{n-j} (-1)^{n-m-j} (m+1)^{-k} \binom{n}{j}
m!\, S_2(n - j, m)\bigr) X^j$. -/
theorem polyBernoulli_eq_sum_stirlingSecond (k : ℤ) (n : ℕ) :
    polyBernoulli K k n =
      ∑ j ∈ range (n + 1),
        (∑ m ∈ range (n - j + 1),
          (-1 : K) ^ (n - m - j) * ((m + 1 : K) ^ (-k)) * (n.choose j : K) *
            (m.factorial : K) * (Nat.stirlingSecond (n - j) m : K)) •
          Polynomial.X ^ j := by
  rw [polyBernoulli_def, appellSeq_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, mul_assoc, ← eval_appellSeq_zero, ← polyBernoulli_def,
    ← polyBernoulliNum_def, polyBernoulliNum_eq_sum_stirlingSecond, Finset.mul_sum]
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n - j := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [show n - j - m = n - m - j by omega]
  ring

end PolyBernoulli

section BarnesAndMixed

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Generating series $\prod_{j=1}^r \frac{t}{e^{a_j t} - 1} \in K\llbracket t \rrbracket$
for Barnes' multiple Bernoulli polynomials, guarded on nowhere-zero parameters `a`. -/
noncomputable def barnesSeries {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) : K⟦X⟧ :=
  ∏ j : Fin r,
    PowerSeries.C ((Ne.isUnit (ha j)).unit⁻¹ : K) * rescale (a j) (bernoulliPowerSeries K)

/-- Companion invertible series $\prod_{j=1}^r \frac{e^{a_j t} - 1}{t} \in
K\llbracket t \rrbracket$. -/
noncomputable def barnesDualSeries {r : ℕ} (a : Fin r → K) : K⟦X⟧ :=
  ∏ j : Fin r, PowerSeries.C (a j) * rescale (a j) (dividedExp K)

/-- Barnes' multiple Bernoulli polynomials $B_n(X \mid a_1, \dots, a_r) \in K[X]$. -/
noncomputable def barnesBernoulli {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (n : ℕ) : K[X] :=
  appellSeq (barnesSeries a ha) n

/-- Barnes' multiple Bernoulli numbers $B_n(a_1, \dots, a_r) = B_n(0 \mid a_1, \dots, a_r) \in K$.
-/
noncomputable def barnesBernoulliNum {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (n : ℕ) : K :=
  (barnesBernoulli a ha n).eval 0

/-- Generating series $\bigl(\prod_{j=1}^r \frac{t}{e^{a_j t} - 1}\bigr)
\frac{\mathrm{Li}_k(1 - e^{-t})}{1 - e^{-t}}$ for the mixed-type polynomials. -/
noncomputable def barnesPolyBernoulliSeries {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0)
    (k : ℤ) : K⟦X⟧ :=
  barnesSeries a ha * polyBernoulliSeries K k

/-- Companion invertible series $\bigl(\prod_{j=1}^r \frac{e^{a_j t} - 1}{t}\bigr)
\frac{1 - e^{-t}}{\mathrm{Li}_k(1 - e^{-t})}$. -/
noncomputable def barnesPolyBernoulliDualSeries {r : ℕ} (a : Fin r → K) (k : ℤ) : K⟦X⟧ :=
  barnesDualSeries a * polyBernoulliDualSeries K k

/-- Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials
$S_n^{(r, k)}(X \mid a_1, \dots, a_r) \in K[X]$. -/
noncomputable def barnesPolyBernoulli {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ)
    (n : ℕ) : K[X] :=
  appellSeq (barnesPolyBernoulliSeries a ha k) n

/-- Barnes' multiple Bernoulli and poly-Bernoulli mixed-type numbers
$S_n^{(r, k)}(a_1, \dots, a_r) = S_n^{(r, k)}(0 \mid a_1, \dots, a_r) \in K$. -/
noncomputable def barnesPolyBernoulliNum {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ)
    (n : ℕ) : K :=
  (barnesPolyBernoulli a ha k n).eval 0

/-- Definitional unfolding of `barnesSeries`. -/
theorem barnesSeries_def {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) :
    barnesSeries a ha =
      ∏ j : Fin r, PowerSeries.C (a j)⁻¹ * rescale (a j) (bernoulliPowerSeries K) := by
  rw [barnesSeries]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [unit_inv_eq_inv (ha j)]

/-- Definitional unfolding of `barnesDualSeries`. -/
theorem barnesDualSeries_def {r : ℕ} (a : Fin r → K) :
    barnesDualSeries a = ∏ j : Fin r, PowerSeries.C (a j) * rescale (a j) (dividedExp K) := by
  rw [barnesDualSeries]

/-- Bridge to `PowerSeries.felGenSeries`:
`barnesDualSeries a = C (∏ j, a j) * felGenSeries a`. -/
theorem barnesDualSeries_eq_C_mul_felGenSeries {r : ℕ} (a : Fin r → K) :
    barnesDualSeries a = PowerSeries.C (∏ j : Fin r, a j) * felGenSeries a := by
  rw [barnesDualSeries_def, felGenSeries_def, Finset.prod_mul_distrib, map_prod]

/-- Definitional unfolding of `barnesBernoulli`. -/
theorem barnesBernoulli_def {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    barnesBernoulli a ha n = appellSeq (barnesSeries a ha) n := by
  rw [barnesBernoulli]

/-- Definitional unfolding of `barnesBernoulliNum`. -/
theorem barnesBernoulliNum_def {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    barnesBernoulliNum a ha n = (barnesBernoulli a ha n).eval 0 := by
  rw [barnesBernoulliNum]

/-- Definitional unfolding of `barnesPolyBernoulliSeries`. -/
theorem barnesPolyBernoulliSeries_def {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) :
    barnesPolyBernoulliSeries a ha k = barnesSeries a ha * polyBernoulliSeries K k := by
  rw [barnesPolyBernoulliSeries]

/-- Definitional unfolding of `barnesPolyBernoulliDualSeries`. -/
theorem barnesPolyBernoulliDualSeries_def {r : ℕ} (a : Fin r → K) (k : ℤ) :
    barnesPolyBernoulliDualSeries a k = barnesDualSeries a * polyBernoulliDualSeries K k := by
  rw [barnesPolyBernoulliDualSeries]

/-- Definitional unfolding of `barnesPolyBernoulli`. -/
theorem barnesPolyBernoulli_def {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    barnesPolyBernoulli a ha k n = appellSeq (barnesPolyBernoulliSeries a ha k) n := by
  rw [barnesPolyBernoulli]

/-- Definitional unfolding of `barnesPolyBernoulliNum`. -/
theorem barnesPolyBernoulliNum_def {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    barnesPolyBernoulliNum a ha k n = (barnesPolyBernoulli a ha k n).eval 0 := by
  rw [barnesPolyBernoulliNum]

@[simp]
theorem constantCoeff_barnesSeries {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) :
    constantCoeff (barnesSeries a ha) = ∏ j : Fin r, (a j)⁻¹ := by
  rw [barnesSeries_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_mul, constantCoeff_C, constantCoeff_rescale,
    ← coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries, coeff_mk, bernoulli_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one]

/-- Multiplicative inverse relation between `barnesDualSeries a` and `barnesSeries a ha`. -/
theorem barnesDualSeries_mul_barnesSeries {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) :
    barnesDualSeries a * barnesSeries a ha = 1 := by
  rw [barnesDualSeries_def, barnesSeries_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  calc
    (PowerSeries.C (a j) * rescale (a j) (dividedExp K)) *
        (PowerSeries.C (a j)⁻¹ * rescale (a j) (bernoulliPowerSeries K))
        = PowerSeries.C (a j * (a j)⁻¹) *
            rescale (a j) (dividedExp K * bernoulliPowerSeries K) := by
          rw [map_mul, map_mul]
          ring
    _ = 1 := by
          rw [mul_inv_cancel₀ (ha j), dividedExp_mul_bernoulliPowerSeries, map_one, map_one,
            mul_one]

/-- Commuted multiplicative inverse relation between `barnesSeries a ha` and
`barnesDualSeries a`. -/
theorem barnesSeries_mul_barnesDualSeries {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) :
    barnesSeries a ha * barnesDualSeries a = 1 := by
  rw [mul_comm, barnesDualSeries_mul_barnesSeries]

/-- Invertibility of `barnesDualSeries a` whenever all `a j ≠ 0`. -/
theorem isInvertibleSeries_barnesDualSeries {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) :
    IsInvertibleSeries (barnesDualSeries a) :=
  (isInvertibleSeries_def _).mpr <| isUnit_iff_constantCoeff.mp <|
    .of_mul_eq_one _ (barnesDualSeries_mul_barnesSeries a ha)

/-- Multiplicative inverse relation between `barnesPolyBernoulliDualSeries a k` and
`barnesPolyBernoulliSeries a ha k`. -/
theorem barnesPolyBernoulliDualSeries_mul_barnesPolyBernoulliSeries {r : ℕ} (a : Fin r → K)
    (ha : ∀ j, a j ≠ 0) (k : ℤ) :
    barnesPolyBernoulliDualSeries a k * barnesPolyBernoulliSeries a ha k = 1 := by
  rw [barnesPolyBernoulliDualSeries_def, barnesPolyBernoulliSeries_def]
  calc
    (barnesDualSeries a * polyBernoulliDualSeries K k) *
        (barnesSeries a ha * polyBernoulliSeries K k)
        = (barnesDualSeries a * barnesSeries a ha) *
            (polyBernoulliDualSeries K k * polyBernoulliSeries K k) := by ring
    _ = 1 := by
          rw [barnesDualSeries_mul_barnesSeries, polyBernoulliDualSeries_mul_polyBernoulliSeries,
            mul_one]

/-- Commuted multiplicative inverse relation between `barnesPolyBernoulliSeries a ha k` and
`barnesPolyBernoulliDualSeries a k`. -/
theorem barnesPolyBernoulliSeries_mul_barnesPolyBernoulliDualSeries {r : ℕ} (a : Fin r → K)
    (ha : ∀ j, a j ≠ 0) (k : ℤ) :
    barnesPolyBernoulliSeries a ha k * barnesPolyBernoulliDualSeries a k = 1 := by
  rw [mul_comm, barnesPolyBernoulliDualSeries_mul_barnesPolyBernoulliSeries]

/-- Invertibility of `barnesPolyBernoulliDualSeries a k` whenever all `a j ≠ 0`. -/
theorem isInvertibleSeries_barnesPolyBernoulliDualSeries {r : ℕ} (a : Fin r → K)
    (ha : ∀ j, a j ≠ 0) (k : ℤ) :
    IsInvertibleSeries (barnesPolyBernoulliDualSeries a k) :=
  (isInvertibleSeries_def _).mpr <| isUnit_iff_constantCoeff.mp <|
    .of_mul_eq_one _ (barnesPolyBernoulliDualSeries_mul_barnesPolyBernoulliSeries a ha k)

/-- Coefficient formula `[X^n] barnesSeries a ha = B_n(a) / n!`. -/
theorem coeff_barnesSeries {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    coeff n (barnesSeries a ha) =
      algebraMap ℚ K (1 / (n.factorial : ℚ)) * barnesBernoulliNum a ha n := by
  rw [barnesBernoulliNum_def, barnesBernoulli_def, eval_appellSeq_zero, ← mul_assoc,
    ← map_natCast (algebraMap ℚ K) n.factorial, ← map_mul,
    one_div_mul_cancel (by positivity : (n.factorial : ℚ) ≠ 0), map_one, one_mul]

/-- Coefficient formula `[X^n] barnesPolyBernoulliSeries a ha k = S_n^{(r,k)}(a) / n!`. -/
theorem coeff_barnesPolyBernoulliSeries {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ)
    (n : ℕ) :
    coeff n (barnesPolyBernoulliSeries a ha k) =
      algebraMap ℚ K (1 / (n.factorial : ℚ)) * barnesPolyBernoulliNum a ha k n := by
  rw [barnesPolyBernoulliNum_def, barnesPolyBernoulli_def, eval_appellSeq_zero, ← mul_assoc,
    ← map_natCast (algebraMap ℚ K) n.factorial, ← map_mul,
    one_div_mul_cancel (by positivity : (n.factorial : ℚ) ≠ 0), map_one, one_mul]

/-- Barnes' multiple Bernoulli polynomials form an Appell (Sheffer) sequence. -/
theorem isShefferSeq_barnesBernoulli {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) :
    IsShefferSeq (barnesDualSeries a) PowerSeries.X (barnesBernoulli a ha) := by
  have hfun : barnesBernoulli a ha = appellSeq (barnesSeries a ha) :=
    funext (barnesBernoulli_def a ha)
  rw [hfun]
  exact isShefferSeq_appellSeq (barnesDualSeries_mul_barnesSeries a ha)

/-- Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials form an Appell
(Sheffer) sequence. -/
theorem isShefferSeq_barnesPolyBernoulli {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) :
    IsShefferSeq (barnesPolyBernoulliDualSeries a k) PowerSeries.X
      (barnesPolyBernoulli a ha k) := by
  have hfun : barnesPolyBernoulli a ha k = appellSeq (barnesPolyBernoulliSeries a ha k) :=
    funext (barnesPolyBernoulli_def a ha k)
  rw [hfun]
  exact isShefferSeq_appellSeq (barnesPolyBernoulliDualSeries_mul_barnesPolyBernoulliSeries a ha k)

/-- Exponential generating function identity for `barnesBernoulli`. -/
theorem generating_barnesBernoulli {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (x : K) :
    barnesSeries a ha * rescale x (exp K) =
      mk fun n ↦ algebraMap ℚ K (1 / (n.factorial : ℚ)) * (barnesBernoulli a ha n).eval x := by
  simpa only [barnesBernoulli_def] using generating_appellSeq (barnesSeries a ha) x

/-- Exponential generating function identity for `barnesPolyBernoulli`. -/
theorem generating_barnesPolyBernoulli {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ)
    (x : K) :
    barnesPolyBernoulliSeries a ha k * rescale x (exp K) =
      mk fun n ↦
        algebraMap ℚ K (1 / (n.factorial : ℚ)) *
          (barnesPolyBernoulli a ha k n).eval x := by
  simpa only [barnesPolyBernoulli_def] using
    generating_appellSeq (barnesPolyBernoulliSeries a ha k) x

/-- Derivative identity
`(barnesBernoulli a ha n).derivative = n • barnesBernoulli a ha (n - 1)`. -/
theorem derivative_barnesBernoulli {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    Polynomial.derivative (barnesBernoulli a ha n) = (n : K) • barnesBernoulli a ha (n - 1) := by
  simpa only [barnesBernoulli_def] using derivative_appellSeq (barnesSeries a ha) n

/-- Derivative identity `(barnesPolyBernoulli a ha k n).derivative = n • S_{n-1}`. -/
theorem derivative_barnesPolyBernoulli {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ)
    (n : ℕ) :
    Polynomial.derivative (barnesPolyBernoulli a ha k n) =
      (n : K) • barnesPolyBernoulli a ha k (n - 1) := by
  simpa only [barnesPolyBernoulli_def] using
    derivative_appellSeq (barnesPolyBernoulliSeries a ha k) n

/-- Appending `a_{r+1} = 1` multiplies `barnesSeries` by `bernoulliPowerSeries K`. -/
theorem barnesSeries_snoc_one {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) :
    barnesSeries (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) =
      barnesSeries a ha * bernoulliPowerSeries K := by
  rw [barnesSeries_def, Fin.prod_univ_castSucc, barnesSeries_def a ha]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Fin.snoc_castSucc]
  · simp

/-- Appending `a_{r+1} = 1` multiplies `barnesPolyBernoulliSeries` by `bernoulliPowerSeries K`. -/
theorem barnesPolyBernoulliSeries_snoc_one {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0)
    (k : ℤ) :
    barnesPolyBernoulliSeries (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k =
      barnesPolyBernoulliSeries a ha k * bernoulliPowerSeries K := by
  rw [barnesPolyBernoulliSeries_def, barnesSeries_snoc_one a ha, barnesPolyBernoulliSeries_def]
  ring

end BarnesAndMixed

section FrobeniusEulerAndHigherOrderBernoulli

private lemma constantCoeff_exp_sub_C {K : Type*} [Field K] [Algebra ℚ K] (lam : K) :
    constantCoeff (exp K - PowerSeries.C lam) = 1 - lam := by
  simp

private lemma one_sub_ne_zero {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 1) : 1 - lam ≠ 0 :=
  sub_ne_zero.mpr hlam.symm

/-- Base invertible series $(e^t - \lambda) / (1 - \lambda) \in K\llbracket t \rrbracket$
for higher-order Frobenius-Euler polynomials with $\lambda \ne 1$. -/
noncomputable def frobeniusEulerDualBase {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) : K⟦X⟧ :=
  PowerSeries.C ((Ne.isUnit (one_sub_ne_zero hlam)).unit⁻¹ : K) * (exp K - PowerSeries.C lam)

private lemma constantCoeff_frobeniusEulerDualBase {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) :
    constantCoeff (frobeniusEulerDualBase lam hlam) = 1 := by
  rw [frobeniusEulerDualBase, map_mul, constantCoeff_C, constantCoeff_exp_sub_C,
    unit_inv_eq_inv (one_sub_ne_zero hlam), inv_mul_cancel₀ (one_sub_ne_zero hlam)]

private lemma isUnit_frobeniusEulerDualBase {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) :
    IsUnit (frobeniusEulerDualBase lam hlam) :=
  isUnit_iff_constantCoeff.mpr (constantCoeff_frobeniusEulerDualBase lam hlam ▸ isUnit_one)

/-- Companion invertible series $\bigl(\frac{e^t - \lambda}{1 - \lambda}\bigr)^s$ for
higher-order Frobenius-Euler polynomials of order $s$. -/
noncomputable def frobeniusEulerDualSeries {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) (s : ℕ) : K⟦X⟧ :=
  (frobeniusEulerDualBase lam hlam) ^ s

/-- Generating series $\bigl(\frac{1 - \lambda}{e^t - \lambda}\bigr)^s$ for higher-order
Frobenius-Euler polynomials of order $s$. -/
noncomputable def frobeniusEulerSeries {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) (s : ℕ) : K⟦X⟧ :=
  (↑(isUnit_frobeniusEulerDualBase lam hlam).unit⁻¹ : K⟦X⟧) ^ s

/-- Frobenius-Euler polynomials of order $s$, $H_n^{(s)}(X \mid \lambda) \in K[X]$, for
$\lambda \ne 1$. -/
noncomputable def frobeniusEuler {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) (s n : ℕ) : K[X] :=
  appellSeq (frobeniusEulerSeries lam hlam s) n

/-- Multiplicative form of `frobeniusEulerDualBase` over `Field K`. -/
theorem frobeniusEulerDualBase_eq {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) :
    frobeniusEulerDualBase lam hlam = PowerSeries.C (1 - lam)⁻¹ * (exp K - PowerSeries.C lam) := by
  rw [frobeniusEulerDualBase, unit_inv_eq_inv (one_sub_ne_zero hlam)]

/-- Explicit power formula for `frobeniusEulerDualSeries`. -/
theorem frobeniusEulerDualSeries_eq {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) (s : ℕ) :
    frobeniusEulerDualSeries lam hlam s =
      PowerSeries.C ((1 - lam) ^ s)⁻¹ * (exp K - PowerSeries.C lam) ^ s := by
  rw [frobeniusEulerDualSeries, frobeniusEulerDualBase_eq, mul_pow, ← map_pow, ← inv_pow]

/-- Multiplicative inverse relation between `frobeniusEulerDualSeries` and `frobeniusEulerSeries`.
-/
theorem frobeniusEulerDualSeries_mul_frobeniusEulerSeries {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) (s : ℕ) :
    frobeniusEulerDualSeries lam hlam s * frobeniusEulerSeries lam hlam s = 1 := by
  rw [frobeniusEulerDualSeries, frobeniusEulerSeries, ← mul_pow]
  have hspec := (isUnit_frobeniusEulerDualBase lam hlam).unit_spec
  have h1 : frobeniusEulerDualBase lam hlam *
      (↑(isUnit_frobeniusEulerDualBase lam hlam).unit⁻¹ : K⟦X⟧) = 1 := by
    conv_lhs => lhs; rw [← hspec]
    exact_mod_cast Units.mul_inv (isUnit_frobeniusEulerDualBase lam hlam).unit
  rw [h1, one_pow]

/-- Characterization of higher-order Frobenius-Euler polynomials as an Appell (Sheffer) sequence:
$H_n^{(s)}(X \mid \lambda) \sim \bigl(\bigl(\frac{e^t - \lambda}{1 - \lambda}\bigr)^s, t\bigr)$.
-/
theorem isShefferSeq_frobeniusEuler {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) (s : ℕ) :
    IsShefferSeq (frobeniusEulerDualSeries lam hlam s) PowerSeries.X
      (frobeniusEuler lam hlam s) := by
  have hfun : frobeniusEuler lam hlam s = appellSeq (frobeniusEulerSeries lam hlam s) :=
    funext (fun n ↦ by rw [frobeniusEuler])
  rw [hfun]
  exact isShefferSeq_appellSeq (frobeniusEulerDualSeries_mul_frobeniusEulerSeries lam hlam s)

/-- Defining relation $((e^t - \lambda) / (1 - \lambda))^s$ times `frobeniusEulerSeries` equals
`1`. -/
theorem frobeniusEulerSeries_mul_exp_sub_C_pow {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) (s : ℕ) :
    frobeniusEulerSeries lam hlam s * (exp K - PowerSeries.C lam) ^ s =
      PowerSeries.C ((1 - lam) ^ s) := by
  have hmul := frobeniusEulerDualSeries_mul_frobeniusEulerSeries lam hlam s
  rw [frobeniusEulerDualSeries_eq] at hmul
  have hmul' := congrArg (fun φ ↦ PowerSeries.C ((1 - lam) ^ s) * φ) hmul
  rw [mul_one, ← mul_assoc, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (pow_ne_zero s (one_sub_ne_zero hlam)), map_one, one_mul] at hmul'
  rwa [mul_comm]

/-- Exponential generating function identity for higher-order Frobenius-Euler polynomials. -/
theorem generating_frobeniusEuler {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (hlam : lam ≠ 1) (s : ℕ) (x : K) :
    frobeniusEulerSeries lam hlam s * rescale x (exp K) =
      mk fun n ↦ algebraMap ℚ K (1 / (n.factorial : ℚ)) * (frobeniusEuler lam hlam s n).eval x := by
  simpa only [frobeniusEuler] using generating_appellSeq (frobeniusEulerSeries lam hlam s) x

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- Companion invertible series $((e^t - 1) / t)^s \in K\llbracket t \rrbracket$ for
higher-order Bernoulli polynomials of order $s$. -/
noncomputable def higherOrderBernoulliDualSeries (s : ℕ) : K⟦X⟧ :=
  (dividedExp K) ^ s

/-- Generating series $(t / (e^t - 1))^s \in K\llbracket t \rrbracket$ for higher-order
Bernoulli polynomials of order $s$. -/
noncomputable def higherOrderBernoulliSeries (s : ℕ) : K⟦X⟧ :=
  (bernoulliPowerSeries K) ^ s

/-- Higher-order Bernoulli polynomials $\mathfrak{B}_n^{(s)}(X) \in K[X]$ of order $s$. -/
noncomputable def higherOrderBernoulli (s n : ℕ) : K[X] :=
  appellSeq (higherOrderBernoulliSeries K s) n

variable {K}

/-- Definitional unfolding of `higherOrderBernoulliDualSeries`. -/
theorem higherOrderBernoulliDualSeries_def (s : ℕ) :
    higherOrderBernoulliDualSeries K s = (dividedExp K) ^ s := by
  rw [higherOrderBernoulliDualSeries]

/-- Definitional unfolding of `higherOrderBernoulliSeries`. -/
theorem higherOrderBernoulliSeries_def (s : ℕ) :
    higherOrderBernoulliSeries K s = (bernoulliPowerSeries K) ^ s := by
  rw [higherOrderBernoulliSeries]

/-- Definitional unfolding of `higherOrderBernoulli`. -/
theorem higherOrderBernoulli_def (s n : ℕ) :
    higherOrderBernoulli K s n = appellSeq (higherOrderBernoulliSeries K s) n := by
  rw [higherOrderBernoulli]

/-- Multiplicative inverse relation between `higherOrderBernoulliDualSeries` and
`higherOrderBernoulliSeries`. -/
theorem higherOrderBernoulliDualSeries_mul_higherOrderBernoulliSeries (s : ℕ) :
    higherOrderBernoulliDualSeries K s * higherOrderBernoulliSeries K s = 1 := by
  rw [higherOrderBernoulliDualSeries_def, higherOrderBernoulliSeries_def, ← mul_pow,
    dividedExp_mul_bernoulliPowerSeries, one_pow]

/-- Characterization of higher-order Bernoulli polynomials as an Appell (Sheffer) sequence:
$\mathfrak{B}_n^{(s)}(X) \sim \bigl(\bigl(\frac{e^t - 1}{t}\bigr)^s, t\bigr)$. -/
theorem isShefferSeq_higherOrderBernoulli (s : ℕ) :
    IsShefferSeq (higherOrderBernoulliDualSeries K s) PowerSeries.X
      (higherOrderBernoulli K s) := by
  have hfun : higherOrderBernoulli K s = appellSeq (higherOrderBernoulliSeries K s) :=
    funext (higherOrderBernoulli_def s)
  rw [hfun]
  exact isShefferSeq_appellSeq
    (higherOrderBernoulliDualSeries_mul_higherOrderBernoulliSeries (K := K) s)

/-- Exponential generating function identity for higher-order Bernoulli polynomials. -/
theorem generating_higherOrderBernoulli (s : ℕ) (x : K) :
    higherOrderBernoulliSeries K s * rescale x (exp K) =
      mk fun n ↦
        algebraMap ℚ K (1 / (n.factorial : ℚ)) *
          (higherOrderBernoulli K s n).eval x := by
  simpa only [higherOrderBernoulli_def] using
    generating_appellSeq (higherOrderBernoulliSeries K s) x

/-- Higher-order Bernoulli polynomials coincide with Barnes' multiple Bernoulli polynomials at
all-ones parameters $(1, \dots, 1)$. -/
theorem higherOrderBernoulli_eq_barnesBernoulli (s n : ℕ) :
    higherOrderBernoulli K s n =
      barnesBernoulli (fun _ : Fin s ↦ (1 : K)) (fun _ ↦ one_ne_zero) n := by
  have hser : higherOrderBernoulliSeries K s =
      barnesSeries (fun _ : Fin s ↦ (1 : K)) (fun _ ↦ one_ne_zero) := by
    rw [higherOrderBernoulliSeries_def, barnesSeries_def]
    simp
  rw [higherOrderBernoulli_def, barnesBernoulli_def, hser]

end FrobeniusEulerAndHigherOrderBernoulli

end Papers.arxiv_1312_7171
