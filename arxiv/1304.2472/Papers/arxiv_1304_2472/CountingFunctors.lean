module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobushige Kurokawa and Hiroyuki Ochiai,
   "Dualities for absolute zeta functions and multiple gamma functions", arXiv:1304.2472 (v1),
   https://arxiv.org/abs/1304.2472v1. Original paper copyright (c) 2013 Nobushige Kurokawa and
   Hiroyuki Ochiai, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Polynomial-Count Functors, Kurokawa Tensor Products, and Exponential Polynomials

Foundational algebraic, geometric, and complex-analytic infrastructure for Nobushige Kurokawa and
Hiroyuki Ochiai, *Dualities for absolute zeta functions and multiple gamma functions*
(`arXiv:1304.2472v1`):

1. **Polynomial-count group and scheme functors**: defines `HasPolynomialCount`,
   `countingPolynomial`, and `countingFunction` directly on commutative-ring functors
   `X : (R : Type) → [CommRing R] → Type` via point counts `Nat.card (X 𝔽)` over all finite fields
   `𝔽`, proves uniqueness of the counting polynomial across prime fields `ZMod p`, and establishes
   the exact counting polynomials and interpolated real counting functions for
   $\mathrm{Spec}\,\mathbb{F}_1$ (`SpecF1`), split tori $\mathbb{G}_{\mathrm{m}}^{\otimes r}$
   (`SplitTorus r`), general linear groups `Matrix.GeneralLinearGroup (Fin r)`, and special linear
   groups `Matrix.SpecialLinearGroup (Fin r)`.
2. **Kurokawa tensor product on complex functions**: defines formal real divisor evaluation
   `evalRealDivisor`, the divisor relation `HasRealDivisor` with analytic uniqueness
   `HasRealDivisor.unique`, divisor extraction `realDivisor`, additive divisor convolution
   `divisorConv` and iterated powers `divisorConvPow`, and the Kurokawa tensor product
   `kurokawaTensor` and tensor power `kurokawaTensorPow` directly on functions `ℂ → ℂ`, proving the
   closed binomial product formula for $((1 - 1 / s)^{\otimes r})^{-1}$.
3. **Finite complex exponential polynomials on $(1, \infty)$**: defines `evalExpPoly`, additive
   convolution `expPolyConv`, and polynomial embedding `polynomialToExpPoly`, and proves linear
   independence / injectivity `evalExpPoly_eqOn_Ioi_one_iff` on $(1, \infty)$ via holistic analytic
   continuation, iterated differentiation at $0$, and Vandermonde determinants.

## Main declarations

* `HasPolynomialCount`, `HasPolynomialCount.unique`, `countingPolynomial`, `countingFunction`
* `SpecF1`, `hasPolynomialCount_specF1`, `countingPolynomial_specF1`, `countingFunction_specF1`
* `SplitTorus`, `hasPolynomialCount_splitTorus`, `countingPolynomial_splitTorus`,
  `countingFunction_splitTorus`
* `hasPolynomialCount_generalLinearGroup`, `countingPolynomial_generalLinearGroup`,
  `countingPolynomial_generalLinearGroup_factored`, `countingFunction_generalLinearGroup`
* `hasPolynomialCount_specialLinearGroup`, `countingPolynomial_specialLinearGroup`,
  `countingFunction_specialLinearGroup`, `countingFunction_specialLinearGroup_two`
* `evalRealDivisor`, `HasRealDivisor`, `HasRealDivisor.unique`, `realDivisor`
* `divisorConv`, `divisorConvPow`, `kurokawaTensor`, `kurokawaTensorPow`
* `hasRealDivisor_one_sub_one_div`, `divisorConvPow_one_sub_one_div`,
  `kurokawaTensorPow_one_sub_one_div`, `inv_kurokawaTensorPow_one_sub_one_div`
* `evalExpPoly`, `expPolyConv`, `polynomialToExpPoly`, `evalExpPoly_expPolyConv`,
  `evalExpPoly_eqOn_Ioi_one_iff`

## Source correspondence

* Section 1 (`arXiv:1304.2472v1`, Examples 1–2, Theorems A–C) and Section 2 (multi-period examples
  for $\mathbb{SL}(r)$ and $\mathbb{GL}(r)$): counting functions $N_X(u)$ for
  $X = \mathrm{Spec}\,\mathbb{F}_1$, $\mathbb{G}_{\mathrm{m}}^{\otimes r}$, $\mathbb{GL}(r)$, and
  $\mathbb{SL}(r)$, finite exponential sums $\sum_\alpha m(\alpha) u^\alpha$ on $(1, \infty)$, and
  the Kurokawa tensor power $(1 - 1 / s)^{\otimes r}$.
-/

open scoped Topology

@[expose] public section

namespace Papers.arxiv_1304_2472

/-! ### 1. Polynomial-count group and scheme functors -/

/-- A commutative-ring functor `X : (R : Type) → [CommRing R] → Type` has polynomial count
`P ∈ ℂ[X]` if for every finite field `𝔽`, the number of `𝔽`-points `Nat.card (X 𝔽)` equals
`P(|𝔽|)`. -/
def HasPolynomialCount (X : (R : Type) → [CommRing R] → Type) (P : Polynomial ℂ) : Prop :=
  ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽], P.eval (Fintype.card 𝔽 : ℂ) = (Nat.card (X 𝔽) : ℂ)

theorem hasPolynomialCount_def (X : (R : Type) → [CommRing R] → Type) (P : Polynomial ℂ) :
    HasPolynomialCount X P ↔
      ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽], P.eval (Fintype.card 𝔽 : ℂ) = (Nat.card (X 𝔽) : ℂ) :=
  Iff.rfl

/-- Evaluating a counting polynomial `P` of `X` at the cardinality of a finite field `𝔽` recovers
`Nat.card (X 𝔽)`. -/
theorem HasPolynomialCount.eval_card {X : (R : Type) → [CommRing R] → Type} {P : Polynomial ℂ}
    (h : HasPolynomialCount X P) (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] :
    P.eval (Fintype.card 𝔽 : ℂ) = (Nat.card (X 𝔽) : ℂ) :=
  h 𝔽

/-- The counting polynomial of a functor `X`, when it exists, is unique. -/
theorem HasPolynomialCount.unique {X : (R : Type) → [CommRing R] → Type} {P₁ P₂ : Polynomial ℂ}
    (h₁ : HasPolynomialCount X P₁) (h₂ : HasPolynomialCount X P₂) : P₁ = P₂ := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : (((Nat.cast : ℕ → ℂ) '' {p : ℕ | p.Prime})).Infinite :=
    Nat.infinite_setOfPred_prime.image Nat.cast_injective.injOn
  refine hinf.mono ?_
  rintro _ ⟨p, hp, rfl⟩
  let fInst : Field (ZMod p) := @ZMod.instField p ⟨hp⟩
  let finInst : Fintype (ZMod p) := @ZMod.fintype p ⟨hp.ne_zero⟩
  have hcard : (@Fintype.card (ZMod p) finInst : ℂ) = (p : ℂ) := by
    rw [@ZMod.card p finInst]
  change P₁.eval (p : ℂ) = P₂.eval (p : ℂ)
  rw [← hcard, @h₁ (ZMod p) fInst finInst, @h₂ (ZMod p) fInst finInst]

/-- The unique complex polynomial counting `𝔽`-points of `X` across all finite fields `𝔽`, or `0`
if no such polynomial exists. -/
noncomputable def countingPolynomial (X : (R : Type) → [CommRing R] → Type) : Polynomial ℂ :=
  by classical exact if h : ∃ P, HasPolynomialCount X P then h.choose else 0

theorem countingPolynomial_def (X : (R : Type) → [CommRing R] → Type) :
    countingPolynomial X =
      by classical exact if h : ∃ P, HasPolynomialCount X P then h.choose else 0 := rfl

/-- If `X` has polynomial count `P`, then `countingPolynomial X = P`. -/
theorem HasPolynomialCount.countingPolynomial_eq {X : (R : Type) → [CommRing R] → Type}
    {P : Polynomial ℂ} (h : HasPolynomialCount X P) : countingPolynomial X = P := by
  classical
  rw [countingPolynomial_def]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact False.elim (hex ⟨P, h⟩)

/-- If `X` admits no counting polynomial, `countingPolynomial X` defaults to `0`. -/
theorem countingPolynomial_eq_zero_of_not_exists {X : (R : Type) → [CommRing R] → Type}
    (h : ¬ ∃ P, HasPolynomialCount X P) : countingPolynomial X = 0 := by
  classical simp [countingPolynomial_def, h]

/-- The interpolated counting function $N_X : \mathbb{R} \to \mathbb{C}$ associated to a functor
`X`, defined by evaluating `countingPolynomial X` at `u`. -/
noncomputable def countingFunction (X : (R : Type) → [CommRing R] → Type) (u : ℝ) : ℂ :=
  (countingPolynomial X).eval (u : ℂ)

theorem countingFunction_def (X : (R : Type) → [CommRing R] → Type) (u : ℝ) :
    countingFunction X u = (countingPolynomial X).eval (u : ℂ) := rfl

/-- If `X` has polynomial count `P`, then `countingFunction X u = P.eval u` for every `u ∈ ℝ`. -/
theorem HasPolynomialCount.countingFunction_eq {X : (R : Type) → [CommRing R] → Type}
    {P : Polynomial ℂ} (h : HasPolynomialCount X P) (u : ℝ) :
    countingFunction X u = P.eval (u : ℂ) := by
  rw [countingFunction_def, h.countingPolynomial_eq]

/-- The absolute point $\mathrm{Spec}\,\mathbb{F}_1$ (via its integral lift
$\mathrm{Spec}\,\mathbb{Z}$), modeled as the representable functor `R ↦ (ℤ →+* R)`. -/
abbrev SpecF1 (R : Type) [CommRing R] : Type := ℤ →+* R

/-- $\mathrm{Spec}\,\mathbb{F}_1$ has constant counting polynomial $1$. -/
theorem hasPolynomialCount_specF1 : HasPolynomialCount SpecF1 1 := fun 𝔽 _ _ ↦ by
  have : Unique (ℤ →+* 𝔽) := ⟨⟨Int.castRingHom 𝔽⟩, fun f ↦ RingHom.ext_int f _⟩
  simp [SpecF1]

/-- The counting polynomial of $\mathrm{Spec}\,\mathbb{F}_1$ is $1$. -/
theorem countingPolynomial_specF1 : countingPolynomial SpecF1 = 1 :=
  hasPolynomialCount_specF1.countingPolynomial_eq

/-- The interpolated counting function of $\mathrm{Spec}\,\mathbb{F}_1$ satisfies $N(u) = 1$. -/
theorem countingFunction_specF1 (u : ℝ) : countingFunction SpecF1 u = 1 := by
  simp [hasPolynomialCount_specF1.countingFunction_eq]

/-- The rank-`r` split torus $\mathbb{G}_{\mathrm{m}}^{\otimes r}$, modeled as the group functor
sending a commutative ring `R` to `Fin r → Rˣ`. -/
abbrev SplitTorus (r : ℕ) : (R : Type) → [CommRing R] → Type := fun R _ ↦ Fin r → Rˣ

/-- The rank-`r` split torus $\mathbb{G}_{\mathrm{m}}^{\otimes r}$ has counting polynomial
$(X - 1)^r$. -/
theorem hasPolynomialCount_splitTorus (r : ℕ) :
    HasPolynomialCount (SplitTorus r) ((Polynomial.X - 1) ^ r) := by
  intro 𝔽 _ _
  have hpos : 1 ≤ Fintype.card 𝔽 := Fintype.card_pos
  simp only [SplitTorus, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Nat.card_fun, Nat.card_units, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_sub hpos, Nat.cast_one]

/-- The counting polynomial of `SplitTorus r` is `(X - 1) ^ r`. -/
theorem countingPolynomial_splitTorus (r : ℕ) :
    countingPolynomial (SplitTorus r) = (Polynomial.X - 1) ^ r :=
  (hasPolynomialCount_splitTorus r).countingPolynomial_eq

/-- The interpolated counting function of `SplitTorus r` is $(u - 1)^r$. -/
theorem countingFunction_splitTorus (r : ℕ) (u : ℝ) :
    countingFunction (SplitTorus r) u = ((u : ℂ) - 1) ^ r := by
  simp [(hasPolynomialCount_splitTorus r).countingFunction_eq]

private lemma prod_X_pow_sub_eq_factored (r : ℕ) :
    (∏ i : Fin r, (Polynomial.X ^ r - Polynomial.X ^ (i : ℕ) : Polynomial ℂ)) =
      Polynomial.X ^ (r * (r - 1) / 2) *
        ∏ k ∈ Finset.Icc 1 r, (Polynomial.X ^ k - 1 : Polynomial ℂ) := by
  have hfactor :
      ∀ i : Fin r,
        (Polynomial.X ^ r - Polynomial.X ^ (i : ℕ) : Polynomial ℂ) =
          Polynomial.X ^ (i : ℕ) * (Polynomial.X ^ (r - (i : ℕ)) - 1) := by
    intro i
    have hi : (i : ℕ) + (r - (i : ℕ)) = r := Nat.add_sub_of_le i.isLt.le
    calc
      (Polynomial.X ^ r - Polynomial.X ^ (i : ℕ) : Polynomial ℂ)
          = Polynomial.X ^ ((i : ℕ) + (r - (i : ℕ))) - Polynomial.X ^ (i : ℕ) * 1 := by
            rw [hi, mul_one]
      _ = Polynomial.X ^ (i : ℕ) * (Polynomial.X ^ (r - (i : ℕ)) - 1) := by
            rw [pow_add, mul_sub, mul_one]
  simp_rw [hfactor, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) r).trans (Finset.sum_range_id r)
  · refine Finset.prod_bij (fun (i : Fin r) _ ↦ r - (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ hsub; ext; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨r - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl

/-- The general linear group functor `R ↦ Matrix.GeneralLinearGroup (Fin r) R` has counting
polynomial $\prod_{i=0}^{r-1} (X^r - X^i)$. -/
theorem hasPolynomialCount_generalLinearGroup (r : ℕ) :
    HasPolynomialCount (fun R _ ↦ Matrix.GeneralLinearGroup (Fin r) R)
      (∏ i : Fin r, (Polynomial.X ^ r - Polynomial.X ^ (i : ℕ))) := by
  intro 𝔽 _ _
  rw [Matrix.card_GL_field, Polynomial.eval_prod, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle : Fintype.card 𝔽 ^ (i : ℕ) ≤ Fintype.card 𝔽 ^ r :=
    Nat.pow_le_pow_right Fintype.card_pos i.isLt.le
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_sub hle,
    Nat.cast_pow]

/-- The counting polynomial of `R ↦ Matrix.GeneralLinearGroup (Fin r) R` is
$\prod_{i=0}^{r-1} (X^r - X^i)$. -/
theorem countingPolynomial_generalLinearGroup (r : ℕ) :
    countingPolynomial (fun R _ ↦ Matrix.GeneralLinearGroup (Fin r) R) =
      ∏ i : Fin r, (Polynomial.X ^ r - Polynomial.X ^ (i : ℕ)) :=
  (hasPolynomialCount_generalLinearGroup r).countingPolynomial_eq

/-- Factored form $X^{r(r-1)/2} \prod_{k=1}^r (X^k - 1)$ of the counting polynomial of
`R ↦ Matrix.GeneralLinearGroup (Fin r) R`. -/
theorem countingPolynomial_generalLinearGroup_factored (r : ℕ) :
    countingPolynomial (fun R _ ↦ Matrix.GeneralLinearGroup (Fin r) R) =
      Polynomial.X ^ (r * (r - 1) / 2) * ∏ k ∈ Finset.Icc 1 r, (Polynomial.X ^ k - 1) := by
  rw [countingPolynomial_generalLinearGroup, prod_X_pow_sub_eq_factored]

/-- The interpolated counting function of `R ↦ Matrix.GeneralLinearGroup (Fin r) R` satisfies
$N_{\mathbb{GL}(r)}(u) = u^{r(r-1)/2} \prod_{k=1}^r (u^k - 1)$ for all $u \in \mathbb{R}$. -/
theorem countingFunction_generalLinearGroup (r : ℕ) (u : ℝ) :
    countingFunction (fun R _ ↦ Matrix.GeneralLinearGroup (Fin r) R) u =
      (u : ℂ) ^ (r * (r - 1) / 2) * ∏ k ∈ Finset.Icc 1 r, ((u : ℂ) ^ k - 1) := by
  rw [countingFunction_def, countingPolynomial_generalLinearGroup_factored r]
  simp [Polynomial.eval_prod]

/-- For positive rank `r`, `Matrix.SpecialLinearGroup (Fin r)` has counting polynomial
$X^{r(r-1)/2} \prod_{k=2}^r (X^k - 1)$. -/
theorem hasPolynomialCount_specialLinearGroup (r : ℕ) [NeZero r] :
    HasPolynomialCount (Matrix.SpecialLinearGroup (Fin r))
      (Polynomial.X ^ (r * (r - 1) / 2) * ∏ k ∈ Finset.Icc 2 r, (Polynomial.X ^ k - 1)) := by
  intro 𝔽 _ _
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hIcc : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 r := by simp
  have hpoly :
      (Polynomial.X ^ (r * (r - 1) / 2) *
          ∏ k ∈ Finset.Icc 2 r, (Polynomial.X ^ k - 1 : Polynomial ℂ)) * (Polynomial.X - 1) =
        ∏ i : Fin r, (Polynomial.X ^ r - Polynomial.X ^ (i : ℕ)) := by
    rw [prod_X_pow_sub_eq_factored, hIcc, Finset.prod_insert h1not, pow_one]; ring
  have hq_gt : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
  have hq_ne : (Fintype.card 𝔽 : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact mod_cast hq_gt.ne')
  apply mul_right_cancel₀ hq_ne
  have heval := congrArg (Polynomial.eval (Fintype.card 𝔽 : ℂ)) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    (hasPolynomialCount_generalLinearGroup r).eval_card 𝔽] at heval
  rw [heval]
  have hmul := congrArg (Nat.cast : ℕ → ℂ)
    (Matrix.card_SL_mul_card_units (n := Fin r) (R := 𝔽))
  have hpos : 1 ≤ Fintype.card 𝔽 := hq_gt.le
  simpa only [Nat.cast_mul, Nat.card_units, Nat.card_eq_fintype_card, Nat.cast_sub hpos,
    Nat.cast_one] using hmul.symm

/-- For positive rank `r`, the counting polynomial of `Matrix.SpecialLinearGroup (Fin r)` is
$X^{r(r-1)/2} \prod_{k=2}^r (X^k - 1)$. -/
theorem countingPolynomial_specialLinearGroup (r : ℕ) [NeZero r] :
    countingPolynomial (Matrix.SpecialLinearGroup (Fin r)) =
      Polynomial.X ^ (r * (r - 1) / 2) * ∏ k ∈ Finset.Icc 2 r, (Polynomial.X ^ k - 1) :=
  (hasPolynomialCount_specialLinearGroup r).countingPolynomial_eq

/-- For positive rank `r`, the interpolated counting function of
`Matrix.SpecialLinearGroup (Fin r)` is $u^{r(r-1)/2} \prod_{k=2}^r (u^k - 1)$. -/
theorem countingFunction_specialLinearGroup (r : ℕ) [NeZero r] (u : ℝ) :
    countingFunction (Matrix.SpecialLinearGroup (Fin r)) u =
      (u : ℂ) ^ (r * (r - 1) / 2) * ∏ k ∈ Finset.Icc 2 r, ((u : ℂ) ^ k - 1) := by
  rw [(hasPolynomialCount_specialLinearGroup r).countingFunction_eq]
  simp [Polynomial.eval_prod]

/-- The interpolated counting function of $\mathbb{SL}(2)$ satisfies
$N_{\mathbb{SL}(2)}(u) = u^3 - u$. -/
theorem countingFunction_specialLinearGroup_two (u : ℝ) :
    countingFunction (Matrix.SpecialLinearGroup (Fin 2)) u = (u : ℂ) ^ 3 - (u : ℂ) := by
  rw [countingFunction_specialLinearGroup 2 u]
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  rw [hIcc, Finset.prod_singleton]
  norm_num
  ring

/-! ### 2. Kurokawa tensor product on complex functions -/

/-- Evaluates a formal integer-valued real divisor `d : ℝ →₀ ℤ` at `s ∈ ℂ` via the finite product
$\prod_{\alpha \in \mathrm{supp}(d)} (s - \alpha)^{d(\alpha)}$. -/
noncomputable def evalRealDivisor (d : ℝ →₀ ℤ) (s : ℂ) : ℂ :=
  ∏ α ∈ d.support, (s - (α : ℂ)) ^ (d α)

theorem evalRealDivisor_def (d : ℝ →₀ ℤ) (s : ℂ) :
    evalRealDivisor d s = ∏ α ∈ d.support, (s - (α : ℂ)) ^ (d α) :=
  rfl

@[simp, grind =] theorem evalRealDivisor_zero (s : ℂ) : evalRealDivisor 0 s = 1 := by
  simp [evalRealDivisor_def]

@[simp, grind =] theorem evalRealDivisor_single (α : ℝ) (m : ℤ) (s : ℂ) :
    evalRealDivisor (Finsupp.single α m) s = (s - (α : ℂ)) ^ m := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [evalRealDivisor_def, Finsupp.support_single α hm, Finset.prod_singleton,
      Finsupp.single_eq_same]

@[simp, grind =] theorem evalRealDivisor_neg (d : ℝ →₀ ℤ) (s : ℂ) :
    evalRealDivisor (-d) s = (evalRealDivisor d s)⁻¹ := by
  rw [evalRealDivisor_def, evalRealDivisor_def, Finsupp.support_neg, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun α _ ↦ by rw [Finsupp.coe_neg, Pi.neg_apply, zpow_neg]

/-- Outside the support of `d`, `evalRealDivisor d s` is nonzero. -/
theorem evalRealDivisor_ne_zero {d : ℝ →₀ ℤ} {s : ℂ}
    (hs : ∀ α ∈ d.support, s ≠ (α : ℂ)) : evalRealDivisor d s ≠ 0 := by
  rw [evalRealDivisor_def]
  refine Finset.prod_ne_zero_iff.mpr fun α hα ↦ ?_
  exact zpow_ne_zero _ (sub_ne_zero.mpr (hs α hα))

/-- Evaluation of formal real divisors converts addition into multiplication away from the combined
supports. -/
theorem evalRealDivisor_add {d₁ d₂ : ℝ →₀ ℤ} {s : ℂ}
    (hs₁ : ∀ α ∈ d₁.support, s ≠ (α : ℂ)) (hs₂ : ∀ α ∈ d₂.support, s ≠ (α : ℂ)) :
    evalRealDivisor (d₁ + d₂) s = evalRealDivisor d₁ s * evalRealDivisor d₂ s := by
  classical
  let U := d₁.support ∪ d₂.support
  have hsub : (d₁ + d₂).support ⊆ U := Finsupp.support_add
  have h1 : evalRealDivisor d₁ s = ∏ α ∈ U, (s - (α : ℂ)) ^ (d₁ α) := by
    rw [evalRealDivisor_def]
    refine Finset.prod_subset Finset.subset_union_left fun α _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, zpow_zero]
  have h2 : evalRealDivisor d₂ s = ∏ α ∈ U, (s - (α : ℂ)) ^ (d₂ α) := by
    rw [evalRealDivisor_def]
    refine Finset.prod_subset Finset.subset_union_right fun α _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, zpow_zero]
  have h12 : evalRealDivisor (d₁ + d₂) s = ∏ α ∈ U, (s - (α : ℂ)) ^ ((d₁ + d₂) α) := by
    rw [evalRealDivisor_def]
    refine Finset.prod_subset hsub fun α _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, zpow_zero]
  rw [h1, h2, h12, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α hα ↦ ?_
  have hsα : s - (α : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    rcases Finset.mem_union.mp hα with hα₁ | hα₂
    · exact hs₁ α hα₁
    · exact hs₂ α hα₂
  rw [Finsupp.coe_add, Pi.add_apply, zpow_add₀ hsα]

/-- When `d₁` and `d₂` have disjoint supports, `evalRealDivisor (d₁ + d₂) s` factors as
`evalRealDivisor d₁ s * evalRealDivisor d₂ s` for every `s ∈ ℂ`. -/
theorem evalRealDivisor_add_of_disjoint {d₁ d₂ : ℝ →₀ ℤ}
    (hdisj : Disjoint d₁.support d₂.support) (s : ℂ) :
    evalRealDivisor (d₁ + d₂) s = evalRealDivisor d₁ s * evalRealDivisor d₂ s := by
  classical
  rw [evalRealDivisor_def, evalRealDivisor_def, evalRealDivisor_def,
    Finsupp.support_add_eq hdisj, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun α hα ↦ ?_
    have hnot : α ∉ d₂.support := Finset.disjoint_left.mp hdisj hα
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.notMem_support_iff.mp hnot, add_zero]
  · refine Finset.prod_congr rfl fun α hα ↦ ?_
    have hnot : α ∉ d₁.support := Finset.disjoint_right.mp hdisj hα
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.notMem_support_iff.mp hnot, zero_add]

/-- Evaluating a sum of singletons at distinct real points yields the corresponding finite product
for every `s ∈ ℂ`. -/
theorem evalRealDivisor_sum_single {ι : Type*} (S : Finset ι) {α : ι → ℝ}
    (hα : Set.InjOn α S) (m : ι → ℤ) (s : ℂ) :
    evalRealDivisor (∑ j ∈ S, Finsupp.single (α j) (m j)) s =
      ∏ j ∈ S, (s - (α j : ℂ)) ^ (m j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have hαT : Set.InjOn α T := hα.mono (Finset.subset_insert i T)
    have hdisj : Disjoint (Finsupp.single (α i) (m i)).support
        (∑ j ∈ T, Finsupp.single (α j) (m j)).support := by
      rw [Finset.disjoint_left]
      intro x hx hsum
      have hxi : x = α i := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
      rw [Finsupp.mem_support_iff] at hsum
      apply hsum
      have happly := map_sum (Finsupp.lapply (R := ℤ) x)
        (fun j ↦ Finsupp.single (α j) (m j)) T
      dsimp at happly
      rw [happly]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : α j ≠ x := by
        intro hEq
        have hij : j = i := hα (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i T)
          (hEq.trans hxi)
        exact hi (hij ▸ hj)
      exact Finsupp.single_eq_of_ne hne.symm
    rw [Finset.sum_insert hi, Finset.prod_insert hi, evalRealDivisor_add_of_disjoint hdisj,
      evalRealDivisor_single, ih hαT]

/-- A complex function `f : ℂ → ℂ` has real divisor `d : ℝ →₀ ℤ` if it agrees with
`evalRealDivisor d` at every complex point outside `d.support`. -/
def HasRealDivisor (f : ℂ → ℂ) (d : ℝ →₀ ℤ) : Prop :=
  ∀ s : ℂ, (∀ α ∈ d.support, s ≠ (α : ℂ)) → f s = evalRealDivisor d s

theorem hasRealDivisor_def (f : ℂ → ℂ) (d : ℝ →₀ ℤ) :
    HasRealDivisor f d ↔ ∀ s : ℂ, (∀ α ∈ d.support, s ≠ (α : ℂ)) → f s = evalRealDivisor d s :=
  Iff.rfl

/-- Every divisor evaluation `evalRealDivisor d` tautologically has real divisor `d`. -/
theorem hasRealDivisor_evalRealDivisor (d : ℝ →₀ ℤ) : HasRealDivisor (evalRealDivisor d) d :=
  fun _ _ ↦ rfl

private lemma tendsto_finset_prod_real {ι : Type*} (S : Finset ι) (g : ι → ℕ → ℝ) (L : ι → ℝ)
    (hg : ∀ i ∈ S, Filter.Tendsto (g i) Filter.atTop (𝓝 (L i))) :
    Filter.Tendsto (fun n ↦ ∏ i ∈ S, g i n) Filter.atTop (𝓝 (∏ i ∈ S, L i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a T)).mul
      (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private lemma le_of_hasRealDivisor {f : ℂ → ℂ} {d₁ d₂ : ℝ →₀ ℤ}
    (h₁ : HasRealDivisor f d₁) (h₂ : HasRealDivisor f d₂) (α₀ : ℝ) : d₁ α₀ ≤ d₂ α₀ := by
  classical
  by_contra hlt
  push Not at hlt
  let d : ℝ →₀ ℤ := d₁ - d₂
  have hd_pos : 0 < d α₀ := by
    dsimp [d]
    omega
  let k : ℕ := (d α₀).toNat
  have hk_pos : 0 < k := Int.lt_toNat.mpr hd_pos
  have hk_eq : (k : ℤ) = d α₀ := Int.toNat_of_nonneg hd_pos.le
  have hmem : α₀ ∈ d.support := Finsupp.mem_support_iff.mpr hd_pos.ne'
  let S : Finset ℝ := d.support.erase α₀
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let s : ℕ → ℂ := fun n ↦ (α₀ : ℂ) + (ε n : ℂ) * Complex.I
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hs_not_real : ∀ (n : ℕ) (α : ℝ), s n ≠ (α : ℂ) := by
    intro n α hEq
    have him := congrArg Complex.im hEq
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
    linarith [hε_pos n]
  have hprod_one : ∀ n : ℕ, (ε n) ^ k * ∏ α ∈ S, ‖s n - (α : ℂ)‖ ^ (d α) = 1 := by
    intro n
    have hf1 := h₁ (s n) (fun α _ ↦ hs_not_real n α)
    have hf2 := h₂ (s n) (fun α _ ↦ hs_not_real n α)
    have hne2 : evalRealDivisor d₂ (s n) ≠ 0 :=
      evalRealDivisor_ne_zero (fun α _ ↦ hs_not_real n α)
    have hdiv : evalRealDivisor d (s n) = 1 := by
      have hadd : d₁ = d + d₂ := by dsimp [d]; abel
      have hmul : evalRealDivisor d₁ (s n) =
          evalRealDivisor d (s n) * evalRealDivisor d₂ (s n) := by
        rw [hadd]
        exact evalRealDivisor_add (fun α _ ↦ hs_not_real n α) (fun α _ ↦ hs_not_real n α)
      apply mul_right_cancel₀ hne2
      rw [← hmul, ← hf1, ← hf2, one_mul]
    have hsplit : evalRealDivisor d (s n) =
        (s n - (α₀ : ℂ)) ^ k * ∏ α ∈ S, (s n - (α : ℂ)) ^ (d α) := by
      rw [evalRealDivisor_def, ← Finset.mul_prod_erase d.support _ hmem, ← zpow_natCast, hk_eq]
    have hnorm := congrArg norm (hsplit.symm.trans hdiv)
    rw [norm_mul, norm_pow, norm_prod, norm_one] at hnorm
    have hsn_sub : ‖s n - (α₀ : ℂ)‖ = ε n := by
      have hsub_eq : s n - (α₀ : ℂ) = (ε n : ℂ) * Complex.I := by dsimp [s]; ring
      rw [hsub_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (hε_pos n)]
    rw [hsn_sub] at hnorm
    convert hnorm using 2
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [norm_zpow]
  have htend_ε : Filter.Tendsto ε Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_εc : Filter.Tendsto (fun n ↦ (ε n : ℂ)) Filter.atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp htend_ε
  have htend_s : Filter.Tendsto s Filter.atTop (𝓝 (α₀ : ℂ)) := by
    have h0 : Filter.Tendsto (fun n ↦ (α₀ : ℂ) + (ε n : ℂ) * Complex.I)
        Filter.atTop (𝓝 ((α₀ : ℂ) + (0 : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add (htend_εc.mul tendsto_const_nhds)
    simpa [s] using h0
  have htend_prod : Filter.Tendsto
      (fun n : ℕ ↦ ∏ α ∈ S, ‖s n - (α : ℂ)‖ ^ (d α)) Filter.atTop
      (𝓝 (∏ α ∈ S, ‖(α₀ : ℂ) - (α : ℂ)‖ ^ (d α))) := by
    refine tendsto_finset_prod_real S _ _ fun α hα ↦ ?_
    have hne : ‖(α₀ : ℂ) - (α : ℂ)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      exact mod_cast (Finset.ne_of_mem_erase hα).symm
    exact ((htend_s.sub tendsto_const_nhds).norm).zpow₀ (d α) (Or.inl hne)
  have htend_pow : Filter.Tendsto (fun n : ℕ ↦ (ε n) ^ k) Filter.atTop (𝓝 0) := by
    simpa [zero_pow hk_pos.ne'] using htend_ε.pow k
  have htend_zero : Filter.Tendsto
      (fun n : ℕ ↦ (ε n) ^ k * ∏ α ∈ S, ‖s n - (α : ℂ)‖ ^ (d α))
      Filter.atTop (𝓝 0) := by
    simpa using htend_pow.mul htend_prod
  have htend_one : Filter.Tendsto
      (fun n : ℕ ↦ (ε n) ^ k * ∏ α ∈ S, ‖s n - (α : ℂ)‖ ^ (d α))
      Filter.atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ (hprod_one n).symm)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend_zero htend_one
  norm_num at h01

/-- The real divisor `d : ℝ →₀ ℤ` of a complex function `f : ℂ → ℂ`, when it exists, is unique. -/
theorem HasRealDivisor.unique {f : ℂ → ℂ} {d₁ d₂ : ℝ →₀ ℤ}
    (h₁ : HasRealDivisor f d₁) (h₂ : HasRealDivisor f d₂) : d₁ = d₂ := by
  ext α
  exact le_antisymm (le_of_hasRealDivisor h₁ h₂ α) (le_of_hasRealDivisor h₂ h₁ α)

/-- Extracts the unique formal real divisor of `f : ℂ → ℂ`, or `0` if `f` admits no real divisor. -/
noncomputable def realDivisor (f : ℂ → ℂ) : ℝ →₀ ℤ :=
  by classical exact if h : ∃ d, HasRealDivisor f d then h.choose else 0

theorem realDivisor_def (f : ℂ → ℂ) :
    realDivisor f = by classical exact if h : ∃ d, HasRealDivisor f d then h.choose else 0 :=
  rfl

/-- If `f` has real divisor `d`, then `realDivisor f = d`. -/
theorem HasRealDivisor.realDivisor_eq {f : ℂ → ℂ} {d : ℝ →₀ ℤ}
    (h : HasRealDivisor f d) : realDivisor f = d := by
  classical
  rw [realDivisor_def]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact False.elim (hex ⟨d, h⟩)

@[simp, grind =] theorem realDivisor_evalRealDivisor (d : ℝ →₀ ℤ) :
    realDivisor (evalRealDivisor d) = d :=
  (hasRealDivisor_evalRealDivisor d).realDivisor_eq

/-- Additive convolution of formal real divisors `d₁, d₂ : ℝ →₀ ℤ`, sending
$(\alpha_1, m_1)$ and $(\alpha_2, m_2)$ to $(\alpha_1 + \alpha_2, m_1 m_2)$. -/
noncomputable def divisorConv (d₁ d₂ : ℝ →₀ ℤ) : ℝ →₀ ℤ :=
  d₁.sum fun α₁ m₁ ↦ d₂.sum fun α₂ m₂ ↦ Finsupp.single (α₁ + α₂) (m₁ * m₂)

theorem divisorConv_def (d₁ d₂ : ℝ →₀ ℤ) :
    divisorConv d₁ d₂ =
      d₁.sum fun α₁ m₁ ↦ d₂.sum fun α₂ m₂ ↦ Finsupp.single (α₁ + α₂) (m₁ * m₂) :=
  rfl

@[simp, grind =] theorem divisorConv_zero_left (d : ℝ →₀ ℤ) : divisorConv 0 d = 0 := by
  simp [divisorConv_def]

@[simp, grind =] theorem divisorConv_zero_right (d : ℝ →₀ ℤ) : divisorConv d 0 = 0 := by
  simp [divisorConv_def]

@[simp, grind =] theorem divisorConv_single (α₁ α₂ : ℝ) (m₁ m₂ : ℤ) :
    divisorConv (Finsupp.single α₁ m₁) (Finsupp.single α₂ m₂) =
      Finsupp.single (α₁ + α₂) (m₁ * m₂) := by
  rw [divisorConv_def, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Left distributivity of `divisorConv` over divisor addition. -/
theorem divisorConv_add_left (d₁ d₂ d₃ : ℝ →₀ ℤ) :
    divisorConv (d₁ + d₂) d₃ = divisorConv d₁ d₃ + divisorConv d₂ d₃ := by
  rw [divisorConv_def, divisorConv_def, divisorConv_def]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun α₁ m₁ m₂ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, Finsupp.single_add]

/-- Right distributivity of `divisorConv` over divisor addition. -/
theorem divisorConv_add_right (d₁ d₂ d₃ : ℝ →₀ ℤ) :
    divisorConv d₁ (d₂ + d₃) = divisorConv d₁ d₂ + divisorConv d₁ d₃ := by
  rw [divisorConv_def, divisorConv_def, divisorConv_def, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun α₁ m₁ ↦ ?_
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add]

/-- Commutativity of formal real divisor convolution. -/
theorem divisorConv_comm (d₁ d₂ : ℝ →₀ ℤ) : divisorConv d₁ d₂ = divisorConv d₂ d₁ := by
  rw [divisorConv_def, divisorConv_def, Finsupp.sum_comm]
  exact Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_congr fun _ _ ↦ by rw [add_comm, mul_comm]

@[simp, grind =] theorem single_zero_one_divisorConv (d : ℝ →₀ ℤ) :
    divisorConv (Finsupp.single 0 1) d = d := by
  rw [divisorConv_def, Finsupp.sum_single_index (by simp)]; simp

@[simp, grind =] theorem divisorConv_single_zero_one (d : ℝ →₀ ℤ) :
    divisorConv d (Finsupp.single 0 1) = d := by
  rw [divisorConv_comm, single_zero_one_divisorConv]

/-- Associativity of formal real divisor convolution. -/
theorem divisorConv_assoc (d₁ d₂ d₃ : ℝ →₀ ℤ) :
    divisorConv (divisorConv d₁ d₂) d₃ = divisorConv d₁ (divisorConv d₂ d₃) := by
  induction d₁ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [divisorConv_add_left, hf, hg]
  | single α₁ m₁ =>
    induction d₂ using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [divisorConv_add_left, divisorConv_add_right, hf, hg]
    | single α₂ m₂ =>
      induction d₃ using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [divisorConv_add_right, hf, hg]
      | single α₃ m₃ => simp only [divisorConv_single, add_assoc, mul_assoc]

/-- Iterated additive convolution power $d^{\ast r}$ of a formal real divisor `d : ℝ →₀ ℤ`. -/
noncomputable def divisorConvPow (d : ℝ →₀ ℤ) : ℕ → (ℝ →₀ ℤ)
  | 0 => Finsupp.single 0 1
  | r + 1 => divisorConv (divisorConvPow d r) d

@[simp, grind =] theorem divisorConvPow_zero (d : ℝ →₀ ℤ) :
    divisorConvPow d 0 = Finsupp.single 0 1 := rfl

@[simp, grind =] theorem divisorConvPow_succ (d : ℝ →₀ ℤ) (r : ℕ) :
    divisorConvPow d (r + 1) = divisorConv (divisorConvPow d r) d := rfl

/-- The first convolution power of a real divisor `d` equals `d`. -/
@[grind =] theorem divisorConvPow_one (d : ℝ →₀ ℤ) : divisorConvPow d 1 = d := by simp

/-- The Kurokawa tensor product $f_1 \otimes f_2 : \mathbb{C} \to \mathbb{C}$ of complex functions,
defined by evaluating the additive convolution of their real divisors. -/
noncomputable def kurokawaTensor (f₁ f₂ : ℂ → ℂ) : ℂ → ℂ :=
  evalRealDivisor (divisorConv (realDivisor f₁) (realDivisor f₂))

theorem kurokawaTensor_def (f₁ f₂ : ℂ → ℂ) :
    kurokawaTensor f₁ f₂ = evalRealDivisor (divisorConv (realDivisor f₁) (realDivisor f₂)) := rfl

/-- Commutativity of the Kurokawa tensor product on complex functions. -/
theorem kurokawaTensor_comm (f₁ f₂ : ℂ → ℂ) : kurokawaTensor f₁ f₂ = kurokawaTensor f₂ f₁ := by
  rw [kurokawaTensor_def, kurokawaTensor_def, divisorConv_comm]

/-- Associativity of the Kurokawa tensor product on complex functions. -/
theorem kurokawaTensor_assoc (f₁ f₂ f₃ : ℂ → ℂ) :
    kurokawaTensor (kurokawaTensor f₁ f₂) f₃ = kurokawaTensor f₁ (kurokawaTensor f₂ f₃) := by
  simp only [kurokawaTensor_def, realDivisor_evalRealDivisor, divisorConv_assoc]

/-- The `r`-fold Kurokawa tensor power $f^{\otimes r} : \mathbb{C} \to \mathbb{C}$, defined
uniformly for all `r : ℕ` via `divisorConvPow (realDivisor f) r`. -/
noncomputable def kurokawaTensorPow (f : ℂ → ℂ) (r : ℕ) : ℂ → ℂ :=
  evalRealDivisor (divisorConvPow (realDivisor f) r)

theorem kurokawaTensorPow_def (f : ℂ → ℂ) (r : ℕ) :
    kurokawaTensorPow f r = evalRealDivisor (divisorConvPow (realDivisor f) r) := rfl

@[simp, grind =] theorem kurokawaTensorPow_zero (f : ℂ → ℂ) (s : ℂ) :
    kurokawaTensorPow f 0 s = s := by simp [kurokawaTensorPow_def]

@[simp, grind =] theorem kurokawaTensorPow_succ (f : ℂ → ℂ) (r : ℕ) :
    kurokawaTensorPow f (r + 1) = kurokawaTensor (kurokawaTensorPow f r) f := by
  simp [kurokawaTensorPow_def, kurokawaTensor_def]

/-- If `f` has real divisor `d`, its first Kurokawa tensor power agrees with `f` outside
`d.support`. -/
theorem HasRealDivisor.kurokawaTensorPow_one_eq {f : ℂ → ℂ} {d : ℝ →₀ ℤ}
    (hf : HasRealDivisor f d) {s : ℂ} (hs : ∀ α ∈ d.support, s ≠ (α : ℂ)) :
    kurokawaTensorPow f 1 s = f s := by
  rw [kurokawaTensorPow_def, divisorConvPow_one, hf.realDivisor_eq, hf s hs]

/-- The rational function $z \mapsto 1 - 1 / z$ has real divisor $(1) - (0)$. -/
theorem hasRealDivisor_one_sub_one_div :
    HasRealDivisor (fun z : ℂ ↦ 1 - 1 / z)
      (Finsupp.single (1 : ℝ) 1 + Finsupp.single (0 : ℝ) (-1)) := by
  intro s hs
  let d := Finsupp.single (1 : ℝ) (1 : ℤ) + Finsupp.single (0 : ℝ) (-1 : ℤ)
  have h0_mem : (0 : ℝ) ∈ d.support := by
    rw [Finsupp.mem_support_iff]
    simp [d]
  have hs0 : s ≠ 0 := by
    simpa using hs 0 h0_mem
  have hdisj : Disjoint (Finsupp.single (1 : ℝ) (1 : ℤ)).support
      (Finsupp.single (0 : ℝ) (-1 : ℤ)).support := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₀
    have h1 : x = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hx₁)
    have h0 : x = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hx₀)
    linarith
  rw [evalRealDivisor_add_of_disjoint hdisj, evalRealDivisor_single, evalRealDivisor_single]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, zpow_one, zpow_neg_one]
  field_simp [hs0]

private lemma sum_divisorConv_single (S : Finset ℕ) (c : ℕ → ℤ) (α : ℝ) (m : ℤ) :
    divisorConv (∑ j ∈ S, Finsupp.single (j : ℝ) (c j)) (Finsupp.single α m) =
      ∑ j ∈ S, Finsupp.single ((j : ℝ) + α) (c j * m) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, divisorConv_add_left, divisorConv_single, ih, Finset.sum_insert hi]

/-- Explicit binomial expansion of the `r`-fold divisor convolution power of $(1) - (0)$. -/
theorem divisorConvPow_one_sub_one_div (r : ℕ) :
    divisorConvPow (Finsupp.single (1 : ℝ) 1 + Finsupp.single (0 : ℝ) (-1)) r =
      ∑ j ∈ Finset.range (r + 1),
        Finsupp.single (j : ℝ) ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ)) := by
  let coeff (n j : ℕ) : ℤ := (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ)
  change divisorConvPow _ r = ∑ j ∈ Finset.range (r + 1), Finsupp.single (j : ℝ) (coeff r j)
  induction r with
  | zero => simp [coeff]
  | succ r ih =>
    rw [divisorConvPow_succ, ih, divisorConv_add_right, sum_divisorConv_single,
      sum_divisorConv_single]
    simp only [mul_one, mul_neg_one, add_zero]
    have hcast : ∀ j : ℕ, (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := fun j ↦ by push_cast; rfl
    simp_rw [hcast]
    rw [Finset.sum_range_succ _ r, Finset.sum_range_succ' _ r]
    have hcombine :
        (∑ j ∈ Finset.range r, Finsupp.single ((j + 1 : ℕ) : ℝ) (coeff r j) +
          Finsupp.single ((r + 1 : ℕ) : ℝ) (coeff r r)) +
        (∑ j ∈ Finset.range r, Finsupp.single ((j + 1 : ℕ) : ℝ) (-coeff r (j + 1)) +
          Finsupp.single ((0 : ℕ) : ℝ) (-coeff r 0)) =
        (∑ j ∈ Finset.range r,
            (Finsupp.single ((j + 1 : ℕ) : ℝ) (coeff r j) +
              Finsupp.single ((j + 1 : ℕ) : ℝ) (-coeff r (j + 1)))) +
          Finsupp.single ((0 : ℕ) : ℝ) (-coeff r 0) +
          Finsupp.single ((r + 1 : ℕ) : ℝ) (coeff r r) := by
      rw [Finset.sum_add_distrib]
      abel
    rw [hcombine, Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ' _ r]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [← Finsupp.single_add]
        congr 1
        dsimp [coeff]
        have hsub : r - j = (r - (j + 1)) + 1 := by omega
        have hsub2 : r + 1 - (j + 1) = r - j := by omega
        rw [hsub2, hsub, pow_succ, Nat.choose_succ_succ, Nat.cast_add]
        ring
      · congr 1
        simp [coeff, pow_succ]
    · simp [coeff]

/-- Closed binomial product formula for the `r`-fold Kurokawa tensor power of
$z \mapsto 1 - 1 / z$. -/
theorem kurokawaTensorPow_one_sub_one_div (r : ℕ) (s : ℂ) :
    kurokawaTensorPow (fun z : ℂ ↦ 1 - 1 / z) r s =
      ∏ j ∈ Finset.range (r + 1),
        (s - (j : ℂ)) ^ ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ)) := by
  rw [kurokawaTensorPow_def, hasRealDivisor_one_sub_one_div.realDivisor_eq,
    divisorConvPow_one_sub_one_div]
  have hinj : Set.InjOn (Nat.cast : ℕ → ℝ) (Finset.range (r + 1)) :=
    Nat.cast_injective.injOn
  simpa using evalRealDivisor_sum_single (Finset.range (r + 1)) hinj
    (fun j ↦ (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ)) s

/-- Nonvanishing of `kurokawaTensorPow (fun z ↦ 1 - 1 / z) r s` away from `{0, 1, ..., r}`. -/
theorem kurokawaTensorPow_one_sub_one_div_ne_zero {r : ℕ} {s : ℂ}
    (hs : ∀ j ≤ r, s ≠ (j : ℂ)) :
    kurokawaTensorPow (fun z : ℂ ↦ 1 - 1 / z) r s ≠ 0 := by
  rw [kurokawaTensorPow_one_sub_one_div]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact zpow_ne_zero _ (sub_ne_zero.mpr (hs j (Nat.lt_succ_iff.mp hj)))

/-- Closed binomial product formula for $((1 - 1 / s)^{\otimes r})^{-1}$. -/
theorem inv_kurokawaTensorPow_one_sub_one_div (r : ℕ) (s : ℂ) :
    (kurokawaTensorPow (fun z : ℂ ↦ 1 - 1 / z) r s)⁻¹ =
      ∏ j ∈ Finset.range (r + 1),
        (s - (j : ℂ)) ^ ((-1 : ℤ) ^ (r - j + 1) * (r.choose j : ℤ)) := by
  rw [kurokawaTensorPow_one_sub_one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← zpow_neg]
  congr 1
  rw [pow_succ]
  ring

/-! ### 3. Exponential polynomial evaluation on `(1, ∞)` and linear independence -/

/-- Evaluates a formal finite complex exponential polynomial `m : ℂ →₀ ℂ` at `u ∈ ℝ` via
$N(u) = \sum_{\alpha \in \mathrm{supp}(m)} m(\alpha) u^\alpha$. -/
noncomputable def evalExpPoly (m : ℂ →₀ ℂ) (u : ℝ) : ℂ :=
  ∑ α ∈ m.support, m α * (u : ℂ) ^ α

theorem evalExpPoly_def (m : ℂ →₀ ℂ) (u : ℝ) :
    evalExpPoly m u = ∑ α ∈ m.support, m α * (u : ℂ) ^ α :=
  rfl

@[simp, grind =] theorem evalExpPoly_zero (u : ℝ) : evalExpPoly 0 u = 0 := by
  simp [evalExpPoly_def]

@[simp, grind =] theorem evalExpPoly_single (α c : ℂ) (u : ℝ) :
    evalExpPoly (Finsupp.single α c) u = c * (u : ℂ) ^ α := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [evalExpPoly_def, Finsupp.support_single α hc, Finset.sum_singleton,
      Finsupp.single_eq_same]

@[simp, grind =] theorem evalExpPoly_add (m₁ m₂ : ℂ →₀ ℂ) (u : ℝ) :
    evalExpPoly (m₁ + m₂) u = evalExpPoly m₁ u + evalExpPoly m₂ u := by
  change (m₁ + m₂).sum (fun α c ↦ c * (u : ℂ) ^ α) =
    m₁.sum (fun α c ↦ c * (u : ℂ) ^ α) + m₂.sum (fun α c ↦ c * (u : ℂ) ^ α)
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

@[simp, grind =] theorem evalExpPoly_neg (m : ℂ →₀ ℂ) (u : ℝ) :
    evalExpPoly (-m) u = -evalExpPoly m u := by
  rw [evalExpPoly_def, evalExpPoly_def, Finsupp.support_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [Finsupp.coe_neg, Pi.neg_apply, neg_mul]

@[simp, grind =] theorem evalExpPoly_sub (m₁ m₂ : ℂ →₀ ℂ) (u : ℝ) :
    evalExpPoly (m₁ - m₂) u = evalExpPoly m₁ u - evalExpPoly m₂ u := by
  rw [sub_eq_add_neg, evalExpPoly_add, evalExpPoly_neg, sub_eq_add_neg]

@[simp, grind =] theorem evalExpPoly_smul (c : ℂ) (m : ℂ →₀ ℂ) (u : ℝ) :
    evalExpPoly (c • m) u = c * evalExpPoly m u := by
  change (c • m).sum (fun α a ↦ a * (u : ℂ) ^ α) = c * m.sum (fun α a ↦ a * (u : ℂ) ^ α)
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by ring

/-- Additive convolution of formal complex exponential polynomials `m₁, m₂ : ℂ →₀ ℂ`. -/
noncomputable def expPolyConv (m₁ m₂ : ℂ →₀ ℂ) : ℂ →₀ ℂ :=
  m₁.sum fun α₁ c₁ ↦ m₂.sum fun α₂ c₂ ↦ Finsupp.single (α₁ + α₂) (c₁ * c₂)

theorem expPolyConv_def (m₁ m₂ : ℂ →₀ ℂ) :
    expPolyConv m₁ m₂ =
      m₁.sum fun α₁ c₁ ↦ m₂.sum fun α₂ c₂ ↦ Finsupp.single (α₁ + α₂) (c₁ * c₂) :=
  rfl

@[simp, grind =] theorem expPolyConv_zero_left (m : ℂ →₀ ℂ) : expPolyConv 0 m = 0 := by
  simp [expPolyConv_def]

@[simp, grind =] theorem expPolyConv_zero_right (m : ℂ →₀ ℂ) : expPolyConv m 0 = 0 := by
  simp [expPolyConv_def]

@[simp, grind =] theorem expPolyConv_single (α₁ c₁ α₂ c₂ : ℂ) :
    expPolyConv (Finsupp.single α₁ c₁) (Finsupp.single α₂ c₂) =
      Finsupp.single (α₁ + α₂) (c₁ * c₂) := by
  rw [expPolyConv_def, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Left distributivity of `expPolyConv` over addition. -/
theorem expPolyConv_add_left (m₁ m₂ m₃ : ℂ →₀ ℂ) :
    expPolyConv (m₁ + m₂) m₃ = expPolyConv m₁ m₃ + expPolyConv m₂ m₃ := by
  rw [expPolyConv_def, expPolyConv_def, expPolyConv_def]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun α₁ c₁ c₂ ↦ ?_
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun α₂ c₃ ↦ ?_
  rw [add_mul, Finsupp.single_add]

/-- Right distributivity of `expPolyConv` over addition. -/
theorem expPolyConv_add_right (m₁ m₂ m₃ : ℂ →₀ ℂ) :
    expPolyConv m₁ (m₂ + m₃) = expPolyConv m₁ m₂ + expPolyConv m₁ m₃ := by
  rw [expPolyConv_def, expPolyConv_def, expPolyConv_def, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun α₁ c₁ ↦ ?_
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun α₂ c₂ c₃ ↦ ?_
  rw [mul_add, Finsupp.single_add]

/-- Evaluating `expPolyConv m₁ m₂` at any nonzero real `u` multiplies their evaluations. -/
theorem evalExpPoly_expPolyConv {m₁ m₂ : ℂ →₀ ℂ} {u : ℝ} (hu : u ≠ 0) :
    evalExpPoly (expPolyConv m₁ m₂) u = evalExpPoly m₁ u * evalExpPoly m₂ u := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  induction m₁ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [expPolyConv_add_left, evalExpPoly_add, hf, hg, add_mul]
  | single α₁ c₁ =>
    induction m₂ using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [expPolyConv_add_right, evalExpPoly_add, hf, hg, mul_add]
    | single α₂ c₂ =>
      simp only [expPolyConv_single, evalExpPoly_single, Complex.cpow_add _ _ huC]
      ring

/-- Embeds a complex polynomial `P ∈ ℂ[X]` into formal exponential polynomials `ℂ →₀ ℂ` by sending
each monomial $c X^n$ to $c u^n$. -/
noncomputable def polynomialToExpPoly (P : Polynomial ℂ) : ℂ →₀ ℂ :=
  P.sum fun n c ↦ Finsupp.single (n : ℂ) c

theorem polynomialToExpPoly_def (P : Polynomial ℂ) :
    polynomialToExpPoly P = P.sum fun n c ↦ Finsupp.single (n : ℂ) c :=
  rfl

@[simp, grind =]
theorem evalExpPoly_polynomialToExpPoly (P : Polynomial ℂ) (u : ℝ) :
    evalExpPoly (polynomialToExpPoly P) u = P.eval (u : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : polynomialToExpPoly (p + q) = polynomialToExpPoly p + polynomialToExpPoly q :=
      Polynomial.sum_add_index p q _ (fun _ ↦ Finsupp.single_zero _)
        (fun _ _ _ ↦ Finsupp.single_add _ _ _)
    rw [hadd, evalExpPoly_add, hp, hq, Polynomial.eval_add]
  | monomial n c =>
    have hmon : polynomialToExpPoly (Polynomial.monomial n c) = Finsupp.single (n : ℂ) c :=
      Polynomial.sum_monomial_index c _ (Finsupp.single_zero _)
    rw [hmon, evalExpPoly_single, Polynomial.eval_monomial, Complex.cpow_natCast]

private lemma iteratedDeriv_sum_cexp (S : Finset ℂ) (k : ℕ) :
    ∀ (c : ℂ → ℂ) (z : ℂ),
      iteratedDeriv k (fun w : ℂ ↦ ∑ α ∈ S, c α * Complex.exp (α * w)) z =
        ∑ α ∈ S, (c α * α ^ k) * Complex.exp (α * z) := by
  induction k with
  | zero =>
    intro c z
    simp
  | succ k ih =>
    intro c z
    rw [iteratedDeriv_succ']
    have hderiv :
        deriv (fun w : ℂ ↦ ∑ α ∈ S, c α * Complex.exp (α * w)) =
          fun w : ℂ ↦ ∑ α ∈ S, (c α * α) * Complex.exp (α * w) := by
      ext w
      have hdiff : ∀ α ∈ S, DifferentiableAt ℂ (fun y : ℂ ↦ c α * Complex.exp (α * y)) w :=
        fun α _ ↦ (differentiableAt_const (c α)).mul
          (((differentiableAt_const α).mul differentiableAt_id).cexp)
      rw [deriv_fun_sum hdiff]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hd : HasDerivAt (fun y : ℂ ↦ c α * Complex.exp (α * y))
          (c α * (Complex.exp (α * w) * (α * 1))) w :=
        (((hasDerivAt_id w).const_mul α).cexp).const_mul (c α)
      rw [hd.deriv]
      ring
    rw [hderiv, ih (fun α ↦ c α * α) z]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [pow_succ]; ring

/-- If a finite complex exponential polynomial `m : ℂ →₀ ℂ` vanishes identically on `(1, ∞)`, then
`m = 0`. -/
theorem eq_zero_of_evalExpPoly_eqOn_zero_Ioi_one {m : ℂ →₀ ℂ}
    (h : Set.EqOn (evalExpPoly m) 0 (Set.Ioi 1)) : m = 0 := by
  let G : ℂ → ℂ := fun z ↦ ∑ α ∈ m.support, m α * Complex.exp (α * z)
  have hG_diff : Differentiable ℂ G := by
    intro z
    refine DifferentiableAt.fun_sum fun α _ ↦ ?_
    exact (differentiableAt_const (m α)).mul
      (((differentiableAt_const α).mul differentiableAt_id).cexp)
  have hG_ana : AnalyticOnNhd ℂ G Set.univ :=
    fun z _ ↦ hG_diff.analyticAt z
  have hG_pos : ∀ t : ℝ, 0 < t → G (t : ℂ) = 0 := by
    intro t ht
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_ne : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp_pos.ne'
    have hlog : Complex.log (Real.exp t : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_log hexp_pos.le, Real.log_exp]
    have hEq : G (t : ℂ) = evalExpPoly m (Real.exp t) := by
      rw [evalExpPoly_def]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Complex.cpow_def_of_ne_zero hexp_ne, hlog, mul_comm (t : ℂ) α]
    rw [hEq]
    exact h hexp_gt
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = (0 : ℂ → ℂ) z := by
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let zn : ℕ → ℂ := fun n ↦ (ε n : ℂ)
    have htend_real : Filter.Tendsto ε Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_c : Filter.Tendsto zn Filter.atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp htend_real
    have htend_ne : Filter.Tendsto zn Filter.atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zn htend_c ?_
      refine Filter.Eventually.of_forall fun n ↦ ?_
      rw [Set.mem_compl_singleton_iff]
      have hpos : 0 < ε n := by dsimp [ε]; positivity
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [Filter.Frequently]
    intro hev
    rcases (htend_ne.eventually hev).exists with ⟨n, hn⟩
    have hpos : 0 < ε n := by dsimp [ε]; positivity
    exact hn (hG_pos (ε n) hpos)
  have hG_zero : G = (fun _ ↦ (0 : ℂ)) :=
    hG_ana.eq_of_frequently_eq analyticOnNhd_const hfreq
  have hsum_zero : ∀ k : ℕ, ∑ α ∈ m.support, m α * α ^ k = 0 := by
    intro k
    have hk := iteratedDeriv_sum_cexp m.support k m 0
    change iteratedDeriv k G 0 = _ at hk
    rw [hG_zero, iteratedDeriv_const] at hk
    have h0 : (if k = 0 then (0 : ℂ) else 0) = 0 := by split_ifs <;> rfl
    rw [h0] at hk
    simpa using hk.symm
  let e : Fin m.support.card ≃ m.support := m.support.equivFin.symm
  let f : Fin m.support.card → ℂ := fun j ↦ (e j : ℂ)
  let v : Fin m.support.card → ℂ := fun j ↦ m (e j)
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfv : ∀ i : Fin m.support.card, (∑ j : Fin m.support.card, v j * f j ^ (i : ℕ)) = 0 := by
    intro i
    have hbij :
        ∑ j : Fin m.support.card, v j * f j ^ (i : ℕ) =
          ∑ α ∈ m.support, m α * α ^ (i : ℕ) := by
      rw [← Finset.sum_attach m.support (fun α ↦ m α * α ^ (i : ℕ))]
      exact Equiv.sum_comp e (fun x : m.support ↦ m x.1 * x.1 ^ (i : ℕ))
    rw [hbij, hsum_zero]
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hfv
  ext α
  by_cases hα : α ∈ m.support
  · have hj := congrFun hv0 (m.support.equivFin ⟨α, hα⟩)
    simpa [v, e] using hj
  · exact Finsupp.notMem_support_iff.mp hα

/-- Two formal complex exponential polynomials agree on `(1, ∞)` if and only if they are equal. -/
theorem evalExpPoly_eqOn_Ioi_one_iff {m₁ m₂ : ℂ →₀ ℂ} :
    Set.EqOn (evalExpPoly m₁) (evalExpPoly m₂) (Set.Ioi 1) ↔ m₁ = m₂ := by
  refine ⟨fun h ↦ sub_eq_zero.mp (eq_zero_of_evalExpPoly_eqOn_zero_Ioi_one fun u hu ↦ ?_), ?_⟩
  · rw [evalExpPoly_sub, Pi.zero_apply, sub_eq_zero]; exact h hu
  · rintro rfl; exact Set.eqOn_refl _ _

end Papers.arxiv_1304_2472

end
