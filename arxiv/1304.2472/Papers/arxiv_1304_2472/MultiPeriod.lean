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
public import Papers.arxiv_1304_2472.AbsoluteZeta

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Multi-Period Multiple Hurwitz Zeta, Gamma, and Sine Functions and Linear Group Applications

Formalizes the multi-period negative-order multiple zeta, gamma, and sine functions and their
applications to linear algebraic groups from Section 2 of Kurokawa and Ochiai (`arXiv:1304.2472v1`,
pp. 5–6):

1. **Multi-period functions of negative integer order**: `multiPeriodHurwitzZeta`
   ($\zeta_{-r}(w; x, \underline{\omega})$), `multiPeriodGamma`
   ($\Gamma_{-r}(x, \underline{\omega})$), `multiPeriodSine` ($S_{-r}(x, \underline{\omega})$), and
   unit-period specializations (`multiPeriodHurwitzZeta_const_one`, `multiPeriodGamma_const_one`).
2. **Integral, product, and reflection identities**: Laplace–Euler integral representation on
   $(0, \infty)$ (`integrableOn_multiPeriodHurwitz_Ioi`, `multiPeriodHurwitzZeta_eq_integral_Ioi`),
   punctured-plane rational product formula (`multiPeriodGamma_eq_prod`), reflection identity
   (`multiPeriodGamma_reflection`), sine triviality $S_{-r}(x, \underline{\omega}) = 1$ for
   $r \ge 1$ (`multiPeriodSine_eq_one`), and counterexamples to the two display misprints
   (`multiPeriodHurwitzZeta_ne_integral_zero_to_w`, `multiPeriodGamma_ne_prod_neg_one_pow`).
3. **Applications to $\mathbb{SL}(2)$, $\mathbb{SL}(r)$, and $\mathbb{GL}(r)$**: canonical period
   tuples `glPeriods` and `slPeriods`, evaluations of `schemeAbsHurwitzZeta` and `schemeAbsZeta`
   for `Matrix.GeneralLinearGroup (Fin r)` and `Matrix.SpecialLinearGroup (Fin r)`, reflection
   functional equations deduced from `multiPeriodSine_eq_one`, and explicit benchmarks at $r = 3$,
   $s = 10$ (`schemeAbsZeta_gl3_ten`, `schemeAbsZeta_sl3_ten`).

## Main declarations

* `multiPeriodHurwitzZeta`, `multiPeriodGamma`, `multiPeriodSine`,
  `multiPeriodHurwitzZeta_zero_rank`, `multiPeriodHurwitzZeta_zero_left`,
  `multiPeriodHurwitzZeta_const_one`
* `integrableOn_multiPeriodHurwitz_Ioi`, `multiPeriodHurwitzZeta_eq_integral_Ioi`,
  `multiPeriodHurwitzZeta_ne_integral_zero_to_w`
* `multiPeriodGamma_eq_prod`, `multiPeriodGamma_ne_zero`, `multiPeriodGamma_const_one`,
  `multiPeriodGamma_ne_prod_neg_one_pow`, `multiPeriodGamma_reflection`,
  `multiPeriodSine_eq_one`, `multiPeriodSine_zero_rank`
* `glPeriods`, `glPeriods_pos`, `sum_glPeriods`, `slPeriods`, `slPeriods_pos`, `sum_slPeriods`
* `multiPeriodGamma_slPeriods_two`, `schemeAbsZeta_sl2_eq_multiPeriodGamma`
* `schemeAbsHurwitzZeta_generalLinearGroup`, `schemeAbsZeta_generalLinearGroup`,
  `schemeAbsHurwitzZeta_specialLinearGroup`, `schemeAbsZeta_specialLinearGroup`
* `schemeAbsZeta_generalLinearGroup_funcEq`, `schemeAbsZeta_specialLinearGroup_funcEq`,
  `schemeAbsZeta_gl3_ten`, `schemeAbsZeta_sl3_ten`

## Source correspondence

Section 2 (`arXiv:1304.2472v1`, pp. 5–6, lines 361–423): definitions and $(1, \dots, 1)$
specialization (lines 361–377), integral, product, and $S_{-r} = 1$ formulas (lines 378–388), and
$\mathbb{SL}(2)$, $\mathbb{SL}(r)$, $\mathbb{GL}(r)$ evaluations and functional equations
(lines 389–423).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1304_2472

/-! ### 1. Multi-period definitions and unit-period specialization -/

/-- The multi-period Hurwitz zeta function of negative integer order `-r` associated to periods
`ω : Fin r → ℝ`:
$\zeta_{-r}(w; x, \underline{\omega}) = \sum_{I \subseteq \{1, \dots, r\}} (-1)^{|I|}
(x + \sum_{i \in I} \omega_i)^{-w}$. -/
noncomputable def multiPeriodHurwitzZeta {r : ℕ} (ω : Fin r → ℝ) (w x : ℂ) : ℂ :=
  ∑ I : Finset (Fin r), (-1 : ℂ) ^ I.card * (x + ∑ i ∈ I, (ω i : ℂ)) ^ (-w)

theorem multiPeriodHurwitzZeta_def {r : ℕ} (ω : Fin r → ℝ) (w x : ℂ) :
    multiPeriodHurwitzZeta ω w x =
      ∑ I : Finset (Fin r), (-1 : ℂ) ^ I.card * (x + ∑ i ∈ I, (ω i : ℂ)) ^ (-w) := rfl

/-- The multi-period multiple gamma function of negative integer order `-r` associated to periods
`ω : Fin r → ℝ`, defined by meromorphic continuation in `x` from an open right half-plane of
$\exp(\partial_w \zeta_{-r}(w; x, \underline{\omega})|_{w = 0})$. -/
noncomputable def multiPeriodGamma {r : ℕ} (ω : Fin r → ℝ) (x : ℂ) : ℂ :=
  Complex.rhpContinuation
    (fun x' ↦ Complex.exp (deriv (fun w ↦ multiPeriodHurwitzZeta ω w x') 0)) x

theorem multiPeriodGamma_def {r : ℕ} (ω : Fin r → ℝ) (x : ℂ) :
    multiPeriodGamma ω x = Complex.rhpContinuation
      (fun x' ↦ Complex.exp (deriv (fun w ↦ multiPeriodHurwitzZeta ω w x') 0)) x := rfl

/-- The multi-period multiple sine function of negative integer order `-r` associated to periods
`ω : Fin r → ℝ`:
$S_{-r}(x, \underline{\omega}) = \Gamma_{-r}(x, \underline{\omega})^{-1}
\Gamma_{-r}(-(\omega_1 + \dots + \omega_r) - x, \underline{\omega})^{(-1)^r}$. -/
noncomputable def multiPeriodSine {r : ℕ} (ω : Fin r → ℝ) (x : ℂ) : ℂ :=
  (multiPeriodGamma ω x)⁻¹ *
    (multiPeriodGamma ω (-(∑ i : Fin r, (ω i : ℂ)) - x)) ^ ((-1 : ℤ) ^ r)

theorem multiPeriodSine_def {r : ℕ} (ω : Fin r → ℝ) (x : ℂ) :
    multiPeriodSine ω x = (multiPeriodGamma ω x)⁻¹ *
      (multiPeriodGamma ω (-(∑ i : Fin r, (ω i : ℂ)) - x)) ^ ((-1 : ℤ) ^ r) := rfl

private lemma univ_finset_fin_zero : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
  ext I; rw [Finset.eq_empty_of_isEmpty I]; simp only [Finset.mem_univ, Finset.mem_singleton]

private lemma forall_finset_fin_zero {P : Finset (Fin 0) → Prop} :
    (∀ I : Finset (Fin 0), P I) ↔ P ∅ :=
  ⟨fun h ↦ h ∅, fun h I ↦ by rwa [Finset.eq_empty_of_isEmpty I]⟩

/-- At rank `r = 0`, `multiPeriodHurwitzZeta ω w x` reduces to `x ^ (-w)`. -/
@[simp, grind =]
theorem multiPeriodHurwitzZeta_zero_rank (ω : Fin 0 → ℝ) (w x : ℂ) :
    multiPeriodHurwitzZeta ω w x = x ^ (-w) := by
  rw [multiPeriodHurwitzZeta_def, univ_finset_fin_zero, Finset.sum_singleton]; simp

private def finSuccEmb (n : ℕ) : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩

@[simp]
private lemma finSuccEmb_apply {n : ℕ} (j : Fin n) : finSuccEmb n j = j.succ := rfl

private lemma zero_notMem_map_finSuccEmb {n : ℕ} (J : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∉ J.map (finSuccEmb n) := by simp

private noncomputable def finsetFinSuccEquiv (n : ℕ) :
    Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) where
  toFun p := if p.1 then insert 0 (p.2.map (finSuccEmb n)) else p.2.map (finSuccEmb n)
  invFun I := (decide (0 ∈ I), I.preimage Fin.succ (Fin.succ_injective n).injOn)
  left_inv p := by
    rcases p with ⟨b, J⟩
    ext1
    · cases b <;> simp [zero_notMem_map_finSuccEmb J]
    · ext j; cases b <;> simp
  right_inv I := by
    ext k
    by_cases h0 : (0 : Fin (n + 1)) ∈ I
    · simp only [h0, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_map, finSuccEmb_apply]
      exact Fin.cases (by simp [h0]) (fun _ ↦ by simp) k
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_map, finSuccEmb_apply]
      exact Fin.cases (by simp [h0]) (fun _ ↦ by simp) k

private lemma card_map_finSuccEmb {n : ℕ} (J : Finset (Fin n)) :
    (J.map (finSuccEmb n)).card = J.card := Finset.card_map _

private lemma card_insert_zero_map_finSuccEmb {n : ℕ} (J : Finset (Fin n)) :
    (insert (0 : Fin (n + 1)) (J.map (finSuccEmb n))).card = J.card + 1 := by
  rw [Finset.card_insert_of_notMem (zero_notMem_map_finSuccEmb J), Finset.card_map]

private lemma sum_map_finSuccEmb {M : Type*} [AddCommMonoid M] {n : ℕ} (J : Finset (Fin n))
    (g : Fin (n + 1) → M) : ∑ i ∈ J.map (finSuccEmb n), g i = ∑ j ∈ J, g j.succ := by simp

private lemma sum_insert_zero_map_finSuccEmb {M : Type*} [AddCommMonoid M] {n : ℕ}
    (J : Finset (Fin n)) (g : Fin (n + 1) → M) :
    ∑ i ∈ insert (0 : Fin (n + 1)) (J.map (finSuccEmb n)), g i = g 0 + ∑ j ∈ J, g j.succ := by
  rw [Finset.sum_insert (zero_notMem_map_finSuccEmb J), Finset.sum_map]; rfl

@[to_additive]
private lemma prod_finset_fin_succ {M : Type*} [CommMonoid M] (n : ℕ)
    (F : Finset (Fin (n + 1)) → M) :
    (∏ I : Finset (Fin (n + 1)), F I) =
      ∏ J : Finset (Fin n), (F (J.map (finSuccEmb n)) * F (insert 0 (J.map (finSuccEmb n)))) := by
  rw [← (finsetFinSuccEquiv n).prod_comp, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, finsetFinSuccEquiv, Equiv.coe_fn_mk, ↓reduceIte,
    Bool.false_eq_true, Finset.prod_mul_distrib]
  exact mul_comm _ _

private lemma forall_finset_fin_succ {n : ℕ} {P : Finset (Fin (n + 1)) → Prop} :
    (∀ I : Finset (Fin (n + 1)), P I) ↔
      ∀ J : Finset (Fin n),
        P (J.map (finSuccEmb n)) ∧ P (insert 0 (J.map (finSuccEmb n))) := by
  refine ⟨fun h J ↦ ⟨h _, h _⟩, fun h I ↦ ?_⟩
  rw [← (finsetFinSuccEquiv n).right_inv I]
  by_cases h0 : (0 : Fin (n + 1)) ∈ I
  · simpa [finsetFinSuccEquiv, h0] using (h (I.preimage Fin.succ (Fin.succ_injective n).injOn)).2
  · simpa [finsetFinSuccEquiv, h0] using (h (I.preimage Fin.succ (Fin.succ_injective n).injOn)).1

/-- For positive rank `1 ≤ r`, `multiPeriodHurwitzZeta ω 0 x = 0` for all `ω` and `x`. -/
theorem multiPeriodHurwitzZeta_zero_left {r : ℕ} (hr : 1 ≤ r) (ω : Fin r → ℝ) (x : ℂ) :
    multiPeriodHurwitzZeta ω 0 x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [multiPeriodHurwitzZeta_def, sum_finset_fin_succ]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  rw [card_map_finSuccEmb, card_insert_zero_map_finSuccEmb]; simp [pow_succ]

private lemma card_mem_range_succ {r : ℕ} (I : Finset (Fin r)) :
    I.card ∈ Finset.range (r + 1) := by
  rw [Finset.mem_range]
  have hle : I.card ≤ r := by simpa using I.card_le_univ
  omega

private lemma filter_card_eq_powersetCard (r k : ℕ) :
    Finset.filter (fun I : Finset (Fin r) ↦ I.card = k) Finset.univ =
      (Finset.univ : Finset (Fin r)).powersetCard k := by
  ext I; simp [Finset.mem_powersetCard]

/-- Unit-period specialization: for $\underline{\omega} = (1, \dots, 1)$,
$\zeta_{-r}(w; x, (1, \dots, 1)) = \sum_{k=0}^r (-1)^k \binom{r}{k} (x + k)^{-w}$. -/
theorem multiPeriodHurwitzZeta_const_one (r : ℕ) (w x : ℂ) :
    multiPeriodHurwitzZeta (fun _ : Fin r ↦ (1 : ℝ)) w x =
      ∑ k ∈ Finset.range (r + 1), ((-1 : ℂ) ^ k * (r.choose k : ℂ)) * (x + (k : ℂ)) ^ (-w) := by
  rw [multiPeriodHurwitzZeta_def,
    ← Finset.sum_fiberwise_of_maps_to (fun I _ ↦ card_mem_range_succ I)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : (∑ I ∈ Finset.filter (fun I : Finset (Fin r) ↦ I.card = k) Finset.univ,
      (-1 : ℂ) ^ I.card * (x + ∑ _i ∈ I, ((1 : ℝ) : ℂ)) ^ (-w)) =
      ∑ _I ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
        (-1 : ℂ) ^ k * (x + (k : ℂ)) ^ (-w) := by
    rw [← filter_card_eq_powersetCard]
    exact Finset.sum_congr rfl fun I hI ↦ by simp [(Finset.mem_filter.mp hI).2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]; ring

/-! ### 2. Integral representation, product formula, sine triviality, and counterexamples -/

private lemma prod_one_sub_fin {n : ℕ} (a : Fin n → ℂ) :
    (∏ i : Fin n, (1 - a i)) = ∑ I : Finset (Fin n), (-1 : ℂ) ^ I.card * ∏ i ∈ I, a i := by
  induction n with
  | zero => rw [Fin.prod_univ_zero, univ_finset_fin_zero, Finset.sum_singleton]; simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun j ↦ a j.succ), Finset.mul_sum, sum_finset_fin_succ]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [card_map_finSuccEmb, card_insert_zero_map_finSuccEmb,
      Finset.prod_insert (zero_notMem_map_finSuccEmb J), Finset.prod_map]
    simp only [finSuccEmb_apply, pow_succ]; ring

private lemma multiPeriodHurwitz_integrand_eq {r : ℕ} (ω : Fin r → ℝ) (w x : ℂ) (t : ℝ) :
    (∏ i : Fin r, ((1 - Real.exp (-t * ω i) : ℝ) : ℂ)) * Complex.exp (-x * (t : ℂ)) *
        (t : ℂ) ^ (w - 1) =
      ∑ I : Finset (Fin r), (-1 : ℂ) ^ I.card *
        ((t : ℂ) ^ (w - 1) * Complex.exp (-(x + ∑ i ∈ I, (ω i : ℂ)) * (t : ℂ))) := by
  have hprod : (∏ i : Fin r, ((1 - Real.exp (-t * ω i) : ℝ) : ℂ)) =
      ∏ i : Fin r, (1 - Complex.exp (-(ω i : ℂ) * (t : ℂ))) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]; congr 2; push_cast; ring
  rw [hprod, prod_one_sub_fin, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Complex.exp_sum, mul_assoc ((-1 : ℂ) ^ I.card), mul_assoc ((-1 : ℂ) ^ I.card),
    ← Complex.exp_add]
  have hexp : (∑ i ∈ I, -(ω i : ℂ) * (t : ℂ)) + -x * (t : ℂ) =
      -(x + ∑ i ∈ I, (ω i : ℂ)) * (t : ℂ) := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]; ring
  rw [hexp]; ring

private lemma re_add_sum_pos {r : ℕ} {ω : Fin r → ℝ} (hω : ∀ i, 0 < ω i) {x : ℂ} (hx : 0 < x.re)
    (I : Finset (Fin r)) : 0 < (x + ∑ i ∈ I, (ω i : ℂ)).re := by
  have hnonneg : 0 ≤ ∑ i ∈ I, ω i := Finset.sum_nonneg fun i _ ↦ (hω i).le
  simp only [Complex.add_re, Complex.re_sum, Complex.ofReal_re]; linarith

/-- For positive periods `∀ i, 0 < ω i`, `0 < x.re`, and `0 < w.re`, the Laplace–Euler integrand
`t ↦ (∏ i, (1 - exp(-t * ω i))) * exp(-x * t) * t ^ (w - 1)` is Bochner integrable on `(0, ∞)`. -/
theorem integrableOn_multiPeriodHurwitz_Ioi {r : ℕ} {ω : Fin r → ℝ} (hω : ∀ i, 0 < ω i)
    {w x : ℂ} (hx : 0 < x.re) (hw : 0 < w.re) :
    IntegrableOn
      (fun t : ℝ ↦ (∏ i : Fin r, ((1 - Real.exp (-t * ω i) : ℝ) : ℂ)) *
        Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w - 1)) (Ioi 0) := by
  rw [funext (multiPeriodHurwitz_integrand_eq ω w x)]
  exact integrable_finsetSum Finset.univ fun I _ ↦
    (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi_complex hw (re_add_sum_pos hω hx I)).const_mul _

/-- Laplace–Euler integral representation on `(0, ∞)`: for `∀ i, 0 < ω i`, `0 < x.re`, and
`0 < w.re`,
$\zeta_{-r}(w; x, \underline{\omega}) = \Gamma(w)^{-1} \int_0^\infty
\prod_{i=1}^r (1 - e^{-t \omega_i}) e^{-x t} t^{w - 1} \, dt$. -/
theorem multiPeriodHurwitzZeta_eq_integral_Ioi {r : ℕ} {ω : Fin r → ℝ} (hω : ∀ i, 0 < ω i)
    {w x : ℂ} (hx : 0 < x.re) (hw : 0 < w.re) :
    multiPeriodHurwitzZeta ω w x =
      (Complex.Gamma w)⁻¹ * ∫ t : ℝ in Ioi 0,
        (∏ i : Fin r, ((1 - Real.exp (-t * ω i) : ℝ) : ℂ)) *
          Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w - 1) := by
  have hGamma : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  have hint : ∀ I ∈ (Finset.univ : Finset (Finset (Fin r))),
      IntegrableOn (fun t : ℝ ↦ (-1 : ℂ) ^ I.card *
        ((t : ℂ) ^ (w - 1) * Complex.exp (-(x + ∑ i ∈ I, (ω i : ℂ)) * (t : ℂ)))) (Ioi 0) :=
    fun I _ ↦ (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi_complex hw
      (re_add_sum_pos hω hx I)).const_mul _
  rw [funext (multiPeriodHurwitz_integrand_eq ω w x), integral_finsetSum Finset.univ hint,
    Finset.mul_sum, multiPeriodHurwitzZeta_def]
  refine (Finset.sum_congr rfl fun I _ ↦ ?_).symm
  rw [integral_const_mul,
    Complex.integral_cpow_mul_exp_neg_mul_Ioi_complex hw (re_add_sum_pos hω hx I)]
  calc
    (Complex.Gamma w)⁻¹ * ((-1 : ℂ) ^ I.card *
        ((x + ∑ i ∈ I, (ω i : ℂ)) ^ (-w) * Complex.Gamma w))
      = (-1 : ℂ) ^ I.card * (x + ∑ i ∈ I, (ω i : ℂ)) ^ (-w) *
          ((Complex.Gamma w)⁻¹ * Complex.Gamma w) := by ring
    _ = (-1 : ℂ) ^ I.card * (x + ∑ i ∈ I, (ω i : ℂ)) ^ (-w) := by
          rw [inv_mul_cancel₀ hGamma, mul_one]

/-- Counterexample at `r = 1`, `ω = (1)`, `w = 1`, `x = 1` (`0 < ω 0`, `0 < w.re`, `0 < x.re`)
showing that $\zeta_{-1}(1; 1, (1)) = 1 / 2$, which strictly exceeds the truncated integral from
`0` to `w = 1`. -/
theorem multiPeriodHurwitzZeta_ne_integral_zero_to_w :
    multiPeriodHurwitzZeta (fun _ : Fin 1 ↦ (1 : ℝ)) 1 1 = 1 / 2 ∧
      multiPeriodHurwitzZeta (fun _ : Fin 1 ↦ (1 : ℝ)) 1 1 ≠
        (Complex.Gamma 1)⁻¹ * ∫ t : ℝ in (0 : ℝ)..1,
          (∏ _i : Fin 1, ((1 - Real.exp (-t * 1) : ℝ) : ℂ)) *
            Complex.exp (-(1 : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((1 : ℂ) - 1) := by
  have hval : multiPeriodHurwitzZeta (fun _ : Fin 1 ↦ (1 : ℝ)) 1 1 = 1 / 2 := by
    rw [multiPeriodHurwitzZeta_const_one, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Complex.cpow_neg_one]
  refine ⟨hval, fun hEq ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) * Real.exp (-t)
  have hg_cont : Continuous g := by fun_prop
  have hintegrand : (fun t : ℝ ↦ (∏ _i : Fin 1, ((1 - Real.exp (-t * 1) : ℝ) : ℂ)) *
        Complex.exp (-(1 : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((1 : ℂ) - 1)) =
      fun t : ℝ ↦ ((g t : ℝ) : ℂ) := by
    ext t
    have hexp : Complex.exp (-(1 : ℂ) * (t : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp only [Fin.prod_univ_one, mul_one, sub_self, Complex.cpow_zero, hexp, g]
    rw [← Complex.ofReal_mul]
  rw [hval, Complex.Gamma_one, inv_one, one_mul, hintegrand,
    intervalIntegral.integral_ofReal] at hEq
  have hre := congrArg Complex.re hEq
  simp only [Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re] at hre
  have hmono : (∫ t : ℝ in (0 : ℝ)..1, g t) ≤ ∫ _t : ℝ in (0 : ℝ)..1, (1 / 4 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hg_cont.intervalIntegrable 0 1) intervalIntegrable_const fun t _ ↦ ?_
    have hsq : 0 ≤ (Real.exp (-t) - 1 / 2) ^ 2 := sq_nonneg _
    dsimp only [g]; nlinarith
  linarith [show (∫ _t : ℝ in (0 : ℝ)..1, (1 / 4 : ℝ)) = 1 / 4 by
    simp [intervalIntegral.integral_const]]

private lemma deriv_multiPeriodHurwitzZeta_zero {r : ℕ} (ω : Fin r → ℝ) {x : ℂ}
    (hx : ∀ I : Finset (Fin r), x + ∑ i ∈ I, (ω i : ℂ) ≠ 0) :
    deriv (fun w ↦ multiPeriodHurwitzZeta ω w x) 0 =
      ∑ I : Finset (Fin r), -((-1 : ℂ) ^ I.card * Complex.log (x + ∑ i ∈ I, (ω i : ℂ))) := by
  rw [funext fun w ↦ multiPeriodHurwitzZeta_def ω w x]
  refine (HasDerivAt.fun_sum fun I _ ↦ ?_).deriv
  exact (((hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl (hx I))).const_mul
    ((-1 : ℂ) ^ I.card)).congr_deriv (by simp)

private lemma differentiableAt_finset_prod_local {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    {z : ℂ} (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun x ↦ ∏ i ∈ S, f i x) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a T ha ih =>
    rw [funext fun x ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a T)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Global finite product formula for `multiPeriodGamma` on the punctured complex plane: for any
`ω : Fin r → ℝ` and `x : ℂ` with `∀ I : Finset (Fin r), x + ∑ i ∈ I, (ω i : ℂ) ≠ 0`,
$\Gamma_{-r}(x, \underline{\omega}) = \prod_{I \subseteq \{1, \dots, r\}}
(x + \sum_{i \in I} \omega_i)^{(-1)^{|I| + 1}}$. -/
theorem multiPeriodGamma_eq_prod {r : ℕ} (ω : Fin r → ℝ) {x : ℂ}
    (hx : ∀ I : Finset (Fin r), x + ∑ i ∈ I, (ω i : ℂ) ≠ 0) :
    multiPeriodGamma ω x =
      ∏ I : Finset (Fin r), (x + ∑ i ∈ I, (ω i : ℂ)) ^ ((-1 : ℤ) ^ (I.card + 1)) := by
  let P : Set ℂ := Set.range (fun I : Finset (Fin r) ↦ -(∑ i ∈ I, (ω i : ℂ)))
  have hP : P.Finite := Set.finite_range _
  let g : ℂ → ℂ := fun x' ↦
    ∏ I : Finset (Fin r), (x' + ∑ i ∈ I, (ω i : ℂ)) ^ ((-1 : ℤ) ^ (I.card + 1))
  have hanal : AnalyticOnNhd ℂ g (Set.univ \ P) := by
    refine DifferentiableOn.analyticOnNhd (fun x' hx' ↦ ?_)
      (Complex.isRightwardDomain_univ.isOpen_diff_finite hP)
    refine (differentiableAt_finset_prod_local Finset.univ _ fun I _ ↦ ?_).differentiableWithinAt
    have hne : x' + ∑ i ∈ I, (ω i : ℂ) ≠ 0 := fun h0 ↦
      hx'.2 ⟨I, eq_neg_of_add_eq_zero_left h0 ▸ rfl⟩
    exact (differentiableAt_id.add_const _).zpow (Or.inl hne)
  have heq : ∀ x' : ℂ, (∑ i : Fin r, |ω i|) < x'.re →
      g x' = Complex.exp (deriv (fun w ↦ multiPeriodHurwitzZeta ω w x') 0) := by
    intro x' hx'
    have hne : ∀ I : Finset (Fin r), x' + ∑ i ∈ I, (ω i : ℂ) ≠ 0 := fun I ↦ by
      have hle : -(∑ i : Fin r, |ω i|) ≤ ∑ i ∈ I, ω i := calc
        -(∑ i : Fin r, |ω i|) ≤ -(∑ i ∈ I, |ω i|) :=
          neg_le_neg (Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (ω i))
        _ = ∑ i ∈ I, -|ω i| := by rw [← Finset.sum_neg_distrib]
        _ ≤ ∑ i ∈ I, ω i := Finset.sum_le_sum fun i _ ↦ neg_abs_le (ω i)
      have hre : 0 < (x' + ∑ i ∈ I, (ω i : ℂ)).re := by
        simp only [Complex.add_re, Complex.re_sum, Complex.ofReal_re]; linarith
      exact fun h0 ↦ by simp [h0] at hre
    rw [deriv_multiPeriodHurwitzZeta_zero ω hne, Complex.exp_sum]
    refine Finset.prod_congr rfl fun I _ ↦ ?_
    rw [← Complex.cpow_intCast, Complex.cpow_def_of_ne_zero (hne I)]
    congr 1; push_cast [pow_succ]; ring
  rw [multiPeriodGamma_def]
  exact Complex.rhpContinuation_eq_of_analyticOnNhd Complex.isRightwardDomain_univ hP hanal heq
    ⟨mem_univ x, by rintro ⟨I, rfl⟩; exact hx I (neg_add_cancel _)⟩

/-- Outside the finite lattice shift set, `multiPeriodGamma ω x` is nonzero. -/
theorem multiPeriodGamma_ne_zero {r : ℕ} (ω : Fin r → ℝ) {x : ℂ}
    (hx : ∀ I : Finset (Fin r), x + ∑ i ∈ I, (ω i : ℂ) ≠ 0) :
    multiPeriodGamma ω x ≠ 0 := by
  rw [multiPeriodGamma_eq_prod ω hx]
  exact Finset.prod_ne_zero_iff.mpr fun I _ ↦ zpow_ne_zero _ (hx I)

private lemma zpow_finset_sum_ne_zero {ι : Type*} (S : Finset ι) {z : ℂ} (hz : z ≠ 0)
    (m : ι → ℤ) : z ^ (∑ i ∈ S, m i) = ∏ i ∈ S, z ^ (m i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hz, ih]

/-- Unit-period specialization of `multiPeriodGamma`: for `x : ℂ` avoiding `{-k | 0 ≤ k ≤ r}`,
$\Gamma_{-r}(x, (1, \dots, 1)) = \prod_{k=0}^r (x + k)^{(-1)^{k + 1} \binom{r}{k}}$. -/
theorem multiPeriodGamma_const_one (r : ℕ) {x : ℂ} (hx : ∀ k ≤ r, x + (k : ℂ) ≠ 0) :
    multiPeriodGamma (fun _ : Fin r ↦ (1 : ℝ)) x =
      ∏ k ∈ Finset.range (r + 1), (x + (k : ℂ)) ^ ((-1 : ℤ) ^ (k + 1) * (r.choose k : ℤ)) := by
  have hxI : ∀ I : Finset (Fin r), x + ∑ _i ∈ I, ((1 : ℝ) : ℂ) ≠ 0 := fun I ↦ by
    simpa using hx I.card (by simpa using I.card_le_univ)
  rw [multiPeriodGamma_eq_prod _ hxI,
    ← Finset.prod_fiberwise_of_maps_to (fun I _ ↦ card_mem_range_succ I)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hprod : (∏ I ∈ Finset.filter (fun I : Finset (Fin r) ↦ I.card = k) Finset.univ,
      (x + ∑ _i ∈ I, ((1 : ℝ) : ℂ)) ^ ((-1 : ℤ) ^ (I.card + 1))) =
      ∏ _I ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
        (x + (k : ℂ)) ^ ((-1 : ℤ) ^ (k + 1)) := by
    rw [← filter_card_eq_powersetCard]
    exact Finset.prod_congr rfl fun I hI ↦ by simp [(Finset.mem_filter.mp hI).2]
  rw [hprod, Finset.prod_const, Finset.card_powersetCard, Finset.card_fin, ← zpow_natCast,
    ← zpow_mul, mul_comm]

/-- Counterexample at `r = 1`, `ω = (2)`, `x = 2` (`0 < ω 0`, `0 < x.re`) showing that
$\Gamma_{-1}(2, (2)) = 2$, whereas the unshifted $(-1)^k$ product evaluates to $1 / 2 \neq 2$. -/
theorem multiPeriodGamma_ne_prod_neg_one_pow :
    multiPeriodGamma (fun _ : Fin 1 ↦ (2 : ℝ)) 2 = 2 ∧
      multiPeriodGamma (fun _ : Fin 1 ↦ (2 : ℝ)) 2 ≠
        ∏ I : Finset (Fin 1), ((2 : ℂ) + ∑ _i ∈ I, ((2 : ℝ) : ℂ)) ^ ((-1 : ℤ) ^ I.card) := by
  have hx : ∀ I : Finset (Fin 1), (2 : ℂ) + ∑ _i ∈ I, ((2 : ℝ) : ℂ) ≠ 0 := by
    simp only [forall_finset_fin_succ, forall_finset_fin_zero, sum_map_finSuccEmb,
      sum_insert_zero_map_finSuccEmb, Finset.sum_empty]
    norm_num
  have hval : multiPeriodGamma (fun _ : Fin 1 ↦ (2 : ℝ)) 2 = 2 := by
    rw [multiPeriodGamma_eq_prod _ hx, prod_finset_fin_succ, univ_finset_fin_zero,
      Finset.prod_singleton, card_map_finSuccEmb, card_insert_zero_map_finSuccEmb,
      sum_map_finSuccEmb, sum_insert_zero_map_finSuccEmb]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, prod_finset_fin_succ, univ_finset_fin_zero, Finset.prod_singleton,
    card_map_finSuccEmb, card_insert_zero_map_finSuccEmb, sum_map_finSuccEmb,
    sum_insert_zero_map_finSuccEmb]
  norm_num

private def complEquiv (α : Type*) [BooleanAlgebra α] : α ≃ α :=
  ⟨compl, compl, compl_compl, compl_compl⟩

@[simp]
private lemma complEquiv_apply {α : Type*} [BooleanAlgebra α] (x : α) :
    complEquiv α x = xᶜ := rfl

private lemma shift_compl_eq {n : ℕ} (ω : Fin n → ℝ) (x : ℂ) (I : Finset (Fin n)) :
    (-(∑ i : Fin n, (ω i : ℂ)) - x) + ∑ i ∈ I, (ω i : ℂ) = -(x + ∑ i ∈ Iᶜ, (ω i : ℂ)) := by
  have htot := (Finset.sum_add_sum_compl I (fun i : Fin n ↦ (ω i : ℂ))).symm
  linear_combination -htot

private lemma shift_compl_ne_zero {n : ℕ} (ω : Fin n → ℝ) {x : ℂ}
    (hx : ∀ I : Finset (Fin n), x + ∑ i ∈ I, (ω i : ℂ) ≠ 0) (I : Finset (Fin n)) :
    (-(∑ i : Fin n, (ω i : ℂ)) - x) + ∑ i ∈ I, (ω i : ℂ) ≠ 0 := by
  rw [shift_compl_eq]; exact neg_ne_zero.mpr (hx Iᶜ)

private lemma prod_zpow_finset {ι : Type*} (S : Finset ι) (f : ι → ℂ) (m : ℤ) :
    (∏ i ∈ S, f i) ^ m = ∏ i ∈ S, (f i) ^ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]

private lemma neg_one_zpow_neg_one_pow (n : ℕ) : (-1 : ℂ) ^ ((-1 : ℤ) ^ n) = -1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [pow_mul]; norm_num
  · rw [pow_add, pow_mul]; norm_num

/-- Reflection identity for `multiPeriodGamma` of positive rank `1 ≤ r`: for `x : ℂ` avoiding the
finite lattice shift set,
$\Gamma_{-r}(-(\omega_1 + \dots + \omega_r) - x, \underline{\omega})^{(-1)^r} =
\Gamma_{-r}(x, \underline{\omega})$. -/
theorem multiPeriodGamma_reflection {r : ℕ} (hr : 1 ≤ r) (ω : Fin r → ℝ) {x : ℂ}
    (hx : ∀ I : Finset (Fin r), x + ∑ i ∈ I, (ω i : ℂ) ≠ 0) :
    (multiPeriodGamma ω (-(∑ i : Fin r, (ω i : ℂ)) - x)) ^ ((-1 : ℤ) ^ r) =
      multiPeriodGamma ω x := by
  rw [multiPeriodGamma_eq_prod ω (shift_compl_ne_zero ω hx), multiPeriodGamma_eq_prod ω hx]
  have hbij : (∏ I : Finset (Fin r),
        ((-(∑ i : Fin r, (ω i : ℂ)) - x) + ∑ i ∈ I, (ω i : ℂ)) ^ ((-1 : ℤ) ^ (I.card + 1))) =
      ∏ J : Finset (Fin r), (-(x + ∑ i ∈ J, (ω i : ℂ))) ^ ((-1 : ℤ) ^ (Jᶜ.card + 1)) := by
    rw [← (complEquiv (Finset (Fin r))).prod_comp
      (fun J : Finset (Fin r) ↦ (-(x + ∑ i ∈ J, (ω i : ℂ))) ^ ((-1 : ℤ) ^ (Jᶜ.card + 1)))]
    exact Finset.prod_congr rfl fun I _ ↦ by simp [shift_compl_eq]
  have hsign : (∏ J : Finset (Fin r), (-(x + ∑ i ∈ J, (ω i : ℂ))) ^ ((-1 : ℤ) ^ (Jᶜ.card + 1))) =
      (∏ J : Finset (Fin r), (-1 : ℂ) ^ ((-1 : ℤ) ^ (Jᶜ.card + 1))) *
        ∏ J : Finset (Fin r), (x + ∑ i ∈ J, (ω i : ℂ)) ^ ((-1 : ℤ) ^ (Jᶜ.card + 1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun J _ ↦ by
      rw [show -(x + ∑ i ∈ J, (ω i : ℂ)) = (-1 : ℂ) * (x + ∑ i ∈ J, (ω i : ℂ)) by ring, mul_zpow]
  have h1 : (∏ J : Finset (Fin r), (-1 : ℂ) ^ ((-1 : ℤ) ^ (Jᶜ.card + 1))) = 1 := by
    simp_rw [neg_one_zpow_neg_one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr; rw [pow_add, pow_one, pow_mul]; norm_num
  rw [hbij, hsign, h1, one_mul, prod_zpow_finset]
  refine Finset.prod_congr rfl fun J _ ↦ ?_
  have hc : J.card + Jᶜ.card = r := by simp
  rw [← zpow_mul, ← pow_add, show Jᶜ.card + 1 + r = (J.card + 1) + 2 * Jᶜ.card by omega,
    pow_add, pow_mul]; norm_num

/-- Triviality of the multi-period multiple sine function of negative integer order: for `1 ≤ r`,
any period tuple `ω : Fin r → ℝ`, and any `x : ℂ` with
`∀ I : Finset (Fin r), x + ∑ i ∈ I, (ω i : ℂ) ≠ 0`, $S_{-r}(x, \underline{\omega}) = 1$. -/
theorem multiPeriodSine_eq_one {r : ℕ} (hr : 1 ≤ r) (ω : Fin r → ℝ) {x : ℂ}
    (hx : ∀ I : Finset (Fin r), x + ∑ i ∈ I, (ω i : ℂ) ≠ 0) :
    multiPeriodSine ω x = 1 := by
  rw [multiPeriodSine_def, multiPeriodGamma_reflection hr ω hx,
    inv_mul_cancel₀ (multiPeriodGamma_ne_zero ω hx)]

/-- At rank `r = 0`, `multiPeriodSine ω x = -1` for every `x ≠ 0` (showing `1 ≤ r` is sharp in
`multiPeriodSine_eq_one`). -/
theorem multiPeriodSine_zero_rank (ω : Fin 0 → ℝ) {x : ℂ} (hx : x ≠ 0) :
    multiPeriodSine ω x = -1 := by
  have hxI : ∀ I : Finset (Fin 0), x + ∑ i ∈ I, (ω i : ℂ) ≠ 0 :=
    forall_finset_fin_zero.mpr (by simpa using hx)
  rw [multiPeriodSine_def, multiPeriodGamma_eq_prod ω hxI,
    multiPeriodGamma_eq_prod ω (shift_compl_ne_zero ω hxI), univ_finset_fin_zero,
    Finset.prod_singleton, Finset.prod_singleton]
  simp only [Finset.card_empty, zero_add, pow_one, pow_zero, Finset.sum_empty, add_zero,
    Fin.sum_univ_zero, neg_zero, zero_sub, zpow_neg_one, zpow_one, inv_inv]
  rw [show (-x : ℂ) = (-1 : ℂ) * x by ring, mul_inv, mul_comm (-1 : ℂ)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ hx]
  norm_num

/-! ### 3. Canonical period tuples and applications to linear algebraic groups -/

/-- Canonical period tuple $(1, 2, \dots, r)$ associated to $\mathbb{GL}(r)$. -/
def glPeriods (r : ℕ) (i : Fin r) : ℝ := ((i : ℕ) : ℝ) + 1

theorem glPeriods_def (r : ℕ) : glPeriods r = fun i : Fin r ↦ ((i : ℕ) : ℝ) + 1 := rfl

@[simp, grind =] theorem glPeriods_apply (r : ℕ) (i : Fin r) :
    glPeriods r i = ((i : ℕ) : ℝ) + 1 := rfl

/-- Every entry of `glPeriods r` is strictly positive. -/
theorem glPeriods_pos (r : ℕ) (i : Fin r) : 0 < glPeriods r i := by rw [glPeriods_apply]; positivity

private lemma sum_range_succ_mul_two (r : ℕ) :
    (∑ k ∈ Finset.range r, (k + 1)) * 2 = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private lemma sum_range_succ_nat (r : ℕ) :
    (∑ k ∈ Finset.range r, (k + 1)) = r * (r + 1) / 2 := by
  rw [← sum_range_succ_mul_two r, Nat.mul_div_cancel _ (by norm_num)]

/-- The sum of the entries of `glPeriods r` equals $r(r + 1) / 2$. -/
theorem sum_glPeriods (r : ℕ) :
    ∑ i : Fin r, glPeriods r i = ((r * (r + 1) / 2 : ℕ) : ℝ) := by
  have hcast : ∑ i : Fin r, glPeriods r i = ((∑ i : Fin r, ((i : ℕ) + 1) : ℕ) : ℝ) := by
    push_cast [glPeriods_apply]; rfl
  rw [hcast, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k + 1) r, sum_range_succ_nat]

/-- Canonical period tuple $(2, 3, \dots, r)$ associated to $\mathbb{SL}(r)$. -/
def slPeriods (r : ℕ) (i : Fin (r - 1)) : ℝ := ((i : ℕ) : ℝ) + 2

theorem slPeriods_def (r : ℕ) : slPeriods r = fun i : Fin (r - 1) ↦ ((i : ℕ) : ℝ) + 2 := rfl

@[simp, grind =] theorem slPeriods_apply (r : ℕ) (i : Fin (r - 1)) :
    slPeriods r i = ((i : ℕ) : ℝ) + 2 := rfl

/-- Every entry of `slPeriods r` is strictly positive. -/
theorem slPeriods_pos (r : ℕ) (i : Fin (r - 1)) : 0 < slPeriods r i := by
  rw [slPeriods_apply]; positivity

private lemma sum_range_add_two_nat {r : ℕ} (hr : 1 ≤ r) :
    (∑ k ∈ Finset.range (r - 1), (k + 2)) = r * (r + 1) / 2 - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h := Finset.sum_range_succ' (fun k : ℕ ↦ k + 1) m
  rw [sum_range_succ_nat (m + 1)] at h
  simp only [add_tsub_cancel_right]
  rw [h, Nat.add_sub_cancel]

/-- For `1 ≤ r`, the sum of the entries of `slPeriods r` equals $r(r + 1) / 2 - 1$. -/
theorem sum_slPeriods {r : ℕ} (hr : 1 ≤ r) :
    ∑ i : Fin (r - 1), slPeriods r i = ((r * (r + 1) / 2 - 1 : ℕ) : ℝ) := by
  have hcast : ∑ i : Fin (r - 1), slPeriods r i =
      ((∑ i : Fin (r - 1), ((i : ℕ) + 2) : ℕ) : ℝ) := by
    push_cast [slPeriods_apply]; rfl
  rw [hcast, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k + 2) (r - 1), sum_range_add_two_nat hr]

/-! #### Polynomial-product counting engine -/

private lemma prod_sub_one_fin {n : ℕ} (b : Fin n → ℂ) :
    (∏ i : Fin n, (b i - 1)) = ∑ I : Finset (Fin n), (-1 : ℂ) ^ I.card * ∏ i ∈ Iᶜ, b i := by
  have hrew : (∏ i : Fin n, (b i - 1)) = (-1 : ℂ) ^ n * ∏ i : Fin n, (1 - b i) := by
    have hfac : ∀ i : Fin n, b i - 1 = (-1 : ℂ) * (1 - b i) := fun _ ↦ by ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hrew, prod_one_sub_fin, Finset.mul_sum, ← (complEquiv (Finset (Fin n))).sum_comp]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [complEquiv_apply]
  rw [← mul_assoc, ← pow_add]
  have hcard : n + Iᶜ.card = I.card + 2 * Iᶜ.card := by
    have hc : I.card + Iᶜ.card = n := by simp
    omega
  rw [hcard, pow_add, pow_mul]; norm_num

private noncomputable def prodExpPoly (D : ℕ) {n : ℕ} (a : Fin n → ℕ) : ℂ →₀ ℤ :=
  ∑ I : Finset (Fin n),
    Finsupp.single ((D : ℂ) - ∑ i ∈ I, ((a i : ℕ) : ℂ)) ((-1 : ℤ) ^ I.card)

private lemma evalIntExpPoly_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ →₀ ℤ) (u : ℝ) :
    evalIntExpPoly (∑ j ∈ S, f j) u = ∑ j ∈ S, evalIntExpPoly (f j) u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, evalIntExpPoly_add, ih]

private lemma evalIntExpPoly_prodExpPoly {d D n : ℕ} (a : Fin n → ℕ)
    (hD : d + ∑ i : Fin n, a i = D) (u : ℝ) :
    evalIntExpPoly (prodExpPoly D a) u =
      (u : ℂ) ^ d * ∏ i : Fin n, ((u : ℂ) ^ (a i) - 1) := by
  dsimp only [prodExpPoly]
  rw [evalIntExpPoly_finset_sum, prod_sub_one_fin (fun i ↦ (u : ℂ) ^ (a i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have htot := Finset.sum_add_sum_compl I a
  have hsub : (D : ℂ) - ∑ i ∈ I, ((a i : ℕ) : ℂ) = ((d + ∑ i ∈ Iᶜ, a i : ℕ) : ℂ) := by
    have hnat : d + ∑ i ∈ Iᶜ, a i = D - ∑ i ∈ I, a i := by omega
    have hle : ∑ i ∈ I, a i ≤ D := by omega
    rw [hnat, Nat.cast_sub hle, Nat.cast_sum]
  rw [evalIntExpPoly_single, hsub, Complex.cpow_natCast, Finset.prod_pow_eq_pow_sum, pow_add]
  push_cast; ring

private lemma prodExpPoly_apply (D : ℕ) {n : ℕ} (a : Fin n → ℕ) (β : ℂ) :
    prodExpPoly D a β =
      ∑ I : Finset (Fin n),
        Finsupp.single ((D : ℂ) - ∑ i ∈ I, ((a i : ℕ) : ℂ)) ((-1 : ℤ) ^ I.card) β := by
  simp [prodExpPoly]

private lemma mem_support_prodExpPoly {D n : ℕ} {a : Fin n → ℕ} {β : ℂ}
    (hβ : β ∈ (prodExpPoly D a).support) :
    ∃ I : Finset (Fin n), β = (D : ℂ) - ∑ i ∈ I, ((a i : ℕ) : ℂ) := by
  rw [Finsupp.mem_support_iff, prodExpPoly_apply] at hβ
  obtain ⟨I, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  exact ⟨I, by by_contra h; exact hne (Finsupp.single_eq_of_ne h)⟩

private lemma support_prodExpPoly_subset (D : ℕ) {n : ℕ} (a : Fin n → ℕ) :
    (prodExpPoly D a).support ⊆
      Finset.univ.image (fun I : Finset (Fin n) ↦ (D : ℂ) - ∑ i ∈ I, ((a i : ℕ) : ℂ)) :=
  fun _ hβ ↦ let ⟨I, hI⟩ := mem_support_prodExpPoly hβ
    hI ▸ Finset.mem_image_of_mem _ (Finset.mem_univ I)

private lemma sub_prodExpPoly_exp (D : ℕ) {n : ℕ} (a : Fin n → ℕ) (s : ℂ) (I : Finset (Fin n)) :
    s - ((D : ℂ) - ∑ i ∈ I, ((a i : ℕ) : ℂ)) =
      (s - (D : ℂ)) + ∑ i ∈ I, (((a i : ℕ) : ℝ) : ℂ) := by
  simp only [Complex.ofReal_natCast]; ring

private lemma absHurwitzZeta_prodExpPoly (D : ℕ) {n : ℕ} (a : Fin n → ℕ) (w : ℂ) {s : ℂ}
    (hs : ∀ I : Finset (Fin n),
      (s - (D : ℂ)) + ∑ i ∈ I, (((a i : ℕ) : ℝ) : ℂ) ∈ Complex.slitPlane) :
    absHurwitzZeta (evalIntExpPoly (prodExpPoly D a)) w s =
      multiPeriodHurwitzZeta (fun i ↦ (a i : ℝ)) w (s - (D : ℂ)) := by
  let α : Finset (Fin n) → ℂ := fun I ↦ (D : ℂ) - ∑ i ∈ I, ((a i : ℕ) : ℂ)
  let mC : ℂ →₀ ℂ := (prodExpPoly D a).mapRange (Int.cast : ℤ → ℂ) Int.cast_zero
  have hsupp : mC.support = (prodExpPoly D a).support :=
    Finsupp.support_mapRange_of_injective Int.cast_zero _ Int.cast_injective
  have hslit : ∀ β ∈ mC.support, s - β ∈ Complex.slitPlane := fun β hβ ↦ by
    obtain ⟨I, rfl⟩ := mem_support_prodExpPoly (hsupp ▸ hβ)
    rw [sub_prodExpPoly_exp]; exact hs I
  rw [funext (evalIntExpPoly_eq_evalExpPoly (prodExpPoly D a)),
    absHurwitzZeta_evalExpPoly mC w hslit, hsupp]
  let S : Finset ℂ := Finset.univ.image α
  have hsumS : (∑ β ∈ (prodExpPoly D a).support, mC β * (s - β) ^ (-w)) =
      ∑ β ∈ S, ((prodExpPoly D a β : ℤ) : ℂ) * (s - β) ^ (-w) := by
    rw [Finset.sum_subset (support_prodExpPoly_subset D a) fun β _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp (hsupp ▸ hnot), zero_mul]]
    exact Finset.sum_congr rfl fun β _ ↦ by simp [mC]
  have hinner : ∀ β ∈ S, ((prodExpPoly D a β : ℤ) : ℂ) * (s - β) ^ (-w) =
      ∑ I : Finset (Fin n),
        ((Finsupp.single (α I) ((-1 : ℤ) ^ I.card) β : ℤ) : ℂ) * (s - β) ^ (-w) := fun β _ ↦ by
    rw [prodExpPoly_apply]; change ((∑ I : Finset (Fin n),
      Finsupp.single (α I) ((-1 : ℤ) ^ I.card) β : ℤ) : ℂ) * _ = _
    rw [Int.cast_sum, Finset.sum_mul]
  rw [hsumS, Finset.sum_congr rfl hinner, Finset.sum_comm, multiPeriodHurwitzZeta_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_eq_single (α I)
    (fun β _ hne ↦ by rw [Finsupp.single_eq_of_ne hne, Int.cast_zero, zero_mul])
    (fun hnot ↦ False.elim (hnot (Finset.mem_image_of_mem α (Finset.mem_univ I)))),
    Finsupp.single_eq_same, sub_prodExpPoly_exp]
  push_cast; rfl

private lemma absZeta_prodExpPoly (D : ℕ) {n : ℕ} (a : Fin n → ℕ) {s : ℂ}
    (hs : ∀ I : Finset (Fin n),
      (s - (D : ℂ)) + ∑ i ∈ I, (((a i : ℕ) : ℝ) : ℂ) ≠ 0) :
    absZeta (evalIntExpPoly (prodExpPoly D a)) s =
      multiPeriodGamma (fun i ↦ (a i : ℝ)) (s - (D : ℂ)) := by
  let α : Finset (Fin n) → ℂ := fun I ↦ (D : ℂ) - ∑ i ∈ I, ((a i : ℕ) : ℂ)
  have hne : ∀ β ∈ (prodExpPoly D a).support, s ≠ β := fun β hβ ↦ by
    obtain ⟨I, rfl⟩ := mem_support_prodExpPoly hβ
    exact sub_ne_zero.mp (by rw [sub_prodExpPoly_exp]; exact hs I)
  rw [absZeta_intExpPoly _ hne, multiPeriodGamma_eq_prod _ hs]
  let S : Finset ℂ := Finset.univ.image α
  rw [Finset.prod_subset (support_prodExpPoly_subset D a) fun β _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, neg_zero, zpow_zero]]
  have hSne : ∀ β ∈ S, s - β ≠ 0 := fun β hβ ↦ by
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hβ; rw [sub_prodExpPoly_exp]; exact hs I
  have hinner : ∀ β ∈ S, (s - β) ^ (-prodExpPoly D a β) =
      ∏ I : Finset (Fin n), (s - β) ^ (-Finsupp.single (α I) ((-1 : ℤ) ^ I.card) β) := fun β hβ ↦ by
    rw [prodExpPoly_apply]; change (s - β) ^
      (-(∑ I : Finset (Fin n), Finsupp.single (α I) ((-1 : ℤ) ^ I.card) β)) = _
    rw [← Finset.sum_neg_distrib, zpow_finset_sum_ne_zero Finset.univ (hSne β hβ)]
  rw [Finset.prod_congr rfl hinner, Finset.prod_comm]
  refine Finset.prod_congr rfl fun I _ ↦ ?_
  rw [Finset.prod_eq_single (α I)
    (fun β _ hne' ↦ by rw [Finsupp.single_eq_of_ne hne', neg_zero, zpow_zero])
    (fun hnot ↦ False.elim (hnot (Finset.mem_image_of_mem α (Finset.mem_univ I)))),
    Finsupp.single_eq_same, sub_prodExpPoly_exp, pow_succ]
  congr 1; ring

/-! #### Arithmetic identities for $\mathbb{GL}(r)$ and $\mathbb{SL}(r)$ -/

private lemma gl_dim_identity (r : ℕ) : r * (r - 1) / 2 + r * (r + 1) / 2 = r ^ 2 := by
  cases r with
  | zero => simp
  | succ m =>
    simp only [add_tsub_cancel_right]
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
    rw [Nat.mul_comm (m + 1) m, ← sum_range_succ_nat m, ← sum_range_succ_nat (m + 1), add_mul,
      sum_range_succ_mul_two, sum_range_succ_mul_two]; ring

private lemma gl_reflection_sum_identity (r : ℕ) :
    r * (3 * r - 1) / 2 + r * (r + 1) / 2 = 2 * r ^ 2 := by
  cases r with
  | zero => simp
  | succ m =>
    have hsplit : (m + 1) * (3 * (m + 1) - 1) = (m + 1) * (m + 2) + m * (m + 1) * 2 := by
      rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; ring
    rw [hsplit, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
    rw [← sum_range_succ_nat (m + 1), add_mul, add_mul, sum_range_succ_mul_two]; ring

private lemma gl_dim_sum (r : ℕ) : r * (r - 1) / 2 + ∑ i : Fin r, ((i : ℕ) + 1) = r ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k + 1) r, sum_range_succ_nat, gl_dim_identity]

private lemma sl_dim_sum {r : ℕ} (hr : 1 ≤ r) :
    r * (r - 1) / 2 + ∑ i : Fin (r - 1), ((i : ℕ) + 2) = r ^ 2 - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k + 2) (r - 1), sum_range_add_two_nat hr]
  have h1 : 1 ≤ r * (r + 1) / 2 := by
    rw [← sum_range_succ_nat]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [Finset.sum_range_succ']; omega
  have hgl := gl_dim_identity r
  omega

private lemma prod_Icc_eq_prod_fin (c n : ℕ) (f : ℕ → ℂ) :
    (∏ k ∈ Finset.Icc (c + 1) (n + c), f k) = ∏ i : Fin n, f ((i : ℕ) + c + 1) := by
  refine (Finset.prod_bij (fun (i : Fin n) _ ↦ (i : ℕ) + c + 1) ?_ ?_ ?_ ?_).symm
  · intro i _; rw [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; ext; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨⟨k - (c + 1), by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _; rfl

private lemma countingFunction_gl_eq_prodExpPoly (r : ℕ) (u : ℝ) :
    countingFunction (fun R _ ↦ Matrix.GeneralLinearGroup (Fin r) R) u =
      evalIntExpPoly (prodExpPoly (r ^ 2) (fun i : Fin r ↦ (i : ℕ) + 1)) u := by
  rw [countingFunction_generalLinearGroup r u, evalIntExpPoly_prodExpPoly _ (gl_dim_sum r),
    ← prod_Icc_eq_prod_fin 0 r (fun k ↦ (u : ℂ) ^ k - 1)]
  simp only [Nat.zero_add, Nat.add_zero]

private lemma countingFunction_sl_eq_prodExpPoly (r : ℕ) [NeZero r] (u : ℝ) :
    countingFunction (Matrix.SpecialLinearGroup (Fin r)) u =
      evalIntExpPoly (prodExpPoly (r ^ 2 - 1) (fun i : Fin (r - 1) ↦ (i : ℕ) + 2)) u := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  rw [countingFunction_specialLinearGroup r u, evalIntExpPoly_prodExpPoly _ (sl_dim_sum hr),
    ← prod_Icc_eq_prod_fin 1 (r - 1) (fun k ↦ (u : ℂ) ^ k - 1), Nat.sub_add_cancel hr]

/-! #### $\mathbb{SL}(2)$, $\mathbb{GL}(r)$, and $\mathbb{SL}(r)$ evaluations and functional
  equations -/

/-- For all `s : ℂ` with `s ≠ 3` and `s ≠ 1`,
$\Gamma_{-1}(s - 3, (2)) = (s - 1) / (s - 3)$. -/
theorem multiPeriodGamma_slPeriods_two {s : ℂ} (hs3 : s ≠ 3) (hs1 : s ≠ 1) :
    multiPeriodGamma (slPeriods 2) (s - 3) = (s - 1) / (s - 3) := by
  have hx : ∀ I : Finset (Fin 1), (s - 3) + ∑ i ∈ I, (slPeriods 2 i : ℂ) ≠ 0 := by
    simp only [forall_finset_fin_succ, forall_finset_fin_zero, sum_map_finSuccEmb,
      sum_insert_zero_map_finSuccEmb, Finset.sum_empty, add_zero, slPeriods_apply, Fin.val_zero,
      CharP.cast_eq_zero, zero_add, Complex.ofReal_ofNat]
    exact ⟨sub_ne_zero.mpr hs3, by rw [show s - 3 + 2 = s - 1 by ring]; exact sub_ne_zero.mpr hs1⟩
  rw [multiPeriodGamma_eq_prod _ hx, prod_finset_fin_succ, univ_finset_fin_zero,
    Finset.prod_singleton, card_map_finSuccEmb, card_insert_zero_map_finSuccEmb,
    sum_map_finSuccEmb, sum_insert_zero_map_finSuccEmb, Finset.card_empty, Finset.sum_empty,
    slPeriods_apply, show (((0 : Fin 1) : ℕ) : ℝ) + 2 = 2 by norm_num]
  norm_num [div_eq_mul_inv]; ring

/-- For all `s : ℂ` with `s ≠ 3` and `s ≠ 1`,
$\zeta_{\mathbb{SL}(2)}(s) = \Gamma_{-1}(s - 3, (2))$. -/
theorem schemeAbsZeta_sl2_eq_multiPeriodGamma {s : ℂ} (hs3 : s ≠ 3) (hs1 : s ≠ 1) :
    schemeAbsZeta (Matrix.SpecialLinearGroup (Fin 2)) s =
      multiPeriodGamma (slPeriods 2) (s - 3) :=
  (schemeAbsZeta_sl2 hs3 hs1).trans (multiPeriodGamma_slPeriods_two hs3 hs1).symm

private lemma coe_glPeriods (r : ℕ) : (fun i : Fin r ↦ (((i : ℕ) + 1 : ℕ) : ℝ)) = glPeriods r :=
  funext fun i ↦ by simp [glPeriods_apply]

private lemma coe_slPeriods (r : ℕ) :
    (fun i : Fin (r - 1) ↦ (((i : ℕ) + 2 : ℕ) : ℝ)) = slPeriods r :=
  funext fun i ↦ by simp [slPeriods_apply]

/-- For every `r : ℕ`, `w : ℂ`, and `s : ℂ` in the slit-plane domain
`∀ I : Finset (Fin r), s - (r ^ 2 : ℂ) + ∑ i ∈ I, (glPeriods r i : ℂ) ∈ Complex.slitPlane`,
$Z_{\mathbb{GL}(r)}(w; s) = \zeta_{-r}(w; s - r^2, (1, 2, \dots, r))$. -/
theorem schemeAbsHurwitzZeta_generalLinearGroup (r : ℕ) (w : ℂ) {s : ℂ}
    (hs : ∀ I : Finset (Fin r),
      s - (r ^ 2 : ℂ) + ∑ i ∈ I, (glPeriods r i : ℂ) ∈ Complex.slitPlane) :
    schemeAbsHurwitzZeta (fun R _ ↦ Matrix.GeneralLinearGroup (Fin r) R) w s =
      multiPeriodHurwitzZeta (glPeriods r) w (s - (r ^ 2 : ℂ)) := by
  rw [schemeAbsHurwitzZeta_def,
    absHurwitzZeta_eq_of_eqOn (fun u _ ↦ countingFunction_gl_eq_prodExpPoly r u),
    absHurwitzZeta_prodExpPoly (r ^ 2) _ w (by simpa [coe_glPeriods] using hs), coe_glPeriods,
    Nat.cast_pow]

/-- Multi-period gamma formula for the absolute zeta function of $\mathbb{GL}(r)$: for every
`r : ℕ` and `s : ℂ` with `∀ I : Finset (Fin r), s - (r ^ 2 : ℂ) + ∑ i ∈ I, (glPeriods r i : ℂ) ≠ 0`,
$\zeta_{\mathbb{GL}(r)}(s) = \Gamma_{-r}(s - r^2, (1, 2, \dots, r))$. -/
theorem schemeAbsZeta_generalLinearGroup (r : ℕ) {s : ℂ}
    (hs : ∀ I : Finset (Fin r), s - (r ^ 2 : ℂ) + ∑ i ∈ I, (glPeriods r i : ℂ) ≠ 0) :
    schemeAbsZeta (fun R _ ↦ Matrix.GeneralLinearGroup (Fin r) R) s =
      multiPeriodGamma (glPeriods r) (s - (r ^ 2 : ℂ)) := by
  rw [schemeAbsZeta_def, absZeta_eq_of_eqOn (fun u _ ↦ countingFunction_gl_eq_prodExpPoly r u),
    absZeta_prodExpPoly (r ^ 2) _ (by simpa [coe_glPeriods] using hs), coe_glPeriods, Nat.cast_pow]

/-- For positive rank `r` (`[NeZero r]`), `w : ℂ`, and `s : ℂ` in the slit-plane domain where
`s - ((r ^ 2 - 1 : ℕ) : ℂ) + ∑ i ∈ I, (slPeriods r i : ℂ) ∈ Complex.slitPlane` for every `I`,
$Z_{\mathbb{SL}(r)}(w; s) = \zeta_{-(r - 1)}(w; s - (r^2 - 1), (2, 3, \dots, r))$. -/
theorem schemeAbsHurwitzZeta_specialLinearGroup (r : ℕ) [NeZero r] (w : ℂ) {s : ℂ}
    (hs : ∀ I : Finset (Fin (r - 1)),
      s - ((r ^ 2 - 1 : ℕ) : ℂ) + ∑ i ∈ I, (slPeriods r i : ℂ) ∈ Complex.slitPlane) :
    schemeAbsHurwitzZeta (Matrix.SpecialLinearGroup (Fin r)) w s =
      multiPeriodHurwitzZeta (slPeriods r) w (s - ((r ^ 2 - 1 : ℕ) : ℂ)) := by
  rw [schemeAbsHurwitzZeta_def,
    absHurwitzZeta_eq_of_eqOn (fun u _ ↦ countingFunction_sl_eq_prodExpPoly r u),
    absHurwitzZeta_prodExpPoly (r ^ 2 - 1) _ w (by simpa [coe_slPeriods] using hs), coe_slPeriods]

/-- Multi-period gamma formula for the absolute zeta function of $\mathbb{SL}(r)$: for positive
rank `r` (`[NeZero r]`) and `s : ℂ` with
`∀ I : Finset (Fin (r - 1)), s - ((r ^ 2 - 1 : ℕ) : ℂ) + ∑ i ∈ I, (slPeriods r i : ℂ) ≠ 0`,
$\zeta_{\mathbb{SL}(r)}(s) = \Gamma_{-(r - 1)}(s - (r^2 - 1), (2, 3, \dots, r))$. -/
theorem schemeAbsZeta_specialLinearGroup (r : ℕ) [NeZero r] {s : ℂ}
    (hs : ∀ I : Finset (Fin (r - 1)),
      s - ((r ^ 2 - 1 : ℕ) : ℂ) + ∑ i ∈ I, (slPeriods r i : ℂ) ≠ 0) :
    schemeAbsZeta (Matrix.SpecialLinearGroup (Fin r)) s =
      multiPeriodGamma (slPeriods r) (s - ((r ^ 2 - 1 : ℕ) : ℂ)) := by
  rw [schemeAbsZeta_def, absZeta_eq_of_eqOn (fun u _ ↦ countingFunction_sl_eq_prodExpPoly r u),
    absZeta_prodExpPoly (r ^ 2 - 1) _ (by simpa [coe_slPeriods] using hs), coe_slPeriods]

private lemma funcEq_of_eq_multiPeriodGamma {n : ℕ} (hn : 1 ≤ n) (ω : Fin n → ℝ) (F : ℂ → ℂ)
    (D C : ℂ) (hF : ∀ z : ℂ, (∀ I : Finset (Fin n), z - D + ∑ i ∈ I, (ω i : ℂ) ≠ 0) →
      F z = multiPeriodGamma ω (z - D))
    (hC : C + ∑ i : Fin n, (ω i : ℂ) = 2 * D) {s : ℂ}
    (hs : ∀ I : Finset (Fin n), s - D + ∑ i ∈ I, (ω i : ℂ) ≠ 0) :
    F s = (F (C - s)) ^ ((-1 : ℤ) ^ n) := by
  have hrefl : (C - s) - D = -(∑ i : Fin n, (ω i : ℂ)) - (s - D) := by linear_combination hC
  have hs' : ∀ I : Finset (Fin n), (C - s) - D + ∑ i ∈ I, (ω i : ℂ) ≠ 0 :=
    fun I ↦ hrefl ▸ shift_compl_ne_zero ω hs I
  have hsine := multiPeriodSine_eq_one hn ω hs
  rw [multiPeriodSine_def] at hsine
  rw [hF s hs, hF (C - s) hs', hrefl]
  exact (inv_mul_eq_one₀ (multiPeriodGamma_ne_zero ω hs)).mp hsine

/-- Reflection functional equation for $\zeta_{\mathbb{GL}(r)}$: for `1 ≤ r` and `s : ℂ` avoiding
`{r^2 - ∑_{i ∈ I} (i + 1) | I ⊆ {0, …, r - 1}}`,
$\zeta_{\mathbb{GL}(r)}(s) = \zeta_{\mathbb{GL}(r)}(r(3r - 1) / 2 - s)^{(-1)^r}$. -/
theorem schemeAbsZeta_generalLinearGroup_funcEq {r : ℕ} (hr : 1 ≤ r) {s : ℂ}
    (hs : ∀ I : Finset (Fin r), s - (r ^ 2 : ℂ) + ∑ i ∈ I, (glPeriods r i : ℂ) ≠ 0) :
    schemeAbsZeta (fun R _ ↦ Matrix.GeneralLinearGroup (Fin r) R) s =
      (schemeAbsZeta (fun R _ ↦ Matrix.GeneralLinearGroup (Fin r) R)
        (((r * (3 * r - 1) / 2 : ℕ) : ℂ) - s)) ^ ((-1 : ℤ) ^ r) := by
  refine funcEq_of_eq_multiPeriodGamma hr (glPeriods r) _ (r ^ 2 : ℂ)
    ((r * (3 * r - 1) / 2 : ℕ) : ℂ) (fun _ hz ↦ schemeAbsZeta_generalLinearGroup r hz) ?_ hs
  have hsumC : ∑ i : Fin r, (glPeriods r i : ℂ) = ((r * (r + 1) / 2 : ℕ) : ℂ) := by
    exact_mod_cast sum_glPeriods r
  rw [hsumC]
  exact_mod_cast gl_reflection_sum_identity r

/-- Reflection functional equation for $\zeta_{\mathbb{SL}(r)}$: for `2 ≤ r` and `s : ℂ` avoiding
`{(r^2 - 1) - ∑_{i ∈ I} (i + 2) | I ⊆ {0, …, r - 2}}`,
$\zeta_{\mathbb{SL}(r)}(s) = \zeta_{\mathbb{SL}(r)}(r(3r - 1) / 2 - 1 - s)^{(-1)^{r - 1}}$. -/
theorem schemeAbsZeta_specialLinearGroup_funcEq {r : ℕ} (hr : 2 ≤ r) {s : ℂ}
    (hs : ∀ I : Finset (Fin (r - 1)),
      s - ((r ^ 2 - 1 : ℕ) : ℂ) + ∑ i ∈ I, (slPeriods r i : ℂ) ≠ 0) :
    schemeAbsZeta (Matrix.SpecialLinearGroup (Fin r)) s =
      (schemeAbsZeta (Matrix.SpecialLinearGroup (Fin r))
        (((r * (3 * r - 1) / 2 - 1 : ℕ) : ℂ) - s)) ^ ((-1 : ℤ) ^ (r - 1)) := by
  have hne_zero : NeZero r := ⟨by omega⟩
  refine funcEq_of_eq_multiPeriodGamma (by omega : 1 ≤ r - 1) (slPeriods r) _
    ((r ^ 2 - 1 : ℕ) : ℂ) ((r * (3 * r - 1) / 2 - 1 : ℕ) : ℂ)
    (fun _ hz ↦ schemeAbsZeta_specialLinearGroup r hz) ?_ hs
  rw [show ∑ i : Fin (r - 1), (slPeriods r i : ℂ) = ((r * (r + 1) / 2 - 1 : ℕ) : ℂ) from
    by exact_mod_cast sum_slPeriods (by omega)]
  have hnat_id : (r * (3 * r - 1) / 2 - 1) + (r * (r + 1) / 2 - 1) = 2 * (r ^ 2 - 1) := by
    let a₁ := r * (3 * r - 1) / 2; let a₂ := r * (r + 1) / 2; let a₃ := r ^ 2
    have hsum : a₁ + a₂ = 2 * a₃ := gl_reflection_sum_identity r
    have h1 : 1 ≤ a₁ := Nat.div_pos (by nlinarith [show 5 ≤ 3 * r - 1 by omega]) (by norm_num)
    have h2 : 1 ≤ a₂ := Nat.div_pos (by nlinarith) (by norm_num)
    have h3 : 1 ≤ a₃ := by dsimp only [a₃]; nlinarith
    change (a₁ - 1) + (a₂ - 1) = 2 * (a₃ - 1); omega
  exact_mod_cast hnat_id

/-! #### Concrete rank-`3` benchmark evaluations at $s = 10$ -/

/-- Explicit evaluation of $\zeta_{\mathbb{GL}(3)}(10) = 7 / 5$ and verification of its reflection
functional equation $\zeta_{\mathbb{GL}(3)}(10) = \zeta_{\mathbb{GL}(3)}(2)^{-1}$. -/
theorem schemeAbsZeta_gl3_ten :
    schemeAbsZeta (fun R _ ↦ Matrix.GeneralLinearGroup (Fin 3) R) 10 = 7 / 5 ∧
      (schemeAbsZeta (fun R _ ↦ Matrix.GeneralLinearGroup (Fin 3) R) 2) ^ (-1 : ℤ) = 7 / 5 := by
  have hs10 : ∀ I : Finset (Fin 3),
      (10 : ℂ) - ((3 : ℕ) ^ 2 : ℂ) + ∑ i ∈ I, (glPeriods 3 i : ℂ) ≠ 0 := by
    simp only [forall_finset_fin_succ, forall_finset_fin_zero, sum_map_finSuccEmb,
      sum_insert_zero_map_finSuccEmb, Finset.sum_empty, glPeriods_apply, Fin.val_zero,
      Fin.val_succ, CharP.cast_eq_zero]; norm_num
  have hval10 : schemeAbsZeta (fun R _ ↦ Matrix.GeneralLinearGroup (Fin 3) R) 10 = 7 / 5 := by
    rw [schemeAbsZeta_generalLinearGroup 3 hs10, multiPeriodGamma_eq_prod _ hs10,
      prod_finset_fin_succ, prod_finset_fin_succ, prod_finset_fin_succ, univ_finset_fin_zero,
      Finset.prod_singleton]
    simp only [card_map_finSuccEmb, card_insert_zero_map_finSuccEmb, Finset.card_empty,
      sum_map_finSuccEmb, sum_insert_zero_map_finSuccEmb, Finset.sum_empty,
      glPeriods_apply, Fin.val_zero, Fin.val_succ, CharP.cast_eq_zero]; norm_num
  have hfe := schemeAbsZeta_generalLinearGroup_funcEq (by norm_num : 1 ≤ 3) hs10
  rw [hval10, show (((3 * (3 * 3 - 1) / 2 : ℕ) : ℂ) - (10 : ℂ)) = 2 by norm_num,
    show (-1 : ℤ) ^ (3 : ℕ) = -1 by norm_num] at hfe
  exact ⟨hval10, hfe.symm⟩

/-- Explicit evaluation of $\zeta_{\mathbb{SL}(3)}(10) = 10 / 7$ and verification of its reflection
functional equation $\zeta_{\mathbb{SL}(3)}(10) = \zeta_{\mathbb{SL}(3)}(1)$. -/
theorem schemeAbsZeta_sl3_ten :
    schemeAbsZeta (Matrix.SpecialLinearGroup (Fin 3)) 10 = 10 / 7 ∧
      schemeAbsZeta (Matrix.SpecialLinearGroup (Fin 3)) 1 = 10 / 7 := by
  have hs10 : ∀ I : Finset (Fin 2),
      (10 : ℂ) - ((3 ^ 2 - 1 : ℕ) : ℂ) + ∑ i ∈ I, (slPeriods 3 i : ℂ) ≠ 0 := by
    simp only [forall_finset_fin_succ, forall_finset_fin_zero, sum_map_finSuccEmb,
      sum_insert_zero_map_finSuccEmb, Finset.sum_empty, slPeriods_apply, Fin.val_zero,
      Fin.val_succ, CharP.cast_eq_zero]; norm_num
  have hval10 : schemeAbsZeta (Matrix.SpecialLinearGroup (Fin 3)) 10 = 10 / 7 := by
    rw [schemeAbsZeta_specialLinearGroup 3 hs10, multiPeriodGamma_eq_prod _ hs10,
      prod_finset_fin_succ, prod_finset_fin_succ, univ_finset_fin_zero, Finset.prod_singleton]
    simp only [card_map_finSuccEmb, card_insert_zero_map_finSuccEmb, Finset.card_empty,
      sum_map_finSuccEmb, sum_insert_zero_map_finSuccEmb, Finset.sum_empty,
      slPeriods_apply, Fin.val_zero, Fin.val_succ, CharP.cast_eq_zero]; norm_num
  have hfe := schemeAbsZeta_specialLinearGroup_funcEq (by norm_num : 2 ≤ 3) hs10
  rw [hval10, show (((3 * (3 * 3 - 1) / 2 - 1 : ℕ) : ℂ) - (10 : ℂ)) = 1 by norm_num,
    show (-1 : ℤ) ^ (3 - 1 : ℕ) = 1 by norm_num, zpow_one] at hfe
  exact ⟨hval10, hfe.symm⟩

end Papers.arxiv_1304_2472

end
