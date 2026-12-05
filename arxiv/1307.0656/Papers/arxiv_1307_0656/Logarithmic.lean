module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann and Gyula Maksa,
"Stability of the parametric fundamental equation of information for nonpositive parameters",
arXiv:1307.0656 (v1), https://arxiv.org/abs/1307.0656 (DOI: 10.1007/s00010-009-2980-z).
Original paper copyright (c) 2013 Eszter Gselmann, Gyula Maksa, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_1307_0656.ParametricEquation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Logarithmic Functions, Extension from $(0, 1)$ to $(0, +\infty)$, and Hyers–Ulam Stability

This module develops Cauchy's logarithmic functional equation $l(u v) = l(u) + l(v)$ on the open
half-line $(0, +\infty)$ and on the open unit interval $(0, 1)$, its connection to degree-$0$
solutions of the parametric fundamental equation of information, Hyers–Ulam stability of
approximately logarithmic functions on $(0, +\infty)$ (via a direct dyadic Cauchy-sequence proof
of Hyers's additive stability theorem), the unique extension of logarithmic functions from $(0, 1)$
to $(0, +\infty)$, and the vanishing of logarithmic functions satisfying uniform boundedness
conditions.

## Main declarations

- `Papers.arxiv_1307_0656.IsLogarithmicOnIoi`, `Papers.arxiv_1307_0656.isLogarithmicOnIoi_def`,
  `Papers.arxiv_1307_0656.isLogarithmicOnIoi_iff`,
  `Papers.arxiv_1307_0656.isLogarithmicOnIoi_congr`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoi.map_mul`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoi.map_one`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoi.map_inv`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoi.map_div`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoi.map_pow`,
  `Papers.arxiv_1307_0656.isLogarithmicOnIoi_zero`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoi.add`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoi.sub`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoi.const_mul`,
  `Papers.arxiv_1307_0656.isLogarithmicOnIoi_log`,
  `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoi`,
  `Papers.arxiv_1307_0656.exists_not_isLogarithmicOnIoi`.
- `Papers.arxiv_1307_0656.IsLogarithmicOnIoo`, `Papers.arxiv_1307_0656.isLogarithmicOnIoo_def`,
  `Papers.arxiv_1307_0656.isLogarithmicOnIoo_iff`,
  `Papers.arxiv_1307_0656.isLogarithmicOnIoo_congr`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoo.map_mul`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoi.isLogarithmicOnIoo`,
  `Papers.arxiv_1307_0656.isLogarithmicOnIoo_zero`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoo.add`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoo.sub`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoo.const_mul`,
  `Papers.arxiv_1307_0656.isLogarithmicOnIoo_log`,
  `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoo`,
  `Papers.arxiv_1307_0656.exists_not_isLogarithmicOnIoo`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoo.isParametricInfoSolution_zero_one_sub_add`,
  `Papers.arxiv_1307_0656.IsLogarithmicOnIoo.isParametricInfoSolution_zero_one_sub`.
- `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoi_abs_sub_le`.
- `Papers.arxiv_1307_0656.extendLogarithmicFromIoo`,
  `Papers.arxiv_1307_0656.extendLogarithmicFromIoo_def`,
  `Papers.arxiv_1307_0656.extendLogarithmicFromIoo_of_pos`,
  `Papers.arxiv_1307_0656.extendLogarithmicFromIoo_of_nonpos`,
  `Papers.arxiv_1307_0656.extendLogarithmicFromIoo_eq_of_mem_Ioo`,
  `Papers.arxiv_1307_0656.isLogarithmicOnIoi_extendLogarithmicFromIoo`,
  `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoi_eq_on_Ioo_and_unique`,
  `Papers.arxiv_1307_0656.eq_zero_of_isLogarithmicOnIoi_of_abs_le`,
  `Papers.arxiv_1307_0656.eq_zero_of_isLogarithmicOnIoo_of_abs_one_sub_sub_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1307.0656v1`):
- Section 2, proof of Theorem 2.1 (Eqs. (2.3) and (2.22), lines 338–383, citing Forti 1995):
  `IsLogarithmicOnIoi`, `IsLogarithmicOnIoo`, `IsLogarithmicOnIoi.isLogarithmicOnIoo`,
  `IsLogarithmicOnIoo.isParametricInfoSolution_zero_one_sub_add`,
  `IsLogarithmicOnIoo.isParametricInfoSolution_zero_one_sub`, and
  `exists_isLogarithmicOnIoi_abs_sub_le`.
- Section 3, proof of Theorem 3.1 (Eqs. (3.6)–(3.7), lines 545–591): `extendLogarithmicFromIoo`,
  `extendLogarithmicFromIoo_eq_of_mem_Ioo`, `isLogarithmicOnIoi_extendLogarithmicFromIoo`,
  `exists_isLogarithmicOnIoi_eq_on_Ioo_and_unique`, `eq_zero_of_isLogarithmicOnIoi_of_abs_le`, and
  `eq_zero_of_isLogarithmicOnIoo_of_abs_one_sub_sub_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1307_0656

section LogarithmicOnIoi

/-- A function $l : \mathbb{R} \to \mathbb{R}$ satisfies Cauchy's logarithmic functional equation
on $(0, +\infty)$ if $l(u v) = l(u) + l(v)$ for all $u, v > 0$. -/
@[expose] def IsLogarithmicOnIoi (l : ℝ → ℝ) : Prop :=
  ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → l (u * v) = l u + l v

/-- Definitional unfolding of `IsLogarithmicOnIoi`. -/
lemma isLogarithmicOnIoi_def (l : ℝ → ℝ) :
    IsLogarithmicOnIoi l ↔ ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → l (u * v) = l u + l v :=
  Iff.rfl

/-- Pointwise characterization of `IsLogarithmicOnIoi`. -/
lemma isLogarithmicOnIoi_iff {l : ℝ → ℝ} :
    IsLogarithmicOnIoi l ↔ ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → l (u * v) = l u + l v :=
  Iff.rfl

/-- Congruence on $(0, +\infty)$ for `IsLogarithmicOnIoi`. -/
theorem isLogarithmicOnIoi_congr {l₁ l₂ : ℝ → ℝ} (h : ∀ ⦃u : ℝ⦄, 0 < u → l₁ u = l₂ u) :
    IsLogarithmicOnIoi l₁ ↔ IsLogarithmicOnIoi l₂ := by
  constructor <;> intro hl u v hu hv
  · rw [← h (mul_pos hu hv), ← h hu, ← h hv]
    exact hl hu hv
  · rw [h (mul_pos hu hv), h hu, h hv]
    exact hl hu hv

/-- Multiplicative-to-additive law $l(u v) = l(u) + l(v)$ for $u, v > 0$. -/
lemma IsLogarithmicOnIoi.map_mul {l : ℝ → ℝ} (hl : IsLogarithmicOnIoi l) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    l (u * v) = l u + l v :=
  hl hu hv

/-- Every logarithmic function on $(0, +\infty)$ vanishes at $1$. -/
lemma IsLogarithmicOnIoi.map_one {l : ℝ → ℝ} (hl : IsLogarithmicOnIoi l) : l 1 = 0 := by
  have h := hl zero_lt_one zero_lt_one
  rw [mul_one] at h
  linarith

/-- Every logarithmic function on $(0, +\infty)$ satisfies $l(u^{-1}) = -l(u)$ for $u > 0$. -/
lemma IsLogarithmicOnIoi.map_inv {l : ℝ → ℝ} (hl : IsLogarithmicOnIoi l) {u : ℝ} (hu : 0 < u) :
    l u⁻¹ = -l u := by
  have h := hl hu (inv_pos.mpr hu)
  rw [mul_inv_cancel₀ hu.ne', hl.map_one] at h
  linarith

/-- Every logarithmic function on $(0, +\infty)$ satisfies $l(u / v) = l(u) - l(v)$ for
$u, v > 0$. -/
lemma IsLogarithmicOnIoi.map_div {l : ℝ → ℝ} (hl : IsLogarithmicOnIoi l) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    l (u / v) = l u - l v := by
  rw [div_eq_mul_inv, hl.map_mul hu (inv_pos.mpr hv), hl.map_inv hv, sub_eq_add_neg]

/-- Every logarithmic function on $(0, +\infty)$ satisfies $l(u^n) = n l(u)$ for $u > 0$ and
$n \in \mathbb{N}$. -/
lemma IsLogarithmicOnIoi.map_pow {l : ℝ → ℝ} (hl : IsLogarithmicOnIoi l) {u : ℝ} (hu : 0 < u)
    (n : ℕ) :
    l (u ^ n) = n * l u := by
  induction n with
  | zero => simp [hl.map_one]
  | succ n ih =>
    rw [pow_succ, hl.map_mul (pow_pos hu n) hu, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- The identically zero function satisfies `IsLogarithmicOnIoi`. -/
lemma isLogarithmicOnIoi_zero : IsLogarithmicOnIoi 0 := by
  intro u v _ _
  simp

/-- Sums of logarithmic functions on $(0, +\infty)$ are logarithmic on $(0, +\infty)$. -/
lemma IsLogarithmicOnIoi.add {l₁ l₂ : ℝ → ℝ}
    (hl₁ : IsLogarithmicOnIoi l₁) (hl₂ : IsLogarithmicOnIoi l₂) :
    IsLogarithmicOnIoi (l₁ + l₂) := by
  intro u v hu hv
  have h₁ := hl₁ hu hv
  have h₂ := hl₂ hu hv
  simp only [Pi.add_apply]
  linarith

/-- Differences of logarithmic functions on $(0, +\infty)$ are logarithmic on $(0, +\infty)$. -/
lemma IsLogarithmicOnIoi.sub {l₁ l₂ : ℝ → ℝ}
    (hl₁ : IsLogarithmicOnIoi l₁) (hl₂ : IsLogarithmicOnIoi l₂) :
    IsLogarithmicOnIoi (l₁ - l₂) := by
  intro u v hu hv
  have h₁ := hl₁ hu hv
  have h₂ := hl₂ hu hv
  simp only [Pi.sub_apply]
  linarith

/-- Scalar multiples of logarithmic functions on $(0, +\infty)$ are logarithmic on
$(0, +\infty)$. -/
lemma IsLogarithmicOnIoi.const_mul {l : ℝ → ℝ} (hl : IsLogarithmicOnIoi l) (c : ℝ) :
    IsLogarithmicOnIoi (fun u ↦ c * l u) := by
  intro u v hu hv
  have h := hl hu hv
  linear_combination c * h

/-- The natural logarithm `Real.log` satisfies `IsLogarithmicOnIoi`. -/
theorem isLogarithmicOnIoi_log : IsLogarithmicOnIoi Real.log :=
  fun _ _ hu hv ↦ Real.log_mul hu.ne' hv.ne'

/-- Non-vacuity witness: `Real.log` is a logarithmic function on $(0, +\infty)$. -/
theorem exists_isLogarithmicOnIoi : ∃ l : ℝ → ℝ, IsLogarithmicOnIoi l :=
  ⟨Real.log, isLogarithmicOnIoi_log⟩

/-- Non-tautology witness: the constant function $1$ does not satisfy `IsLogarithmicOnIoi`. -/
theorem exists_not_isLogarithmicOnIoi : ∃ l : ℝ → ℝ, ¬ IsLogarithmicOnIoi l := by
  refine ⟨fun _ ↦ 1, fun hl ↦ ?_⟩
  have h := hl.map_one
  norm_num at h

end LogarithmicOnIoi

section LogarithmicOnIoo

private lemma mul_mem_Ioo_zero_one {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    x * y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩

/-- A function $l : \mathbb{R} \to \mathbb{R}$ satisfies Cauchy's logarithmic functional equation
on $(0, 1)$ if $l(x y) = l(x) + l(y)$ for all $x, y \in (0, 1)$. -/
@[expose] def IsLogarithmicOnIoo (l : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 → l (x * y) = l x + l y

/-- Definitional unfolding of `IsLogarithmicOnIoo`. -/
lemma isLogarithmicOnIoo_def (l : ℝ → ℝ) :
    IsLogarithmicOnIoo l ↔
      ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 → l (x * y) = l x + l y :=
  Iff.rfl

/-- Pointwise characterization of `IsLogarithmicOnIoo`. -/
lemma isLogarithmicOnIoo_iff {l : ℝ → ℝ} :
    IsLogarithmicOnIoo l ↔
      ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 → l (x * y) = l x + l y :=
  Iff.rfl

/-- Congruence on $(0, 1)$ for `IsLogarithmicOnIoo`. -/
theorem isLogarithmicOnIoo_congr {l₁ l₂ : ℝ → ℝ} (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, l₁ x = l₂ x) :
    IsLogarithmicOnIoo l₁ ↔ IsLogarithmicOnIoo l₂ := by
  constructor <;> intro hl x y hx hy
  · rw [← h (x * y) (mul_mem_Ioo_zero_one hx hy), ← h x hx, ← h y hy]
    exact hl hx hy
  · rw [h (x * y) (mul_mem_Ioo_zero_one hx hy), h x hx, h y hy]
    exact hl hx hy

/-- Multiplicative-to-additive law $l(x y) = l(x) + l(y)$ for $x, y \in (0, 1)$. -/
lemma IsLogarithmicOnIoo.map_mul {l : ℝ → ℝ} (hl : IsLogarithmicOnIoo l) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    l (x * y) = l x + l y :=
  hl hx hy

/-- Every logarithmic function on $(0, +\infty)$ restricts to a logarithmic function on
$(0, 1)$. -/
theorem IsLogarithmicOnIoi.isLogarithmicOnIoo {l : ℝ → ℝ} (hl : IsLogarithmicOnIoi l) :
    IsLogarithmicOnIoo l :=
  fun _ _ hx hy ↦ hl hx.1 hy.1

/-- The identically zero function satisfies `IsLogarithmicOnIoo`. -/
lemma isLogarithmicOnIoo_zero : IsLogarithmicOnIoo 0 :=
  isLogarithmicOnIoi_zero.isLogarithmicOnIoo

/-- Sums of logarithmic functions on $(0, 1)$ are logarithmic on $(0, 1)$. -/
lemma IsLogarithmicOnIoo.add {l₁ l₂ : ℝ → ℝ}
    (hl₁ : IsLogarithmicOnIoo l₁) (hl₂ : IsLogarithmicOnIoo l₂) :
    IsLogarithmicOnIoo (l₁ + l₂) := by
  intro x y hx hy
  have h₁ := hl₁ hx hy
  have h₂ := hl₂ hx hy
  simp only [Pi.add_apply]
  linarith

/-- Differences of logarithmic functions on $(0, 1)$ are logarithmic on $(0, 1)$. -/
lemma IsLogarithmicOnIoo.sub {l₁ l₂ : ℝ → ℝ}
    (hl₁ : IsLogarithmicOnIoo l₁) (hl₂ : IsLogarithmicOnIoo l₂) :
    IsLogarithmicOnIoo (l₁ - l₂) := by
  intro x y hx hy
  have h₁ := hl₁ hx hy
  have h₂ := hl₂ hx hy
  simp only [Pi.sub_apply]
  linarith

/-- Scalar multiples of logarithmic functions on $(0, 1)$ are logarithmic on $(0, 1)$. -/
lemma IsLogarithmicOnIoo.const_mul {l : ℝ → ℝ} (hl : IsLogarithmicOnIoo l) (c : ℝ) :
    IsLogarithmicOnIoo (fun x ↦ c * l x) := by
  intro x y hx hy
  have h := hl hx hy
  linear_combination c * h

/-- The natural logarithm `Real.log` satisfies `IsLogarithmicOnIoo`. -/
theorem isLogarithmicOnIoo_log : IsLogarithmicOnIoo Real.log :=
  isLogarithmicOnIoi_log.isLogarithmicOnIoo

/-- Non-vacuity witness: `Real.log` is a logarithmic function on $(0, 1)$. -/
theorem exists_isLogarithmicOnIoo : ∃ l : ℝ → ℝ, IsLogarithmicOnIoo l :=
  ⟨Real.log, isLogarithmicOnIoo_log⟩

/-- Non-tautology witness: the constant function $1$ does not satisfy `IsLogarithmicOnIoo`. -/
theorem exists_not_isLogarithmicOnIoo : ∃ l : ℝ → ℝ, ¬ IsLogarithmicOnIoo l := by
  refine ⟨fun _ ↦ 1, fun hl ↦ ?_⟩
  have h := hl (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  norm_num at h

/-- For every logarithmic function $l$ on $(0, 1)$ and constant $c \in \mathbb{R}$, the function
$x \mapsto l(1 - x) + c$ solves the parametric fundamental equation of information of degree $0$
on the open triangle $D^\circ$. -/
theorem IsLogarithmicOnIoo.isParametricInfoSolution_zero_one_sub_add {l : ℝ → ℝ}
    (hl : IsLogarithmicOnIoo l) (c : ℝ) :
    IsParametricInfoSolution 0 (fun x ↦ l (1 - x) + c) :=
  isParametricInfoSolution_zero_of_mul_add hl c

/-- For every logarithmic function $l$ on $(0, 1)$, the function $x \mapsto l(1 - x)$ solves the
parametric fundamental equation of information of degree $0$ on the open triangle $D^\circ$. -/
theorem IsLogarithmicOnIoo.isParametricInfoSolution_zero_one_sub {l : ℝ → ℝ}
    (hl : IsLogarithmicOnIoo l) :
    IsParametricInfoSolution 0 (fun x ↦ l (1 - x)) := by
  simpa only [add_zero] using hl.isParametricInfoSolution_zero_one_sub_add 0

end LogarithmicOnIoo

section StabilityOnIoi

private lemma exists_additive_abs_sub_le {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : ∀ s t : ℝ, |f (s + t) - f s - f t| ≤ ε) :
    ∃ T : ℝ → ℝ, (∀ s t : ℝ, T (s + t) = T s + T t) ∧ ∀ s : ℝ, |f s - T s| ≤ ε := by
  let seq : ℝ → ℕ → ℝ := fun s n ↦ f ((2 : ℝ) ^ n * s) / (2 : ℝ) ^ n
  have hstep : ∀ s : ℝ, ∀ n : ℕ, dist (seq s n) (seq s (n + 1)) ≤ (ε / 2) * (1 / 2 : ℝ) ^ n := by
    intro s n
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdiff :
        seq s n - seq s (n + 1) =
          -(f ((2 : ℝ) ^ n * s + (2 : ℝ) ^ n * s) -
              f ((2 : ℝ) ^ n * s) - f ((2 : ℝ) ^ n * s)) / (2 : ℝ) ^ (n + 1) := by
      dsimp only [seq]
      rw [pow_succ, show (2 : ℝ) ^ n * 2 * s = (2 : ℝ) ^ n * s + (2 : ℝ) ^ n * s by ring]
      field_simp [h2n.ne']
      ring
    have h2n1 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    rw [Real.dist_eq, hdiff, abs_div, abs_neg, abs_of_pos h2n1]
    have hbd := hf ((2 : ℝ) ^ n * s) ((2 : ℝ) ^ n * s)
    calc
      |f ((2 : ℝ) ^ n * s + (2 : ℝ) ^ n * s) - f ((2 : ℝ) ^ n * s) - f ((2 : ℝ) ^ n * s)| /
          (2 : ℝ) ^ (n + 1)
        ≤ ε / (2 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hbd (by positivity)
      _ = (ε / 2) * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ, one_div, inv_pow]
        ring
  have hconv : ∀ s : ℝ, ∃ L : ℝ, Filter.Tendsto (seq s) Filter.atTop (nhds L) := fun s ↦
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2) (ε / 2) (by norm_num) (hstep s))
  let T : ℝ → ℝ := fun s ↦ Classical.choose (hconv s)
  have hlim : ∀ s : ℝ, Filter.Tendsto (seq s) Filter.atTop (nhds (T s)) := fun s ↦
    Classical.choose_spec (hconv s)
  refine ⟨T, ?_, ?_⟩
  · intro s t
    have hdiff_lim :
        Filter.Tendsto (fun n ↦ |seq (s + t) n - seq s n - seq t n|) Filter.atTop
          (nhds |T (s + t) - T s - T t|) :=
      (((hlim (s + t)).sub (hlim s)).sub (hlim t)).abs
    have hzero_lim :
        Filter.Tendsto (fun n : ℕ ↦ ε * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul ε
    have hbound : ∀ n : ℕ, |seq (s + t) n - seq s n - seq t n| ≤ ε * (1 / 2 : ℝ) ^ n := by
      intro n
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have heq :
          seq (s + t) n - seq s n - seq t n =
            (f ((2 : ℝ) ^ n * s + (2 : ℝ) ^ n * t) -
              f ((2 : ℝ) ^ n * s) - f ((2 : ℝ) ^ n * t)) / (2 : ℝ) ^ n := by
        dsimp only [seq]
        rw [mul_add]
        ring
      rw [heq, abs_div, abs_of_pos h2n]
      calc
        |f ((2 : ℝ) ^ n * s + (2 : ℝ) ^ n * t) - f ((2 : ℝ) ^ n * s) - f ((2 : ℝ) ^ n * t)| /
            (2 : ℝ) ^ n
          ≤ ε / (2 : ℝ) ^ n := div_le_div_of_nonneg_right (hf _ _) h2n.le
        _ = ε * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
    have hle := le_of_tendsto_of_tendsto hdiff_lim hzero_lim (Filter.Eventually.of_forall hbound)
    have h0 : T (s + t) - T s - T t = 0 := abs_nonpos_iff.mp hle
    linarith
  · intro s
    have hseq_bd : ∀ n : ℕ, |f s - seq s n| ≤ ε := by
      intro n
      have hdist :=
        dist_le_range_sum_dist (seq s) n
      have hsum :
          (∑ k ∈ Finset.range n, dist (seq s k) (seq s (k + 1))) ≤ ε := by
        calc
          ∑ k ∈ Finset.range n, dist (seq s k) (seq s (k + 1))
            ≤ ∑ k ∈ Finset.range n, (ε / 2) * (1 / 2 : ℝ) ^ k :=
              Finset.sum_le_sum fun k _ ↦ hstep s k
          _ = (ε / 2) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
          _ = (ε / 2) * ((1 - (1 / 2 : ℝ) ^ n) / (1 - (1 / 2 : ℝ))) := by
              rw [geom_sum_eq (by norm_num)]
              ring
          _ = ε * (1 - (1 / 2 : ℝ) ^ n) := by ring
          _ ≤ ε * 1 := by
              have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
              nlinarith
          _ = ε := mul_one ε
      have h0 : seq s 0 = f s := by simp [seq]
      rw [← h0, ← Real.dist_eq]
      exact hdist.trans hsum
    have hlim_sub :
        Filter.Tendsto (fun n ↦ |f s - seq s n|) Filter.atTop (nhds |f s - T s|) :=
      (tendsto_const_nhds.sub (hlim s)).abs
    exact le_of_tendsto hlim_sub (Filter.Eventually.of_forall hseq_bd)

/-- Hyers–Ulam stability of Cauchy's logarithmic functional equation on $(0, +\infty)$: for every
$\varepsilon \ge 0$ and $g : \mathbb{R} \to \mathbb{R}$ satisfying
$|g(u v) - g(u) - g(v)| \le \varepsilon$ for all $u, v > 0$, there exists a logarithmic function
$l : \mathbb{R} \to \mathbb{R}$ on $(0, +\infty)$ such that $|g(u) - l(u)| \le \varepsilon$ for
all $u > 0$. -/
theorem exists_isLogarithmicOnIoi_abs_sub_le {ε : ℝ} (hε : 0 ≤ ε) {g : ℝ → ℝ}
    (hg : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → |g (u * v) - g u - g v| ≤ ε) :
    ∃ l : ℝ → ℝ, IsLogarithmicOnIoi l ∧ ∀ ⦃u : ℝ⦄, 0 < u → |g u - l u| ≤ ε := by
  let f : ℝ → ℝ := fun s ↦ g (Real.exp s)
  have hadd : ∀ s t : ℝ, |f (s + t) - f s - f t| ≤ ε := by
    intro s t
    dsimp only [f]
    rw [Real.exp_add]
    exact hg (Real.exp_pos s) (Real.exp_pos t)
  obtain ⟨T, hTadd, herr⟩ := exists_additive_abs_sub_le hε hadd
  refine ⟨fun u ↦ T (Real.log u), fun u v hu hv ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp only
    rw [Real.log_mul hu.ne' hv.ne', hTadd]
  · have h := herr (Real.log u)
    dsimp only [f] at h
    rwa [Real.exp_log hu] at h

end StabilityOnIoi

section ExtensionAndBoundedness

/-- Canonical extension of a function $l : \mathbb{R} \to \mathbb{R}$ from $(0, 1)$ to
$(0, +\infty)$ via $u \mapsto l(u / (u + 2)) - l(1 / (u + 2))$ for $u > 0$ (and $0$ for
$u \le 0$). -/
@[expose] def extendLogarithmicFromIoo (l : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then l (u / (u + 2)) - l (1 / (u + 2)) else 0

/-- Definitional unfolding of `extendLogarithmicFromIoo`. -/
lemma extendLogarithmicFromIoo_def (l : ℝ → ℝ) (u : ℝ) :
    extendLogarithmicFromIoo l u = if 0 < u then l (u / (u + 2)) - l (1 / (u + 2)) else 0 :=
  rfl

/-- Evaluation of `extendLogarithmicFromIoo` on $(0, +\infty)$. -/
@[simp, grind =]
lemma extendLogarithmicFromIoo_of_pos (l : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    extendLogarithmicFromIoo l u = l (u / (u + 2)) - l (1 / (u + 2)) := by
  simp [extendLogarithmicFromIoo_def, hu]

/-- Evaluation of `extendLogarithmicFromIoo` on $(-\infty, 0]$. -/
lemma extendLogarithmicFromIoo_of_nonpos (l : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    extendLogarithmicFromIoo l u = 0 := by
  have hnot : ¬ 0 < u := not_lt.mpr hu
  simp [extendLogarithmicFromIoo_def, hnot]

private lemma self_div_add_two_mem_Ioo {u : ℝ} (hu : 0 < u) :
    u / (u + 2) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hu (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma one_div_add_two_mem_Ioo {u : ℝ} (hu : 0 < u) :
    1 / (u + 2) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma sub_eq_extendLogarithmicFromIoo {l : ℝ → ℝ} (hl : IsLogarithmicOnIoo l)
    {a b u : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hu : 0 < u)
    (hab : a = u * b) :
    l a - l b = extendLogarithmicFromIoo l u := by
  have hmul_eq : a * (1 / (u + 2)) = u / (u + 2) * b := by
    rw [hab]
    ring
  have h1 := hl ha (one_div_add_two_mem_Ioo hu)
  have h2 := hl (self_div_add_two_mem_Ioo hu) hb
  rw [hmul_eq, h2] at h1
  rw [extendLogarithmicFromIoo_of_pos l hu]
  linarith

/-- On $(0, 1)$, `extendLogarithmicFromIoo l` agrees with any logarithmic function $l$ on
$(0, 1)$. -/
theorem extendLogarithmicFromIoo_eq_of_mem_Ioo {l : ℝ → ℝ} (hl : IsLogarithmicOnIoo l) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    extendLogarithmicFromIoo l x = l x := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hsub := sub_eq_extendLogarithmicFromIoo hl (mul_mem_Ioo_zero_one hx hhalf) hhalf hx.1 rfl
  have hmul := hl hx hhalf
  linarith

/-- For every logarithmic function $l$ on $(0, 1)$, `extendLogarithmicFromIoo l` is logarithmic on
$(0, +\infty)$. -/
theorem isLogarithmicOnIoi_extendLogarithmicFromIoo {l : ℝ → ℝ} (hl : IsLogarithmicOnIoo l) :
    IsLogarithmicOnIoi (extendLogarithmicFromIoo l) := by
  intro u v hu hv
  have huv : 0 < u * v := mul_pos hu hv
  let D : ℝ := u * v + v + 2
  have hD : 0 < D := by dsimp [D]; linarith
  let c : ℝ := 1 / D
  let b : ℝ := v * c
  let a : ℝ := u * b
  have hc : c ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos zero_lt_one hD, (div_lt_one hD).mpr ?_⟩
    dsimp [D]
    linarith
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := by
    have hb_eq : b = v / D := by dsimp [b, c]; ring
    rw [hb_eq]
    refine ⟨div_pos hv hD, (div_lt_one hD).mpr ?_⟩
    dsimp [D]
    linarith
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := by
    have ha_eq : a = u * v / D := by dsimp [a, b, c]; ring
    rw [ha_eq]
    refine ⟨div_pos huv hD, (div_lt_one hD).mpr ?_⟩
    dsimp [D]
    linarith
  have hu_eq := sub_eq_extendLogarithmicFromIoo hl ha hb hu rfl
  have hv_eq := sub_eq_extendLogarithmicFromIoo hl hb hc hv rfl
  have huv_eq := sub_eq_extendLogarithmicFromIoo hl ha hc huv (by dsimp [a, b]; ring)
  linarith

/-- Every logarithmic function $l$ on $(0, 1)$ extends uniquely on $(0, +\infty)$ to a logarithmic
function $L$ on $(0, +\infty)$ agreeing with $l$ on $(0, 1)$. -/
theorem exists_isLogarithmicOnIoi_eq_on_Ioo_and_unique {l : ℝ → ℝ} (hl : IsLogarithmicOnIoo l) :
    ∃ L : ℝ → ℝ, IsLogarithmicOnIoi L ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, L x = l x) ∧
      ∀ L' : ℝ → ℝ, IsLogarithmicOnIoi L' → (∀ x ∈ Set.Ioo (0 : ℝ) 1, L' x = l x) →
        ∀ ⦃u : ℝ⦄, 0 < u → L' u = L u := by
  refine ⟨extendLogarithmicFromIoo l, isLogarithmicOnIoi_extendLogarithmicFromIoo hl,
    fun _ hx ↦ extendLogarithmicFromIoo_eq_of_mem_Ioo hl hx, fun L' hL' heq u hu ↦ ?_⟩
  have h1 := self_div_add_two_mem_Ioo hu
  have h2 := one_div_add_two_mem_Ioo hu
  have hdiv : (u / (u + 2)) / (1 / (u + 2)) = u := by
    have hne : u + 2 ≠ 0 := by linarith
    field_simp [hne]
  calc
    L' u = L' ((u / (u + 2)) / (1 / (u + 2))) := by rw [hdiv]
    _ = L' (u / (u + 2)) - L' (1 / (u + 2)) := hL'.map_div h1.1 h2.1
    _ = l (u / (u + 2)) - l (1 / (u + 2)) := by rw [heq _ h1, heq _ h2]
    _ = extendLogarithmicFromIoo l u := (extendLogarithmicFromIoo_of_pos l hu).symm

/-- Every logarithmic function on $(0, +\infty)$ that is bounded on $(0, +\infty)$ vanishes on
$(0, +\infty)$. -/
theorem eq_zero_of_isLogarithmicOnIoi_of_abs_le {l : ℝ → ℝ} (hl : IsLogarithmicOnIoi l) {B : ℝ}
    (hB : ∀ ⦃u : ℝ⦄, 0 < u → |l u| ≤ B) {u : ℝ} (hu : 0 < u) :
    l u = 0 := by
  by_contra hne
  have habs_pos : 0 < |l u| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (B / |l u|)
  have hlt : B < (n : ℝ) * |l u| := (div_lt_iff₀ habs_pos).mp hn
  have hle : |(n : ℝ) * l u| ≤ B := by
    rw [← hl.map_pow hu n]
    exact hB (pow_pos hu n)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith

/-- If $l$ is logarithmic on $(0, 1)$ and $|l(1 - x) - l(x)| \le B$ for all $x \in (0, 1)$, then
$l(x) = 0$ for all $x \in (0, 1)$. -/
theorem eq_zero_of_isLogarithmicOnIoo_of_abs_one_sub_sub_le {l : ℝ → ℝ} (hl : IsLogarithmicOnIoo l)
    {B : ℝ} (hB : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |l (1 - x) - l x| ≤ B) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    l x = 0 := by
  let L : ℝ → ℝ := extendLogarithmicFromIoo l
  have hL : IsLogarithmicOnIoi L := isLogarithmicOnIoi_extendLogarithmicFromIoo hl
  have hLB : ∀ ⦃p : ℝ⦄, 0 < p → |L p| ≤ B := by
    intro p hp
    let y : ℝ := 1 / (1 + p)
    have h1p : 0 < 1 + p := by linarith
    have hy : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos zero_lt_one h1p, (div_lt_one h1p).mpr (by linarith)⟩
    have h1y : 1 - y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hdiv : (1 - y) / y = p := by
      dsimp [y]
      field_simp [h1p.ne']
      ring
    have hLp : L p = l (1 - y) - l y := by
      calc
        L p = L ((1 - y) / y) := by rw [hdiv]
        _ = L (1 - y) - L y := hL.map_div h1y.1 hy.1
        _ = l (1 - y) - l y := by
          dsimp only [L]
          rw [extendLogarithmicFromIoo_eq_of_mem_Ioo hl h1y,
            extendLogarithmicFromIoo_eq_of_mem_Ioo hl hy]
    rw [hLp]
    exact hB y hy
  rw [← extendLogarithmicFromIoo_eq_of_mem_Ioo hl hx]
  exact eq_zero_of_isLogarithmicOnIoi_of_abs_le hL hLB hx.1

end ExtensionAndBoundedness

end Papers.arxiv_1307_0656

end
