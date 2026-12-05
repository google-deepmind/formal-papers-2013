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

public import Papers.arxiv_1307_0656.HomogeneousLift
public import Papers.arxiv_1307_0656.Logarithmic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyers–Ulam Stability of the Parametric Fundamental Equation on the Open Triangle

This module completes the proof of Theorem 2.1 in Eszter Gselmann and Gyula Maksa, *Stability of
the parametric fundamental equation of information for nonpositive parameters* (`arXiv:1307.0656v1`,
Section 2), combining the negative-parameter analysis ($\alpha < 0$) with the degree-$0$
logarithmic stability branch ($\alpha = 0$) and deducing Remark 2.2 (the complete general solution
on the open triangle $D^\circ$ for all nonpositive parameters $\alpha \le 0$ via the exact case
$\varepsilon = 0$):

1. **Zero-parameter ($\alpha = 0$) skew and Hyers–Ulam stability**: proves that for any
   $\varepsilon$-approximate solution $f$ of degree $0$ on $D^\circ$, the homogeneous skew $g$
   satisfies $|g(t v) - g(v) + g(u) - g(t u)| \le 6 \varepsilon$ on $(0, +\infty)^3$ and hence
   $|g(t v) - g(v) - g(t)| \le 6 \varepsilon$ on $(0, +\infty)^2$, approximates $g$ within
   $6 \varepsilon$ on $(0, +\infty)$ by a logarithmic function $l$, and applies the reduced
   defect cross-cancellation bound to obtain $|f(x) - (l(1 - x) + c)| \le 63 \varepsilon$ on
   $(0, 1)$ with $c = f(1 / 2) - l(1 / 2)$.
2. **Combined stability on the open triangle for $\alpha \le 0$**: establishes both the
   non-vacuous disjunctive classification `exists_approx_solution_on_openTriangle_of_nonpos` on
   `IsApproxParametricInfoSolution α ε f` and the inline-inequality formulation
   `stability_parametricInfo_openTriangle` over `openTriangle`.
3. **General solution on the open triangle for $\alpha \le 0$**: specializes $\varepsilon = 0$
   to characterize all exact solutions of degree $0$ on $D^\circ$ as $x \mapsto l(1 - x) + c$ on
   $(0, 1)$ for a logarithmic function $l$ on $(0, 1)$, and characterizes all exact solutions on
   $D^\circ$ for arbitrary $\alpha \le 0$.

## Main declarations

- `Papers.arxiv_1307_0656.abs_homogeneousSkew_zero_sub_add_sub_le`,
  `Papers.arxiv_1307_0656.abs_homogeneousSkew_zero_mul_le`,
  `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoi_homogeneousSkew_zero_le`,
  `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoi_abs_sub_le_of_zero`,
  `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoo_abs_sub_le_of_zero`.
- `Papers.arxiv_1307_0656.exists_approx_solution_on_openTriangle_of_nonpos`,
  `Papers.arxiv_1307_0656.stability_parametricInfo_openTriangle`.
- `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoo_of_isParametricInfoSolution_zero`,
  `Papers.arxiv_1307_0656.isParametricInfoSolution_zero_iff_exists_isLogarithmicOnIoo`,
  `Papers.arxiv_1307_0656.isParametricInfoSolution_iff_of_nonpos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1307.0656v1`, Section 2):
- Eq. (2.22) and lines 338–383 ($\alpha = 0$ approximate logarithmicity of $g$ and approximation
  by a logarithmic function on $(0, +\infty)$): `abs_homogeneousSkew_zero_sub_add_sub_le`,
  `abs_homogeneousSkew_zero_mul_le`, `exists_isLogarithmicOnIoi_homogeneousSkew_zero_le`.
- Eqs. (2.23)–(2.27) and Eq. (2.3) (lines 385–454, $63 \varepsilon$ stability bound at
  $\alpha = 0$): `exists_isLogarithmicOnIoi_abs_sub_le_of_zero`,
  `exists_isLogarithmicOnIoo_abs_sub_le_of_zero`.
- Theorem 2.1 (Eqs. (2.1)–(2.3), lines 103–124):
  `exists_approx_solution_on_openTriangle_of_nonpos`, `stability_parametricInfo_openTriangle`.
- Remark 2.2 (lines 456–460, general solution on $D^\circ$ from the case $\varepsilon = 0$):
  `exists_isLogarithmicOnIoo_of_isParametricInfoSolution_zero`,
  `isParametricInfoSolution_zero_iff_exists_isLogarithmicOnIoo`,
  `isParametricInfoSolution_iff_of_nonpos`.
-/

public section

noncomputable section

namespace Papers.arxiv_1307_0656

section ZeroParameterStability

/-- Four-term multiplicative defect bound for the degree-$0$ homogeneous skew: if $f$ satisfies
`IsApproxParametricInfoSolution 0 ε f`, then for all $t, u, v > 0$,
$$|g(t v) - g(v) + g(u) - g(t u)| \le 6 \varepsilon.$$ -/
theorem abs_homogeneousSkew_zero_sub_add_sub_le {ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution 0 ε f) {t u v : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    |homogeneousSkew 0 f (t * v) - homogeneousSkew 0 f v +
        homogeneousSkew 0 f u - homogeneousSkew 0 f (t * u)| ≤ 6 * ε := by
  have hscale : ∀ {a b : ℝ}, 0 < a → 0 < b →
      symmetrizedInfoLift 0 f (t * a) (t * b) - symmetrizedInfoLift 0 f a b =
        homogeneousSkew 0 f (t * b) - homogeneousSkew 0 f b := by
    intro a b ha hb
    rw [symmetrizedInfoLift_apply, symmetrizedInfoLift_apply,
      homogeneousInfoLift_smul 0 f ht ha hb, Real.rpow_zero, one_mul]
    ring
  have h1 := abs_symmetrizedInfoLift_sub_swap_le hf (mul_pos ht hu) (mul_pos ht hv)
  have h2 := abs_symmetrizedInfoLift_sub_swap_le hf hv hu
  rw [Real.rpow_zero, mul_one] at h1 h2
  have hident :
      homogeneousSkew 0 f (t * v) - homogeneousSkew 0 f v +
          homogeneousSkew 0 f u - homogeneousSkew 0 f (t * u) =
        (symmetrizedInfoLift 0 f (t * u) (t * v) - symmetrizedInfoLift 0 f (t * v) (t * u)) +
          (symmetrizedInfoLift 0 f v u - symmetrizedInfoLift 0 f u v) := by
    linear_combination -(hscale hu hv) + hscale hv hu
  rw [hident]
  have htri := abs_add_le
    (symmetrizedInfoLift 0 f (t * u) (t * v) - symmetrizedInfoLift 0 f (t * v) (t * u))
    (symmetrizedInfoLift 0 f v u - symmetrizedInfoLift 0 f u v)
  linarith

/-- Approximate logarithmicity of the degree-$0$ homogeneous skew on $(0, +\infty)$: if $f$
satisfies `IsApproxParametricInfoSolution 0 ε f`, then
$|g(t v) - g(v) - g(t)| \le 6 \varepsilon$ for all $t, v > 0$. -/
theorem abs_homogeneousSkew_zero_mul_le {ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution 0 ε f) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    |homogeneousSkew 0 f (t * v) - homogeneousSkew 0 f v - homogeneousSkew 0 f t| ≤ 6 * ε := by
  have h := abs_homogeneousSkew_zero_sub_add_sub_le hf ht zero_lt_one hv
  rwa [homogeneousSkew_one, mul_one, add_zero] at h

/-- For every $\varepsilon \ge 0$ and $f : \mathbb{R} \to \mathbb{R}$ satisfying
`IsApproxParametricInfoSolution 0 ε f`, there exists a logarithmic function
$l : \mathbb{R} \to \mathbb{R}$ on $(0, +\infty)$ such that
$|g(u) - l(u)| \le 6 \varepsilon$ for all $u > 0$. -/
theorem exists_isLogarithmicOnIoi_homogeneousSkew_zero_le {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution 0 ε f) :
    ∃ l : ℝ → ℝ, IsLogarithmicOnIoi l ∧
      ∀ ⦃u : ℝ⦄, 0 < u → |homogeneousSkew 0 f u - l u| ≤ 6 * ε := by
  refine exists_isLogarithmicOnIoi_abs_sub_le (by linarith) fun u v hu hv ↦ ?_
  rw [sub_right_comm]
  exact abs_homogeneousSkew_zero_mul_le hf hu hv

/-- Zero-parameter Hyers–Ulam stability on $D_2$ with a logarithmic witness on $(0, +\infty)$:
for every $\varepsilon \ge 0$ and $f : \mathbb{R} \to \mathbb{R}$ satisfying
`IsApproxParametricInfoSolution 0 ε f`, there exist a logarithmic function
$l : \mathbb{R} \to \mathbb{R}$ on $(0, +\infty)$ and a constant $c \in \mathbb{R}$ such that
$|f(x) - (l(1 - x) + c)| \le 63 \varepsilon$ for all $x \in (0, 1)$. -/
theorem exists_isLogarithmicOnIoi_abs_sub_le_of_zero {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution 0 ε f) :
    ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoi l ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x - (l (1 - x) + c)| ≤ 63 * ε := by
  obtain ⟨l, hl, hskew⟩ := exists_isLogarithmicOnIoi_homogeneousSkew_zero_le hε hf
  let f₀ : ℝ → ℝ := f - fun x ↦ l (1 - x)
  have hf₀ : IsApproxParametricInfoSolution 0 ε f₀ :=
    hf.sub_of_isParametricInfoSolution hl.isLogarithmicOnIoo.isParametricInfoSolution_zero_one_sub
  have hδ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f₀ x - f₀ (1 - x)| ≤ 15 * ε := by
    intro x hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hG := abs_symmetrizedInfoLift_sub_swap_le hf hx1 hx.1
    rw [symmetrizedInfoLift_apply, symmetrizedInfoLift_apply,
      homogeneousInfoLift_one_sub, homogeneousInfoLift_self_one_sub,
      Real.rpow_zero, mul_one] at hG
    have hs1 : |homogeneousSkew 0 f (1 - x) - l (1 - x)| ≤ 6 * ε := hskew hx1
    have hs2 : |l x - homogeneousSkew 0 f x| ≤ 6 * ε := by
      rw [abs_sub_comm]
      exact hskew hx.1
    set A := f x + homogeneousSkew 0 f x - (f (1 - x) + homogeneousSkew 0 f (1 - x))
    set B := homogeneousSkew 0 f (1 - x) - l (1 - x)
    set C := l x - homogeneousSkew 0 f x
    have heq : f₀ x - f₀ (1 - x) = A + B + C := by
      simp only [f₀, Pi.sub_apply, A, B, C]
      rw [show 1 - (1 - x) = x by ring]
      ring
    rw [heq]
    have htri1 := abs_add_le (A + B) C
    have htri2 := abs_add_le A B
    linarith
  refine ⟨l, f₀ (1 / 2), hl, fun x hx ↦ ?_⟩
  have hcross :=
    abs_reducedInfoDefect_cross_le hf₀ hδ hx (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  simp only [Real.rpow_zero] at hcross
  have hident :
      f₀ x * (1 + 1 - 1) - f₀ (1 / 2) * (1 + 1 - 1) = f x - (l (1 - x) + f₀ (1 / 2)) := by
    simp only [f₀, Pi.sub_apply]
    ring
  rw [hident] at hcross
  linarith

/-- Zero-parameter Hyers–Ulam stability on $D_2$: for every $\varepsilon \ge 0$ and
$f : \mathbb{R} \to \mathbb{R}$ satisfying `IsApproxParametricInfoSolution 0 ε f`, there exist a
logarithmic function $l : \mathbb{R} \to \mathbb{R}$ on $(0, 1)$ and a constant $c \in \mathbb{R}$
such that $|f(x) - (l(1 - x) + c)| \le 63 \varepsilon$ for all $x \in (0, 1)$. -/
theorem exists_isLogarithmicOnIoo_abs_sub_le_of_zero {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution 0 ε f) :
    ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x - (l (1 - x) + c)| ≤ 63 * ε := by
  obtain ⟨l, c, hl, hbound⟩ := exists_isLogarithmicOnIoi_abs_sub_le_of_zero hε hf
  exact ⟨l, c, hl.isLogarithmicOnIoo, hbound⟩

end ZeroParameterStability

section MainStabilityTheorem

/-- Complete Hyers–Ulam stability classification on the open triangle $D_2$ for nonpositive
parameters: if $\alpha \le 0$, $\varepsilon \ge 0$, and $f$ satisfies
`IsApproxParametricInfoSolution α ε f`, then either $\alpha < 0$ and $f$ is within $15 \varepsilon$
on $(0, 1)$ of $x \mapsto a x^\alpha + b(1 - x)^\alpha - b$ for some $a, b \in \mathbb{R}$, or
$\alpha = 0$ and $f$ is within $63 \varepsilon$ on $(0, 1)$ of $x \mapsto l(1 - x) + c$ for some
logarithmic function $l$ on $(0, 1)$ and $c \in \mathbb{R}$. -/
theorem exists_approx_solution_on_openTriangle_of_nonpos {α ε : ℝ} (hα : α ≤ 0) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : IsApproxParametricInfoSolution α ε f) :
    (α < 0 ∧ ∃ a b : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |f x - (a * x ^ α + b * (1 - x) ^ α - b)| ≤ 15 * ε) ∨
    (α = 0 ∧ ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x - (l (1 - x) + c)| ≤ 63 * ε) := by
  rcases hα.lt_or_eq with hneg | rfl
  · exact Or.inl ⟨hneg, exists_parametricInfoModel_abs_sub_le_of_neg hneg hε hf⟩
  · exact Or.inr ⟨rfl, exists_isLogarithmicOnIoo_abs_sub_le_of_zero hε hf⟩

/-- Hyers–Ulam stability of the parametric fundamental equation of information on the open
triangle $D_2$ for nonpositive parameters $\alpha \le 0$ and $\varepsilon \ge 0$: if
$$|f(x) + (1 - x)^\alpha f(y / (1 - x)) - f(y) - (1 - y)^\alpha f(x / (1 - y))| \le \varepsilon$$
for all $(x, y) \in D_2$, then:
- when $\alpha < 0$, there exist $a, b \in \mathbb{R}$ such that
  $|f(x) - (a x^\alpha + b(1 - x)^\alpha - b)| \le 15 \varepsilon$ for all $x \in (0, 1)$;
- when $\alpha = 0$, there exist a logarithmic function $l$ on $(0, 1)$ and $c \in \mathbb{R}$
  such that $|f(x) - (l(1 - x) + c)| \le 63 \varepsilon$ for all $x \in (0, 1)$. -/
theorem stability_parametricInfo_openTriangle {α ε : ℝ} (hα : α ≤ 0) (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
      |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε) :
    (α < 0 → ∃ a b : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |f x - (a * x ^ α + b * (1 - x) ^ α - b)| ≤ 15 * ε) ∧
    (α = 0 → ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x - (l (1 - x) + c)| ≤ 63 * ε) := by
  rcases exists_approx_solution_on_openTriangle_of_nonpos hα hε
      ((isApproxParametricInfoSolution_def α ε f).mpr hf) with
    ⟨hneg, a, b, hab⟩ | ⟨rfl, l, c, hl, hlc⟩
  · exact ⟨fun _ ↦ ⟨a, b, hab⟩, fun h0 ↦ absurd h0 hneg.ne⟩
  · exact ⟨fun hlt ↦ absurd rfl hlt.ne, fun _ ↦ ⟨l, c, hl, hlc⟩⟩

end MainStabilityTheorem

section ExactSolutionsOnOpenTriangle

/-- Every exact solution $f$ of the parametric fundamental equation of information of degree $0$ on
the open triangle $D_2$ has the form $f(x) = l(1 - x) + c$ on $(0, 1)$ for some logarithmic
function $l$ on $(0, 1)$ and constant $c \in \mathbb{R}$. -/
theorem exists_isLogarithmicOnIoo_of_isParametricInfoSolution_zero {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution 0 f) :
    ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = l (1 - x) + c := by
  obtain ⟨l, c, hl, hbound⟩ := exists_isLogarithmicOnIoo_abs_sub_le_of_zero le_rfl
    (isApproxParametricInfoSolution_zero_iff.mpr hf)
  refine ⟨l, c, hl, fun x hx ↦ ?_⟩
  have h0 := hbound x hx
  rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at h0

/-- Characterization of exact solutions of the parametric fundamental equation of information of
degree $0$ on the open triangle $D_2$. -/
theorem isParametricInfoSolution_zero_iff_exists_isLogarithmicOnIoo {f : ℝ → ℝ} :
    IsParametricInfoSolution 0 f ↔
      ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = l (1 - x) + c :=
  ⟨exists_isLogarithmicOnIoo_of_isParametricInfoSolution_zero,
    fun ⟨_, c, hl, hfc⟩ ↦
      (isParametricInfoSolution_congr hfc).mpr (hl.isParametricInfoSolution_zero_one_sub_add c)⟩

/-- Complete characterization of exact solutions of the parametric fundamental equation of
information on the open triangle $D_2$ for all nonpositive parameters $\alpha \le 0$, obtained by
specializing Hyers–Ulam stability to $\varepsilon = 0$. -/
theorem isParametricInfoSolution_iff_of_nonpos {α : ℝ} (hα : α ≤ 0) {f : ℝ → ℝ} :
    IsParametricInfoSolution α f ↔
      (α < 0 ∧ ∃ a b : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = a * x ^ α + b * (1 - x) ^ α - b) ∨
      (α = 0 ∧ ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = l (1 - x) + c) := by
  constructor
  · intro hf
    rcases exists_approx_solution_on_openTriangle_of_nonpos hα le_rfl
        (isApproxParametricInfoSolution_zero_iff.mpr hf) with
      ⟨hneg, a, b, hab⟩ | ⟨hzero, l, c, hl, hlc⟩
    · refine Or.inl ⟨hneg, a, b, fun x hx ↦ ?_⟩
      have h0 := hab x hx
      rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
    · refine Or.inr ⟨hzero, l, c, hl, fun x hx ↦ ?_⟩
      have h0 := hlc x hx
      rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
  · rintro (⟨-, a, b, hab⟩ | ⟨rfl, l, c, hl, hlc⟩)
    · exact isParametricInfoSolution_of_eq_parametricInfoModel (c := a) (d := b) fun x hx ↦
        (hab x hx).trans (parametricInfoModel_apply α a b x).symm
    · exact (isParametricInfoSolution_congr hlc).mpr
        (hl.isParametricInfoSolution_zero_one_sub_add c)

end ExactSolutionsOnOpenTriangle

end Papers.arxiv_1307_0656

end
