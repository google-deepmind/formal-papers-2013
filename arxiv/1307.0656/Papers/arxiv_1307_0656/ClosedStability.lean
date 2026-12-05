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

public import Papers.arxiv_1307_0656.MainTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyers–Ulam Stability of the Parametric Fundamental Equation on the Half-Closed Triangle

This module formalizes Theorem 3.1 (the first corollary in Section 3) of Eszter Gselmann and Gyula
Maksa, *Stability of the parametric fundamental equation of information for nonpositive parameters*
(`arXiv:1307.0656v1`, lines 463–593), extending Hyers–Ulam stability of the parametric fundamental
equation of information from the open triangle $D^\circ$ (`Papers.arxiv_1307_0656.openTriangle`)
to the half-closed triangle $D$ (`Papers.arxiv_1307_0656.closedTriangle`) for all nonpositive
parameters $\alpha \le 0$:

1. **Zero-degree closed-domain model $h_2$**: defines
   `Papers.arxiv_1307_0656.closedZeroParametricModel` taking arbitrary prescribed endpoint values
   $a$ at $0$ and $b$ at $1$ and constant value $c$ on $(0, 1)$, and proves that it solves the
   degree-$0$ fundamental equation on $D$.
2. **Negative-parameter ($\alpha < 0$) stability and hyperstability on $D$**: shows that any
   $\varepsilon$-approximate solution $f$ on $D$ with $\alpha < 0$ satisfies the exact boundary
   conditions $f(0) = 0$ and $f(1) = a - b$, deduces the $15 \varepsilon$ Hyers–Ulam stability
   bound on $[0, 1]$ against `Papers.arxiv_1307_0656.closedParametricInfoModel`, and upgrades
   approximate solutions on $D$ to exact solutions when $\alpha < 0$.
3. **Zero-parameter ($\alpha = 0$) stability on $D$**: derives the diagonal approximate symmetry
   bound $|f(x) - f(1 - x)| \le \varepsilon$ on $(0, 1)$, combines it with the open-domain
   logarithmic approximation to bound $|l(1 - x) - l(x)| \le 127 \varepsilon$ on $(0, 1)$, deduces
   $l = 0$ on $(0, 1)$, and establishes the $63 \varepsilon$ stability bound on $[0, 1]$ against
   `Papers.arxiv_1307_0656.closedZeroParametricModel` (showing that passing from $D^\circ$ to
   $D$ eliminates non-constant logarithmic solutions while leaving $f(0)$ and $f(1)$ unconstrained).
4. **Combined stability and $\varepsilon = 0$ general solution on $D$**: combines both branches for
   all $\alpha \le 0$ and specializes $\varepsilon = 0$ to characterize all exact solutions of
   degree $\alpha \le 0$ on $D$.

## Main declarations

All declarations live in namespace `Papers.arxiv_1307_0656`:

- `closedZeroParametricModel`, `closedZeroParametricModel_def`, `closedZeroParametricModel_zero`,
  `closedZeroParametricModel_one`, `closedZeroParametricModel_of_ne`,
  `closedZeroParametricModel_of_mem_Ioo`,
  `isClosedParametricInfoSolution_closedZeroParametricModel`,
  `isClosedParametricInfoSolution_of_eq_closedZeroParametricModel`.
- `apply_zero_eq_zero_of_isClosedApproxParametricInfoSolution_of_neg`,
  `apply_one_eq_sub_of_isClosedApproxParametricInfoSolution_of_neg`,
  `exists_closedParametricInfoModel_abs_sub_le_of_neg`,
  `isClosedParametricInfoSolution_of_isClosedApproxParametricInfoSolution_of_neg`,
  `not_exists_strict_isClosedApproxParametricInfoSolution_of_neg`.
- `abs_sub_one_sub_le_of_isClosedApproxParametricInfoSolution_zero`,
  `exists_closedZeroParametricModel_abs_sub_le_of_zero`.
- `exists_closed_approx_solution_of_nonpos`, `stability_parametricInfo_closedTriangle`,
  `isClosedParametricInfoSolution_zero_iff_exists_eq`,
  `isClosedParametricInfoSolution_iff_of_nonpos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1307.0656v1`, Section 3,
lines 463–593):
- Closed-domain degree-$0$ model $h_2$ (lines 487–498, 505–507):
  `closedZeroParametricModel`, `closedZeroParametricModel_def`, `closedZeroParametricModel_zero`,
  `closedZeroParametricModel_one`, `closedZeroParametricModel_of_ne`,
  `closedZeroParametricModel_of_mem_Ioo`,
  `isClosedParametricInfoSolution_closedZeroParametricModel`,
  `isClosedParametricInfoSolution_of_eq_closedZeroParametricModel`.
- Negative-parameter ($\alpha < 0$) boundary values and Eqs. (3.1), (3.3), (3.4) (lines 471–486,
  508–534): `apply_zero_eq_zero_of_isClosedApproxParametricInfoSolution_of_neg`,
  `apply_one_eq_sub_of_isClosedApproxParametricInfoSolution_of_neg`,
  `exists_closedParametricInfoModel_abs_sub_le_of_neg`,
  `isClosedParametricInfoSolution_of_isClosedApproxParametricInfoSolution_of_neg`,
  `not_exists_strict_isClosedApproxParametricInfoSolution_of_neg`.
- Zero-parameter ($\alpha = 0$) closed-domain stability and Eqs. (3.2), (3.5)–(3.7) (lines 487–502,
  535–592): `abs_sub_one_sub_le_of_isClosedApproxParametricInfoSolution_zero`,
  `exists_closedZeroParametricModel_abs_sub_le_of_zero`.
- Full Theorem 3.1 (lines 467–502) and exact $\varepsilon = 0$ consequences:
  `exists_closed_approx_solution_of_nonpos`, `stability_parametricInfo_closedTriangle`,
  `isClosedParametricInfoSolution_zero_iff_exists_eq`,
  `isClosedParametricInfoSolution_iff_of_nonpos`.
-/

public section

noncomputable section

namespace Papers.arxiv_1307_0656

section ZeroDegreeClosedModel

/-- The three-parameter degree-$0$ closed-domain model $h_2$ taking value $a$ at $0$, $b$ at $1$,
and constant value $c$ elsewhere (in particular on $(0, 1)$). -/
@[expose] def closedZeroParametricModel (a b c x : ℝ) : ℝ :=
  if x = 0 then a else if x = 1 then b else c

/-- Definitional unfolding of `closedZeroParametricModel`. -/
lemma closedZeroParametricModel_def (a b c x : ℝ) :
    closedZeroParametricModel a b c x = if x = 0 then a else if x = 1 then b else c :=
  rfl

/-- Value of `closedZeroParametricModel` at $0$. -/
@[simp, grind =]
lemma closedZeroParametricModel_zero (a b c : ℝ) :
    closedZeroParametricModel a b c 0 = a := by
  simp [closedZeroParametricModel_def]

/-- Value of `closedZeroParametricModel` at $1$. -/
@[simp, grind =]
lemma closedZeroParametricModel_one (a b c : ℝ) :
    closedZeroParametricModel a b c 1 = b := by
  simp [closedZeroParametricModel_def]

/-- Off the endpoints $0$ and $1$, `closedZeroParametricModel a b c` takes the constant value
$c$. -/
lemma closedZeroParametricModel_of_ne {a b c x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    closedZeroParametricModel a b c x = c := by
  simp [closedZeroParametricModel_def, hx0, hx1]

/-- On the open interval $(0, 1)$, `closedZeroParametricModel a b c` takes the constant value
$c$. -/
lemma closedZeroParametricModel_of_mem_Ioo {a b c x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    closedZeroParametricModel a b c x = c :=
  closedZeroParametricModel_of_ne hx.1.ne' hx.2.ne

/-- For all $a, b, c \in \mathbb{R}$, `closedZeroParametricModel a b c` solves the parametric
fundamental equation of information of degree $0$ on the half-closed triangle $\overline{D}_2$. -/
theorem isClosedParametricInfoSolution_closedZeroParametricModel (a b c : ℝ) :
    IsClosedParametricInfoSolution 0 (closedZeroParametricModel a b c) := by
  intro x y hxy
  obtain ⟨hx0, hx1, hy0, hy1, hsum⟩ := mem_closedTriangle_iff.mp hxy
  simp only [Real.rpow_zero, one_mul]
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp only [closedZeroParametricModel_zero, sub_zero, div_one, zero_div]
    exact add_comm _ _
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp only [closedZeroParametricModel_zero, sub_zero, div_one, zero_div]
    exact add_comm _ _
  rcases hsum.eq_or_lt with hdiag | hstrict
  · have hxe : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx1⟩
    have hye : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy_pos, hy1⟩
    have hd1 : y / (1 - x) = 1 := by
      rw [show 1 - x = y by linarith, div_self hy_pos.ne']
    have hd2 : x / (1 - y) = 1 := by
      rw [show 1 - y = x by linarith, div_self hx_pos.ne']
    rw [closedZeroParametricModel_of_mem_Ioo hxe, closedZeroParametricModel_of_mem_Ioo hye,
      hd1, hd2, closedZeroParametricModel_one]
  · have hopen : (x, y) ∈ openTriangle := mem_openTriangle_iff.mpr ⟨hx_pos, hy_pos, hstrict⟩
    rw [closedZeroParametricModel_of_mem_Ioo (fst_mem_Ioo_of_mem_openTriangle hopen),
      closedZeroParametricModel_of_mem_Ioo (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hopen),
      closedZeroParametricModel_of_mem_Ioo (snd_mem_Ioo_of_mem_openTriangle hopen),
      closedZeroParametricModel_of_mem_Ioo (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hopen)]

/-- Any function agreeing with `closedZeroParametricModel a b c` on $[0, 1]$ satisfies
`IsClosedParametricInfoSolution 0`. -/
theorem isClosedParametricInfoSolution_of_eq_closedZeroParametricModel {a b c : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = closedZeroParametricModel a b c x) :
    IsClosedParametricInfoSolution 0 f :=
  (isClosedParametricInfoSolution_congr hf).mpr
    (isClosedParametricInfoSolution_closedZeroParametricModel a b c)

end ZeroDegreeClosedModel

section NegativeParameterClosedStability

/-- For $\alpha < 0$, every $\varepsilon$-approximate solution $f$ of the parametric fundamental
equation of information on the half-closed triangle $\overline{D}_2$ satisfies $f(0) = 0$. -/
theorem apply_zero_eq_zero_of_isClosedApproxParametricInfoSolution_of_neg {α ε : ℝ} (hα : α < 0)
    {f : ℝ → ℝ} (hf : IsClosedApproxParametricInfoSolution α ε f) :
    f 0 = 0 := by
  by_contra hne
  have hf0_pos : 0 < |f 0| := abs_pos.mpr hne
  let M : ℝ := max 2 ((ε + 1) / |f 0| + 1)
  have hM_gt1 : 1 < M := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  let t : ℝ := M ^ α⁻¹
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hM_pos α⁻¹
  have ht_lt1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg hM_gt1 (inv_lt_zero.mpr hα)
  have hx_mem : 1 - t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hineq := hf.abs_le_of_mem_closedTriangle (mk_zero_mem_closedTriangle hx_mem)
  have ht_pow : t ^ α = M := by
    dsimp [t]
    rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hα.ne, Real.rpow_one]
  rw [show 1 - (1 - t) = t by ring, zero_div, sub_zero, Real.one_rpow, one_mul, div_one, ht_pow,
    show f (1 - t) + M * f 0 - f 0 - f (1 - t) = (M - 1) * f 0 by ring,
    abs_mul, abs_of_pos (sub_pos.mpr hM_gt1)] at hineq
  have hge : (ε + 1) / |f 0| + 1 ≤ M := le_max_right _ _
  have hcontra : ε + 1 ≤ (M - 1) * |f 0| := (div_le_iff₀ hf0_pos).mp (by linarith)
  linarith

/-- For $\alpha < 0$, if $f$ satisfies `IsClosedApproxParametricInfoSolution α ε f` and is within
$15 \varepsilon$ of $x \mapsto a x^\alpha + b(1 - x)^\alpha - b$ on $(0, 1)$, then its boundary
value at $1$ is forced to be $f(1) = a - b$. -/
theorem apply_one_eq_sub_of_isClosedApproxParametricInfoSolution_of_neg {α ε a b : ℝ} (hα : α < 0)
    {f : ℝ → ℝ} (hf : IsClosedApproxParametricInfoSolution α ε f)
    (hab : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x - (a * x ^ α + b * (1 - x) ^ α - b)| ≤ 15 * ε) :
    f 1 = a - b := by
  have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |f 1 - (a - b)| * |(1 - x) ^ α - x ^ α| ≤ 31 * ε := by
    intro x hx
    have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
    have hdiag := hf.abs_le_of_mem_closedTriangle (mk_one_sub_mem_closedTriangle hx)
    rw [div_self h1x.1.ne', show 1 - (1 - x) = x by ring, div_self hx.1.ne'] at hdiag
    have h1 := hab x hx
    have h2 := hab (1 - x) h1x
    rw [show 1 - (1 - x) = x by ring] at h2
    set E₁ := f x + (1 - x) ^ α * f 1 - f (1 - x) - x ^ α * f 1
    set E₂ := f x - (a * x ^ α + b * (1 - x) ^ α - b)
    set E₃ := f (1 - x) - (a * (1 - x) ^ α + b * x ^ α - b)
    have hident : (f 1 - (a - b)) * ((1 - x) ^ α - x ^ α) = E₁ - E₂ + E₃ := by
      dsimp [E₁, E₂, E₃]
      ring
    rw [← abs_mul, hident]
    have htri1 := abs_add_le (E₁ - E₂) E₃
    have htri2 := abs_sub E₁ E₂
    linarith
  by_contra hne
  have hpos : 0 < |f 1 - (a - b)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h2_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos zero_lt_two (-α)
  let M : ℝ := max ((2 : ℝ) ^ (-α) + 1) ((31 * ε + 1) / |f 1 - (a - b)| + (2 : ℝ) ^ (-α))
  have hM_gt2 : (2 : ℝ) ^ (-α) < M := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hM_pos : 0 < M := h2_pos.trans hM_gt2
  let t : ℝ := M ^ α⁻¹
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hM_pos α⁻¹
  have ht_lt_half : t < 1 / 2 := by
    have h1 : M ^ α⁻¹ < ((2 : ℝ) ^ (-α)) ^ α⁻¹ :=
      Real.rpow_lt_rpow_of_neg h2_pos hM_gt2 (inv_lt_zero.mpr hα)
    rw [← Real.rpow_mul zero_le_two, neg_mul, mul_inv_cancel₀ hα.ne, Real.rpow_neg_one] at h1
    norm_num at h1
    exact h1
  have hx : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hle := hbound (1 - t) hx
  have ht_pow : t ^ α = M := by
    dsimp [t]
    rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hα.ne, Real.rpow_one]
  have hx_pow_le : (1 - t) ^ α ≤ (2 : ℝ) ^ (-α) := by
    rw [← show (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) by
      rw [one_div, Real.inv_rpow zero_le_two α, Real.rpow_neg zero_le_two α]]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) hα.le
  rw [show 1 - (1 - t) = t by ring, ht_pow] at hle
  have hdiff_pos : 0 < M - (1 - t) ^ α := by linarith
  rw [abs_of_pos hdiff_pos] at hle
  have hM_ge : (31 * ε + 1) / |f 1 - (a - b)| + (2 : ℝ) ^ (-α) ≤ M := le_max_right _ _
  have hdiff_ge : (31 * ε + 1) / |f 1 - (a - b)| ≤ M - (1 - t) ^ α := by linarith
  have hcontra : 31 * ε + 1 ≤ (M - (1 - t) ^ α) * |f 1 - (a - b)| :=
    (div_le_iff₀ hpos).mp hdiff_ge
  rw [mul_comm |f 1 - (a - b)|] at hle
  linarith

/-- Negative-parameter Hyers–Ulam stability on the half-closed triangle $\overline{D}_2$: for
$\alpha < 0$, $\varepsilon \ge 0$, and any $f : \mathbb{R} \to \mathbb{R}$ satisfying
`IsClosedApproxParametricInfoSolution α ε f`, there exist $a, b \in \mathbb{R}$ such that
`closedParametricInfoModel α a b` solves the degree-$\alpha$ fundamental equation on
$\overline{D}_2$ and
$|f(x) - \mathrm{closedParametricInfoModel}(\alpha, a, b, x)| \le 15 \varepsilon$
for all $x \in [0, 1]$. -/
theorem exists_closedParametricInfoModel_abs_sub_le_of_neg {α ε : ℝ} (hα : α < 0) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : IsClosedApproxParametricInfoSolution α ε f) :
    ∃ a b : ℝ, IsClosedParametricInfoSolution α (closedParametricInfoModel α a b) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - closedParametricInfoModel α a b x| ≤ 15 * ε := by
  obtain ⟨a, b, hab⟩ :=
    exists_parametricInfoModel_abs_sub_le_of_neg hα hε hf.isApproxParametricInfoSolution
  have hf0 : f 0 = 0 := apply_zero_eq_zero_of_isClosedApproxParametricInfoSolution_of_neg hα hf
  have hf1 : f 1 = a - b :=
    apply_one_eq_sub_of_isClosedApproxParametricInfoSolution_of_neg hα hf hab
  refine ⟨a, b, isClosedParametricInfoSolution_closedParametricInfoModel α a b, fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp only [hf0, closedParametricInfoModel_zero, sub_self, abs_zero]
    linarith
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · simp only [hf1, closedParametricInfoModel_one, sub_self, abs_zero]
    linarith
  rw [closedParametricInfoModel_of_mem_Ioo ⟨hx_pos, hx_lt⟩, parametricInfoModel_apply]
  exact hab x ⟨hx_pos, hx_lt⟩

/-- Hyperstability on the half-closed triangle $\overline{D}_2$ for negative parameters: when
$\alpha < 0$, every function satisfying `IsClosedApproxParametricInfoSolution α ε f` is an exact
solution on $\overline{D}_2$. -/
theorem isClosedParametricInfoSolution_of_isClosedApproxParametricInfoSolution_of_neg {α ε : ℝ}
    (hα : α < 0) {f : ℝ → ℝ} (hf : IsClosedApproxParametricInfoSolution α ε f) :
    IsClosedParametricInfoSolution α f := by
  have hε : 0 ≤ ε := nonneg_of_isClosedApproxParametricInfoSolution hf
  have hopen : IsParametricInfoSolution α f :=
    isParametricInfoSolution_of_isApproxParametricInfoSolution_of_neg hα
      hf.isApproxParametricInfoSolution
  rcases (isParametricInfoSolution_iff_of_nonpos hα.le).mp hopen with
    ⟨-, a, b, hIoo⟩ | ⟨h0, -⟩
  · have hab : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        |f x - (a * x ^ α + b * (1 - x) ^ α - b)| ≤ 15 * ε := fun x hx ↦ by
      rw [hIoo x hx, sub_self, abs_zero]
      linarith
    have hf0 : f 0 = 0 := apply_zero_eq_zero_of_isClosedApproxParametricInfoSolution_of_neg hα hf
    have hf1 : f 1 = a - b :=
      apply_one_eq_sub_of_isClosedApproxParametricInfoSolution_of_neg hα hf hab
    refine isClosedParametricInfoSolution_of_eq_closedParametricInfoModel (c := a) (d := b)
      fun x hx ↦ ?_
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [hf0, closedParametricInfoModel_zero]
    rcases hx.2.eq_or_lt with rfl | hx_lt
    · rw [hf1, closedParametricInfoModel_one]
    rw [closedParametricInfoModel_of_mem_Ioo ⟨hx_pos, hx_lt⟩, parametricInfoModel_apply]
    exact hIoo x ⟨hx_pos, hx_lt⟩
  · exact absurd h0 hα.ne

/-- Sharpness of $\alpha \ge 0$ in `exists_strict_isClosedApproxParametricInfoSolution`: for every
$\alpha < 0$ and $\varepsilon \in \mathbb{R}$, no function can satisfy
`IsClosedApproxParametricInfoSolution α ε` without already being an exact solution on
$\overline{D}_2$. -/
theorem not_exists_strict_isClosedApproxParametricInfoSolution_of_neg {α ε : ℝ} (hα : α < 0) :
    ¬ ∃ f : ℝ → ℝ,
      IsClosedApproxParametricInfoSolution α ε f ∧ ¬ IsClosedParametricInfoSolution α f := by
  rintro ⟨f, hf, hnot⟩
  exact hnot (isClosedParametricInfoSolution_of_isClosedApproxParametricInfoSolution_of_neg hα hf)

end NegativeParameterClosedStability

section ZeroParameterClosedStability

/-- Diagonal approximate symmetry at $\alpha = 0$: if $f$ satisfies
`IsClosedApproxParametricInfoSolution 0 ε f`, then $|f(x) - f(1 - x)| \le \varepsilon$ for all
$x \in (0, 1)$. -/
theorem abs_sub_one_sub_le_of_isClosedApproxParametricInfoSolution_zero {ε : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedApproxParametricInfoSolution 0 ε f) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |f x - f (1 - x)| ≤ ε := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hdiag := hf.abs_le_of_mem_closedTriangle (mk_one_sub_mem_closedTriangle hx)
  rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, div_self hx1.ne',
    show 1 - (1 - x) = x by ring, div_self hx.1.ne',
    show f x + f 1 - f (1 - x) - f 1 = f x - f (1 - x) by ring] at hdiag
  exact hdiag

/-- Zero-parameter Hyers–Ulam stability on the half-closed triangle $\overline{D}_2$: for every
$\varepsilon \ge 0$ and $f : \mathbb{R} \to \mathbb{R}$ satisfying
`IsClosedApproxParametricInfoSolution 0 ε f`, there exist $a, b, c \in \mathbb{R}$ such that
`closedZeroParametricModel a b c` solves the degree-$0$ fundamental equation on $\overline{D}_2$ and
$|f(x) - \mathrm{closedZeroParametricModel}(a, b, c, x)| \le 63 \varepsilon$ for all
$x \in [0, 1]$. -/
theorem exists_closedZeroParametricModel_abs_sub_le_of_zero {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IsClosedApproxParametricInfoSolution 0 ε f) :
    ∃ a b c : ℝ, IsClosedParametricInfoSolution 0 (closedZeroParametricModel a b c) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - closedZeroParametricModel a b c x| ≤ 63 * ε := by
  obtain ⟨l, c, hl, hlc⟩ :=
    exists_isLogarithmicOnIoo_abs_sub_le_of_zero hε hf.isApproxParametricInfoSolution
  have hl_bdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |l (1 - x) - l x| ≤ 127 * ε := by
    intro x hx
    have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
    have h1 : |l (1 - x) + c - f x| ≤ 63 * ε := by
      rw [abs_sub_comm]
      exact hlc x hx
    have h2 : |f (1 - x) - (l x + c)| ≤ 63 * ε := by
      have h := hlc (1 - x) h1x
      rwa [show 1 - (1 - x) = x by ring] at h
    have h3 : |f x - f (1 - x)| ≤ ε :=
      abs_sub_one_sub_le_of_isClosedApproxParametricInfoSolution_zero hf hx
    set A := l (1 - x) + c - f x
    set B := f (1 - x) - (l x + c)
    set C := f x - f (1 - x)
    have hident : l (1 - x) - l x = A + B + C := by
      dsimp [A, B, C]
      ring
    rw [hident]
    have htri1 := abs_add_le (A + B) C
    have htri2 := abs_add_le A B
    linarith
  refine ⟨f 0, f 1, c, isClosedParametricInfoSolution_closedZeroParametricModel (f 0) (f 1) c,
    fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp only [closedZeroParametricModel_zero, sub_self, abs_zero]
    linarith
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · simp only [closedZeroParametricModel_one, sub_self, abs_zero]
    linarith
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx_lt⟩
  have h1x_Ioo : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx_lt, by linarith⟩
  have hl_zero : l (1 - x) = 0 :=
    eq_zero_of_isLogarithmicOnIoo_of_abs_one_sub_sub_le hl hl_bdd h1x_Ioo
  rw [closedZeroParametricModel_of_mem_Ioo hx_Ioo]
  have h := hlc x hx_Ioo
  rwa [hl_zero, zero_add] at h

end ZeroParameterClosedStability

section FullClosedStabilityAndExactSolutions

/-- Complete Hyers–Ulam stability classification on the half-closed triangle $\overline{D}_2$ for
nonpositive parameters: if $\alpha \le 0$, $\varepsilon \ge 0$, and $f$ satisfies
`IsClosedApproxParametricInfoSolution α ε f`, then either $\alpha < 0$ and $f$ is within
$15 \varepsilon$ on $[0, 1]$ of `closedParametricInfoModel α a b` for some $a, b \in \mathbb{R}$, or
$\alpha = 0$ and $f$ is within $63 \varepsilon$ on $[0, 1]$ of `closedZeroParametricModel a b c`
for some $a, b, c \in \mathbb{R}$. -/
theorem exists_closed_approx_solution_of_nonpos {α ε : ℝ} (hα : α ≤ 0) (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IsClosedApproxParametricInfoSolution α ε f) :
    (α < 0 ∧ ∃ a b : ℝ, IsClosedParametricInfoSolution α (closedParametricInfoModel α a b) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - closedParametricInfoModel α a b x| ≤ 15 * ε) ∨
    (α = 0 ∧ ∃ a b c : ℝ, IsClosedParametricInfoSolution 0 (closedZeroParametricModel a b c) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - closedZeroParametricModel a b c x| ≤ 63 * ε) := by
  rcases hα.lt_or_eq with hneg | rfl
  · exact Or.inl ⟨hneg, exists_closedParametricInfoModel_abs_sub_le_of_neg hneg hε hf⟩
  · exact Or.inr ⟨rfl, exists_closedZeroParametricModel_abs_sub_le_of_zero hε hf⟩

/-- Hyers–Ulam stability of the parametric fundamental equation of information on the half-closed
triangle $\overline{D}_2$ for nonpositive parameters $\alpha \le 0$ and $\varepsilon \ge 0$: if
$$|f(x) + (1 - x)^\alpha f(y / (1 - x)) - f(y) - (1 - y)^\alpha f(x / (1 - y))| \le \varepsilon$$
for all $(x, y) \in \overline{D}_2$, then:
- when $\alpha < 0$, there exist $a, b \in \mathbb{R}$ such that
  `closedParametricInfoModel α a b` solves the degree-$\alpha$ fundamental equation on
  $\overline{D}_2$ and $|f(x) - \mathrm{closedParametricInfoModel}(\alpha, a, b, x)| \le
  15 \varepsilon$ for all $x \in [0, 1]$;
- when $\alpha = 0$, there exist $a, b, c \in \mathbb{R}$ such that
  `closedZeroParametricModel a b c` solves the degree-$0$ fundamental equation on $\overline{D}_2$
  and $|f(x) - \mathrm{closedZeroParametricModel}(a, b, c, x)| \le 63 \varepsilon$ for all
  $x \in [0, 1]$. -/
theorem stability_parametricInfo_closedTriangle {α ε : ℝ} (hα : α ≤ 0) (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : ∀ ⦃x y : ℝ⦄, (x, y) ∈ closedTriangle →
      |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε) :
    (α < 0 → ∃ a b : ℝ, IsClosedParametricInfoSolution α (closedParametricInfoModel α a b) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - closedParametricInfoModel α a b x| ≤ 15 * ε) ∧
    (α = 0 → ∃ a b c : ℝ, IsClosedParametricInfoSolution 0 (closedZeroParametricModel a b c) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - closedZeroParametricModel a b c x| ≤ 63 * ε) := by
  rcases exists_closed_approx_solution_of_nonpos hα hε
      ((isClosedApproxParametricInfoSolution_def α ε f).mpr hf) with
    ⟨hneg, hab⟩ | ⟨rfl, habc⟩
  · exact ⟨fun _ ↦ hab, fun h0 ↦ absurd h0 hneg.ne⟩
  · exact ⟨fun hlt ↦ absurd rfl hlt.ne, fun _ ↦ habc⟩

/-- Characterization of exact solutions of the parametric fundamental equation of information of
degree $0$ on the half-closed triangle $\overline{D}_2$: a function solves the degree-$0$ equation
on $\overline{D}_2$ if and only if it agrees on $[0, 1]$ with `closedZeroParametricModel a b c` for
some $a, b, c \in \mathbb{R}$. -/
theorem isClosedParametricInfoSolution_zero_iff_exists_eq {f : ℝ → ℝ} :
    IsClosedParametricInfoSolution 0 f ↔
      ∃ a b c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = closedZeroParametricModel a b c x := by
  constructor
  · intro hf
    obtain ⟨a, b, c, -, habc⟩ := exists_closedZeroParametricModel_abs_sub_le_of_zero le_rfl
      (isClosedApproxParametricInfoSolution_zero_iff.mpr hf)
    refine ⟨a, b, c, fun x hx ↦ ?_⟩
    have h0 := habc x hx
    rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
  · rintro ⟨a, b, c, h⟩
    exact isClosedParametricInfoSolution_of_eq_closedZeroParametricModel h

/-- Complete characterization of exact solutions of the parametric fundamental equation of
information on the half-closed triangle $\overline{D}_2$ for all nonpositive parameters
$\alpha \le 0$, obtained by specializing Hyers–Ulam stability to $\varepsilon = 0$. -/
theorem isClosedParametricInfoSolution_iff_of_nonpos {α : ℝ} (hα : α ≤ 0) {f : ℝ → ℝ} :
    IsClosedParametricInfoSolution α f ↔
      (α < 0 ∧ ∃ a b : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = closedParametricInfoModel α a b x) ∨
      (α = 0 ∧ ∃ a b c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = closedZeroParametricModel a b c x) := by
  constructor
  · intro hf
    rcases exists_closed_approx_solution_of_nonpos hα le_rfl
        (isClosedApproxParametricInfoSolution_zero_iff.mpr hf) with
      ⟨hneg, a, b, -, hab⟩ | ⟨hzero, a, b, c, -, habc⟩
    · refine Or.inl ⟨hneg, a, b, fun x hx ↦ ?_⟩
      have h0 := hab x hx
      rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
    · refine Or.inr ⟨hzero, a, b, c, fun x hx ↦ ?_⟩
      have h0 := habc x hx
      rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
  · rintro (⟨-, a, b, hab⟩ | ⟨rfl, a, b, c, habc⟩)
    · exact isClosedParametricInfoSolution_of_eq_closedParametricInfoModel hab
    · exact isClosedParametricInfoSolution_of_eq_closedZeroParametricModel habc

end FullClosedStabilityAndExactSolutions

end Papers.arxiv_1307_0656

end
