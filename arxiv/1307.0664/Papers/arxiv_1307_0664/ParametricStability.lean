module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann,
"On the stability of the modified entropy equation", arXiv:1307.0664 (v1),
https://arxiv.org/abs/1307.0664 (DOI: 10.1007/s00025-010-0053-1). Original paper copyright (c)
2013 Eszter Gselmann, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author or copyright
holders is implied. See README.md. -/

public import Papers.arxiv_1307_0664.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stability of the Parametric Fundamental Equation of Information for $\alpha \neq 1$

This module proves the three parametric fundamental equation stability results recalled in Section 2
of Eszter Gselmann, *On the stability of the modified entropy equation* (`arXiv:1307.0664v1`,
lines 373–433), together with the logarithmic extension and boundedness lemmas used in Section 3
(lines 634–653):

1. **Open triangle and exact solutions**: defines the open triangle
   $D^\circ = \{(x, y) \in \mathbb{R}^2 \mid x, y > 0,\; x + y < 1\}$
   (`Papers.arxiv_1307_0664.openTriangle`), exact degree-$\alpha$ solutions
   `Papers.arxiv_1307_0664.IsParametricInfoSolution`, and the two-parameter model family
   `Papers.arxiv_1307_0664.parametricInfoModel`.
2. **Homogeneous lift, skew, and cross-cancellation machinery**: develops the degree-$\alpha$
   homogeneous lift $F(u, v) = (u + v)^\alpha f(v / (u + v))$, homogeneous skew
   $g(u) = F(u, 1) - F(1, u)$, symmetrized lift $G(u, v) = F(u, v) + g(v)$, and two-variable
   reduced defect cross-cancellation bound for arbitrary $\alpha \in \mathbb{R}$.
3. **Hyperstability for $\alpha < 0$ (Theorem 2.3, `[Gse09]`)**: proves that for $\alpha < 0$
   and $\varepsilon \ge 0$, $f : \mathbb{R} \to \mathbb{R}$ satisfies the $\varepsilon$-approximate
   parametric fundamental equation on $D^\circ$ (`Papers.arxiv_1307_0664.openTriangle`) if and
   only if $f(x) = a x^\alpha + b(1 - x)^\alpha - b$ for all $x \in (0, 1)$ for some
   $a, b \in \mathbb{R}$.
4. **Logarithmic stability for $\alpha = 0$ (Theorem 2.4, `[GM08]`) and Radó–Baker extension**:
   proves Hyers–Ulam stability of Cauchy's logarithmic equation on $(0, +\infty)$, derives the
   $63\varepsilon$ approximation $|f(x) - (l(1 - x) + c)| \le 63\varepsilon$ on $(0, 1)$ (Eq.
   (2.16)) with $l$ logarithmic on $(0, 1)$ (`IsLogarithmicOnSet (Set.Ioo 0 1) l`), extends
   logarithmic functions uniquely from $(0, 1)$ to $(0, +\infty)$, and proves that any logarithmic
   function on $(0, 1)$ with $|l(x) - l(1 - x)|$ bounded on $(0, 1)$ vanishes identically on
   $(0, 1)$.
5. **Superstability for $0 < \alpha \neq 1$ (Theorem 2.5, `[Gse09a]`)**: defines the explicit
   stability factor
   $$K(\alpha) = |2^{1 - \alpha} - 1|^{-1}
     \left(3 + 12 \cdot 2^\alpha + \frac{32 \cdot 3^{\alpha + 1}}{|2^{-\alpha} - 1|}\right)$$
   (`Papers.arxiv_1307_0664.posParamStabilityFactor`) and proves that every
   $\varepsilon$-approximate solution on $D^\circ$ satisfies
   $|f(x) - (a x^\alpha + b(1 - x)^\alpha - b)| \le K(\alpha)\varepsilon$ for all $x \in (0, 1)$.

## Main declarations

- `Papers.arxiv_1307_0664.openTriangle`, `Papers.arxiv_1307_0664.mem_openTriangle_iff`,
  `Papers.arxiv_1307_0664.IsParametricInfoSolution`,
  `Papers.arxiv_1307_0664.parametricInfoModel`,
  `Papers.arxiv_1307_0664.isParametricInfoSolution_parametricInfoModel`.
- `Papers.arxiv_1307_0664.IsApproxParametricInfoOnOpenTriangle`,
  `Papers.arxiv_1307_0664.isApproxParametricInfoOnOpenTriangle_iff`,
  `Papers.arxiv_1307_0664.isApproxParametricInfoOnOpenTriangle_zero_iff`.
- `Papers.arxiv_1307_0664.approx_parametricInfo_iff_exists_eq_of_neg`,
  `Papers.arxiv_1307_0664.exists_eq_of_approx_parametricInfo_neg`.
- `Papers.arxiv_1307_0664.exists_isLogarithmicOnSet_Ioo_abs_sub_le_of_zero`,
  `Papers.arxiv_1307_0664.extendLogFromUnitInterval`,
  `Papers.arxiv_1307_0664.isLogarithmicOnSet_Ioi_extendLogFromUnitInterval`,
  `Papers.arxiv_1307_0664.eq_zero_of_isLogarithmicOnSet_Ioo_of_abs_sub_one_sub_le`.
- `Papers.arxiv_1307_0664.posParamStabilityFactor`,
  `Papers.arxiv_1307_0664.posParamStabilityFactor_pos`,
  `Papers.arxiv_1307_0664.exists_abs_sub_le_posParamStabilityFactor`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1307.0664v1`):
- Section 2, Theorem 2.3 (lines 378–393, citing `[Gse09]`):
  `openTriangle`, `approx_parametricInfo_iff_exists_eq_of_neg`,
  `exists_eq_of_approx_parametricInfo_neg`.
- Section 2, Theorem 2.4 and Eq. (2.16) (lines 395–410, citing `[GM08]`):
  `exists_isLogarithmicOnSet_Ioo_abs_sub_le_of_zero`.
- Section 2, Theorem 2.5 (lines 413–433, citing `[Gse09a]`):
  `posParamStabilityFactor`, `posParamStabilityFactor_pos`,
  `exists_abs_sub_le_posParamStabilityFactor`.
- Section 3, logarithmic extension and boundedness step (lines 634–653, citing `[RB87]`):
  `extendLogFromUnitInterval`, `extendLogFromUnitInterval_eq_of_mem_Ioo`,
  `isLogarithmicOnSet_Ioi_extendLogFromUnitInterval`,
  `eq_zero_of_isLogarithmicOnSet_Ioo_of_abs_sub_one_sub_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1307_0664

open Filter Topology

section OpenTriangleAndExactSolutions

/-- The open planar triangle
$D^\circ = \{(x, y) \in \mathbb{R}^2 \mid x > 0,\; y > 0,\; x + y < 1\}$. -/
@[expose] def openTriangle : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- Membership characterization for `openTriangle`. -/
lemma mem_openTriangle_iff {p : ℝ × ℝ} :
    p ∈ openTriangle ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 :=
  Iff.rfl

/-- The first coordinate of a point in `openTriangle` lies in $(0, 1)$. -/
lemma fst_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.1, by linarith [h.2.1, h.2.2]⟩

/-- The second coordinate of a point in `openTriangle` lies in $(0, 1)$. -/
lemma snd_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.2.1, by linarith [h.1, h.2.2]⟩

/-- For $(x, y) \in D^\circ$, the conditional ratio $y / (1 - x)$ lies in $(0, 1)$. -/
lemma div_one_sub_fst_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    y / (1 - x) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx1 : 0 < 1 - x := by linarith [h.2.1, h.2.2]
  exact ⟨div_pos h.2.1 hx1, (div_lt_one hx1).mpr (by linarith [h.2.2])⟩

/-- For $(x, y) \in D^\circ$, the symmetric conditional ratio $x / (1 - y)$ lies in $(0, 1)$. -/
lemma div_one_sub_snd_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    x / (1 - y) ∈ Set.Ioo (0 : ℝ) 1 :=
  div_one_sub_fst_mem_Ioo_of_mem_openTriangle ⟨h.2.1, h.1, by linarith [h.2.2]⟩

/-- For $s, u \in (0, 1)$, the pair $(1 - s, s u)$ lies in $D^\circ$. -/
lemma one_sub_smul_mem_openTriangle {s u : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : (1 - s, s * u) ∈ openTriangle := by
  refine ⟨by linarith [hs.2], mul_pos hs.1 hu.1, ?_⟩
  have hsu : s * u < s * 1 := mul_lt_mul_of_pos_left hu.2 hs.1
  linarith

/-- The concrete point $(1/4, 1/4)$ belongs to `openTriangle`. -/
lemma quarter_pair_mem_openTriangle : ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ openTriangle := by
  rw [mem_openTriangle_iff]
  norm_num

/-- A function $f : \mathbb{R} \to \mathbb{R}$ satisfies the parametric fundamental equation of
information of degree $\alpha$ on $D^\circ$ if
$f(x) + (1 - x)^\alpha f(y / (1 - x)) = f(y) + (1 - y)^\alpha f(x / (1 - y))$ for all
$(x, y) \in D^\circ$. -/
@[expose] def IsParametricInfoSolution (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y))

/-- Definitional unfolding of `IsParametricInfoSolution`. -/
lemma isParametricInfoSolution_def (α : ℝ) (f : ℝ → ℝ) :
    IsParametricInfoSolution α f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
        f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) :=
  Iff.rfl

/-- Evaluates a solution `IsParametricInfoSolution α f` at a point `(x, y) ∈ openTriangle`. -/
lemma IsParametricInfoSolution.eq_of_mem_openTriangle {α : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) {x y : ℝ} (hxy : (x, y) ∈ openTriangle) :
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) :=
  hf hxy

/-- Sums of solutions to `IsParametricInfoSolution α` are solutions. -/
lemma IsParametricInfoSolution.add {α : ℝ} {f g : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) (hg : IsParametricInfoSolution α g) :
    IsParametricInfoSolution α (f + g) := by
  intro x y hxy
  have h1 := hf hxy
  have h2 := hg hxy
  simp only [Pi.add_apply]
  linarith

/-- Scalar multiples of solutions to `IsParametricInfoSolution α` are solutions. -/
lemma IsParametricInfoSolution.const_mul {α : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) (c : ℝ) :
    IsParametricInfoSolution α (fun x ↦ c * f x) := by
  intro x y hxy
  linear_combination c * hf hxy

/-- Congruence on $(0, 1)$ for `IsParametricInfoSolution`. -/
theorem isParametricInfoSolution_congr {α : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) :
    IsParametricInfoSolution α f ↔ IsParametricInfoSolution α g := by
  constructor <;> intro hf x y hxy
  · have hfg := hf hxy
    rw [h x (fst_mem_Ioo_of_mem_openTriangle hxy),
      h (y / (1 - x)) (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy),
      h y (snd_mem_Ioo_of_mem_openTriangle hxy),
      h (x / (1 - y)) (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy)] at hfg
    exact hfg
  · have hfg := hf hxy
    rw [← h x (fst_mem_Ioo_of_mem_openTriangle hxy),
      ← h (y / (1 - x)) (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy),
      ← h y (snd_mem_Ioo_of_mem_openTriangle hxy),
      ← h (x / (1 - y)) (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy)] at hfg
    exact hfg

/-- The two-parameter degree-$\alpha$ model family $x \mapsto c x^\alpha + d(1 - x)^\alpha - d$. -/
@[expose] def parametricInfoModel (α c d x : ℝ) : ℝ :=
  c * x ^ α + d * (1 - x) ^ α - d

/-- Evaluation form of `parametricInfoModel`. -/
lemma parametricInfoModel_apply (α c d x : ℝ) :
    parametricInfoModel α c d x = c * x ^ α + d * (1 - x) ^ α - d :=
  rfl

/-- For every $\alpha \in \mathbb{R}$, $x \mapsto x^\alpha$ solves the degree-$\alpha$ fundamental
equation on $D^\circ$. -/
theorem isParametricInfoSolution_rpow (α : ℝ) :
    IsParametricInfoSolution α (fun x ↦ x ^ α) := by
  intro x y hxy
  have hx1 : 0 < 1 - x := by linarith [hxy.2.1, hxy.2.2]
  have hy1 : 0 < 1 - y := by linarith [hxy.1, hxy.2.2]
  dsimp only
  rw [Real.div_rpow hxy.2.1.le hx1.le, Real.div_rpow hxy.1.le hy1.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx1 α).ne',
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy1 α).ne', add_comm]

/-- For every $\alpha \in \mathbb{R}$, $x \mapsto (1 - x)^\alpha - 1$ solves the degree-$\alpha$
fundamental equation on $D^\circ$. -/
theorem isParametricInfoSolution_one_sub_rpow_sub_one (α : ℝ) :
    IsParametricInfoSolution α (fun x ↦ (1 - x) ^ α - 1) := by
  intro x y hxy
  have hx1 : 0 < 1 - x := by linarith [hxy.2.1, hxy.2.2]
  have hy1 : 0 < 1 - y := by linarith [hxy.1, hxy.2.2]
  have hxy1 : 0 < 1 - x - y := by linarith [hxy.2.2]
  have hL : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by field_simp [hx1.ne']
  have hR : 1 - x / (1 - y) = (1 - x - y) / (1 - y) := by field_simp [hy1.ne']; ring
  dsimp only
  rw [hL, hR, Real.div_rpow hxy1.le hx1.le, Real.div_rpow hxy1.le hy1.le,
    mul_sub, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx1 α).ne',
    mul_sub, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy1 α).ne']
  ring

/-- For every $\alpha, c, d \in \mathbb{R}$, `parametricInfoModel α c d` solves the degree-$\alpha$
fundamental equation on $D^\circ$. -/
theorem isParametricInfoSolution_parametricInfoModel (α c d : ℝ) :
    IsParametricInfoSolution α (parametricInfoModel α c d) := by
  have hsol := ((isParametricInfoSolution_rpow α).const_mul c).add
    ((isParametricInfoSolution_one_sub_rpow_sub_one α).const_mul d)
  intro x y hxy
  simpa only [parametricInfoModel_apply, Pi.add_apply, mul_sub, mul_one, ← add_sub_assoc]
    using hsol hxy

/-- Any function agreeing with `parametricInfoModel α c d` on $(0, 1)$ satisfies
`IsParametricInfoSolution α`. -/
theorem isParametricInfoSolution_of_eq_parametricInfoModel {α c d : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = parametricInfoModel α c d x) :
    IsParametricInfoSolution α f :=
  (isParametricInfoSolution_congr hf).mpr (isParametricInfoSolution_parametricInfoModel α c d)

/-- At $\alpha = 0$, every multiplicative-to-additive function $g$ on $(0, 1)$ and constant $c$
yield a solution $x \mapsto g(1 - x) + c$ to the degree-$0$ fundamental equation on $D^\circ$. -/
theorem isParametricInfoSolution_zero_of_mul_add {g : ℝ → ℝ}
    (hg : ∀ ⦃u v : ℝ⦄, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 → g (u * v) = g u + g v)
    (c : ℝ) :
    IsParametricInfoSolution 0 (fun x ↦ g (1 - x) + c) := by
  intro x y hxy
  have hx : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
    have := fst_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hy : 1 - y ∈ Set.Ioo (0 : ℝ) 1 := by
    have := snd_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h1x : 1 - y / (1 - x) ∈ Set.Ioo (0 : ℝ) 1 := by
    have := div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h1y : 1 - x / (1 - y) ∈ Set.Ioo (0 : ℝ) 1 := by
    have := div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hL : (1 - x) * (1 - y / (1 - x)) = 1 - x - y := by field_simp [hx.1.ne']
  have hR : (1 - y) * (1 - x / (1 - y)) = 1 - x - y := by field_simp [hy.1.ne']; ring
  simp only [Real.rpow_zero, one_mul]
  have hmL := hg hx h1x
  have hmR := hg hy h1y
  rw [hL] at hmL
  rw [hR] at hmR
  linarith

/-- At $\alpha = 0$, $x \mapsto \log(1 - x)$ solves the degree-$0$ fundamental equation on
$D^\circ$. -/
theorem isParametricInfoSolution_zero_log_one_sub :
    IsParametricInfoSolution 0 (fun x ↦ Real.log (1 - x)) := by
  have h := isParametricInfoSolution_zero_of_mul_add
    (fun u v hu hv ↦ Real.log_mul hu.1.ne' hv.1.ne') 0
  simpa only [add_zero] using h

end OpenTriangleAndExactSolutions

section ApproxParametricInfoPredicate

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is an $\varepsilon$-approximate solution of the
parametric fundamental equation of information of degree $\alpha$ on the open triangle $D^\circ$ if
$$|f(x) + (1 - x)^\alpha f(y / (1 - x)) - f(y) - (1 - y)^\alpha f(x / (1 - y))| \le \varepsilon$$
for all $(x, y) \in D^\circ$. -/
@[expose] def IsApproxParametricInfoOnOpenTriangle (α ε : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
    |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε

/-- Definitional unfolding of `IsApproxParametricInfoOnOpenTriangle`. -/
lemma isApproxParametricInfoOnOpenTriangle_def (α ε : ℝ) (f : ℝ → ℝ) :
    IsApproxParametricInfoOnOpenTriangle α ε f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
        |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε :=
  Iff.rfl

/-- Coordinate characterization of `IsApproxParametricInfoOnOpenTriangle`. -/
@[simp, grind =]
lemma isApproxParametricInfoOnOpenTriangle_iff {α ε : ℝ} {f : ℝ → ℝ} :
    IsApproxParametricInfoOnOpenTriangle α ε f ↔
      ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x + y < 1 →
        |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε := by
  simp [isApproxParametricInfoOnOpenTriangle_def, mem_openTriangle_iff, and_imp]

/-- Zero-tolerance approximate solutions on $D^\circ$ coincide with exact solutions
`IsParametricInfoSolution α f`. -/
theorem isApproxParametricInfoOnOpenTriangle_zero_iff {α : ℝ} {f : ℝ → ℝ} :
    IsApproxParametricInfoOnOpenTriangle α 0 f ↔ IsParametricInfoSolution α f := by
  rw [isApproxParametricInfoOnOpenTriangle_def, isParametricInfoSolution_def]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  rw [abs_nonpos_iff]
  constructor <;> intro h <;> linarith

/-- Every exact solution on $D^\circ$ is an $\varepsilon$-approximate solution whenever
$\varepsilon \ge 0$. -/
theorem IsParametricInfoSolution.isApproxParametricInfoOnOpenTriangle {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) (hε : 0 ≤ ε) :
    IsApproxParametricInfoOnOpenTriangle α ε f :=
  fun _ _ hxy ↦ (isApproxParametricInfoOnOpenTriangle_zero_iff.mpr hf hxy).trans hε

/-- Subtracting an exact solution on $D^\circ$ preserves
`IsApproxParametricInfoOnOpenTriangle α ε`. -/
theorem IsApproxParametricInfoOnOpenTriangle.sub_of_isParametricInfoSolution {α ε : ℝ}
    {f g : ℝ → ℝ} (hf : IsApproxParametricInfoOnOpenTriangle α ε f)
    (hg : IsParametricInfoSolution α g) :
    IsApproxParametricInfoOnOpenTriangle α ε (f - g) := by
  intro x y hxy
  have hg_eq := hg.eq_of_mem_openTriangle hxy
  have hdiff :
      (f - g) x + (1 - x) ^ α * (f - g) (y / (1 - x)) -
        (f - g) y - (1 - y) ^ α * (f - g) (x / (1 - y)) =
      f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y)) := by
    simp only [Pi.sub_apply]
    linarith
  rw [hdiff]
  exact hf hxy

/-- Nonnegativity of $\varepsilon$ from `IsApproxParametricInfoOnOpenTriangle α ε f`. -/
theorem nonneg_of_isApproxParametricInfoOnOpenTriangle {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoOnOpenTriangle α ε f) : 0 ≤ ε :=
  (abs_nonneg _).trans (hf quarter_pair_mem_openTriangle)

end ApproxParametricInfoPredicate

section HomogeneousLiftMachinery

private def homLift (α : ℝ) (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (u + v) ^ α * f (v / (u + v))

private def homSkew (α : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  homLift α f u 1 - homLift α f 1 u

private def symLift (α : ℝ) (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  homLift α f u v + homSkew α f v

private lemma homLift_smul (α : ℝ) (f : ℝ → ℝ) {t u v : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    homLift α f (t * u) (t * v) = t ^ α * homLift α f u v := by
  have huv : 0 < u + v := add_pos hu hv
  dsimp [homLift]
  rw [← mul_add, Real.mul_rpow ht.le huv.le, mul_div_mul_left v (u + v) ht.ne', mul_assoc]

private lemma homLift_one_sub (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    homLift α f (1 - x) x = f x := by
  simp [homLift]

private lemma homLift_self_one_sub (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    homLift α f x (1 - x) = f (1 - x) := by
  simp [homLift]

private lemma homSkew_one (α : ℝ) (f : ℝ → ℝ) : homSkew α f 1 = 0 := by
  simp [homSkew]

private lemma abs_homLift_cocycle_le {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoOnOpenTriangle α ε f) {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    |homLift α f (u + v) w + homLift α f u v -
        homLift α f (u + w) v - homLift α f u w| ≤ ε * (u + v + w) ^ α := by
  set s : ℝ := u + v + w
  have hs : 0 < s := by dsimp [s]; linarith
  have huv : 0 < u + v := add_pos hu hv
  have huw : 0 < u + w := add_pos hu hw
  have htri : (w / s, v / s) ∈ openTriangle := by
    rw [mem_openTriangle_iff]
    exact ⟨div_pos hw hs, div_pos hv hs, by rw [← add_div, div_lt_one hs]; dsimp [s]; linarith⟩
  have hineq := hf htri
  have h1w : 1 - w / s = (u + v) / s := by dsimp [s]; field_simp [hs.ne']; ring
  have h1v : 1 - v / s = (u + w) / s := by dsimp [s]; field_simp [hs.ne']; ring
  have hdiv1 : (v / s) / (1 - w / s) = v / (u + v) := by rw [h1w]; field_simp [hs.ne', huv.ne']
  have hdiv2 : (w / s) / (1 - v / s) = w / (u + w) := by rw [h1v]; field_simp [hs.ne', huw.ne']
  rw [hdiv1, hdiv2, h1w, h1v, Real.div_rpow huv.le hs.le α, Real.div_rpow huw.le hs.le α] at hineq
  have hs_pow : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hmul := mul_le_mul_of_nonneg_right hineq hs_pow.le
  have habs :
      |f (w / s) + (u + v) ^ α / s ^ α * f (v / (u + v)) - f (v / s) -
          (u + w) ^ α / s ^ α * f (w / (u + w))| * s ^ α =
        |(f (w / s) + (u + v) ^ α / s ^ α * f (v / (u + v)) - f (v / s) -
            (u + w) ^ α / s ^ α * f (w / (u + w))) * s ^ α| := by
    rw [abs_mul, abs_of_pos hs_pow]
  have hident :
      (f (w / s) + (u + v) ^ α / s ^ α * f (v / (u + v)) - f (v / s) -
          (u + w) ^ α / s ^ α * f (w / (u + w))) * s ^ α =
        homLift α f (u + v) w + homLift α f u v -
          homLift α f (u + w) v - homLift α f u w := by
    dsimp [homLift]
    rw [show u + v + w = s from rfl, show u + w + v = s by dsimp [s]; ring]
    field_simp [hs_pow.ne']
  rwa [habs, hident] at hmul

private lemma abs_symLift_sub_swap_le {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoOnOpenTriangle α ε f) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |symLift α f u v - symLift α f v u| ≤ 3 * ε * (u + v + 1) ^ α := by
  have h1 := abs_homLift_cocycle_le hf hu hv zero_lt_one
  have h2 := abs_homLift_cocycle_le hf hv hu zero_lt_one
  have h3 := abs_homLift_cocycle_le hf zero_lt_one hu hv
  rw [show v + u = u + v by ring] at h2
  rw [show 1 + u = u + 1 by ring, show 1 + v = v + 1 by ring,
    show u + 1 + v = u + v + 1 by ring] at h3
  set A := homLift α f (u + v) 1 + homLift α f u v - homLift α f (u + 1) v - homLift α f u 1
  set B := homLift α f (u + v) 1 + homLift α f v u - homLift α f (v + 1) u - homLift α f v 1
  set C := homLift α f (u + 1) v + homLift α f 1 u - homLift α f (v + 1) u - homLift α f 1 v
  rw [show symLift α f u v - symLift α f v u = A - B + C by dsimp [symLift, homSkew, A, B, C]; ring]
  have htri1 := abs_add_le (A - B) C
  have htri2 := abs_sub A B
  linarith

private def redDefect (α : ℝ) (f₀ : ℝ → ℝ) (p q : ℝ) : ℝ :=
  f₀ p + p ^ α * f₀ q - f₀ (p * q) - (1 - p * q) ^ α * f₀ ((1 - p) / (1 - p * q))

private lemma one_sub_div_one_sub_mul_mem_Ioo {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - p) / (1 - p * q) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpq_lt : p * q < p := by nlinarith [hp.1, hp.2, hq.1, hq.2]
  have hden : 0 < 1 - p * q := by linarith [hp.2]
  exact ⟨div_pos (by linarith [hp.2]) hden, (div_lt_one hden).mpr (by linarith)⟩

private lemma abs_redDefect_le {α ε δ : ℝ} {f₀ : ℝ → ℝ}
    (hf₀ : IsApproxParametricInfoOnOpenTriangle α ε f₀)
    (hδ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f₀ x - f₀ (1 - x)| ≤ δ)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    |redDefect α f₀ p q| ≤ ε + δ := by
  have hineq := hf₀ (one_sub_smul_mem_openTriangle hp hq)
  rw [show 1 - (1 - p) = p by ring, mul_div_cancel_left₀ q hp.1.ne'] at hineq
  have hsym := hδ p hp
  set A := f₀ (1 - p) + p ^ α * f₀ q - f₀ (p * q) - (1 - p * q) ^ α * f₀ ((1 - p) / (1 - p * q))
  rw [show redDefect α f₀ p q = (f₀ p - f₀ (1 - p)) + A by dsimp [redDefect, A]; ring]
  have htri_abs := abs_add_le (f₀ p - f₀ (1 - p)) A
  linarith

private lemma abs_redDefect_cross_le {α ε δ : ℝ} {f₀ : ℝ → ℝ}
    (hf₀ : IsApproxParametricInfoOnOpenTriangle α ε f₀)
    (hδ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f₀ x - f₀ (1 - x)| ≤ δ)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    |f₀ p * (q ^ α + (1 - q) ^ α - 1) - f₀ q * (p ^ α + (1 - p) ^ α - 1)| ≤
      2 * (ε + δ) + (1 - p * q) ^ α * (ε + 2 * δ) := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have hpq : 0 < 1 - p * q := by nlinarith [hp.1, hp.2, hq.1, hq.2]
  have hrp : (1 - q) / (1 - p * q) * p = 1 - (1 - p) / (1 - p * q) := by
    rw [div_mul_eq_mul_div, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpq.ne']; ring
  have h1rp : 1 - (1 - q) / (1 - p * q) * p = (1 - p) / (1 - p * q) := by rw [hrp]; ring
  have hquot : (1 - (1 - q) / (1 - p * q)) / (1 - (1 - q) / (1 - p * q) * p) = q := by
    have hnum : 1 - (1 - q) / (1 - p * q) = q * ((1 - p) / (1 - p * q)) := by
      rw [mul_div_assoc', sub_eq_iff_eq_add, ← add_div, eq_comm, div_eq_one_iff_eq hpq.ne']; ring
    rw [h1rp, hnum, mul_div_cancel_right₀ q (div_pos hp1 hpq).ne']
  have hpow_q : (1 - p * q) ^ α * ((1 - q) / (1 - p * q)) ^ α = (1 - q) ^ α := by
    rw [Real.div_rpow hq1.le hpq.le α, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpq α).ne']
  have hpow_p : (1 - p * q) ^ α * ((1 - p) / (1 - p * q)) ^ α = (1 - p) ^ α := by
    rw [Real.div_rpow hp1.le hpq.le α, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpq α).ne']
  have hcross_eq :
      f₀ p * (q ^ α + (1 - q) ^ α - 1) - f₀ q * (p ^ α + (1 - p) ^ α - 1) =
        (redDefect α f₀ q p - redDefect α f₀ p q) +
          (1 - p * q) ^ α *
            (redDefect α f₀ ((1 - q) / (1 - p * q)) p +
              (f₀ (1 - (1 - p) / (1 - p * q)) - f₀ ((1 - p) / (1 - p * q)))) := by
    dsimp [redDefect]
    simp only [mul_comm q p]
    rw [hquot, h1rp, hrp]
    linear_combination -(f₀ p * hpow_q) + f₀ q * hpow_p
  rw [hcross_eq]
  have hr_q : (1 - q) / (1 - p * q) ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa only [mul_comm q p] using one_sub_div_one_sub_mul_mem_Ioo hq hp
  have hF1 := abs_redDefect_le hf₀ hδ hq hp
  have hF2 := abs_redDefect_le hf₀ hδ hp hq
  have hF3 := abs_redDefect_le hf₀ hδ hr_q hp
  have hsym : |f₀ (1 - (1 - p) / (1 - p * q)) - f₀ ((1 - p) / (1 - p * q))| ≤ δ := by
    rw [abs_sub_comm]; exact hδ _ (one_sub_div_one_sub_mul_mem_Ioo hp hq)
  have hpq_nn : 0 ≤ (1 - p * q) ^ α := Real.rpow_nonneg hpq.le α
  set A := redDefect α f₀ q p
  set B := redDefect α f₀ p q
  set C := redDefect α f₀ ((1 - q) / (1 - p * q)) p
  set D := f₀ (1 - (1 - p) / (1 - p * q)) - f₀ ((1 - p) / (1 - p * q))
  have hCD : |C + D| ≤ ε + 2 * δ := by have := abs_add_le C D; linarith
  have hmul : |(1 - p * q) ^ α * (C + D)| ≤ (1 - p * q) ^ α * (ε + 2 * δ) := by
    rw [abs_mul, abs_of_nonneg hpq_nn]; exact mul_le_mul_of_nonneg_left hCD hpq_nn
  have htri1 := abs_add_le (A - B) ((1 - p * q) ^ α * (C + D))
  have htri2 := abs_sub A B
  linarith

/-- Key four-point cocycle identity on $(0, +\infty)^2$ comparing `homSkew α f` at $t$ and $u$:
$$(g(u) (t^\alpha - 1) - g(t) (u^\alpha - 1))$$
splits as a signed sum of four `symLift` swap defects at $(t, t u)$, $(1, t)$, $(u, t u)$, and
$(1, u)$. -/
private lemma abs_homSkew_cross_rpow_le {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoOnOpenTriangle α ε f) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    |homSkew α f u * (t ^ α - 1) - homSkew α f t * (u ^ α - 1)| ≤
      3 * ε * ((t + t * u + 1) ^ α + (1 + t + 1) ^ α +
        (u + t * u + 1) ^ α + (1 + u + 1) ^ α) := by
  have h1 := abs_symLift_sub_swap_le hf ht (mul_pos ht hu)
  have h2 := abs_symLift_sub_swap_le hf zero_lt_one ht
  have h3 := abs_symLift_sub_swap_le hf hu (mul_pos ht hu)
  have h4 := abs_symLift_sub_swap_le hf zero_lt_one hu
  have hs1 : homLift α f t (t * u) = t ^ α * homLift α f 1 u := by
    simpa using homLift_smul α f ht zero_lt_one hu
  have hs2 : homLift α f (t * u) t = t ^ α * homLift α f u 1 := by
    simpa [mul_comm] using homLift_smul α f ht hu zero_lt_one
  have hs3 : homLift α f u (t * u) = u ^ α * homLift α f 1 t := by
    simpa [mul_comm] using homLift_smul α f hu zero_lt_one ht
  have hs4 : homLift α f (t * u) u = u ^ α * homLift α f t 1 := by
    simpa [mul_comm] using homLift_smul α f hu ht zero_lt_one
  set A := symLift α f t (t * u) - symLift α f (t * u) t
  set B := symLift α f 1 t - symLift α f t 1
  set C := symLift α f u (t * u) - symLift α f (t * u) u
  set D := symLift α f 1 u - symLift α f u 1
  have hident :
      homSkew α f u * (t ^ α - 1) - homSkew α f t * (u ^ α - 1) = -A - B + C + D := by
    dsimp [A, B, C, D, symLift]
    rw [hs1, hs2, hs3, hs4, homSkew_one]
    dsimp [homSkew]
    ring
  rw [hident]
  have ht1 := abs_add_le (-A - B + C) D
  have ht2 := abs_add_le (-A - B) C
  have ht3 := abs_sub (-A) B
  rw [abs_neg] at ht3
  linarith

end HomogeneousLiftMachinery

section HyperstabilityNegativeParameter

private lemma nhdsWithin_Ioi_zero_neBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]; simp

private lemma tendsto_rpow_neg_mul_const_nhdsWithin_zero {α : ℝ} (hα : α < 0) (c : ℝ) :
    Tendsto (fun t : ℝ ↦ c * t ^ (-α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hneg : 0 < -α := neg_pos.mpr hα
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (-α)) (nhds 0) (nhds ((0 : ℝ) ^ (-α))) :=
    tendsto_id.rpow_const (Or.inr hneg.le)
  rw [Real.zero_rpow hneg.ne'] at h0
  simpa only [mul_zero] using ((tendsto_const_nhds (x := c)).mul h0).mono_left nhdsWithin_le_nhds

private lemma exists_homSkew_eq_of_neg {α ε : ℝ} (hα : α < 0) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : IsApproxParametricInfoOnOpenTriangle α ε f) :
    ∃ c : ℝ, ∀ ⦃u : ℝ⦄, 0 < u → homSkew α f u = c * (u ^ α - 1) := by
  have h2_ne : (2 : ℝ) ^ α - 1 ≠ 0 := by
    have hlt : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα
    linarith
  refine ⟨homSkew α f 2 / ((2 : ℝ) ^ α - 1), fun u hu ↦ ?_⟩
  have hlim : ∀ {v : ℝ}, 0 < v →
      Tendsto (fun t : ℝ ↦ t ^ (-α) * (homSkew α f (t * v) - homSkew α f t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (homSkew α f v)) := by
    intro v hv
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_mul_const_nhdsWithin_zero hα (3 * ε))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.norm_eq_abs]
    have hswap := abs_symLift_sub_swap_le hf (mul_pos ht hv) (mul_pos ht zero_lt_one)
    dsimp [symLift] at hswap
    rw [homLift_smul α f ht hv zero_lt_one, homLift_smul α f ht zero_lt_one hv, mul_one] at hswap
    have ht_neg_pos : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht (-α)
    have hmul := mul_le_mul_of_nonneg_left hswap ht_neg_pos.le
    have habs :
        t ^ (-α) * |t ^ α * homLift α f v 1 + homSkew α f t -
            (t ^ α * homLift α f 1 v + homSkew α f (t * v))| =
          |t ^ (-α) * (t ^ α * homLift α f v 1 + homSkew α f t -
            (t ^ α * homLift α f 1 v + homSkew α f (t * v)))| := by
      rw [abs_mul, abs_of_pos ht_neg_pos]
    have hcancel : t ^ (-α) * t ^ α = 1 := by
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    have hinside :
        t ^ (-α) * (t ^ α * homLift α f v 1 + homSkew α f t -
            (t ^ α * homLift α f 1 v + homSkew α f (t * v))) =
          -(t ^ (-α) * (homSkew α f (t * v) - homSkew α f t) - homSkew α f v) := by
      dsimp [homSkew]
      linear_combination (homLift α f v 1 - homLift α f 1 v) * hcancel
    rw [habs, hinside, abs_neg] at hmul
    have hpow_le : (t * v + t + 1) ^ α ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [ht, hv]) hα.le
    have hcoef_nn : 0 ≤ 3 * ε * t ^ (-α) := mul_nonneg (by linarith) ht_neg_pos.le
    exact hmul.trans (by
      calc t ^ (-α) * (3 * ε * (t * v + t + 1) ^ α)
          = (3 * ε * t ^ (-α)) * (t * v + t + 1) ^ α := by ring
        _ ≤ (3 * ε * t ^ (-α)) * 1 := mul_le_mul_of_nonneg_left hpow_le hcoef_nn
        _ = 3 * ε * t ^ (-α) := mul_one _)
  have hg_mul : ∀ {v w : ℝ}, 0 < v → 0 < w →
      homSkew α f (v * w) = homSkew α f v * w ^ α + homSkew α f w := by
    intro v w hv hw
    have htw :
        Tendsto (fun t : ℝ ↦ t * w) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun t : ℝ ↦ t * w) := by fun_prop
        have h0 : Tendsto (fun t : ℝ ↦ t * w) (nhds 0) (nhds 0) := by
          simpa using hcont.tendsto 0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hw
    have hcomb := ((hlim hv).comp htw).mul_const (w ^ α) |>.add (hlim hw)
    have hev :
        (fun t : ℝ ↦
            ((t * w) ^ (-α) * (homSkew α f (t * w * v) - homSkew α f (t * w))) * w ^ α +
              t ^ (-α) * (homSkew α f (t * w) - homSkew α f t))
          =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun t : ℝ ↦ t ^ (-α) * (homSkew α f (t * (v * w)) - homSkew α f t)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hw_cancel : (t * w) ^ (-α) * w ^ α = t ^ (-α) := by
        rw [Real.mul_rpow ht.le hw.le, mul_assoc, ← Real.rpow_add hw, neg_add_cancel,
          Real.rpow_zero, mul_one]
      rw [show t * w * v = t * (v * w) by ring]
      linear_combination (homSkew α f (t * (v * w)) - homSkew α f (t * w)) * hw_cancel
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_zero_neBot
    exact tendsto_nhds_unique (hlim (mul_pos hv hw)) (hcomb.congr' hev)
  have h1 := hg_mul hu zero_lt_two
  have h2 := hg_mul zero_lt_two hu
  rw [mul_comm u 2] at h1
  field_simp [h2_ne]
  linarith

/-- Hyperstability of the parametric fundamental equation of information for negative parameters
(Theorem 2.3, `main.tex:378-393`, `arXiv:1307.0664v1`, citing `[Gse09]`): if $\alpha < 0$ and
$f : \mathbb{R} \to \mathbb{R}$ satisfies `IsApproxParametricInfoOnOpenTriangle α ε f`, then there
exist $a, b \in \mathbb{R}$ such that $f(x) = a x^\alpha + b(1 - x)^\alpha - b$ for all
$x \in (0, 1)$. -/
theorem exists_eq_of_approx_parametricInfo_neg {α ε : ℝ} (hα : α < 0) {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoOnOpenTriangle α ε f) :
    ∃ a b : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = a * x ^ α + b * (1 - x) ^ α - b := by
  have hε : 0 ≤ ε := nonneg_of_isApproxParametricInfoOnOpenTriangle hf
  obtain ⟨c, hc⟩ := exists_homSkew_eq_of_neg hα hε hf
  let f₀ : ℝ → ℝ := fun x ↦ f x - c * ((1 - x) ^ α - 1)
  have hf₀ : IsApproxParametricInfoOnOpenTriangle α ε f₀ :=
    hf.sub_of_isParametricInfoSolution
      ((isParametricInfoSolution_one_sub_rpow_sub_one α).const_mul c)
  have hδ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f₀ x - f₀ (1 - x)| ≤ 3 * (2 : ℝ) ^ α * ε := by
    intro x hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hG := abs_symLift_sub_swap_le hf hx1 hx.1
    dsimp [symLift] at hG
    rw [homLift_one_sub, homLift_self_one_sub, hc hx.1, hc hx1,
      show 1 - x + x + 1 = (2 : ℝ) by ring] at hG
    have heq : f₀ x - f₀ (1 - x) =
        f x + c * (x ^ α - 1) - (f (1 - x) + c * ((1 - x) ^ α - 1)) := by
      dsimp [f₀]; rw [show 1 - (1 - x) = x by ring]; ring
    rw [heq]; linarith
  have hden_pos : 0 < (2 : ℝ) ^ (1 - α) - 1 := by
    have hgt : 1 < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow one_lt_two (by linarith)
    linarith
  let a : ℝ := f₀ (1 / 2) / ((2 : ℝ) ^ (1 - α) - 1)
  let b : ℝ := a + c
  let K : ℝ := (8 + 6 * (2 : ℝ) ^ α + (2 : ℝ) ^ (-α)) / ((2 : ℝ) ^ (1 - α) - 1)
  have hab : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x - (a * x ^ α + b * (1 - x) ^ α - b)| ≤ K * ε := by
    intro x hx
    have hcross := abs_redDefect_cross_le hf₀ hδ hx (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    have hhalf_pow : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
      rw [one_div, Real.inv_rpow zero_le_two α, Real.rpow_neg zero_le_two α]
    have hq_den : (1 / 2 : ℝ) ^ α + (1 - (1 / 2 : ℝ)) ^ α - 1 = (2 : ℝ) ^ (1 - α) - 1 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hhalf_pow, ← two_mul,
        sub_eq_add_neg (1 : ℝ) α, Real.rpow_add zero_lt_two 1 (-α), Real.rpow_one]
    rw [hq_den] at hcross
    have hxpq_le : (1 - x * (1 / 2 : ℝ)) ^ α ≤ (2 : ℝ) ^ (-α) := by
      rw [← hhalf_pow]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.2]) hα.le
    have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
    have hcoef_nn : 0 ≤ ε + 2 * (3 * (2 : ℝ) ^ α * ε) := by positivity
    have hrhs_le :
        2 * (ε + 3 * (2 : ℝ) ^ α * ε) +
            (1 - x * (1 / 2 : ℝ)) ^ α * (ε + 2 * (3 * (2 : ℝ) ^ α * ε)) ≤
          (8 + 6 * (2 : ℝ) ^ α + (2 : ℝ) ^ (-α)) * ε := by
      have hmul := mul_le_mul_of_nonneg_right hxpq_le hcoef_nn
      have h2cancel : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
        rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
      nlinarith
    have hdiv := div_le_div_of_nonneg_right (hcross.trans hrhs_le) hden_pos.le
    have habs :
        |f₀ x * ((2 : ℝ) ^ (1 - α) - 1) - f₀ (1 / 2) * (x ^ α + (1 - x) ^ α - 1)| /
            ((2 : ℝ) ^ (1 - α) - 1) =
          |(f₀ x * ((2 : ℝ) ^ (1 - α) - 1) - f₀ (1 / 2) * (x ^ α + (1 - x) ^ α - 1)) /
            ((2 : ℝ) ^ (1 - α) - 1)| := by
      rw [abs_div, abs_of_pos hden_pos]
    have hident :
        (f₀ x * ((2 : ℝ) ^ (1 - α) - 1) - f₀ (1 / 2) * (x ^ α + (1 - x) ^ α - 1)) /
            ((2 : ℝ) ^ (1 - α) - 1) =
          f x - (a * x ^ α + b * (1 - x) ^ α - b) := by
      dsimp [f₀, a, b]; field_simp [hden_pos.ne']; ring
    rw [habs, hident] at hdiv
    simpa only [K, div_mul_eq_mul_div] using hdiv
  have hK_nn : 0 ≤ K := by
    have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
    have h2 : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos zero_lt_two (-α)
    exact div_nonneg (by linarith) hden_pos.le
  let r : ℝ → ℝ := f - parametricInfoModel α a b
  have hr_approx : IsApproxParametricInfoOnOpenTriangle α ε r :=
    hf.sub_of_isParametricInfoSolution (isParametricInfoSolution_parametricInfoModel α a b)
  have hr_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |r u| ≤ K * ε := fun u hu ↦ by
    simpa [r, parametricInfoModel_apply] using hab u hu
  refine ⟨a, b, fun t ht ↦ ?_⟩
  suffices hzero : r t = 0 by
    simp only [r, Pi.sub_apply, parametricInfoModel_apply, sub_eq_zero] at hzero
    exact hzero
  by_contra hne
  have hpos : 0 < |r t| := abs_pos.mpr hne
  let B : ℝ := ε + (2 + (2 : ℝ) ^ (-α)) * (K * ε)
  have h2_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos zero_lt_two (-α)
  let M : ℝ := max ((2 : ℝ) ^ (-α) + 1) ((B + 1) / |r t|)
  have hM_gt2 : (2 : ℝ) ^ (-α) < M := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hM_pos : 0 < M := lt_trans h2_pos hM_gt2
  let δ : ℝ := M ^ α⁻¹
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hM_pos α⁻¹
  have hδ_lt_half : δ < 1 / 2 := by
    have h1 : M ^ α⁻¹ < ((2 : ℝ) ^ (-α)) ^ α⁻¹ :=
      Real.rpow_lt_rpow_of_neg h2_pos hM_gt2 (inv_lt_zero.mpr hα)
    rw [← Real.rpow_mul zero_le_two, neg_mul, mul_inv_cancel₀ hα.ne, Real.rpow_neg_one] at h1
    norm_num at h1; exact h1
  have htri : (1 - δ, t * δ) ∈ openTriangle :=
    mem_openTriangle_iff.mpr ⟨by linarith, mul_pos ht.1 hδ_pos, by nlinarith [ht.1, ht.2, hδ_pos]⟩
  have hineq := hr_approx htri
  rw [show 1 - (1 - δ) = δ by ring, mul_div_cancel_right₀ t hδ_pos.ne'] at hineq
  have hu2 : t * δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos ht.1 hδ_pos, by nlinarith [ht.2, hδ_lt_half]⟩
  have hb1 := hr_bdd (1 - δ) ⟨by linarith, by linarith⟩
  have hb2 := hr_bdd _ hu2
  have hb3 := hr_bdd _ (div_one_sub_snd_mem_Ioo_of_mem_openTriangle htri)
  have h1y_pow : (1 - t * δ) ^ α ≤ (2 : ℝ) ^ (-α) := by
    rw [← show (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) by
      rw [one_div, Real.inv_rpow zero_le_two α, Real.rpow_neg zero_le_two α]]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith [ht.2, hδ_lt_half]) hα.le
  have h1y_nn : 0 ≤ (1 - t * δ) ^ α := Real.rpow_nonneg (by linarith [hu2.2]) α
  have hb3_mul : |(1 - t * δ) ^ α * r ((1 - δ) / (1 - t * δ))| ≤ (2 : ℝ) ^ (-α) * (K * ε) := by
    rw [abs_mul, abs_of_nonneg h1y_nn]
    exact mul_le_mul h1y_pow hb3 (abs_nonneg _) h2_pos.le
  have hδ_pow_eq : δ ^ α = M := by
    dsimp [δ]; rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hα.ne, Real.rpow_one]
  have hM_mul_le : M * |r t| ≤ B := by
    have hterm : |δ ^ α * r t| = M * |r t| := by rw [abs_mul, hδ_pow_eq, abs_of_pos hM_pos]
    set X := r (1 - δ); set Y := δ ^ α * r t
    set Z := r (t * δ); set W := (1 - t * δ) ^ α * r ((1 - δ) / (1 - t * δ))
    have ht1 := abs_add_le ((X + Y - Z - W) - X + Z) W
    have ht2 := abs_add_le ((X + Y - Z - W) - X) Z
    have ht3 := abs_sub (X + Y - Z - W) X
    rw [← show Y = (X + Y - Z - W) - X + Z + W by ring] at ht1
    dsimp [B]; linarith
  have hcontra : B + 1 ≤ M * |r t| := (div_le_iff₀ hpos).mp (le_max_right _ _)
  linarith

/-- Equivalence form of negative-parameter hyperstability on $D^\circ$ (Theorem 2.3,
`main.tex:378-393`, `arXiv:1307.0664v1`, citing `[Gse09]`): for $\alpha < 0$ and
$\varepsilon \ge 0$, $f$ satisfies the $\varepsilon$-approximate parametric fundamental equation on
$D^\circ$ if and only if $f(x) = a x^\alpha + b(1 - x)^\alpha - b$ on $(0, 1)$ for some
$a, b \in \mathbb{R}$. -/
theorem approx_parametricInfo_iff_exists_eq_of_neg {α ε : ℝ} (hα : α < 0) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} :
    (∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
      |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε) ↔
      ∃ a b : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = a * x ^ α + b * (1 - x) ^ α - b := by
  constructor
  · exact exists_eq_of_approx_parametricInfo_neg hα
  · rintro ⟨a, b, hab⟩
    exact (isParametricInfoSolution_of_eq_parametricInfoModel
      hab).isApproxParametricInfoOnOpenTriangle hε

end HyperstabilityNegativeParameter

section ZeroParameterLogarithmicStability

private lemma exists_add_approx_hyers_real {ε : ℝ} (hε : 0 ≤ ε) {φ : ℝ → ℝ}
    (hadd : ∀ s t : ℝ, |φ (s + t) - (φ s + φ t)| ≤ ε) :
    ∃ T : ℝ → ℝ, (∀ s t : ℝ, T (s + t) = T s + T t) ∧ ∀ s : ℝ, |φ s - T s| ≤ ε := by
  let seq : ℝ → ℕ → ℝ := fun s n ↦ φ ((2 : ℝ) ^ n * s) / (2 : ℝ) ^ n
  have hstep : ∀ (s : ℝ) (n : ℕ), |seq s (n + 1) - seq s n| ≤ (ε / 2) * (1 / 2 : ℝ) ^ n := by
    intro s n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    have h2succ : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos zero_lt_two (n + 1)
    have hdiff : seq s (n + 1) - seq s n =
        (φ ((2 : ℝ) ^ n * s + (2 : ℝ) ^ n * s) -
          (φ ((2 : ℝ) ^ n * s) + φ ((2 : ℝ) ^ n * s))) / (2 : ℝ) ^ (n + 1) := by
      dsimp only [seq]
      rw [show (2 : ℝ) ^ (n + 1) * s = (2 : ℝ) ^ n * s + (2 : ℝ) ^ n * s by
        rw [pow_succ]; ring]
      rw [pow_succ]
      field_simp [h2pos.ne']
      ring
    rw [hdiff, abs_div, abs_of_pos h2succ]
    have hle : |φ ((2 : ℝ) ^ n * s + (2 : ℝ) ^ n * s) -
        (φ ((2 : ℝ) ^ n * s) + φ ((2 : ℝ) ^ n * s))| / (2 : ℝ) ^ (n + 1) ≤
        ε / (2 : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_right (hadd _ _) h2succ.le
    refine hle.trans_eq ?_
    rw [one_div, inv_pow, pow_succ]
    ring
  have hcauchy : ∀ s : ℝ, CauchySeq (seq s) := fun s ↦
    cauchySeq_of_le_geometric (1 / 2) (ε / 2) (by norm_num) fun n ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact hstep s n
  let T : ℝ → ℝ := fun s ↦ (cauchySeq_tendsto_of_complete (hcauchy s)).choose
  have hT : ∀ s : ℝ, Tendsto (seq s) atTop (nhds (T s)) := fun s ↦
    (cauchySeq_tendsto_of_complete (hcauchy s)).choose_spec
  have hT_add : ∀ s t : ℝ, T (s + t) = T s + T t := by
    intro s t
    have hlim_sub : Tendsto (fun n ↦ seq (s + t) n - (seq s n + seq t n)) atTop
        (nhds (T (s + t) - (T s + T t))) :=
      (hT (s + t)).sub ((hT s).add (hT t))
    have hlim_zero : Tendsto (fun n ↦ seq (s + t) n - (seq s n + seq t n)) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ ε * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := ε)).mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      refine squeeze_zero_norm (fun n ↦ ?_) hpow
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
      have hdiff : seq (s + t) n - (seq s n + seq t n) =
          (φ ((2 : ℝ) ^ n * s + (2 : ℝ) ^ n * t) -
            (φ ((2 : ℝ) ^ n * s) + φ ((2 : ℝ) ^ n * t))) / (2 : ℝ) ^ n := by
        dsimp only [seq]
        rw [mul_add]
        field_simp [h2pos.ne']
      rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos h2pos]
      have hle := div_le_div_of_nonneg_right (hadd ((2 : ℝ) ^ n * s) ((2 : ℝ) ^ n * t)) h2pos.le
      refine hle.trans_eq ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim_sub hlim_zero)
  have hT_err : ∀ s : ℝ, |φ s - T s| ≤ ε := by
    intro s
    have hbound : ∀ n : ℕ, |seq s n - φ s| ≤ ε * (1 - (1 / 2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        have htri : |seq s (n + 1) - φ s| ≤ |seq s (n + 1) - seq s n| + |seq s n - φ s| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (seq s (n + 1) - seq s n) (seq s n - φ s)
        have hs := hstep s n
        have hrhs : (ε / 2) * (1 / 2 : ℝ) ^ n + ε * (1 - (1 / 2 : ℝ) ^ n) =
            ε * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
          rw [pow_succ]; ring
        linarith
    have hlim : Tendsto (fun n ↦ |φ s - seq s n|) atTop (nhds |φ s - T s|) :=
      ((tendsto_const_nhds (x := φ s)).sub (hT s)).abs
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    rw [abs_sub_comm]
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    nlinarith [hbound n]
  exact ⟨T, hT_add, hT_err⟩

private lemma exists_isLogarithmicOnSet_Ioi_abs_sub_le {ε : ℝ} (hε : 0 ≤ ε) {g : ℝ → ℝ}
    (hg : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → |g (u * v) - g u - g v| ≤ ε) :
    ∃ l : ℝ → ℝ, IsLogarithmicOnSet (Set.Ioi 0) l ∧ ∀ ⦃u : ℝ⦄, 0 < u → |g u - l u| ≤ ε := by
  let φ : ℝ → ℝ := fun s ↦ g (Real.exp s)
  have hadd : ∀ s t : ℝ, |φ (s + t) - (φ s + φ t)| ≤ ε := by
    intro s t
    dsimp only [φ]
    rw [Real.exp_add, sub_add_eq_sub_sub]
    exact hg (Real.exp_pos s) (Real.exp_pos t)
  obtain ⟨T, hT_add, herr⟩ := exists_add_approx_hyers_real hε hadd
  refine ⟨fun u ↦ T (Real.log u), isLogarithmicOnSet_Ioi_iff.mpr fun u v hu hv ↦ ?_,
    fun u hu ↦ ?_⟩
  · rw [Real.log_mul hu.ne' hv.ne', hT_add]
  · have h := herr (Real.log u)
    dsimp only [φ] at h
    rwa [Real.exp_log hu] at h

/-- Zero-parameter Hyers–Ulam stability of the parametric fundamental equation of information on
$D^\circ$ (Theorem 2.4 and Eq. (2.16), `main.tex:395-410`, `arXiv:1307.0664v1`, citing `[GM08]`):
for every $\varepsilon \ge 0$ and $f : \mathbb{R} \to \mathbb{R}$ satisfying
$$|f(x) + f(y / (1 - x)) - f(y) - f(x / (1 - y))| \le \varepsilon$$
for all $(x, y) \in D^\circ$, there exist a function $l : \mathbb{R} \to \mathbb{R}$ logarithmic on
$(0, 1)$ (`IsLogarithmicOnSet (Set.Ioo 0 1) l`) and a constant $c \in \mathbb{R}$ such that
$|f(x) - (l(1 - x) + c)| \le 63\varepsilon$ for all $x \in (0, 1)$. -/
theorem exists_isLogarithmicOnSet_Ioo_abs_sub_le_of_zero {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
      |f x + f (y / (1 - x)) - f y - f (x / (1 - y))| ≤ ε) :
    ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnSet (Set.Ioo 0 1) l ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x - (l (1 - x) + c)| ≤ 63 * ε := by
  have hf0 : IsApproxParametricInfoOnOpenTriangle 0 ε f := by
    intro x y hxy
    simpa using hf hxy
  have hg_mul : ∀ ⦃t v : ℝ⦄, 0 < t → 0 < v →
      |homSkew 0 f (t * v) - homSkew 0 f t - homSkew 0 f v| ≤ 6 * ε := by
    intro t v ht hv
    have hscale : ∀ {a b : ℝ}, 0 < a → 0 < b →
        symLift 0 f (t * a) (t * b) - symLift 0 f a b = homSkew 0 f (t * b) - homSkew 0 f b := by
      intro a b ha hb
      dsimp [symLift]
      rw [homLift_smul 0 f ht ha hb, Real.rpow_zero, one_mul]
      ring
    have h1 := abs_symLift_sub_swap_le hf0 ht (mul_pos ht hv)
    have h2 := abs_symLift_sub_swap_le hf0 hv zero_lt_one
    rw [Real.rpow_zero, mul_one] at h1 h2
    have hident :
        homSkew 0 f (t * v) - homSkew 0 f t - homSkew 0 f v =
          (symLift 0 f t (t * v) - symLift 0 f (t * v) t) +
            (symLift 0 f v 1 - symLift 0 f 1 v) := by
      have hs1 := hscale zero_lt_one hv
      have hs2 := hscale hv zero_lt_one
      rw [mul_one] at hs1
      rw [mul_one, homSkew_one] at hs2
      linear_combination -hs1 + hs2
    rw [hident]
    have htri := abs_add_le
      (symLift 0 f t (t * v) - symLift 0 f (t * v) t)
      (symLift 0 f v 1 - symLift 0 f 1 v)
    linarith
  obtain ⟨l, hl_ioi, hskew⟩ := exists_isLogarithmicOnSet_Ioi_abs_sub_le (by linarith) hg_mul
  have hl_ioo : IsLogarithmicOnSet (Set.Ioo 0 1) l := hl_ioi.mono Set.Ioo_subset_Ioi_self
  let f₀ : ℝ → ℝ := f - fun x ↦ l (1 - x)
  have hl_sol : IsParametricInfoSolution 0 (fun x ↦ l (1 - x)) := by
    simpa only [add_zero] using
      isParametricInfoSolution_zero_of_mul_add (isLogarithmicOnSet_Ioo_iff.mp hl_ioo) 0
  have hf₀ : IsApproxParametricInfoOnOpenTriangle 0 ε f₀ :=
    hf0.sub_of_isParametricInfoSolution hl_sol
  have hδ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f₀ x - f₀ (1 - x)| ≤ 15 * ε := by
    intro x hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hG := abs_symLift_sub_swap_le hf0 hx1 hx.1
    dsimp [symLift] at hG
    rw [homLift_one_sub, homLift_self_one_sub, Real.rpow_zero, mul_one] at hG
    have hs1 : |homSkew 0 f (1 - x) - l (1 - x)| ≤ 6 * ε := hskew hx1
    have hs2 : |l x - homSkew 0 f x| ≤ 6 * ε := by rw [abs_sub_comm]; exact hskew hx.1
    set A := f x + homSkew 0 f x - (f (1 - x) + homSkew 0 f (1 - x))
    set B := homSkew 0 f (1 - x) - l (1 - x)
    set C := l x - homSkew 0 f x
    rw [show f₀ x - f₀ (1 - x) = A + B + C by
      simp only [f₀, Pi.sub_apply, A, B, C]; rw [show 1 - (1 - x) = x by ring]; ring]
    have htri1 := abs_add_le (A + B) C
    have htri2 := abs_add_le A B
    linarith
  refine ⟨l, f₀ (1 / 2), hl_ioo, fun x hx ↦ ?_⟩
  have hcross := abs_redDefect_cross_le hf₀ hδ hx (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  simp only [Real.rpow_zero] at hcross
  rw [show f₀ x * (1 + 1 - 1) - f₀ (1 / 2) * (1 + 1 - 1) = f x - (l (1 - x) + f₀ (1 / 2)) by
    simp only [f₀, Pi.sub_apply]; ring] at hcross
  linarith

/-- Canonical Radó–Baker extension of a function $l : \mathbb{R} \to \mathbb{R}$ from $(0, 1)$ to
$(0, +\infty)$ via $u \mapsto l(u / (u + 2)) - l(1 / (u + 2))$ for $u > 0$ (and $0$ for
$u \le 0$). -/
@[expose] def extendLogFromUnitInterval (l : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then l (u / (u + 2)) - l (1 / (u + 2)) else 0

/-- Definitional unfolding of `extendLogFromUnitInterval`. -/
lemma extendLogFromUnitInterval_def (l : ℝ → ℝ) (u : ℝ) :
    extendLogFromUnitInterval l u = if 0 < u then l (u / (u + 2)) - l (1 / (u + 2)) else 0 :=
  rfl

/-- Evaluation of `extendLogFromUnitInterval` on $(0, +\infty)$. -/
@[simp, grind =]
lemma extendLogFromUnitInterval_of_pos (l : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    extendLogFromUnitInterval l u = l (u / (u + 2)) - l (1 / (u + 2)) := by
  simp [extendLogFromUnitInterval_def, hu]

/-- Evaluation of `extendLogFromUnitInterval` on $(-\infty, 0]$. -/
@[simp, grind =]
lemma extendLogFromUnitInterval_of_nonpos (l : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    extendLogFromUnitInterval l u = 0 := by
  simp [extendLogFromUnitInterval_def, not_lt.mpr hu]

private lemma div_add_two_mem_Ioo {u : ℝ} (hu : 0 < u) :
    u / (u + 2) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hu (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma one_div_add_two_mem_Ioo {u : ℝ} (hu : 0 < u) :
    1 / (u + 2) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma sub_eq_extendLogFromUnitInterval {l : ℝ → ℝ}
    (hl : IsLogarithmicOnSet (Set.Ioo 0 1) l)
    {a b u : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hu : 0 < u)
    (hab : a = u * b) :
    l a - l b = extendLogFromUnitInterval l u := by
  have hl' := isLogarithmicOnSet_Ioo_iff.mp hl
  have hmul_eq : a * (1 / (u + 2)) = u / (u + 2) * b := by rw [hab]; ring
  have h1 := hl' ha (one_div_add_two_mem_Ioo hu)
  have h2 := hl' (div_add_two_mem_Ioo hu) hb
  rw [hmul_eq, h2] at h1
  rw [extendLogFromUnitInterval_of_pos l hu]
  linarith

/-- For every logarithmic function $l$ on $(0, 1)$, `extendLogFromUnitInterval l` agrees with $l$
on $(0, 1)$. -/
theorem extendLogFromUnitInterval_eq_of_mem_Ioo {l : ℝ → ℝ}
    (hl : IsLogarithmicOnSet (Set.Ioo 0 1) l) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    extendLogFromUnitInterval l x = l x := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hxhalf : x * (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hx.1 hhalf.1, by nlinarith [hx.1, hx.2]⟩
  have hsub := sub_eq_extendLogFromUnitInterval hl hxhalf hhalf hx.1 rfl
  have hmul := isLogarithmicOnSet_Ioo_iff.mp hl hx hhalf
  linarith

/-- For every logarithmic function $l$ on $(0, 1)$, `extendLogFromUnitInterval l` is logarithmic on
$(0, +\infty)$ (`IsLogarithmicOnSet (Set.Ioi 0)`). -/
theorem isLogarithmicOnSet_Ioi_extendLogFromUnitInterval {l : ℝ → ℝ}
    (hl : IsLogarithmicOnSet (Set.Ioo 0 1) l) :
    IsLogarithmicOnSet (Set.Ioi 0) (extendLogFromUnitInterval l) := by
  rw [isLogarithmicOnSet_Ioi_iff]
  intro u v hu hv
  have huv : 0 < u * v := mul_pos hu hv
  let D : ℝ := u * v + v + 2
  have hD : 0 < D := by dsimp [D]; linarith
  let c : ℝ := 1 / D
  let b : ℝ := v * c
  let a : ℝ := u * b
  have hc : c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one hD, (div_lt_one hD).mpr (by dsimp [D]; linarith)⟩
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [show b = v / D by dsimp [b, c]; ring]
    exact ⟨div_pos hv hD, (div_lt_one hD).mpr (by dsimp [D]; linarith)⟩
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [show a = u * v / D by dsimp [a, b, c]; ring]
    exact ⟨div_pos huv hD, (div_lt_one hD).mpr (by dsimp [D]; linarith)⟩
  have hu_eq := sub_eq_extendLogFromUnitInterval hl ha hb hu rfl
  have hv_eq := sub_eq_extendLogFromUnitInterval hl hb hc hv rfl
  have huv_eq := sub_eq_extendLogFromUnitInterval hl ha hc huv (by dsimp [a, b]; ring)
  linarith

/-- If $l$ is logarithmic on $(0, 1)$ and $|l(x) - l(1 - x)| \le B$ for all $x \in (0, 1)$, then
$l(x) = 0$ for all $x \in (0, 1)$. -/
theorem eq_zero_of_isLogarithmicOnSet_Ioo_of_abs_sub_one_sub_le {l : ℝ → ℝ}
    (hl : IsLogarithmicOnSet (Set.Ioo 0 1) l) {B : ℝ}
    (hB : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |l x - l (1 - x)| ≤ B) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    l x = 0 := by
  let L : ℝ → ℝ := extendLogFromUnitInterval l
  have hL : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → L (u * v) = L u + L v :=
    isLogarithmicOnSet_Ioi_iff.mp (isLogarithmicOnSet_Ioi_extendLogFromUnitInterval hl)
  have hL_one : L 1 = 0 := by
    have h := hL zero_lt_one zero_lt_one
    rw [mul_one] at h; linarith
  have hL_div : ∀ {u v : ℝ}, 0 < u → 0 < v → L (u / v) = L u - L v := by
    intro u v hu hv
    have h := hL (div_pos hu hv) hv
    rw [div_mul_cancel₀ u hv.ne'] at h
    linarith
  have hL_pow : ∀ {u : ℝ}, 0 < u → ∀ n : ℕ, L (u ^ n) = n * L u := by
    intro u hu n
    induction n with
    | zero => simp [hL_one]
    | succ n ih =>
      rw [pow_succ, hL (pow_pos hu n) hu, ih, Nat.cast_add, Nat.cast_one]; ring
  have hLB : ∀ ⦃p : ℝ⦄, 0 < p → |L p| ≤ B := by
    intro p hp
    let y : ℝ := p / (p + 1)
    have hp1 : 0 < p + 1 := by linarith
    have hy : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hp hp1, (div_lt_one hp1).mpr (by linarith)⟩
    have h1y : 1 - y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hdiv : y / (1 - y) = p := by dsimp [y]; field_simp [hp1.ne']; ring
    have hLp : L p = l y - l (1 - y) := by
      calc L p = L (y / (1 - y)) := by rw [hdiv]
        _ = L y - L (1 - y) := hL_div hy.1 h1y.1
        _ = l y - l (1 - y) := by
          dsimp [L]
          rw [extendLogFromUnitInterval_eq_of_mem_Ioo hl hy,
            extendLogFromUnitInterval_eq_of_mem_Ioo hl h1y]
    rw [hLp]
    exact hB y hy
  rw [← extendLogFromUnitInterval_eq_of_mem_Ioo hl hx]
  by_contra hne
  have habs_pos : 0 < |L x| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (B / |L x|)
  have hlt : B < (n : ℝ) * |L x| := (div_lt_iff₀ habs_pos).mp hn
  have hle : |(n : ℝ) * L x| ≤ B := by
    rw [← hL_pow hx.1 n]
    exact hLB (pow_pos hx.1 n)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith

end ZeroParameterLogarithmicStability

section SuperstabilityPositiveParameter

/-- The explicit positive-parameter stability factor $K(\alpha)$ on $D^\circ$:
$$K(\alpha) = |2^{1 - \alpha} - 1|^{-1}
  \left(3 + 12 \cdot 2^\alpha + \frac{32 \cdot 3^{\alpha + 1}}{|2^{-\alpha} - 1|}\right).$$ -/
@[expose] def posParamStabilityFactor (α : ℝ) : ℝ :=
  |(2 : ℝ) ^ (1 - α) - 1|⁻¹ *
    (3 + 12 * (2 : ℝ) ^ α + 32 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1|)

/-- Definitional unfolding of `posParamStabilityFactor`. -/
lemma posParamStabilityFactor_def (α : ℝ) :
    posParamStabilityFactor α =
      |(2 : ℝ) ^ (1 - α) - 1|⁻¹ *
        (3 + 12 * (2 : ℝ) ^ α + 32 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1|) :=
  rfl

/-- Strict positivity of `posParamStabilityFactor α` whenever $0 < \alpha$ and $\alpha \neq 1$. -/
theorem posParamStabilityFactor_pos {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    0 < posParamStabilityFactor α := by
  rw [posParamStabilityFactor_def]
  have hden1 : (2 : ℝ) ^ (1 - α) - 1 ≠ 0 := by
    intro heq
    have hpow : (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; linarith
    have hinj := Real.rpow_right_inj zero_lt_two one_lt_two.ne' |>.mp hpow
    exact hα1 (by linarith)
  have hden2 : (2 : ℝ) ^ (-α) - 1 ≠ 0 := by
    have hlt : (2 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
    linarith
  have h1 : 0 < |(2 : ℝ) ^ (1 - α) - 1|⁻¹ := inv_pos.mpr (abs_pos.mpr hden1)
  have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
  have h3 : 0 < (3 : ℝ) ^ (α + 1) := Real.rpow_pos_of_pos (by norm_num) (α + 1)
  have h4 : 0 < |(2 : ℝ) ^ (-α) - 1| := abs_pos.mpr hden2
  have hdiv : 0 < 32 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1| := div_pos (by positivity) h4
  exact mul_pos h1 (by linarith)

/-- Superstability of the parametric fundamental equation of information on $D^\circ$ for positive
parameters $0 < \alpha \neq 1$ (Theorem 2.5, `main.tex:413-433`, `arXiv:1307.0664v1`, citing
`[Gse09a]`): if $\varepsilon \ge 0$ and $f : \mathbb{R} \to \mathbb{R}$ satisfies
$$|f(x) + (1 - x)^\alpha f(y / (1 - x)) - f(y) - (1 - y)^\alpha f(x / (1 - y))| \le \varepsilon$$
for all $(x, y) \in D^\circ$, then there exist $a, b \in \mathbb{R}$ such that
$$|f(x) - (a x^\alpha + b(1 - x)^\alpha - b)| \le K(\alpha) \varepsilon$$
for all $x \in (0, 1)$, where $K(\alpha) = \mathrm{posParamStabilityFactor}(\alpha)$. -/
theorem exists_abs_sub_le_posParamStabilityFactor {α ε : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
      |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε) :
    ∃ a b : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |f x - (a * x ^ α + b * (1 - x) ^ α - b)| ≤ posParamStabilityFactor α * ε := by
  have hf_approx : IsApproxParametricInfoOnOpenTriangle α ε f := hf
  have h2neg_ne : (2 : ℝ) ^ (-α) - 1 ≠ 0 := by
    have hlt : (2 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
    linarith
  have h2neg_abs_pos : 0 < |(2 : ℝ) ^ (-α) - 1| := abs_pos.mpr h2neg_ne
  let c : ℝ := homSkew α f (1 / 2) / ((2 : ℝ) ^ (-α) - 1)
  have hskew_bound : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      |homSkew α f u - c * (u ^ α - 1)| ≤
        4 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1| * ε := by
    intro u hu
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hcross := abs_homSkew_cross_rpow_le hf_approx hhalf_pos hu.1
    have hhalf_pow : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
      rw [one_div, Real.inv_rpow zero_le_two α, Real.rpow_neg zero_le_two α]
    rw [hhalf_pow] at hcross
    have hp1 : (1 / 2 + 1 / 2 * u + 1 : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
      Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2]) hα.le
    have hp2 : (1 + 1 / 2 + 1 : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) hα.le
    have hp3 : (u + 1 / 2 * u + 1 : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
      Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2]) hα.le
    have hp4 : (1 + u + 1 : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
      Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2]) hα.le
    have h3_sum :
        3 * ε * ((1 / 2 + 1 / 2 * u + 1) ^ α + (1 + 1 / 2 + 1) ^ α +
            (u + 1 / 2 * u + 1) ^ α + (1 + u + 1) ^ α) ≤
          4 * (3 : ℝ) ^ (α + 1) * ε := by
      have h3pow : (3 : ℝ) ^ (α + 1) = (3 : ℝ) ^ α * 3 := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3) α 1, Real.rpow_one]
      have hsum : (1 / 2 + 1 / 2 * u + 1) ^ α + (1 + 1 / 2 + 1) ^ α +
          (u + 1 / 2 * u + 1) ^ α + (1 + u + 1) ^ α ≤ 4 * (3 : ℝ) ^ α := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ 3 * ε)
      rw [h3pow]; linarith
    have hdiv := div_le_div_of_nonneg_right (hcross.trans h3_sum) h2neg_abs_pos.le
    have habs :
        |homSkew α f u * ((2 : ℝ) ^ (-α) - 1) - homSkew α f (1 / 2) * (u ^ α - 1)| /
            |(2 : ℝ) ^ (-α) - 1| =
          |homSkew α f u - c * (u ^ α - 1)| := by
      rw [← abs_div]
      congr 1
      dsimp [c]
      field_simp [h2neg_ne]
    rw [habs] at hdiv
    simpa only [div_mul_eq_mul_div] using hdiv
  let f₀ : ℝ → ℝ := fun x ↦ f x - c * ((1 - x) ^ α - 1)
  have hf₀ : IsApproxParametricInfoOnOpenTriangle α ε f₀ :=
    hf_approx.sub_of_isParametricInfoSolution
      ((isParametricInfoSolution_one_sub_rpow_sub_one α).const_mul c)
  let δ : ℝ := (3 * (2 : ℝ) ^ α + 8 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1|) * ε
  have hδ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f₀ x - f₀ (1 - x)| ≤ δ := by
    intro x hx
    have hx1 : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hG := abs_symLift_sub_swap_le hf_approx hx1.1 hx.1
    dsimp [symLift] at hG
    rw [homLift_one_sub, homLift_self_one_sub, show 1 - x + x + 1 = (2 : ℝ) by ring] at hG
    have hs1 := hskew_bound x hx
    have hs2 := hskew_bound (1 - x) hx1
    set A := f x + homSkew α f x - (f (1 - x) + homSkew α f (1 - x))
    set B := c * (x ^ α - 1) - homSkew α f x
    set C := homSkew α f (1 - x) - c * ((1 - x) ^ α - 1)
    have hB : |B| ≤ 4 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1| * ε := by
      dsimp [B]; rw [abs_sub_comm]; exact hs1
    rw [show f₀ x - f₀ (1 - x) = A + B + C by
      dsimp [f₀, A, B, C]; rw [show 1 - (1 - x) = x by ring]; ring]
    have ht1 := abs_add_le (A + B) C
    have ht2 := abs_add_le A B
    have hsum :
        3 * ε * (2 : ℝ) ^ α + 4 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1| * ε +
            4 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1| * ε = δ := by
      dsimp [δ]; ring
    linarith
  have hden_ne : (2 : ℝ) ^ (1 - α) - 1 ≠ 0 := by
    intro heq
    have hpow : (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; linarith
    have hinj := Real.rpow_right_inj zero_lt_two one_lt_two.ne' |>.mp hpow
    exact hα1 (by linarith)
  have hden_abs_pos : 0 < |(2 : ℝ) ^ (1 - α) - 1| := abs_pos.mpr hden_ne
  let a : ℝ := f₀ (1 / 2) / ((2 : ℝ) ^ (1 - α) - 1)
  let b : ℝ := a + c
  refine ⟨a, b, fun x hx ↦ ?_⟩
  have hcross := abs_redDefect_cross_le hf₀ hδ hx (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  have hhalf_pow : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
    rw [one_div, Real.inv_rpow zero_le_two α, Real.rpow_neg zero_le_two α]
  have hq_den : (1 / 2 : ℝ) ^ α + (1 - (1 / 2 : ℝ)) ^ α - 1 = (2 : ℝ) ^ (1 - α) - 1 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hhalf_pow, ← two_mul,
      sub_eq_add_neg (1 : ℝ) α, Real.rpow_add zero_lt_two 1 (-α), Real.rpow_one]
  rw [hq_den] at hcross
  have hxpq_le : (1 - x * (1 / 2 : ℝ)) ^ α ≤ 1 :=
    Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) hα.le
  have hδ_nn : 0 ≤ δ := by
    dsimp [δ]
    have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
    have h2 : 0 < (3 : ℝ) ^ (α + 1) := Real.rpow_pos_of_pos (by norm_num) (α + 1)
    exact mul_nonneg (add_nonneg (by positivity) (div_nonneg (by positivity) h2neg_abs_pos.le)) hε
  have hrhs_le :
      2 * (ε + δ) + (1 - x * (1 / 2 : ℝ)) ^ α * (ε + 2 * δ) ≤
        (3 + 12 * (2 : ℝ) ^ α + 32 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1|) * ε := by
    have hmul := mul_le_mul_of_nonneg_right hxpq_le (by linarith : 0 ≤ ε + 2 * δ)
    have hcomb :
        2 * (ε + δ) + 1 * (ε + 2 * δ) =
          (3 + 12 * (2 : ℝ) ^ α + 32 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1|) * ε := by
      dsimp [δ]; ring
    linarith
  have hdiv := div_le_div_of_nonneg_right (hcross.trans hrhs_le) hden_abs_pos.le
  have habs :
      |f₀ x * ((2 : ℝ) ^ (1 - α) - 1) - f₀ (1 / 2) * (x ^ α + (1 - x) ^ α - 1)| /
          |(2 : ℝ) ^ (1 - α) - 1| =
        |f x - (a * x ^ α + b * (1 - x) ^ α - b)| := by
    rw [← abs_div]
    congr 1
    dsimp [f₀, a, b]
    field_simp [hden_ne]
    ring
  rw [habs] at hdiv
  rw [posParamStabilityFactor_def]
  linarith [show
    (3 + 12 * (2 : ℝ) ^ α + 32 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1|) * ε /
        |(2 : ℝ) ^ (1 - α) - 1| =
      |(2 : ℝ) ^ (1 - α) - 1|⁻¹ *
        (3 + 12 * (2 : ℝ) ^ α + 32 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1|) * ε by ring]

end SuperstabilityPositiveParameter

end Papers.arxiv_1307_0664

end
