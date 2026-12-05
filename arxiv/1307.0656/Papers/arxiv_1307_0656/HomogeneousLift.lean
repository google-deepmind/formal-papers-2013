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

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homogeneous Lift, Symmetrized Defect Bounds, and Stability for Negative Parameters

This module formalizes the approximate-solution predicates, degree-$\alpha$ homogeneous lift
machinery, reduced defect cross-cancellation identity, and the negative-parameter ($\alpha < 0$)
branch of Theorem 2.1 in Eszter Gselmann and Gyula Maksa, *Stability of the parametric fundamental
equation of information for nonpositive parameters* (`arXiv:1307.0656v1`, Section 2,
lines 103–335):

1. **Approximate solution predicates on $D^\circ$ and $D$**: defines
   `Papers.arxiv_1307_0656.IsApproxParametricInfoSolution` and
   `Papers.arxiv_1307_0656.IsClosedApproxParametricInfoSolution`, their coordinate unfoldings,
   zero-error equivalences with exact solutions, stability under subtracting exact solutions,
   non-tautology witnesses, and continuous strict approximate-solution witnesses for $\alpha \ge 0$
   and $\varepsilon > 0$.
2. **Homogeneous lift $F$, skew $g$, and symmetrized lift $G$**: defines
   `Papers.arxiv_1307_0656.homogeneousInfoLift`, `Papers.arxiv_1307_0656.homogeneousSkew`, and
   `Papers.arxiv_1307_0656.symmetrizedInfoLift` for arbitrary real degree $\alpha \in \mathbb{R}$,
   and establishes positive $\alpha$-homogeneity, slice recovery $F(1 - x, x) = f(x)$, the
   four-term homogeneous cocycle bound
   $|F(u + v, w) + F(u, v) - F(u + w, v) - F(u, w)| \le \varepsilon (u + v + w)^\alpha$, and the
   near-symmetry bound $|G(u, v) - G(v, u)| \le 3 \varepsilon (u + v + 1)^\alpha$ on
   $(0, \infty)^2$.
3. **Reduced defect $F_0$ and exact cross-cancellation identity**: defines
   `Papers.arxiv_1307_0656.reducedInfoDefect` on $(0, 1)^2$, proves the uniform bound
   $|F_0(p, q)| \le \varepsilon + \delta$ from approximate symmetry $|f_0(x) - f_0(1 - x)| \le
   \delta$, and establishes the exact algebraic cross-cancellation identity for
   $f_0(p)(q^\alpha + (1 - q)^\alpha - 1) - f_0(q)(p^\alpha + (1 - p)^\alpha - 1)$ across all
   $\alpha \in \mathbb{R}$ (including $\alpha = 0$).
4. **Negative-parameter stability ($\alpha < 0$)**: proves via the right-hand limit $t \to 0^+$
   that $g(u) = c(u^\alpha - 1)$ on $(0, \infty)$, derives the sharp uniform error bound with
   factor $(8 + 6 \cdot 2^\alpha + 2^{-\alpha}) / (2^{1 - \alpha} - 1) < 15$ whose supremum over
   $\alpha < 0$ is $15$, deduces the $15 \varepsilon$ Hyers–Ulam stability bound on $(0, 1)$, and
   further shows that sending the auxiliary parameter $q \to 0^+$ upgrades $\alpha < 0$ to
   hyperstability (confirming sharpness of $\alpha \ge 0$ for strict approximate solutions).

## Main declarations

All declarations live in namespace `Papers.arxiv_1307_0656`:

- `IsApproxParametricInfoSolution`, `isApproxParametricInfoSolution_def`,
  `isApproxParametricInfoSolution_iff`, `IsApproxParametricInfoSolution.abs_le_of_mem_openTriangle`,
  `IsApproxParametricInfoSolution.mono`, `isApproxParametricInfoSolution_congr`,
  `nonneg_of_isApproxParametricInfoSolution`, `isApproxParametricInfoSolution_zero_iff`,
  `IsParametricInfoSolution.isApproxParametricInfoSolution`,
  `IsApproxParametricInfoSolution.sub_of_isParametricInfoSolution`,
  `exists_isApproxParametricInfoSolution`, `exists_not_isApproxParametricInfoSolution`,
  `exists_strict_isApproxParametricInfoSolution`.
- `IsClosedApproxParametricInfoSolution`, `isClosedApproxParametricInfoSolution_def`,
  `isClosedApproxParametricInfoSolution_iff`,
  `IsClosedApproxParametricInfoSolution.isApproxParametricInfoSolution`,
  `IsClosedApproxParametricInfoSolution.abs_le_of_mem_closedTriangle`,
  `IsClosedApproxParametricInfoSolution.mono`, `isClosedApproxParametricInfoSolution_congr`,
  `nonneg_of_isClosedApproxParametricInfoSolution`, `isClosedApproxParametricInfoSolution_zero_iff`,
  `IsClosedParametricInfoSolution.isClosedApproxParametricInfoSolution`,
  `IsClosedApproxParametricInfoSolution.sub_of_isClosedParametricInfoSolution`,
  `exists_isClosedApproxParametricInfoSolution`, `exists_not_isClosedApproxParametricInfoSolution`,
  `exists_strict_isClosedApproxParametricInfoSolution`.
- `homogeneousInfoLift`, `homogeneousInfoLift_def`, `homogeneousInfoLift_apply`,
  `homogeneousInfoLift_smul`, `homogeneousInfoLift_one_sub`, `homogeneousInfoLift_self_one_sub`,
  `abs_homogeneousInfoLift_cocycle_le`, `homogeneousSkew`, `homogeneousSkew_def`,
  `homogeneousSkew_apply`, `homogeneousSkew_one`, `symmetrizedInfoLift`,
  `symmetrizedInfoLift_def`, `symmetrizedInfoLift_apply`, `abs_symmetrizedInfoLift_sub_swap_le`.
- `reducedInfoDefect`, `reducedInfoDefect_def`, `reducedInfoDefect_apply`,
  `abs_reducedInfoDefect_le`, `reducedInfoDefect_cross_eq`, `abs_reducedInfoDefect_cross_le`.
- `tendsto_rpow_neg_mul_homogeneousSkew_sub`, `exists_homogeneousSkew_eq_of_neg`,
  `negParamErrorFactor_lt_fifteen`, `sSup_negParamErrorFactor`,
  `exists_parametricInfoModel_abs_sub_le_sharp_of_neg`,
  `exists_parametricInfoModel_abs_sub_le_of_neg`,
  `isParametricInfoSolution_of_isApproxParametricInfoSolution_of_neg`,
  `not_exists_strict_isApproxParametricInfoSolution_of_neg`.

## Source correspondence

In `arXiv:1307.0656v1` (`main.tex`, lines 103–335):
- Eq. (2.1) (lines 106–112, 468–470): `IsApproxParametricInfoSolution`,
  `isApproxParametricInfoSolution_def`, `isApproxParametricInfoSolution_iff`,
  `IsApproxParametricInfoSolution.abs_le_of_mem_openTriangle`,
  `isApproxParametricInfoSolution_congr`, `isApproxParametricInfoSolution_zero_iff`,
  `IsParametricInfoSolution.isApproxParametricInfoSolution`,
  `IsApproxParametricInfoSolution.sub_of_isParametricInfoSolution`,
  `IsClosedApproxParametricInfoSolution`, `isClosedApproxParametricInfoSolution_def`,
  `isClosedApproxParametricInfoSolution_iff`,
  `IsClosedApproxParametricInfoSolution.isApproxParametricInfoSolution`,
  `IsClosedApproxParametricInfoSolution.abs_le_of_mem_closedTriangle`,
  `isClosedApproxParametricInfoSolution_congr`, `isClosedApproxParametricInfoSolution_zero_iff`,
  `IsClosedParametricInfoSolution.isClosedApproxParametricInfoSolution`,
  `exists_strict_isClosedApproxParametricInfoSolution`,
  `exists_strict_isApproxParametricInfoSolution`, `exists_not_isApproxParametricInfoSolution`.
- Eqs. (2.4)–(2.7) (lines 127–155): `homogeneousInfoLift`, `homogeneousInfoLift_smul`,
  `homogeneousInfoLift_one_sub`, `homogeneousInfoLift_self_one_sub`,
  `abs_homogeneousInfoLift_cocycle_le`.
- Eqs. (2.8)–(2.12) (lines 157–198): `homogeneousSkew`, `homogeneousSkew_one`,
  `symmetrizedInfoLift`, `abs_symmetrizedInfoLift_sub_swap_le`.
- Eqs. (2.13)–(2.14) (lines 202–250): `tendsto_rpow_neg_mul_homogeneousSkew_sub`,
  `exists_homogeneousSkew_eq_of_neg`.
- Eqs. (2.15)–(2.21) and lines 296–302 (also Eqs. (2.25)–(2.26)): `reducedInfoDefect`,
  `abs_reducedInfoDefect_le`, `reducedInfoDefect_cross_eq`, `abs_reducedInfoDefect_cross_le`.
- Theorem 2.1, Eq. (2.2) (lines 113–117 and 305–335): `negParamErrorFactor_lt_fifteen`,
  `sSup_negParamErrorFactor`, `exists_parametricInfoModel_abs_sub_le_sharp_of_neg`,
  `exists_parametricInfoModel_abs_sub_le_of_neg`.
-/

public section

noncomputable section

namespace Papers.arxiv_1307_0656

open Filter Topology

section ApproxSolutionPredicates

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is an $\varepsilon$-approximate solution of the
parametric fundamental equation of information of degree $\alpha$ on the open triangle $D^\circ$ if
$$|f(x) + (1 - x)^\alpha f(y / (1 - x)) - f(y) - (1 - y)^\alpha f(x / (1 - y))| \le \varepsilon$$
for all $(x, y) \in D^\circ$. -/
@[expose] def IsApproxParametricInfoSolution (α ε : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
    |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε

/-- Definitional unfolding of `IsApproxParametricInfoSolution`. -/
lemma isApproxParametricInfoSolution_def (α ε : ℝ) (f : ℝ → ℝ) :
    IsApproxParametricInfoSolution α ε f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
        |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε :=
  Iff.rfl

/-- Unfolded coordinate characterization of `IsApproxParametricInfoSolution`. -/
lemma isApproxParametricInfoSolution_iff {α ε : ℝ} {f : ℝ → ℝ} :
    IsApproxParametricInfoSolution α ε f ↔
      ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x + y < 1 →
        |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε := by
  simp [isApproxParametricInfoSolution_def, mem_openTriangle_iff, and_imp]

/-- Evaluates `IsApproxParametricInfoSolution α ε f` at a point $(x, y) \in D_2$. -/
lemma IsApproxParametricInfoSolution.abs_le_of_mem_openTriangle {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution α ε f) {x y : ℝ} (hxy : (x, y) ∈ openTriangle) :
    |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε :=
  hf hxy

/-- Monotonicity of `IsApproxParametricInfoSolution` in the error tolerance $\varepsilon$. -/
lemma IsApproxParametricInfoSolution.mono {α ε₁ ε₂ : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution α ε₁ f) (hε : ε₁ ≤ ε₂) :
    IsApproxParametricInfoSolution α ε₂ f :=
  fun _ _ hxy ↦ (hf hxy).trans hε

/-- Congruence on $(0, 1)$ for `IsApproxParametricInfoSolution`. -/
theorem isApproxParametricInfoSolution_congr {α ε : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) :
    IsApproxParametricInfoSolution α ε f ↔ IsApproxParametricInfoSolution α ε g := by
  refine forall₂_congr fun x y ↦ imp_congr_right fun hxy ↦ ?_
  rw [h x (fst_mem_Ioo_of_mem_openTriangle hxy),
    h (y / (1 - x)) (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy),
    h y (snd_mem_Ioo_of_mem_openTriangle hxy),
    h (x / (1 - y)) (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy)]

/-- Any $\varepsilon$-approximate solution on $D_2$ forces $\varepsilon \ge 0$. -/
theorem nonneg_of_isApproxParametricInfoSolution {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution α ε f) : 0 ≤ ε :=
  (abs_nonneg _).trans (hf quarter_pair_mem_openTriangle)

/-- A $0$-approximate solution on $D_2$ is equivalently an exact solution on $D_2$. -/
theorem isApproxParametricInfoSolution_zero_iff {α : ℝ} {f : ℝ → ℝ} :
    IsApproxParametricInfoSolution α 0 f ↔ IsParametricInfoSolution α f := by
  rw [isApproxParametricInfoSolution_def, isParametricInfoSolution_def]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  rw [abs_nonpos_iff]
  constructor <;> intro h <;> linarith

/-- Every exact solution on $D_2$ is an $\varepsilon$-approximate solution whenever
$\varepsilon \ge 0$. -/
theorem IsParametricInfoSolution.isApproxParametricInfoSolution {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) (hε : 0 ≤ ε) :
    IsApproxParametricInfoSolution α ε f :=
  (isApproxParametricInfoSolution_zero_iff.mpr hf).mono hε

/-- Subtracting an exact solution on $D_2$ preserves `IsApproxParametricInfoSolution α ε`. -/
theorem IsApproxParametricInfoSolution.sub_of_isParametricInfoSolution {α ε : ℝ} {f g : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution α ε f) (hg : IsParametricInfoSolution α g) :
    IsApproxParametricInfoSolution α ε (f - g) := by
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

/-- Non-vacuity witness: for every $\alpha \in \mathbb{R}$ and $\varepsilon \ge 0$, there exists an
$\varepsilon$-approximate solution on $D_2$. -/
theorem exists_isApproxParametricInfoSolution (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ f : ℝ → ℝ, IsApproxParametricInfoSolution α ε f :=
  ⟨0, (isParametricInfoSolution_zero α).isApproxParametricInfoSolution hε⟩

/-- Non-tautology witness: for every $\alpha, \varepsilon \in \mathbb{R}$, there exists a function
failing `IsApproxParametricInfoSolution α ε`. -/
theorem exists_not_isApproxParametricInfoSolution (α ε : ℝ) :
    ∃ f : ℝ → ℝ, ¬ IsApproxParametricInfoSolution α ε f := by
  let M : ℝ := |ε| + 1
  refine ⟨fun x ↦ if x = (1 : ℝ) / 2 then M else 0, fun hf ↦ ?_⟩
  have htri : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∈ openTriangle := by
    rw [mem_openTriangle_iff]; norm_num
  have h := hf htri
  have hM_pos : 0 < M := by positivity
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hval :
      (if (1 : ℝ) / 2 = 1 / 2 then M else 0) +
          (1 - (1 : ℝ) / 2) ^ α * (if ((1 : ℝ) / 4) / (1 - (1 : ℝ) / 2) = 1 / 2 then M else 0) -
          (if (1 : ℝ) / 4 = 1 / 2 then M else 0) -
          (1 - (1 : ℝ) / 4) ^ α * (if ((1 : ℝ) / 2) / (1 - (1 : ℝ) / 4) = 1 / 2 then M else 0) =
        M + (1 / 2 : ℝ) ^ α * M := by norm_num
  rw [hval, abs_of_pos (by nlinarith)] at h
  have hle : ε ≤ |ε| := le_abs_self ε
  dsimp [M] at h; nlinarith

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is an $\varepsilon$-approximate solution of the
parametric fundamental equation of information of degree $\alpha$ on the half-closed triangle
$\overline{D}_2$ if
$$|f(x) + (1 - x)^\alpha f(y / (1 - x)) - f(y) - (1 - y)^\alpha f(x / (1 - y))| \le \varepsilon$$
for all $(x, y) \in \overline{D}_2$. -/
@[expose] def IsClosedApproxParametricInfoSolution (α ε : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ closedTriangle →
    |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε

/-- Definitional unfolding of `IsClosedApproxParametricInfoSolution`. -/
lemma isClosedApproxParametricInfoSolution_def (α ε : ℝ) (f : ℝ → ℝ) :
    IsClosedApproxParametricInfoSolution α ε f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ closedTriangle →
        |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε :=
  Iff.rfl

/-- Unfolded coordinate characterization of `IsClosedApproxParametricInfoSolution`. -/
lemma isClosedApproxParametricInfoSolution_iff {α ε : ℝ} {f : ℝ → ℝ} :
    IsClosedApproxParametricInfoSolution α ε f ↔
      ∀ ⦃x y : ℝ⦄, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → x + y ≤ 1 →
        |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε := by
  simp [isClosedApproxParametricInfoSolution_def, mem_closedTriangle_iff, and_imp]

/-- Every $\varepsilon$-approximate solution on $\overline{D}_2$ restricts to an
$\varepsilon$-approximate solution on $D_2$. -/
theorem IsClosedApproxParametricInfoSolution.isApproxParametricInfoSolution {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedApproxParametricInfoSolution α ε f) :
    IsApproxParametricInfoSolution α ε f :=
  fun _ _ hxy ↦ hf (openTriangle_subset_closedTriangle hxy)

/-- Evaluates `IsClosedApproxParametricInfoSolution α ε f` at $(x, y) \in \overline{D}_2$. -/
lemma IsClosedApproxParametricInfoSolution.abs_le_of_mem_closedTriangle {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedApproxParametricInfoSolution α ε f) {x y : ℝ} (hxy : (x, y) ∈ closedTriangle) :
    |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| ≤ ε :=
  hf hxy

/-- Monotonicity of `IsClosedApproxParametricInfoSolution` in the error tolerance $\varepsilon$. -/
lemma IsClosedApproxParametricInfoSolution.mono {α ε₁ ε₂ : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedApproxParametricInfoSolution α ε₁ f) (hε : ε₁ ≤ ε₂) :
    IsClosedApproxParametricInfoSolution α ε₂ f :=
  fun _ _ hxy ↦ (hf hxy).trans hε

/-- Congruence on $[0, 1]$ for `IsClosedApproxParametricInfoSolution`. -/
theorem isClosedApproxParametricInfoSolution_congr {α ε : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x) :
    IsClosedApproxParametricInfoSolution α ε f ↔ IsClosedApproxParametricInfoSolution α ε g := by
  have hxy_Icc : ∀ {u v : ℝ}, (u, v) ∈ closedTriangle → u ∈ Set.Icc (0 : ℝ) 1 :=
    fun huv ↦ ⟨(mem_closedTriangle_iff.mp huv).1, (mem_closedTriangle_iff.mp huv).2.1.le⟩
  refine forall₂_congr fun x y ↦ imp_congr_right fun hxy ↦ ?_
  rw [h x (hxy_Icc hxy),
    h (y / (1 - x)) (div_one_sub_fst_mem_Icc_of_mem_closedTriangle hxy),
    h y (hxy_Icc (swap_mem_closedTriangle_of_mem_closedTriangle hxy)),
    h (x / (1 - y))
      (div_one_sub_fst_mem_Icc_of_mem_closedTriangle
        (swap_mem_closedTriangle_of_mem_closedTriangle hxy))]

/-- Any $\varepsilon$-approximate solution on $\overline{D}_2$ forces $\varepsilon \ge 0$. -/
theorem nonneg_of_isClosedApproxParametricInfoSolution {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedApproxParametricInfoSolution α ε f) : 0 ≤ ε :=
  nonneg_of_isApproxParametricInfoSolution hf.isApproxParametricInfoSolution

/-- A $0$-approximate solution on $\overline{D}_2$ is equivalently an exact solution on
$\overline{D}_2$. -/
theorem isClosedApproxParametricInfoSolution_zero_iff {α : ℝ} {f : ℝ → ℝ} :
    IsClosedApproxParametricInfoSolution α 0 f ↔ IsClosedParametricInfoSolution α f := by
  rw [isClosedApproxParametricInfoSolution_def, isClosedParametricInfoSolution_def]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  rw [abs_nonpos_iff]
  constructor <;> intro h <;> linarith

/-- Every exact solution on $\overline{D}_2$ is an $\varepsilon$-approximate solution on
$\overline{D}_2$ whenever $\varepsilon \ge 0$. -/
theorem IsClosedParametricInfoSolution.isClosedApproxParametricInfoSolution {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedParametricInfoSolution α f) (hε : 0 ≤ ε) :
    IsClosedApproxParametricInfoSolution α ε f :=
  (isClosedApproxParametricInfoSolution_zero_iff.mpr hf).mono hε

/-- Subtracting an exact solution on $\overline{D}_2$ preserves
`IsClosedApproxParametricInfoSolution α ε`. -/
theorem IsClosedApproxParametricInfoSolution.sub_of_isClosedParametricInfoSolution
    {α ε : ℝ} {f g : ℝ → ℝ} (hf : IsClosedApproxParametricInfoSolution α ε f)
    (hg : IsClosedParametricInfoSolution α g) :
    IsClosedApproxParametricInfoSolution α ε (f - g) := by
  intro x y hxy
  have hg_eq := hg.eq_of_mem_closedTriangle hxy
  have hdiff :
      (f - g) x + (1 - x) ^ α * (f - g) (y / (1 - x)) -
        (f - g) y - (1 - y) ^ α * (f - g) (x / (1 - y)) =
      f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y)) := by
    simp only [Pi.sub_apply]
    linarith
  rw [hdiff]
  exact hf hxy

/-- Non-vacuity witness for `IsClosedApproxParametricInfoSolution α ε` whenever
$\varepsilon \ge 0$. -/
theorem exists_isClosedApproxParametricInfoSolution (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ f : ℝ → ℝ, IsClosedApproxParametricInfoSolution α ε f :=
  ⟨0, (isClosedParametricInfoSolution_zero α).isClosedApproxParametricInfoSolution hε⟩

/-- Non-tautology witness: for every $\alpha, \varepsilon \in \mathbb{R}$, there exists a function
failing `IsClosedApproxParametricInfoSolution α ε`. -/
theorem exists_not_isClosedApproxParametricInfoSolution (α ε : ℝ) :
    ∃ f : ℝ → ℝ, ¬ IsClosedApproxParametricInfoSolution α ε f := by
  obtain ⟨f, hf⟩ := exists_not_isApproxParametricInfoSolution α ε
  exact ⟨f, fun h ↦ hf h.isApproxParametricInfoSolution⟩

/-- For every $\alpha \ge 0$ (including $\alpha = 0$) and $\varepsilon > 0$, there exists a
continuous function $f : \mathbb{R} \to \mathbb{R}$ supported in $(0, 1)$ that satisfies
`IsClosedApproxParametricInfoSolution α ε f` (hence also `IsApproxParametricInfoSolution α ε f`)
while failing to be an exact solution even on the open triangle $D_2$. -/
theorem exists_strict_isClosedApproxParametricInfoSolution {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, IsClosedApproxParametricInfoSolution α ε f ∧ ¬ IsParametricInfoSolution α f := by
  let f : ℝ → ℝ := fun t ↦ max 0 ((ε / 4) * (1 - 6 * |t - 1 / 2|))
  have hf_abs : ∀ t : ℝ, |f t| ≤ ε / 4 := fun t ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by linarith) (by have := abs_nonneg (t - 1 / 2); nlinarith)
  refine ⟨f, fun x y hxy ↦ ?_, fun hsol ↦ ?_⟩
  · obtain ⟨hx0, hx1, hy0, hy1, _⟩ := mem_closedTriangle_iff.mp hxy
    have hx_pow_nn : 0 ≤ (1 - x) ^ α := Real.rpow_nonneg (by linarith) α
    have hx_pow_le : (1 - x) ^ α ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hα
    have hy_pow_nn : 0 ≤ (1 - y) ^ α := Real.rpow_nonneg (by linarith) α
    have hy_pow_le : (1 - y) ^ α ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hα
    have h1 := hf_abs x
    have h2 : |(1 - x) ^ α * f (y / (1 - x))| ≤ ε / 4 := by
      rw [abs_mul, abs_of_nonneg hx_pow_nn]; have := hf_abs (y / (1 - x)); nlinarith
    have h3 := hf_abs y
    have h4 : |(1 - y) ^ α * f (x / (1 - y))| ≤ ε / 4 := by
      rw [abs_mul, abs_of_nonneg hy_pow_nn]; have := hf_abs (x / (1 - y)); nlinarith
    have htri1 := abs_sub (f x + (1 - x) ^ α * f (y / (1 - x)) - f y)
      ((1 - y) ^ α * f (x / (1 - y)))
    have htri2 := abs_sub (f x + (1 - x) ^ α * f (y / (1 - x))) (f y)
    have htri3 := abs_add_le (f x) ((1 - x) ^ α * f (y / (1 - x)))
    linarith
  · have htri : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∈ openTriangle := by
      rw [mem_openTriangle_iff]; norm_num
    have heq := hsol.eq_of_mem_openTriangle htri
    have hf12 : f (1 / 2) = ε / 4 := by
      dsimp [f]; rw [sub_self, abs_zero, mul_zero, sub_zero, mul_one]
      exact max_eq_right (by linarith)
    have hf14 : f (1 / 4) = 0 := by
      dsimp [f]; rw [show |(1 : ℝ) / 4 - 1 / 2| = 1 / 4 by norm_num]
      exact max_eq_left (by linarith)
    have hf23 : f (2 / 3) = 0 := by
      dsimp [f]; rw [show |(2 : ℝ) / 3 - 1 / 2| = 1 / 6 by norm_num]; norm_num
    rw [show ((1 : ℝ) / 4) / (1 - (1 : ℝ) / 2) = 1 / 2 by norm_num,
      show ((1 : ℝ) / 2) / (1 - (1 : ℝ) / 4) = 2 / 3 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hf12, hf14, hf23, mul_zero, zero_add] at heq
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    nlinarith

/-- For every $\alpha \ge 0$ (including $\alpha = 0$) and $\varepsilon > 0$, there exists a
function $f : \mathbb{R} \to \mathbb{R}$ satisfying `IsApproxParametricInfoSolution α ε f` that is
not an exact solution on $D_2$. -/
theorem exists_strict_isApproxParametricInfoSolution {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, IsApproxParametricInfoSolution α ε f ∧ ¬ IsParametricInfoSolution α f := by
  obtain ⟨f, hf, hnot⟩ := exists_strict_isClosedApproxParametricInfoSolution hα hε
  exact ⟨f, hf.isApproxParametricInfoSolution, hnot⟩

end ApproxSolutionPredicates

section HomogeneousAndSymmetrizedLift

/-- The degree-$\alpha$ homogeneous lift $F(u, v) = (u + v)^\alpha f(v / (u + v))$ associated with
a function $f : \mathbb{R} \to \mathbb{R}$. -/
@[expose] def homogeneousInfoLift (α : ℝ) (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (u + v) ^ α * f (v / (u + v))

/-- Definitional unfolding of `homogeneousInfoLift`. -/
lemma homogeneousInfoLift_def (α : ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    homogeneousInfoLift α f u v = (u + v) ^ α * f (v / (u + v)) :=
  rfl

/-- Evaluation form of `homogeneousInfoLift`. -/
@[simp, grind =]
lemma homogeneousInfoLift_apply (α : ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    homogeneousInfoLift α f u v = (u + v) ^ α * f (v / (u + v)) :=
  rfl

/-- Positive homogeneity of degree $\alpha$ on $(0, \infty)^2$:
$F(t u, t v) = t^\alpha F(u, v)$ for all $t, u, v > 0$. -/
theorem homogeneousInfoLift_smul (α : ℝ) (f : ℝ → ℝ) {t u v : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    homogeneousInfoLift α f (t * u) (t * v) = t ^ α * homogeneousInfoLift α f u v := by
  have huv : 0 < u + v := add_pos hu hv
  rw [homogeneousInfoLift_apply, homogeneousInfoLift_apply, ← mul_add,
    Real.mul_rpow ht.le huv.le, mul_div_mul_left v (u + v) ht.ne', mul_assoc]

/-- Restricting `homogeneousInfoLift α f` to the unit-sum slice $(1 - x, x)$ recovers $f(x)$. -/
theorem homogeneousInfoLift_one_sub (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    homogeneousInfoLift α f (1 - x) x = f x := by
  simp

/-- Restricting `homogeneousInfoLift α f` to the reflected unit-sum slice $(x, 1 - x)$ recovers
$f(1 - x)$. -/
theorem homogeneousInfoLift_self_one_sub (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    homogeneousInfoLift α f x (1 - x) = f (1 - x) := by
  simp

/-- Four-term homogeneous cocycle bound: if $f$ satisfies `IsApproxParametricInfoSolution α ε f`,
then for all $u, v, w > 0$,
$$|F(u + v, w) + F(u, v) - F(u + w, v) - F(u, w)| \le \varepsilon (u + v + w)^\alpha.$$ -/
theorem abs_homogeneousInfoLift_cocycle_le {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution α ε f) {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    |homogeneousInfoLift α f (u + v) w + homogeneousInfoLift α f u v -
        homogeneousInfoLift α f (u + w) v - homogeneousInfoLift α f u w| ≤
      ε * (u + v + w) ^ α := by
  set s : ℝ := u + v + w
  have hs : 0 < s := by dsimp [s]; linarith
  have huv : 0 < u + v := add_pos hu hv
  have huw : 0 < u + w := add_pos hu hw
  have htri : (w / s, v / s) ∈ openTriangle := by
    rw [mem_openTriangle_iff]
    exact ⟨div_pos hw hs, div_pos hv hs, by rw [← add_div, div_lt_one hs]; dsimp [s]; linarith⟩
  have hineq := hf.abs_le_of_mem_openTriangle htri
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
        homogeneousInfoLift α f (u + v) w + homogeneousInfoLift α f u v -
          homogeneousInfoLift α f (u + w) v - homogeneousInfoLift α f u w := by
    simp only [homogeneousInfoLift_apply]
    rw [show u + v + w = s from rfl, show u + w + v = s by dsimp [s]; ring]
    field_simp [hs_pow.ne']
  rwa [habs, hident] at hmul

/-- The homogeneous skew function $g(u) = F(u, 1) - F(1, u)$ associated with
`homogeneousInfoLift α f`. -/
@[expose] def homogeneousSkew (α : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  homogeneousInfoLift α f u 1 - homogeneousInfoLift α f 1 u

/-- Definitional unfolding of `homogeneousSkew`. -/
lemma homogeneousSkew_def (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    homogeneousSkew α f u = homogeneousInfoLift α f u 1 - homogeneousInfoLift α f 1 u :=
  rfl

/-- Evaluation form of `homogeneousSkew`. -/
@[simp, grind =]
lemma homogeneousSkew_apply (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    homogeneousSkew α f u = homogeneousInfoLift α f u 1 - homogeneousInfoLift α f 1 u :=
  rfl

/-- At $u = 1$, the homogeneous skew vanishes identically: $g(1) = 0$. -/
lemma homogeneousSkew_one (α : ℝ) (f : ℝ → ℝ) : homogeneousSkew α f 1 = 0 := by
  simp

/-- The symmetrized homogeneous lift $G(u, v) = F(u, v) + g(v)$. -/
@[expose] def symmetrizedInfoLift (α : ℝ) (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  homogeneousInfoLift α f u v + homogeneousSkew α f v

/-- Definitional unfolding of `symmetrizedInfoLift`. -/
lemma symmetrizedInfoLift_def (α : ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    symmetrizedInfoLift α f u v = homogeneousInfoLift α f u v + homogeneousSkew α f v :=
  rfl

/-- Evaluation form of `symmetrizedInfoLift`. -/
@[simp, grind =]
lemma symmetrizedInfoLift_apply (α : ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    symmetrizedInfoLift α f u v = homogeneousInfoLift α f u v + homogeneousSkew α f v :=
  rfl

/-- Near-symmetry bound for `symmetrizedInfoLift`: for every $\alpha, \varepsilon \in \mathbb{R}$,
every $f$ satisfying `IsApproxParametricInfoSolution α ε f`, and all $u, v > 0$,
$$|G(u, v) - G(v, u)| \le 3 \varepsilon (u + v + 1)^\alpha.$$ -/
theorem abs_symmetrizedInfoLift_sub_swap_le {α ε : ℝ} {f : ℝ → ℝ}
    (hf : IsApproxParametricInfoSolution α ε f) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |symmetrizedInfoLift α f u v - symmetrizedInfoLift α f v u| ≤
      3 * ε * (u + v + 1) ^ α := by
  have h1 := abs_homogeneousInfoLift_cocycle_le hf hu hv zero_lt_one
  have h2 := abs_homogeneousInfoLift_cocycle_le hf hv hu zero_lt_one
  have h3 := abs_homogeneousInfoLift_cocycle_le hf zero_lt_one hu hv
  rw [show v + u = u + v by ring] at h2
  rw [show 1 + u = u + 1 by ring, show 1 + v = v + 1 by ring,
    show u + 1 + v = u + v + 1 by ring] at h3
  set A := homogeneousInfoLift α f (u + v) 1 + homogeneousInfoLift α f u v -
    homogeneousInfoLift α f (u + 1) v - homogeneousInfoLift α f u 1
  set B := homogeneousInfoLift α f (u + v) 1 + homogeneousInfoLift α f v u -
    homogeneousInfoLift α f (v + 1) u - homogeneousInfoLift α f v 1
  set C := homogeneousInfoLift α f (u + 1) v + homogeneousInfoLift α f 1 u -
    homogeneousInfoLift α f (v + 1) u - homogeneousInfoLift α f 1 v
  rw [show symmetrizedInfoLift α f u v - symmetrizedInfoLift α f v u = A - B + C by
    simp only [symmetrizedInfoLift_apply, homogeneousSkew_apply, A, B, C]; ring]
  have htri1 := abs_add_le (A - B) C
  have htri2 := abs_sub A B
  linarith

end HomogeneousAndSymmetrizedLift

section ReducedDefectAndCrossIdentity

/-- The reduced two-variable defect on $(0, 1)^2$:
$$F_0(p, q) = f_0(p) + p^\alpha f_0(q) - f_0(p q)
  - (1 - p q)^\alpha f_0\!\left(\frac{1 - p}{1 - p q}\right).$$ -/
@[expose] def reducedInfoDefect (α : ℝ) (f₀ : ℝ → ℝ) (p q : ℝ) : ℝ :=
  f₀ p + p ^ α * f₀ q - f₀ (p * q) - (1 - p * q) ^ α * f₀ ((1 - p) / (1 - p * q))

/-- Definitional unfolding of `reducedInfoDefect`. -/
lemma reducedInfoDefect_def (α : ℝ) (f₀ : ℝ → ℝ) (p q : ℝ) :
    reducedInfoDefect α f₀ p q =
      f₀ p + p ^ α * f₀ q - f₀ (p * q) - (1 - p * q) ^ α * f₀ ((1 - p) / (1 - p * q)) :=
  rfl

/-- Evaluation form of `reducedInfoDefect`. -/
@[simp, grind =]
lemma reducedInfoDefect_apply (α : ℝ) (f₀ : ℝ → ℝ) (p q : ℝ) :
    reducedInfoDefect α f₀ p q =
      f₀ p + p ^ α * f₀ q - f₀ (p * q) - (1 - p * q) ^ α * f₀ ((1 - p) / (1 - p * q)) :=
  rfl

private lemma one_sub_div_one_sub_mul_mem_Ioo {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - p) / (1 - p * q) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpq_lt : p * q < p := by nlinarith [hp.1, hp.2, hq.1, hq.2]
  have hden : 0 < 1 - p * q := by linarith [hp.2]
  exact ⟨div_pos (by linarith [hp.2]) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Uniform bound on `reducedInfoDefect`: if $f_0$ satisfies
`IsApproxParametricInfoSolution α ε f₀` and $|f_0(x) - f_0(1 - x)| \le \delta$ on $(0, 1)$, then
$|F_0(p, q)| \le \varepsilon + \delta$ for all $p, q \in (0, 1)$. -/
theorem abs_reducedInfoDefect_le {α ε δ : ℝ} {f₀ : ℝ → ℝ}
    (hf₀ : IsApproxParametricInfoSolution α ε f₀)
    (hδ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f₀ x - f₀ (1 - x)| ≤ δ)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    |reducedInfoDefect α f₀ p q| ≤ ε + δ := by
  have hineq := hf₀.abs_le_of_mem_openTriangle (one_sub_smul_mem_openTriangle hp hq)
  rw [show 1 - (1 - p) = p by ring, mul_div_cancel_left₀ q hp.1.ne'] at hineq
  have hsym := hδ p hp
  set A := f₀ (1 - p) + p ^ α * f₀ q - f₀ (p * q) - (1 - p * q) ^ α * f₀ ((1 - p) / (1 - p * q))
  rw [show reducedInfoDefect α f₀ p q = (f₀ p - f₀ (1 - p)) + A by
    simp only [reducedInfoDefect_apply, A]; ring]
  have htri_abs := abs_add_le (f₀ p - f₀ (1 - p)) A
  linarith

/-- Exact algebraic cross-cancellation identity for `reducedInfoDefect` across all real parameters
$\alpha \in \mathbb{R}$ (including $\alpha = 0$): for all $p, q \in (0, 1)$,
$$f_0(p)\big(q^\alpha + (1 - q)^\alpha - 1\big) - f_0(q)\big(p^\alpha + (1 - p)^\alpha - 1\big)$$
equals
$$F_0(q, p) - F_0(p, q) + (1 - p q)^\alpha\!\left(F_0\!\left(\frac{1 - q}{1 - p q}, p\right)
  + f_0\!\left(1 - \frac{1 - p}{1 - p q}\right)
  - f_0\!\left(\frac{1 - p}{1 - p q}\right)\right).$$ -/
theorem reducedInfoDefect_cross_eq (α : ℝ) (f₀ : ℝ → ℝ) {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    f₀ p * (q ^ α + (1 - q) ^ α - 1) - f₀ q * (p ^ α + (1 - p) ^ α - 1) =
      reducedInfoDefect α f₀ q p - reducedInfoDefect α f₀ p q +
        (1 - p * q) ^ α *
          (reducedInfoDefect α f₀ ((1 - q) / (1 - p * q)) p +
            f₀ (1 - (1 - p) / (1 - p * q)) - f₀ ((1 - p) / (1 - p * q))) := by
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
  simp only [reducedInfoDefect_apply, mul_comm q p]
  rw [hquot, h1rp, hrp]
  linear_combination -(f₀ p * hpow_q) + f₀ q * hpow_p

/-- Quantitative cross-cancellation bound valid for all $\alpha \in \mathbb{R}$: if $f_0$ satisfies
`IsApproxParametricInfoSolution α ε f₀` and $|f_0(x) - f_0(1 - x)| \le \delta$ on $(0, 1)$, then
for all $p, q \in (0, 1)$,
$$|f_0(p)(q^\alpha + (1 - q)^\alpha - 1) - f_0(q)(p^\alpha + (1 - p)^\alpha - 1)|
  \le 2(\varepsilon + \delta) + (1 - p q)^\alpha (\varepsilon + 2\delta).$$ -/
theorem abs_reducedInfoDefect_cross_le {α ε δ : ℝ} {f₀ : ℝ → ℝ}
    (hf₀ : IsApproxParametricInfoSolution α ε f₀)
    (hδ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f₀ x - f₀ (1 - x)| ≤ δ)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    |f₀ p * (q ^ α + (1 - q) ^ α - 1) - f₀ q * (p ^ α + (1 - p) ^ α - 1)| ≤
      2 * (ε + δ) + (1 - p * q) ^ α * (ε + 2 * δ) := by
  rw [reducedInfoDefect_cross_eq α f₀ hp hq]
  have hr_q : (1 - q) / (1 - p * q) ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa only [mul_comm q p] using one_sub_div_one_sub_mul_mem_Ioo hq hp
  have hF1 := abs_reducedInfoDefect_le hf₀ hδ hq hp
  have hF2 := abs_reducedInfoDefect_le hf₀ hδ hp hq
  have hF3 := abs_reducedInfoDefect_le hf₀ hδ hr_q hp
  have hsym : |f₀ (1 - (1 - p) / (1 - p * q)) - f₀ ((1 - p) / (1 - p * q))| ≤ δ := by
    rw [abs_sub_comm]; exact hδ _ (one_sub_div_one_sub_mul_mem_Ioo hp hq)
  have hpq_nn : 0 ≤ (1 - p * q) ^ α :=
    Real.rpow_nonneg (by nlinarith [hp.1, hp.2, hq.1, hq.2]) α
  set A := reducedInfoDefect α f₀ q p
  set B := reducedInfoDefect α f₀ p q
  set C := reducedInfoDefect α f₀ ((1 - q) / (1 - p * q)) p
  set D := f₀ (1 - (1 - p) / (1 - p * q)) - f₀ ((1 - p) / (1 - p * q))
  have hCD : |C + D| ≤ ε + 2 * δ := by have := abs_add_le C D; linarith
  have hmul : |(1 - p * q) ^ α * (C + D)| ≤ (1 - p * q) ^ α * (ε + 2 * δ) := by
    rw [abs_mul, abs_of_nonneg hpq_nn]; exact mul_le_mul_of_nonneg_left hCD hpq_nn
  rw [show A - B + (1 - p * q) ^ α * (C + f₀ (1 - (1 - p) / (1 - p * q)) -
      f₀ ((1 - p) / (1 - p * q))) = (A - B) + (1 - p * q) ^ α * (C + D) by dsimp [D]; ring]
  have htri1 := abs_add_le (A - B) ((1 - p * q) ^ α * (C + D))
  have htri2 := abs_sub A B
  linarith

end ReducedDefectAndCrossIdentity

section NegativeParameterStability

private lemma nhdsWithin_Ioi_zero_neBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]; simp

private lemma tendsto_mul_const_nhdsWithin_Ioi_zero {v : ℝ} (hv : 0 < v) :
    Tendsto (fun t : ℝ ↦ t * v) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ t * v) := by fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ t * v) (nhds 0) (nhds 0) := by simpa using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hv

private lemma tendsto_rpow_neg_mul_const_nhdsWithin_zero {α : ℝ} (hα : α < 0) (c : ℝ) :
    Tendsto (fun t : ℝ ↦ c * t ^ (-α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hneg : 0 < -α := neg_pos.mpr hα
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (-α)) (nhds 0) (nhds ((0 : ℝ) ^ (-α))) :=
    tendsto_id.rpow_const (Or.inr hneg.le)
  rw [Real.zero_rpow hneg.ne'] at h0
  simpa only [mul_zero] using ((tendsto_const_nhds (x := c)).mul h0).mono_left nhdsWithin_le_nhds

/-- For $\alpha < 0$, $\varepsilon \ge 0$, any $\varepsilon$-approximate solution $f$ on $D_2$, and
any $u > 0$, the homogeneous skew satisfies the right-hand limit identity
$$\lim_{t \to 0^+} t^{-\alpha}\big(g(t u) - g(t)\big) = g(u).$$ -/
theorem tendsto_rpow_neg_mul_homogeneousSkew_sub {α ε : ℝ} (hα : α < 0) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : IsApproxParametricInfoSolution α ε f) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t : ℝ ↦ t ^ (-α) * (homogeneousSkew α f (t * u) - homogeneousSkew α f t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (homogeneousSkew α f u)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_mul_const_nhdsWithin_zero hα (3 * ε))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.norm_eq_abs]
  have hswap := abs_symmetrizedInfoLift_sub_swap_le hf (mul_pos ht hu) (mul_pos ht zero_lt_one)
  rw [symmetrizedInfoLift_apply, symmetrizedInfoLift_apply,
    homogeneousInfoLift_smul α f ht hu zero_lt_one,
    homogeneousInfoLift_smul α f ht zero_lt_one hu, mul_one] at hswap
  have ht_neg_pos : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht (-α)
  have hmul := mul_le_mul_of_nonneg_left hswap ht_neg_pos.le
  have habs :
      t ^ (-α) * |t ^ α * homogeneousInfoLift α f u 1 + homogeneousSkew α f t -
          (t ^ α * homogeneousInfoLift α f 1 u + homogeneousSkew α f (t * u))| =
        |t ^ (-α) * (t ^ α * homogeneousInfoLift α f u 1 + homogeneousSkew α f t -
          (t ^ α * homogeneousInfoLift α f 1 u + homogeneousSkew α f (t * u)))| := by
    rw [abs_mul, abs_of_pos ht_neg_pos]
  have hcancel : t ^ (-α) * t ^ α = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hinside :
      t ^ (-α) * (t ^ α * homogeneousInfoLift α f u 1 + homogeneousSkew α f t -
          (t ^ α * homogeneousInfoLift α f 1 u + homogeneousSkew α f (t * u))) =
        -(t ^ (-α) * (homogeneousSkew α f (t * u) - homogeneousSkew α f t) -
          homogeneousSkew α f u) := by
    rw [homogeneousSkew_apply α f u]
    linear_combination (homogeneousInfoLift α f u 1 - homogeneousInfoLift α f 1 u) * hcancel
  rw [habs, hinside, abs_neg] at hmul
  have hpow_le_one : (t * u + t + 1) ^ α ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [ht, hu]) hα.le
  have hcoef_nn : 0 ≤ 3 * ε * t ^ (-α) := mul_nonneg (by linarith) ht_neg_pos.le
  have hrhs_le : t ^ (-α) * (3 * ε * (t * u + t + 1) ^ α) ≤ 3 * ε * t ^ (-α) := by
    calc
      t ^ (-α) * (3 * ε * (t * u + t + 1) ^ α)
        = (3 * ε * t ^ (-α)) * (t * u + t + 1) ^ α := by ring
      _ ≤ (3 * ε * t ^ (-α)) * 1 := mul_le_mul_of_nonneg_left hpow_le_one hcoef_nn
      _ = 3 * ε * t ^ (-α) := mul_one _
  exact hmul.trans hrhs_le

/-- For $\alpha < 0$ and $\varepsilon \ge 0$, the homogeneous skew of any $\varepsilon$-approximate
solution $f$ on $D_2$ has the exact form $g(u) = c(u^\alpha - 1)$ on $(0, \infty)$ for some real
constant $c \in \mathbb{R}$. -/
theorem exists_homogeneousSkew_eq_of_neg {α ε : ℝ} (hα : α < 0) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : IsApproxParametricInfoSolution α ε f) :
    ∃ c : ℝ, ∀ ⦃u : ℝ⦄, 0 < u → homogeneousSkew α f u = c * (u ^ α - 1) := by
  have hg_mul : ∀ {u v : ℝ}, 0 < u → 0 < v →
      homogeneousSkew α f (u * v) = homogeneousSkew α f u * v ^ α + homogeneousSkew α f v := by
    intro u v hu hv
    have hlim_uv := tendsto_rpow_neg_mul_homogeneousSkew_sub hα hε hf (mul_pos hu hv)
    have hlim_u := (tendsto_rpow_neg_mul_homogeneousSkew_sub hα hε hf hu).comp
      (tendsto_mul_const_nhdsWithin_Ioi_zero hv)
    have hlim_v := tendsto_rpow_neg_mul_homogeneousSkew_sub hα hε hf hv
    have hcomb := (hlim_u.mul_const (v ^ α)).add hlim_v
    have hev :
        (fun t : ℝ ↦
            ((t * v) ^ (-α) * (homogeneousSkew α f (t * v * u) - homogeneousSkew α f (t * v))) *
              v ^ α +
              t ^ (-α) * (homogeneousSkew α f (t * v) - homogeneousSkew α f t))
          =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun t : ℝ ↦
            t ^ (-α) * (homogeneousSkew α f (t * (u * v)) - homogeneousSkew α f t)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hv_cancel : (t * v) ^ (-α) * v ^ α = t ^ (-α) := by
        rw [Real.mul_rpow ht.le hv.le, mul_assoc, ← Real.rpow_add hv, neg_add_cancel,
          Real.rpow_zero, mul_one]
      have hcomm : t * v * u = t * (u * v) := by ring
      rw [hcomm]
      linear_combination
        (homogeneousSkew α f (t * (u * v)) - homogeneousSkew α f (t * v)) * hv_cancel
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_zero_neBot
    exact tendsto_nhds_unique hlim_uv (hcomb.congr' hev)
  have h2_ne : (2 : ℝ) ^ α - 1 ≠ 0 := by
    have hlt : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα
    linarith
  refine ⟨homogeneousSkew α f 2 / ((2 : ℝ) ^ α - 1), fun u hu ↦ ?_⟩
  have h1 := hg_mul hu zero_lt_two
  have h2 := hg_mul zero_lt_two hu
  rw [mul_comm u 2] at h1
  have hrel : homogeneousSkew α f u * ((2 : ℝ) ^ α - 1) =
      homogeneousSkew α f 2 * (u ^ α - 1) := by
    linarith
  field_simp [h2_ne]
  linarith [hrel]

/-- For every $\alpha < 0$, the negative-parameter error factor satisfies the strict bound
$$\frac{8 + 6 \cdot 2^\alpha + 2^{-\alpha}}{2^{1 - \alpha} - 1} < 15.$$ -/
theorem negParamErrorFactor_lt_fifteen {α : ℝ} (hα : α < 0) :
    (8 + 6 * (2 : ℝ) ^ α + (2 : ℝ) ^ (-α)) / ((2 : ℝ) ^ (1 - α) - 1) < 15 := by
  set t : ℝ := (2 : ℝ) ^ (-α)
  have ht_gt_one : 1 < t := Real.one_lt_rpow one_lt_two (neg_pos.mpr hα)
  have ht_pos : 0 < t := by linarith
  have h2α : (2 : ℝ) ^ α = t⁻¹ := by
    dsimp [t]
    rw [Real.rpow_neg zero_le_two α, inv_inv]
  have h21α : (2 : ℝ) ^ (1 - α) = 2 * t := by
    dsimp [t]
    rw [sub_eq_add_neg, Real.rpow_add zero_lt_two 1 (-α), Real.rpow_one]
  rw [h2α, h21α, div_lt_iff₀ (by linarith)]
  have hquad : 0 < (t - 1) * (29 * t + 6) := mul_pos (by linarith) (by linarith)
  have hident :
      (15 * (2 * t - 1) - (8 + 6 * t⁻¹ + t)) * t = (t - 1) * (29 * t + 6) := by
    field_simp [ht_pos.ne']
    ring
  nlinarith [hquad]

/-- The supremum of $(8 + 6 \cdot 2^\alpha + 2^{-\alpha}) / (2^{1 - \alpha} - 1)$ over all negative
parameters $\alpha < 0$ equals $15$. -/
theorem sSup_negParamErrorFactor :
    sSup ((fun α : ℝ ↦
      (8 + 6 * (2 : ℝ) ^ α + (2 : ℝ) ^ (-α)) / ((2 : ℝ) ^ (1 - α) - 1)) '' Set.Iio 0) = 15 := by
  let φ : ℝ → ℝ := fun α ↦
    (8 + 6 * (2 : ℝ) ^ α + (2 : ℝ) ^ (-α)) / ((2 : ℝ) ^ (1 - α) - 1)
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨φ (-1), -1, by norm_num, rfl⟩ ?_ ?_
  · rintro _ ⟨α, hα, rfl⟩
    exact (negParamErrorFactor_lt_fifteen hα).le
  · intro w hw
    have hcont_num : ContinuousAt (fun α : ℝ ↦ 8 + 6 * (2 : ℝ) ^ α + (2 : ℝ) ^ (-α)) 0 := by
      have h1 : ContinuousAt (fun α : ℝ ↦ (2 : ℝ) ^ α) 0 := Real.continuousAt_const_rpow two_ne_zero
      have h2 : ContinuousAt (fun α : ℝ ↦ (2 : ℝ) ^ (-α)) 0 :=
        (Real.continuousAt_const_rpow two_ne_zero).comp continuous_neg.continuousAt
      exact (continuousAt_const.add (continuousAt_const.mul h1)).add h2
    have hcont_den : ContinuousAt (fun α : ℝ ↦ (2 : ℝ) ^ (1 - α) - 1) 0 := by
      have hsub : Continuous (fun α : ℝ ↦ 1 - α) := by fun_prop
      have h1 : ContinuousAt (fun α : ℝ ↦ (2 : ℝ) ^ (1 - α)) 0 :=
        (Real.continuousAt_const_rpow two_ne_zero).comp hsub.continuousAt
      exact h1.sub continuousAt_const
    have hden0 : (2 : ℝ) ^ (1 - (0 : ℝ)) - 1 ≠ 0 := by norm_num
    have hcont : ContinuousAt φ 0 := hcont_num.div hcont_den hden0
    have hφ0 : φ 0 = 15 := by
      dsimp [φ]
      norm_num
    rw [← hφ0] at hw
    have hev : ∀ᶠ α : ℝ in nhds 0, w < φ α :=
      hcont.eventually (Ioi_mem_nhds hw)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
    have hmem : -δ / 2 ∈ Set.Iio (0 : ℝ) := Set.mem_Iio.mpr (by linarith)
    refine ⟨φ (-δ / 2), ⟨-δ / 2, hmem, rfl⟩, hδ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith

/-- Sharp negative-parameter Hyers–Ulam stability bound: for $\alpha < 0$, $\varepsilon \ge 0$, and
any $f : \mathbb{R} \to \mathbb{R}$ satisfying `IsApproxParametricInfoSolution α ε f`, there exist
$a, b \in \mathbb{R}$ such that for every $x \in (0, 1)$,
$$|f(x) - (a x^\alpha + b (1 - x)^\alpha - b)|
  \le \frac{8 + 6 \cdot 2^\alpha + 2^{-\alpha}}{2^{1 - \alpha} - 1} \, \varepsilon.$$ -/
theorem exists_parametricInfoModel_abs_sub_le_sharp_of_neg {α ε : ℝ} (hα : α < 0) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : IsApproxParametricInfoSolution α ε f) :
    ∃ a b : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |f x - (a * x ^ α + b * (1 - x) ^ α - b)| ≤
        (8 + 6 * (2 : ℝ) ^ α + (2 : ℝ) ^ (-α)) / ((2 : ℝ) ^ (1 - α) - 1) * ε := by
  obtain ⟨c, hc⟩ := exists_homogeneousSkew_eq_of_neg hα hε hf
  let f₀ : ℝ → ℝ := fun x ↦ f x - c * ((1 - x) ^ α - 1)
  have hf₀ : IsApproxParametricInfoSolution α ε f₀ :=
    hf.sub_of_isParametricInfoSolution
      ((isParametricInfoSolution_one_sub_rpow_sub_one α).const_mul c)
  have hδ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f₀ x - f₀ (1 - x)| ≤ 3 * (2 : ℝ) ^ α * ε := by
    intro x hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hG := abs_symmetrizedInfoLift_sub_swap_le hf hx1 hx.1
    rw [symmetrizedInfoLift_apply, symmetrizedInfoLift_apply,
      homogeneousInfoLift_one_sub, homogeneousInfoLift_self_one_sub,
      hc hx.1, hc hx1, show 1 - x + x + 1 = (2 : ℝ) by ring] at hG
    have heq : f₀ x - f₀ (1 - x) =
        f x + c * (x ^ α - 1) - (f (1 - x) + c * ((1 - x) ^ α - 1)) := by
      dsimp [f₀]; rw [show 1 - (1 - x) = x by ring]; ring
    rw [heq]; linarith
  have hden_pos : 0 < (2 : ℝ) ^ (1 - α) - 1 := by
    have hgt : 1 < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow one_lt_two (by linarith)
    linarith
  let a : ℝ := f₀ (1 / 2) / ((2 : ℝ) ^ (1 - α) - 1)
  let b : ℝ := a + c
  refine ⟨a, b, fun x hx ↦ ?_⟩
  have hcross := abs_reducedInfoDefect_cross_le hf₀ hδ hx (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  have hhalf_pow : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
    rw [one_div, Real.inv_rpow zero_le_two α, Real.rpow_neg zero_le_two α]
  have hq_den : (1 / 2 : ℝ) ^ α + (1 - (1 / 2 : ℝ)) ^ α - 1 = (2 : ℝ) ^ (1 - α) - 1 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hhalf_pow, ← two_mul,
      sub_eq_add_neg (1 : ℝ) α, Real.rpow_add zero_lt_two 1 (-α), Real.rpow_one]
  rw [hq_den] at hcross
  have hxpq_le : (1 - x * (1 / 2 : ℝ)) ^ α ≤ (2 : ℝ) ^ (-α) := by
    rw [← hhalf_pow]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.2]) hα.le
  have _ : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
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
  simpa only [div_mul_eq_mul_div] using hdiv

/-- Negative-parameter Hyers–Ulam stability with uniform constant $15$: for $\alpha < 0$,
$\varepsilon \ge 0$, and any $f : \mathbb{R} \to \mathbb{R}$ satisfying
`IsApproxParametricInfoSolution α ε f`, there exist $a, b \in \mathbb{R}$ such that
$$|f(x) - (a x^\alpha + b (1 - x)^\alpha - b)| \le 15 \varepsilon$$
for all $x \in (0, 1)$. -/
theorem exists_parametricInfoModel_abs_sub_le_of_neg {α ε : ℝ} (hα : α < 0) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : IsApproxParametricInfoSolution α ε f) :
    ∃ a b : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |f x - (a * x ^ α + b * (1 - x) ^ α - b)| ≤ 15 * ε := by
  obtain ⟨a, b, hab⟩ := exists_parametricInfoModel_abs_sub_le_sharp_of_neg hα hε hf
  refine ⟨a, b, fun x hx ↦ (hab x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (negParamErrorFactor_lt_fifteen hα).le hε

/-- Hyperstability consequence for negative parameters: when $\alpha < 0$, every function $f$
satisfying `IsApproxParametricInfoSolution α ε f` is in fact an exact solution on $D_2$, showing
that the hypothesis $\alpha \ge 0$ in `exists_strict_isApproxParametricInfoSolution` is sharp. -/
theorem isParametricInfoSolution_of_isApproxParametricInfoSolution_of_neg {α ε : ℝ}
    (hα : α < 0) {f : ℝ → ℝ} (hf : IsApproxParametricInfoSolution α ε f) :
    IsParametricInfoSolution α f := by
  have hε : 0 ≤ ε := nonneg_of_isApproxParametricInfoSolution hf
  obtain ⟨a, b, hab⟩ := exists_parametricInfoModel_abs_sub_le_of_neg hα hε hf
  let h : ℝ → ℝ := f - parametricInfoModel α a b
  have hh_approx : IsApproxParametricInfoSolution α ε h :=
    hf.sub_of_isParametricInfoSolution (isParametricInfoSolution_parametricInfoModel α a b)
  have hh_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |h u| ≤ 15 * ε := fun u hu ↦ by
    simpa [h, parametricInfoModel_apply] using hab u hu
  have hh_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, h t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < |h t| := abs_pos.mpr hne
    let B : ℝ := (31 + 15 * (2 : ℝ) ^ (-α)) * ε
    have h2_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos zero_lt_two (-α)
    let M : ℝ := max ((2 : ℝ) ^ (-α) + 1) ((B + 1) / |h t|)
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
    have hineq := hh_approx.abs_le_of_mem_openTriangle htri
    rw [show 1 - (1 - δ) = δ by ring, mul_div_cancel_right₀ t hδ_pos.ne'] at hineq
    have hu2 : t * δ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨mul_pos ht.1 hδ_pos, by nlinarith [ht.2, hδ_lt_half]⟩
    have hb1 := hh_bdd (1 - δ) ⟨by linarith, by linarith⟩
    have hb2 := hh_bdd _ hu2
    have hb3 := hh_bdd _ (div_one_sub_snd_mem_Ioo_of_mem_openTriangle htri)
    have h1y_pow : (1 - t * δ) ^ α ≤ (2 : ℝ) ^ (-α) := by
      rw [← show (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) by
        rw [one_div, Real.inv_rpow zero_le_two α, Real.rpow_neg zero_le_two α]]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith [ht.2, hδ_lt_half]) hα.le
    have h1y_nn : 0 ≤ (1 - t * δ) ^ α := Real.rpow_nonneg (by linarith [hu2.2]) α
    have hb3_mul :
        |(1 - t * δ) ^ α * h ((1 - δ) / (1 - t * δ))| ≤ (2 : ℝ) ^ (-α) * (15 * ε) := by
      rw [abs_mul, abs_of_nonneg h1y_nn]
      exact mul_le_mul h1y_pow hb3 (abs_nonneg _) h2_pos.le
    have hδ_pow_eq : δ ^ α = M := by
      dsimp [δ]; rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hα.ne, Real.rpow_one]
    have hM_mul_le : M * |h t| ≤ B := by
      have hterm : |δ ^ α * h t| = M * |h t| := by rw [abs_mul, hδ_pow_eq, abs_of_pos hM_pos]
      set X := h (1 - δ); set Y := δ ^ α * h t
      set Z := h (t * δ); set W := (1 - t * δ) ^ α * h ((1 - δ) / (1 - t * δ))
      have ht1 := abs_add_le ((X + Y - Z - W) - X + Z) W
      have ht2 := abs_add_le ((X + Y - Z - W) - X) Z
      have ht3 := abs_sub (X + Y - Z - W) X
      rw [← show Y = (X + Y - Z - W) - X + Z + W by ring] at ht1
      dsimp [B]; linarith
    have hcontra : B + 1 ≤ M * |h t| := (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith
  refine isParametricInfoSolution_of_eq_parametricInfoModel (c := a) (d := b) fun x hx ↦ ?_
  have hz := hh_zero x hx
  simp only [h, Pi.sub_apply, sub_eq_zero] at hz; exact hz

/-- Sharpness of $\alpha \ge 0$ in `exists_strict_isApproxParametricInfoSolution`: for every
$\alpha < 0$ and $\varepsilon \in \mathbb{R}$, no function can satisfy
`IsApproxParametricInfoSolution α ε` without already being an exact solution on $D_2$. -/
theorem not_exists_strict_isApproxParametricInfoSolution_of_neg {α ε : ℝ} (hα : α < 0) :
    ¬ ∃ f : ℝ → ℝ, IsApproxParametricInfoSolution α ε f ∧ ¬ IsParametricInfoSolution α f := by
  rintro ⟨f, hf, hnot⟩
  exact hnot (isParametricInfoSolution_of_isApproxParametricInfoSolution_of_neg hα hf)

end NegativeParameterStability

end Papers.arxiv_1307_0656

end
