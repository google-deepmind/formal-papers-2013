module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Fechner and Eszter Gselmann,
   "General and alien solutions of a functional equation and of a functional inequality",
   arXiv:1307.0653v1, https://arxiv.org/abs/1307.0653v1. Original paper copyright (c) 2013
   Włodzimierz Fechner and Eszter Gselmann, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_1307_0653.Preliminaries

/-!
# Solutions and Alienation Collapse for the Real Functional Inequality

This module formalizes Section 4 of Włodzimierz Fechner and Eszter Gselmann,
*General and alien solutions of a functional equation and of a functional inequality*,
`arXiv:1307.0653v1`.

It studies real solutions $f, g \colon \mathbb{R} \to \mathbb{R}$ of the functional inequality
$$g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$$
under the parity and dyadic homogeneity hypotheses that $f$ is odd and $f(2x) = 2f(x)$ for all
$x \in \mathbb{R}$. Applying the dyadic Cauchy-difference decomposition corollaries from Section 2
to the symmetric kernel $\phi(x, y) = x f(y) + y f(x)$ shows that $f$ is necessarily additive and
$g(x) = x f(x) - A(x)$ for a subadditive remainder $A \colon \mathbb{R} \to \mathbb{R}$. Under the
additional asymptotic dyadic nonnegativity condition $g(x / 2^k) + g(-(x / 2^k)) \ge 0$ for
sufficiently large $k \in \mathbb{N}$, the remainder $A$ is additive. Finally, we establish the
collapse of the alienation effect for this inequality to the trivial case $f = 0$ and provide
concrete non-degenerate real witnesses demonstrating joint satisfiability and sharpness of the
dyadic lower-bound condition.

## Main declarations

- `Papers.arxiv_1307_0653.isAdditiveMap_and_exists_subadditive_of_isFuncIneqSolution`:
  additivity of $f$ and subadditive-remainder representation $g(x) = x f(x) - A(x)$ for solutions
  of $g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$ with $f$ odd and $f(2x) = 2f(x)$.
- `Papers.arxiv_1307_0653.isAdditiveMap_remainder_of_isFuncIneqSolution`,
  `Papers.arxiv_1307_0653.isAdditiveMap_and_exists_additive_of_isFuncIneqSolution`:
  additivity of the remainder $A$ (and existential additive-remainder decomposition) under the
  eventual dyadic nonnegativity condition $g(x / 2^k) + g(-(x / 2^k)) \ge 0$.
- `Papers.arxiv_1307_0653.eq_zero_of_odd_of_mul_add_mul_nonpos`,
  `Papers.arxiv_1307_0653.eq_zero_of_isFuncIneqSolution_alienation`,
  `Papers.arxiv_1307_0653.isFuncIneqSolution_alienation_iff`:
  vanishing of $f$ when $f$ is odd and $x f(y) + y f(x) \le 0$, and equivalence between the
  alienation inequalities under the Section 4 assumptions and $f = 0$ with superadditive $g$.
- `Papers.arxiv_1307_0653.thm_4_1_nontrivial_subadditive_witness`,
  `Papers.arxiv_1307_0653.thm_4_2_nontrivial_additive_witness`:
  concrete non-degenerate solutions $f(x) = x$, $g(x) = x^2 - |x|$ and $f(x) = x$,
  $g(x) = x^2 - 3x$ on $\mathbb{R}$ witnessing joint hypothesis satisfiability and sharpness.

## Source correspondence

- Section 4 (`main.tex`, lines 557–605):
  - Theorem 4.1 (`\label{p}`, lines 561–582):
    `Papers.arxiv_1307_0653.isAdditiveMap_and_exists_subadditive_of_isFuncIneqSolution`.
  - Theorem 4.2 (unlabelled, lines 586–594):
    `Papers.arxiv_1307_0653.isAdditiveMap_remainder_of_isFuncIneqSolution`,
    `Papers.arxiv_1307_0653.isAdditiveMap_and_exists_additive_of_isFuncIneqSolution`.
  - Remark 4.1 (lines 596–604):
    `Papers.arxiv_1307_0653.eq_zero_of_odd_of_mul_add_mul_nonpos`,
    `Papers.arxiv_1307_0653.eq_zero_of_isFuncIneqSolution_alienation`,
    `Papers.arxiv_1307_0653.isFuncIneqSolution_alienation_iff`.
  - Intended-domain non-vacuity and sharpness benchmarks:
    `Papers.arxiv_1307_0653.thm_4_1_nontrivial_subadditive_witness`,
    `Papers.arxiv_1307_0653.thm_4_2_nontrivial_additive_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1307_0653

section KernelHelpers

private def symMulMap (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * f p.2 + p.2 * f p.1

private lemma symMulMap_neg_right {f : ℝ → ℝ} (hodd : Function.Odd f) (x y : ℝ) :
    symMulMap f (x, -y) = -symMulMap f (x, y) := by
  dsimp only [symMulMap]
  rw [hodd.eq y]
  ring

private lemma symMulMap_neg_left {f : ℝ → ℝ} (hodd : Function.Odd f) (x y : ℝ) :
    symMulMap f (-x, y) = -symMulMap f (x, y) := by
  dsimp only [symMulMap]
  rw [hodd.eq x]
  ring

private lemma symMulMap_neg_neg {f : ℝ → ℝ} (hodd : Function.Odd f) (x y : ℝ) :
    symMulMap f (-x, -y) = symMulMap f (x, y) := by
  rw [symMulMap_neg_right hodd, symMulMap_neg_left hodd, neg_neg]

private lemma symMulMap_two_mul {f : ℝ → ℝ} (htwo : ∀ x : ℝ, f (2 * x) = 2 * f x) (x y : ℝ) :
    symMulMap f (2 * x, 2 * y) = 4 * symMulMap f (x, y) := by
  dsimp only [symMulMap]
  rw [htwo x, htwo y]
  ring

private lemma symMulMap_two_pow_nsmul {f : ℝ → ℝ} (htwo : ∀ x : ℝ, f (2 * x) = 2 * f x)
    (n : ℕ) (x y : ℝ) :
    (1 / (4 : ℝ) ^ n) * symMulMap f ((2 ^ n) • x, (2 ^ n) • y) = symMulMap f (x, y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have hnsmul : ∀ z : ℝ, ((2 ^ (n + 1) : ℕ) • z) = (2 ^ n : ℕ) • (2 * z) := fun z ↦ by
      rw [nsmul_eq_mul, nsmul_eq_mul, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    rw [hnsmul x, hnsmul y]
    have hpow : (1 / (4 : ℝ) ^ (n + 1)) * symMulMap f ((2 ^ n) • (2 * x), (2 ^ n) • (2 * y)) =
        (1 / 4 : ℝ) * ((1 / (4 : ℝ) ^ n) *
          symMulMap f ((2 ^ n) • (2 * x), (2 ^ n) • (2 * y))) := by
      rw [pow_succ]
      ring
    rw [hpow, ih (2 * x) (2 * y), symMulMap_two_mul htwo x y]
    ring

end KernelHelpers

section MainTheorems

/-- If $f, g \colon \mathbb{R} \to \mathbb{R}$ satisfy
$g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$ for all $x, y \in \mathbb{R}$, $f$ is odd, and
$f(2x) = 2f(x)$ for all $x \in \mathbb{R}$, then $f$ is additive and there exists a subadditive
map $A \colon \mathbb{R} \to \mathbb{R}$ such that $g(x) = x f(x) - A(x)$ for all
$x \in \mathbb{R}$. -/
theorem isAdditiveMap_and_exists_subadditive_of_isFuncIneqSolution {f g : ℝ → ℝ}
    (hineq : IsFuncIneqSolution f g) (hodd : Function.Odd f)
    (htwo : ∀ x : ℝ, f (2 * x) = 2 * f x) :
    IsAdditiveMap f ∧ ∃ A : ℝ → ℝ, Subadditive A ∧ ∀ x : ℝ, g x = x * f x - A x := by
  have hmain : ∀ x y : ℝ, symMulMap f (x, y) ≤ g (x + y) - g x - g y :=
    isFuncIneqSolution_iff.mp hineq
  have hNP : ∀ x y : ℝ, -symMulMap f (x, y) ≤ symMulMap f (x, -y) := fun x y ↦
    le_of_eq (symMulMap_neg_right hodd x y).symm
  have hconst_seq : ∀ x y : ℝ,
      (fun n : ℕ ↦
        (((1 / (4 : ℝ) ^ n) * symMulMap f ((2 ^ n) • x, (2 ^ n) • y) : ℝ) : EReal)) =
        fun _ ↦ ((symMulMap f (x, y) : ℝ) : EReal) := fun x y ↦ by
    ext n
    rw [symMulMap_two_pow_nsmul htwo n x y]
  have hlim_sup : ∀ x : ℝ, Filter.limsup
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * symMulMap f ((2 ^ n) • x, (2 ^ n) • x) : ℝ) : EReal))
      Filter.atTop < ⊤ := fun x ↦ by
    rw [hconst_seq x x, Filter.limsup_const]
    exact EReal.coe_lt_top _
  have hlim_inf : ∀ x y : ℝ, ((symMulMap f (x, y) : ℝ) : EReal) ≤ Filter.liminf
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * symMulMap f ((2 ^ n) • x, (2 ^ n) • y) : ℝ) : EReal))
      Filter.atTop := fun x y ↦ by
    rw [hconst_seq x y, Filter.liminf_const]
  obtain ⟨⟨A, hA_sub, hgA⟩, hbi, _⟩ :=
    exists_subadditive_and_biadditive_of_ineq hmain hNP hlim_sup hlim_inf
      (symMulMap_neg_neg hodd)
  have hf_add : IsAdditiveMap f := by
    rw [isAdditiveMap_iff]
    intro y z
    have hbi_right := hbi.map_add_right 1 y z
    dsimp only [symMulMap] at hbi_right
    linarith
  refine ⟨hf_add, A, hA_sub, fun x ↦ ?_⟩
  have hdiag : (1 / 2 : ℝ) * symMulMap f (x, x) = x * f x := by
    dsimp only [symMulMap]
    ring
  rw [hgA x, hdiag]

/-- Suppose $f, g \colon \mathbb{R} \to \mathbb{R}$ satisfy
$g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$ for all $x, y \in \mathbb{R}$, $f$ is odd,
$f(2x) = 2f(x)$ for all $x \in \mathbb{R}$, and for every $x \in \mathbb{R}$ there exists
$k_0 \in \mathbb{N}$ such that $g(x / 2^k) + g(-x / 2^k) \ge 0$ for all $k \ge k_0$. Then any
map $A \colon \mathbb{R} \to \mathbb{R}$ satisfying $g(x) = x f(x) - A(x)$ for all
$x \in \mathbb{R}$ is additive. -/
theorem isAdditiveMap_remainder_of_isFuncIneqSolution {f g A : ℝ → ℝ}
    (hineq : IsFuncIneqSolution f g) (hodd : Function.Odd f)
    (htwo : ∀ x : ℝ, f (2 * x) = 2 * f x)
    (hdyadic : ∀ x : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      0 ≤ g (x / (2 : ℝ) ^ k) + g (-x / (2 : ℝ) ^ k))
    (hA : ∀ x : ℝ, g x = x * f x - A x) :
    IsAdditiveMap A := by
  obtain ⟨_, _, a, ha_add, hga⟩ :=
    Real.exists_additive_and_biadditive_of_cauchyDiff_ge
      (isFuncIneqSolution_iff_cauchyDiff.mp hineq)
      (fun x y ↦ le_of_eq (symMulMap_neg_right hodd x y).symm)
      (fun x ↦ le_of_eq (symMulMap_two_mul htwo x x))
      hdyadic
  have hA_eq : ∀ x : ℝ, A x = -a x := fun x ↦ by
    have hx := hga x
    have hxA := hA x
    dsimp only [symMulMap] at hx
    linarith
  rw [isAdditiveMap_iff]
  intro x y
  have ha_xy : a (x + y) = a x + a y := by
    exact ha_add x y
  rw [hA_eq (x + y), hA_eq x, hA_eq y, ha_xy]
  ring

/-- If $f, g \colon \mathbb{R} \to \mathbb{R}$ satisfy
$g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$ for all $x, y \in \mathbb{R}$, $f$ is odd,
$f(2x) = 2f(x)$ for all $x \in \mathbb{R}$, and for every $x \in \mathbb{R}$ there exists
$k_0 \in \mathbb{N}$ such that $g(x / 2^k) + g(-(x / 2^k)) \ge 0$ for all $k \ge k_0$, then $f$
is additive and there exists an additive map $A \colon \mathbb{R} \to \mathbb{R}$ such that
$g(x) = x f(x) - A(x)$ for all $x \in \mathbb{R}$. -/
theorem isAdditiveMap_and_exists_additive_of_isFuncIneqSolution {f g : ℝ → ℝ}
    (hineq : IsFuncIneqSolution f g) (hodd : Function.Odd f)
    (htwo : ∀ x : ℝ, f (2 * x) = 2 * f x)
    (hdyadic : ∀ x : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      0 ≤ g (x / (2 : ℝ) ^ k) + g (-(x / (2 : ℝ) ^ k))) :
    IsAdditiveMap f ∧ ∃ A : ℝ → ℝ, IsAdditiveMap A ∧ ∀ x : ℝ, g x = x * f x - A x := by
  obtain ⟨hf_add, A, _, hA⟩ :=
    isAdditiveMap_and_exists_subadditive_of_isFuncIneqSolution hineq hodd htwo
  have hdyadic' : ∀ x : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      0 ≤ g (x / (2 : ℝ) ^ k) + g (-x / (2 : ℝ) ^ k) := fun x ↦ by
    obtain ⟨k₀, hk₀⟩ := hdyadic x
    exact ⟨k₀, fun k hk ↦ by simpa only [neg_div] using hk₀ k hk⟩
  exact ⟨hf_add, A, isAdditiveMap_remainder_of_isFuncIneqSolution hineq hodd htwo hdyadic' hA, hA⟩

end MainTheorems

section AlienationCollapse

/-- If $f \colon \mathbb{R} \to \mathbb{R}$ is odd and satisfies $x f(y) + y f(x) \le 0$ for all
$x, y \in \mathbb{R}$, then $f(x) = -f(1) x$ for all $x \in \mathbb{R}$, $f(1) = 0$, and $f = 0$. -/
theorem eq_zero_of_odd_of_mul_add_mul_nonpos {f : ℝ → ℝ}
    (hodd : Function.Odd f) (hnonpos : ∀ x y : ℝ, x * f y + y * f x ≤ 0) :
    (∀ x : ℝ, f x = -f 1 * x) ∧ f 1 = 0 ∧ f = 0 := by
  have hle : ∀ x : ℝ, f x ≤ -f 1 * x := fun x ↦ by
    linarith [hnonpos x 1]
  have hlin : ∀ x : ℝ, f x = -f 1 * x := fun x ↦ by
    have hneg := hle (-x)
    rw [hodd.eq x] at hneg
    linarith [hle x]
  have hf1 : f 1 = 0 := by
    linarith [hlin 1]
  refine ⟨hlin, hf1, ?_⟩
  ext x
  rw [Pi.zero_apply, hlin x, hf1, neg_zero, zero_mul]

/-- Under the hypotheses that $f, g \colon \mathbb{R} \to \mathbb{R}$ satisfy
$g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$, $f$ is odd, and $f(2x) = 2f(x)$ for all
$x \in \mathbb{R}$, if the alienation inequalities $g(x + y) - g(x) - g(y) \ge 0$ and
$x f(y) + y f(x) \le 0$ hold for all $x, y \in \mathbb{R}$, then $f = 0$. -/
theorem eq_zero_of_isFuncIneqSolution_alienation {f g : ℝ → ℝ}
    (hineq : IsFuncIneqSolution f g) (hodd : Function.Odd f)
    (htwo : ∀ x : ℝ, f (2 * x) = 2 * f x)
    (halien : (∀ x y : ℝ, 0 ≤ g (x + y) - g x - g y) ∧
      (∀ x y : ℝ, x * f y + y * f x ≤ 0)) :
    f = 0 := by
  obtain ⟨hf_add, -⟩ :=
    isAdditiveMap_and_exists_subadditive_of_isFuncIneqSolution hineq hodd htwo
  have hf_odd : Function.Odd f := fun x ↦ hf_add.map_neg x
  exact (eq_zero_of_odd_of_mul_add_mul_nonpos hf_odd halien.2).2.2

/-- Characterization of alienated solutions of the real functional inequality: a pair
$f, g \colon \mathbb{R} \to \mathbb{R}$ satisfies $g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$,
oddness of $f$, $f(2x) = 2f(x)$, and both alienation inequalities
$g(x + y) - g(x) - g(y) \ge 0$ and $x f(y) + y f(x) \le 0$ if and only if $f = 0$ and $g$ is
superadditive. -/
theorem isFuncIneqSolution_alienation_iff {f g : ℝ → ℝ} :
    (IsFuncIneqSolution f g ∧ Function.Odd f ∧ (∀ x : ℝ, f (2 * x) = 2 * f x) ∧
      (∀ x y : ℝ, 0 ≤ g (x + y) - g x - g y) ∧
      (∀ x y : ℝ, x * f y + y * f x ≤ 0)) ↔
      f = 0 ∧ ∀ x y : ℝ, 0 ≤ g (x + y) - g x - g y := by
  constructor
  · rintro ⟨hineq, hodd, htwo, hg_super, hf_nonpos⟩
    exact ⟨eq_zero_of_isFuncIneqSolution_alienation hineq hodd htwo ⟨hg_super, hf_nonpos⟩,
      hg_super⟩
  · rintro ⟨rfl, hg_super⟩
    refine ⟨isFuncIneqSolution_iff.mpr fun x y ↦ ?_, Function.Odd.zero,
      fun _ ↦ by simp, hg_super, fun _ _ ↦ by simp⟩
    simpa using hg_super x y

end AlienationCollapse

section Witnesses

/-- Non-degenerate real witness $f(x) = x$, $g(x) = x^2 - |x|$, and $A(x) = |x|$ satisfying all
hypotheses of the subadditive-remainder decomposition with $f \ne 0$, $A$ subadditive and
non-additive, $g(x) = x f(x) - A(x)$, failure of eventual dyadic nonnegativity
$g(x / 2^k) + g(-(x / 2^k)) \ge 0$, and nonexistence of any additive remainder. -/
theorem thm_4_1_nontrivial_subadditive_witness :
    let f : ℝ → ℝ := fun x ↦ x
    let g : ℝ → ℝ := fun x ↦ x ^ 2 - |x|
    let A : ℝ → ℝ := abs
    f ≠ 0 ∧ IsFuncIneqSolution f g ∧ Function.Odd f ∧
      (∀ x : ℝ, f (2 * x) = 2 * f x) ∧
      Subadditive A ∧ ¬ IsAdditiveMap A ∧
      (∀ x : ℝ, g x = x * f x - A x) ∧
      (¬ ∀ x : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        0 ≤ g (x / (2 : ℝ) ^ k) + g (-(x / (2 : ℝ) ^ k))) ∧
      ¬ ∃ B : ℝ → ℝ, IsAdditiveMap B ∧ ∀ x : ℝ, g x = x * f x - B x := by
  have hnot_add : ¬ IsAdditiveMap (abs : ℝ → ℝ) := by
    intro had
    have h1 := isAdditiveMap_iff.mp had 1 (-1)
    norm_num at h1
  refine ⟨fun h ↦ one_ne_zero (congrFun h 1), isFuncIneqSolution_iff.mpr fun x y ↦ ?_,
    fun _ ↦ rfl, fun _ ↦ rfl, abs_add_le, hnot_add, fun x ↦ by dsimp only; ring, ?_, ?_⟩
  · linarith [abs_add_le x y]
  · intro hdyad
    obtain ⟨k₀, hk₀⟩ := hdyad 1
    have hval := hk₀ (k₀ + 1) (Nat.le_succ k₀)
    dsimp only at hval
    set t : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k₀ + 1)
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (k₀ + 1) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (k₀ + 1) := by positivity
    have ht_pos : 0 < t := div_pos zero_lt_one hden_pos
    have ht_lt : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
    rw [abs_neg, abs_of_pos ht_pos] at hval
    nlinarith
  · rintro ⟨B, hB_add, hB_eq⟩
    have hB_abs : B = abs := by
      ext x
      have hx := hB_eq x
      dsimp only at hx
      linarith
    rw [hB_abs] at hB_add
    exact hnot_add hB_add

/-- Non-degenerate real witness $f(x) = x$, $g(x) = x^2 - 3x$, and $A(x) = 3x$ satisfying all
hypotheses of the additive-remainder decomposition jointly, with $f \ne 0$, $A \ne 0$ additive,
and $g(x) = x f(x) - A(x)$ for all $x \in \mathbb{R}$. -/
theorem thm_4_2_nontrivial_additive_witness :
    let f : ℝ → ℝ := fun x ↦ x
    let g : ℝ → ℝ := fun x ↦ x ^ 2 - 3 * x
    let A : ℝ → ℝ := fun x ↦ 3 * x
    f ≠ 0 ∧ A ≠ 0 ∧ IsFuncIneqSolution f g ∧ Function.Odd f ∧
      (∀ x : ℝ, f (2 * x) = 2 * f x) ∧
      (∀ x : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        0 ≤ g (x / (2 : ℝ) ^ k) + g (-(x / (2 : ℝ) ^ k))) ∧
      IsAdditiveMap A ∧ ∀ x : ℝ, g x = x * f x - A x := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 1), ?_,
    isFuncIneqSolution_iff.mpr fun x y ↦ le_of_eq (by ring),
    fun _ ↦ rfl, fun _ ↦ rfl, fun x ↦ ⟨0, fun k _ ↦ ?_⟩,
    isAdditiveMap_iff.mpr fun x y ↦ by ring,
    fun x ↦ by dsimp only; ring⟩
  · intro h
    have h1 : (3 : ℝ) * 1 = 0 := congrFun h 1
    norm_num at h1
  · dsimp only
    have hsq : 0 ≤ (x / (2 : ℝ) ^ k) ^ 2 := sq_nonneg (x / (2 : ℝ) ^ k)
    linarith

end Witnesses

end Papers.arxiv_1307_0653
