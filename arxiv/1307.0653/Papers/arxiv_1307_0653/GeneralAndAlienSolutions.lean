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

import Mathlib.Algebra.Field.ZMod

/-!
# General and Alien Solutions of the Functional Equation

This module formalizes Section 3 of Włodzimierz Fechner and Eszter Gselmann,
*General and alien solutions of a functional equation and of a functional inequality*,
`arXiv:1307.0653v1`, together with the non-alien solution existence remark from Section 1
(`main.tex`, lines 195–196).

Over an integral domain $X$ (`[CommRing X] [IsDomain X]`), we determine the general solutions
$f, g \colon X \to X$ of the functional equation
$$g(x + y) - g(x) - g(y) = x f(y) + y f(x).$$
Following the odd/even decomposition and additive two-cocycle calculation on $X$, every solution
over an arbitrary integral domain admits maps $A_1, A_2 \colon X \to X$ and a constant $c \in X$
with $A_1$ and $2 A_2$ additive satisfying $4 f(x) = 2 A_1(x) + 2 c x^2$ and
$6 g(x) = A_2(x) + 3 x A_1(x) + c x^3$. Conversely, over any commutative ring $X$ these
relations force $12 (g(x + y) - g(x) - g(y) - x f(y) - y f(x)) = 0$, yielding an exact
characterization on every integral domain with $(2 : X) \ne 0$ and $(3 : X) \ne 0$, accompanied by
counterexamples over $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}/3\mathbb{Z}$ when $2 = 0$ or $3 = 0$.

When $X$ is additionally uniquely divisible by $2$ and $3$, the representation simplifies to two
additive maps $A_1, A_2 \colon X \to X$ and $c \in X$ with $f(x) = A_1(x) + c x^2$ and
$g(x) = A_2(x) + x A_1(x) + \tfrac{1}{3} c x^3$ (witnessed on the non-field localization
$\mathbb{Z}[1/6]$), from which we deduce the alien-solution equivalence criteria ($f = 0$ and $g$
additive, $f$ even with $f(1) = 0$, and $g$ odd with $g(2) = 2 g(1)$) and the vanishing of every
self-solution $(f, f)$.

## Main declarations

- `Papers.arxiv_1307_0653.int_nonAlien_solution_witness`:
  concrete non-alien solution $f(x) = 3 x^2$, $g(x) = x^3$ on $\mathbb{Z}$.
- `Papers.arxiv_1307_0653.exists_additive_repr_of_isFuncEqSolution`,
  `Papers.arxiv_1307_0653.exists_additive_nsmul_repr_of_isFuncEqSolution`:
  unconditional representation of solutions of $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ over an
  arbitrary integral domain via $A_1$ additive and $2 A_2$ additive.
- `Papers.arxiv_1307_0653.twelve_mul_sub_eq_zero_of_additive_repr`,
  `Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_additive_repr`,
  `Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_additive_nsmul_repr`:
  $12$-torsion identity on arbitrary commutative rings and exact equivalence over integral domains
  with $(2 : X) \ne 0$ and $(3 : X) \ne 0$.
- `Papers.arxiv_1307_0653.zmod_two_counterexample_thm_3_1_if`,
  `Papers.arxiv_1307_0653.zmod_three_counterexample_thm_3_1_if`:
  counterexamples on `ZMod 2` and `ZMod 3` to the unguarded converse when $2 = 0$ or $3 = 0$.
- `Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_two_additive_repr`,
  `Papers.arxiv_1307_0653.isFuncEqSolution_field_iff`,
  `Papers.arxiv_1307_0653.localization_away_six_nonAlien_witness`:
  simplified representation over integral domains uniquely divisible by $2$ and $3$, field
  specialization, and non-field intended-domain witness on $\mathbb{Z}[1/6]$.
- `Papers.arxiv_1307_0653.isAlienSolution_iff_eq_zero_and_isAdditiveMap`,
  `Papers.arxiv_1307_0653.eq_zero_and_isAdditiveMap_iff_even_and_apply_one`,
  `Papers.arxiv_1307_0653.eq_zero_and_isAdditiveMap_iff_odd_and_apply_two`,
  `Papers.arxiv_1307_0653.alienSolution_criteria_tfae`:
  characterization of alien solutions and three-way equivalence criteria via parity and single
  point evaluations.
- `Papers.arxiv_1307_0653.isFuncEqSolution_self_iff_eq_zero`:
  characterization of solutions with $f = g$ as $f = 0$.

## Source correspondence

- Section 1 (`main.tex`, lines 195–196):
  - Existence of non-alien solutions: `Papers.arxiv_1307_0653.int_nonAlien_solution_witness`.
- Section 3 (`main.tex`, lines 355–556):
  - Theorem 3.1 (`\label{T}`, lines 361–505):
    `Papers.arxiv_1307_0653.exists_additive_repr_of_isFuncEqSolution`,
    `Papers.arxiv_1307_0653.exists_additive_nsmul_repr_of_isFuncEqSolution`,
    `Papers.arxiv_1307_0653.twelve_mul_sub_eq_zero_of_additive_repr`,
    `Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_additive_repr`,
    `Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_additive_nsmul_repr`,
    `Papers.arxiv_1307_0653.zmod_two_counterexample_thm_3_1_if`,
    `Papers.arxiv_1307_0653.zmod_three_counterexample_thm_3_1_if`.
  - Corollary 3.1 (`\label{C1}`, lines 509–515):
    `Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_two_additive_repr`,
    `Papers.arxiv_1307_0653.isFuncEqSolution_field_iff`,
    `Papers.arxiv_1307_0653.localization_away_six_nonAlien_witness`.
  - Alien solution characterization (line 523):
    `Papers.arxiv_1307_0653.isAlienSolution_iff_eq_zero_and_isAdditiveMap`.
  - Corollary 3.2 (unlabelled, lines 526–540):
    `Papers.arxiv_1307_0653.eq_zero_and_isAdditiveMap_iff_even_and_apply_one`,
    `Papers.arxiv_1307_0653.eq_zero_and_isAdditiveMap_iff_odd_and_apply_two`,
    `Papers.arxiv_1307_0653.alienSolution_criteria_tfae`.
  - Corollary 3.3 (unlabelled, lines 545–555):
    `Papers.arxiv_1307_0653.isFuncEqSolution_self_iff_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1307_0653

section NonAlienIntWitness

/-- On the integral domain $\mathbb{Z}$, the polynomial pair $f(x) = 3 x^2$ and $g(x) = x^3$
satisfies $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ and is not an alien solution. -/
theorem int_nonAlien_solution_witness :
    IsFuncEqSolution (fun x : ℤ ↦ 3 * x ^ 2) (fun x : ℤ ↦ x ^ 3) ∧
      ¬ IsAlienSolution (fun x : ℤ ↦ 3 * x ^ 2) (fun x : ℤ ↦ x ^ 3) := by
  refine ⟨isFuncEqSolution_iff.mpr fun x y ↦ by ring, fun h ↦ ?_⟩
  have hg := isAdditiveMap_iff.mp (isAlienSolution_iff.mp h).1 1 1
  omega

end NonAlienIntWitness

section Theorem31Helpers

private def oddComb {X : Type*} [AddGroup X] (h : X → X) (x : X) : X :=
  h x - h (-x)

private def evenComb {X : Type*} [AddGroup X] (h : X → X) (x : X) : X :=
  h x + h (-x)

private lemma apply_zero_of_isFuncEqSolution {X : Type*} [CommRing X] {f g : X → X}
    (hfg : IsFuncEqSolution f g) :
    f 0 = 0 ∧ g 0 = 0 := by
  have heq := isFuncEqSolution_iff.mp hfg
  have hg0 : g 0 = 0 := by
    have h00 := heq 0 0
    rw [add_zero] at h00
    linear_combination -h00
  have hf0 : f 0 = 0 := by
    have h10 := heq 1 0
    rw [add_zero, hg0] at h10
    linear_combination -h10
  exact ⟨hf0, hg0⟩

private lemma map_two_mul_sub_of_isFuncEqSolution {X : Type*} [CommRing X] {f g : X → X}
    (hfg : IsFuncEqSolution f g) (x : X) :
    g (2 * x) - 2 * g x = 2 * x * f x := by
  have hxx := isFuncEqSolution_iff.mp hfg x x
  rw [← two_mul] at hxx
  linear_combination hxx

private lemma evenComb_cauchyDiff_of_isFuncEqSolution {X : Type*} [CommRing X] {f g : X → X}
    (hfg : IsFuncEqSolution f g) (x y : X) :
    evenComb g (x + y) - evenComb g x - evenComb g y =
      x * oddComb f y + y * oddComb f x := by
  have h1 := isFuncEqSolution_iff.mp hfg x y
  have h2 := isFuncEqSolution_iff.mp hfg (-x) (-y)
  have hneg : -x + -y = -(x + y) := by ring
  rw [hneg] at h2
  dsimp only [evenComb, oddComb]
  linear_combination h1 + h2

private lemma oddComb_cauchyDiff_of_isFuncEqSolution {X : Type*} [CommRing X] {f g : X → X}
    (hfg : IsFuncEqSolution f g) (x y : X) :
    oddComb g (x + y) - oddComb g x - oddComb g y =
      x * evenComb f y + y * evenComb f x := by
  have h1 := isFuncEqSolution_iff.mp hfg x y
  have h2 := isFuncEqSolution_iff.mp hfg (-x) (-y)
  have hneg : -x + -y = -(x + y) := by ring
  rw [hneg] at h2
  dsimp only [evenComb, oddComb]
  linear_combination h1 - h2

private lemma evenComb_eq_mul_oddComb_of_isFuncEqSolution {X : Type*} [CommRing X] {f g : X → X}
    (hfg : IsFuncEqSolution f g) (x : X) :
    evenComb g x = x * oddComb f x := by
  have h := isFuncEqSolution_iff.mp hfg x (-x)
  have hg0 := (apply_zero_of_isFuncEqSolution hfg).2
  rw [add_neg_cancel, hg0] at h
  dsimp only [evenComb, oddComb]
  linear_combination -h

private lemma map_two_mul_of_isFuncEqSolution {X : Type*} [CommRing X] [IsDomain X]
    {f g : X → X} (hfg : IsFuncEqSolution f g) (x : X) :
    f (2 * x) = 3 * f x + f (-x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hf0 := (apply_zero_of_isFuncEqSolution hfg).1
    simp [hf0]
  · have h1 := isFuncEqSolution_iff.mp hfg (2 * x) (-x)
    have hsub : 2 * x + -x = x := by ring
    rw [hsub] at h1
    have h2 := map_two_mul_sub_of_isFuncEqSolution hfg x
    have h3 := evenComb_eq_mul_oddComb_of_isFuncEqSolution hfg x
    dsimp only [evenComb, oddComb] at h3
    have hmul : x * (f (2 * x) - (3 * f x + f (-x))) = 0 := by
      linear_combination h1 + h2 + h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx)

private lemma oddComb_and_evenComb_two_mul {X : Type*} [CommRing X] [IsDomain X]
    {f g : X → X} (hfg : IsFuncEqSolution f g) (x : X) :
    oddComb f (2 * x) = 2 * oddComb f x ∧ evenComb f (2 * x) = 4 * evenComb f x := by
  have hpos := map_two_mul_of_isFuncEqSolution hfg x
  have hneg := map_two_mul_of_isFuncEqSolution hfg (-x)
  have h2neg : -(2 * x) = 2 * (-x) := by ring
  dsimp only [oddComb, evenComb]
  rw [neg_neg] at hneg
  rw [h2neg, hpos, hneg]
  constructor <;> ring

private lemma isAdditiveMap_oddComb_of_isFuncEqSolution {X : Type*} [CommRing X] [IsDomain X]
    {f g : X → X} (hfg : IsFuncEqSolution f g) :
    IsAdditiveMap (oddComb f) := by
  rw [isAdditiveMap_iff]
  intro x y
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · have hy : y = -x := eq_neg_of_add_eq_zero_right hxy
    rw [hxy, hy]
    dsimp only [oddComb]
    rw [neg_zero, neg_neg]
    ring
  · have heo := evenComb_cauchyDiff_of_isFuncEqSolution hfg x y
    rw [evenComb_eq_mul_oddComb_of_isFuncEqSolution hfg (x + y),
      evenComb_eq_mul_oddComb_of_isFuncEqSolution hfg x,
      evenComb_eq_mul_oddComb_of_isFuncEqSolution hfg y] at heo
    have hmul : (x + y) * (oddComb f (x + y) - (oddComb f x + oddComb f y)) = 0 := by
      linear_combination heo
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hxy)

private lemma two_mul_evenComb_eq_of_isFuncEqSolution {X : Type*} [CommRing X] [IsDomain X]
    {f g : X → X} (hfg : IsFuncEqSolution f g) (x : X) :
    2 * evenComb f x = 2 * evenComb f 1 * x ^ 2 := by
  have hcocycle := (cauchyDiff_symm_and_cocycle (oddComb g)).2
  have hrel3 : ∀ u v w : X,
      u * (evenComb f (v + w) - evenComb f v - evenComb f w) =
        w * (evenComb f (u + v) - evenComb f u - evenComb f v) := by
    intro u v w
    have hc := hcocycle u v w
    dsimp only at hc
    rw [oddComb_cauchyDiff_of_isFuncEqSolution hfg (u + v) w,
      oddComb_cauchyDiff_of_isFuncEqSolution hfg u v,
      oddComb_cauchyDiff_of_isFuncEqSolution hfg u (v + w),
      oddComb_cauchyDiff_of_isFuncEqSolution hfg v w] at hc
    linear_combination -hc
  have hrel2 : ∀ u v : X,
      2 * u * evenComb f v = v * (evenComb f (u + v) - evenComb f u - evenComb f v) := by
    intro u v
    have h := hrel3 u v v
    have h2v : v + v = 2 * v := by ring
    rw [h2v, (oddComb_and_evenComb_two_mul hfg v).2] at h
    linear_combination h
  have hx1 := hrel2 x 1
  have h1x := hrel2 1 x
  rw [add_comm 1 x] at h1x
  linear_combination h1x - x * hx1

private lemma isAdditiveMap_two_nsmul_iff_two_mul {X : Type*} [Ring X] (A : X → X) :
    IsAdditiveMap (2 • A) ↔ IsAdditiveMap (fun x ↦ 2 * A x) := by
  have heq : (2 • A) = fun x ↦ 2 * A x := by
    ext x
    rw [Pi.smul_apply, two_nsmul, two_mul]
  rw [heq]

end Theorem31Helpers

section Theorem31

/-- Over any integral domain $X$, if $f, g \colon X \to X$ satisfy
$g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ for all $x, y \in X$, then there exist maps
$A_1, A_2 \colon X \to X$ and $c \in X$ such that $A_1$ and $x \mapsto 2 A_2(x)$ are additive,
$4 f(x) = 2 A_1(x) + 2 c x^2$, and $6 g(x) = A_2(x) + 3 x A_1(x) + c x^3$ for all $x \in X$. -/
theorem exists_additive_repr_of_isFuncEqSolution {X : Type*} [CommRing X] [IsDomain X]
    {f g : X → X} (hfg : IsFuncEqSolution f g) :
    ∃ (A₁ A₂ : X → X) (c : X),
      IsAdditiveMap A₁ ∧ IsAdditiveMap (fun x ↦ 2 * A₂ x) ∧
      (∀ x : X, 4 * f x = 2 * A₁ x + 2 * c * x ^ 2) ∧
      (∀ x : X, 6 * g x = A₂ x + 3 * x * A₁ x + c * x ^ 3) := by
  let A₁ : X → X := oddComb f
  let c : X := evenComb f 1
  let A₂ : X → X := fun x ↦ 3 * oddComb g x - c * x ^ 3
  refine ⟨A₁, A₂, c, isAdditiveMap_oddComb_of_isFuncEqSolution hfg, ?_, ?_, ?_⟩
  · rw [isAdditiveMap_iff]
    intro x y
    have hgo := oddComb_cauchyDiff_of_isFuncEqSolution hfg x y
    have hfe_x := two_mul_evenComb_eq_of_isFuncEqSolution hfg x
    have hfe_y := two_mul_evenComb_eq_of_isFuncEqSolution hfg y
    dsimp only [A₂, c]
    linear_combination 6 * hgo + 3 * x * hfe_y + 3 * y * hfe_x
  · intro x
    have hfe := two_mul_evenComb_eq_of_isFuncEqSolution hfg x
    dsimp only [A₁, c, oddComb, evenComb] at hfe ⊢
    linear_combination hfe
  · intro x
    have hge := evenComb_eq_mul_oddComb_of_isFuncEqSolution hfg x
    dsimp only [A₁, A₂, c, oddComb, evenComb] at hge ⊢
    linear_combination 3 * hge

/-- Variant of `Papers.arxiv_1307_0653.exists_additive_repr_of_isFuncEqSolution`
expressing additivity of $2 A_2$ via `ℕ`-scalar multiplication `IsAdditiveMap (2 • A₂)`. -/
theorem exists_additive_nsmul_repr_of_isFuncEqSolution {X : Type*} [CommRing X] [IsDomain X]
    {f g : X → X} (hfg : IsFuncEqSolution f g) :
    ∃ (A₁ A₂ : X → X) (c : X),
      IsAdditiveMap A₁ ∧ IsAdditiveMap (2 • A₂) ∧
      (∀ x : X, 4 * f x = 2 * A₁ x + 2 * c * x ^ 2) ∧
      (∀ x : X, 6 * g x = A₂ x + 3 * x * A₁ x + c * x ^ 3) := by
  obtain ⟨A₁, A₂, c, hA₁, hA₂, hf, hg⟩ := exists_additive_repr_of_isFuncEqSolution hfg
  exact ⟨A₁, A₂, c, hA₁, (isAdditiveMap_two_nsmul_iff_two_mul A₂).mpr hA₂, hf, hg⟩

/-- Over any commutative ring $X$, if $A_1 \colon X \to X$ and $x \mapsto 2 A_2(x)$ are additive
and $4 f(x) = 2 A_1(x) + 2 c x^2$ and $6 g(x) = A_2(x) + 3 x A_1(x) + c x^3$ hold for all
$x \in X$, then $12 (g(x + y) - g(x) - g(y) - (x f(y) + y f(x))) = 0$ for all $x, y \in X$. -/
theorem twelve_mul_sub_eq_zero_of_additive_repr {X : Type*} [CommRing X]
    {f g A₁ A₂ : X → X} {c : X}
    (hA₁ : IsAdditiveMap A₁) (hA₂ : IsAdditiveMap (fun x ↦ 2 * A₂ x))
    (hf : ∀ x : X, 4 * f x = 2 * A₁ x + 2 * c * x ^ 2)
    (hg : ∀ x : X, 6 * g x = A₂ x + 3 * x * A₁ x + c * x ^ 3) (x y : X) :
    12 * (g (x + y) - g x - g y - (x * f y + y * f x)) = 0 := by
  have ha1 := isAdditiveMap_iff.mp hA₁ x y
  have ha2 := isAdditiveMap_iff.mp hA₂ x y
  linear_combination 2 * hg (x + y) - 2 * hg x - 2 * hg y -
    3 * x * hf y - 3 * y * hf x + ha2 + 6 * (x + y) * ha1

/-- Over an integral domain $X$ with $(2 : X) \ne 0$ and $(3 : X) \ne 0$, maps $f, g \colon X \to X$
satisfy $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ for all $x, y \in X$ if and only if there exist
maps $A_1, A_2 \colon X \to X$ and $c \in X$ such that $A_1$ and $x \mapsto 2 A_2(x)$ are additive,
$4 f(x) = 2 A_1(x) + 2 c x^2$, and $6 g(x) = A_2(x) + 3 x A_1(x) + c x^3$ for all $x \in X$. -/
theorem isFuncEqSolution_iff_exists_additive_repr {X : Type*} [CommRing X] [IsDomain X]
    (h2 : (2 : X) ≠ 0) (h3 : (3 : X) ≠ 0) (f g : X → X) :
    IsFuncEqSolution f g ↔
      ∃ (A₁ A₂ : X → X) (c : X),
        IsAdditiveMap A₁ ∧ IsAdditiveMap (fun x ↦ 2 * A₂ x) ∧
        (∀ x : X, 4 * f x = 2 * A₁ x + 2 * c * x ^ 2) ∧
        (∀ x : X, 6 * g x = A₂ x + 3 * x * A₁ x + c * x ^ 3) := by
  constructor
  · exact exists_additive_repr_of_isFuncEqSolution
  · rintro ⟨A₁, A₂, c, hA₁, hA₂, hf, hg⟩
    rw [isFuncEqSolution_iff]
    intro x y
    have h12_ne : (12 : X) ≠ 0 := by
      have h12_eq : (12 : X) = 2 * 2 * 3 := by norm_num
      rw [h12_eq]
      exact mul_ne_zero (mul_ne_zero h2 h2) h3
    have hmul := twelve_mul_sub_eq_zero_of_additive_repr hA₁ hA₂ hf hg x y
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h12_ne)

/-- Variant of `Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_additive_repr`
expressing additivity of $2 A_2$ via `ℕ`-scalar multiplication `IsAdditiveMap (2 • A₂)`. -/
theorem isFuncEqSolution_iff_exists_additive_nsmul_repr {X : Type*} [CommRing X] [IsDomain X]
    (h2 : (2 : X) ≠ 0) (h3 : (3 : X) ≠ 0) (f g : X → X) :
    IsFuncEqSolution f g ↔
      ∃ (A₁ A₂ : X → X) (c : X),
        IsAdditiveMap A₁ ∧ IsAdditiveMap (2 • A₂) ∧
        (∀ x : X, 4 * f x = 2 * A₁ x + 2 * c * x ^ 2) ∧
        (∀ x : X, 6 * g x = A₂ x + 3 * x * A₁ x + c * x ^ 3) := by
  rw [isFuncEqSolution_iff_exists_additive_repr h2 h3 f g]
  constructor
  · rintro ⟨A₁, A₂, c, hA₁, hA₂, hf, hg⟩
    exact ⟨A₁, A₂, c, hA₁, (isAdditiveMap_two_nsmul_iff_two_mul A₂).mpr hA₂, hf, hg⟩
  · rintro ⟨A₁, A₂, c, hA₁, hA₂, hf, hg⟩
    exact ⟨A₁, A₂, c, hA₁, (isAdditiveMap_two_nsmul_iff_two_mul A₂).mp hA₂, hf, hg⟩

/-- On the characteristic-$2$ integral domain `ZMod 2`, there exist $f, g, A_1, A_2 \colon
\mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ and $c \in \mathbb{Z}/2\mathbb{Z}$ satisfying
additivity of $A_1$ and $2 A_2$, $4 f(x) = 2 A_1(x) + 2 c x^2$, and
$6 g(x) = A_2(x) + 3 x A_1(x) + c x^3$ for all $x$, while failing
$g(x + y) - g(x) - g(y) = x f(y) + y f(x)$. -/
theorem zmod_two_counterexample_thm_3_1_if :
    IsDomain (ZMod 2) ∧
      ∃ (f g A₁ A₂ : ZMod 2 → ZMod 2) (c : ZMod 2),
        IsAdditiveMap A₁ ∧ IsAdditiveMap (fun x ↦ 2 * A₂ x) ∧
        (∀ x : ZMod 2, 4 * f x = 2 * A₁ x + 2 * c * x ^ 2) ∧
        (∀ x : ZMod 2, 6 * g x = A₂ x + 3 * x * A₁ x + c * x ^ 3) ∧
        ¬ IsFuncEqSolution f g := by
  refine ⟨by have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact inferInstance,
    fun _ ↦ 1, 0, 0, 0, 0, isAdditiveMap_zero,
    isAdditiveMap_iff.mpr fun _ _ ↦ by simp, ?_, ?_, ?_⟩
  · intro x
    have h4 : (4 : ZMod 2) = 0 := rfl
    simp [h4]
  · intro x
    simp
  · intro hfg
    have h10 := isFuncEqSolution_iff.mp hfg 1 0
    simp only [Pi.zero_apply] at h10
    exact absurd h10 (by decide)

/-- On the characteristic-$3$ integral domain `ZMod 3`, there exist $f, g, A_1, A_2 \colon
\mathbb{Z}/3\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z}$ and $c \in \mathbb{Z}/3\mathbb{Z}$ satisfying
additivity of $A_1$ and $2 A_2$, $4 f(x) = 2 A_1(x) + 2 c x^2$, and
$6 g(x) = A_2(x) + 3 x A_1(x) + c x^3$ for all $x$, while failing
$g(x + y) - g(x) - g(y) = x f(y) + y f(x)$. -/
theorem zmod_three_counterexample_thm_3_1_if :
    IsDomain (ZMod 3) ∧
      ∃ (f g A₁ A₂ : ZMod 3 → ZMod 3) (c : ZMod 3),
        IsAdditiveMap A₁ ∧ IsAdditiveMap (fun x ↦ 2 * A₂ x) ∧
        (∀ x : ZMod 3, 4 * f x = 2 * A₁ x + 2 * c * x ^ 2) ∧
        (∀ x : ZMod 3, 6 * g x = A₂ x + 3 * x * A₁ x + c * x ^ 3) ∧
        ¬ IsFuncEqSolution f g := by
  refine ⟨by have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact inferInstance,
    0, fun x ↦ x ^ 2, 0, 0, 0, isAdditiveMap_zero,
    isAdditiveMap_iff.mpr fun _ _ ↦ by simp, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x
    have h6 : (6 : ZMod 3) = 0 := rfl
    simp [h6]
  · intro hfg
    have h11 := isFuncEqSolution_iff.mp hfg 1 1
    simp only [Pi.zero_apply] at h11
    exact absurd h11 (by decide)

end Theorem31

section Corollary31

private lemma mul_divEquiv_eq {n : ℕ} {X : Type*} [CommRing X]
    (hn : IsUniquelyNDivisible n X) (x : X) :
    (n : X) * hn.divEquiv x = x := by
  rw [← nsmul_eq_mul, hn.nsmul_divEquiv]

/-- Over an integral domain $X$ uniquely divisible by $2$ and $3$, maps $f, g \colon X \to X$
satisfy $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ for all $x, y \in X$ if and only if there exist
additive maps $A_1, A_2 \colon X \to X$ and $c \in X$ such that $f(x) = A_1(x) + c x^2$ and
$g(x) = A_2(x) + x A_1(x) + \mathrm{div}_3(c x^3)$ for all $x \in X$. -/
theorem isFuncEqSolution_iff_exists_two_additive_repr {X : Type*} [CommRing X] [IsDomain X]
    (h2 : IsUniquelyNDivisible 2 X) (h3 : IsUniquelyNDivisible 3 X) (f g : X → X) :
    IsFuncEqSolution f g ↔
      ∃ (A₁ A₂ : X → X) (c : X),
        IsAdditiveMap A₁ ∧ IsAdditiveMap A₂ ∧
        (∀ x : X, f x = A₁ x + c * x ^ 2) ∧
        (∀ x : X, g x = A₂ x + x * A₁ x + h3.divEquiv (c * x ^ 3)) := by
  have h2_ne : (2 : X) ≠ 0 := by simpa using h2.natCast_ne_zero
  have h3_ne : (3 : X) ≠ 0 := by simpa using h3.natCast_ne_zero
  constructor
  · intro hfg
    obtain ⟨B₁, B₂, c₀, hB₁, hB₂_two, hf4, hg6⟩ := exists_additive_repr_of_isFuncEqSolution hfg
    have hB₂ : IsAdditiveMap B₂ := by
      rw [isAdditiveMap_iff]
      intro x y
      have hxy := isAdditiveMap_iff.mp hB₂_two x y
      have hmul : (2 : X) * (B₂ (x + y) - (B₂ x + B₂ y)) = 0 := by linear_combination hxy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2_ne)
    let A₁ : X → X := fun x ↦ h2.divEquiv (B₁ x)
    let A₂ : X → X := fun x ↦ h2.divEquiv (h3.divEquiv (B₂ x))
    let c : X := h2.divEquiv c₀
    have hA₁ : IsAdditiveMap A₁ :=
      isAdditiveMap_iff.mpr fun x y ↦ by simp [A₁, isAdditiveMap_iff.mp hB₁ x y]
    have hA₂ : IsAdditiveMap A₂ :=
      isAdditiveMap_iff.mpr fun x y ↦ by simp [A₂, isAdditiveMap_iff.mp hB₂ x y]
    refine ⟨A₁, A₂, c, hA₁, hA₂, fun x ↦ ?_, fun x ↦ ?_⟩
    · have h4_ne : (4 : X) ≠ 0 := by
        have h4_eq : (4 : X) = 2 * 2 := by norm_num
        rw [h4_eq]
        exact mul_ne_zero h2_ne h2_ne
      have h2A₁ : (2 : X) * A₁ x = B₁ x := by
        simpa [A₁] using mul_divEquiv_eq h2 (B₁ x)
      have h2c : (2 : X) * c = c₀ := by
        simpa [c] using mul_divEquiv_eq h2 c₀
      have hmul : (4 : X) * (f x - (A₁ x + c * x ^ 2)) = 0 := by
        linear_combination hf4 x - 2 * h2A₁ - 2 * x ^ 2 * h2c
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h4_ne)
    · have h6_ne : (6 : X) ≠ 0 := by
        have h6_eq : (6 : X) = 2 * 3 := by norm_num
        rw [h6_eq]
        exact mul_ne_zero h2_ne h3_ne
      have h2A₁ : (2 : X) * A₁ x = B₁ x := by
        simpa [A₁] using mul_divEquiv_eq h2 (B₁ x)
      have h2c : (2 : X) * c = c₀ := by
        simpa [c] using mul_divEquiv_eq h2 c₀
      have h2A₂ : (2 : X) * A₂ x = h3.divEquiv (B₂ x) := by
        simpa [A₂] using mul_divEquiv_eq h2 (h3.divEquiv (B₂ x))
      have h3B₂ : (3 : X) * h3.divEquiv (B₂ x) = B₂ x := by
        simpa using mul_divEquiv_eq h3 (B₂ x)
      have h3cx : (3 : X) * h3.divEquiv (c * x ^ 3) = c * x ^ 3 := by
        simpa using mul_divEquiv_eq h3 (c * x ^ 3)
      have hmul : (6 : X) * (g x - (A₂ x + x * A₁ x + h3.divEquiv (c * x ^ 3))) = 0 := by
        linear_combination hg6 x - 3 * h2A₂ - h3B₂ - 3 * x * h2A₁ - 2 * h3cx - x ^ 3 * h2c
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h6_ne)
  · rintro ⟨A₁, A₂, c, hA₁, hA₂, hf, hg⟩
    rw [isFuncEqSolution_iff]
    intro x y
    rw [hg (x + y), hg x, hg y, hf x, hf y, isAdditiveMap_iff.mp hA₁ x y,
      isAdditiveMap_iff.mp hA₂ x y]
    have hcube : c * (x + y) ^ 3 - c * x ^ 3 - c * y ^ 3 =
        3 • (c * x * y ^ 2 + c * y * x ^ 2) := by
      rw [nsmul_eq_mul]
      ring
    have hdiv : h3.divEquiv (c * (x + y) ^ 3) - h3.divEquiv (c * x ^ 3) -
        h3.divEquiv (c * y ^ 3) = c * x * y ^ 2 + c * y * x ^ 2 := by
      rw [← map_sub, ← map_sub, hcube, h3.divEquiv_nsmul]
    linear_combination hdiv

/-- Over a field $K$ with $(2 : K) \ne 0$ and $(3 : K) \ne 0$, maps $f, g \colon K \to K$ satisfy
$g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ for all $x, y \in K$ if and only if there exist additive
maps $A_1, A_2 \colon K \to K$ and $c \in K$ such that $f(x) = A_1(x) + c x^2$ and
$g(x) = A_2(x) + x A_1(x) + \tfrac{1}{3} c x^3$ for all $x \in K$. -/
theorem isFuncEqSolution_field_iff {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (f g : K → K) :
    IsFuncEqSolution f g ↔
      ∃ (A₁ A₂ : K → K) (c : K),
        IsAdditiveMap A₁ ∧ IsAdditiveMap A₂ ∧
        (∀ x : K, f x = A₁ x + c * x ^ 2) ∧
        (∀ x : K, g x = A₂ x + x * A₁ x + (1 / 3 : K) * c * x ^ 3) := by
  have hdiv2 : IsUniquelyNDivisible 2 K :=
    isUniquelyNDivisible_of_field_ne_zero (by simpa using h2)
  have hdiv3 : IsUniquelyNDivisible 3 K :=
    isUniquelyNDivisible_of_field_ne_zero (by simpa using h3)
  rw [isFuncEqSolution_iff_exists_two_additive_repr hdiv2 hdiv3 f g]
  have hthird : ∀ (c x : K), hdiv3.divEquiv (c * x ^ 3) = (1 / 3 : K) * c * x ^ 3 := by
    intro c x
    rw [hdiv3.divEquiv_field_eq]
    norm_num
    ring
  simp_rw [hthird]

/-- Non-field intended-domain witness on $R = \mathbb{Z}[1/6]$ (`Localization.Away (6 : ℤ)`): $R$ is
an integral domain uniquely divisible by $2$ and $3$ that is not a field, and $f(x) = 3 x^2$,
$g(x) = x^3$ solves $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ on $R$ without being an alien
solution. -/
theorem localization_away_six_nonAlien_witness :
    let R := Localization.Away (6 : ℤ)
    IsDomain R ∧ IsUniquelyNDivisible 2 R ∧ IsUniquelyNDivisible 3 R ∧ ¬ IsField R ∧
      IsFuncEqSolution (fun x : R ↦ 3 * x ^ 2) (fun x : R ↦ x ^ 3) ∧
      ¬ IsAlienSolution (fun x : R ↦ 3 * x ^ 2) (fun x : R ↦ x ^ 3) := by
  dsimp only
  let R := Localization.Away (6 : ℤ)
  have hdom : IsDomain R := Localization.Away.isDomain (by decide : (6 : ℤ) ≠ 0)
  have hu2 : IsUnit (2 : R) := by
    have h := IsLocalization.Away.isUnit_of_dvd (S := R) (6 : ℤ) (r := (2 : ℤ)) ⟨3, by decide⟩
    simpa using h
  have hu3 : IsUnit (3 : R) := by
    have h := IsLocalization.Away.isUnit_of_dvd (S := R) (6 : ℤ) (r := (3 : ℤ)) ⟨2, by decide⟩
    simpa using h
  have hdiv2 : IsUniquelyNDivisible 2 R :=
    isUniquelyNDivisible_ring_iff_isUnit.mpr (by simpa using hu2)
  have hdiv3 : IsUniquelyNDivisible 3 R :=
    isUniquelyNDivisible_ring_iff_isUnit.mpr (by simpa using hu3)
  have hnot_field : ¬ IsField R := by
    intro hfield
    have hu6_mod5 : IsUnit ((Int.castRingHom (ZMod 5)) (6 : ℤ)) := by
      have h1 : (Int.castRingHom (ZMod 5)) (6 : ℤ) = 1 := rfl
      rw [h1]
      exact isUnit_one
    let φ : R →+* ZMod 5 := Localization.awayLift (Int.castRingHom (ZMod 5)) (6 : ℤ) hu6_mod5
    have hu6_mod7 : IsUnit ((Int.castRingHom (ZMod 7)) (6 : ℤ)) :=
      IsUnit.of_mul_eq_one 6 (by decide)
    let ψ : R →+* ZMod 7 := Localization.awayLift (Int.castRingHom (ZMod 7)) (6 : ℤ) hu6_mod7
    have h5_ne : (5 : R) ≠ 0 := by
      intro h5
      have hψ5 : ψ (algebraMap ℤ R 5) = 0 := by
        simp [h5]
      rw [IsLocalization.Away.lift_eq] at hψ5
      revert hψ5
      decide
    obtain ⟨inv5, hinv5⟩ := hfield.mul_inv_cancel h5_ne
    have hφ1 : φ (5 : R) * φ inv5 = 1 := by
      rw [← map_mul, hinv5, map_one]
    have hφ5 : φ (5 : R) = 0 := by
      have h := IsLocalization.Away.lift_eq (S := R) (x := (6 : ℤ)) hu6_mod5 (5 : ℤ)
      have h50 : (Int.castRingHom (ZMod 5)) (5 : ℤ) = 0 := rfl
      rw [h50] at h
      simpa using h
    rw [hφ5, zero_mul] at hφ1
    exact absurd hφ1 (by decide)
  have hsol : IsFuncEqSolution (fun x : R ↦ 3 * x ^ 2) (fun x : R ↦ x ^ 3) :=
    isFuncEqSolution_iff.mpr fun x y ↦ by ring
  have hnot_alien : ¬ IsAlienSolution (fun x : R ↦ 3 * x ^ 2) (fun x : R ↦ x ^ 3) := by
    intro halien
    have hg11 := isAdditiveMap_iff.mp (isAlienSolution_iff.mp halien).1 1 1
    have h6_zero : (2 : R) * (3 : R) = 0 := by linear_combination hg11
    have hnt : Nontrivial R := hdom.toNontrivial
    exact (hu2.mul hu3).ne_zero h6_zero
  exact ⟨hdom, hdiv2, hdiv3, hnot_field, hsol, hnot_alien⟩

end Corollary31

section AlienCriteria

/-- Over an integral domain $X$ uniquely divisible by $2$, a pair $(f, g)$ of self-maps on $X$ is an
alien solution of $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ if and only if $f = 0$ and $g$ is
additive. -/
theorem isAlienSolution_iff_eq_zero_and_isAdditiveMap {X : Type*} [CommRing X] [IsDomain X]
    (h2 : IsUniquelyNDivisible 2 X) (f g : X → X) :
    IsAlienSolution f g ↔ f = 0 ∧ IsAdditiveMap g := by
  rw [isAlienSolution_iff]
  constructor
  · rintro ⟨hg, hf⟩
    have hdiv : IsNDivisibleElem 2 (f 1) :=
      isNDivisibleElem_iff.mpr ⟨h2.divEquiv (f 1), (h2.nsmul_divEquiv (f 1)).symm⟩
    exact ⟨eq_zero_of_isAlienAux_of_isNDivisibleElem_two_one hf hdiv, hg⟩
  · rintro ⟨rfl, hg⟩
    exact ⟨hg, isAlienAux_iff.mpr fun _ _ ↦ by simp⟩

/-- Over an integral domain $X$ uniquely divisible by $2$ and $3$, if $f, g \colon X \to X$ satisfy
$g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ for all $x, y \in X$, then $f = 0$ and $g$ is additive
if and only if $f$ is even and $f(1) = 0$. -/
theorem eq_zero_and_isAdditiveMap_iff_even_and_apply_one {X : Type*} [CommRing X] [IsDomain X]
    (h2 : IsUniquelyNDivisible 2 X) (h3 : IsUniquelyNDivisible 3 X)
    {f g : X → X} (hfg : IsFuncEqSolution f g) :
    f = 0 ∧ IsAdditiveMap g ↔ Function.Even f ∧ f 1 = 0 := by
  constructor
  · rintro ⟨rfl, -⟩
    exact ⟨fun _ ↦ rfl, rfl⟩
  · rintro ⟨heven, hf1⟩
    have h2_ne : (2 : X) ≠ 0 := by simpa using h2.natCast_ne_zero
    obtain ⟨A₁, A₂, c, hA₁, hA₂, hf, hg⟩ :=
      (isFuncEqSolution_iff_exists_two_additive_repr h2 h3 f g).mp hfg
    have hA₁_zero : ∀ x : X, A₁ x = 0 := by
      intro x
      have hx := hf x
      have hnx := hf (-x)
      rw [heven x, hA₁.map_neg x, neg_sq] at hnx
      have hmul : (2 : X) * A₁ x = 0 := by linear_combination hnx - hx
      exact (mul_eq_zero.mp hmul).resolve_left h2_ne
    have hc_zero : c = 0 := by
      have h1 := hf 1
      rw [hf1, hA₁_zero 1, one_pow, mul_one, zero_add] at h1
      exact h1.symm
    have hf_eq : f = 0 := by
      ext x
      rw [Pi.zero_apply, hf x, hA₁_zero x, hc_zero, zero_mul, add_zero]
    have hg_eq : g = A₂ := by
      ext x
      rw [hg x, hA₁_zero x, hc_zero, mul_zero, zero_mul, map_zero, add_zero, add_zero]
    rw [hg_eq]
    exact ⟨hf_eq, hA₂⟩

/-- Over an integral domain $X$ uniquely divisible by $2$ and $3$, if $f, g \colon X \to X$ satisfy
$g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ for all $x, y \in X$, then $f = 0$ and $g$ is additive
if and only if $g$ is odd and $g(2) = 2 g(1)$. -/
theorem eq_zero_and_isAdditiveMap_iff_odd_and_apply_two {X : Type*} [CommRing X] [IsDomain X]
    (h2 : IsUniquelyNDivisible 2 X) (h3 : IsUniquelyNDivisible 3 X)
    {f g : X → X} (hfg : IsFuncEqSolution f g) :
    f = 0 ∧ IsAdditiveMap g ↔ Function.Odd g ∧ g 2 = 2 * g 1 := by
  constructor
  · rintro ⟨-, hg_add⟩
    refine ⟨fun x ↦ hg_add.map_neg x, ?_⟩
    have h11 := isAdditiveMap_iff.mp hg_add 1 1
    have h2_eq : (1 : X) + 1 = 2 := by norm_num
    rw [h2_eq, ← two_mul] at h11
    exact h11
  · rintro ⟨hodd, hg2⟩
    have h2_ne : (2 : X) ≠ 0 := by simpa using h2.natCast_ne_zero
    have h3_ne : (3 : X) ≠ 0 := by simpa using h3.natCast_ne_zero
    obtain ⟨A₁, A₂, c, hA₁, hA₂, hf, hg⟩ :=
      (isFuncEqSolution_iff_exists_two_additive_repr h2 h3 f g).mp hfg
    have hA₁_zero : ∀ x : X, A₁ x = 0 := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · exact hA₁.map_zero
      · have hx_pos := hg x
        have hx_neg := hg (-x)
        have hcube_neg : c * (-x) ^ 3 = -(c * x ^ 3) := by ring
        rw [hodd x, hA₂.map_neg x, hA₁.map_neg x, hcube_neg, map_neg] at hx_neg
        have hmul : (2 : X) * x * A₁ x = 0 := by linear_combination -hx_pos - hx_neg
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2_ne hx)
    have hg_simp : ∀ x : X, g x = A₂ x + h3.divEquiv (c * x ^ 3) := by
      intro x
      rw [hg x, hA₁_zero x, mul_zero, add_zero]
    have hc_zero : c = 0 := by
      have hA₂_two : A₂ 2 = 2 * A₂ 1 := by
        have h11 := isAdditiveMap_iff.mp hA₂ 1 1
        have h2_eq : (1 : X) + 1 = 2 := by norm_num
        rw [h2_eq, ← two_mul] at h11
        exact h11
      have hrel := hg2
      rw [hg_simp 2, hg_simp 1, hA₂_two, one_pow, mul_one] at hrel
      have h3_c8 : (3 : X) * h3.divEquiv (c * 2 ^ 3) = c * 2 ^ 3 := by
        simpa using mul_divEquiv_eq h3 (c * 2 ^ 3)
      have h3_c1 : (3 : X) * h3.divEquiv c = c := by
        simpa using mul_divEquiv_eq h3 c
      have h6_ne : (6 : X) ≠ 0 := by
        have h6_eq : (6 : X) = 2 * 3 := by norm_num
        rw [h6_eq]
        exact mul_ne_zero h2_ne h3_ne
      have h6c : (6 : X) * c = 0 := by
        linear_combination 3 * hrel - h3_c8 + 2 * h3_c1
      exact (mul_eq_zero.mp h6c).resolve_left h6_ne
    have hf_eq : f = 0 := by
      ext x
      rw [Pi.zero_apply, hf x, hA₁_zero x, hc_zero, zero_mul, add_zero]
    have hg_eq : g = A₂ := by
      ext x
      rw [hg_simp x, hc_zero, zero_mul, map_zero, add_zero]
    rw [hg_eq]
    exact ⟨hf_eq, hA₂⟩

/-- Over an integral domain $X$ uniquely divisible by $2$ and $3$, for any solution
$f, g \colon X \to X$ of $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$, the following three conditions
are equivalent:
1. $f = 0$ and $g$ is additive;
2. $f$ is even and $f(1) = 0$;
3. $g$ is odd and $g(2) = 2 g(1)$. -/
theorem alienSolution_criteria_tfae {X : Type*} [CommRing X] [IsDomain X]
    (h2 : IsUniquelyNDivisible 2 X) (h3 : IsUniquelyNDivisible 3 X)
    {f g : X → X} (hfg : IsFuncEqSolution f g) :
    List.TFAE
      [ f = 0 ∧ IsAdditiveMap g,
        Function.Even f ∧ f 1 = 0,
        Function.Odd g ∧ g 2 = 2 * g 1 ] := by
  tfae_have 1 ↔ 2 := eq_zero_and_isAdditiveMap_iff_even_and_apply_one h2 h3 hfg
  tfae_have 1 ↔ 3 := eq_zero_and_isAdditiveMap_iff_odd_and_apply_two h2 h3 hfg
  tfae_finish

end AlienCriteria

section SelfSolution

/-- Over an integral domain $X$ uniquely divisible by $2$ and $3$, a function $f \colon X \to X$
satisfies $f(x + y) - f(x) - f(y) = x f(y) + y f(x)$ for all $x, y \in X$ if and only if $f = 0$. -/
theorem isFuncEqSolution_self_iff_eq_zero {X : Type*} [CommRing X] [IsDomain X]
    (h2 : IsUniquelyNDivisible 2 X) (h3 : IsUniquelyNDivisible 3 X) (f : X → X) :
    IsFuncEqSolution f f ↔ f = 0 := by
  constructor
  · intro hff
    have h2_ne : (2 : X) ≠ 0 := by simpa using h2.natCast_ne_zero
    have h3_ne : (3 : X) ≠ 0 := by simpa using h3.natCast_ne_zero
    obtain ⟨A₁, A₂, c, hA₁, hA₂, hf1, hf2⟩ :=
      (isFuncEqSolution_iff_exists_two_additive_repr h2 h3 f f).mp hff
    have hA₁_eq : ∀ x : X, A₁ x = c * x := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · rw [hA₁.map_zero, mul_zero]
      · have heq_pos : A₁ x + c * x ^ 2 = A₂ x + x * A₁ x + h3.divEquiv (c * x ^ 3) :=
          (hf1 x).symm.trans (hf2 x)
        have heq_neg : A₁ (-x) + c * (-x) ^ 2 =
            A₂ (-x) + (-x) * A₁ (-x) + h3.divEquiv (c * (-x) ^ 3) :=
          (hf1 (-x)).symm.trans (hf2 (-x))
        have hcube_neg : c * (-x) ^ 3 = -(c * x ^ 3) := by ring
        rw [hA₁.map_neg x, hA₂.map_neg x, hcube_neg, map_neg] at heq_neg
        have hmul : (2 : X) * x * (A₁ x - c * x) = 0 := by
          linear_combination -heq_pos - heq_neg
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2_ne hx))
    have hcube_rel : ∀ x : X, 3 * c * x - 3 * A₂ x = c * x ^ 3 := by
      intro x
      have heq : A₁ x + c * x ^ 2 = A₂ x + x * A₁ x + h3.divEquiv (c * x ^ 3) :=
        (hf1 x).symm.trans (hf2 x)
      rw [hA₁_eq x] at heq
      have h3_cx : (3 : X) * h3.divEquiv (c * x ^ 3) = c * x ^ 3 := by
        simpa using mul_divEquiv_eq h3 (c * x ^ 3)
      linear_combination 3 * heq + h3_cx
    have hA₂_two : A₂ 2 = 2 * A₂ 1 := by
      have h11 := isAdditiveMap_iff.mp hA₂ 1 1
      have h2_eq : (1 : X) + 1 = 2 := by norm_num
      rw [h2_eq, ← two_mul] at h11
      exact h11
    have hc1 := hcube_rel 1
    have hc2 := hcube_rel 2
    rw [hA₂_two] at hc2
    have h6_ne : (6 : X) ≠ 0 := by
      have h6_eq : (6 : X) = 2 * 3 := by norm_num
      rw [h6_eq]
      exact mul_ne_zero h2_ne h3_ne
    have h6c : (6 : X) * c = 0 := by
      linear_combination 2 * hc1 - hc2
    have hc_zero : c = 0 := (mul_eq_zero.mp h6c).resolve_left h6_ne
    ext x
    rw [Pi.zero_apply, hf1 x, hA₁_eq x, hc_zero, zero_mul, zero_add, zero_mul]
  · rintro rfl
    exact isFuncEqSolution_iff.mpr fun _ _ ↦ by simp

end SelfSolution

end Papers.arxiv_1307_0653
