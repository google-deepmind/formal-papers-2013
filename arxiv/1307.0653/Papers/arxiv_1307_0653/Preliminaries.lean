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

public import PaperLib.Analysis.FunctionalEquation.CauchyDifference

/-!
# Preliminaries for General and Alien Solutions

This module formalizes Sections 1 and 2 of Włodzimierz Fechner and Eszter Gselmann,
*General and alien solutions of a functional equation and of a functional inequality*,
`arXiv:1307.0653v1`.

It introduces the core functional equation $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$, the
auxiliary skew-derivation identity $x f(y) + y f(x) = 0$ characterizing alien solutions, and the
associated real functional inequality $g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$. In Section 2,
an integral domain (a commutative unital ring without zero divisors) is represented canonically by
Mathlib's `[CommRing X] [IsDomain X]`. We formalize elementwise $n$-divisibility and unique
$n$-divisibility on abelian groups together with the canonical division automorphism and its ring
and field specializations, the $2$-torsion property of solutions to $x f(y) + y f(x) = 0$ over
integral domains, the $\mathbb{Z}/2\mathbb{Z}$ classification of nonzero solutions, symmetry and
the two-cocycle identity for Cauchy differences, and the dyadic functional-inequality corollaries
yielding subadditive and additive decompositions.

## Main declarations

- `Papers.arxiv_1307_0653.IsFuncEqSolution`,
  `Papers.arxiv_1307_0653.isFuncEqSolution_iff_cauchyDiff`:
  solution predicate $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ on a ring.
- `Papers.arxiv_1307_0653.IsAlienAux`, `Papers.arxiv_1307_0653.IsAlienSolution`,
  `Papers.arxiv_1307_0653.IsAlienSolution.isFuncEqSolution`:
  alien solution predicates ($g$ additive and $x f(y) + y f(x) = 0$) and proof that every alien
  solution solves the functional equation.
- `Papers.arxiv_1307_0653.IsFuncIneqSolution`,
  `Papers.arxiv_1307_0653.isFuncIneqSolution_iff_cauchyDiff`:
  real functional inequality predicate $x f(y) + y f(x) \le g(x + y) - g(x) - g(y)$.
- `Papers.arxiv_1307_0653.IsNDivisibleElem`,
  `Papers.arxiv_1307_0653.isNDivisibleElem_map_addEquiv_iff`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible`,
  `Papers.arxiv_1307_0653.isUniquelyNDivisible_iff_existsUnique`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.of_addEquiv`,
  `Papers.arxiv_1307_0653.isUniquelyNDivisible_iff_of_addEquiv`,
  `Papers.arxiv_1307_0653.isUniquelyNDivisible_two_iff_isUniquelyTwoDivisible`:
  elementwise $n$-divisibility, unique $n$-divisibility on abelian groups, and additive-equivalence
  invariance.
- `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_symm_apply`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.nsmul_divEquiv`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_nsmul`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_eq_iff`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.natCast_mul_divEquiv_one`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_eq_mul_one`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.isUnit_natCast`,
  `Papers.arxiv_1307_0653.isUniquelyNDivisible_ring_iff_isUnit`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.natCast_ne_zero`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_field_eq`,
  `Papers.arxiv_1307_0653.IsUniquelyNDivisible.iterate_divEquiv_field_eq`,
  `Papers.arxiv_1307_0653.isUniquelyNDivisible_of_field_ne_zero`:
  the $n$-division additive equivalence and its commutative-ring and field characterizations.
- `Papers.arxiv_1307_0653.two_nsmul_eq_zero_of_isAlienAux`,
  `Papers.arxiv_1307_0653.two_mul_eq_zero_of_isAlienAux`,
  `Papers.arxiv_1307_0653.eq_zero_of_isAlienAux_of_isNDivisibleElem_two_one`:
  vanishing of $2f$ over an integral domain and vanishing of $f$ when $f(1)$ is divisible by $2$.
- `Papers.arxiv_1307_0653.isAlienAux_id_zmod_two`, `Papers.arxiv_1307_0653.id_zmod_two_ne_zero`,
  `Papers.arxiv_1307_0653.not_isAlienAux_const_one_zmod_two`,
  `Papers.arxiv_1307_0653.not_isAlienAux_add_one_zmod_two`,
  `Papers.arxiv_1307_0653.isAlienAux_zmod_two_iff`:
  complete classification of solutions to $x f(y) + y f(x) = 0$ on `ZMod 2`.
- `Papers.arxiv_1307_0653.cauchyDiff_symm_and_cocycle`,
  `Papers.arxiv_1307_0653.literal_jkt_formula_counterexample_int`:
  symmetry and two-cocycle identity for the Cauchy difference $f(x + y) - f(x) - f(y)$, paired
  with a concrete counterexample on `ℤ` for the printed formula $f(x + y) - f(x) - f(x)$.
- `Papers.arxiv_1307_0653.exists_subadditive_and_biadditive_of_ineq`,
  `Papers.arxiv_1307_0653.exists_additive_and_biadditive_of_ineq`:
  subadditive and additive quadratic-remainder decompositions for solutions of
  $f(x + y) - f(x) - f(y) \ge \phi(x, y)$.

## Source correspondence

- Section 1 (`main.tex`, lines 180–206):
  - Equation $(\ast)$ (line 182): `Papers.arxiv_1307_0653.IsFuncEqSolution`,
    `Papers.arxiv_1307_0653.isFuncEqSolution_def`, `Papers.arxiv_1307_0653.isFuncEqSolution_iff`,
    `Papers.arxiv_1307_0653.isFuncEqSolution_iff_cauchyDiff`.
  - Equation `(1.3)` / `\label{d1}` and alien solutions (lines 188–195):
    `Papers.arxiv_1307_0653.IsAlienAux`, `Papers.arxiv_1307_0653.isAlienAux_def`,
    `Papers.arxiv_1307_0653.isAlienAux_iff`, `Papers.arxiv_1307_0653.IsAlienSolution`,
    `Papers.arxiv_1307_0653.isAlienSolution_def`, `Papers.arxiv_1307_0653.isAlienSolution_iff`,
    `Papers.arxiv_1307_0653.IsAlienSolution.isFuncEqSolution`.
  - Inequality $(\ast\ast)$ (line 204): `Papers.arxiv_1307_0653.IsFuncIneqSolution`,
    `Papers.arxiv_1307_0653.isFuncIneqSolution_def`,
    `Papers.arxiv_1307_0653.isFuncIneqSolution_iff`,
    `Papers.arxiv_1307_0653.isFuncIneqSolution_iff_cauchyDiff`.
- Section 2 (`main.tex`, lines 250–350):
  - Definition 2.1 (lines 250–253): represented canonically by `[CommRing X] [IsDomain X]`.
  - Definition 2.2 (lines 257–260) and unique $n$-divisibility:
    `Papers.arxiv_1307_0653.IsNDivisibleElem`, `Papers.arxiv_1307_0653.isNDivisibleElem_def`,
    `Papers.arxiv_1307_0653.isNDivisibleElem_iff`,
    `Papers.arxiv_1307_0653.isNDivisibleElem_map_addEquiv_iff`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible`,
    `Papers.arxiv_1307_0653.isUniquelyNDivisible_def`,
    `Papers.arxiv_1307_0653.isUniquelyNDivisible_iff`,
    `Papers.arxiv_1307_0653.isUniquelyNDivisible_iff_existsUnique`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.of_addEquiv`,
    `Papers.arxiv_1307_0653.isUniquelyNDivisible_iff_of_addEquiv`,
    `Papers.arxiv_1307_0653.isUniquelyNDivisible_two_iff_isUniquelyTwoDivisible`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_symm_apply`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.nsmul_divEquiv`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_nsmul`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_eq_iff`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_two_eq_divTwoEquiv`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.natCast_mul_divEquiv_one`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_eq_mul_one`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.isUnit_natCast`,
    `Papers.arxiv_1307_0653.isUniquelyNDivisible_ring_iff_isUnit`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.natCast_ne_zero`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.divEquiv_field_eq`,
    `Papers.arxiv_1307_0653.IsUniquelyNDivisible.iterate_divEquiv_field_eq`,
    `Papers.arxiv_1307_0653.isUniquelyNDivisible_of_field_ne_zero`.
  - Lemma 2.1 (`\label{L}`, lines 262–274):
    `Papers.arxiv_1307_0653.two_nsmul_eq_zero_of_isAlienAux`,
    `Papers.arxiv_1307_0653.two_nsmul_apply_eq_zero_of_isAlienAux`,
    `Papers.arxiv_1307_0653.two_mul_eq_zero_of_isAlienAux`,
    `Papers.arxiv_1307_0653.two_mul_apply_eq_zero_of_isAlienAux`.
  - Remark 2.1 (lines 276–280):
    `Papers.arxiv_1307_0653.eq_zero_of_isAlienAux_of_isNDivisibleElem_two_one`,
    `Papers.arxiv_1307_0653.isAlienAux_id_zmod_two`, `Papers.arxiv_1307_0653.id_zmod_two_ne_zero`,
    `Papers.arxiv_1307_0653.not_isAlienAux_const_one_zmod_two`,
    `Papers.arxiv_1307_0653.not_isAlienAux_add_one_zmod_two`,
    `Papers.arxiv_1307_0653.isAlienAux_zmod_two_iff`.
  - Theorem 2.2 (`\label{JKT}`, lines 285–303):
    `Papers.arxiv_1307_0653.cauchyDiff_symm_and_cocycle`,
    `Papers.arxiv_1307_0653.literal_jkt_formula_counterexample_int`.
  - Corollary 2.1 (`\label{c1}`, lines 307–335):
    `Papers.arxiv_1307_0653.exists_subadditive_and_biadditive_of_ineq`.
  - Corollary 2.2 (`\label{c2}`, lines 337–350):
    `Papers.arxiv_1307_0653.exists_additive_and_biadditive_of_ineq`.
-/

@[expose] public section

namespace Papers.arxiv_1307_0653

section AdditiveMaps

/-- A map $f \colon X \to Y$ between additive magmas is **additive** if
$f(x + y) = f(x) + f(y)$ for all $x, y \in X$. -/
def IsAdditiveMap {X Y : Type*} [Add X] [Add Y] (f : X → Y) : Prop :=
  ∀ x y : X, f (x + y) = f x + f y

/-- Logical characterization of `Papers.arxiv_1307_0653.IsAdditiveMap`. -/
@[simp]
theorem isAdditiveMap_iff {X Y : Type*} [Add X] [Add Y] {f : X → Y} :
    IsAdditiveMap f ↔ ∀ x y : X, f (x + y) = f x + f y :=
  Iff.rfl

/-- The zero map is additive. -/
theorem isAdditiveMap_zero {X Y : Type*} [Add X] [AddZeroClass Y] :
    IsAdditiveMap (0 : X → Y) :=
  fun _ _ ↦ (add_zero 0).symm

/-- An additive map between additive groups maps `0` to `0`. -/
theorem IsAdditiveMap.map_zero {X Y : Type*} [AddZeroClass X] [AddGroup Y] {f : X → Y}
    (hf : IsAdditiveMap f) : f 0 = 0 := by
  have h : f 0 + 0 = f 0 + f 0 := by
    rw [add_zero]
    simpa using hf 0 0
  exact (add_left_cancel h).symm

/-- An additive map between additive groups maps `-x` to `-f x`. -/
theorem IsAdditiveMap.map_neg {X Y : Type*} [AddGroup X] [AddGroup Y] {f : X → Y}
    (hf : IsAdditiveMap f) (x : X) : f (-x) = -f x := by
  have h : f (-x) + f x = 0 := by
    rw [← hf (-x) x, neg_add_cancel, hf.map_zero]
  exact eq_neg_of_add_eq_zero_left h

end AdditiveMaps

section CoreEquations

variable {X : Type*} [Ring X]

/-- Predicate asserting that $f, g \colon X \to X$ on a ring $X$ satisfy the functional equation
$g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ for all $x, y \in X$. -/
def IsFuncEqSolution (f g : X → X) : Prop :=
  ∀ x y : X, g (x + y) - g x - g y = x * f y + y * f x

/-- Definitional equality for `Papers.arxiv_1307_0653.IsFuncEqSolution`. -/
theorem isFuncEqSolution_def (f g : X → X) :
    IsFuncEqSolution f g = ∀ x y : X, g (x + y) - g x - g y = x * f y + y * f x :=
  rfl

/-- Logical characterization of `Papers.arxiv_1307_0653.IsFuncEqSolution`. -/
@[simp, grind =]
theorem isFuncEqSolution_iff {f g : X → X} :
    IsFuncEqSolution f g ↔ ∀ x y : X, g (x + y) - g x - g y = x * f y + y * f x :=
  Iff.rfl

/-- Reformulation of `Papers.arxiv_1307_0653.IsFuncEqSolution` in terms of `Function.cauchyDiff`. -/
theorem isFuncEqSolution_iff_cauchyDiff {f g : X → X} :
    IsFuncEqSolution f g ↔ ∀ x y : X, Function.cauchyDiff g x y = x * f y + y * f x :=
  Iff.rfl

/-- Predicate asserting that $f \colon X \to X$ on a ring $X$ satisfies the homogeneous identity
$x f(y) + y f(x) = 0$ for all $x, y \in X$. -/
def IsAlienAux (f : X → X) : Prop :=
  ∀ x y : X, x * f y + y * f x = 0

/-- Definitional equality for `Papers.arxiv_1307_0653.IsAlienAux`. -/
theorem isAlienAux_def (f : X → X) :
    IsAlienAux f = ∀ x y : X, x * f y + y * f x = 0 :=
  rfl

/-- Logical characterization of `Papers.arxiv_1307_0653.IsAlienAux`. -/
@[simp, grind =]
theorem isAlienAux_iff {f : X → X} :
    IsAlienAux f ↔ ∀ x y : X, x * f y + y * f x = 0 :=
  Iff.rfl

/-- Predicate asserting that $(f, g)$ is an **alien solution** of
$g(x + y) - g(x) - g(y) = x f(y) + y f(x)$ on a ring $X$, meaning that $g$ is additive and
$x f(y) + y f(x) = 0$ for all $x, y \in X$. -/
def IsAlienSolution (f g : X → X) : Prop :=
  IsAdditiveMap g ∧ IsAlienAux f

/-- Definitional equality for `Papers.arxiv_1307_0653.IsAlienSolution`. -/
theorem isAlienSolution_def (f g : X → X) :
    IsAlienSolution f g = (IsAdditiveMap g ∧ IsAlienAux f) :=
  rfl

/-- Logical characterization of `Papers.arxiv_1307_0653.IsAlienSolution`. -/
@[simp, grind =]
theorem isAlienSolution_iff {f g : X → X} :
    IsAlienSolution f g ↔ IsAdditiveMap g ∧ IsAlienAux f :=
  Iff.rfl

/-- Every alien solution $(f, g)$ on a ring $X$ satisfies the functional equation
$g(x + y) - g(x) - g(y) = x f(y) + y f(x)$. -/
theorem IsAlienSolution.isFuncEqSolution {f g : X → X} (h : IsAlienSolution f g) :
    IsFuncEqSolution f g := by
  intro x y
  have hg : g (x + y) - g x - g y = 0 := by
    rw [h.1 x y]
    abel
  rw [hg, h.2 x y]

end CoreEquations

section RealInequality

/-- Predicate asserting that $f, g \colon \mathbb{R} \to \mathbb{R}$ satisfy the functional
inequality $x f(y) + y f(x) \le g(x + y) - g(x) - g(y)$ for all $x, y \in \mathbb{R}$. -/
def IsFuncIneqSolution (f g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x * f y + y * f x ≤ g (x + y) - g x - g y

/-- Definitional equality for `Papers.arxiv_1307_0653.IsFuncIneqSolution`. -/
theorem isFuncIneqSolution_def (f g : ℝ → ℝ) :
    IsFuncIneqSolution f g = ∀ x y : ℝ, x * f y + y * f x ≤ g (x + y) - g x - g y :=
  rfl

/-- Logical characterization of `Papers.arxiv_1307_0653.IsFuncIneqSolution`. -/
@[simp, grind =]
theorem isFuncIneqSolution_iff {f g : ℝ → ℝ} :
    IsFuncIneqSolution f g ↔ ∀ x y : ℝ, x * f y + y * f x ≤ g (x + y) - g x - g y :=
  Iff.rfl

/-- Reformulation of `Papers.arxiv_1307_0653.IsFuncIneqSolution` in terms of
`Function.cauchyDiff`. -/
theorem isFuncIneqSolution_iff_cauchyDiff {f g : ℝ → ℝ} :
    IsFuncIneqSolution f g ↔ ∀ x y : ℝ, x * f y + y * f x ≤ Function.cauchyDiff g x y :=
  Iff.rfl

end RealInequality

section AddCommGroupDivisibility

/-- An element $x$ of an abelian group $G$ is **divisible by $n$** if $x = n \bullet y$ for some
$y \in G$. -/
def IsNDivisibleElem {G : Type*} [AddCommGroup G] (n : ℕ) (x : G) : Prop :=
  ∃ y : G, x = n • y

/-- Definitional equality for `Papers.arxiv_1307_0653.IsNDivisibleElem`. -/
theorem isNDivisibleElem_def {G : Type*} [AddCommGroup G] (n : ℕ) (x : G) :
    IsNDivisibleElem n x = ∃ y : G, x = n • y :=
  rfl

/-- Logical characterization of `Papers.arxiv_1307_0653.IsNDivisibleElem`. -/
@[simp, grind =]
theorem isNDivisibleElem_iff {G : Type*} [AddCommGroup G] {n : ℕ} {x : G} :
    IsNDivisibleElem n x ↔ ∃ y : G, x = n • y :=
  Iff.rfl

/-- Elementwise $n$-divisibility is preserved and reflected by additive equivalences. -/
theorem isNDivisibleElem_map_addEquiv_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (n : ℕ) (x : G) :
    IsNDivisibleElem n (e x) ↔ IsNDivisibleElem n x := by
  simp only [isNDivisibleElem_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨e.symm z, ?_⟩
    apply e.injective
    rw [map_nsmul, e.apply_symm_apply]
    exact hz
  · rintro ⟨y, rfl⟩
    exact ⟨e y, map_nsmul e n y⟩

/-- An abelian group $G$ is **uniquely $n$-divisible** if scalar multiplication
$y \mapsto n \bullet y$ is bijective on $G$. -/
def IsUniquelyNDivisible (n : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  Function.Bijective (fun y : G ↦ n • y)

/-- Definitional equality for `Papers.arxiv_1307_0653.IsUniquelyNDivisible`. -/
theorem isUniquelyNDivisible_def (n : ℕ) (G : Type*) [AddCommGroup G] :
    IsUniquelyNDivisible n G = Function.Bijective (fun y : G ↦ n • y) :=
  rfl

/-- Bijectivity characterization of `Papers.arxiv_1307_0653.IsUniquelyNDivisible`. -/
theorem isUniquelyNDivisible_iff {n : ℕ} {G : Type*} [AddCommGroup G] :
    IsUniquelyNDivisible n G ↔ Function.Bijective (fun y : G ↦ n • y) :=
  Iff.rfl

/-- Unique-existence characterization of `Papers.arxiv_1307_0653.IsUniquelyNDivisible`: every $x
\in G$
admits a unique $y \in G$ with $n \bullet y = x$. -/
theorem isUniquelyNDivisible_iff_existsUnique {n : ℕ} {G : Type*} [AddCommGroup G] :
    IsUniquelyNDivisible n G ↔ ∀ x : G, ∃! y : G, n • y = x := by
  rw [isUniquelyNDivisible_iff, Function.bijective_iff_existsUnique]

/-- Unique $n$-divisibility transfers along an additive equivalence `e : G ≃+ H`. -/
theorem IsUniquelyNDivisible.of_addEquiv {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (hn : IsUniquelyNDivisible n G) (e : G ≃+ H) : IsUniquelyNDivisible n H := by
  rw [isUniquelyNDivisible_iff] at hn ⊢
  have he : (fun y : H ↦ n • y) = e ∘ (fun x : G ↦ n • x) ∘ e.symm := by
    ext y
    simp
  rw [he]
  exact e.bijective.comp (hn.comp e.symm.bijective)

/-- Equivalence of `Papers.arxiv_1307_0653.IsUniquelyNDivisible` across `e : G ≃+ H`. -/
theorem isUniquelyNDivisible_iff_of_addEquiv {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : IsUniquelyNDivisible n G ↔ IsUniquelyNDivisible n H :=
  ⟨fun hn ↦ hn.of_addEquiv e, fun hn ↦ hn.of_addEquiv e.symm⟩

/-- Equivalence between `Papers.arxiv_1307_0653.IsUniquelyNDivisible 2 G` and
`TauCeti.IsUniquelyTwoDivisible G`. -/
theorem isUniquelyNDivisible_two_iff_isUniquelyTwoDivisible {G : Type*} [AddCommGroup G] :
    IsUniquelyNDivisible 2 G ↔ TauCeti.IsUniquelyTwoDivisible G := by
  rw [isUniquelyNDivisible_iff, TauCeti.isUniquelyTwoDivisible_iff]
  have heq : (fun y : G ↦ (2 : ℕ) • y) = fun y : G ↦ (2 : ℤ) • y := by
    ext y
    rw [two_nsmul, two_zsmul]
  rw [heq]

namespace IsUniquelyNDivisible

/-- Canonical additive equivalence $G \simeq_+ G$ inverse to $y \mapsto n \bullet y$ on a uniquely
$n$-divisible abelian group. -/
noncomputable def divEquiv {n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : IsUniquelyNDivisible n G) : G ≃+ G :=
  AddEquiv.symm
    { Equiv.ofBijective (fun y : G ↦ n • y) (isUniquelyNDivisible_iff.mp hn) with
      map_add' := fun x y ↦ smul_add n x y }

/-- The inverse of `hn.divEquiv` is scalar multiplication by $n$: `hn.divEquiv.symm x = n • x`. -/
@[simp]
theorem divEquiv_symm_apply {n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : IsUniquelyNDivisible n G) (x : G) :
    hn.divEquiv.symm x = n • x :=
  rfl

/-- Scaling `hn.divEquiv x` by $n$ recovers $x$. -/
@[simp]
theorem nsmul_divEquiv {n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : IsUniquelyNDivisible n G) (x : G) :
    n • hn.divEquiv x = x :=
  hn.divEquiv.symm_apply_apply x

/-- Applying `hn.divEquiv` to $n \bullet x$ recovers $x$. -/
@[simp]
theorem divEquiv_nsmul {n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : IsUniquelyNDivisible n G) (x : G) :
    hn.divEquiv (n • x) = x :=
  hn.divEquiv.apply_symm_apply x

/-- Characterization of `divEquiv`: `hn.divEquiv x = y` if and only if `n • y = x`. -/
theorem divEquiv_eq_iff {n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : IsUniquelyNDivisible n G) {x y : G} :
    hn.divEquiv x = y ↔ n • y = x := by
  constructor
  · rintro rfl
    exact hn.nsmul_divEquiv x
  · rintro rfl
    exact hn.divEquiv_nsmul y

/-- Agreement between `divEquiv` for $n = 2$ and `TauCeti.IsUniquelyTwoDivisible.divTwoEquiv`. -/
theorem divEquiv_two_eq_divTwoEquiv {G : Type*} [AddCommGroup G]
    (h2 : IsUniquelyNDivisible 2 G) (x : G) :
    h2.divEquiv x =
      (isUniquelyNDivisible_two_iff_isUniquelyTwoDivisible.mp h2).divTwoEquiv x := by
  symm
  rw [TauCeti.IsUniquelyTwoDivisible.divTwoEquiv_eq_iff]
  exact h2.nsmul_divEquiv x

end IsUniquelyNDivisible

export IsUniquelyNDivisible (divEquiv_symm_apply nsmul_divEquiv divEquiv_nsmul divEquiv_eq_iff)

end AddCommGroupDivisibility

section CommRingDivisibility

/-- In a commutative ring $X$ uniquely divisible by $n$, `hn.divEquiv 1` is the multiplicative
inverse of `(n : X)`. -/
theorem IsUniquelyNDivisible.natCast_mul_divEquiv_one {n : ℕ} {X : Type*} [CommRing X]
    (hn : IsUniquelyNDivisible n X) :
    (n : X) * hn.divEquiv 1 = 1 := by
  rw [← nsmul_eq_mul, hn.nsmul_divEquiv]

/-- In a commutative ring $X$ uniquely divisible by $n$, `hn.divEquiv x` equals
`hn.divEquiv 1 * x`. -/
theorem IsUniquelyNDivisible.divEquiv_eq_mul_one {n : ℕ} {X : Type*} [CommRing X]
    (hn : IsUniquelyNDivisible n X) (x : X) :
    hn.divEquiv x = hn.divEquiv 1 * x := by
  rw [hn.divEquiv_eq_iff, nsmul_eq_mul, ← mul_assoc, hn.natCast_mul_divEquiv_one, one_mul]

/-- If a commutative ring $X$ is uniquely $n$-divisible, then `(n : X)` is a unit in $X$. -/
theorem IsUniquelyNDivisible.isUnit_natCast {n : ℕ} {X : Type*} [CommRing X]
    (hn : IsUniquelyNDivisible n X) :
    IsUnit (n : X) :=
  IsUnit.of_mul_eq_one (hn.divEquiv 1) hn.natCast_mul_divEquiv_one

/-- A commutative ring $X$ is uniquely $n$-divisible as an additive group if and only if `(n : X)`
is a unit in $X$. -/
theorem isUniquelyNDivisible_ring_iff_isUnit {n : ℕ} {X : Type*} [CommRing X] :
    IsUniquelyNDivisible n X ↔ IsUnit (n : X) := by
  constructor
  · exact IsUniquelyNDivisible.isUnit_natCast
  · rintro ⟨u, hu⟩
    rw [isUniquelyNDivisible_iff]
    have hfun : (fun y : X ↦ n • y) = fun y : X ↦ (u : X) * y := by
      ext y
      rw [nsmul_eq_mul, hu]
    rw [hfun]
    refine ⟨fun y₁ y₂ h ↦ ?_, fun x ↦ ⟨↑u⁻¹ * x, ?_⟩⟩
    · dsimp only at h
      calc
        y₁ = ↑u⁻¹ * ((u : X) * y₁) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑u⁻¹ * ((u : X) * y₂) := by rw [h]
        _ = y₂ := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · dsimp only
      rw [← mul_assoc, Units.mul_inv, one_mul]

/-- In a nontrivial commutative ring $X$ uniquely divisible by $n$, `(n : X)` is nonzero. -/
theorem IsUniquelyNDivisible.natCast_ne_zero {n : ℕ} {X : Type*} [CommRing X] [Nontrivial X]
    (hn : IsUniquelyNDivisible n X) :
    (n : X) ≠ 0 :=
  hn.isUnit_natCast.ne_zero

end CommRingDivisibility

section FieldDivisibility

/-- Over a field $K$ uniquely divisible by $n$, `hn.divEquiv x` equals `(1 / (n : K)) * x`. -/
theorem IsUniquelyNDivisible.divEquiv_field_eq {n : ℕ} {K : Type*} [Field K]
    (hn : IsUniquelyNDivisible n K) (x : K) :
    hn.divEquiv x = (1 / (n : K)) * x := by
  have hne : (n : K) ≠ 0 := hn.natCast_ne_zero
  have hone : hn.divEquiv 1 = 1 / (n : K) := by
    field_simp [hne]
    rw [mul_comm]
    exact hn.natCast_mul_divEquiv_one
  rw [hn.divEquiv_eq_mul_one, hone]

/-- Over a field $K$ uniquely divisible by $n$, the $k$-fold iterate `(hn.divEquiv^[k]) x` equals
$x / n^k$. -/
theorem IsUniquelyNDivisible.iterate_divEquiv_field_eq {n : ℕ} {K : Type*} [Field K]
    (hn : IsUniquelyNDivisible n K) (k : ℕ) (x : K) :
    (hn.divEquiv^[k]) x = x / (n : K) ^ k := by
  have hne : (n : K) ≠ 0 := hn.natCast_ne_zero
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hn.divEquiv_field_eq, pow_succ]
    field_simp [hne]

/-- Over a field $K$, if `(n : K) ≠ 0`, then $K$ is uniquely $n$-divisible. -/
theorem isUniquelyNDivisible_of_field_ne_zero {n : ℕ} {K : Type*} [Field K]
    (h : (n : K) ≠ 0) :
    IsUniquelyNDivisible n K :=
  isUniquelyNDivisible_ring_iff_isUnit.mpr (IsUnit.mk0 (n : K) h)

end FieldDivisibility

section AlienTwoTorsion

private lemma eq_zero_of_isAlienAux_of_map_one_eq_zero {X : Type*} [Ring X] {f : X → X}
    (hf : IsAlienAux f) (h1 : f 1 = 0) (x : X) :
    f x = 0 := by
  have hx := hf x 1
  rw [h1, mul_zero, zero_add, one_mul] at hx
  exact hx

section IntegralDomain

variable {X : Type*} [CommRing X] [IsDomain X]

/-- Pointwise $2$-torsion of solutions to $x f(y) + y f(x) = 0$ on an integral domain $X$:
$2 \cdot f(x) = 0$ for every $x \in X$. -/
theorem two_mul_apply_eq_zero_of_isAlienAux {f : X → X} (hf : IsAlienAux f) (x : X) :
    2 * f x = 0 := by
  have h11 : (2 : X) * f 1 = 0 := by
    have h := hf 1 1
    simpa only [one_mul, ← two_mul] using h
  rcases mul_eq_zero.mp h11 with h2 | hf1
  · rw [h2, zero_mul]
  · rw [eq_zero_of_isAlienAux_of_map_one_eq_zero hf hf1 x, mul_zero]

/-- Pointwise additive $2$-torsion of solutions to $x f(y) + y f(x) = 0$ on an integral domain $X$:
$2 \bullet f(x) = 0$ for every $x \in X$. -/
theorem two_nsmul_apply_eq_zero_of_isAlienAux {f : X → X} (hf : IsAlienAux f) (x : X) :
    2 • f x = 0 := by
  rw [two_nsmul, ← two_mul]
  exact two_mul_apply_eq_zero_of_isAlienAux hf x

/-- On an integral domain $X$, every map $f \colon X \to X$ satisfying $x f(y) + y f(x) = 0$
satisfies $2 \bullet f = 0$. -/
theorem two_nsmul_eq_zero_of_isAlienAux {f : X → X} (hf : IsAlienAux f) :
    2 • f = 0 := by
  ext x
  exact two_nsmul_apply_eq_zero_of_isAlienAux hf x

/-- On an integral domain $X$, every map $f \colon X \to X$ satisfying $x f(y) + y f(x) = 0$
satisfies $2 f = 0$. -/
theorem two_mul_eq_zero_of_isAlienAux {f : X → X} (hf : IsAlienAux f) :
    2 * f = 0 := by
  ext x
  exact two_mul_apply_eq_zero_of_isAlienAux hf x

/-- On an integral domain $X$, if $f \colon X \to X$ satisfies $x f(y) + y f(x) = 0$ and the single
value $f(1)$ is divisible by $2$, then $f = 0$. -/
theorem eq_zero_of_isAlienAux_of_isNDivisibleElem_two_one {f : X → X}
    (hf : IsAlienAux f) (hdiv : IsNDivisibleElem 2 (f 1)) :
    f = 0 := by
  obtain ⟨y, hy⟩ := isNDivisibleElem_iff.mp hdiv
  have h11 : (2 : X) * f 1 = 0 := by
    have h := hf 1 1
    simpa only [one_mul, ← two_mul] using h
  have hf1 : f 1 = 0 := by
    rcases mul_eq_zero.mp h11 with h2 | hf1
    · rw [hy, two_nsmul, ← two_mul, h2, zero_mul]
    · exact hf1
  ext x
  exact eq_zero_of_isAlienAux_of_map_one_eq_zero hf hf1 x

end IntegralDomain

/-- On `ZMod 2`, the identity map $x \mapsto x$ satisfies $x f(y) + y f(x) = 0$ for all $x, y$. -/
theorem isAlienAux_id_zmod_two : IsAlienAux (id : ZMod 2 → ZMod 2) := by
  intro x y
  simp only [id_eq]
  rw [mul_comm y x, ← two_mul]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul]

/-- The identity map on `ZMod 2` is nonzero. -/
theorem id_zmod_two_ne_zero : (id : ZMod 2 → ZMod 2) ≠ 0 := by
  intro h
  have h1 : (1 : ZMod 2) = 0 := congrFun h 1
  exact one_ne_zero h1

/-- The constant map $x \mapsto 1$ on `ZMod 2` does not satisfy $x f(y) + y f(x) = 0$. -/
theorem not_isAlienAux_const_one_zmod_two :
    ¬ IsAlienAux (fun _ : ZMod 2 ↦ (1 : ZMod 2)) := by
  intro h
  have h10 := h 1 0
  simp only [mul_one, add_zero] at h10
  exact one_ne_zero h10

/-- The affine translation $x \mapsto x + 1$ on `ZMod 2` does not satisfy
$x f(y) + y f(x) = 0$. -/
theorem not_isAlienAux_add_one_zmod_two :
    ¬ IsAlienAux (fun x : ZMod 2 ↦ x + 1) := by
  intro h
  have h10 := h 1 0
  simp only [zero_add, mul_one] at h10
  exact one_ne_zero h10

private lemma eq_zero_or_eq_one_zmod_two (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Complete classification on `ZMod 2`: a self-map $f \colon \mathbb{Z}/2\mathbb{Z} \to
\mathbb{Z}/2\mathbb{Z}$ satisfies $x f(y) + y f(x) = 0$ for all $x, y$ if and only if $f = 0$ or
$f = \mathrm{id}$. -/
theorem isAlienAux_zmod_two_iff (f : ZMod 2 → ZMod 2) :
    IsAlienAux f ↔ f = 0 ∨ f = id := by
  constructor
  · intro hf
    have hf0 : f 0 = 0 := by
      have h10 := hf 1 0
      simpa only [one_mul, zero_mul, add_zero] using h10
    rcases eq_zero_or_eq_one_zmod_two (f 1) with hf1 | hf1
    · left
      ext x
      fin_cases x
      · exact hf0
      · exact hf1
    · right
      ext x
      fin_cases x
      · exact hf0
      · exact hf1
  · rintro (rfl | rfl)
    · intro x y
      simp
    · exact isAlienAux_id_zmod_two

end AlienTwoTorsion

section CauchyDiffCocycle

/-- For any function $f \colon X \to X$ on an abelian group $X$, the Cauchy difference
$F(x, y) = f(x + y) - f(x) - f(y)$ is symmetric and satisfies the additive two-cocycle identity
$F(x + y, z) + F(x, y) = F(x, y + z) + F(y, z)$ for all $x, y, z \in X$. -/
theorem cauchyDiff_symm_and_cocycle {X : Type*} [AddCommGroup X] (f : X → X) :
    let F : X × X → X := fun p ↦ f (p.1 + p.2) - f p.1 - f p.2
    (∀ x y : X, F (x, y) = F (y, x)) ∧
      (∀ x y z : X, F (x + y, z) + F (x, y) = F (x, y + z) + F (y, z)) :=
  ⟨fun x y ↦ Function.cauchyDiffProd_comm f x y,
    fun x y z ↦ Function.isAddTwoCocycleProd_cauchyDiffProd f x y z⟩

/-- On the abelian group $X = \mathbb{Z}$ with $f = \mathrm{id}$, the literal expression
$F_{\mathrm{lit}}(x, y) = x + y - x - x$ (corresponding to $f(x + y) - f(x) - f(x)$) is neither
symmetric nor a solution of the additive two-cocycle equation. -/
theorem literal_jkt_formula_counterexample_int :
    let F_lit : ℤ × ℤ → ℤ := fun p ↦ p.1 + p.2 - p.1 - p.1
    (∃ x y : ℤ, F_lit (x, y) ≠ F_lit (y, x)) ∧
      (∃ x y z : ℤ, F_lit (x + y, z) + F_lit (x, y) ≠ F_lit (x, y + z) + F_lit (y, z)) := by
  dsimp only
  refine ⟨⟨0, 1, by decide⟩, ⟨1, 0, 0, by decide⟩⟩

end CauchyDiffCocycle

section FechnerCorollaries

/-- Let $X$ be an abelian group and suppose $f \colon X \to \mathbb{R}$ and
$\phi \colon X \times X \to \mathbb{R}$ satisfy $f(x + y) - f(x) - f(y) \ge \phi(x, y)$,
$\phi(x, -y) \ge -\phi(x, y)$,
$\limsup_{n \to \infty} 4^{-n} \phi(2^n x, 2^n x) < +\infty$ in $\overline{\mathbb{R}}$,
$\liminf_{n \to \infty} 4^{-n} \phi(2^n x, 2^n y) \ge \phi(x, y)$ in $\overline{\mathbb{R}}$, and
$\phi(-x, -y) = \phi(x, y)$ for all $x, y \in X$. Then there exists a subadditive map
$A \colon X \to \mathbb{R}$ such that $f(x) = \tfrac{1}{2}\phi(x, x) - A(x)$ for all $x \in X$,
and $\phi$ is biadditive and symmetric. -/
theorem exists_subadditive_and_biadditive_of_ineq {X : Type*} [AddCommGroup X]
    {f : X → ℝ} {ϕ : X × X → ℝ}
    (hmain : ∀ x y : X, ϕ (x, y) ≤ f (x + y) - f x - f y)
    (hNP : ∀ x y : X, -ϕ (x, y) ≤ ϕ (x, -y))
    (hlim_sup : ∀ x : X, Filter.limsup
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • x) : ℝ) : EReal))
      Filter.atTop < ⊤)
    (hlim_inf : ∀ x y : X, ((ϕ (x, y) : ℝ) : EReal) ≤ Filter.liminf
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • y) : ℝ) : EReal))
      Filter.atTop)
    (hneg : ∀ x y : X, ϕ (-x, -y) = ϕ (x, y)) :
    (∃ A : X → ℝ, Subadditive A ∧ ∀ x : X, f x = (1 / 2 : ℝ) * ϕ (x, x) - A x) ∧
      Function.IsBiadditiveProd ϕ ∧ (∀ x y : X, ϕ (x, y) = ϕ (y, x)) := by
  obtain ⟨hbi, hsym, hA⟩ :=
    Function.exists_subadditive_and_biadditive_of_cauchyDiff_ge
      (fun x y ↦ by simpa only [Function.cauchyDiff_apply] using hmain x y)
      hNP hlim_sup hlim_inf hneg
  exact ⟨hA, hbi, hsym⟩

/-- Let $X$ be a uniquely $2$-divisible abelian group and suppose $f \colon X \to \mathbb{R}$ and
$\phi \colon X \times X \to \mathbb{R}$ satisfy $f(x + y) - f(x) - f(y) \ge \phi(x, y)$,
$\phi(x, -y) \ge -\phi(x, y)$, $\phi(2x, 2x) \le 4\phi(x, x)$, and for every $x \in X$ there
exists $k_0 \in \mathbb{N}$ such that $f(x / 2^k) + f((-x) / 2^k) \ge 0$ for all $k \ge k_0$.
Then there exists an additive map $a \colon X \to \mathbb{R}$ such that
$f(x) = \tfrac{1}{2}\phi(x, x) + a(x)$ for all $x \in X$, and $\phi$ is biadditive and
symmetric. -/
theorem exists_additive_and_biadditive_of_ineq {X : Type*} [AddCommGroup X]
    (h2 : IsUniquelyNDivisible 2 X) {f : X → ℝ} {ϕ : X × X → ℝ}
    (hmain : ∀ x y : X, ϕ (x, y) ≤ f (x + y) - f x - f y)
    (hNP : ∀ x y : X, -ϕ (x, y) ≤ ϕ (x, -y))
    (h2W : ∀ x : X, ϕ (2 • x, 2 • x) ≤ 4 * ϕ (x, x))
    (h0WE : ∀ x : X, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      0 ≤ f ((h2.divEquiv^[k]) x) + f ((h2.divEquiv^[k]) (-x))) :
    (∃ a : X → ℝ, IsAdditiveMap a ∧ ∀ x : X, f x = (1 / 2 : ℝ) * ϕ (x, x) + a x) ∧
      Function.IsBiadditiveProd ϕ ∧ (∀ x y : X, ϕ (x, y) = ϕ (y, x)) := by
  let h2' : TauCeti.IsUniquelyTwoDivisible X :=
    isUniquelyNDivisible_two_iff_isUniquelyTwoDivisible.mp h2
  have hdiv_eq : (h2.divEquiv : X → X) = h2'.divTwoEquiv := by
    ext y
    exact h2.divEquiv_two_eq_divTwoEquiv y
  obtain ⟨hbi, hsym, a, ha_add, hfa⟩ :=
    Function.exists_additive_and_biadditive_of_cauchyDiff_ge h2'
      (fun x y ↦ by simpa only [Function.cauchyDiff_apply] using hmain x y)
      hNP h2W (by simpa only [hdiv_eq] using h0WE)
  have ha' : IsAdditiveMap a := by
    intro x y
    exact ha_add x y
  exact ⟨⟨a, ha', hfa⟩, hbi, hsym⟩

end FechnerCorollaries

end Papers.arxiv_1307_0653
