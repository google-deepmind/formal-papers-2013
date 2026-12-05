module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Irving, Forrest Green, "A
   deterministic pseudorandom perturbation scheme for arbitrary polynomial predicates",
   arXiv:1308.1986, https://arxiv.org/abs/1308.1986. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-8 Circular Arc Predicates (`arXiv:1308.1986`, App. B)

Formalizes Appendix B of Geoffrey Irving and Forrest Green, *"A deterministic pseudorandom
perturbation scheme for arbitrary polynomial predicates"* (`arXiv:1308.1986`,
`main.tex:410–545`): the algebraic parameterization of two-circle intersections, exact
radical elimination for comparing the `y`-coordinates of two intersections on a common circle,
the degree-`≤ 8` and degree-`≤ 6` polynomial factorizations (`main.tex:507–514, 536–539`),
explicit `MvPolynomial` total-degree bounds, and the degree-`12` four-circle quotient
(`main.tex:540–541`).

## Main definitions

- `Circle2D`, `onCircle`, `rot90`, `alphaHat`, `betaHatSq`, `circleIntersection`: planar
  circles, left `90°` rotation, scaled intersection parameters, and explicit intersection
  points (`main.tex:431–472`).
- `radL1`, `radL2`, `radE`, `radicalSignDecision`: algebraic invariants and complete
  sign-exhaustive polynomial decision predicate for `0 < A + B₁ √C₁ + B₂ √C₂`
  (`main.tex:483–532`).
- `circleA`, `circleB1`, `circleB2`, `circleQ1`, `circleQ1Swap`, `circleQ2`, `circleEPlus`,
  `circleEMinus`: the factored three-circle predicate expressions (`main.tex:482, 507–514,
  536–538`).
- `threeCircleParams`, `polyA`, `polyB1`, `polyB2`, `polyQ1`, `polyQ1Swap`, `polyQ2`,
  `polyEPlus`, `polyEMinus`: explicit `MvPolynomial (Fin 9) ℤ` realizations of all predicate
  polynomials.
- `fourCircleA`, `fourCircleS`, `fourCircleQ12`, `fourCircleParams`, `polyFourCircleQ12`:
  four-circle algebraic expressions and the explicit degree-`≤ 12` quotient after dividing by
  `c_{01}^4 c_{23}^4` (`main.tex:540–541`).

## Main results

- `mem_circle_inter_iff`, `onCircle_circleIntersection`, `circleIntersection_exhaustive`:
  exact algebraic characterization of circle–circle intersections (`main.tex:431–472`).
- `zero_lt_add_sqrt_add_sqrt_iff`: complete exact elimination of both square roots from
  `0 < A + B₁ √C₁ + B₂ √C₂` valid across all sign cases (`main.tex:486–532`).
- `threeCircle_radL1_factor`, `threeCircle_radL1_swap_factor`, `threeCircle_radL2_factor`,
  `threeCircle_radE_factor`: exact polynomial factorizations over any `CommRing`
  (`main.tex:507–514, 536–538`).
- `totalDegree_polyQ1_le`, `totalDegree_polyQ2_le`, `totalDegree_polyEPlus_le`,
  `totalDegree_polyEMinus_le`, `circleIntersection_y_lt_iff_deg8`,
  `circleIntersection_y_lt_iff_mvPoly_deg8`: complete reduction of the three-circle
  intersection `y`-comparison to signs of `MvPolynomial (Fin 9) ℤ` polynomials of total
  degree `≤ 8` (`main.tex:415, 516, 536–539`).
- `fourCircle_radE_factor`, `totalDegree_polyFourCircleQ12_le`, `aeval_polyFourCircleQ12`:
  divisibility of the four-circle analog of `E` by `c_{01}^4 c_{23}^4` with quotient of total
  degree `≤ 12` (`main.tex:540–541`).
-/

public section

namespace Papers.arxiv_1308_1986

open MvPolynomial

/-! ### Subsection B.1: Intersection of two circles (`main.tex:429–472`) -/

/-- A circle in the Euclidean plane with center `(cx, cy)` and radius `r` (`main.tex:431`). -/
@[ext]
structure Circle2D where
  /-- The `x`-coordinate of the center. -/
  cx : ℝ
  /-- The `y`-coordinate of the center. -/
  cy : ℝ
  /-- The radius. -/
  r : ℝ

/-- Predicate stating that `p ∈ ℝ²` lies on circle `C`: `(p - c)² = r²` (`main.tex:440`). -/
def onCircle (C : Circle2D) (p : ℝ × ℝ) : Prop :=
  (p.1 - C.cx) ^ 2 + (p.2 - C.cy) ^ 2 = C.r ^ 2

/-- Left `90°` rotation `v^⊥ = (-v_y, v_x)` (`main.tex:437`). -/
def rot90 (v : ℝ × ℝ) : ℝ × ℝ :=
  (-v.2, v.1)

/-- Horizontal center displacement `c_{01x} = c_{1x} - c_{0x}` (`main.tex:431`). -/
def diffX (C₀ C₁ : Circle2D) : ℝ :=
  C₁.cx - C₀.cx

/-- Vertical center displacement `c_{01y} = c_{1y} - c_{0y}` (`main.tex:431`). -/
def diffY (C₀ C₁ : Circle2D) : ℝ :=
  C₁.cy - C₀.cy

/-- Squared distance `c_{01}² = c_{01x}² + c_{01y}²` between centers of `C₀` and `C₁`. -/
def sqDist (C₀ C₁ : Circle2D) : ℝ :=
  diffX C₀ C₁ ^ 2 + diffY C₀ C₁ ^ 2

/-- Scaled radial coordinate `α̂ = 2 c_{01}² α = c_{01}² + r₀² - r₁²` (`main.tex:451, 468`). -/
def alphaHat (C₀ C₁ : Circle2D) : ℝ :=
  sqDist C₀ C₁ + C₀.r ^ 2 - C₁.r ^ 2

/-- Discriminant `β̂² = (2 c_{01}² β)² = 4 r₀² c_{01}² - α̂²` (`main.tex:461, 469`). -/
def betaHatSq (C₀ C₁ : Circle2D) : ℝ :=
  4 * C₀.r ^ 2 * sqDist C₀ C₁ - alphaHat C₀ C₁ ^ 2

/-- Explicit intersection point `p_{01} = c₀ + α c_{01} + β c_{01}^⊥` with chosen branch sign
`s ∈ {-1, +1}` (`main.tex:467–472`). -/
noncomputable def circleIntersection (C₀ C₁ : Circle2D) (s : ℝ) : ℝ × ℝ :=
  let d := 2 * sqDist C₀ C₁
  let α := alphaHat C₀ C₁ / d
  let β := s * Real.sqrt (betaHatSq C₀ C₁) / d
  (C₀.cx + α * diffX C₀ C₁ - β * diffY C₀ C₁,
   C₀.cy + α * diffY C₀ C₁ + β * diffX C₀ C₁)

/-- `sqDist C₀ C₁` is always nonnegative. -/
theorem sqDist_nonneg (C₀ C₁ : Circle2D) : 0 ≤ sqDist C₀ C₁ := by
  unfold sqDist
  positivity

/-- Distinct centers imply strictly positive squared distance. -/
theorem sqDist_pos_of_ne (C₀ C₁ : Circle2D) (h : C₀.cx ≠ C₁.cx ∨ C₀.cy ≠ C₁.cy) :
    0 < sqDist C₀ C₁ := by
  unfold sqDist diffX diffY
  rcases h with hx | hy
  · have h1 : 0 < (C₁.cx - C₀.cx) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.symm)
    linarith [sq_nonneg (C₁.cy - C₀.cy)]
  · have h2 : 0 < (C₁.cy - C₀.cy) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy.symm)
    linarith [sq_nonneg (C₁.cx - C₀.cx)]

/-- **Exact algebraic characterization of two-circle intersections (`main.tex:431–472`)**:
for circles with `c_{01}² ≠ 0`, a point `p` lies on both `C₀` and `C₁` iff it has the
parameterization `p = c₀ + α c_{01} + β c_{01}^⊥` with `2 c_{01}² α = α̂` and
`(2 c_{01}² β)² = β̂²`. -/
theorem mem_circle_inter_iff {C₀ C₁ : Circle2D} (hd : sqDist C₀ C₁ ≠ 0) (p : ℝ × ℝ) :
    (onCircle C₀ p ∧ onCircle C₁ p) ↔
      ∃ α β : ℝ,
        p.1 = C₀.cx + α * diffX C₀ C₁ - β * diffY C₀ C₁ ∧
        p.2 = C₀.cy + α * diffY C₀ C₁ + β * diffX C₀ C₁ ∧
        2 * sqDist C₀ C₁ * α = alphaHat C₀ C₁ ∧
        (2 * sqDist C₀ C₁ * β) ^ 2 = betaHatSq C₀ C₁ := by
  unfold sqDist diffX diffY at hd
  unfold onCircle betaHatSq alphaHat sqDist diffX diffY
  set dx : ℝ := C₁.cx - C₀.cx
  set dy : ℝ := C₁.cy - C₀.cy
  set q : ℝ := dx ^ 2 + dy ^ 2
  constructor
  · rintro ⟨h0, h1⟩
    let α : ℝ := ((p.1 - C₀.cx) * dx + (p.2 - C₀.cy) * dy) / q
    let β : ℝ := (-(p.1 - C₀.cx) * dy + (p.2 - C₀.cy) * dx) / q
    have hpx : p.1 = C₀.cx + α * dx - β * dy := by
      dsimp only [α, β]
      field_simp [hd]
      ring
    have hpy : p.2 = C₀.cy + α * dy + β * dx := by
      dsimp only [α, β]
      field_simp [hd]
      ring
    have hα : 2 * q * α = q + C₀.r ^ 2 - C₁.r ^ 2 := by
      dsimp only [α]
      have hsub :
          (p.1 - C₁.cx) ^ 2 + (p.2 - C₁.cy) ^ 2 - ((p.1 - C₀.cx) ^ 2 + (p.2 - C₀.cy) ^ 2) =
            q - 2 * ((p.1 - C₀.cx) * dx + (p.2 - C₀.cy) * dy) := by
        dsimp only [q, dx, dy]
        ring
      have hsub' : C₁.r ^ 2 - C₀.r ^ 2 =
          q - 2 * ((p.1 - C₀.cx) * dx + (p.2 - C₀.cy) * dy) := by
        rw [← h1, ← h0, hsub]
      field_simp [hd]
      linarith
    have hβ : (2 * q * β) ^ 2 = 4 * C₀.r ^ 2 * q - (q + C₀.r ^ 2 - C₁.r ^ 2) ^ 2 := by
      have hnorm :
          (2 * q * α) ^ 2 + (2 * q * β) ^ 2 =
            4 * q * ((p.1 - C₀.cx) ^ 2 + (p.2 - C₀.cy) ^ 2) := by
        dsimp only [α, β]
        field_simp [hd]
        dsimp only [q]
        ring
      rw [h0, hα] at hnorm
      linarith
    exact ⟨α, β, hpx, hpy, hα, hβ⟩
  · rintro ⟨α, β, hpx, hpy, hα, hβ⟩
    have h0_eq : 4 * q * ((p.1 - C₀.cx) ^ 2 + (p.2 - C₀.cy) ^ 2) = 4 * q * C₀.r ^ 2 := by
      have h1 : 4 * q * ((p.1 - C₀.cx) ^ 2 + (p.2 - C₀.cy) ^ 2) =
          (2 * q * α) ^ 2 + (2 * q * β) ^ 2 := by
        rw [hpx, hpy]
        dsimp only [q]
        ring
      rw [h1, hα, hβ]
      ring
    have h0 : (p.1 - C₀.cx) ^ 2 + (p.2 - C₀.cy) ^ 2 = C₀.r ^ 2 :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num) hd) h0_eq
    have h1 : (p.1 - C₁.cx) ^ 2 + (p.2 - C₁.cy) ^ 2 = C₁.r ^ 2 := by
      have hdiff :
          (p.1 - C₁.cx) ^ 2 + (p.2 - C₁.cy) ^ 2 =
            ((p.1 - C₀.cx) ^ 2 + (p.2 - C₀.cy) ^ 2) + q - 2 * q * α := by
        rw [hpx, hpy]
        dsimp only [q, dx, dy]
        ring
      rw [hdiff, h0, hα]
      ring
    exact ⟨h0, h1⟩

/-- The explicit signed intersection point lies on both circles whenever `c_{01}² ≠ 0`,
`β̂² ≥ 0`, and `s² = 1` (`main.tex:467–472`). -/
theorem onCircle_circleIntersection {C₀ C₁ : Circle2D} (hd : sqDist C₀ C₁ ≠ 0)
    (hβ : 0 ≤ betaHatSq C₀ C₁) {s : ℝ} (hs : s ^ 2 = 1) :
    onCircle C₀ (circleIntersection C₀ C₁ s) ∧ onCircle C₁ (circleIntersection C₀ C₁ s) := by
  rw [mem_circle_inter_iff hd]
  refine ⟨alphaHat C₀ C₁ / (2 * sqDist C₀ C₁),
    s * Real.sqrt (betaHatSq C₀ C₁) / (2 * sqDist C₀ C₁), rfl, rfl, ?_, ?_⟩
  · have h2d : 2 * sqDist C₀ C₁ ≠ 0 := mul_ne_zero (by norm_num) hd
    field_simp [h2d]
  · have h2d : 2 * sqDist C₀ C₁ ≠ 0 := mul_ne_zero (by norm_num) hd
    rw [mul_div_cancel₀ _ h2d, mul_pow, hs, one_mul, Real.sq_sqrt hβ]

/-- Every common point of two circles with distinct centers equals `circleIntersection C₀ C₁ s`
for `s = 1` or `s = -1`. -/
theorem circleIntersection_exhaustive {C₀ C₁ : Circle2D} (hd : sqDist C₀ C₁ ≠ 0) {p : ℝ × ℝ}
    (hp : onCircle C₀ p ∧ onCircle C₁ p) :
    p = circleIntersection C₀ C₁ 1 ∨ p = circleIntersection C₀ C₁ (-1) := by
  rcases (mem_circle_inter_iff hd p).mp hp with ⟨α, β, hpx, hpy, hα, hβ⟩
  have h2d : 2 * sqDist C₀ C₁ ≠ 0 := mul_ne_zero (by norm_num) hd
  have hα_eq : α = alphaHat C₀ C₁ / (2 * sqDist C₀ C₁) := by
    rw [eq_div_iff h2d, mul_comm, hα]
  have hβ_nonneg : 0 ≤ betaHatSq C₀ C₁ := by
    rw [← hβ]
    exact sq_nonneg _
  have hsq : (2 * sqDist C₀ C₁ * β) ^ 2 = (Real.sqrt (betaHatSq C₀ C₁)) ^ 2 := by
    rw [hβ, Real.sq_sqrt hβ_nonneg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · left
    have hβ_eq : β = 1 * Real.sqrt (betaHatSq C₀ C₁) / (2 * sqDist C₀ C₁) := by
      rw [one_mul, eq_div_iff h2d, mul_comm, hpos]
    ext <;> simp [circleIntersection, hpx, hpy, hα_eq, hβ_eq]
  · right
    have hβ_eq : β = (-1) * Real.sqrt (betaHatSq C₀ C₁) / (2 * sqDist C₀ C₁) := by
      rw [eq_div_iff h2d, mul_comm, hneg]
      ring
    ext <;> simp [circleIntersection, hpx, hpy, hα_eq, hβ_eq]

/-! ### Subsection B.2: Exact radical elimination (`main.tex:474–532`) -/

/-- First squaring LHS `A² + B₁² C₁ - B₂² C₂` (`main.tex:493`). -/
def radL1 {R : Type*} [CommRing R] (A B₁ B₂ C₁ C₂ : R) : R :=
  A ^ 2 + B₁ ^ 2 * C₁ - B₂ ^ 2 * C₂

/-- Second squaring LHS `A² - B₁² C₁ - B₂² C₂` (`main.tex:501`). -/
def radL2 {R : Type*} [CommRing R] (A B₁ B₂ C₁ C₂ : R) : R :=
  A ^ 2 - B₁ ^ 2 * C₁ - B₂ ^ 2 * C₂

/-- Final degree-20 polynomial `E` obtained by squaring either eq. `(2)` or eq. `(3)`
(`main.tex:521, 529`). -/
def radE {R : Type*} [CommRing R] (A B₁ B₂ C₁ C₂ : R) : R :=
  A ^ 4 - 2 * A ^ 2 * B₁ ^ 2 * C₁ + B₁ ^ 4 * C₁ ^ 2 -
    2 * A ^ 2 * B₂ ^ 2 * C₂ - 2 * B₁ ^ 2 * B₂ ^ 2 * C₁ * C₂ + B₂ ^ 4 * C₂ ^ 2

/-- Squaring eq. `(2)` produces `radE` (`main.tex:520–522`). -/
theorem radL1_sq_sub_eq_radE {R : Type*} [CommRing R] (A B₁ B₂ C₁ C₂ : R) :
    radL1 A B₁ B₂ C₁ C₂ ^ 2 - 4 * A ^ 2 * B₁ ^ 2 * C₁ = radE A B₁ B₂ C₁ C₂ := by
  unfold radL1 radE
  ring

/-- Squaring the symmetric eq. `(2)` (`1 ↔ 2`) also produces `radE`. -/
theorem radL1_swap_sq_sub_eq_radE {R : Type*} [CommRing R] (A B₁ B₂ C₁ C₂ : R) :
    radL1 A B₂ B₁ C₂ C₁ ^ 2 - 4 * A ^ 2 * B₂ ^ 2 * C₂ = radE A B₁ B₂ C₁ C₂ := by
  unfold radL1 radE
  ring

/-- Squaring eq. `(3)` produces the exact same polynomial `radE` (`main.tex:528–530`). -/
theorem radL2_sq_sub_eq_radE {R : Type*} [CommRing R] (A B₁ B₂ C₁ C₂ : R) :
    radL2 A B₁ B₂ C₁ C₂ ^ 2 - 4 * B₁ ^ 2 * B₂ ^ 2 * C₁ * C₂ = radE A B₁ B₂ C₁ C₂ := by
  unfold radL2 radE
  ring

/-- Purely sign-based polynomial predicate deciding `0 < A + B₁ √C₁ + B₂ √C₂` for all real
`A, B₁, B₂` and `C₁, C₂ ≥ 0`, parameterized by the 6 sign values
`(A, B₁, B₂, L₁, L₁', L₂, E)` so positive common factors can be divided out before testing. -/
def radicalSignDecision (A B₁ B₂ L₁ L₁' L₂ E : ℝ) : Prop :=
  if 0 ≤ B₁ then
    if 0 ≤ B₂ then
      0 < A ∨ L₂ < 0 ∨ E < 0
    else
      if 0 ≤ A then 0 < L₁ ∨ E < 0 else L₁' < 0 ∧ 0 < E
  else
    if 0 ≤ B₂ then
      if 0 ≤ A then 0 < L₁' ∨ E < 0 else L₁ < 0 ∧ 0 < E
    else
      0 < A ∧ 0 < L₂ ∧ 0 < E

private theorem lt_of_sq_lt_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  nlinarith

private theorem sq_lt_sq_iff_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x < y ↔ x ^ 2 < y ^ 2 := by
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

private theorem radCase_pos_pos {A u v L₂ E : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hL2 : L₂ = A ^ 2 - u ^ 2 - v ^ 2) (hE : E = L₂ ^ 2 - (2 * u * v) ^ 2) :
    0 < A + u + v ↔ 0 < A ∨ L₂ < 0 ∨ E < 0 := by
  by_cases hA : 0 < A
  · constructor
    · intro _; exact Or.inl hA
    · intro _; linarith
  · have hAnp : 0 ≤ -A := by linarith
    have huv : 0 ≤ u + v := add_nonneg hu hv
    have hstep1 : 0 < A + u + v ↔ L₂ < 2 * u * v := by
      have h0 : 0 < A + u + v ↔ -A < u + v := by constructor <;> intro h <;> linarith
      rw [h0, sq_lt_sq_iff_of_nonneg hAnp huv, hL2]
      have hid : (u + v) ^ 2 - (-A) ^ 2 = 2 * u * v - (A ^ 2 - u ^ 2 - v ^ 2) := by ring
      constructor <;> intro h <;> linarith
    rw [hstep1]
    have h2uv : 0 ≤ 2 * u * v := by positivity
    constructor
    · intro hlt
      by_cases hL : L₂ < 0
      · exact Or.inr (Or.inl hL)
      · right; right
        rw [hE]
        have hsq := (sq_lt_sq_iff_of_nonneg (le_of_not_gt hL) h2uv).mp hlt
        linarith
    · rintro (hpos | hL | hE')
      · exact (hA hpos).elim
      · linarith
      · rw [hE] at hE'
        exact lt_of_sq_lt_sq_nonneg h2uv (by linarith)

private theorem radCase_pos_neg {A u v L₁ L₁' E : ℝ} (hu : 0 ≤ u) (hv : v ≤ 0)
    (hL1 : L₁ = A ^ 2 + u ^ 2 - v ^ 2) (hL1' : L₁' = A ^ 2 + v ^ 2 - u ^ 2)
    (hE1 : E = L₁ ^ 2 - (2 * A * u) ^ 2) (hE1' : E = L₁' ^ 2 - (2 * A * v) ^ 2) :
    0 < A + u + v ↔ if 0 ≤ A then 0 < L₁ ∨ E < 0 else L₁' < 0 ∧ 0 < E := by
  by_cases hA : 0 ≤ A
  · simp only [hA, ↓reduceIte]
    have hAu : 0 ≤ A + u := add_nonneg hA hu
    have hvn : 0 ≤ -v := by linarith
    have hstep1 : 0 < A + u + v ↔ -L₁ < 2 * A * u := by
      have h0 : 0 < A + u + v ↔ -v < A + u := by constructor <;> intro h <;> linarith
      rw [h0, sq_lt_sq_iff_of_nonneg hvn hAu, hL1]
      have hid : (A + u) ^ 2 - (-v) ^ 2 = 2 * A * u - -(A ^ 2 + u ^ 2 - v ^ 2) := by ring
      constructor <;> intro h <;> linarith
    rw [hstep1]
    have h2Au : 0 ≤ 2 * A * u := by positivity
    constructor
    · intro hlt
      by_cases hL : 0 < L₁
      · exact Or.inl hL
      · right
        rw [hE1]
        have hsq := (sq_lt_sq_iff_of_nonneg (by linarith : 0 ≤ -L₁) h2Au).mp hlt
        have hneg : (-L₁) ^ 2 = L₁ ^ 2 := by ring
        linarith
    · rintro (hL | hE')
      · linarith
      · rw [hE1] at hE'
        have hneg : (-L₁) ^ 2 = L₁ ^ 2 := by ring
        exact lt_of_sq_lt_sq_nonneg h2Au (by linarith)
  · simp only [hA, ↓reduceIte]
    have hAnv : 0 ≤ (-A) + (-v) := by linarith
    have hstep1 : 0 < A + u + v ↔ 2 * (-A) * (-v) < -L₁' := by
      have h0 : 0 < A + u + v ↔ (-A) + (-v) < u := by constructor <;> intro h <;> linarith
      rw [h0, sq_lt_sq_iff_of_nonneg hAnv hu, hL1']
      have hid : u ^ 2 - ((-A) + (-v)) ^ 2 = -(A ^ 2 + v ^ 2 - u ^ 2) - 2 * (-A) * (-v) := by
        ring
      constructor <;> intro h <;> linarith
    rw [hstep1]
    have h2Av : 0 ≤ 2 * (-A) * (-v) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have hsqA : (2 * (-A) * (-v)) ^ 2 = (2 * A * v) ^ 2 := by ring
    have hsqL : (-L₁') ^ 2 = L₁' ^ 2 := by ring
    constructor
    · intro hlt
      have hLpos : 0 < -L₁' := lt_of_le_of_lt h2Av hlt
      refine ⟨by linarith, ?_⟩
      rw [hE1']
      have hsq := (sq_lt_sq_iff_of_nonneg h2Av (le_of_lt hLpos)).mp hlt
      linarith
    · rintro ⟨hLneg, hEpos⟩
      rw [hE1'] at hEpos
      exact lt_of_sq_lt_sq_nonneg (by linarith : 0 ≤ -L₁') (by linarith)

private theorem radCase_neg_neg {A u v L₂ E : ℝ} (hu : u ≤ 0) (hv : v ≤ 0)
    (hL2 : L₂ = A ^ 2 - u ^ 2 - v ^ 2) (hE : E = L₂ ^ 2 - (2 * u * v) ^ 2) :
    0 < A + u + v ↔ 0 < A ∧ 0 < L₂ ∧ 0 < E := by
  have hnuv : 0 ≤ (-u) + (-v) := by linarith
  have h2uv : 0 ≤ 2 * (-u) * (-v) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hsq2uv : (2 * (-u) * (-v)) ^ 2 = (2 * u * v) ^ 2 := by ring
  have hid1 : A ^ 2 - ((-u) + (-v)) ^ 2 = (A ^ 2 - u ^ 2 - v ^ 2) - 2 * (-u) * (-v) := by ring
  constructor
  · intro hpos
    have hA : 0 < A := by linarith
    have hsq1 : ((-u) + (-v)) ^ 2 < A ^ 2 :=
      (sq_lt_sq_iff_of_nonneg hnuv (le_of_lt hA)).mp (by linarith)
    have hL2_gt : 2 * (-u) * (-v) < L₂ := by rw [hL2]; linarith
    have hL2_pos : 0 < L₂ := lt_of_le_of_lt h2uv hL2_gt
    have hsq2 : (2 * (-u) * (-v)) ^ 2 < L₂ ^ 2 :=
      (sq_lt_sq_iff_of_nonneg h2uv (le_of_lt hL2_pos)).mp hL2_gt
    refine ⟨hA, hL2_pos, ?_⟩
    rw [hE]
    linarith
  · rintro ⟨hA, hL2_pos, hE_pos⟩
    rw [hE] at hE_pos
    have hL2_gt : 2 * (-u) * (-v) < L₂ :=
      lt_of_sq_lt_sq_nonneg (le_of_lt hL2_pos) (by linarith)
    have hsq1 : ((-u) + (-v)) ^ 2 < A ^ 2 := by rw [hL2] at hL2_gt; linarith
    have hlt := lt_of_sq_lt_sq_nonneg (le_of_lt hA) hsq1
    linarith

/-- **Complete exact radical elimination theorem (`main.tex:483–532`)**: for all real `A, B₁, B₂`
and `C₁, C₂ ≥ 0`, `0 < A + B₁ √C₁ + B₂ √C₂` holds iff `radicalSignDecision` holds on
`(A, B₁, B₂, radL1, radL1_swap, radL2, radE)`. -/
theorem zero_lt_add_sqrt_add_sqrt_iff {A B₁ B₂ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    0 < A + B₁ * Real.sqrt C₁ + B₂ * Real.sqrt C₂ ↔
      radicalSignDecision A B₁ B₂
        (radL1 A B₁ B₂ C₁ C₂) (radL1 A B₂ B₁ C₂ C₁)
        (radL2 A B₁ B₂ C₁ C₂) (radE A B₁ B₂ C₁ C₂) := by
  set u : ℝ := B₁ * Real.sqrt C₁
  set v : ℝ := B₂ * Real.sqrt C₂
  have hu2 : u ^ 2 = B₁ ^ 2 * C₁ := by
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt hC₁]
  have hv2 : v ^ 2 = B₂ ^ 2 * C₂ := by
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt hC₂]
  have hL1 : radL1 A B₁ B₂ C₁ C₂ = A ^ 2 + u ^ 2 - v ^ 2 := by
    unfold radL1; rw [hu2, hv2]
  have hL1' : radL1 A B₂ B₁ C₂ C₁ = A ^ 2 + v ^ 2 - u ^ 2 := by
    unfold radL1; rw [hu2, hv2]
  have hL2 : radL2 A B₁ B₂ C₁ C₂ = A ^ 2 - u ^ 2 - v ^ 2 := by
    unfold radL2; rw [hu2, hv2]
  have hE_L1 : radE A B₁ B₂ C₁ C₂ = (radL1 A B₁ B₂ C₁ C₂) ^ 2 - (2 * A * u) ^ 2 := by
    rw [← radL1_sq_sub_eq_radE]
    have h : 4 * A ^ 2 * B₁ ^ 2 * C₁ = (2 * A * u) ^ 2 := by
      calc 4 * A ^ 2 * B₁ ^ 2 * C₁ = 4 * A ^ 2 * (B₁ ^ 2 * C₁) := by ring
        _ = 4 * A ^ 2 * u ^ 2 := by rw [hu2]
        _ = (2 * A * u) ^ 2 := by ring
    rw [h]
  have hE_L1' : radE A B₁ B₂ C₁ C₂ = (radL1 A B₂ B₁ C₂ C₁) ^ 2 - (2 * A * v) ^ 2 := by
    rw [← radL1_swap_sq_sub_eq_radE]
    have h : 4 * A ^ 2 * B₂ ^ 2 * C₂ = (2 * A * v) ^ 2 := by
      calc 4 * A ^ 2 * B₂ ^ 2 * C₂ = 4 * A ^ 2 * (B₂ ^ 2 * C₂) := by ring
        _ = 4 * A ^ 2 * v ^ 2 := by rw [hv2]
        _ = (2 * A * v) ^ 2 := by ring
    rw [h]
  have hE_L2 : radE A B₁ B₂ C₁ C₂ = (radL2 A B₁ B₂ C₁ C₂) ^ 2 - (2 * u * v) ^ 2 := by
    rw [← radL2_sq_sub_eq_radE]
    have h : 4 * B₁ ^ 2 * B₂ ^ 2 * C₁ * C₂ = (2 * u * v) ^ 2 := by
      calc 4 * B₁ ^ 2 * B₂ ^ 2 * C₁ * C₂ = 4 * (B₁ ^ 2 * C₁) * (B₂ ^ 2 * C₂) := by ring
        _ = 4 * u ^ 2 * v ^ 2 := by rw [hu2, hv2]
        _ = (2 * u * v) ^ 2 := by ring
    rw [h]
  unfold radicalSignDecision
  by_cases hB₁ : 0 ≤ B₁
  · have hu : 0 ≤ u := mul_nonneg hB₁ (Real.sqrt_nonneg C₁)
    by_cases hB₂ : 0 ≤ B₂
    · have hv : 0 ≤ v := mul_nonneg hB₂ (Real.sqrt_nonneg C₂)
      simp only [hB₁, hB₂, ↓reduceIte]
      exact radCase_pos_pos hu hv hL2 hE_L2
    · have hv : v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hB₂) (Real.sqrt_nonneg C₂)
      simp only [hB₁, hB₂, ↓reduceIte]
      exact radCase_pos_neg hu hv hL1 hL1' hE_L1 hE_L1'
  · have hu : u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hB₁) (Real.sqrt_nonneg C₁)
    by_cases hB₂ : 0 ≤ B₂
    · have hv : 0 ≤ v := mul_nonneg hB₂ (Real.sqrt_nonneg C₂)
      simp only [hB₁, hB₂, ↓reduceIte]
      rw [add_right_comm A u v]
      exact radCase_pos_neg hv hu hL1' hL1 hE_L1' hE_L1
    · have hv : v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hB₂) (Real.sqrt_nonneg C₂)
      simp only [hB₁, hB₂, ↓reduceIte]
      exact radCase_neg_neg hu hv hL2 hE_L2

/-- Positive scaling invariance of `radicalSignDecision`: multiplying `L₁, L₁', L₂, E` by
strictly positive factors leaves `radicalSignDecision` unchanged. -/
theorem radicalSignDecision_scale {A B₁ B₂ L₁ L₁' L₂ E k₁ k₁' k₂ kE : ℝ}
    (hk₁ : 0 < k₁) (hk₁' : 0 < k₁') (hk₂ : 0 < k₂) (hkE : 0 < kE) :
    radicalSignDecision A B₁ B₂ (k₁ * L₁) (k₁' * L₁') (k₂ * L₂) (kE * E) ↔
      radicalSignDecision A B₁ B₂ L₁ L₁' L₂ E := by
  have hpos : ∀ {k x : ℝ}, 0 < k → (0 < k * x ↔ 0 < x) := fun hk ↦
    ⟨fun h ↦ (mul_pos_iff.mp h).elim And.right (fun ⟨h1, _⟩ ↦ (not_lt_of_gt hk h1).elim),
      fun h ↦ mul_pos hk h⟩
  have hneg : ∀ {k x : ℝ}, 0 < k → (k * x < 0 ↔ x < 0) := fun hk ↦
    ⟨fun h ↦ (mul_neg_iff.mp h).elim And.right (fun ⟨h1, _⟩ ↦ (not_lt_of_gt hk h1).elim),
      fun h ↦ mul_neg_of_pos_of_neg hk h⟩
  unfold radicalSignDecision
  split_ifs <;> simp only [hpos hk₁, hpos hk₁', hpos hk₂, hpos hkE,
    hneg hk₁, hneg hk₁', hneg hk₂, hneg hkE]

/-! ### Three-circle degree-`≤ 8` factorizations (`main.tex:482, 507–514, 536–539`) -/

section ThreeCircleAlgebra

variable {R : Type*} [CommRing R]

/-- Polynomial `A = α̂_{02} c_{02y} c_{01}² - α̂_{01} c_{01y} c_{02}²` (`main.tex:482–483`). -/
def circleA (c01x c01y c02x c02y r0 r1 r2 : R) : R :=
  let c01sq := c01x ^ 2 + c01y ^ 2
  let c02sq := c02x ^ 2 + c02y ^ 2
  let ha01 := c01sq - r1 ^ 2 + r0 ^ 2
  let ha02 := c02sq - r2 ^ 2 + r0 ^ 2
  ha02 * c02y * c01sq - ha01 * c01y * c02sq

/-- Polynomial `B₁ = -s₁ c_{01x} c_{02}²` (`main.tex:482–483`). -/
def circleB1 (c01x c02x c02y s1 : R) : R :=
  -s1 * c01x * (c02x ^ 2 + c02y ^ 2)

/-- Polynomial `B₂ = s₂ c_{02x} c_{01}²` (`main.tex:482–483`). -/
def circleB2 (c01x c01y c02x s2 : R) : R :=
  s2 * c02x * (c01x ^ 2 + c01y ^ 2)

/-- Degree-8 factored quotient `Q₁` of `A² + B₁² C₁ - B₂² C₂ = c_{02}² · Q₁`
(`main.tex:507–510`). -/
def circleQ1 (c01x c01y c02x c02y r0 r1 r2 : R) : R :=
  let c01sq := c01x ^ 2 + c01y ^ 2
  let c02sq := c02x ^ 2 + c02y ^ 2
  let ha01 := c01sq - r1 ^ 2 + r0 ^ 2
  let ha02 := c02sq - r2 ^ 2 + r0 ^ 2
  c01sq * (ha02 * (ha02 * c01sq - 2 * ha01 * c01y * c02y) +
    4 * r0 ^ 2 * (c01x ^ 2 * c02y ^ 2 - c01y ^ 2 * c02x ^ 2)) -
    ha01 ^ 2 * (c01x ^ 2 - c01y ^ 2) * c02sq

/-- Symmetric degree-8 factored quotient `Q₁'` of `A² + B₂² C₂ - B₁² C₁ = c_{01}² · Q₁'`. -/
def circleQ1Swap (c01x c01y c02x c02y r0 r1 r2 : R) : R :=
  circleQ1 c02x c02y c01x c01y r0 r2 r1

/-- Degree-6 factored quotient `Q₂` of `A² - B₁² C₁ - B₂² C₂ = c_{01}² c_{02}² · Q₂`
(`main.tex:511–513`). -/
def circleQ2 (c01x c01y c02x c02y r0 r1 r2 : R) : R :=
  let c01sq := c01x ^ 2 + c01y ^ 2
  let c02sq := c02x ^ 2 + c02y ^ 2
  let ha01 := c01sq - r1 ^ 2 + r0 ^ 2
  let ha02 := c02sq - r2 ^ 2 + r0 ^ 2
  c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 - 2 * c01y * c02y * ha01 * ha02 -
    4 * r0 ^ 2 * (c01y ^ 2 * c02x ^ 2 + c01x ^ 2 * c02y ^ 2 + 2 * c01x ^ 2 * c02x ^ 2)

/-- Degree-6 factor `E₊` of `E = c_{01}⁴ c_{02}⁴ E₊ E₋` (`main.tex:537`). -/
def circleEPlus (c01x c01y c02x c02y r0 r1 r2 : R) : R :=
  let c01sq := c01x ^ 2 + c01y ^ 2
  let c02sq := c02x ^ 2 + c02y ^ 2
  let ha01 := c01sq - r1 ^ 2 + r0 ^ 2
  let ha02 := c02sq - r2 ^ 2 + r0 ^ 2
  c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 -
    2 * ha01 * ha02 * (c01y * c02y + c01x * c02x) -
    4 * r0 ^ 2 * (c01x * c02y - c01y * c02x) ^ 2

/-- Degree-6 factor `E₋` of `E = c_{01}⁴ c_{02}⁴ E₊ E₋` (`main.tex:537`). -/
def circleEMinus (c01x c01y c02x c02y r0 r1 r2 : R) : R :=
  let c01sq := c01x ^ 2 + c01y ^ 2
  let c02sq := c02x ^ 2 + c02y ^ 2
  let ha01 := c01sq - r1 ^ 2 + r0 ^ 2
  let ha02 := c02sq - r2 ^ 2 + r0 ^ 2
  c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 -
    2 * ha01 * ha02 * (c01y * c02y - c01x * c02x) -
    4 * r0 ^ 2 * (c01x * c02y + c01y * c02x) ^ 2

private theorem radL1_abstract (c01x c01y c02x c02y r0 ha01 ha02 : R) :
    let c01sq := c01x ^ 2 + c01y ^ 2
    let c02sq := c02x ^ 2 + c02y ^ 2
    (ha02 * c02y * c01sq - ha01 * c01y * c02sq) ^ 2 +
      c01x ^ 2 * c02sq ^ 2 * (4 * r0 ^ 2 * c01sq - ha01 ^ 2) -
      c02x ^ 2 * c01sq ^ 2 * (4 * r0 ^ 2 * c02sq - ha02 ^ 2) =
    c02sq * (c01sq * (ha02 * (ha02 * c01sq - 2 * ha01 * c01y * c02y) +
      4 * r0 ^ 2 * (c01x ^ 2 * c02y ^ 2 - c01y ^ 2 * c02x ^ 2)) -
      ha01 ^ 2 * (c01x ^ 2 - c01y ^ 2) * c02sq) := by
  intro c01sq c02sq
  have h1 : c01x ^ 2 + c01y ^ 2 = c01sq := rfl
  have h2 : c02x ^ 2 + c02y ^ 2 = c02sq := rfl
  set x1 := c01x ^ 2
  set y1 := c01y ^ 2
  set x2 := c02x ^ 2
  set y2 := c02y ^ 2
  set r := r0 ^ 2
  have hx1 : x1 = c01sq - y1 := by rw [← h1]; ring
  have hx2 : x2 = c02sq - y2 := by rw [← h2]; ring
  rw [hx1, hx2]
  ring

private theorem radL2_abstract (c01x c01y c02x c02y r0 ha01 ha02 : R) :
    let c01sq := c01x ^ 2 + c01y ^ 2
    let c02sq := c02x ^ 2 + c02y ^ 2
    (ha02 * c02y * c01sq - ha01 * c01y * c02sq) ^ 2 -
      c01x ^ 2 * c02sq ^ 2 * (4 * r0 ^ 2 * c01sq - ha01 ^ 2) -
      c02x ^ 2 * c01sq ^ 2 * (4 * r0 ^ 2 * c02sq - ha02 ^ 2) =
    c01sq * c02sq * (c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 - 2 * c01y * c02y * ha01 * ha02 -
      4 * r0 ^ 2 * (c01y ^ 2 * c02x ^ 2 + c01x ^ 2 * c02y ^ 2 + 2 * c01x ^ 2 * c02x ^ 2)) := by
  intro c01sq c02sq
  have h1 : c01x ^ 2 + c01y ^ 2 = c01sq := rfl
  have h2 : c02x ^ 2 + c02y ^ 2 = c02sq := rfl
  set x1 := c01x ^ 2
  set y1 := c01y ^ 2
  set x2 := c02x ^ 2
  set y2 := c02y ^ 2
  set r := r0 ^ 2
  have hx1 : x1 = c01sq - y1 := by rw [← h1]; ring
  have hx2 : x2 = c02sq - y2 := by rw [← h2]; ring
  rw [hx1, hx2]
  ring

private theorem radE_core (S p q u w r : R) :
    (S - 2 * w * q - 4 * r * u - 8 * r * p ^ 2) ^ 2 -
      4 * p ^ 2 * (16 * r ^ 2 * (p ^ 2 + q ^ 2 + u) - 4 * r * S + w ^ 2) =
    (S - 2 * w * q - 4 * r * u - 2 * p * (w - 4 * r * q)) *
      (S - 2 * w * q - 4 * r * u + 2 * p * (w - 4 * r * q)) := by
  ring

private theorem radE_abstract (c01x c01y c02x c02y r0 ha01 ha02 : R) :
    let c01sq := c01x ^ 2 + c01y ^ 2
    let c02sq := c02x ^ 2 + c02y ^ 2
    (c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 - 2 * c01y * c02y * ha01 * ha02 -
      4 * r0 ^ 2 * (c01y ^ 2 * c02x ^ 2 + c01x ^ 2 * c02y ^ 2 + 2 * c01x ^ 2 * c02x ^ 2)) ^ 2 -
      4 * c01x ^ 2 * c02x ^ 2 * (4 * r0 ^ 2 * c01sq - ha01 ^ 2) *
        (4 * r0 ^ 2 * c02sq - ha02 ^ 2) =
    (c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 -
      2 * ha01 * ha02 * (c01y * c02y + c01x * c02x) -
      4 * r0 ^ 2 * (c01x * c02y - c01y * c02x) ^ 2) *
    (c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 -
      2 * ha01 * ha02 * (c01y * c02y - c01x * c02x) -
      4 * r0 ^ 2 * (c01x * c02y + c01y * c02x) ^ 2) := by
  intro c01sq c02sq
  set S := c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2
  set p := c01x * c02x
  set q := c01y * c02y
  set u := c01x ^ 2 * c02y ^ 2 + c01y ^ 2 * c02x ^ 2
  set w := ha01 * ha02
  set r := r0 ^ 2
  have hQ2 :
      c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 - 2 * c01y * c02y * ha01 * ha02 -
        4 * r0 ^ 2 * (c01y ^ 2 * c02x ^ 2 + c01x ^ 2 * c02y ^ 2 + 2 * c01x ^ 2 * c02x ^ 2) =
      S - 2 * w * q - 4 * r * u - 8 * r * p ^ 2 := by
    dsimp only [S, p, q, u, w, r]
    ring
  have hC12 :
      4 * c01x ^ 2 * c02x ^ 2 * (4 * r0 ^ 2 * c01sq - ha01 ^ 2) *
        (4 * r0 ^ 2 * c02sq - ha02 ^ 2) =
      4 * p ^ 2 * (16 * r ^ 2 * (p ^ 2 + q ^ 2 + u) - 4 * r * S + w ^ 2) := by
    have hsq : c01sq * c02sq = p ^ 2 + q ^ 2 + u := by
      dsimp only [c01sq, c02sq, p, q, u]
      ring
    have hprod : (4 * r * c01sq - ha01 ^ 2) * (4 * r * c02sq - ha02 ^ 2) =
        16 * r ^ 2 * (c01sq * c02sq) - 4 * r * S + w ^ 2 := by
      dsimp only [S, w]
      ring
    have h4 : 4 * c01x ^ 2 * c02x ^ 2 = 4 * p ^ 2 := by
      dsimp only [p]
      ring
    calc 4 * c01x ^ 2 * c02x ^ 2 * (4 * r0 ^ 2 * c01sq - ha01 ^ 2) *
            (4 * r0 ^ 2 * c02sq - ha02 ^ 2)
        = (4 * p ^ 2) * ((4 * r * c01sq - ha01 ^ 2) * (4 * r * c02sq - ha02 ^ 2)) := by
            rw [← h4]; dsimp only [r]; ring
      _ = 4 * p ^ 2 * (16 * r ^ 2 * (p ^ 2 + q ^ 2 + u) - 4 * r * S + w ^ 2) := by
            rw [hprod, hsq]
  have hEp :
      c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 -
        2 * ha01 * ha02 * (c01y * c02y + c01x * c02x) -
        4 * r0 ^ 2 * (c01x * c02y - c01y * c02x) ^ 2 =
      S - 2 * w * q - 4 * r * u - 2 * p * (w - 4 * r * q) := by
    dsimp only [S, p, q, u, w, r]
    ring
  have hEm :
      c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 -
        2 * ha01 * ha02 * (c01y * c02y - c01x * c02x) -
        4 * r0 ^ 2 * (c01x * c02y + c01y * c02x) ^ 2 =
      S - 2 * w * q - 4 * r * u + 2 * p * (w - 4 * r * q) := by
    dsimp only [S, p, q, u, w, r]
    ring
  rw [hQ2, hC12, hEp, hEm]
  exact radE_core S p q u w r

private theorem circleB1_sq (c01x c02x c02y s1 : R) (hs1 : s1 ^ 2 = 1) :
    circleB1 c01x c02x c02y s1 ^ 2 = c01x ^ 2 * (c02x ^ 2 + c02y ^ 2) ^ 2 := by
  unfold circleB1
  calc (-s1 * c01x * (c02x ^ 2 + c02y ^ 2)) ^ 2
      = s1 ^ 2 * (c01x ^ 2 * (c02x ^ 2 + c02y ^ 2) ^ 2) := by ring
    _ = c01x ^ 2 * (c02x ^ 2 + c02y ^ 2) ^ 2 := by rw [hs1, one_mul]

private theorem circleB2_sq (c01x c01y c02x s2 : R) (hs2 : s2 ^ 2 = 1) :
    circleB2 c01x c01y c02x s2 ^ 2 = c02x ^ 2 * (c01x ^ 2 + c01y ^ 2) ^ 2 := by
  unfold circleB2
  calc (s2 * c02x * (c01x ^ 2 + c01y ^ 2)) ^ 2
      = s2 ^ 2 * (c02x ^ 2 * (c01x ^ 2 + c01y ^ 2) ^ 2) := by ring
    _ = c02x ^ 2 * (c01x ^ 2 + c01y ^ 2) ^ 2 := by rw [hs2, one_mul]

/-- **First factorization identity (`main.tex:507–510`)**:
`A² + B₁² C₁ - B₂² C₂ = c_{02}² · Q₁` whenever `s₁² = 1` and `s₂² = 1`. -/
theorem threeCircle_radL1_factor (c01x c01y c02x c02y r0 r1 r2 s1 s2 : R)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    let c01sq := c01x ^ 2 + c01y ^ 2
    let c02sq := c02x ^ 2 + c02y ^ 2
    let ha01 := c01sq - r1 ^ 2 + r0 ^ 2
    let ha02 := c02sq - r2 ^ 2 + r0 ^ 2
    radL1 (circleA c01x c01y c02x c02y r0 r1 r2)
      (circleB1 c01x c02x c02y s1) (circleB2 c01x c01y c02x s2)
      (4 * r0 ^ 2 * c01sq - ha01 ^ 2) (4 * r0 ^ 2 * c02sq - ha02 ^ 2) =
      c02sq * circleQ1 c01x c01y c02x c02y r0 r1 r2 := by
  intro c01sq c02sq ha01 ha02
  unfold radL1
  rw [circleB1_sq c01x c02x c02y s1 hs1, circleB2_sq c01x c01y c02x s2 hs2]
  unfold circleA circleQ1
  exact radL1_abstract c01x c01y c02x c02y r0 ha01 ha02

/-- **Symmetric first factorization identity**:
`A² + B₂² C₂ - B₁² C₁ = c_{01}² · Q₁'` whenever `s₁² = 1` and `s₂² = 1`. -/
theorem threeCircle_radL1_swap_factor (c01x c01y c02x c02y r0 r1 r2 s1 s2 : R)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    let c01sq := c01x ^ 2 + c01y ^ 2
    let c02sq := c02x ^ 2 + c02y ^ 2
    let ha01 := c01sq - r1 ^ 2 + r0 ^ 2
    let ha02 := c02sq - r2 ^ 2 + r0 ^ 2
    radL1 (circleA c01x c01y c02x c02y r0 r1 r2)
      (circleB2 c01x c01y c02x s2) (circleB1 c01x c02x c02y s1)
      (4 * r0 ^ 2 * c02sq - ha02 ^ 2) (4 * r0 ^ 2 * c01sq - ha01 ^ 2) =
      c01sq * circleQ1Swap c01x c01y c02x c02y r0 r1 r2 := by
  intro c01sq c02sq ha01 ha02
  unfold radL1
  rw [circleB1_sq c01x c02x c02y s1 hs1, circleB2_sq c01x c01y c02x s2 hs2]
  unfold circleA circleQ1Swap circleQ1
  have hAsq : (ha02 * c02y * c01sq - ha01 * c01y * c02sq) ^ 2 =
      (ha01 * c01y * c02sq - ha02 * c02y * c01sq) ^ 2 := by ring
  change (ha02 * c02y * c01sq - ha01 * c01y * c02sq) ^ 2 +
      c02x ^ 2 * c01sq ^ 2 * (4 * r0 ^ 2 * c02sq - ha02 ^ 2) -
      c01x ^ 2 * c02sq ^ 2 * (4 * r0 ^ 2 * c01sq - ha01 ^ 2) = _
  rw [hAsq]
  exact radL1_abstract c02x c02y c01x c01y r0 ha02 ha01

/-- **Second factorization identity (`main.tex:511–513`)**:
`A² - B₁² C₁ - B₂² C₂ = c_{01}² c_{02}² · Q₂` whenever `s₁² = 1` and `s₂² = 1`. -/
theorem threeCircle_radL2_factor (c01x c01y c02x c02y r0 r1 r2 s1 s2 : R)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    let c01sq := c01x ^ 2 + c01y ^ 2
    let c02sq := c02x ^ 2 + c02y ^ 2
    let ha01 := c01sq - r1 ^ 2 + r0 ^ 2
    let ha02 := c02sq - r2 ^ 2 + r0 ^ 2
    radL2 (circleA c01x c01y c02x c02y r0 r1 r2)
      (circleB1 c01x c02x c02y s1) (circleB2 c01x c01y c02x s2)
      (4 * r0 ^ 2 * c01sq - ha01 ^ 2) (4 * r0 ^ 2 * c02sq - ha02 ^ 2) =
      c01sq * c02sq * circleQ2 c01x c01y c02x c02y r0 r1 r2 := by
  intro c01sq c02sq ha01 ha02
  unfold radL2
  rw [circleB1_sq c01x c02x c02y s1 hs1, circleB2_sq c01x c01y c02x s2 hs2]
  unfold circleA circleQ2
  exact radL2_abstract c01x c01y c02x c02y r0 ha01 ha02

/-- **Main degree-20 to degree-6 factorization (`main.tex:536–538`)**:
`E = c_{01}⁴ c_{02}⁴ · E₊ · E₋` whenever `s₁² = 1` and `s₂² = 1`. -/
theorem threeCircle_radE_factor (c01x c01y c02x c02y r0 r1 r2 s1 s2 : R)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    let c01sq := c01x ^ 2 + c01y ^ 2
    let c02sq := c02x ^ 2 + c02y ^ 2
    let ha01 := c01sq - r1 ^ 2 + r0 ^ 2
    let ha02 := c02sq - r2 ^ 2 + r0 ^ 2
    radE (circleA c01x c01y c02x c02y r0 r1 r2)
      (circleB1 c01x c02x c02y s1) (circleB2 c01x c01y c02x s2)
      (4 * r0 ^ 2 * c01sq - ha01 ^ 2) (4 * r0 ^ 2 * c02sq - ha02 ^ 2) =
      c01sq ^ 2 * c02sq ^ 2 *
        (circleEPlus c01x c01y c02x c02y r0 r1 r2 *
          circleEMinus c01x c01y c02x c02y r0 r1 r2) := by
  intro c01sq c02sq ha01 ha02
  rw [← radL2_sq_sub_eq_radE, threeCircle_radL2_factor c01x c01y c02x c02y r0 r1 r2 s1 s2 hs1 hs2]
  rw [circleB1_sq c01x c02x c02y s1 hs1, circleB2_sq c01x c01y c02x s2 hs2]
  unfold circleQ2 circleEPlus circleEMinus
  have hpull : ∀ (a b Q x1 x2 C1 C2 : R),
      (a * b * Q) ^ 2 - 4 * (x1 ^ 2 * b ^ 2) * (x2 ^ 2 * a ^ 2) * C1 * C2 =
        a ^ 2 * b ^ 2 * (Q ^ 2 - 4 * x1 ^ 2 * x2 ^ 2 * C1 * C2) :=
    fun _ _ _ _ _ _ _ ↦ by ring
  rw [hpull c01sq c02sq _ c01x c02x (4 * r0 ^ 2 * c01sq - ha01 ^ 2)
    (4 * r0 ^ 2 * c02sq - ha02 ^ 2)]
  rw [radE_abstract c01x c01y c02x c02y r0 ha01 ha02]

end ThreeCircleAlgebra

/-- **Complete degree-`≤ 8` circular-arc vertical comparison theorem**
(`main.tex:412–415, 474–539`): for any three planar circles `C₀, C₁, C₂` with distinct centers
(`sqDist C₀ C₁ ≠ 0`, `sqDist C₀ C₂ ≠ 0`), existing intersections
(`0 ≤ betaHatSq C₀ C₁`, `0 ≤ betaHatSq C₀ C₂`), and branch signs `s₁² = 1`, `s₂² = 1`, the
geometric predicate `p_{01y} < p_{02y}` is
equivalent to `radicalSignDecision` evaluated strictly on the factored polynomials
`circleA`, `circleB1`, `circleB2`, `circleQ1`, `circleQ1Swap`, `circleQ2`, and
`circleEPlus * circleEMinus` (all of degree `≤ 8`, with `E₊, E₋, Q₂` of degree `≤ 6`). -/
theorem circleIntersection_y_lt_iff_deg8 {C₀ C₁ C₂ : Circle2D}
    (hd₁ : sqDist C₀ C₁ ≠ 0) (hd₂ : sqDist C₀ C₂ ≠ 0)
    (hβ₁ : 0 ≤ betaHatSq C₀ C₁) (hβ₂ : 0 ≤ betaHatSq C₀ C₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    (circleIntersection C₀ C₁ s₁).2 < (circleIntersection C₀ C₂ s₂).2 ↔
      radicalSignDecision
        (circleA (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r)
        (circleB1 (diffX C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) s₁)
        (circleB2 (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) s₂)
        (circleQ1 (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r)
        (circleQ1Swap (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r)
        (circleQ2 (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r)
        (circleEPlus (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r *
          circleEMinus (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r) := by
  have hd₁_pos : 0 < sqDist C₀ C₁ := lt_of_le_of_ne (sqDist_nonneg C₀ C₁) hd₁.symm
  have hd₂_pos : 0 < sqDist C₀ C₂ := lt_of_le_of_ne (sqDist_nonneg C₀ C₂) hd₂.symm
  set c01x := diffX C₀ C₁
  set c01y := diffY C₀ C₁
  set c02x := diffX C₀ C₂
  set c02y := diffY C₀ C₂
  set c01sq := sqDist C₀ C₁
  set c02sq := sqDist C₀ C₂
  have hmul_pos : 0 < 2 * c01sq * c02sq := by positivity
  have hlin : (circleIntersection C₀ C₁ s₁).2 < (circleIntersection C₀ C₂ s₂).2 ↔
      0 < circleA c01x c01y c02x c02y C₀.r C₁.r C₂.r +
        circleB1 c01x c02x c02y s₁ * Real.sqrt (betaHatSq C₀ C₁) +
        circleB2 c01x c01y c02x s₂ * Real.sqrt (betaHatSq C₀ C₂) := by
    have hdiff :
        2 * c01sq * c02sq *
            ((circleIntersection C₀ C₂ s₂).2 - (circleIntersection C₀ C₁ s₁).2) =
          circleA c01x c01y c02x c02y C₀.r C₁.r C₂.r +
            circleB1 c01x c02x c02y s₁ * Real.sqrt (betaHatSq C₀ C₁) +
            circleB2 c01x c01y c02x s₂ * Real.sqrt (betaHatSq C₀ C₂) := by
      unfold circleIntersection circleA circleB1 circleB2 alphaHat
      have h1 : 2 * c01sq ≠ 0 := mul_ne_zero (by norm_num) hd₁
      have h2 : 2 * c02sq ≠ 0 := mul_ne_zero (by norm_num) hd₂
      have hc1 : c01x ^ 2 + c01y ^ 2 = c01sq := rfl
      have hc2 : c02x ^ 2 + c02y ^ 2 = c02sq := rfl
      change 2 * c01sq * c02sq *
        ((C₀.cy + (c02sq + C₀.r ^ 2 - C₂.r ^ 2) / (2 * c02sq) * c02y +
            s₂ * Real.sqrt (betaHatSq C₀ C₂) / (2 * c02sq) * c02x) -
          (C₀.cy + (c01sq + C₀.r ^ 2 - C₁.r ^ 2) / (2 * c01sq) * c01y +
            s₁ * Real.sqrt (betaHatSq C₀ C₁) / (2 * c01sq) * c01x)) = _
      rw [hc1, hc2]
      field_simp [h1, h2]
      ring
    rw [← hdiff]
    constructor
    · intro hlt
      exact mul_pos hmul_pos (sub_pos.mpr hlt)
    · intro hpos
      have hsub : 0 < (circleIntersection C₀ C₂ s₂).2 - (circleIntersection C₀ C₁ s₁).2 :=
        (mul_pos_iff.mp hpos).elim And.right (fun ⟨h1, _⟩ ↦ (not_lt_of_gt hmul_pos h1).elim)
      linarith
  rw [hlin, zero_lt_add_sqrt_add_sqrt_iff hβ₁ hβ₂]
  have hC₁ : betaHatSq C₀ C₁ = 4 * C₀.r ^ 2 * (c01x ^ 2 + c01y ^ 2) -
      ((c01x ^ 2 + c01y ^ 2) - C₁.r ^ 2 + C₀.r ^ 2) ^ 2 := by
    unfold betaHatSq alphaHat sqDist
    ring
  have hC₂ : betaHatSq C₀ C₂ = 4 * C₀.r ^ 2 * (c02x ^ 2 + c02y ^ 2) -
      ((c02x ^ 2 + c02y ^ 2) - C₂.r ^ 2 + C₀.r ^ 2) ^ 2 := by
    unfold betaHatSq alphaHat sqDist
    ring
  rw [hC₁, hC₂]
  rw [threeCircle_radL1_factor c01x c01y c02x c02y C₀.r C₁.r C₂.r s₁ s₂ hs₁ hs₂,
    threeCircle_radL1_swap_factor c01x c01y c02x c02y C₀.r C₁.r C₂.r s₁ s₂ hs₁ hs₂,
    threeCircle_radL2_factor c01x c01y c02x c02y C₀.r C₁.r C₂.r s₁ s₂ hs₁ hs₂,
    threeCircle_radE_factor c01x c01y c02x c02y C₀.r C₁.r C₂.r s₁ s₂ hs₁ hs₂]
  have hc01sq_eq : c01x ^ 2 + c01y ^ 2 = c01sq := rfl
  have hc02sq_eq : c02x ^ 2 + c02y ^ 2 = c02sq := rfl
  rw [hc01sq_eq, hc02sq_eq]
  exact radicalSignDecision_scale hd₂_pos hd₁_pos (mul_pos hd₁_pos hd₂_pos)
    (mul_pos (sq_pos_of_pos hd₁_pos) (sq_pos_of_pos hd₂_pos))

/-! ### Explicit `MvPolynomial (Fin 9) ℤ` total-degree `≤ 8` bounds (`main.tex:415, 516, 533`) -/

private theorem totalDegree_X_le_one {σ : Type*} {R : Type*} [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using MvPolynomial.totalDegree_monomial_le (R := R) (Finsupp.single i 1) (1 : R)

private theorem totalDegree_add_le {σ R : Type*} [CommSemiring R]
    {p q : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p + q).totalDegree ≤ d :=
  le_trans (MvPolynomial.totalDegree_add p q) (max_le hp hq)

private theorem totalDegree_sub_le {σ R : Type*} [CommRing R]
    {p q : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p - q).totalDegree ≤ d :=
  le_trans (MvPolynomial.totalDegree_sub p q) (max_le hp hq)

private theorem totalDegree_mul_le {σ R : Type*} [CommSemiring R]
    {p q : MvPolynomial σ R} {dp dq : ℕ} (hp : p.totalDegree ≤ dp) (hq : q.totalDegree ≤ dq) :
    (p * q).totalDegree ≤ dp + dq :=
  le_trans (MvPolynomial.totalDegree_mul p q) (Nat.add_le_add hp hq)

private theorem totalDegree_sq_le {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d) :
    (p ^ 2).totalDegree ≤ 2 * d :=
  le_trans (MvPolynomial.totalDegree_pow p 2) (Nat.mul_le_mul_left 2 hp)

private theorem totalDegree_intCast_le_zero {σ : Type*} (n : ℤ) :
    ((n : MvPolynomial σ ℤ)).totalDegree ≤ 0 := by
  have h : (n : MvPolynomial σ ℤ) = C n := by simp
  rw [h, MvPolynomial.totalDegree_C]

/-- Coordinate map `Fin 9 → ℝ` packing `(c₀, r₀, c₁, r₁, c₂, r₂)` for three planar circles. -/
def threeCircleParams (C₀ C₁ C₂ : Circle2D) : Fin 9 → ℝ :=
  ![C₀.cx, C₀.cy, C₀.r, C₁.cx, C₁.cy, C₁.r, C₂.cx, C₂.cy, C₂.r]

/-- 9-variable integer polynomial `polyA` representing `circleA` (degree `≤ 5`). -/
noncomputable def polyA : MvPolynomial (Fin 9) ℤ :=
  circleA (X 3 - X 0) (X 4 - X 1) (X 6 - X 0) (X 7 - X 1) (X 2) (X 5) (X 8)

/-- 9-variable integer polynomial `polyB1 s1` representing `circleB1` (degree `≤ 3`). -/
noncomputable def polyB1 (s1 : ℤ) : MvPolynomial (Fin 9) ℤ :=
  circleB1 (X 3 - X 0) (X 6 - X 0) (X 7 - X 1) (C s1)

/-- 9-variable integer polynomial `polyB2 s2` representing `circleB2` (degree `≤ 3`). -/
noncomputable def polyB2 (s2 : ℤ) : MvPolynomial (Fin 9) ℤ :=
  circleB2 (X 3 - X 0) (X 4 - X 1) (X 6 - X 0) (C s2)

/-- 9-variable integer polynomial `polyQ1` representing `circleQ1` (degree `≤ 8`). -/
noncomputable def polyQ1 : MvPolynomial (Fin 9) ℤ :=
  circleQ1 (X 3 - X 0) (X 4 - X 1) (X 6 - X 0) (X 7 - X 1) (X 2) (X 5) (X 8)

/-- 9-variable integer polynomial `polyQ1Swap` representing `circleQ1Swap` (degree `≤ 8`). -/
noncomputable def polyQ1Swap : MvPolynomial (Fin 9) ℤ :=
  circleQ1Swap (X 3 - X 0) (X 4 - X 1) (X 6 - X 0) (X 7 - X 1) (X 2) (X 5) (X 8)

/-- 9-variable integer polynomial `polyQ2` representing `circleQ2` (degree `≤ 6`). -/
noncomputable def polyQ2 : MvPolynomial (Fin 9) ℤ :=
  circleQ2 (X 3 - X 0) (X 4 - X 1) (X 6 - X 0) (X 7 - X 1) (X 2) (X 5) (X 8)

/-- 9-variable integer polynomial `polyEPlus` representing `circleEPlus` (degree `≤ 6`). -/
noncomputable def polyEPlus : MvPolynomial (Fin 9) ℤ :=
  circleEPlus (X 3 - X 0) (X 4 - X 1) (X 6 - X 0) (X 7 - X 1) (X 2) (X 5) (X 8)

/-- 9-variable integer polynomial `polyEMinus` representing `circleEMinus` (degree `≤ 6`). -/
noncomputable def polyEMinus : MvPolynomial (Fin 9) ℤ :=
  circleEMinus (X 3 - X 0) (X 4 - X 1) (X 6 - X 0) (X 7 - X 1) (X 2) (X 5) (X 8)

private theorem deg_circle_building_blocks {σ : Type*}
    {c01x c01y c02x c02y r0 r1 r2 : MvPolynomial σ ℤ}
    (h1 : c01x.totalDegree ≤ 1) (h2 : c01y.totalDegree ≤ 1)
    (h3 : c02x.totalDegree ≤ 1) (h4 : c02y.totalDegree ≤ 1)
    (hr0 : r0.totalDegree ≤ 1) (hr1 : r1.totalDegree ≤ 1) (hr2 : r2.totalDegree ≤ 1) :
    (c01x ^ 2 + c01y ^ 2).totalDegree ≤ 2 ∧
    (c02x ^ 2 + c02y ^ 2).totalDegree ≤ 2 ∧
    ((c01x ^ 2 + c01y ^ 2) - r1 ^ 2 + r0 ^ 2).totalDegree ≤ 2 ∧
    ((c02x ^ 2 + c02y ^ 2) - r2 ^ 2 + r0 ^ 2).totalDegree ≤ 2 := by
  have hc01 : (c01x ^ 2 + c01y ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sq_le h1) (totalDegree_sq_le h2)
  have hc02 : (c02x ^ 2 + c02y ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sq_le h3) (totalDegree_sq_le h4)
  refine ⟨hc01, hc02, ?_, ?_⟩
  · exact totalDegree_add_le (totalDegree_sub_le hc01 (totalDegree_sq_le hr1))
      (totalDegree_sq_le hr0)
  · exact totalDegree_add_le (totalDegree_sub_le hc02 (totalDegree_sq_le hr2))
      (totalDegree_sq_le hr0)

private theorem deg_threeCircle_blocks :
    (X 3 - X 0 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 1 ∧
    (X 4 - X 1 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 1 ∧
    (X 6 - X 0 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 1 ∧
    (X 7 - X 1 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 1 ∧
    ((X 3 - X 0 : MvPolynomial (Fin 9) ℤ) ^ 2 + (X 4 - X 1) ^ 2).totalDegree ≤ 2 ∧
    ((X 6 - X 0 : MvPolynomial (Fin 9) ℤ) ^ 2 + (X 7 - X 1) ^ 2).totalDegree ≤ 2 ∧
    (((X 3 - X 0 : MvPolynomial (Fin 9) ℤ) ^ 2 + (X 4 - X 1) ^ 2) -
      X 5 ^ 2 + X 2 ^ 2).totalDegree ≤ 2 ∧
    (((X 6 - X 0 : MvPolynomial (Fin 9) ℤ) ^ 2 + (X 7 - X 1) ^ 2) -
      X 8 ^ 2 + X 2 ^ 2).totalDegree ≤ 2 := by
  have h1 : (X 3 - X 0 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 1 :=
    totalDegree_sub_le (totalDegree_X_le_one 3) (totalDegree_X_le_one 0)
  have h2 : (X 4 - X 1 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 1 :=
    totalDegree_sub_le (totalDegree_X_le_one 4) (totalDegree_X_le_one 1)
  have h3 : (X 6 - X 0 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 1 :=
    totalDegree_sub_le (totalDegree_X_le_one 6) (totalDegree_X_le_one 0)
  have h4 : (X 7 - X 1 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 1 :=
    totalDegree_sub_le (totalDegree_X_le_one 7) (totalDegree_X_le_one 1)
  obtain ⟨hc1, hc2, ha1, ha2⟩ := deg_circle_building_blocks h1 h2 h3 h4
    (totalDegree_X_le_one 2) (totalDegree_X_le_one 5) (totalDegree_X_le_one 8)
  exact ⟨h1, h2, h3, h4, hc1, hc2, ha1, ha2⟩

/-- `polyA` has total degree at most `5` (`main.tex:482`). -/
theorem totalDegree_polyA_le : polyA.totalDegree ≤ 5 := by
  unfold polyA circleA
  obtain ⟨_, h2, _, h4, hc1, hc2, ha1, ha2⟩ := deg_threeCircle_blocks
  exact totalDegree_sub_le
    (totalDegree_mul_le (totalDegree_mul_le ha2 h4) hc1)
    (totalDegree_mul_le (totalDegree_mul_le ha1 h2) hc2)

/-- `polyB1 s1` has total degree at most `3`. -/
theorem totalDegree_polyB1_le (s1 : ℤ) : (polyB1 s1).totalDegree ≤ 3 := by
  unfold polyB1 circleB1
  obtain ⟨h1, _, _, _, _, hc2, _, _⟩ := deg_threeCircle_blocks
  have hs : (-C s1 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 0 := by
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
  exact totalDegree_mul_le (totalDegree_mul_le hs h1) hc2

/-- `polyB2 s2` has total degree at most `3`. -/
theorem totalDegree_polyB2_le (s2 : ℤ) : (polyB2 s2).totalDegree ≤ 3 := by
  unfold polyB2 circleB2
  obtain ⟨_, _, h3, _, hc1, _, _, _⟩ := deg_threeCircle_blocks
  have hs : (C s2 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 0 := by
    rw [MvPolynomial.totalDegree_C]
  exact totalDegree_mul_le (totalDegree_mul_le hs h3) hc1

private theorem totalDegree_circleQ1_le {σ : Type*}
    {c01x c01y c02x c02y r0 r1 r2 : MvPolynomial σ ℤ}
    (h1 : c01x.totalDegree ≤ 1) (h2 : c01y.totalDegree ≤ 1)
    (h3 : c02x.totalDegree ≤ 1) (h4 : c02y.totalDegree ≤ 1)
    (hr0 : r0.totalDegree ≤ 1) (hr1 : r1.totalDegree ≤ 1) (hr2 : r2.totalDegree ≤ 1) :
    (circleQ1 c01x c01y c02x c02y r0 r1 r2).totalDegree ≤ 8 := by
  unfold circleQ1
  obtain ⟨hc1, hc2, ha1, ha2⟩ := deg_circle_building_blocks h1 h2 h3 h4 hr0 hr1 hr2
  have h2c : (2 : MvPolynomial σ ℤ).totalDegree ≤ 0 := totalDegree_intCast_le_zero 2
  have h4c : (4 : MvPolynomial σ ℤ).totalDegree ≤ 0 := totalDegree_intCast_le_zero 4
  have hp1 : ((c02x ^ 2 + c02y ^ 2 - r2 ^ 2 + r0 ^ 2) * (c01x ^ 2 + c01y ^ 2) -
      2 * (c01x ^ 2 + c01y ^ 2 - r1 ^ 2 + r0 ^ 2) * c01y * c02y).totalDegree ≤ 4 :=
    totalDegree_sub_le (totalDegree_mul_le ha2 hc1)
      (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le h2c ha1) h2) h4)
  have hp2 : (4 * r0 ^ 2 * (c01x ^ 2 * c02y ^ 2 - c01y ^ 2 * c02x ^ 2)).totalDegree ≤ 6 :=
    totalDegree_mul_le (totalDegree_mul_le h4c (totalDegree_sq_le hr0))
      (totalDegree_sub_le (totalDegree_mul_le (totalDegree_sq_le h1) (totalDegree_sq_le h4))
        (totalDegree_mul_le (totalDegree_sq_le h2) (totalDegree_sq_le h3)))
  have hterm1 := totalDegree_mul_le hc1 (totalDegree_add_le (totalDegree_mul_le ha2 hp1) hp2)
  have hterm2 := totalDegree_mul_le
    (totalDegree_mul_le (totalDegree_sq_le ha1)
      (totalDegree_sub_le (totalDegree_sq_le h1) (totalDegree_sq_le h2))) hc2
  exact totalDegree_sub_le hterm1 hterm2

/-- `polyQ1` has total degree at most `8` (`main.tex:516`). -/
theorem totalDegree_polyQ1_le : polyQ1.totalDegree ≤ 8 :=
  totalDegree_circleQ1_le
    (totalDegree_sub_le (totalDegree_X_le_one 3) (totalDegree_X_le_one 0))
    (totalDegree_sub_le (totalDegree_X_le_one 4) (totalDegree_X_le_one 1))
    (totalDegree_sub_le (totalDegree_X_le_one 6) (totalDegree_X_le_one 0))
    (totalDegree_sub_le (totalDegree_X_le_one 7) (totalDegree_X_le_one 1))
    (totalDegree_X_le_one 2) (totalDegree_X_le_one 5) (totalDegree_X_le_one 8)

/-- `polyQ1Swap` has total degree at most `8`. -/
theorem totalDegree_polyQ1Swap_le : polyQ1Swap.totalDegree ≤ 8 :=
  totalDegree_circleQ1_le
    (totalDegree_sub_le (totalDegree_X_le_one 6) (totalDegree_X_le_one 0))
    (totalDegree_sub_le (totalDegree_X_le_one 7) (totalDegree_X_le_one 1))
    (totalDegree_sub_le (totalDegree_X_le_one 3) (totalDegree_X_le_one 0))
    (totalDegree_sub_le (totalDegree_X_le_one 4) (totalDegree_X_le_one 1))
    (totalDegree_X_le_one 2) (totalDegree_X_le_one 8) (totalDegree_X_le_one 5)

private theorem deg_threeCircle_deg6_template {p2 p3 : MvPolynomial (Fin 9) ℤ}
    (hp2 : p2.totalDegree ≤ 6) (hp3 : p3.totalDegree ≤ 4) :
    let c01sq : MvPolynomial (Fin 9) ℤ := (X 3 - X 0) ^ 2 + (X 4 - X 1) ^ 2
    let c02sq : MvPolynomial (Fin 9) ℤ := (X 6 - X 0) ^ 2 + (X 7 - X 1) ^ 2
    let ha01 := c01sq - X 5 ^ 2 + X 2 ^ 2
    let ha02 := c02sq - X 8 ^ 2 + X 2 ^ 2
    (c02sq * ha01 ^ 2 + c01sq * ha02 ^ 2 - p2 - 4 * X 2 ^ 2 * p3).totalDegree ≤ 6 := by
  obtain ⟨_, _, _, _, hc1, hc2, ha1, ha2⟩ := deg_threeCircle_blocks
  have h4c : (4 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 0 := totalDegree_intCast_le_zero 4
  have hp1 := totalDegree_add_le
    (totalDegree_mul_le hc2 (totalDegree_sq_le ha1))
    (totalDegree_mul_le hc1 (totalDegree_sq_le ha2))
  have htail := totalDegree_mul_le
    (totalDegree_mul_le h4c (totalDegree_sq_le (totalDegree_X_le_one 2))) hp3
  exact totalDegree_sub_le (totalDegree_sub_le hp1 hp2) htail

/-- `polyQ2` has total degree at most `6` (`main.tex:516`). -/
theorem totalDegree_polyQ2_le : polyQ2.totalDegree ≤ 6 := by
  unfold polyQ2 circleQ2
  obtain ⟨h1, h2, h3, h4, _, _, ha1, ha2⟩ := deg_threeCircle_blocks
  have h2c : (2 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 0 := totalDegree_intCast_le_zero 2
  exact deg_threeCircle_deg6_template
    (totalDegree_mul_le
      (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le h2c h2) h4) ha1) ha2)
    (totalDegree_add_le
      (totalDegree_add_le
        (totalDegree_mul_le (totalDegree_sq_le h2) (totalDegree_sq_le h3))
        (totalDegree_mul_le (totalDegree_sq_le h1) (totalDegree_sq_le h4)))
      (totalDegree_mul_le (totalDegree_mul_le h2c (totalDegree_sq_le h1)) (totalDegree_sq_le h3)))

/-- `polyEPlus` has total degree at most `6` (`main.tex:533–538`). -/
theorem totalDegree_polyEPlus_le : polyEPlus.totalDegree ≤ 6 := by
  unfold polyEPlus circleEPlus
  obtain ⟨h1, h2, h3, h4, _, _, ha1, ha2⟩ := deg_threeCircle_blocks
  have h2c : (2 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 0 := totalDegree_intCast_le_zero 2
  exact deg_threeCircle_deg6_template
    (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le h2c ha1) ha2)
      (totalDegree_add_le (totalDegree_mul_le h2 h4) (totalDegree_mul_le h1 h3)))
    (totalDegree_sq_le (totalDegree_sub_le (totalDegree_mul_le h1 h4) (totalDegree_mul_le h2 h3)))

/-- `polyEMinus` has total degree at most `6` (`main.tex:533–538`). -/
theorem totalDegree_polyEMinus_le : polyEMinus.totalDegree ≤ 6 := by
  unfold polyEMinus circleEMinus
  obtain ⟨h1, h2, h3, h4, _, _, ha1, ha2⟩ := deg_threeCircle_blocks
  have h2c : (2 : MvPolynomial (Fin 9) ℤ).totalDegree ≤ 0 := totalDegree_intCast_le_zero 2
  exact deg_threeCircle_deg6_template
    (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le h2c ha1) ha2)
      (totalDegree_sub_le (totalDegree_mul_le h2 h4) (totalDegree_mul_le h1 h3)))
    (totalDegree_sq_le (totalDegree_add_le (totalDegree_mul_le h1 h4) (totalDegree_mul_le h2 h3)))

/-- Evaluation of `polyA` on `threeCircleParams C₀ C₁ C₂` equals `circleA`. -/
theorem aeval_polyA (C₀ C₁ C₂ : Circle2D) :
    MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂) polyA =
      circleA (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r := by
  simp [polyA, circleA, threeCircleParams, diffX, diffY]

/-- Evaluation of `polyB1 s1` on `threeCircleParams C₀ C₁ C₂` equals `circleB1`. -/
theorem aeval_polyB1 (C₀ C₁ C₂ : Circle2D) (s1 : ℤ) :
    MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂) (polyB1 s1) =
      circleB1 (diffX C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) (s1 : ℝ) := by
  simp [polyB1, circleB1, threeCircleParams, diffX, diffY]

/-- Evaluation of `polyB2 s2` on `threeCircleParams C₀ C₁ C₂` equals `circleB2`. -/
theorem aeval_polyB2 (C₀ C₁ C₂ : Circle2D) (s2 : ℤ) :
    MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂) (polyB2 s2) =
      circleB2 (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (s2 : ℝ) := by
  simp [polyB2, circleB2, threeCircleParams, diffX, diffY]

/-- Evaluation of `polyQ1` on `threeCircleParams C₀ C₁ C₂` equals `circleQ1`. -/
theorem aeval_polyQ1 (C₀ C₁ C₂ : Circle2D) :
    MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂) polyQ1 =
      circleQ1 (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r := by
  simp [polyQ1, circleQ1, threeCircleParams, diffX, diffY]

/-- Evaluation of `polyQ1Swap` on `threeCircleParams C₀ C₁ C₂` equals `circleQ1Swap`. -/
theorem aeval_polyQ1Swap (C₀ C₁ C₂ : Circle2D) :
    MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂) polyQ1Swap =
      circleQ1Swap (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r := by
  simp [polyQ1Swap, circleQ1Swap, circleQ1, threeCircleParams, diffX, diffY]

/-- Evaluation of `polyQ2` on `threeCircleParams C₀ C₁ C₂` equals `circleQ2`. -/
theorem aeval_polyQ2 (C₀ C₁ C₂ : Circle2D) :
    MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂) polyQ2 =
      circleQ2 (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r := by
  simp [polyQ2, circleQ2, threeCircleParams, diffX, diffY]

/-- Evaluation of `polyEPlus` on `threeCircleParams C₀ C₁ C₂` equals `circleEPlus`. -/
theorem aeval_polyEPlus (C₀ C₁ C₂ : Circle2D) :
    MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂) polyEPlus =
      circleEPlus (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r := by
  simp [polyEPlus, circleEPlus, threeCircleParams, diffX, diffY]

/-- Evaluation of `polyEMinus` on `threeCircleParams C₀ C₁ C₂` equals `circleEMinus`. -/
theorem aeval_polyEMinus (C₀ C₁ C₂ : Circle2D) :
    MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂) polyEMinus =
      circleEMinus (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₀ C₂) (diffY C₀ C₂) C₀.r C₁.r C₂.r := by
  simp [polyEMinus, circleEMinus, threeCircleParams, diffX, diffY]

/-- **End-to-end `MvPolynomial` degree-`≤ 8` vertical comparison theorem (`main.tex:415, 539`)**:
comparing the `y`-coordinates of two intersections on a common circle `C₀` reduces directly to
`radicalSignDecision` evaluated on `MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂)` of the
integer polynomials `polyA` (deg `≤ 5`), `polyB1 s₁`, `polyB2 s₂` (deg `≤ 3`), `polyQ1`,
`polyQ1Swap` (deg `≤ 8`), `polyQ2`, `polyEPlus`, and `polyEMinus` (deg `≤ 6`). -/
theorem circleIntersection_y_lt_iff_mvPoly_deg8 {C₀ C₁ C₂ : Circle2D}
    (hd₁ : sqDist C₀ C₁ ≠ 0) (hd₂ : sqDist C₀ C₂ ≠ 0)
    (hβ₁ : 0 ≤ betaHatSq C₀ C₁) (hβ₂ : 0 ≤ betaHatSq C₀ C₂)
    {s₁ s₂ : ℤ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    (circleIntersection C₀ C₁ s₁).2 < (circleIntersection C₀ C₂ s₂).2 ↔
      let e := MvPolynomial.aeval (threeCircleParams C₀ C₁ C₂)
      radicalSignDecision
        (e polyA) (e (polyB1 s₁)) (e (polyB2 s₂))
        (e polyQ1) (e polyQ1Swap) (e polyQ2) (e polyEPlus * e polyEMinus) := by
  have hs₁R : ((s₁ : ℝ)) ^ 2 = 1 := by exact_mod_cast hs₁
  have hs₂R : ((s₂ : ℝ)) ^ 2 = 1 := by exact_mod_cast hs₂
  dsimp only
  rw [aeval_polyA, aeval_polyB1, aeval_polyB2, aeval_polyQ1, aeval_polyQ1Swap, aeval_polyQ2,
    aeval_polyEPlus, aeval_polyEMinus]
  exact circleIntersection_y_lt_iff_deg8 hd₁ hd₂ hβ₁ hβ₂ hs₁R hs₂R

/-! ### Four-circle divisibility by `c_{01}⁴ c_{23}⁴` (`main.tex:540–541`) -/

section FourCircleAlgebra

variable {R : Type*} [CommRing R]

/-- Four-circle linear term `A₄ = 2 (c_{2y} - c_{0y}) c_{01}² c_{23}² + α̂_{23} c_{23y} c_{01}²
- α̂_{01} c_{01y} c_{23}²` comparing `p_{01y}` and `p_{23y}`. -/
def fourCircleA (c01x c01y c23x c23y dy r0 r1 r2 r3 : R) : R :=
  let a := c01x ^ 2 + c01y ^ 2
  let b := c23x ^ 2 + c23y ^ 2
  let ha01 := a - r1 ^ 2 + r0 ^ 2
  let ha23 := b - r3 ^ 2 + r2 ^ 2
  2 * dy * a * b + ha23 * c23y * a - ha01 * c01y * b

/-- Degree-6 intermediate polynomial `S` for the four-circle quotient. -/
def fourCircleS (c01x c01y c23x c23y dy r0 r1 r2 r3 : R) : R :=
  let a := c01x ^ 2 + c01y ^ 2
  let b := c23x ^ 2 + c23y ^ 2
  let ha01 := a - r1 ^ 2 + r0 ^ 2
  let ha23 := b - r3 ^ 2 + r2 ^ 2
  a * ha23 ^ 2 + b * ha01 ^ 2 + 4 * dy ^ 2 * a * b +
    4 * dy * a * ha23 * c23y - 4 * dy * b * ha01 * c01y -
    2 * ha01 * ha23 * c01y * c23y - 4 * r0 ^ 2 * c01x ^ 2 * b -
    4 * r2 ^ 2 * c23x ^ 2 * a

/-- Explicit degree-12 quotient `Q₁₂` of the four-circle analog of `E` after dividing out
`c_{01}⁴ c_{23}⁴` (`main.tex:540–541`). -/
def fourCircleQ12 (c01x c01y c23x c23y dy r0 r1 r2 r3 : R) : R :=
  let a := c01x ^ 2 + c01y ^ 2
  let b := c23x ^ 2 + c23y ^ 2
  let ha01 := a - r1 ^ 2 + r0 ^ 2
  let ha23 := b - r3 ^ 2 + r2 ^ 2
  fourCircleS c01x c01y c23x c23y dy r0 r1 r2 r3 ^ 2 -
    4 * c01x ^ 2 * c23x ^ 2 * (4 * r0 ^ 2 * a - ha01 ^ 2) * (4 * r2 ^ 2 * b - ha23 ^ 2)

private theorem fourCircle_radL2_abstract
    (c01x c01y c23x c23y dy r0 r2 ha01 ha23 : R) :
    let a := c01x ^ 2 + c01y ^ 2
    let b := c23x ^ 2 + c23y ^ 2
    (2 * dy * a * b + ha23 * c23y * a - ha01 * c01y * b) ^ 2 -
      c01x ^ 2 * b ^ 2 * (4 * r0 ^ 2 * a - ha01 ^ 2) -
      c23x ^ 2 * a ^ 2 * (4 * r2 ^ 2 * b - ha23 ^ 2) =
    a * b * (a * ha23 ^ 2 + b * ha01 ^ 2 + 4 * dy ^ 2 * a * b +
      4 * dy * a * ha23 * c23y - 4 * dy * b * ha01 * c01y -
      2 * ha01 * ha23 * c01y * c23y - 4 * r0 ^ 2 * c01x ^ 2 * b -
      4 * r2 ^ 2 * c23x ^ 2 * a) := by
  intro a b
  have ha : c01x ^ 2 + c01y ^ 2 = a := rfl
  have hb : c23x ^ 2 + c23y ^ 2 = b := rfl
  have h1 : ha01 ^ 2 * b ^ 2 * (c01x ^ 2 + c01y ^ 2) = a * b * (b * ha01 ^ 2) := by
    rw [ha]; ring
  have h2 : ha23 ^ 2 * a ^ 2 * (c23x ^ 2 + c23y ^ 2) = a * b * (a * ha23 ^ 2) := by
    rw [hb]; ring
  calc (2 * dy * a * b + ha23 * c23y * a - ha01 * c01y * b) ^ 2 -
          c01x ^ 2 * b ^ 2 * (4 * r0 ^ 2 * a - ha01 ^ 2) -
          c23x ^ 2 * a ^ 2 * (4 * r2 ^ 2 * b - ha23 ^ 2)
      = ha01 ^ 2 * b ^ 2 * (c01x ^ 2 + c01y ^ 2) + ha23 ^ 2 * a ^ 2 * (c23x ^ 2 + c23y ^ 2) +
          a * b * (4 * dy ^ 2 * a * b + 4 * dy * a * ha23 * c23y - 4 * dy * b * ha01 * c01y -
            2 * ha01 * ha23 * c01y * c23y - 4 * r0 ^ 2 * c01x ^ 2 * b -
            4 * r2 ^ 2 * c23x ^ 2 * a) := by ring
    _ = a * b * (a * ha23 ^ 2 + b * ha01 ^ 2 + 4 * dy ^ 2 * a * b +
          4 * dy * a * ha23 * c23y - 4 * dy * b * ha01 * c01y -
          2 * ha01 * ha23 * c01y * c23y - 4 * r0 ^ 2 * c01x ^ 2 * b -
          4 * r2 ^ 2 * c23x ^ 2 * a) := by
          rw [h1, h2]
          ring

/-- **Four-circle divisibility theorem (`main.tex:540–541`)**: the four-circle analog of `E`
factors as `c_{01}⁴ c_{23}⁴ · Q₁₂` over any commutative ring. -/
theorem fourCircle_radE_factor (c01x c01y c23x c23y dy r0 r1 r2 r3 s1 s2 : R)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    let a := c01x ^ 2 + c01y ^ 2
    let b := c23x ^ 2 + c23y ^ 2
    let ha01 := a - r1 ^ 2 + r0 ^ 2
    let ha23 := b - r3 ^ 2 + r2 ^ 2
    radE (fourCircleA c01x c01y c23x c23y dy r0 r1 r2 r3)
      (-s1 * c01x * b) (s2 * c23x * a)
      (4 * r0 ^ 2 * a - ha01 ^ 2) (4 * r2 ^ 2 * b - ha23 ^ 2) =
      a ^ 2 * b ^ 2 * fourCircleQ12 c01x c01y c23x c23y dy r0 r1 r2 r3 := by
  intro a b ha01 ha23
  rw [← radL2_sq_sub_eq_radE]
  have hB1 : (-s1 * c01x * b) ^ 2 = c01x ^ 2 * b ^ 2 := by
    calc (-s1 * c01x * b) ^ 2 = s1 ^ 2 * (c01x ^ 2 * b ^ 2) := by ring
      _ = c01x ^ 2 * b ^ 2 := by rw [hs1, one_mul]
  have hB2 : (s2 * c23x * a) ^ 2 = c23x ^ 2 * a ^ 2 := by
    calc (s2 * c23x * a) ^ 2 = s2 ^ 2 * (c23x ^ 2 * a ^ 2) := by ring
      _ = c23x ^ 2 * a ^ 2 := by rw [hs2, one_mul]
  have hL2 :
      radL2 (fourCircleA c01x c01y c23x c23y dy r0 r1 r2 r3)
        (-s1 * c01x * b) (s2 * c23x * a)
        (4 * r0 ^ 2 * a - ha01 ^ 2) (4 * r2 ^ 2 * b - ha23 ^ 2) =
      a * b * fourCircleS c01x c01y c23x c23y dy r0 r1 r2 r3 := by
    unfold radL2 fourCircleA fourCircleS
    rw [hB1, hB2]
    exact fourCircle_radL2_abstract c01x c01y c23x c23y dy r0 r2 ha01 ha23
  rw [hL2, hB1, hB2]
  unfold fourCircleQ12
  ring

end FourCircleAlgebra

/-- Coordinate map `Fin 12 → ℝ` packing `(c₀, r₀, c₁, r₁, c₂, r₂, c₃, r₃)` for four circles. -/
def fourCircleParams (C₀ C₁ C₂ C₃ : Circle2D) : Fin 12 → ℝ :=
  ![C₀.cx, C₀.cy, C₀.r, C₁.cx, C₁.cy, C₁.r, C₂.cx, C₂.cy, C₂.r, C₃.cx, C₃.cy, C₃.r]

/-- 12-variable integer polynomial `polyFourCircleQ12` representing the degree-12 four-circle
quotient (`main.tex:540–541`). -/
noncomputable def polyFourCircleQ12 : MvPolynomial (Fin 12) ℤ :=
  fourCircleQ12 (X 3 - X 0) (X 4 - X 1) (X 9 - X 6) (X 10 - X 7)
    (X 7 - X 1) (X 2) (X 5) (X 8) (X 11)

/-- Evaluation of `polyFourCircleQ12` on `fourCircleParams` equals `fourCircleQ12`. -/
theorem aeval_polyFourCircleQ12 (C₀ C₁ C₂ C₃ : Circle2D) :
    MvPolynomial.aeval (fourCircleParams C₀ C₁ C₂ C₃) polyFourCircleQ12 =
      fourCircleQ12 (diffX C₀ C₁) (diffY C₀ C₁) (diffX C₂ C₃) (diffY C₂ C₃)
        (C₂.cy - C₀.cy) C₀.r C₁.r C₂.r C₃.r := by
  simp [polyFourCircleQ12, fourCircleQ12, fourCircleS, fourCircleParams, diffX, diffY]

private theorem totalDegree_fourCircleS_le {σ : Type*}
    {c01x c01y c23x c23y dy r0 r1 r2 r3 : MvPolynomial σ ℤ}
    (h1 : c01x.totalDegree ≤ 1) (h2 : c01y.totalDegree ≤ 1)
    (h3 : c23x.totalDegree ≤ 1) (h4 : c23y.totalDegree ≤ 1)
    (hdy : dy.totalDegree ≤ 1) (hr0 : r0.totalDegree ≤ 1) (hr1 : r1.totalDegree ≤ 1)
    (hr2 : r2.totalDegree ≤ 1) (hr3 : r3.totalDegree ≤ 1) :
    (fourCircleS c01x c01y c23x c23y dy r0 r1 r2 r3).totalDegree ≤ 6 := by
  unfold fourCircleS
  have ha : (c01x ^ 2 + c01y ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sq_le h1) (totalDegree_sq_le h2)
  have hb : (c23x ^ 2 + c23y ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sq_le h3) (totalDegree_sq_le h4)
  have ha01 : (c01x ^ 2 + c01y ^ 2 - r1 ^ 2 + r0 ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sub_le ha (totalDegree_sq_le hr1)) (totalDegree_sq_le hr0)
  have ha23 : (c23x ^ 2 + c23y ^ 2 - r3 ^ 2 + r2 ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sub_le hb (totalDegree_sq_le hr3)) (totalDegree_sq_le hr2)
  have h2c : (2 : MvPolynomial σ ℤ).totalDegree ≤ 0 := totalDegree_intCast_le_zero 2
  have h4c : (4 : MvPolynomial σ ℤ).totalDegree ≤ 0 := totalDegree_intCast_le_zero 4
  have t1 := totalDegree_mul_le ha (totalDegree_sq_le ha23)
  have t2 := totalDegree_mul_le hb (totalDegree_sq_le ha01)
  have t3 := totalDegree_mul_le
    (totalDegree_mul_le (totalDegree_mul_le h4c (totalDegree_sq_le hdy)) ha) hb
  have t4 := totalDegree_mul_le
    (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le h4c hdy) ha) ha23) h4
  have t5 := totalDegree_mul_le
    (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le h4c hdy) hb) ha01) h2
  have t6 := totalDegree_mul_le
    (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le h2c ha01) ha23) h2) h4
  have t7 := totalDegree_mul_le
    (totalDegree_mul_le (totalDegree_mul_le h4c (totalDegree_sq_le hr0)) (totalDegree_sq_le h1)) hb
  have t8 := totalDegree_mul_le
    (totalDegree_mul_le (totalDegree_mul_le h4c (totalDegree_sq_le hr2)) (totalDegree_sq_le h3)) ha
  exact totalDegree_sub_le (totalDegree_sub_le (totalDegree_sub_le (totalDegree_sub_le
    (totalDegree_add_le (totalDegree_add_le (totalDegree_add_le t1 t2) t3) t4) t5) t6) t7) t8

private theorem totalDegree_fourCircleQ12_le {σ : Type*}
    {c01x c01y c23x c23y dy r0 r1 r2 r3 : MvPolynomial σ ℤ}
    (h1 : c01x.totalDegree ≤ 1) (h2 : c01y.totalDegree ≤ 1)
    (h3 : c23x.totalDegree ≤ 1) (h4 : c23y.totalDegree ≤ 1)
    (hdy : dy.totalDegree ≤ 1) (hr0 : r0.totalDegree ≤ 1) (hr1 : r1.totalDegree ≤ 1)
    (hr2 : r2.totalDegree ≤ 1) (hr3 : r3.totalDegree ≤ 1) :
    (fourCircleQ12 c01x c01y c23x c23y dy r0 r1 r2 r3).totalDegree ≤ 12 := by
  unfold fourCircleQ12
  have ha : (c01x ^ 2 + c01y ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sq_le h1) (totalDegree_sq_le h2)
  have hb : (c23x ^ 2 + c23y ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sq_le h3) (totalDegree_sq_le h4)
  have ha01 : (c01x ^ 2 + c01y ^ 2 - r1 ^ 2 + r0 ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sub_le ha (totalDegree_sq_le hr1)) (totalDegree_sq_le hr0)
  have ha23 : (c23x ^ 2 + c23y ^ 2 - r3 ^ 2 + r2 ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le (totalDegree_sub_le hb (totalDegree_sq_le hr3)) (totalDegree_sq_le hr2)
  have h4c : (4 : MvPolynomial σ ℤ).totalDegree ≤ 0 := totalDegree_intCast_le_zero 4
  have hS := totalDegree_fourCircleS_le h1 h2 h3 h4 hdy hr0 hr1 hr2 hr3
  have hC1 := totalDegree_sub_le
    (totalDegree_mul_le (totalDegree_mul_le h4c (totalDegree_sq_le hr0)) ha)
    (totalDegree_sq_le ha01)
  have hC2 := totalDegree_sub_le
    (totalDegree_mul_le (totalDegree_mul_le h4c (totalDegree_sq_le hr2)) hb)
    (totalDegree_sq_le ha23)
  have hR := totalDegree_mul_le
    (totalDegree_mul_le
      (totalDegree_mul_le (totalDegree_mul_le h4c (totalDegree_sq_le h1)) (totalDegree_sq_le h3))
      hC1) hC2
  exact totalDegree_sub_le (totalDegree_sq_le hS) hR

/-- `polyFourCircleQ12` has total degree at most `12` (`main.tex:540–541`). -/
theorem totalDegree_polyFourCircleQ12_le : polyFourCircleQ12.totalDegree ≤ 12 :=
  totalDegree_fourCircleQ12_le
    (totalDegree_sub_le (totalDegree_X_le_one 3) (totalDegree_X_le_one 0))
    (totalDegree_sub_le (totalDegree_X_le_one 4) (totalDegree_X_le_one 1))
    (totalDegree_sub_le (totalDegree_X_le_one 9) (totalDegree_X_le_one 6))
    (totalDegree_sub_le (totalDegree_X_le_one 10) (totalDegree_X_le_one 7))
    (totalDegree_sub_le (totalDegree_X_le_one 7) (totalDegree_X_le_one 1))
    (totalDegree_X_le_one 2) (totalDegree_X_le_one 5)
    (totalDegree_X_le_one 8) (totalDegree_X_le_one 11)

/-- Non-degenerate witness verifying `circleIntersection_y_lt_iff_deg8` on three concrete
intersecting circles: `C₀ = (0, 0, 5)`, `C₁ = (6, 0, 5)` (intersections `(3, ±4)`),
`C₂ = (0, 8, 5)` (intersections `(±3, 4)`), comparing `(3, -4)` against `(3, 4)`. -/
theorem circlePredicates_nonvacuity_witness :
    let C₀ : Circle2D := ⟨0, 0, 5⟩
    let C₁ : Circle2D := ⟨6, 0, 5⟩
    let C₂ : Circle2D := ⟨0, 8, 5⟩
    sqDist C₀ C₁ ≠ 0 ∧ sqDist C₀ C₂ ≠ 0 ∧
    0 < betaHatSq C₀ C₁ ∧ 0 < betaHatSq C₀ C₂ ∧
    onCircle C₀ (circleIntersection C₀ C₁ (-1)) ∧
    onCircle C₁ (circleIntersection C₀ C₁ (-1)) ∧
    onCircle C₀ (circleIntersection C₀ C₂ 1) ∧
    onCircle C₂ (circleIntersection C₀ C₂ 1) ∧
    (circleIntersection C₀ C₁ (-1)).2 < (circleIntersection C₀ C₂ 1).2 := by
  intro C₀ C₁ C₂
  have hd₁ : sqDist C₀ C₁ ≠ 0 := by norm_num [sqDist, diffX, diffY, C₀, C₁]
  have hd₂ : sqDist C₀ C₂ ≠ 0 := by norm_num [sqDist, diffX, diffY, C₀, C₂]
  have hβ₁ : 0 < betaHatSq C₀ C₁ := by
    norm_num [betaHatSq, alphaHat, sqDist, diffX, diffY, C₀, C₁]
  have hβ₂ : 0 < betaHatSq C₀ C₂ := by
    norm_num [betaHatSq, alphaHat, sqDist, diffX, diffY, C₀, C₂]
  have hon1 := onCircle_circleIntersection hd₁ (le_of_lt hβ₁) (s := -1) (by norm_num)
  have hon2 := onCircle_circleIntersection hd₂ (le_of_lt hβ₂) (s := 1) (by norm_num)
  refine ⟨hd₁, hd₂, hβ₁, hβ₂, hon1.1, hon1.2, hon2.1, hon2.2, ?_⟩
  have hy1 : (circleIntersection C₀ C₁ (-1)).2 < 0 := by
    unfold circleIntersection
    have hsqrt : 0 < Real.sqrt (betaHatSq C₀ C₁) := Real.sqrt_pos.mpr hβ₁
    have hdx : diffX C₀ C₁ = 6 := by norm_num [diffX, C₀, C₁]
    have hdy : diffY C₀ C₁ = 0 := by norm_num [diffY, C₀, C₁]
    have hsq : sqDist C₀ C₁ = 36 := by norm_num [sqDist, diffX, diffY, C₀, C₁]
    dsimp only
    rw [hdx, hdy, hsq]
    have hcy : C₀.cy = 0 := rfl
    rw [hcy]
    linarith
  have hy2 : 0 < (circleIntersection C₀ C₂ 1).2 := by
    unfold circleIntersection
    have hdx : diffX C₀ C₂ = 0 := by norm_num [diffX, C₀, C₂]
    have hdy : diffY C₀ C₂ = 8 := by norm_num [diffY, C₀, C₂]
    have hsq : sqDist C₀ C₂ = 64 := by norm_num [sqDist, diffX, diffY, C₀, C₂]
    have ha : alphaHat C₀ C₂ = 64 := by norm_num [alphaHat, sqDist, diffX, diffY, C₀, C₂]
    dsimp only
    rw [hdx, hdy, hsq, ha]
    have hcy : C₀.cy = 0 := rfl
    rw [hcy]
    norm_num
  exact lt_trans hy1 hy2

end Papers.arxiv_1308_1986

end
