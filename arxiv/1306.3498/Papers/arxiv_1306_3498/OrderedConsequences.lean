module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priya Shahi, Jatinderdeep Kaur, S. S.
   Bhatia, "Coincidence and Common Fixed Point Results for Generalized $\alpha$-$\psi$
   Contractive Type Mappings with Applications", arXiv:1306.3498,
   https://arxiv.org/abs/1306.3498. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1306_3498.MainResults

import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Standard and Partially Ordered Fixed-Point Consequences

This module formalizes Section 4.1 (standard metric fixed-point corollaries) and Section 4.2
(fixed-point corollaries on metric spaces endowed with a partial order) of Priya Shahi,
Jatinderdeep Kaur, and S. S. Bhatia, *Coincidence and Common Fixed Point Results for Generalized
$\alpha$-$\psi$ Contractive Type Mappings with Applications* (`arXiv:1306.3498v1`,
`main.tex`, lines 391–613) under standard Lean axioms.

## Main declarations

- `exists_coincidencePt_of_dist_le_psi_pairM`,
  `existsUnique_commonFixedPt_of_dist_le_psi_pairM`,
  `existsUnique_fixedPt_of_dist_le_psi_karapinarSametM`,
  `exists_coincidencePt_of_dist_le_psi_dist`,
  `existsUnique_commonFixedPt_of_dist_le_psi_dist`, `existsUnique_fixedPt_of_dist_le_psi_dist`,
  `existsUnique_fixedPt_of_dist_le_mul_karapinarSametM`, `existsUnique_fixedPt_of_hardyRogers`,
  `existsUnique_fixedPt_of_banach`, `existsUnique_fixedPt_of_kannan`,
  `existsUnique_fixedPt_of_chatterjea`: standard coincidence and unique fixed-point corollaries
  (including Karapinar–Samet, Berinde, Ćirić, Hardy–Rogers, Banach, Kannan, and Chatterjea
  contractions) derived from the main $\alpha$-$\psi$ pair theorems with $\alpha \equiv 1$.
- `IsNondecreasingSeq`, `IsOrderRegularSpace`, `IsGNondecreasing`, `IsGRegularSpace`,
  `coincidenceSet_id_left`: ordered-metric-space regularity and $g$-monotonicity predicates
  together with unfolding APIs and identity reductions.
- `exists_coincidencePt_of_ordered_pairM`, `existsUnique_commonFixedPt_of_ordered_pairM`:
  coincidence and unique common fixed-point theorems for $g$-nondecreasing pairs on partially
  ordered complete metric spaces.
- `ordered_missing_range_counterexample`, `ordered_kannan_half_counterexample`,
  `ordered_chatterjea_half_counterexample`: counterexamples witnessing omitted range inclusion
  and unconstrained / threshold-violation Kannan and Chatterjea constants in the ordered
  corollaries.
- `exists_coincidencePt_of_ordered_psi_dist`, `existsUnique_commonFixedPt_of_ordered_psi_dist`,
  `exists_coincidencePt_of_ordered_mul_pairM`,
  `existsUnique_commonFixedPt_of_ordered_mul_pairM`,
  `exists_coincidencePt_of_ordered_hardyRogers`,
  `existsUnique_commonFixedPt_of_ordered_hardyRogers`,
  `exists_coincidencePt_of_ordered_banach`, `existsUnique_commonFixedPt_of_ordered_banach`,
  `exists_coincidencePt_of_ordered_kannan`, `existsUnique_commonFixedPt_of_ordered_kannan`,
  `exists_coincidencePt_of_ordered_chatterjea`,
  `existsUnique_commonFixedPt_of_ordered_chatterjea`: repaired ordered pair corollaries.
- `exists_fixedPt_of_ordered_psi_dist`, `existsUnique_fixedPt_of_ordered_psi_dist`,
  `exists_fixedPt_of_ordered_mul_karapinarSametM`,
  `existsUnique_fixedPt_of_ordered_mul_karapinarSametM`,
  `exists_fixedPt_of_ordered_hardyRogers`, `existsUnique_fixedPt_of_ordered_hardyRogers`,
  `exists_fixedPt_of_ordered_banach`, `existsUnique_fixedPt_of_ordered_banach`,
  `exists_fixedPt_of_ordered_kannan`, `existsUnique_fixedPt_of_ordered_kannan`,
  `exists_fixedPt_of_ordered_chatterjea`, `existsUnique_fixedPt_of_ordered_chatterjea`,
  `existsUnique_commonFixedPt_ordered_witness`: single-map $g = \mathrm{id}$ specializations
  and a nontrivial non-identity sanity witness on $\mathbb{R}$.

## Source correspondence

- Source file: `main.tex` (`arXiv:1306.3498v1`, lines 391–613)
- Corollary 4.1 (`\label{cons1}`, `main.tex` lines 396–402):
  `exists_coincidencePt_of_dist_le_psi_pairM`, `existsUnique_commonFixedPt_of_dist_le_psi_pairM`
- Corollary 4.2 (`\label{cons2}`, `main.tex` lines 405–411):
  `existsUnique_fixedPt_of_dist_le_psi_karapinarSametM`
- Corollary 4.3 (`main.tex` lines 414–420):
  `exists_coincidencePt_of_dist_le_psi_dist`, `existsUnique_commonFixedPt_of_dist_le_psi_dist`
- Corollary 4.4 (`main.tex` lines 422–428): `existsUnique_fixedPt_of_dist_le_psi_dist`
- Corollary 4.5 (`main.tex` lines 430–437):
  `existsUnique_fixedPt_of_dist_le_mul_karapinarSametM`
- Corollary 4.6 (`main.tex` lines 439–445): `existsUnique_fixedPt_of_hardyRogers`
- Corollary 4.7 (`main.tex` lines 447–453): `existsUnique_fixedPt_of_banach`
- Corollary 4.8 (`main.tex` lines 455–461): `existsUnique_fixedPt_of_kannan`
- Corollary 4.9 (`main.tex` lines 463–469): `existsUnique_fixedPt_of_chatterjea`
- Definition 4.1 (`main.tex` lines 475–480): Mathlib `Monotone`
  (linked by `isGNondecreasing_id_iff`)
- Definition 4.2 (`main.tex` lines 482–484): `IsNondecreasingSeq`, `isNondecreasingSeq_iff_monotone`
- Definition 4.3 (`main.tex` lines 486–488): `IsOrderRegularSpace`
- Definition 4.4 (`main.tex` lines 490–495): `IsGNondecreasing`, `isGNondecreasing_id_iff`
- Definition 4.5 (`main.tex` lines 497–499): `IsGRegularSpace`, `isGRegularSpace_id_iff`
- Corollary 4.10 (`\label{partialorder}`, `main.tex` lines 502–533):
  `exists_coincidencePt_of_ordered_pairM`, `existsUnique_commonFixedPt_of_ordered_pairM`
- Corollary 4.11 (`main.tex` lines 537–546, repaired):
  `exists_coincidencePt_of_ordered_psi_dist`, `existsUnique_commonFixedPt_of_ordered_psi_dist`
- Corollary 4.12 (`main.tex` lines 549–558, repaired):
  `exists_coincidencePt_of_ordered_mul_pairM`, `existsUnique_commonFixedPt_of_ordered_mul_pairM`
- Corollary 4.13 (`main.tex` lines 560–569, repaired):
  `exists_coincidencePt_of_ordered_hardyRogers`, `existsUnique_commonFixedPt_of_ordered_hardyRogers`
- Corollary 4.14 (`main.tex` lines 571–580, repaired):
  `exists_coincidencePt_of_ordered_banach`, `existsUnique_commonFixedPt_of_ordered_banach`
- Corollary 4.15 (`main.tex` lines 582–591, repaired):
  `exists_coincidencePt_of_ordered_kannan`, `existsUnique_commonFixedPt_of_ordered_kannan`
- Corollary 4.16 (`main.tex` lines 593–602, repaired):
  `exists_coincidencePt_of_ordered_chatterjea`, `existsUnique_commonFixedPt_of_ordered_chatterjea`
- Remarks (`main.tex` lines 604–612, setting $g = I_X$ in Corollaries 4.11–4.16):
  `exists_fixedPt_of_ordered_psi_dist`, `existsUnique_fixedPt_of_ordered_psi_dist`,
  `exists_fixedPt_of_ordered_mul_karapinarSametM`,
  `existsUnique_fixedPt_of_ordered_mul_karapinarSametM`,
  `exists_fixedPt_of_ordered_hardyRogers`, `existsUnique_fixedPt_of_ordered_hardyRogers`,
  `exists_fixedPt_of_ordered_banach`, `existsUnique_fixedPt_of_ordered_banach`,
  `exists_fixedPt_of_ordered_kannan`, `existsUnique_fixedPt_of_ordered_kannan`,
  `exists_fixedPt_of_ordered_chatterjea`, `existsUnique_fixedPt_of_ordered_chatterjea`

## Formalization Notes

In `arXiv:1306.3498v1`, Section 4.2 contains two statement omissions/typos in Corollaries
4.11–4.16 (`main.tex` lines 537–602), together with a proof-step symmetry slip in Corollary
4.10 (`main.tex` lines 515–531):

1. **Proof of Corollary 4.10 (`main.tex` lines 515–531)**: The statement of Corollary 4.10 holds
   as written, but the proof defines $\alpha(x, y) = 1$ whenever $x \preceq y$ or $x \succeq y$,
   under which $\alpha(gx_n, gx_{n+1}) \ge 1$ only guarantees comparability rather than that
   $\{gx_n\}$ is nondecreasing when invoking $g$-regularity. Defining the directed weight
   $\tilde{\alpha}(x, y) = 1$ if $x \preceq y$ and $0$ otherwise validates every step verbatim.
2. **Omitted range inclusion $f(X) \subseteq g(X)$ in Corollaries 4.11–4.16 (`main.tex` lines
   538, 550, 561, 572, 583, 594)**: All six corollaries omit $f(X) \subseteq g(X)$ present in
   Corollary 4.10. Without it, constant maps $f(x) = 1$ and $g(x) = 0$ on $\mathbb{R}$ satisfy all
   stated hypotheses—including $g$-monotonicity, $g(0) \le f(0)$, $g$-regularity, closed range of
   $g$, weak compatibility, and every one of the six contractive inequalities—yet have no
   coincidence or common fixed point (`ordered_missing_range_counterexample`). Restoring
   `Set.range f ⊆ Set.range g` yields valid theorems.
3. **Unconstrained $\lambda$ and copy-pasted $(A, B, C)$ hypothesis in Corollaries 4.15–4.16
   (`main.tex` lines 583–587, 594–598)**: Both statements copy the Hardy–Rogers hypothesis
   $A, B, C \ge 0$ with $A + 2B + 2C \in (0, 1)$ while writing $\lambda$ in the Kannan and
   Chatterjea inequalities, leaving $\lambda$ unbound and unconstrained. Even with
   $f(X) \subseteq g(X)$ restored, $g = \mathrm{id}$, and $\lambda = 1/2 \in (0, 1)$, both
   inequalities fail to force a fixed point (`ordered_kannan_half_counterexample` on a closed
   ordered chain in $\mathbb{N} \to_b \mathbb{R}$, and `ordered_chatterjea_half_counterexample`
   via $x \mapsto x + 1$ on $\mathbb{R}$). Replacing the parameter condition with
   $0 \le \lambda < 1/2$ yields valid repaired theorems.
-/

@[expose] public section

namespace Papers.arxiv_1306_3498

section StandardFixedPoint

open Set Filter Function

/-- On a nonempty complete metric space, if $f(X) \subseteq g(X)$, $g(X)$ is closed, $\psi$ is
a $(c)$-comparison function, and $d(f(x), f(y)) \le \psi(M(g(x), g(y)))$ for all $x, y \in X$,
then $f$ and $g$ admit a coincidence point. -/
theorem exists_coincidencePt_of_dist_le_psi_pairM
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, dist (f x) (f y) ≤ ψ (pairM f g x y))
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact exists_coincidencePt_of_generalizedAlphaPsiContractivePair (α := fun _ _ ↦ (1 : ℝ))
    hrange ⟨fun _ _ ↦ zero_le_one, hψ, fun x y ↦ by simpa using hcontr x y⟩
    (fun _ _ _ ↦ le_rfl) ⟨x₀, le_rfl⟩ (fun _ _ _ _ ↦ ⟨id, strictMono_id, fun _ ↦ le_rfl⟩)
    hclosed

/-- On a nonempty complete metric space, if $f(X) \subseteq g(X)$, $g(X)$ is closed, $\psi$ is
a $(c)$-comparison function, $d(f(x), f(y)) \le \psi(M(g(x), g(y)))$ for all $x, y \in X$, and
$f, g$ commute at their coincidence points, then $f$ and $g$ admit a unique common fixed point. -/
theorem existsUnique_commonFixedPt_of_dist_le_psi_pairM
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, dist (f x) (f y) ≤ ψ (pairM f g x y))
    (hclosed : IsClosed (range g))
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact existsUnique_commonFixedPt_of_generalizedAlphaPsiContractivePair (α := fun _ _ ↦ (1 : ℝ))
    hrange ⟨fun _ _ ↦ zero_le_one, hψ, fun x y ↦ by simpa using hcontr x y⟩
    (fun _ _ _ ↦ le_rfl) ⟨x₀, le_rfl⟩ (fun _ _ _ _ ↦ ⟨id, strictMono_id, fun _ ↦ le_rfl⟩)
    hclosed (fun _ _ _ _ ↦ ⟨x₀, le_rfl, le_rfl⟩) hcomm

/-- Karapinar–Samet fixed-point theorem: on a nonempty complete metric space, if $\psi$ is a
$(c)$-comparison function and $d(f(x), f(y)) \le \psi(M(x, y))$ for all $x, y \in X$, then $f$
has a unique fixed point. -/
theorem existsUnique_fixedPt_of_dist_le_psi_karapinarSametM
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {ψ : ℝ → ℝ} {f : X → X}
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, dist (f x) (f y) ≤ ψ (karapinarSametM f x y)) :
    ∃! z : X, IsFixedPt f z := by
  have hcontr_pair : ∀ x y : X, dist (f x) (f y) ≤ ψ (pairM f id x y) := fun x y ↦ by
    rw [pairM_id_eq_karapinarSametM]
    exact hcontr x y
  obtain ⟨z, ⟨hfz, _⟩, huniq⟩ := existsUnique_commonFixedPt_of_dist_le_psi_pairM (g := id)
    (range_id.symm ▸ subset_univ _) hψ hcontr_pair (range_id.symm ▸ isClosed_univ)
    (weaklyCompatible_id_right f)
  exact ⟨z, hfz, fun y hy ↦ huniq y ⟨hy, rfl⟩⟩

/-- On a nonempty complete metric space, if $f(X) \subseteq g(X)$, $g(X)$ is closed, $\psi$ is
a $(c)$-comparison function, and $d(f(x), f(y)) \le \psi(d(g(x), g(y)))$ for all $x, y \in X$,
then $f$ and $g$ admit a coincidence point. -/
theorem exists_coincidencePt_of_dist_le_psi_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, dist (f x) (f y) ≤ ψ (dist (g x) (g y)))
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f :=
  exists_coincidencePt_of_dist_le_psi_pairM hrange hψ
    (fun x y ↦ (hcontr x y).trans
      (hψ.monotoneOn dist_nonneg (pairM_nonneg f g x y) (dist_le_pairM f g x y)))
    hclosed

/-- On a nonempty complete metric space, if $f(X) \subseteq g(X)$, $g(X)$ is closed, $\psi$ is
a $(c)$-comparison function, $d(f(x), f(y)) \le \psi(d(g(x), g(y)))$ for all $x, y \in X$, and
$f, g$ commute at their coincidence points, then $f$ and $g$ admit a unique common fixed point. -/
theorem existsUnique_commonFixedPt_of_dist_le_psi_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, dist (f x) (f y) ≤ ψ (dist (g x) (g y)))
    (hclosed : IsClosed (range g))
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z :=
  existsUnique_commonFixedPt_of_dist_le_psi_pairM hrange hψ
    (fun x y ↦ (hcontr x y).trans
      (hψ.monotoneOn dist_nonneg (pairM_nonneg f g x y) (dist_le_pairM f g x y)))
    hclosed hcomm

/-- Berinde fixed-point theorem: on a nonempty complete metric space, if $\psi$ is a
$(c)$-comparison function and $d(f(x), f(y)) \le \psi(d(x, y))$ for all $x, y \in X$, then $f$
has a unique fixed point. -/
theorem existsUnique_fixedPt_of_dist_le_psi_dist
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {ψ : ℝ → ℝ} {f : X → X}
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, dist (f x) (f y) ≤ ψ (dist x y)) :
    ∃! z : X, IsFixedPt f z :=
  existsUnique_fixedPt_of_dist_le_psi_karapinarSametM hψ fun x y ↦
    (hcontr x y).trans
      (hψ.monotoneOn dist_nonneg (karapinarSametM_nonneg f x y) (dist_le_karapinarSametM f x y))

/-- Ćirić fixed-point theorem for $\lambda \in [0, 1)$ (generalizing $\lambda \in (0, 1)$): on a
nonempty complete metric space, if $d(T(x), T(y)) \le \lambda M(x, y)$ for all $x, y \in X$, then
$T$ has a unique fixed point. -/
theorem existsUnique_fixedPt_of_dist_le_mul_karapinarSametM
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {lam : ℝ} {T : X → X}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤ lam * karapinarSametM T x y) :
    ∃! z : X, IsFixedPt T z :=
  existsUnique_fixedPt_of_dist_le_psi_karapinarSametM (isCComparisonFunction_const_mul hlam0 hlam1)
    hcontr

/-- Hardy–Rogers fixed-point theorem for $A, B, C \ge 0$ with $A + 2B + 2C < 1$ (generalizing
$A + 2B + 2C \in (0, 1)$): on a nonempty complete metric space, if
$d(Tx, Ty) \le A\,d(x, y) + B\,(d(x, Tx) + d(y, Ty)) + C\,(d(x, Ty) + d(y, Tx))$ for all
$x, y \in X$, then $T$ has a unique fixed point. -/
theorem existsUnique_fixedPt_of_hardyRogers
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {A B C : ℝ} {T : X → X}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hsum : A + 2 * B + 2 * C < 1)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤
      A * dist x y + B * (dist x (T x) + dist y (T y)) + C * (dist x (T y) + dist y (T x))) :
    ∃! z : X, IsFixedPt T z :=
  existsUnique_fixedPt_of_dist_le_mul_karapinarSametM (by linarith) hsum fun x y ↦
    (hcontr x y).trans (hardyRogers_le_mul_karapinarSametM T hA hB hC x y)

/-- Banach contraction principle for $\lambda \in [0, 1)$ (generalizing $\lambda \in (0, 1)$): on
a nonempty complete metric space, if $d(Tx, Ty) \le \lambda\,d(x, y)$ for all $x, y \in X$, then
$T$ has a unique fixed point. -/
theorem existsUnique_fixedPt_of_banach
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {lam : ℝ} {T : X → X}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤ lam * dist x y) :
    ∃! z : X, IsFixedPt T z :=
  existsUnique_fixedPt_of_hardyRogers hlam0 le_rfl le_rfl (by linarith) fun x y ↦ by
    simpa only [zero_mul, add_zero] using hcontr x y

/-- Kannan fixed-point theorem for $\lambda \in [0, 1/2)$ (generalizing
$\lambda \in (0, 1/2)$): on a nonempty complete metric space, if
$d(Tx, Ty) \le \lambda\,(d(x, Tx) + d(y, Ty))$ for all $x, y \in X$, then $T$ has a unique fixed
point. -/
theorem existsUnique_fixedPt_of_kannan
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {lam : ℝ} {T : X → X}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤ lam * (dist x (T x) + dist y (T y))) :
    ∃! z : X, IsFixedPt T z :=
  existsUnique_fixedPt_of_hardyRogers le_rfl hlam0 le_rfl (by linarith) fun x y ↦ by
    simpa only [zero_mul, zero_add, add_zero] using hcontr x y

/-- Chatterjea fixed-point theorem for $\lambda \in [0, 1/2)$ (generalizing
$\lambda \in (0, 1/2)$): on a nonempty complete metric space, if
$d(Tx, Ty) \le \lambda\,(d(x, Ty) + d(y, Tx))$ for all $x, y \in X$, then $T$ has a unique fixed
point. -/
theorem existsUnique_fixedPt_of_chatterjea
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {lam : ℝ} {T : X → X}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤ lam * (dist x (T y) + dist y (T x))) :
    ∃! z : X, IsFixedPt T z :=
  existsUnique_fixedPt_of_hardyRogers le_rfl le_rfl hlam0 (by linarith) fun x y ↦ by
    simpa only [zero_mul, zero_add] using hcontr x y

end StandardFixedPoint

section OrderedDefinitions

open Set Filter Function

/-- A sequence $u : \mathbb{N} \to X$ in a preorder is *nondecreasing* if $u(n) \le u(n + 1)$
for every $n \in \mathbb{N}$. -/
def IsNondecreasingSeq {X : Type*} [Preorder X] (u : ℕ → X) : Prop :=
  ∀ n : ℕ, u n ≤ u (n + 1)

lemma isNondecreasingSeq_def {X : Type*} [Preorder X] (u : ℕ → X) :
    IsNondecreasingSeq u = ∀ n : ℕ, u n ≤ u (n + 1) :=
  rfl

@[simp, grind =]
lemma isNondecreasingSeq_iff {X : Type*} [Preorder X] {u : ℕ → X} :
    IsNondecreasingSeq u ↔ ∀ n : ℕ, u n ≤ u (n + 1) :=
  Iff.rfl

/-- A sequence in a preorder satisfies `IsNondecreasingSeq u` if and only if it is `Monotone`. -/
theorem isNondecreasingSeq_iff_monotone {X : Type*} [Preorder X] {u : ℕ → X} :
    IsNondecreasingSeq u ↔ Monotone u :=
  ⟨fun h ↦ monotone_nat_of_le_succ h, fun h n ↦ h (Nat.le_succ n)⟩

/-- An ordered topological space $(X, \le)$ is *regular* if every nondecreasing sequence
$(u_n)$ converging to $x \in X$ has a subsequence $(u_{\varphi(k)})$ satisfying
$u_{\varphi(k)} \le x$ for all $k$. -/
def IsOrderRegularSpace (X : Type*) [PartialOrder X] [TopologicalSpace X] : Prop :=
  ∀ (u : ℕ → X) (x : X), IsNondecreasingSeq u → Tendsto u atTop (nhds x) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x

lemma isOrderRegularSpace_def (X : Type*) [PartialOrder X] [TopologicalSpace X] :
    IsOrderRegularSpace X =
      ∀ (u : ℕ → X) (x : X), IsNondecreasingSeq u → Tendsto u atTop (nhds x) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x :=
  rfl

@[simp, grind =]
lemma isOrderRegularSpace_iff {X : Type*} [PartialOrder X] [TopologicalSpace X] :
    IsOrderRegularSpace X ↔
      ∀ (u : ℕ → X) (x : X), IsNondecreasingSeq u → Tendsto u atTop (nhds x) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x :=
  Iff.rfl

/-- A self-mapping $f : X \to X$ on a preorder is *$g$-nondecreasing* (with respect to
$g : X \to X$) if $g(x) \le g(y)$ implies $f(x) \le f(y)$ for all $x, y \in X$. -/
def IsGNondecreasing {X : Type*} [Preorder X] (f g : X → X) : Prop :=
  ∀ x y : X, g x ≤ g y → f x ≤ f y

lemma isGNondecreasing_def {X : Type*} [Preorder X] (f g : X → X) :
    IsGNondecreasing f g = ∀ x y : X, g x ≤ g y → f x ≤ f y :=
  rfl

@[simp, grind =]
lemma isGNondecreasing_iff {X : Type*} [Preorder X] {f g : X → X} :
    IsGNondecreasing f g ↔ ∀ x y : X, g x ≤ g y → f x ≤ f y :=
  Iff.rfl

/-- Being $\mathrm{id}$-nondecreasing on a preorder is equivalent to `Monotone`. -/
theorem isGNondecreasing_id_iff {X : Type*} [Preorder X] {f : X → X} :
    IsGNondecreasing f id ↔ Monotone f :=
  ⟨fun h _ _ hxy ↦ h _ _ hxy, fun h _ _ hxy ↦ h hxy⟩

/-- An ordered topological space $(X, \le)$ is *$g$-regular* (with respect to $g : X \to X$) if
every nondecreasing sequence $(g(x_n))$ converging to $g(z)$ has a subsequence
$(g(x_{\varphi(k)}))$ satisfying $g(x_{\varphi(k)}) \le g(z)$ for all $k$. -/
def IsGRegularSpace {X : Type*} [PartialOrder X] [TopologicalSpace X] (g : X → X) : Prop :=
  ∀ (x : ℕ → X) (z : X), IsNondecreasingSeq (fun n ↦ g (x n)) →
    Tendsto (fun n ↦ g (x n)) atTop (nhds (g z)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, g (x (φ k)) ≤ g z

lemma isGRegularSpace_def {X : Type*} [PartialOrder X] [TopologicalSpace X] (g : X → X) :
    IsGRegularSpace g =
      ∀ (x : ℕ → X) (z : X), IsNondecreasingSeq (fun n ↦ g (x n)) →
        Tendsto (fun n ↦ g (x n)) atTop (nhds (g z)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, g (x (φ k)) ≤ g z :=
  rfl

@[simp, grind =]
lemma isGRegularSpace_iff {X : Type*} [PartialOrder X] [TopologicalSpace X] {g : X → X} :
    IsGRegularSpace g ↔
      ∀ (x : ℕ → X) (z : X), IsNondecreasingSeq (fun n ↦ g (x n)) →
        Tendsto (fun n ↦ g (x n)) atTop (nhds (g z)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, g (x (φ k)) ≤ g z :=
  Iff.rfl

/-- Regularity with respect to the identity mapping is equivalent to `IsOrderRegularSpace`. -/
theorem isGRegularSpace_id_iff {X : Type*} [PartialOrder X] [TopologicalSpace X] :
    IsGRegularSpace (id : X → X) ↔ IsOrderRegularSpace X :=
  Iff.rfl

/-- The coincidence set of $\mathrm{id}$ and $f$ coincides with the fixed-point set of $f$. -/
lemma coincidenceSet_id_left {X : Type*} (f : X → X) :
    coincidenceSet id f = fixedPoints f := by
  ext z
  simp [mem_coincidenceSet_iff, IsFixedPt, eq_comm]

end OrderedDefinitions

section OrderedPairMain

open Set Filter Function

/-- Helper: directed order-comparison weight $\tilde{\alpha}(x, y) = 1$ if $x \le y$ and $0$
otherwise satisfies all generalized $\alpha$-$\psi$ pair hypotheses under ordered pair
assumptions. -/
private noncomputable def directedOrderAlpha {X : Type*} [Preorder X] (x y : X) : ℝ :=
  by classical exact if x ≤ y then 1 else 0

private lemma directedOrderAlpha_apply {X : Type*} [Preorder X] (x y : X) :
    directedOrderAlpha x y = by classical exact if x ≤ y then 1 else 0 :=
  rfl

private lemma one_le_directedOrderAlpha_iff {X : Type*} [Preorder X] {x y : X} :
    1 ≤ directedOrderAlpha x y ↔ x ≤ y := by
  classical
  rw [directedOrderAlpha_apply]
  split_ifs with hxy
  · exact ⟨fun _ ↦ hxy, fun _ ↦ le_rfl⟩
  · exact ⟨fun h ↦ by linarith, fun h ↦ absurd h hxy⟩

private lemma directedOrderAlpha_contractivePair {X : Type*} [Preorder X] [MetricSpace X]
    {ψ : ℝ → ℝ} {f g : X → X} (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ ψ (pairM f g x y)) :
    IsGeneralizedAlphaPsiContractivePair directedOrderAlpha ψ f g := by
  classical
  refine ⟨fun x y ↦ ?_, hψ, fun x y ↦ ?_⟩
  · rw [directedOrderAlpha_apply]
    split_ifs <;> norm_num
  · rw [directedOrderAlpha_apply]
    split_ifs with hle
    · rw [one_mul]
      exact hcontr x y hle
    · rw [zero_mul]
      exact hψ.isComparisonFunction.apply_nonneg (pairM_nonneg f g x y)

private lemma directedOrderAlpha_admissibleWrt {X : Type*} [Preorder X] {f g : X → X}
    (hmono : IsGNondecreasing f g) :
    IsAlphaAdmissibleWrt directedOrderAlpha f g := fun _ _ hxy ↦
  one_le_directedOrderAlpha_iff.mpr (hmono _ _ (one_le_directedOrderAlpha_iff.mp hxy))

private lemma directedOrderAlpha_seq {X : Type*} [PartialOrder X] [MetricSpace X] {g : X → X}
    (hreg : IsGRegularSpace g) (x : ℕ → X) (z : X)
    (hchain : ∀ n, 1 ≤ directedOrderAlpha (g (x n)) (g (x (n + 1))))
    (htend : Tendsto (fun n ↦ g (x n)) atTop (nhds (g z))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ directedOrderAlpha (g (x (φ k))) (g z) := by
  have hnondec : IsNondecreasingSeq (fun n ↦ g (x n)) := fun n ↦
    one_le_directedOrderAlpha_iff.mp (hchain n)
  obtain ⟨φ, hφ, hsub⟩ := hreg x z hnondec htend
  exact ⟨φ, hφ, fun k ↦ one_le_directedOrderAlpha_iff.mpr (hsub k)⟩

/-- Coincidence point theorem on partially ordered complete metric spaces: if $f(X) \subseteq g(X)$,
$g(X)$ is closed, $f$ is $g$-nondecreasing, $(X, \le, d)$ is $g$-regular, $\psi$ is a
$(c)$-comparison function, $d(f(x), f(y)) \le \psi(M(g(x), g(y)))$ whenever $g(x) \le g(y)$, and
there exists $x_0 \in X$ with $g(x_0) \le f(x_0)$, then $f$ and $g$ have a coincidence point. -/
theorem exists_coincidencePt_of_ordered_pairM
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ ψ (pairM f g x y))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f := by
  obtain ⟨x₀, hx₀_le⟩ := hx₀
  exact exists_coincidencePt_of_generalizedAlphaPsiContractivePair hrange
    (directedOrderAlpha_contractivePair hψ hcontr)
    (directedOrderAlpha_admissibleWrt hmono)
    ⟨x₀, one_le_directedOrderAlpha_iff.mpr hx₀_le⟩
    (directedOrderAlpha_seq hreg)
    hclosed

/-- Unique common fixed-point theorem on partially ordered complete metric spaces: under the
hypotheses of `exists_coincidencePt_of_ordered_pairM`, if moreover every pair of coincidence points
$x, y \in C(g, f)$ admits $z \in X$ with $g(x) \le g(z)$ and $g(y) \le g(z)$ and $f, g$ commute at
their coincidence points, then $f$ and $g$ admit a unique common fixed point. -/
theorem existsUnique_commonFixedPt_of_ordered_pairM
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ ψ (pairM f g x y))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g))
    (hupper : ∀ x ∈ coincidenceSet g f, ∀ y ∈ coincidenceSet g f,
      ∃ z : X, g x ≤ g z ∧ g y ≤ g z)
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z := by
  obtain ⟨x₀, hx₀_le⟩ := hx₀
  exact existsUnique_commonFixedPt_of_generalizedAlphaPsiContractivePair hrange
    (directedOrderAlpha_contractivePair hψ hcontr)
    (directedOrderAlpha_admissibleWrt hmono)
    ⟨x₀, one_le_directedOrderAlpha_iff.mpr hx₀_le⟩
    (directedOrderAlpha_seq hreg)
    hclosed
    (fun u hu v hv ↦ by
      obtain ⟨w, hw₁, hw₂⟩ := hupper u hu v hv
      exact ⟨w, one_le_directedOrderAlpha_iff.mpr hw₁,
        one_le_directedOrderAlpha_iff.mpr hw₂⟩)
    hcomm

end OrderedPairMain

section OrderedCounterexamples

open Set Filter Function

/-- Counterexample showing that omitting $f(X) \subseteq g(X)$ invalidates all six specialized
ordered pair corollaries: on $\mathbb{R}$ with $f(x) = 1$ and $g(x) = 0$, every standing and
contractive hypothesis holds simultaneously, yet $f$ and $g$ have no coincidence or common fixed
point. -/
theorem ordered_missing_range_counterexample :
    ∃ (f g : ℝ → ℝ) (ψ : ℝ → ℝ),
      IsGNondecreasing f g ∧
      (∃ x₀ : ℝ, g x₀ ≤ f x₀) ∧
      IsGRegularSpace g ∧
      IsClosed (range g) ∧
      (∀ x y : ℝ, ∃ z : ℝ, g x ≤ g z ∧ g y ≤ g z) ∧
      WeaklyCompatible f g ∧
      IsCComparisonFunction ψ ∧
      (∀ x y : ℝ, g x ≤ g y → dist (f x) (f y) ≤ ψ (dist (g x) (g y))) ∧
      (∀ x y : ℝ, g x ≤ g y → dist (f x) (f y) ≤ (1 / 2 : ℝ) * pairM f g x y) ∧
      (∀ x y : ℝ, g x ≤ g y →
        dist (f x) (f y) ≤ (1 / 2 : ℝ) * dist (g x) (g y) +
          (0 : ℝ) * (dist (g x) (f x) + dist (g y) (f y)) +
          (0 : ℝ) * (dist (g x) (f y) + dist (g y) (f x))) ∧
      (∀ x y : ℝ, g x ≤ g y → dist (f x) (f y) ≤ (1 / 2 : ℝ) * dist (g x) (g y)) ∧
      (∀ x y : ℝ, g x ≤ g y →
        dist (f x) (f y) ≤ (1 / 4 : ℝ) * (dist (g x) (f x) + dist (g y) (f y))) ∧
      (∀ x y : ℝ, g x ≤ g y →
        dist (f x) (f y) ≤ (1 / 4 : ℝ) * (dist (g x) (f y) + dist (g y) (f x))) ∧
      (¬ ∃ z : ℝ, z ∈ coincidenceSet g f) ∧
      (¬ ∃ z : ℝ, f z = z ∧ g z = z) := by
  let f : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun _ ↦ 0
  let ψ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t
  have hψ : IsCComparisonFunction ψ := isCComparisonFunction_const_mul (by norm_num) (by norm_num)
  refine ⟨f, g, ψ, fun _ _ _ ↦ le_rfl, ⟨0, by norm_num [f, g]⟩,
    fun _ _ _ _ ↦ ⟨id, strictMono_id, fun _ ↦ le_rfl⟩, ?_, fun _ _ ↦ ⟨0, le_rfl, le_rfl⟩,
    fun x hx ↦ absurd hx (by norm_num [f, g]), hψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hrg : range g = {(0 : ℝ)} := by
      ext y
      simp [g]
    rw [hrg]
    exact isClosed_singleton
  · intro x y _
    simp [f, g, ψ]
  · intro x y _
    simp only [f, dist_self]
    exact mul_nonneg (by norm_num) (pairM_nonneg f g x y)
  · intro x y _
    simp [f, g]
  · intro x y _
    simp [f, g]
  · intro x y _
    simp [f, g]
  · intro x y _
    simp [f, g]
  · rintro ⟨z, hz⟩
    rw [mem_coincidenceSet_iff] at hz
    norm_num [f, g] at hz
  · rintro ⟨z, hfz, hgz⟩
    norm_num [f, g] at hfz hgz
    linarith

private noncomputable def orderedStepFn (n : ℕ) : BoundedContinuousFunction ℕ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun k ↦ if k ≤ n then (1 : ℝ) else 0) 1 fun k₁ k₂ ↦ by
    simp only [Real.dist_eq]
    split_ifs <;> norm_num

private lemma orderedStepFn_apply (n k : ℕ) :
    orderedStepFn n k = if k ≤ n then (1 : ℝ) else 0 :=
  rfl

private lemma orderedStepFn_le_iff {m n : ℕ} : orderedStepFn m ≤ orderedStepFn n ↔ m ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have hm_lt : n < m := lt_of_not_ge hlt
    have hk : orderedStepFn m m ≤ orderedStepFn n m := h m
    simp only [orderedStepFn_apply, le_rfl, ite_true, not_le.mpr hm_lt, ite_false] at hk
    norm_num at hk
  · intro hmn k
    change orderedStepFn m k ≤ orderedStepFn n k
    rw [orderedStepFn_apply, orderedStepFn_apply]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (h₁.trans hmn) h₂
    · norm_num
    · exact le_rfl

private lemma dist_orderedStepFn_le_one (m n : ℕ) :
    dist (orderedStepFn m) (orderedStepFn n) ≤ 1 := by
  refine (BoundedContinuousFunction.dist_le zero_le_one).2 fun k ↦ ?_
  simp only [orderedStepFn_apply, Real.dist_eq]
  split_ifs <;> norm_num

private lemma dist_orderedStepFn_eq_one_of_ne {m n : ℕ} (hne : m ≠ n) :
    dist (orderedStepFn m) (orderedStepFn n) = 1 := by
  refine le_antisymm (dist_orderedStepFn_le_one m n) ?_
  rcases ne_iff_lt_or_gt.mp hne with hmn | hnm
  · calc (1 : ℝ) = dist (orderedStepFn m n) (orderedStepFn n n) := by
          simp [orderedStepFn_apply, not_le.mpr hmn, Real.dist_eq]
      _ ≤ dist (orderedStepFn m) (orderedStepFn n) :=
          BoundedContinuousFunction.dist_coe_le_dist n
  · calc (1 : ℝ) = dist (orderedStepFn m m) (orderedStepFn n m) := by
          simp [orderedStepFn_apply, not_le.mpr hnm]
      _ ≤ dist (orderedStepFn m) (orderedStepFn n) :=
          BoundedContinuousFunction.dist_coe_le_dist m

private lemma orderedStepFn_injective : Function.Injective orderedStepFn := by
  intro m n h
  by_contra hne
  have h1 := dist_orderedStepFn_eq_one_of_ne hne
  rw [h, dist_self] at h1
  norm_num at h1

private noncomputable def kannanOrderedSet : Set (BoundedContinuousFunction ℕ ℝ) :=
  range orderedStepFn

private lemma isClosed_kannanOrderedSet : IsClosed kannanOrderedSet := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro a ha
  by_cases hnear : ∃ b ∈ kannanOrderedSet, dist b a < 1 / 2
  · obtain ⟨b, hb, hba⟩ := hnear
    have hne : b ≠ a := fun h ↦ ha (h ▸ hb)
    have hpos : 0 < dist b a := dist_pos.mpr hne
    refine ⟨dist b a, hpos, fun y hy ↦ ?_⟩
    rw [mem_compl_iff]
    intro hy_mem
    have hy_a : dist y a < 1 / 2 := lt_trans (Metric.mem_ball.mp hy) hba
    have hyb_lt : dist y b < 1 := by
      calc dist y b ≤ dist y a + dist a b := dist_triangle y a b
        _ = dist y a + dist b a := by rw [dist_comm a b]
        _ < 1 / 2 + 1 / 2 := add_lt_add hy_a hba
        _ = 1 := by norm_num
    obtain ⟨m, rfl⟩ := hy_mem
    obtain ⟨n, rfl⟩ := hb
    have hmn : m = n := by
      by_contra hne_mn
      linarith [dist_orderedStepFn_eq_one_of_ne hne_mn]
    subst hmn
    exact lt_irrefl _ (Metric.mem_ball.mp hy)
  · refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    rw [mem_compl_iff]
    intro hy_mem
    exact hnear ⟨y, hy_mem, Metric.mem_ball.mp hy⟩

/-- Counterexample showing sharpness of $\lambda < 1/2$ in the ordered Kannan corollary: there
exists a nonempty complete partially ordered metric space $X$ (a closed ordered chain of step
functions in $\mathbb{N} \to_b \mathbb{R}$) and a monotone self-map $f : X \to X$ with $g =
\mathrm{id}$ satisfying all ordered-regularity, range, upper-bound, and weak-compatibility
hypotheses together with the $(A, B, C)$ parameter condition and the Kannan inequality at
$\lambda = 1/2 \in (0, 1)$, yet $f$ has no coincidence or fixed point. -/
theorem ordered_kannan_half_counterexample :
    ∃ (X : Type) (_ : PartialOrder X) (_ : MetricSpace X) (_ : CompleteSpace X)
      (_ : Nonempty X) (f g : X → X),
      range f ⊆ range g ∧
      IsGNondecreasing f g ∧
      (∃ x₀ : X, g x₀ ≤ f x₀) ∧
      IsGRegularSpace g ∧
      IsClosed (range g) ∧
      (∀ x y : X, ∃ z : X, g x ≤ g z ∧ g y ≤ g z) ∧
      WeaklyCompatible f g ∧
      (∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A + 2 * B + 2 * C ∈ Ioo (0 : ℝ) 1) ∧
      ((1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x y : X, g x ≤ g y →
        dist (f x) (f y) ≤ (1 / 2 : ℝ) * (dist (g x) (f x) + dist (g y) (f y))) ∧
      (¬ ∃ z : X, z ∈ coincidenceSet g f) ∧
      (¬ ∃ z : X, f z = z ∧ g z = z) := by
  classical
  let X : Type := kannanOrderedSet
  have hcomplete : CompleteSpace X := isClosed_kannanOrderedSet.completeSpace_coe
  have hne : Nonempty X := ⟨⟨orderedStepFn 0, 0, rfl⟩⟩
  let step : ℕ → X := fun n ↦ ⟨orderedStepFn n, n, rfl⟩
  let idx : X → ℕ := fun x ↦ Classical.choose x.2
  have hstep_idx : ∀ x : X, step (idx x) = x := fun x ↦ Subtype.ext (Classical.choose_spec x.2)
  have hidx_step : ∀ n : ℕ, idx (step n) = n := fun n ↦
    orderedStepFn_injective (Classical.choose_spec (step n).2)
  let f : X → X := fun x ↦ step (idx x + 1)
  let g : X → X := id
  have hf_step : ∀ n : ℕ, f (step n) = step (n + 1) := fun n ↦ by
    change step (idx (step n) + 1) = step (n + 1)
    rw [hidx_step n]
  have hstep_le : ∀ m n : ℕ, step m ≤ step n ↔ m ≤ n := fun m n ↦ orderedStepFn_le_iff
  have hdist_step_le : ∀ m n : ℕ, dist (step m) (step n) ≤ 1 := fun m n ↦ by
    change dist (orderedStepFn m) (orderedStepFn n) ≤ 1
    exact dist_orderedStepFn_le_one m n
  have hdist_step_ne : ∀ {m n : ℕ}, m ≠ n → dist (step m) (step n) = 1 := fun {m n} hmn ↦ by
    change dist (orderedStepFn m) (orderedStepFn n) = 1
    exact dist_orderedStepFn_eq_one_of_ne hmn
  refine ⟨X, inferInstance, inferInstance, hcomplete, hne, f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨1 / 2, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num⟩, by norm_num, ?_, ?_, ?_⟩
  · simp [g]
  · intro x y hxy
    rw [← hstep_idx x, ← hstep_idx y] at hxy ⊢
    change step (idx x) ≤ step (idx y) at hxy
    have hidx_le : idx x ≤ idx y := (hstep_le (idx x) (idx y)).mp hxy
    rw [hf_step, hf_step, hstep_le]
    omega
  · refine ⟨step 0, ?_⟩
    change step 0 ≤ f (step 0)
    rw [hf_step, hstep_le]
    omega
  · intro u z _ htend
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (1 / 2 : ℝ) (by norm_num)
    refine ⟨fun k ↦ k + K, fun _ _ h ↦ Nat.add_lt_add_right h K, fun k ↦ ?_⟩
    have hdk : dist (u (k + K)) z < 1 / 2 := hK (k + K) (by omega)
    have huk_eq : u (k + K) = z := by
      rw [← hstep_idx (u (k + K)), ← hstep_idx z] at hdk ⊢
      by_contra hne_step
      have hne_idx : idx (u (k + K)) ≠ idx z := fun h ↦ hne_step (congr_arg step h)
      linarith [hdist_step_ne hne_idx]
    change u (k + K) ≤ z
    rw [huk_eq]
  · simp [g, isClosed_univ]
  · intro x y
    refine ⟨step (max (idx x) (idx y)), ?_, ?_⟩
    · calc g x = step (idx x) := (hstep_idx x).symm
        _ ≤ step (max (idx x) (idx y)) := (hstep_le _ _).mpr (le_max_left _ _)
    · calc g y = step (idx y) := (hstep_idx y).symm
        _ ≤ step (max (idx x) (idx y)) := (hstep_le _ _).mpr (le_max_right _ _)
  · exact weaklyCompatible_id_right f
  · intro x y _
    rw [← hstep_idx x, ← hstep_idx y]
    change dist (f (step (idx x))) (f (step (idx y))) ≤
      (1 / 2 : ℝ) * (dist (step (idx x)) (f (step (idx x))) +
        dist (step (idx y)) (f (step (idx y))))
    rw [hf_step, hf_step, hdist_step_ne (by omega : idx x ≠ idx x + 1),
      hdist_step_ne (by omega : idx y ≠ idx y + 1)]
    linarith [hdist_step_le (idx x + 1) (idx y + 1)]
  · rintro ⟨z, hz⟩
    rw [mem_coincidenceSet_iff, ← hstep_idx z] at hz
    change step (idx z) = f (step (idx z)) at hz
    rw [hf_step] at hz
    have heq : idx z = idx z + 1 := orderedStepFn_injective (congr_arg Subtype.val hz)
    omega
  · rintro ⟨z, hfz, _⟩
    rw [← hstep_idx z] at hfz
    rw [hf_step] at hfz
    have heq : idx z + 1 = idx z := orderedStepFn_injective (congr_arg Subtype.val hfz)
    omega

/-- Counterexample showing sharpness of $\lambda < 1/2$ in the ordered Chatterjea corollary: on
$\mathbb{R}$ with $f(x) = x + 1$ and $g = \mathrm{id}$, all ordered-regularity, range,
upper-bound, weak-compatibility, and $(A, B, C)$ parameter hypotheses hold together with
Chatterjea's inequality at $\lambda = 1/2 \in (0, 1)$, yet $f$ has no coincidence or fixed point. -/
theorem ordered_chatterjea_half_counterexample :
    ∃ (f g : ℝ → ℝ),
      range f ⊆ range g ∧
      IsGNondecreasing f g ∧
      (∃ x₀ : ℝ, g x₀ ≤ f x₀) ∧
      IsGRegularSpace g ∧
      IsClosed (range g) ∧
      (∀ x y : ℝ, ∃ z : ℝ, g x ≤ g z ∧ g y ≤ g z) ∧
      WeaklyCompatible f g ∧
      (∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A + 2 * B + 2 * C ∈ Ioo (0 : ℝ) 1) ∧
      ((1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x y : ℝ, g x ≤ g y →
        dist (f x) (f y) ≤ (1 / 2 : ℝ) * (dist (g x) (f y) + dist (g y) (f x))) ∧
      (¬ ∃ z : ℝ, z ∈ coincidenceSet g f) ∧
      (¬ ∃ z : ℝ, f z = z ∧ g z = z) := by
  let f : ℝ → ℝ := fun x ↦ x + 1
  let g : ℝ → ℝ := id
  refine ⟨f, g, by simp [g], fun x y hxy ↦ by simp only [f, g, id_eq] at hxy ⊢; linarith,
    ⟨0, by norm_num [f, g]⟩, ?_, by simp [g, isClosed_univ],
    fun x y ↦ ⟨max x y, le_max_left x y, le_max_right x y⟩, weaklyCompatible_id_right f,
    ⟨1 / 2, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num⟩, by norm_num, ?_, ?_, ?_⟩
  · intro u z hnondec htend
    have hmono : Monotone u := isNondecreasingSeq_iff_monotone.mp hnondec
    refine ⟨id, strictMono_id, fun k ↦ ?_⟩
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨k, fun m hm ↦ hmono hm⟩)
  · intro x y _
    simp only [f, g, id_eq, Real.dist_eq]
    have hsub : (x + 1) - (y + 1) = x - y := by ring
    rw [hsub]
    have htri : |((x - (y + 1)) - (y - (x + 1)))| ≤ |x - (y + 1)| + |y - (x + 1)| :=
      abs_sub_le (x - (y + 1)) 0 (y - (x + 1)) |>.trans (by rw [sub_zero, zero_sub, abs_neg])
    have heq : |(x - (y + 1)) - (y - (x + 1))| = 2 * |x - y| := by
      rw [show (x - (y + 1)) - (y - (x + 1)) = 2 * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rintro ⟨z, hz⟩
    rw [mem_coincidenceSet_iff] at hz
    simp only [f, g, id_eq] at hz
    linarith
  · rintro ⟨z, hfz, _⟩
    simp only [f] at hfz
    linarith

end OrderedCounterexamples

section OrderedConsequencesRepaired

open Set Filter Function

/-- Coincidence point theorem for ordered $\psi$-contractions (with $f(X) \subseteq g(X)$
restored): if $f(X) \subseteq g(X)$, $g(X)$ is closed, $f$ is $g$-nondecreasing, $(X, \le, d)$ is
$g$-regular, $\psi$ is a $(c)$-comparison function, $d(f(x), f(y)) \le \psi(d(g(x), g(y)))$
whenever $g(x) \le g(y)$, and there exists $x_0 \in X$ with $g(x_0) \le f(x_0)$, then $f$ and $g$
have a coincidence point. -/
theorem exists_coincidencePt_of_ordered_psi_dist
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ ψ (dist (g x) (g y)))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f :=
  exists_coincidencePt_of_ordered_pairM hrange hmono hψ
    (fun x y hxy ↦ (hcontr x y hxy).trans
      (hψ.monotoneOn dist_nonneg (pairM_nonneg f g x y) (dist_le_pairM f g x y)))
    hx₀ hreg hclosed

/-- Unique common fixed-point theorem for ordered $\psi$-contractions (with
$f(X) \subseteq g(X)$ restored). -/
theorem existsUnique_commonFixedPt_of_ordered_psi_dist
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {ψ : ℝ → ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ ψ (dist (g x) (g y)))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g))
    (hupper : ∀ x ∈ coincidenceSet g f, ∀ y ∈ coincidenceSet g f,
      ∃ z : X, g x ≤ g z ∧ g y ≤ g z)
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z :=
  existsUnique_commonFixedPt_of_ordered_pairM hrange hmono hψ
    (fun x y hxy ↦ (hcontr x y hxy).trans
      (hψ.monotoneOn dist_nonneg (pairM_nonneg f g x y) (dist_le_pairM f g x y)))
    hx₀ hreg hclosed hupper hcomm

/-- Coincidence point theorem for ordered Ćirić-type contractions (with $f(X) \subseteq g(X)$
restored and $\lambda \in [0, 1)$, generalizing $\lambda \in (0, 1)$). -/
theorem exists_coincidencePt_of_ordered_mul_pairM
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ lam * pairM f g x y)
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f :=
  exists_coincidencePt_of_ordered_pairM hrange hmono (isCComparisonFunction_const_mul hlam0 hlam1)
    hcontr hx₀ hreg hclosed

/-- Unique common fixed-point theorem for ordered Ćirić-type contractions (with
$f(X) \subseteq g(X)$ restored and $\lambda \in [0, 1)$, generalizing $\lambda \in (0, 1)$). -/
theorem existsUnique_commonFixedPt_of_ordered_mul_pairM
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ lam * pairM f g x y)
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g))
    (hupper : ∀ x ∈ coincidenceSet g f, ∀ y ∈ coincidenceSet g f,
      ∃ z : X, g x ≤ g z ∧ g y ≤ g z)
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z :=
  existsUnique_commonFixedPt_of_ordered_pairM hrange hmono
    (isCComparisonFunction_const_mul hlam0 hlam1) hcontr hx₀ hreg hclosed hupper hcomm

/-- Coincidence point theorem for ordered Hardy–Rogers contractions (with $f(X) \subseteq g(X)$
restored and $A, B, C \ge 0$, $A + 2B + 2C < 1$, generalizing $A + 2B + 2C \in (0, 1)$). -/
theorem exists_coincidencePt_of_ordered_hardyRogers
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {A B C : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hsum : A + 2 * B + 2 * C < 1)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤
      A * dist (g x) (g y) + B * (dist (g x) (f x) + dist (g y) (f y)) +
        C * (dist (g x) (f y) + dist (g y) (f x)))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f :=
  exists_coincidencePt_of_ordered_mul_pairM hrange hmono (by linarith) hsum
    (fun x y hxy ↦ (hcontr x y hxy).trans (hardyRogers_le_mul_pairM f g hA hB hC x y))
    hx₀ hreg hclosed

/-- Unique common fixed-point theorem for ordered Hardy–Rogers contractions (with
$f(X) \subseteq g(X)$ restored and $A, B, C \ge 0$, $A + 2B + 2C < 1$). -/
theorem existsUnique_commonFixedPt_of_ordered_hardyRogers
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {A B C : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hsum : A + 2 * B + 2 * C < 1)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤
      A * dist (g x) (g y) + B * (dist (g x) (f x) + dist (g y) (f y)) +
        C * (dist (g x) (f y) + dist (g y) (f x)))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g))
    (hupper : ∀ x ∈ coincidenceSet g f, ∀ y ∈ coincidenceSet g f,
      ∃ z : X, g x ≤ g z ∧ g y ≤ g z)
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z :=
  existsUnique_commonFixedPt_of_ordered_mul_pairM hrange hmono (by linarith) hsum
    (fun x y hxy ↦ (hcontr x y hxy).trans (hardyRogers_le_mul_pairM f g hA hB hC x y))
    hx₀ hreg hclosed hupper hcomm

/-- Coincidence point theorem for ordered Banach contractions (with $f(X) \subseteq g(X)$ restored
and $\lambda \in [0, 1)$, generalizing $\lambda \in (0, 1)$). -/
theorem exists_coincidencePt_of_ordered_banach
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ lam * dist (g x) (g y))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f :=
  exists_coincidencePt_of_ordered_hardyRogers hrange hmono hlam0 le_rfl le_rfl (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, add_zero] using hcontr x y hxy)
    hx₀ hreg hclosed

/-- Unique common fixed-point theorem for ordered Banach contractions (with $f(X) \subseteq g(X)$
restored and $\lambda \in [0, 1)$). -/
theorem existsUnique_commonFixedPt_of_ordered_banach
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ lam * dist (g x) (g y))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g))
    (hupper : ∀ x ∈ coincidenceSet g f, ∀ y ∈ coincidenceSet g f,
      ∃ z : X, g x ≤ g z ∧ g y ≤ g z)
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z :=
  existsUnique_commonFixedPt_of_ordered_hardyRogers hrange hmono hlam0 le_rfl le_rfl (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, add_zero] using hcontr x y hxy)
    hx₀ hreg hclosed hupper hcomm

/-- Coincidence point theorem for ordered Kannan contractions (repaired with $f(X) \subseteq g(X)$
and $\lambda \in [0, 1/2)$). -/
theorem exists_coincidencePt_of_ordered_kannan
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ lam * (dist (g x) (f x) + dist (g y) (f y)))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f :=
  exists_coincidencePt_of_ordered_hardyRogers hrange hmono le_rfl hlam0 le_rfl (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, zero_add, add_zero] using hcontr x y hxy)
    hx₀ hreg hclosed

/-- Unique common fixed-point theorem for ordered Kannan contractions (repaired with
$f(X) \subseteq g(X)$ and $\lambda \in [0, 1/2)$). -/
theorem existsUnique_commonFixedPt_of_ordered_kannan
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ lam * (dist (g x) (f x) + dist (g y) (f y)))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g))
    (hupper : ∀ x ∈ coincidenceSet g f, ∀ y ∈ coincidenceSet g f,
      ∃ z : X, g x ≤ g z ∧ g y ≤ g z)
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z :=
  existsUnique_commonFixedPt_of_ordered_hardyRogers hrange hmono le_rfl hlam0 le_rfl (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, zero_add, add_zero] using hcontr x y hxy)
    hx₀ hreg hclosed hupper hcomm

/-- Coincidence point theorem for ordered Chatterjea contractions (repaired with
$f(X) \subseteq g(X)$ and $\lambda \in [0, 1/2)$). -/
theorem exists_coincidencePt_of_ordered_chatterjea
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ lam * (dist (g x) (f y) + dist (g y) (f x)))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g)) :
    ∃ z : X, z ∈ coincidenceSet g f :=
  exists_coincidencePt_of_ordered_hardyRogers hrange hmono le_rfl le_rfl hlam0 (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, zero_add] using hcontr x y hxy)
    hx₀ hreg hclosed

/-- Unique common fixed-point theorem for ordered Chatterjea contractions (repaired with
$f(X) \subseteq g(X)$ and $\lambda \in [0, 1/2)$). -/
theorem existsUnique_commonFixedPt_of_ordered_chatterjea
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f g : X → X}
    (hrange : range f ⊆ range g)
    (hmono : IsGNondecreasing f g)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, g x ≤ g y → dist (f x) (f y) ≤ lam * (dist (g x) (f y) + dist (g y) (f x)))
    (hx₀ : ∃ x₀ : X, g x₀ ≤ f x₀)
    (hreg : IsGRegularSpace g)
    (hclosed : IsClosed (range g))
    (hupper : ∀ x ∈ coincidenceSet g f, ∀ y ∈ coincidenceSet g f,
      ∃ z : X, g x ≤ g z ∧ g y ≤ g z)
    (hcomm : WeaklyCompatible f g) :
    ∃! z : X, f z = z ∧ g z = z :=
  existsUnique_commonFixedPt_of_ordered_hardyRogers hrange hmono le_rfl le_rfl hlam0 (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, zero_add] using hcontr x y hxy)
    hx₀ hreg hclosed hupper hcomm

end OrderedConsequencesRepaired

section OrderedSingleMapRemarks

open Set Filter Function

/-- Ordered $\psi$-contraction fixed-point existence ($g = \mathrm{id}$ specialization). -/
theorem exists_fixedPt_of_ordered_psi_dist
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {ψ : ℝ → ℝ} {f : X → X}
    (hmono : Monotone f)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ ψ (dist x y))
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X) :
    ∃ z : X, IsFixedPt f z := by
  obtain ⟨z, hz⟩ := exists_coincidencePt_of_ordered_psi_dist (g := id)
    (range_id.symm ▸ subset_univ _) (isGNondecreasing_id_iff.mpr hmono) hψ hcontr hx₀
    (isGRegularSpace_id_iff.mpr hreg) (range_id.symm ▸ isClosed_univ)
  exact ⟨z, (mem_coincidenceSet_iff.mp hz).symm⟩

/-- Ordered $\psi$-contraction unique fixed-point theorem ($g = \mathrm{id}$ specialization). -/
theorem existsUnique_fixedPt_of_ordered_psi_dist
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {ψ : ℝ → ℝ} {f : X → X}
    (hmono : Monotone f)
    (hψ : IsCComparisonFunction ψ)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ ψ (dist x y))
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X)
    (hupper : ∀ x ∈ fixedPoints f, ∀ y ∈ fixedPoints f, ∃ z : X, x ≤ z ∧ y ≤ z) :
    ∃! z : X, IsFixedPt f z := by
  obtain ⟨z, ⟨hfz, _⟩, huniq⟩ := existsUnique_commonFixedPt_of_ordered_psi_dist (g := id)
    (range_id.symm ▸ subset_univ _) (isGNondecreasing_id_iff.mpr hmono) hψ hcontr hx₀
    (isGRegularSpace_id_iff.mpr hreg) (range_id.symm ▸ isClosed_univ)
    (by simpa only [coincidenceSet_id_left, id_eq] using hupper)
    (weaklyCompatible_id_right f)
  exact ⟨z, hfz, fun y hy ↦ huniq y ⟨hy, rfl⟩⟩

/-- Ordered Ćirić-type fixed-point existence ($g = \mathrm{id}$ specialization). -/
theorem exists_fixedPt_of_ordered_mul_karapinarSametM
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ lam * karapinarSametM f x y)
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X) :
    ∃ z : X, IsFixedPt f z := by
  obtain ⟨z, hz⟩ := exists_coincidencePt_of_ordered_mul_pairM (g := id)
    (range_id.symm ▸ subset_univ _) (isGNondecreasing_id_iff.mpr hmono) hlam0 hlam1
    (fun x y hxy ↦ by rw [pairM_id_eq_karapinarSametM]; exact hcontr x y hxy) hx₀
    (isGRegularSpace_id_iff.mpr hreg) (range_id.symm ▸ isClosed_univ)
  exact ⟨z, (mem_coincidenceSet_iff.mp hz).symm⟩

/-- Ordered Ćirić-type unique fixed-point theorem ($g = \mathrm{id}$ specialization). -/
theorem existsUnique_fixedPt_of_ordered_mul_karapinarSametM
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ lam * karapinarSametM f x y)
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X)
    (hupper : ∀ x ∈ fixedPoints f, ∀ y ∈ fixedPoints f, ∃ z : X, x ≤ z ∧ y ≤ z) :
    ∃! z : X, IsFixedPt f z := by
  obtain ⟨z, ⟨hfz, _⟩, huniq⟩ := existsUnique_commonFixedPt_of_ordered_mul_pairM (g := id)
    (range_id.symm ▸ subset_univ _) (isGNondecreasing_id_iff.mpr hmono) hlam0 hlam1
    (fun x y hxy ↦ by rw [pairM_id_eq_karapinarSametM]; exact hcontr x y hxy) hx₀
    (isGRegularSpace_id_iff.mpr hreg) (range_id.symm ▸ isClosed_univ)
    (by simpa only [coincidenceSet_id_left, id_eq] using hupper)
    (weaklyCompatible_id_right f)
  exact ⟨z, hfz, fun y hy ↦ huniq y ⟨hy, rfl⟩⟩

/-- Ordered Hardy–Rogers fixed-point existence ($g = \mathrm{id}$ specialization). -/
theorem exists_fixedPt_of_ordered_hardyRogers
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {A B C : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hsum : A + 2 * B + 2 * C < 1)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤
      A * dist x y + B * (dist x (f x) + dist y (f y)) + C * (dist x (f y) + dist y (f x)))
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X) :
    ∃ z : X, IsFixedPt f z := by
  obtain ⟨z, hz⟩ := exists_coincidencePt_of_ordered_hardyRogers (g := id)
    (range_id.symm ▸ subset_univ _) (isGNondecreasing_id_iff.mpr hmono) hA hB hC hsum hcontr hx₀
    (isGRegularSpace_id_iff.mpr hreg) (range_id.symm ▸ isClosed_univ)
  exact ⟨z, (mem_coincidenceSet_iff.mp hz).symm⟩

/-- Ordered Hardy–Rogers unique fixed-point theorem ($g = \mathrm{id}$ specialization). -/
theorem existsUnique_fixedPt_of_ordered_hardyRogers
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {A B C : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hsum : A + 2 * B + 2 * C < 1)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤
      A * dist x y + B * (dist x (f x) + dist y (f y)) + C * (dist x (f y) + dist y (f x)))
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X)
    (hupper : ∀ x ∈ fixedPoints f, ∀ y ∈ fixedPoints f, ∃ z : X, x ≤ z ∧ y ≤ z) :
    ∃! z : X, IsFixedPt f z := by
  obtain ⟨z, ⟨hfz, _⟩, huniq⟩ := existsUnique_commonFixedPt_of_ordered_hardyRogers (g := id)
    (range_id.symm ▸ subset_univ _) (isGNondecreasing_id_iff.mpr hmono) hA hB hC hsum hcontr hx₀
    (isGRegularSpace_id_iff.mpr hreg) (range_id.symm ▸ isClosed_univ)
    (by simpa only [coincidenceSet_id_left, id_eq] using hupper)
    (weaklyCompatible_id_right f)
  exact ⟨z, hfz, fun y hy ↦ huniq y ⟨hy, rfl⟩⟩

/-- Ordered Banach fixed-point existence ($g = \mathrm{id}$ specialization). -/
theorem exists_fixedPt_of_ordered_banach
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ lam * dist x y)
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X) :
    ∃ z : X, IsFixedPt f z :=
  exists_fixedPt_of_ordered_hardyRogers hmono hlam0 le_rfl le_rfl (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, add_zero] using hcontr x y hxy) hx₀ hreg

/-- Ordered Banach unique fixed-point theorem ($g = \mathrm{id}$ specialization). -/
theorem existsUnique_fixedPt_of_ordered_banach
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ lam * dist x y)
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X)
    (hupper : ∀ x ∈ fixedPoints f, ∀ y ∈ fixedPoints f, ∃ z : X, x ≤ z ∧ y ≤ z) :
    ∃! z : X, IsFixedPt f z :=
  existsUnique_fixedPt_of_ordered_hardyRogers hmono hlam0 le_rfl le_rfl (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, add_zero] using hcontr x y hxy) hx₀ hreg hupper

/-- Ordered Kannan fixed-point existence ($g = \mathrm{id}$ specialization). -/
theorem exists_fixedPt_of_ordered_kannan
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ lam * (dist x (f x) + dist y (f y)))
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X) :
    ∃ z : X, IsFixedPt f z :=
  exists_fixedPt_of_ordered_hardyRogers hmono le_rfl hlam0 le_rfl (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, zero_add, add_zero] using hcontr x y hxy) hx₀ hreg

/-- Ordered Kannan unique fixed-point theorem ($g = \mathrm{id}$ specialization). -/
theorem existsUnique_fixedPt_of_ordered_kannan
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ lam * (dist x (f x) + dist y (f y)))
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X)
    (hupper : ∀ x ∈ fixedPoints f, ∀ y ∈ fixedPoints f, ∃ z : X, x ≤ z ∧ y ≤ z) :
    ∃! z : X, IsFixedPt f z :=
  existsUnique_fixedPt_of_ordered_hardyRogers hmono le_rfl hlam0 le_rfl (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, zero_add, add_zero] using hcontr x y hxy) hx₀ hreg
    hupper

/-- Ordered Chatterjea fixed-point existence ($g = \mathrm{id}$ specialization). -/
theorem exists_fixedPt_of_ordered_chatterjea
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ lam * (dist x (f y) + dist y (f x)))
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X) :
    ∃ z : X, IsFixedPt f z :=
  exists_fixedPt_of_ordered_hardyRogers hmono le_rfl le_rfl hlam0 (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, zero_add] using hcontr x y hxy) hx₀ hreg

/-- Ordered Chatterjea unique fixed-point theorem ($g = \mathrm{id}$ specialization). -/
theorem existsUnique_fixedPt_of_ordered_chatterjea
    {X : Type*} [PartialOrder X] [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} {f : X → X}
    (hmono : Monotone f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2)
    (hcontr : ∀ x y : X, x ≤ y → dist (f x) (f y) ≤ lam * (dist x (f y) + dist y (f x)))
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : IsOrderRegularSpace X)
    (hupper : ∀ x ∈ fixedPoints f, ∀ y ∈ fixedPoints f, ∃ z : X, x ≤ z ∧ y ≤ z) :
    ∃! z : X, IsFixedPt f z :=
  existsUnique_fixedPt_of_ordered_hardyRogers hmono le_rfl le_rfl hlam0 (by linarith)
    (fun x y hxy ↦ by simpa only [zero_mul, zero_add] using hcontr x y hxy) hx₀ hreg hupper

/-- Non-vacuity witness for the ordered coincidence and unique common fixed-point theorems on
$\mathbb{R}$ with $f(x) = x$ and $g(x) = 2x$ ($g \ne \mathrm{id}$). -/
theorem existsUnique_commonFixedPt_ordered_witness :
    ∃! z : ℝ, (fun x : ℝ ↦ x) z = z ∧ (fun x : ℝ ↦ 2 * x) z = z := by
  let f : ℝ → ℝ := fun x ↦ x
  let g : ℝ → ℝ := fun x ↦ 2 * x
  refine existsUnique_commonFixedPt_of_ordered_banach (lam := 1 / 2) (f := f) (g := g) ?_ ?_
    (by norm_num) (by norm_num) ?_ ⟨0, by norm_num [f, g]⟩ ?_ ?_ ?_ ?_
  · intro y _
    exact ⟨y / 2, by simp [g]; ring⟩
  · intro x y hxy
    simp only [f, g] at hxy ⊢
    linarith
  · intro x y _
    simp only [f, g, Real.dist_eq]
    rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · intro u z hnondec htend
    have hmono : Monotone (fun n ↦ g (u n)) := isNondecreasingSeq_iff_monotone.mp hnondec
    exact ⟨id, strictMono_id, fun k ↦
      ge_of_tendsto htend (eventually_atTop.mpr ⟨k, fun m hm ↦ hmono hm⟩)⟩
  · have hrg : range g = univ := by
      ext y
      exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨y / 2, by simp [g]; ring⟩⟩
    rw [hrg]
    exact isClosed_univ
  · intro x _ y _
    exact ⟨max x y, by simp [g], by simp [g]⟩
  · intro x hx
    simp only [f, g] at hx ⊢

end OrderedSingleMapRemarks

end Papers.arxiv_1306_3498
