# Singular 2-Webs and Polar Curves (`arXiv:1304.5772v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fernando Etayo's preprint *Singular 2-webs and Polar Curves*
(`arXiv:1304.5772v1`, submitted `2013-04-21`).

## Formalization Notes

All references below are to `main.tex` (`arXiv:1304.5772v1`).

---

### 1. Section 3, Bullet 3: Exact Differential Equations and Integral Curves (`main.tex` lines 209–210)

#### Source Statement
Section 3 states that when a `1`-form $\omega = \omega_1(x,y)\,dx + \omega_2(x,y)\,dy$ defines an
exact differential equation ($\partial\omega_1/\partial y = \partial\omega_2/\partial x$), a curve
$f(x,y) = 0$ is an integral curve **iff** $\partial f/\partial x = \omega_1(x,y)$ and
$\partial f/\partial y = \omega_2(x,y)$.

#### Note
The `(⇐)` direction holds
(`Papers.arxiv_1304_5772.SingularTwoWeb.section3_exact_integral_curve_of_potential`), whereas
the `(⇒)` direction fails for arbitrary defining functions of an integral curve: rescaling a
potential `f` by any nonzero constant (or multiplying by a nonvanishing factor along `{f = 0}`)
preserves the zero set and all integral curves while altering $\nabla f$.

#### Machine-Checked Counterexample
In [`SingularPointsTheorem7.lean`](Papers/arxiv_1304_5772/SingularPointsTheorem7.lean),
`Papers.arxiv_1304_5772.SingularTwoWeb.section3_exact_iff_counterexample` takes the polynomial,
nowhere-zero, globally exact `1`-form $\omega = dy$ (`ω₁ = 0`, `ω₂ = 1`) and the polynomial
$f(x,y) = 2y$:
- `IsExactDiffEqOn ω₁ ω₂ ⊤` holds on all of $\mathbb{R}^2$;
- Every regular level line `γ c t = (t, c / 2)` (and in particular `{f = 0} = {y = 0}`) is a
  regular integral curve of $\omega$, with $\nabla f(p) = (0, 2) \neq (0, 0)$ everywhere;
- Yet $\partial f/\partial y (p) = 2 \neq 1 = \omega_2(p)$ at every $p \in \mathbb{R}^2$.

#### Amended Statements
`Papers.arxiv_1304_5772.SingularTwoWeb.section3_exact_integral_curve_repaired` proves the two sharp
formulations:
1. Along any regular integral curve `{f = 0}` ($\nabla f(p) \neq 0$, `γ'(t₀) ≠ 0`,
   `ω(γ'(t₀)) = 0`), $\nabla f(p)$ is a nonzero scalar multiple $c\,(\omega_1(p), \omega_2(p))$.
2. Locally near any point $p_0$, Poincaré's lemma (`exists_local_primitive_of_isExactDiffEqOn`)
   supplies a potential $G$ with $\partial G/\partial x = \omega_1$ and
   $\partial G/\partial y = \omega_2$ whose level sets `{G = const}` are precisely the local
   integral curves of $\omega$.

---

### 2. Section 3, Theorem 7, Part 1: High-Order Contact vs. Polar Singularities (`main.tex` lines 238–298)

#### Source Statement
Theorem 7 states that if $\mathcal{F}_\omega$ and $\mathcal{F}_\eta$ are algebraic foliations
given by exact differential equations $\omega$ and $\eta$ with polar curve $C$, and if the integral
curves $\gamma_\omega$ and $\gamma_\eta$ through $p$ have contact order $\ge 2$, then:
1. $p \in C$ is a singular point of the polar curve ($\mathrm{mult}_C(p) \ge 2$); and
2. $\mathrm{ord}_{\gamma_\omega \gamma_\eta}(p) \ge \mathrm{mult}_C(p)$.

#### Note
- **Part 2 holds in smooth and algebraic generality whenever $\eta$ is exact** (without
  requiring $\omega$ to be exact or $\mathrm{ord}_{\gamma_\omega\gamma_\eta}(p) \ge 2$) and is
  formalized in `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part2_taylorOrder_le_contactOrder`
  and `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part2_mult_le_contactOrder`.
- **Part 1 fails** under the stated hypotheses even for globally exact, everywhere-nowhere-zero
  polynomial `1`-forms on $\mathbb{R}^2$. In the proof (`main.tex` lines 269–298), Equation (2)
  identifies the tangent-leaf equations directly with local potentials $G_\omega, G_\eta$
  ($\partial G_\omega/\partial x = \omega_1, \dots$), and Equation (3) asserts that contact order
  $\ge 2$ equates **all** first and second partial derivatives of $G_\omega$ and $G_\eta$ at $p$
  (also note the typographical exponent `\partial x^y` for `\partial y^2` in Equation (3), line
  292). Contact order $\ge 2$ of two individual level curves $\{G_\omega = c_\omega\}$ and
  $\{G_\eta = c_\eta\}$ constrains only the tangent curve up to reparametrization and scalar
  rescaling of normal derivatives; the transverse derivatives $\partial_x \partial_y G_\eta(p)$ and
  $\partial_x \partial_y G_\omega(p)$ need not agree, permitting $\mathrm{mult}_C(p) = 1$.

#### Machine-Checked Counterexample
In [`SingularPointsTheorem7.lean`](Papers/arxiv_1304_5772/SingularPointsTheorem7.lean),
`Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part1_counterexample` (paired with
`Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part1_counterexample_isSingularTwoWeb`) takes:
- $\omega = dy$ (`ex7P₁ = 0`, `ex7P₂ = 1`),
- $\eta = d\big((y - x^3)(1 + x + x^2)\big)$ (`ex7Q₁ = pderiv 0 ex7Pot`,
  `ex7Q₂ = 1 + x + x²`),
and verifies on all of $\mathbb{R}^2$:
- Both $\omega$ and $\eta$ are algebraic and exact (`IsExactDiffEqOn _ _ ⊤`);
- Both are everywhere nowhere zero (`ex7P₂ = 1 ≠ 0` and `ex7Q₂(x, y) = (x + 1/2)^2 + 3/4 > 0`),
  defining a genuine singular `2`-web with $(0, 0)$ in its polar locus;
- The regular curves $\gamma_\omega(t) = (t, 0)$ and $\gamma_\eta(t) = (t, t^3)$ through
  $p = (0, 0)$ are integral curves of $\omega$ and $\eta$ with contact order
  `curveContactOrder ex7CurveOmega ex7CurveEta 0 0 = 2` (so $\mathrm{ord} \ge 2$);
- Yet the polar polynomial `ex7Polar = -ex7Q₁` is nonzero and has
  `curveMultiplicity ex7Polar (0, 0) = 1`, so $(0, 0)$ is a regular point of $C$ (and Part 2's
  inequality `1 ≤ 2` still holds).

#### Amended Statements
In [`SingularPointsTheorem7.lean`](Papers/arxiv_1304_5772/SingularPointsTheorem7.lean):
- `Papers.arxiv_1304_5772.SingularTwoWeb.eq123_singular_of_two_jet_eq` formalizes the corrected
  Equations (1)–(3) directly: when local $C^2$ potentials $G_\omega$ and $G_\eta$ agree in all
  first and second partial derivatives at $p$ (with `\partial x^y` corrected to
  $\partial^2/\partial y^2$), $p \in C$ is singular
  ($f(p) = \partial f/\partial x(p) = \partial f/\partial y(p) = 0$).
- `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part1_jet_repair` and
  `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part1_algebraic_jet_repair` prove the general
  $m$-jet extension: if local $C^\infty$ potentials $G_\omega$ and $G_\eta$ agree in all Fréchet
  derivatives of orders $1, \dots, m$ at $p$, then $m \le \mathrm{taylorOrderAt}\,f\,p$ and
  $m \le \mathrm{mult}_C(p)$.

---

### Minor Editorial Notes

- Section 2 (`main.tex` line 111) writes *"the algebraic curves of the foliation"* for *"the
  integral curves of the foliation"* in the sentence introducing $\omega = y\,dx - dy$ and its
  exponential leaves $\{y = ke^x\}$.
- Section 3, Equation (3) (`main.tex` line 292) writes `\partial x^y` for `\partial y^2` (accounted
  for in `Papers.arxiv_1304_5772.SingularTwoWeb.eq123_singular_of_two_jet_eq`).

## Source & Attribution

- **Title:** Singular 2-webs and Polar Curves
- **Author:** Fernando Etayo (Departamento de Matemáticas, Estadística y Computación, Facultad de
  Ciencias, Universidad de Cantabria, Santander, Spain)
- **Source:** [arXiv:1304.5772v1](https://arxiv.org/abs/1304.5772v1) (submitted `2013-04-21`,
  `main.tex`)
- **Source License:** Creative Commons Public Domain Dedication and Certification
  ([http://creativecommons.org/licenses/publicdomain/](https://creativecommons.org/licenses/publicdomain/))
- **Adaptation & Provenance Notice:** This Lean 4 formalization (`Papers/arxiv_1304_5772.lean`,
  `Papers/arxiv_1304_5772/*.lean`), and `README.md` are an AI-generated adaptation
  formalized from the author's preprint, provided without warranties and without endorsement by the
  original author.

## Mathematical Scope

- **Coverage:** Every formalizable definition, theorem, example, remark, and conclusion in
  `main.tex` (Sections 1–4) is formalized on genuine manifold,
  differential-form, foliation, polynomial-multiplicity, and projective cross-ratio carriers.
- **Verified Discrepancies & Repairs:** Two statements in Section 3 of `main.tex` require
  hypotheses or adjustments as documented in `## Formalization Notes`:
  1. The `(⇒)` direction of the Section 3 bullet 3 exact-equation integral curve characterization
     fails up to rescaling of defining equations (`section3_exact_iff_counterexample`), repaired via
     gradient proportionality and local potentials (`section3_exact_integral_curve_repaired`).
  2. Part 1 of Theorem 7 (`ord_{γ_ω γ_η}(p) ≥ 2 ⇒ p` singular on `C`) fails for
     `ω = dy` and `η = d((y - x³)(1 + x + x²))` (`theorem7_part1_counterexample`,
     `theorem7_part1_counterexample_isSingularTwoWeb`), while Part 2 (`ord ≥ mult`) holds
     whenever `η` is smooth and exact without requiring `ω` to be exact or `ord ≥ 2`
     (`theorem7_part2_taylorOrder_le_contactOrder`, `theorem7_part2_mult_le_contactOrder`). Repaired
     statements for `2`-jet Equations (1)–(3) and arbitrary `m`-jets are proved in
     `eq123_singular_of_two_jet_eq` and `theorem7_part1_jet_repair`.

## Section-to-Module Map

| Paper section | Lean module | Main contents |
|:--- |:--- |:--- |
| Sec. 1–2 (tensors) | [`ParacomplexWeb.lean`](Papers/arxiv_1304_5772/ParacomplexWeb.lean) | `SmoothAlmostParacomplexStructure`, `±1` eigensplitting, `webParacomplexMatrix`, `paracomplexOfPlanarCoeffs` |
| Sec. 1–3 (`1`-forms, Frobenius) | [`OneFormsAndFoliations.lean`](Papers/arxiv_1304_5772/OneFormsAndFoliations.lean) | `isInvolutiveDistribution_of_rank_one`, `planarOneForm`, `foliationOfPlanarOneForm`, `IsExactDiffEqOn`, local primitives |
| Sec. 2–3 (curves & contact) | [`AlgebraicCurvesAndContact.lean`](Papers/arxiv_1304_5772/AlgebraicCurvesAndContact.lean) | `IsAlgebraicOn`, `IsRationalOn`, `curveMultiplicity`, `taylorOrderAt`, `HasContactOfOrderGe`, `curveContactOrder` |
| Sec. 1–2 (Example 1, Thm. 2) | [`PolarCurveAndTheorem2.lean`](Papers/arxiv_1304_5772/PolarCurveAndTheorem2.lean) | `polarLocus`, `IsTwoWeb`, `IsSingularTwoWeb`, `exists_local_diffeo_twoWeb_to_axes`, Example 1, `expLeaf_not_algebraic`, Theorem 2 (1)–(3), Remarks 3–4 |
| Sec. 3 (Bullet 3, Thm. 7) | [`SingularPointsTheorem7.lean`](Papers/arxiv_1304_5772/SingularPointsTheorem7.lean) | Bullet 3 `(⇐)` + counterexample + repair, Theorem 7 Part 2 (`ord ≥ mult`), Theorem 7 Part 1 counterexample + Equations (1)–(3) and `m`-jet repairs |
| Sec. 3–4 (Ex. 5, 6, 8, Concl.) | [`Examples568AndConclusions.lean`](Papers/arxiv_1304_5772/Examples568AndConclusions.lean) | Examples 5, 6, and 8 (`OnePoint.crossRatio`, circles `C_a`, `{xy = 0}`, integrating factor `1 / x²`), planar local equivalence, local integrating-factor existence |
