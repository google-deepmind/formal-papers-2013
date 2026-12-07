# A Note on Inextensible Flows of Curves in $E_1^n$ (`arXiv:1302.6082v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Önder Gökmen Yıldız and Murat Tosun, *A Note on Inextensible
Flows of Curves in $E_1^n$* (`arXiv:1302.6082v1`), studying moving Frenet frames, arclength
preservation, and curvature evolution equations of smooth non-null curve flows in $n$-dimensional
Minkowski space $E_1^n$.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Önder Gökmen
Yıldız and Murat Tosun, *A Note on Inextensible Flows of Curves in $E_1^n$*, `arXiv:1302.6082v1`
(`main.tex`). Note that Theorem 3.4 (Equation
`(3.4)`), the main necessary and sufficient condition
$\frac{\partial f_1}{\partial s} = \varepsilon_0 \varepsilon_1 f_2 k_1$ for inextensible curve flows
in $E_1^n$, as well as the tangent evolution formula for $\frac{\partial V_1}{\partial t}$ in
Lemma 3.5, hold without modification across both spacelike and timelike causal characters.

*(Typographical note on Section 2, `main.tex` line 143)*: In the displayed Frenet equations in
Section 2, the final line prints
$V_n' = -\varepsilon_{n-2}\varepsilon_{n-1} k_{n-1} V_{n-1} + k_i V_{i+1}$ with an unbound
$+ k_i V_{i+1}$ term; as used by the authors on lines 273 and 397 (and derived from
pseudo-orthonormality in `Papers.arxiv_1302_6082.hasDerivAt_last_of_unitFrenet`), the terminal Frenet
equation is $V_n' = -\varepsilon_{n-2}\varepsilon_{n-1} k_{n-1} V_{n-1}$.

---

### 1. Overall Causal Sign in the Speed Evolution Formula (Lemma 3.3, Equation `(3.3)`)

- **Source location**: Section 3, Lemma 3.3, Equation `(3.3)` and proof (`main.tex`, lines 227–284,
  `arXiv:1302.6082v1`).
- **Printed statement**:
  $$\frac{\partial v}{\partial t} = \varepsilon_0 \frac{\partial f_1}{\partial u} - \varepsilon_1 f_2 v k_1.$$
- **Note**: Because $\frac{\partial \alpha}{\partial u} = v V_1$ and
  $\langle V_1, V_1 \rangle = \varepsilon_0 \in \{+1, -1\}$, the signed inner square of velocity is
  $\left\langle \frac{\partial \alpha}{\partial u}, \frac{\partial \alpha}{\partial u} \right\rangle = \varepsilon_0 v^2$
  rather than $v^2$ (`main.tex`, line 244). Differentiating with respect to $t$ yields
  $$2 \varepsilon_0 v \frac{\partial v}{\partial t} = 2 v \left(\varepsilon_0 \frac{\partial f_1}{\partial u} - \varepsilon_1 f_2 v k_1\right),$$
  and dividing by $2 \varepsilon_0 v$ (using $\varepsilon_0^2 = 1$ and $v > 0$) gives
  $$\frac{\partial v}{\partial t} = \frac{\partial f_1}{\partial u} - \varepsilon_0 \varepsilon_1 f_2 v k_1.$$
  The printed formula agrees with the true derivative for spacelike curves ($\varepsilon_0 = +1$),
  whereas for timelike curves ($\varepsilon_0 = -1$) the right-hand side has the opposite sign.
  Because $\frac{\partial v}{\partial t} = 0$ is invariant under multiplication by $\varepsilon_0$,
  Theorem 3.4 (Equation `(3.4)`) is unaffected.
- **Lean counterexample**: `Papers.arxiv_1302_6082.exists_counterexample_printed_lemma_3_3` in
  `Papers/arxiv_1302_6082/Models.lean` (expanding timelike hyperbola
  $\alpha(u, t) = ((1 + t)\sinh u, (1 + t)\cosh u)$ in $E_1^2$ on $[0, 1] \times [0, 1)$, with
  $\varepsilon_0 = -1$, $\varepsilon_1 = +1$, $v(u, t) = 1 + t > 0$, $k_1(u, t) = (1 + t)^{-1} > 0$,
  $f_1 = 0$, $f_2 = 1$, where $\frac{\partial v}{\partial t} = 1$ while the printed right-hand side
  evaluates to $-1$).
- **Amended theorems**: `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.sign_mul_deriv_flowSpeed_eq`, and spacelike specialization
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq_of_spacelike` in
  `Papers/arxiv_1302_6082/InextensibleFlow.lean`.

---

### 2. Normal Causal Weights in Moving-Frame Time Derivatives (Lemma 3.5)

- **Source location**: Section 3, Lemma 3.5 (`main.tex`, lines 335–366 and 420–440,
  `arXiv:1302.6082v1`).
- **Printed statement**: For $1 < j < n$ and for $j = n$, the normal components of
  $\frac{\partial V_j}{\partial t}$ are written as $\sum_{k=2, k \neq j}^n \Psi_{kj} V_k$ and
  $\sum_{k=2}^{n-1} \Psi_{kn} V_k$, where $\Psi_{kj} = \left\langle \frac{\partial V_j}{\partial t}, V_k \right\rangle$.
- **Note**: Expanding a vector $W \in E_1^n$ with respect to a pseudo-orthonormal frame
  $\{V_1, \dots, V_n\}$ satisfying $\langle V_k, V_k \rangle = \varepsilon_{k-1} \in \{+1, -1\}$
  requires multiplying each inner product $\langle W, V_k \rangle$ by $\varepsilon_{k-1}$:
  $$\frac{\partial V_j}{\partial t} = -\varepsilon_0\left(\varepsilon_{j-1} f_{j-1} k_{j-1} + \varepsilon_{j-1}\frac{\partial f_j}{\partial s} - \varepsilon_j f_{j+1} k_j\right) V_1 + \sum_{\substack{k=2 \\ k \neq j}}^n \varepsilon_{k-1} \Psi_{kj} V_k,$$
  $$\frac{\partial V_n}{\partial t} = -\varepsilon_0 \varepsilon_{n-1}\left(f_{n-1} k_{n-1} + \frac{\partial f_n}{\partial s}\right) V_1 + \sum_{k=2}^{n-1} \varepsilon_{k-1} \Psi_{kn} V_k.$$
  For timelike curves ($\varepsilon_0 = -1$) in $E_1^n$, every normal vector $V_k$ ($k \ge 2$) is
  spacelike ($\varepsilon_{k-1} = +1$), so the printed equations hold unchanged; for spacelike
  curves ($\varepsilon_0 = +1$), the unique timelike normal leg has $\varepsilon_{k-1} = -1$.
- **Lean counterexample**: `Papers.arxiv_1302_6082.exists_counterexample_printed_lemma_3_5` in
  `Papers/arxiv_1302_6082/Models.lean` (unit-speed spacelike circular helix in $E_1^3$ with
  $k_1 = \cosh 1 > 0$, $k_2 = \sinh 1 > 0$, and $\varepsilon = (1, 1, -1)$ evolving by a Lorentz
  boost in the $(x_1, x_2)$-plane).
- **Amended theorems**: `Papers.arxiv_1302_6082.deriv_t_frenet_interior`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_last`, and timelike specializations
  `Papers.arxiv_1302_6082.deriv_t_frenet_interior_of_timelike` and
  `Papers.arxiv_1302_6082.deriv_t_frenet_last_of_timelike` in
  `Papers/arxiv_1302_6082/CurvatureEvolution.lean`.

---

### 3. Trailing Sign in the First Curvature Evolution Equation (Theorem 3.6, First PDE)

- **Source location**: Section 3, Theorem 3.6, first equation and proof (`main.tex`, lines 452–457
  and 502–524, `arXiv:1302.6082v1`).
- **Printed statement**:
  $$\frac{\partial k_1}{\partial t} = \varepsilon_0 \varepsilon_1 f_2 k_1^2 + f_1 \frac{\partial k_1}{\partial s} + \frac{\partial^2 f_2}{\partial s^2} - 2\varepsilon_1 \varepsilon_2 \frac{\partial f_3}{\partial s} k_2 - \varepsilon_1 \varepsilon_2 f_3 \frac{\partial k_2}{\partial s} - \varepsilon_1 \varepsilon_2 f_2 k_2^2 - \varepsilon_1 \varepsilon_3 f_4 k_2 k_3.$$
- **Note**: In dimension $n \ge 4$ (where $f_4$ and $k_3$ are present), substituting
  $\frac{\partial V_3}{\partial s} = -\varepsilon_1 \varepsilon_2 k_2 V_2 + k_3 V_4$ into the $i = 3$
  summand $\left(f_2 k_2 + \frac{\partial f_3}{\partial s} - \varepsilon_2 \varepsilon_3 f_4 k_3\right)\frac{\partial V_3}{\partial s}$
  (`main.tex`, line 502) produces the product $(-\varepsilon_2 \varepsilon_3 f_4 k_3)(-\varepsilon_1 \varepsilon_2 k_2) = +\varepsilon_1 \varepsilon_3 f_4 k_2 k_3$
  along $V_2$ (using $\varepsilon_2^2 = 1$), so the final term carries a $+$ sign rather than a $-$
  sign.
- **Lean counterexamples**: `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_first` in
  `Papers/arxiv_1302_6082/Models.lean` and `Papers.arxiv_1302_6082.exists_inextensible_fin4_deriv_t_curv_zero_ne`
  in `Papers/arxiv_1302_6082/CurvatureEvolution.lean` (unit-speed timelike bi-helices in $E_1^4$
  with $k_1, k_2, k_3 > 0$ undergoing constant-velocity translation along $V_4(0)$, for which
  $\frac{\partial k_1}{\partial t}(0, 0) = 0$ while the printed right-hand side equals
  $-2 \varepsilon_1 \varepsilon_3 k_2(0, 0) k_3(0, 0) \neq 0$).
- **Amended theorems**: `Papers.arxiv_1302_6082.deriv_t_curv_zero` (for $n \ge 4$), together with lower-dimensional
  specializations `Papers.arxiv_1302_6082.deriv_t_curv_zero_dim2` ($n = 2$) and
  `Papers.arxiv_1302_6082.deriv_t_curv_zero_dim3` ($n = 3$), in
  `Papers/arxiv_1302_6082/CurvatureEvolution.lean`.

---

### 4. Causal Prefactors and Off-Diagonal Frame Couplings in Higher Curvature PDEs (Theorem 3.6, Second–Fourth PDEs)

- **Source location**: Section 3, Theorem 3.6, second, third, and fourth equations and proof
  (`main.tex`, lines 458–466 and 525–581, `arXiv:1302.6082v1`).
- **Printed statements**:
  $$\frac{\partial k_{i-1}}{\partial t} = -\varepsilon_{i-2}\varepsilon_{i-1}\frac{\partial \Psi_{(i-1)i}}{\partial s} - \varepsilon_{i-2}\varepsilon_{i-1}\Psi_{(i-2)i} k_{i-2},$$
  $$\frac{\partial k_i}{\partial t} = \frac{\partial \Psi_{(i+1)i}}{\partial s} - \varepsilon_i \varepsilon_{i+1}\Psi_{(i+2)i} k_{i+1},$$
  $$\frac{\partial k_{n-1}}{\partial t} = -\varepsilon_{n-2}\varepsilon_{n-1}\frac{\partial \Psi_{(n-1)n}}{\partial s} - \varepsilon_{n-2}\varepsilon_{n-1}\Psi_{(n-2)n} k_{n-2}.$$
- **Note**: Equating the $V_{i-1}$- and $V_{i+1}$-components of
  $\frac{\partial}{\partial s}\frac{\partial V_i}{\partial t} = \frac{\partial}{\partial t}\frac{\partial V_i}{\partial s}$
  (`main.tex`, lines 528–560) involves two adjustments:
  1. Carrying the normal causal weights $\varepsilon_{k-1}$ from Lemma 3.5 into
     $\frac{\partial}{\partial s}\frac{\partial V_i}{\partial t}$ modifies the $\varepsilon$-prefactors.
  2. On the right-hand side
     $\frac{\partial}{\partial t}\frac{\partial V_i}{\partial s} = -\varepsilon_{i-2}\varepsilon_{i-1}\frac{\partial k_{i-1}}{\partial t} V_{i-1} - \varepsilon_{i-2}\varepsilon_{i-1} k_{i-1}\frac{\partial V_{i-1}}{\partial t} + \frac{\partial k_i}{\partial t} V_{i+1} + k_i\frac{\partial V_{i+1}}{\partial t}$,
     the term $+k_i \frac{\partial V_{i+1}}{\partial t}$ contributes
     $+\varepsilon_{i-2} k_i \Psi_{(i-1),(i+1)}$ along $V_{i-1}$, and the term
     $-\varepsilon_{i-2}\varepsilon_{i-1} k_{i-1}\frac{\partial V_{i-1}}{\partial t}$ contributes
     $-\varepsilon_{i-2}\varepsilon_{i-1}\varepsilon_i k_{i-1} \Psi_{(i+1),(i-1)}$ along $V_{i+1}$.
  With valid interior index bounds ($3 \le i < n$ for $\frac{\partial k_{i-1}}{\partial t}$,
  $2 \le i \le n - 2$ for $\frac{\partial k_i}{\partial t}$, and $n \ge 3$ for
  $\frac{\partial k_{n-1}}{\partial t}$), the exact equations are:
  $$\frac{\partial k_{i-1}}{\partial t} = -\varepsilon_{i-1}\frac{\partial \Psi_{(i-1)i}}{\partial s} - \varepsilon_{i-3}\varepsilon_{i-2}\varepsilon_{i-1}\Psi_{(i-2)i} k_{i-2} + \varepsilon_{i-1}\Psi_{(i-1),(i+1)} k_i,$$
  $$\frac{\partial k_i}{\partial t} = \varepsilon_i\frac{\partial \Psi_{(i+1)i}}{\partial s} - \varepsilon_i\Psi_{(i+2)i} k_{i+1} + \varepsilon_{i-2}\varepsilon_{i-1}\varepsilon_i\Psi_{(i+1),(i-1)} k_{i-1},$$
  $$\frac{\partial k_{n-1}}{\partial t} = -\varepsilon_{n-1}\frac{\partial \Psi_{(n-1)n}}{\partial s} - \varepsilon_{n-3}\varepsilon_{n-2}\varepsilon_{n-1}\Psi_{(n-2)n} k_{n-2}.$$
  Notice that by skew-symmetry $\Psi_{ab} = -\Psi_{ba}$, the amended equations for
  $\frac{\partial k_{i-1}}{\partial t}$ (shifted to $i + 1$) and $\frac{\partial k_i}{\partial t}$ now
  coincide, and for timelike curves ($\varepsilon_0 = -1$) in dimension $n \ge 4$,
  $\varepsilon_{n-3} = \varepsilon_{n-2} = \varepsilon_{n-1} = +1$ so the printed terminal equation
  for $\frac{\partial k_{n-1}}{\partial t}$ holds unchanged (`Papers.arxiv_1302_6082.deriv_t_curv_last_of_timelike`).
- **Lean counterexamples** (`Papers/arxiv_1302_6082/Models.lean`):
  - `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_second`: unit-speed timelike bi-helix in
    $E_1^4$ ($n = 4$, $i = 3$, $k_1, k_2, k_3 > 0$) rotating in the $(V_2(0), V_4(0))$-plane, where
    $\frac{\partial k_2}{\partial t}(0, 0) = 0$ while the second printed equation gives $k_3 = 1/\sqrt{3} \neq 0$.
  - `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_third`: unit-speed timelike bi-helix in
    $E_1^4$ ($n = 4$, $i = 2$, $k_1, k_2, k_3 > 0$) boosted in the $(V_1(0), V_3(0))$-plane, where
    $\frac{\partial k_2}{\partial t}(0, 0) = 0$ while the third printed equation gives $k_1 = \sqrt{3} \neq 0$.
  - `Papers.arxiv_1302_6082.exists_counterexample_printed_thm_3_6_fourth`: non-congruent evolving unit-speed
    timelike helix $\alpha(s, t) = (\cosh(t + 1)\sinh s, \cosh(t + 1)\cosh s, \sinh(t + 1)s)$ in
    $E_1^3$ ($n = 3$, $k_1, k_2 > 0$), where $\frac{\partial k_2}{\partial t}(0, 0) = \cosh 1 > 0$
    while the fourth printed equation gives $-\cosh 1 < 0$.
- **Amended theorems**: `Papers.arxiv_1302_6082.deriv_t_curv_pred`, `Papers.arxiv_1302_6082.deriv_t_curv_interior`,
  `Papers.arxiv_1302_6082.deriv_t_curv_last`, `Papers.arxiv_1302_6082.deriv_t_curv_zero_via_psi`, and the bundled
  system `Papers.arxiv_1302_6082.inextensible_curvature_pde_system` in
  `Papers/arxiv_1302_6082/CurvatureEvolution.lean`.

## Source & Attribution

- **Title**: *A Note on Inextensible Flows of Curves in $E_1^n$*
- **Authors**: Önder Gökmen Yıldız and Murat Tosun
- **Source**: https://arxiv.org/abs/1302.6082 (`arXiv:1302.6082v1`, submitted 25 February 2013;
  compiled source `main.tex`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the
  Creative Commons Public Domain Dedication (`http://creativecommons.org/licenses/publicdomain/`).
- **Source Paper License**: Creative Commons Public Domain Dedication
  (`http://creativecommons.org/licenses/publicdomain/`; see also CC0 1.0 Universal,
  `https://creativecommons.org/publicdomain/zero/1.0/` and
  `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Disclaimer of Warranties**: The original preprint is provided "as-is", without warranties or
  conditions of any kind (see `http://creativecommons.org/licenses/publicdomain/` and Section 4(b)
  of `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1302_6082/`, the
  umbrella `Papers/arxiv_1302_6082.lean`, and companion files `README.md` are an
  AI-generated formalization adapted from `arXiv:1302.6082v1`. No endorsement by or affiliation with
  the original authors is implied.

## Verification Scope

- **Coverage**: Covers all mathematical definitions, lemmas, and theorems of `arXiv:1302.6082v1`
  (Sections 2 and 3), modeled directly on `Fin n → ℝ` equipped with the index-$1$ Minkowski
  bilinear form `Papers.arxiv_1302_6082.minkowski1Bilin` (`PseudoEuclidean.singleTimelikeSign 0` from
  `PaperLib.Geometry.PseudoRiemannian`).
- **Statement repairs**: Theorem 3.4 (Equation `(3.4)`) and the tangent evolution
  formula for $\frac{\partial V_1}{\partial t}$ in Lemma 3.5 hold verbatim for both spacelike and
  timelike curves. Four sign, causal-weight, and off-diagonal frame-coupling discrepancies in
  Lemma 3.3, Lemma 3.5, and Theorem 3.6 are paired with smooth non-null curve-flow counterexamples
  and sharp amended theorems; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`main.tex`) | Module | Main formalized contents |
|:--- |:--- |:--- |
| Section 2 (lines 104–146) | `Preliminaries.lean` | Index-$1$ Minkowski space $E_1^n$ (`minkowski1Inner`, `minkowski1Norm`), mutually exclusive causal trichotomy (`IsSpacelikeMinkowskiVec`, `IsTimelikeMinkowskiVec`, `IsLightlikeMinkowskiVec`), Lorentzian orthogonal-complement positivity (`minkowski1Inner_self_pos_of_timelike_orthog`), unit-speed and general-speed moving Frenet frames (`HasUnitFrenetFrameAt`, `HasFrenetFrameAt`), and derivation of the terminal Frenet equation (`hasDerivAt_last_of_unitFrenet`). |
| Section 3, Part 1 (lines 148–330) | `Preliminaries.lean`, `InextensibleFlow.lean` | Speed `flowSpeed`, arclength functional `arcLengthVar`, arclength derivative `arcDerivScalar` (Eq. `3.1`), curve flows `IsCurveFlowOn` / `IsSmoothFrenetFlowOn` (Def. 3.1), inextensibility `IsInextensibleFlowOn` (Def. 3.2), Leibniz differentiation of arclength and equivalence with inextensibility (Eq. `3.2`, `isInextensibleFlowOn_iff_deriv_arcLengthVar_eq_zero`), repaired speed evolution formula (Lemma 3.3, `IsSmoothFrenetFlowOn.deriv_flowSpeed_eq`), main inextensibility theorem $\frac{\partial f_1}{\partial s} = \varepsilon_0 \varepsilon_1 f_2 k_1$ (Theorem 3.4, `isInextensibleFlowOn_iff_arcDerivScalar_eq`), and persistence of initial unit speed. |
| Section 3, Part 2 (lines 331–582) | `CurvatureEvolution.lean` | Frame time-variation coefficients `frenetPsi` ($\Psi_{kj} = -\Psi_{jk}$), time evolution of the moving Frenet frame (Lemma 3.5: `deriv_t_frenet_zero`, repaired `deriv_t_frenet_interior` and `deriv_t_frenet_last`, plus timelike specializations), and the repaired curvature evolution PDE system (Theorem 3.6: `deriv_t_curv_zero`, `deriv_t_curv_pred`, `deriv_t_curv_interior`, `deriv_t_curv_last`, and `inextensible_curvature_pde_system`). |
| Examples & Discrepancy Witnesses | `Models.lean` | Non-congruent time-evolving unit-speed inextensible helix flows with strictly positive curvatures in $E_1^4$ (`evolvingBiHelixCurve4`) and $E_1^3$ (`spacelikeHelixCurve3`), together with smooth curve-flow counterexamples for every item in `## Formalization Notes`. |
