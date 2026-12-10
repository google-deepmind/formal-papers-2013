# On Spherical Slant Helices in Euclidean 3-Space (`arXiv:1308.5532`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Spherical Slant Helices in Euclidean 3-Space* by Çetin Camcı, Levent Kula, and Mesut Altınok (`arXiv:1308.5532`).

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled LaTeX source `k__resel_slant.tex` of Çetin Camcı, Levent Kula, and Mesut Altınok, *On Spherical Slant Helices in Euclidean 3-Space* (`arXiv:1308.5532`). Each entry cites the exact source location, a smooth-curve counterexample verified in Lean 4, and the sharp amended statement formalized in this repository.

### 1. Section 2, Theorem 2.2 (lines 113–123): Wong's condition (2) requires non-constant curvature and ODE (3) requires fixed-radius normalization

- **Source statement**: Theorem 2.2 asserts that for a space curve $\alpha$ and a fixed sphere radius $r$, lying on a sphere of radius $r$ (1) is unconditionally equivalent to $(1/\kappa)^2 + (\frac{1}{\nu\tau}(1/\kappa)')^2 = r^2$ (2), to the homogeneous differential equation $\frac{1}{\nu}(\frac{1}{\nu\tau}(1/\kappa)')' + \frac{\tau}{\kappa} = 0$ (3), and to the trigonometric representation (4) with $\sqrt{A^2 + B^2} = r$.
- **Counterexamples**:
  1. A unit-speed circular helix (`InnerProductGeometry.unitSpeedHelix` with $\kappa = r^{-1}$, $\tau = 1$) has constant curvature $\kappa \equiv r^{-1} > 0$ and $\tau \equiv 1 \neq 0$, so $(1/\kappa)' \equiv 0$ and condition (2) holds identically with radius $r$, yet the helix does not lie on any sphere (`Preliminaries.lean`, `exists_wong_sq_not_isSpherical`).
  2. Because the homogeneous ODE (3) does not contain $r$, scaling `example1Curve` by $2r$ yields a $C^\infty$ curve on $(0, \pi / 2)$ with $\kappa > 0$, $\tau \neq 0$, and $(1/\kappa)' \neq 0$ that satisfies (3) identically while lying on a sphere of radius $2r$ and hence on no sphere of radius $r$ (`Examples.lean`, `exists_wong_ode_not_isSpherical_radius`).
- **Formalization**: The full four-way equivalence for a fixed radius $r > 0$ holds under $\kappa > 0$, $\tau \neq 0$, and $(1/\kappa)' \neq 0$ when clause (3) is paired with point normalization $(1/\kappa(t_0))^2 + (\frac{1}{\nu\tau}(1/\kappa)')(t_0)^2 = r^2$ at some $t_0 \in (a, b)$ (`Preliminaries.lean`, `wong_spherical_tfae`). Without point normalization, ODE (3) implies that $\alpha$ lies on a sphere of *some* radius $r' > 0$ (`wong_ode_implies_isSpherical`). Moreover, $(1) \Leftrightarrow (4)$ holds on open intervals under $\kappa > 0$ alone, without assuming $\tau \neq 0$ or $(1/\kappa)' \neq 0$ (`wong_spherical_trig_iff`, `wong_spherical_trig_integral_iff`).

### 2. Section 3, Theorem 3.1 (lines 132–144): Menninger's characterization requires a proper slant helix

- **Source statement**: Theorem 3.1 states that any slant helix (Definition 2.1, requiring only $\langle N, u \rangle = c$ constant) is equivalent to the trigonometric curvature/torsion representation (2) with $a \neq 0$ and to constancy of the Menninger vector $\vec{U}$ (3).
- **Counterexample**: The planar unit circle `InnerProductGeometry.unitCircle3` is a smooth curve with $\kappa \equiv 1 > 0$, $\tau \equiv 0$, and $\langle N, e_3 \rangle \equiv 0$, so it is a slant helix by Definition 2.1, yet admits no constant $a \neq 0$ and angle function $\theta$ satisfying (2) (`Projection.lean`, `not_menninger_rep_of_frenetTorsion_eq_zero`, `not_menninger_rep_unitCircle3`).
- **Formalization**: The three-way equivalence holds precisely for *proper* slant helices (`IsProperSlantHelixOn`, where $\langle N, u \rangle = c \neq 0$; `menninger_proper_slant_helix_tfae`). Moreover, for a fixed pair $(a_0, \theta)$ satisfying (2), the constant Menninger vector uses $+a_0$ when $\theta' / (a_0 \nu) < 0$ and $-a_0$ when $\theta' / (a_0 \nu) > 0$ (`menningerVector_hasDerivAt_zero_of_neg`, `menningerVector_neg_hasDerivAt_zero_of_pos`).

### 3. Section 3, Theorem 3.2 (lines 146–157 and 180–203): Unsigned vs. signed planar projection curvature

- **Source statement**: Equations (3.4) (line 183) and (3.2)/(3.6) (lines 155, 202) equate the nonnegative Frenet curvature $\|\alpha_\pi' \times \alpha_\pi''\| / \nu_\pi^3$ to $\frac{(1+a^2)\sin\theta}{(a^2+\sin^2\theta)^{3/2}}\kappa$ without absolute value on $\sin\theta$.
- **Counterexample**: On the smooth spherical proper slant helix `example1Curve` at $\theta = \pi / 4$ with reversed unit slant axis $u = -e_3$ ($a_0 = -1$, projection angle $\psi = 5\pi/4$), the frame inner-product equations hold with $\sin\psi = -\sqrt{2}/2 < 0$, making the right-hand side strictly negative while `frenetCurvature (curveProjOrth example1Curve u) (π / 4)` is strictly positive (`Examples.lean`, `curveProjOrth_frenetCurvature_ne_signed_example1`).
- **Formalization**: The expression with $\sin\theta$ equals the *signed* planar curvature $\langle \alpha_\pi' \times \alpha_\pi'', u \rangle / \nu_\pi^3$ (`Projection.lean`, `curveProjOrth_signedCurvature`), whereas the nonnegative Frenet curvature carries $|\sin\theta|$ (`curveProjOrth_frenetCurvature`, `slant_helix_projection`, `proper_slant_helix_projection`).

### 4. Section 4, coordinate formula for $z(s)$ (lines 265–267): Missing factor $1 / \sqrt{1 + a^2}$ on the second term

- **Source statement**: The displayed equation for $z(s)$ omits outer parentheses around $\frac{1}{\sqrt{1+a^2}}$, printing $\frac{1}{\sqrt{1+a^2}} \cos\bigl[\frac{\sin\theta}{a}\bigr]\,(-aA + B\sin\theta) - \sin\bigl[\frac{\sin\theta}{a}\bigr]\,(aB + A\sin\theta)$.
- **Counterexample**: Evaluating the literal printed formula `slantHelixParamPaperLit` at $(a, A, B, \theta) = (1, 1, 0, \pi / 4)$ yields $\|\alpha_{\text{lit}}(\pi / 4)\| \neq 1$, so the curve does not lie on the unit sphere (`Parametrization.lean`, `norm_slantHelixParamPaperLit_ne_one`).
- **Formalization**: Multiplying both terms of $z$ by $1 / \sqrt{1 + a^2}$ (`slantHelixParam`) gives $\|\alpha(\theta)\| = 1$ identically whenever $A^2 + B^2 = 1$ (`norm_slantHelixParam`).

### 5. Section 4, Theorem 4.1 (lines 272–306): Torsion sign, normal geodesic curvature formula, and properness in the converse

- **Source statements**:
  1. Proof line 292 prints $\tau(s) = \frac{\cot\theta}{A\cos(\sin\theta / a) + B\sin(\sin\theta / a)}$.
  2. Proof line 297 prints $\sigma(s) = -a$.
  3. Theorem 4.1 (line 273) asserts that all spherical slant helices are constructed by the parametrization with $a \neq 0$.
- **Counterexamples**:
  1. At $(a, A, B, \theta) = (1, 1, 0, \pi / 4)$, the true torsion of `slantHelixParam 1 1 0` is $-\cot(\pi/4) / \cos(\sin(\pi/4)) < 0$, contradicting the printed positive value (`Classification.lean`, `frenetTorsion_slantHelixParam_ne_paper_lit`).
  2. At $(a, A, B, \theta) = (1, 1, 0, \pi / 4)$, the true normal geodesic curvature is $+1 \neq -1$ (`Classification.lean`, `normalGeodesicCurvature_slantHelixParam_ne_neg_a`; `Examples.lean`, `normalGeodesicCurvature_example1Curve_ne_neg_one`).
  3. The planar unit circle `unitCircle3` is a smooth spherical slant helix on $S^2$ (with $c = 0$, $\tau \equiv 0$), yet cannot be obtained as a scaled rigid motion and regular $C^2$ reparametrization of `slantHelixParam a₀ A B` for any $a_0 \neq 0$ (`Classification.lean`, `not_exists_param_unitCircle3`).
- **Repairs**: The exact invariants at any regular point ($a \neq 0$, $\sin\theta \neq 0$, $P \neq 0$) are $\tau(\theta) = -\cot\theta / P(\theta)$ (`frenetTorsion_slantHelixParam`) and $\sigma(\theta) = |a|\,\mathrm{sgn}(P(\theta))$ (`normalGeodesicCurvature_slantHelixParam`). The converse classification holds for all $C^4$ *proper* spherical slant helices (`exists_param_of_isSpherical_isProperSlantHelixOn`, `exists_param_of_unitSphere_isProperSlantHelixOn`).

### 6. Section 4, Theorem 4.2 (lines 316–334): Curvature hypothesis $\kappa > 1$ and orientation sign in $\tau^Y, \sigma^Y$

- **Source statements**: Theorem 4.2 states without curvature restriction that the Sabban indicatrix $Y = \alpha \times T$ of any spherical slant helix $\alpha$ is a spherical slant helix, and its proof (lines 331–333) writes $\tau^Y = \tau / \sqrt{\kappa^2 - 1}$ and $\sigma^Y = a$ (omitting the orientation sign).
- **Counterexamples**:
  1. For any $C^2$ unit-sphere curve with $\kappa \equiv 1$ (such as a great circle), $Y$ is constant on $(t_1, t_2)$, has vanishing derivative, and is not a slant helix (`Properties.lean`, `sabbanBinormal_const_of_curvature_eq_one`).
  2. On the smooth time-reversed Example 5.1 curve `example1CurveRev` at $t = -\pi / 4$, we have $\kappa > 1$, $\tau \neq 0$, and $\langle \tilde\gamma, B_{\tilde\gamma} \rangle > 0$, yielding $\tau_{S} = -\tau / \sqrt{\kappa^2 - 1} \neq \tau / \sqrt{\kappa^2 - 1}$ and $\sigma_{S} = -\sigma \neq \sigma$ (`Examples.lean`, `sabbanBinormal_example1CurveRev_disproof`).
- **Repairs**: Under $\kappa > 1$, $\tau_Y = -\mathrm{sgn}\langle \gamma, B_\gamma \rangle \tau / \sqrt{\kappa^2 - 1}$ (`sabbanBinormal_torsion`) and $\sigma_Y = -\mathrm{sgn}\langle \gamma, B_\gamma \rangle \sigma$ (`sabbanBinormal_normalGeodesicCurvature`), and slant-helix / proper slant-helix preservation holds on open intervals where $\kappa > 1$ (`sabbanBinormal_isSlantHelixOn`, `sabbanBinormal_isProperSlantHelixOn`).

### 7. Section 4, Remark 4.1 (lines 336–348): Spherical Salkowski non-existence requires properness

- **Source statement**: Remark 4.1 asserts that there are no spherical Salkowski curves and no spherical anti-Salkowski curves.
- **Counterexample**: Under Definitions 2.1–2.2, `InnerProductGeometry.unitCircle3` is a smooth unit-sphere curve with $\kappa \equiv 1$ and $\langle N, e_3 \rangle \equiv 0$, hence an improper spherical Salkowski curve (`Properties.lean`, `spherical_salkowski_unitCircle3`).
- **Formalization**: No $C^4$ spherical *proper* slant helix can have $\kappa \equiv 1$ (`no_spherical_proper_salkowski`), and no $C^4$ spherical slant helix (proper or improper) can have $\tau \equiv 1$ (`no_spherical_anti_salkowski`).

### 8. Section 5, Example 5.1 (lines 355–374): Printed $z$-sign and $T_2$ coefficient swap

- **Source statements**:
  1. Line 363 prints $z(\theta) = \frac{1}{\sqrt{2}}(-\cos(\sin\theta) + \sin\theta\sin(\sin\theta))$.
  2. Line 372 prints $T_2(\theta) = \frac{1}{\sqrt{2}}\sin\theta\cos(\sqrt{2}\theta) - \sin(\sqrt{2}\theta)\cos\theta$ (swapping $\sin\theta$ and $\cos\theta$ relative to the general formula on line 284).
- **Counterexamples**:
  1. At $\theta = \pi / 4$, the literal curve `example1CurvePaperLit` satisfies $\|\alpha_{\text{lit}}(\pi / 4)\| \neq 1$ and does not lie on $S^2$ (`Examples.lean`, `example1CurvePaperLit_not_unitSphere`).
  2. At $\theta = \pi / 4$, the literal vector `example1TPaperLit` does not have unit norm and disagrees with `curveTangent example1Curve (π / 4)` (`example1TPaperLit_norm_ne_one`, `example1TPaperLit_ne_curveTangent`).
- **Repairs**: Replacing `+` with `-` in $z$ yields `example1Curve = slantHelixParam 1 1 0` on $S^2$ (`example1Curve_eq_slantHelixParam`, `norm_example1Curve`), and restoring $T_2(\theta) = \frac{1}{\sqrt{2}}\cos\theta\sin(\sqrt{2}\theta) - \sin\theta\cos(\sqrt{2}\theta)$ (`example1T`) matches `curveTangent example1Curve` on $(0, \pi / 2)$ (`frenet_example1Curve`).

### 9. Section 5, Example 5.3 (lines 405–448): Printed $Y$ is antipodal to $\alpha \times T$ on $(0, \pi / 2)$

- **Source statement**: Lines 409–413 print a curve $Y$ (`example3YCurvePaperLit`) presented as the Sabban indicatrix of Example 5.1, followed by its Frenet frame $(T^Y, N^Y, B^Y) = (-T, -N, B)$ on lines 421–444.
- **Counterexample**: At $\theta = \pi / 4$ (and throughout $(0, \pi / 2)$), `example3YCurvePaperLit` equals $-\mathrm{sabbanBinormal}(\mathrm{example1Curve})$ rather than $+\mathrm{sabbanBinormal}(\mathrm{example1Curve})$ (`Examples.lean`, `example3YCurvePaperLit_ne_sabbanBinormal`).
- **Formalization**: On $(0, \pi / 2)$, the Sabban binormal indicatrix of `example1Curve` is `example3YCurve = slantHelixParam 1 0 1` (`sabbanBinormal_example1Curve_eq_pos`, `frenet_example3YCurve`), while on $(-\pi / 2, 0)$ (where $\sin\theta < 0$ reverses $T$) `sabbanBinormal example1Curve` coincides with the printed curve `example3YCurvePaperLit = slantHelixParam 1 0 (-1)` (`sabbanBinormal_example1Curve_eq_neg`), whose Frenet frame on $(0, \pi / 2)$ is indeed $(-T, -N, B)$ (`frenet_example3YCurvePaperLit`).

## Source & Attribution

- **Title**: *On Spherical Slant Helices in Euclidean 3-Space*
- **Author(s)**: Cetin Camci, Levent Kula, Mesut Altinok
- **Copyright**: Copyright © 2013 Cetin Camci, Levent Kula, Mesut Altinok (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1308.5532 (`arXiv:1308.5532v3`, submitted 2013-08-26, updated 2013-09-25); arXiv math.DG (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Carrier**: All curves, Frenet–Serret frames, Sabban frames, orthogonal projections, and spherical conditions are formalized on the canonical Euclidean 3-space `EuclideanSpace ℝ (Fin 3)` using the shared `InnerProductGeometry` differential geometry library.
- **Coverage**: Formalizes every compiled mathematical definition, characterization, theorem, proposition, remark, and explicit coordinate/Frenet calculation in Sections 2–5 of `k__resel_slant.tex` (`arXiv:1308.5532v3`), including both the forward and full converse directions of Theorem 4.1. Figures 1–5 are Mathematica-rendered visual plots of Examples 5.1–5.3 rather than mathematical theorems; all underlying curves, indicatrices, periodicity, and self-intersection properties are formalized in `Examples.lean`.
- **Formalization notes**: Verified algebraic, sign, and scope discrepancies in the source preprint are documented with smooth-curve counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_1308_5532/Preliminaries.lean` — Section 2: general-parameter Frenet–Serret apparatus, Izumiya–Takeuchi characterization of slant helices (Definition 2.1, Theorem 2.1), Salkowski / anti-Salkowski characterizations (Definition 2.2), and Wong's spherical-curve characterizations (Theorem 2.2).
- `Papers/arxiv_1308_5532/Projection.lean` — Section 3: Menninger's characterization of proper slant helices (Theorem 3.1) and orthogonal planar projection onto the plane perpendicular to the slant axis (Theorem 3.2), including smooth $C^1$/$C^2$ angle extraction.
- `Papers/arxiv_1308_5532/Parametrization.lean` — Section 4 (construction): projection tangent angle `phiPi`, right-handed moving frame `frameT`/`frameN`/`frameB`, coefficient functions `paramP`/`paramQ`, and the explicit spherical slant helix parametrization `slantHelixParam` (plus disproof of the unscaled literal $z$-component).
- `Papers/arxiv_1308_5532/Classification.lean` — Section 4 (Theorem 4.1): derivatives and derivation consistency identities, Frenet frame, curvature, exact torsion and normal geodesic curvature of `slantHelixParam`, forward and full converse classification of spherical proper slant helices (on spheres of arbitrary radius $r > 0$ and on $S^2$), and sharpness of properness on `unitCircle3`.
- `Papers/arxiv_1308_5532/Properties.lean` — Section 4 (Proposition 4.1, Definition 4.1, Theorem 4.2, Remark 4.1): rational periodicity and irrational non-periodicity, Sabban frame and Sabban binormal indicatrix slant-helix preservation (with sharpness at $\kappa = 1$), and Salkowski / anti-Salkowski spherical obstructions.
- `Papers/arxiv_1308_5532/Examples.lean` — Section 5 (Examples 5.1–5.3): explicit spherical slant helices for $a = 1, 2, 3, 4$, Frenet apparatus, non-periodicity, self-intersection of Example 5.1, Sabban indicatrix Example 5.3, and smooth-curve disproofs of source algebraic and sign discrepancies.

Supporting reusable differential geometry theory lives in `PaperLib/Geometry/DifferentialGeometry/SphericalCurve.lean` and `PaperLib/Geometry/DifferentialGeometry/SlantHelix/{Basic,Projection,Salkowski}.lean`.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:1308.5532v3`, `k__resel_slant.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_1308_5532`) |
|---|---|
| Section 2, Equation (2.1) & general-parameter $\kappa, \tau$ (`k__resel_slant.tex:86-96`) | `curveTangent_general_param`, `curveBinormal_general_param`, `principalNormal_eq_cross3_binormal_tangent`, `serret_frenet_equations`, `frenetCurvature_general_param`, `frenetTorsion_general_param` |
| Section 2, Definition 2.1 (slant helix, `k__resel_slant.tex:97-99`) | `isSlantHelixOn_Ioo_iff_abs_inner_const` |
| Section 2, Theorem 2.1 & Equation (2.2) (Izumiya–Takeuchi, `k__resel_slant.tex:100-107`) | `normalGeodesicCurvature_formula`, `izumiya_takeuchi_slant_helix`, `izumiya_takeuchi_proper_slant_helix` |
| Section 2, Definition 2.2 (Salkowski & anti-Salkowski, `k__resel_slant.tex:109-111`) | `isSalkowskiCurveOn_iff_slant_helix`, `isAntiSalkowskiCurveOn_iff_slant_helix`, `isSalkowskiCurveOn_Ioo_iff_normalGeodesicCurvature_const`, `isAntiSalkowskiCurveOn_Ioo_iff_normalGeodesicCurvature_const` |
| Section 2, Theorem 2.2 (Wong's spherical curve characterizations, `k__resel_slant.tex:113-123`) | `wong_spherical_tfae`, `wong_spherical_trig_iff`, `wong_spherical_trig_integral_iff`, `wong_ode_implies_isSpherical`, `exists_wong_sq_not_isSpherical`, `exists_wong_ode_not_isSpherical_radius` |
| Section 3, Theorem 3.1 (Menninger's characterization, `k__resel_slant.tex:132-144`) | `menninger_proper_slant_helix_tfae`, `menningerVector_hasDerivAt_zero_of_neg`, `menningerVector_neg_hasDerivAt_zero_of_pos`, `menningerVector_const_on_Ioo_of_angle`, `not_menninger_rep_of_frenetTorsion_eq_zero`, `not_menninger_rep_unitCircle3` |
| Section 3, Theorem 3.2 & Equations (3.1)–(3.6) (planar projection & $\kappa_\pi$, `k__resel_slant.tex:146-205`) | `curveProjOrth_eq`, `curveProjOrth_deriv`, `curveProjOrth_speed_angle`, `curveProjOrth_deriv2`, `curveProjOrth_cross_angle`, `curveProjOrth_torsion_eq_zero`, `curveProjOrth_signedCurvature`, `curveProjOrth_frenetCurvature`, `slant_helix_projection`, `proper_slant_helix_projection`, `curveProjOrth_frenetCurvature_ne_signed_example1` |
| Section 4, Equations (4.1)–(4.4) & coordinates $(x, y, z)$ (`k__resel_slant.tex:220-269`) | `phiPi`, `hasDerivAt_phiPi`, `phiPi_deriv_eq_projCurv_mul_speed`, `cos_sin_phiPi_of_pos`, `frameT`, `frameN`, `frameB`, `paramP`, `paramQ`, `slantHelixParam`, `slantHelixParam_xy_deriv_eq_phiPi`, `slantHelixParam_z_deriv2_eq`, `norm_slantHelixParam`, `norm_slantHelixParamPaperLit_ne_one` |
| Section 4, Theorem 4.1 (forward & converse classification, `k__resel_slant.tex:272-306`) | `frenet_slantHelixParam`, `frenetTorsion_slantHelixParam`, `normalGeodesicCurvature_slantHelixParam`, `isProperSlantHelixOn_slantHelixParam`, `spherical_slant_helix_of_param`, `exists_param_of_isSpherical_isProperSlantHelixOn`, `exists_param_of_unitSphere_isProperSlantHelixOn`, `not_exists_param_unitCircle3` |
| Section 4, Proposition 4.1 (rational closure & irrational non-periodicity, `k__resel_slant.tex:308-310`) | `slantHelixParam_periodic_of_div`, `slantHelixParam_periodic_of_rat`, `slantHelixParam_periodic_three_quarters`, `not_periodic_slantHelixParam_of_irrational` |
| Section 4, Definition 4.1 (Sabban frame, `k__resel_slant.tex:312-314`) | `sabbanFrame_isRightHanded`, `sabbanBinormal_isSphericalCurveOn` |
| Section 4, Theorem 4.2 (Sabban indicatrix $Y$, `k__resel_slant.tex:316-334`) | `sabbanBinormal_curvature`, `sabbanBinormal_torsion`, `sabbanBinormal_normalGeodesicCurvature`, `sabbanBinormal_isSlantHelixOn`, `sabbanBinormal_isProperSlantHelixOn`, `sabbanBinormal_const_of_curvature_eq_one`, `sabbanBinormal_slantHelixParam_isProperSlantHelixOn`, `sabbanBinormal_example1CurveRev_disproof` |
| Section 4, Remark 4.1 (spherical Salkowski & anti-Salkowski obstructions, `k__resel_slant.tex:336-348`) | `no_spherical_proper_salkowski`, `no_spherical_anti_salkowski`, `spherical_salkowski_unitCircle3` |
| Section 5, Example 5.1 ($a = 1, A = 1, B = 0$, `k__resel_slant.tex:355-399`) | `example1Curve`, `example1T`, `example1N`, `example1B`, `frenet_example1Curve`, `isProperSlantHelixOn_example1Curve`, `not_periodic_example1Curve`, `exists_selfIntersection_example1Curve`, `example1CurvePaperLit_not_unitSphere`, `example1TPaperLit_norm_ne_one`, `example1TPaperLit_ne_curveTangent` |
| Section 5, Example 5.2 ($a = 2, 3, 4$, $A = 1, B = 0$, `k__resel_slant.tex:401-403`) | `isProperSlantHelixOn_slantHelixParam_one_zero`, `not_periodic_example2_curves` |
| Section 5, Example 5.3 (Sabban indicatrix $Y$ of Example 5.1, `k__resel_slant.tex:405-448`) | `example3YCurve`, `example3YCurvePaperLit`, `sabbanBinormal_example1Curve_eq_pos`, `sabbanBinormal_example1Curve_eq_neg`, `example3YCurvePaperLit_ne_sabbanBinormal`, `frenet_example3YCurve`, `isProperSlantHelixOn_example3YCurve`, `frenet_example3YCurvePaperLit` |
