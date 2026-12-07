# Exact Reconstruction Formulas for a Radon Transform over Cones

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Author**: Markus Haltmeier
- **Title**: *Exact reconstruction formulas for a Radon transform over cones*
- **Preprint**: `arXiv:1310.0239v1` (`arXiv:1310.0239`, <https://arxiv.org/abs/1310.0239>)
- **Journal**: *Inverse Problems* 30 (2014) 035001, DOI: <https://doi.org/10.1088/0266-5611/30/3/035001>

## Scope

All definitions, intermediate identities, lemmas, theorems, and corollaries of `arXiv:1310.0239v1`
are formalized inside `namespace Papers.arxiv_1310_0239` on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`𝓓(upperHalfSpace d, ℝ)`, `EuclideanSpace ℝ (Fin (d - 1))`,
`(volume : Measure _).toSphere`, `Real.besselJ`, `Complex.hilbertTransformPV`, and
`InnerProductSpace.laplacian`).

All declarations depend only on **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses.

In the second displayed equation of Corollary 1.2(a) (`cone.tex:313-320`), the first argument of
$(\partial_u \mathrm{H}_u \mathcal{R}^{(p)} f)$ is printed as $x$ rather than the integration
variable $u$; `LowDimReconstruction.lean` proves both a counterexample to the printed display
(`conicalRadon_inversion_fbp2_dim2_printed_counterexample`) and the amended formula evaluating at
$u$ (`conicalRadon_inversion_fbp2_dim2`). See `## Formalization Notes` for details.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1310_0239/ConicalRadon.lean` | Upper half-space `upperHalfSpace d`, radial weight action `rpowMulTestFun` on `𝓓(upperHalfSpace d, ℝ)`, conical Radon transform `conicalRadon`, `C^∞` smoothness, compact slice support, and Lemma 2.1 (`conicalRadon_eq_cos_rpow_mul`). |
| `Papers/arxiv_1310_0239/FourierSlice.lean` | Componentwise operators `fourierFirst`, `hankelSecond` (including `d = 2` cosine transform `hankelSecond_two_eq_cos`), `rieszFirst`, spherical exponential-Bessel integral `integral_toSphere_cexp_neg_mul_inner`, and Theorem 1.3 (`fourierslice_zero`, `fourierslice`). |
| `Papers/arxiv_1310_0239/FubiniIntegrability.lean` | Rapid frequency decay of conical projections and joint Fubini integrability on `ℝ^{d - 1} × (0, π / 2)`, `(0, π / 2) × S^{d - 2}`, and `ℝ^{d - 1}`. |
| `Papers/arxiv_1310_0239/Reconstruction.lean` | Fourier–Hankel inversion (`fourier_hankel_inversion_rpowMulTestFun`), auxiliary Bessel integral (`aux1_fourier_bessel_identity`), and Theorem 1.1 spherical and Cartesian filtered back-projection formulas (`conicalRadon_inversion_fbp`, `conicalRadon_inversion_fbp_real`, `conicalRadon_inversion_fbp2`, `conicalRadon_inversion_fbp2_real`). |
| `Papers/arxiv_1310_0239/LowDimOperators.lean` | Isometric coordinate equivalence `euclideanFinOneEquiv`, `S^0` two-ray reductions, planar filtration identity `∂_u H_u ℛ^{(p)} f = ℐ^{-1} ℛ^{(p)} f`, and odd-dimensional local filtration `ℐ^{(1 - (2m + 1))} ℛ^{(p)} f = (-1)^m Δ_u^m ℛ^{(p)} f` (with `-Δ_u` for `d = 3`). |
| `Papers/arxiv_1310_0239/LowDimReconstruction.lean` | Corollary 1.2(a) (`d = 2` spherical and repaired Cartesian reconstruction, plus counterexample `conicalRadon_inversion_fbp2_dim2_printed_counterexample`), Corollary 1.2(b) (`d = 3` local Laplacian reconstruction), and odd-dimensional local reconstruction (`d = 2m + 1`). |

Reusable paper-independent harmonic analysis prerequisites developed for this formalization reside
in `PaperLib.Analysis.Fourier.SphericalHankel` (`S^0` surface measure, radial Fourier transform
for `n = 1`, radial Bessel lifts, and pointwise Hankel inversion) and
`PaperLib.Analysis.Fourier.RieszPotential` (physics-convention Fourier transform, negative-order
Riesz multipliers, even-order Laplacian powers, and one-dimensional Hilbert-transform derivative).

## Source Correspondence

| Source item (`cone.tex`) | Lean declarations (`Papers.arxiv_1310_0239.*`) | Module |
|:--- |:--- |:--- |
| Eq. (1.1) (`eq:C-radon`, `cone.tex:140-146`) | `conicalRadon` | `ConicalRadon.lean` |
| Eq. (1.2) (`eq:riesz`, `cone.tex:222-227`) | `rieszFirst`, `rieszFirst_conicalRadon_eq_integral` | `FourierSlice.lean` |
| **Theorem 1.1**, Eq. (1.3) (`thm:fbp`, `eq:fbp`, `cone.tex:248-260`) | `conicalRadon_inversion_fbp`, `conicalRadon_inversion_fbp_real` | `Reconstruction.lean` |
| **Theorem 1.1**, Eq. (1.4) (`thm:fbp`, `eq:fbp2`, `cone.tex:262-278`) | `conicalRadon_inversion_fbp2`, `conicalRadon_inversion_fbp2_real` | `Reconstruction.lean` |
| **Corollary 1.2(a)**, first display (`thm:fbp-23d`, `it:fbp-2d`, `cone.tex:296-312`) | `conicalRadon_inversion_fbp_dim2`, `conicalRadon_inversion_fbp_dim2_unit` | `LowDimReconstruction.lean` |
| **Corollary 1.2(a)**, second display (`thm:fbp-23d`, `it:fbp-2d`, `cone.tex:313-322`) | `conicalRadon_inversion_fbp2_dim2` (repaired), `conicalRadon_inversion_fbp2_dim2_printed_counterexample` (printed) | `LowDimReconstruction.lean` |
| **Corollary 1.2(b)** (`thm:fbp-23d`, `it:fbp-3d`, `cone.tex:324-354`) | `conicalRadon_inversion_fbp_dim3`, `conicalRadon_inversion_fbp2_dim3` | `LowDimReconstruction.lean` |
| Odd-dimensional locality (`cone.tex:370-372`) | `conicalRadon_inversion_fbp_odd`, `conicalRadon_inversion_fbp2_odd`, `rieszFirst_conicalRadon_odd_eq_iterate_laplacian` | `LowDimReconstruction.lean`, `LowDimOperators.lean` |
| **Theorem 1.3**, Eq. (1.5) (`thm:fourierslice`, `eq:fourierslice`, `cone.tex:384-404`) | `fourierslice` | `FourierSlice.lean` |
| **Lemma 2.1**, Eq. (2.1) (`lem:munu`, `eq:munu`, `cone.tex:442-455`) | `conicalRadon_eq_cos_rpow_mul` | `ConicalRadon.lean` |
| Eq. (2.2) (`eq:ps`, `cone.tex:531-539`) | `integral_toSphere_cexp_neg_mul_inner` | `FourierSlice.lean` |
| Eq. (2.3) (`eq:fs-0`, `cone.tex:584-592`) | `fourierslice_zero` | `FourierSlice.lean` |
| Eq. (2.4) (`eq:aux1`, `cone.tex:662-674`) | `aux1_fourier_bessel_identity` | `Reconstruction.lean` |

## Formalization Notes

Source examined: Markus Haltmeier, *Exact reconstruction formulas for a Radon transform over cones*,
`arXiv:1310.0239v1` (`cone.tex`, submitted 2013-10-01).

### 1. Corollary 1.2(a), Second Display (`cone.tex:313-320`; cf. `cone.tex:798`)

- **Printed statement (`cone.tex:313-320`)**: For $d = 2$, $p \in \mathbb{R}$,
  $f \in C_c^\infty(\mathbb{R} \times (0, \infty))$, and $(x, y) \in \mathbb{R} \times (0, \infty)$,
  the second equation of Corollary 1.2(a) reads
  $$
  f(x, y) = \frac{1}{2\pi} \int_{\mathbb{R}} \bigl(|u - x|^2 + y^2\bigr)^{\frac{p - 1}{2}}
    (\partial_u \mathrm{H}_u \mathcal{R}^{(p)} f)\!\left(x, \arctan\!\left(\frac{|u - x|}{y}\right)\right) \mathrm{d}u,
  $$
  evaluating the first argument of $\partial_u \mathrm{H}_u \mathcal{R}^{(p)} f$ at the fixed
  reconstruction coordinate $x$ instead of the integration variable $u$ (matching a corresponding
  typographical slip at the end of Section 2.3, `cone.tex:798-800`, where $(\mathcal{I}^{(1 - d)}
  \mathcal{R}^{(0)} f)(\mathbf{x}, \arctan(|\mathbf{u} - \mathbf{x}| / y))\,\mathrm{d}\mathbf{x}$ is
  written during the polar substitution $\mathbf{u} = \mathbf{x} + r \mathbf{n}$; contrast the main
  Cartesian formula Eq. (1.4) of Theorem 1.1 at `cone.tex:271` and Corollary 1.2(b) at
  `cone.tex:348`, both of which evaluate the first slot at $\mathbf{u}$).
- **Mathematical discrepancy and Lean counterexample**: Substituting $u = x \pm y \tan\theta$ for
  $\theta \in (0, \pi / 2)$ shows that for every $p \in \mathbb{R}$, every
  $f \in C_c^\infty(\mathbb{R} \times (0, \infty))$, and every $(x, y) \in \mathbb{R} \times
  (0, \infty)$, the printed integrand is genuinely Lebesgue integrable on $\mathbb{R}$, and its
  integral equals
  $$
  \frac{1}{2\pi} \int_{\mathbb{R}} \bigl(|u - x|^2 + y^2\bigr)^{\frac{p - 1}{2}}
    (\partial_u \mathrm{H}_u \mathcal{R}^{(p)} f)\!\left(x, \arctan\!\left(\frac{|u - x|}{y}\right)\right) \mathrm{d}u
  = \frac{y^p}{\pi} \int_0^{\pi/2} \frac{(\partial_u \mathrm{H}_u \mathcal{R}^{(p)} f)(x, \theta)}{\cos(\theta)^{1 + p}} \, \mathrm{d}\theta.
  $$
  For fixed $(p, f, x)$, this expression is a constant multiple of $y^p$, so it cannot agree with a
  smooth compactly supported test function $f \in C_c^\infty(\mathbb{R} \times (0, \infty))$ across
  all $y > 0$ (for instance, when $f(0, 2) = 1$ and $f(0, 4) = 0$). Both Lebesgue integrability of
  the printed integrand and this counterexample on `𝓓(upperHalfSpace 2, ℝ)` are proved in
  `Papers.arxiv_1310_0239.integrable_conicalRadon_fbp2_dim2_printed` and
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp2_dim2_printed_counterexample`
  (`Papers/arxiv_1310_0239/LowDimReconstruction.lean`).
- **Formalization**: Evaluating the first slot of $\partial_u \mathrm{H}_u \mathcal{R}^{(p)} f$ at the
  integration variable $u$,
  $$
  f(x, y) = \frac{1}{2\pi} \int_{\mathbb{R}} \bigl(|u - x|^2 + y^2\bigr)^{\frac{p - 1}{2}}
    (\partial_u \mathrm{H}_u \mathcal{R}^{(p)} f)\!\left(u, \arctan\!\left(\frac{|u - x|}{y}\right)\right) \mathrm{d}u,
  $$
  specializes Theorem 1.1 Eq. (1.4) (`cone.tex:263-274`) at $d = 2$ via $\mathcal{I}^{-1} =
  \partial_u \mathrm{H}_u$, and is proved in
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp2_dim2`
  (`Papers/arxiv_1310_0239/LowDimReconstruction.lean`).

### 2. Theorem 1.3 Domain (`cone.tex:384-397`)

- **Printed domain (`cone.tex:386`)**: Theorem 1.3 writes $(\mathbf{k}, \theta) \in \mathbb{R} \times
  (0, \pi / 2)$, which is a typographical slip for $\mathbf{k} \in \mathbb{R}^{d - 1}$ (matching
  $f \in C_c^\infty(\mathbb{R}^{d - 1} \times (0, \infty))$ and the discussion at `cone.tex:412`).
  Moreover, Eq. (1.5) evaluates the Hankel transform $\mathcal{H}_{(d - 3) / 2}$ at $\lambda =
  |\mathbf{k}| \tan\theta \in (0, \infty)$ (`cone.tex:215`) and multiplies by $|\mathbf{k}|^{(d - 3) / 2}$,
  which is singular at $\mathbf{k} = 0$ for $d = 2$ (compare Eq. (2.2) at `cone.tex:538` and Eq. (2.3)
  for $d = 2$).
- **Formalization**: `Papers.arxiv_1310_0239.fourierslice` (`Papers/arxiv_1310_0239/FourierSlice.lean`)
  quantifies over nonzero `k : EuclideanSpace ℝ (Fin (d - 1))` (`hk : k ≠ 0`) and
  `θ ∈ Ioo (0 : ℝ) (π / 2)`.

### 3. Lemma 2.1 Quantifier Variable (`cone.tex:442-455`)

- **Printed statement (`cone.tex:445`)**: Lemma 2.1 quantifies over $(\mathbf{k}, \theta) \in
  \mathbb{R}^{d - 1} \times (0, \pi / 2)$ while Eq. (2.1) (`cone.tex:448-450`) evaluates at $\mathbf{u}$.
  `Papers.arxiv_1310_0239.conicalRadon_eq_cos_rpow_mul` (`Papers/arxiv_1310_0239/ConicalRadon.lean`)
  quantifies over `u : EuclideanSpace ℝ (Fin (d - 1))` and `θ ∈ Ioo (0 : ℝ) (π / 2)`.

## Source & Attribution

- **Title**: *Exact reconstruction formulas for a Radon transform over cones*
- **Author(s)**: Markus Haltmeier
- **Copyright**: Copyright © 2013 Markus Haltmeier (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1310.0239 (`arXiv:1310.0239`, `arXiv:1310.0239v1`); DOI: https://doi.org/10.1088/0266-5611/30/3/035001; Inverse Probl. 30 (2014) 035001
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
