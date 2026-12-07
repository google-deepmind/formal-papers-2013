# Long Range Order in a Hard Disk Model in Statistical Mechanics (`arXiv:1311.5523v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sections 2–5 of Alexisz Tamás Gaál's paper establishing
uniform finite-volume orientational long-range order and spontaneous breaking of continuous
rotational symmetry in a two-dimensional hard-disk crystal model on the triangular lattice.

## Source & Attribution

- **Title**: Long range order in a hard disk model in statistical mechanics
- **Author**: Alexisz Tamás Gaál
- **Copyright**: Copyright © 2013 Alexisz Tamás Gaál, retained under the Creative Commons
  Attribution 3.0 Unported license.
- **Source**: https://arxiv.org/abs/1311.5523 (`arXiv:1311.5523v1`, dated October 2, 2013;
  published in *Electronic Communications in Probability* 19 (2014), Article 9, DOI:
  `10.1214/ECP.v19-3047`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" basis without
  warranties or conditions of any kind, as set forth in Sections 5–6 of the CC BY 3.0 license
  (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1311_5523/`,
  `Papers/arxiv_1311_5523.lean`, and `README.md` are an AI-generated formalization
  adapted from the source preprint `arXiv:1311.5523v1`, translating its mathematical definitions,
  propositions, lemmas, and proofs into machine-checked Lean 4 code. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Mathematical Scope & Axiom Profile

All definitions, propositions, lemmas, remarks, and theorems in Sections 2–5 of `arXiv:1311.5523v1`
are formalized without `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external axioms:

- **Friesecke–James–Müller $L^2$ geometric rigidity** (`Theorem 5.1`, citing G. Friesecke,
  R. D. James, and S. Müller, *Comm. Pure Appl. Math.* 55 (2002), 1461–1506, Theorem 3.1): proved
  in full under standard Lean axioms as `GeometricRigidity.friesecke_james_mueller_rigidity` in
  `PaperLib.Analysis.Sobolev.FrieseckeJamesMueller` on connected bounded open Lipschitz domains in
  $\mathbb{R}^n$ ($n \ge 2$).
- **Dilation invariance of the rigidity constant** (`Remark 5.2`): proved in
  `PaperLib.Analysis.Sobolev.GeometricRigidity` via Sobolev change of variables on scaled open
  domains.
- **Local equilateral-triangle $\mathrm{SO}(2)$ rigidity** (`Lemma 5.3`, citing F. Theil, *Commun.
  Math. Phys.* 262 (2006), Lemma 4.2): proved in
  `PaperLib.Analysis.Matrix.SpecialOrthogonalDistance` with explicit constant $C = 58$ from the
  closed-form planar $\mathrm{SO}(2)$ distance formula and Cauchy–Green edge reconstruction.
- **Periodic bijectivity, openness, and partition-function bounds** (`Section 3`): global
  bijectivity of the piecewise-affine extension $\hat\omega : \mathbb{R}^2 \to \mathbb{R}^2$ under
  periodic boundary conditions via Brouwer's invariance of domain
  (`PaperLib.Topology.BorsukUlam.InvarianceDomain`), global antilipschitzness and openness of
  $\Omega_{N, l} \subset (\mathbb{R}^2)^{I_N}$, and $0 < (\delta_0 \otimes \lambda^{I_N \setminus
  \{0\}})(\Omega_{N, l}) < \infty$.
- **Gibbs symmetries, first-moment symmetry breaking, and uniform gradient order**
  (`Sections 4–5`): invariance of $P_{N, l}$ under lattice translations $\psi_b$ and lattice
  point-reflection $\phi$, first-moment identity $E_{P_{N, l}}[\omega(x + z) - \omega(x)] = l z$
  (`Proposition 4.2`), global $L^2(U_N)$ side-length deviation estimate (`Lemma 5.4`), Heron area
  Taylor lower bound, topological invariance of $\lambda(\hat\omega(U_N))$, and uniform finite-box
  gradient convergence
  $$\lim_{l \downarrow 1} \sup_{N \ge 1} \sup_{\triangle \in \mathcal{T}_N} E_{P_{N, l}}\bigl[\lVert \nabla\hat\omega(\triangle) - \mathrm{Id}\rVert^2\bigr] = 0$$
  (`Theorem 4.1`).

Qualitative prose remarks about weak subsequential limits as $N \to \infty$ (the motivating
discussion following Theorem 4.1 and Proposition 4.2 in Section 4) are informal commentary in the
source paper rather than numbered formal theorems; all finite-volume Gibbs measures, uniform-in-$N$
estimates, and rotational invariance of $\Omega_\infty$
(`Papers.arxiv_1311_5523.rotate_mem_admissibleConfigs`) are formalized in full.

## Section-to-Module Mapping

| Paper Section | Contents | Lean Module(s) |
|:--- |:--- |:--- |
| Section 2 | Triangular lattice $I = \mathbb{Z} + \tau\mathbb{Z}$, box representatives $I_N$, unit bonds $E$ and $E_N$, open/closed triangles $\triangle_{x, z}$, $\mathcal{T}$ and $\mathcal{T}_N$, convex hull $U_N$, and periodic configurations $\Omega^{\mathrm{per}}_{N, l}$ | `Papers/arxiv_1311_5523/ConfigSpace.lean` |
| Section 3 | Piecewise-affine extension $\hat\omega$, per-triangle Jacobian $\nabla\hat\omega(\triangle)$, admissibility $(\Omega 1)$–$(\Omega 3)$, $\Omega_{N, l}$ and $\Omega_\infty$, bijectivity of $\hat\omega$, openness, $\omega_l(x) = l x$, reference measure $\delta_0 \otimes \lambda^{I_N \setminus \{0\}}$, and finite-volume Gibbs measure $P_{N, l}$ | `Papers/arxiv_1311_5523/PiecewiseAffine.lean`, `Papers/arxiv_1311_5523/AdmissibleOpenness.lean`, `Papers/arxiv_1311_5523/MeasureSymmetry.lean`, `Papers/arxiv_1311_5523/GibbsSymmetryBreaking.lean` |
| Section 4 | Theorem 4.1 (uniform per-triangle gradient convergence as $l \downarrow 1$), $\mathrm{SO}(2)$ invariance of $\Omega_\infty$, translation maps $\psi_b$, and Proposition 4.2 ($E_{P_{N, l}}[\omega(x + z) - \omega(x)] = l z$) | `Papers/arxiv_1311_5523/AdmissibleOpenness.lean`, `Papers/arxiv_1311_5523/MeasureSymmetry.lean`, `Papers/arxiv_1311_5523/GibbsSymmetryBreaking.lean` |
| Section 5 | Theorem 5.1 (Friesecke–James–Müller rigidity), Remark 5.2 (dilation invariance), Lemma 5.3 (equilateral-triangle $\mathrm{SO}(2)$ bound), Lemma 5.4 ($L^2(U_N)$ side-length deviation bound), Heron expansion, topological area invariance, reflection $\phi$, and proof of Theorem 4.1 | `PaperLib/Analysis/Matrix/SpecialOrthogonalDistance.lean`, `PaperLib/Analysis/Sobolev/GeometricRigidity.lean`, `PaperLib/Analysis/Sobolev/FrieseckeJamesMueller.lean`, `Papers/arxiv_1311_5523/HeronBound.lean`, `Papers/arxiv_1311_5523/DeterministicRigidity.lean`, `Papers/arxiv_1311_5523/AdmissibleOpenness.lean`, `Papers/arxiv_1311_5523/GibbsSymmetryBreaking.lean` |
