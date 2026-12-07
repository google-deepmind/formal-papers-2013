# Formalization of `arXiv:1305.7198v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yong Luo, *"Weakly convex biharmonic hypersurfaces in nonpositive curvature space forms are minimal"* (`arXiv:1305.7198v2`, published at DOI [`10.1007/s00025-013-0328-4`](https://doi.org/10.1007/s00025-013-0328-4)), under `namespace Papers.arxiv_1305_7198`.

All definitions, equations, intermediate steps, and main rigidity theorems from `main.tex` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or open-conjecture assumptions.

## Source & Attribution

- **Title**: *Weakly convex biharmonic hypersurfaces in nonpositive curvature space forms are minimal*
- **Author(s)**: Yong Luo
- **Copyright**: Copyright © 2013 Yong Luo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1305.7198 (`arXiv:1305.7198v2`); DOI: https://doi.org/10.1007/s00025-013-0328-4; Published (math.DG, DOI 10.1007/s00025-013-0328-4)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: `arXiv:1305.7198v2`, submitted `2013-05-30`.)*

## Module Map

- `Papers/arxiv_1305_7198.lean` — Top-level umbrella re-exporting all formalization modules.
- `Papers/arxiv_1305_7198/Defs.lean` — Weak convexity (`IsWeaklyConvexAt`, `IsWeaklyConvexHypersurface`), principal-curvature equivalence (`isWeaklyConvexAt_iff_nonneg_eigenvalues`), normal-connection metric compatibility, the non-minimal locus `nonMinimalLocus`, and the mean-curvature biharmonic equation.
- `Papers/arxiv_1305_7198/SpaceFormEquations.lean` — Codazzi trace identities and the tangential–normal biharmonic equations in space forms of constant sectional curvature `c` and flat spaces, together with the normal and pullback Bochner identities for `Δ ‖V‖²`.
- `Papers/arxiv_1305_7198/WeaklyConvexRigidity.lean` — Step 1 (`mfderiv_meanCurvatureNorm_eq_zero`, `meanCurvatureNorm_eq_const_on_connectedComponentIn`), Step 2 / Theorem 1, Theorem 2 (`\label{thm2}`, including Euclidean and hyperbolic upper-half-space specializations), and concrete witnesses.

## Source Correspondence

| Compiled Source (`main.tex`) | Lean Declaration (`Papers.arxiv_1305_7198.*`) |
|:--- |:--- |
| Weakly convex hypersurface (Abstract, §1) | `IsWeaklyConvexAt`, `IsWeaklyConvexHypersurface`, `isWeaklyConvexAt_iff_nonneg_eigenvalues` |
| Equation `(1.3)` / `\label{equ3}`, Biharmonic submanifold (§1) | `isBiharmonicMapAt_iff_pullbackRoughLaplacian_eq_mapCurvatureOperator`, `isBiharmonicMapAt_iff_neg_pullbackRoughLaplacian_eq_sum_curvatureTensor`, `TauCeti.Manifold.IsBiharmonicMap` |
| Non-minimal locus `B = {p ∈ M : H(p) > 0}` (§3) | `nonMinimalLocus`, `isOpen_nonMinimalLocus`, `nonneg_inner_secondFundamentalForm_unitMeanCurvatureNormal` |
| Equations `(3.1)`–`(3.2)` / `\label{equ1}`, `\label{equ2}` (§3) | `isBiharmonicMapAt_iff_euclidean_equations` |
| Equations `\label{equ4}`, `\label{equ5}` (§3) | `isBiharmonicMapAt_iff_spaceForm_equations` |
| Step 1: `∇ H = 0` and `H` constant on components `B₁` of `B` (§3) | `mfderiv_meanCurvatureNorm_eq_zero`, `mgradient_meanCurvatureNorm_eq_zero`, `meanCurvatureNorm_eq_const_on_connectedComponentIn` |
| Equation `\label{eq1}`: `Δ ‖\vec{H}‖²(p) = 0` on `B` (§3) | `laplaceBeltrami_norm_sq_meanCurvature_eq_zero` |
| Inequality `\label{ine2}`: `2m ‖\vec{H}‖⁴ ≤ Δ ‖\vec{H}‖²` (`c = 0`, §3) | `laplaceBeltrami_norm_sq_meanCurvature_ge_of_flat` |
| Theorem 1 / `\label{thm}` (`M^m ↪ ℝ^{m+1}` and `c = 0` space forms, §1 & §3) | `weaklyConvex_biharmonic_spaceForm_zero_isMinimal`, `weaklyConvex_biharmonic_euclidean_isMinimal` |
| Theorem 2 / `\label{thm2}` (`M^m ↪ N^{m+1}(c)` with `c ≤ 0`, §1 & §3) | `pullbackCovDeriv_meanCurvature_eq_zero_of_nonpos`, `weaklyConvex_biharmonic_spaceForm_nonpos_isMinimal`, `weaklyConvex_biharmonic_spaceForm_nonpos_isHarmonicMap`, `weaklyConvex_biharmonic_hyperbolicModel_isMinimal` |
| Non-vacuity and curved non-biharmonic examples | `flatHyperplane_weaklyConvex_biharmonic_isMinimal`, `roundSphere_weaklyConvex_not_biharmonic` |
