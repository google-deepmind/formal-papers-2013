# Some Monotonicity Properties of Convex Functions with Applications (`arXiv:1310.6698v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some Monotonicity Properties of Convex Functions with Applications*
- **Authors**: Jamal Rooin and Hossein Dehghan
- **Source**: [https://arxiv.org/abs/1310.6698](https://arxiv.org/abs/1310.6698) (`arXiv:1310.6698v1`, published in *Mediterranean Journal of Mathematics*, DOI: `10.1007/s00009-014-0440-z`)
- **Copyright**: Copyright © 2013 Jamal Rooin and Hossein Dehghan, retained under the source license below.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — canonical URL: <https://creativecommons.org/licenses/by/3.0/>, legal code: <https://creativecommons.org/licenses/by/3.0/legalcode>.
- **Disclaimer of Warranties**: The original paper is provided "as-is" without warranties of any kind; see Sections 5 and 6 of the CC BY 3.0 legal code (<https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-1310.6698/` and `Papers/arxiv-1310.6698.lean`, together with this `README.md`, constitute an AI-generated formalization adapted from the arXiv preprint above, translating its mathematical definitions, statements, and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Jamal Rooin and Hossein Dehghan, *Some Monotonicity Properties of Convex Functions with Applications* (`arXiv:1310.6698v1`). No custom axioms or external `megatheorem`s are used, and no sections or results are omitted. In addition to every theorem, corollary, and remark of Sections 1–3, the closing conjecture of Section 3.3 is proved unconditionally for all real $x > 2$. All public declarations live inside `namespace Papers.arxiv_1310_6698`.

### Highlights

1. **Interlacing-partition inequalities and Riemann-sum monotonicity (Sections 1–2)**:
   - For interlaced partitions $a = x_0 < \cdots < x_n = b$ and $a = y_0 < \cdots < y_{n+1} = b$ with $x_{i-1} \le y_i \le x_i$ and convex $f : [a, b] \to \mathbb{R}$, Theorem 2.1 (`sum_interlaced_le_left`, `sum_interlaced_le_right`, `sum_interlaced_lt_left`, `sum_interlaced_lt_right`) and Remark 2.2 (`sum_interlaced_le_min`) establish two-sided weighted convexity comparisons `(2.1)`–`(2.2)` and `(2.4)`.
   - Specializing to uniform nodes $x_i^{(n)} = a + i\frac{b-a}{n}$ yields Corollary 2.3 (`upperRiemannAvg_succ_le`, `lowerRiemannAvg_le_succ`, `upperRiemannAvg_succ_lt`, `lowerRiemannAvg_lt_succ`): `(2.5)`, i.e. $A_{n+1} \le A_n$ ($n \ge 1$) and $B_n \le B_{n+1}$ ($n \ge 2$) without any monotonicity hypothesis on $f$.
   - Passing to the limit `(2.7)` $\lim_{n \to \infty} A_n = \lim_{n \to \infty} B_n = \int_a^b f(t)\,dt$ (`tendsto_upperRiemannAvg`, `tendsto_lowerRiemannAvg`) gives the refined Hermite–Hadamard inequality `(2.6)` of Corollary 2.4, the logarithmically convex product-root inequalities `(2.8)`–`(2.9)` of Corollary 2.5, and the two-sided refinements and converses `(2.10)`–`(2.11)` for the right and left Riemann sums $S_n$ and $T_n$ in Corollary 2.6 and Remark 2.7.

2. **Normed spaces (Section 3.1)**:
   - Convexity and strict convexity (under `StrictConvexSpace ℝ X` and linear independence of $x, y$) of $t \mapsto \|(1-t)x + ty\|^p$ for $p \ge 1$, together with Theorem 3.1 (`segment_norm_rpow_ratio_le`, `segment_norm_rpow_le_ratio`, `segment_norm_rpow_integral_bounds`, `segment_norm_rpow_hermiteHadamard`, and strict versions).

3. **Power, logarithmic, identric, and binomial inequalities (Section 3.2)**:
   - The binary logarithmic mean `logarithmicMean`, identric mean `identricMean`, and $p$-logarithmic (Stolarsky) mean `pLogMean`, with integral formulas and limit identities $\lim_{p \to 0} L_p(a, b) = I(a, b)$ and $\lim_{p \to -1} L_p(a, b) = L(a, b)$.
   - Theorem 3.2 (strict power-sum and $p$-logarithmic mean bounds `(3.2)`–`(3.3)` for $r > 1$, reversed for $0 < r < 1$ and $r < 0$), Theorem 3.3 (strict product-root and identric mean bounds `(3.4)`–`(3.5)`), Remark 3.4 (i)–(vi) (Alzer–Bennett refinements and converses `(3.6)`–`(3.7)`, power-sum bounds `(3.8)`, $(n!)^{1/n} \ge (n+1)/e$, the $r \to 0$ limit, and Alzer's refinement of the Minc–Sathre inequality `(1.2)`), and Theorem 3.5 (Ky Fan–type identric mean bounds `(3.9)`–`(3.10)`, monotonicity `(3.11)` of $\binom{2m+1}{m}^{1/m}$, $\lim_{m \to \infty} \binom{2m+1}{m}^{1/m} = 4$, and the Rooin–Hassani inequality `(3.12)`).

4. **Trigonometric estimations, rational approximations, and the closing conjecture (Section 3.3)**:
   - Theorem 3.6 (cotangent and sinc inequalities `(3.13)`–`(3.15)` on $(0, \pi/2]$) and Remark 3.7 (telescoping tangent bounds `(3.16)`–`(3.17)`, rational approximations `(3.18)`–`(3.20)` to $\tan(\pi/n)$, $\cos(\pi/n)$, and $\sin(\pi/n)$ for $n \ge 3$, and big-$O$ error bounds).
   - Unconditional proof of the paper's closing conjecture (`tan_pi_div_real_bounds`, `cos_pi_div_real_bounds`, `sin_pi_div_real_bounds`) extending equations `(3.18)`–`(3.20)` from integers $n \ge 3$ to all real $x > 2$.

## Module Structure

| Module | Paper Coverage |
|:--- |:--- |
| `Papers/arxiv_1310_6698/Interlacing.lean` | Section 1 definitions (`unifNode`, $A_n, B_n, S_n, T_n$); Section 2, Theorem 2.1, Remark 2.2, Corollary 2.3 |
| `Papers/arxiv_1310_6698/RiemannConvergence.lean` | Section 2, Corollaries 2.4, 2.5, 2.6, and Remark 2.7 |
| `Papers/arxiv_1310_6698/NormedSpaces.lean` | Section 3.1, segment-norm convexity and Theorem 3.1 |
| `Papers/arxiv_1310_6698/Means.lean` | Section 3.2, unnumbered mean definitions and limit identities (`logarithmicMean`, `identricMean`, `pLogMean`) |
| `Papers/arxiv_1310_6698/PowerMeans.lean` | Section 3.2, Theorems 3.2 and 3.3 |
| `Papers/arxiv_1310_6698/AlzerBinomial.lean` | Section 3.2, Remark 3.4 (i)–(vi) and Theorem 3.5 |
| `Papers/arxiv_1310_6698/Trigonometric.lean` | Section 3.3, Theorem 3.6, Remark 3.7, and proof of the closing Conjecture |
| `Papers/arxiv-1310.6698.lean` | Paper umbrella re-exporting all modules |
