# Topological Entropy and Stability of Linear Switched Systems (`arXiv:1310.5351`)

Lean 4 formalization of Getachew K. Befekadu,
*A brief remark on the topological entropy for linear switched systems*
(`main.tex`, `arXiv:1310.5351`), verified with zero `sorry`s under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

**Scope and refutation summary**: All definitions and Section 2 results of the paper —
admissible piecewise-constant switching signals, the Carathéodory evolution operator $\Phi(t)$,
Levi–Malcev Lie algebra decompositions $\mathfrak{g} = \mathfrak{m} \oplus \mathfrak{h}$, Lemma 1
(`lem:L1`, `Eq2.5`–`Eq2.8`), $(T, \epsilon)$-spanning sets, minimal spanning cardinality (`Eq2.10`,
Properties (i)–(ii)), and topological entropy (`Eq2.11`, Properties (i)–(ii)) — are formalized and
proved under standard Lean axioms. Section 3's **Proposition 1** (`prop:P1`, `Eq3.1`,
`main.tex:242-251`) and its supporting proof bounds (`Eq3.3`, `main.tex:253-257`; `Eq3.5`,
`main.tex:265-268`) do not hold as stated under all standing and local hypotheses of the paper
and are formally refuted under standard Lean axioms in `Papers/arxiv_1310_5351/MainRefutation.lean`
(with standing-hypothesis non-vacuity verified on both the counterexample system and a genuinely
GUES $2 \times 2$ system). No downstream theorems depend on Proposition 1.

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
G. K. Befekadu, *A brief remark on the topological entropy for linear switched systems*
(`main.tex`, `arXiv:1310.5351`). All disproofs and non-vacuity
witnesses below compile with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### Summary

While Section 2 (`lem:L1` and the properties of `Eq2.10`–`Eq2.11`) is mathematically sound and
formally proved in `Papers/arxiv_1310_5351/LeviAndEntropy.lean`, **Proposition 1** (`prop:P1`,
`main.tex:242-251`) and the two supporting proof estimates (`Eq3.3`, `main.tex:253-257`;
`Eq3.5`, `main.tex:265-268`) do not hold under the paper's standing and local hypotheses. No
subsequent lemmas, propositions, theorems, or corollaries appear after Proposition 1 in
`main.tex`.

### Refuted Statements

#### 1. Proposition 1 (`prop:P1`, `Eq3.1`, `main.tex:242-251`)

- **Compiled claim**: Given matrices $A_p \in \mathbb{R}^{n \times n}$ ($p \in \mathcal{P}$)
  that are Hurwitz stable (`main.tex:166`, footnote 1), a Levi–Malcev decomposition
  $\mathfrak{g} = \mathfrak{m} \oplus \mathfrak{h}$ (`Eq2.2`, `Eq2.5`), a compact subset
  $\mathscr{K} \subset \mathscr{X}$ (where $\mathscr{X}$ is a compact $n$-dimensional $C^\infty$
  manifold, `main.tex:221`), and $h(\mathscr{K}, \Phi_t^{\mathfrak{h}}) < -\bar{\lambda}_p^{\mathfrak{m}}$
  for all $p \in \mathcal{P}$ (`Eq3.1`), the switched linear system $\dot{x}(t) = A_{\sigma(t)} x(t)$
  (`Eq2.3`) is globally uniformly exponentially stable (GUES, `Eq2.9`).
- **Note**: Consider the $2$-mode $2 \times 2$ switched linear system (`Papers.arxiv_1310_5351.ceA`)
  $$A_0 = -\frac{1}{10} I_2 + 3 E_{01} = \begin{pmatrix} -1/10 & 3 \\ 0 & -1/10 \end{pmatrix},
  \qquad
  A_1 = -\frac{1}{10} I_2 - \frac{3}{2} E_{10} = \begin{pmatrix} -1/10 & 0 \\ -3/2 & -1/10 \end{pmatrix}.$$
  1. The two modes are distinct (`ceA 0 ≠ ceA 1`, `Papers.arxiv_1310_5351.ceA_mode_ne`), and
     both $A_0$ and $A_1$ are Hurwitz stable ($\operatorname{tr}(A_p) = -1/5 < 0$,
     $\det(A_p) = 1/100 > 0$; `Papers.arxiv_1310_5351.ceA_isHurwitzStable`).
  2. The generated matrix Lie algebra is all of $\mathfrak{gl}_2(\mathbb{R})$
     (`Papers.arxiv_1310_5351.generatedLieAlgebra_ceA_eq_top`), with nontrivial Levi–Malcev
     decomposition $\mathfrak{gl}_2(\mathbb{R}) = \mathbb{R} I_2 \oplus \mathfrak{sl}_2(\mathbb{R})$
     where $A_p^{\mathfrak{m}} = -\frac{1}{10} I_2$ and $A_0^{\mathfrak{h}} = 3 E_{01}$,
     $A_1^{\mathfrak{h}} = -\frac{3}{2} E_{10}$ (`Papers.arxiv_1310_5351.ceA_isLeviMalcevDecomp`,
     with `Papers.arxiv_1310_5351.ceA_radical_nontrivial` and
     `Papers.arxiv_1310_5351.ceA_semisimple_nontrivial`), giving
     $\bar{\lambda}_p^{\mathfrak{m}} = -\frac{1}{10}$ and $-\bar{\lambda}_p^{\mathfrak{m}} =
     \frac{1}{10} > 0$ (`Papers.arxiv_1310_5351.spectralAbscissa_ceAm`).
  3. Taking the compact connected closed unit disk $\mathscr{X} = \overline{B(0, 1)} \subset
     \mathbb{R}^2$ (a compact connected $2$-dimensional real-analytic / $C^\infty$ manifold with
     boundary smoothly embedded in $\mathbb{R}^2$ and having nonempty interior:
     `Papers.arxiv_1310_5351.instChartedSpaceCeUnitBall`,
     `Papers.arxiv_1310_5351.ceUnitBall_isManifold`,
     `Papers.arxiv_1310_5351.ceUnitBall_contMDiff_subtypeVal`,
     `Papers.arxiv_1310_5351.ceUnitBall_isConnected`,
     `Papers.arxiv_1310_5351.ceUnitBall_interior_nonempty`) and $\mathscr{K} = \overline{B(0, 1)}$
     under constant switching $\sigma \equiv 0$, we have $\Phi^{\mathfrak{h}}(t) = I_2 + 3 t E_{01}$,
     which grows linearly in $t$, so $h(\overline{B(0, 1)}, \Phi_t^{\mathfrak{h}}) = 0 < \frac{1}{10}
     = -\bar{\lambda}_p^{\mathfrak{m}}$
     (`Papers.arxiv_1310_5351.topologicalEntropy_ceA_const0_unitBall`). Moreover, on
     $\mathscr{K} = \{0\} \subset \overline{B(0, 1)}$,
     $h(\{0\}, \Phi_t^{\mathfrak{h}}) = 0 < \frac{1}{10}$ holds simultaneously for **every**
     admissible switching signal $\sigma$ (`Papers.arxiv_1310_5351.topologicalEntropy_singleton_zero`).
  4. Nevertheless, `ceA` is **not** GUES (`Papers.arxiv_1310_5351.not_isGUES_ceA`): under
     the period-$2$ admissible switching signal $\sigma$ alternating between mode $0$ on $[2k, 2k+1)$
     and mode $1$ on $[2k+1, 2k+2)$ (`Papers.arxiv_1310_5351.ceSwitch`), the period-$2$
     monodromy matrix is
     $$e^{A_1} e^{A_0} = e^{-1/5} \begin{pmatrix} 1 & 0 \\ -3/2 & 1 \end{pmatrix}
     \begin{pmatrix} 1 & 3 \\ 0 & 1 \end{pmatrix}
     = e^{-1/5} \begin{pmatrix} 1 & 3 \\ -3/2 & -7/2 \end{pmatrix},$$
     for which $(1, -1)^T$ is an eigenvector with eigenvalue $-2 e^{-1/5}$ satisfying
     $|-2 e^{-1/5}| > 1$ (since $e^{1/5} < 2$), producing unbounded exponential growth along
     $t = 2k$.
- **Lean declarations**:
  - `Papers.arxiv_1310_5351.exists_switchedSystem_nonVacuity` (verifies joint satisfiability of
    all standing and local hypotheses of Proposition 1 on `(ceA, ceUnitBall)`, and exhibits a
    genuine $2 \times 2$ Hurwitz-stable GUES system with distinct modes)
  - `Papers.arxiv_1310_5351.proposition1_literal_refuted`
  - `Papers.arxiv_1310_5351.not_proposition1_literal`
  - `Papers.arxiv_1310_5351.proposition1_forall_switching_refuted`
  - `Papers.arxiv_1310_5351.not_proposition1_forall_switching`
- **Irreparability note**: Two structural issues prevent a minor repair within the hypotheses of
  `prop:P1`: (a) GUES quantifies over *all* admissible switching signals $\sigma$, whereas (`Eq3.1`)
  constrains $h(\mathscr{K}, \Phi_t^{\mathfrak{h}})$ only for one $\sigma$ (and even on $\mathscr{K}
  = \{0\}$ vanishes for every $\sigma$); and (b) when the semisimple subalgebra $\mathfrak{h}$ is
  non-compact (such as $\mathfrak{sl}_2(\mathbb{R})$), switching among its elements can generate
  exponential divergence exceeding any fixed $-\bar{\lambda}_p^{\mathfrak{m}} > 0$ even when each
  individual mode matrix is Hurwitz stable.

#### 2. Intermediate Lyapunov Criterion (`Eq3.5`, `main.tex:259-272`)

- **Compiled claim**: Under the characteristic Lyapunov determinant exponent (`Eq3.4`)
  $${\lambda_p^{\mathfrak{h}}}^* = \limsup_{t \to \infty} \frac{1}{t} \log \bigl|\det(\Phi^{\mathfrak{h}}(t))\bigr|,$$
  the inequality $\bar{\lambda}_p^{\mathfrak{m}} + {\lambda_p^{\mathfrak{h}}}^* < 0$ for all
  $p \in \mathcal{P}$ (`Eq3.5`) implies that the switched system (`Eq2.3`) is GUES. (The proof also
  treats ${\lambda_p^{\mathfrak{h}}}^*$ as a lower bound for $h(\mathscr{K}, \Phi_t^{\mathfrak{h}})$.)
- **Note**: Because $\mathfrak{h}$ is a semisimple Lie subalgebra of $\mathfrak{gl}_n(\mathbb{R})$,
  it coincides with its own derived ideal $[\mathfrak{h}, \mathfrak{h}] = \mathfrak{h}$, so every
  element $A_p^{\mathfrak{h}} \in \mathfrak{h}$ satisfies $\operatorname{tr}(A_p^{\mathfrak{h}}) = 0$
  (`Papers.arxiv_1310_5351.trace_eq_zero_of_leviMalcev`). By the Liouville–Jacobi identity,
  $\det(\Phi^{\mathfrak{h}}(t)) = \exp\!\bigl(\int_0^t \operatorname{tr}(A_{\sigma(s)}^{\mathfrak{h}})\,ds\bigr) = 1$
  for every admissible switching signal $\sigma$ and all $t \ge 0$
  (`Papers.arxiv_1310_5351.det_evolOp_semisimple_eq_one`), whence
  ${\lambda_p^{\mathfrak{h}}}^* = 0$ identically (`Papers.arxiv_1310_5351.charLyapunovExp_semisimple_eq_zero`).
  Thus (`Eq3.5`) reduces to $\bar{\lambda}_p^{\mathfrak{m}} < 0$, which already holds on `ceA`
  despite `¬ IsGUES ceA`.
- **Lean declaration**: `Papers.arxiv_1310_5351.eq_3_5_refuted`.

#### 3. Radical Norm Bound (`Eq3.3`, `main.tex:253-257`)

- **Compiled claim**: Any $\mathfrak{m}$-valued solution $x_{\mathfrak{m}}(t)$ corresponding to
  $\Phi^{\mathfrak{m}}(t)$ satisfies $|x_{\mathfrak{m}}(t)| \le \exp(\bar{\lambda}_p^{\mathfrak{m}} t)
  |x_{\mathfrak{m}}(0)|$ for all $t \in (0, T]$ and $p \in \mathcal{P}$.
- **Note**: Even for a single Hurwitz-stable defective matrix $B_0 = -I_2 + 10 E_{01}$ (with
  solvable $1$-dimensional Lie algebra, $B^{\mathfrak{m}} = B_0$, $B^{\mathfrak{h}} = 0$, and
  $\bar{\lambda}_0^{\mathfrak{m}} = -1$), the trajectory from $x_0 = e_1$ satisfies
  $\|\Phi^{\mathfrak{m}}(t) e_1\|_2 = e^{-t} \sqrt{1 + 100 t^2} > e^{-t} \|e_1\|_2$ for all
  $t > 0$. In general, non-normal generators require a transient prefactor $M \ge 1$ even in the
  autonomous case, and time-varying conjugation $(\Phi^{\mathfrak{h}}(t))^{-1} A_{\sigma(t)}^{\mathfrak{m}}
  \Phi^{\mathfrak{h}}(t)$ in (`Eq2.7`) need not share uniform norm decay rates with $A_p^{\mathfrak{m}}$.
- **Lean declaration**: `Papers.arxiv_1310_5351.eq_3_3_refuted`.

#### 4. Minor Cross-Reference Note (`main.tex:253`)

- At `main.tex:253`, the proof of Proposition 1 writes "Note that if the evolution operator $\Phi(t)$
  in (2.2) admits a decomposition of the form in (2.5)", whereas $\Phi(t)$ and
  its ODE are defined in (`Eq2.3`)–(`Eq2.4`) and (`Eq2.2`) is the matrix splitting $A_p = A_p^{\mathfrak{m}}
  + A_p^{\mathfrak{h}}$.

## Source & Attribution

- **Title**: *A brief remark on the topological entropy for linear switched systems*
- **Author(s)**: Getachew K. Befekadu
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1310.5351 (`arXiv:1310.5351`); arXiv math.DS (2013)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Proposition 1** (`prop:P1`, `main.tex:242-251`, `arXiv:1310.5351`) — refuted under all standing
  and local hypotheses of the paper (distinct Hurwitz-stable mode matrices $A_p$, a
  Levi–Malcev splitting $\mathfrak{g} = \mathfrak{m} \oplus \mathfrak{h}$ with nontrivial
  radical $\mathfrak{m}$ and nontrivial semisimple complement $\mathfrak{h}$, a compact connected
  $n$-dimensional $C^\infty$ manifold $\mathscr{X}$ smoothly embedded in $\mathbb{R}^n$ with
  nonempty interior, a nonempty compact subset $\mathscr{K} \subseteq \mathscr{X}$ [with nonempty
  interior in `proposition1_literal_refuted`], admissible switching $\sigma$, and `Eq3.1`) by
  `Papers.arxiv_1310_5351.proposition1_literal_refuted`,
  `Papers.arxiv_1310_5351.not_proposition1_literal`,
  `Papers.arxiv_1310_5351.proposition1_forall_switching_refuted`, and
  `Papers.arxiv_1310_5351.not_proposition1_forall_switching`, with joint hypothesis non-vacuity
  and a distinct-mode GUES $2 \times 2$ witness checked by
  `Papers.arxiv_1310_5351.exists_switchedSystem_nonVacuity`. See
  `## Formalization Notes`.
- **Supporting estimates (`Eq3.5`) and (`Eq3.3`)** (`main.tex:253-272`, `arXiv:1310.5351`) — refuted
  under standard Lean axioms by `Papers.arxiv_1310_5351.eq_3_5_refuted` (on distinct Hurwitz
  modes with nontrivial Levi–Malcev factors, showing ${\lambda_p^{\mathfrak{h}}}^* = 0$ identically
  for semisimple $\mathfrak{h}$ so `ceA` remains non-GUES despite
  $\bar{\lambda}_p^{\mathfrak{m}} + {\lambda_p^{\mathfrak{h}}}^* = -1/10 < 0$) and
  `Papers.arxiv_1310_5351.eq_3_3_refuted` (exhibiting transient growth exceeding
  $e^{\bar{\lambda}_p^{\mathfrak{m}} t} \lVert x_0 \rVert$ for all $t > 0$ on a Hurwitz-stable
  Jordan block). See `## Formalization Notes`.
Downstream results not formalized (depend on refuted `prop:P1`): None (no compiled theorems,
propositions, lemmas, or corollaries appear after `prop:P1` in
`main.tex`).

## Module Architecture

- `Papers/arxiv_1310_5351.lean`: top-level umbrella re-exporting all modules in
  `Papers.arxiv_1310_5351`.
- `Papers/arxiv_1310_5351/Defs.lean`: admissible piecewise-constant switching signals
  (`IsAdmissibleSwitching`), Carathéodory evolution operators (`evolOp`, `evolOpM`) built on
  `TauCeti.dysonSeriesLeft` and `PeanoBaker.IsBoundedIntegrableOn`, generated matrix Lie algebra
  (`generatedLieAlgebra`), Levi–Malcev decomposition (`IsLeviMalcevDecomp`,
  `exists_leviMalcevDecomp` via `TauCeti.exists_leviComplement`), GUES (`IsGUES`),
  $(T, \epsilon)$-spanning sets (`IsSpanningSet`), minimal spanning cardinality
  (`spanningMincard`), topological entropy (`topologicalEntropy`, with `0 ↦ ⊥` via `enatLogDiv`),
  and guarded characteristic Lyapunov determinant exponent (`charLyapunovExp`).
- `Papers/arxiv_1310_5351/LeviAndEntropy.lean`: proof of Lemma 1 (`lem:L1`,
  `evolOp_eq_mul_leviMalcev` and `hasDerivAt_leviMalcev_prod_of_eventuallyEq_const`), semisimple
  trace vanishing (`trace_eq_zero_of_leviMalcev`, `det_evolOp_semisimple_eq_one`,
  `charLyapunovExp_semisimple_eq_zero`), and Properties (i)–(ii) of `spanningMincard` and
  `topologicalEntropy` (`spanningMincard_lt_top`, `spanningMincard_antitone_eps`,
  `tendsto_entropyAtScale`, `topologicalEntropy_nonneg` for nonempty `K`, `topologicalEntropy_empty`
  equal to `⊥`, `topologicalEntropy_biUnion`, `topologicalEntropy_iUnion_fin`).
- `Papers/arxiv_1310_5351/Counterexample.lean`: concrete $2 \times 2$ Hurwitz-stable switched
  system (`ceA`, `ceAm`, `ceAh`) with distinct modes (`ceA_mode_ne`) generating
  $\mathfrak{gl}_2(\mathbb{R})$ with nontrivial Levi–Malcev splitting
  $\mathbb{R} I_2 \oplus \mathfrak{sl}_2(\mathbb{R})$ (`ceA_radical_nontrivial`,
  `ceA_semisimple_nontrivial`), the compact connected $2$-dimensional $C^\infty$/real-analytic
  manifold with boundary `ceUnitBall` (via `TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic`),
  vanishing topological entropy on $\overline{B(0, 1)}$ and $\{0\}$, and explicit period-$2$
  Floquet divergence (`not_isGUES_ceA`).
- `Papers/arxiv_1310_5351/MainRefutation.lean`: standing-hypothesis non-vacuity witness
  (`exists_switchedSystem_nonVacuity`, including a distinct-mode GUES witness) and
  standard-Lean-axioms refutations of `prop:P1`, (`Eq3.5`), and (`Eq3.3`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_1310_5351.*`) | Status |
|:--- |:--- |:--- |
| `Eq2.1` (`main.tex:154`) | `generatedLieAlgebra` | Formalized |
| `Eq2.2` (`main.tex:156-160`) | `IsLeviMalcevDecomp`, `exists_leviMalcevDecomp` | Formalized |
| `Eq2.3`–`Eq2.4` (`main.tex:164-173`) | `IsAdmissibleSwitching`, `evolOp` | Formalized |
| `lem:L1`, `Eq2.5`–`Eq2.8` (`main.tex:176-201`) | `evolOpM`, `hasDerivAt_leviMalcev_prod_of_eventuallyEq_const`, `evolOp_eq_mul_leviMalcev` | Proved |
| Definition 1, `Eq2.9` (`main.tex:205-210`) | `IsGUES` | Formalized |
| Definition 2, `Eq2.10` (i)–(ii) (`main.tex:214-225`) | `IsSpanningSet`, `isSpanningSet_iff_sSup`, `spanningMincard`, `spanningMincard_lt_top`, `spanningMincard_antitone_eps` | Proved |
| Definition 3, `Eq2.11` (i)–(ii) (`main.tex:227-237`) | `topologicalEntropy`, `tendsto_entropyAtScale`, `topologicalEntropy_nonneg`, `topologicalEntropy_empty`, `topologicalEntropy_biUnion`, `topologicalEntropy_iUnion_fin` | Proved |
| `Eq3.2` (`main.tex:249`) | `Matrix.spectralAbscissa` | Reused from `PaperLib` |
| `Eq3.4` (`main.tex:261`) | `charLyapunovExp`, `charLyapunovExp_semisimple_eq_zero` | Proved equal to `0` |
| `prop:P1`, `Eq3.1` (`main.tex:242-251`) | `proposition1_literal_refuted`, `not_proposition1_literal`, `proposition1_forall_switching_refuted`, `not_proposition1_forall_switching` | Refuted (`## Formalization Notes`) |
| `Eq3.5` (`main.tex:265-268`) | `eq_3_5_refuted` | Refuted (`## Formalization Notes`) |
| `Eq3.3` (`main.tex:253-257`) | `eq_3_3_refuted` | Refuted (`## Formalization Notes`) |

## Verification

Verified on the frozen `HEAD` commit via scoped `lake build`,
`lake exe runLinter --no-build`,
`lake exe module-system Papers.arxiv_1310_5351`,
`lake exe axioms --module Papers.arxiv_1310_5351`, and static hygiene checks under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
