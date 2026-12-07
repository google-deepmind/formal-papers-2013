# A Weyl Creation Algebra Approach to the Riemann Hypothesis (`arXiv:1302.5033v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the rigorously stated definitions, lemma, theorems, and concrete
algebraic computations in George T. Diderrich's preprint
*A Weyl Creation Algebra Approach to the Riemann Hypothesis* (`arXiv:1302.5033v2`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record verified mathematical statement discrepancies identified while formalizing
George T. Diderrich's preprint *A Weyl Creation Algebra Approach to the Riemann Hypothesis*
(`arXiv:1302.5033v2`, compiled source `main.tex`). Each entry cites
the exact compiled source location, states the discrepancy, provides a compiling Lean 4
counterexample on the paper's actual mathematical objects, and points to the sharp repaired
statement.

### 1. Theorem 2 — Interior Pole-Free Index Range (`main.tex`, lines 119–123)

- **Compiled source (`arXiv:1302.5033v2`, Section 1.2, Theorem 2, lines 119–123)**:
  Theorem 2 states that
  $$L_n(s) = \frac{\pi}{\sin(\pi s)} \frac{\eta_n(1 - s)}{n!} \qquad (0 < \mathrm{Re}(s) < n + 1)$$
  extends meromorphically throughout the $s$-plane with possible poles at the integers except for
  the pole-free points at $s = m$ for $0 \le m \le n - 1$.
- **Note**:
  The trivial zeros of $\eta_n$ established in lines 109 and 386–393 are $\eta_n(-k) = 0$ for
  $0 \le k \le n - 1$. Substituting $1 - s = -k$ yields $s = k + 1$, so the sine zeros canceled by
  $\eta_n(1 - s)$ inside the convergence strip $0 < \mathrm{Re}(s) < n + 1$ are $s = m$ for
  $1 \le m \le n$, rather than $0 \le m \le n - 1$. At $m = 0$ (i.e., $s = 0$), the numerator
  evaluates to $\eta_n(1) = \frac{1}{n + 1} \neq 0$, so $s = 0$ is a genuine simple pole of
  $\frac{\pi}{\sin(\pi s)} \frac{\eta_n(1 - s)}{n!}$ for every $n \in \mathbb{N}$ (matching the
  left boundary of the convergence strip $0 < \mathrm{Re}(s) < n + 1$, where the Mellin integral
  diverges). Conversely, $s = n$ is an interior point of $(0, n + 1)$ where $\eta_n(1 - n) = 0$
  (for $n \ge 1$) cancels the sine zero, making $s = n$ removable.
- **Lean counterexample**:
  `Papers.arxiv_1302_5033.hasseLocalEta_one_arg` proves $\eta_n(1) = (n + 1)^{-1}$ for all
  $n \in \mathbb{N}$, and `Papers.arxiv_1302_5033.cyclicMellinMeromorphic_isPoleAt_zero` proves that
  `Papers.arxiv_1302_5033.cyclicMellinMeromorphic n` has a genuine pole (`Complex.IsPoleAt`) at $s = 0$
  for every $n \in \mathbb{N}$.
- **Sharp amended statement**:
  `Papers.arxiv_1302_5033.cyclicMellinMeromorphic_isRemovableSingularityAt_nat` proves that
  `Papers.arxiv_1302_5033.cyclicMellinMeromorphic n` has a removable singularity at every integer
  $s = m$ with $1 \le m \le n$, agreeing near $m$ with the holomorphic Mellin integral
  `Papers.arxiv_1302_5033.cyclicMellinIntegral n`.

### 2. Section 8 — Multiplicative Identity for Step Factors $a_{(m)} = 1 - s/m$ (`main.tex`, line 1224)

- **Compiled source (`arXiv:1302.5033v2`, Section 8, lines 1221–1224)**:
  With $a_{(m)} = 1 - \frac{s}{m}$ for positive integers $m$, line 1224 writes
  $$a_{(m)} a_{(n)} = a_{(n)} + a_{(m)} + (-1) a_{(mn)}.$$
- **Note**:
  Expanding both sides gives
  $$(1 - s/m)(1 - s/n) = 1 - \frac{s}{m} - \frac{s}{n} + \frac{s^2}{mn},$$
  whereas
  $$(1 - s/n) + (1 - s/m) - (1 - s/(mn)) = 1 - \frac{s}{m} - \frac{s}{n} + \frac{s}{mn}.$$
  The two sides differ by $\frac{s^2 - s}{mn}$, which vanishes only for $s \in \{0, 1\}$.
- **Lean counterexample**:
  `Papers.arxiv_1302_5033.one_sub_div_mul_ne_of_half` verifies that at $s = 1/2$, $m = 2$, $n = 2$
  (a point inside the paper's critical strip),
  $(1 - \frac{1/2}{2})(1 - \frac{1/2}{2}) \neq (1 - \frac{1/2}{2}) + (1 - \frac{1/2}{2}) - (1 - \frac{1/2}{4})$.
- **Sharp amended statement**:
  `Papers.arxiv_1302_5033.one_sub_div_mul_identity` proves the exact identity
  $$(1 - s/m)(1 - s/n) = (1 - s/n) + (1 - s/m) - (1 - s/(mn)) + \frac{s^2 - s}{mn}$$
  for all $s \in \mathbb{C}$ and nonzero $m, n \in \mathbb{C}$.

### Formalization Note on Typographical Misprints Corrected Silently by Context

- In Section 8 (line 1222), $b_{(k)} = s/m$ is clearly intended as $b_{(k)} = s/k$ (as used on
  line 1175 and line 1223), formalized in `Papers.arxiv_1302_5033.ringChoose_eq_prod_one_sub_div`.
- In Section 10.1 (lines 1296–1297), the displayed intermediate steps write
  `(1 + s(b - 1))(1 + s(b - 1))` and `1 + s(b - 1) + a(b - 1) + s^2(b - 1)(a - 1)` for
  $b^s a^s$, before line 1298 immediately resumes with the intended expansion
  `1 - 2s + s^2(ba - a - b + 1)` of `(1 + s(b - 1))(1 + s(a - 1))`. This intended expansion is
  formalized in `Papers.arxiv_1302_5033.quadratic_truncation_mod_observer`.

## Source & Attribution

- **Title**: *A Weyl Creation Algebra Approach to the Riemann Hypothesis*
- **Author**: George T. Diderrich
- **Copyright**: Copyright © 2013 George T. Diderrich (retained under the Creative Commons license
  below)
- **Source**: [https://arxiv.org/abs/1302.5033](https://arxiv.org/abs/1302.5033)
  (`arXiv:1302.5033v2`, submitted 2013)
- **License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)),
  provided without warranties (see Section 5 of CC BY 3.0)
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1302_5033/*.lean`)
  and `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement of this adaptation by the original author is implied.

## Scope & Honest Boundary

The source preprint consists of two parts:
1. **Rigorously stated theorems, lemma, definitions, and explicit computations**:
   - **Section 1.1–1.2 & Sections 2–3 (Theorems 1 and 2)**: the harmonic polynomial
     $H^*_n(z) = \prod_{k=1}^n (z^2 + k^2)$, the cyclic polynomial
     $H_n(z) = \prod_{k=0}^n (z + k + 1)$, the approximate alternating zeta function
     $\zeta^{H^*}_n(s) = \sum_{k=1}^n (-1)^{k-1} \binom{2n}{n+k} k^{-s}$, Hasse's local eta
     function $\eta_n(s) = \sum_{k=0}^n (-1)^k \binom{n}{k} (k+1)^{-s}$, their entirety and
     trivial zeros, their Mellin integral representations on the open strips
     $0 < \mathrm{Re}(s) < 2n$ and $0 < \mathrm{Re}(s) < n + 1$, their global meromorphic
     continuations on $\mathbb{C}$ with removable singularities at interior sine zeros, and the
     special cases $(n = 1, s = 1)$ and $n = 0$.
   - **Section 1.3**: Riemann's functional equation in ratio form
     $\zeta(s) / \zeta(1 - s) = (2\pi)^{s - 1} \cdot 2 \sin(\pi s / 2) \Gamma(1 - s)$.
   - **Section 4 (Definitions 1–8, Lemma 1, Theorems 3 and 4) & Section 7.1**: the complex Weyl
     algebra $\Psi = A_1(\mathbb{C})$ and multi-mode Weyl algebra $A(\mathbb{C})_\mathbb{N}$,
     the vacuum left ideal $\ominus = \Psi b$, the algebraic Fock space $\Psi / \Psi b$,
     commutator identities, Fock norms and eigen-energies (Lemma 1), non-degeneracy of the
     algebraic Fock representation without an external metric (Theorem 3), the complex
     Schrödinger wave-mechanics realization on holomorphic functions with the Gaussian vacuum
     $e^{-z^2 / 2}$ (Definition 8), and the complete classification of rest-frame scaling
     transformations $z' = wz$, $p' = w^{-1} p$, $H' = w^{-2} H$, $s' = w^2 s$ (Theorem 4).
   - **Section 8 (Definition 9, Theorem 5) & Section 10.1**: the formal binomial power series
     $(1 + X)^s \in \mathbb{C}\llbracket X \rrbracket$, the quantum coherence functional
     $|\cdot|_q$, absolute convergence and exact boundary evaluation
     $\sum_{k=0}^\infty \binom{s}{k} = 2^s$ for all $\mathrm{Re}(s) > 0$ (strictly generalizing
     Theorem 5 on the Clifford domain $F_a$), the step-factor product formula, and the truncated
     quadratic equilibrium congruence $(1 + s(b - 1))(1 + s(a - 1)) \equiv 1 + 2s(s - 1)
     \pmod{\Psi b + a\Psi}$.
2. **Speculative / heuristic research-program sketches (not formalized)**:
   Sections 5, 6, 7.2, 9, 10 (outside the explicit quadratic calculation in Section 10.1), and 11
   consist of informal analogies and programmatic plans (e.g. "proto-zeros", "micro-quantum arrow
   of time", "squeeze, stretch, tile, and blend" heuristics, and speculative conjectures aimed at
   attacking the Riemann Hypothesis) that do not state or prove formal mathematical theorems.
   These heuristic sketches are intentionally omitted rather than replaced by artificial models.

## Module Map

| Module | Source sections | Main contents |
|:--- |:--- |:--- |
| `Papers.arxiv_1302_5033.HarmonicCyclicEta` | Sec. 1.1–1.2, 2–3 | Polynomials $H^*_n$, $H_n$; entire functions $\zeta^{H^*}_n$, $\eta_n$; trivial zeros of Theorems 1 & 2; exact partial-fraction decompositions of $1 / H^*_n$ and $1 / H_n$; $\eta_n(1) = (n + 1)^{-1}$. |
| `Papers.arxiv_1302_5033.MellinEta` | Sec. 1.2–1.3, 2–3 | Mellin integrals $L^*_n(s)$, $L_n(s)$ on open vertical strips; cleared-denominator and quotient identities (Theorems 1 & 2); special cases $(n = 1, s = 1)$ and $n = 0$; global meromorphicity, removable singularities, and the $s = 0$ pole counterexample for Theorem 2; Riemann functional equation ratio. |
| `Papers.arxiv_1302_5033.WeylOscillator` | Sec. 4, 7.1, 8 | Single- and multi-mode complex Weyl algebras; vacuum left ideal $\Psi b$ and Fock space $\Psi / \Psi b$ (Defs. 1–7); Lemma 1; Theorem 3; complex Schrödinger differential operators and Gaussian vacuum (Def. 8); rest-frame scaling classification and Heisenberg time evolution (Theorem 4); translation invariance $[b - 1, a - 1] = 1$. |
| `Papers.arxiv_1302_5033.BinomialClifford` | Sec. 8, 10.1 | Formal power series $(1 + X)^s$; product factorization of $\binom{s}{k}$ and step-factor identity + counterexample; coherence functional $|\cdot|_q$ (Def. 9); Clifford domain $F_a$; absolute convergence and $\sum_{k=0}^\infty \binom{s}{k} = 2^s$ for $\mathrm{Re}(s) > 0$ (Theorem 5); Section 10.1 quadratic congruence modulo $\Psi b + a\Psi$. |

## Discrepancies Noted

See `## Formalization Notes` for two compiled-source statement discrepancies (the $m = 0$
pole-free index bound in Theorem 2, line 122, and the missing $(s^2 - s)/(mn)$ term in the
step-factor identity on line 1224), each accompanied by a compiling Lean 4 counterexample and a
proved adjusted formulation.
