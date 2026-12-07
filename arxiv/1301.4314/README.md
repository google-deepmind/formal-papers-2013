# Perturbation Analysis for the Generalized Inverses with Prescribed Idempotents in Banach Algebras (`arXiv:1301.4314v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jianbing Cao and Yifeng Xue, *Perturbation analysis for the
generalized inverses with prescribed idempotents in Banach algebras* (`arXiv:1301.4314v1`), proved
under standard Lean axioms on `Mathlib` and `PaperLib`. All declarations are scoped inside
`namespace Papers.arxiv_1301_4314`.

## Formalization Notes

All results from Jianbing Cao and Yifeng Xue, *Perturbation analysis for the generalized inverses
with prescribed idempotents in Banach algebras* (`arXiv:1301.4314v1`,
`main.tex`) hold as stated across Sections 1–4, with one statement
discrepancy in the range/kernel hypotheses on the auxiliary element $v$ in Theorem 4.6(2).

### 1. Range and Kernel Hypotheses on $v$ in Theorem 4.6(2) (`main.tex`, lines 584–588, `arXiv:1301.4314v1`)

- **Source location**: Section 4, Theorem 4.6(2) (`main.tex` lines 584–588; compare line 621 in
  the proof and the analogous Corollary 4.11(2), line 773) in `arXiv:1301.4314v1`.
- **Note**: In Theorem 4.6(2), the hypotheses on $w, v \in \mathscr{A}$ are printed
  as
  $$R_r(w) = R_r(p), \quad K_r(w) = K_r(v) = R_r(q), \quad R_r(v) = R_r(q'),$$
  for the representation
  $$a^{(2, l)}_{p, q'} = a^{(2, l)}_{p, q} + a^{(2, l)}_{p, q} (a v)^{(1, 5)} a (v - w)(1 - a a^{(2, l)}_{p, q}).$$
  Under $K_r(w) = K_r(v) = R_r(q)$, since $R_r(1 - a a^{(2, l)}_{p, q}) = K_r(a^{(2, l)}_{p, q}) =
  R_r(q)$, both $v$ and $w$ annihilate $1 - a a^{(2, l)}_{p, q}$ on the left, so
  $(v - w)(1 - a a^{(2, l)}_{p, q}) = 0$ identically and the right-hand side collapses to
  $a^{(2, l)}_{p, q}$ even when $a^{(2, l)}_{p, q'} \neq a^{(2, l)}_{p, q}$. Consistent with the
  first sentence of the proof of (2) (`main.tex` line 621), which invokes Lemma 4.5 to write
  $a^{(2, l)}_{p, q'} = (v a)^{(1, 5)} v = v (a v)^{(1, 5)}$, and with Corollary 4.11(2)
  (`main.tex` line 773, where $v a = p$ and $a v = 1 - q'$), the intended conditions on $v$ are
  $$R_r(v) = R_r(p) \quad \text{and} \quad K_r(v) = R_r(q').$$
- **Lean counterexample and amended statement**:
  - `Papers.arxiv_1301_4314.Ring.exists_pqlOuterInverse_ne_of_swapped_rightRange_rightKer`
    (`Papers/arxiv_1301_4314/IdempotentPerturbation.lean`) constructs concrete operators
    $a = I$, $p = E_{11}$, $q = E_{22}$, $q' = E_{22} + \frac{1}{10} E_{12}$, $w = E_{11}$, and
    $v = \frac{1}{10} E_{11} + E_{21}$ in the unital complex Banach algebra
    $\mathcal{B}(\mathbb{C}^2)$ (`EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)`)
    satisfying all standing and local assumptions of Theorem 4.6 and the printed conditions
    $R_r(w) = R_r(p)$, $K_r(w) = K_r(v) = R_r(q)$, $R_r(v) = R_r(q')$, and existence of
    $(a v)^{(1, 5)}$, for which $a^{(2, l)}_{p, q'} = E_{11} - \frac{1}{10} E_{12}$ differs from the
    right-hand side $E_{11}$.
  - `Papers.arxiv_1301_4314.Ring.HasPQLOuterInverse.pqlOuterInverse_right_eq_add_oneFiveInverse`
    (`Papers/arxiv_1301_4314/IdempotentPerturbation.lean`) proves the update formula under
    $R_r(w) = R_r(p)$, $K_r(w) = R_r(q)$, $R_r(v) = R_r(p)$, and $K_r(v) = R_r(q')$.

### 2. Harmless Proof-Step Typographical Notes (`arXiv:1301.4314v1`)

For traceability between the LaTeX proofs and the Lean formalization, we note two minor subscripts
inside proof paragraphs whose surrounding theorem statements are unaffected:

- `main.tex:598` (proof of Theorem 4.6): writes "$a^{(1,2)}_{p,\,q'}$ exists" at the end of the
  introductory existence paragraph where Theorem 4.6 (`main.tex:579`) and part (1)
  (`main.tex:600`) state and use "$a^{(2,l)}_{p,\,q'}$ exists".
- `main.tex:672–675` (proof of Theorem 4.7): prints $\|a^{(2,l)}_{p',\,q}\|$ in place of
  $\|a^{(2,l)}_{p,\,q}\|$ on three intermediate display lines before simplifying to the stated
  factor $\|a^{(2,l)}_{p,\,q}\|$ on line 676
  (`Papers.arxiv_1301_4314.Ring.HasPQLOuterInverse.perturbation_both`).

## Source & Attribution

- **Title**: *Perturbation analysis for the generalized inverses with prescribed idempotents in
  Banach algebras*
- **Authors**: Jianbing Cao and Yifeng Xue
- **Copyright**: Copyright © 2013 Jianbing Cao and Yifeng Xue (retained under CC BY 3.0)
- **Source**: <https://arxiv.org/abs/1301.4314>, formalized from version `arXiv:1301.4314v1`
  (`2013-01-18`, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  <https://creativecommons.org/licenses/by/3.0/> (full legal code:
  <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: The original paper is provided "as-is" without representations or
  warranties of any kind, as set forth in Sections 5–6 of CC BY 3.0
  (<https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1301_4314.lean` and
  `Papers/arxiv_1301_4314/`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint `arXiv:1301.4314v1`, translating its
  mathematical definitions, theorems, and proofs into Lean 4. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized results**: Covers every definition, lemma, proposition, theorem, and corollary in
  Sections 1–4 of `arXiv:1301.4314v1`:
  - **Sections 1–2**: Right and left multiplier kernels and ranges $K_r(a)$, $R_r(a)$, $K_l(a)$,
    $R_l(a)$; prescribed-idempotent generalized inverses $a^{(2)}_{p, q}$, $a^{(1, 2)}_{p, q}$,
    $a^{(2, l)}_{p, q}$, and $a^{(l)}_{p, q}$ with unconditional uniqueness and subsumption; the
    six-way and three-way `List.TFAE` existence characterizations (Lemmas 2.2 and 2.3); monoid
    $(1, 5)$-inverses and group-inverse bridges; the generalized condition number
    $\kappa = \|a\| \|a^{(2, l)}_{p, q}\|$; and Kato's directed and symmetric subspace gaps
    $\delta(M, N)$ and $\hat{\delta}(M, N)$ on normed spaces (Proposition 2.4).
  - **Section 3**: Jacobson one-sided and two-sided invertibility transfer for $1 + a b$ and
    $1 + b a$ (Lemma 3.1); dual left-multiplier `List.TFAE` characterizations of $a^{(2, l)}_{p, q}$
    (Proposition 3.3); three-way invertibility equivalence and explicit formulas for
    $(a + \delta a)^{(2, l)}_{p, q}$ (Lemma 3.2 and Theorem 3.4); stable perturbation criteria and
    mapped-subspace equivalences for $(a + \delta a)^{(l)}_{p, q}$ (Lemma 3.5, Theorem 3.6,
    Corollary 3.7, and Theorem 3.8); directed-gap stability criteria (Lemma 3.9 and Corollary 3.10);
    and perturbation characterizations for $(a + \delta a)^{(2)}_{p, q}$ (Theorem 3.11 and
    Corollary 3.12).
  - **Section 4**: Banach-space projection-gap complementation $X = N \dotplus \ker(P)$ when
    $\hat{\delta}(N, \mathrm{ran}(P)) < (1 + \|P\|)^{-1}$ and its Banach-algebra specialization
    (Lemma 4.1); idempotent range-gap bound $\hat{\delta}(R_r(p), R_r(q)) \le \|p - q\|$
    (Lemma 4.2); range-gap, closedness, and injectivity under left-idempotent perturbations
    (Lemma 4.3); perturbation bounds for $a^{(2, l)}_{p', q}$, $a^{(2, l)}_{p, q'}$,
    $a^{(2, l)}_{p', q'}$, and $(a + \delta a)^{(2, l)}_{p', q'}$ (Theorems 4.4, 4.6, 4.7, and 4.8);
    $(1, 5)$-inverse, inner-inverse, and group-inverse representations and rank-update identities
    (Lemmas 4.5 and 4.10, Theorem 4.6(2), and Corollaries 4.9, 4.11, and 4.12; see
    `## Formalization Notes` for the repaired range/kernel hypothesis on $v$ in Theorem 4.6(2)); and
    concrete non-degenerate witnesses on the infinite-dimensional noncommutative Banach algebra
    $\mathcal{B}(\ell^2(\mathbb{N}; \mathbb{C}))$.

## Section-to-Module Mapping

- Umbrella module: [`Papers/arxiv_1301_4314.lean`](Papers/arxiv_1301_4314/)
  (`Papers.arxiv_1301_4314`)
- Root namespace: `Papers.arxiv_1301_4314` (all declarations below live under this prefix)
- Source notes and formalization notes: `## Formalization Notes`

| Module | Source section (`main.tex`, `arXiv:1301.4314v1`) | Key Lean declarations (under `Papers.arxiv_1301_4314`) |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_1301_4314/Preliminaries.lean) | Section 1 (Definition 1.1), Section 2 (Lemmas 2.1–2.3, Proposition 2.4), Section 4 ($\kappa$, $(1,5)$-inverse) | `Ring.rightKer`, `Ring.rightRange`, `Ring.leftKer`, `Ring.leftRange`, `Ring.IsPQOuterInverse`, `Ring.IsPQGenInverse`, `Ring.IsPQLOuterInverse`, `Ring.IsPQLGenInverse`, `Ring.IsOneFiveInverse`, `Ring.pqlConditionNumber`, `Ring.hasPQLOuterInverse_tfae`, `Ring.hasPQLGenInverse_tfae`, `Submodule.directedGap`, `Submodule.subspaceGap` |
| [`StablePerturbation.lean`](Papers/arxiv_1301_4314/StablePerturbation.lean) | Section 3 (Lemmas 3.1–3.2, 3.5, 3.9; Proposition 3.3; Theorems 3.4, 3.6, 3.8, 3.11; Corollaries 3.7, 3.10, 3.12) | `Ring.IsStablePerturbation`, `Ring.exists_left_inv_one_add_mul_of_exists_left_inv`, `Ring.hasPQLOuterInverse_dual_tfae`, `Ring.hasPQLOuterInverse_add_tfae`, `Ring.HasPQLOuterInverse.pqlOuterInverse_add_eq`, `Ring.stablePerturbation_pqlGenInverse_tfae`, `Ring.stablePerturbation_mapped_ker_range_tfae`, `Ring.HasPQLGenInverse.isUnit_and_rightRange_and_hasPQLGenInverse_add_iff`, `Ring.HasPQLGenInverse.hasPQLGenInverse_add_of_or`, `Ring.hasPQOuterInverse_add_tfae`, `Ring.HasPQOuterInverse.hasPQOuterInverse_add_of_perturbation_peirce` |
| [`IdempotentPerturbation.lean`](Papers/arxiv_1301_4314/IdempotentPerturbation.lean) | Section 4 (Lemmas 4.1–4.3, 4.5; Theorems 4.4, 4.6) | `ContinuousLinearMap.isCompl_of_subspaceGap_lt`, `Ring.isCompl_rightRange_rightKer_of_subspaceGap_lt`, `Ring.subspaceGap_rightRange_le_norm_sub`, `Ring.HasPQLOuterInverse.subspaceGap_map_rightRange_le`, `Ring.HasPQLOuterInverse.perturbation_left`, `Ring.hasPQLOuterInverse_oneFiveInverse_tfae`, `Ring.HasPQLOuterInverse.pqlOuterInverse_eq_oneFiveInverse_and_innerInverse`, `Ring.HasPQLOuterInverse.perturbation_right`, `Ring.HasPQLOuterInverse.pqlOuterInverse_right_eq_add_oneFiveInverse`, `Ring.exists_pqlOuterInverse_ne_of_swapped_rightRange_rightKer` |
| [`JointPerturbation.lean`](Papers/arxiv_1301_4314/JointPerturbation.lean) | Section 4 (Theorems 4.7–4.8; Lemma 4.10; Corollaries 4.9, 4.11–4.12) & $\mathcal{B}(\ell^2(\mathbb{N}; \mathbb{C}))$ witnesses | `Ring.HasPQLOuterInverse.perturbation_both`, `Ring.HasPQLOuterInverse.perturbation_all`, `Ring.HasPQGenInverse.perturbation_left`, `Ring.HasPQGenInverse.pqGenInverse_eq_drazinInverse_mul_and_mul_drazinInverse`, `Ring.HasPQGenInverse.perturbation_right`, `Ring.HasPQGenInverse.pqGenInverse_right_eq_add_drazinInverse`, `Ring.HasPQGenInverse.perturbation_both`, `Ring.exists_nontrivial_joint_perturbation_lp_two`, `Ring.exists_nontrivial_pqGenInverse_perturbation_lp_two` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_1301_4314
```
