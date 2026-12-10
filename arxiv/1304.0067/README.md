# Formalization of *On an Operator Preserving Inequalities between Polynomials* (`arXiv:1304.0067v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

> N. A. Rather and Suhail Gulzar, *"On an Operator Preserving Inequalities between Polynomials"*,
> `arXiv:1304.0067v1` (2013), published in *Advances in Inequalities and Applications* **2** (2013),
> no. 1, 16–30.

---

## Formalization Notes

The notes below record two typographical statement discrepancies in N. A. Rather and Suhail Gulzar,
*"On an Operator Preserving Inequalities between Polynomials"*, `arXiv:1304.0067v1`
(*Adv. Inequal. Appl.* **2** (2013), no. 1, 16–30), together with formal Lean 4 counterexamples to
the literal formulas on canonical carriers satisfying all standing assumptions of the paper and the
corresponding amended theorems.

---

### 1. Corollary 2.4 (Equation (27), `main.tex:314-322`)

- **Source statement (`arXiv:1304.0067v1`, `main.tex:314-322`)**:
  Following the derivation sentence *"Next, we take $P(z) = z^n m / k^n$, where
  $m = \min_{|z|=k}|P(z)|$ in Theorem 2.1, we get the following result"*, Corollary 2.4 assumes
  $F \in \mathscr{P}_n$ has all its zeros in $|z| \le k$ ($k > 0$) and states, for $|\alpha| \le 1$,
  $|\beta| \le 1$, and $R > r \ge k > 0$,
  $$\min_{|z|=1}\bigl|B\lbrack F \circ \sigma\rbrack(z) + \Phi_k(R,r,\alpha,\beta)\,B\lbrack F \circ \rho\rbrack(z)\bigr|
    \ge \frac{|B\lbrack z^n\rbrack|}{k^n}\bigl|R^n + r^n \Phi_k(R,r,\alpha,\beta)\bigr|\min_{|z|=k}|P(z)|.$$
- **Note**:
  The right-hand side of Equation (27) writes $\min_{|z|=k}|P(z)|$ for an unquantified polynomial
  symbol $P$ (carried over from the auxiliary monomial choice $P(z) = z^n m / k^n$ in the preceding
  sentence) rather than $\min_{|z|=k}|F(z)|$ for the given polynomial $F \in \mathscr{P}_n$ (compare
  the application of Corollary 2.4 at `main.tex:387` in the proof of Theorem 2.7, which
  substitutes the target polynomial directly). If $P \in \mathscr{P}_n$ is left unconstrained,
  scaling $P$ makes the right-hand side arbitrarily large while the left-hand side depends only on
  $F$: for $n = 1$, $B = \mathrm{id} \in \mathcal{B}_1$, $F(z) = z$, $P(z) = 2z$, $k = r = 1$,
  $R = 2$, and $\alpha = \beta = 0$, both $F$ and $P$ have exact degree $1$ and $F$ has all zeros in
  $|z| \le 1$, yet the left-hand side equals $2$ while the right-hand side equals $4$.
- **Lean counterexample**:
  `Papers.arxiv_1304_0067.circleMinModulus_apply_comp_add_phiWeight_lt_counterexample`
  (`Papers/arxiv_1304_0067/Comparison.lean`).
- **Amended Lean theorems**:
  Replacing $\min_{|z|=k}|P(z)|$ with `F.circleMinModulus k` yields the sharp unit-circle
  minimum-modulus bound
  `Papers.arxiv_1304_0067.mul_circleMinModulus_le_circleMinModulus_apply_comp_add_phiWeight` and
  the exterior pointwise lower bound
  `Papers.arxiv_1304_0067.mul_circleMinModulus_le_norm_eval_apply_comp_add_phiWeight` (with
  monomial sharpness proved in
  `Papers.arxiv_1304_0067.mul_circleMinModulus_C_mul_X_pow_eq_circleMinModulus` and
  `Papers.arxiv_1304_0067.mul_circleMinModulus_C_mul_X_pow_eq` in
  `Papers/arxiv_1304_0067/Comparison.lean`).

---

### 2. Corollary 2.8 (Equation (37), `main.tex:419-430`)

- **Source statement (`arXiv:1304.0067v1`, `main.tex:418-430`)**:
  Setting $\alpha = 0$ in Theorem 2.7 (`main.tex:362-371`), Corollary 2.8
  assumes $P \in \mathscr{P}_n$ does not vanish in $|z| < k$ ($k \le 1$) and states, for
  $|\beta| \le 1$, $R > r \ge k$, and $|z| = 1$,
  $$\begin{aligned}
  \Bigl|B\lbrack P \circ \sigma\rbrack(z) + \beta\Bigl(\frac{R+k}{k+r}\Bigr)^n B\lbrack P \circ \rho\rbrack(z)\Bigr|
  \le \frac{1}{2}\Biggl[&\biggl\{\frac{|B\lbrack z^n\rbrack|}{k^n}\Bigl|R^n + r^n \beta\Bigl(\frac{R+k}{k+1}\Bigr)^n\Bigr|
    + \Bigl|1 + \beta\Bigl(\frac{R+k}{k+1}\Bigr)^n\Bigr||\lambda_0|\biggr\}\max_{|z|=k}|B\lbrack P\rbrack(z)| \\
  - &\biggl\{\frac{|B\lbrack z^n\rbrack|}{k^n}\Bigl|R^n + r^n \beta\Bigl(\frac{R+k}{k+1}\Bigr)^n\Bigr|
    - \Bigl|1 + \beta\Bigl(\frac{R+k}{k+1}\Bigr)^n\Bigr||\lambda_0|\biggr\}\min_{|z|=k}|B\lbrack P\rbrack(z)|\Biggr].
  \end{aligned}$$
- **Note**:
  In Theorem 2.7, $\Phi_k(R,r,0,\beta) = \beta\bigl(\frac{R+k}{k+r}\bigr)^n$, and the circle extrema
  on the right-hand side are $\max_{|z|=k}|P(z)|$ and $\min_{|z|=k}|P(z)|$. Relative to that
  $\alpha = 0$ specialization, the displayed right-hand side of Equation (37) contains two
  independent typographical substitutions, under either of which the inequality does not hold on general
  polynomials in $\mathscr{P}_n$ and operators in $\mathcal{B}_n$:
  1. **Operator extrema in place of polynomial extrema**: Equation (37) writes
     $\max_{|z|=k}|B\lbrack P\rbrack(z)|$ and $\min_{|z|=k}|B\lbrack P\rbrack(z)|$ instead of $\max_{|z|=k}|P(z)|$ and
     $\min_{|z|=k}|P(z)|$. Taking $n = 1$, $B\lbrack P\rbrack(z) = \frac{1}{2} z P'(z) \in \mathcal{B}_1$
     (`RahmanOperator.scaledDeriv 1`, with $\lambda_0 = 0$), $P(z) = z + 2 \in \mathscr{P}_1$
     (nonvanishing on $|w| < 1$), $k = r = 1$, $R = 2$, $\beta = 0$, and $z = 1$, one has
     $B\lbrack P\rbrack(w) = \frac{1}{2} w$, so $\max_{|w|=1}|B\lbrack P\rbrack(w)| = \min_{|w|=1}|B\lbrack P\rbrack(w)| = \frac{1}{2}$;
     because $\lambda_0 = 0$, the printed right-hand side evaluates to $0$, whereas the left-hand
     side equals $|B\lbrack P \circ \sigma\rbrack(1)| = 1$.
  2. **Denominator $k + 1$ in place of $k + r$**: all four weight terms on the right-hand side write
     $\bigl(\frac{R+k}{k+1}\bigr)^n$ instead of $\bigl(\frac{R+k}{k+r}\bigr)^n$. Even after
     restoring $\max_{|z|=k}|P(z)|$ and $\min_{|z|=k}|P(z)|$, taking $n = 1$,
     $B = \mathrm{id} \in \mathcal{B}_1$, $P(z) = z + 1 \in \mathscr{P}_1$ (nonvanishing on
     $|w| < \frac{1}{2}$), $k = r = \frac{1}{2} \le 1$, $R = 2$, $\beta = 1$, and $z = 1$ gives
     left-hand side $\frac{27}{4}$ while the right-hand side with denominator $k + 1$ evaluates to
     $\frac{11}{2} < \frac{27}{4}$.
- **Lean counterexamples**:
  `Papers.arxiv_1304_0067.erratum_corollary_c5_operator_extrema_counterexample` and
  `Papers.arxiv_1304_0067.erratum_corollary_c5_denominator_counterexample`
  (`Papers/arxiv_1304_0067/ZeroFree.lean`).
- **Amended Lean theorem**:
  Restoring `P.circleMaxModulus k`, `P.circleMinModulus k`, and
  `(((R + k) / (k + r) : ℝ) : ℂ) ^ n` yields
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_pow_div_le_max_sub_min`
  (`Papers/arxiv_1304_0067/ZeroFree.lean`).

---

### 3. Routine Positivity/Degree Guards, Radius Generality, and Cross-Reference Note

- **Routine positivity and degree guards**: In Lemma 1.1 (`main.tex:119-124`), $r \ge 0$ and
  $r + k > 0$ are made explicit so that $(R + k)/(r + k)$ has a positive denominator when
  $k = r = 0$. In Lemma 1.2 (`main.tex:126-128`), $1 \le n$ is made explicit since constant
  operators with $\lambda_0 = 0$ annihilate degree-$0$ constants on all of $\mathbb{C}$. In the
  balanced-binomial sharpness statements for Equation (8) (`main.tex:83-88`), Theorem 2.7
  (`main.tex:362-371`), and Corollary 2.9 (`main.tex:432-442`), $1 \le n$ is made explicit so that
  $P(z) = a z^n + b$ ($|a| = |b| \ne 0$) has exact degree $n$ and circle extrema $|a|(1 \pm k^n)$.
- **Radius generality $k > 0$ vs. $k \le 1$**: Lemma 1.4 (`main.tex:149-155`), Theorem 2.6
  (`main.tex:336-344`), Theorem 2.7 (`main.tex:362-371`), and Corollaries 2.8–2.9
  (`main.tex:419-442`) state $k \le 1$ (and leave $k > 0$ implicit in Lemma 1.4 and
  Corollaries 2.8–2.9), whereas their inequalities hold for every $k > 0$ and are proved at full
  $k > 0$ generality; the condition $k \le 1$ is only needed so that the unrescaled balanced
  binomial $P(z) = a z^n + b$ ($|a| = |b| \ne 0$) has its roots on $|z| = 1$ outside $|z| < k$.
- **Prose cross-reference preceding Corollary 2.9**: At `main.tex:431`, the prose sentence
  introducing Corollary 2.9 cites Theorem 2.6 where the $\beta = 0$ specialization of Theorem 2.7
  is intended.

## Source & Attribution

- **Title**: *On an Operator Preserving Inequalities between Polynomials*
- **Authors**: N. A. Rather, Suhail Gulzar (Department of Mathematics, University of Kashmir,
  Srinagar 190006, India)
- **Copyright**: Copyright © 2013 N. A. Rather and Suhail Gulzar, retained under the license below.
- **Source**: [https://arxiv.org/abs/1304.0067v1](https://arxiv.org/abs/1304.0067v1) (exact formalized
  version: `arXiv:1304.0067v1`; journal reference: *Adv. Inequal. Appl.*, **2** (2013), No. 1,
  16–30).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 3.0` without warranties
  of any kind, as set forth in Sections 5 and 6 of the
  [CC BY 3.0 Legal Code](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1304_0067/Comparison.lean`,
  `Papers/arxiv_1304_0067/ZeroFree.lean`, and `Papers/arxiv_1304_0067/Specializations.lean`,
  together with `README.md`, are an AI-generated
  formalization adapted from `arXiv:1304.0067v1` by translating and proving the paper's mathematical
  definitions, lemmas, theorems, corollaries, sharpness witnesses, and statement repairs in Lean 4.
  No endorsement by or affiliation with N. A. Rather, Suhail Gulzar, or any publisher is implied.

---

## Mathematical Scope & Foundations

Every definition, preliminary lemma, main theorem, corollary, sharpness statement, and cited
specialization across the Introduction (starred) and Sections 1–2 ("Preliminaries" and
"Main results") of `arXiv:1304.0067v1` is formalized unconditionally in Lean with standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported
megatheorems, and zero open-conjecture hypotheses.

### Canonical Carriers & Reusable Infrastructure

- **Polynomials of degree $n$ ($\mathscr{P}_n$)**: Modeled directly on Mathlib's univariate complex
  polynomial ring `ℂ[X]` via exact degree `P.degree = (n : WithBot ℕ)` (alongside natural
  degree-bounded variants `P.degree ≤ (n : WithBot ℕ)`).
- **Concentric circle extrema (`PaperLib.Analysis.Polynomial.CircleModulus`)**: Maximum and
  minimum moduli $\max_{|z|=k}|P(z)|$ and $\min_{|z|=k}|P(z)|$ on $S_k = \{z \in \mathbb{C}:
  \|z\| = k\}$ are modeled by `Polynomial.circleMaxModulus` and `Polynomial.circleMinModulus`,
  backed by compact sphere attainment, closed-disk maximum/minimum modulus principles, peripheral
  root factorization, exterior ratio domination, and the Aziz–Zargar radial growth inequalities.
- **Rahman's operator class $\mathcal{B}_n$ (`PaperLib.Analysis.Polynomial.RahmanOperator`)**:
  Q. I. Rahman's second-order Euler-type operator
  $$B\lbrack P\rbrack(z) = \lambda_0 P(z) + \lambda_1 \Bigl(\frac{n z}{2}\Bigr)\frac{P'(z)}{1!}
    + \lambda_2 \Bigl(\frac{n z}{2}\Bigr)^2 \frac{P''(z)}{2!}$$
  with characteristic polynomial $U(z) = \lambda_0 + n \lambda_1 z + \frac{n(n-1)}{2}\lambda_2 z^2$
  having all roots in the closed half-plane $|z| \le |z - n/2|$ is modeled by
  `Polynomial.RahmanOperator`, `Polynomial.rahmanLinearMap`, and `Polynomial.rahmanCharPoly`,
  together with canonical constructors (`id`, `scaledDeriv`, `scaledSecondDeriv`,
  `ofHalfPlaneRoots`), dilation equivariance, and Marden's closed-disk root preservation theorem.

---

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_1304_0067` across the three leaf
modules under `Papers/arxiv_1304_0067/`:

| Paper section & item (`arXiv:1304.0067v1`) | Lean module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Introduction, Eq. `(1)` (Bernstein, `main.tex:54-56`) | `Papers/arxiv_1304_0067/Specializations.lean` | `circleSupNorm_derivative_le_bernstein` |
| Introduction, Eq. `(2)` (radial growth, `main.tex:58-60`) | `Papers/arxiv_1304_0067/Specializations.lean` | `circleMaxModulus_le_pow_mul_circleSupNorm` |
| Introduction, Eq. `(3)` (Erdős–Lax, `main.tex:63-65`) | `Papers/arxiv_1304_0067/Specializations.lean` | `circleSupNorm_derivative_le_erdos_lax` |
| Introduction, Eq. `(4)` (Ankeny–Rivlin, `main.tex:67-69`) | `Papers/arxiv_1304_0067/Specializations.lean` | `circleMaxModulus_le_ankeny_rivlin` |
| Introduction, Eq. `(5)` (Aziz–Dawood, `main.tex:71-73`) | `Papers/arxiv_1304_0067/ZeroFree.lean` | `circleSupNorm_derivative_le_aziz_dawood` |
| Introduction, Eq. `(6)` (Aziz–Dawood, `main.tex:74-76`) | `Papers/arxiv_1304_0067/ZeroFree.lean` | `circleMaxModulus_le_aziz_dawood` |
| Introduction, Eq. `(7)` (Aziz–Rather + sharpness, `main.tex:77-82`) | `Papers/arxiv_1304_0067/Specializations.lean` | `norm_eval_aziz_rather_le`, `norm_eval_aziz_rather_C_mul_X_pow_eq` |
| Introduction, Eq. `(8)` (Aziz–Rather zero-free + sharpness, `main.tex:83-88`) | `Papers/arxiv_1304_0067/ZeroFree.lean` | `norm_eval_aziz_rather_le_of_ne_zero_ball`, `exists_norm_eq_aziz_rather_binomial_eq` |
| Introduction, Eqs. `(9)`–`(10)` (class $\mathcal{B}_n$, `main.tex:89-97`) | `PaperLib/Analysis/Polynomial/RahmanOperator.lean` | `Polynomial.RahmanOperator`, `Polynomial.rahmanLinearMap`, `Polynomial.rahmanCharPoly` |
| Introduction, Eq. `(11)` (Rahman, `main.tex:98-101`) | `Papers/arxiv_1304_0067/Specializations.lean` | `norm_eval_apply_rahman_le` |
| Introduction, Eq. `(12)` (Rahman zero-free, `main.tex:102-106`) | `Papers/arxiv_1304_0067/Specializations.lean` | `norm_eval_apply_rahman_le_of_ne_zero_ball` |
| Section 1, Eq. `(14)` (`main.tex:135-137`) & Section 2, Eq. `(18)` (`main.tex:204-206`, weight $\Phi_k$) | `Papers/arxiv_1304_0067/Comparison.lean` | `phiWeight`, `phiWeight_def` |
| Section 1, Lemma 1.1 (Aziz–Zargar, `main.tex:119-124`) | `Papers/arxiv_1304_0067/Comparison.lean` | `pow_div_mul_norm_eval_le_aziz_zargar` |
| Section 1, Lemma 1.2 (Marden–Rahman, `main.tex:126-128`) | `Papers/arxiv_1304_0067/Comparison.lean` | `norm_le_of_eval_rahmanOperator_eq_zero` |
| Section 1, Lemma 1.3 (Eq. `(13)`, `main.tex:129-138`) | `Papers/arxiv_1304_0067/ZeroFree.lean` | `norm_eval_apply_comp_add_phiWeight_le_conjReverse`, `norm_eval_apply_comp_add_phiWeight_le_conjReverse_of_degree_le` |
| Section 1, Lemma 1.4 (Eq. `(15)`, `main.tex:149-155`) | `Papers/arxiv_1304_0067/ZeroFree.lean` | `norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus`, `norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus_of_degree_le` |
| Section 2, Theorem 2.1 (Eq. `(17)` + sharpness + degree-$2$ witness, `main.tex:193-208`) | `Papers/arxiv_1304_0067/Comparison.lean`, `Papers/arxiv_1304_0067/Specializations.lean` | `norm_eval_apply_comp_add_phiWeight_le`, `norm_eval_apply_comp_add_phiWeight_exp_mul_I_eq`, `comparison_intended_domain_degree_two_witness` |
| Section 2, Corollary 2.2 (Eq. `(25)` + sharpness, `main.tex:290-302`) | `Papers/arxiv_1304_0067/Comparison.lean` | `norm_eval_apply_comp_add_pow_div_le`, `norm_eval_apply_comp_add_pow_div_exp_mul_I_eq` |
| Section 2, Corollary 2.3 (Eq. `(26)` + sharpness, `main.tex:304-311`) | `Papers/arxiv_1304_0067/Comparison.lean` | `norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus`, `norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le`, `norm_eval_apply_comp_add_phiWeight_C_mul_X_pow_eq` |
| Section 2, Corollary 2.4 (Eq. `(27)` + sharpness + formalization note, `main.tex:314-322`) | `Papers/arxiv_1304_0067/Comparison.lean` | `mul_circleMinModulus_le_circleMinModulus_apply_comp_add_phiWeight`, `mul_circleMinModulus_le_norm_eval_apply_comp_add_phiWeight`, `mul_circleMinModulus_C_mul_X_pow_eq_circleMinModulus`, `circleMinModulus_apply_comp_add_phiWeight_lt_counterexample` |
| Section 2, Corollary 2.5 (Eq. `(28)` + sharpness, `main.tex:325-332`) | `Papers/arxiv_1304_0067/Comparison.lean` | `norm_eval_apply_comp_sub_le_circleMaxModulus`, `norm_eval_apply_comp_sub_C_mul_X_pow_eq` |
| Section 2, Theorem 2.6 (Eq. `(29)`, `main.tex:336-344`) | `Papers/arxiv_1304_0067/ZeroFree.lean` | `norm_eval_apply_comp_add_phiWeight_le_of_ne_zero_ball` |
| Section 2, Theorem 2.7 (Eq. `(31)` + binomial sharpness + degree-$2$ witness, `main.tex:362-371`) | `Papers/arxiv_1304_0067/ZeroFree.lean` | `norm_eval_apply_comp_add_phiWeight_le_max_sub_min`, `norm_eval_apply_comp_add_phiWeight_le_max_sub_min_of_one_le_norm`, `exists_norm_eq_one_apply_comp_add_phiWeight_binomial_eq`, `zeroFree_intended_domain_degree_two_witness` |
| Section 2, Corollary 2.8 (Eq. `(37)` + formalization notes, `main.tex:419-430`) | `Papers/arxiv_1304_0067/ZeroFree.lean` | `norm_eval_apply_comp_add_pow_div_le_max_sub_min`, `erratum_corollary_c5_operator_extrema_counterexample`, `erratum_corollary_c5_denominator_counterexample` |
| Section 2, Corollary 2.9 (Eq. `(38)` + binomial sharpness, `main.tex:432-442`) | `Papers/arxiv_1304_0067/ZeroFree.lean` | `norm_eval_apply_comp_sub_le_max_sub_min`, `exists_norm_eq_one_apply_comp_sub_binomial_eq` |

---

## Verification Commands

From the repository root:

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_1304_0067.Comparison Papers.arxiv_1304_0067.ZeroFree Papers.arxiv_1304_0067.Specializations
lake exe axioms --module Papers.arxiv_1304_0067.Comparison
lake exe axioms --module Papers.arxiv_1304_0067.ZeroFree
lake exe axioms --module Papers.arxiv_1304_0067.Specializations
```
