# Formalization of `arXiv:1307.4277v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Eszter Gselmann's paper *Characterization of derivations through
their actions on certain elementary functions* (`arXiv:1307.4277v1`, `2013-07-16`), proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line references below refer to the compiled source `main.tex`
(`arXiv:1307.4277v1`, Eszter Gselmann, *Characterization of derivations through their actions on
certain elementary functions*, 2013).

### 1. Omitted base condition `a > 0`, `a ≠ 1` in Theorem 2(a) and Theorem 6(a)

- **Locations**: Theorem 2(a) (`main.tex:273`) and Theorem 6(a) (Section 3 stability theorem,
  `main.tex:579`).
- **Note**: Neither theorem statement specifies constraints on the base `a` in `ξ(x) = a ^ x`.
  The proof of Theorem 2(a) (`main.tex:283`) explicitly states "Let `a ∈ ℝ \ {1}` be an arbitrary
  positive real number," confirming the intended hypotheses `a > 0` and `a ≠ 1`. Without `a ≠ 1`,
  taking `a = 1` gives the constant function `ξ(x) = 1 ^ x = 1` with `ξ'(x) = 0`, so
  `x ↦ d(1 ^ x) - ξ'(x) d(x) = d(1)` is constant (hence regular and locally bounded) for every
  additive function `d : ℝ → ℝ`, including non-derivation additive functions satisfying `d(1) = 0`.
- **Formalization repair & counterexamples**:
  - `theorem2_rpow`, `theorem2`, `theorem6_rpow`, and `theorem6` include the explicit hypotheses
    `0 < a` and `a ≠ 1`.
  - `Papers.arxiv_1307_4277.counterexample_theorem2_rpow_one`
    (`Papers/arxiv_1307_4277/ElementaryCharacterization.lean`) constructs an additive homomorphism
    `d : ℝ →+ ℝ` satisfying the regularity hypothesis of Theorem 2(a) at `a = 1` for which no
    `ℚ`-derivation `χ : Derivation ℚ ℝ ℝ` satisfies `d x = χ x + d 1 * x` for all `x`.
  - `Papers.arxiv_1307_4277.counterexample_theorem6_rpow_one`
    (`Papers/arxiv_1307_4277/Stability.lean`) constructs, for every `ε ≥ 0`, an additive function
    `f : ℝ → ℝ` satisfying hypotheses (A) and (B) of Theorem 6 (Section 3 stability theorem) at
    `a = 1` for which no `l : ℝ` and `χ : Derivation ℚ ℝ ℝ` satisfy
    `|f x - (χ x + l * x)| ≤ ε` for all `x`.

### 2. Domain of Theorem 1 for negative exponents

For `n < 0` in Theorem 1 (`main.tex:197-200`), `x ^ n` and `x ^ (n - 1)` are defined away from
`0`. The Lean theorem `theorem1` assumes regularity on the open punctured domain
`{x : ℝ | x ≠ 0 ∧ c * x ^ n + d ≠ 0}`, which matches the natural domain for `n < 0` and strictly
strengthens the statement for `n > 0` (since regularity on `{x | c * x ^ n + d ≠ 0}` restricts to
any subset via `IsRegularOn.mono`).

### 3. Interval refinements for Corollary 4(b)–(d)

Applying Lemma 3 to the inverse functions in Corollary 4(b)–(d) (`main.tex:495-522`) — namely
`arccos : (-1, 1) → (0, π)`, `arcsin : (-1, 1) → (-π/2, π/2)`, and `arcosh : (1, ∞) → (0, ∞)` —
transfers regularity to `cos` on `(0, π)`, `sin` on `(-π/2, π/2)`, and `cosh` on `(0, ∞)` rather
than on all of `ℝ`. The formalization establishes interval-domain refinements (`theorem2_cos_Ioo`,
`theorem2_sin_Ioo`, `theorem2_cosh_Ioi`) from which both the full-line statements of Theorem 2 and
Corollary 4 follow directly via Lemma 3.

### 4. Generalizations of Lemma 3, Theorem 5, and Theorem 6

- `lemma3` (Lemma 3, `main.tex:464-478`) holds for any open set `I : Set ℝ` without requiring `I`
  to be a connected nonempty interval; the right-inverse identity `ξ (η u) = u` on `ξ '' I` follows
  from `η (ξ x) = x` on `I`, and non-vanishing of `deriv η` on `ξ '' I` follows automatically from
  the chain rule `deriv ξ (η u) * deriv η u = 1`.
- `hyers_theorem_real` (Theorem 5, `main.tex:535-547`) and `theorem6` (Theorem 6,
  `main.tex:564-599`) omit the redundant assumption `0 ≤ ε` / `0 < ε` because `0 ≤ ε` follows
  immediately from evaluating `|f (x + y) - f x - f y| ≤ ε` at `x = y = 0`.

### 5. Minor typographical slips in the proof of Theorem 2

The following intermediate typographical slips in the proof of Theorem 2 are corrected in the
formalization:

- Proof of Theorem 2(a), `main.tex:293`: writes `d((a^x)^2) - 2 a^x d(x)` instead of
  `d((a^x)^2) - 2 a^x d(a^x)` (already corrected at `main.tex:300`).
- Proof of Theorem 2(b), `main.tex:326`: writes `d(cos^2(x)) - 2 cos(x) f(x)` instead of
  `d(cos^2(x)) - 2 cos(x) d(cos(x))` (already corrected at `main.tex:332`).
- Proof of Theorem 2(e), `main.tex:434`: writes `sinh(x) sinh(x)` instead of `sinh(x) sinh(y)`
  (already corrected at `main.tex:449`).

## Source & Attribution

- **Title**: *Characterization of derivations through their actions on certain elementary functions*
- **Author(s)**: Eszter Gselmann
- **Copyright**: Copyright © 2013 Eszter Gselmann (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1307.4277 (`arXiv:1307.4277v1`, `2013-07-16`); arXiv math.CA (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every numbered and unnumbered theorem, lemma, and corollary in the compiled source (`main.tex`,
`arXiv:1307.4277v1`) is formally proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including a self-contained proof of Theorem 1 (cited in Section 1 from Gselmann
2013) and Theorem 5 (Hyers' theorem on `ℝ`, Section 3).

In case (a) (`ξ(x) = a ^ x`) of Theorem 2 and Theorem 6 (Section 3 stability theorem), the
positivity and non-degeneracy side conditions `0 < a` and `a ≠ 1` (explicitly stated in the proof
of Theorem 2(a) but omitted from the theorem statements) are included; compiling counterexamples at
`a = 1` are documented in `## Formalization Notes`.

## Module Overview

All declarations live in `namespace Papers.arxiv_1307_4277` and are re-exported by
`Papers/arxiv-1307.4277.lean`.

| Module | Contents |
|:--- |:--- |
| `Regularity.lean` | `IsRegularOn` (locally bounded via `IsLocallyBoundedOn`, continuous, or Lebesgue measurable), closure under algebraic operations and finite combinations of `C¹` diffeomorphism pullbacks, automatic linearity on open intervals (`eq_mul_one_of_isRegularOn_Ioo`), and the interval-local square characterization of real derivations (`isAdditiveDerivation_sub_linear_of_sq_regularOn_Ioo`). |
| `RationalCharacterization.lean` | Full proof of Theorem 1 (`theorem1`) for all nonzero `n : ℤ` and `M : Matrix.GeneralLinearGroup (Fin 2) ℚ` satisfying the non-degeneracy conditions, plus a non-linear discontinuous derivation witness (`exists_nontrivial_witness_theorem1`). |
| `ElementaryCharacterization.lean` | Theorem 2 (`theorem2_rpow`, `theorem2_cos`, `theorem2_sin`, `theorem2_cosh`, `theorem2_sinh`, interval refinements `theorem2_cos_Ioo`/`theorem2_sin_Ioo`/`theorem2_cosh_Ioi`, combined `theorem2`), Lemma 3 (`lemma3`), Corollary 4 (`corollary4_log`, `corollary4_arccos`, `corollary4_arcsin`, `corollary4_arcosh`, `corollary4_arsinh`, combined `corollary4`), and the `a = 1` counterexample (`counterexample_theorem2_rpow_one`). |
| `Stability.lean` | Theorem 5 (Hyers' stability theorem on `ℝ`, `hyers_theorem_real`), Theorem 6 (stability of derivations along all ten elementary functions: `theorem6_rpow` through `theorem6_arsinh` and combined `theorem6`), the `a = 1` counterexample (`counterexample_theorem6_rpow_one`), and a non-additive intended-domain witness (`exists_nontrivial_witness_theorem6`). |

## Source Correspondence

| Source (`main.tex`, `arXiv:1307.4277v1`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, regularity definition (`main.tex:170-177`) | `IsRegularOn` (using `IsLocallyBoundedOn`) |
| Section 1, Theorem 1 (`main.tex:183-212`) | `theorem1` |
| Section 2, Theorem 2 (`main.tex:257-280`) | `theorem2`, `theorem2_rpow`, `theorem2_cos`, `theorem2_sin`, `theorem2_cosh`, `theorem2_sinh` |
| Section 2, Lemma 3 (`main.tex:464-478`) | `lemma3` |
| Section 2, Corollary 4 (`main.tex:498-522`) | `corollary4`, `corollary4_log`, `corollary4_arccos`, `corollary4_arcsin`, `corollary4_arcosh`, `corollary4_arsinh` |
| Section 3, Theorem 5 (Hyers' theorem, `main.tex:535-547`) | `hyers_theorem_real` |
| Section 3, Theorem 6 (stability of derivations, `main.tex:564-599`) | `theorem6`, `theorem6_rpow`, ..., `theorem6_arsinh` |
