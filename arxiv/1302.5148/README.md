# Formalization of `arxiv:1302.5148`

> This formalization is of v2 of the paper on arXiv (see [`formalization.yaml`](formalization.yaml) for details). The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An obstruction to subfactor principal graphs from the graph planar algebra embedding theorem*
- **Author(s)**: Scott Morrison
- **Copyright**: Copyright © 2013 Scott Morrison (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1302.5148 (`arXiv:1302.5148v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proves that if the principal graph of a 3-supertransitive `II₁` subfactor begins as

```
                P --- P'
               /
0 --- 1 --- 2 --- 3
               \
                Q --- Q'
```

and no vertex at depth 6 is adjacent to both `P'` and `Q'`, then the subfactor has the standard
invariant of the Haagerup subfactor. The argument takes three results from the literature as
input and then carries out a calculation in the 4-box space of the graph planar algebra of the
principal graph. This package formalizes that calculation in full: Sections 1 to 3 of the paper,
all 14 lemmas and all 16 numbered equations. It does not formalize subfactors, planar algebras or
the three cited results; what they provide enters as explicit hypotheses. See
[Scope](#scope-what-is-and-is-not-formalized) below.

Concretely, let `G` be a locally finite graph that begins like `Γ` (`BeginsLikeGamma`), with a
positive eigenvector `dim` of eigenvalue `δ` normalized by `dim 0 = 1`, and write
`r = dim P / dim Q`. Let `S` be a function on the loops of length 8 in `G` which is a lowest
weight rotational eigenvector with eigenvalue `ω` and satisfies

    S² = (1 - r) S + r f⁽⁴⁾                                                  (Eq. (0.1))

on the six matrix blocks `ℳ_{0,P}`, `ℳ_{0,Q}`, `ℳ_{2,2}`, `ℳ_{2,P}`, `ℳ_{2,Q}`, `ℳ_{P,Q}`, where
either `ω = -1` and `r = 1`, or `ω = +1` and `r = ([5] + 1) / ([5] - 1)`. Then `ω = -1`, `r = 1`,
and the index is `δ² = (5 + √13) / 2`
(`Papers.arxiv_1302_5148.gpa_obstruction_from_delta`). If moreover `G` is connected and
`dim v ≥ 1` for every vertex, then `G` is isomorphic to the principal graph of the Haagerup
subfactor (`Papers.arxiv_1302_5148.haagerup_main_theorem`).

The Temperley-Lieb algebra, its path representation, the Jones-Wenzl idempotent `f⁽⁴⁾` and the
quantum integers are those of `TauCeti` (`TauCeti.TemperleyLieb`,
`TauCeti.TemperleyLieb.pathRep`, `TauCeti.TemperleyLieb.jonesWenzl`, `TauCeti.qInt`).

## Main Results

| Source result | Lean declaration | Module |
| :--- | :--- | :--- |
| Main Theorem, as a statement about the graph planar algebra | `Papers.arxiv_1302_5148.haagerup_main_theorem` | `Main.lean` |
| Sections 2 and 3 combined: `ω = -1`, `r = 1`, index `(5 + √13) / 2` | `Papers.arxiv_1302_5148.gpa_obstruction_from_delta`, `Papers.arxiv_1302_5148.gpa_obstruction_theorem` | `Main.lean` |
| Introduction: the Haagerup principal graph is the only extension of `Γ` at this index | `Papers.arxiv_1302_5148.haagerup_graph_unique` | `Main.lean` |
| Introduction: the obstruction at index `3 + √5` | `Papers.arxiv_1302_5148.index_three_add_sqrt_five_obstructed` | `Main.lean` |
| Eq. (0.1), on one matrix block | `Papers.arxiv_1302_5148.SatisfiesS2Block` | `Preliminaries.lean` |
| Lemma 1.1 (dimensions in terms of `q` and `r`) | `Papers.arxiv_1302_5148.lemma1_dimensions` | `Dimensions.lean` |
| Lemma 1.2 (dimensions for `ω = -1` and `ω = +1`) | `Papers.arxiv_1302_5148.lemma2_omega_neg_one`, `Papers.arxiv_1302_5148.lemma2_omega_pos_one` | `Dimensions.lean` |
| Lemma 1.3, Eqs. (1.1)-(1.6) (lowest weight relations) | `Papers.arxiv_1302_5148.lemma3_lws_0`, `Papers.arxiv_1302_5148.lemma3_lws_1`, `Papers.arxiv_1302_5148.lemma3_lws_2`, `Papers.arxiv_1302_5148.lemma3_lws_P`, `Papers.arxiv_1302_5148.lemma3_lws_Q`, `Papers.arxiv_1302_5148.lemma3_lws_3` | `Preliminaries.lean` |
| Lemma 1.4, Eqs. (1.7)-(1.13) (entries of `f⁽⁴⁾`) | `Papers.arxiv_1302_5148.lemma4_jw_0123P`, `Papers.arxiv_1302_5148.lemma4_jw_0123Q`, `Papers.arxiv_1302_5148.lemma4_jw_2323P`, `Papers.arxiv_1302_5148.lemma4_jw_2323Q`, `Papers.arxiv_1302_5148.lemma4_jw_2323P_23P3P`, `Papers.arxiv_1302_5148.lemma4_jw_23232_23P32`, `Papers.arxiv_1302_5148.lemma4_jw_P323Q` | `Preliminaries.lean` |
| Lemma 1.5 (`S_{0123P,0123P}` is `1` or `-r`) | `Papers.arxiv_1302_5148.lemma5_S_0123P` | `Preliminaries.lean` |
| Lemma 2.1, Eq. (2.1) | `Papers.arxiv_1302_5148.lemma6_omega_neg_one` | `OmegaMinusOne.lean` |
| Lemma 2.2 | `Papers.arxiv_1302_5148.lemma7_omega_neg_one` | `OmegaMinusOne.lean` |
| Lemma 2.3, Eq. (2.2) | `Papers.arxiv_1302_5148.lemma8_omega_neg_one` | `OmegaMinusOne.lean` |
| Lemma 2.4 (positivity of the other factors, the four real roots, the index) | `Papers.arxiv_1302_5148.lemma9_other_factors_pos`, `Papers.arxiv_1302_5148.lemma9_haagerup_poly_eq_zero`, `Papers.arxiv_1302_5148.lemma9_four_real_roots`, `Papers.arxiv_1302_5148.lemma9_index_eq` | `OmegaMinusOne.lean` |
| Section 2 conclusion | `Papers.arxiv_1302_5148.omega_neg_one_forces_haagerup` | `OmegaMinusOne.lean` |
| Lemma 3.1 (`κ = -r` is impossible) | `Papers.arxiv_1302_5148.lemma10_kappa_neg_r_eq`, `Papers.arxiv_1302_5148.lemma10_root_of_unity`, `Papers.arxiv_1302_5148.lemma10_kappa_ne_neg_r` | `OmegaPlusOne.lean` |
| Lemma 3.2 | `Papers.arxiv_1302_5148.lemma11_omega_pos_one` | `OmegaPlusOne.lean` |
| Lemma 3.3 (the first case is impossible) | `Papers.arxiv_1302_5148.lemma12_case1_eq`, `Papers.arxiv_1302_5148.lemma12_case1_impossible` | `OmegaPlusOne.lean` |
| Lemma 3.4 | `Papers.arxiv_1302_5148.lemma13_case2_S_23P3P` | `OmegaPlusOne.lean` |
| Lemma 3.5 (the second case is impossible) | `Papers.arxiv_1302_5148.lemma14_case2_eq`, `Papers.arxiv_1302_5148.lemma14_case2_impossible` | `OmegaPlusOne.lean` |
| Section 3 conclusion (`ω = +1` is impossible) | `Papers.arxiv_1302_5148.omega_pos_one_impossible` | `OmegaPlusOne.lean` |
| Joint non-vacuity witness (explicit Haagerup 4-box `S`) | `Papers.arxiv_1302_5148.haagerup_main_theorem_nonvacuous`, `Papers.arxiv_1302_5148.haagerupS_satisfiesS2_all_even` | `HaagerupWitness.lean` |
| Non-vacuity witness for `ω = +1` dimension ratio and linear hypotheses | `Papers.arxiv_1302_5148.omega_pos_one_nonvacuous` | `Dimensions.lean` |

## Formalization Notes

### Scope: what is and is not formalized

The paper's Main Theorem is a statement about subfactors. Its proof rests on three results from
the literature, none of which is formalized here, and none of which is assumed as an axiom.

1. **Quadratic tangles** (Jones, *Quadratic tangles in planar algebras*; see also
   Bigelow-Morrison-Peters-Snyder, Theorem 3.9). For a subfactor whose principal graph begins like
   `Γ`, the planar algebra has a lowest weight rotational eigenvector `S` in its 4-box space, with
   eigenvalue `ω = ±1`, satisfying Eq. (0.1), where `r = 1` if `ω = -1` and
   `r = ([5] + 1) / ([5] - 1)` if `ω = +1`.
2. **The graph planar algebra embedding theorem** (Jones-Penneys in finite depth;
   Morrison-Walker for locally finite principal graphs). The planar algebra of the subfactor
   embeds in the graph planar algebra of its principal graph, so `S` may be taken there.
3. **Classification at index `(5 + √13) / 2`** (Haagerup; Asaeda-Haagerup). Up to complex
   conjugation there is a unique subfactor planar algebra at this index other than `A_∞`.

Items 1 and 2 enter as the hypotheses of `Papers.arxiv_1302_5148.gpa_obstruction_theorem`: `S` is
a function on loops of length 8 in `G` (`Papers.arxiv_1302_5148.GPA4`), a rotational eigenvector
(`Papers.arxiv_1302_5148.GPA4.IsRotationalEigenvector`) of lowest weight
(`Papers.arxiv_1302_5148.GPA4.IsLowestWeight`), satisfying Eq. (0.1) on six matrix blocks
(`Papers.arxiv_1302_5148.SatisfiesS2Block`), with `(ω, r)` one of the two pairs above. Everything
the paper itself proves from these hypotheses is formalized, and the conclusion is the one the
paper reaches before invoking item 3: the index is `(5 + √13) / 2`. In place of item 3, the
formalization proves the graph-theoretic remark from the introduction, that the Haagerup
principal graph is the only one beginning like `Γ` at this index
(`Papers.arxiv_1302_5148.haagerup_graph_unique`).

Stating the cited results in Lean would first require definitions of `II₁` subfactors, their
principal graphs, and (subfactor and graph) planar algebras with their rotation, cap and
multiplication maps in all box spaces. None of these exist yet in Mathlib, TauCeti or PaperLib.
Only the 4-box space of the graph planar algebra is defined here, by its matrix-block
description from the paper.

Two further points about the statements.

* `Papers.arxiv_1302_5148.haagerup_graph_unique` assumes `dim v ≥ 1` for every vertex. This holds
  for the dimension function of a principal graph, and some such hypothesis is needed, since an
  infinite locally finite graph can carry other positive eigenvectors.
* `Papers.arxiv_1302_5148.index_three_add_sqrt_five_obstructed` is stated for any graph beginning
  like `Γ` at index `3 + √5`. The particular pair of principal graphs in the introduction is not
  encoded.

### Non-vacuity

`Papers.arxiv_1302_5148.haagerup_main_theorem_nonvacuous` (`HaagerupWitness.lean`) gives an
unconditional joint non-vacuity witness for `haagerup_main_theorem`, `gpa_obstruction_from_delta`,
`gpa_obstruction_theorem`, `omega_neg_one_forces_haagerup`, and Lemmas 2.1 to 2.3. On the
10-vertex Haagerup principal graph `haagerupGraph` (which begins like `Γ`, is connected, and
carries the positive `(q₀ + q₀⁻¹)`-eigenvector `haagerupEigen` with `dim 0 = 1`, `dim P = dim Q`,
and `∀ v, 1 ≤ dim v` at the unique root `q₀ ≈ 1.31228` of `q^8 - q^6 - q^4 - q^2 + 1`),
`HaagerupBox.lean` constructs Peters' explicit 4-box generator `haagerupS` (Emily Peters, "A
planar algebra construction of the Haagerup subfactor", *Int. J. Math.* 21 (2010), 987-1045,
`arXiv:0902.1294`) in closed form in the lopsided basis, proving rotational eigenvalue `ω = -1`
(`haagerupS_rot`), the lowest-weight condition at all 8 cap positions (`haagerupS_lw`), and the
normalization `S_{0123P,0123P} = 1` (`haagerupS_0123P`). `HaagerupWitness.lean` then conjugates
each even-to-even block `ℳ_{a, b}` by `diag(√(dim p₁ dim p₂ dim p₃))` to clear square roots of
dimensions and verifies Equation (0.1) (`S^2 = f⁽⁴⁾`) across all 36 even-to-even matrix blocks of
`haagerupGraph` (in particular all six blocks required by `haagerup_main_theorem`) by exact matrix
arithmetic in `ℤ[t] / (t^2 - 5 t + 3)` via kernel reduction (`decide`, without `native_decide` or
floats).

On the `ω = +1` side (where the full quadratic hypotheses are provably inconsistent by Section 3),
`Papers.arxiv_1302_5148.omega_pos_one_nonvacuous` (`Dimensions.lean`) exhibits the 10-vertex tree
`omegaPosOneGraph` (`0-1-2-3`, `3-P-P'-{L₁, L₂}`, `3-Q-Q'`) at index `δ^2 = 3 + √2` with positive
eigenvector `omegaPosOneEigen` (`dim 0 = 1`, `∀ v, 1 ≤ dim v`, `r = ([5] + 1) / ([5] - 1)`) and
nonzero lowest-weight `ω = +1` rotational eigenvector `omegaPosOneS`, witnessing Lemma 1.2
(`lemma2_omega_pos_one`) and the linear hypotheses of Section 3.

### Conventions for the graph planar algebra

A 4-box is a function on loops of length 8 (`Papers.arxiv_1302_5148.Loop8`), and its value at the
loop formed by two paths `p`, `q` of length 4 with the same endpoints is the matrix entry
`S_{p,q}`. The lowest weight and rotation conditions are stated after rescaling by
`√(dim(base point) · dim(mid point))` (`Papers.arxiv_1302_5148.GPA4.toCirc`). With this choice
the cap relation takes the form used in the paper's proof of Lemma 1.3,
`∑_β (dim β / dim α)^κ S(⋯ α β α ⋯) = 0` with `κ = 1` at the base point and mid point and
`κ = 1/2` elsewhere (`Papers.arxiv_1302_5148.GPA4.rect_cap`). That these conventions agree with
the paper's is confirmed by the outcome: the entries of `f⁽⁴⁾` in Lemma 1.4 and the rational
functions of `q` in Lemmas 2.1 to 3.5 come out as printed, apart from the three points below.

Sections 2 and 3 are carried out in the lopsided basis
(`Papers.arxiv_1302_5148.GPA4.toLopsided`), in which the cap relations have integer coefficients
and the square roots of dimensions drop out of the matrix products; the paper mentions this
alternative at the start of Section 2. The reductions of loop coefficients to four coordinates (the "collapsing" of Section 1)
are recorded as a list of rotation and cap steps and replayed by a small verified checker in
`LopsidedReductions.lean`.

The representation of the Temperley-Lieb algebra on paths of length 4 with fixed endpoints
(`Papers.arxiv_1302_5148.tl4Hom`) reuses `TauCeti.TemperleyLieb.pathRep` and its bounded-depth
eigenvector condition `TauCeti.TemperleyLieb.IsPathEigenvectorUpTo` on the finite induced 4-ball
around the starting vertex `a`. Because every length-4 path from `a` stays inside this 4-ball
and every vertex at distance at most 3 from `a` has all of its `G`-neighbors inside it, the
eigenvector equation holds at all steps checked by `IsPathEigenvectorUpTo`, and restricting the
finite-graph representation to paths ending at `b` gives the block homomorphism on `ℳ_{a,b}`.

### Three small corrections to v2

Formalizing the paper turned up three places where a displayed formula in v2 differs from what
the surrounding argument gives. None affects any later step.

1. **Lemma 1.3, Eqs. (1.4)-(1.6).** The displayed ratios are inverted. The general formula in the
   proof of the lemma, `0 = ∑_β (dim β / dim α)^κ S(⋯ α β α ⋯)`, gives
   `S(⋯P3P⋯) = -(dim P' / dim 3)^κ S(⋯PP'P⋯)`, and similarly for `Q`, where the paper prints
   `dim 3 / dim P'`; and in Eq. (1.6) it gives the coefficients `(dim 2 / dim Q)^κ` and
   `(dim P / dim Q)^κ = r^κ`, where the paper prints `(dim Q / dim 2)^κ` and `(1/r)^κ`.
   Eqs. (1.1)-(1.3) are as printed. See `Papers.arxiv_1302_5148.lemma3_lws_P`,
   `Papers.arxiv_1302_5148.lemma3_lws_Q`, `Papers.arxiv_1302_5148.lemma3_lws_3`, and
   `Papers.arxiv_1302_5148.lemma3_lws_P_ne_printed`.
2. **Lemma 1.4, Eqs. (1.9)-(1.10).** The denominator should be `q⁴ + 2 + q⁻⁴ = (q² + q⁻²)²` rather
   than `q² + 2 + q⁻²`. The five-term sum in the proof of the lemma simplifies to
   `(q² - 1 + q⁻²) / (q² + q⁻²)²`. See `Papers.arxiv_1302_5148.lemma4_jw_2323P`;
   `Papers.arxiv_1302_5148.lemma4_jw_2323P_ne_printed` shows that the two expressions differ for
   every `q > 1`.
3. **Lemma 3.2.** The first of the two values of `S_{2323P,23P3P}` should carry a minus sign:
   the two roots are `-q (q⁸ + q⁶ + q² + 1) / (√2 √(q⁴ + 1) (q⁴ + q² + 1)²)` and
   `q √(q⁴ + 1) / (√2 (q⁴ + q² + 1))`. With the minus sign, the first case leads to exactly the
   equation displayed in Lemma 3.3. See `Papers.arxiv_1302_5148.lemma11_omega_pos_one` and
   `Papers.arxiv_1302_5148.lemma11_case1_ne_printed`.
