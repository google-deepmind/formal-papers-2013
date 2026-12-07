# The Endomorphism Ring of a Square-Free Injective Module (`arXiv:1309.0409v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization of Mai Hoang Bien's paper
*The endomorphism ring of a square-free injective module* (`arXiv:1309.0409v4`, 2 September 2013),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
external pillar axioms.

## Formalization Notes

The notes below record three minor statement and proof-step discrepancies observed in Mai Hoang
Bien, *The endomorphism ring of a square-free injective module*, `arXiv:1309.0409v4` (2 September
2013, `main.tex`). None of these discrepancies affects the paper's
main theorems (Theorem 2.1, Theorem 2.6, Theorem 2.8, or the main equivalence between quasi-duo
endomorphism rings and square-free injective modules), all of which hold in full generality as
stated.

---

### 1. Typographical Ring Name in the Statement of Lemma 2.7 (`J(R)` vs `J(S)`)

- **Location in `arXiv:1309.0409v4`**: Section 2, Lemma 2.7 (`main.tex` line 162).
- **Compiled statement**:
  > *"Let $M_R$ be an injective $R$-module, $S = \mathrm{End}(M_R)$ be the endomorphism ring of
  > $M_R$. Then for any two elements $f, g$ of $S$, $g = hf + j$ for some $h \in S, j \in J(R)$ if
  > and only if $\ker f \cap A \subseteq \ker g$ for some essential submodule $A$ of $M_R$."*
- **Note**: The ring $R$ is not in general a subring of $S = \mathrm{End}(M_R)$ (especially
  when $R$ is noncommutative and $M_R$ is a right $R$-module), so $j \in J(R)$ cannot be added to
  $hf \in S$; moreover, lines 164 and 172 of the paper's own proof of Lemma 2.7 explicitly write
  $j \in J(S)$ and $j = g - hf \in J(S)$. Even when $R$ is commutative so scalars act centrally on
  $M_R$, the image of $J(R)$ in $S$ need not coincide with $J(S)$.
- **Concrete separation witness (`Papers.arxiv_1309_0409.counterexample_lemma27_jacobson_ring`
  in `Papers/arxiv_1309_0409/Witnesses.lean`)**: Take $R = \mathbb{Z}$ (so $J(\mathbb{Z}) = \{0\}$)
  and let $M$ be the Prüfer $2$-group $\mathbb{Z}(2^\infty) \subseteq \mathbb{Q}/\mathbb{Z}$, which
  is an injective, indecomposable (hence square-free) right $\mathbb{Z}$-module. For $f = 0$ and
  $g = 2 \cdot \mathrm{id}_M \in S = \mathrm{End}(M_{\mathbb{Z}})$, the kernel
  $A = \ker g = \{0, [1/2]\}$ is essential in $M$ and satisfies $\ker f \cap A = A \subseteq \ker g$,
  yet $g \ne 0 = h f$ for every $h \in S$; thus no element of the image of $J(\mathbb{Z}) = \{0\}$
  satisfies $g = h f + j$, whereas $j = g \ne 0$ lies in $J(S)$.
- **Formalization**: `Papers.arxiv_1309_0409.exists_eq_mul_add_mem_jacobson_iff_op` in
  `Papers/arxiv_1309_0409/Results.lean` states the condition with
  `j ∈ Ring.jacobson (Module.End Rᵐᵒᵖ M)`.

---

### 2. Intermediate Equality in the Proof of Lemma 2.3 (`N ∩ M₂ = B ∩ M₂`)

- **Location in `arXiv:1309.0409v4`**: Section 2, Proof of Lemma 2.3 (`main.tex` line 143).
- **Compiled proof step**: Given a square-free injective right $R$-module $M = M_1 \oplus M_2$, a
  direct summand $N$ of $M$, an injective envelope $A$ of $N \cap M_1$ in $N$, and a complement $B$
  with $N = A \oplus B$, line 143 writes:
  > *"Therefore, $B$ is an injective envelope of $N \cap M_2 = B \cap M_2 \supseteq B \cap C$."*
- **Note**: Because $B \subseteq N$, one always has $B \cap M_2 \subseteq N \cap M_2$,
  and since $B$ is an injective envelope of $B \cap C \subseteq B \cap M_2 \subseteq B$, $B$ is
  indeed an injective envelope of $B \cap M_2$. However, the equality $N \cap M_2 = B \cap M_2$ need
  not hold for an arbitrary choice of complement $B$ to $A$ inside $N$: elements of $N \cap M_2$ can
  have nonzero $A$-components when $B$ is a graph summand rather than a coordinate summand. The
  statement of Lemma 2.3 itself holds without change because $(N \cap M_1) \oplus (B \cap M_2)$ is
  essential in $A \oplus B = N$ and is contained in $(N \cap M_1) \oplus (N \cap M_2) \subseteq N$.
- **Concrete counterexample (`Papers.arxiv_1309_0409.counterexample_lemma23_inter_eq` in
  `Papers/arxiv_1309_0409/Witnesses.lean`)**: Over $R = \mathbb{Z}$, set
  $M = (\mathbb{Q}/\mathbb{Z}) \times \mathbb{Q}$, which is divisible (hence injective) and
  square-free (verified in `Witnesses.lean`). Take $M_1 = (\mathbb{Q}/\mathbb{Z}) \times \{0\}$,
  $M_2 = \{0\} \times \mathbb{Q}$, $N = M$, $A = M_1$ (the exact submodule $N \cap M_1$, hence an
  injective envelope of $N \cap M_1$ in $N$), and $B = \{([q], q) \mid q \in \mathbb{Q}\}$. Then
  $N = A \oplus B$, yet $B \cap M_2 = \{(0, q) \mid q \in \mathbb{Z}\}$, which is strictly smaller
  than $N \cap M_2 = M_2$ (for instance $(0, 1/2) \in (N \cap M_2) \setminus (B \cap M_2)$).
- **Formalized statement**: Lemma 2.3 is proved in full generality as
  `Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_sup_inf_of_isSquareFree` in
  `Papers/arxiv_1309_0409/Results.lean` (via
  `Module.IsSquareFree.isInjectiveEnvelope_inf_sup_inf_of_isCompl`).

---

### 3. Typographical Submodule Definition in the Proof of Theorem 2.8 (`A := ker ϕ` vs `A := ker ψ`)

- **Location in `arXiv:1309.0409v4`**: Section 2, Proof of Theorem 2.8 (`main.tex` lines 177–180).
- **Compiled proof step**: With $N_1 = \ker e$, $M_R = N_1 \oplus N_2$, and
  $\psi := \pi_{N_2} \phi \iota_{N_1} : N_1 \to N_2$, line 177 writes:
  > *"If set $N_1'$ is an injective envelope of $A := \ker \phi$ in $N_1$ then exists a direct
  > summand $N_1''$ of $M_R$ such that $N_1 = N_1' \oplus N_1''$. Since
  > $\ker \psi|_{N_1''} = N_1'' \cap A = 0$, $\psi|_{N_1''}$ is injective."*
  (Lines 179–180 also write $\iota_1$ as shorthand for $\iota_{N_1}$ and conclude
  $\ker(\pi_{N_2}\phi\iota_{N_1}) \supseteq A$.)
- **Note**: First, $\ker \phi$ need not be contained in $N_1$; second, even intersecting
  with $N_1$, the subsequent identities $\ker \psi|_{N_1''} = N_1'' \cap A$ and
  $\ker(\pi_{N_2}\phi\iota_{N_1}) \supseteq A$ require $A:= \ker \psi =
  \ker(\pi_{N_2} \phi \iota_{N_1}) \subseteq N_1$ rather than $\ker \phi$. With $A:= \ker \phi
  \cap N_1$, $A$ need not be essential in $N_1$.
- **Concrete counterexample (`Papers.arxiv_1309_0409.counterexample_thm28_ker_phi` in
  `Papers/arxiv_1309_0409/Witnesses.lean`)**: Over $R = \mathbb{Z}$ and the square-free injective
  module $M = \mathbb{Q}$, take the idempotent $e = 0$ (so $N_1 = \ker e = \mathbb{Q}$ and
  $N_2 = \{0\}$) and $\phi = \mathrm{id}_{\mathbb{Q}}$. Then $\ker \phi \cap N_1 = \{0\}$ is not
  essential in $N_1 = \mathbb{Q}$, whereas $\ker \psi = \ker(\pi_{N_2} \phi \iota_{N_1}) =
  \mathbb{Q}$ is essential in $N_1$.
- **Formalized statement**: Theorem 2.8 holds unchanged and is formalized as
  `Papers.arxiv_1309_0409.isTwoSided_leftIdeal_of_jacobson_le` and
  `Papers.arxiv_1309_0409.isLeftQuasiDuo_end_of_isSquareFree` in
  `Papers/arxiv_1309_0409/Results.lean` using `A_sub := LinearMap.ker ψ`.

## Source & Attribution

- **Title**: *The endomorphism ring of a square-free injective module* (metadata title on arXiv:
  *The endomorphism ring of an injective square-free module*)
- **Author**: Mai Hoang Bien
- **Source**: `arXiv:1309.0409v4` (2 September 2013), https://arxiv.org/abs/1309.0409
- **Source Paper License**: Creative Commons Public Domain Dedication
  (https://creativecommons.org/licenses/publicdomain/) — public-domain dedication with no copyright
  retained by the author under the license.
- **Adaptation & Non-Endorsement Notice**: The Lean 4 modules in `Papers/arxiv_1309_0409/`,
  `Papers/arxiv_1309_0409.lean`, and `README.md` are an AI-generated formalization
  adapted from the source e-print, provided without warranties; no endorsement by or affiliation
  with the original author is implied.

## Mathematical Scope

Following the paper's standing conventions (`main.tex` line 112), rings `R` are associative with
identity (`[Ring R]`) and modules `M_R` are right `R`-modules modeled on canonical carriers via
`[AddCommGroup M] [Module Rᵐᵒᵖ M]`, with endomorphism ring `S = Module.End Rᵐᵒᵖ M`, Jacobson
radical `Ring.jacobson S`, essential submodules `TauCeti.IsEssential`, and injective envelopes
`TauCeti.IsInjectiveEnvelope`. All declarations in `Papers/arxiv_1309_0409/` reside inside
`namespace Papers.arxiv_1309_0409`.

All definitions, the main equivalence, all numbered Section 2 results (Theorems 2.1, 2.6, 2.8 and
Lemmas 2.2–2.5, 2.7), and all self-contained Section 1 background characterizations in compiled
`main.tex` are formalized unconditionally. Passing Section 1 literature remarks citing external
results from Facchini (2013) (rings of finite type, uniserial modules, couniform projective modules,
cyclically presented modules over a local ring, and kernels of morphisms between indecomposable
injective modules, whose definitions are not stated in `main.tex`) are noted as background context,
and for the open problem of Lam and Dugas (2005, Question 7.7) the explicit opposite-ring
implication `R ↦ Rᵐᵒᵖ` is formalized:

1. **Main Equivalence (Abstract & Section 1)**: For any injective right `R`-module `M`, the
   endomorphism ring `S = Module.End Rᵐᵒᵖ M` is quasi-duo (equivalently left quasi-duo, equivalently
   right quasi-duo) if and only if `M` is square-free
   (`Papers.arxiv_1309_0409.isQuasiDuo_end_iff_isSquareFree`,
   `Papers.arxiv_1309_0409.isLeftQuasiDuo_end_iff_isSquareFree`,
   `Papers.arxiv_1309_0409.isRightQuasiDuo_end_iff_isSquareFree`), generalizing Matlis's local
   endomorphism characterization of indecomposable injective modules
   (`Papers.arxiv_1309_0409.isIndecomposableModule_iff_isLocalRing_end`).
2. **Necessity (Theorem 2.1)**: If `S` is either left quasi-duo or right quasi-duo, then `M` is
   square-free (`Papers.arxiv_1309_0409.isSquareFree_of_isLeftQuasiDuo_end`,
   `Papers.arxiv_1309_0409.isSquareFree_of_isRightQuasiDuo_end`,
   `Papers.arxiv_1309_0409.isSquareFree_of_isLeftOrRightQuasiDuo_end`).
3. **Intersection Envelopes & Utumi Calculus (Lemmas 2.2–2.5 & 2.7)**:
   - Isomorphic direct summands `N₁, N₂` of a square-free injective module `M` are injective
     envelopes of `N₁ ⊓ N₂` (`Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_of_isSquareFree`,
     Lemma 2.2);
   - If `M = M₁ ⊕ M₂` is square-free injective and `N` is a direct summand of `M`, then `N` is an
     injective envelope of `(N ⊓ M₁) ⊕ (N ⊓ M₂)`
     (`Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_sup_inf_of_isSquareFree`, Lemma 2.3);
   - Simultaneous left and right Utumi idempotent-plus-radical decompositions modulo `J(S)`
     (`Papers.arxiv_1309_0409.exists_idempotent_mul_add_mem_jacobson_both`, Lemma 2.4), range
     comparison for `f ∈ eS` (`Papers.arxiv_1309_0409.exists_eq_mul_iff_range_le_op`, Lemma 2.5),
     and the Osofsky–Utumi essential-kernel criterion for `g = h * f + j` with `j ∈ J(S)`
     (`Papers.arxiv_1309_0409.exists_eq_mul_add_mem_jacobson_iff_op`, Lemma 2.7).
4. **Two-Sidedness Above `J(S)` & Sufficiency (Theorems 2.6 & 2.8)**: If `M` is square-free and
   injective, every right ideal of `S` containing `J(S)` is two-sided (`S` is right quasi-duo:
   `Papers.arxiv_1309_0409.mul_mem_rightIdeal_of_jacobson_le`,
   `Papers.arxiv_1309_0409.isTwoSided_rightIdeal_op_of_jacobson_le`,
   `Papers.arxiv_1309_0409.isRightQuasiDuo_end_of_isSquareFree`), and every left ideal of `S`
   containing `J(S)` is two-sided (`S` is left quasi-duo:
   `Papers.arxiv_1309_0409.isTwoSided_leftIdeal_of_jacobson_le`,
   `Papers.arxiv_1309_0409.isLeftQuasiDuo_end_of_isSquareFree`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reused quasi-duo ring theory (quasi-duo classes, Yu's theorem, quotients, products, local/commutative rings) | `PaperLib/RingTheory/Jacobson/Semiregular.lean`, `PaperLib/RingTheory/TwoSidedIdeal/QuasiDuo.lean` | `Ring.IsLeftQuasiDuo`, `Ring.IsRightQuasiDuo`, `Ring.IsQuasiDuo`, `Ring.isQuasiDuo_quotient_jacobson_iff`, `Ring.isQuasiDuo_pi_iff` |
| Reused Utumi endomorphism theorem & square-free modules | `PaperLib/Algebra/Module/InjectiveEnd.lean` | `Module.End.mem_jacobson_iff_isEssential_ker`, `Module.End.isVonNeumannRegular_quotient_jacobson`, `Module.End.exists_isIdempotentElem_sub_mem_jacobson`, `Module.IsSquareFree` |
| Section 1: Matlis's theorem, square-free summand formulation, `M_n(D)` dichotomy | `Papers/arxiv_1309_0409/Introduction.lean` | `Papers.arxiv_1309_0409.isIndecomposableModule_iff_isLocalRing_end`, `Papers.arxiv_1309_0409.isSquareFree_iff_forall_directSummand_prod`, `Papers.arxiv_1309_0409.matrix_isQuasiDuo_fin_iff`, `Papers.arxiv_1309_0409.pi_divisionRing_isQuasiDuo` |
| Section 2: Theorem 2.1, Lemmas 2.2–2.5, Theorem 2.6, Lemma 2.7, Theorem 2.8, Abstract equivalence | `Papers/arxiv_1309_0409/Results.lean` | `Papers.arxiv_1309_0409.isSquareFree_of_isLeftOrRightQuasiDuo_end`, `Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_of_isSquareFree`, `Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_sup_inf_of_isSquareFree`, `Papers.arxiv_1309_0409.exists_idempotent_mul_add_mem_jacobson_both`, `Papers.arxiv_1309_0409.exists_eq_mul_iff_range_le_op`, `Papers.arxiv_1309_0409.mul_mem_rightIdeal_of_jacobson_le`, `Papers.arxiv_1309_0409.exists_eq_mul_add_mem_jacobson_iff_op`, `Papers.arxiv_1309_0409.isTwoSided_leftIdeal_of_jacobson_le`, `Papers.arxiv_1309_0409.isQuasiDuo_end_iff_isSquareFree` |
| Concrete intended-domain & formalization notes counterexample witnesses | `Papers/arxiv_1309_0409/Witnesses.lean` | `Papers.arxiv_1309_0409.intended_domain_witnesses`, `Papers.arxiv_1309_0409.decomposable_squareFree_witness`, `Papers.arxiv_1309_0409.counterexample_lemma27_jacobson_ring`, `Papers.arxiv_1309_0409.counterexample_lemma23_inter_eq`, `Papers.arxiv_1309_0409.counterexample_thm28_ker_phi` |
| Paper umbrella export | `Papers/arxiv_1309_0409.lean` | Re-exports `Introduction`, `Results`, and `Witnesses` |
