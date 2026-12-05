# Atomic Polyadic Algebras of Infinite Dimension (`arXiv:1301.5850v1`)

Lean 4 formalization of the definitions, upstream results, and formal counterexamples to the main
claims of **Tarek Sayed Ahmed**, *Atomic polyadic algebras of infinite dimension are completely
representable* (`arXiv:1301.5850v1`, active source file `completereppolyadic2.tex`).

All Lean declarations in `Papers/arxiv_1301_5850/` are verified with zero `sorry`s under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Rather than holding as stated, the main
algebraic theorem (`Theorem 1.5`, `completereppolyadic2.tex:380-382`), its metalogical Vaught-type
counterpart (`Theorem 2.2`, `completereppolyadic2.tex:567-569`), and the substitution-invariant
omitting-types statement (`OTT`, `completereppolyadic2.tex:608-618`) admit an explicit
counterexample constructed in `Papers/arxiv_1301_5850/Counterexample.lean` and
`Papers/arxiv_1301_5850/KeislerLogic.lean`. Downstream `Corollary 1.6`
(`completereppolyadic2.tex:536-537`), whose proof relies directly on `Theorem 1.5`, is therefore not
formalized; see [Refuted Key Results](#refuted-key-results) and
[Formalization Notes](#formalization-notes).

> **Source archive note**: The `arXiv:1301.5850v1` submission archive contains the active main file
> `completereppolyadic2.tex` together with two un-`\input`ed standalone `.tex` files
> (`complexitypa2.tex` and `twopoint12i.tex`) belonging to separate manuscripts; only the active
> compiled paper `completereppolyadic2.tex` is in scope here.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:1301.5850v1`)

This section records verified mathematical statement discrepancies in the active compiled preprint
**Tarek Sayed Ahmed**, *Atomic polyadic algebras of infinite dimension are completely representable*
(`arXiv:1301.5850v1`, `completereppolyadic2.tex`), together with the corresponding Lean 4
counterexample theorems proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Theorem 1.5 (`completereppolyadic2.tex:380-382`, `arXiv:1301.5850v1`)

#### Compiled statement

> Let $\alpha$ be an infinite ordinal. Let $\mathfrak{A} \in \mathbf{PA}_\alpha$ be atomic. Then
> $\mathfrak{A}$ has a complete representation.

#### Analysis of the proof and explicit counterexample

Two steps in the proof (`completereppolyadic2.tex:384-534`) do not carry through in general:

1. **Atomicity of the minimal dilation (`completereppolyadic2.tex:401-409` and `512-514`)**: Given a
   minimal dilation $\mathfrak{B} \in \mathbf{PA}_{\mathfrak{n}}$ ($\mathfrak{n} > |\alpha|$) with
   $\mathfrak{A} = \mathfrak{Nr}_\alpha \mathfrak{B}$ and local degree $\mathfrak{m} \le \mathfrak{n}$,
   relativizing quantifiers to the definable subset
   $Nr_\alpha \mathfrak{B} = \{x \in B : \mathsf{c}_{(\mathfrak{n} \sim \alpha)} x = x\}$ translates
   a first-order sentence $\sigma$ holding in $\mathfrak{Nr}_\alpha \mathfrak{B}$ to a relativized
   sentence $\hat{\sigma}$ holding in $\mathfrak{B}$, rather than to $\sigma$ itself holding in
   $\mathfrak{B}$. Whenever $\mathfrak{A}$ contains an element $p$ supported on $\{0\}$ with
   $\mathsf{c}_{(\alpha)} p = 1$ and $\mathsf{c}_{(\alpha)}(-p) = 1$, every nonzero element
   $b \in \mathfrak{B}$ of support $J$ with $|J| < \mathfrak{n}$ is split into two nonzero pieces
   $b \cdot \mathsf{s}_{[0 \mapsto \xi]} p$ and $b \cdot (-\mathsf{s}_{[0 \mapsto \xi]} p)$ along any
   spare coordinate $\xi \in \mathfrak{n} \setminus J$, so the minimal dilation $\mathfrak{B}$ has no
   atoms (and hence no principal ultrafilters $F \in X^*$ at `completereppolyadic2.tex:512`).
2. **Supremum criterion (`completereppolyadic2.tex:426-428`)**: Showing that for every nonzero
   $a \in \mathfrak{A}$ there exists an atom $x \in X$ with $\mathsf{s}_\tau x \le a$ does not
   establish $\sum \mathsf{s}_\tau X = 1$ when $\mathsf{s}_\tau x = 0$ (which instead requires
   $a \cdot \mathsf{s}_\tau x \neq 0$).

Theorem 1.5 itself fails for **every** infinite ordinal $\alpha \ge \omega$, even on simple,
representable polyadic set algebras satisfying HMT2's normalized empty-cylindrification law
$\mathsf{c}_{(\emptyset)} x = x$. Specifically, let `BoundedRangePA α` be the subalgebra of the full
polyadic set algebra $\wp({}^\alpha \mathbb{N})$ consisting of all sets $X \subseteq {}^\alpha \mathbb{N}$
for which there exists $N \in \mathbb{N}$ such that membership of $s$ in $X$ depends only on
$i \mapsto \min(s(i), N)$:

- `BoundedRangePA α` is closed under all Boolean operations, all $\mathsf{c}_{(\Gamma)}$
  ($\Gamma \subseteq \alpha$), and all $\mathsf{s}_\tau$ ($\tau \in {}^\alpha \alpha$), and is
  atomic: its atoms are precisely the singletons $\{q\}$ of uniformly bounded sequences
  $q : \alpha \to \mathbb{N}$.
- In any set-algebra homomorphism $f : \mathrm{BoundedRangePA}(\alpha) \to \wp({}^\alpha U)$ over a
  nonempty base $U$, the coordinate elements $P_n = \{s : s(i_0) = n\}$ satisfy
  $\mathsf{c}_{(\alpha)} P_n = 1$, whence $f(P_n) \neq \emptyset$ for every $n \in \mathbb{N}$.
  Choosing $w_n \in f(P_n)$ and assembling $t \in {}^\alpha U$ along an injection
  $\iota : \mathbb{N} \hookrightarrow \alpha$ with $t(\iota(n)) = w_n(i_0)$ yields
  $t \in f(\mathsf{s}_{[\_\mapsto \iota(n)]} P_n)$ for every $n \in \mathbb{N}$, whereas every atom
  $\{q\}$ bounded by $N$ is disjoint from $\mathsf{s}_{[\_\mapsto \iota(N+1)]} P_{N+1}$. Hence
  $t \notin \bigcup_{x \in \mathrm{At}} f(x)$, so no atomic or infimum/supremum-preserving
  representation exists.

- **Lean refutation**: `Papers.arxiv_1301_5850.not_theorem_1_5`,
  `Papers.arxiv_1301_5850.exists_atomic_not_completelyRepresentable_of_omega0_le`, and
  `Papers.arxiv_1301_5850.not_hasCompleteRepresentation_boundedRangePA` in
  `Papers/arxiv_1301_5850/Counterexample.lean`.
- **Lean non-vacuity witness**: `Papers.arxiv_1301_5850.theorem_1_5_hypotheses_nonvacuous`.
- **Omitted downstream result**: **Corollary 1.6** (`completereppolyadic2.tex:536-537`,
  `arXiv:1301.5850v1`), whose one-line deduction (`completereppolyadic2.tex:538`) identifies the
  class of polyadic algebras admitting an atomic/infimum-preserving representation with the
  elementary class of atomic polyadic algebras via Theorem 1.5.

### 2. Theorem 2.2 (`completereppolyadic2.tex:567-569`, `arXiv:1301.5850v1`) and `OTT` (`completereppolyadic2.tex:608-618`, `arXiv:1301.5850v1`)

#### Compiled statements

- **Theorem 2.2** (`completereppolyadic2.tex:567-569`): Let $T$ be an atomic theory in Keisler's
  logic $\mathfrak{L}$ and assume that $\phi$ is consistent with $T$. Then $T$ has an atomic model in
  which $\phi$ is satisfiable.
- **Statement `OTT` and substitution-invariant note** (`completereppolyadic2.tex:608-618`): For
  $\mathfrak{A} \in \mathbf{PA}_\alpha$, nonzero $a \in A$, and $X \subseteq A$ with $\prod X = 0$
  (and in particular when $\prod \mathsf{s}_\tau X = 0$ for every $\tau \in {}^\alpha \alpha$,
  `completereppolyadic2.tex:617`), there exists a set algebra $\mathfrak{B}$ and a homomorphism
  $f : \mathfrak{A} \to \mathfrak{B}$ with $f(a) \neq 0$ and $\bigcap_{x \in X} f(x) = \emptyset$.

#### Analysis and Lean refutations

- In Keisler's equality-free logic $\mathfrak{L}$ with $\alpha$ variables and $\alpha$-ary
  predicates (`completereppolyadic2.tex:542-553, 575`), taking one $\alpha$-ary predicate symbol for
  each element of `BoundedRangePA α` and letting $T$ be the theory of the canonical $\mathbb{N}$-model
  yields $\mathfrak{Fm}_T \cong \mathrm{BoundedRangePA}(\alpha)$. Thus $T$ is an atomic theory and
  $\top$ is consistent with $T$, but any atomic model $\mathfrak{M} \models T$ in which $\top$ is
  satisfiable induces an atomic single-base representation of `BoundedRangePA α`, which is
  impossible.
  - **Lean refutation**: `Papers.arxiv_1301_5850.not_theorem_2_2` and
    `Papers.arxiv_1301_5850.not_exists_atomicModel_boundedRangeTheory` in
    `Papers/arxiv_1301_5850/KeislerLogic.lean`.
  - **Lean non-vacuity witness**: `Papers.arxiv_1301_5850.theorem_2_2_hypotheses_nonvacuous`.
- In `BoundedRangePA α`, the coatom family $X^- = \{-x : x \in \mathrm{At}(\mathfrak{A})\}$ satisfies
  $\prod \mathsf{s}_\tau X^- = 0$ for **every** $\tau \in {}^\alpha \alpha$ (since for any nonempty
  $b \in \mathrm{BoundedRangePA}(\alpha)$ at truncation level $N$ and any $s_0 \in b$, the truncated
  sequence $q_0(j) = \min(s_0(j), N)$ belongs to $b \cap \mathsf{s}_\tau(\{q_0 \circ \tau\})$), yet
  no set-algebra homomorphism $f : \mathrm{BoundedRangePA}(\alpha) \to \wp({}^\alpha U)$ with
  $f(1) \neq \emptyset$ can satisfy $\bigcap_{y \in X^-} f(y) = \emptyset$.
  - **Lean refutation**: `Papers.arxiv_1301_5850.not_omitting_types_theorem` (using
    `Papers.arxiv_1301_5850.isGLB_sub_coatomSet_boundedRangePA`) in
    `Papers/arxiv_1301_5850/Counterexample.lean`.

## Source & Attribution

- **Title**: *Atomic polyadic algebras of infinite dimension are completely representable*
- **Author(s)**: Tarek Sayed Ahmed
- **Copyright**: Copyright © 2013 Tarek Sayed Ahmed (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1301.5850 (`arXiv:1301.5850`, `arXiv:1301.5850v1`); arXiv math.LO (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1.5** (`completereppolyadic2.tex:380-382`, `arXiv:1301.5850v1`): Disproved under all
  standing and local hypotheses by `Papers.arxiv_1301_5850.not_theorem_1_5` and, for every
  infinite ordinal $\alpha \ge \omega$, by
  `Papers.arxiv_1301_5850.exists_atomic_not_completelyRepresentable_of_omega0_le` (joint
  hypothesis non-vacuity witness: `Papers.arxiv_1301_5850.theorem_1_5_hypotheses_nonvacuous`); see
  [Formalization Notes](#formalization-notes).
- **Theorem 2.2** (`completereppolyadic2.tex:567-569`, `arXiv:1301.5850v1`): Disproved under all
  standing and local hypotheses for Keisler's equality-free logic $\mathfrak{L}$ with infinitary
  predicates by `Papers.arxiv_1301_5850.not_theorem_2_2` and
  `Papers.arxiv_1301_5850.not_exists_atomicModel_boundedRangeTheory` (joint hypothesis
  non-vacuity witness: `Papers.arxiv_1301_5850.theorem_2_2_hypotheses_nonvacuous`); see
  [Formalization Notes](#formalization-notes).
- **Statement `OTT`** (`completereppolyadic2.tex:608-618`, `arXiv:1301.5850v1`): Disproved (even
  under the strengthened substitution-invariance hypothesis $\prod \mathsf{s}_\tau X = 0$ for all
  $\tau \in {}^\alpha \alpha$ from `completereppolyadic2.tex:617`) by
  `Papers.arxiv_1301_5850.not_omitting_types_theorem`; see
  [Formalization Notes](#formalization-notes).

Downstream results not formalized (depend on refuted Theorem 1.5): **Corollary 1.6**
(`completereppolyadic2.tex:536-537`, `arXiv:1301.5850v1`).

## Module Map

| Module | Contents | Source correspondence (`completereppolyadic2.tex`) |
| :--- | :--- | :--- |
| `Papers/arxiv_1301_5850/Defs.lean` | `PolyadicAlgebra`, `PolyadicHom`, full and generalized polyadic set algebras (`Set (α → U)` and `Set (Σ i, α → U i)`), `IsRepresentablePolyadicAlgebra` | Definition 1.1 (`L243-280`), set-algebra semantics (`L282-295`) |
| `Papers/arxiv_1301_5850/Representations.lean` | Point ultrafilters in `StoneSpectrum A`, `IsAtomicPolyadicHom`, `IsCompletePolyadicHom`, `HasCompleteRepresentation`, Lemma 1.2 (`isAtomicPolyadicHom_iff_isCompletePolyadicHom`, `isAtomic_of_hasCompleteRepresentation`), `NeatReduct` / `OrdinalNeatReduct`, degree/cardinality invariants, Stone-space nowhere-density lemmas | Lemma 1.2 (`L323-325`), Definition 1.3 (`L333-343`), Definition 1.4 (`L348-361`), Topological Facts (1)–(2) (`L364-374`) |
| `Papers/arxiv_1301_5850/Counterexample.lean` | Bounded-range polyadic subalgebra `BoundedRangePA α ⊆ Set (α → ℕ)`, proof of atomicity, representability, and simplicity, and disproofs `not_theorem_1_5` and `not_omitting_types_theorem` (+ `theorem_1_5_hypotheses_nonvacuous`) | Refutation of Theorem 1.5 (`L380-382`) and `OTT` (`L608-618`) |
| `Papers/arxiv_1301_5850/KeislerLogic.lean` | Keisler's logic $\mathfrak{L}$ (`KeislerSignature`, `KeislerFormula`, `KeislerStructure`, `Satisfies`), complete/completable formulas, atomic theories and models, `LindenbaumAlgebra`, and disproof `not_theorem_2_2` (+ `theorem_2_2_hypotheses_nonvacuous`) | Definition 2.1 (`L554-564`), $\mathfrak{Fm}_T$ (`L565-571`), refutation of Theorem 2.2 (`L567-569`) |
| `Papers/arxiv_1301_5850.lean` | Top-level umbrella re-exporting all modules | Whole formalization |
