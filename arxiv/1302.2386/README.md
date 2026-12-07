# Multi-Channel System Reliability and Controlled-Invariance Entropy (`arXiv:1302.2386`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Getachew K Befekadu, *On a connection between the reliability of multi-channel systems and the notion of controlled-invariance entropy* (`arXiv:1302.2386`, `main.tex`).

All formalized definitions, positive theorems, non-vacuity witnesses, and formal refutations in `Papers/arxiv_1302_2386/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Because two foundational geometric-control results in Section 2.2 of the preprint (Corollary 1 and Theorem 2) do not hold as stated under their own standing hypotheses, this formalization proves all sound definitions and theorems in full and provides formal standard-Lean-axioms disproofs (paired with standing-hypothesis non-vacuity witnesses) for those claims rather than introducing conditional wrappers for strictly dependent downstream claims; see `## Formalization Notes` below.

## Source & Attribution

- **Title**: *On a connection between the reliability of multi-channel systems and the notion of controlled-invariance entropy*
- **Author(s)**: Getachew K Befekadu
- **Copyright**: Copyright © 2013 Getachew K Befekadu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1302.2386 (`arXiv:1302.2386v2`); arXiv math.DS (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every disproof and counterexample below is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, paired with explicit verification that all standing and local hypotheses are jointly inhabited on genuine non-degenerate systems.

### 1. Corollary 1 (`\label{C1}`, Eq. (8), `main.tex:208-213`, `arXiv:1302.2386`)

**Compiled claim.** If a subspace $\mathscr{V} \subset \mathscr{X}$ is $(A, B_{\neg j})$-invariant for every $j \in \mathcal{N} \cup \{0\}$, then there exists a nonempty class of maps $\mathcal{K} \ni K$ satisfying

$$\mathcal{K} \subseteq \left\{ (K_1, \ldots, K_N) \in \prod_{j \in \mathcal{N}} \mathbb{R}^{r_j \times n} \;\middle|\; \left(A + \sum_{i \in \mathcal{N}_{\neg j}} B_i K_i\right) \mathscr{V} \subset \mathscr{V}, \quad \forall j \in \mathcal{N} \cup \{0\} \right\}.$$

**Mathematical obstruction.** Theorem 1 yields a *mode-dependent* feedback tuple $K^{(j)}$ for each $j$, whereas Eq. (8) requires a *single* feedback tuple $K = (K_1, \dots, K_N)$ (or even a single state-dependent map $K : \mathscr{V} \to \mathscr{U}$) to work simultaneously for nominal mode $j = 0$ and every single-channel failure mode $j \in \mathcal{N}$. Subtracting the invariance inclusions for $j = 0$ and $j = i_0$ gives $B_{i_0} K_{i_0} v \in \mathscr{V}$ for every channel $i_0 \in \mathcal{N}$ and $v \in \mathscr{V}$, which forces open-loop $(A)$-invariance $A \mathscr{V} \subseteq \mathscr{V}$.

**Formal Lean 4 proofs (`Papers/arxiv_1302_2386/Refutations.lean`).**
- `Papers.arxiv_1302_2386.eq8_simultaneous_friend_implies_isAInvariant` and `Papers.arxiv_1302_2386.eq8_nonlinear_friend_implies_isAInvariant`: any simultaneous linear or nonlinear feedback map satisfying Eq. (8) across `none` and all `some i` forces `IsAInvariant A V`.
- `Papers.arxiv_1302_2386.corollary1_standing_hypotheses_nonvacuous`: verifies on a $2$-state, $2$-channel double integrator ($A = \begin{pmatrix}0&0\\1&0\end{pmatrix}$, $B_0 = B_1 = e_1$, $\mathscr{X} = \mathbb{R}^2$, $\mathscr{U}_i = \mathbb{R}$, $\mathscr{V} = \mathrm{span}\{e_0\}$) that admissible controls are nonempty, $\bot < \mathscr{V} < \mathscr{X}$, and $\mathscr{V}$ is $(A, B_{\neg j})$-invariant for all $j \in \{\mathrm{none}, \mathrm{some}\,0, \mathrm{some}\,1\}$.
- `Papers.arxiv_1302_2386.corollary1_concrete_eq8_set_empty`, `Papers.arxiv_1302_2386.corollary1_disproof`, and `Papers.arxiv_1302_2386.corollary1_disproof_proper`: prove that Eq. (8)'s set is empty on the concrete witness and negate the literal universal claim (including the strict-inclusion variant $\bot < \mathscr{V} < \mathscr{X} < \mathbb{R}^3$ on a $3$-state embedding).
- **Strictly dependent downstream claim (not formalized; no conditional wrapper):** Corollary 2 (`\label{C2}`, Eqs. (17)–(19), `main.tex:306-319`, whose invariant target $\tilde{\mathscr{V}}_{\mathcal{K}}^*$ in Eq. (18) explicitly depends on Corollary 1's simultaneous feedback set $\mathcal{K}$).

### 2. Theorem 2 (`\label{T2}`, Eqs. (9)–(12) and gap compactness, `main.tex:218-239`, `arXiv:1302.2386`)

Theorem 2 combines four structural claims about the supremal channelwise subspaces $\mathscr{V}_j^* = \sup \mathfrak{I}_j(A, B_{\neg j}; \mathscr{X})$ ($j \in \mathcal{N}$) that do not hold in general, demonstrated on the $5$-state, $2$-channel counterexample verified non-vacuous in `Papers.arxiv_1302_2386.theorem2_standing_hypotheses_nonvacuous` ($A e_0 = e_3$, $A e_1 = e_4$, $A e_2 = A e_3 = A e_4 = 0$, $B_0 = e_3$, $B_1 = e_4$, proper $3$-dimensional $\mathscr{X} = \mathrm{span}\{e_0, e_1, e_2\}$, giving $\mathscr{V}_0^* = \mathrm{span}\{e_1, e_2\} \neq \bot$, $\mathscr{V}_1^* = \mathrm{span}\{e_0, e_2\} \neq \bot$, and $\mathscr{V}_0^* \cap \mathscr{V}_1^* = \mathrm{span}\{e_2\} \neq \bot$):

1. **Non-lattice claim (`main.tex:219-220, 226`):** `Papers.arxiv_1302_2386.theorem2_lattice_disproof` proves that $\mathfrak{V} = \{\mathscr{V}_0^*, \mathscr{V}_1^*\}$ is an incomparable $2$-element antichain closed under neither $+$ nor $\cap$ (hence does not form a lattice). Note also that `main.tex:226` refers to undefined symbols $\mathscr{V}_{\neg j}$ and $\mathscr{V}_{\neg j}^*$.
2. **Non-uniqueness in $\tilde{\mathscr{V}}$ (Eqs. (9), (11)–(12), `main.tex:219-222, 231-237`):** `Papers.arxiv_1302_2386.theorem2_eq9_uniqueness_disproof` proves that on the $5$-state system $\tilde{\mathscr{V}}$ contains at least two distinct elements ($\bot$ and $\mathrm{span}\{e_2\}$), and `Papers.arxiv_1302_2386.theorem2_eq9_uniqueness_disproof_fullSpace` proves on the $2$-state system with $\mathscr{X} = \mathbb{R}^2$ that $\tilde{\mathscr{V}}$ contains two distinct *nonzero* elements ($\mathrm{span}\{e_0\}$ and $\mathbb{R}^2$). Note also that `main.tex:221, 232` appends an unbound quantifier $\exists\, u_{\neg j} \in \mathscr{U}_{\neg j}$.
3. **Range inclusion $\mathrm{Im}\, B_j \subset \mathscr{V}_j^*$ and closed-loop formula (`main.tex:223, 238`):** `Papers.arxiv_1302_2386.theorem2_range_and_formula_disproof` proves $\mathrm{Im}\, B_0 \not\subseteq \mathscr{V}_0^*$, and that for every feedback tuple $K$, both the smallest $(A + B_1 K_1)$-invariant subspace containing $\mathrm{Im}\, B_0$ (`main.tex:238`) and the supremal $(A + B_1 K_1, B_0)$-invariant subspace inside $\mathrm{Im}\, B_0$ (`main.tex:223`) differ from $\mathscr{V}_0^*$.
4. **Compactness in the gap metric (`main.tex:226-230`):** `Papers.arxiv_1302_2386.theorem2_gap_compactness_disproof` proves on $\mathbb{R}^2$ with $A = \begin{pmatrix}0&1\\0&0\end{pmatrix}$, $B = \begin{pmatrix}0\\1\end{pmatrix}$ that the $(A, B)$-invariant lines $\mathrm{span}\{(\tfrac{1}{k+1}, 1)\}$ converge in `euclideanSubspaceGap` (`Submodule.projectionGap`) to $\mathrm{span}\{e_1\}$, which is not $(A, B)$-invariant. Thus the family of $(A, B)$-invariant subspaces is neither closed nor compact in the gap metric. (Note also that `main.tex:228` indexes $\varrho_j(\mathscr{V}_0, \mathscr{V}_j)$ for the standard subspace gap metric.)
5. **Strictly dependent downstream claims (not formalized; no conditional wrappers):** Theorem 3 (`\label{T3}`, Eq. (16), `main.tex:289-301`, which explicitly assumes Theorem 2: `"Suppose that Theorem~\ref{T2} holds true"`) and Corollary 2 (`\label{C2}`, Eqs. (17)–(19), `main.tex:306-319`, stated as an immediate corollary of Theorem 3).

### 3. Minor Formulation Adjustments and Sound Remarks

1. **Definition 2 initial set and quantifier order (`main.tex:244-247`):**
   - `main.tex:244` asks for a subspace $\mathscr{F} \subset \tilde{\mathscr{V}}^*$ with nonempty interior. In any normed real vector space, every proper subspace has empty interior (`Papers.arxiv_1302_2386.interior_submodule_eq_empty_of_ne_top` and relative version `Papers.arxiv_1302_2386.interior_subtype_preimage_eq_empty_of_lt`).
   - `main.tex:244-247` places `there exists u ∈ C(T, ε, F, V*)` before Eq. (13) and `∀ x₀ ∈ F` at the end. As proved in `Papers.arxiv_1302_2386.literal_quantifier_order_breaks_union`, placing $\exists u \in \mathscr{C}$ outside $\forall x_0 \in \mathscr{F}$ causes the finite-union law (`main.tex:280`) to fail on compact singletons $F_1, F_2 \subseteq Q$.
   - `Papers.arxiv_1302_2386.IsSpanningControlSet` follows Colonius–Kawan (`ColKa09`, `ColKa11`) by taking an arbitrary initial set `F` and quantifier order `∀ x₀ ∈ F, ∃ u ∈ C`, under which `Papers.arxiv_1302_2386.hInv_biUnion_finset` holds unconditionally.
2. **Semigroup identity indices (`main.tex:257`):**
   - `main.tex:257` writes $\phi_{\neg j}(t + t_0, x_0, u_{\neg j}(t)) = \phi_{\neg j}(t, \phi_{\neg j}(t, x_0, u_{\neg j}(t)), u_{\neg j}(t_0 + \cdot))$, duplicating $t$ inside the nested state argument instead of $t_0$ and writing $u_{\neg j}(t)$ in place of the control function $u_{\neg j}(\cdot)$. `Papers.arxiv_1302_2386.multiChannelFlow_cocycle`, `Papers.arxiv_1302_2386.multiChannelFlow_shift`, and `Papers.arxiv_1302_2386.multiChannelFlow_semigroup` establish the exact variation-of-constants cocycle and time-shift semigroup laws.
3. **Theorem 1 proof notation (`main.tex:191-203`):**
   - `main.tex:191` writes $(A, \sum_{i \in \mathcal{N}_{\neg j}} B_i K_i) v^j$ for $(A + \sum_{i \in \mathcal{N}_{\neg j}} B_i K_i) v^j$, and `main.tex:195-202` extends pointwise selections $u_k^{\neg j} \in \mathscr{U}_{\neg j}$ linearly to $K_{\neg j}$ (requiring unconstrained input spaces $\mathbb{R}^{r_i}$). `Papers.arxiv_1302_2386.theorem1_channelInvariant_iff_friend` formalizes the exact linear feedback-friend equivalence over `[Field K]`.
4. **Concluding monotonicity remark (`main.tex:320-322`):**
   - The sound control/target monotonicity statement $h_{\mathrm{inv}}(\mathscr{F}, \tilde{\mathscr{V}}^*) \le h_{\mathrm{inv}}(\mathscr{F}, \tilde{\mathscr{V}}_{\mathcal{K}}^*)$ holds for arbitrary control sets and target subspaces independently of the disproved claims and is formalized in `Papers.arxiv_1302_2386.hInv_anti_target_anti_controls`.

## Module Structure

All declarations live in `namespace Papers.arxiv_1302_2386` and are exported by [Papers/arxiv_1302_2386.lean](Papers/arxiv_1302_2386/):

- [`Papers/arxiv_1302_2386/System.lean`](Papers/arxiv_1302_2386/System.lean): Multi-channel control system and $L_\infty$ admissible controls (Eqs. 1–2, `main.tex:155-166`), $(A)$- and $(A, B_{\neg j})$-invariance predicates (Definition 1, `main.tex:170-176`) reusing canonical `Matrix.IsControlledInvariant` (`PaperLib.Optimization.Control.DisturbanceDecoupling`) and bridged to `Matrix.outputNullingPreimage` (`PaperLib.Optimization.Control.StronglyControllable`), Euclidean coordinate equivalences, variation-of-constants trajectories (`Matrix.linearVariationOfConstants` from `PaperLib.Optimization.Control.Controllability.ContinuousGramian`, Eq. 14, `main.tex:249-255`), and repaired cocycle/semigroup identities (`main.tex:257`).
- [`Papers/arxiv_1302_2386/GeometricControl.lean`](Papers/arxiv_1302_2386/GeometricControl.lean): Controlled-invariant subspace families, arbitrary suprema, Wonham's ISA iteration, and Lemma 1 (`\label{L1}`, `main.tex:179-181`); feedback-friend equivalence via `Matrix.isControlledInvariant_iff_exists_friend` (`PaperLib.Optimization.Control.DisturbanceDecoupling`, Theorem 1, Eqs. 3–7, `main.tex:184-207`); simultaneous invariance inclusion (`main.tex:214-216`); and the Euclidean subspace gap metric via `Submodule.projectionGap` (`TauCeti.Analysis.InnerProductSpace.Projection.Gap`, Eq. 10, `main.tex:226-230`).
- [`Papers/arxiv_1302_2386/InvarianceEntropy.lean`](Papers/arxiv_1302_2386/InvarianceEntropy.lean): Spanning control sets (Definition 2, Eq. 13, `main.tex:243-248`) with standard Colonius–Kawan quantifier order, minimum spanning cardinality $r_{\mathrm{inv}}$ and Properties (i)–(ii) (`main.tex:260-264`), controlled-invariance entropy $h_{\mathrm{inv}}$ (Definition 3, Eq. 15, `main.tex:266-271`), existence of the $\epsilon \searrow 0$ limit (`main.tex:273-275`), Properties (i)–(ii) including the finite-union law (`main.tex:277-281`), sound target/control monotonicity (`main.tex:320-322`), zero/infinite entropy witnesses, and empty-interior / quantifier-order diagnostic lemmas.
- [`Papers/arxiv_1302_2386/Refutations.lean`](Papers/arxiv_1302_2386/Refutations.lean): Standard-Lean-axioms refutations and non-vacuity witnesses for Corollary 1 and Theorem 2.
- [`Papers/arxiv_1302_2386/formalization.yaml`](formalization.yaml): Machine-readable `v0.4` metadata and provenance manifest.

## Verification Scope

Every `.lean` module builds and passes scoped `runLinter --no-build` (including `auditAxioms`) and `module-system` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
