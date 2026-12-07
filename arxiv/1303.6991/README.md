# Formalization of *On the maximal reduction of games*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and typographical notes encountered while formalizing Monica Patriche, *On the maximal reduction of games* (`arXiv:1303.6991v1`, dated `2013-03-27`, `main.tex`). Every substantive entry below is backed by a compiling Lean 4 counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_1303_6991/ErrataCounterexamples.lean) on genuine strategy spaces satisfying all standing and local assumptions of `arXiv:1303.6991v1`, together with amended theorems in [`PureReductions.lean`](Papers/arxiv_1303_6991/PureReductions.lean), [`MixedHierarchy.lean`](Papers/arxiv_1303_6991/MixedHierarchy.lean), and [`MixedReductions.lean`](Papers/arxiv_1303_6991/MixedReductions.lean).

---

### Substantive Statement Discrepancies

#### 1. Corollary 2, Lemma 4, and Corollary 3 (`arXiv:1303.6991v1`, lines 557–562, 598–605, 630–636)

- **Source statements**: Corollary 2 assumes a compact own-transfer upper continuous game; Lemma 4 and Corollary 3 assume a compact own-transfer weakly upper continuous game whose sections $u_i(\cdot, s_{-i})$ satisfy Property $\mathcal{M}$. All three conclude that whenever $G \rightarrow^* H$ (or $H = G$) and $y \succ_H x$, there exists $z^* \in H_i$ strictly dominating $x$ that is undominated in $G_i$.
- **Note**: None of these combinations of hypotheses implies the conclusion. First, Property $\mathcal{M}$ holds automatically for every real-valued function on any topological space (`hasPropertyM_of_linearOrder`): whenever $x \in \mathrm{cl}\{z \in X \mid u(z) \ge u(y)\}$ satisfies $\neg (u(y) \le u(x))$, the linear order on $\mathbb{R}$ gives $u(x) < u(y)$, so $x' = y$ satisfies $u(x') > u(x)$. Second, in Lemma 4's proof (lines 613–620), taking the intersection of closures $\bigcap_{s_{-i}} \mathrm{cl}\, Z(s_{-i})$ leaves points outside $\bigcap_{s_{-i}} Z(s_{-i})$, and even when $Z(s_{-i})$ is closed or transfer closed-valued, $f(\cdot) = u_i(\cdot, s_{-i}^*)$ only reaches a maximum for one fixed $s_{-i}^*$, not a strategy undominated against all opponent actions simultaneously.
- **Lean counterexample**: [`erratum_cor2_lemma4_cor3_counterexample`](Papers/arxiv_1303_6991/ErrataCounterexamples.lean#L150-L217) constructs the compact Hausdorff game `(ce1G, ce1Payoff)` on `[0, 2] × {0, 1}` where player `0` receives $x$ on $[0, 1)$, jumps to $10$ at $x = 2$ against $s_1 = 0$ (with $0$ on $[1, 2)$), and jumps to $10$ at $x = 1$ against $s_1 = 1$ (with $0$ on $(1, 2]$), while player `1` receives $0$. All sections are own-transfer upper continuous and satisfy Property $\mathcal{M}$, `ce1G →* ce1G` and `(1/2) ≻_G 0` hold, yet every dominator $z^* \in [0, 2]$ of $0$ must satisfy $z^* < 1$ and is therefore strictly dominated by $w = (z^* + 1)/2$.
- **Amended theorems**: Corollary 2, Lemma 4, and Corollary 3 are proved under own-upper-pseudocontinuity (`corollary2_repaired_upc`, `lemma4_repaired_upc`, `corollary3_repaired_upc`), and Corollary 2 is also proved under Property $K$ on Hausdorff spaces (`corollary2_repaired_propertyK`).

---

#### 2. Theorems 3(b) and 4(b), Corollary 4, and Theorem 11 separate-USC compactness (`arXiv:1303.6991v1`, lines 736–740, 800–818, 1201–1210)

- **Source statements**: Theorem 3(b) asserts existence and uniqueness of a nonempty compact maximal $(\rightarrow^{**})$-reduction for every compact own-transfer upper continuous game whose reductions $G \rightarrow H$ satisfy Property $K$ (omitting the intersection property stated in Theorem 3(a), although its proof at lines 748–778 uses the intersection property $Z_{-i}(x) = S_{-i}$ and $Z_i(x) = \bigcap_{s_{-i}} F_i(x, s_{-i})$). Corollary 4 extends Theorems 3(a)–(b) to upper pseudocontinuous games; Theorem 4(b) replaces the intersection property and Property $K$ by Property $\mathcal{M}$; and Theorem 11 claims that if each $G_i$ is a nonempty compact metric space and $u_i$ is upper semicontinuous in each argument with $\Delta(G) \hookrightarrow \Delta(H)$ (or a weakly dominating deleted extremum) for every $G \mapsto H$, then a unique nonempty maximal $(\mapsto^*)$-reduction $M$ exists and is compact.
- **Note**: Even on `[0, 1]^2` with **separately continuous** payoffs (which therefore satisfy own-upper-semicontinuity, own-upper-pseudocontinuity, own-transfer upper continuity, Property $K$ for every pure reduction $G \rightarrow H$, Property $\mathcal{M}$ on every section, $\Delta(G) \hookrightarrow \Delta(H)$ for every $G \mapsto H$, and weakly dominating deleted extrema for every $G \mapsto H$), the unique maximal pure reduction and unique maximal mixed reduction can fail to be compact.
- **Lean counterexample**: [`erratum_thm3b_cor4_thm4b_thm11_counterexample`](Papers/arxiv_1303_6991/ErrataCounterexamples.lean#L372-L585) constructs `(ce2G, ce2Payoff)` on `[0, 1] × [0, 1]` with player `0` payoff $u_0(0, y) = 0$ and $u_0(x, y) = x/4 + \max(0, 1 - |x - y|/x)$ for $x > 0$, and $u_1 = 0$. Every action $y \in (0, 1]$ uniquely maximizes $u_0(\cdot, y)$ over $[0, 1]$ (preventing elimination of $(0, 1]$), whereas $1 \succ_{(0, 1] \times [0, 1]} 0$, forcing any maximal pure or pure-to-mixed reduction to equal the non-compact set $((0, 1], [0, 1])$.
- **Amended theorems**:
  - Under the intersection property on compact own-transfer upper continuous or own-upper-pseudocontinuous games: `theorem3b_intersectionProperty`, `corollary4_upperPseudocontinuous_existsUnique`, and `theorem4b_intersectionProperty`.
  - Under joint continuity on compact games: `theorem3b_repaired_continuous` and `theorem4b_repaired_continuous`.
  - Intersection-free uniqueness of nonempty maximal consistent reductions under compact own-upper-pseudocontinuity: `theorem3a_repaired_upc`, `corollary4_upperPseudocontinuous`, and `theorem4a_repaired`.
  - For mixed reductions on compact jointly continuous Borel metric games: `theorem11_repaired_existence`, `theorem11_repaired_inclusion`, `theorem11_repaired_existsUnique`, and `theorem11_repaired_consistent`.

---

#### 3. Lemma 6 (`arXiv:1303.6991v1`, lines 922–927)

- **Source statement**: If $G \rightarrow^* H$ for a compact own-upper-semicontinuous game $G$ and $y \succ_H x$ for $x, y \in G_i$, then there exists a pure strategy $z^* \in H_i$ such that $\mu \nsucc_H z^* \succ_H x$ for every mixed strategy $\mu \in \Delta(G_i)$.
- **Note**: In the proof (lines 940–946), maximizing $u_i(\cdot, s_{-i}^*)$ over the superlevel set $Z = \{z \in G_i \mid \forall s_{-i} \in H_{-i},\, u_i(z, s_{-i}) \ge u_i(y, s_{-i})\}$ guarantees only that $z^*$ maximizes $u_i(\cdot, s_{-i}^*)$ on $Z$, not on all of $G_i$. A strategy $s_i \in G_i \setminus Z$ can achieve strictly higher payoff than $z^*$ against $s_{-i}^*$, allowing a convex mixture of strategies outside $Z$ to strictly dominate $z^*$ across all $s_{-i} \in H_{-i}$, even in finite games.
- **Lean counterexample**: [`erratum_lemma6_counterexample`](Papers/arxiv_1303_6991/ErrataCounterexamples.lean#L656-L733) constructs a $4 \times 2$ finite game `(ce3G, ce3Payoff)` over $\mathbb{R}$ (hence a compact Borel metric game) with $H = G$, where player `0`'s rows pay $(0, 0), (1, 1), (4, 0), (0, 4)$ and player `1` receives $0$. Here `1 ≻_G 0`, `z^* = 1` is the unique pure strategy dominating `0`, yet the mixture `ce3Half23 = (1/2)δ_2 + (1/2)δ_3` yields expected payoff `2 > 1` against both opponent actions, so `ce3Half23 ≻_G 1`.
- **Amended theorems**: Replacing the pure maximizer $z^* \in H_i$ by a mixed maximizer $\mu^* \in \Delta(H_i)$ holds under $\Delta(G) \hookrightarrow^* \Delta(H)$ (`lemma6_repaired_ambIterated`) or under $G \mapsto^* H$ with measurable $H_i$ and a weakly dominating deleted extremum (`lemma6_repaired_maxElim`).

---

#### 4. Theorem 8(i), first implication (`arXiv:1303.6991v1`, line 1026)

- **Source statement**: Theorem 8(i) asserts $(G \Rightarrow H) \Longrightarrow (G \rightarrow H)$ (alongside $(G \rightrightarrows H) \Longrightarrow (G \mapsto H)$ and $(\Delta(G) \Rrightarrow \Delta(H)) \Longrightarrow (\Delta(G) \hookrightarrow \Delta(H))$).
- **Note**: Under $(G \Rightarrow H)$, a deleted strategy $x \in G_i \setminus H_i$ need only be strictly dominated by some $y \in H_i$ relative to the reduced opponent set $H_{-i}$, which does not imply strict dominance relative to the full opponent set $G_{-i}$ required for $(G \rightarrow H)$. (The valid implications from $(G \Rightarrow H)$ are $(G \Rightarrow H) \Longrightarrow (G \rightrightarrows H) \Longrightarrow (G \mapsto H)$.)
- **Lean counterexample**: [`erratum_thm8_i_counterexample`](Papers/arxiv_1303_6991/ErrataCounterexamples.lean#L759-L772) exhibits the finite $2 \times 2$ coordination game `(coordG, coordPayoff)` over $\mathbb{R}$ with $H = (\{0\}, \{0\})$ (`coordH0`), where $0 \succ_H 1$ (giving $G \Rightarrow H$) while $u_i(0, 1) = 0 < 1 = u_i(1, 1)$ (so $1$ is not strictly dominated in $G$, falsifying $G \rightarrow H$).
- **Formalization**: The valid implications of Theorem 8(i)–(iii) are formalized in `MixedHierarchy.lean` as `theorem8_part1_subToAmb`, `theorem8_part1_subMixedToAmbMixed`, `theorem8_part2`, and `theorem8_part3`.

---

#### 5. Theorem 11, uniqueness under next-stage iteration $A_t \mapsto A_{t+1}$ (`arXiv:1303.6991v1`, lines 1201–1210)

- **Source statement**: Using the one-step relation $A \mapsto B$ (where eliminated strategies are dominated relative to the **next** stage $B_{-i}$, Definition 22(ii)), Theorem 11 asserts that every compact own-upper-semicontinuous metric game with $\Delta(G) \hookrightarrow \Delta(H)$ (or deleted extrema) for all $G \mapsto H$ has a unique nonempty maximal $(\mapsto^*)$-reduction.
- **Note**: Unlike Dufwenberg–Stegeman's pure reduction $A \rightarrow B$ (where dominance is checked relative to the **current** stage $A_{-i}$), checking dominance relative to the next stage $B_{-i}$ violates order independence even on finite games, independently of the compactness issue in Item 2.
- **Lean counterexample**: [`erratum_thm11_nextStage_nonunique`](Papers/arxiv_1303_6991/ErrataCounterexamples.lean#L843-L897) verifies on the finite $2 \times 2$ coordination game `(coordG, coordPayoff)` over $\mathbb{R}$ (satisfying all hypotheses of Theorem 11 on compact Borel metric strategy sets) that every $G \mapsto H$ satisfies $\Delta(G) \hookrightarrow \Delta(H)$ and the deleted-extremum condition, yet both $H^{(0)} = (\{0\}, \{0\})$ (`coordH0`) and $H^{(1)} = (\{1\}, \{1\})$ (`coordH1`) are maximal $(\mapsto^*)$-reductions.
- **Amended theorems**: Replacing next-stage dominance by previous-stage dominance (`IsMixedWrtPrevReduction`, where eliminated strategies in $A_t \setminus A_{t+1}$ are dominated relative to $A_t$) and assuming joint continuity on compact Borel metric strategy sets restores existence, universal inclusion of the fast-reduction limit inside all iterated reductions, and uniqueness among compact maximal and compact-stage consistent reductions (`theorem11_repaired_existence`, `theorem11_repaired_inclusion`, `theorem11_repaired_existsUnique`, `theorem11_repaired_consistent`).

---

### Typographical and Cross-Reference Notes

- **Definition 11 (line 435)**: Prints `$f(z_0)$` instead of `$f(z)$` on the right-hand side of `limsup_{y → z_0} f(y) < f(z)` and omits "if for all $z \in X$"; formalized with the standard Morgan–Scalzo quantifier and bound (`isUpperPseudocontinuousLimsup_iff_isUpperPseudocontinuous`).
- **Lemma 3, Corollary 1, Corollary 2 (lines 485, 551, 560–561)**: Print `$z \nsucc_H z^* \succ_H z$` (or $\succ_G z$) for `$z \nsucc_H z^* \succ_H x$` (matching line 501); lines 558 and 738 print "own-transfer upper semicontinuous" for "own-transfer upper continuous".
- **Example 1 (lines 535, 537)**: Line 535 prints `$[\frac{3}{2}, 1]$` for `$[\frac{3}{2}, 2]$`; line 537 sets `$z_0 = y$` for `$y \in [1, 2]$`, whereas at $y = 1$ the set $\{z \in [0, 2] \mid u_1(z, s) \ge u_1(1, s) = 2\} = (0, 2]$ is not compact, which is amended by taking $z_0 = \frac{3}{2}$ for all $y \in (0, 1]$ (`example1_hasPropertyK`).
- **Example 3 (lines 708, 715)**: Print `$[0, x] \cap \mathbb{Q}$` instead of `$[0, 1] \cap \mathbb{Q}$` in the formulas for $Z_1(x)$ and $F_1(x, s_2)$ when $x \in \mathbb{R} \setminus \mathbb{Q}$ (`example3_hasIntersectionProperty`).
- **Theorem 3(a) and Theorem 4(a) (lines 728–734, 806–812)**: Theorem 3(a) holds unconditionally as stated without compactness or Hausdorff separation (`theorem3a_exact`), and Theorem 4(a) holds without assuming Property $\mathcal{M}$ (`theorem4a_intersectionProperty`).
- **Corollary 5 and Definition 20 (lines 904, 916)**: Write $u_i(\mu_i, s_{-i})$ inside the integrand $\int u_i(\mu_i, s_{-i})\,d\mu_i(s_i)$ instead of $u_i(s_i, s_{-i})$.
- **Definition 22(iv)–(v) (lines 1014, 1018)**: Print `$y \succ_H m$` instead of `$\mu \succ_H m$`.
- **Theorem 9 proof (line 1068)**: Writes `$\mu_x \succ_{\Delta(H)} x \Longrightarrow \mu_x \succ_{\Delta(H)} \delta_x$` instead of `$\mu_x \succ_H x$` / `$\delta_x$`.
- **Lemma 8, Corollary 8, and Theorem 11 proofs (lines 1149, 1195, 1228, 1238, 1269)**: Line 1149 cites "Corollary 2" for Corollary 5; line 1195 cites "Theorem 6" for Theorem 10 / Corollary 6; line 1228 cites "Corollary 4" for Corollary 6; line 1238 writes `$G \rightrightarrows H$` for `$G \mapsto H$`; and line 1269 prints `$\cap_{t \in C(t)_i}$` for `$\bigcap_{t \ge 0} C(t)_i$`.

## Source & Attribution

- **Title**: *On the maximal reduction of games*
- **Author(s)**: Monica Patriche
- **Copyright**: Copyright © 2013 Monica Patriche (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1303.6991 (`arXiv:1303.6991v1`, arXiv math.OC, dated `2013-03-27`; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable definitions, examples, remarks, lemmas, theorems, and corollaries in Sections 2–4 of Monica Patriche, *On the maximal reduction of games* (`main.tex`, `arXiv:1303.6991v1`, `2013-03-27`). (Section 1 is an informal introduction and Section 5 consists of concluding remarks.)

- **Routine hypotheses made explicit**: Nonemptiness of the compact domain `K` in the Tian–Zhou generalized Weierstrass theorem (`theorem1_tian_zhou_weierstrass`); boundedness below (`BddBelow`) of upper-semicontinuous payoff functions/sections in Robson's weak semicontinuity lemma and its corollaries (`lemma5_robson_limsup_integral_le`, `corollary5_upperSemicontinuous_mixedPayoff`, and `lemma6_repaired_*`); measurability of `G_j` and `H_j` (explicitly matching the Subsection 4.2 setting `(G_i, \mathcal{G}_i)` with `H_i \in \mathcal{G}_i`) together with measurability/boundedness of payoffs `u_i` (`theorem7_part1`, `theorem8_part2`, `theorem8_part3`, `theorem10_sub_of_deleted_max`, `corollary6_amb_of_deleted_max`, `corollary8_maxElim_mixed_dufwenberg_stegeman`); and explicit target nonemptiness `∀ j, (H j).Nonempty` in `theorem8_part3` (ensuring `MixedStrictDominatesOpp` holds when testing against nonempty opponent subgames).
- **Substantive statement discrepancies and repairs**: Five statements in `arXiv:1303.6991v1` are disproved as stated by compiling counterexamples on genuine strategy spaces satisfying all standing and local assumptions of the paper, and each is accompanied by amended theorems establishing valid hypotheses. See `## Formalization Notes` for exact citations and mathematical details.

## Section-to-Module Mapping

| Source section | Lean module | Summary of formalization |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_1303_6991.lean`](Papers/arxiv_1303_6991/) | Re-exports all five paper submodules under `Papers.arxiv_1303_6991` |
| §2 Preliminaries (lines 243–442) | [`Preliminaries.lean`](Papers/arxiv_1303_6991/Preliminaries.lean) | Preference & normal-form games, Nash equilibria, parings, strict dominance, reductions, transfer upper continuity, Tian–Zhou theorem, upper pseudocontinuity, and concrete game witnesses |
| §3 Generalizations of Dufwenberg–Stegeman Lemma (lines 443–819) | [`PureReductions.lean`](Papers/arxiv_1303_6991/PureReductions.lean) | Property $K$, Property $\mathcal{M}$, Examples 1–3, Dufwenberg–Stegeman uniqueness & existence (Theorem 2), consistent reductions, the intersection property, exact Theorems 3(a) & 4(a), and repaired existence/uniqueness (Theorems 3(b) & 4(b), Corollaries 2–4) |
| §§4.1–4.2 Measurable Spaces & Mixed Reduction Hierarchy (lines 820–920, 949–1115) | [`MixedHierarchy.lean`](Papers/arxiv_1303_6991/MixedHierarchy.lean) | Subspace $\sigma$-algebra, Dirac measures, finite representation (Theorem 5), Prokhorov compactness (Theorem 6), weak convergence, Robson's lemma & Corollary 5, and mixed dominance & reduction hierarchy (Theorems 7–10, Corollary 6) |
| §§4.3–4.4 Mixed Dufwenberg–Stegeman & Maximal Reductions (lines 922–947, 1116–1280) | [`MixedReductions.lean`](Papers/arxiv_1303_6991/MixedReductions.lean) | Amended Lemma 6, finite & semicontinuous mixed Dufwenberg–Stegeman lemmas (Lemmas 7–8, Corollaries 7–8), and amended Theorem 11 under previous-stage dominance and joint continuity |
| §§3–4 Discrepancies | [`ErrataCounterexamples.lean`](Papers/arxiv_1303_6991/ErrataCounterexamples.lean) | Compiling counterexamples for Corollary 2 / Lemma 4 / Corollary 3 (`[0, 2] × {0, 1}`), Theorem 3(b) / Corollary 4 / Theorem 4(b) / Theorem 11 separate-USC compactness (`[0, 1]^2`), Lemma 6 (finite `4 × 2` over `ℝ`), Theorem 8(i) (finite `2 × 2` coordination over `ℝ`), and Theorem 11 next-stage uniqueness (finite `2 × 2` over `ℝ`) |

## Main Mathematical Highlights & Repairs

- **Exact Section 3 uniqueness results**: `theorem3a_exact` establishes Theorem 3(a) directly in its stated generality (without compactness or Hausdorff separation), and `theorem4a_intersectionProperty` establishes Theorem 4(a) without requiring Property $\mathcal{M}$ (which holds vacuously for every real-valued function, `hasPropertyM_of_linearOrder`).
- **Repaired Section 3 existence and maximality theorems**: Because own-transfer (weak) upper continuity and Property $\mathcal{M}$ do not guarantee compact superlevel sets or maximal pure dominators (`erratum_cor2_lemma4_cor3_counterexample`), `PureReductions.lean` repairs Corollary 2, Lemma 4, and Corollary 3 via own-upper-pseudocontinuity (or Property $K$ on $T_2$ spaces), and repairs Theorems 3(b), 4(b), and Corollary 4 via the intersection property (`theorem3b_intersectionProperty`, `corollary4_upperPseudocontinuous_existsUnique`, `theorem4b_intersectionProperty`) or joint continuity (`theorem3b_repaired_continuous`, `theorem4b_repaired_continuous`), together with intersection-free uniqueness under own-upper-pseudocontinuity (`theorem3a_repaired_upc`, `corollary4_upperPseudocontinuous`, `theorem4a_repaired`).
- **Mixed reductions and amended Theorem 11**: `MixedHierarchy.lean` and `MixedReductions.lean` formalize the mixed dominance hierarchy (Theorems 7–10, Corollary 6), repair Lemma 6 with an undominated mixed maximizer $\mu^* \in \Delta(H_i)$ (`lemma6_repaired_ambIterated`, `lemma6_repaired_maxElim`), and establish existence and uniqueness of a compact nonempty maximal reduction for compact Borel metric games with jointly continuous payoffs under previous-stage dominance `IsMixedWrtPrevReduction` (`theorem11_repaired_existence`, `theorem11_repaired_inclusion`, `theorem11_repaired_existsUnique`, `theorem11_repaired_consistent`), complemented by concrete finite and interval witnesses (`mixedOnlyWitness_lemma7`, `compactIntervalWitness_theorem11`).
