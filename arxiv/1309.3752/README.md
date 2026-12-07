# Formalization of `arXiv:1309.3752v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sian-Jheng Lin and Wei-Ho Chung, *Novel Repair-by-Transfer Codes and Systematic Exact-MBR Codes with Lower Complexities and Smaller Field Sizes* (`arXiv:1309.3752v1`).

## Formalization Notes

1. **Generator-polynomial greatest common divisor and divisibility in Appendix A.1** (`manuscript.tex`, Appendix A.1, line 760):
   - **Original statement**: Appendix A defines two generator polynomials for an $(n, k, d)$ PSRS code ($k \le d < n$) over $\mathrm{GF}(q)$ with primitive element $\alpha$:
     $$g_0(x) = \prod_{j=0}^{n-k-1} (x - \alpha^j), \qquad g_1(x) = \prod_{j=0}^{n-d-1} (x - \alpha^j),$$
     with $c_0(x)$ divisible by $g_0(x)$, $c_1(x)$ divisible by $g_1(x)$, and total codeword polynomial $c(x) = c_0(x) + c_1(x)$. Section A.1 then states: *"As $g_0(x)$ and $g_1(x)$ are respectively the factors of $c_0(x)$ and $c_1(x)$, the $\gcd(g_0(x), g_1(x)) = g_0(x)$ is also the factor of the $c(x)$. Therefore the $(n,k,d)$ PSRS code is isomorphic to the $(n,d)$ RS code with the generator polynomial $g_0(x)$."*
   - **Note**: Because $k \le d$, we have $n - d \le n - k$, so $g_1(x)$ divides $g_0(x)$ rather than conversely (`psrsGenPoly1_dvd_psrsGenPoly0`). Hence $\gcd(g_0(x), g_1(x))$ is associated to $g_1(x)$ (which has degree $n - d$, matching an $(n, d)$ RS code), not $g_0(x)$ (which has degree $n - k$). Whenever $k < d$ and $c_1(x) \neq 0$, $g_0(x)$ has degree strictly greater than $n - d$ and need not divide $c(x)$.
   - **Counterexample (`Papers.arxiv_1309_3752.appendixA_gcd_counterexample`)**: Verified in `Papers/arxiv_1309_3752/Comparisons.lean` over $\mathrm{GF}(7) = \mathbb{Z}/7\mathbb{Z}$ with parameters $(n, k, d) = (6, 3, 4)$, primitive root $\alpha = 3$, systematic message $a = (0, 0, 0)$, and non-systematic message $b = (1)$. Then $c(x) = c_1(x) = x^2 - 4x + 3 = g_1(x)$ has degree $2$, whereas $\deg(g_0) = 3$, so $g_1(x) \mid c(x)$, $g_0(x) \nmid c(x)$, and $\gcd(g_0(x), g_1(x)) \neq g_0(x)$.
   - **Formalization**: Replacing $g_0(x)$ with $g_1(x)$ in those two sentences restores $\gcd(g_0(x), g_1(x)) \sim g_1(x)$ (`gcd_psrsGenPoly0_psrsGenPoly1`), $g_1(x) \mid c(x)$ (`psrsGenPoly1_dvd_psrsGenCodeword`), and the correspondence with an $(n, d)$ RS code of generator $g_1(x)$, yielding full erasure decoding uniqueness from any $d$ codeword coefficients (`psrsGenFullDecode_unique` in `Papers/arxiv_1309_3752/PSRS.lean`).

## Source & Attribution

- **Title**: *Novel Repair-by-Transfer Codes and Systematic Exact-MBR Codes with Lower Complexities and Smaller Field Sizes*
- **Author(s)**: Sian-Jheng Lin, Wei-Ho Chung
- **Copyright**: Copyright © 2013 Sian-Jheng Lin, Wei-Ho Chung (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1309.3752 (`arXiv:1309.3752v1`); arXiv cs.IT (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, constructions, algebraic theorems, worked examples, and diagram/table verifications compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no `sorry`s.

- **Covered mathematical content**:
  - **Sections 1.1–1.2 & 2.2** (`Papers/arxiv_1309_3752/Basic.lean`): regenerating code cut-set bound, MSR/MBR/RBT parameter identities, symmetric product-matrix Exact-MBR encoding, helper-node repair, and full data reconstruction.
  - **Section 2.1 & 5.1** (`Papers/arxiv_1309_3752/ShahRBT.lean`): Shah et al.'s complete-graph $K_n$ repair-by-transfer code (`Figure 1`), field-size reductions ($n \le \binom{n}{2}$ for $n \ge 3$, strict for $n \ge 4$), exact operation counts $k(n^2 - k^2)$ vs $(\binom{n}{2} - B)B$, cubic vs quartic bounds, and the $k = n/2$ crossover for even $n \ge 12$.
  - **Sections 3 & 3.1–3.2** (`Papers/arxiv_1309_3752/RepairByTransfer.lean`): skew-symmetric zero-diagonal congruence invariance (including characteristic $2$), block-triangular RBT encoding matrices via Vandermonde ($n \le q$) and extended Vandermonde ($n \le q + 1$), involutive symmetrization, zero-arithmetic node repair, full reconstruction, and Example 1 over $\mathrm{GF}(4)$.
  - **Sections 3.3–3.4** (`Papers/arxiv_1309_3752/SystematicRBT.lean`): systematic RBT construction via message-matrix remapping, systematic RS and Cauchy parity instantiations, and the balanced partial downloading policy using decision criterion $D(j, l)$ with exact download count $(n-1)k - \binom{k}{2}$ and verification of the $k=5, 6$ tables (`Figure 2`).
  - **Section 4.1 & Appendix A** (`Papers/arxiv_1309_3752/PSRS.lean`): polynomial-evaluation and generator-polynomial $(n, k, d)$ Partially Systematic Reed-Solomon (PSRS) codes, partial systematicity, and uniqueness/correctness of full ($d$-symbol) and partial ($k$-symbol) erasure decoding.
  - **Section 4.2** (`Papers/arxiv_1309_3752/SystematicExactMBR.lean`): systematic PSRS Exact-MBR encoding matrix $\Psi = [\Phi\ \Delta]$, rank conditions, feasibility over $\mathrm{GF}(q)$ whenever $n \le q$, node repair, full reconstruction, and Example 2 over $\mathrm{GF}(7)$.
  - **Section 4.3** (`Papers/arxiv_1309_3752/PartialDownloading.lean`): lower-triangular and upper-triangular partial downloading decoders, Example 3 over $\mathrm{GF}(7)$, and balanced two-round time-sharing.
  - **Section 5.2, Section 3.2–3.3 bridges & Appendix A** (`Papers/arxiv_1309_3752/Comparisons.lean`): Rashmi et al.'s Cauchy Exact-MBR construction and strict field-size range gap ($q + k - d < q$ when $k < d$), primitive-element bound $n \le q - 1$, end-to-end symmetrization/systematic visibility bridges, and a concrete counterexample for the Appendix A.1 generator-polynomial gcd statement (see `## Formalization Notes`).
- **Non-mathematical / empirical boundaries**: The Java wall-clock simulation benchmarks plotted in Section 5.1 (`Figure 3`) and Section 5.4 (`Figure 4`), along with external FFT implementation runtime citations in Section 4.1, are empirical/engineering measurements rather than mathematical theorems; the formalization verifies the exact algebraic operation counts and asymptotic polynomial bounds underlying those comparisons.

## Module Map

- `Papers/arxiv_1309_3752.lean` — root umbrella re-exporting all formalization modules.
- `Papers/arxiv_1309_3752/Basic.lean` — regenerating parameters and product-matrix Exact-MBR framework.
- `Papers/arxiv_1309_3752/RepairByTransfer.lean` — congruence RBT codes, symmetrization, repair, and Example 1.
- `Papers/arxiv_1309_3752/SystematicRBT.lean` — systematic RBT remapping and balanced partial downloading.
- `Papers/arxiv_1309_3752/PSRS.lean` — evaluation and generator-polynomial $(n, k, d)$ PSRS codes.
- `Papers/arxiv_1309_3752/SystematicExactMBR.lean` — PSRS Exact-MBR encoding matrix and Example 2.
- `Papers/arxiv_1309_3752/PartialDownloading.lean` — triangular partial downloading decoders, Example 3, and time-sharing.
- `Papers/arxiv_1309_3752/ShahRBT.lean` — Shah et al. complete-graph RBT code and complexity comparison.
- `Papers/arxiv_1309_3752/Comparisons.lean` — Rashmi et al. Cauchy comparison, primitive-root bound, end-to-end bridges, and Appendix A.1 counterexample.
- `## Formalization Notes` — documented source discrepancy and verified repair.
