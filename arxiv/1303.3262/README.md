# Enhanced Johnson Noise Key Distribution Over the Smart Grid With Switched Filters (`arXiv:1303.3262`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Kirchhoff-Law-Johnson-(like)-Noise (KLJN) single-loop security model,
switched-filter box network realization, all-to-all non-overlapping key-exchange protocol, exact
chromatic-number optimality, and quadratic scaling analysis from Gonzalez, Kish, Balog, and
Enjeti (`arXiv:1303.3262`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Information theoretically secure, enhanced Johnson noise based key distribution over the smart grid with switched filters*
- **Author(s)**: Elias Gonzalez, Laszlo B. Kish, Robert S. Balog, Prasad Enjeti
- **Copyright**: Copyright © 2013 Elias Gonzalez, Laszlo B. Kish, Robert S. Balog, Prasad Enjeti (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1303.3262 (`arXiv:1303.3262v4`); DOI: https://doi.org/10.1371/journal.pone.0070206
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, circuit truth tables, graph-connectivity
properties, protocol correctness and optimality theorems, algebraic derivations (Equations
(1)–(17)), worked examples ($N = 7$ and $N = 8$), timing calculations, and asymptotic scaling
results of Sections 1.1, 2.1, 2.2, 2.2.1, and 2.2.2 of `arXiv:1303.3262`. Section 3
("Limitations of the study, open questions, and future work") consists of qualitative engineering
discussion (tap-changing transformers, cable resistance, filter-control attacks) rather than
formal mathematical claims, aside from the quadratic scaling bound formalized in `Protocol.lean`
and `Scaling.lean`.

Key upstream carriers reused directly:

- `Mathlib.Combinatorics.SimpleGraph.Hasse` (`SimpleGraph.pathGraph`),
  `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected` (`SimpleGraph.Reachable`),
  `Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex` (`SimpleGraph.Coloring`,
  `SimpleGraph.chromaticNumber`, `SimpleGraph.IsClique.card_le_chromaticNumber`)
- `Cslib.Probability.PMF` (`PMF.uniformOfFintype`, `PMF.posteriorDist`,
  `PMF.posteriorDist_eq_prior_of_outputIndist`)
- `Cslib.Crypto.Protocols.PerfectSecrecy.{Defs,Basic,Encryption}` (`EncScheme`,
  `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_iff_ciphertextIndist`)
- `CslibFrontier.Crypto.Computational.KeyExchange` (`KeyExchange`, `KeyExchange.Correct`,
  `KeyExchange.realView`, `KeyExchange.idealView`)

## Modules

- [`Papers/arxiv_1303_3262.lean`](Papers/arxiv_1303_3262/) — root re-export module for
  `Papers.arxiv_1303_3262`.
- [`Papers/arxiv_1303_3262/KLJN.lean`](Papers/arxiv_1303_3262/KLJN.lean) — Section 1.1 & Equation (1): idealized
  single-loop KLJN Johnson noise formulas, loop resistance recovery, Alice/Bob bit recovery,
  passive-eavesdropper indistinguishability, unconditional posterior secrecy, `n`-bit
  `KeyExchange` real-vs-ideal view identity, one-time-pad perfect secrecy, and the `1 / 2`
  secure bit-exchange event probability.
- [`Papers/arxiv_1303_3262/SwitchedFilter.lean`](Papers/arxiv_1303_3262/SwitchedFilter.lean) — Section 2.1, Tables 1–4,
  and Figures 2–6: switched filter-box truth tables and circuit graphs over
  `SimpleGraph.pathGraph (N + 1)`, uninterrupted power delivery (`f_p`), inactive-host KLJN
  isolation, exact characterization of realized non-overlapping peer-to-peer KLJN loops, and
  Figure 7 / Figure 13 specializations.
- [`Papers/arxiv_1303_3262/Protocol.lean`](Papers/arxiv_1303_3262/Protocol.lean) — Section 2.2: host pairs, loop wire
  segments, overlap conflict graphs, the nearest-neighbor-first scheduling protocol as a
  `SimpleGraph.Coloring`, exact switched-filter realization of every round, midpoint single-loop
  barrier (`d > N / 2`), and exact per-distance and global chromatic-number optimality via
  wire-segment congestion cliques.
- [`Papers/arxiv_1303_3262/Scaling.lean`](Papers/arxiv_1303_3262/Scaling.lean) — Sections 2.2.1–2.2.2, Equations
  (2)–(17), and Figures 7–21: Gauss summation identities, odd and even closed-form KE counts,
  clarification/counterexample and peak-index repair of Equations (4)–(8), worked `N = 7` and
  `N = 8` examples, protocol timing formulas (`10 kHz`, `100`-bit keys), asymptotic `N² / 4`
  scaling, and an end-to-end joint witness.

## Source-to-Lean Correspondence

| Source item (`arXiv:1303.3262`) | Lean declaration(s) (`Papers.arxiv_1303_3262`) |
| :--- | :--- |
| Sec. 1.1, Eq. (1) | `KLJNParams`, `KLJNParams.meanSqVoltage`, `KLJNParams.meanSqCurrent`, `KLJNParams.loopResistance_of_meanSqVoltage`, `KLJNParams.loopResistance_of_meanSqCurrent` |
| Sec. 1.1, bit recovery & secrecy | `KLJNParams.channelMeasurement_eq_iff`, `KLJNParams.alice_recovers_bob_bit`, `KLJNParams.bob_recovers_alice_bit`, `KLJNParams.kljn_information_theoretic_secrecy`, `KLJNParams.kljnKeyExchange_correct`, `KLJNParams.kljnKeyExchange_realView_eq_idealView`, `KLJNParams.kljnBitOTP_perfectlySecret` |
| Sec. 2.1, Tables 1–4 & Figs. 3, 5, 6 | `Band`, `HostState`, `FilterId`, `filterAllows`, `table1_state1_kljn_filters`, `table2_state1_power_filter`, `table3_state2_kljn_filter`, `table4_state2_power_filter`, `filterBoxGraph`, `chainGridGraph` |
| Sec. 2.1, Reqs. (i)–(ii) & Figs. 2, 4, 7, 13 (non-overlapping loops) | `interHost_adj_iff_pathGraph`, `power_connected_between_hosts`, `inactive_leftKLJN_isolated`, `inactive_rightKLJN_isolated`, `kljn_hostPower_isolated`, `kljn_right_left_reachable_iff`, `kljn_active_loops_nonoverlapping`, `allActive_kljn_loops`, `endpointsOnly_kljn_loops` |
| Secs. 2.2 & 2.2.2, bit-exchange rate & timing | `secureBitEvent_prob`, `tauKLJN`, `cycleDuration_tenKHz`, `bitExchangeDuration_tenKHz`, `keDuration_tenKHz_100bit`, `networkDuration_seven_tenKHz_100bit`, `networkDuration_eight_tenKHz_100bit` |
| Sec. 2.2, protocol, midpoint barrier & filter realization | `HostPair`, `card_hostPair`, `nonOverlapping_iff`, `overlapGraph`, `distOverlapGraph`, `protocolColoring`, `distProtocolColoring`, `roundPairs_card`, `nearestNeighbor_simultaneous_loops`, `pastMidpoint_single_loop`, `pastMidpoint_roundPairs_card`, `roundConfig_realizes_roundPairs`, `roundConfig_delivers_power` |
| Sec. 2.2 & Sec. 3.1, per-distance & global optimality | `crossingPairs_isClique`, `crossingPairs_card`, `distOverlapGraph_chromaticNumber`, `stepKE_le_of_distColoring`, `overlapGraph_chromaticNumber`, `totalKE_le_of_coloring` |
| Secs. 2.2.1–2.2.2, Eqs. (6), (14) | `gauss_sum_nat_mul_two`, `gauss_sum_nat`, `gauss_sum_real` |
| Sec. 2.2.1, odd `N` formula & `N = 7` (Figs. 7–13) | `totalKE_odd_nat`, `totalKE_odd_real`, `totalKE_odd_double_gauss`, `odd_double_gauss_repaired_real`, `stepKE_seven_pattern`, `totalKE_seven`, `card_hostPair_seven` |
| Sec. 2.2.1, Eqs. (4)–(5), (7)–(8) note | `eq4_algebraic_identity_real`, `eq8_algebraic_identity_real`, `totalKE_odd_sub_eq4_rhs`, `totalKE_odd_ne_eq4_rhs`, `counterexample_eq4_seven` |
| Sec. 2.2.2, even `N` formula, Eqs. (9)–(17) & `N = 8` (Figs. 14–21) | `totalKE_even_nat`, `totalKE_even_real`, `totalKE_even_double_gauss`, `even_eq16_eq17_real`, `stepKE_eight_pattern`, `totalKE_eight`, `eq9_eight_real`, `card_hostPair_eight` |
| Secs. 2.2.1, 2.2.2, 3.1, `N² / 4` scaling | `totalKE_real_exact`, `totalKE_real_bounds`, `totalKE_asymptotic_quarter_sq`, `smartGrid_protocol_joint_witness` |

## Formalization Notes

1. **Odd-$N$ derivation peak index in Section 2.2.1 (`arXiv:1303.3262`)**:
   The prose statement in Section 2.2.1 correctly gives the total KE count for
   odd network size $N$ as $\left(\frac{N+1}{2}\right)^2$, matching the worked $N = 7$ sum
   $1 + 2 + 3 + 4 + 3 + 2 + 1 = 16$. In the algebraic derivation that follows
   (Equations (2)–(5) and (7)–(8)), writing $N = 2n + 1$ yields
   $n = \frac{N-1}{2}$, and Equations (4), (5), (7), and (8) sum a pyramid peaking at
   $n = \frac{N-1}{2}$ instead of $n + 1 = \frac{N+1}{2}$, evaluating to
   $\left(\frac{N-1}{2}\right)^2$ (which gives $9$ rather than $16$ at $N = 7$). In
   `Scaling.lean`, we formalize both the algebraic identity itself
   (`Papers.arxiv_1303_3262.eq4_algebraic_identity_real`,
   `Papers.arxiv_1303_3262.eq8_algebraic_identity_real`), the discrepancy proof showing
   `totalKE N ≠ ((N - 1) / 2)²` for every odd $N$ (`Papers.arxiv_1303_3262.totalKE_odd_ne_eq4_rhs`
   and the concrete $N = 7$ witness `Papers.arxiv_1303_3262.counterexample_eq4_seven`), and the
   repaired double-Gauss derivation peaking at $\frac{N+1}{2}$
   (`Papers.arxiv_1303_3262.totalKE_odd_double_gauss`,
   `Papers.arxiv_1303_3262.odd_double_gauss_repaired_real`), establishing the exact odd-$N$
   protocol count `Papers.arxiv_1303_3262.totalKE_odd_real`.

2. **Loop resistance convention in Equation (1) (Section 1.1, `arXiv:1303.3262`)**:
   Equation (1) uses a single symbol $R_{\mathrm{loop}}$ in both the channel mean-square voltage
   and current formulas without writing the resistor combination formula explicitly. In
   `KLJN.lean`, we formalize the literal single-$R_{\mathrm{loop}}$ Equation (1) recovery
   identities (`KLJNParams.loopResistance_of_meanSqVoltage`,
   `KLJNParams.loopResistance_of_meanSqCurrent`) and also model the physical parallel
   ($R_A R_B / (R_A + R_B)$) and series ($R_A + R_B$) loop resistances of the KLJN circuit; both
   satisfy identical strict three-level ordering, partner-bit recovery, and passive-eavesdropper
   indistinguishability (`KLJNParams.parallelResistance_eq_iff`,
   `KLJNParams.seriesResistance_eq_iff`, `KLJNParams.channelMeasurement_eq_iff`).
