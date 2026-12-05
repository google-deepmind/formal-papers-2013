# Enhanced Secure Key Exchange Systems Based on the Johnson-Noise Scheme (`arXiv:1302.3901`)

Lean 4 (`v4.36.0`) formalization of Laszlo B. Kish, *"Enhanced secure key exchange systems based on the Johnson-noise scheme"* (`arXiv:1302.3901`, DOI: `10.2478/mms-2013-0017`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Enhanced secure key exchange systems based on the Johnson-noise scheme*
- **Author(s)**: Laszlo B. Kish
- **Copyright**: Copyright © 2013 Laszlo B. Kish (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1302.3901 (`arXiv:1302.3901`); DOI: https://doi.org/10.2478/mms-2013-0017
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_1302_3901.lean`](Papers/arxiv_1302_3901/): umbrella re-exporting all modules under `namespace Papers.arxiv_1302_3901`.
- [`Papers/arxiv_1302_3901/Circuit.lean`](Papers/arxiv_1302_3901/Circuit.lean): Kirchhoff's Loop Law, Johnson-noise spectra (Eqs. (1)–(3), (7)–(8)), single-source linear superposition (Eqs. (4)–(5)), repaired power transfer and Second Law balance (Eqs. (6a)–(6b)), iKLJN reduced-channel algebra (Eqs. (9)–(15)), repaired Section 3 ratios (Eqs. (20)–(21)), concrete counterexamples to the two literal algebraic discrepancies, and Section 3 instantaneous degeneracy.
- [`Papers/arxiv_1302_3901/GaussianSecurity.lean`](Papers/arxiv_1302_3901/GaussianSecurity.lean): Gaussian Johnson-noise probability model built on Mathlib's `ProbabilityTheory.gaussianReal`, `HasGaussianLaw`, `IndepFun`, `covariance`, and `InformationTheory.klDiv`; exact channel moments, voltage-current independence, joint Gaussian channel law symmetry, passive eavesdropper guessing probability `1 / 2`, iKLJN cross-correlations (Eqs. (16)–(19)), Gaussian independence identification, and an unconditional joint non-vacuity witness.
- [`Papers/arxiv_1302_3901/ExtendedProtocols.lean`](Papers/arxiv_1302_3901/ExtendedProtocols.lean): MKLJN antisymmetric neighbor-flipping checkerboard truth tables and spectral identifiability (Section 4), KKLJN perfect secrecy via `Cslib.Crypto.Protocols.PerfectSecrecy` and zero mutual information via `CslibFrontier.Probability.MutualInformation` alongside non-ideal piling-up advantage bounds (Section 5), KMKLJN / iMKLJN / iKKLJN / iKMKLJN combined protocols (Sections 6–7), Table 1 hardware/loop-count verification, and non-vacuity witness.
- [`Papers/arxiv_1302_3901/TransientProtocol.lean`](Papers/arxiv_1302_3901/TransientProtocol.lean): midpoint resistance initialization (Eq. (22)), adiabatic thermal equilibrium, finite-horizon random-walk `LH`/`HL` completion and adiabatic observable indistinguishability (`klDiv = 0`), and a concrete non-degenerate 2-step symmetric random-walk witness (Section 8).

## Correspondence to `arXiv:1302.3901`

| Source item (`paper.md`) | Lean declaration(s) in `Papers.arxiv_1302_3901` |
| :--- | :--- |
| §1.2, Eq. (1) (`paper.md:52`) | `johnsonVoltageSpectrum`, `johnsonVoltageVariance`, `kljnNoiseLaw` |
| §1.2, Eq. (2) (`paper.md:59`) | `channelVoltageSpectrum`, `channelVoltageMeanSq`, `integral_channelVoltage_sq` |
| §1.2, Eq. (3) (`paper.md:65`) | `channelCurrentSpectrum`, `channelCurrentMeanSq`, `integral_channelCurrent_sq` |
| §1.2, Eqs. (4)–(5) (`paper.md:71, 77`) | `superpositionVoltageSpectrum`, `superpositionVoltageSpectrum_add`, `integral_singleSource_voltage_sq` |
| §1.2, Eqs. (6a)–(6b) (`paper.md:83, 89`) | `transferredPower`, `transferredPower_eq`, `transferredPower_comm`, `transferredPower_net_eq_zero`, `eq6_literal_rhs_counterexample` |
| §1.2, passive Gaussian security (`paper.md:49, 93`) | `integral_channelVoltage_mul_channelCurrent`, `indepFun_channelVoltage_channelCurrent`, `map_channelPair_eq_prod_gaussianReal`, `kljnChannelLaw_comm`, `klDiv_kljnChannelLaw_swap`, `kljnChannelLaw_map_comm`, `passive_eavesdropper_success_prob_eq_half` |
| §1.2, Eqs. (7)–(8) & state separation (`paper.md:98, 104, 107`) | `channelVoltageMeanSq_diag`, `channelCurrentMeanSq_diag`, `channelVoltageMeanSq_strict_order`, `channelCurrentMeanSq_strict_order`, `kljnChannelLaw_distinguishable_states` |
| §2.1, Eqs. (9)–(11) (`paper.md:136, 144–145`) | `channelCurrent`, `channelVoltage`, `kirchhoff_loop_iff`, `channelCurrent_of_ratio`, `channelVoltage_of_ratio` |
| §2.1, Eqs. (12)–(15) (`paper.md:155–156, 165–166`) | `reducedCurrent`, `reducedVoltage`, `reducedCurrent_hyp1`, `reducedVoltage_hyp1`, `reducedCurrent_hyp2`, `reducedVoltage_hyp2`, `reducedCurrent_general`, `reducedVoltage_general` |
| §2.1, Eqs. (16)–(19) & independence (`paper.md:121, 169–184`) | `integral_uB_mul_reducedCurrent_hyp1`, `integral_uB_mul_reducedCurrent_hyp1_ne_zero`, `integral_uB_mul_reducedVoltage_hyp1`, `integral_uB_mul_reducedVoltage_hyp1_ne_zero`, `integral_uB_mul_reducedCurrent_hyp2`, `integral_uB_mul_reducedVoltage_hyp2`, `covariance_uB_reducedVoltage_eq_zero_iff`, `covariance_uB_reducedCurrent_eq_zero_iff`, `indepFun_uB_reducedVoltage_iff`, `indepFun_uB_reducedCurrent_iff` |
| §3, Eqs. (20)–(21) & degeneracy (`paper.md:194–210`) | `reducedVoltage_eq_neg_mul_reducedCurrent`, `reducedVoltage_div_reducedCurrent_hyp1`, `reducedVoltage_div_reducedCurrent_hyp2`, `reducedCurrent_div_reducedVoltage_eq_neg_inv`, `reduced_ratio_hyp1_eq_hyp2`, `eq20_eq21_literal_counterexample`, `kirchhoff_bob_invariant`, `instantaneous_resistor_degeneracy`, `no_instantaneous_resistance_estimator` |
| §4, MKLJN (`paper.md:214–216`) | `IsAntisymmetricTruthTable`, `IsNeighborFlippingTruthTable`, `checkerboardTruthTable`, `checkerboardTruthTable_antisymmetric`, `checkerboardTruthTable_neighborFlipping`, `mkljn_higher_resistor_insufficient`, `mkljn_bob_identifies_alice_voltageSpectrum`, `mkljn_bob_identifies_alice_currentSpectrum`, `mkljn_passive_security_pair`, `mkljn_secure_pairs_card` |
| §5, KKLJN (`paper.md:220–223`) | `kkljnBit`, `kkljnTruthTable`, `kkljnBitMaskScheme`, `kkljnBitMaskScheme_perfectlySecret`, `kkljnBitVecScheme_perfectlySecret`, `kkljnMaskedJoint`, `kkljn_mutualInfo_eq_zero_of_uniform_key`, `kkljn_pilingUp_advantage`, `kkljn_ideal_security_of_revealed_key` |
| §6–§7, KMKLJN / iMKLJN / iKKLJN / iKMKLJN (`paper.md:227, 231`) | `kmkljnTruthTable`, `kmkljnTruthTable_antisymmetric`, `kmkljnTruthTable_neighborFlipping`, `kmkljn_passive_security_pair`, `kmkljn_mutualInfo_eq_zero_of_uniform_key`, `imkljn_covariance_eq_zero_iff`, `imkljn_indepFun_iff` |
| §8, Eq. (22) & transient protocol (`paper.md:238–250`) | `transientInitResistance`, `transientInitResistance_mem_Ioo`, `transientInitResistance_dist_eq`, `transientInit_channelMeanSq`, `adiabatic_path_equilibrium`, `reachedTarget`, `stopAtTarget`, `transient_hitting_prob_eq_of_symmetric`, `transient_accept_prob_LH_eq_HL`, `transient_observable_law_LH_eq_HL`, `transient_restricted_observable_law_LH_eq_HL`, `transient_adiabaticVarianceProfile_klDiv_eq_zero` |
| §9, Table 1 (`paper.md:258–267`) | `ProtocolVariant`, `ProtocolVariant.resistorCount`, `ProtocolVariant.loopsToCompute`, `protocolVariant_loopsToCompute_eq_securePairs`, `protocolVariant_table1` |
| Non-vacuity witnesses | `kljn_gaussian_nonvacuity_witness`, `extendedProtocols_nonvacuity_witness`, `transient_randomWalk_nonvacuity_witness` |

## Upstream Libraries Used

- **Mathlib**: `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.HasGaussianLaw`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.covariance`, `InformationTheory.klDiv`, `MeasureTheory.Measure.prod`.
- **Cslib**: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.PerfectlySecret`, `Cslib.Crypto.Protocols.PerfectSecrecy.otp`, `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`, `Cslib.Probability.PMF.uniformOfFintype`.
- **CslibFrontier**: `Cslib.Probability.PMF.mutualInfo`, `Cslib.Probability.PMF.mutualInfo_eq_zero_iff` (`CslibFrontier.Probability.MutualInformation`).

## Formalization Notes

1. **Bandwidth factor in Eqs. (6a)–(6b) (`paper.md:83, 89`, `arXiv:1302.3901`)**:
   In the source paper, the defining middle expressions $S_{L,u,\mathrm{ch}}(f)\Delta f / R_H$ and $S_{H,u,\mathrm{ch}}(f)\Delta f / R_L$ include the noise-bandwidth factor $\Delta f$, whereas the right-hand sides write $4 k T_{\mathrm{eff}} \frac{R_L R_H}{(R_L + R_H)^2}$ without $\Delta f$. Substituting Eqs. (4)–(5) yields the dimensionally consistent power $4 k T_{\mathrm{eff}} \frac{R_L R_H}{(R_L + R_H)^2} \Delta f$. `Papers.arxiv_1302_3901.eq6_literal_rhs_counterexample` proves that the literal right-hand side differs from the defining left-hand side for concrete positive parameters ($k = T_{\mathrm{eff}} = 1$, $\Delta f = 2$, $R_L = 1$, $R_H = 2$), while `Papers.arxiv_1302_3901.transferredPower_eq` and `Papers.arxiv_1302_3901.transferredPower_comm` establish the repaired formula and the Second Law power balance $P_{L \to H} = P_{H \to L}$.

2. **Reciprocal resistance in Eqs. (20)–(21) (`paper.md:197, 207`, `arXiv:1302.3901`)**:
   Equations (20) and (21) write $U_{c,1}^*/I_{c,1}^* = -1/R_B$ and $U_{c,2}^*/I_{c,2}^* = -1/R_B$. Directly from Eqs. (12)–(15) (and Ohm's law, where voltage divided by current is resistance rather than conductance), the voltage-to-current ratio is $U_{c,k}^*/I_{c,k}^* = -R_B$ (while the conductance ratio $I_{c,k}^*/U_{c,k}^* = -1/R_B$). `Papers.arxiv_1302_3901.eq20_eq21_literal_counterexample` gives a concrete counterexample to the literal equations ($R_B = 2$, $\alpha = 3$, $u_A = 1$, $u_B = 0$), and `Papers.arxiv_1302_3901.reducedVoltage_div_reducedCurrent_hyp1`, `Papers.arxiv_1302_3901.reducedVoltage_div_reducedCurrent_hyp2`, and `Papers.arxiv_1302_3901.reducedCurrent_div_reducedVoltage_eq_neg_inv` prove the repaired identities. Both hypotheses still produce the exact same ratio (`Papers.arxiv_1302_3901.reduced_ratio_hyp1_eq_hyp2`), so Section 3's instantaneous degeneracy conclusion (`Papers.arxiv_1302_3901.instantaneous_resistor_degeneracy`, `Papers.arxiv_1302_3901.no_instantaneous_resistance_estimator`) holds unchanged.

3. **Minor notation and prose conventions in the source text**:
   - Eq. (16) (`paper.md:174`) omits angle brackets around $U_B^2$ on the right-hand side where $\langle U_B^2 \rangle$ is intended (as written explicitly in Eq. (17)); formalized with $\int U_B^2\,dP$ in `Papers.arxiv_1302_3901.integral_uB_mul_reducedCurrent_hyp1`.
   - The prose at `paper.md:169` repeats "incorrect assumption" where the second occurrence refers to the correct assumption, and `paper.md:194–207` labels $U_{c,1}^*/I_{c,1}^*$ as the "correctly deduced" ratio and $U_{c,2}^*/I_{c,2}^*$ as the "incorrectly deduced" ratio, inverting the Hypothesis-1 / Hypothesis-2 numbering of Section 2.1. Both hypotheses satisfy the same universal identity `Papers.arxiv_1302_3901.reducedVoltage_eq_neg_mul_reducedCurrent`.
   - Table 1 (`paper.md:262`) records `2` loops to compute for `iKLJN`/`iKKLJN` and `n(n - 1)` for `iMKLJN`/`iKMKLJN`, which equals the number of ordered secure resistor pairs `{(i, j) | i ≠ j}` (`Papers.arxiv_1302_3901.mkljn_secure_pairs_card`, `Papers.arxiv_1302_3901.protocolVariant_loopsToCompute_eq_securePairs`); for a fixed own resistor `R_j`, Bob identifies Alice's resistor by testing `n` candidate indices `i : Fin n` (`Papers.arxiv_1302_3901.imkljn_indepFun_iff`).

4. **Finite-horizon stochastic formulation of Section 8**:
   The qualitative continuous-time adiabatic random-walk protocol of Section 8 (`paper.md:238–250`) is formalized via exact midpoint equilibration (Eq. (22)), instantaneous adiabatic thermal balance along arbitrary positive continuous-time trajectories (`Papers.arxiv_1302_3901.adiabatic_path_equilibrium`), and a finite-horizon discrete-time stochastic walk model (`Fin (N + 1) → ℝ`) establishing exact `LH`/`HL` indistinguishability of completion/cancellation probabilities and full-horizon symmetric adiabatic observables (`Papers.arxiv_1302_3901.transient_adiabaticVarianceProfile_klDiv_eq_zero`), accompanied by the concrete 2-step random-walk witness `Papers.arxiv_1302_3901.transient_randomWalk_nonvacuity_witness`.
