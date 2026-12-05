module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Gonzalez, Laszlo B. Kish, Robert
   Balog, Prasad Enjeti, "Information theoretically secure, enhanced Johnson noise based key
   distribution over the smart grid with switched filters", arXiv:1303.3262,
   https://arxiv.org/abs/1303.3262, DOI: https://doi.org/10.1371/journal.pone.0070206. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_1303_3262.KLJN
public import Papers.arxiv_1303_3262.Protocol

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact KE Counts, Double-Gauss Derivations, Examples, and Scaling Analysis

Formalizes Sections 2.2, 2.2.1, and 2.2.2 (`paper.md`, Equations (2)–(17) and Figures 7–21) of
Gonzalez–Kish–Balog–Enjeti (`arXiv:1303.3262`):

- Gauss's counting method (Equations (6) and (14)).
- Exact odd-size formula `totalKE (2n + 1) = (n + 1)² = ((N + 1) / 2)²` (Section 2.2.1, prose
  formula and double-Gauss derivation).
- Formalization note on Equations (4), (5), (7), and (8): while the algebraic identity
  `1 + … + n + … + 1 = n² = ((N - 1) / 2)²` holds for `n = (N - 1) / 2`, it undercounts the
  odd-`N` protocol (`totalKE N = ((N + 1) / 2)²`) by `N` (e.g., `16 ≠ 9` at `N = 7`), proved
  explicitly together with the repaired peak-`(N + 1) / 2` double-Gauss derivation.
- Exact even-size formula `totalKE (2n) = n (n + 1) = N² / 4 + N / 2` and Equations (9)–(17).
- Concrete paper examples `N = 7` (`[1, 2, 3, 4, 3, 2, 1]`, `16` KEs, `32 s`) and `N = 8`
  (`[1, 2, 3, 4, 4, 3, 2, 1]`, `20` KEs, `40 s`).
- Tight quadratic bounds and asymptotic scaling `totalKE N / (N² / 4) → 1`.
- End-to-end non-degenerate joint witnesses combining `KLJN`, `SwitchedFilter`, `Protocol`, and
  `Scaling`.

## Main definitions

- `Papers.arxiv_1303_3262.tauKLJN`, `Papers.arxiv_1303_3262.cycleDuration`,
  `Papers.arxiv_1303_3262.bitExchangeDuration`, `Papers.arxiv_1303_3262.keDuration`,
  `Papers.arxiv_1303_3262.networkDuration`: protocol timing formulas (`paper.md`, Section 2.2).

## Main results

- `Papers.arxiv_1303_3262.gauss_sum_nat`, `Papers.arxiv_1303_3262.gauss_sum_real`: Gauss's
  summation identity (Equations (6) and (14)).
- `Papers.arxiv_1303_3262.totalKE_odd_nat`, `Papers.arxiv_1303_3262.totalKE_odd_real`,
  `Papers.arxiv_1303_3262.odd_double_gauss_repaired_real`: exact KE count `((N + 1) / 2)²` and
  repaired double-Gauss derivation for odd network size `N` (Section 2.2.1).
- `Papers.arxiv_1303_3262.eq4_algebraic_identity_real`,
  `Papers.arxiv_1303_3262.eq8_algebraic_identity_real`,
  `Papers.arxiv_1303_3262.totalKE_odd_ne_eq4_rhs`,
  `Papers.arxiv_1303_3262.counterexample_eq4_seven`: algebraic verification and disproof of the
  off-by-one `((N - 1)/2)²` formula in Equations (4)–(8) as a count for odd-`N` protocol steps
  (`16 ≠ 9` at `N = 7`).
- `Papers.arxiv_1303_3262.totalKE_even_nat`, `Papers.arxiv_1303_3262.totalKE_even_real`:
  exact KE count `N² / 4 + N / 2` for even network size `N` (Section 2.2.2, Equations (9)–(17)).
- `Papers.arxiv_1303_3262.totalKE_asymptotic_quarter_sq`: asymptotic quadratic scaling
  `totalKE N / (N² / 4) → 1` as `N → ∞`.
- `Papers.arxiv_1303_3262.networkDuration_seven_tenKHz_100bit`,
  `Papers.arxiv_1303_3262.networkDuration_eight_tenKHz_100bit`: `32 s` (`N = 7`) and `40 s`
  (`N = 8`) for `100`-bit keys at `B_kljn = 10 kHz`.
-/

public section

namespace Papers.arxiv_1303_3262

open Filter
open scoped Topology

/-- Gauss's counting identity in `ℕ` (multiplied by `2`; `paper.md`, Equations (6) and (14)):
`2 * ∑ k ∈ Icc 1 m, k = m * (m + 1)`. -/
theorem gauss_sum_nat_mul_two (m : ℕ) : (∑ k ∈ Finset.Icc 1 m, k) * 2 = m * (m + 1) := by
  have hshift : ∑ k ∈ Finset.Icc 1 m, k = ∑ k ∈ Finset.range (m + 1), k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m), zero_add]
    rfl
  rw [hshift, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

/-- Gauss's counting identity in `ℕ` (`paper.md`, Equations (6) and (14)):
`1 + 2 + … + m = m (m + 1) / 2`. -/
theorem gauss_sum_nat (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) / 2 := by
  have h := gauss_sum_nat_mul_two m
  omega

/-- Gauss's counting identity in `ℝ` (`paper.md`, Equations (6) and (14)):
`1 + 2 + … + m = m (m + 1) / 2`. -/
theorem gauss_sum_real (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  have hnat : ((∑ k ∈ Finset.Icc 1 m, k) * 2 : ℕ) = m * (m + 1) := gauss_sum_nat_mul_two m
  have hreal : (((∑ k ∈ Finset.Icc 1 m, k) * 2 : ℕ) : ℝ) = ((m * (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- Symmetric pyramid sum identity in `ℕ`:
`(1 + … + (m - 1)) + m + ((m - 1) + … + 1) = m²` for `m ≥ 1`. -/
theorem pyramid_sum_nat {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Icc 1 (m - 1), k) + m + (∑ k ∈ Finset.Icc 1 (m - 1), k) = m ^ 2 := by
  have h2 := gauss_sum_nat_mul_two (m - 1)
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [hsub] at h2
  have hsq : (m - 1) * m + m = m ^ 2 := by
    calc
      (m - 1) * m + m = (m - 1 + 1) * m := by ring
      _ = m * m := by rw [hsub]
      _ = m ^ 2 := (sq m).symm
  omega

/-- Section 2.2.1 (`paper.md`): exact total KE count for odd network size `N = 2n + 1`:
`totalKE (2n + 1) = (n + 1)²`. -/
theorem totalKE_odd_nat (n : ℕ) : totalKE (2 * n + 1) = (n + 1) ^ 2 := by
  rw [totalKE_eq_mid_mul]
  have h1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  have h2 : (2 * n + 1 + 2) / 2 = n + 1 := by omega
  rw [h1, h2, sq]

/-- Section 2.2.1 (`paper.md`, prose formula): for odd `N`, the total KE count in `ℝ` equals
`((N + 1) / 2)²`. -/
theorem totalKE_odd_real {N : ℕ} (hN : Odd N) :
    (totalKE N : ℝ) = (((N : ℝ) + 1) / 2) ^ 2 := by
  rcases hN with ⟨n, rfl⟩
  rw [totalKE_odd_nat]
  push_cast
  ring

/-- Double-Gauss decomposition of `totalKE (2n + 1)` into ascending steps `1, …, n`, midpoint
peak `n + 1 = (N + 1) / 2`, and descending steps `n, …, 1` (repaired Equations (4)–(8)). -/
theorem totalKE_odd_double_gauss (n : ℕ) :
    totalKE (2 * n + 1) =
      (∑ k ∈ Finset.Icc 1 n, k) + (n + 1) + (∑ k ∈ Finset.Icc 1 n, k) := by
  rw [totalKE_odd_nat]
  have h := pyramid_sum_nat (m := n + 1) (Nat.le_add_left 1 n)
  simpa only [Nat.add_sub_cancel] using h.symm

/-- Repaired real double-Gauss derivation for odd `N` with true peak `(N + 1) / 2`
(correcting Equations (7)–(8) of `paper.md` to match `totalKE N = ((N + 1) / 2)²`). -/
theorem odd_double_gauss_repaired_real {N : ℕ} (hN : Odd N) :
    ((((N : ℝ) + 1) / 2) * (((N : ℝ) + 1) / 2 - 1)) / 2 + ((N : ℝ) + 1) / 2 +
        ((((N : ℝ) + 1) / 2) * (((N : ℝ) + 1) / 2 - 1)) / 2 =
      (totalKE N : ℝ) := by
  rw [totalKE_odd_real hN]
  ring

/-- Literal algebraic identity written in Equations (4), (5), (7), and (8) of `paper.md` for
`n = (N - 1) / 2` (`N = 2n + 1 ≥ 3`): valid as an identity for the `(N - 2)`-term pyramid
summing up to `n = (N - 1) / 2`, though off by one from the `N`-term protocol sum. -/
theorem eq4_algebraic_identity_real {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) :
    (∑ k ∈ Finset.Icc 1 ((N - 1) / 2 - 1), (k : ℝ)) + (((N : ℝ) - 1) / 2) +
        (∑ k ∈ Finset.Icc 1 ((N - 1) / 2 - 1), (k : ℝ)) =
      (((N : ℝ) - 1) / 2) ^ 2 := by
  rcases hN with ⟨n, rfl⟩
  have hn : 1 ≤ n := by omega
  have hdiv : (2 * n + 1 - 1) / 2 = n := by omega
  rw [hdiv]
  have hnat := pyramid_sum_nat hn
  have hreal :
      ((((∑ k ∈ Finset.Icc 1 (n - 1), k) + n +
          ∑ k ∈ Finset.Icc 1 (n - 1), k : ℕ) : ℝ)) = ((n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  have hhalf : (((2 * n + 1 : ℕ) : ℝ) - 1) / 2 = (n : ℝ) := by
    push_cast
    ring
  rw [hhalf]
  exact hreal

/-- Algebraic simplification in Equation (8) of `paper.md` as a real identity. -/
theorem eq8_algebraic_identity_real (N : ℝ) :
    (((N - 1) / 2) * ((N - 1) / 2 - 1)) / 2 + (N - 1) / 2 +
        (((N - 1) / 2) * ((N - 1) / 2 - 1)) / 2 =
      ((N - 1) / 2) ^ 2 := by
  ring

/-- Formalization note discrepancy (`paper.md`, Section 2.2.1, Equations (4)–(8)): for every odd
`N = 2n + 1`, the actual protocol KE count `(n + 1)²` exceeds the Equation (4)–(8) right-hand
side `n² = ((N - 1) / 2)²` by exactly `2n + 1 = N`. -/
theorem totalKE_odd_sub_eq4_rhs (n : ℕ) :
    totalKE (2 * n + 1) = n ^ 2 + (2 * n + 1) := by
  rw [totalKE_odd_nat]
  ring

/-- Disproof of the Equation (4)–(8) right-hand side as the odd-`N` protocol KE count: for every
odd `N`, `totalKE N ≠ ((N - 1) / 2)²`. -/
theorem totalKE_odd_ne_eq4_rhs {N : ℕ} (hN : Odd N) :
    (totalKE N : ℝ) ≠ (((N : ℝ) - 1) / 2) ^ 2 := by
  rcases hN with ⟨n, rfl⟩
  rw [totalKE_odd_nat]
  push_cast
  have hdiff : ((n : ℝ) + 1) ^ 2 - ((2 * (n : ℝ) + 1 - 1) / 2) ^ 2 = 2 * (n : ℝ) + 1 := by ring
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  linarith

/-- Concrete counterexample at the paper's own worked example `N = 7` (`paper.md`, Section 2.2.1):
the protocol takes `16` KEs (matching line 233 and `((7 + 1)/2)² = 16`), whereas Equations (4)–(8)
evaluate to `((7 - 1)/2)² = 9 ≠ 16`. -/
theorem counterexample_eq4_seven :
    totalKE 7 = 16 ∧ (((7 : ℝ) - 1) / 2) ^ 2 = 9 ∧
      (totalKE 7 : ℝ) ≠ (((7 : ℝ) - 1) / 2) ^ 2 := by
  refine ⟨by rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, totalKE_odd_nat]; norm_num, by norm_num,
    totalKE_odd_ne_eq4_rhs ⟨3, rfl⟩⟩

/-- Worked example `N = 7` (`paper.md`, Figures 7–13, Section 2.2.1): per-step KE sequence
`[1, 2, 3, 4, 3, 2, 1]`. -/
theorem stepKE_seven_pattern : (List.range' 1 7).map (stepKE 7) = [1, 2, 3, 4, 3, 2, 1] := by
  simp only [List.range', List.map_cons, List.map_nil, stepKE_eq_min]
  decide

/-- Worked example `N = 7` (`paper.md`, Section 2.2.1): total KE count is `16`. -/
theorem totalKE_seven : totalKE 7 = 16 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, totalKE_odd_nat]
  norm_num

/-- Worked example `N = 7`: the `8` hosts form `28` distinct pairs, covered in `16` KEs. -/
theorem card_hostPair_seven : Fintype.card (HostPair 7) = 28 := by
  rw [card_hostPair]
  decide

/-- Section 2.2.2 (`paper.md`, Equations (10)–(17)): exact total KE count for even network size
`N = 2n`: `totalKE (2n) = n (n + 1)`. -/
theorem totalKE_even_nat (n : ℕ) : totalKE (2 * n) = n * (n + 1) := by
  rw [totalKE_eq_mid_mul]
  have h1 : (2 * n + 1) / 2 = n := by omega
  have h2 : (2 * n + 2) / 2 = n + 1 := by omega
  rw [h1, h2]

/-- Section 2.2.2 (`paper.md`, Equations (12)–(17)): for even `N`, the total KE count in `ℝ`
equals `N² / 4 + N / 2`. -/
theorem totalKE_even_real {N : ℕ} (hN : Even N) :
    (totalKE N : ℝ) = (N : ℝ) ^ 2 / 4 + (N : ℝ) / 2 := by
  rcases hN with ⟨n, rfl⟩
  have h2 : n + n = 2 * n := by omega
  rw [h2, totalKE_even_nat]
  push_cast
  ring

/-- Double-Gauss decomposition of `totalKE (2n)` (`paper.md`, Equations (12)–(16)):
`1 + 2 + … + n + n + … + 2 + 1 = n (n + 1)`. -/
theorem totalKE_even_double_gauss (n : ℕ) :
    totalKE (2 * n) = (∑ k ∈ Finset.Icc 1 n, k) + (∑ k ∈ Finset.Icc 1 n, k) := by
  rw [totalKE_even_nat]
  have h := gauss_sum_nat_mul_two n
  omega

/-- Double-Gauss steps in Equations (16)–(17) of `paper.md` for even `N`, equal to `totalKE N`. -/
theorem even_eq16_eq17_real {N : ℕ} (hN : Even N) :
    (((N : ℝ) / 2) * ((N : ℝ) / 2 + 1)) / 2 + (((N : ℝ) / 2) * ((N : ℝ) / 2 + 1)) / 2 =
        ((N : ℝ) / 2) * ((N : ℝ) / 2 + 1) ∧
      ((N : ℝ) / 2) * ((N : ℝ) / 2 + 1) = (totalKE N : ℝ) := by
  rw [totalKE_even_real hN]
  constructor <;> ring

/-- Worked example `N = 8` (`paper.md`, Figures 14–21, Section 2.2.2): per-step KE sequence
`[1, 2, 3, 4, 4, 3, 2, 1]`. -/
theorem stepKE_eight_pattern : (List.range' 1 8).map (stepKE 8) = [1, 2, 3, 4, 4, 3, 2, 1] := by
  simp only [List.range', List.map_cons, List.map_nil, stepKE_eq_min]
  decide

/-- Worked example `N = 8` (`paper.md`, Equation (9), Section 2.2.2): total KE count is `20`. -/
theorem totalKE_eight : totalKE 8 = 20 := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, totalKE_even_nat]

/-- Verification of Equation (9) at `N = 8`: `totalKE 8 = 8² / 4 + 8 / 2 = 20`. -/
theorem eq9_eight_real :
    (totalKE 8 : ℝ) = (8 : ℝ) ^ 2 / 4 + (8 : ℝ) / 2 ∧ (8 : ℝ) ^ 2 / 4 + (8 : ℝ) / 2 = 20 := by
  rw [totalKE_eight]
  norm_num

/-- Worked example `N = 8`: the `9` hosts form `36` distinct pairs, covered in `20` KEs. -/
theorem card_hostPair_eight : Fintype.card (HostPair 8) = 36 := by
  rw [card_hostPair]
  decide

/-- Unified exact real formula for all `N : ℕ`:
`totalKE N = N² / 4 + N / 2 + (if Odd N then 1 / 4 else 0)`. -/
theorem totalKE_real_exact (N : ℕ) :
    (totalKE N : ℝ) = (N : ℝ) ^ 2 / 4 + (N : ℝ) / 2 + if Odd N then 1 / 4 else 0 := by
  rcases Nat.even_or_odd N with hev | hodd
  · have hnot : ¬ Odd N := Nat.not_odd_iff_even.mpr hev
    simp only [hnot, ↓reduceIte, add_zero]
    exact totalKE_even_real hev
  · simp only [hodd, ↓reduceIte]
    rw [totalKE_odd_real hodd]
    ring

/-- Tight quadratic sandwich bounds for every `N ≥ 1`:
`N² / 4 < totalKE N ≤ N² / 4 + N / 2 + 1 / 4`. -/
theorem totalKE_real_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 / 4 < (totalKE N : ℝ) ∧
      (totalKE N : ℝ) ≤ (N : ℝ) ^ 2 / 4 + (N : ℝ) / 2 + 1 / 4 := by
  rw [totalKE_real_exact]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  split_ifs <;> constructor <;> linarith

/-- Asymptotic quadratic scaling (`paper.md`, Sections 2.2.1, 2.2.2, and 3.1):
`totalKE N` is asymptotically equivalent to `N² / 4` as `N → ∞`. -/
theorem totalKE_asymptotic_quarter_sq :
    Tendsto (fun N : ℕ ↦ (totalKE N : ℝ) / ((N : ℝ) ^ 2 / 4)) atTop (𝓝 1) := by
  have hupper : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 3 * (1 / (N : ℝ))) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
    have h2 : Tendsto (fun N : ℕ ↦ 3 * (1 / (N : ℝ))) atTop (𝓝 (3 * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
    simpa only [mul_zero, add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have ⟨hl, _⟩ := totalKE_real_bounds hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℝ) < (N : ℝ) ^ 2 / 4 := by positivity
    rw [le_div_iff₀ hden, one_mul]
    exact le_of_lt hl
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have ⟨_, hu⟩ := totalKE_real_bounds hN
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hden : (0 : ℝ) < (N : ℝ) ^ 2 / 4 := by positivity
    rw [div_le_iff₀ hden]
    have hmul : (1 + 3 * (1 / (N : ℝ))) * ((N : ℝ) ^ 2 / 4) =
        (N : ℝ) ^ 2 / 4 + 3 * (N : ℝ) / 4 := by
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp
    rw [hmul]
    linarith

/-- Noise correlation time `τ_kljn = 1 / B_kljn` (`paper.md`, Section 2.2). -/
noncomputable def tauKLJN (bKLJN : ℝ) : ℝ := 1 / bKLJN

/-- Single clock-cycle noise-statistics duration `100 τ_kljn` (`paper.md`, Section 2.2). -/
noncomputable def cycleDuration (bKLJN : ℝ) : ℝ := 100 * tauKLJN bKLJN

/-- Expected duration of one secure bit exchange `200 τ_kljn` (using the `1 / 2` event
probability of `secureBitEvent_prob`; `paper.md`, Section 2.2). -/
noncomputable def bitExchangeDuration (bKLJN : ℝ) : ℝ := 200 * tauKLJN bKLJN

/-- Duration of one KLJN key exchange period (KE) for a key of length `keyLen` bits:
`200 * keyLen * τ_kljn` (`paper.md`, Section 2.2). -/
noncomputable def keDuration (bKLJN : ℝ) (keyLen : ℕ) : ℝ :=
  (keyLen : ℝ) * bitExchangeDuration bKLJN

/-- Total time to arm a size-`N` chain network with independent `keyLen`-bit keys for every pair
of hosts under uniform pessimistic KE duration (`paper.md`, Section 2.2). -/
noncomputable def networkDuration (N : ℕ) (bKLJN : ℝ) (keyLen : ℕ) : ℝ :=
  (totalKE N : ℝ) * keDuration bKLJN keyLen

/-- At `B_kljn = 10 kHz`, one clock cycle (`100 τ_kljn`) takes `0.01 s`
(`paper.md`, Section 2.2). -/
theorem cycleDuration_tenKHz : cycleDuration 10000 = 1 / 100 := by
  unfold cycleDuration tauKLJN
  norm_num

/-- At `B_kljn = 10 kHz`, one bit exchange (`200 τ_kljn`) takes on average `0.02 s`
(`paper.md`, Section 2.2). -/
theorem bitExchangeDuration_tenKHz : bitExchangeDuration 10000 = 1 / 50 := by
  unfold bitExchangeDuration tauKLJN
  norm_num

/-- At `B_kljn = 10 kHz` and `100`-bit keys, one KE period takes `2 s` (`paper.md`, Section 2.2). -/
theorem keDuration_tenKHz_100bit : keDuration 10000 100 = 2 := by
  unfold keDuration bitExchangeDuration tauKLJN
  norm_num

/-- At `B_kljn = 10 kHz` and `100`-bit keys, arming the `N = 7` network (`16` KEs) takes `32 s`
(`paper.md`, Section 2.2). -/
theorem networkDuration_seven_tenKHz_100bit : networkDuration 7 10000 100 = 32 := by
  unfold networkDuration
  rw [totalKE_seven, keDuration_tenKHz_100bit]
  norm_num

/-- At `B_kljn = 10 kHz` and `100`-bit keys, arming the `N = 8` network (`20` KEs) takes `40 s`
(`paper.md`, Section 2.2.2). -/
theorem networkDuration_eight_tenKHz_100bit : networkDuration 8 10000 100 = 40 := by
  unfold networkDuration
  rw [totalKE_eight, keDuration_tenKHz_100bit]
  norm_num

/-- End-to-end non-degenerate joint witness on the paper's `N = 7` and `N = 8` smart grids:
optimal chromatic numbers `16` and `20`, exact switched-filter realization of round `(d = 3, r = 0)`
at `N = 7` (pairing `(0, 3)` and `(3, 6)` with uninterrupted power delivery), and `100`-bit
information-theoretically secure KLJN key exchange on `canonicalKLJNParams`. -/
theorem smartGrid_protocol_joint_witness :
    (overlapGraph 7).chromaticNumber = 16 ∧
      (overlapGraph 8).chromaticNumber = 20 ∧
      (chainGridGraph 7 (roundConfig 7 3 0) .kljn).Reachable (⟨0, by omega⟩, .rightKLJN)
        (⟨3, by omega⟩, .leftKLJN) ∧
      (chainGridGraph 7 (roundConfig 7 3 0) .kljn).Reachable (⟨3, by omega⟩, .rightKLJN)
        (⟨6, by omega⟩, .leftKLJN) ∧
      (chainGridGraph 7 (roundConfig 7 3 0) .power).Reachable (⟨0, by omega⟩, .hostPower)
        (⟨7, by omega⟩, .hostPower) ∧
      canonicalKLJNParams.kljnKeyExchange.Correct := by
  refine ⟨?_, ?_, ?_, ?_, ?_, canonicalKLJNParams.kljnKeyExchange_correct⟩
  · rw [overlapGraph_chromaticNumber, totalKE_seven]; rfl
  · rw [overlapGraph_chromaticNumber, totalKE_eight]; rfl
  · rw [roundConfig_realizes_roundPairs (by omega) (by rw [stepKE_eq_min]; omega)]
    exact ⟨by decide, (mem_roundPairs_iff _).mpr ⟨by rw [HostPair.dist_eq_sub]; rfl, rfl⟩⟩
  · rw [roundConfig_realizes_roundPairs (by omega) (by rw [stepKE_eq_min]; omega)]
    exact ⟨by decide, (mem_roundPairs_iff _).mpr ⟨by rw [HostPair.dist_eq_sub]; rfl, rfl⟩⟩
  · exact roundConfig_delivers_power 7 3 0 ⟨0, by omega⟩ ⟨7, by omega⟩

end Papers.arxiv_1303_3262
