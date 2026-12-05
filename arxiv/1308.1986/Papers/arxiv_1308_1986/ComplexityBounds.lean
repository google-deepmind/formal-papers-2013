module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Irving, Forrest Green, "A
   deterministic pseudorandom perturbation scheme for arbitrary polynomial predicates",
   arXiv:1308.1986, https://arxiv.org/abs/1308.1986. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_1308_1986.PerturbationScheme

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Schwartz–Zippel Vanishing Probabilities & Expected Cost Bounds (`arXiv:1308.1986`, §§1, 2, 4)

Formalizes the probabilistic vanishing bounds and expected computational complexity analysis
of Geoffrey Irving and Forrest Green, *"A deterministic pseudorandom perturbation scheme for
arbitrary polynomial predicates"* (`arXiv:1308.1986`, `main.tex:131–136, 176–195, 288–290`).

## Main definitions

- `perturbSampleSpace`: the uniform sample space `(Y^n)^k` of `k` perturbation vectors
  `Fin k → Fin n → R` with entries in a finite set `Y : Finset R`.
- `expectedCostTerm`: the `k`-th summand `(d / Y)^k · d · C(d + k + 1, k + 1)^2` of the
  expected interpolation cost series (`main.tex:188`).

## Main results

- `schwartz_zippel_shifted`: input-independent shifted Schwartz–Zippel bound
  `#{v ∈ Y^n | f(x + v) = 0} / |Y|^n ≤ totalDegree f / |Y|`, directly built on
  `Mathlib.Algebra.MvPolynomial.SchwartzZippel` and
  `CslibFrontier.Foundations.Data.MvPolynomial.Shift`.
- `emiris_canny_nonvanishing_fraction`, `emiris_canny_union_nonvanishing_fraction`:
  Emiris–Canny randomized linear scheme success probability (`main.tex:131–136`).
- `prob_perturbedPoly_eq_zero_le`, `prob_perturbedPoly_eq_zero_le_real`: main
  input-independent vanishing probability bound `Pr(f_k = 0) ≤ d^k / |Y|^k` (`main.tex:179–182`).
- `prob_identity_test_false_positive_le`, `identity_test_twenty_samples_bound`: randomized
  20-point polynomial identity test false-positive bound `< 10^(-171)` (`main.tex:288–290`).
- `choose_add_succ_le_mul_pow`, `summable_expectedCostTerm`, `tsum_expectedCostTerm_le`,
  `summable_expectedCostTerm_one`, `expectedCost_tail_lt_one_over_4000`: convergence and
  `O(d^3)` upper bound on expected cost whenever `d^3 < |Y|`, plus the concrete bound
  that perturbation levels `≥ 2` contribute `< 1 / 4000` of the expected cost for
  `|Y| = 2^32` and `1 ≤ d ≤ 100` (`main.tex:185–193`).
-/

public section

namespace Papers.arxiv_1308_1986

open MvPolynomial

/-! ### Shifted Schwartz–Zippel and perturbation vanishing probability -/

/-- Sample space `(Y^n)^k` of `k` perturbation vectors in `Fin n → R` with entries in `Y`. -/
def perturbSampleSpace {R : Type*} (n k : ℕ) (Y : Finset R) :
    Finset (Fin k → Fin n → R) :=
  Fintype.piFinset fun _ : Fin k ↦ Fintype.piFinset fun _ : Fin n ↦ Y

/-- Cardinality of the sample space `(Y^n)^k`. -/
theorem card_perturbSampleSpace {R : Type*} (n k : ℕ) (Y : Finset R) :
    (perturbSampleSpace n k Y).card = (Y.card ^ n) ^ k := by
  simp [perturbSampleSpace]

/-- **Input-independent shifted Schwartz–Zippel bound**: for any nonzero polynomial `f`,
arbitrary fixed base point `x`, and finite set `Y` in an integral domain `R`, the fraction of
`v ∈ Y^n` satisfying `f(x + v) = 0` is at most `f.totalDegree / |Y|`. -/
theorem schwartz_zippel_shifted {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (x : Fin n → R) (Y : Finset R) :
    ((Fintype.piFinset fun _ : Fin n ↦ Y).filter
        (fun v ↦ MvPolynomial.eval (fun i ↦ x i + v i) f = 0)).card /
        (Y.card ^ n : ℚ≥0) ≤
      (f.totalDegree : ℚ≥0) / (Y.card : ℚ≥0) := by
  have hne : yapPerturbedPoly f x ≠ 0 := mt (yapPerturbedPoly_eq_zero_iff f x).mp hf
  have hdeg : (yapPerturbedPoly f x).totalDegree = f.totalDegree :=
    totalDegree_yapPerturbedPoly f x
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hne Y
  rw [hdeg] at hsz
  have hfilt :
      (Fintype.piFinset fun _ : Fin n ↦ Y).filter
          (fun v ↦ MvPolynomial.eval (fun i ↦ x i + v i) f = 0) =
        (Fintype.piFinset fun _ : Fin n ↦ Y).filter
          (fun v ↦ MvPolynomial.eval v (yapPerturbedPoly f x) = 0) := by
    refine Finset.filter_congr fun v _ ↦ ?_
    rw [eval_yapPerturbedPoly]
  simpa [hfilt] using hsz

/-- **Emiris–Canny randomized linear scheme (`main.tex:131–133`)**: for a single nonzero
polynomial `f` of total degree `≤ d` and nonempty finite `Y`, the linear perturbation
`f(x + ε y)` vanishes for at most a `d / |Y|` fraction of `y ∈ Y^n` (hence is nonvanishing
with probability at least `1 - d / |Y|`). -/
theorem emiris_canny_vanishing_fraction {n d : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hd : f.totalDegree ≤ d)
    (x : Fin n → R) (Y : Finset R) :
    ((Fintype.piFinset fun _ : Fin n ↦ Y).filter
        (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)).card /
        (Y.card ^ n : ℚ≥0) ≤
      (d : ℚ≥0) / (Y.card : ℚ≥0) := by
  classical
  have hsub :
      (Fintype.piFinset fun _ : Fin n ↦ Y).filter
          (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0) ⊆
        (Fintype.piFinset fun _ : Fin n ↦ Y).filter
          (fun v ↦ MvPolynomial.eval (fun i ↦ x i + v i) f = 0) := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, eval_add_eq_zero_of_perturbedPoly_eq_zero hv.2 0⟩
  have hcard :
      (((Fintype.piFinset fun _ : Fin n ↦ Y).filter
          (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)).card : ℚ≥0) ≤
        (((Fintype.piFinset fun _ : Fin n ↦ Y).filter
          (fun v ↦ MvPolynomial.eval (fun i ↦ x i + v i) f = 0)).card : ℚ≥0) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  refine le_trans (div_le_div_of_nonneg_right hcard (by positivity)) ?_
  refine le_trans (schwartz_zippel_shifted hf x Y) ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)

/-- Nonvanishing probability lower bound `≥ 1 - d / |Y|` for the Emiris–Canny linear scheme
(`main.tex:132–133`). -/
theorem emiris_canny_nonvanishing_fraction {n d : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hd : f.totalDegree ≤ d)
    (x : Fin n → R) {Y : Finset R} (hY : Y.Nonempty) :
    (1 : ℝ) - (d : ℝ) / (Y.card : ℝ) ≤
      (((Fintype.piFinset fun _ : Fin n ↦ Y).filter
          (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card : ℝ) /
        ((Y.card : ℝ) ^ n) := by
  classical
  set S := Fintype.piFinset fun _ : Fin n ↦ Y
  have hS_card : (S.card : ℝ) = (Y.card : ℝ) ^ n := by
    simp [S]
  have hS_pos : (0 : ℝ) < (Y.card : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hY.card_pos) n
  have hpart :
      (S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)).card +
        (S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hvan_q := emiris_canny_vanishing_fraction hf hd x Y
  have hvan :
      ((S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)).card : ℝ) /
        ((Y.card : ℝ) ^ n) ≤ (d : ℝ) / (Y.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hvan_q
    simpa [S] using hcast
  have hsum :
      ((S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)).card : ℝ) /
          ((Y.card : ℝ) ^ n) +
        ((S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card : ℝ) /
          ((Y.card : ℝ) ^ n) = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart, hS_card, div_self (ne_of_gt hS_pos)]
  linarith

/-- **Union bound for `T` predicates** under a single linear perturbation (`main.tex:133–135`):
the fraction of `y ∈ Y^n` where all `f ∈ F` are simultaneously nonvanishing is at least
`1 - |F| · d / |Y|`. -/
theorem emiris_canny_union_nonvanishing_fraction {n d : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] (F : Finset (MvPolynomial (Fin n) R))
    (hF_ne : ∀ f ∈ F, f ≠ 0) (hF_deg : ∀ f ∈ F, f.totalDegree ≤ d)
    (x : Fin n → R) {Y : Finset R} (hY : Y.Nonempty) :
    (1 : ℝ) - (F.card : ℝ) * ((d : ℝ) / (Y.card : ℝ)) ≤
      (((Fintype.piFinset fun _ : Fin n ↦ Y).filter
          (fun v ↦ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card : ℝ) /
        ((Y.card : ℝ) ^ n) := by
  classical
  set S := Fintype.piFinset fun _ : Fin n ↦ Y
  have hS_card : (S.card : ℝ) = (Y.card : ℝ) ^ n := by simp [S]
  have hS_pos : (0 : ℝ) < (Y.card : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hY.card_pos) n
  have hbad_sub :
      S.filter (fun v ↦ ¬ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0) ⊆
        F.biUnion (fun f ↦ S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    push Not at hv
    rcases hv.2 with ⟨f, hfF, hfv⟩
    exact Finset.mem_biUnion.mpr ⟨f, hfF, Finset.mem_filter.mpr ⟨hv.1, hfv⟩⟩
  have hbad_card :
      ((S.filter (fun v ↦ ¬ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card : ℝ) ≤
        ∑ f ∈ F, ((S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)).card : ℝ) := by
    have h1 :
        (S.filter (fun v ↦ ¬ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card ≤
          ∑ f ∈ F, (S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)).card :=
      le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
    exact_mod_cast h1
  have hbad_div :
      ((S.filter (fun v ↦ ¬ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card : ℝ) /
          ((Y.card : ℝ) ^ n) ≤
        (F.card : ℝ) * ((d : ℝ) / (Y.card : ℝ)) := by
    calc ((S.filter (fun v ↦ ¬ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card : ℝ) /
            ((Y.card : ℝ) ^ n)
        ≤ (∑ f ∈ F, ((S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)).card : ℝ)) /
            ((Y.card : ℝ) ^ n) := div_le_div_of_nonneg_right hbad_card (le_of_lt hS_pos)
      _ = ∑ f ∈ F, ((S.filter (fun v ↦ perturbedPoly f x (fun _ : Fin 1 ↦ v) = 0)).card : ℝ) /
            ((Y.card : ℝ) ^ n) := Finset.sum_div _ _ _
      _ ≤ ∑ _f ∈ F, ((d : ℝ) / (Y.card : ℝ)) := by
            refine Finset.sum_le_sum fun f hf ↦ ?_
            have hq := emiris_canny_vanishing_fraction (hF_ne f hf) (hF_deg f hf) x Y
            have hr := (NNRat.cast_le (K := ℝ)).mpr hq
            simpa [S] using hr
      _ = (F.card : ℝ) * ((d : ℝ) / (Y.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hpart :
      (S.filter (fun v ↦ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card +
        (S.filter (fun v ↦ ¬ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card =
        S.card :=
    Finset.card_filter_add_card_filter_not _
  have hsum :
      ((S.filter (fun v ↦ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card : ℝ) /
          ((Y.card : ℝ) ^ n) +
        ((S.filter (fun v ↦ ¬ ∀ f ∈ F, perturbedPoly f x (fun _ : Fin 1 ↦ v) ≠ 0)).card : ℝ) /
          ((Y.card : ℝ) ^ n) = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart, hS_card, div_self (ne_of_gt hS_pos)]
  linarith

/-- **Main Irving–Green vanishing probability bound (`main.tex:179–182`)**: for any nonzero
`n`-variable polynomial `f` of total degree `≤ d`, any fixed input `x ∈ R^n` (completely
input-independent!), any finite `Y ⊆ R` in an integral domain `R`, and any level `k : ℕ`,
`Pr_{y ∈ (Y^n)^k}(f_k = 0) ≤ d^k / |Y|^k`. -/
theorem prob_perturbedPoly_eq_zero_le {n k d : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hd : f.totalDegree ≤ d)
    (x : Fin n → R) (Y : Finset R) :
    ((perturbSampleSpace n k Y).filter (fun y ↦ perturbedPoly f x y = 0)).card /
        ((Y.card ^ n : ℚ≥0) ^ k) ≤
      ((d : ℚ≥0) ^ k) / ((Y.card : ℚ≥0) ^ k) := by
  classical
  set Z : Finset (Fin n → R) :=
    (Fintype.piFinset fun _ : Fin n ↦ Y).filter
      (fun v ↦ MvPolynomial.eval (fun i ↦ x i + v i) f = 0)
  have hsub :
      (perturbSampleSpace n k Y).filter (fun y ↦ perturbedPoly f x y = 0) ⊆
        Fintype.piFinset fun _ : Fin k ↦ Z := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Fintype.mem_piFinset]
    intro j
    have hjY : y j ∈ Fintype.piFinset fun _ : Fin n ↦ Y :=
      (Fintype.mem_piFinset.mp hy.1) j
    exact Finset.mem_filter.mpr ⟨hjY, eval_add_eq_zero_of_perturbedPoly_eq_zero hy.2 j⟩
  have hcard :
      ((perturbSampleSpace n k Y).filter (fun y ↦ perturbedPoly f x y = 0)).card ≤ Z.card ^ k := by
    have hle := Finset.card_le_card hsub
    simpa [Fintype.card_piFinset] using hle
  have h1 : (Z.card : ℚ≥0) / (Y.card ^ n : ℚ≥0) ≤ (d : ℚ≥0) / (Y.card : ℚ≥0) :=
    le_trans (schwartz_zippel_shifted hf x Y)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))
  calc (((perturbSampleSpace n k Y).filter (fun y ↦ perturbedPoly f x y = 0)).card : ℚ≥0) /
          ((Y.card ^ n : ℚ≥0) ^ k)
      ≤ ((Z.card ^ k : ℕ) : ℚ≥0) / ((Y.card ^ n : ℚ≥0) ^ k) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = ((Z.card : ℚ≥0) / (Y.card ^ n : ℚ≥0)) ^ k := by
        rw [Nat.cast_pow, div_pow]
    _ ≤ ((d : ℚ≥0) / (Y.card : ℚ≥0)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = ((d : ℚ≥0) ^ k) / ((Y.card : ℚ≥0) ^ k) := div_pow _ _ _

/-- Real-valued form of the main vanishing probability bound (`main.tex:181`). -/
theorem prob_perturbedPoly_eq_zero_le_real {n k d : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hd : f.totalDegree ≤ d)
    (x : Fin n → R) (Y : Finset R) :
    (((perturbSampleSpace n k Y).filter (fun y ↦ perturbedPoly f x y = 0)).card : ℝ) /
        (((Y.card : ℝ) ^ n) ^ k) ≤
      ((d : ℝ) ^ k) / ((Y.card : ℝ) ^ k) := by
  have hq := prob_perturbedPoly_eq_zero_le (k := k) hf hd x Y
  have hr := (NNRat.cast_le (K := ℝ)).mpr hq
  simpa using hr

/-- **Randomized polynomial identity test (`main.tex:288–290`)**: evaluating a nonzero degree-`≤ d`
polynomial at `m` independent uniform points in `Y^n` produces all zeros with probability at
most `(d / |Y|)^m`. -/
theorem prob_identity_test_false_positive_le {n m d : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hd : f.totalDegree ≤ d)
    (Y : Finset R) :
    ((perturbSampleSpace n m Y).filter
        (fun z ↦ ∀ j : Fin m, MvPolynomial.eval (z j) f = 0)).card /
        ((Y.card ^ n : ℚ≥0) ^ m) ≤
      ((d : ℚ≥0) / (Y.card : ℚ≥0)) ^ m := by
  classical
  set Z : Finset (Fin n → R) :=
    (Fintype.piFinset fun _ : Fin n ↦ Y).filter (fun v ↦ MvPolynomial.eval v f = 0)
  have hfilt :
      (perturbSampleSpace n m Y).filter
          (fun z ↦ ∀ j : Fin m, MvPolynomial.eval (z j) f = 0) =
        Fintype.piFinset fun _ : Fin m ↦ Z := by
    ext z
    simp [perturbSampleSpace, Z, Finset.mem_filter, Fintype.mem_piFinset]
    aesop
  have hcard :
      ((perturbSampleSpace n m Y).filter
        (fun z ↦ ∀ j : Fin m, MvPolynomial.eval (z j) f = 0)).card = Z.card ^ m := by
    rw [hfilt, Fintype.card_piFinset]
    simp
  have h1 : (Z.card : ℚ≥0) / (Y.card ^ n : ℚ≥0) ≤ (d : ℚ≥0) / (Y.card : ℚ≥0) := by
    refine le_trans (MvPolynomial.schwartz_zippel_totalDegree hf Y) ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
  rw [hcard, Nat.cast_pow, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) h1 m

/-- Concrete identity-test false-positive bound (`main.tex:289`): evaluating a polynomial of
degree `d ≤ 12` on `20` uniform points from `[0, 2^32)` has false-positive probability
strictly less than `1 / 10^171 = 10^(-171)`. -/
theorem identity_test_twenty_samples_bound {d : ℕ} (hd : d ≤ 12) :
    ((d : ℝ) / ((2 : ℝ) ^ 32)) ^ 20 < (1 : ℝ) / ((10 ^ 171 : ℕ) : ℝ) := by
  have hle : ((d : ℝ) / ((2 : ℝ) ^ 32)) ^ 20 ≤ ((12 : ℝ) / ((2 : ℝ) ^ 32)) ^ 20 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 20
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
  refine lt_of_le_of_lt hle ?_
  have hnat : (12 ^ 20 * 10 ^ 171 : ℕ) < (2 ^ 32) ^ 20 := by decide
  have hreal : ((12 ^ 20 * 10 ^ 171 : ℕ) : ℝ) < (((2 ^ 32) ^ 20 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast at hreal ⊢
  linarith

/-! ### Expected cost series convergence and `O(d^3)` bound (`main.tex:185–193`) -/

/-- The `k`-th term `(d / Y)^k · d · C(d + k + 1, k + 1)^2` of the expected interpolation cost
upper bound (`main.tex:188`). -/
noncomputable def expectedCostTerm (d : ℕ) (Y : ℝ) (k : ℕ) : ℝ :=
  ((d : ℝ) / Y) ^ k * ((d : ℝ) * (((d + k + 1).choose (k + 1) : ℕ) : ℝ) ^ 2)

/-- Evaluation formula for `expectedCostTerm`. -/
theorem expectedCostTerm_apply (d : ℕ) (Y : ℝ) (k : ℕ) :
    expectedCostTerm d Y k =
      ((d : ℝ) / Y) ^ k * ((d : ℝ) * (((d + k + 1).choose (k + 1) : ℕ) : ℝ) ^ 2) := by
  rfl

/-- At `k = 0`, `expectedCostTerm d Y 0 = d * (d + 1)^2`. -/
theorem expectedCostTerm_zero (d : ℕ) (Y : ℝ) :
    expectedCostTerm d Y 0 = (d : ℝ) * ((d : ℝ) + 1) ^ 2 := by
  rw [expectedCostTerm_apply]
  simp [Nat.choose_one_right]

/-- Nonnegativity of `expectedCostTerm` for `0 ≤ Y`. -/
theorem expectedCostTerm_nonneg (d : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (k : ℕ) :
    0 ≤ expectedCostTerm d Y k := by
  rw [expectedCostTerm_apply]
  positivity

/-- Uniform binomial growth bound: for all `d ≥ 2` and `k : ℕ`,
`C(d + k + 1, k + 1) ≤ (d + 1) * d^k` (and hence `≤ 2 * d^(k + 1)`). -/
theorem choose_add_succ_le_mul_pow {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    (d + k + 1).choose (k + 1) ≤ (d + 1) * d ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmul :
        (d + k + 2) * (d + k + 1).choose (k + 1) =
          (d + k + 2).choose (k + 2) * (k + 2) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ d + k + 1 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 2 ≤ d + k + 2 by omega)
      have hsub1 : d + k + 1 - (k + 1) = d := by omega
      have hsub2 : d + k + 2 - (k + 2) = d := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac1 : (d + k + 2).factorial = (d + k + 2) * (d + k + 1).factorial :=
        Nat.factorial_succ (d + k + 1)
      have hfac2 : (k + 2).factorial = (k + 2) * (k + 1).factorial :=
        Nat.factorial_succ (k + 1)
      have hpos : 0 < (k + 1).factorial * d.factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have heq :
          ((d + k + 2) * (d + k + 1).choose (k + 1)) * ((k + 1).factorial * d.factorial) =
            ((d + k + 2).choose (k + 2) * (k + 2)) * ((k + 1).factorial * d.factorial) := by
        calc ((d + k + 2) * (d + k + 1).choose (k + 1)) * ((k + 1).factorial * d.factorial)
            = (d + k + 2) * ((d + k + 1).choose (k + 1) * (k + 1).factorial * d.factorial) := by
              ring
          _ = (d + k + 2) * (d + k + 1).factorial := by rw [h1]
          _ = (d + k + 2).factorial := hfac1.symm
          _ = (d + k + 2).choose (k + 2) * (k + 2).factorial * d.factorial := h2.symm
          _ = (d + k + 2).choose (k + 2) * ((k + 2) * (k + 1).factorial) * d.factorial := by
              rw [hfac2]
          _ = ((d + k + 2).choose (k + 2) * (k + 2)) * ((k + 1).factorial * d.factorial) := by
              ring
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    have hstep : d + k + 2 ≤ d * (k + 2) := by
      have h1 : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd
      nlinarith
    have hle : (d + k + 2).choose (k + 2) * (k + 2) ≤ ((d + 1) * d ^ (k + 1)) * (k + 2) := by
      calc (d + k + 2).choose (k + 2) * (k + 2)
          = (d + k + 2) * (d + k + 1).choose (k + 1) := hmul.symm
        _ ≤ (d * (k + 2)) * ((d + 1) * d ^ k) := Nat.mul_le_mul hstep ih
        _ = ((d + 1) * d ^ (k + 1)) * (k + 2) := by ring
    exact Nat.le_of_mul_le_mul_right hle (by omega)

/-- Termwise geometric upper bound for `d ≥ 2` (`main.tex:188–189`):
`expectedCostTerm d Y k ≤ d * (d + 1)^2 * (d^3 / Y)^k`. -/
theorem expectedCostTerm_le_geom {d : ℕ} (hd : 2 ≤ d) {Y : ℝ} (hY : 0 ≤ Y) (k : ℕ) :
    expectedCostTerm d Y k ≤
      (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((d : ℝ) ^ 3 / Y) ^ k) := by
  rw [expectedCostTerm_apply]
  have hch : (((d + k + 1).choose (k + 1) : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ k := by
    exact_mod_cast choose_add_succ_le_mul_pow hd k
  have hsq : (((d + k + 1).choose (k + 1) : ℕ) : ℝ) ^ 2 ≤
      (((d : ℝ) + 1) * (d : ℝ) ^ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hch 2
  calc ((d : ℝ) / Y) ^ k * ((d : ℝ) * (((d + k + 1).choose (k + 1) : ℕ) : ℝ) ^ 2)
      ≤ ((d : ℝ) / Y) ^ k * ((d : ℝ) * (((d : ℝ) + 1) * (d : ℝ) ^ k) ^ 2) := by
        gcongr
    _ = (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((d : ℝ) ^ 3 / Y) ^ k) := by
        rw [div_pow, div_pow]
        ring

/-- **Convergence of the expected cost series for `d ≥ 2`** (`main.tex:188–192`):
whenever `d^3 < Y`, the expected cost series converges. -/
theorem summable_expectedCostTerm {d : ℕ} (hd : 2 ≤ d) {Y : ℝ} (hY : (d : ℝ) ^ 3 < Y) :
    Summable (expectedCostTerm d Y) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hY_pos : (0 : ℝ) < Y := lt_trans (pow_pos hd_pos 3) hY
  have hr_nonneg : 0 ≤ (d : ℝ) ^ 3 / Y := div_nonneg (by positivity) (le_of_lt hY_pos)
  have hr_lt : (d : ℝ) ^ 3 / Y < 1 := (div_lt_one hY_pos).mpr hY
  have hgeom : Summable (fun k : ℕ ↦ (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((d : ℝ) ^ 3 / Y) ^ k)) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  exact Summable.of_nonneg_of_le (fun k ↦ expectedCostTerm_nonneg d (le_of_lt hY_pos) k)
    (fun k ↦ expectedCostTerm_le_geom hd (le_of_lt hY_pos) k) hgeom

/-- **Main `O(d^3)` expected cost bound (`main.tex:188–192`)**: for `d ≥ 2` and `d^3 < Y`,
`∑' k, expectedCostTerm d Y k ≤ d * (d + 1)^2 / (1 - d^3 / Y) ≤ 4 * d^3 / (1 - d^3 / Y)`. -/
theorem tsum_expectedCostTerm_le {d : ℕ} (hd : 2 ≤ d) {Y : ℝ} (hY : (d : ℝ) ^ 3 < Y) :
    (∑' k : ℕ, expectedCostTerm d Y k) ≤
      (d : ℝ) * ((d : ℝ) + 1) ^ 2 / (1 - (d : ℝ) ^ 3 / Y) ∧
    (d : ℝ) * ((d : ℝ) + 1) ^ 2 / (1 - (d : ℝ) ^ 3 / Y) ≤
      4 * (d : ℝ) ^ 3 / (1 - (d : ℝ) ^ 3 / Y) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hY_pos : (0 : ℝ) < Y := lt_trans (pow_pos hd_pos 3) hY
  have hr_nonneg : 0 ≤ (d : ℝ) ^ 3 / Y := div_nonneg (by positivity) (le_of_lt hY_pos)
  have hr_lt : (d : ℝ) ^ 3 / Y < 1 := (div_lt_one hY_pos).mpr hY
  have hgeom : Summable (fun k : ℕ ↦ (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((d : ℝ) ^ 3 / Y) ^ k)) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have hsum :
      (∑' k : ℕ, (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((d : ℝ) ^ 3 / Y) ^ k)) =
        (d : ℝ) * ((d : ℝ) + 1) ^ 2 / (1 - (d : ℝ) ^ 3 / Y) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt, ← div_eq_mul_inv]
  constructor
  · rw [← hsum]
    exact Summable.tsum_le_tsum (fun k ↦ expectedCostTerm_le_geom hd (le_of_lt hY_pos) k)
      (summable_expectedCostTerm hd hY) hgeom
  · have hden_pos : 0 < 1 - (d : ℝ) ^ 3 / Y := sub_pos.mpr hr_lt
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : ((d : ℝ) + 1) ^ 2 ≤ (2 * (d : ℝ)) ^ 2 := by nlinarith
    nlinarith

/-- Convergence of the expected cost series for degree `d = 1` whenever `1 < Y`. -/
theorem summable_expectedCostTerm_one {Y : ℝ} (hY : 1 < Y) :
    Summable (expectedCostTerm 1 Y) := by
  have hY_pos : (0 : ℝ) < Y := lt_trans zero_lt_one hY
  have hr_norm : ‖(1 : ℝ) / Y‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hY_pos)]
    exact (div_lt_one hY_pos).mpr hY
  have h0 : Summable (fun k : ℕ ↦ ((1 : ℝ) / Y) ^ k) :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hY_pos).mpr hY)
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * ((1 : ℝ) / Y) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  have h2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ((1 : ℝ) / Y) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm
  have hcomb :
      Summable (fun k : ℕ ↦
        (k : ℝ) ^ 2 * ((1 : ℝ) / Y) ^ k + 4 * ((k : ℝ) ^ 1 * ((1 : ℝ) / Y) ^ k) +
          4 * ((1 : ℝ) / Y) ^ k) :=
    (h2.add (h1.mul_left 4)).add (h0.mul_left 4)
  refine hcomb.congr fun k ↦ ?_
  rw [expectedCostTerm_apply]
  have hch : (1 + k + 1).choose (k + 1) = k + 2 := by
    have h1 : 1 + k + 1 = (k + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_self_right]
  rw [hch]
  push_cast
  ring

private theorem sq_add_three_le_nine_mul_two_pow (k : ℕ) :
    ((k : ℝ) + 3) ^ 2 ≤ 9 * (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    norm_num
  | succ k ih =>
    have h1 : ((k : ℝ) + 1 + 3) ^ 2 ≤ 2 * ((k : ℝ) + 3) ^ 2 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    calc (((k + 1 : ℕ) : ℝ) + 3) ^ 2
        = ((k : ℝ) + 1 + 3) ^ 2 := by push_cast; ring
      _ ≤ 2 * ((k : ℝ) + 3) ^ 2 := h1
      _ ≤ 2 * (9 * (2 : ℝ) ^ k) := by linarith
      _ = 9 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- **Practical tail bound (`main.tex:192–193`)**: for `|Y| = 2^32` and every polynomial degree
`1 ≤ d ≤ 100`, perturbation levels `≥ 2` (sum index `k ≥ 1`) contribute strictly less than
`1 / 4000` of the leading `k = 0` expected cost (and therefore strictly less than `1 / 4000`
of the total expected cost). -/
theorem expectedCost_tail_lt_one_over_4000 {d : ℕ} (hd1 : 1 ≤ d) (hd100 : d ≤ 100) :
    (∑' k : ℕ, expectedCostTerm d ((2 : ℝ) ^ 32) (k + 1)) <
      (1 / 4000 : ℝ) * expectedCostTerm d ((2 : ℝ) ^ 32) 0 := by
  set Y : ℝ := (2 : ℝ) ^ 32
  have hY_pos : (0 : ℝ) < Y := by positivity
  by_cases hd2 : 2 ≤ d
  · have hd_real : (d : ℝ) ≤ 100 := by exact_mod_cast hd100
    have hd3_lt : (d : ℝ) ^ 3 < Y := by
      have : (d : ℝ) ^ 3 ≤ (100 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hd_real 3
      norm_num [Y] at this ⊢
      linarith
    have hr_nonneg : 0 ≤ (d : ℝ) ^ 3 / Y := div_nonneg (by positivity) (le_of_lt hY_pos)
    have hr_lt : (d : ℝ) ^ 3 / Y < 1 := (div_lt_one hY_pos).mpr hd3_lt
    have hs_tail : Summable (fun k : ℕ ↦ expectedCostTerm d Y (k + 1)) :=
      (summable_expectedCostTerm hd2 hd3_lt).comp_injective Nat.succ_injective
    have hs_geom :
        Summable (fun k : ℕ ↦
          ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) ^ 3 / Y)) * (((d : ℝ) ^ 3 / Y) ^ k)) :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
    have hle :
        (∑' k : ℕ, expectedCostTerm d Y (k + 1)) ≤
          ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) ^ 3 / Y)) / (1 - (d : ℝ) ^ 3 / Y) := by
      have hsum :
          (∑' k : ℕ,
            ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) ^ 3 / Y)) * (((d : ℝ) ^ 3 / Y) ^ k)) =
            ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) ^ 3 / Y)) / (1 - (d : ℝ) ^ 3 / Y) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt, ← div_eq_mul_inv]
      rw [← hsum]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hs_tail hs_geom
      have h := expectedCostTerm_le_geom hd2 (le_of_lt hY_pos) (k + 1)
      rw [pow_succ' ((d : ℝ) ^ 3 / Y) k] at h
      linarith
    refine lt_of_le_of_lt hle ?_
    rw [expectedCostTerm_zero]
    have hlead_pos : 0 < (d : ℝ) * ((d : ℝ) + 1) ^ 2 := by positivity
    have hden_pos : 0 < 1 - (d : ℝ) ^ 3 / Y := sub_pos.mpr hr_lt
    have hfrac : ((d : ℝ) ^ 3 / Y) / (1 - (d : ℝ) ^ 3 / Y) < 1 / 4000 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4000)]
      have hd3_le : (d : ℝ) ^ 3 ≤ 1000000 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ d) hd_real 3
        linarith
      have hY_val : Y = 4294967296 := by norm_num [Y]
      rw [hY_val]
      linarith
    calc ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) ^ 3 / Y)) / (1 - (d : ℝ) ^ 3 / Y)
        = (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((d : ℝ) ^ 3 / Y) / (1 - (d : ℝ) ^ 3 / Y)) := by ring
      _ < (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (1 / 4000) :=
        mul_lt_mul_of_pos_left hfrac hlead_pos
      _ = (1 / 4000 : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) ^ 2) := by ring
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    have hY_gt1 : 1 < Y := by norm_num [Y]
    have hs_tail : Summable (fun k : ℕ ↦ expectedCostTerm 1 Y (k + 1)) :=
      (summable_expectedCostTerm_one hY_gt1).comp_injective Nat.succ_injective
    have hr_nonneg : 0 ≤ (2 : ℝ) / Y := by positivity
    have hr_lt : (2 : ℝ) / Y < 1 := by norm_num [Y]
    have hs_geom : Summable (fun k : ℕ ↦ (9 / Y) * ((2 : ℝ) / Y) ^ k) :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
    have hle : (∑' k : ℕ, expectedCostTerm 1 Y (k + 1)) ≤ (9 / Y) / (1 - (2 : ℝ) / Y) := by
      have hsum : (∑' k : ℕ, (9 / Y) * ((2 : ℝ) / Y) ^ k) = (9 / Y) / (1 - (2 : ℝ) / Y) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt, ← div_eq_mul_inv]
      rw [← hsum]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hs_tail hs_geom
      rw [expectedCostTerm_apply]
      have hch : (1 + (k + 1) + 1).choose (k + 1 + 1) = k + 3 := by
        have h1 : 1 + (k + 1) + 1 = (k + 2) + 1 := by omega
        rw [h1, Nat.choose_succ_self_right]
      rw [hch]
      have hsq : (((k + 3 : ℕ) : ℝ)) ^ 2 ≤ 9 * (2 : ℝ) ^ k := by
        simpa [Nat.cast_add] using sq_add_three_le_nine_mul_two_pow k
      simp only [Nat.cast_one]
      calc ((1 : ℝ) / Y) ^ (k + 1) * ((1 : ℝ) * (((k + 3 : ℕ) : ℝ)) ^ 2)
          ≤ ((1 : ℝ) / Y) ^ (k + 1) * ((1 : ℝ) * (9 * (2 : ℝ) ^ k)) := by gcongr
        _ = (9 / Y) * ((2 : ℝ) / Y) ^ k := by
            rw [pow_succ, div_pow, div_pow, one_pow]
            ring
    refine lt_of_le_of_lt hle ?_
    rw [expectedCostTerm_zero]
    norm_num [Y]

/-- Non-degenerate witness verifying the Schwartz–Zippel vanishing bound and `O(d^3)` expected
cost series on a concrete degree-2 polynomial over `ℤ` with `|Y| = 10` (`d^3 = 8 < 10`). -/
theorem complexityBounds_nonvacuity_witness :
    let f : MvPolynomial (Fin 2) ℤ := X 0 ^ 2 - X 1
    let Y : Finset ℤ := Finset.Icc 0 9
    f ≠ 0 ∧ f.totalDegree ≤ 2 ∧ (2 : ℝ) ^ 3 < (Y.card : ℝ) ∧
    Summable (expectedCostTerm 2 (Y.card : ℝ)) := by
  intro f Y
  have hf_ne : f ≠ 0 := by
    intro h0
    have := congrArg (fun p ↦ MvPolynomial.eval (![(1 : ℤ), 0]) p) h0
    norm_num [f] at this
  have hdeg : f.totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_pow _ 2) ?_
      rw [MvPolynomial.X]
      have h1 : (monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℤ)).totalDegree ≤ 1 := by
        simp
      omega
    · rw [MvPolynomial.X]
      have h1 : (monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℤ)).totalDegree ≤ 1 := by
        simp
      omega
  have hY : (2 : ℝ) ^ 3 < (Y.card : ℝ) := by
    have hc : Y.card = 10 := by decide
    rw [hc]
    norm_num
  exact ⟨hf_ne, hdeg, hY, summable_expectedCostTerm (by omega) hY⟩

end Papers.arxiv_1308_1986

end
