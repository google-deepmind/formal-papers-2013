module

public import PaperLib.RingTheory.StanleyDepth.RationalPositivity
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Rational Hilbert–Poincaré Series Algorithm for the Hilbert Depth

Formal power series jets $\mathrm{jet}_j(p) = \sum_{i=0}^j a_i X^i$, truncated inverse series for
$(1 - X)^{-k}$, Popescu's descending bound-advancing algorithm (`hdepthAlg`) and its
strict-positivity variant (`hdepthAlgStrictPos`) computing the $\mathbb{Z}$-graded Hilbert depth
from $G(X) \in \mathbb{Z}[X]$ and $\dim M$ for $HP_M(X) = G(X) / (1 - X)^{\dim M}$ with $G(1) > 0$,
soundness and maximality with respect to Uliczka's positivity characterization, and concrete jet and
Hilbert depth evaluations on $G(X) = 2 - 3X - 2X^2 + 2X^3 + 4X^4$.

## Main declarations

All declarations reside in `Papers.«arxiv-1307.6084»`:

- `powerSeriesJet`, `coeff_powerSeriesJet`, `natDegree_powerSeriesJet_le`,
  `eval_one_powerSeriesJet`, `hasNonnegCoeffs_powerSeriesJet_iff`: degree-$j$ jet, degree bound,
  evaluation at $1$, and bounded nonnegativity.
- `inverseOneSubTPowJet`, `isPositivePoly`, `sumCoef`, `powerSeriesJet_mul_inverseOneSubTPowJet`:
  truncated inverse $(1 - X)^{-k}$, positivity check, coefficient sum, and truncated product lemma.
- `sumCoefPosBound`, `advanceBoundLt`, `advanceBoundLe`, `hdepthAlgLoop`, `hdepthAlg`,
  `hdepthAlgStrictPos`: bound-advancement loops and rational Hilbert depth algorithms.
- `hdepthAlg_le_dim`, `hasNonnegCoeffs_one_sub_X_pow_hdepthAlg`,
  `le_hdepthAlg_of_one_sub_X_pow_mul_hasNonnegCoeffs`, `hdepthAlg_eq_sSup`,
  `hdepthAlgStrictPos_eq_hdepthAlg`,
  `sSup_one_sub_X_pow_mul_hasNonnegCoeffs_le_dim`: dimension bound, soundness, maximality,
  $\mathbb{N}_\infty$-supremum formula, and agreement of both variants.
- `example2Poly`, `powerSeriesJet_four_example2Poly_pow_one`,
  `powerSeriesJet_five_example2Poly_pow_one`, `powerSeriesJet_five_example2Poly_pow_two`,
  `powerSeriesJet_five_example2Poly_pow_three`, `powerSeriesJet_five_example2Poly_pow_four`,
  `sumCoef_powerSeriesJet_four_example2Poly`, `sumCoef_powerSeriesJet_five_example2Poly`,
  `advanceBoundLe_example2Poly_one_four`, `hasNonnegCoeffs_example2Poly_mul_mk_one_pow`,
  `hdepthAlg_example2Poly`, `hdepthAlgStrictPos_example2Poly`: benchmark jets and exact output
  $\dim M - 4$ for $\dim M \ge 4$.

## Source correspondence

- `main.tex` (`arXiv:1307.6084v3`, Section 1, Section 2, Appendix):
  - Definition 1.2: `powerSeriesJet`, `coeff_powerSeriesJet`, `eval_one_powerSeriesJet`,
    `hasNonnegCoeffs_powerSeriesJet_iff`.
  - Algorithm 1.3 and Appendix `proc hdepth`: `inverseOneSubTPowJet`,
    `isPositivePoly`, `sumCoef`, `powerSeriesJet_mul_inverseOneSubTPowJet`, `advanceBoundLt`,
    `advanceBoundLe`, `hdepthAlg`, `hdepthAlgStrictPos`.
  - Theorem 1.4, Eq. (2), and Remark 1.5: `hdepthAlg_le_dim`,
    `hasNonnegCoeffs_one_sub_X_pow_hdepthAlg`,
    `le_hdepthAlg_of_one_sub_X_pow_mul_hasNonnegCoeffs`, `hdepthAlg_eq_sSup`,
    `hdepthAlgStrictPos_eq_hdepthAlg`, `sSup_one_sub_X_pow_mul_hasNonnegCoeffs_le_dim`.
  - Example 2.2: `example2Poly`, `powerSeriesJet_five_example2Poly_pow_one`,
    `powerSeriesJet_five_example2Poly_pow_two`, `powerSeriesJet_five_example2Poly_pow_three`,
    `powerSeriesJet_five_example2Poly_pow_four`, `sumCoef_powerSeriesJet_four_example2Poly`,
    `sumCoef_powerSeriesJet_five_example2Poly`, `advanceBoundLe_example2Poly_one_four`,
    `hasNonnegCoeffs_example2Poly_mul_mk_one_pow`, `hdepthAlg_example2Poly`,
    `hdepthAlgStrictPos_example2Poly`.
-/

@[expose] public section

namespace Papers.arxiv_1307_6084

/-! ### 1. Formal power series jets -/

/-- Degree-`j` polynomial jet $\sum_{i=0}^j a_i X^i$ of `p : PowerSeries ℤ`. -/
noncomputable def powerSeriesJet (j : ℕ) (p : PowerSeries ℤ) : Polynomial ℤ :=
  PowerSeries.trunc (j + 1) p

/-- Definitional unfolding of `powerSeriesJet`. -/
lemma powerSeriesJet_def (j : ℕ) (p : PowerSeries ℤ) :
    powerSeriesJet j p = PowerSeries.trunc (j + 1) p := rfl

@[simp, grind =] theorem coeff_powerSeriesJet (j i : ℕ) (p : PowerSeries ℤ) :
    (powerSeriesJet j p).coeff i = if i ≤ j then PowerSeries.coeff i p else 0 := by
  rw [powerSeriesJet_def, PowerSeries.coeff_trunc]; simp only [Nat.lt_succ_iff]

/-- The natural degree of `powerSeriesJet j p` is at most `j`. -/
theorem natDegree_powerSeriesJet_le (j : ℕ) (p : PowerSeries ℤ) :
    (powerSeriesJet j p).natDegree ≤ j :=
  Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt p j)

/-- Evaluating `powerSeriesJet j p` at `1` sums the coefficients of `p` from `0` through `j`. -/
theorem eval_one_powerSeriesJet (j : ℕ) (p : PowerSeries ℤ) :
    (powerSeriesJet j p).eval 1 = ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff i p := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_powerSeriesJet_le j p))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  simp [coeff_powerSeriesJet, hi]

/-- `powerSeriesJet j p` has nonnegative coefficients iff all coefficients of `p` up to `j` are
nonnegative. -/
@[grind =] theorem hasNonnegCoeffs_powerSeriesJet_iff (j : ℕ) (p : PowerSeries ℤ) :
    (powerSeriesJet j p).HasNonnegCoeffs ↔ ∀ i ≤ j, 0 ≤ PowerSeries.coeff i p := by
  rw [Polynomial.hasNonnegCoeffs_iff]
  refine ⟨fun h i hi ↦ by simpa [coeff_powerSeriesJet, hi] using h i, fun h i ↦ ?_⟩
  rw [coeff_powerSeriesJet]; split_ifs with hi; exacts [h i hi, le_rfl]

/-! ### 2. Helper procedures and truncated inverse product identity -/

/-- Degree-`bound` polynomial jet of $(1 - X)^{-k} = (\sum_{n=0}^\infty X^n)^k$. -/
noncomputable def inverseOneSubTPowJet (k bound : ℕ) : Polynomial ℤ :=
  powerSeriesJet bound ((PowerSeries.mk (1 : ℕ → ℤ)) ^ k)

/-- Definitional unfolding of `inverseOneSubTPowJet`. -/
lemma inverseOneSubTPowJet_def (k bound : ℕ) :
    inverseOneSubTPowJet k bound = powerSeriesJet bound ((PowerSeries.mk (1 : ℕ → ℤ)) ^ k) := rfl

@[simp, grind =] theorem coeff_inverseOneSubTPowJet (k bound i : ℕ) :
    (inverseOneSubTPowJet k bound).coeff i =
      if i ≤ bound then PowerSeries.coeff i ((PowerSeries.mk (1 : ℕ → ℤ)) ^ k) else 0 := by
  rw [inverseOneSubTPowJet_def, coeff_powerSeriesJet]

/-- Boolean test returning `true` iff every coefficient of `f : Polynomial ℤ` is nonnegative. -/
noncomputable def isPositivePoly (f : Polynomial ℤ) : Bool :=
  @decide f.HasNonnegCoeffs (Classical.propDecidable _)

/-- Definitional unfolding of `isPositivePoly`. -/
lemma isPositivePoly_def (f : Polynomial ℤ) :
    isPositivePoly f = @decide f.HasNonnegCoeffs (Classical.propDecidable _) := rfl

@[simp, grind =] theorem isPositivePoly_eq_true_iff (f : Polynomial ℤ) :
    isPositivePoly f = true ↔ f.HasNonnegCoeffs := by
  rw [isPositivePoly_def]
  exact iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

@[simp, grind =] theorem isPositivePoly_eq_false_iff (f : Polynomial ℤ) :
    isPositivePoly f = false ↔ ¬ f.HasNonnegCoeffs := by
  rw [← Bool.not_eq_true, isPositivePoly_eq_true_iff]

/-- Sum of all coefficients of `f : Polynomial ℤ`, defined as `f.eval 1`. -/
noncomputable def sumCoef (f : Polynomial ℤ) : ℤ := f.eval 1

/-- Definitional unfolding of `sumCoef`. -/
lemma sumCoef_def (f : Polynomial ℤ) : sumCoef f = f.eval 1 := rfl

@[simp, grind =] theorem sumCoef_powerSeriesJet (j : ℕ) (p : PowerSeries ℤ) :
    sumCoef (powerSeriesJet j p) = ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff i p :=
  eval_one_powerSeriesJet j p

/-- Multiplying `g` by `inverseOneSubTPowJet k β` and taking the degree-`β` jet agrees identically
with the degree-`β` jet of `(g : PowerSeries ℤ) * (mk 1) ^ k`. -/
@[grind =] theorem powerSeriesJet_mul_inverseOneSubTPowJet (g : Polynomial ℤ) (k β : ℕ) :
    powerSeriesJet β (((g * inverseOneSubTPowJet k β : Polynomial ℤ) : PowerSeries ℤ)) =
      powerSeriesJet β ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k) := by
  rw [Polynomial.coe_mul, inverseOneSubTPowJet_def, powerSeriesJet_def, powerSeriesJet_def,
    PowerSeries.trunc_mul_trunc, ← powerSeriesJet_def]

/-! ### 3. Bound-advancement loops and descending Hilbert depth algorithms -/

/-- Threshold above which every partial coefficient sum of `(g : PowerSeries ℤ) * (mk 1) ^ k` is
strictly positive whenever `0 < sumCoef g` and `1 ≤ k`, and `0` otherwise. -/
noncomputable def sumCoefPosBound (g : Polynomial ℤ) (k : ℕ) : ℕ :=
  if h : 0 < sumCoef g ∧ 1 ≤ k then
    (PowerSeries.exists_forall_ge_sum_coeff_pos_of_eval_one_pos h.1 h.2).choose else 0

/-- Definitional unfolding of `sumCoefPosBound`. -/
lemma sumCoefPosBound_def (g : Polynomial ℤ) (k : ℕ) :
    sumCoefPosBound g k = if h : 0 < sumCoef g ∧ 1 ≤ k then
      (PowerSeries.exists_forall_ge_sum_coeff_pos_of_eval_one_pos h.1 h.2).choose else 0 := rfl

private lemma lt_sumCoefPosBound_of_sumCoef_le_zero {g : Polynomial ℤ} {k β : ℕ}
    (hg : 0 < sumCoef g) (hk : 1 ≤ k)
    (hsum : sumCoef (powerSeriesJet β ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)) ≤ 0) :
    β < sumCoefPosBound g k := by
  by_contra hge
  have hcond : 0 < sumCoef g ∧ 1 ≤ k := ⟨hg, hk⟩
  have hB : sumCoefPosBound g k ≤ β := Nat.le_of_not_lt hge
  rw [sumCoefPosBound_def, dite_eq_left hcond] at hB
  have hpos :=
    (PowerSeries.exists_forall_ge_sum_coeff_pos_of_eval_one_pos hcond.1 hcond.2).choose_spec β hB
  rw [sumCoef_powerSeriesJet] at hsum; omega

/-- Recursive loop incrementing `β` while `0 < sumCoef g`, `1 ≤ k`, and the degree-`β` jet
coefficient sum of `(g : PowerSeries ℤ) * (mk 1) ^ k` is strictly negative. -/
noncomputable def advanceBoundLt (g : Polynomial ℤ) (k β : ℕ) : ℕ :=
  if h : (0 < sumCoef g ∧ 1 ≤ k) ∧
      sumCoef (powerSeriesJet β ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)) < 0 then
    advanceBoundLt g k (β + 1) else β
termination_by sumCoefPosBound g k - β
decreasing_by
  have hlt := lt_sumCoefPosBound_of_sumCoef_le_zero h.1.1 h.1.2 (le_of_lt h.2); omega

/-- One-step unfolding equation for `advanceBoundLt`. -/
theorem advanceBoundLt_step (g : Polynomial ℤ) (k β : ℕ) :
    advanceBoundLt g k β = if (0 < sumCoef g ∧ 1 ≤ k) ∧
        sumCoef (powerSeriesJet β ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)) < 0 then
      advanceBoundLt g k (β + 1) else β := by
  rw [advanceBoundLt]; simp only [dite_eq_ite]

/-- `advanceBoundLt` never decreases the truncation bound `β`. -/
theorem le_advanceBoundLt (g : Polynomial ℤ) (k β : ℕ) : β ≤ advanceBoundLt g k β := by
  induction β using (advanceBoundLt.induct g k) with
  | case1 β h ih => rw [advanceBoundLt_step, ite_eq_left h]; omega
  | case2 β h => rw [advanceBoundLt_step, ite_eq_right h]

/-- When `0 < g.eval 1` and `1 ≤ k`, the jet coefficient sum at `advanceBoundLt g k β` is
nonnegative. -/
theorem zero_le_sumCoef_advanceBoundLt {g : Polynomial ℤ} {k : ℕ} (hg : 0 < g.eval 1)
    (hk : 1 ≤ k) (β : ℕ) :
    0 ≤ sumCoef (powerSeriesJet (advanceBoundLt g k β)
      ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)) := by
  induction β using (advanceBoundLt.induct g k) with
  | case1 β h ih => rw [advanceBoundLt_step, ite_eq_left h]; exact ih
  | case2 β h =>
    rw [advanceBoundLt_step, ite_eq_right h]
    have hnotlt : ¬ sumCoef (powerSeriesJet β
        ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)) < 0 := fun hlt ↦ h ⟨⟨hg, hk⟩, hlt⟩
    omega

/-- Recursive loop incrementing `β` while `0 < sumCoef g`, `1 ≤ k`, and the degree-`β` jet
coefficient sum of `(g : PowerSeries ℤ) * (mk 1) ^ k` is nonpositive (`≤ 0`). -/
noncomputable def advanceBoundLe (g : Polynomial ℤ) (k β : ℕ) : ℕ :=
  if h : (0 < sumCoef g ∧ 1 ≤ k) ∧
      sumCoef (powerSeriesJet β ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)) ≤ 0 then
    advanceBoundLe g k (β + 1) else β
termination_by sumCoefPosBound g k - β
decreasing_by
  have hlt := lt_sumCoefPosBound_of_sumCoef_le_zero h.1.1 h.1.2 h.2; omega

/-- One-step unfolding equation for `advanceBoundLe`. -/
theorem advanceBoundLe_step (g : Polynomial ℤ) (k β : ℕ) :
    advanceBoundLe g k β = if (0 < sumCoef g ∧ 1 ≤ k) ∧
        sumCoef (powerSeriesJet β ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)) ≤ 0 then
      advanceBoundLe g k (β + 1) else β := by
  rw [advanceBoundLe]; simp only [dite_eq_ite]

/-- `advanceBoundLe` never decreases the truncation bound `β`. -/
theorem le_advanceBoundLe (g : Polynomial ℤ) (k β : ℕ) : β ≤ advanceBoundLe g k β := by
  induction β using (advanceBoundLe.induct g k) with
  | case1 β h ih => rw [advanceBoundLe_step, ite_eq_left h]; omega
  | case2 β h => rw [advanceBoundLe_step, ite_eq_right h]

/-- When `0 < g.eval 1` and `1 ≤ k`, the jet coefficient sum at `advanceBoundLe g k β` is at
least `1`. -/
theorem one_le_sumCoef_advanceBoundLe {g : Polynomial ℤ} {k : ℕ} (hg : 0 < g.eval 1)
    (hk : 1 ≤ k) (β : ℕ) :
    1 ≤ sumCoef (powerSeriesJet (advanceBoundLe g k β)
      ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)) := by
  induction β using (advanceBoundLe.induct g k) with
  | case1 β h ih => rw [advanceBoundLe_step, ite_eq_left h]; exact ih
  | case2 β h =>
    rw [advanceBoundLe_step, ite_eq_right h]
    have hnotle : ¬ sumCoef (powerSeriesJet β
        ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)) ≤ 0 := fun hle ↦ h ⟨⟨hg, hk⟩, hle⟩
    omega

/-- Descending loop over `d = rem - 1, …, 0` testing coefficient nonnegativity of the degree-`β`
jet of `g * inverseOneSubTPowJet (dimM - d) β` and updating `β` via `advance g (dimM - d) β`. -/
noncomputable def hdepthAlgLoop (advance : Polynomial ℤ → ℕ → ℕ → ℕ)
    (g : Polynomial ℤ) (dimM : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, β =>
    if isPositivePoly (powerSeriesJet β
        (((g * inverseOneSubTPowJet (dimM - d) β : Polynomial ℤ) : PowerSeries ℤ))) then d
    else hdepthAlgLoop advance g dimM d (advance g (dimM - d) β)

@[simp, grind =] theorem hdepthAlgLoop_zero (advance : Polynomial ℤ → ℕ → ℕ → ℕ) (g : Polynomial ℤ)
    (dimM β : ℕ) : hdepthAlgLoop advance g dimM 0 β = 0 := rfl

@[simp, grind =] theorem hdepthAlgLoop_succ (advance : Polynomial ℤ → ℕ → ℕ → ℕ) (g : Polynomial ℤ)
    (dimM d β : ℕ) :
    hdepthAlgLoop advance g dimM (d + 1) β =
      if isPositivePoly (powerSeriesJet β
          (((g * inverseOneSubTPowJet (dimM - d) β : Polynomial ℤ) : PowerSeries ℤ))) then d
      else hdepthAlgLoop advance g dimM d (advance g (dimM - d) β) := rfl

/-- `hdepthAlgLoop` always returns a natural number bounded above by `rem`. -/
theorem hdepthAlgLoop_le (advance : Polynomial ℤ → ℕ → ℕ → ℕ) (g : Polynomial ℤ)
    (dimM rem β : ℕ) : hdepthAlgLoop advance g dimM rem β ≤ rem := by
  induction rem generalizing β with
  | zero => simp
  | succ d ih =>
    rw [hdepthAlgLoop_succ]; split_ifs; exacts [Nat.le_succ d, le_trans (ih _) (Nat.le_succ d)]

/-- Descending rational Hilbert depth algorithm returning `dimM` if `g` has nonnegative
coefficients, and otherwise scanning `d = dimM - 1, …, 0` from `β = g.natDegree` using
`advanceBoundLt`. -/
noncomputable def hdepthAlg (g : Polynomial ℤ) (dimM : ℕ) : ℕ :=
  if isPositivePoly g then dimM else hdepthAlgLoop advanceBoundLt g dimM dimM g.natDegree

/-- Definitional unfolding of `hdepthAlg`. -/
lemma hdepthAlg_def (g : Polynomial ℤ) (dimM : ℕ) : hdepthAlg g dimM =
    if isPositivePoly g then dimM else hdepthAlgLoop advanceBoundLt g dimM dimM g.natDegree := rfl

/-- Strict-positivity variant of `hdepthAlg` advancing `β` via `advanceBoundLe` whenever the jet
coefficient sum is nonpositive (`≤ 0`). -/
noncomputable def hdepthAlgStrictPos (g : Polynomial ℤ) (dimM : ℕ) : ℕ :=
  if isPositivePoly g then dimM else hdepthAlgLoop advanceBoundLe g dimM dimM g.natDegree

/-- Definitional unfolding of `hdepthAlgStrictPos`. -/
lemma hdepthAlgStrictPos_def (g : Polynomial ℤ) (dimM : ℕ) : hdepthAlgStrictPos g dimM =
    if isPositivePoly g then dimM else hdepthAlgLoop advanceBoundLe g dimM dimM g.natDegree := rfl

/-! ### 4. Soundness, optimality, and supremum characterization -/

/-- `hdepthAlg g dimM` never exceeds `dimM`. -/
theorem hdepthAlg_le_dim (g : Polynomial ℤ) (dimM : ℕ) : hdepthAlg g dimM ≤ dimM := by
  rw [hdepthAlg_def]; split_ifs; exacts [le_rfl, hdepthAlgLoop_le _ g dimM dimM _]

/-- `hdepthAlgStrictPos g dimM` never exceeds `dimM`. -/
theorem hdepthAlgStrictPos_le_dim (g : Polynomial ℤ) (dimM : ℕ) :
    hdepthAlgStrictPos g dimM ≤ dimM := by
  rw [hdepthAlgStrictPos_def]; split_ifs; exacts [le_rfl, hdepthAlgLoop_le _ g dimM dimM _]

/-- Cancellation identity `(1 - X)^d * (g * (mk 1)^dimM) = g * (mk 1)^(dimM - d)` for `d ≤ dimM`. -/
theorem one_sub_X_pow_mul_coe_mul_mk_one_pow (g : Polynomial ℤ) {d dimM : ℕ} (hd : d ≤ dimM) :
    ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) *
        ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM) =
      (g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (dimM - d) := by
  have hsplit : dimM = (dimM - d) + d := by omega
  have hring : ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) *
      ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ ((dimM - d) + d)) =
        (g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (dimM - d) *
          (((1 - PowerSeries.X : PowerSeries ℤ) ^ d) * (PowerSeries.mk 1) ^ d) := by
    rw [pow_add]; ring
  nth_rw 1 [hsplit]; rw [hring, PowerSeries.one_sub_X_pow_mul_mk_one_pow, mul_one]

/-- Downward monotonicity of coefficient nonnegativity of `(1 - X)^e * F` in the exponent `e`. -/
theorem hasNonnegCoeffs_one_sub_X_pow_mul_of_le {F : PowerSeries ℤ} {d e : ℕ} (hde : d ≤ e)
    (he : (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * F).HasNonnegCoeffs) :
    (((1 - PowerSeries.X : PowerSeries ℤ) ^ d) * F).HasNonnegCoeffs := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  have hid : ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) * F =
      (((1 - PowerSeries.X : PowerSeries ℤ) ^ (d + k)) * F) * (PowerSeries.mk 1) ^ k := by
    calc ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) * F
        = (((1 - PowerSeries.X : PowerSeries ℤ) ^ d) * F) *
            (((1 - PowerSeries.X : PowerSeries ℤ) ^ k) * (PowerSeries.mk 1) ^ k) := by
          rw [PowerSeries.one_sub_X_pow_mul_mk_one_pow, mul_one]
      _ = (((1 - PowerSeries.X : PowerSeries ℤ) ^ (d + k)) * F) * (PowerSeries.mk 1) ^ k := by
          rw [pow_add]; ring
  rw [hid]; exact he.mul (PowerSeries.hasNonnegCoeffs_mk_one.pow k)

private lemma coeff_nonneg_succ_pow_of_tail_and_sumCoef {g : Polynomial ℤ} {k β β' : ℕ}
    (htail : ∀ m > β, 0 ≤ PowerSeries.coeff m ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k))
    (hle : β ≤ β')
    (hsum : 0 ≤ sumCoef (powerSeriesJet β' ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k))) :
    ∀ m > β', 0 ≤ PowerSeries.coeff m ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (k + 1)) := by
  intro m hm
  have hmul : (g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (k + 1) =
      ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k) * PowerSeries.mk 1 := by
    rw [pow_succ, mul_assoc]
  have hsplit : m + 1 = (β' + 1) + (m - β') := by omega
  rw [hmul, PowerSeries.coeff_mul_mk_one, hsplit, Finset.sum_range_add]
  rw [sumCoef_powerSeriesJet] at hsum
  exact add_nonneg hsum (Finset.sum_nonneg fun i _ ↦ htail (β' + 1 + i) (by omega))

private lemma hdepthAlgLoop_correct {advance : Polynomial ℤ → ℕ → ℕ → ℕ} {g : Polynomial ℤ}
    {dimM : ℕ} (hadv_le : ∀ k, 1 ≤ k → ∀ β, β ≤ advance g k β)
    (hadv_sum : ∀ k, 1 ≤ k → ∀ β,
      0 ≤ sumCoef (powerSeriesJet (advance g k β) ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)))
    (h_hp : ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM).HasNonnegCoeffs) :
    ∀ {rem : ℕ}, rem ≤ dimM → ∀ β : ℕ,
      (∀ d, rem = d + 1 → ∀ m > β,
        0 ≤ PowerSeries.coeff m ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (dimM - d))) →
      (∀ e, rem ≤ e → ¬ (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
          ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM)).HasNonnegCoeffs) →
      (((1 - PowerSeries.X : PowerSeries ℤ) ^ (hdepthAlgLoop advance g dimM rem β)) *
          ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM)).HasNonnegCoeffs ∧
        ∀ e, (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
            ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM)).HasNonnegCoeffs →
          e ≤ hdepthAlgLoop advance g dimM rem β
  | 0, _, _, _, habove => by
    rw [hdepthAlgLoop_zero]
    exact ⟨by simpa using h_hp, fun e he ↦ False.elim (habove e (Nat.zero_le e) he)⟩
  | d + 1, hrem, β, htail, habove => by
    rw [hdepthAlgLoop_succ, powerSeriesJet_mul_inverseOneSubTPowJet]
    have hd_le : d ≤ dimM := by omega
    have hk : 1 ≤ dimM - d := by omega
    by_cases hjet : isPositivePoly
        (powerSeriesJet β ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (dimM - d))) = true
    · rw [ite_eq_left hjet]
      rw [isPositivePoly_eq_true_iff, hasNonnegCoeffs_powerSeriesJet_iff] at hjet
      refine ⟨?_, fun e he ↦ by by_contra hgt; exact habove e (by omega) he⟩
      rw [one_sub_X_pow_mul_coe_mul_mk_one_pow g hd_le, PowerSeries.hasNonnegCoeffs_iff]
      intro m; exact if hm : m ≤ β then hjet m hm else htail d rfl m (by omega)
    · rw [ite_eq_right hjet]
      have hnot_nn : ¬ ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (dimM - d)).HasNonnegCoeffs :=
        fun hnn ↦ hjet ((isPositivePoly_eq_true_iff _).mpr
          ((hasNonnegCoeffs_powerSeriesJet_iff _ _).mpr fun i _ ↦ hnn.coeff_nonneg i))
      refine hdepthAlgLoop_correct hadv_le hadv_sum h_hp hd_le (advance g (dimM - d) β) ?_ ?_
      · intro d' hd'
        have hstep : dimM - d' = (dimM - d) + 1 := by omega
        rw [hstep]
        exact coeff_nonneg_succ_pow_of_tail_and_sumCoef (htail d rfl)
          (hadv_le (dimM - d) hk β) (hadv_sum (dimM - d) hk β)
      · intro e he_ge he_nn
        by_cases hed : e = d
        · subst hed; rw [one_sub_X_pow_mul_coe_mul_mk_one_pow g hd_le] at he_nn; exact hnot_nn he_nn
        · exact habove e (by omega) he_nn

private lemma hdepthAlg_gen_correct {advance : Polynomial ℤ → ℕ → ℕ → ℕ} {g : Polynomial ℤ}
    {dimM : ℕ} (h_pos : 0 < g.eval 1)
    (hadv_le : ∀ k, 1 ≤ k → ∀ β, β ≤ advance g k β)
    (hadv_sum : ∀ k, 1 ≤ k → ∀ β,
      0 ≤ sumCoef (powerSeriesJet (advance g k β) ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k)))
    (h_hp : ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM).HasNonnegCoeffs) :
    let res := if isPositivePoly g then dimM else hdepthAlgLoop advance g dimM dimM g.natDegree
    (((1 - PowerSeries.X : PowerSeries ℤ) ^ res) *
        ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM)).HasNonnegCoeffs ∧
      ∀ e, (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
          ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM)).HasNonnegCoeffs → e ≤ res := by
  have htop : ((1 - PowerSeries.X : PowerSeries ℤ) ^ dimM) *
      ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM) = (g : PowerSeries ℤ) := by
    simpa using one_sub_X_pow_mul_coe_mul_mk_one_pow g (le_rfl : dimM ≤ dimM)
  by_cases hg : isPositivePoly g = true
  · dsimp only; rw [ite_eq_left hg]; rw [isPositivePoly_eq_true_iff] at hg
    refine ⟨?_, fun e he ↦ PowerSeries.le_of_one_sub_X_pow_mul_hasNonnegCoeffs h_pos htop he⟩
    rw [htop]; exact (PowerSeries.hasNonnegCoeffs_coe_polynomial_iff g).mpr hg
  · dsimp only; rw [ite_eq_right hg]
    refine hdepthAlgLoop_correct hadv_le hadv_sum h_hp le_rfl g.natDegree ?_ ?_
    · intro d hd m hm
      have hk1 : dimM - d = 1 := by omega
      rw [hk1, pow_one, PowerSeries.coeff_coe_mul_mk_one_of_ge_natDegree (by omega)]; omega
    · intro e he_ge he_nn
      have he_eq : e = dimM := le_antisymm
        (PowerSeries.le_of_one_sub_X_pow_mul_hasNonnegCoeffs h_pos htop he_nn) he_ge
      subst he_eq; rw [htop, PowerSeries.hasNonnegCoeffs_coe_polynomial_iff] at he_nn
      exact hg ((isPositivePoly_eq_true_iff g).mpr he_nn)

/-- Soundness of `hdepthAlg`: if `0 < g.eval 1` and `(g : PowerSeries ℤ) * (mk 1)^dimM` has
nonnegative coefficients, then multiplying by `(1 - X)^(hdepthAlg g dimM)` preserves coefficient
nonnegativity. -/
theorem hasNonnegCoeffs_one_sub_X_pow_hdepthAlg {g : Polynomial ℤ} {dimM : ℕ}
    (h_pos : 0 < g.eval 1)
    (h_hp : ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM).HasNonnegCoeffs) :
    (((1 - PowerSeries.X : PowerSeries ℤ) ^ (hdepthAlg g dimM)) *
      ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM)).HasNonnegCoeffs := by
  rw [hdepthAlg_def]
  exact (hdepthAlg_gen_correct h_pos (fun k _ β ↦ le_advanceBoundLt g k β)
    (fun _ hk β ↦ zero_le_sumCoef_advanceBoundLt h_pos hk β) h_hp).1

/-- Optimality of `hdepthAlg`: if `0 < g.eval 1`, `(g : PowerSeries ℤ) * (mk 1)^dimM` has
nonnegative coefficients, and `(1 - X)^e * (g * (mk 1)^dimM)` has nonnegative coefficients, then
`e ≤ hdepthAlg g dimM`. -/
theorem le_hdepthAlg_of_one_sub_X_pow_mul_hasNonnegCoeffs {g : Polynomial ℤ} {dimM e : ℕ}
    (h_pos : 0 < g.eval 1)
    (h_hp : ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM).HasNonnegCoeffs)
    (he : (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
      ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM)).HasNonnegCoeffs) :
    e ≤ hdepthAlg g dimM := by
  rw [hdepthAlg_def]
  exact (hdepthAlg_gen_correct h_pos (fun k _ β ↦ le_advanceBoundLt g k β)
    (fun _ hk β ↦ zero_le_sumCoef_advanceBoundLt h_pos hk β) h_hp).2 e he

/-- In `ℕ∞`, `hdepthAlg g dimM` equals the supremum of all exponents `e : ℕ` such that
`(1 - X)^e * (g * (mk 1)^dimM)` has nonnegative coefficients. -/
theorem hdepthAlg_eq_sSup {g : Polynomial ℤ} {dimM : ℕ} (h_pos : 0 < g.eval 1)
    (h_hp : ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM).HasNonnegCoeffs) :
    ((hdepthAlg g dimM : ℕ) : ℕ∞) =
      sSup {d : ℕ∞ | ∃ e : ℕ, d = e ∧ (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
        ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM)).HasNonnegCoeffs} := by
  refine le_antisymm
    (le_sSup ⟨hdepthAlg g dimM, rfl, hasNonnegCoeffs_one_sub_X_pow_hdepthAlg h_pos h_hp⟩)
    (sSup_le ?_)
  rintro d ⟨e, rfl, he⟩
  exact Nat.cast_le.mpr (le_hdepthAlg_of_one_sub_X_pow_mul_hasNonnegCoeffs h_pos h_hp he)

/-- Whenever `0 < g.eval 1`, the supremum in `ℕ∞` of exponents `e : ℕ` for which
`(1 - X)^e * (g * (mk 1)^dimM)` has nonnegative coefficients is bounded above by `dimM`. -/
theorem sSup_one_sub_X_pow_mul_hasNonnegCoeffs_le_dim {g : Polynomial ℤ} {dimM : ℕ}
    (h_pos : 0 < g.eval 1) :
    sSup {d : ℕ∞ | ∃ e : ℕ, d = e ∧ (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
      ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM)).HasNonnegCoeffs} ≤ dimM := by
  have htop : ((1 - PowerSeries.X : PowerSeries ℤ) ^ dimM) *
      ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM) = (g : PowerSeries ℤ) := by
    simpa using one_sub_X_pow_mul_coe_mul_mk_one_pow g (le_rfl : dimM ≤ dimM)
  refine sSup_le ?_; rintro d ⟨e, rfl, he⟩
  exact Nat.cast_le.mpr (PowerSeries.le_of_one_sub_X_pow_mul_hasNonnegCoeffs h_pos htop he)

/-- Both bound-advancement variants `hdepthAlgStrictPos` and `hdepthAlg` compute the exact same
Hilbert depth whenever `0 < g.eval 1` and `(g : PowerSeries ℤ) * (mk 1)^dimM` has nonnegative
coefficients. -/
theorem hdepthAlgStrictPos_eq_hdepthAlg {g : Polynomial ℤ} {dimM : ℕ} (h_pos : 0 < g.eval 1)
    (h_hp : ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM).HasNonnegCoeffs) :
    hdepthAlgStrictPos g dimM = hdepthAlg g dimM := by
  have hstrict := hdepthAlg_gen_correct (advance := advanceBoundLe) h_pos
    (fun k _ β ↦ le_advanceBoundLe g k β)
    (fun _ hk β ↦ le_trans zero_le_one (one_le_sumCoef_advanceBoundLe h_pos hk β)) h_hp
  rw [← hdepthAlgStrictPos_def] at hstrict
  exact le_antisymm
    (le_hdepthAlg_of_one_sub_X_pow_mul_hasNonnegCoeffs h_pos h_hp hstrict.1)
    (hstrict.2 _ (hasNonnegCoeffs_one_sub_X_pow_hdepthAlg h_pos h_hp))

/-! ### 5. Degree-4 benchmark numerator and Singular jet evaluations -/

/-- Benchmark Hilbert–Poincaré numerator `2 - 3X - 2X^2 + 2X^3 + 4X^4 : Polynomial ℤ`. -/
noncomputable def example2Poly : Polynomial ℤ :=
  2 - 3 * Polynomial.X - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4

/-- Definitional unfolding of `example2Poly`. -/
lemma example2Poly_def : example2Poly =
    2 - 3 * Polynomial.X - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 := rfl

/-- `example2Poly` evaluates to `3` at `1`. -/
theorem eval_one_example2Poly : example2Poly.eval 1 = 3 := by rw [example2Poly_def]; norm_num

/-- `example2Poly` has natural degree `4`. -/
theorem natDegree_example2Poly : example2Poly.natDegree = 4 := by
  rw [example2Poly_def]; compute_degree!

private lemma powerSeriesJet_mul_mk_one_pow_eq {g p q : Polynomial ℤ} {j k : ℕ}
    (hp : p.natDegree ≤ j)
    (hdecomp : g = p * (1 - Polynomial.X) ^ k + Polynomial.X ^ (j + 1) * q) :
    powerSeriesJet j ((g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k) = p := by
  have hd : (g : PowerSeries ℤ) = (p : PowerSeries ℤ) * (1 - PowerSeries.X) ^ k +
      PowerSeries.X ^ (j + 1) * (q : PowerSeries ℤ) := by simp [hdecomp]
  have hcoe : (g : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k = (p : PowerSeries ℤ) +
      PowerSeries.X ^ (j + 1) * ((q : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k) := by
    rw [hd, add_mul, mul_assoc, PowerSeries.one_sub_X_pow_mul_mk_one_pow, mul_one, mul_assoc]
  rw [hcoe, powerSeriesJet_def, map_add, PowerSeries.trunc_X_pow_self_mul, add_zero,
    PowerSeries.trunc_coe_eq_self (Nat.lt_succ_of_le hp)]

/-- Degree-`4` jet of `example2Poly / (1 - X)`: `2 - X - 3X^2 - X^3 + 3X^4`. -/
theorem powerSeriesJet_four_example2Poly_pow_one :
    powerSeriesJet 4 ((example2Poly : PowerSeries ℤ) * PowerSeries.mk 1) =
      2 - Polynomial.X - 3 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 := by
  simpa using powerSeriesJet_mul_mk_one_pow_eq (k := 1) (q := 3) (by compute_degree!)
    (by rw [example2Poly_def]; ring)

/-- Degree-`5` jet of `example2Poly / (1 - X)^1`: `2 - X - 3X^2 - X^3 + 3X^4 + 3X^5`. -/
theorem powerSeriesJet_five_example2Poly_pow_one :
    powerSeriesJet 5 ((example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 1) =
      2 - Polynomial.X - 3 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 +
        3 * Polynomial.X ^ 5 := by
  refine powerSeriesJet_mul_mk_one_pow_eq (q := 3) (by compute_degree!) ?_
  rw [example2Poly_def]; ring

/-- Degree-`5` jet of `example2Poly / (1 - X)^2`: `2 + X - 2X^2 - 3X^3 + 3X^5`. -/
theorem powerSeriesJet_five_example2Poly_pow_two :
    powerSeriesJet 5 ((example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 2) =
      2 + Polynomial.X - 2 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 5 := by
  refine powerSeriesJet_mul_mk_one_pow_eq (q := 6 - 3 * Polynomial.X) (by compute_degree!) ?_
  rw [example2Poly_def]; ring

/-- Degree-`5` jet of `example2Poly / (1 - X)^3`: `2 + 3X + X^2 - 2X^3 - 2X^4 + X^5`. -/
theorem powerSeriesJet_five_example2Poly_pow_three :
    powerSeriesJet 5 ((example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 3) =
      2 + 3 * Polynomial.X + Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 := by
  refine powerSeriesJet_mul_mk_one_pow_eq
    (q := 7 - 5 * Polynomial.X + Polynomial.X ^ 2) (by compute_degree!) ?_
  rw [example2Poly_def]; ring

/-- Degree-`5` jet of `example2Poly / (1 - X)^4`: `2 + 5X + 6X^2 + 4X^3 + 2X^4 + 3X^5`. -/
theorem powerSeriesJet_five_example2Poly_pow_four :
    powerSeriesJet 5 ((example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 4) =
      2 + 5 * Polynomial.X + 6 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
        3 * Polynomial.X ^ 5 := by
  refine powerSeriesJet_mul_mk_one_pow_eq
    (q := 10 - 14 * Polynomial.X + 10 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3)
    (by compute_degree!) ?_
  rw [example2Poly_def]; ring

/-- The coefficient sum of the degree-`4` jet of `example2Poly / (1 - X)` equals `0`. -/
theorem sumCoef_powerSeriesJet_four_example2Poly :
    sumCoef (powerSeriesJet 4 ((example2Poly : PowerSeries ℤ) * PowerSeries.mk 1)) = 0 := by
  rw [powerSeriesJet_four_example2Poly_pow_one, sumCoef_def]; norm_num

/-- The coefficient sum of the degree-`5` jet of `example2Poly / (1 - X)` equals `3`. -/
theorem sumCoef_powerSeriesJet_five_example2Poly :
    sumCoef (powerSeriesJet 5 ((example2Poly : PowerSeries ℤ) * PowerSeries.mk 1)) = 3 := by
  have hjet := powerSeriesJet_five_example2Poly_pow_one
  rw [pow_one] at hjet; rw [hjet, sumCoef_def]; norm_num

/-- Because the degree-`4` jet of `example2Poly / (1 - X)` has vanishing coefficient sum while the
degree-`5` jet has coefficient sum `3 > 0`, `advanceBoundLe example2Poly 1 4` advances to `5`. -/
theorem advanceBoundLe_example2Poly_one_four : advanceBoundLe example2Poly 1 4 = 5 := by
  have hg : 0 < sumCoef example2Poly := by rw [sumCoef_def, eval_one_example2Poly]; omega
  rw [advanceBoundLe_step, pow_one, sumCoef_powerSeriesJet_four_example2Poly]
  have hcond4 : (0 < sumCoef example2Poly ∧ 1 ≤ 1) ∧ (0 : ℤ) ≤ 0 := ⟨⟨hg, le_rfl⟩, le_rfl⟩
  rw [ite_eq_left hcond4, advanceBoundLe_step, pow_one, sumCoef_powerSeriesJet_five_example2Poly]
  have hcond5 : ¬ ((0 < sumCoef example2Poly ∧ 1 ≤ 1) ∧ (3 : ℤ) ≤ 0) := by omega
  rw [ite_eq_right hcond5]

/-- For every `dimM ≥ 4`, `(example2Poly : PowerSeries ℤ) * (mk 1)^dimM` has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_example2Poly_mul_mk_one_pow {dimM : ℕ} (hdim : 4 ≤ dimM) :
    ((example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ dimM).HasNonnegCoeffs := by
  let P₀ : Polynomial ℤ := Polynomial.C 2 + Polynomial.C 5 * Polynomial.X +
    Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X ^ 3 +
    Polynomial.C 2 * Polynomial.X ^ 4
  let P₃ : Polynomial ℤ := Polynomial.C 3 * Polynomial.X ^ 5 + Polynomial.X ^ 6 +
    Polynomial.C 5 * Polynomial.X ^ 7
  let P₄ : Polynomial ℤ := Polynomial.C 3 * Polynomial.X ^ 8
  have hpoly : example2Poly = P₀ * (1 - Polynomial.X) ^ 4 + P₃ * (1 - Polynomial.X) + P₄ := by
    dsimp [example2Poly, P₀, P₃, P₄]; simp only [map_ofNat]; ring
  have hd : (example2Poly : PowerSeries ℤ) = (P₀ : PowerSeries ℤ) * (1 - PowerSeries.X) ^ 4 +
      (P₃ : PowerSeries ℤ) * (1 - PowerSeries.X) + (P₄ : PowerSeries ℤ) := by simp [hpoly]
  have h3 : ((P₃ : PowerSeries ℤ) * (1 - PowerSeries.X)) * (PowerSeries.mk 1) ^ 4 =
      (P₃ : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 3 := by
    have hmul : ((P₃ : PowerSeries ℤ) * (1 - PowerSeries.X)) * (PowerSeries.mk 1) ^ 4 =
        (P₃ : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 3 *
          ((1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk 1) := by ring
    rw [hmul, PowerSeries.one_sub_X_mul_mk_one, mul_one]
  have hfour : (example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 4 =
      (P₀ : PowerSeries ℤ) + (P₃ : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 3 +
        (P₄ : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 4 := by
    rw [hd, add_mul, add_mul, mul_assoc, PowerSeries.one_sub_X_pow_mul_mk_one_pow, mul_one, h3]
  have hX := Polynomial.hasNonnegCoeffs_X (R := ℤ)
  have hc : ∀ c : ℤ, 0 ≤ c → (Polynomial.C c).HasNonnegCoeffs := fun _ h ↦
    Polynomial.hasNonnegCoeffs_C h
  have hP₀ : P₀.HasNonnegCoeffs := ((((hc 2 (by omega)).add ((hc 5 (by omega)).mul hX)).add
    ((hc 6 (by omega)).mul (hX.pow 2))).add ((hc 4 (by omega)).mul (hX.pow 3))).add
    ((hc 2 (by omega)).mul (hX.pow 4))
  have hP₃ : P₃.HasNonnegCoeffs := (((hc 3 (by omega)).mul (hX.pow 5)).add (hX.pow 6)).add
    ((hc 5 (by omega)).mul (hX.pow 7))
  have hP₄ : P₄.HasNonnegCoeffs := (hc 3 (by omega)).mul (hX.pow 8)
  have hnn4 : ((example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 4).HasNonnegCoeffs := by
    rw [hfour]
    exact (((PowerSeries.hasNonnegCoeffs_coe_polynomial_iff P₀).mpr hP₀).add
      (((PowerSeries.hasNonnegCoeffs_coe_polynomial_iff P₃).mpr hP₃).mul
        (PowerSeries.hasNonnegCoeffs_mk_one.pow 3))).add
      (((PowerSeries.hasNonnegCoeffs_coe_polynomial_iff P₄).mpr hP₄).mul
        (PowerSeries.hasNonnegCoeffs_mk_one.pow 4))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdim
  rw [pow_add, ← mul_assoc]; exact hnn4.mul (PowerSeries.hasNonnegCoeffs_mk_one.pow k)

/-- For every `dimM ≥ 4`, `hdepthAlg example2Poly dimM = dimM - 4`. -/
theorem hdepthAlg_example2Poly {dimM : ℕ} (hdim : 4 ≤ dimM) :
    hdepthAlg example2Poly dimM = dimM - 4 := by
  have hpos : 0 < example2Poly.eval 1 := by rw [eval_one_example2Poly]; omega
  have hhp := hasNonnegCoeffs_example2Poly_mul_mk_one_pow hdim
  have hge : dimM - 4 ≤ hdepthAlg example2Poly dimM := by
    refine le_hdepthAlg_of_one_sub_X_pow_mul_hasNonnegCoeffs hpos hhp ?_
    rw [one_sub_X_pow_mul_coe_mul_mk_one_pow example2Poly (by omega)]
    have hsub : dimM - (dimM - 4) = 4 := by omega
    rw [hsub]; exact hasNonnegCoeffs_example2Poly_mul_mk_one_pow (le_rfl : 4 ≤ 4)
  have hlt : ¬ dimM - 3 ≤ hdepthAlg example2Poly dimM := by
    intro hbad
    have hnn3 := hasNonnegCoeffs_one_sub_X_pow_mul_of_le hbad
      (hasNonnegCoeffs_one_sub_X_pow_hdepthAlg hpos hhp)
    rw [one_sub_X_pow_mul_coe_mul_mk_one_pow example2Poly (by omega)] at hnn3
    have hsub3 : dimM - (dimM - 3) = 3 := by omega
    rw [hsub3] at hnn3
    have hc3 := hnn3.coeff_nonneg 3
    have hjet3 :=
      congrArg (fun p : Polynomial ℤ ↦ p.coeff 3) powerSeriesJet_five_example2Poly_pow_three
    rw [coeff_powerSeriesJet, ite_eq_left (by omega : 3 ≤ 5)] at hjet3
    simp [Polynomial.coeff_X] at hjet3; omega
  omega

/-- For every `dimM ≥ 4`, `hdepthAlgStrictPos example2Poly dimM = dimM - 4`. -/
theorem hdepthAlgStrictPos_example2Poly {dimM : ℕ} (hdim : 4 ≤ dimM) :
    hdepthAlgStrictPos example2Poly dimM = dimM - 4 := by
  have hpos : 0 < example2Poly.eval 1 := by rw [eval_one_example2Poly]; omega
  rw [hdepthAlgStrictPos_eq_hdepthAlg hpos (hasNonnegCoeffs_example2Poly_mul_mk_one_pow hdim),
    hdepthAlg_example2Poly hdim]

end Papers.arxiv_1307_6084
