module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Håstad, "Satisfying Degree- $d$
   Equations over GF[2] ${ }^{n}$", toc-v009a027, DOI:
   https://doi.org/10.4086/toc.2013.v009a027. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v009a027.LiftedPCP
public import Papers.toc_v009a027.SatisfiableAlg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inapproximability of Satisfiable `MAX-d-EQ` and MAX-CSP Consequences (Theorems 4.3, 4.4, 5.1–5.3)

This module proves the remaining main theorems of Johan Håstad's paper
*"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"* (`doi:10.4086/toc.2013.v009a027`):

* **Theorem 4.4**: Håstad's explicit distribution $D_d$ on $P_d^{-1}(1)$ has $m_{D_d} \le 1/2 < 1$,
  establishing approximation resistance of $Q_d = P_d^L$ on satisfiable instances.
* **Theorem 4.3**: For $d \ge 2$ and $\varepsilon > 0$, it is NP-hard to satisfy a fraction
  $2^{1-d} - 2^{1-2d} + \varepsilon$ of equations in a satisfiable `MAX-d-EQ` system.
* **Theorem 5.1**: For any non-trivial predicate $P$ accepting at least one input, $P^L$ is
  approximation resistant.
* **Theorem 5.2**: For any predicate $P$ whose accepting set $P^{-1}(1)$ is not contained in any
  $(k - 1)$-dimensional affine subspace of $\{0, 1\}^k$, $P^L$ is approximation resistant on
  satisfiable instances.
* **Theorem 5.3** and the concrete degree-3 example $x_1(x_2 x_3 + x_4 x_5) = 1$: if $P$ is a
  degree-$d$ polynomial with $r$ linearly independent affine factors and
  $r(P) < 2^{1-(d-r)} - 2^{1-2(d-r)}$, then $P^L$ is approximation resistant, admits a
  polynomial-time $(2^{1-(d-r)} - 2^{1-2(d-r)})$-approximation on satisfiable instances, and
  hence is not approximation resistant on satisfiable instances unless $P = NP$.
* Formal witness for the typographical slip on line 439 ("unless $NP \neq P$" vs. "unless $P =
NP$").

## Main results

* `Papers.toc_v009a027.theorem_5_1`: Theorem 5.1.
* `Papers.toc_v009a027.theorem_5_2`: Theorem 5.2.
* `Papers.toc_v009a027.theorem_4_4`: Theorem 4.4 (via Håstad's explicit $D_d$ with
  $m_{D_d} \le 1/2$).
* `Papers.toc_v009a027.gapMaxDEq_sat_npHard`, `Papers.toc_v009a027.theorem_4_3`: Theorem 4.3.
* `Papers.toc_v009a027.theorem_5_3`: Theorem 5.3.
* `Papers.toc_v009a027.example_theorem_5_3`: concrete example $x_1(x_2 x_3 + x_4 x_5) = 1$.
* `Papers.toc_v009a027.theorem_5_3_typo_witness`: compiling witness for the line 439 typo.
-/

public section

namespace Papers.toc_v009a027

open Finset Cslib.BitString Cslib.Logic.PL Cslib.Complexity Cslib.Probability.PMF
  Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Part 1: Theorem 5.1 (General approximation resistance of $P^L$) -/

private theorem bernoulli_sub_le_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx1
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- **Theorem 5.1 (Håstad 2013)**: For any predicate $P : \{0,1\}^k \to \{0,1\}$ accepting at
least one input, the 3-XOR-lifted predicate $P^L$ is approximation resistant. -/
theorem theorem_5_1 {k : ℕ} (P : (Fin k → Bool) → Bool)
    (hacc : ∃ α : Fin k → Bool, P α = true) :
    IsApproxResistant (liftPred P) := by
  obtain ⟨α, hα⟩ := hacc
  intro ε hε hgap
  rw [randomSatProb_liftPred] at hgap ⊢
  -- Choose integer `q ≥ 2` with `k / q ≤ ε`.
  let q : ℕ := max 2 (Nat.ceil ((k : ℝ) / ε) + 1)
  have hq2 : 2 ≤ q := le_max_left _ _
  have hq_pos : 0 < q := by omega
  have hq_pos_R : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
  have hk_div_q : (k : ℝ) / (q : ℝ) ≤ ε := by
    rw [div_le_iff₀ hq_pos_R]
    have h1 : (k : ℝ) / ε ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right 2 _))
    have h2 := (div_le_iff₀ hε).1 h1
    linarith
  let Ω := Fin k → Fin q
  have : Nonempty Ω := ⟨fun _ => ⟨0, hq_pos⟩⟩
  let sample : Ω → Fin k → Bool := fun r i => if (r i : ℕ) = 0 then !(α i) else α i
  let D := (uniformOfFintype Ω).map sample
  -- Completeness: `∑ w, D w * P w ≥ (1 - 1 / q) ^ k ≥ 1 - k / q ≥ 1 - ε`.
  have hcomp : 1 - ε ≤ ∑ w : Fin k → Bool, (D w).toReal * bitVal ℝ (P w) := by
    have hge_alpha : (D α).toReal ≤ ∑ w : Fin k → Bool, (D w).toReal * bitVal ℝ (P w) := by
      have h1 := Finset.single_le_sum (f := fun w : Fin k → Bool => (D w).toReal * bitVal ℝ (P w))
        (fun w _ => mul_nonneg ENNReal.toReal_nonneg (by cases P w <;> simp [bitVal]))
        (Finset.mem_univ α)
      simpa [hα, bitVal_true] using h1
    have hDα : (D α).toReal = (1 - 1 / (q : ℝ)) ^ k := by
      have h1 : (D α).toReal = ∑ r : Ω, ((uniformOfFintype Ω) r).toReal *
          (if sample r = α then (1 : ℝ) else 0) := by
        rw [← sum_map_mul (uniformOfFintype Ω) sample (fun w => if w = α then (1 : ℝ) else 0)]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      rw [h1]
      simp only [uniformOfFintype_apply, ENNReal.toReal_inv, Ω, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        inv_mul_eq_div, ← Finset.sum_div]
      have hind (r : Ω) : (if sample r = α then (1 : ℝ) else 0) =
          ∏ i : Fin k, if (r i : ℕ) ≠ 0 then (1 : ℝ) else 0 := by
        by_cases h : sample r = α
        · simp only [h, ↓reduceIte]
          refine (Finset.prod_eq_one fun i _ => ?_).symm
          have hi := congrFun h i
          dsimp only [sample] at hi
          by_cases hr0 : (r i : ℕ) = 0
          · simp only [hr0, ↓reduceIte] at hi
            cases hαi : α i <;> simp [hαi] at hi
          · simp [hr0]
        · simp only [h, ↓reduceIte]
          obtain ⟨i, hi⟩ : ∃ i, sample r i ≠ α i := by
            by_contra hall; push Not at hall; exact h (funext hall)
          have hr0 : (r i : ℕ) = 0 := by
            by_contra hne; exact hi (by simp [sample, hne])
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hr0])).symm
      simp_rw [hind]
      rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin q) => if (a : ℕ) ≠ 0 then (1 : ℝ) else 0)]
      have hsingle : ∑ a : Fin q, (if (a : ℕ) ≠ 0 then (1 : ℝ) else 0) = (q : ℝ) - 1 := by
        have htot : ∑ a : Fin q, ((if (a : ℕ) ≠ 0 then (1 : ℝ) else 0) +
            (if (a : ℕ) = 0 then (1 : ℝ) else 0)) = (q : ℝ) := by
          have : ∀ a : Fin q, (if (a : ℕ) ≠ 0 then (1 : ℝ) else 0) +
              (if (a : ℕ) = 0 then (1 : ℝ) else 0) = 1 := fun a => by
            by_cases h : (a : ℕ) = 0 <;> simp [h]
          simp_rw [this]; simp
        have hzero : ∑ a : Fin q, (if (a : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single (⟨0, hq_pos⟩ : Fin q)]
          · simp
          · intro a _ ha
            have hne : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
            simp only [hne, ↓reduceIte]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_add_distrib, hzero] at htot
        linarith
      simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]
      congr 1; field_simp
    have hbern := bernoulli_sub_le_pow (x := 1 / (q : ℝ))
      (by rw [div_le_one hq_pos_R]; exact_mod_cast (by omega : 1 ≤ q)) k
    rw [mul_one_div] at hbern
    linarith
  -- Bias bound: `maxNonTrivialBias D ≤ 1 - 2 / q < 1`!
  have hmD_lt : maxNonTrivialBias D < 1 := by
    refine maxNonTrivialBias_lt_one_of_forall D fun S hS => ?_
    rw [sum_map_mul]
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div, ← Finset.sum_div, ← Fintype.expect_eq_sum_div_card]
    have hprod_eq : (𝔼 r : Ω, chi ℝ S (sample r)) =
        ∏ i ∈ S, 𝔼 a : Fin q, signVal (if (a : ℕ) = 0 then !(α i) else α i) := by
      simp_rw [chi_eq_prod_signVal]
      rw [Fintype.expect_eq_sum_div_card]
      change (∑ r : Fin k → Fin q, ∏ i ∈ S, signVal (sample r i)) /
          (Fintype.card (Fin k → Fin q) : ℝ) = _
      have hre : (∑ r : Fin k → Fin q, ∏ i ∈ S, signVal (sample r i)) =
          ∑ r : Fin k → Fin q, ∏ i : Fin k,
            if i ∈ S then signVal (if (r i : ℕ) = 0 then !(α i) else α i) else 1 :=
        Finset.sum_congr rfl fun r _ => by
          rw [← Finset.prod_filter]; simp [sample]
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, hre,
        ← Fintype.prod_sum (fun (i : Fin k) (a : Fin q) =>
          if i ∈ S then signVal (if (a : ℕ) = 0 then !(α i) else α i) else 1),
        show (q : ℝ) ^ k = ∏ _i : Fin k, (q : ℝ) by simp, ← Finset.prod_div_distrib]
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [hi, Fintype.expect_eq_sum_div_card]
      · intro i _ hi
        simp [hi, div_self hq_pos_R.ne']
    rw [hprod_eq, Finset.abs_prod]
    have heach (i : Fin k) :
        |𝔼 a : Fin q, signVal (if (a : ℕ) = 0 then !(α i) else α i)| = 1 - 2 / (q : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      have hsum : ∑ a : Fin q, signVal (if (a : ℕ) = 0 then !(α i) else α i) =
          signVal (α i) * ((q : ℝ) - 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q))]
        simp only [↓reduceIte, signVal_not]
        have hrest : ∑ a ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q),
            signVal (if (a : ℕ) = 0 then !(α i) else α i) = ((q - 1 : ℕ) : ℝ) * signVal (α i) := by
          have hcon : ∀ a ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q),
              signVal (if (a : ℕ) = 0 then !(α i) else α i) = signVal (α i) := by
            intro a ha
            have hne : (a : ℕ) ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
            simp only [hne, ↓reduceIte]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hrest, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        ring
      rw [hsum, abs_div, abs_mul, abs_of_pos hq_pos_R]
      have hs1 : |signVal (α i)| = 1 := by cases α i <;> simp [signVal]
      have hq2' : 0 ≤ (q : ℝ) - 2 := by
        have : (2 : ℝ) ≤ q := Nat.cast_le.2 hq2; linarith
      rw [hs1, one_mul, abs_of_nonneg hq2']
      field_simp
    simp_rw [heach, Finset.prod_const]
    have hnn : 0 ≤ 1 - 2 / (q : ℝ) := by
      rw [sub_nonneg, div_le_one hq_pos_R]; exact_mod_cast hq2
    have hlt1 : 1 - 2 / (q : ℝ) < 1 := sub_lt_self 1 (by positivity)
    exact pow_lt_one₀ hnn hlt1 (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hS))
  have hmain := gapMaxPred_liftPred_npHard P sample hmD_lt hε (by linarith)
  refine hmain.mono ?_ ?_
  · intro F hF
    rw [mem_yes_GapMaxPred] at hF ⊢
    exact ⟨hF.1, hcomp.trans hF.2⟩
  · intro F hF
    rw [mem_no_GapMaxPred (by linarith)] at hF
    rw [mem_no_GapMaxPred hgap]
    exact hF

/-! ### Part 2: Theorem 5.2 (Approximation resistance on satisfiable instances) -/

/-- **Theorem 5.2 (Håstad 2013)**: If $P : \{0, 1\}^k \to \{0, 1\}$ accepts at least one input
and $P^{-1}(1)$ is not contained in any $(k - 1)$-dimensional affine subspace of $\{0, 1\}^k$
(i.e. `NoAffineFactor (fun x => bitVal (ZMod 2) (P x))`), then $P^L$ is approximation resistant
on satisfiable instances. -/
theorem theorem_5_2 {k : ℕ} (P : (Fin k → Bool) → Bool)
    (hacc : ∃ α : Fin k → Bool, P α = true)
    (hnoaff : NoAffineFactor (fun x => bitVal (ZMod 2) (P x))) :
    IsApproxResistantSat (liftPred P) := by
  intro ε hε hgap
  rw [randomSatProb_liftPred] at hgap ⊢
  let Ω := { y : Fin k → Bool // P y = true }
  have : Nonempty Ω := let ⟨α, hα⟩ := hacc; ⟨⟨α, hα⟩⟩
  let sample : Ω → Fin k → Bool := Subtype.val
  let D := (uniformOfFintype Ω).map sample
  have hcomp : ∑ w : Fin k → Bool, (D w).toReal * bitVal ℝ (P w) = 1 := by
    rw [sum_map_mul]
    have h1 : ∀ ω : Ω, bitVal ℝ (P (sample ω)) = 1 := fun ω => by simp [sample, ω.2, bitVal_true]
    simp_rw [h1, mul_one, sum_toReal]
  have hmD_lt : maxNonTrivialBias D < 1 := by
    refine maxNonTrivialBias_lt_one_of_forall D fun S hS => ?_
    rw [sum_map_mul]
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div, ← Finset.sum_div, ← Fintype.expect_eq_sum_div_card]
    have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
    -- If `|𝔼_{ω : Ω} chi ℝ S ω.1| = 1`, then `chi ℝ S` is constant `±1` on `P⁻¹(1)`, giving an
    -- affine factor of `P`!
    have hle1 : |𝔼 ω : Ω, chi ℝ S ω.1| ≤ 1 := by
      calc |𝔼 ω : Ω, chi ℝ S ω.1|
          ≤ 𝔼 ω : Ω, |chi ℝ S ω.1| := Finset.abs_expect_le _ _
        _ = 𝔼 _ω : Ω, (1 : ℝ) := Finset.expect_congr rfl fun ω _ => by
            rw [chi_eq_prod_signVal, Finset.abs_prod]
            exact Finset.prod_eq_one fun i _ => by cases ω.1 i <;> simp [signVal]
        _ = 1 := Fintype.expect_const (1 : ℝ)
    rcases lt_or_eq_of_le hle1 with hlt | heq
    · exact hlt
    · exfalso
      have hchi_pm_gen : ∀ (T : Finset (Fin k)) (y : Fin k → Bool),
          chi ℝ T y = 1 ∨ chi ℝ T y = -1 := fun T y => by
        rw [chi_eq_prod_signVal]
        induction T using Finset.induction_on with
        | empty => left; simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          rcases ih with h | h <;> rw [h] <;> cases y a <;> simp [signVal]
      have hchi_pm := hchi_pm_gen S
      -- Compute the parity sum `L_S x := ∑ i ∈ S, bitVal (ZMod 2) (x i)`.
      let L_S : (Fin k → Bool) → ZMod 2 := fun x => ∑ i ∈ S, bitVal (ZMod 2) (x i)
      have hLS_aff : IsAffine L_S := by
        change L_S ∈ lowDegree (ZMod 2) (Fin k) 1
        convert Submodule.sum_mem (lowDegree (ZMod 2) (Fin k) 1) (t := S)
          (fun i _ => isAffine_coord i) using 1
        funext x; simp only [L_S, Finset.sum_apply]
      have hLS_nc : linearPart L_S ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hS
        intro h0
        have hlin_s : ∀ (t : Finset (Fin k)),
            linearPart (fun x => ∑ i ∈ t, bitVal (ZMod 2) (x i)) i₀ =
              if i₀ ∈ t then 1 else 0 := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp [linearPart_const]
          | insert a s ha ih =>
            have hadd : (fun x : Fin k → Bool => ∑ i ∈ insert a s, bitVal (ZMod 2) (x i)) =
                (fun x : Fin k → Bool => bitVal (ZMod 2) (x a)) +
                (fun x : Fin k → Bool => ∑ i ∈ s, bitVal (ZMod 2) (x i)) := by
              funext x; simp [Finset.sum_insert ha]
            rw [hadd, linearPart_add, linearPart_coord, Pi.add_apply, ih, Pi.single_apply]
            by_cases hia : i₀ = a
            · subst hia; simp [ha]
            · simp [hia]
        have h1 := congrFun h0 i₀
        simp only [L_S, hlin_s S, hi₀, ↓reduceIte, Pi.zero_apply] at h1
        exact absurd h1 (by decide)
      have hchi_eq_L (x : Fin k → Bool) :
          (chi ℝ S x = 1 ↔ L_S x = 0) ∧ (chi ℝ S x = -1 ↔ L_S x = 1) := by
        have haux : ∀ (T : Finset (Fin k)),
            chi ℝ T x = if (∑ i ∈ T, bitVal (ZMod 2) (x i)) = 0 then (1 : ℝ) else -1 := by
          intro T
          rw [chi_eq_prod_signVal]
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, ih]
            simp only [Finset.sum_insert ha]
            cases x a <;>
              rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
                (∑ i ∈ s, bitVal (ZMod 2) (x i)) with hs | hs <;>
              (simp only [signVal, bitVal_false, bitVal_true, hs, zero_add, add_zero,
                show (1 : ZMod 2) + 1 = 0 by decide, one_ne_zero, ↓reduceIte]; norm_num)
        have h := haux S
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (L_S x) with hL | hL
        · simp only [h, L_S] at hL ⊢
          simp only [hL, ↓reduceIte]
          refine ⟨by simp, ⟨fun h' => by norm_num at h', fun h' => absurd h' (by decide)⟩⟩
        · simp only [h, L_S] at hL ⊢
          simp only [hL, one_ne_zero, ↓reduceIte]
          refine ⟨⟨fun h' => by norm_num at h', fun h' => absurd h' (by decide)⟩, by simp⟩
      rcases eq_or_eq_neg_of_abs_eq heq with hpos1 | hneg1
      · -- `𝔼 chi = 1` ⇒ `∀ ω : Ω, chi ℝ S ω.1 = 1` ⇒ `1 + L_S` is an affine factor!
        have hall1 : ∀ ω : Ω, chi ℝ S ω.1 = 1 := by
          intro ω
          by_contra hne
          have hm1 : chi ℝ S ω.1 = -1 := (hchi_pm ω.1).resolve_left hne
          have hlt : (∑ ω' : Ω, chi ℝ S ω'.1) < ∑ _ω' : Ω, (1 : ℝ) :=
            Finset.sum_lt_sum (fun ω' _ => by rcases hchi_pm ω'.1 with h | h <;> linarith)
              ⟨ω, Finset.mem_univ ω, by linarith⟩
          rw [Fintype.expect_eq_sum_div_card, div_eq_one_iff_eq hcard_pos.ne'] at hpos1
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt
          linarith
        apply hnoaff
        refine ⟨1 + L_S, ⟨isAffine_add (isAffine_const 1) hLS_aff, ?_⟩, fun x hx => ?_⟩
        · have h1 : (1 : (Fin k → Bool) → ZMod 2) = fun _ => 1 := rfl
          rw [h1, linearPart_add, linearPart_const, zero_add]
          exact hLS_nc
        · have hPx : P x = true := by cases h : P x <;> simp [h, bitVal_false] at hx ⊢
          have hL0 := (hchi_eq_L x).1.mp (hall1 ⟨x, hPx⟩)
          simp [hL0]
      · -- `𝔼 chi = -1` ⇒ `∀ ω : Ω, chi ℝ S ω.1 = -1` ⇒ `L_S` is an affine factor!
        have hallm1 : ∀ ω : Ω, chi ℝ S ω.1 = -1 := by
          intro ω
          by_contra hne
          have hp1 : chi ℝ S ω.1 = 1 := (hchi_pm ω.1).resolve_right hne
          have hgt : (∑ _ω' : Ω, (-1 : ℝ)) < ∑ ω' : Ω, chi ℝ S ω'.1 :=
            Finset.sum_lt_sum (fun ω' _ => by rcases hchi_pm ω'.1 with h | h <;> linarith)
              ⟨ω, Finset.mem_univ ω, by linarith⟩
          rw [Fintype.expect_eq_sum_div_card, div_eq_iff hcard_pos.ne'] at hneg1
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
          linarith
        apply hnoaff
        refine ⟨L_S, ⟨hLS_aff, hLS_nc⟩, fun x hx => ?_⟩
        have hPx : P x = true := by cases h : P x <;> simp [h, bitVal_false] at hx ⊢
        exact (hchi_eq_L x).2.mp (hallm1 ⟨x, hPx⟩)
  have hmain := gapMaxPred_liftPred_npHard P sample hmD_lt hε (by rw [hcomp]; exact hgap)
  rwa [hcomp] at hmain

/-! ### Part 3: Theorem 4.4 (Håstad's explicit distribution $D_d$ with $m_{D_d} \le 1/2$) -/

/-- Sample space for Håstad's explicit distribution $D_d$ (Section 4.2, eq. 4.2–4.3): a fair bit
`b : Bool` selecting which half is set to all-`true`, and a uniformly random non-all-`true`
`d`-bit string for the other half. -/
abbrev HastadDistSample (d : ℕ) : Type :=
  Bool × { y : Fin d → Bool // ∃ i : Fin d, y i = false }

/-- Evaluation map realizing Håstad's distribution $D_d$ from `HastadDistSample d`. -/
@[expose] def hastadSample (d : ℕ) (ω : HastadDistSample d) : Fin (2 * d) → Bool :=
  fun j =>
    if h : j.1 < d then
      if ω.1 then true else ω.2.1 ⟨j.1, h⟩
    else
      if ω.1 then ω.2.1 ⟨j.1 - d, by omega⟩ else true

theorem hastadBasePred_hastadSample {d : ℕ} (ω : HastadDistSample d) :
    hastadBasePred d (hastadSample d ω) = true := by
  obtain ⟨b, ⟨y, i₀, hi₀⟩⟩ := ω
  have hprod_y : (∏ i : Fin d, y i) = false := by
    have h1 : (∏ i : Fin d, y i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    exact h1
  rw [hastadBasePred_eq]; unfold hastadSample
  cases b
  · have hleft : (∏ i : Fin d, (if h : i.1 < d then y ⟨i.1, h⟩ else true)) = false := by
      simpa using hprod_y
    have hright : (∏ i : Fin d, (if h : d + i.1 < d then y ⟨d + i.1, h⟩ else true)) = true :=
      Finset.prod_eq_one fun i _ => by simp only [show ¬(d + i.1 < d) by omega, ↓reduceDIte]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hleft, hright]; rfl
  · have hleft : (∏ i : Fin d, (if h : i.1 < d then true else y ⟨i.1 - d, by omega⟩)) = true :=
      Finset.prod_eq_one fun i _ => by simp only [i.2, ↓reduceDIte]; rfl
    have hright : (∏ i : Fin d,
        (if h : d + i.1 < d then true else y ⟨d + i.1 - d, by omega⟩)) = false := by
      have heq : (fun i : Fin d => if h : d + i.1 < d then true else y ⟨d + i.1 - d, by omega⟩) =
        y := by
        funext i
        simp only [show ¬(d + i.1 < d) by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      rw [heq]; exact hprod_y
    simp only [↓reduceIte, hleft, hright]; rfl

/-- Håstad's explicit bias bound (Section 4.2, eqs. 4.17–4.18): for $d \ge 2$, the distribution
$D_d$ on $P_d^{-1}(1)$ has $m_{D_d} \le 1/2$. -/
theorem maxNonTrivialBias_hastadDist_le {d : ℕ} (hd : 2 ≤ d) :
    have : Nonempty (HastadDistSample d) :=
      ⟨(false, ⟨fun _ => false, ⟨⟨0, by omega⟩, rfl⟩⟩)⟩
    maxNonTrivialBias ((uniformOfFintype (HastadDistSample d)).map (hastadSample d)) ≤
      1 / 2 := by
  have : Nonempty (HastadDistSample d) :=
    ⟨(false, ⟨fun _ => false, ⟨⟨0, by omega⟩, rfl⟩⟩)⟩
  let Y := { y : Fin d → Bool // ∃ i : Fin d, y i = false }
  have : Nonempty Y := ⟨⟨fun _ => false, ⟨⟨0, by omega⟩, rfl⟩⟩⟩
  have hcardY : Fintype.card Y = 2 ^ d - 1 := by
    have hsub : (Finset.univ.filter fun y : Fin d → Bool => ∃ i : Fin d, y i = false) =
        Finset.univ.erase (fun _ : Fin d => true) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
      constructor
      · rintro ⟨i, hi⟩ heq; rw [heq] at hi; simp at hi
      · intro hne
        by_contra hall; push Not at hall
        exact hne (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
    rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2d_ge : 4 ≤ 2 ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hcardY_pos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast h2d_ge
    linarith
  have hcardY_R : (Fintype.card Y : ℝ) = (2 : ℝ) ^ d - 1 := by
    rw [hcardY, Nat.cast_sub (by omega : 1 ≤ 2 ^ d), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  -- Helper: expectation of `chi ℝ T` on `Y` is `1` if `T = ∅`, and `-(-1)^#T / (2^d - 1)` if `T ≠
  -- ∅`.
  have hexp_Y (T : Finset (Fin d)) :
      (𝔼 y : Y, chi ℝ T y.1) =
        if T = ∅ then 1 else -((-1 : ℝ) ^ #T) / ((2 : ℝ) ^ d - 1) := by
    by_cases hT : T = ∅
    · subst hT; simp [chi_empty]
    · simp only [hT, ↓reduceIte]
      rw [Fintype.expect_eq_sum_div_card, hcardY_R]
      congr 1
      have hfull : ∑ y : Fin d → Bool, chi ℝ T y = 0 := by
        obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hT
        let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
          { toFun := fun y => Function.update y i₀ (!y i₀)
            invFun := fun y => Function.update y i₀ (!y i₀)
            left_inv := fun y => by
              funext j; by_cases hj : j = i₀ <;> simp [hj]
            right_inv := fun y => by
              funext j; by_cases hj : j = i₀ <;> simp [hj] }
        have hneg (y : Fin d → Bool) : chi ℝ T (flip y) = -chi ℝ T y := by
          simp only [chi_eq_prod_signVal]
          rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀]
          have h1 : signVal (flip y i₀) = -signVal (y i₀) := by
            simp [flip, signVal_not]
          have h2 : ∏ i ∈ T.erase i₀, signVal (flip y i) = ∏ i ∈ T.erase i₀, signVal (y i) :=
            Finset.prod_congr rfl fun i hi => by
              simp [flip, Finset.ne_of_mem_erase hi]
          rw [h1, h2, neg_mul]
        have hsum_eq : ∑ y : Fin d → Bool, chi ℝ T y = ∑ y : Fin d → Bool, chi ℝ T (flip y) :=
          (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
        simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
        linarith
      have hsum_Y : (∑ y : Y, chi ℝ T y.1) + chi ℝ T (fun _ => true) =
          ∑ y : Fin d → Bool, chi ℝ T y := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin d => true)), add_comm]
        congr 1
        refine Finset.sum_nbij Subtype.val
          (fun y _ => Finset.mem_erase.mpr ⟨fun h => by
            obtain ⟨i, hi⟩ := y.2
            have h1 := congrFun h i
            rw [h1] at hi
            exact absurd hi (by decide), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ?_) (fun _ _ => rfl)
        have hne : y ≠ fun _ => true := Finset.ne_of_mem_erase hy
        obtain ⟨i, hi⟩ : ∃ i, y i = false := by
          by_contra hall; push Not at hall
          exact hne (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
        exact ⟨⟨y, i, hi⟩, Finset.mem_univ _, rfl⟩
      rw [hfull, chi_const_true] at hsum_Y
      linarith
  refine maxNonTrivialBias_le_of_forall _ (by norm_num) fun S hS => ?_
  rw [sum_map_mul]
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    inv_mul_eq_div, ← Finset.sum_div, ← Fintype.expect_eq_sum_div_card]
  let S₁ : Finset (Fin d) := Finset.univ.filter fun i => (⟨i.1, by omega⟩ : Fin (2 * d)) ∈ S
  let S₂ : Finset (Fin d) := Finset.univ.filter fun i => (⟨d + i.1, by omega⟩ : Fin (2 * d)) ∈ S
  have hchi_split (b : Bool) (y : Y) :
      chi ℝ S (hastadSample d (b, y)) =
        (if b then (-1 : ℝ) ^ #S₁ * chi ℝ S₂ y.1 else chi ℝ S₁ y.1 * (-1 : ℝ) ^ #S₂) := by
    have hS_part : (∏ j ∈ S, signVal (hastadSample d (b, y) j)) =
        (∏ i ∈ S₁, signVal (hastadSample d (b, y) ⟨i.1, by omega⟩)) *
        (∏ i ∈ S₂, signVal (hastadSample d (b, y) ⟨d + i.1, by omega⟩)) := by
      have h1 : S = (S₁.image fun i : Fin d => (⟨i.1, by omega⟩ : Fin (2 * d))) ∪
          (S₂.image fun i : Fin d => (⟨d + i.1, by omega⟩ : Fin (2 * d))) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro hj
          by_cases h : j.1 < d
          · left; exact ⟨⟨j.1, h⟩, hj, Fin.ext rfl⟩
          · right
            refine ⟨⟨j.1 - d, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            convert hj using 1; apply Fin.ext; dsimp only; omega
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> exact hi
      have hdisj : Disjoint (S₁.image fun i : Fin d => (⟨i.1, by omega⟩ : Fin (2 * d)))
          (S₂.image fun i : Fin d => (⟨d + i.1, by omega⟩ : Fin (2 * d))) := by
        rw [Finset.disjoint_left]
        intro j h1' h2'
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp h2'
        have := congrArg Fin.val heq; dsimp only at this; omega
      have hpi1 : (∏ x ∈ S₁.image (fun i : Fin d => (⟨i.1, by omega⟩ : Fin (2 * d))),
          signVal (hastadSample d (b, y) x)) =
          ∏ i ∈ S₁, signVal (hastadSample d (b, y) ⟨i.1, by omega⟩) :=
        Finset.prod_image fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; exact this)
      have hpi2 : (∏ x ∈ S₂.image (fun i : Fin d => (⟨d + i.1, by omega⟩ : Fin (2 * d))),
          signVal (hastadSample d (b, y) x)) =
          ∏ i ∈ S₂, signVal (hastadSample d (b, y) ⟨d + i.1, by omega⟩) :=
        Finset.prod_image fun a _ b _ h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [h1, Finset.prod_union hdisj, hpi1, hpi2]
    rw [chi_eq_prod_signVal, hS_part]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, chi_eq_prod_signVal]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => by simp [hastadSample, i.2]
      · calc ∏ i ∈ S₂, signVal (hastadSample d (false, y) ⟨d + i.1, by omega⟩)
            = ∏ _i ∈ S₂, (-1 : ℝ) := Finset.prod_congr rfl fun i _ => by
                simp [hastadSample, show ¬(d + i.1 < d) by omega, signVal]
          _ = (-1 : ℝ) ^ #S₂ := by simp
    · simp only [↓reduceIte, chi_eq_prod_signVal]
      congr 1
      · calc ∏ i ∈ S₁, signVal (hastadSample d (true, y) ⟨i.1, by omega⟩)
            = ∏ _i ∈ S₁, (-1 : ℝ) := Finset.prod_congr rfl fun i _ => by
                simp [hastadSample, i.2, signVal]
          _ = (-1 : ℝ) ^ #S₁ := by simp
      · refine Finset.prod_congr rfl fun i _ => by
          simp only [hastadSample, show ¬(d + i.1 < d) by omega, ↓reduceDIte, ↓reduceIte]
          exact congrArg (fun j => signVal (y.1 j)) (Fin.ext (by dsimp only; omega))
  have hexp_prod : (𝔼 ω : HastadDistSample d, chi ℝ S (hastadSample d ω)) =
      (((-1 : ℝ) ^ #S₁ * 𝔼 y : Y, chi ℝ S₂ y.1) +
        ((𝔼 y : Y, chi ℝ S₁ y.1) * (-1 : ℝ) ^ #S₂)) / 2 := by
    rw [Fintype.expect_prod_type]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_bool, Nat.cast_ofNat,
      Fintype.sum_bool, hchi_split, ↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum,
      ← Finset.sum_mul, mul_div_assoc, div_mul_eq_mul_div]
    ring
  rw [hexp_prod, hexp_Y S₁, hexp_Y S₂]
  have hne_both : ¬(S₁ = ∅ ∧ S₂ = ∅) := by
    rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hS
    by_cases hlt : j.1 < d
    · have : (⟨j.1, hlt⟩ : Fin d) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [h1] at this; simp at this
    · have : (⟨j.1 - d, by omega⟩ : Fin d) ∈ S₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          convert hj using 1; apply Fin.ext; dsimp only; omega⟩
      rw [h2] at this; simp at this
  have hinv_le : 1 / ((2 : ℝ) ^ d - 1) ≤ 1 / 3 := by
    have : (3 : ℝ) ≤ (2 : ℝ) ^ d - 1 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast h2d_ge
      linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hinv_pos : 0 < 1 / ((2 : ℝ) ^ d - 1) := one_div_pos.2 hcardY_pos
  by_cases h1 : S₁ = ∅ <;> by_cases h2 : S₂ = ∅
  · exact (hne_both ⟨h1, h2⟩).elim
  · simp only [h1, h2, ↓reduceIte, Finset.card_empty, pow_zero, one_mul]
    have hval : (-((-1 : ℝ) ^ #S₂) / ((2 : ℝ) ^ d - 1) + (-1 : ℝ) ^ #S₂) / 2 =
        (-1 : ℝ) ^ #S₂ * ((1 - 1 / ((2 : ℝ) ^ d - 1)) / 2) := by ring
    rw [hval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by linarith)]
    linarith
  · simp only [h1, h2, ↓reduceIte, Finset.card_empty, pow_zero, mul_one]
    have hval : ((-1 : ℝ) ^ #S₁ + -((-1 : ℝ) ^ #S₁) / ((2 : ℝ) ^ d - 1)) / 2 =
        (-1 : ℝ) ^ #S₁ * ((1 - 1 / ((2 : ℝ) ^ d - 1)) / 2) := by ring
    rw [hval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by linarith)]
    linarith
  · simp only [h1, h2, ↓reduceIte]
    have hval : (((-1 : ℝ) ^ #S₁ * (-((-1 : ℝ) ^ #S₂) / ((2 : ℝ) ^ d - 1)) +
        -((-1 : ℝ) ^ #S₁) / ((2 : ℝ) ^ d - 1) * (-1 : ℝ) ^ #S₂)) / 2 =
        -((-1 : ℝ) ^ #S₁ * (-1 : ℝ) ^ #S₂) * (1 / ((2 : ℝ) ^ d - 1)) := by ring
    rw [hval, abs_mul, abs_neg, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      one_pow, one_mul, abs_of_pos hinv_pos]
    linarith

/-- **Theorem 4.4 (Håstad 2013)**: For every $d \ge 2$, the lifted degree-$d$ predicate
$Q_d = P_d^L$ (eq. 4.2) is approximation resistant on satisfiable instances. -/
theorem theorem_4_4 {d : ℕ} (hd : 2 ≤ d) : IsApproxResistantSat (hastadPred d) := by
  have : Nonempty (HastadDistSample d) :=
    ⟨(false, ⟨fun _ => false, ⟨⟨0, by omega⟩, rfl⟩⟩)⟩
  intro ε hε hgap
  rw [hastadPred_eq, randomSatProb_liftPred] at hgap ⊢
  let D := (uniformOfFintype (HastadDistSample d)).map (hastadSample d)
  have hcomp : ∑ w : Fin (2 * d) → Bool, (D w).toReal * bitVal ℝ (hastadBasePred d w) = 1 := by
    rw [sum_map_mul]
    simp_rw [hastadBasePred_hastadSample, bitVal_true, mul_one, sum_toReal]
  have hmD : maxNonTrivialBias D < 1 :=
    (maxNonTrivialBias_hastadDist_le hd).trans_lt (by norm_num)
  have hmain := gapMaxPred_liftPred_npHard (hastadBasePred d) (hastadSample d) hmD hε
    (by rw [hcomp]; exact hgap)
  rwa [hcomp] at hmain

/-! ### Part 4: Theorem 4.3 (Inapproximability of satisfiable `MAX-d-EQ`) -/

/-- Expand a single literal `(v, pol)` as a degree-`≤ 1` `PolyEq`. -/
@[expose] def litToPoly (l : Literal ℕ) : PolyEq :=
  if l.2 then [[l.1]] else [[], [l.1]]

/-- Expand the XOR of three literals as a degree-`≤ 1` `PolyEq`. -/
@[expose] def tripleLitToPoly (l₁ l₂ l₃ : Literal ℕ) : PolyEq :=
  litToPoly l₁ ++ litToPoly l₂ ++ litToPoly l₃

/-- Expand a `6d`-literal clause of `hastadPred d` into a single degree-`≤ d` `PolyEq`. -/
@[expose] def clauseToHastadPoly (d : ℕ) (cl : Clause ℕ) : PolyEq :=
  let triple (idx : ℕ) : PolyEq :=
    tripleLitToPoly (cl.getD (3 * idx) (0, true)) (cl.getD (3 * idx + 1) (0, true))
      (cl.getD (3 * idx + 2) (0, true))
  let prod1 := (List.range d).foldr (fun i acc => polyMul (triple i) acc) [[]]
  let prod2 := (List.range d).foldr (fun i acc => polyMul (triple (d + i)) acc) [[]]
  prod1 ++ prod2

/-- Polynomial-time compiler from `LitCSP` (for `hastadPred d`) to `PolySystem` (`MAX-d-EQ`). -/
@[expose] def litCSPToHastadPoly (d : ℕ) (F : LitCSP) : PolySystem :=
  F.map (clauseToHastadPoly d)

private theorem PolyEq.eval_litToPoly (σ : ℕ → Bool) (l : Literal ℕ) :
    PolyEq.eval σ (litToPoly l) = Literal.eval σ l := by
  rcases l with ⟨v, pol⟩
  cases pol <;> simp [litToPoly, Literal.eval_mk]

private theorem PolyEq.eval_tripleLitToPoly (σ : ℕ → Bool) (l₁ l₂ l₃ : Literal ℕ) :
    PolyEq.eval σ (tripleLitToPoly l₁ l₂ l₃) =
      (Literal.eval σ l₁ ^^ Literal.eval σ l₂ ^^ Literal.eval σ l₃) := by
  simp only [tripleLitToPoly, PolyEq.eval_append, PolyEq.eval_litToPoly]

private theorem tripleLitToPoly_hasDegreeLe (l₁ l₂ l₃ : Literal ℕ) :
    (tripleLitToPoly l₁ l₂ l₃).HasDegreeLe 1 := by
  have h1 (l : Literal ℕ) : (litToPoly l).HasDegreeLe 1 := by
    intro m hm; unfold litToPoly at hm
    split_ifs at hm
    · simp only [List.mem_singleton] at hm; subst hm; simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp
  intro m hm
  simp only [tripleLitToPoly, List.mem_append] at hm
  rcases hm with (h | h) | h
  · exact h1 l₁ m h
  · exact h1 l₂ m h
  · exact h1 l₃ m h

private theorem foldr_polyMul_hasDegreeLe (f : ℕ → PolyEq) (hf : ∀ i, (f i).HasDegreeLe 1)
    (l : List ℕ) :
    (l.foldr (fun i acc => polyMul (f i) acc) [[]]).HasDegreeLe l.length := by
  induction l with
  | nil => intro m hm; simp at hm; simp [hm]
  | cons a as ih =>
    simp only [List.foldr_cons, List.length_cons]
    have h := polyMul_hasDegreeLe (hf a) ih
    intro m hm; have := h m hm; omega

private theorem PolyEq.eval_foldr_polyMul (σ : ℕ → Bool) (f : ℕ → PolyEq) (l : List ℕ) :
    PolyEq.eval σ (l.foldr (fun i acc => polyMul (f i) acc) [[]]) =
      l.foldr (fun i acc => PolyEq.eval σ (f i) && acc) true := by
  induction l with
  | nil => simp
  | cons a as ih => simp [PolyEq.eval_polyMul, ih]

private theorem PolyEq.eval_clauseToHastadPoly (d : ℕ) (cl : Clause ℕ) (σ : ℕ → Bool) :
    PolyEq.eval σ (clauseToHastadPoly d cl) = predClauseEval (hastadPred d) σ cl := by
  have hprod_range (g : ℕ → Bool) :
      (List.range d).foldr (fun i acc => g i && acc) true =
        ∏ i : Fin d, g i.1 := by
    have hgen : ∀ (n : ℕ) (h : ℕ → Bool),
        (List.range n).foldr (fun i acc => h i && acc) true = ∏ i : Fin n, h i.1 := by
      intro n
      induction n with
      | zero => intro _; simp [Bool.one_eq_true]
      | succ m ih =>
        intro h
        rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Fin.prod_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, ih (fun i => h (i + 1)), Bool.mul_eq_and]
    exact hgen d g
  simp only [clauseToHastadPoly, PolyEq.eval_append, PolyEq.eval_foldr_polyMul,
    PolyEq.eval_tripleLitToPoly, hprod_range, predClauseEval_eq, hastadPred_eq, liftPred_eq,
    hastadBasePred_eq]

private theorem litCSPToHastadPoly_hasDegreeLe (d : ℕ) (F : LitCSP) :
    (litCSPToHastadPoly d F).HasDegreeLe d := by
  intro p hp
  obtain ⟨cl, _, rfl⟩ := List.mem_map.mp hp
  intro m hm
  simp only [clauseToHastadPoly, List.mem_append] at hm
  rcases hm with h1 | h2
  · have h := foldr_polyMul_hasDegreeLe _ (fun _ => tripleLitToPoly_hasDegreeLe _ _ _)
      (List.range d) m h1
    simpa using h
  · have h := foldr_polyMul_hasDegreeLe _ (fun _ => tripleLitToPoly_hasDegreeLe _ _ _)
      (List.range d) m h2
    simpa using h

private theorem computableInPolyTime_litToPoly :
    ComputableInPolyTime litToPoly (encPair encNat encBool) encPolyEq := by
  unfold litToPoly
  have hv := fst encNat encBool
  have hp := snd encNat encBool
  have hsingle := cons' (cons' hv (const [])) (const [])
  exact ite hp hsingle (cons' (const []) hsingle)

private theorem computableInPolyTime_litCSPToHastadPoly (d : ℕ) :
    ComputableInPolyTime (litCSPToHastadPoly d) encCNF encPolySystem := by
  have htriple (idx : ℕ) :
      ComputableInPolyTime (fun cl : Clause ℕ =>
        tripleLitToPoly (cl.getD (3 * idx) (0, true)) (cl.getD (3 * idx + 1) (0, true))
          (cl.getD (3 * idx + 2) (0, true))) (encClause encNat) encPolyEq := by
    have hget (k : ℕ) : ComputableInPolyTime (fun cl : Clause ℕ => cl.getD k (0, true))
        (encClause encNat) (encPair encNat encBool) :=
      listGetDWithInput (id' (encIn := encClause encNat)) (const k) (0, true)
    unfold tripleLitToPoly
    exact listAppend' (listAppend' (computableInPolyTime_litToPoly.comp (hget (3 * idx)))
      (computableInPolyTime_litToPoly.comp (hget (3 * idx + 1))))
      (computableInPolyTime_litToPoly.comp (hget (3 * idx + 2)))
  have hfold (l : List ℕ) :
      ComputableInPolyTime (fun cl : Clause ℕ =>
        l.foldr (fun i acc => polyMul
          (tripleLitToPoly (cl.getD (3 * i) (0, true)) (cl.getD (3 * i + 1) (0, true))
            (cl.getD (3 * i + 2) (0, true))) acc) [[]]) (encClause encNat) encPolyEq := by
    induction l with
    | nil => exact const [[]]
    | cons a as ih =>
      simp only [List.foldr_cons]
      exact computableInPolyTime_polyMul.comp ((htriple a).prod ih)
  have hclause : ComputableInPolyTime (clauseToHastadPoly d) (encClause encNat) encPolyEq := by
    unfold clauseToHastadPoly
    have h1 := hfold (List.range d)
    have h2 : ComputableInPolyTime (fun cl : Clause ℕ =>
        (List.range d).foldr (fun i acc => polyMul
          (tripleLitToPoly (cl.getD (3 * (d + i)) (0, true))
            (cl.getD (3 * (d + i) + 1) (0, true))
            (cl.getD (3 * (d + i) + 2) (0, true))) acc) [[]]) (encClause encNat) encPolyEq := by
      have h := hfold ((List.range d).map (d + ·))
      simpa only [List.foldr_map] using h
    exact listAppend' h1 h2
  exact mapWithInput (f := fun _ cl => clauseToHastadPoly d cl) (id' (encIn := encCNF))
    ((hclause.comp (snd encCNF (encClause encNat))).of_enc_eq fun _ => rfl)

/-- **Theorem 4.3 (gap NP-hardness form)**: For every $d \ge 2$ and $\varepsilon > 0$ with
$2^{1-d} - 2^{1-2d} + \varepsilon < 1$, distinguishing satisfiable degree-$\le d$ systems
(`optVal = 1`) from systems with `optVal ≤ satThreshold d + ε` is NP-hard. -/
theorem gapMaxDEq_sat_npHard {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hgap : satThreshold d + ε < 1) :
    PromiseProblem.NPHard encPolySystem (GapMaxDEq d 1 (satThreshold d + ε)) := by
  have hpred := theorem_4_4 hd ε hε (by rwa [randomSatProb_hastadPred])
  rw [randomSatProb_hastadPred] at hpred
  have hopt_eq (F : LitCSP) : (litCSPToHastadPoly d F).optVal = F.optVal (hastadPred d) := by
    by_cases hF0 : F = []
    · subst hF0; simp [litCSPToHastadPoly]
    · have hlenF : 0 < F.length := List.length_pos_of_ne_nil hF0
      have hlenP : 0 < (litCSPToHastadPoly d F).length := by
        simpa [litCSPToHastadPoly] using hlenF
      have hcnt (σ : ℕ → Bool) :
          (litCSPToHastadPoly d F).countSat σ = F.countSat (hastadPred d) σ := by
        simp only [PolySystem.countSat_eq_countP, LitCSP.countSat_eq_countP, litCSPToHastadPoly,
          List.countP_map]
        exact List.countP_congr fun cl _ => by
          simp [Function.comp_apply, PolyEq.eval_clauseToHastadPoly]
      refine le_antisymm ?_ ?_
      · rw [PolySystem.optVal_le_iff hlenP]
        intro σ
        rw [hcnt σ, show (litCSPToHastadPoly d F).length = F.length from List.length_map _]
        exact F.countSat_div_le_optVal (hastadPred d) hlenF σ
      · rw [LitCSP.optVal_le_iff (hastadPred d) hlenF]
        intro σ
        rw [← hcnt σ, ← show (litCSPToHastadPoly d F).length = F.length from List.length_map _]
        exact (litCSPToHastadPoly d F).countSat_div_le_optVal hlenP σ
  refine hpred.trans ⟨litCSPToHastadPoly d, computableInPolyTime_litCSPToHastadPoly d,
    fun F hF => ?_, fun F hF => ?_⟩
  · rw [mem_yes_GapMaxPred] at hF
    rw [mem_yes_GapMaxDEq, hopt_eq F]
    exact ⟨litCSPToHastadPoly_hasDegreeLe d F, hF.2⟩
  · rw [mem_no_GapMaxPred hgap] at hF
    rw [mem_no_GapMaxDEq hgap, hopt_eq F]
    exact ⟨litCSPToHastadPoly_hasDegreeLe d F, hF.2⟩

/-- **Theorem 4.3 (Håstad 2013)**: For every $d \ge 2$ and $\varepsilon > 0$, any polynomial-time
algorithm that, on every satisfiable system of $m$ degree-$\le d$ equations over $\mathrm{GF}[2]$,
produces an assignment satisfying at least $(2^{1-d} - 2^{1-2d} + \varepsilon) \cdot m$ equations
implies $P = NP$. -/
theorem theorem_4_3 {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {A : PolySystem → List ℕ}
    (hA : ComputableInPolyTime A encPolySystem (encList encNat))
    (happrox : ∀ F : PolySystem, F.HasDegreeLe d → F.Satisfiable →
      (satThreshold d + ε) * F.length ≤
        (F.countSat (fun v => decide (v ∈ A F)) : ℝ))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  let ε' : ℝ := min (ε / 2) ((1 - satThreshold d) / 2)
  have hlt1 : satThreshold d < 1 := satThreshold_lt_one d
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by linarith)
  have hgap : satThreshold d + ε' < 1 := by
    have : ε' ≤ (1 - satThreshold d) / 2 := min_le_right _ _
    linarith
  have hsep : satThreshold d + ε' < satThreshold d + ε := by
    have : ε' ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hsep
  set a := q.num.toNat
  set b := q.den
  have hb : (0 : ℝ) < b := by exact_mod_cast q.den_pos
  have hst_nn : 0 ≤ satThreshold d := by
    rw [satThreshold_eq_mul, one_div]
    have h1 : (2 : ℝ)⁻¹ ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_nonneg (by positivity) (by linarith)
  have hq0 : (0 : ℝ) < q := (add_pos_of_nonneg_of_pos hst_nn hε'_pos).trans hq1
  have hab : (q : ℝ) = a / b := by
    have hnum : (a : ℤ) = q.num :=
      Int.toNat_of_nonneg (Rat.num_nonneg.2 (by exact_mod_cast hq0.le))
    rw [Rat.cast_def, ← hnum, Int.cast_natCast]
  have hcnt : ComputableInPolyTime
      (fun F : PolySystem => F.countSat (fun v => decide (v ∈ A F))) encPolySystem encNat :=
    unary_to_binary.comp (countPWithInput
      (test := fun F p => PolyEq.eval (fun v => decide (v ∈ A F)) p)
      (id' (encIn := encPolySystem))
      ((computableInPolyTime_polyEq_eval_mem.comp
        ((hA.comp (fst encPolySystem encPolyEq)).prod
          (snd encPolySystem encPolyEq))).of_enc_eq fun _ => rfl))
  have hlen : ComputableInPolyTime (List.length (α := PolyEq)) encPolySystem encNat :=
    unary_to_binary.comp (length_list encPolyEq)
  have hdec : GapMaxDEq d 1 (satThreshold d + ε') ∈ PromiseP encPolySystem := by
    refine mem_PromiseP_iff.2 ⟨fun F => decide (a * F.length ≤
      b * F.countSat fun v => decide (v ∈ A F)),
      binary_le' (binary_mul' (const a) hlen) (binary_mul' (const b) hcnt),
      fun F hF => ?_, fun F hF => ?_⟩
    · rw [mem_yes_GapMaxDEq] at hF
      have hsat : F.Satisfiable :=
        (PolySystem.optVal_eq_one_iff F).1 (le_antisymm F.optVal_le_one hF.2)
      refine decide_eq_true ?_
      rw [← @Nat.cast_le ℝ]; push_cast
      have h1 := happrox F hF.1 hsat
      have h2 : (q : ℝ) * F.length ≤ (F.countSat fun v => decide (v ∈ A F)) :=
        (mul_le_mul_of_nonneg_right hq2.le (Nat.cast_nonneg _)).trans h1
      rw [hab, div_mul_eq_mul_div, div_le_iff₀ hb] at h2
      linarith
    · rw [mem_no_GapMaxDEq hgap] at hF
      refine decide_eq_false fun hle => ?_
      have hF_ne : 0 < F.length := List.length_pos_of_ne_nil fun h0 => by
        rw [h0, PolySystem.optVal_nil] at hF; linarith
      have hF_pos : (0 : ℝ) < F.length := Nat.cast_pos.2 hF_ne
      have h1 : (a : ℝ) * F.length ≤ (b : ℝ) * (F.countSat fun v => decide (v ∈ A F)) := by
        exact_mod_cast hle
      have h2 : (q : ℝ) ≤ (F.countSat (fun v => decide (v ∈ A F)) : ℝ) / F.length := by
        rw [hab, div_le_div_iff₀ hb hF_pos]; linarith
      have h3 := (PolySystem.optVal_le_iff hF_ne).1 hF.2 (fun v => decide (v ∈ A F))
      linarith
  exact (gapMaxDEq_sat_npHard hd hε'_pos hgap).P_eq_NP_of_mem_PromiseP hdec enc

/-! ### Part 5: Theorem 5.3, concrete example $x_1(x_2 x_3 + x_4 x_5) = 1$, and line 439 witness -/

/-- Factoring lemma: if `f ∈ lowDegree (ZMod 2) ι d` has `r ≤ d` linearly independent affine
factors `A : Fin r → (ι → Bool) → ZMod 2` (`∀ j x, f x = 1 → A j x = 1`), then there exists
`Q ∈ lowDegree (ZMod 2) ι (d - r)` such that `f = (∏ j : Fin r, A j) * Q`. -/
theorem exists_cofactor_of_linIndep_affineFactors.{u} {ι : Type u} [Finite ι] [DecidableEq ι]
    {d r : ℕ} (hr : r ≤ d) {f : (ι → Bool) → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) ι d)
    (A : Fin r → (ι → Bool) → ZMod 2) (hA_aff : ∀ j, IsAffine (A j))
    (hA_li : LinearIndependent (ZMod 2) (fun j => linearPart (A j)))
    (himp : ∀ j x, f x = 1 → A j x = 1) :
    ∃ Q : (ι → Bool) → ZMod 2,
      Q ∈ lowDegree (ZMod 2) ι (d - r) ∧ f = (∏ j : Fin r, A j) * Q := by
  let : Fintype ι := Fintype.ofFinite ι
  -- Helper by induction on `m` for coordinate factors `x (σ j)`.
  have hcoords : ∀ (m : ℕ) (κ : Type u) [Fintype κ] [DecidableEq κ] (d' : ℕ)
      (g : (κ → Bool) → ZMod 2) (σ : Fin m ↪ κ),
      g ∈ lowDegree (ZMod 2) κ (d' + m) →
      (∀ j x, x (σ j) = false → g x = 0) →
      ∃ Q' : (κ → Bool) → ZMod 2,
        Q' ∈ lowDegree (ZMod 2) κ d' ∧
        g = (∏ j : Fin m, fun x => bitVal (ZMod 2) (x (σ j))) * Q' := by
    intro m
    induction m with
    | zero =>
      intro κ _ _ d' g _ hg _
      exact ⟨g, by simpa using hg, by simp⟩
    | succ k ih =>
      intro κ _ _ d' g σ hg hzero
      let i₀ : κ := σ 0
      have hg0 : coordSlice g i₀ false = 0 := by
        funext y; exact hzero 0 (insertCoord i₀ false y) (by simp [i₀])
      let g₁ : ({u : κ // u ≠ i₀} → Bool) → ZMod 2 := coordSlice g i₀ true
      have hg₁_deg : g₁ ∈ lowDegree (ZMod 2) {u : κ // u ≠ i₀} (d' + k) := by
        have heq : g₁ = coordDeriv g i₀ := by funext y; simp [g₁, coordDeriv_apply, hg0]
        rw [heq]
        have hg' : g ∈ lowDegree (ZMod 2) κ ((d' + k) + 1) := by
          rwa [show (d' + k) + 1 = d' + (k + 1) by omega]
        exact coordDeriv_mem_lowDegree hg' i₀
      let σ' : Fin k ↪ {u : κ // u ≠ i₀} :=
        ⟨fun j => ⟨σ j.succ, fun h => Fin.succ_ne_zero j (σ.injective h)⟩,
         fun a b h => Fin.succ_injective k (σ.injective (congrArg Subtype.val h))⟩
      have hg₁_zero : ∀ (j : Fin k) (y : {u : κ // u ≠ i₀} → Bool), y (σ' j) = false →
        g₁ y = 0 := by
        intro j y hy
        apply hzero j.succ (insertCoord i₀ true y)
        have hne : σ j.succ ≠ i₀ := (σ' j).2
        have hval : insertCoord i₀ true y (σ j.succ) = y (σ' j) := insertCoord_of_ne hne true y
        rw [hval, hy]
      obtain ⟨Q_sub, hQ_deg, hQ_eq⟩ := ih {u : κ // u ≠ i₀} d' g₁ σ' hg₁_deg hg₁_zero
      let Q' : (κ → Bool) → ZMod 2 := fun x => Q_sub (fun u => x u.1)
      have hQ'_deg : Q' ∈ lowDegree (ZMod 2) κ d' :=
        comp_mem_lowDegree_of_isAffineMap hQ_deg (fun u => isAffine_coord u.1)
      refine ⟨Q', hQ'_deg, ?_⟩
      funext x
      have hx : x = insertCoord i₀ (x i₀) (fun u => x u.1) := (insertCoord_eta i₀ x).symm
      conv_lhs => rw [hx]
      simp only [Pi.mul_apply, Finset.prod_apply, Fin.prod_univ_succ]
      cases hx0 : x i₀
      · simp only [bitVal_false, zero_mul]; exact congrFun hg0 (fun u => x u.1)
      · have h1 := congrFun hQ_eq (fun u => x u.1)
        simp only [g₁, coordSlice_apply, Pi.mul_apply, Finset.prod_apply] at h1
        have hprod : (∏ c : Fin k, bitVal (ZMod 2) (x (σ' c).1)) =
            ∏ c : Fin k, bitVal (ZMod 2) (x (σ c.succ)) := rfl
        rw [hprod] at h1
        simp only [bitVal_true, one_mul, h1, Q']
  obtain ⟨e, σ, he, hcoord⟩ := exists_affineEquiv_coords A hA_aff hA_li
  have hf' : f ∘ e ∈ lowDegree (ZMod 2) ι ((d - r) + r) := by
    rw [Nat.sub_add_cancel hr]
    exact comp_mem_lowDegree_of_isAffineMap hf he.1
  have hzero' : ∀ j x, x (σ j) = false → (f ∘ e) x = 0 := by
    intro j x hxj
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f (e x)) with h0 | h1
    · exact h0
    · have hA1 := himp j (e x) h1
      rw [hcoord j x, hxj, bitVal_false] at hA1
      exact absurd hA1 (by decide)
  obtain ⟨Q', hQ'_deg, hQ'_eq⟩ := hcoords r ι (d - r) (f ∘ e) σ hf' hzero'
  refine ⟨Q' ∘ e.symm, comp_mem_lowDegree_of_isAffineMap hQ'_deg he.2, ?_⟩
  funext x
  have h1 := congrFun hQ'_eq (e.symm x)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.mul_apply, Finset.prod_apply] at h1 ⊢
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have := hcoord j (e.symm x)
  simpa using this.symm

/-- Extract a finite list of monomials of length `≤ d` realizing any degree-`≤ d` function
`f : (Fin k → Bool) → ZMod 2`. -/
private theorem exists_anfMons_of_lowDegree_zmod2 {k d : ℕ} {f : (Fin k → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) (Fin k) d) :
    ∃ mons : List (List (Fin k)),
      (∀ m ∈ mons, m.length ≤ d) ∧
      ∀ y : Fin k → Bool,
        bitEquiv (f y) = mons.foldr (fun m acc => (m.all fun i => y i) ^^ acc) false := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    refine ⟨[S.toList], fun m hm => ?_, fun y => ?_⟩
    · rw [List.mem_singleton.mp hm, Finset.length_toList]; exact hS
    · simp only [monomial_apply, List.foldr_cons, List.foldr_nil, Bool.xor_false]
      split_ifs with hall
      · have hall' : (S.toList.all fun i => y i) = true :=
          List.all_eq_true.mpr fun i hi => hall i (Finset.mem_toList.mp hi)
        rw [hall']; decide
      · have hall' : (S.toList.all fun i => y i) = false := by
          rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
          intro h; exact hall fun i hi => h i (Finset.mem_toList.mpr hi)
        rw [hall']; decide
  · exact ⟨[], by simp, fun _ => by simp [bitEquiv]⟩
  · intro f₁ f₂ _ _ ⟨m₁, hm₁, hev₁⟩ ⟨m₂, hm₂, hev₂⟩
    refine ⟨m₁ ++ m₂, fun m hm => (List.mem_append.mp hm).elim (hm₁ m) (hm₂ m), fun y => ?_⟩
    have hfold_app (l₁ l₂ : List (List (Fin k))) :
        (l₁ ++ l₂).foldr (fun m acc => (m.all fun i => y i) ^^ acc) false =
          (l₁.foldr (fun m acc => (m.all fun i => y i) ^^ acc) false ^^
           l₂.foldr (fun m acc => (m.all fun i => y i) ^^ acc) false) := by
      induction l₁ with
      | nil => simp
      | cons a as ih => simp [ih]
    rw [hfold_app, ← hev₁, ← hev₂]
    simp only [Pi.add_apply]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f₁ y) with h1 | h1 <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f₂ y) with h2 | h2 <;>
      simp [h1, h2, bitEquiv]
  · intro c f _ ⟨m, hm, hev⟩
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
    · exact ⟨[], by simp, fun _ => by simp [bitEquiv]⟩
    · exact ⟨m, hm, fun y => by simpa using hev y⟩

/-- Extract a finite list of monomials of length `≤ d` realizing any degree-`≤ d` Boolean
function `P : (Fin k → Bool) → Bool`. -/
private theorem exists_anfMons_of_lowDegree {k d : ℕ} {P : (Fin k → Bool) → Bool}
    (hP : (fun x => bitVal (ZMod 2) (P x)) ∈ lowDegree (ZMod 2) (Fin k) d) :
    ∃ mons : List (List (Fin k)),
      (∀ m ∈ mons, m.length ≤ d) ∧
      ∀ y : Fin k → Bool,
        P y = mons.foldr (fun m acc => (m.all fun i => y i) ^^ acc) false := by
  obtain ⟨mons, hm, hev⟩ := exists_anfMons_of_lowDegree_zmod2 hP
  refine ⟨mons, hm, fun y => ?_⟩
  have h1 := hev y
  cases h : P y <;> simpa [h, bitVal, bitEquiv] using h1

/-- Compile a `3k`-literal clause of `liftPred P` into a `PolyEq` given an ANF monomial list
`mons : List (List (Fin k))`. -/
@[expose] def compileClauseFromANF {k : ℕ} (mons : List (List (Fin k))) (cl : Clause ℕ) : PolyEq :=
  let triple (i : Fin k) : PolyEq :=
    tripleLitToPoly (cl.getD (3 * i.1) (0, true)) (cl.getD (3 * i.1 + 1) (0, true))
      (cl.getD (3 * i.1 + 2) (0, true))
  mons.flatMap fun m => m.foldr (fun i acc => polyMul (triple i) acc) [[]]

/-- Compile a `LitCSP` instance of `liftPred P` into a `PolySystem` using ANF monomials `mons`. -/
@[expose] def compileLitCSPFromANF {k : ℕ} (mons : List (List (Fin k))) (F : LitCSP) : PolySystem :=
  F.map (compileClauseFromANF mons)

private theorem compileLitCSPFromANF_hasDegreeLe {k d : ℕ} {mons : List (List (Fin k))}
    (hmons : ∀ m ∈ mons, m.length ≤ d) (F : LitCSP) :
    (compileLitCSPFromANF mons F).HasDegreeLe d := by
  intro p hp
  obtain ⟨cl, _, rfl⟩ := List.mem_map.mp hp
  intro mon hmon
  obtain ⟨m, hm, hmon'⟩ := List.mem_flatMap.mp hmon
  have h1 : ∀ l : List (Fin k), (l.foldr (fun (i : Fin k) acc => polyMul
      (tripleLitToPoly (cl.getD (3 * i.1) (0, true)) (cl.getD (3 * i.1 + 1) (0, true))
        (cl.getD (3 * i.1 + 2) (0, true))) acc) [[]]).HasDegreeLe l.length := by
    intro l
    induction l with
    | nil => intro x hx; simp at hx; simp [hx]
    | cons a as ih =>
      simp only [List.foldr_cons, List.length_cons]
      have h := polyMul_hasDegreeLe
        (tripleLitToPoly_hasDegreeLe (cl.getD (3 * a.1) (0, true))
          (cl.getD (3 * a.1 + 1) (0, true)) (cl.getD (3 * a.1 + 2) (0, true))) ih
      intro x hx; have := h x hx; omega
  exact (h1 m mon hmon').trans (hmons m hm)

private theorem PolyEq.eval_compileClauseFromANF {k : ℕ} {P : (Fin k → Bool) → Bool}
    {mons : List (List (Fin k))}
    (heval : ∀ y : Fin k → Bool,
      P y = mons.foldr (fun m acc => (m.all fun i => y i) ^^ acc) false)
    (cl : Clause ℕ) (σ : ℕ → Bool) :
    PolyEq.eval σ (compileClauseFromANF mons cl) = predClauseEval (liftPred P) σ cl := by
  let y : Fin k → Bool := fun i =>
    Literal.eval σ (cl.getD (3 * i.1) (0, true)) ^^
    Literal.eval σ (cl.getD (3 * i.1 + 1) (0, true)) ^^
    Literal.eval σ (cl.getD (3 * i.1 + 2) (0, true))
  change PolyEq.eval σ (compileClauseFromANF mons cl) = P y
  rw [heval y]
  unfold compileClauseFromANF
  have hmon_eval : ∀ l : List (Fin k),
      PolyEq.eval σ (l.foldr (fun i acc => polyMul
        (tripleLitToPoly (cl.getD (3 * i.1) (0, true)) (cl.getD (3 * i.1 + 1) (0, true))
          (cl.getD (3 * i.1 + 2) (0, true))) acc) [[]]) = (l.all fun i => y i) := by
    intro l
    induction l with
    | nil => simp
    | cons a as iha =>
      simp only [List.foldr_cons, PolyEq.eval_polyMul, PolyEq.eval_tripleLitToPoly,
        List.all_cons, iha, y]
  have haux : ∀ ms : List (List (Fin k)),
      PolyEq.eval σ (ms.flatMap fun m => m.foldr (fun i acc => polyMul
        (tripleLitToPoly (cl.getD (3 * i.1) (0, true)) (cl.getD (3 * i.1 + 1) (0, true))
          (cl.getD (3 * i.1 + 2) (0, true))) acc) [[]]) =
      ms.foldr (fun m acc => (m.all fun i => y i) ^^ acc) false := by
    intro ms
    induction ms with
    | nil => simp
    | cons m ms ih =>
      simp only [List.flatMap_cons, PolyEq.eval_append, List.foldr_cons, ih, hmon_eval]
  exact haux mons

private theorem computableInPolyTime_compileLitCSPFromANF {k : ℕ} (mons : List (List (Fin k))) :
    ComputableInPolyTime (compileLitCSPFromANF mons) encCNF encPolySystem := by
  have htriple (i : Fin k) :
      ComputableInPolyTime (fun cl : Clause ℕ =>
        tripleLitToPoly (cl.getD (3 * i.1) (0, true)) (cl.getD (3 * i.1 + 1) (0, true))
          (cl.getD (3 * i.1 + 2) (0, true))) (encClause encNat) encPolyEq := by
    have hget (idx : ℕ) : ComputableInPolyTime (fun cl : Clause ℕ => cl.getD idx (0, true))
        (encClause encNat) (encPair encNat encBool) :=
      listGetDWithInput (id' (encIn := encClause encNat)) (const idx) (0, true)
    unfold tripleLitToPoly
    exact listAppend' (listAppend' (computableInPolyTime_litToPoly.comp (hget (3 * i.1)))
      (computableInPolyTime_litToPoly.comp (hget (3 * i.1 + 1))))
      (computableInPolyTime_litToPoly.comp (hget (3 * i.1 + 2)))
  have hmon (m : List (Fin k)) :
      ComputableInPolyTime (fun cl : Clause ℕ =>
        m.foldr (fun i acc => polyMul
          (tripleLitToPoly (cl.getD (3 * i.1) (0, true)) (cl.getD (3 * i.1 + 1) (0, true))
            (cl.getD (3 * i.1 + 2) (0, true))) acc) [[]]) (encClause encNat) encPolyEq := by
    induction m with
    | nil => exact const [[]]
    | cons a as ih =>
      simp only [List.foldr_cons]
      exact computableInPolyTime_polyMul.comp ((htriple a).prod ih)
  have hclause : ComputableInPolyTime (compileClauseFromANF mons) (encClause encNat) encPolyEq := by
    unfold compileClauseFromANF
    induction mons with
    | nil => exact const []
    | cons m ms ih =>
      simp only [List.flatMap_cons]
      exact listAppend' (hmon m) ih
  exact mapWithInput (f := fun _ cl => compileClauseFromANF mons cl)
    (id' (encIn := encCNF))
    ((hclause.comp (snd encCNF (encClause encNat))).of_enc_eq fun _ => rfl)

/-- **Theorem 5.3 (Håstad 2013)**: Suppose a predicate $P : \{0, 1\}^k \to \{0, 1\}$ accepting at
least one input is represented by a degree-$\le d$ polynomial ($1 \le d$) containing $r < d$
linearly independent affine factors, and suppose $r(P) < 2^{1-(d-r)} - 2^{1-2(d-r)}$. Then:
1. $P^L$ is approximation resistant (`IsApproxResistant (liftPred P)`).
2. There exists a deterministic polynomial-time algorithm satisfying at least a fraction
   $2^{1-(d-r)} - 2^{1-2(d-r)}$ of constraints on every satisfiable MAX-$P^L$ instance.
3. Consequently, unless $P = NP$, $P^L$ is **not** approximation resistant on satisfiable
   instances (`¬ IsApproxResistantSat (liftPred P)`). -/
theorem theorem_5_3 {k d r : ℕ} (hd : 1 ≤ d) (hr : r < d)
    (P : (Fin k → Bool) → Bool)
    (hacc : ∃ α : Fin k → Bool, P α = true)
    (hdeg : (fun x => bitVal (ZMod 2) (P x)) ∈ lowDegree (ZMod 2) (Fin k) d)
    (A : Fin r → (Fin k → Bool) → ZMod 2)
    (hA_aff : ∀ j, IsAffine (A j))
    (hA_li : LinearIndependent (ZMod 2) (fun j => linearPart (A j)))
    (hA_imp : ∀ j x, P x = true → A j x = 1)
    (hlt : randomSatProb P < satThreshold (d - r)) :
    IsApproxResistant (liftPred P) ∧
    (∃ alg : LitCSP → List ℕ,
      ComputableInPolyTime alg encCNF (encList encNat) ∧
      ∀ F : LitCSP, F.Satisfiable (liftPred P) →
        (F.length : ℝ) * satThreshold (d - r) ≤
          (F.countSat (liftPred P) (fun v => decide (v ∈ alg F)) : ℝ)) ∧
    (∀ {β : Type} (enc : β ↪ List Bool),
      Cslib.Complexity.P enc ≠ NP enc → ¬ IsApproxResistantSat (liftPred P)) := by
  -- Extract cofactor `Q ∈ lowDegree (d - r)` and ANF monomial list `mons` of degree `≤ d`.
  obtain ⟨Q, hQ_deg, hP_fac⟩ := exists_cofactor_of_linIndep_affineFactors (le_of_lt hr) hdeg
    A hA_aff hA_li fun j x hx => hA_imp j x (by cases h : P x <;> simp [h, bitVal] at hx ⊢)
  obtain ⟨mons, hmons_deg, hmons_eval⟩ := exists_anfMons_of_lowDegree hdeg
  let alg : LitCSP → List ℕ := fun F => satPolySolver d (compileLitCSPFromANF mons F)
  have halg_poly : ComputableInPolyTime alg encCNF (encList encNat) :=
    (computableInPolyTime_satPolySolver d).comp (computableInPolyTime_compileLitCSPFromANF mons)
  have halg_sat : ∀ F : LitCSP, F.Satisfiable (liftPred P) →
      (F.length : ℝ) * satThreshold (d - r) ≤
        (F.countSat (liftPred P) (fun v => decide (v ∈ alg F)) : ℝ) := by
    intro F hFsat
    have hopt1 : F.optVal (liftPred P) = 1 := (LitCSP.optVal_eq_one_iff (liftPred P) F).mpr hFsat
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ : ℕ → Bool, ∀ cl ∈ F, predClauseEval (liftPred P) σ cl = true := by
      by_cases hF0 : F = []
      · subst hF0; exact ⟨fun _ => false, by simp⟩
      · have hpos : 0 < F.length := List.length_pos_of_ne_nil hF0
        obtain ⟨σ, hσ⟩ := F.exists_countSat_div_eq_optVal (liftPred P) hpos
        rw [hopt1, div_eq_one_iff_eq (Nat.cast_ne_zero.2 hpos.ne')] at hσ
        have hcnt : F.countSat (liftPred P) σ = F.length := by exact_mod_cast hσ
        exact ⟨σ, List.countP_eq_length.mp hcnt⟩
    let F' := compileLitCSPFromANF mons F
    have hF'_deg : F'.HasDegreeLe d := compileLitCSPFromANF_hasDegreeLe hmons_deg F
    have hF'_sat : ∃ σ : ℕ → Bool, ∀ p ∈ F', PolyEq.eval σ p = true :=
      ⟨σ₀, fun p hp => by
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hp
        rw [PolyEq.eval_compileClauseFromANF hmons_eval]
        exact hσ₀ cl hcl⟩
    -- Every equation `i < F'.length` factors on `sysVars F'` as `(∏ j, A j ∘ L_i) * (Q ∘ L_i)`!
    have hF'_fac : ∀ (i : ℕ) (hi : i < F'.length),
        ∃ (A' : Fin r → (Fin (sysVars F').length → Bool) → ZMod 2)
          (Q' : (Fin (sysVars F').length → Bool) → ZMod 2),
          (∀ j, IsAffine (A' j)) ∧
          Q' ∈ lowDegree (ZMod 2) (Fin (sysVars F').length) (d - r) ∧
          (fun x : Fin (sysVars F').length → Bool =>
            bitVal (ZMod 2) (PolyEq.eval (fun v =>
              if h : v ∈ sysVars F' then x ⟨(sysVars F').idxOf v, List.idxOf_lt_length_iff.mpr h⟩
              else false) (F'[i]'hi))) = (∏ j : Fin r, A' j) * Q' := by
      intro i hi
      have hiF : i < F.length := by simpa [F', compileLitCSPFromANF] using hi
      let cl : Clause ℕ := F[i]'hiF
      have hFi_eq : F'[i]'hi = compileClauseFromANF mons cl := by
        simp [F', compileLitCSPFromANF, cl]
      let env (x : Fin (sysVars F').length → Bool) (v : ℕ) : Bool :=
        if h : v ∈ sysVars F' then x ⟨(sysVars F').idxOf v, List.idxOf_lt_length_iff.mpr h⟩
        else false
      let L_cl (x : Fin (sysVars F').length → Bool) : Fin k → Bool := fun t =>
        Literal.eval (env x) (cl.getD (3 * t.1) (0, true)) ^^
        Literal.eval (env x) (cl.getD (3 * t.1 + 1) (0, true)) ^^
        Literal.eval (env x) (cl.getD (3 * t.1 + 2) (0, true))
      have hL_aff : IsAffineMap L_cl := by
        intro t
        have hlit_aff (l : Literal ℕ) :
            IsAffine (fun x : Fin (sysVars F').length →
              Bool => bitVal (ZMod 2) (Literal.eval (env x) l)) := by
          rcases l with ⟨v, pol⟩
          by_cases hv : v ∈ sysVars F'
          · cases pol
            · have heq : (fun x => bitVal (ZMod 2) (Literal.eval (env x) (v, false))) =
                  (fun _ => 1) + fun x => bitVal (ZMod 2)
                    (x ⟨(sysVars F').idxOf v, List.idxOf_lt_length_iff.mpr hv⟩) := by
                funext x; simp only [Literal.eval_mk, env, hv, ↓reduceDIte, Pi.add_apply]
                cases x ⟨(sysVars F').idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ <;> decide
              rw [heq]; exact isAffine_add (isAffine_const 1) (isAffine_coord _)
            · have heq : (fun x => bitVal (ZMod 2) (Literal.eval (env x) (v, true))) =
                  fun x => bitVal (ZMod 2)
                    (x ⟨(sysVars F').idxOf v, List.idxOf_lt_length_iff.mpr hv⟩) := by
                funext x; simp only [Literal.eval_mk, env, hv, ↓reduceDIte]
                cases x ⟨(sysVars F').idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ <;> decide
              rw [heq]; exact isAffine_coord _
          · have heq : (fun x : Fin (sysVars F').length → Bool =>
                bitVal (ZMod 2) (Literal.eval (env x) (v, pol))) =
                fun _ => bitVal (ZMod 2) (false == pol) := by
              funext x; simp [Literal.eval_mk, env, hv]
            rw [heq]; exact isAffine_const _
        have hxor : (fun x => bitVal (ZMod 2) (L_cl x t)) =
            (fun x => bitVal (ZMod 2) (Literal.eval (env x) (cl.getD (3 * t.1) (0, true)))) +
            (fun x => bitVal (ZMod 2) (Literal.eval (env x) (cl.getD (3 * t.1 + 1) (0, true)))) +
            (fun x => bitVal (ZMod 2) (Literal.eval (env x) (cl.getD (3 * t.1 +
              2) (0, true)))) := by
          funext x; simp only [L_cl, Pi.add_apply]
          cases Literal.eval (env x) (cl.getD (3 * t.1) (0, true)) <;>
            cases Literal.eval (env x) (cl.getD (3 * t.1 + 1) (0, true)) <;>
            cases Literal.eval (env x) (cl.getD (3 * t.1 + 2) (0, true)) <;> decide
        rw [hxor]
        exact isAffine_add (isAffine_add (hlit_aff _) (hlit_aff _)) (hlit_aff _)
      refine ⟨fun j => A j ∘ L_cl, Q ∘ L_cl,
        fun j => comp_mem_lowDegree_of_isAffineMap (hA_aff j) hL_aff,
        comp_mem_lowDegree_of_isAffineMap hQ_deg hL_aff, ?_⟩
      funext x
      rw [hFi_eq, PolyEq.eval_compileClauseFromANF hmons_eval]
      have h1 := congrFun hP_fac (L_cl x)
      simpa [predClauseEval_eq, liftPred_eq, L_cl, Finset.prod_apply] using h1
    have hsat_bound :=
      (satPolySolver_countSat_ge_of_factored hd (le_of_lt hr) hF'_deg hF'_sat hF'_fac).1 hr
    have hcount_eq : F'.countSat (fun v => decide (v ∈ alg F)) =
        F.countSat (liftPred P) (fun v => decide (v ∈ alg F)) := by
      simp only [PolySystem.countSat_eq_countP, LitCSP.countSat_eq_countP, F',
        compileLitCSPFromANF, List.countP_map]
      exact List.countP_congr fun cl _ => by
        simp [Function.comp_apply, PolyEq.eval_compileClauseFromANF hmons_eval]
    have hlen_eq : F'.length = F.length := List.length_map _
    rw [hcount_eq, hlen_eq] at hsat_bound
    exact hsat_bound
  refine ⟨theorem_5_1 P hacc, ⟨alg, halg_poly, halg_sat⟩, fun {β} enc hPneNP hSatRes => ?_⟩
  apply hPneNP
  let ε : ℝ := (satThreshold (d - r) - randomSatProb P) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hgap : randomSatProb (liftPred P) + ε < 1 := by
    rw [randomSatProb_liftPred]
    have := satThreshold_lt_one (d - r)
    dsimp only [ε]; linarith
  have hnpHard := hSatRes ε hε_pos hgap
  rw [randomSatProb_liftPred] at hnpHard
  -- Build a `PromiseP encCNF` decider for `GapMaxPred (liftPred P) 1 (randomSatProb P + ε)`
  -- using `alg`!
  have hsep : randomSatProb P + ε < satThreshold (d - r) := by dsimp only [ε]; linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hsep
  set a := q.num.toNat
  set b := q.den
  have hb : (0 : ℝ) < b := by exact_mod_cast q.den_pos
  have hq0 : (0 : ℝ) < q := (add_pos_of_nonneg_of_pos (randomSatProb_nonneg P) hε_pos).trans hq1
  have hab : (q : ℝ) = a / b := by
    have hnum : (a : ℤ) = q.num :=
      Int.toNat_of_nonneg (Rat.num_nonneg.2 (by exact_mod_cast hq0.le))
    rw [Rat.cast_def, ← hnum, Int.cast_natCast]
  have hcnt : ComputableInPolyTime
      (fun F : LitCSP => F.countSat (liftPred P) (fun v => decide (v ∈ alg F))) encCNF encNat := by
    have heq : (fun F : LitCSP => F.countSat (liftPred P) (fun v => decide (v ∈ alg F))) =
        fun F => (compileLitCSPFromANF mons F).countSat (fun v => decide (v ∈ alg F)) := by
      funext F
      simp only [PolySystem.countSat_eq_countP, LitCSP.countSat_eq_countP,
        compileLitCSPFromANF, List.countP_map]
      exact List.countP_congr fun cl _ => by
        simp [Function.comp_apply, PolyEq.eval_compileClauseFromANF hmons_eval]
    rw [heq]
    exact unary_to_binary.comp (countPWithInput
      (test := fun F p => PolyEq.eval (fun v => decide (v ∈ alg F)) p)
      (computableInPolyTime_compileLitCSPFromANF mons)
      ((computableInPolyTime_polyEq_eval_mem.comp
        ((halg_poly.comp (fst encCNF encPolyEq)).prod
          (snd encCNF encPolyEq))).of_enc_eq fun _ => rfl))
  have hlen : ComputableInPolyTime (List.length (α := Clause ℕ)) encCNF encNat :=
    unary_to_binary.comp (length_list (encClause encNat))
  have hmemP : GapMaxPred (liftPred P) 1 (randomSatProb P + ε) ∈ PromiseP encCNF := by
    refine mem_PromiseP_iff.2 ⟨fun F => decide (a * F.length ≤
        b * LitCSP.countSat (liftPred P) F (fun v => decide (v ∈ alg F))),
      binary_le' (binary_mul' (const a) hlen) (binary_mul' (const b) hcnt),
      fun F hF => ?_, fun F hF => ?_⟩
    · rw [mem_yes_GapMaxPred] at hF
      have hsat : LitCSP.Satisfiable (liftPred P) F :=
        (LitCSP.optVal_eq_one_iff (liftPred P) F).1
          (le_antisymm (LitCSP.optVal_le_one (liftPred P) F) hF.2)
      refine decide_eq_true ?_
      rw [← @Nat.cast_le ℝ]; push_cast
      have h1 := halg_sat F hsat
      have h2 : (q : ℝ) * F.length ≤
          (LitCSP.countSat (liftPred P) F (fun v => decide (v ∈ alg F)) : ℝ) :=
        (mul_le_mul_of_nonneg_right hq2.le (Nat.cast_nonneg _)).trans (by linarith)
      rw [hab, div_mul_eq_mul_div, div_le_iff₀ hb] at h2
      linarith
    · rw [mem_no_GapMaxPred (by rw [← randomSatProb_liftPred]; exact hgap)] at hF
      refine decide_eq_false fun hle => ?_
      have hF_ne : 0 < F.length := List.length_pos_of_ne_nil fun h0 => by
        rw [h0, LitCSP.optVal_nil] at hF; rw [randomSatProb_liftPred] at hgap; linarith
      have hF_pos : (0 : ℝ) < F.length := Nat.cast_pos.2 hF_ne
      have h1 : (a : ℝ) * F.length ≤
          (b : ℝ) * (LitCSP.countSat (liftPred P) F (fun v => decide (v ∈ alg F)) : ℝ) := by
        exact_mod_cast hle
      have h2 : (q : ℝ) ≤
          (LitCSP.countSat (liftPred P) F (fun v => decide (v ∈ alg F)) : ℝ) / F.length := by
        rw [hab, div_le_div_iff₀ hb hF_pos]; linarith
      have h3 := (LitCSP.optVal_le_iff (liftPred P) hF_ne).1 hF.2 (fun v => decide (v ∈ alg F))
      linarith
  exact hnpHard.P_eq_NP_of_mem_PromiseP hmemP enc

/-! ### Part 6: Concrete example $P(x_1, \dots, x_5) = x_1(x_2 x_3 + x_4 x_5)$ (Section 5) -/

/-- Håstad's concrete degree-3 example predicate $x_1(x_2 x_3 + x_4 x_5) = 1$ (Section 5, p. 10). -/
@[expose] def examplePred : (Fin 5 → Bool) → Bool :=
  fun x => x 0 && ((x 1 && x 2) ^^ (x 3 && x 4))

theorem randomSatProb_examplePred : randomSatProb examplePred = 3 / 16 := by
  rw [randomSatProb_eq_expect]
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ x : Fin 5 → Bool, bitVal ℝ (examplePred x)) = 6 := by
    have hnat : #(Finset.univ.filter fun x : Fin 5 → Bool => examplePred x = true) = 6 := by decide
    have h1 : (∑ x : Fin 5 → Bool, bitVal ℝ (examplePred x)) =
        (#(Finset.univ.filter fun x : Fin 5 → Bool => examplePred x = true) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => by cases examplePred x <;> simp [bitVal]
    rw [h1, hnat]; norm_num
  rw [hsum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- **Section 5 concrete example**: for $P(x_1, \dots, x_5) = x_1(x_2 x_3 + x_4 x_5)$, we have
$r(P) = 3/16 < 3/8 = 2^{1-2} - 2^{1-4}$, $P^L$ is approximation resistant, admits a deterministic
polynomial-time $3/8$-approximation on satisfiable instances, and is not approximation resistant
on satisfiable instances unless $P = NP$. -/
theorem example_theorem_5_3 :
    randomSatProb examplePred = 3 / 16 ∧
    IsApproxResistant (liftPred examplePred) ∧
    (∃ alg : LitCSP → List ℕ,
      ComputableInPolyTime alg encCNF (encList encNat) ∧
      ∀ F : LitCSP, F.Satisfiable (liftPred examplePred) →
        (F.length : ℝ) * (3 / 8 : ℝ) ≤
          (F.countSat (liftPred examplePred) (fun v => decide (v ∈ alg F)) : ℝ)) ∧
    (∀ {β : Type} (enc : β ↪ List Bool), P enc ≠ NP enc →
      ¬ IsApproxResistantSat (liftPred examplePred)) := by
  have hdeg : (fun x : Fin 5 → Bool => bitVal (ZMod 2) (examplePred x)) ∈
      lowDegree (ZMod 2) (Fin 5) 3 := by
    have heq : (fun x : Fin 5 → Bool => bitVal (ZMod 2) (examplePred x)) =
        monomial (ZMod 2) ({0, 1, 2} : Finset (Fin 5)) +
          monomial (ZMod 2) ({0, 3, 4} : Finset (Fin 5)) := by
      have hall : ∀ x : Fin 5 → Bool,
          bitVal (ZMod 2) (examplePred x) =
            (monomial (ZMod 2) ({0, 1, 2} : Finset (Fin 5)) +
              monomial (ZMod 2) ({0, 3, 4} : Finset (Fin 5))) x := by decide
      exact funext hall
    rw [heq]
    exact Submodule.add_mem _ (monomial_mem_lowDegree (by decide))
      (monomial_mem_lowDegree (by decide))
  have hA_li : LinearIndependent (ZMod 2)
      (fun (_ : Fin 1) => linearPart (fun x : Fin 5 → Bool => bitVal (ZMod 2) (x 0))) := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have h0 := congrFun hc 0
    have hs : s = {j} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun i _ => Subsingleton.elim i j⟩
    subst hs
    simpa [linearPart_coord] using h0
  have h53 := theorem_5_3 (d := 3) (r := 1) (by omega) (by omega) examplePred
    ⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 2), by decide⟩ hdeg
    (fun _ x => bitVal (ZMod 2) (x 0))
    (fun _ => isAffine_coord 0) hA_li
    (fun _ x hx => by
      simp only [examplePred, Bool.and_eq_true] at hx
      simp [hx.1, bitVal_true])
    (by rw [randomSatProb_examplePred, show (3 - 1 : ℕ) = 2 by rfl, satThreshold_two]; norm_num)
  refine ⟨randomSatProb_examplePred, h53.1, ?_, h53.2.2⟩
  obtain ⟨alg, halg, hbound⟩ := h53.2.1
  exact ⟨alg, halg, fun F hF => by
    simpa only [show (3 - 1 : ℕ) = 2 by rfl, satThreshold_two] using hbound F hF⟩

/-! ### Part 7: Compiling witness for the line 439 typographical slip ("unless $NP \neq P$") -/

/-- **Compiling witness for the source typo on line 439 (Theorem 5.3)**: the source states
"$P^L$ is not approximation resistant on satisfiable instances, unless $NP \neq P$", a
typographical slip for "unless $P = NP$". Indeed, if $P = NP$ (for all encodings), then for
every predicate $P$ with $r(P) < 1$ (e.g. `examplePred`), `IsApproxResistantSat (liftPred P)`
holds unconditionally! -/
theorem theorem_5_3_typo_witness {k : ℕ} (P : (Fin k → Bool) → Bool)
    (hP_eq_NP : ∀ (α : Type) (enc : α ↪ List Bool), Cslib.Complexity.P enc = NP enc) :
    IsApproxResistantSat (liftPred P) := by
  intro ε hε hgap
  rw [randomSatProb_liftPred] at hgap ⊢
  -- Construct a concrete yes-instance `[]` (`optVal = 1`) and no-instance `F_no` (`optVal = r(P)`).
  let F_yes : LitCSP := []
  have hF_yes : F_yes ∈ (GapMaxPred (liftPred P) 1 (randomSatProb P + ε)).yes := by
    rw [mem_yes_GapMaxPred]; simp [F_yes]
  -- `F_no` lists all `2 ^ (3 * k)` sign patterns on variables `0, ..., 3*k - 1`, so every
  -- assignment satisfies exactly a `randomSatProb (liftPred P) = randomSatProb P` fraction!
  let allPols : List (Fin (3 * k) → Bool) := (Finset.univ : Finset (Fin (3 * k) → Bool)).toList
  let F_no : LitCSP := allPols.map fun pol =>
    (List.finRange (3 * k)).map fun i => (i.1, pol i)
  have hF_no : F_no ∈ (GapMaxPred (liftPred P) 1 (randomSatProb P + ε)).no := by
    rw [mem_no_GapMaxPred (by linarith)]
    refine ⟨fun cl hcl => ?_, ?_⟩
    · obtain ⟨pol, _, rfl⟩ := List.mem_map.mp hcl
      simp
    · have hlen : F_no.length = 2 ^ (3 * k) := by
        simp [F_no, allPols, Fintype.card_fin]
      have hlen_pos : 0 < F_no.length := by rw [hlen]; positivity
      rw [LitCSP.optVal_le_iff _ hlen_pos]
      intro σ
      have hcount_eq : (F_no.countSat (liftPred P) σ : ℝ) / F_no.length =
          randomSatProb (liftPred P) := by
        have hcountP_sum : (F_no.countSat (liftPred P) σ : ℝ) =
            ∑ pol : Fin (3 * k) → Bool, bitVal ℝ (liftPred P fun i => (σ i.1 == pol i)) := by
          have h1 : ∀ (l : List (Fin (3 * k) → Bool)) (Q : (Fin (3 * k) → Bool) → Bool),
              (l.countP Q : ℝ) = (l.map fun a => bitVal ℝ (Q a)).sum := by
            intro l Q; induction l with
            | nil => simp
            | cons a as ih =>
              rw [List.countP_cons, List.map_cons, List.sum_cons, ← ih]
              cases hQa : Q a
              · simp [bitVal_false]
              · simp [bitVal_true, add_comm]
          rw [LitCSP.countSat_eq_countP, List.countP_map, h1]
          have hto : allPols.toFinset = Finset.univ := by ext a; simp [allPols]
          rw [← List.sum_toFinset _ (Finset.nodup_toList _), hto]
          refine Finset.sum_congr rfl fun pol _ => ?_
          simp only [Function.comp_apply, predClauseEval_eq]
          congr 2; funext i
          have hget : ((List.finRange (3 * k)).map fun j => (j.1, pol j)).getD i.1 (0, true) =
              (i.1, pol i) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
            simp [List.getElem_finRange]
          rw [hget, Literal.eval_mk]
        rw [hcountP_sum, hlen, randomSatProb_eq_expect, Fintype.expect_eq_sum_div_card]
        have hcard : (Fintype.card (Fin (3 * k) → Bool) : ℝ) = ((2 ^ (3 * k) : ℕ) : ℝ) := by
          simp [Fintype.card_fin]
        rw [hcard]
        congr 1
        let e : (Fin (3 * k) → Bool) ≃ (Fin (3 * k) → Bool) :=
          { toFun := fun pol i => (σ i.1 == pol i)
            invFun := fun y i => (σ i.1 == y i)
            left_inv := fun pol => funext fun i => by
              dsimp only; cases σ i.1 <;> cases pol i <;> rfl
            right_inv := fun y => funext fun i => by
              dsimp only; cases σ i.1 <;> cases y i <;> rfl }
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hcount_eq, randomSatProb_liftPred]
      linarith
  -- Given any `A ∈ NP enc`, since `P enc = NP enc`, `A` has a polytime decider `dec`;
  -- map `x ↦ if dec x then F_yes else F_no`.
  intro α enc A hA
  have hAP : A ∈ Cslib.Complexity.P enc := by rw [hP_eq_NP α enc]; exact hA
  obtain ⟨dec, hdec_poly, hdec_spec⟩ := Cslib.Complexity.mem_P.mp hAP
  refine ⟨fun x => if dec x then F_yes else F_no,
    ite hdec_poly (const F_yes) (const F_no), fun x hx => ?_, fun x hx => ?_⟩
  · have ht : dec x = true := (hdec_spec x).mp hx
    simp [ht, hF_yes]
  · have hf : dec x = false := Bool.eq_false_iff.mpr fun ht => hx ((hdec_spec x).mpr ht)
    simp [hf, hF_no]

end Papers.toc_v009a027
