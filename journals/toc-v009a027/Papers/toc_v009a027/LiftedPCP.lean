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

public import CslibFrontier.Computability.PCP.Approximation.Hastad
public import CslibFrontier.Computability.PCP.Approximation.Hastad.Reduction
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.toc_v009a027.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Finset.Average
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Folded Long Code Test $T_{P, D}$ for 3-XOR-Lifted Predicates (Section 4.2, Lemmas 4.5 & 4.6)

This module formalizes Håstad's general PCP verifier $T_{P, D}$ for 3-XOR-lifted predicates $P^L$
from Section 4.2 of *"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"*
(`doi:10.4086/toc.2013.v009a027`), proves its completeness (Lemma 4.5) and Fourier/spectral
soundness (Lemma 4.6), and constructs the explicit unweighted polynomial-time folded Long Code
reduction from Label Cover (`GapLabelCover_npHard_pow`) to `GapMaxPred (liftPred P)`.

## Main definitions

* `Papers.toc_v009a027.prodPmfWeight`: product weight of independent draws from `D : PMF α`.
* `Papers.toc_v009a027.maxNonTrivialBias`:
  $m_D = \max_{\alpha \neq 0^k} |\mathbb{E}_D[\chi_\alpha]|$
  (eq. 4.4).
* `Papers.toc_v009a027.liftedTestProb`, `Papers.toc_v009a027.graphLiftedTestProb`:
  single-edge and multi-edge acceptance probabilities of Test $T_{P, D}$.
* `Papers.toc_v009a027.fullSpectralWeight`: cutoff-free spectral decoding weights
  $\sum_{x \in T} \widehat{A}(T)^2 / |T|$ (eq. 4.15).
* `Papers.toc_v009a027.liftedReduce`: polynomial-time folded Long Code reduction from Label
  Cover to `LitCSP` for `liftPred P`.

## Main results

* `Papers.toc_v009a027.lemma_4_5`: completeness of Test $T_{P, D}$ on satisfiable Label Cover
  instances ($\mathrm{accept} = \mathbb{E}_D[P]$).
* `Papers.toc_v009a027.lemma_4_6`: soundness of Test $T_{P, D}$ with exact constant
  $\frac{2 e (1 - m_D)}{\max(1, k) \cdot 4^k} \varepsilon^2$.
* `Papers.toc_v009a027.gapMaxPred_liftPred_npHard`: master NP-hardness theorem for
  `GapMaxPred (liftPred P) (𝔼_D[P]) (r(P) + ε)` whenever `D` is the uniform pushforward of a
  finite sample space with `maxNonTrivialBias D < 1`.
-/

public section

namespace Papers.toc_v009a027

open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
  Cslib.PCP.Hastad Cslib.PCP.Hastad.Reduction Cslib.Probability.PMF
  Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Part 1: Independent product PMF weights and maximum non-trivial bias $m_D$ -/

/-- Product probability weight of a tuple `μ : β → α` under independent draws from `D : PMF α`. -/
noncomputable def prodPmfWeight {β α : Type*} [Fintype β] (D : PMF α) (μ : β → α) : ℝ :=
  ∏ j : β, (D (μ j)).toReal

theorem prodPmfWeight_nonneg {β α : Type*} [Fintype β] (D : PMF α) (μ : β → α) :
    0 ≤ prodPmfWeight D μ :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_prodPmfWeight_mul_prod {β α : Type*} [Fintype β] [DecidableEq β] [Fintype α]
    (D : PMF α) (h : β → α → ℝ) :
    (∑ μ : β → α, prodPmfWeight D μ * ∏ j : β, h j (μ j)) =
      ∏ j : β, ∑ a : α, (D a).toReal * h j a := by
  simp_rw [prodPmfWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j a => (D a).toReal * h j a).symm

theorem sum_prodPmfWeight {β α : Type*} [Fintype β] [DecidableEq β] [Fintype α] (D : PMF α) :
    ∑ μ : β → α, prodPmfWeight D μ = 1 := by
  have h := sum_prodPmfWeight_mul_prod (β := β) D (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, sum_toReal] at h
  exact h

/-- Pushforward of `prodPmfWeight` under a uniform finite sample space `sample : Ω → α`. -/
theorem sum_prodPmfWeight_uniformMap {β α Ω : Type*} [Fintype β] [DecidableEq β]
    [Fintype α] [Fintype Ω] [Nonempty Ω]
    (sample : Ω → α) (F : (β → α) → ℝ) :
    ∑ μ : β → α, prodPmfWeight ((uniformOfFintype Ω).map sample) μ * F μ =
      𝔼 ω : β → Ω, F (fun j => sample (ω j)) := by
  classical
  let D := (uniformOfFintype Ω).map sample
  have hD_val (a : α) : (D a).toReal =
      (∑ ω : Ω, if sample ω = a then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
    have h1 := sum_map_mul (uniformOfFintype Ω) sample (fun b => if b = a then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => by
      simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      split_ifs <;> simp
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hprod_weight (μ : β → α) :
      prodPmfWeight D μ =
        (∑ ω : β → Ω, if (fun j => sample (ω j)) = μ then (1 : ℝ) else 0) /
          (Fintype.card Ω : ℝ) ^ Fintype.card β := by
    simp only [prodPmfWeight, hD_val, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : (fun j => sample (ω j)) = μ
    · simp only [h, ↓reduceIte]
      exact Finset.prod_eq_one fun j _ => by simp [congrFun h j]
    · simp only [h, ↓reduceIte]
      obtain ⟨j, hj⟩ : ∃ j, sample (ω j) ≠ μ j := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  change ∑ μ : β → α, prodPmfWeight D μ * F μ = _
  simp_rw [hprod_weight, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner (ω : β → Ω) :
      (∑ μ : β → α, (if (fun j => sample (ω j)) = μ then (1 : ℝ) else 0) * F μ) =
        F (fun j => sample (ω j)) := by
    simp [ite_mul]
  simp_rw [hinner]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow]

/-- Maximum non-trivial Fourier bias $m_D = \max_{S \neq \emptyset} |\mathbb{E}_D[\chi_S]|$
(eq. 4.4 of Håstad 2013). -/
noncomputable def maxNonTrivialBias {k : ℕ} (D : PMF (Fin k → Bool)) : ℝ :=
  if h : (Finset.univ.erase (∅ : Finset (Fin k))).Nonempty then
    Finset.sup' (Finset.univ.erase ∅) h fun S => |∑ y : Fin k → Bool, (D y).toReal * chi ℝ S y|
  else 0

theorem maxNonTrivialBias_nonneg {k : ℕ} (D : PMF (Fin k → Bool)) :
    0 ≤ maxNonTrivialBias D := by
  unfold maxNonTrivialBias
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun S => |∑ y, (D y).toReal * chi ℝ S y|) hS)
  · rfl

theorem abs_expect_chi_le_one {k : ℕ} (D : PMF (Fin k → Bool)) (S : Finset (Fin k)) :
    |∑ y : Fin k → Bool, (D y).toReal * chi ℝ S y| ≤ 1 := by
  calc |∑ y : Fin k → Bool, (D y).toReal * chi ℝ S y|
      ≤ ∑ y : Fin k → Bool, |(D y).toReal * chi ℝ S y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Fin k → Bool, (D y).toReal := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hchi : |chi ℝ S y| = 1 := by
          rw [chi_eq_prod_signVal, Finset.abs_prod]
          exact Finset.prod_eq_one fun i _ => by cases y i <;> simp [signVal]
        rw [hchi, mul_one]
    _ = 1 := sum_toReal D

theorem maxNonTrivialBias_le_one {k : ℕ} (D : PMF (Fin k → Bool)) :
    maxNonTrivialBias D ≤ 1 := by
  unfold maxNonTrivialBias
  split_ifs with h
  · exact Finset.sup'_le h _ fun S _ => abs_expect_chi_le_one D S
  · norm_num

theorem abs_expect_chi_le_maxNonTrivialBias {k : ℕ} (D : PMF (Fin k → Bool))
    {S : Finset (Fin k)} (hS : S ≠ ∅) :
    |∑ y : Fin k → Bool, (D y).toReal * chi ℝ S y| ≤ maxNonTrivialBias D := by
  have hmem : S ∈ (Finset.univ.erase (∅ : Finset (Fin k))) :=
    Finset.mem_erase.mpr ⟨hS, Finset.mem_univ S⟩
  have hne : (Finset.univ.erase (∅ : Finset (Fin k))).Nonempty := ⟨S, hmem⟩
  simp only [maxNonTrivialBias, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun S => |∑ y, (D y).toReal * chi ℝ S y|) hmem

theorem maxNonTrivialBias_le_of_forall {k : ℕ} (D : PMF (Fin k → Bool)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ S : Finset (Fin k), S ≠ ∅ → |∑ y : Fin k → Bool, (D y).toReal * chi ℝ S y| ≤ b) :
    maxNonTrivialBias D ≤ b := by
  unfold maxNonTrivialBias
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun S hS => h S (Finset.ne_of_mem_erase hS)
  · exact hb

theorem maxNonTrivialBias_lt_one_of_forall {k : ℕ} (D : PMF (Fin k → Bool))
    (h : ∀ S : Finset (Fin k), S ≠ ∅ → |∑ y : Fin k → Bool, (D y).toReal * chi ℝ S y| < 1) :
    maxNonTrivialBias D < 1 := by
  unfold maxNonTrivialBias
  split_ifs with hne
  · exact (Finset.sup'_lt_iff hne).mpr fun S hS => h S (Finset.ne_of_mem_erase hS)
  · norm_num

/-! ### Part 2: Test $T_{P, D}$ and completeness (Lemma 4.5) -/

/-- Single-edge acceptance probability of Håstad's test $T_{P, D}$ on projection `π : β → γ`
between right table `B` and left table `A`. -/
noncomputable def liftedTestProb {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {k : ℕ}
    (π : β → γ) (P : (Fin k → Bool) → Bool) (D : PMF (Fin k → Bool))
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) : ℝ :=
  𝔼 x : Fin k → γ → Bool, 𝔼 y : Fin k → β → Bool,
    ∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
      bitVal ℝ (P fun i => B (x i) ^^ A (y i) ^^ A ((x i ∘ π) + y i + fun j => μ j i))

/-- Average acceptance probability of Test $T_{P, D}$ across the edges of a Label Cover instance
`g : Graph (β → γ)`. -/
noncomputable def graphLiftedTestProb {β γ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {k : ℕ}
    (g : Graph (β → γ)) (P : (Fin k → Bool) → Bool) (D : PMF (Fin k → Bool))
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) : ℝ :=
  𝔼 e : Fin g.edges.length,
    liftedTestProb (g.edges.get e).constraint P D
      (B (g.edges.get e).dst) (A (g.edges.get e).src)

/-- Single-edge completeness of Test $T_{P, D}$: matching Long Code tables `longCode (π a)` and
`longCode a` pass with probability $\mathbb{E}_D[P]$. -/
theorem liftedTestProb_longCode {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {k : ℕ}
    (π : β → γ) (P : (Fin k → Bool) → Bool) (D : PMF (Fin k → Bool)) (a : β) :
    liftedTestProb π P D (longCode (π a)) (longCode a) =
      ∑ w : Fin k → Bool, (D w).toReal * bitVal ℝ (P w) := by
  have hbit (x : Fin k → γ → Bool) (y : Fin k → β → Bool) (μ : β → Fin k → Bool) :
      (fun i => longCode (π a) (x i) ^^ longCode a (y i) ^^
        longCode a ((x i ∘ π) + y i + fun j => μ j i)) = μ a := by
    funext i
    simp only [longCode, Function.eval, Function.comp_apply, Pi.add_apply]
    cases x i (π a) <;> cases y i a <;> cases μ a i <;> decide
  have hsum_μ :
      (∑ μ : β → Fin k → Bool, prodPmfWeight D μ * bitVal ℝ (P (μ a))) =
        ∑ w : Fin k → Bool, (D w).toReal * bitVal ℝ (P w) := by
    have h := sum_prodPmfWeight_mul_prod (β := β) D
      (fun j w => if j = a then bitVal ℝ (P w) else 1)
    have hlhs : (∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
        ∏ j : β, (if j = a then bitVal ℝ (P (μ j)) else 1)) =
        ∑ μ : β → Fin k → Bool, prodPmfWeight D μ * bitVal ℝ (P (μ a)) :=
      Finset.sum_congr rfl fun μ _ => by simp
    rw [hlhs] at h
    rw [h, Finset.prod_eq_single a]
    · simp
    · intro j _ hja
      simp [hja, sum_toReal]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  simp only [liftedTestProb, hbit, hsum_μ, Fintype.expect_const]

/-- **Lemma 4.5 (Completeness of Test $T_{P, D}$)**: if a Label Cover instance `g` with at least
one edge has a completely satisfying labeling `(ℓ, r)`, then the folded Long Code tables
`B w = longCode (r w)` and `A u = longCode (ℓ u)` make Test $T_{P, D}$ accept with probability
$\mathbb{E}_D[P]$. -/
theorem lemma_4_5 {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {k : ℕ}
    {g : Graph (β → γ)} (hg : g.edges ≠ []) (P : (Fin k → Bool) → Bool) (D : PMF (Fin k → Bool))
    {ℓ : ℕ → β} {r : ℕ → γ} (hℓr : ∀ d ∈ g.edges, d.constraint (ℓ d.src) = r d.dst) :
    (∀ w, IsOdd (longCode (r w))) ∧
      graphLiftedTestProb g P D (fun w => longCode (r w)) (fun u => longCode (ℓ u)) =
        ∑ w : Fin k → Bool, (D w).toReal * bitVal ℝ (P w) := by
  have hne : (Finset.univ : Finset (Fin g.edges.length)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
  refine ⟨fun w => isOdd_longCode (r w), ?_⟩
  unfold graphLiftedTestProb
  have hterm (e : Fin g.edges.length) :
      liftedTestProb (g.edges.get e).constraint P D
        (longCode (r (g.edges.get e).dst)) (longCode (ℓ (g.edges.get e).src)) =
        ∑ w : Fin k → Bool, (D w).toReal * bitVal ℝ (P w) := by
    rw [← hℓr (g.edges.get e) (List.get_mem _ _), liftedTestProb_longCode]
  simp only [hterm, Finset.expect_const hne]

/-! ### Part 3: Cutoff-free spectral decoding and Soundness (Lemma 4.6) -/

/-- Single-coordinate shifted triple correlation identity: for any fixed shift `s : β → Bool`,
`𝔼_{x, y}[signVal (B x) * signVal (A y) * signVal (A ((x ∘ π) + y + s))]` equals
`∑ T, fourierCoeff F_B (projectSet π T) * fourierCoeff F_A T ^ 2 * chi ℝ T s`. -/
private theorem single_shift_corr_eq {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (π : β → γ) (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool)
    (s : β → Bool) :
    (𝔼 x : γ → Bool, 𝔼 y : β → Bool,
        signVal (B x) * signVal (A y) * signVal (A ((x ∘ π) + y + s))) =
      ∑ T : Finset β,
        fourierCoeff (fun f => signVal (B f)) (projectSet π T) *
          fourierCoeff (fun g => signVal (A g)) T ^ 2 * chi ℝ T s := by
  have hconv (x : γ → Bool) :
      (𝔼 y : β → Bool, signVal (B x) * signVal (A y) * signVal (A ((x ∘ π) + y + s))) =
        signVal (B x) * ∑ T : Finset β,
          fourierCoeff (fun g => signVal (A g)) T ^ 2 *
            chi ℝ (projectSet π T) x * chi ℝ T s := by
    have hmul : (fun y : β →
      Bool => signVal (B x) * signVal (A y) * signVal (A ((x ∘ π) + y + s))) =
        fun y => signVal (B x) * (signVal (A y) * signVal (A (((x ∘ π) + s) + y))) := by
      funext y; rw [mul_assoc, show (x ∘ π) + y + s = ((x ∘ π) + s) + y by abel]
    rw [hmul, ← mul_expect]
    congr 1
    change convolution (fun g => signVal (A g)) (fun g => signVal (A g)) ((x ∘ π) + s) = _
    rw [← sum_fourierCoeff_mul_chi
      (convolution (fun g => signVal (A g)) (fun g => signVal (A g))) ((x ∘ π) + s)]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [fourierCoeff_convolution, ← sq, chi_add, chi_comp_eq_chi_projectSet]
    ring
  simp_rw [hconv, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hterm (x : γ → Bool) :
      signVal (B x) * (fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          chi ℝ (projectSet π T) x * chi ℝ T s) =
        (fourierCoeff (fun g => signVal (A g)) T ^ 2 * chi ℝ T s) *
          (signVal (B x) * chi ℝ (projectSet π T) x) := by ring
  simp_rw [hterm, ← mul_expect]
  change (fourierCoeff (fun g => signVal (A g)) T ^ 2 * chi ℝ T s) *
      fourierCoeff (fun f => signVal (B f)) (projectSet π T) = _
  ring

/-- Product-over-coordinates expectation lemma: for a family `F : Fin k → α → ℝ`,
`𝔼 x : Fin k → α, ∏ i ∈ S, F i (x i) = ∏ i ∈ S, 𝔼 a : α, F i a`. -/
private theorem expect_prod_pi {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    (S : Finset (Fin k)) (F : Fin k → α → ℝ) :
    (𝔼 x : Fin k → α, ∏ i ∈ S, F i (x i)) = ∏ i ∈ S, 𝔼 a : α, F i a := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hrewrite : (∑ x : Fin k → α, ∏ i ∈ S, F i (x i)) =
      ∑ x : Fin k → α, ∏ i : Fin k, (if i ∈ S then F i (x i) else 1) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.prod_filter]; simp
  rw [hrewrite, ← Fintype.prod_sum (fun i a => if i ∈ S then F i a else (1 : ℝ))]
  have hsplit : (∏ i : Fin k, ∑ a : α, if i ∈ S then F i a else (1 : ℝ)) /
      (Fintype.card α : ℝ) ^ k =
      ∏ i : Fin k, (∑ a : α, if i ∈ S then F i a else (1 : ℝ)) / (Fintype.card α : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsplit, ← Finset.prod_subset (Finset.subset_univ S)]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [hi, Fintype.expect_eq_sum_div_card]
  · intro i _ hi
    simp [hi]

/-- Exponential inequality from Håstad eq. (4.15)–(4.16): for `0 ≤ m < 1`, `1 ≤ k`, and `1 ≤ x`,
`m ^ (2 * x / k) ≤ k / (2 * e * (1 - m) * x)`. -/
private theorem rpow_le_div_exp {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) {k x : ℕ}
    (hk : 1 ≤ k) (hx : 1 ≤ x) :
    m ^ ((2 : ℝ) * (x : ℝ) / (k : ℝ)) ≤
      (k : ℝ) / (2 * Real.exp 1 * (1 - m) * (x : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have h1m_pos : (0 : ℝ) < 1 - m := sub_pos.2 hm1
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  let t : ℝ := 2 * (x : ℝ) * (1 - m) / (k : ℝ)
  have ht_pos : 0 < t := by positivity
  have h1 : m ^ ((2 : ℝ) * (x : ℝ) / (k : ℝ)) ≤ Real.exp (-t) := by
    have hm_exp : m ≤ Real.exp (m - 1) := by linarith [Real.add_one_le_exp (m - 1)]
    have hpow : m ^ ((2 : ℝ) * (x : ℝ) / (k : ℝ)) ≤
        (Real.exp (m - 1)) ^ ((2 : ℝ) * (x : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow hm0 hm_exp (by positivity)
    rw [← Real.exp_mul] at hpow
    have harg : (m - 1) * (2 * (x : ℝ) / (k : ℝ)) = -t := by dsimp only [t]; ring
    rwa [harg] at hpow
  have h2 : Real.exp (-t) ≤ 1 / (Real.exp 1 * t) := by
    have hle : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    have hmul : Real.exp 1 * t ≤ Real.exp t := by
      calc Real.exp 1 * t ≤ Real.exp 1 * Real.exp (t - 1) :=
            mul_le_mul_of_nonneg_left hle hexp_pos.le
        _ = Real.exp (1 + (t - 1)) := (Real.exp_add _ _).symm
        _ = Real.exp t := by ring_nf
    rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_one (Real.exp_pos t)]
    exact hmul
  have h3 : 1 / (Real.exp 1 * t) = (k : ℝ) / (2 * Real.exp 1 * (1 - m) * (x : ℝ)) := by
    dsimp only [t]; field_simp
  linarith

/-- Single-edge Fourier bound for Test $T_{P, D}$: for any folded (odd) right table `B`,
`|liftedTestProb π P D B A - randomSatProb P| ≤
  2 ^ k * ∑ T, |fourierCoeff F_B (projectSet π T)| * fourierCoeff F_A T ^ 2 * m_D ^ (|T| / k)`. -/
theorem abs_liftedTestProb_sub_randomSatProb_le {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {k : ℕ} (hk : 1 ≤ k)
    (π : β → γ) (P : (Fin k → Bool) → Bool) (D : PMF (Fin k → Bool))
    {B : (γ → Bool) → Bool} (hB : IsOdd B) (A : (β → Bool) → Bool) :
    |liftedTestProb π P D B A - randomSatProb P| ≤
      (2 : ℝ) ^ k * ∑ T : Finset β,
        |fourierCoeff (fun f => signVal (B f)) (projectSet π T)| *
          fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          (maxNonTrivialBias D) ^ ((#T : ℝ) / (k : ℝ)) := by
  let pR : (Fin k → Bool) → ℝ := fun w => bitVal ℝ (P w)
  let mD : ℝ := maxNonTrivialBias D
  have hmD0 : 0 ≤ mD := maxNonTrivialBias_nonneg D
  have hmD1 : mD ≤ 1 := maxNonTrivialBias_le_one D
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- Expand `pR` in the Walsh–Fourier basis and isolate `S = ∅` (`fourierCoeff pR ∅ = randomSatProb
  -- P`).
  have hexpand : liftedTestProb π P D B A =
      ∑ S : Finset (Fin k), fourierCoeff pR S *
        (∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
          𝔼 x : Fin k → γ → Bool, 𝔼 y : Fin k → β → Bool,
            ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
              signVal (A ((x i ∘ π) + y i + fun j => μ j i)))) := by
    unfold liftedTestProb
    have hpt (x : Fin k → γ → Bool) (y : Fin k → β → Bool) (μ : β → Fin k → Bool) :
        bitVal ℝ (P fun i => B (x i) ^^ A (y i) ^^ A ((x i ∘ π) + y i + fun j => μ j i)) =
          ∑ S : Finset (Fin k), fourierCoeff pR S *
            ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
              signVal (A ((x i ∘ π) + y i + fun j => μ j i))) := by
      change pR _ = _
      rw [← sum_fourierCoeff_mul_chi pR]
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      rw [chi_eq_prod_signVal]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases B (x i) <;> cases A (y i) <;> cases A ((x i ∘ π) + y i + fun j => μ j i) <;>
        simp [signVal]
    simp_rw [hpt, Finset.mul_sum]
    have hswap1 : ∀ x : Fin k → γ → Bool,
        (𝔼 y : Fin k → β → Bool, ∑ μ : β → Fin k → Bool, ∑ S : Finset (Fin k),
          prodPmfWeight D μ * (fourierCoeff pR S *
            ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
              signVal (A ((x i ∘ π) + y i + fun j => μ j i))))) =
        ∑ S : Finset (Fin k), fourierCoeff pR S *
          ∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
            𝔼 y : Fin k → β → Bool,
              ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
                signVal (A ((x i ∘ π) + y i + fun j => μ j i))) := by
      intro x
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (β → Fin k → Bool)))]
      rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.expect_sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hpull : (fun y : Fin k → β → Bool => prodPmfWeight D μ * (fourierCoeff pR S *
          ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
            signVal (A ((x i ∘ π) + y i + fun j => μ j i))))) =
          fun y => (fourierCoeff pR S * prodPmfWeight D μ) *
            ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
              signVal (A ((x i ∘ π) + y i + fun j => μ j i))) := by funext y; ring
      rw [hpull, ← mul_expect, mul_assoc]
    simp_rw [hswap1]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_expect, Finset.expect_sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← mul_expect]
  have hS0 : fourierCoeff pR ∅ * (∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
      𝔼 x : Fin k → γ → Bool, 𝔼 y : Fin k → β → Bool,
        ∏ i ∈ (∅ : Finset (Fin k)), (signVal (B (x i)) * signVal (A (y i)) *
          signVal (A ((x i ∘ π) + y i + fun j => μ j i)))) = randomSatProb P := by
    simp only [Finset.prod_empty, Fintype.expect_const, mul_one, sum_prodPmfWeight,
      fourierCoeff_empty, pR, randomSatProb_eq_expect]
  -- Bound each nonempty character term `S ≠ ∅`.
  let termVal (T : Finset β) : ℝ :=
    |fourierCoeff (fun f => signVal (B f)) (projectSet π T)| *
      fourierCoeff (fun g => signVal (A g)) T ^ 2 *
      mD ^ ((#T : ℝ) / (k : ℝ))
  let singleEdgeVal : ℝ := ∑ T : Finset β, termVal T
  have hsingle_nonneg : 0 ≤ singleEdgeVal :=
    Finset.sum_nonneg fun T _ => by positivity
  have hsingle_le_one : singleEdgeVal ≤ 1 := by
    calc singleEdgeVal
        ≤ ∑ T : Finset β, fourierCoeff (fun g => signVal (A g)) T ^ 2 := by
          refine Finset.sum_le_sum fun T _ => ?_
          have h1 := abs_fourierCoeff_signVal_le_one B (projectSet π T)
          have h2 : mD ^ ((#T : ℝ) / (k : ℝ)) ≤ 1 := Real.rpow_le_one hmD0 hmD1 (by positivity)
          have h3 : 0 ≤ fourierCoeff (fun g => signVal (A g)) T ^ 2 := sq_nonneg _
          calc termVal T
              ≤ (1 * fourierCoeff (fun g => signVal (A g)) T ^ 2) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (by positivity) (by positivity)
            _ = fourierCoeff (fun g => signVal (A g)) T ^ 2 := by ring
      _ = 1 := sum_fourierCoeff_sq_signVal A
  have hchar_bound : ∀ S : Finset (Fin k), S ≠ ∅ →
      |∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
        𝔼 x : Fin k → γ → Bool, 𝔼 y : Fin k → β → Bool,
          ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
            signVal (A ((x i ∘ π) + y i + fun j => μ j i)))| ≤ singleEdgeVal := by
    intro S hS
    -- Factor the `(x, y)` expectation across `i ∈ S` and apply `single_shift_corr_eq`.
    have hfactor (μ : β → Fin k → Bool) :
        (𝔼 x : Fin k → γ → Bool, 𝔼 y : Fin k → β → Bool,
          ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
            signVal (A ((x i ∘ π) + y i + fun j => μ j i)))) =
        ∏ i ∈ S, ∑ T : Finset β,
          fourierCoeff (fun f => signVal (B f)) (projectSet π T) *
            fourierCoeff (fun g => signVal (A g)) T ^ 2 * chi ℝ T (fun j => μ j i) := by
      have hinner (x : Fin k → γ → Bool) :
          (𝔼 y : Fin k → β → Bool,
            ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
              signVal (A ((x i ∘ π) + y i + fun j => μ j i)))) =
          ∏ i ∈ S, 𝔼 y0 : β → Bool,
            signVal (B (x i)) * signVal (A y0) *
              signVal (A ((x i ∘ π) + y0 + fun j => μ j i)) :=
        expect_prod_pi S fun i y0 =>
          signVal (B (x i)) * signVal (A y0) * signVal (A ((x i ∘ π) + y0 + fun j => μ j i))
      simp_rw [hinner]
      rw [expect_prod_pi S fun i x0 =>
        𝔼 y0 : β → Bool, signVal (B x0) * signVal (A y0) *
          signVal (A ((x0 ∘ π) + y0 + fun j => μ j i))]
      refine Finset.prod_congr rfl fun i _ => single_shift_corr_eq π B A (fun j => μ j i)
    simp_rw [hfactor]
    -- Expand `∏ i ∈ S, ∑ T, ...` into a sum over tuples `T : S → Finset β`.
    have hexp_prod (μ : β → Fin k → Bool) :
        (∏ i ∈ S, ∑ T : Finset β,
          fourierCoeff (fun f => signVal (B f)) (projectSet π T) *
            fourierCoeff (fun g => signVal (A g)) T ^ 2 * chi ℝ T (fun j => μ j i)) =
        ∑ T : S → Finset β,
          (∏ i : S, fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
            fourierCoeff (fun g => signVal (A g)) (T i) ^ 2) *
          (∏ j : β, chi ℝ (S.attach.filter (fun i => j ∈ T i) |>.image Subtype.val) (μ j)) := by
      rw [← Finset.prod_coe_sort S, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      simp_rw [chi_eq_prod_signVal]
      have h1 : (∏ i : S, ∏ j ∈ T i, signVal (μ j i.1)) =
          ∏ i : S, ∏ j : β, (if j ∈ T i then signVal (μ j i.1) else 1) :=
        Finset.prod_congr rfl fun i _ => by
          rw [← Finset.prod_filter]; simp
      rw [h1, Finset.prod_comm]
      have hattach : S.attach = Finset.univ := by ext ⟨x, hx⟩; simp
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.prod_image (fun _ _ _ _ h => Subtype.ext h), Finset.prod_filter, hattach]
    simp_rw [hexp_prod, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap_mu (T : S → Finset β) :
        (∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
          ((∏ i : S, fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
            fourierCoeff (fun g => signVal (A g)) (T i) ^ 2) *
           (∏ j : β, chi ℝ ((S.attach.filter fun i => j ∈ T i).image Subtype.val) (μ j)))) =
        (∏ i : S, fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
            fourierCoeff (fun g => signVal (A g)) (T i) ^ 2) *
        (∏ j : β, ∑ w : Fin k → Bool, (D w).toReal *
          chi ℝ ((S.attach.filter fun i => j ∈ T i).image Subtype.val) w) := by
      have hre : (∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
          ((∏ i : S, fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
            fourierCoeff (fun g => signVal (A g)) (T i) ^ 2) *
           (∏ j : β, chi ℝ ((S.attach.filter fun i => j ∈ T i).image Subtype.val) (μ j)))) =
          (∏ i : S, fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
            fourierCoeff (fun g => signVal (A g)) (T i) ^ 2) *
          (∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
            ∏ j : β, chi ℝ ((S.attach.filter fun i => j ∈ T i).image Subtype.val) (μ j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by ring
      rw [hre, sum_prodPmfWeight_mul_prod]
    simp_rw [hswap_mu]
    -- Triangle inequality + bias bound `mD ^ |⋃ T i| ≤ ∏ i, mD ^ (|T i| / k)`!
    have hterm_le (T : S → Finset β) :
        |(∏ i : S, fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
            fourierCoeff (fun g => signVal (A g)) (T i) ^ 2) *
         (∏ j : β, ∑ w : Fin k → Bool, (D w).toReal *
            chi ℝ ((S.attach.filter fun i => j ∈ T i).image Subtype.val) w)| ≤
        ∏ i : S, (|fourierCoeff (fun f => signVal (B f)) (projectSet π (T i))| *
          fourierCoeff (fun g => signVal (A g)) (T i) ^ 2 *
          mD ^ ((#(T i) : ℝ) / (k : ℝ))) := by
      by_cases hEmpty : ∃ i : S, T i = ∅
      · obtain ⟨i₀, hi₀⟩ := hEmpty
        have hzero : fourierCoeff (fun f => signVal (B f)) (projectSet π (T i₀)) = 0 := by
          rw [hi₀, projectSet_empty, hB.fourierCoeff_empty]
        have hprod0 : (∏ i : S, fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
            fourierCoeff (fun g => signVal (A g)) (T i) ^ 2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hzero])
        rw [hprod0, zero_mul, abs_zero]
        exact Finset.prod_nonneg fun i _ => by positivity
      · push Not at hEmpty
        rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
        have hprod_coeff :
            (∏ i : S, |fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
                fourierCoeff (fun g => signVal (A g)) (T i) ^ 2|) =
            ∏ i : S, |fourierCoeff (fun f => signVal (B f)) (projectSet π (T i))| *
                fourierCoeff (fun g => signVal (A g)) (T i) ^ 2 :=
          Finset.prod_congr rfl fun i _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (fourierCoeff (fun g => signVal (A g)) (T i)))]
        rw [hprod_coeff]
        conv_rhs => rw [Finset.prod_mul_distrib]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => by positivity)
        -- Bound the `j`-product by `mD ^ #(⋃ i, T i) ≤ ∏ i, mD ^ (#(T i) / k)`!
        let U : Finset β := Finset.univ.biUnion T
        have hU_nonempty : U.Nonempty := by
          obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hS
          obtain ⟨j₀, hj₀⟩ := hEmpty ⟨i₀, hi₀⟩
          exact ⟨j₀, Finset.mem_biUnion.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, hj₀⟩⟩
        have hU_pos : 0 < #U := Finset.card_pos.2 hU_nonempty
        have hprod_j :
            (∏ j : β, |∑ w : Fin k → Bool, (D w).toReal *
              chi ℝ ((S.attach.filter fun i => j ∈ T i).image Subtype.val) w|) ≤
            mD ^ #U := by
          have hle_ite :
              (∏ j : β, |∑ w : Fin k → Bool, (D w).toReal *
                chi ℝ ((S.attach.filter fun i => j ∈ T i).image Subtype.val) w|) ≤
              ∏ j : β, if j ∈ U then mD else 1 := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
            by_cases hj : j ∈ U
            · simp only [hj, ↓reduceIte]
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
              have hne : ((S.attach.filter fun i => j ∈ T i).image Subtype.val) ≠ ∅ :=
                Finset.nonempty_iff_ne_empty.1 ⟨i.1, Finset.mem_image.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩, rfl⟩⟩
              exact abs_expect_chi_le_maxNonTrivialBias D hne
            · simp only [hj, ↓reduceIte]
              have hemp : ((S.attach.filter fun i => j ∈ T i).image Subtype.val) = ∅ := by
                rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
                intro i _ hmem; exact hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem⟩)
              rw [hemp]
              simp [chi_empty, sum_toReal]
          exact hle_ite.trans_eq (by rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
            mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter])
        refine hprod_j.trans ?_
        -- Compare `mD ^ #U` with `∏ i : S, mD ^ (#(T i) / k)`.
        have hsum_card : (∑ i : S, (#(T i) : ℝ) / (k : ℝ)) ≤ (#U : ℝ) := by
          rw [← Finset.sum_div, div_le_iff₀ hk_pos]
          have hle_each : ∀ i : S, (#(T i) : ℝ) ≤ (#U : ℝ) := fun i =>
            Nat.cast_le.2 (Finset.card_le_card (Finset.subset_biUnion_of_mem T (Finset.mem_univ i)))
          calc (∑ i : S, (#(T i) : ℝ))
              ≤ ∑ _i : S, (#U : ℝ) := Finset.sum_le_sum fun i _ => hle_each i
            _ = (#S : ℝ) * (#U : ℝ) := by simp
            _ ≤ (k : ℝ) * (#U : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                exact_mod_cast (show #S ≤
                  k from (Finset.card_le_univ S).trans_eq (Fintype.card_fin k))
            _ = (#U : ℝ) * (k : ℝ) := mul_comm _ _
        rcases eq_or_lt_of_le hmD0 with h0 | hpos
        · rw [← h0, zero_pow hU_pos.ne']
          obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hS
          have hTi₀ : (0 : ℝ) < (#(T ⟨i₀, hi₀⟩) : ℝ) / (k : ℝ) :=
            div_pos (Nat.cast_pos.2 (Finset.card_pos.2 (hEmpty ⟨i₀, hi₀⟩))) hk_pos
          rw [Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀⟩ : S)) (Real.zero_rpow hTi₀.ne')]
        · rw [← Real.rpow_natCast mD #U, ← Real.rpow_sum_of_pos hpos]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hmD1 hsum_card
    calc |∑ T : S → Finset β,
            (∏ i : S, fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
              fourierCoeff (fun g => signVal (A g)) (T i) ^ 2) *
            (∏ j : β, ∑ w : Fin k → Bool, (D w).toReal *
              chi ℝ ((S.attach.filter fun i => j ∈ T i).image Subtype.val) w)|
        ≤ ∑ T : S → Finset β,
            |(∏ i : S, fourierCoeff (fun f => signVal (B f)) (projectSet π (T i)) *
              fourierCoeff (fun g => signVal (A g)) (T i) ^ 2) *
            (∏ j : β, ∑ w : Fin k → Bool, (D w).toReal *
              chi ℝ ((S.attach.filter fun i => j ∈ T i).image Subtype.val) w)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T : S → Finset β, ∏ i : S, termVal (T i) :=
            Finset.sum_le_sum fun T _ => hterm_le T
      _ = ∏ _i : S, singleEdgeVal := (Fintype.prod_sum fun (_ : S) (T : Finset β) => termVal T).symm
      _ = singleEdgeVal ^ #S := by simp
      _ ≤ singleEdgeVal := by
          have hS1 : 1 ≤ #S := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS)
          simpa using pow_le_pow_of_le_one hsingle_nonneg hsingle_le_one hS1
  -- Combine all `S ≠ ∅`: `|∑_{S ≠ ∅} fourierCoeff pR S * term S| ≤ 2 ^ k * singleEdgeVal`.
  have hdiff : liftedTestProb π P D B A - randomSatProb P =
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)), fourierCoeff pR S *
        (∑ μ : β → Fin k → Bool, prodPmfWeight D μ *
          𝔼 x : Fin k → γ → Bool, 𝔼 y : Fin k → β → Bool,
            ∏ i ∈ S, (signVal (B (x i)) * signVal (A (y i)) *
              signVal (A ((x i ∘ π) + y i + fun j => μ j i)))) := by
    rw [hexpand, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k))), hS0]
    ring
  rw [hdiff]
  have hpR_bound (S : Finset (Fin k)) : |fourierCoeff pR S| ≤ 1 := by
    have hcard_abs : |(Fintype.card (Fin k → Bool) : ℝ)| = (Fintype.card (Fin k → Bool) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card, abs_div, hcard_abs]
    calc |∑ w : Fin k → Bool, pR w * chi ℝ S w| / (Fintype.card (Fin k → Bool) : ℝ)
        ≤ (∑ w : Fin k → Bool, |pR w * chi ℝ S w|) / (Fintype.card (Fin k → Bool) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
      _ = 𝔼 w : Fin k → Bool, |pR w * chi ℝ S w| := (Fintype.expect_eq_sum_div_card _).symm
      _ ≤ 𝔼 _w : Fin k → Bool, (1 : ℝ) := by
          refine Finset.expect_le_expect fun w _ => ?_
          rw [abs_mul]
          have h1 : |pR w| ≤ 1 := by dsimp only [pR]; cases P w <;> simp [bitVal]
          have h2 : |chi ℝ S w| = 1 := by
            rw [chi_eq_prod_signVal, Finset.abs_prod]
            exact Finset.prod_eq_one fun i _ => by cases w i <;> simp [signVal]
          rw [h2, mul_one]; exact h1
      _ = 1 := Fintype.expect_const (1 : ℝ)
  calc |∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)), fourierCoeff pR S * _|
      ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)), |fourierCoeff pR S| * singleEdgeVal := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hchar_bound S (Finset.ne_of_mem_erase hS)) (abs_nonneg _)
    _ ≤ ∑ _S ∈ Finset.univ.erase (∅ : Finset (Fin k)), singleEdgeVal :=
        Finset.sum_le_sum fun S _ => mul_le_of_le_one_left hsingle_nonneg (hpR_bound S)
    _ ≤ ∑ _S : Finset (Fin k), singleEdgeVal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hsingle_nonneg
    _ = (2 : ℝ) ^ k * singleEdgeVal := by
        simp [Fintype.card_finset, Fintype.card_fin]

/-- Cutoff-free spectral decoding weight `∑_{x ∈ T} fourierCoeff F_A T ^ 2 / #T` (eq. 4.15). -/
noncomputable def fullSpectralWeight {α : Type*} [Fintype α] [DecidableEq α]
    (A : (α → Bool) → Bool) (x : α) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset α => x ∈ T),
    fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T

theorem fullSpectralWeight_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (A : (α → Bool) → Bool) (x : α) : 0 ≤ fullSpectralWeight A x :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- By Parseval's identity, `fullSpectralWeight A` is a sub-probability distribution on `α`. -/
theorem sum_fullSpectralWeight_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (A : (α → Bool) → Bool) : ∑ x : α, fullSpectralWeight A x ≤ 1 := by
  simp only [fullSpectralWeight, Finset.sum_filter]
  rw [Finset.sum_comm, ← sum_fourierCoeff_sq_signVal A]
  refine Finset.sum_le_sum fun T _ => ?_
  by_cases hT0 : T = ∅
  · subst hT0; simp [sq_nonneg]
  · have hpos : (0 : ℝ) < #T := by
      exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT0)
    have hsum : (∑ x : α, if x ∈ T then fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T else 0) =
        ∑ _x ∈ T, fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T := by
      rw [← Finset.sum_filter]; simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']

/-- Single-edge eq. (4.15) bound: the `1 / |T|`-weighted Fourier overlap is bounded by the
agreement probability of the cutoff-free spectral decoding distributions. -/
private theorem sum_fourierCoeff_div_card_le_fullSpectralWeight {β γ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (π : β → γ) (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) :
    (∑ T ∈ Finset.univ.filter (fun T : Finset β => projectSet π T ≠ ∅),
      fourierCoeff (fun g => signVal (A g)) T ^ 2 *
        fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 / #T) ≤
      ∑ x : β, fullSpectralWeight A x * fullSpectralWeight B (π x) := by
  have hterm (T : Finset β) (hT : projectSet π T ≠ ∅) :
      fourierCoeff (fun g => signVal (A g)) T ^ 2 *
        fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 / #T ≤
      ∑ x : β, (if x ∈ T then fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T else 0) *
        fullSpectralWeight B (π x) := by
    let S := projectSet π T
    have hS_pos : (0 : ℝ) < #S := by
      exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)
    -- Every `y ∈ S` has a preimage `x ∈ T`, so `#{x ∈ T | π x ∈ S} ≥ #S`.
    have hcard_ge : (#S : ℝ) ≤ (#(T.filter fun x => π x ∈ S) : ℝ) := by
      have hsub : S ⊆ (T.filter fun x => π x ∈ S).image π := by
        intro y hy
        obtain ⟨x, hxT, hxy⟩ := exists_mem_of_mem_projectSet hy
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxT, hxy ▸ hy⟩, hxy⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    have hB_ge (x : β) (hx : π x ∈ S) :
        fourierCoeff (fun f => signVal (B f)) S ^ 2 / #S ≤ fullSpectralWeight B (π x) :=
      Finset.single_le_sum (f :=
        fun U : Finset γ => fourierCoeff (fun f => signVal (B f)) U ^ 2 / #U)
        (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hx⟩)
    calc fourierCoeff (fun g => signVal (A g)) T ^ 2 *
            fourierCoeff (fun f => signVal (B f)) S ^ 2 / #T
        = (#S : ℝ) * ((fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T) *
            (fourierCoeff (fun f => signVal (B f)) S ^ 2 / #S)) := by
          field_simp
      _ ≤ (#(T.filter fun x => π x ∈ S) : ℝ) *
            ((fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T) *
              (fourierCoeff (fun f => signVal (B f)) S ^ 2 / #S)) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ = ∑ _x ∈ T.filter (fun x => π x ∈ S),
            (fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T) *
              (fourierCoeff (fun f => signVal (B f)) S ^ 2 / #S) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ T.filter (fun x => π x ∈ S),
            (fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T) * fullSpectralWeight B (π x) :=
          Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (hB_ge x (Finset.mem_filter.mp hx).2) (by positivity)
      _ ≤ ∑ x ∈ T,
            (fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T) * fullSpectralWeight B (π x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg (by positivity) (fullSpectralWeight_nonneg B _)
      _ = ∑ x : β, (if x ∈ T then fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T else 0) *
            fullSpectralWeight B (π x) := by
          simp_rw [ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
  calc (∑ T ∈ Finset.univ.filter (fun T : Finset β => projectSet π T ≠ ∅),
          fourierCoeff (fun g => signVal (A g)) T ^ 2 *
            fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 / #T)
      ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset β => projectSet π T ≠ ∅),
          ∑ x : β, (if x ∈ T then fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T else 0) *
            fullSpectralWeight B (π x) :=
        Finset.sum_le_sum fun T hT => hterm T (Finset.mem_filter.mp hT).2
    _ ≤ ∑ T : Finset β,
          ∑ x : β, (if x ∈ T then fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T else 0) *
            fullSpectralWeight B (π x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> positivity)
            (fullSpectralWeight_nonneg B _)
    _ = ∑ x : β, fullSpectralWeight A x * fullSpectralWeight B (π x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        simp only [fullSpectralWeight, Finset.sum_filter]

/-- **Lemma 4.6 (Soundness of Test $T_{P, D}$)**: if the verifier in Test $T_{P, D}$ on a Label
Cover instance `g` (with `g.edges ≠ []`, folded right tables `B`, and distribution `D` with
$m_D < 1$) accepts with probability at least $r(P) + \varepsilon$ ($\varepsilon > 0$), then
there exists a labeling `(ℓ, r)` satisfying at least a fraction
$\frac{2 e (1 - m_D)}{\max(1, k) \cdot 4^k} \varepsilon^2$ of the edges of `g`. -/
theorem lemma_4_6 {β γ : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    [Fintype γ] [DecidableEq γ] [Nonempty γ] {k : ℕ}
    {g : Graph (β → γ)} (hg : g.edges ≠ [])
    (P : (Fin k → Bool) → Bool) (D : PMF (Fin k → Bool))
    (hmD : maxNonTrivialBias D < 1)
    {B : ℕ → (γ → Bool) → Bool} (hB : ∀ w, IsOdd (B w)) (A : ℕ → (β → Bool) → Bool)
    {ε : ℝ} (hε : 0 < ε)
    (hacc : randomSatProb P + ε ≤ graphLiftedTestProb g P D B A) :
    ∃ (ℓ : ℕ → β) (r : ℕ → γ),
      (2 * Real.exp 1 * (1 - maxNonTrivialBias D) / ((max 1 k : ℕ) * (4 : ℝ) ^ k)) * ε ^ 2 ≤
        (∑ e : Fin g.edges.length,
          if (g.edges.get e).constraint (ℓ (g.edges.get e).src) = r (g.edges.get e).dst then (1 : ℝ)
          else 0) / g.edges.length := by
  by_cases hk0 : k = 0
  · subst hk0
    exfalso
    -- For `k = 0`, `P` is constant, so `graphLiftedTestProb = randomSatProb P`, contradicting `hε`.
    have hconst : ∀ (e : Fin g.edges.length),
        liftedTestProb (g.edges.get e).constraint P D
          (B (g.edges.get e).dst) (A (g.edges.get e).src) = randomSatProb P := by
      intro e
      unfold liftedTestProb; rw [randomSatProb_eq_expect]
      have hPe : ∀ (w : Fin 0 → Bool), P w = P Fin.elim0 := fun w =>
        congrArg P (funext fun i => i.elim0)
      simp_rw [hPe]
      have h1 : (∑ μ : β → Fin 0 → Bool, prodPmfWeight D μ * bitVal ℝ (P Fin.elim0)) =
          bitVal ℝ (P Fin.elim0) := by
        rw [← Finset.sum_mul, sum_prodPmfWeight, one_mul]
      simp_rw [h1, Fintype.expect_const]
    have hne : (Finset.univ : Finset (Fin g.edges.length)).Nonempty :=
      Finset.univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
    have hgp : graphLiftedTestProb g P D B A = randomSatProb P := by
      unfold graphLiftedTestProb
      simp_rw [hconst]
      exact Finset.expect_const hne _
    linarith
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hmaxk : max 1 k = k := max_eq_right hk1
    rw [hmaxk]
    have hm_pos : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hg)
    have hne : (Finset.univ : Finset (Fin g.edges.length)).Nonempty :=
      Finset.univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
    let mD := maxNonTrivialBias D
    have hmD0 : 0 ≤ mD := maxNonTrivialBias_nonneg D
    -- Step 1: Average the single-edge Fourier bound over `e ∈ g.edges`.
    let X (e : Fin g.edges.length) : ℝ :=
      ∑ T : Finset β,
        |fourierCoeff (fun f => signVal (B (g.edges.get e).dst f))
            (projectSet (g.edges.get e).constraint T)| *
          fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T ^ 2 *
          mD ^ ((#T : ℝ) / (k : ℝ))
    have havg : ε / (2 : ℝ) ^ k ≤ 𝔼 e : Fin g.edges.length, X e := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), mul_comm, mul_expect]
      have hdiff : ε ≤ 𝔼 e : Fin g.edges.length,
          (liftedTestProb (g.edges.get e).constraint P D
            (B (g.edges.get e).dst) (A (g.edges.get e).src) - randomSatProb P) := by
        rw [Finset.expect_sub_distrib, Finset.expect_const hne]
        unfold graphLiftedTestProb at hacc
        exact le_sub_iff_add_le'.mpr hacc
      exact hdiff.trans (Finset.expect_le_expect fun e _ =>
        (le_abs_self _).trans (abs_liftedTestProb_sub_randomSatProb_le hk1 _ P D
          (hB (g.edges.get e).dst) (A (g.edges.get e).src)))
    -- Step 2: Jensen (`(𝔼 X)^2 ≤ 𝔼 (X^2)`) + Cauchy–Schwarz on each edge!
    have hsq_edge (e : Fin g.edges.length) :
        X e ^ 2 ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset β =>
            projectSet (g.edges.get e).constraint T ≠ ∅),
          fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T ^ 2 *
            fourierCoeff (fun f => signVal (B (g.edges.get e).dst f))
              (projectSet (g.edges.get e).constraint T) ^ 2 *
            mD ^ ((2 : ℝ) * (#T : ℝ) / (k : ℝ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset β))
        (fun T => fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T)
        (fun T => fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T *
          |fourierCoeff (fun f => signVal (B (g.edges.get e).dst f))
            (projectSet (g.edges.get e).constraint T)| * mD ^ ((#T : ℝ) / (k : ℝ)))
      rw [sum_fourierCoeff_sq_signVal, one_mul] at hcs
      have hX_eq : X e = ∑ T : Finset β,
          fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T *
          (fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T *
            |fourierCoeff (fun f => signVal (B (g.edges.get e).dst f))
              (projectSet (g.edges.get e).constraint T)| * mD ^ ((#T : ℝ) / (k : ℝ))) :=
        Finset.sum_congr rfl fun T _ => by ring
      rw [hX_eq]
      refine hcs.trans_eq ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs with hneP
      · have hrpow2 : (mD ^ ((#T : ℝ) / (k : ℝ))) ^ 2 = mD ^ ((2 : ℝ) * (#T : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hmD0]
          congr 1; push_cast; ring
        calc (fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T *
              |fourierCoeff (fun f => signVal (B (g.edges.get e).dst f))
                (projectSet (g.edges.get e).constraint T)| *
              mD ^ ((#T : ℝ) / (k : ℝ))) ^ 2
            = fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T ^ 2 *
              |fourierCoeff (fun f => signVal (B (g.edges.get e).dst f))
                (projectSet (g.edges.get e).constraint T)| ^ 2 *
              (mD ^ ((#T : ℝ) / (k : ℝ))) ^ 2 := by ring
          _ = _ := by rw [sq_abs, hrpow2]
      · push Not at hneP
        rw [hneP, (hB (g.edges.get e).dst).fourierCoeff_empty]
        simp
    -- Step 3: Apply `rpow_le_div_exp` and `sum_fourierCoeff_div_card_le_fullSpectralWeight`!
    have hcoeff_pos : 0 < 2 * Real.exp 1 * (1 - mD) / (k : ℝ) := by
      have : 0 < 1 - mD := sub_pos.2 hmD
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have : 0 < Real.exp 1 := Real.exp_pos 1
      positivity
    have hspec_edge (e : Fin g.edges.length) :
        (2 * Real.exp 1 * (1 - mD) / (k : ℝ)) * X e ^ 2 ≤
          ∑ x : β, fullSpectralWeight (A (g.edges.get e).src) x *
            fullSpectralWeight (B (g.edges.get e).dst) ((g.edges.get e).constraint x) := by
      refine (mul_le_mul_of_nonneg_left (hsq_edge e) hcoeff_pos.le).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun T hT => ?_).trans
        (sum_fourierCoeff_div_card_le_fullSpectralWeight _ _ _)
      have hneP : projectSet (g.edges.get e).constraint T ≠ ∅ := (Finset.mem_filter.mp hT).2
      have hT_pos : 1 ≤ #T := by
        have hTne : T ≠ ∅ := fun h0 => hneP (by rw [h0, projectSet_empty])
        exact Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hTne)
      have hrpow := rpow_le_div_exp hmD0 hmD hk1 hT_pos
      have hprod_le : (2 * Real.exp 1 * (1 - mD) / (k : ℝ)) *
          mD ^ ((2 : ℝ) * (#T : ℝ) / (k : ℝ)) ≤ 1 / (#T : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hrpow hcoeff_pos.le
        refine h1.trans_eq ?_
        have h1m : 1 - mD ≠ 0 := (sub_pos.2 hmD).ne'
        have hk0' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0
        have hexp0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hT0' : (#T : ℝ) ≠ 0 := by exact_mod_cast (by omega : #T ≠ 0)
        field_simp
      calc (2 * Real.exp 1 * (1 - mD) / (k : ℝ)) *
            (fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T ^ 2 *
              fourierCoeff (fun f => signVal (B (g.edges.get e).dst f))
                (projectSet (g.edges.get e).constraint T) ^ 2 *
              mD ^ ((2 : ℝ) * (#T : ℝ) / (k : ℝ)))
          = (fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T ^ 2 *
              fourierCoeff (fun f => signVal (B (g.edges.get e).dst f))
                (projectSet (g.edges.get e).constraint T) ^ 2) *
            ((2 * Real.exp 1 * (1 - mD) / (k : ℝ)) * mD ^ ((2 : ℝ) * (#T : ℝ) / (k : ℝ))) := by ring
        _ ≤ (fourierCoeff (fun g' => signVal (A (g.edges.get e).src g')) T ^ 2 *
              fourierCoeff (fun f => signVal (B (g.edges.get e).dst f))
                (projectSet (g.edges.get e).constraint T) ^ 2) * (1 / (#T : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = _ := by ring
    -- Step 4: Decode `(ℓ, r)` from `fullSpectralWeight` via `exists_choice_sum_le`!
    obtain ⟨ℓ, hℓ⟩ := Finset.exists_choice_sum_le
      (fun e : Fin g.edges.length => (g.edges.get e).src)
      (fun e x => fullSpectralWeight (B (g.edges.get e).dst) ((g.edges.get e).constraint x))
      (fun e x => fullSpectralWeight_nonneg _ _)
      (fun u x => fullSpectralWeight (A u) x)
      (fun u x => fullSpectralWeight_nonneg _ _)
      (fun u => sum_fullSpectralWeight_le_one (A u))
    obtain ⟨r, hr⟩ := Finset.exists_choice_sum_le
      (fun e : Fin g.edges.length => (g.edges.get e).dst)
      (fun e y => if (g.edges.get e).constraint (ℓ (g.edges.get e).src) = y then (1 : ℝ) else 0)
      (fun e y => by split_ifs <;> positivity)
      (fun w y => fullSpectralWeight (B w) y)
      (fun w y => fullSpectralWeight_nonneg _ _)
      (fun w => sum_fullSpectralWeight_le_one (B w))
    refine ⟨ℓ, r, ?_⟩
    have hdec : (∑ e : Fin g.edges.length, ∑ x : β,
        fullSpectralWeight (A (g.edges.get e).src) x *
          fullSpectralWeight (B (g.edges.get e).dst) ((g.edges.get e).constraint x)) ≤
        ∑ e : Fin g.edges.length,
          if (g.edges.get e).constraint (ℓ (g.edges.get e).src) = r (g.edges.get e).dst then (1 : ℝ)
          else 0 := by
      refine hℓ.trans (le_trans ?_ hr)
      refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
      simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    have hjensen : (ε / (2 : ℝ) ^ k) ^ 2 ≤ 𝔼 e : Fin g.edges.length, X e ^ 2 :=
      (pow_le_pow_left₀ (by positivity) havg 2).trans (Finset.sq_expect_le_expect_sq _ _)
    have h4pow : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    calc (2 * Real.exp 1 * (1 - mD) / ((k : ℝ) * (4 : ℝ) ^ k)) * ε ^ 2
        = (2 * Real.exp 1 * (1 - mD) / (k : ℝ)) * (ε / (2 : ℝ) ^ k) ^ 2 := by
          rw [div_pow, h4pow]; ring
      _ ≤ (2 * Real.exp 1 * (1 - mD) / (k : ℝ)) * 𝔼 e : Fin g.edges.length, X e ^ 2 :=
          mul_le_mul_of_nonneg_left hjensen hcoeff_pos.le
      _ = 𝔼 e : Fin g.edges.length, (2 * Real.exp 1 * (1 - mD) / (k : ℝ)) * X e ^ 2 := by
          rw [mul_expect]
      _ ≤ 𝔼 e : Fin g.edges.length, ∑ x : β,
            fullSpectralWeight (A (g.edges.get e).src) x *
              fullSpectralWeight (B (g.edges.get e).dst) ((g.edges.get e).constraint x) :=
          Finset.expect_le_expect fun e _ => hspec_edge e
      _ ≤ (∑ e : Fin g.edges.length,
            if (g.edges.get e).constraint (ℓ (g.edges.get e).src) =
              r (g.edges.get e).dst then (1 : ℝ)
            else 0) / g.edges.length := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
          exact div_le_div_of_nonneg_right hdec hm_pos.le

/-! ### Part 4: Unweighted folded Long Code polytime reduction to `GapMaxPred (liftPred P)` -/

/-- Explicit finite enumeration tables for the unweighted folded Long Code reduction to
`GapMaxPred (liftPred P)` using finite sample space `Ω`. -/
structure LiftedTables (β γ Ω : Type) (k : ℕ) where
  /-- Designated right-label coordinate around which right Long Code tables are folded. -/
  pivot : γ
  /-- Variable indexer for right Long Code queries `γ → Bool`. -/
  rightIdx : (γ → Bool) → ℕ
  /-- Variable indexer for left Long Code queries `β → Bool`. -/
  leftIdx : (β → Bool) → ℕ
  /-- Complete duplicate-free enumeration of `k`-tuples of right queries `Fin k → γ → Bool`. -/
  rightTuples : List (Fin k → γ → Bool)
  /-- Complete duplicate-free enumeration of `k`-tuples of left queries `Fin k → β → Bool`. -/
  leftTuples : List (Fin k → β → Bool)
  /-- Complete duplicate-free enumeration of sample configurations `β → Ω`. -/
  sampleConfigs : List (β → Ω)

/-- Validity of `LiftedTables`: injective indexers and complete duplicate-free enumerations. -/
structure LiftedTables.Valid {β γ Ω : Type} {k : ℕ} (T : LiftedTables β γ Ω k) : Prop where
  /-- Distinct right queries get distinct indices. -/
  rightIdx_injective : Function.Injective T.rightIdx
  /-- Distinct left queries get distinct indices. -/
  leftIdx_injective : Function.Injective T.leftIdx
  /-- Right query tuples are duplicate-free. -/
  rightTuples_nodup : T.rightTuples.Nodup
  /-- Every right query tuple appears. -/
  mem_rightTuples : ∀ f, f ∈ T.rightTuples
  /-- Left query tuples are duplicate-free. -/
  leftTuples_nodup : T.leftTuples.Nodup
  /-- Every left query tuple appears. -/
  mem_leftTuples : ∀ g, g ∈ T.leftTuples
  /-- Sample configurations are duplicate-free. -/
  sampleConfigs_nodup : T.sampleConfigs.Nodup
  /-- Every sample configuration appears. -/
  mem_sampleConfigs : ∀ ω, ω ∈ T.sampleConfigs

/-- Canonical `LiftedTables` constructed from `Fintype` instances. -/
noncomputable def LiftedTables.ofFintype {β γ Ω : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype Ω] (k : ℕ) (y₀ : γ) :
    LiftedTables β γ Ω k where
  pivot := y₀
  rightIdx f := (Fintype.equivFin (γ → Bool) f).val
  leftIdx g := (Fintype.equivFin (β → Bool) g).val
  rightTuples := (Finset.univ : Finset (Fin k → γ → Bool)).toList
  leftTuples := (Finset.univ : Finset (Fin k → β → Bool)).toList
  sampleConfigs := (Finset.univ : Finset (β → Ω)).toList

theorem LiftedTables.valid_ofFintype {β γ Ω : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype Ω] (k : ℕ) (y₀ : γ) :
    (LiftedTables.ofFintype (β := β) (Ω := Ω) k y₀).Valid where
  rightIdx_injective := Fin.val_injective.comp (Fintype.equivFin (γ → Bool)).injective
  leftIdx_injective := Fin.val_injective.comp (Fintype.equivFin (β → Bool)).injective
  rightTuples_nodup := Finset.nodup_toList _
  mem_rightTuples _ := Finset.mem_toList.2 (Finset.mem_univ _)
  leftTuples_nodup := Finset.nodup_toList _
  mem_leftTuples _ := Finset.mem_toList.2 (Finset.mem_univ _)
  sampleConfigs_nodup := Finset.nodup_toList _
  mem_sampleConfigs _ := Finset.mem_toList.2 (Finset.mem_univ _)

/-- Emit all `3k`-literal clauses of Test $T_{P, D}$ for a single Label Cover edge `d`. -/
@[expose] def liftedEdgeClauses {β γ Ω : Type} {k : ℕ}
    (T : LiftedTables β γ Ω k) (sample : Ω → Fin k → Bool) (d : Edge (β → γ)) : LitCSP :=
  T.rightTuples.flatMap fun f =>
    T.leftTuples.flatMap fun g =>
      T.sampleConfigs.map fun ω =>
        (List.finRange k).flatMap fun i =>
          [(rightVar d.dst (T.rightIdx (foldArg T.pivot (f i))), !(f i T.pivot)),
           (leftVar d.src (T.leftIdx (g i)), true),
           (leftVar d.src (T.leftIdx ((f i ∘ d.constraint) + g i + fun j => sample (ω j) i)), true)]

/-- Unweighted folded Long Code reduction from Label Cover `Graph (β → γ)` to `LitCSP` for
`liftPred P`. Edgeless graphs map to `[]` (`optVal = 1`). -/
@[expose] def liftedReduce {β γ Ω : Type} {k : ℕ}
    (T : LiftedTables β γ Ω k) (sample : Ω → Fin k → Bool) (g : Graph (β → γ)) : LitCSP :=
  g.edges.flatMap (liftedEdgeClauses T sample)

/-- Every clause emitted by `liftedReduce` has length `3 * k`. -/
theorem length_clauses_liftedReduce {β γ Ω : Type} {k : ℕ}
    (T : LiftedTables β γ Ω k) (sample : Ω → Fin k → Bool) (g : Graph (β → γ)) :
    ∀ cl ∈ liftedReduce T sample g, cl.length = 3 * k := by
  intro cl hcl
  obtain ⟨d, _, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨f, _, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨g', _, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hcl
  simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- Decode folded right Long Code tables from an assignment `σ : ℕ → Bool`. -/
@[expose] def decodeLiftedRight {β γ Ω : Type} {k : ℕ} (T : LiftedTables β γ Ω k)
    (σ : ℕ → Bool) (w : ℕ) : (γ → Bool) → Bool :=
  BitString.foldTable T.pivot fun f => σ (rightVar w (T.rightIdx f))

/-- Decode left Long Code tables from an assignment `σ : ℕ → Bool`. -/
@[expose] def decodeLiftedLeft {β γ Ω : Type} {k : ℕ} (T : LiftedTables β γ Ω k)
    (σ : ℕ → Bool) (u : ℕ) : (β → Bool) → Bool :=
  fun g => σ (leftVar u (T.leftIdx g))

theorem isOdd_decodeLiftedRight {β γ Ω : Type} {k : ℕ} (T : LiftedTables β γ Ω k)
    (σ : ℕ → Bool) (w : ℕ) : IsOdd (decodeLiftedRight T σ w) :=
  isOdd_foldTable T.pivot _

/-- Encode folded right tables `B` and left tables `A` into a single assignment `ℕ → Bool`. -/
private noncomputable def encodeLiftedTables {β γ Ω : Type} {k : ℕ} (T : LiftedTables β γ Ω k)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) (v : ℕ) : Bool :=
  if v % 2 = 0 then
    let p := Nat.unpair (v / 2)
    B p.1 (Function.invFun T.rightIdx p.2)
  else
    let p := Nat.unpair (v / 2)
    A p.1 (Function.invFun T.leftIdx p.2)

private theorem decodeLiftedRight_encode {β γ Ω : Type} {k : ℕ} {T : LiftedTables β γ Ω k}
    (hT : T.Valid) {B : ℕ → (γ → Bool) → Bool} (hB : ∀ w, IsOdd (B w))
    (A : ℕ → (β → Bool) → Bool) (w : ℕ) :
    decodeLiftedRight T (encodeLiftedTables T B A) w = B w := by
  have hraw : (fun f => encodeLiftedTables T B A (rightVar w (T.rightIdx f))) = B w := by
    funext f
    simp only [encodeLiftedTables, rightVar, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by norm_num : 0 < 2), Nat.unpair_pair,
      Function.leftInverse_invFun hT.rightIdx_injective f]
  simpa only [decodeLiftedRight, hraw] using (hB w).foldTable_eq T.pivot

private theorem decodeLiftedLeft_encode {β γ Ω : Type} {k : ℕ} {T : LiftedTables β γ Ω k}
    (hT : T.Valid) (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) (u : ℕ) :
    decodeLiftedLeft T (encodeLiftedTables T B A) u = A u := by
  funext g
  have hmod : (2 * Nat.pair u (T.leftIdx g) + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * Nat.pair u (T.leftIdx g) + 1) / 2 = Nat.pair u (T.leftIdx g) := by omega
  simp only [decodeLiftedLeft, encodeLiftedTables, leftVar, hmod, ↓reduceIte, hdiv, Nat.unpair_pair,
    Function.leftInverse_invFun hT.leftIdx_injective g]

private theorem getD_triple_flatMap {α : Type*} {k : ℕ} (F : Fin k → α × α × α) (j : Fin k)
    (d₀ : α) :
    let L := (List.finRange k).flatMap fun i => [(F i).1, (F i).2.1, (F i).2.2]
    L.getD (3 * j.1) d₀ = (F j).1 ∧
    L.getD (3 * j.1 + 1) d₀ = (F j).2.1 ∧
    L.getD (3 * j.1 + 2) d₀ = (F j).2.2 := by
  induction k with
  | zero => exact j.elim0
  | succ n ih =>
    dsimp only
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun r' => ?_) j
    · simp
    · have h := ih (fun i => F i.succ) r'
      simp only [Fin.val_succ] at h ⊢
      have h0 : 3 * (r'.1 + 1) = 3 * r'.1 + 1 + 1 + 1 := by omega
      rw [h0]
      have h1 : 3 * r'.1 + 1 + 1 + 1 + 1 = (3 * r'.1 + 1) + 1 + 1 + 1 := by omega
      have h2 : 3 * r'.1 + 1 + 1 + 1 + 2 = (3 * r'.1 + 2) + 1 + 1 + 1 := by omega
      rw [h1, h2]
      simpa using h

/-- Exact evaluation of a single emitted `3k`-literal clause under `liftPred P`. -/
private theorem eval_liftedClause_eq {β γ Ω : Type} {k : ℕ}
    (T : LiftedTables β γ Ω k) (sample : Ω → Fin k → Bool)
    (P : (Fin k → Bool) → Bool) (σ : ℕ → Bool) (d : Edge (β → γ))
    (f : Fin k → γ → Bool) (g' : Fin k → β → Bool) (ω : β → Ω) :
    predClauseEval (liftPred P) σ
      ((List.finRange k).flatMap fun i =>
        [(rightVar d.dst (T.rightIdx (foldArg T.pivot (f i))), !(f i T.pivot)),
         (leftVar d.src (T.leftIdx (g' i)), true),
         (leftVar d.src (T.leftIdx ((f i ∘ d.constraint) + g' i +
           fun j => sample (ω j) i)), true)]) =
      P fun i =>
        decodeLiftedRight T σ d.dst (f i) ^^
        decodeLiftedLeft T σ d.src (g' i) ^^
        decodeLiftedLeft T σ d.src ((f i ∘ d.constraint) + g' i + fun j => sample (ω j) i) := by
  simp only [predClauseEval_eq, liftPred_eq]
  congr 1; funext i
  obtain ⟨h0, h1, h2⟩ := getD_triple_flatMap (fun i : Fin k =>
    ((rightVar d.dst (T.rightIdx (foldArg T.pivot (f i))), !(f i T.pivot)),
     (leftVar d.src (T.leftIdx (g' i)), true),
     (leftVar d.src (T.leftIdx ((f i ∘ d.constraint) + g' i + fun j => sample (ω j) i)), true)))
    i (0, true)
  rw [h0, h1, h2]
  simp only [Literal.eval_mk, decodeLiftedRight, decodeLiftedLeft, foldTable, foldArg]
  cases f i T.pivot <;> simp

private theorem length_eq_card_of_nodup_complete {α : Type*} [Fintype α]
    {l : List α} (hnd : l.Nodup) (hmem : ∀ a, a ∈ l) : l.length = Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext a; simp [hmem]

private theorem sum_map_eq_fintype_sum {α : Type*} [Fintype α]
    {l : List α} (hnd : l.Nodup) (hmem : ∀ a, a ∈ l) (F : α → ℝ) :
    (l.map F).sum = ∑ a : α, F a := by
  classical
  have hto : l.toFinset = Finset.univ := by ext a; simp [hmem]
  rw [← hto, List.sum_toFinset _ hnd]

private theorem countP_eq_sum_bitVal {α : Type*} (l : List α) (Q : α → Bool) :
    (l.countP Q : ℝ) = (l.map fun a => bitVal ℝ (Q a)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ← ih]
    cases Q a <;> simp [bitVal_false, bitVal_true, add_comm]

private theorem sum_map_flatMap_real {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Exact satisfaction fraction identity for `liftedReduce`: on any graph `g` with `g.edges ≠ []`,
the fraction of clauses satisfied by `σ` equals `graphLiftedTestProb` on `(decodeLiftedRight σ,
decodeLiftedLeft σ)` under `D = (uniformOfFintype Ω).map sample`. -/
theorem countSat_div_liftedReduce_eq {β γ Ω : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype Ω] [Nonempty Ω] {k : ℕ}
    {T : LiftedTables β γ Ω k} (hT : T.Valid) (sample : Ω → Fin k → Bool)
    (P : (Fin k → Bool) → Bool) {g : Graph (β → γ)} (hg : g.edges ≠ []) (σ : ℕ → Bool) :
    ((liftedReduce T sample g).countSat (liftPred P) σ : ℝ) / (liftedReduce T sample g).length =
      graphLiftedTestProb g P ((uniformOfFintype Ω).map sample)
        (decodeLiftedRight T σ) (decodeLiftedLeft T σ) := by
  classical
  let N_e : ℕ := Fintype.card (Fin k → γ → Bool) *
    (Fintype.card (Fin k → β → Bool) * Fintype.card (β → Ω))
  have hNe_pos : 0 < N_e := by
    dsimp only [N_e]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hedge_len (d : Edge (β → γ)) : (liftedEdgeClauses T sample d).length = N_e := by
    simp only [liftedEdgeClauses, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul,
      length_eq_card_of_nodup_complete hT.rightTuples_nodup hT.mem_rightTuples,
      length_eq_card_of_nodup_complete hT.leftTuples_nodup hT.mem_leftTuples,
      length_eq_card_of_nodup_complete hT.sampleConfigs_nodup hT.mem_sampleConfigs, N_e]
  have htotal_len : (liftedReduce T sample g).length = g.edges.length * N_e := by
    simp [liftedReduce, List.length_flatMap, hedge_len, List.map_const', List.sum_replicate]
  have hedge_sat (d : Edge (β → γ)) :
      ((liftedEdgeClauses T sample d).countSat (liftPred P) σ : ℝ) =
        (N_e : ℝ) * liftedTestProb d.constraint P ((uniformOfFintype Ω).map sample)
          (decodeLiftedRight T σ d.dst) (decodeLiftedLeft T σ d.src) := by
    rw [LitCSP.countSat_eq_countP, countP_eq_sum_bitVal]
    simp only [liftedEdgeClauses, sum_map_flatMap_real]
    have hinner_map (f : Fin k → γ → Bool) (g' : Fin k → β → Bool) :
        ((T.sampleConfigs.map fun ω =>
          (List.finRange k).flatMap fun i =>
            [(rightVar d.dst (T.rightIdx (foldArg T.pivot (f i))), !(f i T.pivot)),
             (leftVar d.src (T.leftIdx (g' i)), true),
             (leftVar d.src (T.leftIdx ((f i ∘ d.constraint) + g' i +
               fun j => sample (ω j) i)), true)]).map
          fun a => bitVal ℝ (predClauseEval (liftPred P) σ a)) =
        T.sampleConfigs.map fun ω => bitVal ℝ (P fun i =>
          decodeLiftedRight T σ d.dst (f i) ^^
          decodeLiftedLeft T σ d.src (g' i) ^^
          decodeLiftedLeft T σ d.src ((f i ∘ d.constraint) + g' i + fun j => sample (ω j) i)) := by
      rw [List.map_map]
      exact List.map_congr_left fun ω _ =>
        congrArg (bitVal ℝ) (eval_liftedClause_eq T sample P σ d f g' ω)
    simp_rw [hinner_map]
    rw [sum_map_eq_fintype_sum hT.rightTuples_nodup hT.mem_rightTuples]
    simp_rw [sum_map_eq_fintype_sum hT.leftTuples_nodup hT.mem_leftTuples,
      sum_map_eq_fintype_sum hT.sampleConfigs_nodup hT.mem_sampleConfigs]
    unfold liftedTestProb
    simp_rw [sum_prodPmfWeight_uniformMap]
    simp only [Fintype.expect_eq_sum_div_card, N_e, Nat.cast_mul, ← Finset.sum_div]
    have h1 : (Fintype.card (Fin k → γ → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h2 : (Fintype.card (Fin k → β → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h3 : (Fintype.card (β → Ω) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
  have htotal_sat : ((liftedReduce T sample g).countSat (liftPred P) σ : ℝ) =
      (N_e : ℝ) * ∑ e : Fin g.edges.length,
        liftedTestProb (g.edges.get e).constraint P ((uniformOfFintype Ω).map sample)
          (decodeLiftedRight T σ (g.edges.get e).dst) (decodeLiftedLeft T σ (g.edges.get e).src)
            := by
    rw [LitCSP.countSat_eq_countP, liftedReduce, List.countP_flatMap, Nat.cast_list_sum]
    have hmap_sum : ∀ (l : List (Edge (β → γ))) (F : Edge (β → γ) → ℝ),
        (l.map F).sum = ∑ e : Fin l.length, F (l.get e) := by
      intro l F; induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.sum_cons, ih]
        change F a + _ = ∑ e : Fin (as.length + 1), F ((a :: as).get e)
        rw [Fin.sum_univ_succ]; rfl
    rw [List.map_map]
    change (g.edges.map fun d => ((liftedEdgeClauses T sample d).countSat (liftPred P) σ : ℝ)).sum =
      _
    rw [hmap_sum]; simp_rw [hedge_sat, ← Finset.mul_sum]
  rw [htotal_sat, htotal_len, graphLiftedTestProb, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hNe0 : (N_e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hNe_pos.ne'
  have hm0 : (g.edges.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hg).ne'
  rw [Nat.cast_mul g.edges.length N_e]; field_simp

/-- Polynomial-time computability of `liftedReduce` via finite template instantiation. -/
private structure LiftedLitTemplate where
  isRight : Bool
  idx : ℕ
  pol : Bool

private enc_structure encLiftedLitTemplate : LiftedLitTemplate where
  isRight : encBool, idx : encUnary, pol : encBool

private def liftedEdgeTemplates {β γ Ω : Type} {k : ℕ}
    (T : LiftedTables β γ Ω k) (sample : Ω → Fin k → Bool) (π : β → γ) :
    List (List LiftedLitTemplate) :=
  T.rightTuples.flatMap fun f => T.leftTuples.flatMap fun g => T.sampleConfigs.map fun ω =>
    (List.finRange k).flatMap fun i =>
      [⟨true, T.rightIdx (foldArg T.pivot (f i)), !(f i T.pivot)⟩,
       ⟨false, T.leftIdx (g i), true⟩,
       ⟨false, T.leftIdx ((f i ∘ π) + g i + fun j => sample (ω j) i), true⟩]

private def instantiateLiftedLit {C : Type} (d : Edge C) (t : LiftedLitTemplate) : Literal ℕ :=
  (if t.isRight then rightVar d.dst t.idx else leftVar d.src t.idx, t.pol)

private theorem liftedEdgeClauses_eq_map_templates {β γ Ω : Type} {k : ℕ}
    (T : LiftedTables β γ Ω k) (sample : Ω → Fin k → Bool) (d : Edge (β → γ)) :
    liftedEdgeClauses T sample d =
      (liftedEdgeTemplates T sample d.constraint).map (List.map (instantiateLiftedLit d)) := by
  simp only [liftedEdgeClauses, liftedEdgeTemplates, List.map_flatMap, List.map_map,
    Function.comp_def]; rfl

private theorem isPolyTime_instantiateLiftedLit {C : Type} (encC : C ↪ List Bool) :
    ComputableInPolyTime (fun p : Edge C × LiftedLitTemplate => instantiateLiftedLit p.1 p.2)
      (encPair (Edge.encoding encC) encLiftedLitTemplate) (encPair encNat encBool) := by
  have hrightVar : ComputableInPolyTime (fun p : ℕ × ℕ => rightVar p.1 p.2)
      (encPair encUnary encUnary) encNat := unary_to_binary.comp (unary_mul' (const 2) unary_pair)
  have hleftVar : ComputableInPolyTime (fun p : ℕ × ℕ => leftVar p.1 p.2)
      (encPair encUnary encUnary) encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 2) unary_pair) (const 1))
  unfold instantiateLiftedLit
  have hd := fst (Edge.encoding encC) encLiftedLitTemplate
  have ht := snd (Edge.encoding encC) encLiftedLitTemplate
  have hidx := encLiftedLitTemplate_idx_polyTime ht
  have hvar := ite (encLiftedLitTemplate_isRight_polyTime ht)
    (hrightVar.comp ((Edge.isPolyTime_dst hd).prod hidx))
    (hleftVar.comp ((Edge.isPolyTime_src hd).prod hidx))
  exact hvar.prod (encLiftedLitTemplate_pol_polyTime ht)

private theorem isPolyTime_instantiateLiftedClause {C : Type} (encC : C ↪ List Bool) :
    ComputableInPolyTime
      (fun p : Edge C × List LiftedLitTemplate => p.2.map (instantiateLiftedLit p.1))
      (encPair (Edge.encoding encC) (encList encLiftedLitTemplate)) (encClause encNat) := by
  have h1 : ComputableInPolyTime
      (fun q : (Edge C × List LiftedLitTemplate) × LiftedLitTemplate => q.1.1)
      (encPair (encPair (Edge.encoding encC) (encList encLiftedLitTemplate)) encLiftedLitTemplate)
      (Edge.encoding encC) :=
    ((fst (Edge.encoding encC) (encList encLiftedLitTemplate)).comp
      (fst (encPair (Edge.encoding encC) (encList encLiftedLitTemplate))
        encLiftedLitTemplate)).of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun q : (Edge C × List LiftedLitTemplate) × LiftedLitTemplate =>
        instantiateLiftedLit q.1.1 q.2)
      (encPair (encPair (Edge.encoding encC) (encList encLiftedLitTemplate)) encLiftedLitTemplate)
      (encPair encNat encBool) :=
    ((isPolyTime_instantiateLiftedLit encC).comp (h1.prod
      (snd (encPair (Edge.encoding encC) (encList encLiftedLitTemplate))
        encLiftedLitTemplate))).of_enc_eq fun _ => rfl
  exact mapWithInput (f := fun p t => instantiateLiftedLit p.1 t)
    (snd (Edge.encoding encC) (encList encLiftedLitTemplate)) hstep

/-- `liftedReduce T sample` is computable in polynomial time for any fixed finite `β, γ, Ω`, `k`,
tables `T`, and sampler `sample`. -/
theorem isPolyTime_liftedReduce {β γ Ω : Type} [Fintype β] [Finite γ] {k : ℕ}
    (T : LiftedTables β γ Ω k) (sample : Ω → Fin k → Bool) (encG : γ ↪ List Bool) :
    ComputableInPolyTime (liftedReduce T sample)
      (Graph.encoding (encPi encG)) encCNF := by
  have htpl : ComputableInPolyTime (liftedEdgeTemplates T sample)
      (encPi encG) (encList (encList encLiftedLitTemplate)) := .of_finite _
  have hedge : ComputableInPolyTime (liftedEdgeClauses T sample)
      (Edge.encoding (encPi encG)) encCNF := by
    have h := mapWithInput (f := fun d cl => cl.map (instantiateLiftedLit d))
      (htpl.comp (Edge.isPolyTime_constraint id'))
      (isPolyTime_instantiateLiftedClause (encPi encG))
    exact h.of_enc_eq fun d => by rw [liftedEdgeClauses_eq_map_templates]; rfl
  exact flatMapWithInput (Graph.isPolyTime_edges id') (hedge.comp (snd _ _))

/-- **Master NP-hardness theorem for 3-XOR-lifted predicates `liftPred P`**: given any predicate
`P : (Fin k → Bool) → Bool` and any nonempty finite sample space `Ω` with `sample : Ω → Fin k →
Bool`
whose pushforward `D := (uniformOfFintype Ω).map sample` satisfies `maxNonTrivialBias D < 1`,
for every `ε > 0` with `randomSatProb P + ε < ∑ y, (D y).toReal * bitVal ℝ (P y)`, the gap
problem `GapMaxPred (liftPred P) (∑ y, (D y).toReal * bitVal ℝ (P y)) (randomSatProb P + ε)`
is NP-hard! -/
theorem gapMaxPred_liftPred_npHard {k : ℕ} (P : (Fin k → Bool) → Bool)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (sample : Ω → Fin k → Bool)
    (hmD : maxNonTrivialBias ((uniformOfFintype Ω).map sample) < 1)
    {ε : ℝ} (hε : 0 < ε)
    (hgap : randomSatProb P + ε <
      ∑ w : Fin k → Bool, (((uniformOfFintype Ω).map sample) w).toReal * bitVal ℝ (P w)) :
    PromiseProblem.NPHard encCNF
      (GapMaxPred (liftPred P)
        (∑ w : Fin k → Bool, (((uniformOfFintype Ω).map sample) w).toReal * bitVal ℝ (P w))
        (randomSatProb P + ε)) := by
  classical
  let D := (uniformOfFintype Ω).map sample
  let c : ℝ := ∑ w : Fin k → Bool, (D w).toReal * bitVal ℝ (P w)
  let η : ℝ := min (1 / 2)
    (((2 * Real.exp 1 * (1 - maxNonTrivialBias D)) / ((max 1 k : ℕ) * (4 : ℝ) ^ k)) * (ε / 2) ^ 2)
  have hη_pos : 0 < η := by
    have h1m : 0 < 1 - maxNonTrivialBias D := sub_pos.2 hmD
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    have hmk : (0 : ℝ) < (max 1 k : ℕ) := Nat.cast_pos.2 (by omega)
    exact lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let baseLC : ℝ := 1 - 1 / (6000 * 2 ^ 186)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη_pos (by norm_num : baseLC < 1)
  let r : ℕ := 21 * (n + 1)
  let A_lc := Bool × (Fin 6 → Bool)
  let β := Fin r → A_lc × A_lc
  let γ := Fin r → A_lc
  have hLC_npHard : PromiseProblem.NPHard
      (Graph.encoding (encPi (encPi (encPair encBool (encPi encBool)))))
      (GapLabelCover β γ 1 η) := by
    refine (GapLabelCover_npHard_pow (by positivity : 0 < r)).mono (fun _ hg => hg) fun g hg => ?_
    have hr_div : (r : ℝ) / 21 = ((n + 1 : ℕ) : ℝ) := by push_cast [r]; ring
    rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg ⊢
    change 1 - (g.toGraph projectionEval).unsatVal ≤ baseLC ^ ((r : ℝ) / 21) ∧ _ at hg
    rw [hr_div, Real.rpow_natCast] at hg
    exact ⟨hg.1.trans <| (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_succ n)).trans hn.le, hη_lt1⟩
  let y₀ : γ := fun _ => (false, fun _ => false)
  let T : LiftedTables β γ Ω k := LiftedTables.ofFintype k y₀
  have hT : T.Valid := LiftedTables.valid_ofFintype k y₀
  refine hLC_npHard.trans ⟨liftedReduce T sample,
    isPolyTime_liftedReduce T sample (encPi (encPair encBool (encPi encBool))),
    fun g hg => ?_, fun g hg => ?_⟩
  · -- Completeness: `g ∈ (GapLabelCover β γ 1 η).yes → liftedReduce T sample g ∈ yes`!
    rw [mem_yes_GapMaxPred]
    refine ⟨length_clauses_liftedReduce T sample g, ?_⟩
    by_cases hedge : g.edges = []
    · rw [show liftedReduce T sample g = [] by simp [liftedReduce, hedge], LitCSP.optVal_nil]
      calc c = ∑ w : Fin k → Bool, (D w).toReal * bitVal ℝ (P w) := rfl
        _ ≤ ∑ w : Fin k → Bool, (D w).toReal * 1 := Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (by cases P w <;> simp [bitVal]) ENNReal.toReal_nonneg
        _ = 1 := by simp [sum_toReal]
    · rw [GapLabelCover, PromiseProblem.mem_yes_gapMax] at hg
      obtain ⟨ℓ, r_lbl, hℓr⟩ := (satisfiable_toGraph_projectionEval_iff g).1
        ((g.toGraph projectionEval).unsatVal_eq_zero_iff.1
          (le_antisymm (by linarith) (g.toGraph projectionEval).unsatVal_nonneg))
      obtain ⟨hodd, hprob⟩ := lemma_4_5 hedge P D hℓr
      let σ := encodeLiftedTables T (fun w => longCode (r_lbl w)) (fun u => longCode (ℓ u))
      have hlen_pos : 0 < (liftedReduce T sample g).length := by
        simp only [liftedReduce, liftedEdgeClauses, List.length_flatMap, List.length_map,
          List.map_const', List.sum_replicate, smul_eq_mul,
          length_eq_card_of_nodup_complete hT.rightTuples_nodup hT.mem_rightTuples,
          length_eq_card_of_nodup_complete hT.leftTuples_nodup hT.mem_leftTuples,
          length_eq_card_of_nodup_complete hT.sampleConfigs_nodup hT.mem_sampleConfigs]
        exact Nat.mul_pos (List.length_pos_of_ne_nil hedge)
          (Nat.mul_pos Fintype.card_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
      have hdecR : decodeLiftedRight T σ = fun w => longCode (r_lbl w) :=
        funext fun w => decodeLiftedRight_encode hT hodd _ w
      have hdecL : decodeLiftedLeft T σ = fun u => longCode (ℓ u) :=
        funext fun u => decodeLiftedLeft_encode hT _ _ u
      have hsat_eq := countSat_div_liftedReduce_eq hT sample P hedge σ
      rw [hdecR, hdecL, hprob] at hsat_eq
      exact hsat_eq.symm.le.trans ((liftedReduce T sample g).countSat_div_le_optVal _ hlen_pos σ)
  · -- Soundness: `g ∈ (GapLabelCover β γ 1 η).no → liftedReduce T sample g ∈ no`!
    rw [mem_no_GapMaxPred hgap]
    refine ⟨length_clauses_liftedReduce T sample g, ?_⟩
    have hedge : g.edges ≠ [] := fun hnil => by
      rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
      have hsat : (g.toGraph projectionEval).Satisfiable :=
        ⟨fun _ => ((fun _ => ((false, fun _ => false), (false, fun _ => false))), y₀),
          fun i => absurd (i.isLt.trans_eq (congrArg List.length hnil)) (Nat.not_lt_zero _)⟩
      rw [(ConstraintGraph.unsatVal_eq_zero_iff _).2 hsat] at hg; linarith
    have hlen_pos : 0 < (liftedReduce T sample g).length := by
      simp only [liftedReduce, liftedEdgeClauses, List.length_flatMap, List.length_map,
        List.map_const', List.sum_replicate, smul_eq_mul,
        length_eq_card_of_nodup_complete hT.rightTuples_nodup hT.mem_rightTuples,
        length_eq_card_of_nodup_complete hT.leftTuples_nodup hT.mem_leftTuples,
        length_eq_card_of_nodup_complete hT.sampleConfigs_nodup hT.mem_sampleConfigs]
      exact Nat.mul_pos (List.length_pos_of_ne_nil hedge)
        (Nat.mul_pos Fintype.card_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
    rw [LitCSP.optVal_le_iff _ hlen_pos]
    intro σ
    rw [countSat_div_liftedReduce_eq hT sample P hedge σ]
    by_contra hgt; push Not at hgt
    obtain ⟨ℓ, r_lbl, hval⟩ := lemma_4_6 hedge P D hmD (isOdd_decodeLiftedRight T σ)
      (decodeLiftedLeft T σ) hε hgt.le
    rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
    have hsat_le : (∑ e : Fin g.edges.length,
        if (g.edges.get e).constraint (ℓ (g.edges.get e).src) =
          r_lbl (g.edges.get e).dst then (1 : ℝ)
        else 0) / g.edges.length ≤ 1 - (g.toGraph projectionEval).unsatVal := by
      have hm_pos : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hedge)
      rw [div_le_iff₀ hm_pos]
      let τ : ℕ → β × γ := fun v => (ℓ v, r_lbl v)
      have hsum : (∑ e : Fin g.edges.length,
          if (g.edges.get e).constraint (ℓ (g.edges.get e).src) = r_lbl (g.edges.get e).dst
          then (1 : ℝ) else 0) + #((g.toGraph projectionEval).unsatEdges τ) = g.edges.length := by
        have h1 : ∑ e : Fin g.edges.length,
            ((if (g.edges.get e).constraint (ℓ (g.edges.get e).src) = r_lbl (g.edges.get e).dst
              then (1 : ℝ) else 0) +
              (if e ∈ (g.toGraph projectionEval).unsatEdges τ then 1 else 0)) =
            ∑ _ : Fin g.edges.length, (1 : ℝ) :=
          Finset.sum_congr rfl fun e _ => by
            simp only [ConstraintGraph.mem_unsatEdges, satisfies_toGraph_projectionEval_iff, τ]
            split_ifs <;> ring
        simpa only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] using h1
      have hcard := (g.toGraph projectionEval).card_mul_unsatFrac τ
      simp only [Fintype.card_fin] at hcard
      linarith [hcard ▸ mul_le_mul_of_nonneg_left ((g.toGraph projectionEval).unsatVal_le τ)
        hm_pos.le]
    have hη_le : η ≤ ((2 * Real.exp 1 * (1 - maxNonTrivialBias D)) /
        ((max 1 k : ℕ) * (4 : ℝ) ^ k)) * (ε / 2) ^ 2 := min_le_right _ _
    have hstrict : ((2 * Real.exp 1 * (1 - maxNonTrivialBias D)) /
        ((max 1 k : ℕ) * (4 : ℝ) ^ k)) * (ε / 2) ^ 2 <
        ((2 * Real.exp 1 * (1 - maxNonTrivialBias D)) /
        ((max 1 k : ℕ) * (4 : ℝ) ^ k)) * ε ^ 2 := by
      have h1m : 0 < 1 - maxNonTrivialBias D := sub_pos.2 hmD
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      have hmk : (0 : ℝ) < (max 1 k : ℕ) := Nat.cast_pos.2 (by omega)
      exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
    linarith

end Papers.toc_v009a027
