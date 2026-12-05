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

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$

This module defines the core mathematical and computational carriers for the formalization of
Johan Håstad's paper *"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"*
(`doi:10.4086/toc.2013.v009a027`, Theory of Computing 2013, `toc-v009a027`):

## Main definitions

* `Papers.toc_v009a027.Monomial`, `Papers.toc_v009a027.PolyEq`,
  `Papers.toc_v009a027.PolySystem`: dense list-of-monomials representation of multivariate
  polynomial equations $P(x) = 1$ over $\mathrm{GF}[2]$, their evaluation, degree bound,
  satisfiability, optimal satisfaction fraction, and gap promise problem `GapMaxDEq`.
* `Papers.toc_v009a027.LitCSP`, `Papers.toc_v009a027.predClauseEval`,
  `Papers.toc_v009a027.GapMaxPred`: MAX-$P$ constraint satisfaction instances on $k$-tuples of
  literals (Section 2).
* `Papers.toc_v009a027.randomSatProb`, `Papers.toc_v009a027.liftPred`: random satisfaction
  probability $r(P)$ and the 3-XOR-lifted predicate $P^L$ of arity $3k$ (Section 2).
* `Papers.toc_v009a027.IsApproxResistant`, `Papers.toc_v009a027.IsApproxResistantSat`:
  approximation resistance and approximation resistance on satisfiable instances
  (Definitions 2.3 and 2.4).
* `Papers.toc_v009a027.hastadBasePred`, `Papers.toc_v009a027.hastadPred`: the degree-$d$
  polynomial predicates $P_d$ (eq. 4.3) and $Q_d = P_d^L$ (eq. 4.2), together with the threshold
  formula `satThreshold d = 2 ^ (1 - d) - 2 ^ (1 - 2 * d)`.

## Main results

* `Papers.toc_v009a027.randomSatProb_liftPred`: $r(P^L) = r(P)$.
* `Papers.toc_v009a027.randomSatProb_hastadBasePred`: $r(P_d) = 2^{1 - d} - 2^{1 - 2d}$.
* `Papers.toc_v009a027.satThreshold_eq`: algebraic identity for $2^{1 - d} - 2^{1 - 2d}$.
-/

public section

namespace Papers.toc_v009a027

open Finset Cslib.BitString Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Threshold expression $2^{1 - d} - 2^{1 - 2d}$ -/

/-- The sharp satisfiable-instance approximation threshold $2^{1 - d} - 2^{1 - 2d}$ for degree-$d$
equations over $\mathrm{GF}[2]$ (Theorems 2.2, 4.1, 4.3). -/
@[expose] noncomputable def satThreshold (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - (d : ℤ)) - (2 : ℝ) ^ (1 - 2 * (d : ℤ))

/-- Algebraic rewriting of `satThreshold d` as `2 / 2 ^ d - 2 / 2 ^ (2 * d)`. -/
theorem satThreshold_eq (d : ℕ) :
    satThreshold d = 2 / (2 : ℝ) ^ d - 2 / (2 : ℝ) ^ (2 * d) := by
  unfold satThreshold
  rw [zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast,
    show (2 * (d : ℤ)) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

/-- `satThreshold d` as `2 * 2 ^ (-d) * (1 - 2 ^ (-d))`. -/
theorem satThreshold_eq_mul (d : ℕ) :
    satThreshold d = 2 * ((1 / 2 : ℝ) ^ d) * (1 - (1 / 2 : ℝ) ^ d) := by
  rw [satThreshold_eq, one_div, inv_pow]
  have h2 : (2 : ℝ) ^ (2 * d) = ((2 : ℝ) ^ d) ^ 2 := by rw [pow_mul', sq]
  rw [h2]
  field_simp

/-- At `d = 0`, `satThreshold 0 = 0`. -/
@[simp] theorem satThreshold_zero : satThreshold 0 = 0 := by
  simp [satThreshold_eq]

/-- At `d = 1`, `satThreshold 1 = 1 / 2`. -/
@[simp] theorem satThreshold_one : satThreshold 1 = 1 / 2 := by
  norm_num [satThreshold_eq]

/-- At `d = 2`, `satThreshold 2 = 3 / 8`. -/
@[simp] theorem satThreshold_two : satThreshold 2 = 3 / 8 := by
  norm_num [satThreshold_eq]

/-- `satThreshold d` is strictly positive for every `d ≥ 1`. -/
theorem satThreshold_pos {d : ℕ} (hd : 1 ≤ d) : 0 < satThreshold d := by
  rw [satThreshold_eq_mul]
  have h1 : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = 1 / 2 := pow_one _
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
  nlinarith

/-- `satThreshold d ≤ 1 / 2` for every `d`. -/
theorem satThreshold_le_half (d : ℕ) : satThreshold d ≤ 1 / 2 := by
  rw [satThreshold_eq_mul]
  have hsq : 0 ≤ ((1 / 2 : ℝ) ^ d - 1 / 2) ^ 2 := sq_nonneg _
  nlinarith

/-- `satThreshold d < 1` for every `d`. -/
theorem satThreshold_lt_one (d : ℕ) : satThreshold d < 1 :=
  (satThreshold_le_half d).trans_lt (by norm_num)

/-- `satThreshold` is monotone decreasing for `1 ≤ d₁ ≤ d₂`. -/
theorem satThreshold_anti {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    satThreshold d₂ ≤ satThreshold d₁ := by
  rw [satThreshold_eq_mul, satThreshold_eq_mul]
  set x : ℝ := (1 / 2 : ℝ) ^ d₁
  set y : ℝ := (1 / 2 : ℝ) ^ d₂
  have hyx : y ≤ x := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
  have hx : x ≤ 1 / 2 := by
    calc x ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd₁
      _ = 1 / 2 := pow_one _
  have hy0 : 0 ≤ y := by positivity
  nlinarith

/-- `satThreshold d ≥ (3 / 2) * 2 ^ (-d)` for every `d ≥ 2`. -/
theorem three_halves_mul_inv_two_pow_le_satThreshold {d : ℕ} (hd : 2 ≤ d) :
    (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ d ≤ satThreshold d := by
  rw [satThreshold_eq_mul]
  have hle : (1 / 2 : ℝ) ^ d ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = 1 / 4 := by norm_num
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
  nlinarith

/-! ### Dense polynomial equations over $\mathrm{GF}[2]$ (`MAX-d-EQ`) -/

/-- A multilinear monomial over $\mathrm{GF}[2]$, represented as a list of variable indices
(product of those variables; the empty list represents the constant `1`). -/
abbrev Monomial : Type := List ℕ

/-- A multivariate polynomial equation $P(x) = 1$ over $\mathrm{GF}[2]$ in dense list-of-monomials
representation (Section 1). -/
abbrev PolyEq : Type := List Monomial

/-- A system of polynomial equations over $\mathrm{GF}[2]$ (an instance of `MAX-d-EQ`). -/
abbrev PolySystem : Type := List PolyEq

/-- Standard binary encoding of a polynomial equation as a list of monomials. -/
@[expose] def encPolyEq : PolyEq ↪ List Bool :=
  encList (encList encNat)

/-- `encPolyEq` equals the nested binary list encoding `encList (encList encNat)`. -/
theorem encPolyEq_eq : encPolyEq = encList (encList encNat) := rfl

/-- Standard binary encoding of a polynomial system as a list of polynomial equations. -/
@[expose] def encPolySystem : PolySystem ↪ List Bool :=
  encList encPolyEq

/-- `encPolySystem` equals the list encoding `encList encPolyEq`. -/
theorem encPolySystem_eq : encPolySystem = encList encPolyEq := rfl

/-- Evaluate a monomial $\prod_{v \in m} \sigma(v)$ over $\mathrm{GF}[2]$. -/
@[expose] def Monomial.eval (σ : ℕ → Bool) (m : Monomial) : Bool :=
  m.all σ

/-- Monomial evaluation is `List.all` on the variable list. -/
theorem Monomial.eval_eq_all (σ : ℕ → Bool) (m : Monomial) : Monomial.eval σ m = m.all σ := rfl

@[simp] theorem Monomial.eval_nil (σ : ℕ → Bool) : Monomial.eval σ [] = true := rfl

@[simp] theorem Monomial.eval_cons (σ : ℕ → Bool) (v : ℕ) (m : Monomial) :
    Monomial.eval σ (v :: m) = (σ v && Monomial.eval σ m) := rfl

theorem Monomial.eval_append (σ : ℕ → Bool) (m₁ m₂ : Monomial) :
    Monomial.eval σ (m₁ ++ m₂) = (Monomial.eval σ m₁ && Monomial.eval σ m₂) := by
  simp [Monomial.eval]

theorem Monomial.eval_congr {m : Monomial} {σ τ : ℕ → Bool} (h : ∀ v ∈ m, σ v = τ v) :
    Monomial.eval σ m = Monomial.eval τ m := by
  induction m with
  | nil => rfl
  | cons v ms ih =>
    simp only [eval_cons, h v List.mem_cons_self,
      ih fun w hw => h w (List.mem_cons_of_mem v hw)]

/-- Evaluate a polynomial $P(\sigma) \in \mathrm{GF}[2]$; returns `true` iff the equation
$P(\sigma) = 1$ is satisfied. -/
@[expose] def PolyEq.eval (σ : ℕ → Bool) (p : PolyEq) : Bool :=
  (p.map (Monomial.eval σ)).sum

/-- Polynomial evaluation is the Boolean sum of its monomial evaluations. -/
theorem PolyEq.eval_eq_sum_map (σ : ℕ → Bool) (p : PolyEq) :
    PolyEq.eval σ p = (p.map (Monomial.eval σ)).sum := rfl

@[simp] theorem PolyEq.eval_nil (σ : ℕ → Bool) : PolyEq.eval σ [] = false := rfl

@[simp] theorem PolyEq.eval_cons (σ : ℕ → Bool) (m : Monomial) (p : PolyEq) :
    PolyEq.eval σ (m :: p) = (Monomial.eval σ m ^^ PolyEq.eval σ p) := rfl

theorem PolyEq.eval_append (σ : ℕ → Bool) (p q : PolyEq) :
    PolyEq.eval σ (p ++ q) = (PolyEq.eval σ p ^^ PolyEq.eval σ q) := by
  simp [PolyEq.eval, List.map_append, List.sum_append, Bool.add_eq_xor]

theorem PolyEq.eval_congr {p : PolyEq} {σ τ : ℕ → Bool}
    (h : ∀ m ∈ p, ∀ v ∈ m, σ v = τ v) :
    PolyEq.eval σ p = PolyEq.eval τ p := by
  induction p with
  | nil => rfl
  | cons m ps ih =>
    simp only [eval_cons, Monomial.eval_congr (h m List.mem_cons_self),
      ih fun m' hm' v hv => h m' (List.mem_cons_of_mem m hm') v hv]

/-- A polynomial equation has syntactic degree at most `d` when every monomial has length `≤ d`. -/
@[expose] def PolyEq.HasDegreeLe (d : ℕ) (p : PolyEq) : Prop :=
  ∀ m ∈ p, m.length ≤ d

/-- Characterization of `PolyEq.HasDegreeLe`. -/
theorem PolyEq.hasDegreeLe_iff {d : ℕ} {p : PolyEq} :
    p.HasDegreeLe d ↔ ∀ m ∈ p, m.length ≤ d := Iff.rfl

/-- A polynomial equation is nontrivial (individually satisfiable) if some assignment satisfies
it. -/
@[expose] def PolyEq.Nontrivial (p : PolyEq) : Prop :=
  ∃ σ : ℕ → Bool, PolyEq.eval σ p = true

/-- Every equation in the system has syntactic degree at most `d`. -/
@[expose] def PolySystem.HasDegreeLe (d : ℕ) (F : PolySystem) : Prop :=
  ∀ p ∈ F, PolyEq.HasDegreeLe d p

/-- Characterization of `PolySystem.HasDegreeLe`. -/
theorem PolySystem.hasDegreeLe_iff {d : ℕ} {F : PolySystem} :
    F.HasDegreeLe d ↔ ∀ p ∈ F, PolyEq.HasDegreeLe d p := Iff.rfl

/-- Number of equations in `F` satisfied by assignment `σ`. -/
@[expose] def PolySystem.countSat (F : PolySystem) (σ : ℕ → Bool) : ℕ :=
  F.countP (PolyEq.eval σ)

/-- `PolySystem.countSat` equals `List.countP (PolyEq.eval σ)`. -/
theorem PolySystem.countSat_eq_countP (F : PolySystem) (σ : ℕ → Bool) :
    F.countSat σ = F.countP (PolyEq.eval σ) := rfl

/-- A system is simultaneously satisfiable if some assignment satisfies every equation. -/
@[expose] def PolySystem.Satisfiable (F : PolySystem) : Prop :=
  ∃ σ : ℕ → Bool, ∀ p ∈ F, PolyEq.eval σ p = true

/-- Least fraction of equations in `F` falsified by any assignment (0 for the empty system). -/
noncomputable def PolySystem.unsatVal (F : PolySystem) : ℝ :=
  ⨅ σ : ℕ → Bool, (F.countP (fun p => !PolyEq.eval σ p) : ℝ) / F.length

/-- Optimal fraction of equations in `F` simultaneously satisfiable (`1 - unsatVal`). -/
noncomputable def PolySystem.optVal (F : PolySystem) : ℝ :=
  1 - F.unsatVal

private theorem bddBelow_range_polyUnsat (F : PolySystem) :
    BddBelow (Set.range fun σ : ℕ → Bool =>
      (F.countP (fun p => !PolyEq.eval σ p) : ℝ) / F.length) :=
  ⟨0, Set.forall_mem_range.2 fun _ => by positivity⟩

/-- `unsatVal` is at most the falsified fraction of any assignment. -/
theorem PolySystem.unsatVal_le (F : PolySystem) (σ : ℕ → Bool) :
    F.unsatVal ≤ (F.countP (fun p => !PolyEq.eval σ p) : ℝ) / F.length :=
  ciInf_le (bddBelow_range_polyUnsat F) σ

/-- `unsatVal` is nonnegative. -/
theorem PolySystem.unsatVal_nonneg (F : PolySystem) : 0 ≤ F.unsatVal :=
  Real.iInf_nonneg fun _ => by positivity

/-- `c ≤ unsatVal` iff every assignment falsifies at least a fraction `c`. -/
theorem PolySystem.le_unsatVal_iff (F : PolySystem) {c : ℝ} :
    c ≤ F.unsatVal ↔
      ∀ σ : ℕ → Bool, c ≤ (F.countP (fun p => !PolyEq.eval σ p) : ℝ) / F.length :=
  le_ciInf_iff (bddBelow_range_polyUnsat F)

/-- Some assignment attains `unsatVal`. -/
theorem PolySystem.exists_countUnsat_div_eq_unsatVal (F : PolySystem) :
    ∃ σ : ℕ → Bool,
      (F.countP (fun p => !PolyEq.eval σ p) : ℝ) / F.length = F.unsatVal :=
  (Set.range_nonempty _).csInf_mem <|
    (Set.finite_range fun j : Fin (F.length + 1) => (j : ℝ) / F.length).subset <| by
      rintro _ ⟨σ, rfl⟩
      exact ⟨⟨_, Nat.lt_succ_of_le List.countP_le_length⟩, rfl⟩

/-- Satisfied fraction plus falsified fraction equals `1` on nonempty systems. -/
theorem PolySystem.countSat_div_add_countUnsat_div {F : PolySystem} (hF : 0 < F.length)
    (σ : ℕ → Bool) :
    (F.countSat σ : ℝ) / F.length +
      (F.countP (fun p => !PolyEq.eval σ p) : ℝ) / F.length = 1 := by
  have hsplit : F.countSat σ + F.countP (fun p => !PolyEq.eval σ p) = F.length :=
    (List.length_eq_countP_add_countP (PolyEq.eval σ) (l := F)).symm
  rw [← add_div, ← Nat.cast_add, hsplit, div_self (Nat.cast_ne_zero.2 hF.ne')]

/-- On any nonempty system, `optVal` is at least the fraction satisfied by any assignment. -/
theorem PolySystem.countSat_div_le_optVal {F : PolySystem} (hF : 0 < F.length) (σ : ℕ → Bool) :
    (F.countSat σ : ℝ) / F.length ≤ F.optVal := by
  unfold PolySystem.optVal
  linarith [F.unsatVal_le σ, F.countSat_div_add_countUnsat_div hF σ]

/-- On any nonempty system, some assignment attains `optVal`. -/
theorem PolySystem.exists_countSat_div_eq_optVal {F : PolySystem} (hF : 0 < F.length) :
    ∃ σ : ℕ → Bool, (F.countSat σ : ℝ) / F.length = F.optVal := by
  obtain ⟨σ, hσ⟩ := F.exists_countUnsat_div_eq_unsatVal
  refine ⟨σ, ?_⟩
  unfold PolySystem.optVal
  linarith [F.countSat_div_add_countUnsat_div hF σ]

/-- `optVal F ≤ s` iff every assignment satisfies at most a fraction `s` (for nonempty `F`). -/
theorem PolySystem.optVal_le_iff {F : PolySystem} (hF : 0 < F.length) {s : ℝ} :
    F.optVal ≤ s ↔ ∀ σ : ℕ → Bool, (F.countSat σ : ℝ) / F.length ≤ s := by
  constructor
  · intro h σ
    exact (F.countSat_div_le_optVal hF σ).trans h
  · intro h
    obtain ⟨σ, hσ⟩ := F.exists_countSat_div_eq_optVal hF
    exact hσ ▸ h σ

/-- `optVal F = 1` iff `F` is simultaneously satisfiable. -/
theorem PolySystem.optVal_eq_one_iff (F : PolySystem) :
    F.optVal = 1 ↔ F.Satisfiable := by
  rw [PolySystem.optVal, sub_eq_self]
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := F.exists_countUnsat_div_eq_unsatVal
    rw [h, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero] at hσ
    rcases hσ with hσ | hσ
    · exact ⟨σ, fun p hp => by simpa using List.countP_eq_zero.1 hσ p hp⟩
    · exact ⟨fun _ => false, fun p hp => absurd hp (by simp [List.eq_nil_of_length_eq_zero hσ])⟩
  · rintro ⟨σ, hσ⟩
    refine le_antisymm ?_ F.unsatVal_nonneg
    have h0 : F.countP (fun p => !PolyEq.eval σ p) = 0 :=
      List.countP_eq_zero.2 fun p hp => by simp [hσ p hp]
    simpa [h0] using F.unsatVal_le σ

/-- The empty system has `optVal = 1`. -/
@[simp] theorem PolySystem.optVal_nil : PolySystem.optVal [] = 1 :=
  (PolySystem.optVal_eq_one_iff []).2 ⟨fun _ => false, by simp⟩

/-- `optVal F ≤ 1` for every system. -/
theorem PolySystem.optVal_le_one (F : PolySystem) : F.optVal ≤ 1 := by
  unfold PolySystem.optVal
  linarith [F.unsatVal_nonneg]

/-- The gap promise problem for `MAX-d-EQ`: systems of polynomial equations over $\mathrm{GF}[2]$
of degree at most `d`, separating `optVal ≥ c` from `optVal ≤ s`. -/
noncomputable def GapMaxDEq (d : ℕ) (c s : ℝ) : PromiseProblem PolySystem :=
  (PromiseProblem.gapMax PolySystem.optVal (fun _ => c) (fun _ => s)).restrict
    {F | F.HasDegreeLe d}

/-- Characterization of yes-instances of `GapMaxDEq`. -/
theorem mem_yes_GapMaxDEq {d : ℕ} {c s : ℝ} {F : PolySystem} :
    F ∈ (GapMaxDEq d c s).yes ↔ F.HasDegreeLe d ∧ c ≤ F.optVal := by
  simp only [GapMaxDEq, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, and_comm]

/-- Characterization of no-instances of `GapMaxDEq` when `s < c`. -/
theorem mem_no_GapMaxDEq {d : ℕ} {c s : ℝ} (hsc : s < c) {F : PolySystem} :
    F ∈ (GapMaxDEq d c s).no ↔ F.HasDegreeLe d ∧ F.optVal ≤ s := by
  simp only [GapMaxDEq, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => c) (s := fun _ => s) hsc,
    Set.mem_ofPred_eq, and_comm]

/-! ### MAX-$P$ on literal tuples, $r(P)$, $P^L$, and approximation resistance -/

/-- An instance of MAX-$P$ is a list of tuples of literals (`CNF ℕ` under `encCNF`, restricted to
tuples of length `k`). -/
abbrev LitCSP : Type := CNF ℕ

/-- Evaluate a predicate `P` of arity `k` on a tuple of literals `c` under assignment `σ`. -/
@[expose] def predClauseEval {k : ℕ} (P : (Fin k → Bool) → Bool) (σ : ℕ → Bool)
    (c : Clause ℕ) : Bool :=
  P fun i => Literal.eval σ (c.getD i.val (0, true))

/-- Expansion of `predClauseEval` in terms of `Literal.eval`. -/
theorem predClauseEval_eq {k : ℕ} (P : (Fin k → Bool) → Bool) (σ : ℕ → Bool) (c : Clause ℕ) :
    predClauseEval P σ c = P fun i => Literal.eval σ (c.getD i.val (0, true)) := rfl

/-- Number of constraints in `F` satisfied by assignment `σ` under predicate `P`. -/
@[expose] def LitCSP.countSat {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP)
    (σ : ℕ → Bool) : ℕ :=
  F.countP (predClauseEval P σ)

/-- `LitCSP.countSat` equals `List.countP (predClauseEval P σ)`. -/
theorem LitCSP.countSat_eq_countP {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP)
    (σ : ℕ → Bool) : LitCSP.countSat P F σ = F.countP (predClauseEval P σ) := rfl

/-- Satisfiability of a MAX-$P$ instance. -/
def LitCSP.Satisfiable {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP) : Prop :=
  ∃ σ : ℕ → Bool, ∀ c ∈ F, predClauseEval P σ c = true

/-- Least fraction of constraints falsified by any assignment (0 for empty `F`). -/
noncomputable def LitCSP.unsatVal {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP) : ℝ :=
  ⨅ σ : ℕ → Bool, (F.countP (fun c => !predClauseEval P σ c) : ℝ) / F.length

/-- Optimal fraction of constraints simultaneously satisfiable in `F` under `P`. -/
noncomputable def LitCSP.optVal {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP) : ℝ :=
  1 - F.unsatVal P

private theorem bddBelow_range_litUnsat {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP) :
    BddBelow (Set.range fun σ : ℕ → Bool =>
      (F.countP (fun c => !predClauseEval P σ c) : ℝ) / F.length) :=
  ⟨0, Set.forall_mem_range.2 fun _ => by positivity⟩

theorem LitCSP.unsatVal_le {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP) (σ : ℕ → Bool) :
    F.unsatVal P ≤ (F.countP (fun c => !predClauseEval P σ c) : ℝ) / F.length :=
  ciInf_le (bddBelow_range_litUnsat P F) σ

theorem LitCSP.unsatVal_nonneg {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP) :
    0 ≤ F.unsatVal P :=
  Real.iInf_nonneg fun _ => by positivity

theorem LitCSP.exists_countUnsat_div_eq_unsatVal {k : ℕ} (P : (Fin k → Bool) → Bool)
    (F : LitCSP) :
    ∃ σ : ℕ → Bool,
      (F.countP (fun c => !predClauseEval P σ c) : ℝ) / F.length = F.unsatVal P :=
  (Set.range_nonempty _).csInf_mem <|
    (Set.finite_range fun j : Fin (F.length + 1) => (j : ℝ) / F.length).subset <| by
      rintro _ ⟨σ, rfl⟩
      exact ⟨⟨_, Nat.lt_succ_of_le List.countP_le_length⟩, rfl⟩

theorem LitCSP.countSat_div_add_countUnsat_div {k : ℕ} (P : (Fin k → Bool) → Bool)
    {F : LitCSP} (hF : 0 < F.length) (σ : ℕ → Bool) :
    (F.countSat P σ : ℝ) / F.length +
      (F.countP (fun c => !predClauseEval P σ c) : ℝ) / F.length = 1 := by
  have hsplit : F.countSat P σ + F.countP (fun c => !predClauseEval P σ c) = F.length :=
    (List.length_eq_countP_add_countP (predClauseEval P σ) (l := F)).symm
  rw [← add_div, ← Nat.cast_add, hsplit, div_self (Nat.cast_ne_zero.2 hF.ne')]

theorem LitCSP.countSat_div_le_optVal {k : ℕ} (P : (Fin k → Bool) → Bool)
    {F : LitCSP} (hF : 0 < F.length) (σ : ℕ → Bool) :
    (F.countSat P σ : ℝ) / F.length ≤ F.optVal P := by
  unfold LitCSP.optVal
  linarith [F.unsatVal_le P σ, F.countSat_div_add_countUnsat_div P hF σ]

theorem LitCSP.exists_countSat_div_eq_optVal {k : ℕ} (P : (Fin k → Bool) → Bool)
    {F : LitCSP} (hF : 0 < F.length) :
    ∃ σ : ℕ → Bool, (F.countSat P σ : ℝ) / F.length = F.optVal P := by
  obtain ⟨σ, hσ⟩ := F.exists_countUnsat_div_eq_unsatVal P
  refine ⟨σ, ?_⟩
  unfold LitCSP.optVal
  linarith [F.countSat_div_add_countUnsat_div P hF σ]

theorem LitCSP.optVal_le_iff {k : ℕ} (P : (Fin k → Bool) → Bool)
    {F : LitCSP} (hF : 0 < F.length) {s : ℝ} :
    F.optVal P ≤ s ↔ ∀ σ : ℕ → Bool, (F.countSat P σ : ℝ) / F.length ≤ s := by
  constructor
  · intro h σ
    exact (F.countSat_div_le_optVal P hF σ).trans h
  · intro h
    obtain ⟨σ, hσ⟩ := F.exists_countSat_div_eq_optVal P hF
    exact hσ ▸ h σ

theorem LitCSP.optVal_eq_one_iff {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP) :
    F.optVal P = 1 ↔ F.Satisfiable P := by
  rw [LitCSP.optVal, sub_eq_self]
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := F.exists_countUnsat_div_eq_unsatVal P
    rw [h, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero] at hσ
    rcases hσ with hσ | hσ
    · exact ⟨σ, fun c hc => by simpa using List.countP_eq_zero.1 hσ c hc⟩
    · exact ⟨fun _ => false, fun c hc => absurd hc (by simp [List.eq_nil_of_length_eq_zero hσ])⟩
  · rintro ⟨σ, hσ⟩
    refine le_antisymm ?_ (F.unsatVal_nonneg P)
    have h0 : F.countP (fun c => !predClauseEval P σ c) = 0 :=
      List.countP_eq_zero.2 fun c hc => by simp [hσ c hc]
    simpa [h0] using F.unsatVal_le P σ

@[simp] theorem LitCSP.optVal_nil {k : ℕ} (P : (Fin k → Bool) → Bool) :
    LitCSP.optVal P [] = 1 :=
  (LitCSP.optVal_eq_one_iff P []).2 ⟨fun _ => false, by simp⟩

theorem LitCSP.optVal_le_one {k : ℕ} (P : (Fin k → Bool) → Bool) (F : LitCSP) :
    F.optVal P ≤ 1 := by
  unfold LitCSP.optVal
  linarith [F.unsatVal_nonneg P]

/-- The gap promise problem for MAX-$P$ on $k$-tuples of literals, separating `optVal ≥ c` from
`optVal ≤ s`. -/
noncomputable def GapMaxPred {k : ℕ} (P : (Fin k → Bool) → Bool) (c s : ℝ) :
    PromiseProblem LitCSP :=
  (PromiseProblem.gapMax (LitCSP.optVal P) (fun _ => c) (fun _ => s)).restrict
    {F | ∀ cl ∈ F, cl.length = k}

theorem mem_yes_GapMaxPred {k : ℕ} {P : (Fin k → Bool) → Bool} {c s : ℝ} {F : LitCSP} :
    F ∈ (GapMaxPred P c s).yes ↔ (∀ cl ∈ F, cl.length = k) ∧ c ≤ F.optVal P := by
  simp only [GapMaxPred, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, and_comm]

theorem mem_no_GapMaxPred {k : ℕ} {P : (Fin k → Bool) → Bool} {c s : ℝ} (hsc : s < c)
    {F : LitCSP} :
    F ∈ (GapMaxPred P c s).no ↔ (∀ cl ∈ F, cl.length = k) ∧ F.optVal P ≤ s := by
  simp only [GapMaxPred, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => c) (s := fun _ => s) hsc,
    Set.mem_ofPred_eq, and_comm]

/-- The random-assignment satisfaction probability $r(P) = \Pr_{x \sim U}[P(x) = 1]$ (Section 2). -/
@[expose] noncomputable def randomSatProb {k : ℕ} (P : (Fin k → Bool) → Bool) : ℝ :=
  𝔼 x : Fin k → Bool, bitVal ℝ (P x)

/-- `randomSatProb P` equals the uniform expectation of `bitVal ℝ ∘ P`. -/
theorem randomSatProb_eq_expect {k : ℕ} (P : (Fin k → Bool) → Bool) :
    randomSatProb P = 𝔼 x : Fin k → Bool, bitVal ℝ (P x) := rfl

theorem randomSatProb_nonneg {k : ℕ} (P : (Fin k → Bool) → Bool) : 0 ≤ randomSatProb P :=
  expect_nonneg fun x _ => by cases P x <;> simp [bitVal]

theorem randomSatProb_le_one {k : ℕ} (P : (Fin k → Bool) → Bool) : randomSatProb P ≤ 1 := by
  refine (expect_le (univ_nonempty (α := Fin k → Bool)) fun x _ => ?_).trans_eq
    (Fintype.expect_const (ι := Fin k → Bool) (1 : ℝ))
  cases P x <;> simp [bitVal]

/-- `randomSatProb P` is positive iff `P` accepts at least one input. -/
theorem randomSatProb_pos_iff {k : ℕ} (P : (Fin k → Bool) → Bool) :
    0 < randomSatProb P ↔ ∃ x : Fin k → Bool, P x = true := by
  rw [randomSatProb, Fintype.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < Fintype.card (Fin k → Bool) := by positivity
  rw [div_pos_iff_of_pos_right hcard]
  constructor
  · intro h
    by_contra! hall
    have hzero : ∑ x : Fin k → Bool, bitVal ℝ (P x) = 0 :=
      sum_eq_zero fun x _ => by simp [Bool.eq_false_iff.2 (hall x)]
    linarith
  · rintro ⟨x₀, hx₀⟩
    have hle : bitVal ℝ (P x₀) ≤ ∑ x : Fin k → Bool, bitVal ℝ (P x) :=
      single_le_sum (f := fun x : Fin k → Bool => bitVal ℝ (P x))
        (fun x _ => by cases P x <;> simp [bitVal]) (mem_univ x₀)
    simp only [hx₀, bitVal_true] at hle
    linarith

/-- `randomSatProb P < 1` iff `P` rejects at least one input. -/
theorem randomSatProb_lt_one_iff {k : ℕ} (P : (Fin k → Bool) → Bool) :
    randomSatProb P < 1 ↔ ∃ x : Fin k → Bool, P x = false := by
  rw [randomSatProb, Fintype.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < Fintype.card (Fin k → Bool) := by positivity
  rw [div_lt_one hcard]
  constructor
  · intro h
    by_contra! hall
    have hone : ∑ x : Fin k → Bool, bitVal ℝ (P x) = Fintype.card (Fin k → Bool) := by
      have : ∀ x : Fin k → Bool, bitVal ℝ (P x) = 1 := fun x => by
        simp [Bool.eq_true_of_not_eq_false (hall x)]
      simp [this]
    linarith
  · rintro ⟨x₀, hx₀⟩
    have hlt : ∑ x : Fin k → Bool, bitVal ℝ (P x) < ∑ _x : Fin k → Bool, (1 : ℝ) :=
      sum_lt_sum (fun x _ => by cases P x <;> simp [bitVal])
        ⟨x₀, mem_univ x₀, by simp [hx₀]⟩
    simpa using hlt

/-- The 3-XOR-lifted predicate $P^L$ of arity $3k$ (Section 2): given $3k$ bits grouped as
$(x_j^1, x_j^2, x_j^3)$ for $j \in \mathrm{Fin}\, k$, sets $y_j = x_j^1 \oplus x_j^2 \oplus x_j^3$
and evaluates $P(y)$. -/
@[expose] def liftPred {k : ℕ} (P : (Fin k → Bool) → Bool) : (Fin (3 * k) → Bool) → Bool :=
  fun x => P fun j =>
    x ⟨3 * j.val, by omega⟩ ^^ x ⟨3 * j.val + 1, by omega⟩ ^^ x ⟨3 * j.val + 2, by omega⟩

/-- Pointwise evaluation of `liftPred P`. -/
theorem liftPred_eq {k : ℕ} (P : (Fin k → Bool) → Bool) (x : Fin (3 * k) → Bool) :
    liftPred P x = P fun j =>
      x ⟨3 * j.val, by omega⟩ ^^ x ⟨3 * j.val + 1, by omega⟩ ^^ x ⟨3 * j.val + 2, by omega⟩ := rfl

/-- Lifting $P$ to $P^L$ preserves the random satisfaction probability: $r(P^L) = r(P)$. -/
theorem randomSatProb_liftPred {k : ℕ} (P : (Fin k → Bool) → Bool) :
    randomSatProb (liftPred P) = randomSatProb P := by
  unfold randomSatProb
  let e : (Fin (3 * k) → Bool) ≃ ((Fin k → Bool) × (Fin k → Bool) × (Fin k → Bool)) :=
    { toFun := fun x =>
        (fun j => x ⟨3 * j.val, by omega⟩ ^^ x ⟨3 * j.val + 1, by omega⟩ ^^
            x ⟨3 * j.val + 2, by omega⟩,
         fun j => x ⟨3 * j.val + 1, by omega⟩,
         fun j => x ⟨3 * j.val + 2, by omega⟩)
      invFun := fun ⟨y, b, c⟩ i =>
        if i.val % 3 = 0 then y ⟨i.val / 3, by omega⟩ ^^ b ⟨i.val / 3, by omega⟩ ^^
            c ⟨i.val / 3, by omega⟩
        else if i.val % 3 = 1 then b ⟨i.val / 3, by omega⟩
        else c ⟨i.val / 3, by omega⟩
      left_inv := fun x => by
        funext i
        rcases i with ⟨v, hv⟩
        dsimp only
        by_cases h0 : v % 3 = 0
        · have h3 : 3 * (v / 3) = v := by omega
          simp only [h0, ↓reduceIte]
          have h1 : (⟨3 * (v / 3), by omega⟩ : Fin (3 * k)) = ⟨v, hv⟩ := Fin.ext h3
          rw [h1]
          cases x ⟨v, hv⟩ <;> cases x ⟨3 * (v / 3) + 1, by omega⟩ <;>
            cases x ⟨3 * (v / 3) + 2, by omega⟩ <;> rfl
        · by_cases h1 : v % 3 = 1
          · simp only [h1, ↓reduceIte]
            exact congrArg x (Fin.ext (by dsimp only; omega))
          · simp only [h0, h1, ↓reduceIte]
            exact congrArg x (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨y, b, c⟩ => by
        refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
        · have h0 : (3 * j.val) % 3 = 0 := by omega
          have h1 : (3 * j.val + 1) % 3 = 1 := by omega
          have h2 : (3 * j.val + 2) % 3 = 2 := by omega
          have hd0 : (3 * j.val) / 3 = j.val := by omega
          have hd1 : (3 * j.val + 1) / 3 = j.val := by omega
          have hd2 : (3 * j.val + 2) / 3 = j.val := by omega
          simp only [h0, h1, h2, ↓reduceIte, show ¬(1 = 0) by decide, show ¬(2 = 0) by decide,
            show ¬(2 = 1) by decide]
          have hf0 : (⟨(3 * j.val) / 3, by omega⟩ : Fin k) = j := Fin.ext hd0
          have hf1 : (⟨(3 * j.val + 1) / 3, by omega⟩ : Fin k) = j := Fin.ext hd1
          have hf2 : (⟨(3 * j.val + 2) / 3, by omega⟩ : Fin k) = j := Fin.ext hd2
          rw [hf0, hf1, hf2]
          cases y j <;> cases b j <;> cases c j <;> rfl
        · have h1 : (3 * j.val + 1) % 3 = 1 := by omega
          simp only [h1, show ¬(1 = 0) by decide, ↓reduceIte]
          exact congrArg b (Fin.ext (by dsimp only; omega))
        · have h2 : (3 * j.val + 2) % 3 = 2 := by omega
          simp only [h2, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte]
          exact congrArg c (Fin.ext (by dsimp only; omega)) }
  have h1 := Fintype.expect_equiv e (fun x => bitVal ℝ (liftPred P x))
    (fun t => bitVal ℝ (P t.1)) (fun x => rfl)
  rw [h1, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card ((Fin k → Bool) × (Fin k → Bool)) : ℝ) ≠ 0 := by positivity
  rw [mul_comm (Fintype.card (Fin k → Bool) : ℝ), mul_div_mul_left _ _ hcard,
    ← Fintype.expect_eq_sum_div_card]

/-- **Definition 2.3 (Approximation resistance)**: a predicate $P$ is approximation resistant if,
for every $\varepsilon > 0$ with $r(P) + \varepsilon < 1 - \varepsilon$, distinguishing MAX-$P$
instances of value $\ge 1 - \varepsilon$ from those of value $\le r(P) + \varepsilon$ is
NP-hard. -/
@[expose] def IsApproxResistant {k : ℕ} (P : (Fin k → Bool) → Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → randomSatProb P + ε < 1 - ε →
    PromiseProblem.NPHard encCNF (GapMaxPred P (1 - ε) (randomSatProb P + ε))

/-- **Definition 2.4 (Approximation resistance on satisfiable instances)**: a predicate $P$ is
approximation resistant on satisfiable instances if, for every $\varepsilon > 0$ with
$r(P) + \varepsilon < 1$, distinguishing satisfiable MAX-$P$ instances (value $1$) from those of
value $\le r(P) + \varepsilon$ is NP-hard. -/
@[expose] def IsApproxResistantSat {k : ℕ} (P : (Fin k → Bool) → Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → randomSatProb P + ε < 1 →
    PromiseProblem.NPHard encCNF (GapMaxPred P 1 (randomSatProb P + ε))

/-- Approximation resistance on satisfiable instances implies approximation resistance. -/
theorem IsApproxResistantSat.isApproxResistant {k : ℕ} {P : (Fin k → Bool) → Bool}
    (h : IsApproxResistantSat P) : IsApproxResistant P := by
  intro ε hε hgap
  refine (h ε hε (by linarith)).mono ?_ ?_
  · intro F hF
    rw [mem_yes_GapMaxPred] at hF ⊢
    exact ⟨hF.1, by linarith⟩
  · intro F hF
    rw [mem_no_GapMaxPred (by linarith)] at hF
    rw [mem_no_GapMaxPred hgap]
    exact hF

/-- Two-parameter gap characterization equivalent to `IsApproxResistant`. -/
theorem IsApproxResistant.npHard_two_param {k : ℕ} {P : (Fin k → Bool) → Bool}
    (h : IsApproxResistant P) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hgap : randomSatProb P + ε < 1 - δ) :
    PromiseProblem.NPHard encCNF (GapMaxPred P (1 - δ) (randomSatProb P + ε)) := by
  let γ : ℝ := min δ ε
  have hγ : 0 < γ := lt_min hδ hε
  have hγ_gap : randomSatProb P + γ < 1 - γ := by
    have h1 : γ ≤ δ := min_le_left _ _
    have h2 : γ ≤ ε := min_le_right _ _
    linarith
  refine (h γ hγ hγ_gap).mono ?_ ?_
  · intro F hF
    rw [mem_yes_GapMaxPred] at hF ⊢
    exact ⟨hF.1, by linarith [min_le_left δ ε]⟩
  · intro F hF
    rw [mem_no_GapMaxPred hγ_gap] at hF
    rw [mem_no_GapMaxPred hgap]
    exact ⟨hF.1, by linarith [min_le_right δ ε]⟩

/-! ### Håstad's degree-$d$ predicates $P_d$ (eq. 4.3) and $Q_d = P_d^L$ (eq. 4.2) -/

/-- The base degree-$d$ predicate $P_d$ of arity $2d$ (eq. 4.3):
$\prod_{i=1}^d y_i + \prod_{i=d+1}^{2d} y_i = 1$ over $\mathrm{GF}[2]$. -/
@[expose] def hastadBasePred (d : ℕ) : (Fin (2 * d) → Bool) → Bool :=
  fun y =>
    (univ.prod fun i : Fin d => y ⟨i.val, by omega⟩) ^^
    (univ.prod fun i : Fin d => y ⟨d + i.val, by omega⟩)

/-- Pointwise evaluation of `hastadBasePred d`. -/
theorem hastadBasePred_eq (d : ℕ) (y : Fin (2 * d) → Bool) :
    hastadBasePred d y =
      ((univ.prod fun i : Fin d => y ⟨i.val, by omega⟩) ^^
      (univ.prod fun i : Fin d => y ⟨d + i.val, by omega⟩)) := rfl

/-- The lifted degree-$d$ predicate $Q_d = P_d^L$ of arity $6d = 3 \cdot (2d)$ (eq. 4.2). -/
@[expose] def hastadPred (d : ℕ) : (Fin (3 * (2 * d)) → Bool) → Bool :=
  liftPred (hastadBasePred d)

/-- `hastadPred d` equals `liftPred (hastadBasePred d)`. -/
theorem hastadPred_eq (d : ℕ) : hastadPred d = liftPred (hastadBasePred d) := rfl

/-- The probability that a uniformly random string in $\{0,1\}^d$ is all-`true` is $2^{-d}$. -/
theorem expect_prod_bool (d : ℕ) :
    (𝔼 y : Fin d → Bool, bitVal ℝ (univ.prod y)) = (1 / 2 : ℝ) ^ d := by
  have heq : ∀ y : Fin d → Bool,
      bitVal ℝ (univ.prod y) = if y = fun _ => true then 1 else 0 := by
    intro y
    by_cases hy : y = fun _ => true
    · subst hy
      have hprod : (univ : Finset (Fin d)).prod (fun _ => (true : Bool)) = true :=
        prod_eq_one fun _ _ => rfl
      simp [hprod, bitVal]
    · have hnot : univ.prod y = false := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
        have hfalse : y i = false := Bool.eq_false_iff.2 hi
        rw [← Finset.mul_prod_erase univ y (mem_univ i), hfalse]
        rfl
      simp [hy, hnot, bitVal]
  simp_rw [heq]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq', ite_eq_left (mem_univ _)]
  simp [one_div, inv_pow]

/-- Exact random satisfaction probability of $P_d$ (eq. 4.3):
$r(P_d) = 2^{1 - d} - 2^{1 - 2d}$. -/
theorem randomSatProb_hastadBasePred (d : ℕ) :
    randomSatProb (hastadBasePred d) = satThreshold d := by
  unfold randomSatProb
  let e : (Fin (2 * d) → Bool) ≃ ((Fin d → Bool) × (Fin d → Bool)) :=
    { toFun := fun y => (fun i => y ⟨i.val, by omega⟩, fun i => y ⟨d + i.val, by omega⟩)
      invFun := fun ⟨u, v⟩ j =>
        if hj : j.val < d then u ⟨j.val, hj⟩ else v ⟨j.val - d, by omega⟩
      left_inv := fun y => by
        funext ⟨j, hj⟩
        dsimp only
        split_ifs with h
        · rfl
        · exact congrArg y (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨u, v⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp [i.isLt]
        · have hnot : ¬(d + i.val < d) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg v (Fin.ext (by dsimp only; omega)) }
  have h1 := Fintype.expect_equiv e (fun y => bitVal ℝ (hastadBasePred d y))
    (fun p => bitVal ℝ (univ.prod p.1 ^^ univ.prod p.2)) (fun y => rfl)
  have hxor (a b : Bool) :
      bitVal ℝ (a ^^ b) = bitVal ℝ a + bitVal ℝ b - 2 * (bitVal ℝ a * bitVal ℝ b) := by
    cases a <;> cases b <;> norm_num [bitVal]
  have hsum : ∑ u : Fin d → Bool, bitVal ℝ (univ.prod u) =
      (1 / 2 : ℝ) ^ d * (Fintype.card (Fin d → Bool) : ℝ) := by
    have hp := expect_prod_bool d
    rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity)] at hp
    exact hp
  rw [h1, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  have hinner (u : Fin d → Bool) :
      ∑ v : Fin d → Bool, bitVal ℝ (univ.prod u ^^ univ.prod v) =
        (Fintype.card (Fin d → Bool) : ℝ) *
          (bitVal ℝ (univ.prod u) + (1 / 2 : ℝ) ^ d -
            2 * bitVal ℝ (univ.prod u) * (1 / 2 : ℝ) ^ d) := by
    simp_rw [hxor, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum]
    ring
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
  have hcard : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 := by positivity
  rw [satThreshold_eq_mul]
  field_simp [hcard]
  ring

/-- Exact random satisfaction probability of $Q_d = P_d^L$ (eq. 4.2):
$r(Q_d) = 2^{1 - d} - 2^{1 - 2d}$. -/
theorem randomSatProb_hastadPred (d : ℕ) :
    randomSatProb (hastadPred d) = satThreshold d := by
  rw [hastadPred, randomSatProb_liftPred, randomSatProb_hastadBasePred]

/-! ### List deduplication helpers -/

/-- Membership in `eraseDupsBy (fun a b => decide (a = b))` agrees with membership in `l`. -/
theorem mem_eraseDupsBy_eq_iff {α : Type*} [DecidableEq α] {l : List α} {x : α} :
    x ∈ l.eraseDupsBy (fun a b => decide (a = b)) ↔ x ∈ l := by
  suffices ∀ (n : ℕ) (l : List α), l.length ≤ n →
      ∀ x, x ∈ l.eraseDupsBy (fun a b => decide (a = b)) ↔ x ∈ l from this l.length l le_rfl x
  intro n
  induction n with
  | zero =>
    intro l hl y
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
    simp
  | succ n ih =>
    intro l hl y
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDupsBy_cons, List.mem_cons, List.mem_cons]
      have hlen : (as.filter fun b => decide (decide (b = a) = false)).length ≤ n :=
        (List.length_filter_le _ as).trans (by simp at hl; omega)
      rw [ih _ hlen y, List.mem_filter]
      by_cases hya : y = a
      · subst hya; simp
      · simp [hya]

/-- `eraseDupsBy (fun a b => decide (a = b))` is duplicate-free. -/
theorem nodup_eraseDupsBy_eq {α : Type*} [DecidableEq α] (l : List α) :
    (l.eraseDupsBy (fun a b => decide (a = b))).Nodup := by
  suffices ∀ (n : ℕ) (l : List α), l.length ≤ n →
      (l.eraseDupsBy (fun a b => decide (a = b))).Nodup from this l.length l le_rfl
  intro n
  induction n with
  | zero =>
    intro l hl
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
    simp
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDupsBy_cons, List.nodup_cons]
      have hlen : (as.filter fun b => decide (decide (b = a) = false)).length ≤ n :=
        (List.length_filter_le _ as).trans (by simp at hl; omega)
      refine ⟨?_, ih _ hlen⟩
      rw [mem_eraseDupsBy_eq_iff, List.mem_filter]
      simp

end Papers.toc_v009a027
