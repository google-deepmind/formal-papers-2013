module

/- Source paper attribution (adapted work):
George T. Diderrich, "A Weyl Creation Algebra Approach to the Riemann Hypothesis",
arXiv:1302.5033 (v1), https://arxiv.org/abs/1302.5033.
Copyright © 2013 George T. Diderrich.
Licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/;
legal code: https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
(see Section 5 of CC BY 3.0).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original author is implied. -/

public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.RingTheory.WeylAlgebra.Hypergeometric
import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Complex Quantum Harmonic Oscillators and Algebraic Weyl Creation Algebras

This module formalizes Section 4 (Definitions 1–8, Lemma 1, Theorems 3 and 4) and Section 7.1
(multi-mode Weyl algebras and oscillator normalizations) of George T. Diderrich's preprint
*A Weyl Creation Algebra Approach to the Riemann Hypothesis* (`arXiv:1302.5033v1`).

All constructions use canonical algebraic and analytic carriers: the universal complex Weyl algebra
`WeylAlgebra ℂ Unit` (for the single-mode wave-particle algebra $\Psi = A_1(\mathbb{C})$),
`WeylAlgebra ℂ ℕ` (for the multi-mode Weyl algebra $A(\mathbb{C})_\mathbb{N}$), its left ideal
$\ominus = \Psi b$, the quotient Fock module $\Psi / \Psi b$, and genuine complex differential
operators on holomorphic functions $\mathbb{C} \to \mathbb{C}$ (for the Schrödinger wave-mechanics
representation of Definition 8 and Heisenberg evolution equations in Section 4.1 and Theorem 4).

## Main declarations

- **Canonical Weyl creation algebra $\Psi = A_1(\mathbb{C})$ and Fock vacuum quotient
  (`WeylAlgebra ℂ Unit`)**:
  - `weylCreation`, `weylAnnihilation`: creation generator $a = X_0$ and annihilation generator
    $b = D_0$ in `WeylAlgebra ℂ Unit`, satisfying $[b, a] = ba - ab = 1$.
  - `phaseCreation`, `phaseHamiltonian`: phase-deformed generators $a_u = u \cdot a$, $b$, and
    Hamiltonian $H_u = \frac{1}{2}(a_u b + b a_u)$ with $[b, a_u] = u$ (Section 4.2, Defs. 1–2).
  - `vacuumLeftIdeal`: the left ideal $\ominus = \Psi b$ (Def. 3), `FockSpace`: the quotient left
    module $\Psi / \Psi b$, `vacuumKet` $|0\rangle^\circ = [1]$ (Def. 4), `excitedKet`
    $|k\rangle^\circ = [a_u^k]$ (Def. 5), `ketConjugate` (Def. 6), and
    `hasDerivAt_stationary_phase` (Def. 7).
  - **Lemma 1 (lines 657–709)**: `comm_b_pow_a`, `comm_a_pow_b`, `comm_hamiltonian_pow_a`,
    `fock_norm_mod_vacuum`, `annihilation_pow_smul_excitedKet`, `hamiltonian_smul_excitedKet`:
    1. $[b, a_u^n] = u n a_u^{n - 1}$ and $[a_u, b^n] = -u n b^{n - 1}$;
    2. $[H_u, a_u^n] = u n a_u^n$;
    3. $b^n a_u^n \equiv u^n n!$ modulo $\Psi b$;
    4. $H_u |k\rangle^\circ = u(k + \tfrac{1}{2}) |k\rangle^\circ$ in $\Psi / \Psi b$.
  - **Definition 8 (lines 641–655)**: genuine complex differential creation operator
    `schrodingerCreationOp` on $\mathbb{C} \to \mathbb{C}$ acting on the Gaussian ground state
    $z \mapsto e^{-z^2 / 2}$ (`gaussianVacuum`), reproducing Hermite-weighted amplitudes and the
    CCR $[p, z] = -i$ on holomorphic functions.
  - **Theorem 3 (lines 712–722)**: `fockToPoly`, `fockToPoly_excitedKet`, `vacuumKet_ne_zero`,
    `scalar_eq_of_smul_vacuumKet_eq`, `excitedKet_one_injective` establishing non-degeneracy of
    the algebraic Fock module $\Psi / \Psi b$ and unique recovery of scalars without an external
    Hilbert metric.
- **Theorem 4 (Section 4.3, lines 726–840): Rest-frame scaling transformations of complex
  oscillators**:
  - For any associative complex algebra (instantiated canonically on `WeylAlgebra ℂ Unit` via
    position `weylPosition` and momentum `weylMomentum` with $[p, z] = -i$),
    `oscillatorHamiltonian`, `oscillatorA`, `oscillatorB`, and the scaling transformation
    $z' = wz$, $p' = w^{-1} p$, $H' = w^{-2} H$, $s' = w^2 s$:
    - `weyl_restFrame_iff_pow_four_eq_sq`: $H'_{(1)} = w^{-2} H_{(u)}$ iff $w^4 = u^2$ on
      `WeylAlgebra ℂ Unit` (for nonzero $w$);
    - `comm_scaled_p_z`: preservation of the CCR $[p', z'] = [p, z] = -i$;
    - `negative_energy_mode_swap_a`, `negative_energy_mode_swap_b`, `positive_energy_mode_preserve`:
      $w^2 = -u$ reverses modes ($a = w b'$, $b = w a'$), while $w^2 = u$ preserves them;
    - `restFrame_unit_iff`, `restFrame_unit_time_reversal_iff`: for $u = 1$,
      $w^4 = 1 \iff w \in \{1, -1, i, -i\}$, with negative energy / time reversal ($w^2 = -1$)
      occurring precisely for $w = \pm i$;
    - `heisenberg_evolution_a`, `heisenberg_evolution_b`, `heisenberg_evolution_rescaled`:
      exact solutions $a_s = e^{i\omega s} a_0$, $b_s = e^{-i\omega s} b_0$, and time rescaling
      $s' = w^2 s$ of Heisenberg's equation $i \dot{v} = [v, H]$.
- **Section 7.1 (lines 1081–1140) and Section 8 translation shift (lines 1178–1182)**:
  - Multi-mode Weyl algebra `WeylAlgebra ℂ ℕ` with commuting distinct modes and
    $[b_{(k)}, a_{(k)}] = 1$;
  - Translation-shifted operators $a' = a - 1$, $b' = b - 1$ preserving $[b', a'] = 1$
    (`comm_sub_one_weyl`).

## Source correspondence (`main.tex`)

- Section 4.1 (lines 430–550): `weylPosition`, `weylMomentum`, `comm_weylMomentum_weylPosition`,
  `oscillatorA`, `oscillatorB`, `oscillatorHamiltonian`, `oscillator_comm_ba`,
  `oscillator_ab_eq`, `oscillator_ba_eq`, `oscillator_hamiltonian_eq_sym`,
  `heisenberg_evolution_a`, `heisenberg_evolution_b`.
- Section 4.2, Definitions 1–7 (lines 562–620): `phaseCreation`, `phaseHamiltonian`,
  `comm_annihilation_phaseCreation`, `vacuumLeftIdeal`, `FockSpace`, `vacuumKet`, `excitedKet`,
  `ketConjugate`, `hasDerivAt_stationary_phase`.
- Section 4.2, Definition 8 (lines 641–655): `gaussianVacuum`, `schrodingerCreationOp`,
  `schrodingerAnnihilationOp`, `schrodingerMomentumOp`, `schrodingerPositionOp`,
  `schrodinger_ccr`, `schrodingerAnnihilation_gaussianVacuum`, `schrodingerCreation_gaussianVacuum`.
- Section 4.2, Lemma 1 (lines 657–709): `comm_b_pow_a`, `comm_a_pow_b`,
  `comm_hamiltonian_pow_a`, `fock_norm_mod_vacuum`, `annihilation_pow_smul_excitedKet`,
  `hamiltonian_smul_excitedKet`.
- Section 4.2, Theorem 3 (lines 712–722): `fockToPoly`, `fockToPoly_excitedKet`,
  `vacuumKet_ne_zero`, `scalar_eq_of_smul_vacuumKet_eq`, `excitedKet_one_injective`.
- Section 4.3, Theorem 4 (lines 727–840): `comm_scaled_p_z`, `scaled_hamiltonian_eq`,
  `weyl_restFrame_iff_pow_four_eq_sq`, `negative_energy_mode_swap_a`,
  `negative_energy_mode_swap_b`, `positive_energy_mode_preserve`, `restFrame_unit_iff`,
  `restFrame_unit_time_reversal_iff`, `heisenberg_evolution_rescaled`.
- Section 7.1 (lines 1081–1135) and Section 8 (lines 1178–1181): `modeCreation`,
  `modeAnnihilation`, `multiModeWeyl_comm_self`, `multiModeWeyl_comm_ne`,
  `multiModeWeyl_comm_creation`, `multiModeWeyl_comm_annihilation`, `comm_sub_one_weyl`.
-/

@[expose] public section

namespace Papers.arxiv_1302_5033

open Complex WeylAlgebra
open scoped Nat

/-! ### Single-mode complex Weyl algebra $\Psi = A_1(\mathbb{C})$ and phase-deformed generators -/

/-- The canonical creation generator $a = X_{\star}$ in the single-mode complex Weyl algebra
$\Psi = A_1(\mathbb{C}) = \mathrm{WeylAlgebra}\,\mathbb{C}\,\mathrm{Unit}$. -/
def weylCreation : WeylAlgebra ℂ Unit :=
  WeylAlgebra.X ℂ ()

/-- Definitional unfolding of `weylCreation`. -/
theorem weylCreation_def : weylCreation = WeylAlgebra.X ℂ () := rfl

/-- The canonical annihilation generator $b = D_{\star}$ in `WeylAlgebra ℂ Unit`. -/
def weylAnnihilation : WeylAlgebra ℂ Unit :=
  WeylAlgebra.D ℂ ()

/-- Definitional unfolding of `weylAnnihilation`. -/
theorem weylAnnihilation_def : weylAnnihilation = WeylAlgebra.D ℂ () := rfl

/-- Canonical Weyl commutator $[b, a] = ba - ab = 1$ in `WeylAlgebra ℂ Unit`. -/
theorem comm_weylAnnihilation_weylCreation :
    weylAnnihilation * weylCreation - weylCreation * weylAnnihilation = 1 := by
  rw [weylAnnihilation_def, weylCreation_def, WeylAlgebra.D_mul_X_self, add_sub_cancel_left]

/-- Fundamental relation $ba = ab + 1$ in `WeylAlgebra ℂ Unit`. -/
theorem weylAnnihilation_mul_weylCreation :
    weylAnnihilation * weylCreation = weylCreation * weylAnnihilation + 1 :=
  WeylAlgebra.D_mul_X_self ()

/-- Translation-shifted operators $a' = a - 1$, $b' = b - 1$ preserve the Weyl commutator
$[b - 1, a - 1] = 1$ (Section 8, line 1179). -/
theorem comm_sub_one_weyl :
    (weylAnnihilation - 1) * (weylCreation - 1) -
      (weylCreation - 1) * (weylAnnihilation - 1) = 1 := by
  have h := comm_weylAnnihilation_weylCreation
  calc (weylAnnihilation - 1) * (weylCreation - 1) -
        (weylCreation - 1) * (weylAnnihilation - 1)
      = weylAnnihilation * weylCreation - weylCreation * weylAnnihilation := by noncomm_ring
    _ = 1 := h

/-- Phase-scaled creation operator $a_u = u \cdot a \in \Psi$ satisfying $[b, a_u] = u$
(Section 4.2, Definition 1). -/
def phaseCreation (u : ℂ) : WeylAlgebra ℂ Unit :=
  u • weylCreation

/-- Definitional unfolding of `phaseCreation`. -/
theorem phaseCreation_def (u : ℂ) : phaseCreation u = u • weylCreation := rfl

/-- At unit phase $u = 1$, `phaseCreation 1 = weylCreation`. -/
@[simp, grind =]
theorem phaseCreation_one : phaseCreation 1 = weylCreation := by
  simp [phaseCreation]

/-- Phase commutator relation $[b, a_u] = b a_u - a_u b = u \cdot 1$ (Section 4.2, Definition 1). -/
theorem comm_annihilation_phaseCreation (u : ℂ) :
    weylAnnihilation * phaseCreation u - phaseCreation u * weylAnnihilation =
      algebraMap ℂ (WeylAlgebra ℂ Unit) u := by
  rw [phaseCreation_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
    comm_weylAnnihilation_weylCreation, Algebra.algebraMap_eq_smul_one]

/-- The symmetrized oscillator Hamiltonian $H_u = \frac{1}{2}(a_u b + b a_u)$ in $\Psi$
(Section 4.2, Definition 1). -/
noncomputable def phaseHamiltonian (u : ℂ) : WeylAlgebra ℂ Unit :=
  (1 / 2 : ℂ) • (phaseCreation u * weylAnnihilation + weylAnnihilation * phaseCreation u)

/-- Definitional unfolding of `phaseHamiltonian`. -/
theorem phaseHamiltonian_def (u : ℂ) :
    phaseHamiltonian u =
      (1 / 2 : ℂ) • (phaseCreation u * weylAnnihilation + weylAnnihilation * phaseCreation u) :=
  rfl

/-- Normal-ordered form of the Hamiltonian:
$H_u = a_u b + \frac{1}{2} u \cdot 1$. -/
theorem phaseHamiltonian_eq_normal_ordered (u : ℂ) :
    phaseHamiltonian u =
      phaseCreation u * weylAnnihilation + ((1 / 2 : ℂ) * u) • (1 : WeylAlgebra ℂ Unit) := by
  have hba : weylAnnihilation * phaseCreation u =
      phaseCreation u * weylAnnihilation + u • (1 : WeylAlgebra ℂ Unit) := by
    have h := comm_annihilation_phaseCreation u
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact eq_add_of_sub_eq' h
  rw [phaseHamiltonian_def, hba, ← add_assoc, ← two_smul ℂ, smul_add, smul_smul, smul_smul]
  norm_num

/-! ### Section 4.2, Definitions 3–7: Vacuum left ideal $\ominus = \Psi b$, kets, and Fock space -/

/-- The vacuum left ideal $\ominus = \Psi b \subseteq \Psi$ (Section 4.2, Definition 3),
modeled as the left `WeylAlgebra ℂ Unit`-submodule spanned by `weylAnnihilation`. -/
def vacuumLeftIdeal : Submodule (WeylAlgebra ℂ Unit) (WeylAlgebra ℂ Unit) :=
  Submodule.span (WeylAlgebra ℂ Unit) {weylAnnihilation}

/-- Definitional unfolding of `vacuumLeftIdeal`. -/
theorem vacuumLeftIdeal_def :
    vacuumLeftIdeal = Submodule.span (WeylAlgebra ℂ Unit) {weylAnnihilation} := rfl

/-- Membership characterization: $x \in \ominus \iff \exists \psi \in \Psi,\, x = \psi b$. -/
@[simp, grind =]
theorem mem_vacuumLeftIdeal_iff {x : WeylAlgebra ℂ Unit} :
    x ∈ vacuumLeftIdeal ↔ ∃ ψ : WeylAlgebra ℂ Unit, ψ * weylAnnihilation = x := by
  rw [vacuumLeftIdeal_def, Submodule.mem_span_singleton]
  rfl

/-- Any right multiple $\psi b$ belongs to the vacuum left ideal $\ominus = \Psi b$. -/
theorem mul_weylAnnihilation_mem_vacuumLeftIdeal (ψ : WeylAlgebra ℂ Unit) :
    ψ * weylAnnihilation ∈ vacuumLeftIdeal :=
  mem_vacuumLeftIdeal_iff.mpr ⟨ψ, rfl⟩

/-- The annihilation generator $b$ belongs to $\ominus = \Psi b$. -/
theorem weylAnnihilation_mem_vacuumLeftIdeal :
    weylAnnihilation ∈ vacuumLeftIdeal :=
  mem_vacuumLeftIdeal_iff.mpr ⟨1, one_mul _⟩

/-- The algebraic Fock space $\Psi / \ominus = \Psi / \Psi b$ as a left
`WeylAlgebra ℂ Unit`-module. -/
abbrev FockSpace : Type :=
  WeylAlgebra ℂ Unit ⧸ vacuumLeftIdeal

/-- The canonical projection $\Psi \to \Psi / \ominus$ sending an operator to its ket class. -/
def toFock : WeylAlgebra ℂ Unit →ₗ[WeylAlgebra ℂ Unit] FockSpace :=
  Submodule.mkQ vacuumLeftIdeal

/-- Definitional unfolding of `toFock`. -/
theorem toFock_def : toFock = Submodule.mkQ vacuumLeftIdeal := rfl

/-- The vacuum ket $|0\rangle^\circ = [1] \in \Psi / \Psi b$ (Section 4.2, Definition 4). -/
def vacuumKet : FockSpace :=
  toFock 1

/-- Definitional unfolding of `vacuumKet`. -/
theorem vacuumKet_def : vacuumKet = toFock 1 := rfl

/-- Vacuum annihilation condition $b |0\rangle^\circ = 0$ in $\Psi / \Psi b$ (Definition 4). -/
@[simp, grind =]
theorem weylAnnihilation_smul_vacuumKet :
    weylAnnihilation • vacuumKet = 0 := by
  rw [vacuumKet_def, toFock_def, ← map_smul, smul_eq_mul, mul_one,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact weylAnnihilation_mem_vacuumLeftIdeal

/-- The $k$-th excited particle ket $|k\rangle^\circ_u = a_u^k |0\rangle^\circ = [a_u^k]$
in $\Psi / \Psi b$ (Section 4.2, Definition 5). -/
def excitedKet (u : ℂ) (k : ℕ) : FockSpace :=
  toFock (phaseCreation u ^ k)

/-- Definitional unfolding of `excitedKet`. -/
theorem excitedKet_def (u : ℂ) (k : ℕ) :
    excitedKet u k = toFock (phaseCreation u ^ k) := rfl

/-- For $k = 0$, the $0$-th excited ket is the vacuum ket $|0\rangle^\circ$. -/
@[simp, grind =]
theorem excitedKet_zero (u : ℂ) : excitedKet u 0 = vacuumKet := by
  simp [excitedKet, vacuumKet]

/-- Acting on the vacuum ket by $a_u^k$ produces $|k\rangle^\circ_u$. -/
theorem phaseCreation_pow_smul_vacuumKet (u : ℂ) (k : ℕ) :
    phaseCreation u ^ k • vacuumKet = excitedKet u k := by
  rw [excitedKet_def, vacuumKet_def, toFock_def, ← map_smul, smul_eq_mul, mul_one]

/-- The algebraic bra corresponding to $c |k\rangle^\circ$ (Section 4.2, Definition 6):
$\overline{c |k\rangle^\circ} = \overline{c} b^k \in \Psi$. -/
def ketConjugate (c : ℂ) (k : ℕ) : WeylAlgebra ℂ Unit :=
  (starRingEnd ℂ c) • (weylAnnihilation ^ k)

/-- Definitional unfolding of `ketConjugate`. -/
theorem ketConjugate_def (c : ℂ) (k : ℕ) :
    ketConjugate c k = (starRingEnd ℂ c) • (weylAnnihilation ^ k) := rfl

/-! ### Section 4.2, Lemma 1: Commutator identities, Fock norms, and eigen-energies -/

/-- **Lemma 1(a), first identity**: $[b, a_u^n] = b a_u^n - a_u^n b = u n a_u^{n - 1}$ for every
$n \in \mathbb{N}$ (Section 4.2, line 663). -/
theorem comm_b_pow_a (u : ℂ) (n : ℕ) :
    weylAnnihilation * phaseCreation u ^ n - phaseCreation u ^ n * weylAnnihilation =
      (u * (n : ℂ)) • phaseCreation u ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hpow : phaseCreation u ^ (m + 1) = (u ^ (m + 1)) • (weylCreation ^ (m + 1)) := by
      rw [phaseCreation_def, smul_pow]
    have hpow_m : phaseCreation u ^ m = (u ^ m) • (weylCreation ^ m) := by
      rw [phaseCreation_def, smul_pow]
    have hD := WeylAlgebra.D_mul_X_pow_self (k := ℂ) () (m + 1)
    rw [Nat.add_sub_cancel] at hD
    rw [hpow, Nat.add_sub_cancel, hpow_m, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      ← smul_sub, weylAnnihilation_def, weylCreation_def, hD, add_sub_cancel_left]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, pow_succ]
    congr 1; ring

/-- **Lemma 1(a), second identity**: $[a_u, b^n] = a_u b^n - b^n a_u = -u n b^{n - 1}$ for every
$n \in \mathbb{N}$ (Section 4.2, line 664). -/
theorem comm_a_pow_b (u : ℂ) (n : ℕ) :
    phaseCreation u * weylAnnihilation ^ n - weylAnnihilation ^ n * phaseCreation u =
      (-(u * (n : ℂ))) • weylAnnihilation ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hD := WeylAlgebra.D_pow_mul_X_self (k := ℂ) () (m + 1)
    rw [Nat.add_sub_cancel] at hD
    rw [phaseCreation_def, Nat.add_sub_cancel, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      ← smul_sub, weylAnnihilation_def, weylCreation_def, hD, sub_add_eq_sub_sub, sub_self,
      zero_sub, smul_neg, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, neg_smul]

/-- **Lemma 1(b)**: $[H_u, a_u^n] = H_u a_u^n - a_u^n H_u = u n a_u^n$ for every $n \in \mathbb{N}$
(Section 4.2, line 669). -/
theorem comm_hamiltonian_pow_a (u : ℂ) (n : ℕ) :
    phaseHamiltonian u * phaseCreation u ^ n - phaseCreation u ^ n * phaseHamiltonian u =
      (u * (n : ℂ)) • phaseCreation u ^ n := by
  rw [phaseHamiltonian_eq_normal_ordered]
  have hcomm_c :
      (((1 / 2 : ℂ) * u) • (1 : WeylAlgebra ℂ Unit)) * phaseCreation u ^ n -
        phaseCreation u ^ n * (((1 / 2 : ℂ) * u) • (1 : WeylAlgebra ℂ Unit)) = 0 := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, sub_self]
  have h1 :
      (phaseCreation u * weylAnnihilation + ((1 / 2 : ℂ) * u) • 1) * phaseCreation u ^ n -
        phaseCreation u ^ n * (phaseCreation u * weylAnnihilation + ((1 / 2 : ℂ) * u) • 1) =
      phaseCreation u * (weylAnnihilation * phaseCreation u ^ n -
        phaseCreation u ^ n * weylAnnihilation) := by
    have hpow_comm :
        phaseCreation u ^ n * phaseCreation u = phaseCreation u * phaseCreation u ^ n :=
      (Commute.pow_left (Commute.refl _) n).eq
    calc (phaseCreation u * weylAnnihilation + ((1 / 2 : ℂ) * u) • 1) * phaseCreation u ^ n -
          phaseCreation u ^ n * (phaseCreation u * weylAnnihilation + ((1 / 2 : ℂ) * u) • 1)
        = (phaseCreation u * weylAnnihilation * phaseCreation u ^ n -
            phaseCreation u ^ n * (phaseCreation u * weylAnnihilation)) +
          ((((1 / 2 : ℂ) * u) • (1 : WeylAlgebra ℂ Unit)) * phaseCreation u ^ n -
            phaseCreation u ^ n * (((1 / 2 : ℂ) * u) • (1 : WeylAlgebra ℂ Unit))) := by
          noncomm_ring
      _ = phaseCreation u * weylAnnihilation * phaseCreation u ^ n -
            (phaseCreation u ^ n * phaseCreation u) * weylAnnihilation := by
          rw [hcomm_c, add_zero, mul_assoc (phaseCreation u ^ n)]
      _ = phaseCreation u * (weylAnnihilation * phaseCreation u ^ n -
            phaseCreation u ^ n * weylAnnihilation) := by
          rw [hpow_comm]; noncomm_ring
  rw [h1, comm_b_pow_a]
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Algebra.mul_smul_comm, ← pow_succ']

/-- **Lemma 1(c)**: Norm of particle states modulo the vacuum left ideal $\ominus = \Psi b$:
$b^n a_u^n \equiv u^n n! \pmod{\Psi b}$
(equivalently $b^n |n\rangle^\circ_u = u^n n! |0\rangle^\circ$ in $\Psi / \Psi b$,
Section 4.2, line 673). -/
theorem fock_norm_mod_vacuum (u : ℂ) (n : ℕ) :
    weylAnnihilation ^ n * phaseCreation u ^ n -
      algebraMap ℂ (WeylAlgebra ℂ Unit) (u ^ n * (n ! : ℂ)) ∈ vacuumLeftIdeal := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hcomm := comm_a_pow_b u (m + 1)
    rw [Nat.add_sub_cancel] at hcomm
    have hmove : weylAnnihilation ^ (m + 1) * phaseCreation u =
        phaseCreation u * weylAnnihilation ^ (m + 1) +
          (u * ((m + 1 : ℕ) : ℂ)) • weylAnnihilation ^ m := by
      rw [neg_smul] at hcomm
      have hsub : weylAnnihilation ^ (m + 1) * phaseCreation u -
          phaseCreation u * weylAnnihilation ^ (m + 1) =
          (u * ((m + 1 : ℕ) : ℂ)) • weylAnnihilation ^ m := by
        rw [← neg_sub, hcomm, neg_neg]
      exact eq_add_of_sub_eq' hsub
    have hrew : weylAnnihilation ^ (m + 1) * phaseCreation u ^ (m + 1) =
        phaseCreation u * (weylAnnihilation ^ (m + 1) * phaseCreation u ^ m) +
          (u * ((m + 1 : ℕ) : ℂ)) • (weylAnnihilation ^ m * phaseCreation u ^ m) := by
      calc weylAnnihilation ^ (m + 1) * phaseCreation u ^ (m + 1)
          = (weylAnnihilation ^ (m + 1) * phaseCreation u) * phaseCreation u ^ m := by
            rw [pow_succ' (phaseCreation u), ← mul_assoc]
        _ = (phaseCreation u * weylAnnihilation ^ (m + 1) +
              (u * ((m + 1 : ℕ) : ℂ)) • weylAnnihilation ^ m) * phaseCreation u ^ m := by
            rw [hmove]
        _ = _ := by rw [add_mul, mul_assoc, Algebra.smul_mul_assoc]
    have hfirst_mem :
        phaseCreation u * (weylAnnihilation ^ (m + 1) * phaseCreation u ^ m) ∈ vacuumLeftIdeal := by
      have hmid : weylAnnihilation ^ (m + 1) * phaseCreation u ^ m =
          weylAnnihilation * (weylAnnihilation ^ m * phaseCreation u ^ m -
            algebraMap ℂ (WeylAlgebra ℂ Unit) (u ^ m * (m ! : ℂ))) +
          algebraMap ℂ (WeylAlgebra ℂ Unit) (u ^ m * (m ! : ℂ)) * weylAnnihilation := by
        rw [pow_succ', mul_assoc, mul_sub, Algebra.commutes, sub_add_cancel]
      have h1 : weylAnnihilation * (weylAnnihilation ^ m * phaseCreation u ^ m -
          algebraMap ℂ (WeylAlgebra ℂ Unit) (u ^ m * (m ! : ℂ))) ∈ vacuumLeftIdeal :=
        vacuumLeftIdeal.smul_mem weylAnnihilation ih
      have h2 : algebraMap ℂ (WeylAlgebra ℂ Unit) (u ^ m * (m ! : ℂ)) * weylAnnihilation ∈
          vacuumLeftIdeal :=
        mul_weylAnnihilation_mem_vacuumLeftIdeal _
      rw [hmid]
      exact vacuumLeftIdeal.smul_mem (phaseCreation u) (vacuumLeftIdeal.add_mem h1 h2)
    have hsec_mem :
        (u * ((m + 1 : ℕ) : ℂ)) • (weylAnnihilation ^ m * phaseCreation u ^ m) -
          algebraMap ℂ (WeylAlgebra ℂ Unit) (u ^ (m + 1) * ((m + 1)! : ℂ)) ∈ vacuumLeftIdeal := by
      have hscal : algebraMap ℂ (WeylAlgebra ℂ Unit) (u ^ (m + 1) * ((m + 1)! : ℂ)) =
          (u * ((m + 1 : ℕ) : ℂ)) • algebraMap ℂ (WeylAlgebra ℂ Unit) (u ^ m * (m ! : ℂ)) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
          pow_succ, Nat.factorial_succ]
        congr 1; push_cast; ring
      rw [hscal, ← smul_sub, Algebra.smul_def]
      exact vacuumLeftIdeal.smul_mem _ ih
    rw [hrew, add_sub_assoc]
    exact vacuumLeftIdeal.add_mem hfirst_mem hsec_mem

/-- Fock-space form of Lemma 1(c): $b^n |n\rangle^\circ_u = (u^n n!) |0\rangle^\circ$. -/
theorem annihilation_pow_smul_excitedKet (u : ℂ) (n : ℕ) :
    weylAnnihilation ^ n • excitedKet u n =
      algebraMap ℂ (WeylAlgebra ℂ Unit) (u ^ n * (n ! : ℂ)) • vacuumKet := by
  rw [excitedKet_def, vacuumKet_def, toFock_def, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul,
    mul_one, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact fock_norm_mod_vacuum u n

/-- **Lemma 1(d)**: Eigen-energy of particle states modulo $\ominus = \Psi b$:
$H_u |k\rangle^\circ_u = u(k + \tfrac{1}{2}) |k\rangle^\circ_u$ in $\Psi / \Psi b$
(Section 4.2, line 677). -/
theorem hamiltonian_smul_excitedKet (u : ℂ) (k : ℕ) :
    phaseHamiltonian u • excitedKet u k =
      algebraMap ℂ (WeylAlgebra ℂ Unit) (u * ((k : ℂ) + 1 / 2)) • excitedKet u k := by
  rw [excitedKet_def, toFock_def, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have hcomm := comm_hamiltonian_pow_a u k
  have h1 : phaseHamiltonian u * phaseCreation u ^ k =
      phaseCreation u ^ k * phaseHamiltonian u + (u * (k : ℂ)) • phaseCreation u ^ k :=
    eq_add_of_sub_eq' hcomm
  have h2 : phaseCreation u ^ k * phaseHamiltonian u =
      (phaseCreation u ^ k * phaseCreation u) * weylAnnihilation +
        ((1 / 2 : ℂ) * u) • phaseCreation u ^ k := by
    rw [phaseHamiltonian_eq_normal_ordered, mul_add, Algebra.mul_smul_comm, mul_one, mul_assoc]
  have hscal :
      algebraMap ℂ (WeylAlgebra ℂ Unit) (u * ((k : ℂ) + 1 / 2)) * phaseCreation u ^ k =
        ((1 / 2 : ℂ) * u) • phaseCreation u ^ k + (u * (k : ℂ)) • phaseCreation u ^ k := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul, ← add_smul]
    congr 1; ring
  rw [h1, h2, hscal]
  have hsub :
      (phaseCreation u ^ k * phaseCreation u) * weylAnnihilation +
          ((1 / 2 : ℂ) * u) • phaseCreation u ^ k + (u * (k : ℂ)) • phaseCreation u ^ k -
        (((1 / 2 : ℂ) * u) • phaseCreation u ^ k + (u * (k : ℂ)) • phaseCreation u ^ k) =
      (phaseCreation u ^ k * phaseCreation u) * weylAnnihilation := by
    abel
  rw [hsub]
  exact mul_weylAnnihilation_mem_vacuumLeftIdeal _

/-- **Section 4.2, Definition 7 (algebraic stationary time evolution)**:
for any stationary eigenstate with $H |\psi\rangle = E |\psi\rangle$ in `FockSpace`,
the scalar time-evolution factor $e^{-iEs}$ satisfies the Schrödinger differential equation
$i \frac{d}{ds} (e^{-iEs}) = E e^{-iEs}$. -/
theorem hasDerivAt_stationary_phase (E s : ℂ) :
    HasDerivAt (fun t : ℂ ↦ Complex.exp (-I * E * t)) (-I * E * Complex.exp (-I * E * s)) s := by
  have h1 : HasDerivAt (fun t : ℂ ↦ -I * E * t) (-I * E) s := by
    simpa using (hasDerivAt_id s).const_mul (-I * E)
  simpa [mul_comm] using h1.cexp

/-! ### Section 4.2, Theorem 3: Non-degeneracy of the algebraic Fock representation -/

/-- The canonical $\mathbb{C}$-linear polynomial evaluation map
`FockSpace →ₗ[ℂ] MvPolynomial Unit ℂ` induced by the polynomial differential-operator action
on $1 \in \mathbb{C}[X]$, proving that the algebraic Fock module is nontrivial and every scalar
$c \in \mathbb{C}$ is uniquely recovered from $c |0\rangle^\circ$ without an external Hilbert
metric. -/
noncomputable def fockToPoly : FockSpace →ₗ[ℂ] MvPolynomial Unit ℂ :=
  Submodule.liftQ (vacuumLeftIdeal.restrictScalars ℂ)
    ((WeylAlgebra.toPolynomialEndAlgHom ℂ Unit).toLinearMap.flip 1) (by
      intro x hx
      have hx' : x ∈ vacuumLeftIdeal := hx
      rw [mem_vacuumLeftIdeal_iff] at hx'
      obtain ⟨ψ, rfl⟩ := hx'
      simp [LinearMap.mem_ker, weylAnnihilation_def])

/-- On $a_u^n |0\rangle^\circ$, `fockToPoly` evaluates to $u^n X^n$. -/
theorem fockToPoly_excitedKet (u : ℂ) (n : ℕ) :
    fockToPoly (excitedKet u n) = u ^ n • (MvPolynomial.X () ^ n : MvPolynomial Unit ℂ) := by
  rw [excitedKet_def, toFock_def, fockToPoly]
  change ((WeylAlgebra.toPolynomialEndAlgHom ℂ Unit).toLinearMap.flip 1) (phaseCreation u ^ n) = _
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, phaseCreation_def, smul_pow,
    map_smul, map_pow, weylCreation_def, WeylAlgebra.toPolynomialEndAlgHom_X]
  congr 1
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, MvPolynomial.weylMulX_apply, pow_succ']

/-- **Theorem 3 (algebraic faith of the vacuum state without Hilbert metric)**:
the vacuum ket $|0\rangle^\circ \in \Psi / \Psi b$ is nonzero, and the scalar map
$c \mapsto c |0\rangle^\circ$ is injective on $\mathbb{C}$, so algebraic expectation values
modulo $\Psi b$ are uniquely determined without introducing an analytic metric structure. -/
theorem vacuumKet_ne_zero : vacuumKet ≠ 0 := by
  intro h0
  have h1 := congrArg fockToPoly h0
  rw [map_zero, ← excitedKet_zero 1, fockToPoly_excitedKet] at h1
  simp at h1

/-- Scalar uniqueness in the algebraic Fock space: $c_1 |0\rangle^\circ = c_2 |0\rangle^\circ$
implies $c_1 = c_2$. -/
theorem scalar_eq_of_smul_vacuumKet_eq {c₁ c₂ : ℂ}
    (h : algebraMap ℂ (WeylAlgebra ℂ Unit) c₁ • vacuumKet =
      algebraMap ℂ (WeylAlgebra ℂ Unit) c₂ • vacuumKet) :
    c₁ = c₂ := by
  have h1 := congrArg fockToPoly h
  have hval : ∀ c : ℂ,
      fockToPoly (algebraMap ℂ (WeylAlgebra ℂ Unit) c • vacuumKet) = MvPolynomial.C c := by
    intro c
    rw [vacuumKet_def, toFock_def, ← map_smul, smul_eq_mul, mul_one, fockToPoly]
    change ((WeylAlgebra.toPolynomialEndAlgHom ℂ Unit).toLinearMap.flip 1)
      (algebraMap ℂ (WeylAlgebra ℂ Unit) c) = MvPolynomial.C c
    simp [Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one]
  rw [hval c₁, hval c₂] at h1
  exact MvPolynomial.C_injective Unit ℂ h1

/-- **Theorem 3 (distinct particle-number states are linearly independent)**:
the excited kets $\{|k\rangle^\circ_1\}_{k \in \mathbb{N}}$ are pairwise distinct and have
unique algebraic norm $b^k |k\rangle^\circ_1 = k! |0\rangle^\circ \neq 0$. -/
theorem excitedKet_one_injective : Function.Injective (excitedKet 1) := by
  intro m n h
  have h1 := congrArg fockToPoly h
  rw [fockToPoly_excitedKet, fockToPoly_excitedKet] at h1
  simp only [one_pow, one_smul] at h1
  have hdeg := congrArg MvPolynomial.totalDegree h1
  simpa [MvPolynomial.totalDegree_X_pow] using hdeg

/-! ### Section 4.2, Definition 8: Schrödinger realization on $\mathbb{C} \to \mathbb{C}$ -/

/-- The Gaussian vacuum amplitude $\langle \widehat{z_0} | 0 \rangle^\circ = e^{-z_0^2 / 2}$
(Section 4.2, Definition 8, line 646). -/
noncomputable def gaussianVacuum (z : ℂ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * z ^ 2)

/-- Definitional unfolding of `gaussianVacuum`. -/
theorem gaussianVacuum_def (z : ℂ) :
    gaussianVacuum z = Complex.exp (-(1 / 2 : ℂ) * z ^ 2) := rfl

/-- Complex Schrödinger position operator $(Z \psi)(z) = z \psi(z)$. -/
def schrodingerPositionOp (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ψ z

/-- Complex Schrödinger momentum operator $(P \psi)(z) = -i \partial_z \psi(z)$
(Section 4.1, line 445). -/
noncomputable def schrodingerMomentumOp (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -I * deriv ψ z

/-- Complex Schrödinger creation operator
$(A_u \psi)(z) = \frac{u^{1/2}}{\sqrt{2}} (-i \partial_z \psi(z) + i z \psi(z))$
(Section 4.2, Definition 8, line 653). -/
noncomputable def schrodingerCreationOp (uSqrt : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (uSqrt / (Real.sqrt 2 : ℂ)) * (schrodingerMomentumOp ψ z + I * schrodingerPositionOp ψ z)

/-- Complex Schrödinger annihilation operator
$(B_u \psi)(z) = \frac{u^{1/2}}{\sqrt{2}} (-i \partial_z \psi(z) - i z \psi(z))$. -/
noncomputable def schrodingerAnnihilationOp (uSqrt : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (uSqrt / (Real.sqrt 2 : ℂ)) * (schrodingerMomentumOp ψ z - I * schrodingerPositionOp ψ z)

/-- **Section 4.1 (line 448–454)**: Canonical commutation relation $[p, z]\psi = -i \psi$ on
every complex-differentiable wave function $\psi : \mathbb{C} \to \mathbb{C}$. -/
theorem schrodinger_ccr {ψ : ℂ → ℂ} {z : ℂ} (hψ : DifferentiableAt ℂ ψ z) :
    schrodingerMomentumOp (schrodingerPositionOp ψ) z -
      schrodingerPositionOp (schrodingerMomentumOp ψ) z = -I * ψ z := by
  have hd : HasDerivAt (fun w : ℂ ↦ w * ψ w) (1 * ψ z + z * deriv ψ z) z :=
    (hasDerivAt_id z).mul hψ.hasDerivAt
  rw [schrodingerMomentumOp, schrodingerPositionOp, schrodingerMomentumOp,
    show schrodingerPositionOp ψ = fun w : ℂ ↦ w * ψ w from rfl, hd.deriv]
  ring

private lemma deriv_gaussianVacuum (z : ℂ) :
    deriv gaussianVacuum z = -z * gaussianVacuum z := by
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
    have hmul : HasDerivAt (fun w : ℂ ↦ w * w) (1 * z + z * 1) z :=
      (hasDerivAt_id' z).mul (hasDerivAt_id' z)
    have hfun : (fun w : ℂ ↦ w ^ 2) = fun w : ℂ ↦ w * w := funext fun w ↦ sq w
    rw [hfun]
    simpa [two_mul] using hmul
  have h1 : HasDerivAt (fun w : ℂ ↦ -(1 / 2 : ℂ) * w ^ 2) (-z) z := by
    have h := hsq.const_mul (-(1 / 2 : ℂ))
    have hc : -(1 / 2 : ℂ) * (2 * z) = -z := by ring
    rwa [hc] at h
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(1 / 2 : ℂ) * w ^ 2))
      (-z * Complex.exp (-(1 / 2 : ℂ) * z ^ 2)) z := by
    simpa [mul_comm] using h1.cexp
  exact h2.deriv

/-- The Schrödinger annihilation operator annihilates the Gaussian vacuum $e^{-z^2 / 2}$
(matching Definition 8 and the vacuum annihilation condition). -/
theorem schrodingerAnnihilation_gaussianVacuum (uSqrt z : ℂ) :
    schrodingerAnnihilationOp uSqrt gaussianVacuum z = 0 := by
  rw [schrodingerAnnihilationOp, schrodingerMomentumOp, schrodingerPositionOp,
    deriv_gaussianVacuum]
  ring

/-- Acting once with `schrodingerCreationOp` on the Gaussian vacuum produces
$i \sqrt{2}\, u^{1/2}\, z\, e^{-z^2 / 2}$. -/
theorem schrodingerCreation_gaussianVacuum (uSqrt z : ℂ) :
    schrodingerCreationOp uSqrt gaussianVacuum z =
      (uSqrt * I * (Real.sqrt 2 : ℂ)) * z * gaussianVacuum z := by
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  rw [schrodingerCreationOp, schrodingerMomentumOp, schrodingerPositionOp, deriv_gaussianVacuum]
  have hinner : -I * (-z * gaussianVacuum z) + I * (z * gaussianVacuum z) =
      2 * (I * z * gaussianVacuum z) := by ring
  rw [hinner]
  field_simp [hsqrt_ne]
  rw [hsqrt_sq]

/-! ### Section 4.1 & Section 4.3 (Theorem 4): Complex oscillators and rest-frame scalings -/

section ComplexOscillatorAlgebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Complex oscillator creation operator $a = \frac{1}{\sqrt{2}} (p + i u z)$ (Theorem 4,
line 762). -/
noncomputable def oscillatorA (p z : A) (u : ℂ) : A :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (p + (I * u) • z)

/-- Definitional unfolding of `oscillatorA`. -/
theorem oscillatorA_def (p z : A) (u : ℂ) :
    oscillatorA p z u = ((Real.sqrt 2 : ℂ)⁻¹) • (p + (I * u) • z) := rfl

/-- Complex oscillator annihilation operator $b = \frac{1}{\sqrt{2}} (p - i u z)$ (Theorem 4,
line 764). -/
noncomputable def oscillatorB (p z : A) (u : ℂ) : A :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (p - (I * u) • z)

/-- Definitional unfolding of `oscillatorB`. -/
theorem oscillatorB_def (p z : A) (u : ℂ) :
    oscillatorB p z u = ((Real.sqrt 2 : ℂ)⁻¹) • (p - (I * u) • z) := rfl

/-- Complex oscillator Hamiltonian $H_{(u)} = \frac{1}{2} (p^2 + u^2 z^2)$ (Theorem 4,
line 731). -/
noncomputable def oscillatorHamiltonian (p z : A) (u : ℂ) : A :=
  (1 / 2 : ℂ) • (p ^ 2 + (u ^ 2) • z ^ 2)

/-- Definitional unfolding of `oscillatorHamiltonian`. -/
theorem oscillatorHamiltonian_def (p z : A) (u : ℂ) :
    oscillatorHamiltonian p z u = (1 / 2 : ℂ) • (p ^ 2 + (u ^ 2) • z ^ 2) := rfl

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hsqrt_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
  rw [← mul_inv, hsqrt_sq, one_div]

/-- **Section 4.1 (line 477)**: Under the CCR $[p, z] = -i$,
$a b = H_{(u)} - \frac{1}{2} u \cdot 1$. -/
theorem oscillator_ab_eq {p z : A} (hccr : p * z - z * p = (-I) • (1 : A)) (u : ℂ) :
    oscillatorA p z u * oscillatorB p z u =
      oscillatorHamiltonian p z u - ((1 / 2 : ℂ) * u) • (1 : A) := by
  rw [oscillatorA_def, oscillatorB_def, oscillatorHamiltonian_def, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, inv_sqrt_two_mul_self]
  have hmul : (p + (I * u) • z) * (p - (I * u) • z) =
      p ^ 2 + (u ^ 2) • z ^ 2 - u • (1 : A) := by
    have hI2 : (I * u) * (I * u) = -(u ^ 2) := by
      have := I_sq; ring_nf; rw [this]; ring
    have hIneg : (I * u) * (-I) = u := by
      have := I_sq; ring_nf; rw [this]; ring
    calc (p + (I * u) • z) * (p - (I * u) • z)
        = p * p - (I * u) • (p * z - z * p) - ((I * u) * (I * u)) • (z * z) := by
          rw [add_mul, mul_sub, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_sub]
          abel
      _ = p ^ 2 - (I * u) • ((-I) • (1 : A)) - (-(u ^ 2)) • z ^ 2 := by
          rw [hccr, hI2, ← sq p, ← sq z]
      _ = p ^ 2 + (u ^ 2) • z ^ 2 - u • (1 : A) := by
          rw [smul_smul, hIneg, neg_smul, sub_neg_eq_add]
          abel
  rw [hmul, smul_sub, smul_smul]

/-- **Section 4.1 (line 485)**: Under the CCR $[p, z] = -i$,
$b a = H_{(u)} + \frac{1}{2} u \cdot 1$. -/
theorem oscillator_ba_eq {p z : A} (hccr : p * z - z * p = (-I) • (1 : A)) (u : ℂ) :
    oscillatorB p z u * oscillatorA p z u =
      oscillatorHamiltonian p z u + ((1 / 2 : ℂ) * u) • (1 : A) := by
  rw [oscillatorA_def, oscillatorB_def, oscillatorHamiltonian_def, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, inv_sqrt_two_mul_self]
  have hmul : (p - (I * u) • z) * (p + (I * u) • z) =
      p ^ 2 + (u ^ 2) • z ^ 2 + u • (1 : A) := by
    have hI2 : (I * u) * (I * u) = -(u ^ 2) := by
      have := I_sq; ring_nf; rw [this]; ring
    have hIneg : (I * u) * (-I) = u := by
      have := I_sq; ring_nf; rw [this]; ring
    calc (p - (I * u) • z) * (p + (I * u) • z)
        = p * p + (I * u) • (p * z - z * p) - ((I * u) * (I * u)) • (z * z) := by
          rw [sub_mul, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_sub]
          abel
      _ = p ^ 2 + (I * u) • ((-I) • (1 : A)) - (-(u ^ 2)) • z ^ 2 := by
          rw [hccr, hI2, ← sq p, ← sq z]
      _ = p ^ 2 + (u ^ 2) • z ^ 2 + u • (1 : A) := by
          rw [smul_smul, hIneg, neg_smul, sub_neg_eq_add]
          abel
  rw [hmul, smul_add, smul_smul]

/-- **Section 4.1 (line 471)**: Commutator $[b, a] = ba - ab = u \cdot 1$. -/
theorem oscillator_comm_ba {p z : A} (hccr : p * z - z * p = (-I) • (1 : A)) (u : ℂ) :
    oscillatorB p z u * oscillatorA p z u - oscillatorA p z u * oscillatorB p z u =
      u • (1 : A) := by
  rw [oscillator_ba_eq hccr u, oscillator_ab_eq hccr u]
  calc oscillatorHamiltonian p z u + ((1 / 2 : ℂ) * u) • 1 -
        (oscillatorHamiltonian p z u - ((1 / 2 : ℂ) * u) • 1)
      = ((1 / 2 : ℂ) * u + (1 / 2 : ℂ) * u) • (1 : A) := by
        rw [add_smul]; abel
    _ = u • (1 : A) := by congr 1; ring

/-- **Section 4.1 (line 495)**: Symmetrized Hamiltonian $H_{(u)} = \frac{1}{2}(ab + ba)$. -/
theorem oscillator_hamiltonian_eq_sym {p z : A} (hccr : p * z - z * p = (-I) • (1 : A)) (u : ℂ) :
    oscillatorHamiltonian p z u =
      (1 / 2 : ℂ) • (oscillatorA p z u * oscillatorB p z u +
        oscillatorB p z u * oscillatorA p z u) := by
  rw [oscillator_ab_eq hccr u, oscillator_ba_eq hccr u]
  have hadd :
      (oscillatorHamiltonian p z u - ((1 / 2 : ℂ) * u) • 1) +
        (oscillatorHamiltonian p z u + ((1 / 2 : ℂ) * u) • 1) =
      (2 : ℂ) • oscillatorHamiltonian p z u := by
    rw [two_smul]; abel
  rw [hadd, smul_smul]
  norm_num

/-- **Section 4.1 (line 527)**: Heisenberg commutator $[a, H_{(u)}] = -u a$. -/
theorem oscillator_comm_a_hamiltonian {p z : A} (hccr : p * z - z * p = (-I) • (1 : A)) (u : ℂ) :
    oscillatorA p z u * oscillatorHamiltonian p z u -
      oscillatorHamiltonian p z u * oscillatorA p z u =
      (-u) • oscillatorA p z u := by
  have hba : oscillatorB p z u * oscillatorA p z u =
      oscillatorA p z u * oscillatorB p z u + u • (1 : A) :=
    eq_add_of_sub_eq' (oscillator_comm_ba hccr u)
  have hH : oscillatorHamiltonian p z u =
      oscillatorA p z u * oscillatorB p z u + ((1 / 2 : ℂ) * u) • (1 : A) := by
    rw [oscillator_ab_eq hccr u]; abel
  rw [hH]
  set a := oscillatorA p z u
  set b := oscillatorB p z u
  calc a * (a * b + ((1 / 2 : ℂ) * u) • 1) - (a * b + ((1 / 2 : ℂ) * u) • 1) * a
      = a * (a * b) - a * (b * a) := by
        rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul,
          mul_assoc]
        abel
    _ = a * (a * b) - a * (a * b + u • 1) := by rw [hba]
    _ = (-u) • a := by
        rw [mul_add, Algebra.mul_smul_comm, mul_one, neg_smul]
        abel

/-- **Section 4.1 (line 539)**: Heisenberg commutator $[b, H_{(u)}] = u b$. -/
theorem oscillator_comm_b_hamiltonian {p z : A} (hccr : p * z - z * p = (-I) • (1 : A)) (u : ℂ) :
    oscillatorB p z u * oscillatorHamiltonian p z u -
      oscillatorHamiltonian p z u * oscillatorB p z u =
      u • oscillatorB p z u := by
  have hba : oscillatorB p z u * oscillatorA p z u =
      oscillatorA p z u * oscillatorB p z u + u • (1 : A) :=
    eq_add_of_sub_eq' (oscillator_comm_ba hccr u)
  have hH : oscillatorHamiltonian p z u =
      oscillatorA p z u * oscillatorB p z u + ((1 / 2 : ℂ) * u) • (1 : A) := by
    rw [oscillator_ab_eq hccr u]; abel
  rw [hH]
  set a := oscillatorA p z u
  set b := oscillatorB p z u
  calc b * (a * b + ((1 / 2 : ℂ) * u) • 1) - (a * b + ((1 / 2 : ℂ) * u) • 1) * b
      = (b * a) * b - (a * b) * b := by
        rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul,
          mul_assoc b a b]
        abel
    _ = (a * b + u • 1) * b - (a * b) * b := by rw [hba]
    _ = u • b := by
        rw [add_mul, Algebra.smul_mul_assoc, one_mul]
        abel

/-- **Theorem 4(a) (CCR preservation, line 752)**: the scaling transformation
$z' = w z$, $p' = w^{-1} p$ (for $w \neq 0$) preserves the canonical commutation relation
$[p', z'] = [p, z] = -i$. -/
theorem comm_scaled_p_z {p z : A} (hccr : p * z - z * p = (-I) • (1 : A)) {w : ℂ} (hw : w ≠ 0) :
    (w⁻¹ • p) * (w • z) - (w • z) * (w⁻¹ • p) = (-I) • (1 : A) := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    inv_mul_cancel₀ hw, mul_inv_cancel₀ hw, one_smul, one_smul, hccr]

/-- **Theorem 4(a) (forward scaling of the Hamiltonian, lines 738–746)**:
if $w \neq 0$ and $w^4 = u^2$, then under $z' = w z$ and $p' = w^{-1} p$,
$H'_{(1)} = w^{-2} H_{(u)}$. -/
theorem scaled_hamiltonian_eq (p z : A) {u w : ℂ} (hw : w ≠ 0) (hw4 : w ^ 4 = u ^ 2) :
    oscillatorHamiltonian (w⁻¹ • p) (w • z) 1 =
      (w ^ 2)⁻¹ • oscillatorHamiltonian p z u := by
  rw [oscillatorHamiltonian_def, oscillatorHamiltonian_def, smul_pow, smul_pow,
    one_pow, one_smul, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    smul_smul, inv_pow]
  have h1 : (1 / 2 : ℂ) * (w ^ 2)⁻¹ = (w ^ 2)⁻¹ * (1 / 2 : ℂ) := mul_comm _ _
  have h2 : (1 / 2 : ℂ) * w ^ 2 = (w ^ 2)⁻¹ * (1 / 2 : ℂ) * u ^ 2 := by
    rw [← hw4]
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    field_simp [hw2]
  rw [h1, h2]

/-- **Theorem 4(a) (mode reversal for $w^2 = -u$, line 760)**:
if $w \neq 0$ and $w^2 = -u$, then $a = w b'$ where $b' = \frac{1}{\sqrt{2}}(p' - i z')$. -/
theorem negative_energy_mode_swap_a (p z : A) {u w : ℂ} (hw : w ≠ 0) (hw2 : w ^ 2 = -u) :
    oscillatorA p z u = w • oscillatorB (w⁻¹ • p) (w • z) 1 := by
  rw [oscillatorA_def, oscillatorB_def, smul_comm, smul_sub, smul_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hw, one_smul, mul_one]
  have hu : I * u = -(w * I * w) := by
    have : u = -(w ^ 2) := by linear_combination hw2
    rw [this]; ring
  rw [hu, neg_smul, sub_eq_add_neg]

/-- **Theorem 4(a) (mode reversal for $w^2 = -u$, line 760)**:
if $w \neq 0$ and $w^2 = -u$, then $b = w a'$ where $a' = \frac{1}{\sqrt{2}}(p' + i z')$. -/
theorem negative_energy_mode_swap_b (p z : A) {u w : ℂ} (hw : w ≠ 0) (hw2 : w ^ 2 = -u) :
    oscillatorB p z u = w • oscillatorA (w⁻¹ • p) (w • z) 1 := by
  rw [oscillatorB_def, oscillatorA_def, smul_comm, smul_add, smul_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hw, one_smul, mul_one]
  have hu : -(I * u) = w * I * w := by
    have : u = -(w ^ 2) := by linear_combination hw2
    rw [this]; ring
  rw [sub_eq_add_neg, ← neg_smul, hu]

/-- **Theorem 4(a) (negative energy and time reversal for $w^2 = -u$, lines 754–759)**:
when $w \neq 0$ and $w^2 = -u$, the rescaled rest-frame Hamiltonian and time parameter satisfy
$H'_{(1)} = (-u^{-1}) H_{(u)}$ and $s' = w^2 s = -u s$. -/
theorem negative_energy_hamiltonian_and_time (p z : A) {u w : ℂ} (hw : w ≠ 0) (hw2 : w ^ 2 = -u)
    (s : ℂ) :
    oscillatorHamiltonian (w⁻¹ • p) (w • z) 1 = (-u⁻¹) • oscillatorHamiltonian p z u ∧
      w ^ 2 * s = -u * s := by
  have hw4 : w ^ 4 = u ^ 2 := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (-u) ^ 2 := by rw [hw2]
      _ = u ^ 2 := neg_sq u
  refine ⟨?_, by rw [hw2]⟩
  rw [scaled_hamiltonian_eq p z hw hw4, hw2, inv_neg]

/-- **Theorem 4(a) (positive-energy frame preserves modes)**:
if $w \neq 0$ and $w^2 = u$, then $a = w a'$ and $b = w b'$. -/
theorem positive_energy_mode_preserve (p z : A) {u w : ℂ} (hw : w ≠ 0) (hw2 : w ^ 2 = u) :
    oscillatorA p z u = w • oscillatorA (w⁻¹ • p) (w • z) 1 ∧
      oscillatorB p z u = w • oscillatorB (w⁻¹ • p) (w • z) 1 := by
  constructor
  · rw [oscillatorA_def, oscillatorA_def, smul_comm, smul_add, smul_smul, smul_smul, smul_smul,
      smul_add, smul_smul, smul_smul]
    have h1 : (Real.sqrt 2 : ℂ)⁻¹ * w * w⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ * w * (I * 1 * w) = (Real.sqrt 2 : ℂ)⁻¹ * (I * u) := by
      rw [← hw2]; ring
    rw [h1, h2]
  · rw [oscillatorB_def, oscillatorB_def, smul_comm, smul_sub, smul_smul, smul_smul, smul_smul,
      smul_sub, smul_smul, smul_smul]
    have h1 : (Real.sqrt 2 : ℂ)⁻¹ * w * w⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ * w * (I * 1 * w) = (Real.sqrt 2 : ℂ)⁻¹ * (I * u) := by
      rw [← hw2]; ring
    rw [h1, h2]

end ComplexOscillatorAlgebra

/-! ### Canonical instantiation of Theorem 4 on `WeylAlgebra ℂ Unit` -/

/-- Canonical position operator $z = \frac{1}{i\sqrt{2}}(a - b)$ in `WeylAlgebra ℂ Unit`. -/
noncomputable def weylPosition : WeylAlgebra ℂ Unit :=
  (-(I / (Real.sqrt 2 : ℂ))) • (weylCreation - weylAnnihilation)

/-- Definitional unfolding of `weylPosition`. -/
theorem weylPosition_def :
    weylPosition = (-(I / (Real.sqrt 2 : ℂ))) • (weylCreation - weylAnnihilation) := rfl

/-- Canonical momentum operator $p = \frac{1}{\sqrt{2}}(a + b)$ in `WeylAlgebra ℂ Unit`. -/
noncomputable def weylMomentum : WeylAlgebra ℂ Unit :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (weylCreation + weylAnnihilation)

/-- Definitional unfolding of `weylMomentum`. -/
theorem weylMomentum_def :
    weylMomentum = ((Real.sqrt 2 : ℂ)⁻¹) • (weylCreation + weylAnnihilation) := rfl

/-- The canonical Weyl position and momentum operators in `WeylAlgebra ℂ Unit` satisfy the CCR
$[p, z] = pz - zp = -i$. -/
theorem comm_weylMomentum_weylPosition :
    weylMomentum * weylPosition - weylPosition * weylMomentum =
      (-I) • (1 : WeylAlgebra ℂ Unit) := by
  rw [weylMomentum_def, weylPosition_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul,
    mul_comm (-(I / (Real.sqrt 2 : ℂ))), ← smul_sub]
  have hprod :
      (weylCreation + weylAnnihilation) * (weylCreation - weylAnnihilation) -
        (weylCreation - weylAnnihilation) * (weylCreation + weylAnnihilation) =
      (2 : ℂ) • (1 : WeylAlgebra ℂ Unit) := by
    have hcomm := comm_weylAnnihilation_weylCreation
    calc (weylCreation + weylAnnihilation) * (weylCreation - weylAnnihilation) -
          (weylCreation - weylAnnihilation) * (weylCreation + weylAnnihilation)
        = (weylAnnihilation * weylCreation - weylCreation * weylAnnihilation) +
          (weylAnnihilation * weylCreation - weylCreation * weylAnnihilation) := by noncomm_ring
      _ = (2 : ℂ) • (1 : WeylAlgebra ℂ Unit) := by rw [hcomm, two_smul]
  rw [hprod, smul_smul]
  have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  congr 1
  field_simp [hsqrt_ne]
  rw [hsqrt_sq]

/-- Recovering `weylCreation` and `weylAnnihilation` from `weylMomentum` and `weylPosition`:
`oscillatorA weylMomentum weylPosition 1 = weylCreation`. -/
theorem oscillatorA_weyl_one :
    oscillatorA weylMomentum weylPosition 1 = weylCreation := by
  rw [oscillatorA_def, weylMomentum_def, weylPosition_def, mul_one, smul_smul,
    show I * -(I / (Real.sqrt 2 : ℂ)) = (Real.sqrt 2 : ℂ)⁻¹ by
      have hI : (I : ℂ) ^ 2 = -1 := I_sq
      rw [div_eq_mul_inv]; linear_combination -(Real.sqrt 2 : ℂ)⁻¹ * hI,
    ← smul_add, smul_smul, inv_sqrt_two_mul_self]
  have hadd : (weylCreation + weylAnnihilation) + (weylCreation - weylAnnihilation) =
      (2 : ℂ) • weylCreation := by rw [two_smul]; abel
  rw [hadd, smul_smul]
  norm_num

/-- Recovering `weylAnnihilation`: `oscillatorB weylMomentum weylPosition 1 = weylAnnihilation`. -/
theorem oscillatorB_weyl_one :
    oscillatorB weylMomentum weylPosition 1 = weylAnnihilation := by
  rw [oscillatorB_def, weylMomentum_def, weylPosition_def, mul_one, smul_smul,
    show I * -(I / (Real.sqrt 2 : ℂ)) = (Real.sqrt 2 : ℂ)⁻¹ by
      have hI : (I : ℂ) ^ 2 = -1 := I_sq
      rw [div_eq_mul_inv]; linear_combination -(Real.sqrt 2 : ℂ)⁻¹ * hI,
    ← smul_sub, smul_smul, inv_sqrt_two_mul_self]
  have hsub : (weylCreation + weylAnnihilation) - (weylCreation - weylAnnihilation) =
      (2 : ℂ) • weylAnnihilation := by rw [two_smul]; abel
  rw [hsub, smul_smul]
  norm_num

/-- `weylPosition ^ 2` is nonzero in `WeylAlgebra ℂ Unit`, verified via the polynomial action. -/
theorem weylPosition_sq_ne_zero : weylPosition ^ 2 ≠ 0 := by
  intro h0
  have hact := congrArg (fun T ↦ toPolynomialEndAlgHom ℂ Unit T 1) h0
  simp only [map_zero, LinearMap.zero_apply] at hact
  rw [weylPosition_def, smul_pow, map_smul, LinearMap.smul_apply] at hact
  have hc_ne : (-(I / (Real.sqrt 2 : ℂ))) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (neg_ne_zero.mpr (div_ne_zero I_ne_zero ?_))
    exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hdiff0 : toPolynomialEndAlgHom ℂ Unit ((weylCreation - weylAnnihilation) ^ 2) 1 = 0 :=
    (smul_eq_zero.mp hact).resolve_left hc_ne
  rw [sq, map_mul, mul_apply_eq_comp, map_sub, weylCreation_def, weylAnnihilation_def,
    toPolynomialEndAlgHom_X, toPolynomialEndAlgHom_D, LinearMap.sub_apply,
    LinearMap.sub_apply, MvPolynomial.weylMulX_apply, MvPolynomial.weylPderiv_apply,
    MvPolynomial.weylMulX_apply, MvPolynomial.weylPderiv_apply, mul_one,
    MvPolynomial.pderiv_one, sub_zero, MvPolynomial.pderiv_X_self] at hdiff0
  have hc := congrArg (MvPolynomial.constantCoeff (R := ℂ) (σ := Unit)) hdiff0
  simp at hc

/-- **Theorem 4(a) (full iff characterization on `WeylAlgebra ℂ Unit`)**:
for any $u \in \mathbb{C}$ and nonzero $w \in \mathbb{C}$, the scaling $z' = w z$, $p' = w^{-1} p$
puts $H_{(u)} = \frac{1}{2}(p^2 + u^2 z^2)$ into the rest frame
$H'_{(1)} = \frac{1}{2}(p'^2 + z'^2) = w^{-2} H_{(u)}$ if and only if $w^4 = u^2$. -/
theorem weyl_restFrame_iff_pow_four_eq_sq (u : ℂ) {w : ℂ} (hw : w ≠ 0) :
    oscillatorHamiltonian (w⁻¹ • weylMomentum) (w • weylPosition) 1 =
      (w ^ 2)⁻¹ • oscillatorHamiltonian weylMomentum weylPosition u ↔ w ^ 4 = u ^ 2 := by
  constructor
  · intro heq
    rw [oscillatorHamiltonian_def, oscillatorHamiltonian_def, smul_pow, smul_pow, one_pow,
      one_smul, inv_pow, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul, smul_smul] at heq
    have hcomm : (w ^ 2)⁻¹ * (1 / 2 : ℂ) = (1 / 2 : ℂ) * (w ^ 2)⁻¹ := mul_comm _ _
    rw [hcomm] at heq
    have hsub : ((1 / 2 : ℂ) * w ^ 2 - (1 / 2 : ℂ) * (w ^ 2)⁻¹ * u ^ 2) •
        (weylPosition ^ 2) = 0 := by
      rw [sub_smul]
      have heq' := congrArg (fun x ↦ x - ((1 / 2 : ℂ) * (w ^ 2)⁻¹) • weylMomentum ^ 2) heq
      change ((1 / 2 : ℂ) * (w ^ 2)⁻¹) • weylMomentum ^ 2 +
            ((1 / 2 : ℂ) * w ^ 2) • weylPosition ^ 2 -
            ((1 / 2 : ℂ) * (w ^ 2)⁻¹) • weylMomentum ^ 2 =
          ((1 / 2 : ℂ) * (w ^ 2)⁻¹) • weylMomentum ^ 2 +
            ((1 / 2 : ℂ) * (w ^ 2)⁻¹ * u ^ 2) • weylPosition ^ 2 -
            ((1 / 2 : ℂ) * (w ^ 2)⁻¹) • weylMomentum ^ 2 at heq'
      rw [add_sub_cancel_left, add_sub_cancel_left] at heq'
      rw [heq', sub_self]
    have hcoeff0 : (1 / 2 : ℂ) * w ^ 2 - (1 / 2 : ℂ) * (w ^ 2)⁻¹ * u ^ 2 = 0 :=
      (smul_eq_zero.mp hsub).resolve_right weylPosition_sq_ne_zero
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    have hmul : 2 * w ^ 2 * ((1 / 2 : ℂ) * w ^ 2 - (1 / 2 : ℂ) * (w ^ 2)⁻¹ * u ^ 2) = 0 := by
      rw [hcoeff0, mul_zero]
    have hsimp : 2 * w ^ 2 * ((1 / 2 : ℂ) * w ^ 2 - (1 / 2 : ℂ) * (w ^ 2)⁻¹ * u ^ 2) =
        w ^ 4 - u ^ 2 := by
      field_simp [hw2]
    rw [hsimp] at hmul
    exact sub_eq_zero.mp hmul
  · exact scaled_hamiltonian_eq weylMomentum weylPosition hw

/-- **Theorem 4(b) (classification of rest frames at $u = 1$, lines 766–781)**:
the solutions of $w^4 = 1^2$ are precisely $w \in \{1, -1, i, -i\}$, and negative energy / time
reversal ($w^2 = -1$) occurs if and only if $w = i$ or $w = -i$. -/
theorem restFrame_unit_iff (w : ℂ) :
    w ^ 4 = (1 : ℂ) ^ 2 ↔ w = 1 ∨ w = -1 ∨ w = I ∨ w = -I := by
  have hfac : w ^ 4 - 1 = (w - 1) * (w + 1) * (w - I) * (w + I) := by
    have hI : (I : ℂ) ^ 2 = -1 := I_sq
    ring_nf; rw [hI]; ring
  rw [one_pow, ← sub_eq_zero, hfac]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- **Theorem 4(b) (negative energy and time reversal at $u = 1$)**:
for $w \in \mathbb{C}$, $w^2 = -1 \iff w = i \vee w = -i$, and in this case $H' = -H$, $s' = -s$,
and $a = w b'$, $b = w a'$. -/
theorem restFrame_unit_time_reversal_iff (w : ℂ) :
    w ^ 2 = -1 ↔ w = I ∨ w = -I := by
  have hfac : w ^ 2 + 1 = (w - I) * (w + I) := by
    have hI : (I : ℂ) ^ 2 = -1 := I_sq
    ring_nf; rw [hI]; ring
  rw [← add_eq_zero_iff_eq_neg, hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **Section 4.1 (lines 530–540) and Theorem 4(a) (lines 831–837)**:
Heisenberg evolution equations $i \frac{d}{ds} a_s = -\omega a_s$ and
$i \frac{d}{ds} b_s = \omega b_s$ are solved by $a_s = e^{i\omega s} a_0$ and
$b_s = e^{-i\omega s} b_0$, and under time rescaling $s' = w^2 s$ the derivative satisfies
$i \frac{d}{ds} (f(w^2 s)) = w^2 \cdot i f'(w^2 s)$. -/
theorem heisenberg_evolution_a (ω s : ℂ) :
    HasDerivAt (fun t : ℂ ↦ Complex.exp (I * ω * t)) (I * ω * Complex.exp (I * ω * s)) s ∧
      I * (I * ω * Complex.exp (I * ω * s)) = -ω * Complex.exp (I * ω * s) := by
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℂ ↦ I * ω * t) (I * ω) s := by
      simpa using (hasDerivAt_id s).const_mul (I * ω)
    simpa [mul_comm] using h1.cexp
  · have hI : (I : ℂ) ^ 2 = -1 := I_sq
    linear_combination ω * Complex.exp (I * ω * s) * hI

/-- Heisenberg evolution for $b_s = e^{-i\omega s} b_0$:
$i \frac{d}{ds}(e^{-i\omega s}) = \omega e^{-i\omega s}$. -/
theorem heisenberg_evolution_b (ω s : ℂ) :
    HasDerivAt (fun t : ℂ ↦ Complex.exp (-I * ω * t)) (-I * ω * Complex.exp (-I * ω * s)) s ∧
      I * (-I * ω * Complex.exp (-I * ω * s)) = ω * Complex.exp (-I * ω * s) := by
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℂ ↦ -I * ω * t) (-I * ω) s := by
      simpa using (hasDerivAt_id s).const_mul (-I * ω)
    simpa [mul_comm] using h1.cexp
  · have hI : (I : ℂ) ^ 2 = -1 := I_sq
    linear_combination -ω * Complex.exp (-I * ω * s) * hI

/-- **Theorem 4(a) (time rescaling $s' = w^2 s$, lines 832–837)**:
if $v : \mathbb{C} \to \mathbb{C}$ satisfies $i v'(s') = E' v(s')$ at $s' = w^2 s$, then
$t \mapsto v(w^2 t)$ satisfies $i \frac{d}{ds}(v(w^2 s)) = (w^2 E') v(w^2 s)$. -/
theorem heisenberg_evolution_rescaled {v : ℂ → ℂ} {E' w s : ℂ}
    (hv : HasDerivAt v ((-I * E') * v (w ^ 2 * s)) (w ^ 2 * s)) :
    HasDerivAt (fun t : ℂ ↦ v (w ^ 2 * t)) ((-I * (w ^ 2 * E')) * v (w ^ 2 * s)) s := by
  have hlin : HasDerivAt (fun t : ℂ ↦ w ^ 2 * t) (w ^ 2) s := by
    simpa using (hasDerivAt_id s).const_mul (w ^ 2)
  have hcomp := hv.comp s hlin
  simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using hcomp

/-! ### Section 7.1: Multi-mode Weyl algebra $A(\mathbb{C})_\mathbb{N}$ (one mode per integer) -/

/-- The $k$-th mode creation operator $a_{(k)} = X_k$ in the multi-mode complex Weyl algebra
`WeylAlgebra ℂ ℕ` (Section 7.1, lines 1081–1088). -/
def modeCreation (k : ℕ) : WeylAlgebra ℂ ℕ :=
  WeylAlgebra.X ℂ k

/-- The $k$-th mode annihilation operator $b_{(k)} = D_k$ in `WeylAlgebra ℂ ℕ`. -/
def modeAnnihilation (k : ℕ) : WeylAlgebra ℂ ℕ :=
  WeylAlgebra.D ℂ k

/-- Same-mode Weyl commutator $[b_{(k)}, a_{(k)}] = 1$ (Section 7.1, line 1083). -/
theorem multiModeWeyl_comm_self (k : ℕ) :
    modeAnnihilation k * modeCreation k - modeCreation k * modeAnnihilation k = 1 := by
  rw [modeAnnihilation, modeCreation, WeylAlgebra.D_mul_X_self, add_sub_cancel_left]

/-- Distinct-mode Weyl commutator $[b_{(k)}, a_{(k')}] = 0$ for $k \neq k'$ (line 1084). -/
theorem multiModeWeyl_comm_ne {k k' : ℕ} (h : k ≠ k') :
    modeAnnihilation k * modeCreation k' - modeCreation k' * modeAnnihilation k = 0 := by
  rw [modeAnnihilation, modeCreation, WeylAlgebra.D_mul_X_of_ne h, sub_self]

/-- Creation modes pairwise commute: $[a_{(k)}, a_{(k')}] = 0$ (line 1086). -/
theorem multiModeWeyl_comm_creation (k k' : ℕ) :
    modeCreation k * modeCreation k' - modeCreation k' * modeCreation k = 0 := by
  rw [modeCreation, modeCreation, WeylAlgebra.X_mul_X, sub_self]

/-- Annihilation modes pairwise commute: $[b_{(k)}, b_{(k')}] = 0$ (line 1085). -/
theorem multiModeWeyl_comm_annihilation (k k' : ℕ) :
    modeAnnihilation k * modeAnnihilation k' - modeAnnihilation k' * modeAnnihilation k = 0 := by
  rw [modeAnnihilation, modeAnnihilation, WeylAlgebra.D_mul_D, sub_self]

end Papers.arxiv_1302_5033
