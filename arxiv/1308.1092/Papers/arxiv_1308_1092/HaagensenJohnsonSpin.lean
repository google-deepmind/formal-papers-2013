module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott T Alsid, Mario A Serna, "Unifying
   Geometrical Representations of Gauge Theory", arXiv:1308.1092 (v1),
   https://arxiv.org/abs/1308.1092, DOI: https://doi.org/10.1007/s10701-014-9841-x. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1308_1092.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Haagensen–Johnson Spin Constraint and Levi-Civita Connection

Formalizes Section 2.3 (`\label{Sec2.3}`) of Alsid and Serna (2015), *Unifying Geometrical
Representations of Gauge Theory* (`arXiv:1308.1092v1`), establishing the unique `SO(3)` inversion
formula Eq. (6), its many-to-one tetrad degeneracy, torsion-free tetrad covariant-derivative
compatibility (Eq. (7) and repaired Eq. (8)), and the canonical bridge to `TauCeti`'s manifold
Levi-Civita connection.

## Main declarations

- `satisfiesSpinConstraint`, `satisfiesSpinConstraint_iff_eq_haagensenJohnsonA`,
  `satisfiesSpinConstraint_haagensenJohnsonA`, `eq_haagensenJohnsonA_of_satisfiesSpinConstraint`:
  the Haagensen–Johnson spin operator constraint and unique `SO(3)` potential inversion.
- `exists_nonproportional_tetrads_same_haagensenJohnsonA`: explicit smooth non-proportional
  invertible tetrads with distinct Riemannian metrics mapping to the same `SO(3)` potential.
- `satisfiesSpinConstraint_iff_exists_symm_conn`,
  `christoffelSymbol_tetradMetric_eq_of_skew_conn`,
  `christoffelSymbol_tetradMetric_eq_of_so3_conn`,
  `manifold_christoffelSymbol_eq_christoffelSymbol`,
  `manifold_leviCivitaConnection_christoffelSymbol_eq`: equivalence with torsion-free tetrad
  covariant-derivative compatibility and agreement with `TauCeti`'s manifold Levi-Civita symbols.

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v1`), Section 2.3
  (`\label{Sec2.3}`, `\label{constraint}`, `\label{connect1}`, Eqs. (5)–(8), lines 242–268).
-/

public section

open scoped ContDiff Manifold Matrix Topology
open Bundle TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

/-- The Haagensen–Johnson gluon spin operator constraint
`∑_{j,k} ε^{ijk} (∂_j u^a_k + ∑_{b,c} ε^{abc} A^b_j u^c_k) = 0` at `x : Fin 3 → ℝ`. -/
def satisfiesSpinConstraint (u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∀ i a : Fin 3,
    ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 i j k *
        (partialDeriv (fun y ↦ u y a k) j x +
          ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A b j x * u x c k) = 0

/-- Definitional formula for `satisfiesSpinConstraint`. -/
theorem satisfiesSpinConstraint_def (u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    satisfiesSpinConstraint u A x =
      ∀ i a : Fin 3,
        ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 i j k *
            (partialDeriv (fun y ↦ u y a k) j x +
              ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A b j x * u x c k) = 0 := by rfl

@[simp, grind =]
theorem satisfiesSpinConstraint_iff (u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    satisfiesSpinConstraint u A x ↔
      ∀ i a : Fin 3,
        ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 i j k *
            (partialDeriv (fun y ↦ u y a k) j x +
              ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A b j x * u x c k) = 0 := Iff.rfl

private theorem leviCivita3_self₁₂ (a c : Fin 3) : leviCivita3 a a c = 0 := by
  have h := leviCivita3_swap₁₂ a a c
  linarith

private theorem leviCivita3_self₂₃ (a b : Fin 3) : leviCivita3 a b b = 0 := by
  rw [leviCivita3_cycle, leviCivita3_self₁₂]

private theorem leviCivita3_self₁₃ (a b : Fin 3) : leviCivita3 a b a = 0 := by
  rw [leviCivita3_cycle, leviCivita3_cycle, leviCivita3_self₁₂]

/-- Antisymmetry `ε^{abc} = -ε^{acb}` in the last two indices of `leviCivita3`. -/
theorem leviCivita3_swap₂₃ (a b c : Fin 3) : leviCivita3 a b c = -leviCivita3 a c b := by
  rw [leviCivita3_cycle, leviCivita3_swap₁₂, ← leviCivita3_cycle, ← leviCivita3_cycle]

private theorem leviCivita3_det_mul (U : Matrix (Fin 3) (Fin 3) ℝ) (a d f : Fin 3) :
    (∑ n : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
      leviCivita3 n m k * U a n * U d m * U f k) = leviCivita3 a d f * U.det := by
  fin_cases a <;> fin_cases d <;> fin_cases f <;>
    simp [Matrix.det_fin_three, Fin.sum_univ_three, leviCivita3_self₁₂, leviCivita3_self₂₃,
      leviCivita3_self₁₃] <;> ring

private theorem leviCivita3_contract_last (a d b e : Fin 3) :
    (∑ f : Fin 3, leviCivita3 a d f * leviCivita3 b e f) =
      (if a = b then 1 else 0) * (if d = e then 1 else 0) -
        (if a = e then 1 else 0) * (if d = b then 1 else 0) := by
  fin_cases a <;> fin_cases d <;> fin_cases b <;> fin_cases e <;>
    simp [Fin.sum_univ_three, leviCivita3_self₁₂, leviCivita3_self₂₃, leviCivita3_self₁₃]

private theorem leviCivita3_zero_iff_symm (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * M j k = 0) ↔
      ∀ j k : Fin 3, M j k = M k j := by
  constructor
  · intro h j k
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [Fin.sum_univ_three, leviCivita3_self₁₂, leviCivita3_self₂₃, leviCivita3_self₁₃,
      leviCivita3_012, leviCivita3_120, leviCivita3_201, leviCivita3_021, leviCivita3_210,
      leviCivita3_102, zero_mul, one_mul, neg_one_mul, add_zero, zero_add] at h0 h1 h2
    fin_cases j <;> fin_cases k <;> simp <;> linarith
  · intro h i
    have h01 := h 0 1
    have h02 := h 0 2
    have h12 := h 1 2
    fin_cases i <;>
      simp [Fin.sum_univ_three, leviCivita3_self₁₂, leviCivita3_self₂₃, leviCivita3_self₁₃] <;>
      linarith

/-- Right-inverse identity `U * U⁻¹ = 1` for a square real matrix with `U.det ≠ 0`. -/
theorem mul_inv_of_det_ne_zero {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.det ≠ 0) : U * U⁻¹ = 1 := by
  rw [Matrix.inv_def, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, Ring.inverse_of_isUnit
    (isUnit_iff_ne_zero.mpr hU)]
  simp [inv_mul_cancel₀ hU]

/-- Left-inverse identity `U⁻¹ * U = 1` for a square real matrix with `U.det ≠ 0`. -/
theorem inv_mul_of_det_ne_zero {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.det ≠ 0) : U⁻¹ * U = 1 := by
  rw [Matrix.inv_def, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, Ring.inverse_of_isUnit
    (isUnit_iff_ne_zero.mpr hU)]
  simp [inv_mul_cancel₀ hU]

/-- Determinant identity `(tetradMetric U).det = U.det ^ 2`. -/
theorem det_tetradMetric {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    (tetradMetric U).det = U.det ^ 2 := by
  have h : tetradMetric U = Uᵀ * U := by
    ext j k
    simp [Matrix.mul_apply]
  rw [h, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Inverse metric identity `(tetradMetric U)⁻¹ = U⁻¹ * (U⁻¹)ᵀ` for nonsingular tetrads. -/
theorem inv_tetradMetric {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.det ≠ 0) :
    (tetradMetric U)⁻¹ = U⁻¹ * (U⁻¹)ᵀ := by
  have hEq : tetradMetric U = Uᵀ * U := by
    ext j k
    simp [Matrix.mul_apply]
  have hg_det : (tetradMetric U).det ≠ 0 := by
    rw [det_tetradMetric]
    exact pow_ne_zero 2 hU
  have hmul : tetradMetric U * (U⁻¹ * (U⁻¹)ᵀ) = 1 := by
    calc
      tetradMetric U * (U⁻¹ * (U⁻¹)ᵀ) = Uᵀ * (U * (U⁻¹ * (U⁻¹)ᵀ)) := by
        rw [hEq, Matrix.mul_assoc]
      _ = Uᵀ * ((U * U⁻¹) * (U⁻¹)ᵀ) := by rw [Matrix.mul_assoc U U⁻¹]
      _ = Uᵀ * (U⁻¹)ᵀ := by rw [mul_inv_of_det_ne_zero hU, Matrix.one_mul]
      _ = (U⁻¹ * U)ᵀ := (Matrix.transpose_mul U⁻¹ U).symm
      _ = 1 := by rw [inv_mul_of_det_ne_zero hU, Matrix.transpose_one]
  calc
    (tetradMetric U)⁻¹ = (tetradMetric U)⁻¹ * (tetradMetric U * (U⁻¹ * (U⁻¹)ᵀ)) := by
      rw [hmul, Matrix.mul_one]
    _ = ((tetradMetric U)⁻¹ * tetradMetric U) * (U⁻¹ * (U⁻¹)ᵀ) := by rw [Matrix.mul_assoc]
    _ = U⁻¹ * (U⁻¹)ᵀ := by rw [inv_mul_of_det_ne_zero hg_det, Matrix.one_mul]

/-- Existence and uniqueness of the Haagensen–Johnson `SO(3)` gauge potential: whenever
`(u x).det ≠ 0`, a potential `A` satisfies the spin constraint at `x` if and only if
`A a j x = haagensenJohnsonA u a j x` for all `a, j : Fin 3`. -/
theorem satisfiesSpinConstraint_iff_eq_haagensenJohnsonA
    {u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hu : (u x).det ≠ 0) :
    satisfiesSpinConstraint u A x ↔ ∀ a j : Fin 3, A a j x = haagensenJohnsonA u a j x := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := u x
  have hU_mul : U * U⁻¹ = 1 := mul_inv_of_det_ne_zero hu
  have hU_inv : U⁻¹ * U = 1 := inv_mul_of_det_ne_zero hu
  let D : Fin 3 → Fin 3 → Fin 3 → ℝ := fun b m k ↦ partialDeriv (fun y ↦ u y b k) m x
  let S : Fin 3 → Fin 3 → ℝ := fun a b ↦
    ∑ n : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3, leviCivita3 n m k * U a n * D b m k
  let M₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦
    (S a b - (1 / 2 : ℝ) * (if a = b then ∑ c : Fin 3, S c c else 0)) / U.det
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun a j ↦ A a j x) * U⁻¹
  have hA_eq_MU : ∀ e j : Fin 3, A e j x = ∑ p : Fin 3, M e p * U p j := fun e j ↦ by
    have h := congr_fun (congr_fun (show M * U = Matrix.of (fun a k ↦ A a k x) by
      calc M * U = Matrix.of (fun a k ↦ A a k x) * (U⁻¹ * U) := Matrix.mul_assoc _ _ _
        _ = Matrix.of (fun a k ↦ A a k x) := by rw [hU_inv, Matrix.mul_one]) e) j
    simpa [Matrix.mul_apply] using h.symm
  have hM₀U : ∀ a j : Fin 3, (M₀ * U) a j = haagensenJohnsonA u a j x := fun a j ↦ by
    rw [haagensenJohnsonA_def]
    simp only [M₀, S, D, U, Matrix.mul_apply, Matrix.of_apply]
    simp only [Fin.sum_univ_three]
    fin_cases a <;> simp <;> ring
  have hspin_iff : satisfiesSpinConstraint u A x ↔
      ∀ d b : Fin 3, S d b + U.det * ((if d = b then ∑ e : Fin 3, M e e else 0) - M d b) = 0 := by
    let V : Fin 3 → Fin 3 → ℝ := fun i b ↦
      ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k *
        (D b j k + ∑ e : Fin 3, ∑ f : Fin 3, leviCivita3 b e f * A e j x * U f k)
    have hV_inv : (∀ i b : Fin 3, V i b = 0) ↔ ∀ d b : Fin 3, ∑ i : Fin 3, U d i * V i b = 0 := by
      constructor
      · intro h d b
        simp [h]
      · intro h i b
        have hsum : ∑ d : Fin 3, U⁻¹ i d * ∑ q : Fin 3, U d q * V q b = 0 := by simp [h]
        have hcollapse : ∑ d : Fin 3, U⁻¹ i d * ∑ q : Fin 3, U d q * V q b = V i b := by
          calc
            ∑ d : Fin 3, U⁻¹ i d * ∑ q : Fin 3, U d q * V q b =
                ∑ q : Fin 3, (∑ d : Fin 3, U⁻¹ i d * U d q) * V q b := by
              simp only [Fin.sum_univ_three]
              ring
            _ = ∑ q : Fin 3, (U⁻¹ * U) i q * V q b := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Matrix.mul_apply]
            _ = V i b := by simp [hU_inv, Matrix.one_apply]
        linarith
    have hUV : ∀ d b : Fin 3, ∑ i : Fin 3, U d i * V i b =
        S d b + U.det * ((if d = b then ∑ e : Fin 3, M e e else 0) - M d b) := fun d b ↦ by
      have hterm : ∑ i : Fin 3, U d i * V i b =
          S d b + ∑ e : Fin 3, ∑ f : Fin 3, ∑ p : Fin 3, leviCivita3 b e f * M e p *
            (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * U d i * U p j * U f k) := by
        simp only [V, S, hA_eq_MU]
        simp only [Fin.sum_univ_three]
        ring
      rw [hterm]
      congr 1
      simp_rw [leviCivita3_det_mul]
      have hcontract : ∑ e : Fin 3, ∑ f : Fin 3, ∑ p : Fin 3,
          leviCivita3 b e f * M e p * (leviCivita3 d p f * U.det) =
            U.det * ∑ e : Fin 3, ∑ p : Fin 3,
              (∑ f : Fin 3, leviCivita3 d p f * leviCivita3 b e f) * M e p := by
        simp only [Fin.sum_univ_three]
        ring
      rw [hcontract]
      congr 1
      simp_rw [leviCivita3_contract_last]
      fin_cases d <;> fin_cases b <;> simp [Fin.sum_univ_three] <;> ring
    rw [satisfiesSpinConstraint_iff, hV_inv]
    simp_rw [hUV]
  have hM_iff : (∀ d b : Fin 3,
      S d b + U.det * ((if d = b then ∑ e : Fin 3, M e e else 0) - M d b) = 0) ↔ M = M₀ := by
    constructor
    · intro h
      have htr : S 0 0 + S 1 1 + S 2 2 + 2 * U.det * (M 0 0 + M 1 1 + M 2 2) = 0 := by
        have h00 := h 0 0
        have h11 := h 1 1
        have h22 := h 2 2
        simp only [Fin.sum_univ_three, ↓reduceIte] at h00 h11 h22
        linarith
      ext d b
      have hdb := h d b
      simp only [M₀, Matrix.of_apply, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three] at hdb
      by_cases hdb_eq : d = b
      · simp only [hdb_eq, ↓reduceIte] at hdb ⊢
        apply (eq_div_iff hu).mpr
        change _ * U.det = _
        linarith
      · simp only [hdb_eq, ↓reduceIte] at hdb ⊢
        apply (eq_div_iff hu).mpr
        change _ * U.det = _
        linarith
    · intro hM d b
      rw [hM]
      simp only [M₀, Matrix.of_apply, Fin.sum_univ_three]
      by_cases hdb_eq : d = b
      · simp only [hdb_eq, ↓reduceIte]
        have hdiv : ∀ r : ℝ, U.det * (r / U.det) = r := fun r ↦ mul_div_cancel₀ r hu
        rw [sub_eq_add_neg, mul_add, mul_neg]
        simp_rw [← add_div, hdiv]
        ring
      · simp only [hdb_eq, ↓reduceIte]
        have hdiv : ∀ r : ℝ, U.det * (r / U.det) = r := fun r ↦ mul_div_cancel₀ r hu
        simp only [mul_zero, sub_zero, zero_sub, mul_neg, hdiv]
        ring
  rw [hspin_iff, hM_iff]
  constructor
  · intro hM a j
    rw [hA_eq_MU a j, hM, ← hM₀U a j]
    rfl
  · intro hA
    have hMat : Matrix.of (fun a j ↦ A a j x) = M₀ * U := by
      ext a j
      rw [Matrix.of_apply, hA a j, hM₀U a j]
    calc
      M = (M₀ * U) * U⁻¹ := by rw [← hMat]
      _ = M₀ * (U * U⁻¹) := Matrix.mul_assoc _ _ _
      _ = M₀ := by rw [hU_mul, Matrix.mul_one]

/-- The Haagensen–Johnson potential `haagensenJohnsonA u` always satisfies the spin constraint at
every point where `(u x).det ≠ 0`. -/
theorem satisfiesSpinConstraint_haagensenJohnsonA
    {u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hu : (u x).det ≠ 0) :
    satisfiesSpinConstraint u (haagensenJohnsonA u) x :=
  (satisfiesSpinConstraint_iff_eq_haagensenJohnsonA hu).mpr fun _ _ ↦ rfl

/-- Uniqueness of the Haagensen–Johnson potential: any `A` satisfying `satisfiesSpinConstraint`
where `(u x).det ≠ 0` equals `haagensenJohnsonA u` at `x`. -/
theorem eq_haagensenJohnsonA_of_satisfiesSpinConstraint
    {u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hu : (u x).det ≠ 0) (hA : satisfiesSpinConstraint u A x) (a j : Fin 3) :
    A a j x = haagensenJohnsonA u a j x :=
  (satisfiesSpinConstraint_iff_eq_haagensenJohnsonA hu).mp hA a j

/-- Equivalence between the spin constraint Eq. (5) (`\label{constraint}`) and the symmetric
tetrad connection equation Eq. (7) (`\label{connect1}`) when `(u x).det ≠ 0`. -/
theorem satisfiesSpinConstraint_iff_exists_symm_conn
    {u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hu : (u x).det ≠ 0) :
    satisfiesSpinConstraint u A x ↔
      ∃ Γ : Fin 3 → Fin 3 → Fin 3 → ℝ,
        (∀ s j k : Fin 3, Γ s j k = Γ s k j) ∧
          ∀ a j k : Fin 3,
            partialDeriv (fun y ↦ u y a k) j x +
              ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A b j x * u x c k =
              ∑ s : Fin 3, Γ s j k * u x a s := by
  let W : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun a ↦ Matrix.of fun j k ↦
    partialDeriv (fun y ↦ u y a k) j x +
      ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A b j x * u x c k
  constructor
  · intro h
    have hsymm : ∀ a j k : Fin 3, W a j k = W a k j := fun a ↦
      (leviCivita3_zero_iff_symm (W a)).mp fun i ↦ h i a
    refine ⟨fun s j k ↦ ∑ a : Fin 3, (u x)⁻¹ s a * W a j k, fun s j k ↦ ?_, fun a j k ↦ ?_⟩
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hsymm a j k]
    · have hU : u x * (u x)⁻¹ = 1 := mul_inv_of_det_ne_zero hu
      calc
        W a j k = ∑ b : Fin 3, (u x * (u x)⁻¹) a b * W b j k := by
          simp [hU, Matrix.one_apply]
        _ = ∑ s : Fin 3, (∑ b : Fin 3, (u x)⁻¹ s b * W b j k) * u x a s := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · rintro ⟨Γ, hΓ_symm, hΓ_eq⟩
    rw [satisfiesSpinConstraint_iff]
    intro i a
    simp_rw [hΓ_eq a]
    have hswap : ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * ∑ s : Fin 3, Γ s j k * u x a s =
        ∑ s : Fin 3, u x a s * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * Γ s j k := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hswap]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hz := (leviCivita3_zero_iff_symm (Matrix.of (Γ s))).mpr (hΓ_symm s) i
    simp only [Matrix.of_apply] at hz
    rw [hz, mul_zero]

/-- Many-to-one converse for Eq. (6): there exist smooth everywhere-invertible tetrad fields
`u₁, u₂` that are nowhere scalar multiples of one another, induce distinct Riemannian metrics at
every point, and map to the exact same nonzero `SO(3)` potential `haagensenJohnsonA`. -/
theorem exists_nonproportional_tetrads_same_haagensenJohnsonA :
    ∃ u₁ u₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ a k, ContDiff ℝ ∞ (fun x ↦ u₁ x a k)) ∧
        (∀ a k, ContDiff ℝ ∞ (fun x ↦ u₂ x a k)) ∧
        (∀ x, (u₁ x).det ≠ 0 ∧ (u₂ x).det ≠ 0) ∧
        (∀ x (c : ℝ), u₂ x ≠ c • u₁ x) ∧
        (∀ x, tetradMetric (u₁ x) ≠ tetradMetric (u₂ x)) ∧
        haagensenJohnsonA u₁ = haagensenJohnsonA u₂ ∧
        haagensenJohnsonA u₁ 0 0 0 = 1 := by
  let u₁ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ Matrix.of fun a k ↦
    if a = 0 then (if k = 0 then 1 else 0)
    else if a = 1 then (if k = 1 then Real.cos (x 0) else if k = 2 then Real.sin (x 0) else 0)
    else (if k = 1 then -Real.sin (x 0) else if k = 2 then Real.cos (x 0) else 0)
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
  let u₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ u₁ x * D
  let A₀ : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ := fun b j _ ↦ if b = 0 ∧ j = 0 then 1 else 0
  have hu₁_det : ∀ x, (u₁ x).det = 1 := fun x ↦ by
    simp only [u₁, Matrix.det_fin_three, Matrix.of_apply]
    have h02 : (2 : Fin 3) ≠ 0 := by decide
    have h12 : (2 : Fin 3) ≠ 1 := by decide
    have h01 : (1 : Fin 3) ≠ 0 := by decide
    have h10 : (0 : Fin 3) ≠ 1 := by decide
    simp only [↓reduceIte, h01, h10, h02, h12]
    linarith [Real.sin_sq_add_cos_sq (x 0)]
  have hD_det : D.det = 6 := by
    simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hu₂_det : ∀ x, (u₂ x).det = 6 := fun x ↦ by
    rw [Matrix.det_mul, hu₁_det x, hD_det, one_mul]
  let L₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) 0
  have hp_comp : ∀ {g : ℝ → ℝ} {g' : ℝ} {x : Fin 3 → ℝ} (hg : HasDerivAt g g' (x 0))
      (j : Fin 3), partialDeriv (fun y : Fin 3 → ℝ ↦ g (y 0)) j x =
        if j = 0 then g' else 0 := by
    intro g g' x hg j
    have hf : HasFDerivAt (fun y : Fin 3 → ℝ ↦ g (L₀ y)) (g' • L₀) x :=
      hg.comp_hasFDerivAt x L₀.hasFDerivAt
    have hval := partialDeriv_eq_of_hasFDerivAt hf (μ := j)
    simpa [L₀, Pi.single_apply, eq_comm] using hval
  have hu₁_eq : ∀ x a j k,
      partialDeriv (fun y ↦ u₁ y a k) j x +
        ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A₀ b j x * u₁ x c k = 0 := by
    intro x a j k
    have hcos := hp_comp (Real.hasDerivAt_cos (x 0)) j
    have hsin := hp_comp (Real.hasDerivAt_sin (x 0)) j
    have hnsin := hp_comp (Real.hasDerivAt_sin (x 0)).neg j
    fin_cases a <;> fin_cases j <;> fin_cases k <;>
      simp [u₁, A₀, Fin.sum_univ_three, leviCivita3_self₁₂, leviCivita3_self₂₃,
        leviCivita3_self₁₃] at hcos hsin hnsin ⊢ <;> linarith
  have hu₂_eq : ∀ x a j k,
      partialDeriv (fun y ↦ u₂ y a k) j x +
        ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A₀ b j x * u₂ x c k = 0 := by
    intro x a j k
    have hlin : ∀ c, (fun y ↦ u₂ y c k) = fun y ↦ D k k • u₁ y c k := fun c ↦ by
      ext y
      simp [u₂, D, smul_eq_mul, mul_comm]
    rw [hlin a, partialDeriv_smul_const]
    have h1 := congr_arg (D k k * ·) (hu₁_eq x a j k)
    simp only [mul_zero, mul_add, Finset.mul_sum, smul_eq_mul] at h1 ⊢
    convert h1 using 2
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hc := congr_fun (hlin c) x
    simp only [smul_eq_mul] at hc
    rw [hc]
    ring
  have hA₁ : haagensenJohnsonA u₁ = A₀ := by
    ext a j x
    have hspin : satisfiesSpinConstraint u₁ A₀ x := by
      rw [satisfiesSpinConstraint_iff]
      intro i a'
      simp [hu₁_eq x a']
    exact (eq_haagensenJohnsonA_of_satisfiesSpinConstraint
      (by rw [hu₁_det]; norm_num) hspin a j).symm
  have hA₂ : haagensenJohnsonA u₂ = A₀ := by
    ext a j x
    have hspin : satisfiesSpinConstraint u₂ A₀ x := by
      rw [satisfiesSpinConstraint_iff]
      intro i a'
      simp [hu₂_eq x a']
    exact (eq_haagensenJohnsonA_of_satisfiesSpinConstraint
      (by rw [hu₂_det]; norm_num) hspin a j).symm
  have hu₁_cd : ∀ a k, ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ u₁ x a k) := by
    intro a k
    simp only [u₁, Matrix.of_apply]
    split_ifs <;> fun_prop
  refine ⟨u₁, u₂, hu₁_cd, ?_, ?_, ?_, ?_, hA₁.trans hA₂.symm, by simp [hA₁, A₀]⟩
  · intro a k
    have hmul : (fun x : Fin 3 → ℝ ↦ u₂ x a k) = fun x ↦ u₁ x a k * (![1, 2, 3] : Fin 3 → ℝ) k :=
      funext fun x ↦ by simp [u₂, D]
    rw [hmul]
    exact (hu₁_cd a k).mul contDiff_const
  · intro x
    exact ⟨by rw [hu₁_det]; norm_num, by rw [hu₂_det]; norm_num⟩
  · intro x c hc
    have h00 := congr_fun (congr_fun hc 0) 0
    have h11 := congr_fun (congr_fun hc 1) 1
    have h21 := congr_fun (congr_fun hc 2) 1
    simp only [u₂, u₁, D, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at h00 h11 h21
    have h1 : (![1, 2, 3] : Fin 3 → ℝ) 0 = 1 := rfl
    have h2 : (![1, 2, 3] : Fin 3 → ℝ) 1 = 2 := rfl
    rw [h1] at h00
    rw [h2] at h11 h21
    have hc1 : c = 1 := by linarith
    subst hc1
    nlinarith [Real.sin_sq_add_cos_sq (x 0)]
  · intro x hmet
    have h11 := congr_fun (congr_fun hmet 1) 1
    simp only [tetradMetric_apply, u₂, u₁, D, Matrix.mul_diagonal, Fin.sum_univ_three,
      Matrix.of_apply, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at h11
    have h2 : (![1, 2, 3] : Fin 3 → ℝ) 1 = 2 := rfl
    rw [h2] at h11
    nlinarith [Real.sin_sq_add_cos_sq (x 0)]

/-- General-dimension uniqueness of the Levi-Civita connection from a tetrad covariant-derivative
identity: if `u` is differentiable at `x` with `(u x).det ≠ 0` and satisfies
`∂_j u^a_k + ∑_b Ω_{j a b} u^b_k = ∑_s Γ^s_{jk} u^a_s` for a skew-symmetric spin connection `Ω`
and torsion-free `Γ` (`Γ^s_{jk} = Γ^s_{kj}`), then `Γ` equals `christoffelSymbol` of
`tetradMetric ∘ u` (repaired Eq. (8)). -/
theorem christoffelSymbol_tetradMetric_eq_of_skew_conn {n : ℕ}
    {u : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Ω : Fin n → Fin n → Fin n → ℝ} {Γ : Fin n → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hu_diff : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (hΩ : ∀ j a b : Fin n, Ω j a b = -Ω j b a)
    (hΓ : ∀ s j k : Fin n, Γ s j k = Γ s k j)
    (hconn : ∀ a j k : Fin n,
      partialDeriv (fun y ↦ u y a k) j x + ∑ b : Fin n, Ω j a b * u x b k =
        ∑ s : Fin n, Γ s j k * u x a s)
    (i j k : Fin n) :
    Γ i j k = christoffelSymbol (fun y ↦ tetradMetric (u y)) i j k x := by
  let g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun y ↦ tetradMetric (u y)
  have hdu : ∀ a j' k' : Fin n, partialDeriv (fun y ↦ u y a k') j' x =
      ∑ s : Fin n, Γ s j' k' * u x a s - ∑ b : Fin n, Ω j' a b * u x b k' := fun a j' k' ↦ by
    linarith [hconn a j' k']
  have hdg : ∀ j' m' k' : Fin n, partialDeriv (fun y ↦ g y m' k') j' x =
      ∑ s : Fin n, Γ s j' m' * g x s k' + ∑ s : Fin n, Γ s j' k' * g x m' s := by
    intro j' m' k'
    have hg_eq : (fun y ↦ g y m' k') = fun y ↦ ∑ a : Fin n, u y a m' * u y a k' := by
      ext y; exact tetradMetric_apply (u y) m' k'
    rw [hg_eq, partialDeriv_sum fun a _ ↦ (hu_diff a m').fun_mul (hu_diff a k')]
    simp_rw [partialDeriv_mul (hu_diff _ m') (hu_diff _ k'), hdu]
    have hskew : ∑ a : Fin n,
        ((∑ b : Fin n, Ω j' a b * u x b m') * u x a k' +
          u x a m' * ∑ b : Fin n, Ω j' a b * u x b k') = 0 := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
      have hswap : ∑ a : Fin n, ∑ b : Fin n, u x a m' * (Ω j' a b * u x b k') =
          -∑ a : Fin n, ∑ b : Fin n, Ω j' a b * u x b m' * u x a k' := by
        calc
          ∑ a : Fin n, ∑ b : Fin n, u x a m' * (Ω j' a b * u x b k') =
              ∑ b : Fin n, ∑ a : Fin n, u x a m' * (Ω j' a b * u x b k') := Finset.sum_comm
          _ = -∑ b : Fin n, ∑ a : Fin n, Ω j' b a * u x a m' * u x b k' := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hΩ j' a b]
            ring
      linarith
    have hmain : ∑ a : Fin n,
        ((∑ s : Fin n, Γ s j' m' * u x a s - ∑ b : Fin n, Ω j' a b * u x b m') * u x a k' +
          u x a m' * (∑ s : Fin n, Γ s j' k' * u x a s - ∑ b : Fin n, Ω j' a b * u x b k')) =
        ∑ a : Fin n, ((∑ s : Fin n, Γ s j' m' * u x a s) * u x a k' +
          u x a m' * ∑ s : Fin n, Γ s j' k' * u x a s) -
        ∑ a : Fin n, ((∑ b : Fin n, Ω j' a b * u x b m') * u x a k' +
          u x a m' * ∑ b : Fin n, Ω j' a b * u x b k') := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hmain, hskew, sub_zero, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.mul_sum]
      simp [g]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcomm : ∑ a : Fin n, u x a m' * (Γ s j' k' * u x a s) =
          Γ s j' k' * ∑ a : Fin n, u x a m' * u x a s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hcomm]
      simp [g]
  have hg_symm : ∀ p q : Fin n, g x p q = g x q p := fun p q ↦ by
    simp [g, mul_comm]
  have hkoszul : ∀ m : Fin n,
      partialDeriv (fun y ↦ g y m k) j x + partialDeriv (fun y ↦ g y j m) k x -
        partialDeriv (fun y ↦ g y j k) m x = 2 * ∑ s : Fin n, g x m s * Γ s j k := fun m ↦ by
    rw [hdg j m k, hdg k j m, hdg m j k]
    have h1 : ∑ s : Fin n, Γ s m j * g x s k = ∑ s : Fin n, Γ s j m * g x s k :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hΓ s m j]
    have h2 : ∑ s : Fin n, Γ s m k * g x j s = ∑ s : Fin n, Γ s k m * g x j s :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hΓ s m k]
    have h3 : ∑ s : Fin n, Γ s k j * g x s m = ∑ s : Fin n, Γ s j k * g x m s :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hΓ s k j, hg_symm s m]
    have h4 : ∑ s : Fin n, Γ s j k * g x m s = ∑ s : Fin n, g x m s * Γ s j k :=
      Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    linarith
  have hg_det : (g x).det ≠ 0 := by
    change (tetradMetric (u x)).det ≠ 0
    rw [det_tetradMetric]
    exact pow_ne_zero 2 hu_det
  have hginv : (g x)⁻¹ * g x = 1 := inv_mul_of_det_ne_zero hg_det
  have hgoal : Γ i j k =
      (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ i m * (2 * ∑ s : Fin n, g x m s * Γ s j k) := by
    calc
      Γ i j k = ∑ s : Fin n, (if i = s then (1 : ℝ) else 0) * Γ s j k := by simp
      _ = ∑ s : Fin n, ((g x)⁻¹ * g x) i s * Γ s j k := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hginv, Matrix.one_apply]
      _ = (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ i m * (2 * ∑ s : Fin n, g x m s * Γ s j k) := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [christoffelSymbol_def]
  refine hgoal.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← hkoszul m]

/-- 3D `SO(3)` specialization of `christoffelSymbol_tetradMetric_eq_of_skew_conn` (Eq. (7) implies
repaired Eq. (8)). -/
theorem christoffelSymbol_tetradMetric_eq_of_so3_conn
    {u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ} {Γ : Fin 3 → Fin 3 → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hu_diff : ∀ a k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (hΓ : ∀ s j k : Fin 3, Γ s j k = Γ s k j)
    (hconn : ∀ a j k : Fin 3,
      partialDeriv (fun y ↦ u y a k) j x +
        ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A b j x * u x c k =
        ∑ s : Fin 3, Γ s j k * u x a s)
    (i j k : Fin 3) :
    Γ i j k = christoffelSymbol (fun y ↦ tetradMetric (u y)) i j k x := by
  refine christoffelSymbol_tetradMetric_eq_of_skew_conn (Ω := fun j' a c ↦
      ∑ b : Fin 3, leviCivita3 a b c * A b j' x) hu_diff hu_det ?_ hΓ ?_ i j k
  · intro j' a c
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hanti : leviCivita3 a b c = -leviCivita3 c b a :=
      (leviCivita3_cycle a b c).trans (leviCivita3_swap₁₂ b c a)
    rw [hanti]
    ring
  · intro a j' k'
    rw [← hconn a j' k']
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ by simp [Finset.sum_mul]

/-- Canonical bridge between `TauCeti`'s manifold Levi-Civita connection Christoffel symbols on
`Fin n → ℝ` (with standard coordinate frame `Pi.basisFun ℝ (Fin n)`) and `christoffelSymbol` from
`Defs.lean`. -/
theorem manifold_christoffelSymbol_eq_christoffelSymbol {n : ℕ}
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := Fin n → ℝ)}
    {cov : CovariantDerivative 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)
      (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
    (hcov : g.IsLeviCivitaConnection cov) (x₀ x : Fin n → ℝ) (i j k : Fin n) :
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, Fin n → ℝ) (Pi.basisFun ℝ (Fin n))
        (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀) cov j k i x =
      christoffelSymbol
        (fun y ↦ Matrix.of fun p q ↦ g y (Pi.single p 1) (Pi.single q 1)) i j k x := by
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  have hx_src : x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).source := by simp
  have hx_int : extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ x ∈ interior (Set.range 𝓘(ℝ, Fin n → ℝ)) := by simp
  rw [hcov.christoffelSymbol_eq b hx_src hx_int j k i, christoffelSymbol_def]
  have hchart : ∀ y : Fin n → ℝ, ∀ u w : Fin n → ℝ, g.chartMetric x₀ y u w = g y u w := by
    intro y u w
    have hy : y ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).source := by simp
    have hy_base : y ∈ (trivializationAt (Fin n → ℝ)
        (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).baseSet := by simp
    have htriv : ∀ v : Fin n → ℝ,
        (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y v = v := fun v ↦ by
      rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ hy_base, TangentBundle.symmL_model_space]
      rfl
    have h := g.chartMetric_extChartAt_apply (x₀ := x₀) hy u w
    simpa [htriv] using h
  have hmat : LinearMap.toMatrix₂ b b
      (g.chartMetric x₀ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ x)).toBilinForm =
      Matrix.of fun p q ↦ g x (Pi.single p 1) (Pi.single q 1) := by
    ext p q
    simp [LinearMap.toMatrix₂_apply, b, hchart]
  have hcd : ContDiff ℝ ∞ (g.chartMetric x₀) := by
    rw [← contDiffOn_univ]
    simpa using g.contDiffOn_chartMetric x₀
  have hdiff : DifferentiableAt ℝ (g.chartMetric x₀) x :=
    (hcd.differentiable (by simp)).differentiableAt
  have hfderiv : ∀ p q r : Fin n,
      fderiv ℝ (g.chartMetric x₀) (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ x) (b p) (b q) (b r) =
        partialDeriv (fun y ↦ g y (Pi.single q 1) (Pi.single r 1)) p x := by
    intro p q r
    have hcomp : HasFDerivAt (fun y ↦ g.chartMetric x₀ y (Pi.single q 1) (Pi.single r 1))
        (((fderiv ℝ (g.chartMetric x₀) x).flip (Pi.single q 1)).flip (Pi.single r 1)) x := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single q 1) x)).clm_apply
          (hasFDerivAt_const (Pi.single r 1) x)
    have hfn : (fun y ↦ g.chartMetric x₀ y (Pi.single q 1) (Pi.single r 1)) =
        fun y ↦ g y (Pi.single q 1) (Pi.single r 1) := funext fun y ↦ hchart y _ _
    rw [hfn] at hcomp
    simp [b, partialDeriv_eq_of_hasFDerivAt hcomp]
  rw [hmat, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hfderiv j k m, hfderiv k j m, hfderiv m j k]
  have hsymm_mk : (fun y ↦ g y (Pi.single k 1) (Pi.single m 1)) =
      fun y ↦ g y (Pi.single m 1) (Pi.single k 1) := by
    ext y; exact g.apply_comm y _ _
  rw [hsymm_mk]
  simp

/-- Specialization of `manifold_christoffelSymbol_eq_christoffelSymbol` to `TauCeti`'s canonical
`g.leviCivitaConnection`. -/
theorem manifold_leviCivitaConnection_christoffelSymbol_eq {n : ℕ}
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := Fin n → ℝ))
    (x₀ x : Fin n → ℝ) (i j k : Fin n) :
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, Fin n → ℝ) (Pi.basisFun ℝ (Fin n))
        (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀)
        g.leviCivitaConnection j k i x =
      christoffelSymbol
        (fun y ↦ Matrix.of fun p q ↦ g y (Pi.single p 1) (Pi.single q 1)) i j k x :=
  manifold_christoffelSymbol_eq_christoffelSymbol g.isLeviCivitaConnection_leviCivitaConnection
    x₀ x i j k

end

end Papers.arxiv_1308_1092
