module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Kane, Andrew Shallue, "Lifting
   Automorphisms of Quotients by Central Subgroups", arXiv:1304.4632 (v1),
   https://arxiv.org/abs/1304.4632. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_1304_4632.HomomorphicLifts
public import Papers.arxiv_1304_4632.SchultePresentation

import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subgroup $K = \langle x_1, x_2 \rangle$, Heisenberg Coordinates, and Matrix Lift Solutions

This module formalizes the subgroup $K = \langle x_1, x_2 \rangle \trianglelefteq A$, its
Heisenberg normal form and exponent $p$, the cyclic quotient $A/K$ and exponent bounds on $A$, the
explicit $6 \times 3$ relator exponent-sum matrix of Schulte's presentation and its exact count of
$p^{n-3}$ solutions modulo $p^{n-2}$, and the center and centralizer structure of $K$ from
Section 3 of Ben Kane and Andrew Shallue, *Lifting Automorphisms of Quotients by Central Subgroups*
(`arXiv:1304.4632v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1304_4632.schulteK`, `Papers.arxiv_1304_4632.schulteK_normal`,
  `Papers.arxiv_1304_4632.exists_heisenberg_coords_of_mem_schulteK`,
  `Papers.arxiv_1304_4632.heisenberg_comm_eq`,
  `Papers.arxiv_1304_4632.pow_prime_eq_one_of_mem_schulteK`: normality of
  $K = \langle x_1, x_2 \rangle$, Heisenberg coordinates, commutator formula, and $K^p = 1$.
- `Papers.arxiv_1304_4632.quotient_schulteK_eq_zpowers_X3`,
  `Papers.arxiv_1304_4632.commutator_le_schulteK`,
  `Papers.arxiv_1304_4632.pow_sub_one_mul_pow_mem_schulteK`,
  `Papers.arxiv_1304_4632.pow_exponent_schulteAutGroup_eq_one`: cyclicity of $A/K$,
  $A' \le K$, $A^{(p-1)p^{n-3}} \le K$, and $g^{(p-1)p^{n-2}} = 1$.
- `Papers.arxiv_1304_4632.schulteRels_lift_zero_eq_one`,
  `Papers.arxiv_1304_4632.schulteRels_lift_one_eq_one`,
  `Papers.arxiv_1304_4632.schulteRels_lift_two_eq_one`,
  `Papers.arxiv_1304_4632.schulteRels_lift_mem_schulteK`: relator evaluations on tuples
  $\overline{x}$ with $\overline{x}_1, \overline{x}_2 \in K$.
- `Papers.arxiv_1304_4632.relExpMatrix_schulteRels`,
  `Papers.arxiv_1304_4632.card_schulteMatrixSolutions`: explicit $6 \times 3$ exponent-sum
  matrix and exact solution count $p^{n-3}$ modulo $p^{n-2}$.
- `Papers.arxiv_1304_4632.card_schulteK`,
  `Papers.arxiv_1304_4632.schulteK_inf_zpowers_schulteZ`,
  `Papers.arxiv_1304_4632.center_schulteK_map_subtype`,
  `Papers.arxiv_1304_4632.commute_iff_mem_zpowers_sup_center_of_mem_schulteK`: $|K| = p^3$,
  $K \cap \langle z \rangle = \langle z^{p^{n-3}} \rangle$, $Z(K) = Z \cap K$, and
  $C_K(h) = \langle h \rangle Z(K)$ for $h \in K \setminus Z(K)$.

## Source correspondence

Corresponds to Section 3 (lines 612–746, proof of Theorem `\label{inng}` and the inner Lemma on
$Z(K) = Z \cap K$) of `main.tex` (`arXiv:1304.4632v1`).
-/

namespace Papers.arxiv_1304_4632

open scoped Matrix

public section

section SubgroupKAndHeisenberg

/-- The subgroup $K := \langle x_1, x_2 \rangle$ of `SchulteAutGroup p n a aInv j k`. -/
def schulteK (p n : ℕ) (a aInv j k : ℤ) : Subgroup (SchulteAutGroup p n a aInv j k) :=
  Subgroup.closure {schulteX1 p n a aInv j k, schulteX2 p n a aInv j k}

/-- Definitional characterization of `schulteK`. -/
theorem schulteK_def (p n : ℕ) (a aInv j k : ℤ) :
    schulteK p n a aInv j k =
      Subgroup.closure {schulteX1 p n a aInv j k, schulteX2 p n a aInv j k} := by
  rfl

/-- Generator $x_1$ belongs to `schulteK`. -/
@[simp]
theorem schulteX1_mem_schulteK (p n : ℕ) (a aInv j k : ℤ) :
    schulteX1 p n a aInv j k ∈ schulteK p n a aInv j k :=
  Subgroup.subset_closure (by simp)

/-- Generator $x_2$ belongs to `schulteK`. -/
@[simp]
theorem schulteX2_mem_schulteK (p n : ℕ) (a aInv j k : ℤ) :
    schulteX2 p n a aInv j k ∈ schulteK p n a aInv j k :=
  Subgroup.subset_closure (by simp)

/-- The commutator $z^{p^{n-3}} = x_1^{-1} x_2^{-1} x_1 x_2$ belongs to `schulteK`. -/
theorem schulteZ_pow_mem_schulteK (p n : ℕ) (hp : 1 ≤ p) (a aInv j k : ℤ) :
    schulteZ p n a aInv j k ^ (p ^ (n - 3)) ∈ schulteK p n a aInv j k := by
  rw [← schulte_comm_X1_X2 p n hp a aInv j k]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _
      (Subgroup.mul_mem _
        (Subgroup.inv_mem _ (schulteX1_mem_schulteK p n a aInv j k))
        (Subgroup.inv_mem _ (schulteX2_mem_schulteK p n a aInv j k)))
      (schulteX1_mem_schulteK p n a aInv j k))
    (schulteX2_mem_schulteK p n a aInv j k)

private lemma schulteX3_pow_mul_mem_schulteK (p n : ℕ) (hp : 1 ≤ p) (a aInv j k : ℤ) (c : ℤ) :
    schulteX3 p n a aInv j k ^ (c * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) ∈
      schulteK p n a aInv j k := by
  have hexp : c * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) =
      ((p - 1 : ℕ) : ℤ) * (((p ^ (n - 3) : ℕ) : ℤ) * c) := by push_cast [hp]; ring
  have hz_def : schulteX3 p n a aInv j k ^ (p - 1) = schulteZ p n a aInv j k := rfl
  rw [hexp, zpow_mul, zpow_natCast, hz_def, zpow_mul, zpow_natCast]
  exact Subgroup.zpow_mem _ (schulteZ_pow_mem_schulteK p n hp a aInv j k) c

private lemma conj_inv_schulteX3_mem_schulteK (p n : ℕ) (hp : 1 ≤ p) (a aInv j k : ℤ)
    {h : SchulteAutGroup p n a aInv j k} (hh : h ∈ schulteK p n a aInv j k) :
    (schulteX3 p n a aInv j k)⁻¹ * h * schulteX3 p n a aInv j k ∈
      schulteK p n a aInv j k := by
  let x₃ := schulteX3 p n a aInv j k
  let K := schulteK p n a aInv j k
  refine Subgroup.closure_induction (fun g hg ↦ ?_)
    (by simp)
    (fun u v _ _ hu hv ↦ by
      have hm : x₃⁻¹ * (u * v) * x₃ = (x₃⁻¹ * u * x₃) * (x₃⁻¹ * v * x₃) := by group
      rw [hm]
      exact Subgroup.mul_mem K hu hv)
    (fun u _ hu ↦ by
      have hi : x₃⁻¹ * u⁻¹ * x₃ = (x₃⁻¹ * u * x₃)⁻¹ := by group
      rw [hi]
      exact Subgroup.inv_mem K hu) hh
  rcases Set.mem_insert_iff.mp hg with rfl | hg2
  · rw [schulteX3_inv_mul_X1_mul_X3, ← neg_mul]
    exact Subgroup.mul_mem K
      (Subgroup.zpow_mem K (schulteX1_mem_schulteK p n a aInv j k) a)
      (schulteX3_pow_mul_mem_schulteK p n hp a aInv j k (-j))
  · rw [Set.mem_singleton_iff.mp hg2, schulteX3_inv_mul_X2_mul_X3, ← neg_mul]
    exact Subgroup.mul_mem K
      (Subgroup.zpow_mem K (schulteX2_mem_schulteK p n a aInv j k) aInv)
      (schulteX3_pow_mul_mem_schulteK p n hp a aInv j k (-k))

private lemma conj_pow_inv_schulteX3_mem_schulteK (p n : ℕ) (hp : 1 ≤ p) (a aInv j k : ℤ)
    (r : ℕ) {h : SchulteAutGroup p n a aInv j k} (hh : h ∈ schulteK p n a aInv j k) :
    ((schulteX3 p n a aInv j k)⁻¹) ^ r * h * schulteX3 p n a aInv j k ^ r ∈
      schulteK p n a aInv j k := by
  induction r generalizing h with
  | zero => simpa using hh
  | succ r ih =>
    have hstep : ((schulteX3 p n a aInv j k)⁻¹) ^ (r + 1) * h *
        schulteX3 p n a aInv j k ^ (r + 1) =
        ((schulteX3 p n a aInv j k)⁻¹) ^ r *
          ((schulteX3 p n a aInv j k)⁻¹ * h * schulteX3 p n a aInv j k) *
          schulteX3 p n a aInv j k ^ r := by
      rw [pow_succ, pow_succ']
      group
    rw [hstep]
    exact ih (conj_inv_schulteX3_mem_schulteK p n hp a aInv j k hh)

/-- The subgroup $K = \langle x_1, x_2 \rangle$ is normal in `SchulteAutGroup p n a aInv j k`. -/
theorem schulteK_normal (p n : ℕ) (hp : Nat.Prime p) (a aInv j k : ℤ) :
    (schulteK p n a aInv j k).Normal := by
  let K := schulteK p n a aInv j k
  let x₃ := schulteX3 p n a aInv j k
  let m : ℕ := (p - 1) * p ^ (n - 2)
  have hm_pos : 1 ≤ m :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)
  have hx3_m : x₃ ^ m = 1 := by
    dsimp [m, x₃]
    rw [pow_mul]
    exact schulteZ_pow p n a aInv j k
  have hconj_x3 : ∀ {h}, h ∈ K → x₃ * h * x₃⁻¹ ∈ K := by
    intro h hh
    have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
    have hx3_eq : x₃⁻¹ ^ (m - 1) = x₃ := by
      calc
        x₃⁻¹ ^ (m - 1) = x₃⁻¹ ^ (m - 1) * (x₃⁻¹ * x₃) := by group
        _ = x₃⁻¹ ^ m * x₃ := by rw [← mul_assoc, ← pow_succ, hm_eq]
        _ = (x₃ ^ m)⁻¹ * x₃ := by rw [inv_pow]
        _ = x₃ := by rw [hx3_m, inv_one, one_mul]
    have hx3_inv_eq : x₃ ^ (m - 1) = x₃⁻¹ := by
      calc
        x₃ ^ (m - 1) = (x₃⁻¹ ^ (m - 1))⁻¹ := by rw [inv_pow, inv_inv]
        _ = x₃⁻¹ := by rw [hx3_eq]
    have hmem := conj_pow_inv_schulteX3_mem_schulteK p n hp.one_le a aInv j k (m - 1) hh
    rwa [hx3_eq, hx3_inv_eq] at hmem
  let π : FreeGroup (Fin 3) →* SchulteAutGroup p n a aInv j k :=
    PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
  have hword : ∀ (w : FreeGroup (Fin 3)) {h}, h ∈ K → π w * h * (π w)⁻¹ ∈ K := by
    intro w
    induction w using FreeGroup.induction_on with
    | one =>
      intro h hh
      simpa using hh
    | of i =>
      intro h hh
      fin_cases i
      · exact Subgroup.mul_mem K
          (Subgroup.mul_mem K (schulteX1_mem_schulteK p n a aInv j k) hh)
          (Subgroup.inv_mem K (schulteX1_mem_schulteK p n a aInv j k))
      · exact Subgroup.mul_mem K
          (Subgroup.mul_mem K (schulteX2_mem_schulteK p n a aInv j k) hh)
          (Subgroup.inv_mem K (schulteX2_mem_schulteK p n a aInv j k))
      · exact hconj_x3 hh
    | inv_of i =>
      intro h hh
      rw [map_inv, inv_inv]
      fin_cases i
      · exact Subgroup.mul_mem K
          (Subgroup.mul_mem K (Subgroup.inv_mem K (schulteX1_mem_schulteK p n a aInv j k)) hh)
          (schulteX1_mem_schulteK p n a aInv j k)
      · exact Subgroup.mul_mem K
          (Subgroup.mul_mem K (Subgroup.inv_mem K (schulteX2_mem_schulteK p n a aInv j k)) hh)
          (schulteX2_mem_schulteK p n a aInv j k)
      · exact conj_inv_schulteX3_mem_schulteK p n hp.one_le a aInv j k hh
    | mul w₁ w₂ ih₁ ih₂ =>
      intro h hh
      have hmul : π (w₁ * w₂) * h * (π (w₁ * w₂))⁻¹ =
          π w₁ * (π w₂ * h * (π w₂)⁻¹) * (π w₁)⁻¹ := by
        simp only [map_mul]
        group
      rw [hmul]
      exact ih₁ (ih₂ hh)
  refine ⟨fun h hh g ↦ ?_⟩
  rcases QuotientGroup.mk_surjective g with ⟨w, rfl⟩
  exact hword w hh

private lemma heisenberg_swap_zpow {G : Type*} [Group G] {x₁ x₂ z₀ : G}
    (hz₀ : z₀ ∈ Subgroup.center G) (hcomm : x₁⁻¹ * x₂⁻¹ * x₁ * x₂ = z₀) (a₁ b₁ : ℤ) :
    x₂ ^ b₁ * x₁ ^ a₁ = x₁ ^ a₁ * x₂ ^ b₁ * z₀ ^ (-(a₁ * b₁)) := by
  have hzc : ∀ (c : ℤ) (g : G), z₀ ^ c * g = g * z₀ ^ c := fun c g ↦
    (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz₀ c) g).symm
  have h21_one : x₂ * x₁ = x₁ * x₂ * z₀⁻¹ := by
    have h12 : x₁ * x₂ = x₂ * x₁ * z₀ := by
      calc
        x₁ * x₂ = x₂ * x₁ * (x₁⁻¹ * x₂⁻¹ * x₁ * x₂) := by group
        _ = x₂ * x₁ * z₀ := by rw [hcomm]
    calc
      x₂ * x₁ = (x₂ * x₁ * z₀) * z₀⁻¹ := by group
      _ = x₁ * x₂ * z₀⁻¹ := by rw [h12]
  have h_nat_b : ∀ m : ℕ, x₂ ^ m * x₁ = x₁ * x₂ ^ m * z₀ ^ (-(m : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        x₂ ^ (m + 1) * x₁ = x₂ ^ m * (x₂ * x₁) := by rw [pow_succ, mul_assoc]
        _ = x₂ ^ m * (x₁ * x₂ * z₀⁻¹) := by rw [h21_one]
        _ = (x₂ ^ m * x₁) * x₂ * z₀⁻¹ := by group
        _ = (x₁ * x₂ ^ m * z₀ ^ (-(m : ℤ))) * x₂ * z₀⁻¹ := by rw [ih]
        _ = x₁ * x₂ ^ m * (z₀ ^ (-(m : ℤ)) * x₂) * z₀⁻¹ := by group
        _ = x₁ * x₂ ^ m * (x₂ * z₀ ^ (-(m : ℤ))) * z₀⁻¹ := by rw [hzc]
        _ = x₁ * x₂ ^ (m + 1) * (z₀ ^ (-(m : ℤ)) * z₀ ^ (-1 : ℤ)) := by
          rw [pow_succ, zpow_neg_one]
          group
        _ = x₁ * x₂ ^ (m + 1) * z₀ ^ (-((m + 1 : ℕ) : ℤ)) := by
          rw [← zpow_add]
          congr 2
          push_cast
          ring
  have h_int_b : ∀ b : ℤ, x₂ ^ b * x₁ = x₁ * x₂ ^ b * z₀ ^ (-b) := by
    intro b
    cases b with
    | ofNat m => simpa using h_nat_b m
    | negSucc m =>
      rw [zpow_negSucc, Int.negSucc_eq, neg_neg]
      apply mul_left_cancel (a := x₂ ^ (m + 1))
      calc
        x₂ ^ (m + 1) * ((x₂ ^ (m + 1))⁻¹ * x₁) = x₁ := by group
        _ = x₁ * x₂ ^ (m + 1) * (x₂ ^ (m + 1))⁻¹ *
              (z₀ ^ (-((m + 1 : ℕ) : ℤ)) * z₀ ^ (((m + 1 : ℕ) : ℤ))) := by
          rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one]; group
        _ = x₁ * x₂ ^ (m + 1) * ((x₂ ^ (m + 1))⁻¹ * z₀ ^ (-((m + 1 : ℕ) : ℤ))) *
              z₀ ^ (((m + 1 : ℕ) : ℤ)) := by group
        _ = (x₁ * x₂ ^ (m + 1) * z₀ ^ (-((m + 1 : ℕ) : ℤ))) *
              (x₂ ^ (m + 1))⁻¹ * z₀ ^ (((m + 1 : ℕ) : ℤ)) := by
          rw [← hzc (-((m + 1 : ℕ) : ℤ)) (x₂ ^ (m + 1))⁻¹]; group
        _ = (x₂ ^ (m + 1) * x₁) * (x₂ ^ (m + 1))⁻¹ * z₀ ^ (((m + 1 : ℕ) : ℤ)) := by
          rw [← h_nat_b (m + 1)]
        _ = x₂ ^ (m + 1) * (x₁ * (x₂ ^ (m + 1))⁻¹ * z₀ ^ (((m + 1 : ℕ) : ℤ))) := by
          push_cast; group
  have h_nat_a : ∀ m : ℕ, x₂ ^ b₁ * x₁ ^ m = x₁ ^ m * x₂ ^ b₁ * z₀ ^ (-((m : ℤ) * b₁)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        x₂ ^ b₁ * x₁ ^ (m + 1) = (x₂ ^ b₁ * x₁ ^ m) * x₁ := by rw [pow_succ, mul_assoc]
        _ = (x₁ ^ m * x₂ ^ b₁ * z₀ ^ (-((m : ℤ) * b₁))) * x₁ := by rw [ih]
        _ = x₁ ^ m * x₂ ^ b₁ * (z₀ ^ (-((m : ℤ) * b₁)) * x₁) := by group
        _ = x₁ ^ m * (x₂ ^ b₁ * x₁) * z₀ ^ (-((m : ℤ) * b₁)) := by
          rw [hzc]
          group
        _ = x₁ ^ m * (x₁ * x₂ ^ b₁ * z₀ ^ (-b₁)) * z₀ ^ (-((m : ℤ) * b₁)) := by rw [h_int_b]
        _ = x₁ ^ (m + 1) * x₂ ^ b₁ * (z₀ ^ (-b₁) * z₀ ^ (-((m : ℤ) * b₁))) := by
          rw [pow_succ]
          group
        _ = x₁ ^ (m + 1) * x₂ ^ b₁ * z₀ ^ (-(((m + 1 : ℕ) : ℤ) * b₁)) := by
          rw [← zpow_add]
          congr 2
          push_cast
          ring
  cases a₁ with
  | ofNat m => simpa using h_nat_a m
  | negSucc m =>
    rw [zpow_negSucc, Int.negSucc_eq, neg_mul, neg_neg]
    apply mul_left_cancel (a := x₁ ^ (m + 1))
    calc
      x₁ ^ (m + 1) * (x₂ ^ b₁ * (x₁ ^ (m + 1))⁻¹)
        = (x₁ ^ (m + 1) * x₂ ^ b₁ * z₀ ^ (-(((m + 1 : ℕ) : ℤ) * b₁))) *
            z₀ ^ ((((m + 1 : ℕ) : ℤ) * b₁)) * (x₁ ^ (m + 1))⁻¹ := by
          rw [mul_assoc (x₁ ^ (m + 1) * x₂ ^ b₁), ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
          group
      _ = (x₂ ^ b₁ * x₁ ^ (m + 1)) *
            z₀ ^ ((((m + 1 : ℕ) : ℤ) * b₁)) * (x₁ ^ (m + 1))⁻¹ := by rw [← h_nat_a (m + 1)]
      _ = x₂ ^ b₁ * x₁ ^ (m + 1) * (z₀ ^ ((((m + 1 : ℕ) : ℤ) * b₁)) * (x₁ ^ (m + 1))⁻¹) := by
          group
      _ = x₂ ^ b₁ * (x₁ ^ (m + 1) * (x₁ ^ (m + 1))⁻¹) *
            z₀ ^ ((((m + 1 : ℕ) : ℤ) * b₁)) := by
          rw [hzc]
          group
      _ = x₁ ^ (m + 1) * ((x₁ ^ (m + 1))⁻¹ * x₂ ^ b₁ * z₀ ^ (((m : ℤ) + 1) * b₁)) := by
          push_cast
          group

/-- Multiplication law for Heisenberg triples $x_1^{a_1} x_2^{b_1} z_0^{c_1}$ where
$z_0 = z^{p^{n-3}}$. -/
theorem heisenberg_mul_eq (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    let x₁ := schulteX1 p n a aInv j k
    let x₂ := schulteX2 p n a aInv j k
    let z₀ := schulteZ p n a aInv j k ^ (p ^ (n - 3))
    (x₁ ^ a₁ * x₂ ^ b₁ * z₀ ^ c₁) * (x₁ ^ a₂ * x₂ ^ b₂ * z₀ ^ c₂) =
      x₁ ^ (a₁ + a₂) * x₂ ^ (b₁ + b₂) * z₀ ^ (c₁ + c₂ - a₂ * b₁) := by
  intro x₁ x₂ z₀
  have hz : schulteZ p n a aInv j k ∈ Subgroup.center (SchulteAutGroup p n a aInv j k) :=
    schulteZ_mem_center p n hp hp_odd hn a aInv j k ha haInv hjk
  have hz₀ : z₀ ∈ Subgroup.center (SchulteAutGroup p n a aInv j k) :=
    Subgroup.pow_mem _ hz (p ^ (n - 3))
  have hzc : ∀ (c : ℤ) (g : SchulteAutGroup p n a aInv j k), z₀ ^ c * g = g * z₀ ^ c :=
    fun c g ↦ (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz₀ c) g).symm
  have hcomm : x₁⁻¹ * x₂⁻¹ * x₁ * x₂ = z₀ := schulte_comm_X1_X2 p n hp.one_le a aInv j k
  calc
    (x₁ ^ a₁ * x₂ ^ b₁ * z₀ ^ c₁) * (x₁ ^ a₂ * x₂ ^ b₂ * z₀ ^ c₂)
      = x₁ ^ a₁ * x₂ ^ b₁ * (z₀ ^ c₁ * (x₁ ^ a₂ * x₂ ^ b₂)) * z₀ ^ c₂ := by group
    _ = x₁ ^ a₁ * (x₂ ^ b₁ * x₁ ^ a₂) * x₂ ^ b₂ * (z₀ ^ c₁ * z₀ ^ c₂) := by
      rw [hzc c₁ (x₁ ^ a₂ * x₂ ^ b₂)]
      group
    _ = x₁ ^ a₁ * (x₁ ^ a₂ * x₂ ^ b₁ * z₀ ^ (-(a₂ * b₁))) * x₂ ^ b₂ * (z₀ ^ c₁ * z₀ ^ c₂) := by
      rw [heisenberg_swap_zpow hz₀ hcomm a₂ b₁]
    _ = x₁ ^ a₁ * x₁ ^ a₂ * x₂ ^ b₁ * (z₀ ^ (-(a₂ * b₁)) * x₂ ^ b₂) * (z₀ ^ c₁ * z₀ ^ c₂) := by
      group
    _ = (x₁ ^ a₁ * x₁ ^ a₂) * (x₂ ^ b₁ * x₂ ^ b₂) *
          (z₀ ^ (-(a₂ * b₁)) * z₀ ^ c₁ * z₀ ^ c₂) := by
      rw [hzc (-(a₂ * b₁)) (x₂ ^ b₂)]
      group
    _ = x₁ ^ (a₁ + a₂) * x₂ ^ (b₁ + b₂) * z₀ ^ (c₁ + c₂ - a₂ * b₁) := by
      rw [← zpow_add, ← zpow_add, ← zpow_add, ← zpow_add]
      congr 2
      ring

/-- Commutator formula for Heisenberg triples $x_1^{a_i} x_2^{b_i} z_0^{c_i}$ where
$z_0 = z^{p^{n-3}}$. -/
theorem heisenberg_comm_eq (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    let x₁ := schulteX1 p n a aInv j k
    let x₂ := schulteX2 p n a aInv j k
    let z₀ := schulteZ p n a aInv j k ^ (p ^ (n - 3))
    (x₁ ^ a₁ * x₂ ^ b₁ * z₀ ^ c₁)⁻¹ * (x₁ ^ a₂ * x₂ ^ b₂ * z₀ ^ c₂)⁻¹ *
      (x₁ ^ a₁ * x₂ ^ b₁ * z₀ ^ c₁) * (x₁ ^ a₂ * x₂ ^ b₂ * z₀ ^ c₂) =
      z₀ ^ (a₁ * b₂ - a₂ * b₁) := by
  intro x₁ x₂ z₀
  let h₁ := x₁ ^ a₁ * x₂ ^ b₁ * z₀ ^ c₁
  let h₂ := x₁ ^ a₂ * x₂ ^ b₂ * z₀ ^ c₂
  have hm12 : h₁ * h₂ = x₁ ^ (a₁ + a₂) * x₂ ^ (b₁ + b₂) * z₀ ^ (c₁ + c₂ - a₂ * b₁) :=
    heisenberg_mul_eq p n hp hp_odd hn a aInv j k ha haInv hjk a₁ b₁ c₁ a₂ b₂ c₂
  have hm21 : h₂ * h₁ = x₁ ^ (a₁ + a₂) * x₂ ^ (b₁ + b₂) * z₀ ^ (c₁ + c₂ - a₁ * b₂) := by
    simpa [add_comm a₂ a₁, add_comm b₂ b₁, add_comm c₂ c₁] using
      heisenberg_mul_eq p n hp hp_odd hn a aInv j k ha haInv hjk a₂ b₂ c₂ a₁ b₁ c₁
  calc
    h₁⁻¹ * h₂⁻¹ * h₁ * h₂ = (h₂ * h₁)⁻¹ * (h₁ * h₂) := by group
    _ = (x₁ ^ (a₁ + a₂) * x₂ ^ (b₁ + b₂) * z₀ ^ (c₁ + c₂ - a₁ * b₂))⁻¹ *
          (x₁ ^ (a₁ + a₂) * x₂ ^ (b₁ + b₂) * z₀ ^ (c₁ + c₂ - a₂ * b₁)) := by rw [hm12, hm21]
    _ = (z₀ ^ (c₁ + c₂ - a₁ * b₂))⁻¹ * z₀ ^ (c₁ + c₂ - a₂ * b₁) := by group
    _ = z₀ ^ (a₁ * b₂ - a₂ * b₁) := by
      rw [← zpow_neg, ← zpow_add]
      congr 1
      ring

private lemma schulteZ0_pow_prime (p n : ℕ) (hn : 3 ≤ n) (a aInv j k : ℤ) :
    (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ p = 1 := by
  rw [← pow_mul]
  have hexp : p ^ (n - 3) * p = p ^ (n - 2) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hexp]
  exact schulteZ_pow p n a aInv j k

private lemma zpow_mod_prime_eq {G : Type*} [Group G] {g : G} {p : ℕ} [NeZero p]
    (hg : g ^ p = 1) (m : ℤ) :
    g ^ m = g ^ (m : ZMod p).val := by
  have hdvd : (p : ℤ) ∣ m - ((m : ZMod p).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hm : m = ((m : ZMod p).val : ℤ) + (p : ℤ) * q := by omega
  conv_lhs => rw [hm]
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hg, one_zpow, mul_one]

/-- Every element of `schulteK p n a aInv j k` admits Heisenberg coordinates
$(\alpha, \beta, \gamma) \in (\mathbb{Z}/p\mathbb{Z})^3$ such that
$h = x_1^{\alpha} x_2^{\beta} (z^{p^{n-3}})^{\gamma}$. -/
theorem exists_heisenberg_coords_of_mem_schulteK (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    {h : SchulteAutGroup p n a aInv j k} (hh : h ∈ schulteK p n a aInv j k) :
    ∃ α β γ : ZMod p,
      h = schulteX1 p n a aInv j k ^ α.val *
            schulteX2 p n a aInv j k ^ β.val *
            (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ γ.val := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let x₁ := schulteX1 p n a aInv j k
  let x₂ := schulteX2 p n a aInv j k
  let z₀ := schulteZ p n a aInv j k ^ (p ^ (n - 3))
  have hx1p : x₁ ^ p = 1 := schulteX1_pow p n a aInv j k
  have hx2p : x₂ ^ p = 1 := schulteX2_pow p n a aInv j k
  have hz0p : z₀ ^ p = 1 := schulteZ0_pow_prime p n hn a aInv j k
  have hnorm : ∀ a₁ b₁ c₁ : ℤ,
      ∃ α β γ : ZMod p, x₁ ^ a₁ * x₂ ^ b₁ * z₀ ^ c₁ = x₁ ^ α.val * x₂ ^ β.val * z₀ ^ γ.val :=
    fun a₁ b₁ c₁ ↦ ⟨(a₁ : ZMod p), (b₁ : ZMod p), (c₁ : ZMod p), by
      rw [zpow_mod_prime_eq hx1p a₁, zpow_mod_prime_eq hx2p b₁, zpow_mod_prime_eq hz0p c₁]⟩
  refine Subgroup.closure_induction (fun g hg ↦ ?_)
    ⟨0, 0, 0, by simp⟩
    (fun u v _ _ ⟨α₁, β₁, γ₁, hu⟩ ⟨α₂, β₂, γ₂, hv⟩ ↦ ?_)
    (fun u _ ⟨α, β, γ, hu⟩ ↦ ?_) hh
  · rcases Set.mem_insert_iff.mp hg with rfl | hg2
    · refine ⟨1, 0, 0, ?_⟩
      simp [ZMod.val_one]
    · rw [Set.mem_singleton_iff.mp hg2]
      refine ⟨0, 1, 0, ?_⟩
      simp [ZMod.val_one]
  · rw [hu, hv, ← zpow_natCast x₁ α₁.val, ← zpow_natCast x₂ β₁.val, ← zpow_natCast z₀ γ₁.val,
      ← zpow_natCast x₁ α₂.val, ← zpow_natCast x₂ β₂.val, ← zpow_natCast z₀ γ₂.val,
      heisenberg_mul_eq p n hp hp_odd hn a aInv j k ha haInv hjk]
    exact hnorm _ _ _
  · obtain ⟨α', β', γ', hinv⟩ :=
      hnorm (-(α.val : ℤ)) (-(β.val : ℤ)) (-(γ.val : ℤ) - (α.val : ℤ) * (β.val : ℤ))
    refine ⟨α', β', γ', ?_⟩
    rw [← hinv]
    apply mul_left_cancel (a := u)
    rw [mul_inv_cancel, hu, ← zpow_natCast x₁ α.val, ← zpow_natCast x₂ β.val,
      ← zpow_natCast z₀ γ.val, heisenberg_mul_eq p n hp hp_odd hn a aInv j k ha haInv hjk]
    have ha0 : (α.val : ℤ) + -(α.val : ℤ) = 0 := by ring
    have hb0 : (β.val : ℤ) + -(β.val : ℤ) = 0 := by ring
    have hc0 : (γ.val : ℤ) + (-(γ.val : ℤ) - (α.val : ℤ) * (β.val : ℤ)) -
        -(α.val : ℤ) * (β.val : ℤ) = 0 := by ring
    rw [ha0, hb0, hc0]
    simp

private lemma heisenberg_pow_eq (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (a₁ b₁ c₁ : ℤ) (m : ℕ) :
    let x₁ := schulteX1 p n a aInv j k
    let x₂ := schulteX2 p n a aInv j k
    let z₀ := schulteZ p n a aInv j k ^ (p ^ (n - 3))
    (x₁ ^ a₁ * x₂ ^ b₁ * z₀ ^ c₁) ^ m =
      x₁ ^ ((m : ℤ) * a₁) * x₂ ^ ((m : ℤ) * b₁) *
        z₀ ^ ((m : ℤ) * c₁ - ((m * (m - 1) / 2 : ℕ) : ℤ) * (a₁ * b₁)) := by
  intro x₁ x₂ z₀
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, heisenberg_mul_eq p n hp hp_odd hn a aInv j k ha haInv hjk]
    have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      have heven1 : 2 ∣ (m + 1) * m := by
        simpa using (Nat.even_mul_pred_self (m + 1)).two_dvd
      have h2 : 2 * ((m + 1) * m / 2) = 2 * (m * (m - 1) / 2 + m) := by
        rw [Nat.mul_div_cancel' heven1, mul_add,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
        cases m with
        | zero => simp
        | succ d =>
          simp only [Nat.add_sub_cancel]
          ring
      omega
    have ha_exp : (m : ℤ) * a₁ + a₁ = ((m + 1 : ℕ) : ℤ) * a₁ := by push_cast; ring
    have hb_exp : (m : ℤ) * b₁ + b₁ = ((m + 1 : ℕ) : ℤ) * b₁ := by push_cast; ring
    have hc_exp : (m : ℤ) * c₁ - ((m * (m - 1) / 2 : ℕ) : ℤ) * (a₁ * b₁) + c₁ -
        a₁ * ((m : ℤ) * b₁) =
        ((m + 1 : ℕ) : ℤ) * c₁ - (((m + 1) * m / 2 : ℕ) : ℤ) * (a₁ * b₁) := by
      rw [htri]
      push_cast
      ring
    simp only [Nat.add_sub_cancel]
    rw [ha_exp, hb_exp, hc_exp]

/-- Every element of $K = \langle x_1, x_2 \rangle$ has exponent dividing $p$, i.e., $K^p = 1$. -/
theorem pow_prime_eq_one_of_mem_schulteK (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    {h : SchulteAutGroup p n a aInv j k} (hh : h ∈ schulteK p n a aInv j k) :
    h ^ p = 1 := by
  obtain ⟨α, β, γ, rfl⟩ :=
    exists_heisenberg_coords_of_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk hh
  let x₁ := schulteX1 p n a aInv j k
  let x₂ := schulteX2 p n a aInv j k
  let z₀ := schulteZ p n a aInv j k ^ (p ^ (n - 3))
  rw [← zpow_natCast x₁ α.val, ← zpow_natCast x₂ β.val, ← zpow_natCast z₀ γ.val,
    heisenberg_pow_eq p n hp hp_odd hn a aInv j k ha haInv hjk]
  have hx1p : x₁ ^ ((p : ℤ) * (α.val : ℤ)) = 1 := by
    rw [zpow_mul, zpow_natCast x₁ p, schulteX1_pow, one_zpow]
  have hx2p : x₂ ^ ((p : ℤ) * (β.val : ℤ)) = 1 := by
    rw [zpow_mul, zpow_natCast x₂ p, schulteX2_pow, one_zpow]
  have hp_div : p * (p - 1) / 2 = p * ((p - 1) / 2) := by
    have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
    rcases hp_odd' with ⟨m, rfl⟩
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hsub, ← mul_assoc, Nat.mul_comm (2 * m + 1) 2, mul_assoc,
      Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
  have hz0p : z₀ ^ ((p : ℤ) * (γ.val : ℤ) -
      ((p * (p - 1) / 2 : ℕ) : ℤ) * ((α.val : ℤ) * (β.val : ℤ))) = 1 := by
    rw [hp_div]
    have hexp : (p : ℤ) * (γ.val : ℤ) -
        ((p * ((p - 1) / 2) : ℕ) : ℤ) * ((α.val : ℤ) * (β.val : ℤ)) =
        (p : ℤ) * ((γ.val : ℤ) - (((p - 1) / 2 : ℕ) : ℤ) * ((α.val : ℤ) * (β.val : ℤ))) := by
      push_cast
      ring
    rw [hexp, zpow_mul, zpow_natCast z₀ p, schulteZ0_pow_prime p n hn a aInv j k, one_zpow]
  change x₁ ^ ((p : ℤ) * (α.val : ℤ)) * x₂ ^ ((p : ℤ) * (β.val : ℤ)) *
    z₀ ^ ((p : ℤ) * (γ.val : ℤ) -
      ((p * (p - 1) / 2 : ℕ) : ℤ) * ((α.val : ℤ) * (β.val : ℤ))) = 1
  rw [hx1p, hx2p, hz0p, mul_one, mul_one]

end SubgroupKAndHeisenberg

section QuotientAndExponent

/-- Normal-subgroup instance on `schulteK` whenever `[Fact (Nat.Prime p)]` is available. -/
instance instNormalSchulteK (p n : ℕ) [hp : Fact (Nat.Prime p)] (a aInv j k : ℤ) :
    (schulteK p n a aInv j k).Normal :=
  schulteK_normal p n hp.out a aInv j k

/-- The quotient $A / K$ is generated by the coset of $x_3$. -/
theorem quotient_schulteK_eq_zpowers_X3 (p n : ℕ) (hp : Nat.Prime p) (a aInv j k : ℤ) :
    have : (schulteK p n a aInv j k).Normal := schulteK_normal p n hp a aInv j k
    (⊤ : Subgroup (SchulteAutGroup p n a aInv j k ⧸ schulteK p n a aInv j k)) =
      Subgroup.zpowers
        (schulteX3 p n a aInv j k :
          SchulteAutGroup p n a aInv j k ⧸ schulteK p n a aInv j k) := by
  have : (schulteK p n a aInv j k).Normal := schulteK_normal p n hp a aInv j k
  let K := schulteK p n a aInv j k
  let Q := SchulteAutGroup p n a aInv j k ⧸ K
  let xbar₃ : Q := schulteX3 p n a aInv j k
  let π : FreeGroup (Fin 3) →* Q :=
    (QuotientGroup.mk' K).comp (PresentedGroup.mk (Set.range (schulteRels p n a aInv j k)))
  have h1 : π (FreeGroup.of 0) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (schulteX1_mem_schulteK p n a aInv j k)
  have h2 : π (FreeGroup.of 1) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (schulteX2_mem_schulteK p n a aInv j k)
  have hword : ∀ w : FreeGroup (Fin 3), π w ∈ Subgroup.zpowers xbar₃ := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i =>
      fin_cases i
      · simp [h1]
      · simp [h2]
      · exact Subgroup.mem_zpowers xbar₃
    | inv_of i =>
      rw [map_inv]
      fin_cases i
      · simp [h1]
      · simp [h2]
      · exact Subgroup.inv_mem _ (Subgroup.mem_zpowers xbar₃)
    | mul w₁ w₂ ih₁ ih₂ =>
      rw [map_mul]
      exact Subgroup.mul_mem _ ih₁ ih₂
  refine le_antisymm ?_ le_top
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rcases QuotientGroup.mk_surjective g with ⟨w, rfl⟩
  exact hword w

/-- In the quotient $A / K$, the coset of $x_3$ satisfies
$\overline{x}_3^{(p-1)p^{n-3}} = 1$. -/
theorem quotient_schulteX3_pow_eq_one (p n : ℕ) (hp : Nat.Prime p) (a aInv j k : ℤ) :
    have : (schulteK p n a aInv j k).Normal := schulteK_normal p n hp a aInv j k
    ((schulteX3 p n a aInv j k :
        SchulteAutGroup p n a aInv j k ⧸ schulteK p n a aInv j k)) ^
      ((p - 1) * p ^ (n - 3)) = 1 := by
  have : (schulteK p n a aInv j k).Normal := schulteK_normal p n hp a aInv j k
  dsimp only
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_mul]
  exact schulteZ_pow_mem_schulteK p n hp.one_le a aInv j k

/-- Since $A / K$ is cyclic and therefore abelian, the commutator subgroup $A'$ is contained in
$K$. -/
theorem commutator_le_schulteK (p n : ℕ) (hp : Nat.Prime p) (a aInv j k : ℤ) :
    commutator (SchulteAutGroup p n a aInv j k) ≤ schulteK p n a aInv j k := by
  have : (schulteK p n a aInv j k).Normal := schulteK_normal p n hp a aInv j k
  have htop := quotient_schulteK_eq_zpowers_X3 p n hp a aInv j k
  have hcomm : IsMulCommutative
      (SchulteAutGroup p n a aInv j k ⧸ schulteK p n a aInv j k) := by
    refine ⟨⟨fun u v ↦ ?_⟩⟩
    obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top u)
    obtain ⟨s, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top v)
    rw [← zpow_add, ← zpow_add, add_comm]
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm

/-- Every $(p-1)p^{n-3}$-th power in `SchulteAutGroup` lies in $K$, i.e.,
$A^{(p-1)p^{n-3}} \subseteq K$. -/
theorem pow_sub_one_mul_pow_mem_schulteK (p n : ℕ) (hp : Nat.Prime p) (a aInv j k : ℤ)
    (g : SchulteAutGroup p n a aInv j k) :
    g ^ ((p - 1) * p ^ (n - 3)) ∈ schulteK p n a aInv j k := by
  have : (schulteK p n a aInv j k).Normal := schulteK_normal p n hp a aInv j k
  have htop := quotient_schulteK_eq_zpowers_X3 p n hp a aInv j k
  let q : SchulteAutGroup p n a aInv j k ⧸ schulteK p n a aInv j k := g
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top q)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  change q ^ ((p - 1) * p ^ (n - 3)) = 1
  rw [← hr, ← zpow_natCast, ← zpow_mul, mul_comm r, zpow_mul, zpow_natCast,
    quotient_schulteX3_pow_eq_one p n hp a aInv j k, one_zpow]

/-- Every element of `SchulteAutGroup` satisfies $g^{(p-1)p^{n-2}} = 1$. -/
theorem pow_exponent_schulteAutGroup_eq_one (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (g : SchulteAutGroup p n a aInv j k) :
    g ^ ((p - 1) * p ^ (n - 2)) = 1 := by
  have hexp : (p - 1) * p ^ (n - 2) = ((p - 1) * p ^ (n - 3)) * p := by
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    rw [hn2, pow_succ, mul_assoc]
  rw [hexp, pow_mul]
  exact pow_prime_eq_one_of_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk
    (pow_sub_one_mul_pow_mem_schulteK p n hp a aInv j k g)

end QuotientAndExponent

section RelatorEvaluationsOnCosetReps

/-- Evaluating the first relator $r_0 = x_1^p$ on $\overline{x}$ with $\overline{x}_0 \in K$ yields
$1$. -/
theorem schulteRels_lift_zero_eq_one (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (xbar : Fin 3 → SchulteAutGroup p n a aInv j k)
    (hx0 : xbar 0 ∈ schulteK p n a aInv j k) :
    FreeGroup.lift xbar (schulteRels p n a aInv j k 0) = 1 := by
  have hrel : schulteRels p n a aInv j k 0 = FreeGroup.of 0 ^ p := rfl
  rw [hrel, map_pow, FreeGroup.lift_apply_of]
  exact pow_prime_eq_one_of_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk hx0

/-- Evaluating the second relator $r_1 = x_2^p$ on $\overline{x}$ with $\overline{x}_1 \in K$ yields
$1$. -/
theorem schulteRels_lift_one_eq_one (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (xbar : Fin 3 → SchulteAutGroup p n a aInv j k)
    (hx1 : xbar 1 ∈ schulteK p n a aInv j k) :
    FreeGroup.lift xbar (schulteRels p n a aInv j k 1) = 1 := by
  have hrel : schulteRels p n a aInv j k 1 = FreeGroup.of 1 ^ p := rfl
  rw [hrel, map_pow, FreeGroup.lift_apply_of]
  exact pow_prime_eq_one_of_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk hx1

/-- Evaluating the third relator $r_2 = x_3^{(p-1)p^{n-2}}$ on any tuple $\overline{x}$ yields $1$
because the exponent of $A$ divides $(p-1)p^{n-2}$. -/
theorem schulteRels_lift_two_eq_one (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (xbar : Fin 3 → SchulteAutGroup p n a aInv j k) :
    FreeGroup.lift xbar (schulteRels p n a aInv j k 2) = 1 := by
  have hrel : schulteRels p n a aInv j k 2 = FreeGroup.of 2 ^ ((p - 1) * p ^ (n - 2)) := rfl
  rw [hrel, map_pow, FreeGroup.lift_apply_of]
  exact pow_exponent_schulteAutGroup_eq_one p n hp hp_odd hn a aInv j k ha haInv hjk (xbar 2)

/-- Evaluating relators $r_3, r_4, r_5$ (in fact every relator $r_m$) on $\overline{x}$ with
$\overline{x}_0, \overline{x}_1 \in K$ produces an element of $K$, using $K \trianglelefteq A$ and
$A^{(p-1)p^{n-3}} \subseteq K$. -/
theorem schulteRels_lift_mem_schulteK (p n : ℕ) (hp : Nat.Prime p) (a aInv j k : ℤ)
    (xbar : Fin 3 → SchulteAutGroup p n a aInv j k)
    (hx0 : xbar 0 ∈ schulteK p n a aInv j k)
    (hx1 : xbar 1 ∈ schulteK p n a aInv j k)
    (r : Fin 6) (hr : r ∈ ({3, 4, 5} : Set (Fin 6))) :
    FreeGroup.lift xbar (schulteRels p n a aInv j k r) ∈ schulteK p n a aInv j k := by
  have hnorm : (schulteK p n a aInv j k).Normal := schulteK_normal p n hp a aInv j k
  let K := schulteK p n a aInv j k
  have hpow3 : ∀ c : ℤ, xbar 2 ^ (c * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) ∈ K := fun c ↦ by
    have hexp : c * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) =
        (((p - 1) * p ^ (n - 3) : ℕ) : ℤ) * c := by push_cast [hp.one_le]; ring
    rw [hexp, zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem K (pow_sub_one_mul_pow_mem_schulteK p n hp a aInv j k (xbar 2)) c
  rcases hr with rfl | rfl | rfl
  · change FreeGroup.lift xbar ((FreeGroup.of 0) ^ (-a) * (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 *
        FreeGroup.of 2 * (FreeGroup.of 2) ^ (j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) ∈ K
    simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
    rw [show xbar 0 ^ (-a) * (xbar 2)⁻¹ * xbar 0 * xbar 2 =
      xbar 0 ^ (-a) * ((xbar 2)⁻¹ * xbar 0 * (xbar 2)⁻¹⁻¹) by group]
    exact Subgroup.mul_mem K
      (Subgroup.mul_mem K (Subgroup.zpow_mem K hx0 (-a)) (hnorm.conj_mem _ hx0 (xbar 2)⁻¹))
      (hpow3 j)
  · change FreeGroup.lift xbar ((FreeGroup.of 1) ^ (-aInv) * (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 *
        FreeGroup.of 2 * (FreeGroup.of 2) ^ (k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) ∈ K
    simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
    rw [show xbar 1 ^ (-aInv) * (xbar 2)⁻¹ * xbar 1 * xbar 2 =
      xbar 1 ^ (-aInv) * ((xbar 2)⁻¹ * xbar 1 * (xbar 2)⁻¹⁻¹) by group]
    exact Subgroup.mul_mem K
      (Subgroup.mul_mem K (Subgroup.zpow_mem K hx1 (-aInv)) (hnorm.conj_mem _ hx1 (xbar 2)⁻¹))
      (hpow3 k)
  · change FreeGroup.lift xbar ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 *
        FreeGroup.of 1 * (FreeGroup.of 2) ^ (-(((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) ∈ K
    simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
    rw [show -(((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) =
      (-1 : ℤ) * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) by ring]
    exact Subgroup.mul_mem K
      (Subgroup.mul_mem K
        (Subgroup.mul_mem K (Subgroup.mul_mem K (Subgroup.inv_mem K hx0) (Subgroup.inv_mem K hx1))
          hx0) hx1) (hpow3 (-1))

end RelatorEvaluationsOnCosetReps

section ExponentMatrixAndSolutionCount

/-- Explicit $6 \times 3$ relator exponent-sum matrix `relExpMatrix (schulteRels p n a aInv j k)`
for Schulte's presentation. -/
theorem relExpMatrix_schulteRels (p n : ℕ) (a aInv j k : ℤ) :
    relExpMatrix (schulteRels p n a aInv j k) =
      let w : ℤ := ((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)
      Matrix.of
        ![![(p : ℤ), 0, 0],
          ![0, (p : ℤ), 0],
          ![0, 0, (((p - 1) * p ^ (n - 2) : ℕ) : ℤ)],
          ![1 - a, 0, j * w],
          ![0, 1 - aInv, k * w],
          ![0, 0, -w]] := by
  have hrel : schulteRels p n a aInv j k =
      let w : ℤ := ((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)
      ![FreeGroup.of 0 ^ p,
        FreeGroup.of 1 ^ p,
        FreeGroup.of 2 ^ ((p - 1) * p ^ (n - 2)),
        FreeGroup.of 0 ^ (-a) * (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 *
          FreeGroup.of 2 ^ (j * w),
        FreeGroup.of 1 ^ (-aInv) * (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 *
          FreeGroup.of 2 ^ (k * w),
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
          FreeGroup.of 2 ^ (-w)] := rfl
  ext r c
  rw [relExpMatrix_apply, hrel]
  fin_cases r <;> fin_cases c <;> simp <;> ring

private lemma zmod_mul_prime_eq_zero_iff_dvd_val {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (x : ZMod (p * q)) :
    (p : ZMod (p * q)) * x = 0 ↔ q ∣ x.val := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne' hq.ne'⟩
  have hcast : (p : ZMod (p * q)) * x = ((p * x.val : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.natCast_eq_zero_iff]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left hp, Nat.mul_dvd_mul_left p⟩

private lemma zmod_q_mul_intCast_eq_iff {p q : ℕ} (hq : 0 < q) (x y : ℤ) :
    ((q : ℤ) * x : ZMod (p * q)) = ((q : ℤ) * y : ZMod (p * q)) ↔
      (x : ZMod p) = (y : ZMod p) := by
  rw [← sub_eq_zero (a := ((q : ℤ) * x : ZMod (p * q))), ← sub_eq_zero (a := (x : ZMod p))]
  have hsub1 : ((q : ℤ) * x : ZMod (p * q)) - ((q : ℤ) * y : ZMod (p * q)) =
      (((q : ℤ) * (x - y) : ℤ) : ZMod (p * q)) := by push_cast; ring
  have hsub2 : (x : ZMod p) - (y : ZMod p) = ((x - y : ℤ) : ZMod p) := by push_cast; ring
  rw [hsub1, hsub2, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((p * q : ℕ) : ℤ) = (q : ℤ) * (p : ℤ) := by push_cast; ring
  rw [hcast]
  exact mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hq.ne')

private lemma schulteMatrixSolution_iff (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (w : Fin 6 → ℤ) (hw0 : w 0 = 0) (hw1 : w 1 = 0) (hw2 : w 2 = 0)
    (u₃ u₄ u₅ : ℤ)
    (hu3 : w 3 = ((p ^ (n - 3) : ℕ) : ℤ) * u₃)
    (hu4 : w 4 = ((p ^ (n - 3) : ℕ) : ℤ) * u₄)
    (hu5 : w 5 = ((p ^ (n - 3) : ℕ) : ℤ) * u₅)
    (v : Fin 3 → ZMod (p ^ (n - 2))) :
    ((relExpMatrix (schulteRels p n a aInv j k)).map Int.cast *ᵥ v =
        fun r ↦ (w r : ZMod (p ^ (n - 2)))) ↔
      p ^ (n - 3) ∣ (v 0).val ∧
      p ^ (n - 3) ∣ (v 1).val ∧
      ((v 2).val : ZMod p) = (u₅ : ZMod p) ∧
      (((v 0).val / p ^ (n - 3) : ℕ) : ZMod p) =
        (1 - (a : ZMod p))⁻¹ * ((u₃ : ZMod p) + (j : ZMod p) * (u₅ : ZMod p)) ∧
      (((v 1).val / p ^ (n - 3) : ℕ) : ZMod p) =
        (1 - (aInv : ZMod p))⁻¹ * ((u₄ : ZMod p) + (k : ZMod p) * (u₅ : ZMod p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let q : ℕ := p ^ (n - 3)
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hN : p ^ (n - 2) = p * q := by
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    rw [hn2, pow_succ']
  have : NeZero (p ^ (n - 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨_, ha_ne1⟩ := orderOf_zmod_prime_of_primitiveRoot p n hp hp_odd hn a ha
  have haInv_ne1 : (aInv : ZMod p) ≠ 1 := by
    intro h1; rw [h1, mul_one] at haInv; exact ha_ne1 haInv
  have h1a : (1 - (a : ZMod p)) ≠ 0 := sub_ne_zero.mpr ha_ne1.symm
  have h1aInv : (1 - (aInv : ZMod p)) ≠ 0 := sub_ne_zero.mpr haInv_ne1.symm
  have hdvd_iff : ∀ x : ZMod (p ^ (n - 2)), (p : ZMod (p ^ (n - 2))) * x = 0 ↔ q ∣ x.val := by
    intro x
    let e : ZMod (p ^ (n - 2)) ≃+* ZMod (p * q) := ZMod.ringEquivCongr hN
    have hval : (e x).val = x.val := ZMod.ringEquivCongr_val hN x
    have hmul : (p : ZMod (p ^ (n - 2))) * x = 0 ↔ (p : ZMod (p * q)) * e x = 0 :=
      ⟨fun h ↦ by simpa using congrArg e h, fun h ↦ e.injective (by simpa using h)⟩
    rw [hmul, zmod_mul_prime_eq_zero_iff_dvd_val hp.pos hq_pos, hval]
  have hq_cancel : ∀ x y : ℤ,
      (((q : ℤ) * x : ℤ) : ZMod (p ^ (n - 2))) = (((q : ℤ) * y : ℤ) : ZMod (p ^ (n - 2))) ↔
        (x : ZMod p) = (y : ZMod p) := by
    intro x y
    let e : ZMod (p ^ (n - 2)) ≃+* ZMod (p * q) := ZMod.ringEquivCongr hN
    have he : (((q : ℤ) * x : ℤ) : ZMod (p ^ (n - 2))) =
        (((q : ℤ) * y : ℤ) : ZMod (p ^ (n - 2))) ↔
        (((q : ℤ) * x : ℤ) : ZMod (p * q)) = (((q : ℤ) * y : ℤ) : ZMod (p * q)) :=
      ⟨fun h ↦ by simpa using congrArg e h, fun h ↦ e.injective (by simpa using h)⟩
    rw [he]
    simpa only [Int.cast_mul] using zmod_q_mul_intCast_eq_iff (p := p) hq_pos x y
  rw [relExpMatrix_schulteRels, funext_iff]
  have hforall : (∀ r : Fin 6,
      ((Matrix.of
        ![![(p : ℤ), 0, 0],
          ![0, (p : ℤ), 0],
          ![0, 0, (((p - 1) * p ^ (n - 2) : ℕ) : ℤ)],
          ![1 - a, 0, j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))],
          ![0, 1 - aInv, k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))],
          ![0, 0, -(((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))]]).map Int.cast *ᵥ v) r =
        (w r : ZMod (p ^ (n - 2)))) ↔
      (p : ZMod (p ^ (n - 2))) * v 0 = 0 ∧
      (p : ZMod (p ^ (n - 2))) * v 1 = 0 ∧
      ((1 - a : ℤ) : ZMod (p ^ (n - 2))) * v 0 +
        ((j * (((p : ℤ) - 1) * (q : ℤ)) : ℤ) : ZMod (p ^ (n - 2))) * v 2 =
        (w 3 : ZMod (p ^ (n - 2))) ∧
      ((1 - aInv : ℤ) : ZMod (p ^ (n - 2))) * v 1 +
        ((k * (((p : ℤ) - 1) * (q : ℤ)) : ℤ) : ZMod (p ^ (n - 2))) * v 2 =
        (w 4 : ZMod (p ^ (n - 2))) ∧
      ((-(((p : ℤ) - 1) * (q : ℤ)) : ℤ) : ZMod (p ^ (n - 2))) * v 2 =
        (w 5 : ZMod (p ^ (n - 2))) := by
    have hpow0 : (p : ZMod (p ^ (n - 2))) ^ (n - 2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h3 := h 3; have h4 := h 4; have h5 := h 5
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, hw0, hw1, Int.cast_zero, zero_mul, add_zero, zero_add] at h0 h1 h3 h4 h5
      refine ⟨by simpa using h0, by simpa using h1, ?_, ?_, ?_⟩
      · simpa [q] using h3
      · simpa [q] using h4
      · simpa [q] using h5
    · rintro ⟨h0, h1, h3, h4, h5⟩ r
      fin_cases r
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0, h0]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw1, h1]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw2, hpow0]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, q] using h3
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, q] using h4
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, q] using h5
  rw [hforall, hdvd_iff (v 0), hdvd_iff (v 1)]
  set d₀ : ℕ := (v 0).val / q
  set d₁ : ℕ := (v 1).val / q
  set m₂ : ℕ := (v 2).val
  have hv2_cast : (v 2 : ZMod (p ^ (n - 2))) = (m₂ : ZMod (p ^ (n - 2))) :=
    (ZMod.natCast_zmod_val (v 2)).symm
  have hrow5_iff : ((-(((p : ℤ) - 1) * (q : ℤ)) : ℤ) : ZMod (p ^ (n - 2))) * v 2 =
      (w 5 : ZMod (p ^ (n - 2))) ↔ (m₂ : ZMod p) = (u₅ : ZMod p) := by
    have hlhs : ((-(((p : ℤ) - 1) * (q : ℤ)) : ℤ) : ZMod (p ^ (n - 2))) * v 2 =
        (((q : ℤ) * (-((p : ℤ) - 1) * (m₂ : ℤ)) : ℤ) : ZMod (p ^ (n - 2))) := by
      rw [hv2_cast]
      push_cast
      ring
    rw [hlhs, hu5, hq_cancel]
    push_cast
    simp
  constructor
  · rintro ⟨hd0, hd1, hr3, hr4, hr5⟩
    have hv2 : (m₂ : ZMod p) = (u₅ : ZMod p) := hrow5_iff.mp hr5
    have hv0_eq : (v 0 : ZMod (p ^ (n - 2))) = ((q : ZMod (p ^ (n - 2))) * d₀) := by
      rw [← Nat.cast_mul, show q * d₀ = (v 0).val from Nat.mul_div_cancel' hd0,
        ZMod.natCast_zmod_val]
    have hv1_eq : (v 1 : ZMod (p ^ (n - 2))) = ((q : ZMod (p ^ (n - 2))) * d₁) := by
      rw [← Nat.cast_mul, show q * d₁ = (v 1).val from Nat.mul_div_cancel' hd1,
        ZMod.natCast_zmod_val]
    have hr3' : (((q : ℤ) * ((1 - a) * (d₀ : ℤ) + j * ((p : ℤ) - 1) * (m₂ : ℤ)) : ℤ) :
        ZMod (p ^ (n - 2))) = (((q : ℤ) * u₃ : ℤ) : ZMod (p ^ (n - 2))) := by
      rw [← hu3, ← hr3, hv0_eq, hv2_cast]
      push_cast
      ring
    have hr4' : (((q : ℤ) * ((1 - aInv) * (d₁ : ℤ) + k * ((p : ℤ) - 1) * (m₂ : ℤ)) : ℤ) :
        ZMod (p ^ (n - 2))) = (((q : ℤ) * u₄ : ℤ) : ZMod (p ^ (n - 2))) := by
      rw [← hu4, ← hr4, hv1_eq, hv2_cast]
      push_cast
      ring
    rw [hq_cancel] at hr3' hr4'
    have ht0 : (1 - (a : ZMod p)) * (d₀ : ZMod p) - (j : ZMod p) * (m₂ : ZMod p) =
        (u₃ : ZMod p) := by
      push_cast at hr3'
      simpa [sub_eq_add_neg] using hr3'
    have ht1 : (1 - (aInv : ZMod p)) * (d₁ : ZMod p) - (k : ZMod p) * (m₂ : ZMod p) =
        (u₄ : ZMod p) := by
      push_cast at hr4'
      simpa [sub_eq_add_neg] using hr4'
    rw [hv2, sub_eq_iff_eq_add] at ht0 ht1
    refine ⟨hd0, hd1, hv2, ?_, ?_⟩
    · rw [← ht0, inv_mul_cancel_left₀ h1a]
    · rw [← ht1, inv_mul_cancel_left₀ h1aInv]
  · rintro ⟨hd0, hd1, hv2, ht0, ht1⟩
    have hv0_eq : (v 0 : ZMod (p ^ (n - 2))) = ((q : ZMod (p ^ (n - 2))) * d₀) := by
      rw [← Nat.cast_mul, show q * d₀ = (v 0).val from Nat.mul_div_cancel' hd0,
        ZMod.natCast_zmod_val]
    have hv1_eq : (v 1 : ZMod (p ^ (n - 2))) = ((q : ZMod (p ^ (n - 2))) * d₁) := by
      rw [← Nat.cast_mul, show q * d₁ = (v 1).val from Nat.mul_div_cancel' hd1,
        ZMod.natCast_zmod_val]
    refine ⟨hd0, hd1, ?_, ?_, hrow5_iff.mpr hv2⟩
    · rw [hv0_eq, hv2_cast, hu3]
      have hlhs : ((1 - a : ℤ) : ZMod (p ^ (n - 2))) * ((q : ZMod (p ^ (n - 2))) * d₀) +
            ((j * (((p : ℤ) - 1) * (q : ℤ)) : ℤ) : ZMod (p ^ (n - 2))) * (m₂ : ZMod (p ^ (n - 2))) =
          (((q : ℤ) * ((1 - a) * (d₀ : ℤ) + j * ((p : ℤ) - 1) * (m₂ : ℤ)) : ℤ) :
            ZMod (p ^ (n - 2))) := by
        push_cast
        ring
      rw [hlhs, hq_cancel]
      push_cast
      rw [ZMod.natCast_self, zero_sub, mul_neg, mul_one,
        show (d₀ : ZMod p) = _ from ht0, hv2, mul_inv_cancel_left₀ h1a]
      ring
    · rw [hv1_eq, hv2_cast, hu4]
      have hlhs : ((1 - aInv : ℤ) : ZMod (p ^ (n - 2))) * ((q : ZMod (p ^ (n - 2))) * d₁) +
            ((k * (((p : ℤ) - 1) * (q : ℤ)) : ℤ) : ZMod (p ^ (n - 2))) * (m₂ : ZMod (p ^ (n - 2))) =
          (((q : ℤ) * ((1 - aInv) * (d₁ : ℤ) + k * ((p : ℤ) - 1) * (m₂ : ℤ)) : ℤ) :
            ZMod (p ^ (n - 2))) := by
        push_cast
        ring
      rw [hlhs, hq_cancel]
      push_cast
      rw [ZMod.natCast_self, zero_sub, mul_neg, mul_one,
        show (d₁ : ZMod p) = _ from ht1, hv2, mul_inv_cancel_left₀ h1aInv]
      ring

/-- Explicit bijection between the solution space of Schulte's $6 \times 3$ matrix congruence
modulo $p^{n-2}$ and `ZMod (p ^ (n - 3))`. -/
noncomputable def schulteMatrixSolutionsEquivZMod (p n : ℕ) (hp : Nat.Prime p)
    (hp_odd : p ≠ 2) (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (w : Fin 6 → ℤ) (hw0 : w 0 = 0) (hw1 : w 1 = 0) (hw2 : w 2 = 0)
    (hw3 : ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 3)
    (hw4 : ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 4)
    (hw5 : ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 5) :
    {v : Fin 3 → ZMod (p ^ (n - 2)) //
      (relExpMatrix (schulteRels p n a aInv j k)).map Int.cast *ᵥ v =
        fun r ↦ (w r : ZMod (p ^ (n - 2)))} ≃
      ZMod (p ^ (n - 3)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let q : ℕ := p ^ (n - 3)
  have hq_pos : 0 < q := pow_pos hp.pos _
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : NeZero (p ^ (n - 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hN : p ^ (n - 2) = p * q := by
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    rw [hn2, pow_succ']
  let u₃ : ℤ := Classical.choose hw3
  let u₄ : ℤ := Classical.choose hw4
  let u₅ : ℤ := Classical.choose hw5
  have hu3 : w 3 = ((p ^ (n - 3) : ℕ) : ℤ) * u₃ := Classical.choose_spec hw3
  have hu4 : w 4 = ((p ^ (n - 3) : ℕ) : ℤ) * u₄ := Classical.choose_spec hw4
  have hu5 : w 5 = ((p ^ (n - 3) : ℕ) : ℤ) * u₅ := Classical.choose_spec hw5
  let t₀ : ZMod p := (1 - (a : ZMod p))⁻¹ * ((u₃ : ZMod p) + (j : ZMod p) * (u₅ : ZMod p))
  let t₁ : ZMod p := (1 - (aInv : ZMod p))⁻¹ * ((u₄ : ZMod p) + (k : ZMod p) * (u₅ : ZMod p))
  let r₀ : ℕ := (u₅ : ZMod p).val
  have hr0_lt : r₀ < p := ZMod.val_lt _
  have ht0_lt : q * t₀.val < p ^ (n - 2) := by
    rw [hN, mul_comm p q]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t₀) hq_pos
  have ht1_lt : q * t₁.val < p ^ (n - 2) := by
    rw [hN, mul_comm p q]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t₁) hq_pos
  let mkVec : ZMod q → Fin 3 → ZMod (p ^ (n - 2)) := fun s ↦
    ![((q * t₀.val : ℕ) : ZMod (p ^ (n - 2))),
      ((q * t₁.val : ℕ) : ZMod (p ^ (n - 2))),
      ((r₀ + p * s.val : ℕ) : ZMod (p ^ (n - 2)))]
  have hmk_val2 : ∀ s : ZMod q, (mkVec s 2).val = r₀ + p * s.val := by
    intro s
    have hs_lt : s.val < q := ZMod.val_lt s
    have hlt : r₀ + p * s.val < p ^ (n - 2) := by
      rw [hN]
      have hle : p * s.val + p ≤ p * q := by
        have h1 : s.val + 1 ≤ q := hs_lt
        calc
          p * s.val + p = p * (s.val + 1) := by ring
          _ ≤ p * q := Nat.mul_le_mul_left p h1
      omega
    exact ZMod.val_natCast_of_lt hlt
  have hmk_sol : ∀ s : ZMod q,
      (relExpMatrix (schulteRels p n a aInv j k)).map Int.cast *ᵥ mkVec s =
        fun r ↦ (w r : ZMod (p ^ (n - 2))) := by
    intro s
    rw [schulteMatrixSolution_iff p n hp hp_odd hn a aInv j k ha haInv w hw0 hw1 hw2
      u₃ u₄ u₅ hu3 hu4 hu5]
    have hv0 : (mkVec s 0).val = q * t₀.val := ZMod.val_natCast_of_lt ht0_lt
    have hv1 : (mkVec s 1).val = q * t₁.val := ZMod.val_natCast_of_lt ht1_lt
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hv0]; exact dvd_mul_right q t₀.val
    · rw [hv1]; exact dvd_mul_right q t₁.val
    · rw [hmk_val2 s, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      exact ZMod.natCast_zmod_val (u₅ : ZMod p)
    · rw [hv0, Nat.mul_div_cancel_left _ hq_pos, ZMod.natCast_zmod_val]
    · rw [hv1, Nat.mul_div_cancel_left _ hq_pos, ZMod.natCast_zmod_val]
  refine
    { toFun := fun v ↦ (((v.1 2).val / p : ℕ) : ZMod q)
      invFun := fun s ↦ ⟨mkVec s, hmk_sol s⟩
      left_inv := fun v ↦ by
        obtain ⟨hd0, hd1, hv2, hv0_div, hv1_div⟩ :=
          (schulteMatrixSolution_iff p n hp hp_odd hn a aInv j k ha haInv w hw0 hw1 hw2
            u₃ u₄ u₅ hu3 hu4 hu5 v.1).mp v.2
        ext i
        have hdiv0_lt : (v.1 0).val / q < p :=
          Nat.div_lt_of_lt_mul ((ZMod.val_lt (v.1 0)).trans_eq (hN.trans (mul_comm p q)))
        have hdiv1_lt : (v.1 1).val / q < p :=
          Nat.div_lt_of_lt_mul ((ZMod.val_lt (v.1 1)).trans_eq (hN.trans (mul_comm p q)))
        have hdiv2_lt : (v.1 2).val / p < q :=
          Nat.div_lt_of_lt_mul ((ZMod.val_lt (v.1 2)).trans_eq hN)
        fin_cases i
        · dsimp [mkVec]
          have ht0_val : (v.1 0).val / q = t₀.val := by
            have h1 := congrArg ZMod.val hv0_div
            rwa [ZMod.val_natCast_of_lt hdiv0_lt] at h1
          rw [← ht0_val, Nat.mul_div_cancel' hd0, ZMod.natCast_zmod_val]
        · dsimp [mkVec]
          have ht1_val : (v.1 1).val / q = t₁.val := by
            have h1 := congrArg ZMod.val hv1_div
            rwa [ZMod.val_natCast_of_lt hdiv1_lt] at h1
          rw [← ht1_val, Nat.mul_div_cancel' hd1, ZMod.natCast_zmod_val]
        · dsimp [mkVec]
          have hmod2 : (v.1 2).val % p = r₀ := by
            have h1 := congrArg ZMod.val hv2
            rwa [ZMod.val_natCast] at h1
          have hs_val : ((((v.1 2).val / p : ℕ) : ZMod q)).val = (v.1 2).val / p :=
            ZMod.val_natCast_of_lt hdiv2_lt
          rw [hs_val, ← hmod2, add_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
      right_inv := fun s ↦ by
        dsimp only
        rw [hmk_val2 s, add_comm r₀, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr0_lt, add_zero,
          ZMod.natCast_zmod_val] }

/-- For any right-hand side $w : \mathrm{Fin}\,6 \to \mathbb{Z}$ with $w_0 = w_1 = w_2 = 0$ and
$p^{n-3} \mid w_3, w_4, w_5$, every solution
$v : \mathrm{Fin}\,3 \to \mathbb{Z}/p^{n-2}\mathbb{Z}$ of $M v \equiv w \pmod{p^{n-2}}$ satisfies
$p^{n-3} \mid v_0, v_1$, and the solution set has exact cardinality $p^{n-3}$. -/
theorem card_schulteMatrixSolutions (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (w : Fin 6 → ℤ) (hw0 : w 0 = 0) (hw1 : w 1 = 0) (hw2 : w 2 = 0)
    (hw3 : ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 3)
    (hw4 : ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 4)
    (hw5 : ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 5) :
    (∀ v : Fin 3 → ZMod (p ^ (n - 2)),
      (relExpMatrix (schulteRels p n a aInv j k)).map Int.cast *ᵥ v =
        (fun r ↦ (w r : ZMod (p ^ (n - 2)))) →
        p ^ (n - 3) ∣ (v 0).val ∧ p ^ (n - 3) ∣ (v 1).val) ∧
      Nat.card
        {v : Fin 3 → ZMod (p ^ (n - 2)) //
          (relExpMatrix (schulteRels p n a aInv j k)).map Int.cast *ᵥ v =
            fun r ↦ (w r : ZMod (p ^ (n - 2)))} =
        p ^ (n - 3) := by
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · obtain ⟨u₃, hu3⟩ := hw3
    obtain ⟨u₄, hu4⟩ := hw4
    obtain ⟨u₅, hu5⟩ := hw5
    have h := (schulteMatrixSolution_iff p n hp hp_odd hn a aInv j k ha haInv w hw0 hw1 hw2
      u₃ u₄ u₅ hu3 hu4 hu5 v).mp hv
    exact ⟨h.1, h.2.1⟩
  · have : NeZero (p ^ (n - 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [Nat.card_congr
      (schulteMatrixSolutionsEquivZMod p n hp hp_odd hn a aInv j k ha haInv w
        hw0 hw1 hw2 hw3 hw4 hw5),
      Nat.card_zmod]

end ExponentMatrixAndSolutionCount

section HeisenbergUniquenessAndCentralizers

/-- When `orderOf (schulteZ p n a aInv j k) = p ^ (n - 2)` and $n \ge 3$, the central commutator
$z^{p^{n-3}}$ has exact order $p$. -/
theorem orderOf_schulteZ_pow (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) (a aInv j k : ℤ)
    (hordZ : orderOf (schulteZ p n a aInv j k) = p ^ (n - 2)) :
    orderOf (schulteZ p n a aInv j k ^ (p ^ (n - 3))) = p := by
  have hq_ne : p ^ (n - 3) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hN : p ^ (n - 2) = p ^ (n - 3) * p := by
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    rw [hn2, pow_succ]
  rw [orderOf_pow' _ hq_ne, hordZ, hN, Nat.gcd_mul_right_left,
    Nat.mul_div_right _ (pow_pos hp.pos _)]

private lemma heisenberg_comm_nat (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    (schulteX1 p n a aInv j k ^ a₁ * schulteX2 p n a aInv j k ^ b₁ *
        (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ c₁)⁻¹ *
      (schulteX1 p n a aInv j k ^ a₂ * schulteX2 p n a aInv j k ^ b₂ *
        (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ c₂)⁻¹ *
      (schulteX1 p n a aInv j k ^ a₁ * schulteX2 p n a aInv j k ^ b₁ *
        (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ c₁) *
      (schulteX1 p n a aInv j k ^ a₂ * schulteX2 p n a aInv j k ^ b₂ *
        (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ c₂) =
      (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ ((a₁ : ℤ) * (b₂ : ℤ) - (a₂ : ℤ) * (b₁ : ℤ)) := by
  have hc := heisenberg_comm_eq p n hp hp_odd hn a aInv j k ha haInv hjk
    (a₁ : ℤ) (b₁ : ℤ) (c₁ : ℤ) (a₂ : ℤ) (b₂ : ℤ) (c₂ : ℤ)
  dsimp only at hc
  simpa only [zpow_natCast] using hc

/-- Uniqueness of Heisenberg coordinates $(\alpha, \beta, \gamma) \in (\mathbb{Z}/p\mathbb{Z})^3$
in `schulteK` when `orderOf (schulteZ p n a aInv j k) = p ^ (n - 2)`. -/
theorem heisenberg_coords_unique (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (hordZ : orderOf (schulteZ p n a aInv j k) = p ^ (n - 2))
    {α₁ β₁ γ₁ α₂ β₂ γ₂ : ZMod p}
    (heq :
      schulteX1 p n a aInv j k ^ α₁.val *
          schulteX2 p n a aInv j k ^ β₁.val *
          (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ γ₁.val =
        schulteX1 p n a aInv j k ^ α₂.val *
          schulteX2 p n a aInv j k ^ β₂.val *
          (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ γ₂.val) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let x₁ := schulteX1 p n a aInv j k
  let x₂ := schulteX2 p n a aInv j k
  let z₀ := schulteZ p n a aInv j k ^ (p ^ (n - 3))
  have hord0 : orderOf z₀ = p := orderOf_schulteZ_pow p n hp hn a aInv j k hordZ
  have hcomm_x2 : ∀ α β γ : ZMod p,
      (x₁ ^ α.val * x₂ ^ β.val * z₀ ^ γ.val)⁻¹ * x₂⁻¹ *
        (x₁ ^ α.val * x₂ ^ β.val * z₀ ^ γ.val) * x₂ = z₀ ^ (α.val : ℤ) := fun α β γ ↦ by
    simpa only [pow_zero, pow_one, mul_one, one_mul, Nat.cast_zero, Nat.cast_one, zero_mul,
      sub_zero] using
      heisenberg_comm_nat p n hp hp_odd hn a aInv j k ha haInv hjk α.val β.val γ.val 0 1 0
  have hcomm_x1 : ∀ α β γ : ZMod p,
      (x₁ ^ α.val * x₂ ^ β.val * z₀ ^ γ.val)⁻¹ * x₁⁻¹ *
        (x₁ ^ α.val * x₂ ^ β.val * z₀ ^ γ.val) * x₁ = z₀ ^ (-(β.val : ℤ)) := fun α β γ ↦ by
    simpa only [pow_zero, pow_one, mul_one, one_mul, Nat.cast_zero, Nat.cast_one, mul_zero,
      zero_sub] using
      heisenberg_comm_nat p n hp hp_odd hn a aInv j k ha haInv hjk α.val β.val γ.val 1 0 0
  have hα_pow : z₀ ^ (α₁.val : ℤ) = z₀ ^ (α₂.val : ℤ) := by
    rw [← hcomm_x2 α₁ β₁ γ₁, ← hcomm_x2 α₂ β₂ γ₂, heq]
  have hα : α₁ = α₂ := by
    have hz := (zpow_eq_zpow_iff_zmod z₀ hord0 (α₁.val : ℤ) (α₂.val : ℤ)).mp hα_pow
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hz
  have hβ_pow : z₀ ^ (-(β₁.val : ℤ)) = z₀ ^ (-(β₂.val : ℤ)) := by
    rw [← hcomm_x1 α₁ β₁ γ₁, ← hcomm_x1 α₂ β₂ γ₂, heq]
  have hβ : β₁ = β₂ := by
    have hz := (zpow_eq_zpow_iff_zmod z₀ hord0 (-(β₁.val : ℤ)) (-(β₂.val : ℤ))).mp hβ_pow
    have hz' : -β₁ = -β₂ := by
      simpa only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] using hz
    exact neg_inj.mp hz'
  subst hα hβ
  have hγ_pow : z₀ ^ (γ₁.val : ℤ) = z₀ ^ (γ₂.val : ℤ) := by
    rw [zpow_natCast, zpow_natCast]
    exact mul_left_cancel heq
  have hγ : γ₁ = γ₂ := by
    have hz := (zpow_eq_zpow_iff_zmod z₀ hord0 (γ₁.val : ℤ) (γ₂.val : ℤ)).mp hγ_pow
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hz
  exact ⟨rfl, rfl, hγ⟩

/-- Bijection between `schulteK p n a aInv j k` and `ZMod p × ZMod p × ZMod p` via Heisenberg
coordinates. -/
noncomputable def schulteKEquivZModProd (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (hordZ : orderOf (schulteZ p n a aInv j k) = p ^ (n - 2)) :
    schulteK p n a aInv j k ≃ ZMod p × ZMod p × ZMod p := by
  let K := schulteK p n a aInv j k
  let mkElem : ZMod p × ZMod p × ZMod p → K := fun ⟨α, β, γ⟩ ↦
    ⟨schulteX1 p n a aInv j k ^ α.val *
        schulteX2 p n a aInv j k ^ β.val *
        (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ^ γ.val,
      Subgroup.mul_mem K
        (Subgroup.mul_mem K
          (Subgroup.pow_mem K (schulteX1_mem_schulteK p n a aInv j k) α.val)
          (Subgroup.pow_mem K (schulteX2_mem_schulteK p n a aInv j k) β.val))
        (Subgroup.pow_mem K (schulteZ_pow_mem_schulteK p n hp.one_le a aInv j k) γ.val)⟩
  have hsurj : Function.Surjective mkElem := by
    rintro ⟨h, hh⟩
    obtain ⟨α, β, γ, rfl⟩ :=
      exists_heisenberg_coords_of_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk hh
    exact ⟨⟨α, β, γ⟩, rfl⟩
  have hinj : Function.Injective mkElem := by
    rintro ⟨α₁, β₁, γ₁⟩ ⟨α₂, β₂, γ₂⟩ heq
    obtain ⟨rfl, rfl, rfl⟩ :=
      heisenberg_coords_unique p n hp hp_odd hn a aInv j k ha haInv hjk hordZ
        (congrArg Subtype.val heq)
    rfl
  exact (Equiv.ofBijective mkElem ⟨hinj, hsurj⟩).symm

/-- Exact cardinality $|K| = p^3$ of `schulteK p n a aInv j k`. -/
theorem card_schulteK (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (hordZ : orderOf (schulteZ p n a aInv j k) = p ^ (n - 2)) :
    Nat.card (schulteK p n a aInv j k) = p ^ 3 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [Nat.card_congr
      (schulteKEquivZModProd p n hp hp_odd hn a aInv j k ha haInv hjk hordZ),
    Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

/-- Intersection identity $K \cap \langle z \rangle = \langle z^{p^{n-3}} \rangle$. -/
theorem schulteK_inf_zpowers_schulteZ (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (hordZ : orderOf (schulteZ p n a aInv j k) = p ^ (n - 2)) :
    schulteK p n a aInv j k ⊓ Subgroup.zpowers (schulteZ p n a aInv j k) =
      Subgroup.zpowers (schulteZ p n a aInv j k ^ (p ^ (n - 3))) := by
  let K := schulteK p n a aInv j k
  let z := schulteZ p n a aInv j k
  refine le_antisymm ?_ ?_
  · rintro g ⟨hgK, hgz⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgz
    have hgp : (z ^ m) ^ p = 1 :=
      pow_prime_eq_one_of_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk hgK
    rw [← zpow_natCast, ← zpow_mul] at hgp
    have hdvd_ord : ((orderOf z : ℕ) : ℤ) ∣ m * (p : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hgp
    have hN : ((orderOf z : ℕ) : ℤ) = ((p ^ (n - 3) : ℕ) : ℤ) * (p : ℤ) := by
      rw [hordZ]
      have hn2 : n - 2 = (n - 3) + 1 := by omega
      rw [hn2, pow_succ]
      push_cast
      rfl
    rw [hN] at hdvd_ord
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    obtain ⟨t, ht⟩ := (mul_dvd_mul_iff_right hp0).mp hdvd_ord
    rw [Subgroup.mem_zpowers_iff]
    exact ⟨t, by rw [ht, ← zpow_natCast z, ← zpow_mul]⟩
  · rw [le_inf_iff, Subgroup.zpowers_le, Subgroup.zpowers_le]
    exact ⟨schulteZ_pow_mem_schulteK p n hp.one_le a aInv j k,
      Subgroup.pow_mem _ (Subgroup.mem_zpowers z) (p ^ (n - 3))⟩

/-- The center of $K = \langle x_1, x_2 \rangle$ equals $\langle z^{p^{n-3}} \rangle =
K \cap \langle z \rangle$. -/
theorem center_schulteK_map_subtype (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (hordZ : orderOf (schulteZ p n a aInv j k) = p ^ (n - 2)) :
    (Subgroup.center (schulteK p n a aInv j k)).map (schulteK p n a aInv j k).subtype =
      Subgroup.zpowers (schulteZ p n a aInv j k ^ (p ^ (n - 3))) ∧
    (Subgroup.center (schulteK p n a aInv j k)).map (schulteK p n a aInv j k).subtype =
      schulteK p n a aInv j k ⊓ Subgroup.zpowers (schulteZ p n a aInv j k) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let K := schulteK p n a aInv j k
  let x₁ := schulteX1 p n a aInv j k
  let x₂ := schulteX2 p n a aInv j k
  let z₀ := schulteZ p n a aInv j k ^ (p ^ (n - 3))
  have hord0 : orderOf z₀ = p := orderOf_schulteZ_pow p n hp hn a aInv j k hordZ
  have hz : schulteZ p n a aInv j k ∈ Subgroup.center (SchulteAutGroup p n a aInv j k) :=
    schulteZ_mem_center p n hp hp_odd hn a aInv j k ha haInv hjk
  have hz₀ : z₀ ∈ Subgroup.center (SchulteAutGroup p n a aInv j k) :=
    Subgroup.pow_mem _ hz (p ^ (n - 3))
  have heq : (Subgroup.center K).map K.subtype = Subgroup.zpowers z₀ := by
    refine le_antisymm ?_ ?_
    · rintro g ⟨⟨h, hh⟩, hcent, rfl⟩
      change h ∈ Subgroup.zpowers z₀
      obtain ⟨α, β, γ, hcoords⟩ :=
        exists_heisenberg_coords_of_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk hh
      have hcm1 : x₁ * h = h * x₁ :=
        congrArg Subtype.val
          (Subgroup.mem_center_iff.mp hcent ⟨x₁, schulteX1_mem_schulteK p n a aInv j k⟩)
      have hcm2 : x₂ * h = h * x₂ :=
        congrArg Subtype.val
          (Subgroup.mem_center_iff.mp hcent ⟨x₂, schulteX2_mem_schulteK p n a aInv j k⟩)
      have hc1 : h⁻¹ * x₁⁻¹ * h * x₁ = 1 := by
        calc
          h⁻¹ * x₁⁻¹ * h * x₁ = h⁻¹ * x₁⁻¹ * (h * x₁) := by group
          _ = h⁻¹ * x₁⁻¹ * (x₁ * h) := by rw [← hcm1]
          _ = 1 := by group
      have hc2 : h⁻¹ * x₂⁻¹ * h * x₂ = 1 := by
        calc
          h⁻¹ * x₂⁻¹ * h * x₂ = h⁻¹ * x₂⁻¹ * (h * x₂) := by group
          _ = h⁻¹ * x₂⁻¹ * (x₂ * h) := by rw [← hcm2]
          _ = 1 := by group
      have hz_β : z₀ ^ (-(β.val : ℤ)) = z₀ ^ (0 : ℤ) := by
        rw [zpow_zero, ← hc1, hcoords]
        simpa only [pow_zero, pow_one, mul_one, one_mul, Nat.cast_zero, Nat.cast_one, mul_zero,
          zero_sub] using
          (heisenberg_comm_nat p n hp hp_odd hn a aInv j k ha haInv hjk α.val β.val γ.val
            1 0 0).symm
      have hz_α : z₀ ^ (α.val : ℤ) = z₀ ^ (0 : ℤ) := by
        rw [zpow_zero, ← hc2, hcoords]
        simpa only [pow_zero, pow_one, mul_one, one_mul, Nat.cast_zero, Nat.cast_one, zero_mul,
          sub_zero] using
          (heisenberg_comm_nat p n hp hp_odd hn a aInv j k ha haInv hjk α.val β.val γ.val
            0 1 0).symm
      have hα0 : α = 0 := by
        have hm := (zpow_eq_zpow_iff_zmod z₀ hord0 (α.val : ℤ) 0).mp hz_α
        simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero] using hm
      have hβ0 : β = 0 := by
        have hm := (zpow_eq_zpow_iff_zmod z₀ hord0 (-(β.val : ℤ)) 0).mp hz_β
        have hm' : -β = 0 := by
          simpa only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero]
            using hm
        exact neg_eq_zero.mp hm'
      rw [hcoords, hα0, hβ0]
      simp only [ZMod.val_zero, pow_zero, mul_one, one_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers z₀) γ.val
    · rw [Subgroup.zpowers_le]
      refine ⟨⟨z₀, schulteZ_pow_mem_schulteK p n hp.one_le a aInv j k⟩, ?_, rfl⟩
      exact Subgroup.mem_center_iff.mpr fun ⟨u, _⟩ ↦
        Subtype.ext (Subgroup.mem_center_iff.mp hz₀ u)
  exact ⟨heq, heq.trans
    (schulteK_inf_zpowers_schulteZ p n hp hp_odd hn a aInv j k ha haInv hjk hordZ).symm⟩

/-- Centralizer characterization in $K$: for $h \in K \setminus Z(K)$ and $g \in K$, $g$ commutes
with $h$ if and only if $g \in \langle h \rangle \sqcup \langle z^{p^{n-3}} \rangle$. -/
theorem commute_iff_mem_zpowers_sup_center_of_mem_schulteK (p n : ℕ) (hp : Nat.Prime p)
    (hp_odd : p ≠ 2) (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (hordZ : orderOf (schulteZ p n a aInv j k) = p ^ (n - 2))
    {h g : SchulteAutGroup p n a aInv j k}
    (hh : h ∈ schulteK p n a aInv j k)
    (hh_not_z : h ∉ Subgroup.zpowers (schulteZ p n a aInv j k ^ (p ^ (n - 3))))
    (hg : g ∈ schulteK p n a aInv j k) :
    Commute g h ↔
      g ∈ Subgroup.zpowers h ⊔ Subgroup.zpowers (schulteZ p n a aInv j k ^ (p ^ (n - 3))) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let x₁ := schulteX1 p n a aInv j k
  let x₂ := schulteX2 p n a aInv j k
  let z₀ := schulteZ p n a aInv j k ^ (p ^ (n - 3))
  have hord0 : orderOf z₀ = p := orderOf_schulteZ_pow p n hp hn a aInv j k hordZ
  have hz : schulteZ p n a aInv j k ∈ Subgroup.center (SchulteAutGroup p n a aInv j k) :=
    schulteZ_mem_center p n hp hp_odd hn a aInv j k ha haInv hjk
  have hz₀ : z₀ ∈ Subgroup.center (SchulteAutGroup p n a aInv j k) :=
    Subgroup.pow_mem _ hz (p ^ (n - 3))
  constructor
  · intro hcm
    obtain ⟨α, β, γ, hh_eq⟩ :=
      exists_heisenberg_coords_of_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk hh
    obtain ⟨α', β', γ', hg_eq⟩ :=
      exists_heisenberg_coords_of_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk hg
    have hab_ne : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hh_not_z
      rw [hh_eq, h0.1, h0.2]
      simp only [ZMod.val_zero, pow_zero, mul_one, one_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers z₀) γ.val
    have hcomm_one : g⁻¹ * h⁻¹ * g * h = 1 := by
      calc
        g⁻¹ * h⁻¹ * g * h = g⁻¹ * h⁻¹ * (g * h) := by group
        _ = g⁻¹ * h⁻¹ * (h * g) := by rw [hcm.eq]
        _ = 1 := by group
    have hdet_pow : z₀ ^ ((α'.val : ℤ) * (β.val : ℤ) - (α.val : ℤ) * (β'.val : ℤ)) =
        z₀ ^ (0 : ℤ) := by
      rw [zpow_zero, ← hcomm_one, hg_eq, hh_eq]
      exact (heisenberg_comm_nat p n hp hp_odd hn a aInv j k ha haInv hjk
        α'.val β'.val γ'.val α.val β.val γ.val).symm
    have hdet : α' * β - α * β' = 0 := by
      have hm := (zpow_eq_zpow_iff_zmod z₀ hord0 _ 0).mp hdet_pow
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        Int.cast_zero] using hm
    have hex_t : ∃ t : ZMod p, α' = t * α ∧ β' = t * β := by
      rcases hab_ne with hα | hβ
      · refine ⟨α' * α⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hα, mul_one], ?_⟩
        have h1 : α * (β' - α' * α⁻¹ * β) = 0 := by
          calc
            α * (β' - α' * α⁻¹ * β) = α * β' - α' * (α * α⁻¹) * β := by ring
            _ = α * β' - α' * β := by rw [mul_inv_cancel₀ hα, mul_one]
            _ = -(α' * β - α * β') := by ring
            _ = 0 := by rw [hdet, neg_zero]
        exact eq_of_sub_eq_zero ((mul_eq_zero.mp h1).resolve_left hα)
      · refine ⟨β' * β⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ hβ, mul_one]⟩
        have h1 : β * (α' - β' * β⁻¹ * α) = 0 := by
          calc
            β * (α' - β' * β⁻¹ * α) = α' * β - α * β' * (β * β⁻¹) := by ring
            _ = α' * β - α * β' := by rw [mul_inv_cancel₀ hβ, mul_one]
            _ = 0 := hdet
        exact eq_of_sub_eq_zero ((mul_eq_zero.mp h1).resolve_left hβ)
    obtain ⟨t, hα', hβ'⟩ := hex_t
    have hx1p : x₁ ^ p = 1 := schulteX1_pow p n a aInv j k
    have hx2p : x₂ ^ p = 1 := schulteX2_pow p n a aInv j k
    have hht : ∃ c : ℤ, h ^ t.val = x₁ ^ α'.val * x₂ ^ β'.val * z₀ ^ c := by
      refine ⟨(t.val : ℤ) * (γ.val : ℤ) -
        ((t.val * (t.val - 1) / 2 : ℕ) : ℤ) * ((α.val : ℤ) * (β.val : ℤ)), ?_⟩
      rw [hh_eq, ← zpow_natCast x₁ α.val, ← zpow_natCast x₂ β.val, ← zpow_natCast z₀ γ.val,
        heisenberg_pow_eq p n hp hp_odd hn a aInv j k ha haInv hjk]
      have hx1_eq : x₁ ^ ((t.val : ℤ) * (α.val : ℤ)) = x₁ ^ α'.val := by
        rw [zpow_mod_prime_eq hx1p]
        congr 1
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hα']
      have hx2_eq : x₂ ^ ((t.val : ℤ) * (β.val : ℤ)) = x₂ ^ β'.val := by
        rw [zpow_mod_prime_eq hx2p]
        congr 1
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hβ']
      change x₁ ^ ((t.val : ℤ) * (α.val : ℤ)) * x₂ ^ ((t.val : ℤ) * (β.val : ℤ)) * _ = _
      rw [hx1_eq, hx2_eq]
    obtain ⟨c, hht_eq⟩ := hht
    have hg_decomp : g = h ^ t.val * z₀ ^ ((γ'.val : ℤ) - c) := by
      rw [hht_eq, hg_eq, mul_assoc (x₁ ^ α'.val * x₂ ^ β'.val), ← zpow_add, add_sub_cancel,
        zpow_natCast]
    rw [hg_decomp]
    exact Subgroup.mul_mem_sup
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers h) t.val)
      (Subgroup.zpow_mem _ (Subgroup.mem_zpowers z₀) _)
  · intro hg_mem
    have hle : Subgroup.zpowers h ⊔ Subgroup.zpowers z₀ ≤ Subgroup.centralizer {h} := by
      rw [sup_le_iff, Subgroup.zpowers_le, Subgroup.zpowers_le]
      refine ⟨?_, ?_⟩
      · rw [Subgroup.mem_centralizer_iff]
        intro u hu
        rw [Set.mem_singleton_iff.mp hu]
      · rw [Subgroup.mem_centralizer_iff]
        intro u hu
        rw [Set.mem_singleton_iff.mp hu]
        exact Subgroup.mem_center_iff.mp hz₀ h
    exact (Subgroup.mem_centralizer_iff.mp (hle hg_mem) h rfl).symm

end HeisenbergUniquenessAndCentralizers

end

end Papers.arxiv_1304_4632
