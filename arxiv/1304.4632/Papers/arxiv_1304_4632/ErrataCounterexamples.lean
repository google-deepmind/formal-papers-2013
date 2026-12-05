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
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.PresentedGroup

/-!
# Errata Counterexamples for "Lifting Automorphisms of Quotients by Central Subgroups"

Formal counterexamples under standard Lean axioms on canonical `PresentedGroup`, `ZMod`, and
`Matrix` carriers for four mathematical discrepancies in Ben Kane and Andrew Shallue,
*Lifting Automorphisms of Quotients by Central Subgroups* (`arXiv:1304.4632v1`):

1. **Corollary 1 (finite non-cyclic central subgroup)**: For $G_1 = C_4 \times C_2$ and
   $N_1 = \langle x_1^2, x_2 \rangle \cong C_2 \times C_2$ ($\#N_1 = 4$), the identity
   automorphism of $G_1 / N_1$ has $16$ homomorphic lifts to $G_1$, whereas Corollary 1's
   $\pmod{4}$ block-diagonal matrix equation has $64$ solutions (`cor1_finite_counterexample`).
2. **Corollary 1 (infinite non-cyclic central subgroup with torsion)**: For
   $G_2 = \mathbb{Z} \times C_2$ and $N_2 = G_2$, the identity lift $\mathrm{id}_{G_2}$ is not
   in the image of Corollary 1's integer-solution map because $2 v_{1,1} = 0$ over $\mathbb{Z}$
   forces $v_{1,1} = 0$ (`cor1_infinite_counterexample`).
3. **Theorem 4 (composite finite cyclic central subgroup)**: For $G_3 = C_6$ and $N_3 = G_3$
   ($\#N_3 = 6$, smallest prime $p = 2$), the identity automorphism of $G_3 / N_3$ has $2$
   automorphic lifts, whereas Theorem 4's $\pmod{6}$ matrix equation has $3$ solutions
   (`thm4_composite_counterexample`).
4. **Corollary 2 (automorphic lifts for finite non-cyclic central subgroup)**: On $(G_1, N_1)$,
   the identity automorphism of $G_1 / N_1$ has $8$ automorphic lifts, whereas the disjoint
   union of solution sets of Corollary 2's $\pmod{4}$ matrix system over all $6$ ordered
   generating pairs of $N_1$ is empty (`cor2_finite_counterexample`).
5. **Generator condition on $a$**: For $p = 11$ and $n = 3$, $a = 118$ generates
   $(\mathbb{Z}/11\mathbb{Z})^\times$ (order $10$), yet $118^{10} \equiv 1 \pmod{121}$, so $a$
   does not generate $(\mathbb{Z}/11^2\mathbb{Z})^\times$ (`line584_generator_counterexample`).

## Main declarations

- `Papers.arxiv_1304_4632.cor1_finite_counterexample`
- `Papers.arxiv_1304_4632.cor1_infinite_counterexample`
- `Papers.arxiv_1304_4632.thm4_composite_counterexample`
- `Papers.arxiv_1304_4632.cor2_finite_counterexample`
- `Papers.arxiv_1304_4632.line584_generator_counterexample`

## Source correspondence

- `main.tex`: Corollary 1 (lines 346–369), Theorem 4
  (`\label{autmatrix}`, lines 467–495), Corollary 2 (lines 530–550), and the generator condition
  on $a$ (line 584 vs. line 716).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical analysis.
-/

public section

namespace Papers.arxiv_1304_4632

/-- Two-by-two block-diagonal matrix $\mathrm{diag}(A, A)$ indexed by `Fin 2 × Fin m` and
`Fin 2 × Fin n`. -/
def blockDiag2 {m n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin n) R :=
  Matrix.of fun (i, r) (j, c) => if i = j then A r c else 0

private lemma blockDiag2_mulVec {m n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (v : Fin 2 × Fin n → R) (i : Fin 2) (r : Fin m) :
    (blockDiag2 A).mulVec v (i, r) = ∑ c : Fin n, A r c * v (i, c) := by
  simp only [Matrix.mulVec, dotProduct, blockDiag2, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-! ### Counterexample 1: Finite non-cyclic central subgroup ($C_4 \times C_2$) -/

/-- Relators for $C_4 \times C_2 = \langle x_1, x_2 \mid x_1^4, x_2^2, [x_1, x_2] \rangle$. -/
def rel₁ : Fin 3 → FreeGroup (Fin 2)
  | 0 => FreeGroup.of (0 : Fin 2) ^ 4
  | 1 => FreeGroup.of (1 : Fin 2) ^ 2
  | 2 => (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2))⁻¹ *
      FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)

/-- Presented group $G_1 \cong C_4 \times C_2$. -/
abbrev G₁ : Type := PresentedGroup (Set.range rel₁)

/-- First generator $z_{1,1} = x_1^2$ of $N_1$. -/
noncomputable def z₁_1 : G₁ := PresentedGroup.of (0 : Fin 2) ^ 2

/-- Second generator $z_{1,2} = x_2$ of $N_1$. -/
noncomputable def z₁_2 : G₁ := PresentedGroup.of (1 : Fin 2)

/-- Non-cyclic central subgroup $N_1 = \langle x_1^2, x_2 \rangle \cong C_2 \times C_2$. -/
noncomputable def N₁ : Subgroup G₁ := Subgroup.closure {z₁_1, z₁_2}

/-- Coset representatives $\overline{\x} = (x_1, 1)$ for $\mathrm{id}_{G_1 / N_1}$. -/
noncomputable def xbar₁ : Fin 2 → G₁ := ![PresentedGroup.of (0 : Fin 2), 1]

/-- Exponent-sum matrix $M_1$ of the presentation `rel₁`. -/
def M₁ : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![4, 0], ![0, 2], ![0, 0]]

/-- Block-diagonal matrix $\mathrm{diag}(M_1, M_1) \pmod{4}$ over $\mathbb{Z}/4\mathbb{Z}$. -/
def M₁Block : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 2) (ZMod 4) :=
  blockDiag2 (M₁.map (Int.cast : ℤ → ZMod 4))

private lemma g₁_x0_pow4 : (PresentedGroup.of (0 : Fin 2) : G₁) ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := Set.range rel₁) ⟨0, rfl⟩
  simpa [rel₁, PresentedGroup.of] using h

private lemma g₁_x1_pow2 : (PresentedGroup.of (1 : Fin 2) : G₁) ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := Set.range rel₁) ⟨1, rfl⟩
  simpa [rel₁, PresentedGroup.of] using h

private lemma g₁_comm :
    Commute (PresentedGroup.of (0 : Fin 2) : G₁) (PresentedGroup.of (1 : Fin 2) : G₁) := by
  have h := PresentedGroup.one_of_mem (rels := Set.range rel₁) ⟨2, rfl⟩
  simp only [rel₁, map_mul, map_inv] at h
  change (PresentedGroup.of (0 : Fin 2) : G₁) * PresentedGroup.of (1 : Fin 2) =
    PresentedGroup.of (1 : Fin 2) * PresentedGroup.of (0 : Fin 2)
  have h' : (PresentedGroup.of (0 : Fin 2) : G₁)⁻¹ *
      (PresentedGroup.of (1 : Fin 2) : G₁)⁻¹ *
      PresentedGroup.of (0 : Fin 2) * PresentedGroup.of (1 : Fin 2) = 1 := h
  rw [← mul_one ((PresentedGroup.of (1 : Fin 2) : G₁) * PresentedGroup.of (0 : Fin 2)), ← h']
  group

private lemma g₁_pow_mod4 (k : ℕ) :
    (PresentedGroup.of (0 : Fin 2) : G₁) ^ k = (PresentedGroup.of (0 : Fin 2) : G₁) ^ (k % 4) := by
  have hdiv : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
  conv_lhs => rw [← hdiv, pow_add, pow_mul, g₁_x0_pow4, one_pow, one_mul]

private lemma g₁_pow_mod2 (k : ℕ) :
    (PresentedGroup.of (1 : Fin 2) : G₁) ^ k = (PresentedGroup.of (1 : Fin 2) : G₁) ^ (k % 2) := by
  have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  conv_lhs => rw [← hdiv, pow_add, pow_mul, g₁_x1_pow2, one_pow, one_mul]

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def toAdd₁ : G₁ →* Multiplicative (ZMod 4 × ZMod 2) :=
  PresentedGroup.toGroup (rels := Set.range rel₁)
    (f := fun i => match i with
      | 0 => Multiplicative.ofAdd (1, 0)
      | 1 => Multiplicative.ofAdd (0, 1))
    (by
      rintro r ⟨k, rfl⟩
      fin_cases k <;> decide)

private noncomputable def ofAdd₁ : Multiplicative (ZMod 4 × ZMod 2) →* G₁ where
  toFun x :=
    (PresentedGroup.of (0 : Fin 2) : G₁) ^ (Multiplicative.toAdd x).1.val *
      (PresentedGroup.of (1 : Fin 2) : G₁) ^ (Multiplicative.toAdd x).2.val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add,
      ← g₁_pow_mod4, ← g₁_pow_mod2, pow_add]
    have hc : Commute ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (Multiplicative.toAdd y).1.val)
        ((PresentedGroup.of (1 : Fin 2) : G₁) ^ (Multiplicative.toAdd x).2.val) :=
      (g₁_comm.pow_left _).pow_right _
    rw [mul_assoc ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (Multiplicative.toAdd x).1.val),
      ← mul_assoc ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (Multiplicative.toAdd y).1.val),
      hc.eq, mul_assoc, ← mul_assoc]

private noncomputable def equiv₁ : G₁ ≃* Multiplicative (ZMod 4 × ZMod 2) where
  toFun := toAdd₁
  invFun := ofAdd₁
  left_inv x := by
    change ofAdd₁.comp toAdd₁ x = MonoidHom.id G₁ x
    congr 1
    ext i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · change (PresentedGroup.of (0 : Fin 2) : G₁) ^ (1 : ZMod 4).val *
        (PresentedGroup.of (1 : Fin 2) : G₁) ^ (0 : ZMod 2).val = PresentedGroup.of (0 : Fin 2)
      have h1 : (1 : ZMod 4).val = 1 := rfl
      have h0 : (0 : ZMod 2).val = 0 := rfl
      rw [h1, h0, pow_one, pow_zero, mul_one]
    · change (PresentedGroup.of (0 : Fin 2) : G₁) ^ (0 : ZMod 4).val *
        (PresentedGroup.of (1 : Fin 2) : G₁) ^ (1 : ZMod 2).val = PresentedGroup.of (1 : Fin 2)
      have h0 : (0 : ZMod 4).val = 0 := rfl
      have h1 : (1 : ZMod 2).val = 1 := rfl
      rw [h0, h1, pow_zero, pow_one, one_mul]
  right_inv x := by
    obtain ⟨⟨a, b⟩, ha⟩ : ∃ ab : ZMod 4 × ZMod 2, x = Multiplicative.ofAdd ab :=
      ⟨Multiplicative.toAdd x, rfl⟩
    subst ha
    change toAdd₁ ((PresentedGroup.of (0 : Fin 2) : G₁) ^ a.val *
        (PresentedGroup.of (1 : Fin 2) : G₁) ^ b.val) =
      Multiplicative.ofAdd (a, b)
    rw [map_mul, map_pow, map_pow]
    have h0 : toAdd₁ (PresentedGroup.of (0 : Fin 2)) =
        Multiplicative.ofAdd (1, (0 : ZMod 2)) := by
      simp [toAdd₁]
    have h1 : toAdd₁ (PresentedGroup.of (1 : Fin 2)) =
        Multiplicative.ofAdd (0, (1 : ZMod 2)) := by
      simp [toAdd₁]
    rw [h0, h1, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
    simp
  map_mul' := toAdd₁.map_mul

private lemma equiv₁_of0 :
    equiv₁ (PresentedGroup.of (0 : Fin 2) : G₁) = Multiplicative.ofAdd (1, 0) := by
  simp [equiv₁, toAdd₁]

private lemma equiv₁_of1 :
    equiv₁ (PresentedGroup.of (1 : Fin 2) : G₁) = Multiplicative.ofAdd (0, 1) := by
  simp [equiv₁, toAdd₁]

private lemma g₁_mul_comm (a b : G₁) : a * b = b * a := by
  apply equiv₁.injective
  simp only [map_mul]
  exact mul_comm _ _

private lemma g₁_commute (a b : G₁) : Commute a b :=
  g₁_mul_comm a b

private lemma g₁_comm_rel (a b : G₁) : a⁻¹ * b⁻¹ * a * b = 1 := by
  rw [mul_assoc a⁻¹ b⁻¹ a, g₁_mul_comm b⁻¹ a]
  group

/-- Normality of `N₁` in the abelian presented group `G₁`. -/
noncomputable instance instNormalN₁ : N₁.Normal where
  conj_mem n hn g := by
    rw [g₁_mul_comm g n, mul_inv_cancel_right]
    exact hn

private lemma n₁_le_center : N₁ ≤ Subgroup.center G₁ := by
  intro x _
  rw [Subgroup.mem_center_iff]
  intro y
  exact g₁_mul_comm y x

private lemma mem_n₁_sq_eq_one {z : G₁} (hz : z ∈ N₁) : z ^ 2 = 1 := by
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · simp [z₁_1, ← pow_mul, g₁_x0_pow4]
    · simp [z₁_2, g₁_x1_pow2]
  | one => simp
  | mul x y _ _ ihx ihy =>
    calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := (g₁_commute x y).mul_pow 2
      _ = 1 := by rw [ihx, ihy, mul_one]
  | inv x _ ih => simp [inv_pow, ih]

private lemma zmod4_val_half_lt {x : ZMod 4} : x.val / 2 < 2 := by
  have h : x.val < 4 := ZMod.val_lt x
  omega

/-- Coordinate map from `N₁` to `Fin 2 × Fin 2`. -/
noncomputable def n₁ToPair (x : N₁) : Fin 2 × Fin 2 :=
  let p := Multiplicative.toAdd (equiv₁ x.1)
  (⟨p.1.val / 2, zmod4_val_half_lt⟩, ⟨p.2.val, p.2.val_lt⟩)

/-- Inverse coordinate map from `Fin 2 × Fin 2` to `N₁`. -/
noncomputable def pairToN₁ (ab : Fin 2 × Fin 2) : N₁ :=
  ⟨z₁_1 ^ ab.1.val * z₁_2 ^ ab.2.val,
    Subgroup.mul_mem N₁
      (Subgroup.pow_mem N₁ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem N₁ (Subgroup.subset_closure (by simp)) _)⟩

private lemma pairToN₁_coe (ab : Fin 2 × Fin 2) :
    (pairToN₁ ab : G₁) = z₁_1 ^ ab.1.val * z₁_2 ^ ab.2.val := rfl

private lemma mem_n₁_iff_even (g : G₁) :
    g ∈ N₁ ↔ (Multiplicative.toAdd (equiv₁ g)).1.val % 2 = 0 := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · decide
      · decide
    | one => decide
    | mul x y _ _ ihx ihy =>
      rw [map_mul, toAdd_mul]
      change ((Multiplicative.toAdd (equiv₁ x)).1 +
        (Multiplicative.toAdd (equiv₁ y)).1).val % 2 = 0
      rw [ZMod.val_add]
      omega
    | inv x _ ih =>
      rw [map_inv, toAdd_inv]
      change (-(Multiplicative.toAdd (equiv₁ x)).1).val % 2 = 0
      obtain ⟨a, ha⟩ : ∃ a : ZMod 4, (Multiplicative.toAdd (equiv₁ x)).1 = a := ⟨_, rfl⟩
      rw [ha] at ih ⊢
      fin_cases a <;> revert ih <;> decide
  · intro heven
    obtain ⟨⟨p1, p2⟩, hp⟩ : ∃ ab : ZMod 4 × ZMod 2, equiv₁ g = Multiplicative.ofAdd ab :=
      ⟨Multiplicative.toAdd (equiv₁ g), rfl⟩
    rw [hp, toAdd_ofAdd] at heven
    have hg_eq : g = z₁_1 ^ (p1.val / 2) * z₁_2 ^ p2.val := by
      apply equiv₁.injective
      simp only [hp, z₁_1, z₁_2, map_mul, map_pow, equiv₁_of0, equiv₁_of1,
        ← ofAdd_nsmul, ← ofAdd_add]
      fin_cases p1 <;> fin_cases p2 <;> revert heven <;> decide
    rw [hg_eq]
    exact Subgroup.mul_mem N₁
      (Subgroup.pow_mem N₁ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem N₁ (Subgroup.subset_closure (by simp)) _)

private lemma equivN₁_left_inv (x : N₁) : pairToN₁ (n₁ToPair x) = x := by
  ext1
  obtain ⟨g, hg⟩ := x
  have hev := (mem_n₁_iff_even g).mp hg
  apply equiv₁.injective
  obtain ⟨⟨p1, p2⟩, hp⟩ : ∃ ab : ZMod 4 × ZMod 2, equiv₁ g = Multiplicative.ofAdd ab :=
    ⟨Multiplicative.toAdd (equiv₁ g), rfl⟩
  simp only [pairToN₁, n₁ToPair, hp, toAdd_ofAdd, z₁_1, z₁_2, map_mul, map_pow,
    equiv₁_of0, equiv₁_of1, ← ofAdd_nsmul, ← ofAdd_add] at hev ⊢
  fin_cases p1 <;> fin_cases p2 <;> revert hev <;> decide

/-- Equivalence `N₁ ≃ Fin 2 × Fin 2`. -/
noncomputable def equivN₁ : N₁ ≃ Fin 2 × Fin 2 where
  toFun := n₁ToPair
  invFun := pairToN₁
  left_inv := equivN₁_left_inv
  right_inv ab := by
    obtain ⟨a, b⟩ := ab
    ext
    · simp only [n₁ToPair, pairToN₁, z₁_1, z₁_2, map_mul, map_pow, equiv₁_of0, equiv₁_of1,
        ← ofAdd_nsmul, ← ofAdd_add, toAdd_ofAdd]
      fin_cases a <;> fin_cases b <;> decide
    · simp only [n₁ToPair, pairToN₁, z₁_1, z₁_2, map_mul, map_pow, equiv₁_of0, equiv₁_of1,
        ← ofAdd_nsmul, ← ofAdd_add, toAdd_ofAdd]
      fin_cases a <;> fin_cases b <;> decide

private lemma card_n₁ : Nat.card N₁ = 4 := by
  rw [Nat.card_congr equivN₁]
  simp

private noncomputable def liftHom₁Equiv :
    {ψ : G₁ →* G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} ≃ N₁ × N₁ where
  toFun ψ :=
    (⟨(PresentedGroup.of (0 : Fin 2) : G₁)⁻¹ * ψ.1 (PresentedGroup.of (0 : Fin 2)),
        QuotientGroup.eq.mp (ψ.2 (PresentedGroup.of (0 : Fin 2))).symm⟩,
      ⟨ψ.1 (PresentedGroup.of (1 : Fin 2)), by
        have h := ψ.2 (PresentedGroup.of (1 : Fin 2))
        have h1 : ((PresentedGroup.of (1 : Fin 2) : G₁) : G₁ ⧸ N₁) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (by simp [z₁_2]))
        change (ψ.1 (PresentedGroup.of (1 : Fin 2)) : G₁ ⧸ N₁) =
          (PresentedGroup.of (1 : Fin 2) : G₁) at h
        rw [h1] at h
        exact (QuotientGroup.eq_one_iff _).mp h⟩)
  invFun p :=
    ⟨PresentedGroup.toGroup (rels := Set.range rel₁) (G := G₁)
      (f := fun i => match i with
        | 0 => PresentedGroup.of (0 : Fin 2) * p.1.1
        | 1 => p.2.1)
      (by
        rintro r ⟨k, rfl⟩
        fin_cases k
        · simp only [rel₁, map_pow, FreeGroup.lift_apply_of]
          calc ((PresentedGroup.of (0 : Fin 2) : G₁) * p.1.1) ^ 4
              = (PresentedGroup.of (0 : Fin 2) : G₁) ^ 4 * p.1.1 ^ 4 :=
                  (g₁_commute _ _).mul_pow 4
            _ = 1 * (p.1.1 ^ 2) ^ 2 := by rw [g₁_x0_pow4, ← pow_mul]
            _ = 1 := by rw [mem_n₁_sq_eq_one p.1.2, one_pow, mul_one]
        · simp only [rel₁, map_pow, FreeGroup.lift_apply_of]
          exact mem_n₁_sq_eq_one p.2.2
        · simp only [rel₁, map_mul, map_inv, FreeGroup.lift_apply_of]
          exact g₁_comm_rel _ _),
      by
        intro g
        change (QuotientGroup.mk' N₁).comp _ g = QuotientGroup.mk' N₁ g
        congr 1
        ext i
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, PresentedGroup.toGroup.of]
          symm
          exact QuotientGroup.eq.mpr (by simp [p.1.2])
        · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, PresentedGroup.toGroup.of]
          have h1 : ((PresentedGroup.of (1 : Fin 2) : G₁) : G₁ ⧸ N₁) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr
              (Subgroup.subset_closure (Set.mem_insert_of_mem z₁_1 (Set.mem_singleton z₁_2)))
          have h2 : ((p.2.1 : G₁) : G₁ ⧸ N₁) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr p.2.2
          rw [h1, h2]⟩
  left_inv ψ := by
    ext1
    ext i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · dsimp only
      simp only [PresentedGroup.toGroup.of]
      group
    · dsimp only
      simp only [PresentedGroup.toGroup.of]
  right_inv p := by
    ext1
    · ext1
      dsimp only
      simp only [PresentedGroup.toGroup.of]
      group
    · ext1
      dsimp only
      simp only [PresentedGroup.toGroup.of]

private lemma liftHom₁Equiv_apply_fst
    (ψ : {ψ : G₁ →* G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g}) :
    ((liftHom₁Equiv ψ).1 : G₁) =
      (PresentedGroup.of (0 : Fin 2) : G₁)⁻¹ * ψ.1 (PresentedGroup.of (0 : Fin 2)) := rfl

private lemma liftHom₁Equiv_apply_snd
    (ψ : {ψ : G₁ →* G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g}) :
    ((liftHom₁Equiv ψ).2 : G₁) = ψ.1 (PresentedGroup.of (1 : Fin 2)) := rfl

private lemma m₁Block_mulVec_iff (v : Fin 2 × Fin 2 → ZMod 4) :
    M₁Block.mulVec v = 0 ↔ ∀ i : Fin 2, (2 : ZMod 4) * v (i, 1) = 0 := by
  rw [funext_iff, Prod.forall]
  simp only [M₁Block, blockDiag2_mulVec, Pi.zero_apply]
  constructor
  · intro h i
    have hi := h i 1
    rw [Fin.sum_univ_two] at hi
    simpa [M₁] using hi
  · intro h i k
    rw [Fin.sum_univ_two]
    fin_cases k
    · have h4 : (4 : ZMod 4) = 0 := by decide
      simp [M₁, h4]
    · simpa [M₁] using h i
    · simp [M₁]

private noncomputable def sol₁Equiv :
    {v : Fin 2 × Fin 2 → ZMod 4 // M₁Block.mulVec v = 0} ≃
      (Fin 2 → ZMod 4 × {y : ZMod 4 // (2 : ZMod 4) * y = 0}) where
  toFun v i := (v.1 (i, 0), ⟨v.1 (i, 1), (m₁Block_mulVec_iff v.1).mp v.2 i⟩)
  invFun f :=
    ⟨fun p => if p.2 = 0 then (f p.1).1 else (f p.1).2.1,
      (m₁Block_mulVec_iff _).mpr fun i => (f i).2.2⟩
  left_inv v := by
    ext ⟨i, j⟩
    fin_cases j <;> rfl
  right_inv f := by
    ext i <;> rfl

/-- Counterexample for a finite non-cyclic central subgroup: on `G₁ ≅ C_4 × C_2` with
`N₁ = ⟨x₁^2, x₂⟩ ≅ C_2 × C_2`, the identity automorphism of `G₁ ⧸ N₁` has `16` homomorphic lifts,
whereas the uniform `mod 4` block-diagonal system has `64` solutions. -/
theorem cor1_finite_counterexample :
    N₁ ≤ Subgroup.center G₁ ∧
    Nat.card N₁ = 4 ∧
    Nat.card
      {ψ : G₁ →* G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} = 16 ∧
    Nat.card {v : Fin 2 × Fin 2 → ZMod 4 // M₁Block.mulVec v = 0} = 64 ∧
    IsEmpty
      ({ψ : G₁ →* G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} ≃
        {v : Fin 2 × Fin 2 → ZMod 4 // M₁Block.mulVec v = 0}) := by
  have h16 : Nat.card
      {ψ : G₁ →* G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} = 16 := by
    rw [Nat.card_congr liftHom₁Equiv, Nat.card_prod, card_n₁]
  have h64 : Nat.card {v : Fin 2 × Fin 2 → ZMod 4 // M₁Block.mulVec v = 0} = 64 := by
    rw [Nat.card_congr sol₁Equiv, Nat.card_fun, Nat.card_prod, Nat.card_zmod]
    have h2 : Nat.card {y : ZMod 4 // (2 : ZMod 4) * y = 0} = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [h2]
    norm_num
  refine ⟨n₁_le_center, card_n₁, h16, h64, ⟨fun e => ?_⟩⟩
  have hcard := Nat.card_congr e
  omega

/-! ### Counterexample 2: Infinite non-cyclic central subgroup with torsion (`ℤ × C_2`) -/

/-- Relators for $\mathbb{Z} \times C_2 = \langle x_1, x_2 \mid x_2^2, [x_1, x_2] \rangle$. -/
def rel₂ : Fin 2 → FreeGroup (Fin 2)
  | 0 => FreeGroup.of (1 : Fin 2) ^ 2
  | 1 => (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2))⁻¹ *
      FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)

/-- Presented group $G_2 \cong \mathbb{Z} \times C_2$. -/
abbrev G₂ : Type := PresentedGroup (Set.range rel₂)

/-- First generator $z_{2,1} = x_1$ of $N_2 = G_2$. -/
noncomputable def z₂_1 : G₂ := PresentedGroup.of (0 : Fin 2)

/-- Second generator $z_{2,2} = x_2$ of $N_2 = G_2$. -/
noncomputable def z₂_2 : G₂ := PresentedGroup.of (1 : Fin 2)

/-- Infinite non-cyclic central subgroup $N_2 = \top \le G_2$. -/
noncomputable def N₂ : Subgroup G₂ := ⊤

/-- Coset representatives $\overline{\x} = (1, 1)$ for $\mathrm{id}_{G_2 / N_2}$. -/
noncomputable def xbar₂ : Fin 2 → G₂ := ![1, 1]

/-- Exponent-sum matrix $M_2$ of the presentation `rel₂`. -/
def M₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 2], ![0, 0]]

/-- Block-diagonal integer matrix $\mathrm{diag}(M_2, M_2)$ over $\mathbb{Z}$. -/
def M₂Block : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  blockDiag2 M₂

private lemma g₂_x1_pow2 : (PresentedGroup.of (1 : Fin 2) : G₂) ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := Set.range rel₂) ⟨0, rfl⟩
  simpa [rel₂, PresentedGroup.of] using h

private lemma g₂_comm :
    Commute (PresentedGroup.of (0 : Fin 2) : G₂) (PresentedGroup.of (1 : Fin 2) : G₂) := by
  have h := PresentedGroup.one_of_mem (rels := Set.range rel₂) ⟨1, rfl⟩
  simp only [rel₂, map_mul, map_inv] at h
  change (PresentedGroup.of (0 : Fin 2) : G₂) * PresentedGroup.of (1 : Fin 2) =
    PresentedGroup.of (1 : Fin 2) * PresentedGroup.of (0 : Fin 2)
  have h' : (PresentedGroup.of (0 : Fin 2) : G₂)⁻¹ *
      (PresentedGroup.of (1 : Fin 2) : G₂)⁻¹ *
      PresentedGroup.of (0 : Fin 2) * PresentedGroup.of (1 : Fin 2) = 1 := h
  rw [← mul_one ((PresentedGroup.of (1 : Fin 2) : G₂) * PresentedGroup.of (0 : Fin 2)), ← h']
  group

private lemma g₂_pow_mod2 (k : ℕ) :
    (PresentedGroup.of (1 : Fin 2) : G₂) ^ k = (PresentedGroup.of (1 : Fin 2) : G₂) ^ (k % 2) := by
  have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  conv_lhs => rw [← hdiv, pow_add, pow_mul, g₂_x1_pow2, one_pow, one_mul]

private noncomputable def toAdd₂ : G₂ →* Multiplicative (ℤ × ZMod 2) :=
  PresentedGroup.toGroup (rels := Set.range rel₂)
    (f := fun i => match i with
      | 0 => Multiplicative.ofAdd (1, 0)
      | 1 => Multiplicative.ofAdd (0, 1))
    (by
      rintro r ⟨k, rfl⟩
      fin_cases k <;> decide)

private noncomputable def ofAdd₂ : Multiplicative (ℤ × ZMod 2) →* G₂ where
  toFun x :=
    (PresentedGroup.of (0 : Fin 2) : G₂) ^ (Multiplicative.toAdd x).1 *
      (PresentedGroup.of (1 : Fin 2) : G₂) ^ (Multiplicative.toAdd x).2.val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, ZMod.val_add,
      ← g₂_pow_mod2, pow_add]
    have hc : Commute ((PresentedGroup.of (0 : Fin 2) : G₂) ^ (Multiplicative.toAdd y).1)
        ((PresentedGroup.of (1 : Fin 2) : G₂) ^ (Multiplicative.toAdd x).2.val) :=
      (g₂_comm.zpow_left _).pow_right _
    rw [mul_assoc ((PresentedGroup.of (0 : Fin 2) : G₂) ^ (Multiplicative.toAdd x).1),
      ← mul_assoc ((PresentedGroup.of (0 : Fin 2) : G₂) ^ (Multiplicative.toAdd y).1),
      hc.eq, mul_assoc, ← mul_assoc]

private noncomputable def equiv₂ : G₂ ≃* Multiplicative (ℤ × ZMod 2) where
  toFun := toAdd₂
  invFun := ofAdd₂
  left_inv x := by
    change ofAdd₂.comp toAdd₂ x = MonoidHom.id G₂ x
    congr 1
    ext i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · change (PresentedGroup.of (0 : Fin 2) : G₂) ^ (1 : ℤ) *
        (PresentedGroup.of (1 : Fin 2) : G₂) ^ (0 : ZMod 2).val = PresentedGroup.of (0 : Fin 2)
      have h0 : (0 : ZMod 2).val = 0 := rfl
      rw [h0, zpow_one, pow_zero, mul_one]
    · change (PresentedGroup.of (0 : Fin 2) : G₂) ^ (0 : ℤ) *
        (PresentedGroup.of (1 : Fin 2) : G₂) ^ (1 : ZMod 2).val = PresentedGroup.of (1 : Fin 2)
      have h1 : (1 : ZMod 2).val = 1 := rfl
      rw [h1, zpow_zero, pow_one, one_mul]
  right_inv x := by
    obtain ⟨⟨a, b⟩, ha⟩ : ∃ ab : ℤ × ZMod 2, x = Multiplicative.ofAdd ab :=
      ⟨Multiplicative.toAdd x, rfl⟩
    subst ha
    change toAdd₂ ((PresentedGroup.of (0 : Fin 2) : G₂) ^ a *
        (PresentedGroup.of (1 : Fin 2) : G₂) ^ b.val) =
      Multiplicative.ofAdd (a, b)
    rw [map_mul, map_zpow, map_pow]
    have h0 : toAdd₂ (PresentedGroup.of (0 : Fin 2)) =
        Multiplicative.ofAdd (1, (0 : ZMod 2)) := by
      simp [toAdd₂]
    have h1 : toAdd₂ (PresentedGroup.of (1 : Fin 2)) =
        Multiplicative.ofAdd (0, (1 : ZMod 2)) := by
      simp [toAdd₂]
    rw [h0, h1, ← ofAdd_zsmul, ← ofAdd_nsmul, ← ofAdd_add]
    simp
  map_mul' := toAdd₂.map_mul

private lemma g₂_mul_comm (a b : G₂) : a * b = b * a := by
  apply equiv₂.injective
  simp only [map_mul]
  exact mul_comm _ _

/-- Normality of `N₂` in `G₂`. -/
noncomputable instance instNormalN₂ : N₂.Normal where
  conj_mem _ _ _ := trivial

private lemma n₂_le_center : N₂ ≤ Subgroup.center G₂ := by
  intro x _
  rw [Subgroup.mem_center_iff]
  intro y
  exact g₂_mul_comm y x

private lemma infinite_n₂ : Infinite N₂ := by
  refine Infinite.of_injective (fun k : ℤ => ⟨z₂_1 ^ k, trivial⟩) ?_
  intro k₁ k₂ h
  have h' : (equiv₂ (z₂_1 ^ k₁) : Multiplicative (ℤ × ZMod 2)) = equiv₂ (z₂_1 ^ k₂) :=
    congrArg equiv₂ (congrArg Subtype.val h)
  simp only [z₂_1, map_zpow] at h'
  have h1 : (equiv₂ (PresentedGroup.of (0 : Fin 2) : G₂) : Multiplicative (ℤ × ZMod 2)) =
      Multiplicative.ofAdd (1, 0) := by
    simp [equiv₂, toAdd₂]
  rw [h1, ← ofAdd_zsmul, ← ofAdd_zsmul] at h'
  have hpair := Prod.mk.inj (Multiplicative.ofAdd.injective h')
  simpa using hpair.1

private lemma z₂_1_zpow_ne_z₂_2 (k : ℤ) : z₂_1 ^ k ≠ z₂_2 := by
  intro h
  have h' := congrArg equiv₂ h
  simp only [z₂_1, z₂_2, map_zpow] at h'
  have h0 : (equiv₂ (PresentedGroup.of (0 : Fin 2) : G₂) : Multiplicative (ℤ × ZMod 2)) =
      Multiplicative.ofAdd (1, 0) := by
    simp [equiv₂, toAdd₂]
  have h1 : (equiv₂ (PresentedGroup.of (1 : Fin 2) : G₂) : Multiplicative (ℤ × ZMod 2)) =
      Multiplicative.ofAdd (0, 1) := by
    simp [equiv₂, toAdd₂]
  rw [h0, h1, ← ofAdd_zsmul] at h'
  have hpair := Prod.mk.inj (Multiplicative.ofAdd.injective h')
  simp at hpair

/-- Counterexample for an infinite non-cyclic central subgroup with torsion: on
`G₂ ≅ ℤ × C_2` with `N₂ = ⊤`, the identity lift `MonoidHom.id G₂` is not in the image of the
integer-solution map because `2 * v (1, 1) = 0` over `ℤ` forces `v (1, 1) = 0`, whereas
`xbar₂ 1 * z₂_1 ^ v (0, 1) * z₂_2 ^ 0 = z₂_1 ^ v (0, 1) ≠ z₂_2`. -/
theorem cor1_infinite_counterexample :
    N₂ ≤ Subgroup.center G₂ ∧
    Infinite N₂ ∧
    (∀ g : G₂, ((MonoidHom.id G₂) g : G₂ ⧸ N₂) = MulEquiv.refl (G₂ ⧸ N₂) g) ∧
    ¬ ∃ v : Fin 2 × Fin 2 → ℤ, M₂Block.mulVec v = 0 ∧
      ∀ j : Fin 2, (MonoidHom.id G₂) (PresentedGroup.of j) =
        xbar₂ j * z₂_1 ^ v (0, j) * z₂_2 ^ v (1, j) := by
  refine ⟨n₂_le_center, infinite_n₂, ?_, ?_⟩
  · intro g
    rfl
  · rintro ⟨v, hv_mat, hv_lift⟩
    have hrow : (M₂Block.mulVec v) (1, 0) = 0 := congrFun hv_mat (1, 0)
    rw [M₂Block, blockDiag2_mulVec, Fin.sum_univ_two] at hrow
    simp [M₂] at hrow
    have hv11 : v (1, 1) = 0 := by omega
    have hj1 := hv_lift 1
    simp [xbar₂, hv11] at hj1
    exact z₂_1_zpow_ne_z₂_2 (v (0, 1)) hj1.symm

/-! ### Counterexample 3: Composite finite cyclic central subgroup (`C_6`) -/

/-- Relator for $C_6 = \langle x_1 \mid x_1^6 \rangle$. -/
def rel₃ : Fin 1 → FreeGroup (Fin 1)
  | 0 => FreeGroup.of (0 : Fin 1) ^ 6

/-- Presented group $G_3 \cong C_6$. -/
abbrev G₃ : Type := PresentedGroup (Set.range rel₃)

/-- Generator $z_3 = x_1$ of $N_3 = G_3$. -/
noncomputable def z₃ : G₃ := PresentedGroup.of (0 : Fin 1)

/-- Composite cyclic central subgroup $N_3 = \top \le G_3$ of order $6$. -/
noncomputable def N₃ : Subgroup G₃ := ⊤

/-- Augmented matrix $M_3' = \begin{pmatrix} 6 \\ 3 \end{pmatrix} \pmod{6}$ for $p = 2$. -/
def M₃' : Matrix (Fin 2) (Fin 1) (ZMod 6) := Matrix.of ![![6], ![3]]

private lemma g₃_x0_pow6 : (PresentedGroup.of (0 : Fin 1) : G₃) ^ 6 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := Set.range rel₃) ⟨0, rfl⟩
  simpa [rel₃, PresentedGroup.of] using h

private lemma g₃_pow_mod6 (k : ℕ) :
    (PresentedGroup.of (0 : Fin 1) : G₃) ^ k = (PresentedGroup.of (0 : Fin 1) : G₃) ^ (k % 6) := by
  have hdiv : 6 * (k / 6) + k % 6 = k := Nat.div_add_mod k 6
  conv_lhs => rw [← hdiv, pow_add, pow_mul, g₃_x0_pow6, one_pow, one_mul]

private noncomputable def toAdd₃ : G₃ →* Multiplicative (ZMod 6) :=
  PresentedGroup.toGroup (rels := Set.range rel₃)
    (f := fun _ => Multiplicative.ofAdd (1 : ZMod 6))
    (by
      rintro r ⟨k, rfl⟩
      fin_cases k
      decide)

private noncomputable def ofAdd₃ : Multiplicative (ZMod 6) →* G₃ where
  toFun x := (PresentedGroup.of (0 : Fin 1) : G₃) ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, ZMod.val_add, ← g₃_pow_mod6, pow_add]

private noncomputable def equiv₃ : G₃ ≃* Multiplicative (ZMod 6) where
  toFun := toAdd₃
  invFun := ofAdd₃
  left_inv x := by
    change ofAdd₃.comp toAdd₃ x = MonoidHom.id G₃ x
    congr 1
    ext i
    fin_cases i
    change (PresentedGroup.of (0 : Fin 1) : G₃) ^ (1 : ZMod 6).val = PresentedGroup.of (0 : Fin 1)
    have h1 : (1 : ZMod 6).val = 1 := rfl
    rw [h1, pow_one]
  right_inv x := by
    obtain ⟨a, ha⟩ : ∃ a : ZMod 6, x = Multiplicative.ofAdd a := ⟨Multiplicative.toAdd x, rfl⟩
    rw [ha]
    change toAdd₃ ((PresentedGroup.of (0 : Fin 1) : G₃) ^ a.val) = Multiplicative.ofAdd a
    rw [map_pow]
    have h0 : toAdd₃ (PresentedGroup.of (0 : Fin 1)) = Multiplicative.ofAdd (1 : ZMod 6) := by
      simp [toAdd₃]
    rw [h0, ← ofAdd_nsmul]
    simp
  map_mul' := toAdd₃.map_mul

private lemma equiv₃_of0 :
    equiv₃ (PresentedGroup.of (0 : Fin 1) : G₃) = Multiplicative.ofAdd 1 := by
  simp [equiv₃, toAdd₃]

private lemma equiv₃_symm_eq (x : G₃) :
    (PresentedGroup.of (0 : Fin 1) : G₃) ^ (Multiplicative.toAdd (equiv₃ x)).val = x :=
  equiv₃.left_inv x

/-- Normality of `N₃` in `G₃`. -/
noncomputable instance instNormalN₃ : N₃.Normal where
  conj_mem _ _ _ := trivial

private lemma n₃_le_center : N₃ ≤ Subgroup.center G₃ := by
  intro x _
  rw [Subgroup.mem_center_iff]
  intro y
  apply equiv₃.injective
  simp only [map_mul]
  exact mul_comm _ _

private lemma card_n₃ : Nat.card N₃ = 6 := by
  have e : N₃ ≃ ZMod 6 :=
    ((Subgroup.topEquiv.toEquiv).trans equiv₃.toEquiv).trans Multiplicative.toAdd
  rw [Nat.card_congr e, Nat.card_zmod]

private noncomputable def aut₃Hom (u : ZMod 6) : G₃ →* G₃ :=
  PresentedGroup.toGroup (rels := Set.range rel₃) (G := G₃)
    (f := fun _ => (PresentedGroup.of (0 : Fin 1) : G₃) ^ u.val)
    (by
      rintro r ⟨k, rfl⟩
      fin_cases k
      simp only [rel₃, map_pow, FreeGroup.lift_apply_of]
      rw [← pow_mul, mul_comm u.val 6, pow_mul, g₃_x0_pow6, one_pow])

private lemma aut₃Hom_comp (u v : ZMod 6) :
    (aut₃Hom u).comp (aut₃Hom v) = aut₃Hom (u * v) := by
  ext i
  fin_cases i
  simp only [MonoidHom.comp_apply, aut₃Hom, PresentedGroup.toGroup.of, map_pow]
  rw [← pow_mul, g₃_pow_mod6 (u.val * v.val), ← ZMod.val_mul]

private lemma aut₃Hom_one : aut₃Hom 1 = MonoidHom.id G₃ := by
  ext i
  fin_cases i
  change (PresentedGroup.of (0 : Fin 1) : G₃) ^ (1 : ZMod 6).val = PresentedGroup.of (0 : Fin 1)
  have h1 : (1 : ZMod 6).val = 1 := rfl
  rw [h1, pow_one]

private noncomputable def liftAut₃Equiv :
    {ψ : MulAut G₃ // ∀ g : G₃, (ψ g : G₃ ⧸ N₃) = MulEquiv.refl (G₃ ⧸ N₃) g} ≃ (ZMod 6)ˣ where
  toFun ψ :=
    { val := Multiplicative.toAdd (equiv₃ (ψ.1 (PresentedGroup.of (0 : Fin 1))))
      inv := Multiplicative.toAdd (equiv₃ (ψ.1.symm (PresentedGroup.of (0 : Fin 1))))
      val_inv := by
        set u : ZMod 6 := Multiplicative.toAdd (equiv₃ (ψ.1 (PresentedGroup.of (0 : Fin 1))))
        set v : ZMod 6 :=
          Multiplicative.toAdd (equiv₃ (ψ.1.symm (PresentedGroup.of (0 : Fin 1))))
        have hu : ψ.1 (PresentedGroup.of (0 : Fin 1)) =
            (PresentedGroup.of (0 : Fin 1) : G₃) ^ u.val :=
          (equiv₃_symm_eq (ψ.1 (PresentedGroup.of (0 : Fin 1)))).symm
        have hv : ψ.1.symm (PresentedGroup.of (0 : Fin 1)) =
            (PresentedGroup.of (0 : Fin 1) : G₃) ^ v.val :=
          (equiv₃_symm_eq (ψ.1.symm (PresentedGroup.of (0 : Fin 1)))).symm
        have hcomp : (PresentedGroup.of (0 : Fin 1) : G₃) =
            (PresentedGroup.of (0 : Fin 1) : G₃) ^ (u.val * v.val) := by
          calc (PresentedGroup.of (0 : Fin 1) : G₃)
              = ψ.1 (ψ.1.symm (PresentedGroup.of (0 : Fin 1))) := by simp
            _ = ψ.1 ((PresentedGroup.of (0 : Fin 1) : G₃) ^ v.val) := by rw [hv]
            _ = (ψ.1 (PresentedGroup.of (0 : Fin 1))) ^ v.val := map_pow _ _ _
            _ = ((PresentedGroup.of (0 : Fin 1) : G₃) ^ u.val) ^ v.val := by rw [hu]
            _ = (PresentedGroup.of (0 : Fin 1) : G₃) ^ (u.val * v.val) := by rw [← pow_mul]
        have h' := congrArg equiv₃ hcomp
        simp only [map_pow, equiv₃_of0, ← ofAdd_nsmul] at h'
        simpa [nsmul_eq_mul] using (Multiplicative.ofAdd.injective h').symm
      inv_val := by
        set u : ZMod 6 := Multiplicative.toAdd (equiv₃ (ψ.1 (PresentedGroup.of (0 : Fin 1))))
        set v : ZMod 6 :=
          Multiplicative.toAdd (equiv₃ (ψ.1.symm (PresentedGroup.of (0 : Fin 1))))
        have hu : ψ.1 (PresentedGroup.of (0 : Fin 1)) =
            (PresentedGroup.of (0 : Fin 1) : G₃) ^ u.val :=
          (equiv₃_symm_eq (ψ.1 (PresentedGroup.of (0 : Fin 1)))).symm
        have hv : ψ.1.symm (PresentedGroup.of (0 : Fin 1)) =
            (PresentedGroup.of (0 : Fin 1) : G₃) ^ v.val :=
          (equiv₃_symm_eq (ψ.1.symm (PresentedGroup.of (0 : Fin 1)))).symm
        have hcomp : (PresentedGroup.of (0 : Fin 1) : G₃) =
            (PresentedGroup.of (0 : Fin 1) : G₃) ^ (v.val * u.val) := by
          calc (PresentedGroup.of (0 : Fin 1) : G₃)
              = ψ.1.symm (ψ.1 (PresentedGroup.of (0 : Fin 1))) := by simp
            _ = ψ.1.symm ((PresentedGroup.of (0 : Fin 1) : G₃) ^ u.val) := by rw [hu]
            _ = (ψ.1.symm (PresentedGroup.of (0 : Fin 1))) ^ u.val := map_pow _ _ _
            _ = ((PresentedGroup.of (0 : Fin 1) : G₃) ^ v.val) ^ u.val := by rw [hv]
            _ = (PresentedGroup.of (0 : Fin 1) : G₃) ^ (v.val * u.val) := by rw [← pow_mul]
        have h' := congrArg equiv₃ hcomp
        simp only [map_pow, equiv₃_of0, ← ofAdd_nsmul] at h'
        simpa [nsmul_eq_mul] using (Multiplicative.ofAdd.injective h').symm }
  invFun u :=
    ⟨{ toFun := aut₃Hom u.1
       invFun := aut₃Hom u⁻¹.1
       left_inv x := by
         change (aut₃Hom u⁻¹.1).comp (aut₃Hom u.1) x = x
         rw [aut₃Hom_comp, Units.inv_mul, aut₃Hom_one]
         rfl
       right_inv x := by
         change (aut₃Hom u.1).comp (aut₃Hom u⁻¹.1) x = x
         rw [aut₃Hom_comp, Units.mul_inv, aut₃Hom_one]
         rfl
       map_mul' := (aut₃Hom u.1).map_mul },
     by
       intro g
       have h1 : ((aut₃Hom u.1 g : G₃) : G₃ ⧸ N₃) = 1 :=
         (QuotientGroup.eq_one_iff _).mpr trivial
       have h2 : ((g : G₃) : G₃ ⧸ N₃) = 1 :=
         (QuotientGroup.eq_one_iff _).mpr trivial
       change ((aut₃Hom u.1 g : G₃) : G₃ ⧸ N₃) = (g : G₃ ⧸ N₃)
       rw [h1, h2]⟩
  left_inv ψ := by
    ext1
    apply MulEquiv.ext
    intro x
    have hhom : aut₃Hom (Multiplicative.toAdd (equiv₃ (ψ.1 (PresentedGroup.of (0 : Fin 1))))) =
        ψ.1.toMonoidHom := by
      ext i
      fin_cases i
      simp only [aut₃Hom, PresentedGroup.toGroup.of, MulEquiv.coe_toMonoidHom]
      exact equiv₃_symm_eq (ψ.1 (PresentedGroup.of (0 : Fin 1)))
    exact DFunLike.congr_fun hhom x
  right_inv u := by
    ext1
    simp only [aut₃Hom, PresentedGroup.toGroup.of, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      map_pow, equiv₃_of0, ← ofAdd_nsmul]
    simp

private noncomputable def sol₃Equiv :
    {v : Fin 1 → ZMod 6 // (6 : ZMod 6) * v 0 = 0 ∧ (3 : ZMod 6) * v 0 = 3} ≃
      {x : ZMod 6 // (6 : ZMod 6) * x = 0 ∧ (3 : ZMod 6) * x = 3} where
  toFun v := ⟨v.1 0, v.2⟩
  invFun x := ⟨fun _ => x.1, x.2⟩
  left_inv v := by ext i; fin_cases i; rfl
  right_inv x := by ext; rfl

/-- Counterexample on $G_3 \cong C_6$ with $N_3 = \top$ showing composite-order divergence
between automorphic lifts and the smallest-prime matrix criterion: $\mathrm{id}_{G_3/N_3}$ has
`2` automorphic lifts, whereas the $\pmod{6}$ matrix system (`M₃' = Matrix.of ![![6], ![3]]`,
RHS `![0, 3]`) has `3` solutions (`1, 3, 5`). -/
theorem thm4_composite_counterexample :
    N₃ ≤ Subgroup.center G₃ ∧
    Nat.card N₃ = 6 ∧
    Nat.card
      {ψ : MulAut G₃ // ∀ g : G₃, (ψ g : G₃ ⧸ N₃) = MulEquiv.refl (G₃ ⧸ N₃) g} = 2 ∧
    Nat.card {v : Fin 1 → ZMod 6 // (6 : ZMod 6) * v 0 = 0 ∧ (3 : ZMod 6) * v 0 = 3} = 3 ∧
    IsEmpty
      ({ψ : MulAut G₃ // ∀ g : G₃, (ψ g : G₃ ⧸ N₃) = MulEquiv.refl (G₃ ⧸ N₃) g} ≃
        {v : Fin 1 → ZMod 6 // (6 : ZMod 6) * v 0 = 0 ∧ (3 : ZMod 6) * v 0 = 3}) := by
  have h2 : Nat.card
      {ψ : MulAut G₃ // ∀ g : G₃, (ψ g : G₃ ⧸ N₃) = MulEquiv.refl (G₃ ⧸ N₃) g} = 2 := by
    rw [Nat.card_congr liftAut₃Equiv, Nat.card_eq_fintype_card]
    decide
  have h3 : Nat.card
      {v : Fin 1 → ZMod 6 // (6 : ZMod 6) * v 0 = 0 ∧ (3 : ZMod 6) * v 0 = 3} = 3 := by
    rw [Nat.card_congr sol₃Equiv, Nat.card_eq_fintype_card]
    decide
  refine ⟨n₃_le_center, card_n₃, h2, h3, ⟨fun e => ?_⟩⟩
  have hcard := Nat.card_congr e
  omega

/-! ### Counterexample 4: Automorphic lifts for finite non-cyclic central subgroup (`C_4 × C_2`) -/

/-- Augmented `5 × 2` matrix $M_1''$ adding the presentations of $z_{1,1} = x_1^2$ and
$z_{1,2} = x_2$ to $M_1$. -/
def M₁'' : Matrix (Fin 5) (Fin 2) ℤ := Matrix.of ![![4, 0], ![0, 2], ![0, 0], ![2, 0], ![0, 1]]

/-- Block-diagonal matrix $\mathrm{diag}(M_1'', M_1'') \pmod{4}$ over $\mathbb{Z}/4\mathbb{Z}$. -/
def M₁''Block : Matrix (Fin 2 × Fin 5) (Fin 2 × Fin 2) (ZMod 4) :=
  blockDiag2 (M₁''.map (Int.cast : ℤ → ZMod 4))

/-- Canonical binary exponent matrix in `{0, 1} ⊆ ZMod 4` for an ordered pair in `N₁ × N₁`. -/
noncomputable def genPairExponents (p : N₁ × N₁) : Fin 2 × Fin 2 → ZMod 4
  | (0, 0) => ((equivN₁ p.1).1.val : ZMod 4)
  | (0, 1) => ((equivN₁ p.1).2.val : ZMod 4)
  | (1, 0) => ((equivN₁ p.2).1.val : ZMod 4)
  | (1, 1) => ((equivN₁ p.2).2.val : ZMod 4)

/-- Unrepaired $\pmod{4}$ block-system right-hand side vector on `(G₁, N₁)` at generating pair `p`
under transposed `(i, m+j)` coordinate indexing. -/
noncomputable def cor2Rhs (p : N₁ × N₁) : Fin 2 × Fin 5 → ZMod 4
  | (0, 0) => 0
  | (0, 1) => 0
  | (0, 2) => 0
  | (0, 3) => -1 + genPairExponents p (0, 0)
  | (0, 4) => genPairExponents p (0, 1)
  | (1, 0) => 0
  | (1, 1) => 0
  | (1, 2) => 0
  | (1, 3) => genPairExponents p (1, 0)
  | (1, 4) => genPairExponents p (1, 1)

/-- Unrepaired $\pmod{4}$ block-system right-hand side vector on `(G₁, N₁)` at generating pair `p`
under block-`s`, row-`m+u` coordinate indexing (`z'_u` projected to coordinate `z_s`). -/
noncomputable def cor2RhsBlock (p : N₁ × N₁) : Fin 2 × Fin 5 → ZMod 4
  | (0, 0) => 0
  | (0, 1) => 0
  | (0, 2) => 0
  | (0, 3) => -1 + genPairExponents p (0, 0)
  | (0, 4) => genPairExponents p (1, 0)
  | (1, 0) => 0
  | (1, 1) => 0
  | (1, 2) => 0
  | (1, 3) => genPairExponents p (0, 1)
  | (1, 4) => genPairExponents p (1, 1)

private noncomputable def aut₁Hom (a b c : Fin 2) : G₁ →* G₁ :=
  PresentedGroup.toGroup (rels := Set.range rel₁) (G := G₁)
    (f := fun i => match i with
      | 0 => (PresentedGroup.of (0 : Fin 2) : G₁) ^ (1 + 2 * a.val) *
          (PresentedGroup.of (1 : Fin 2) : G₁) ^ b.val
      | 1 => (PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val) * PresentedGroup.of (1 : Fin 2))
    (by
      rintro r ⟨k, rfl⟩
      fin_cases k
      · simp only [rel₁, map_pow, FreeGroup.lift_apply_of]
        rw [((g₁_comm.pow_right _).pow_left _).mul_pow, ← pow_mul, ← pow_mul,
          g₁_pow_mod4 ((1 + 2 * a.val) * 4), g₁_pow_mod2 (b.val * 4), Nat.mul_mod_left]
        have h4 : b.val * 4 = (b.val * 2) * 2 := by omega
        rw [h4, Nat.mul_mod_left]
        simp
      · simp only [rel₁, map_pow, FreeGroup.lift_apply_of]
        have hc : Commute ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val))
            (PresentedGroup.of (1 : Fin 2) : G₁) :=
          g₁_comm.pow_left (2 * c.val)
        have hc4 : 2 * c.val * 2 = c.val * 4 := by omega
        rw [hc.mul_pow, ← pow_mul, g₁_pow_mod4 (2 * c.val * 2), hc4, Nat.mul_mod_left, g₁_x1_pow2]
        simp
      · simp only [rel₁, map_mul, map_inv, FreeGroup.lift_apply_of]
        exact g₁_comm_rel _ _)

private noncomputable def aut₁MulAut (a b c : Fin 2) : MulAut G₁ where
  toFun := aut₁Hom a b c
  invFun := aut₁Hom ⟨(a.val + c.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩ b c
  left_inv x := by
    change (aut₁Hom ⟨(a.val + c.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩ b c).comp
      (aut₁Hom a b c) x = MonoidHom.id G₁ x
    congr 1
    ext i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [MonoidHom.comp_apply, aut₁Hom, PresentedGroup.toGroup.of, map_mul, map_pow,
        MonoidHom.id_apply]
      have hcomm2 : Commute ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val))
          (PresentedGroup.of (1 : Fin 2) : G₁) :=
        g₁_comm.pow_left (2 * c.val)
      rw [((g₁_comm.pow_right _).pow_left _).mul_pow, hcomm2.mul_pow,
        ← pow_mul, ← pow_mul, ← pow_mul]
      have hc1 : Commute ((PresentedGroup.of (1 : Fin 2) : G₁) ^ (b.val * (1 + 2 * a.val)))
          ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val * b.val)) :=
        (g₁_comm.symm.pow_right _).pow_left _
      rw [mul_assoc, ← mul_assoc ((PresentedGroup.of (1 : Fin 2) : G₁) ^ _), hc1.eq,
        ← mul_assoc, ← mul_assoc, ← pow_add, mul_assoc, ← pow_add, g₁_pow_mod4, g₁_pow_mod2]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
    · simp only [MonoidHom.comp_apply, aut₁Hom, PresentedGroup.toGroup.of, map_mul, map_pow,
        MonoidHom.id_apply]
      have hc1 : Commute ((PresentedGroup.of (1 : Fin 2) : G₁) ^ (b.val * (2 * c.val)))
          ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val)) :=
        (g₁_comm.symm.pow_right _).pow_left _
      rw [((g₁_comm.pow_right _).pow_left _).mul_pow, ← pow_mul, ← pow_mul,
        mul_assoc, ← mul_assoc ((PresentedGroup.of (1 : Fin 2) : G₁) ^ _), hc1.eq,
        ← mul_assoc, ← mul_assoc, ← pow_add, g₁_pow_mod4, g₁_pow_mod2]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  right_inv x := by
    change (aut₁Hom a b c).comp
      (aut₁Hom ⟨(a.val + c.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩ b c) x =
      MonoidHom.id G₁ x
    congr 1
    ext i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [MonoidHom.comp_apply, aut₁Hom, PresentedGroup.toGroup.of, map_mul, map_pow,
        MonoidHom.id_apply]
      have hcomm2 : Commute ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val))
          (PresentedGroup.of (1 : Fin 2) : G₁) :=
        g₁_comm.pow_left (2 * c.val)
      rw [((g₁_comm.pow_right _).pow_left _).mul_pow, hcomm2.mul_pow,
        ← pow_mul, ← pow_mul, ← pow_mul]
      have hc1 : Commute ((PresentedGroup.of (1 : Fin 2) : G₁) ^
          (b.val * (1 + 2 * ((a.val + c.val * b.val) % 2))))
          ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val * b.val)) :=
        (g₁_comm.symm.pow_right _).pow_left _
      rw [mul_assoc, ← mul_assoc ((PresentedGroup.of (1 : Fin 2) : G₁) ^ _), hc1.eq,
        ← mul_assoc, ← mul_assoc, ← pow_add, mul_assoc, ← pow_add, g₁_pow_mod4, g₁_pow_mod2]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
    · simp only [MonoidHom.comp_apply, aut₁Hom, PresentedGroup.toGroup.of, map_mul, map_pow,
        MonoidHom.id_apply]
      have hc1 : Commute ((PresentedGroup.of (1 : Fin 2) : G₁) ^ (b.val * (2 * c.val)))
          ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val)) :=
        (g₁_comm.symm.pow_right _).pow_left _
      rw [((g₁_comm.pow_right _).pow_left _).mul_pow, ← pow_mul, ← pow_mul,
        mul_assoc, ← mul_assoc ((PresentedGroup.of (1 : Fin 2) : G₁) ^ _), hc1.eq,
        ← mul_assoc, ← mul_assoc, ← pow_add, g₁_pow_mod4, g₁_pow_mod2]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  map_mul' := (aut₁Hom a b c).map_mul

private lemma aut₁MulAut_apply (a b c : Fin 2) (g : G₁) :
    aut₁MulAut a b c g = aut₁Hom a b c g := rfl

private noncomputable def liftAut₁Equiv :
    {ψ : MulAut G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} ≃
      Fin 2 × Fin 2 × Fin 2 where
  toFun ψ :=
    let p := liftHom₁Equiv ⟨ψ.1.toMonoidHom, ψ.2⟩
    let ab := equivN₁ p.1
    let cd := equivN₁ p.2
    (ab.1, ab.2, cd.1)
  invFun abc :=
    ⟨aut₁MulAut abc.1 abc.2.1 abc.2.2, by
      intro g
      change (QuotientGroup.mk' N₁).comp (aut₁Hom abc.1 abc.2.1 abc.2.2) g =
        QuotientGroup.mk' N₁ g
      congr 1
      ext i
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, aut₁Hom]
        symm
        apply QuotientGroup.eq.mpr
        have hz1 : (PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * abc.1.val) ∈ N₁ := by
          rw [pow_mul]
          change z₁_1 ^ abc.1.val ∈ N₁
          exact Subgroup.pow_mem N₁ (Subgroup.subset_closure (Set.mem_insert z₁_1 {z₁_2})) _
        have hz2 : (PresentedGroup.of (1 : Fin 2) : G₁) ^ abc.2.1.val ∈ N₁ :=
          Subgroup.pow_mem N₁
            (Subgroup.subset_closure (Set.mem_insert_of_mem z₁_1 (Set.mem_singleton z₁_2))) _
        have hmem : (PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * abc.1.val) *
            (PresentedGroup.of (1 : Fin 2) : G₁) ^ abc.2.1.val ∈ N₁ :=
          Subgroup.mul_mem N₁ hz1 hz2
        have heq : (PresentedGroup.of (0 : Fin 2) : G₁)⁻¹ *
            ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (1 + 2 * abc.1.val) *
              (PresentedGroup.of (1 : Fin 2) : G₁) ^ abc.2.1.val) =
            (PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * abc.1.val) *
              (PresentedGroup.of (1 : Fin 2) : G₁) ^ abc.2.1.val := by
          rw [pow_add, pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
        simpa [PresentedGroup.toGroup.of, heq] using hmem
      · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, aut₁Hom,
          PresentedGroup.toGroup.of]
        have h1 : ((PresentedGroup.of (1 : Fin 2) : G₁) : G₁ ⧸ N₁) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr
            (Subgroup.subset_closure (Set.mem_insert_of_mem z₁_1 (Set.mem_singleton z₁_2)))
        have hz1 : (PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * abc.2.2.val) ∈ N₁ := by
          rw [pow_mul]
          change z₁_1 ^ abc.2.2.val ∈ N₁
          exact Subgroup.pow_mem N₁ (Subgroup.subset_closure (Set.mem_insert z₁_1 {z₁_2})) _
        have hz2 : (PresentedGroup.of (1 : Fin 2) : G₁) ∈ N₁ :=
          Subgroup.subset_closure (Set.mem_insert_of_mem z₁_1 (Set.mem_singleton z₁_2))
        have h2 : (((PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * abc.2.2.val) *
            (PresentedGroup.of (1 : Fin 2) : G₁)) : G₁ ⧸ N₁) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.mul_mem N₁ hz1 hz2)
        rw [h1]
        exact h2⟩
  left_inv ψ := by
    ext1
    apply MulEquiv.ext
    intro x
    set p := liftHom₁Equiv ⟨ψ.1.toMonoidHom, ψ.2⟩
    have hp1 : ψ.1 (PresentedGroup.of (0 : Fin 2)) = PresentedGroup.of (0 : Fin 2) * p.1.1 := by
      change ψ.1 (PresentedGroup.of (0 : Fin 2)) =
        PresentedGroup.of (0 : Fin 2) * ((PresentedGroup.of (0 : Fin 2) : G₁)⁻¹ *
          ψ.1 (PresentedGroup.of (0 : Fin 2)))
      group
    have hp2 : ψ.1 (PresentedGroup.of (1 : Fin 2)) = p.2.1 := rfl
    have hcd2 : (equivN₁ p.2).2 = 1 := by
      by_contra h0
      have h0' : (equivN₁ p.2).2 = 0 := by omega
      have hp2_eq : p.2.1 = z₁_1 ^ (equivN₁ p.2).1.val := by
        have hs := congrArg Subtype.val (equivN₁.left_inv p.2)
        change (pairToN₁ (equivN₁ p.2)).1 = p.2.1 at hs
        rw [pairToN₁_coe, h0', Fin.val_zero, pow_zero, mul_one] at hs
        exact hs.symm
      have hker : ψ.1 (z₁_1 ^ (equivN₁ p.2).1.val * z₁_2) = 1 := by
        have h_of0 : ψ.1 z₁_1 = z₁_1 := by
          rw [z₁_1, map_pow, hp1, (g₁_commute _ _).mul_pow,
            mem_n₁_sq_eq_one p.1.2, mul_one]
        rw [map_mul, map_pow, h_of0, z₁_2, hp2, hp2_eq, ← sq]
        exact mem_n₁_sq_eq_one
          (Subgroup.pow_mem N₁ (Subgroup.subset_closure (Set.mem_insert z₁_1 {z₁_2})) _)
      have hinj := ψ.1.injective (hker.trans (map_one ψ.1).symm)
      have hne : z₁_1 ^ (equivN₁ p.2).1.val * z₁_2 ≠ 1 := by
        intro heq
        have h' := congrArg equiv₁ heq
        simp only [z₁_1, z₁_2, map_mul, map_pow, map_one, equiv₁_of0, equiv₁_of1] at h'
        obtain ⟨k, hk⟩ : ∃ k : Fin 2, (equivN₁ p.2).1 = k := ⟨_, rfl⟩
        rw [hk] at h'
        fin_cases k
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      exact hne hinj
    have hp1_eq : p.1.1 = z₁_1 ^ (equivN₁ p.1).1.val * z₁_2 ^ (equivN₁ p.1).2.val :=
      (congrArg Subtype.val (equivN₁.left_inv p.1)).symm
    have hp2_eq' : p.2.1 = z₁_1 ^ (equivN₁ p.2).1.val * z₁_2 := by
      have hs := congrArg Subtype.val (equivN₁.left_inv p.2)
      change (pairToN₁ (equivN₁ p.2)).1 = p.2.1 at hs
      rw [pairToN₁_coe, hcd2, Fin.val_one, pow_one] at hs
      exact hs.symm
    have hhom : aut₁Hom (equivN₁ p.1).1 (equivN₁ p.1).2 (equivN₁ p.2).1 = ψ.1.toMonoidHom := by
      ext i
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [aut₁Hom, PresentedGroup.toGroup.of, MulEquiv.coe_toMonoidHom]
        rw [hp1, hp1_eq, z₁_1, z₁_2, ← pow_mul, mul_comm 2, ← mul_assoc, ← pow_succ', add_comm 1]
      · simp only [aut₁Hom, PresentedGroup.toGroup.of, MulEquiv.coe_toMonoidHom]
        rw [hp2, hp2_eq', z₁_1, z₁_2, ← pow_mul, mul_comm 2]
    exact DFunLike.congr_fun hhom x
  right_inv abc := by
    obtain ⟨a, b, c⟩ := abc
    have hp1 : (PresentedGroup.of (0 : Fin 2) : G₁)⁻¹ *
        ((PresentedGroup.of (0 : Fin 2) : G₁) ^ (1 + 2 * a.val) *
          (PresentedGroup.of (1 : Fin 2) : G₁) ^ b.val) =
        z₁_1 ^ a.val * z₁_2 ^ b.val := by
      rw [z₁_1, z₁_2, ← pow_mul, mul_comm 2, pow_add, pow_one,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    have hp2 : (PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val) *
        (PresentedGroup.of (1 : Fin 2) : G₁) =
        z₁_1 ^ c.val * z₁_2 ^ (1 : Fin 2).val := by
      rw [z₁_1, z₁_2, ← pow_mul, mul_comm 2, Fin.val_one, pow_one]
    have hmem2 : (PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val) *
        (PresentedGroup.of (1 : Fin 2) : G₁) ∈ N₁ := by
      rw [hp2]
      exact (pairToN₁ (c, 1)).2
    have hquot : ∀ g : G₁, ((aut₁MulAut a b c).toMonoidHom g : G₁ ⧸ N₁) =
        MulEquiv.refl (G₁ ⧸ N₁) g := by
      intro g
      change (QuotientGroup.mk' N₁).comp (aut₁Hom a b c) g = QuotientGroup.mk' N₁ g
      congr 1
      ext i
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, aut₁Hom,
          PresentedGroup.toGroup.of]
        symm
        apply QuotientGroup.eq.mpr
        rw [hp1]
        exact (pairToN₁ (a, b)).2
      · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, aut₁Hom,
          PresentedGroup.toGroup.of]
        have h1' : ((PresentedGroup.of (1 : Fin 2) : G₁) : G₁ ⧸ N₁) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr
            (Subgroup.subset_closure (Set.mem_insert_of_mem z₁_1 (Set.mem_singleton z₁_2)))
        have h2' : (((PresentedGroup.of (0 : Fin 2) : G₁) ^ (2 * c.val) *
            (PresentedGroup.of (1 : Fin 2) : G₁)) : G₁ ⧸ N₁) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hmem2
        rw [h1']
        exact h2'
    have h1 : equivN₁ (liftHom₁Equiv ⟨(aut₁MulAut a b c).toMonoidHom, hquot⟩).1 = (a, b) := by
      trans equivN₁ (pairToN₁ (a, b))
      · congr 1
        ext1
        rw [liftHom₁Equiv_apply_fst, MulEquiv.coe_toMonoidHom, aut₁MulAut_apply, aut₁Hom,
          PresentedGroup.toGroup.of]
        exact hp1
      · exact equivN₁.right_inv (a, b)
    have h2 : equivN₁ (liftHom₁Equiv ⟨(aut₁MulAut a b c).toMonoidHom, hquot⟩).2 = (c, 1) := by
      trans equivN₁ (pairToN₁ (c, 1))
      · congr 1
        ext1
        rw [liftHom₁Equiv_apply_snd, MulEquiv.coe_toMonoidHom, aut₁MulAut_apply, aut₁Hom,
          PresentedGroup.toGroup.of]
        exact hp2
      · exact equivN₁.right_inv (c, 1)
    have h11 : (equivN₁ (liftHom₁Equiv ⟨(aut₁MulAut a b c).toMonoidHom, hquot⟩).1).1 = a :=
      congrArg Prod.fst h1
    have h12 : (equivN₁ (liftHom₁Equiv ⟨(aut₁MulAut a b c).toMonoidHom, hquot⟩).1).2 = b :=
      congrArg Prod.snd h1
    have h21 : (equivN₁ (liftHom₁Equiv ⟨(aut₁MulAut a b c).toMonoidHom, hquot⟩).2).1 = c :=
      congrArg Prod.fst h2
    dsimp only
    exact Prod.ext h11 (Prod.ext h12 h21)

private lemma closure_singleton_subset (x : N₁) :
    ∀ y ∈ Subgroup.closure {(x : G₁)}, y = 1 ∨ y = (x : G₁) := by
  intro y hy
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact Or.inr rfl
  | one => exact Or.inl rfl
  | mul a b _ _ iha ihb =>
    rcases iha with rfl | rfl <;> rcases ihb with rfl | rfl
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (by rw [← sq]; exact mem_n₁_sq_eq_one x.2)
  | inv a _ iha =>
    rcases iha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right (by rw [← sq]; exact mem_n₁_sq_eq_one x.2))

private lemma finite_and_card_closure_singleton (x : N₁) :
    Finite (Subgroup.closure {(x : G₁)}) ∧ Nat.card (Subgroup.closure {(x : G₁)}) ≤ 2 := by
  classical
  let g : Bool → Subgroup.closure {(x : G₁)} := fun b =>
    cond b ⟨(x : G₁), Subgroup.subset_closure (Set.mem_singleton _)⟩ ⟨1, Subgroup.one_mem _⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rcases closure_singleton_subset x y hy with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  let _ : Fintype (Subgroup.closure {(x : G₁)}) := Fintype.ofSurjective g hsurj
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_surjective g hsurj).trans (by decide)

private lemma closure_pair_eq_n₁_iff (p : N₁ × N₁) :
    Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁ ↔
      equivN₁ p.1 ≠ (0, 0) ∧ equivN₁ p.2 ≠ (0, 0) ∧ equivN₁ p.1 ≠ equivN₁ p.2 := by
  have hsub : Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} ≤ N₁ := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact p.1.2
    · exact p.2.2
  constructor
  · intro heq
    have hcard : Nat.card (Subgroup.closure {(p.1 : G₁), (p.2 : G₁)}) = 4 := by
      rw [heq, card_n₁]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hp1 : (p.1 : G₁) = 1 := by
        have := congrArg Subtype.val (equivN₁.symm_apply_apply p.1)
        rw [h0] at this
        simpa [equivN₁, pairToN₁] using this.symm
      have hle : Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} ≤ Subgroup.closure {(p.2 : G₁)} := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · rw [hp1]; exact Subgroup.one_mem _
        · exact Subgroup.subset_closure (Set.mem_singleton _)
      obtain ⟨hfin, hc2⟩ := finite_and_card_closure_singleton p.2
      have hle_card := @Subgroup.card_le_of_le _ _ _ _ hfin hle
      omega
    · intro h0
      have hp2 : (p.2 : G₁) = 1 := by
        have := congrArg Subtype.val (equivN₁.symm_apply_apply p.2)
        rw [h0] at this
        simpa [equivN₁, pairToN₁] using this.symm
      have hle : Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} ≤ Subgroup.closure {(p.1 : G₁)} := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact Subgroup.subset_closure (Set.mem_singleton _)
        · rw [hp2]; exact Subgroup.one_mem _
      obtain ⟨hfin, hc2⟩ := finite_and_card_closure_singleton p.1
      have hle_card := @Subgroup.card_le_of_le _ _ _ _ hfin hle
      omega
    · intro h12
      have hp12 : (p.1 : G₁) = p.2 := congrArg Subtype.val (equivN₁.injective h12)
      have hle : Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} ≤ Subgroup.closure {(p.1 : G₁)} := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact Subgroup.subset_closure (Set.mem_singleton _)
        · rw [hp12]; exact Subgroup.subset_closure (Set.mem_singleton _)
      obtain ⟨hfin, hc2⟩ := finite_and_card_closure_singleton p.1
      have hle_card := @Subgroup.card_le_of_le _ _ _ _ hfin hle
      omega
  · rintro ⟨h1, h2, h12⟩
    apply le_antisymm hsub
    intro x hx
    have hmem : ∀ a b : Fin 2 × Fin 2, a ≠ (0, 0) → b ≠ (0, 0) → a ≠ b →
        ∀ c : Fin 2 × Fin 2, c = (0, 0) ∨ c = a ∨ c = b ∨ c = (a.1 + b.1, a.2 + b.2) := by
      intro a b ha hb hab c
      rcases a with ⟨a1, a2⟩
      rcases b with ⟨b1, b2⟩
      rcases c with ⟨c1, c2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        fin_cases c1 <;> fin_cases c2 <;> simp_all
    rcases hmem (equivN₁ p.1) (equivN₁ p.2) h1 h2 h12 (equivN₁ ⟨x, hx⟩) with
      hc | hc | hc | hc
    · have hx1 : x = 1 := by
        have := congrArg Subtype.val (equivN₁.symm_apply_apply ⟨x, hx⟩)
        rw [hc] at this
        simpa [equivN₁, pairToN₁] using this.symm
      rw [hx1]
      exact Subgroup.one_mem _
    · have hxp : x = p.1 := congrArg Subtype.val (equivN₁.injective hc)
      rw [hxp]
      exact Subgroup.subset_closure (Set.mem_insert (p.1 : G₁) {(p.2 : G₁)})
    · have hxp : x = p.2 := congrArg Subtype.val (equivN₁.injective hc)
      rw [hxp]
      exact Subgroup.subset_closure
        (Set.mem_insert_of_mem (p.1 : G₁) (Set.mem_singleton (p.2 : G₁)))
    · have hxp : x = p.1 * p.2 := by
        have h1' := congrArg Subtype.val (equivN₁.left_inv p.1)
        have h2' := congrArg Subtype.val (equivN₁.left_inv p.2)
        have hx' := congrArg Subtype.val (equivN₁.left_inv ⟨x, hx⟩)
        change (pairToN₁ (equivN₁ p.1)).1 = p.1.1 at h1'
        change (pairToN₁ (equivN₁ p.2)).1 = p.2.1 at h2'
        change (pairToN₁ (equivN₁ ⟨x, hx⟩)).1 = x at hx'
        rw [← hx', ← h1', ← h2', hc]
        simp only [pairToN₁_coe, z₁_1, z₁_2]
        rw [← pow_mul, ← pow_mul, ← pow_mul, mul_assoc,
          ← mul_assoc ((PresentedGroup.of (1 : Fin 2) : G₁) ^ _),
          (g₁_comm.symm.pow_right _).pow_left _, ← mul_assoc, ← mul_assoc,
          ← pow_add, mul_assoc, ← pow_add]
        congr 1
        · rw [g₁_pow_mod4 (2 * _ + 2 * _)]
          congr 1
          obtain ⟨a1, ha1⟩ : ∃ a1 : Fin 2, (equivN₁ p.1).1 = a1 := ⟨_, rfl⟩
          obtain ⟨a2, ha2⟩ : ∃ a2 : Fin 2, (equivN₁ p.2).1 = a2 := ⟨_, rfl⟩
          rw [ha1, ha2]
          fin_cases a1 <;> fin_cases a2 <;> decide
        · rw [g₁_pow_mod2, g₁_pow_mod2 (_ + _)]
          congr 1
          obtain ⟨b1, hb1⟩ : ∃ b1 : Fin 2, (equivN₁ p.1).2 = b1 := ⟨_, rfl⟩
          obtain ⟨b2, hb2⟩ : ∃ b2 : Fin 2, (equivN₁ p.2).2 = b2 := ⟨_, rfl⟩
          rw [hb1, hb2]
          fin_cases b1 <;> fin_cases b2 <;> decide
      rw [hxp]
      exact Subgroup.mul_mem (Subgroup.closure {(p.1 : G₁), (p.2 : G₁)})
        (Subgroup.subset_closure (Set.mem_insert (p.1 : G₁) {(p.2 : G₁)}))
        (Subgroup.subset_closure
          (Set.mem_insert_of_mem (p.1 : G₁) (Set.mem_singleton (p.2 : G₁))))

private noncomputable def genPairEquiv :
    {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁} ≃
      {q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) // q.1 ≠ (0, 0) ∧ q.2 ≠ (0, 0) ∧ q.1 ≠ q.2} where
  toFun p := ⟨(equivN₁ p.1.1, equivN₁ p.1.2), (closure_pair_eq_n₁_iff p.1).mp p.2⟩
  invFun q := ⟨(equivN₁.symm q.1.1, equivN₁.symm q.1.2),
    (closure_pair_eq_n₁_iff _).mpr (by simpa using q.2)⟩
  left_inv p := by ext1; ext1 <;> simp
  right_inv q := by ext1; ext1 <;> simp

private lemma fin2_eq_zero_of_two_mul (x : Fin 2)
    (h : (2 : ZMod 4) * (x.val : ZMod 4) = 0) : x = 0 := by
  fin_cases x <;> first | rfl | exact absurd h (by decide)

private lemma cor2_sol_isEmpty (p : N₁ × N₁)
    (hp : Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁) :
    IsEmpty {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = cor2Rhs p} := by
  refine ⟨fun ⟨v, hv⟩ => ?_⟩
  have h01 : (M₁''Block.mulVec v) (0, 1) = cor2Rhs p (0, 1) := congrFun hv (0, 1)
  have h04 : (M₁''Block.mulVec v) (0, 4) = cor2Rhs p (0, 4) := congrFun hv (0, 4)
  have h11 : (M₁''Block.mulVec v) (1, 1) = cor2Rhs p (1, 1) := congrFun hv (1, 1)
  have h14 : (M₁''Block.mulVec v) (1, 4) = cor2Rhs p (1, 4) := congrFun hv (1, 4)
  rw [M₁''Block, blockDiag2_mulVec, Fin.sum_univ_two] at h01 h04 h11 h14
  simp only [Matrix.map_apply, M₁'', cor2Rhs, genPairExponents] at h01 h04 h11 h14
  have hb1 : (equivN₁ p.1).2 = 0 := fin2_eq_zero_of_two_mul _
    (by simpa [show v (0, 1) = ((equivN₁ p.1).2.val : ZMod 4) by simpa using h04] using h01)
  have hb2 : (equivN₁ p.2).2 = 0 := fin2_eq_zero_of_two_mul _
    (by simpa [show v (1, 1) = ((equivN₁ p.2).2.val : ZMod 4) by simpa using h14] using h11)
  have hne := (closure_pair_eq_n₁_iff p).mp hp
  rcases fin2_eq_zero_or_one (equivN₁ p.1).1 with ha1 | ha1
  · exact hne.1 (Prod.ext ha1 hb1)
  · rcases fin2_eq_zero_or_one (equivN₁ p.2).1 with ha2 | ha2
    · exact hne.2.1 (Prod.ext ha2 hb2)
    · exact hne.2.2 (Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm))

private lemma cor2Block_sol_isEmpty (p : N₁ × N₁)
    (hp : Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁) :
    IsEmpty {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = cor2RhsBlock p} := by
  refine ⟨fun ⟨v, hv⟩ => ?_⟩
  have h01 : (M₁''Block.mulVec v) (0, 1) = cor2RhsBlock p (0, 1) := congrFun hv (0, 1)
  have h04 : (M₁''Block.mulVec v) (0, 4) = cor2RhsBlock p (0, 4) := congrFun hv (0, 4)
  have h11 : (M₁''Block.mulVec v) (1, 1) = cor2RhsBlock p (1, 1) := congrFun hv (1, 1)
  have h14 : (M₁''Block.mulVec v) (1, 4) = cor2RhsBlock p (1, 4) := congrFun hv (1, 4)
  rw [M₁''Block, blockDiag2_mulVec, Fin.sum_univ_two] at h01 h04 h11 h14
  simp only [Matrix.map_apply, M₁'', cor2RhsBlock, genPairExponents] at h01 h04 h11 h14
  have ha2 : (equivN₁ p.2).1 = 0 := fin2_eq_zero_of_two_mul _
    (by simpa [show v (0, 1) = ((equivN₁ p.2).1.val : ZMod 4) by simpa using h04] using h01)
  have hb2 : (equivN₁ p.2).2 = 0 := fin2_eq_zero_of_two_mul _
    (by simpa [show v (1, 1) = ((equivN₁ p.2).2.val : ZMod 4) by simpa using h14] using h11)
  exact ((closure_pair_eq_n₁_iff p).mp hp).2.1 (Prod.ext ha2 hb2)

/-- Counterexample on `(G₁, N₁)` showing uniform-modulus divergence for non-cyclic automorphic
lifts: `N₁ ≅ C_2 × C_2` has `6` ordered generating pairs, the identity automorphism of `G₁ ⧸ N₁`
has `8` automorphic lifts, and the disjoint union of solution sets of the uniform `mod 4`
system over all `6` ordered generating pairs is empty (`0` solutions) under both `cor2Rhs` and
`cor2RhsBlock`. -/
theorem cor2_finite_counterexample :
    Nat.card {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁} = 6 ∧
    Nat.card
      {ψ : MulAut G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} = 8 ∧
    Nat.card (Σ p : {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁},
      {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = cor2Rhs p}) = 0 ∧
    IsEmpty
      ({ψ : MulAut G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} ≃
        Σ p : {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁},
          {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = cor2Rhs p}) ∧
    Nat.card (Σ p : {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁},
      {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = cor2RhsBlock p}) = 0 ∧
    IsEmpty
      ({ψ : MulAut G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} ≃
        Σ p : {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁},
          {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = cor2RhsBlock p}) := by
  have h6 : Nat.card {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁} = 6 := by
    rw [Nat.card_congr genPairEquiv, Nat.card_eq_fintype_card]; decide
  have h8 : Nat.card
      {ψ : MulAut G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} = 8 := by
    rw [Nat.card_congr liftAut₁Equiv]; simp
  have card_sigma_zero : ∀ (rhs : N₁ × N₁ → Fin 2 × Fin 5 → ZMod 4),
      (∀ p, Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁ →
        IsEmpty {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = rhs p}) →
      Nat.card (Σ p : {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁},
        {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = rhs p}) = 0 ∧
      IsEmpty ({ψ : MulAut G₁ // ∀ g : G₁, (ψ g : G₁ ⧸ N₁) = MulEquiv.refl (G₁ ⧸ N₁) g} ≃
        Σ p : {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁},
          {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = rhs p}) := fun rhs hEmpty ↦ by
    have hempty : IsEmpty
        (Σ p : {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁},
          {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = rhs p}) :=
      ⟨fun ⟨p, v⟩ ↦ (hEmpty p.1 p.2).false v⟩
    let _ : Fintype
        (Σ p : {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁},
          {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = rhs p}) := Fintype.ofIsEmpty
    have h0 : Nat.card (Σ p : {p : N₁ × N₁ // Subgroup.closure {(p.1 : G₁), (p.2 : G₁)} = N₁},
        {v : Fin 2 × Fin 2 → ZMod 4 // M₁''Block.mulVec v = rhs p}) = 0 :=
      Nat.card_eq_fintype_card.trans Fintype.card_eq_zero
    exact ⟨h0, ⟨fun e ↦ by have hcard := Nat.card_congr e; omega⟩⟩
  rcases card_sigma_zero cor2Rhs cor2_sol_isEmpty with ⟨h0, he⟩
  rcases card_sigma_zero cor2RhsBlock cor2Block_sol_isEmpty with ⟨h0b, heb⟩
  exact ⟨h6, h8, h0, he, h0b, heb⟩

/-! ### Counterexample 5: Generator condition on `a` (`a = 118`, `p = 11`, `n = 3`) -/

/-- For `p = 11` and `n = 3`, `a = 118` generates `(ZMod 11)ˣ` (order `10`), yet `118 ^ 10 = 1` in
`(ZMod 121)ˣ`, so `118` does not generate `(ZMod (11 ^ (3 - 1)))ˣ` (cardinality `110`). -/
theorem line584_generator_counterexample :
    let a11 : (ZMod 11)ˣ := ZMod.unitOfCoprime 118 (by decide)
    let a121 : (ZMod (11 ^ (3 - 1)))ˣ := ZMod.unitOfCoprime 118 (by decide)
    orderOf a11 = 10 ∧
    Fintype.card (ZMod 11)ˣ = 10 ∧
    Subgroup.zpowers a11 = ⊤ ∧
    a121 ^ 10 = 1 ∧
    Fintype.card (ZMod (11 ^ (3 - 1)))ˣ = 110 ∧
    Subgroup.zpowers a121 ≠ ⊤ := by
  intro a11 a121
  have hord11 : orderOf a11 = 10 := by
    have h10 : a11 ^ 10 = 1 := by decide
    have h2 : a11 ^ 2 ≠ 1 := by decide
    have h5 : a11 ^ 5 ≠ 1 := by decide
    have hdvd : orderOf a11 ∣ 10 := orderOf_dvd_of_pow_eq_one h10
    have hpos : 0 < orderOf a11 := orderOf_pos a11
    obtain ⟨k, hk⟩ := hdvd
    have hk_le : k ≤ 10 := Nat.le_of_dvd (by decide) ⟨orderOf a11, mul_comm k (orderOf a11) ▸ hk⟩
    interval_cases k
    · simp at hk
    · omega
    · have hord : orderOf a11 = 5 := by omega
      exact absurd (hord ▸ pow_orderOf_eq_one a11) h5
    · omega
    · omega
    · have hord : orderOf a11 = 2 := by omega
      exact absurd (hord ▸ pow_orderOf_eq_one a11) h2
    · omega
    · omega
    · omega
    · omega
    · have hord : orderOf a11 = 1 := by omega
      have ha1 : a11 = 1 := by simpa [hord] using pow_orderOf_eq_one a11
      exact absurd (by simp [ha1]) h2
  have hcard11 : Fintype.card (ZMod 11)ˣ = 10 := by decide
  have htop11 : Subgroup.zpowers a11 = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord11, Nat.card_eq_fintype_card, hcard11]
  have hpow121 : a121 ^ 10 = 1 := by decide
  have hcard121 : Fintype.card (ZMod (11 ^ (3 - 1)))ˣ = 110 := by
    rw [ZMod.card_units_eq_totient]
    have hprime : Nat.Prime 11 := by decide
    have htot := Nat.totient_prime_pow hprime (by decide : 0 < 3 - 1)
    simpa using htot
  have hntop121 : Subgroup.zpowers a121 ≠ ⊤ := by
    intro htop
    have hcard_eq : Nat.card (Subgroup.zpowers a121) = Nat.card (ZMod (11 ^ (3 - 1)))ˣ := by
      rw [htop, Subgroup.card_top]
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, hcard121] at hcard_eq
    have hdvd : orderOf a121 ∣ 10 := orderOf_dvd_of_pow_eq_one hpow121
    rw [hcard_eq] at hdvd
    norm_num at hdvd
  exact ⟨hord11, hcard11, htop11, hpow121, hcard121, hntop121⟩

end Papers.arxiv_1304_4632
