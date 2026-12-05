module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Niroomand, Francesco G. Russo, "On
   the tensor degree of finite groups", arXiv:1303.1364v1, https://arxiv.org/abs/1303.1364v1.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1303_1364.Basic
public import Papers.arxiv_1303_1364.DihedralQuaternion
public import Papers.arxiv_1303_1364.ElementaryAbelian

import PaperLib.GroupTheory.Commutator.CommutingProbability
import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models

/-!
# Degree Comparisons for Elementary Abelian, Heisenberg, Quaternion, and Dihedral Groups

This module formalizes the concrete $C_p^{(n)}$ evaluations, the invariant comparison chains
from Section 4 of Niroomand and Russo, *On the tensor degree of finite groups*
(`arXiv:1303.1364`), and the associated source discrepancies refutations and sharp repairs, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Concrete elementary abelian formulas: `tensorDegree_fin_zmod`,
  `tensorDegree_of_mulEquiv_fin_zmod`, `exteriorDegree_fin_zmod`.
- Heisenberg group $E_1(p) = \mathrm{TauCeti.HeisenbergGroup}(\mathbb{Z}/p\mathbb{Z})$:
  `heisenbergGroup_zmod_degree_chain` ($p \ne 2$), `tensorDegree_heisenbergGroup_zmod_two`,
  `exteriorDegree_heisenbergGroup_zmod_two`,
  `tensorDegree_lt_exteriorDegree_lt_commProb_heisenbergGroup_zmod` (all primes $p$),
  `tensorDegree_heisenbergGroup_zmod_two_ne_printed`,
  `exteriorDegree_heisenbergGroup_zmod_two_ne_printed`, `isMulCommutative_of_pow_two_eq_one`.
- Generalized quaternion groups $Q_{2^n}$ ($n \ge 3$): `quaternionGroup_two_degree_chain`,
  `quaternionGroup_degree_chain`, `tensorDegree_lt_exteriorDegree_eq_commProb_quaternionGroup`.
- Dihedral groups $D_{2^n}$ ($n \ge 3$): `dihedralGroup_four_degree_chain`,
  `dihedralGroup_degree_chain`, `tensorDegree_lt_exteriorDegree_lt_commProb_dihedralGroup`.
- Elementary abelian comparison chains ($C_p^{(n)}$): `commProb_elementaryAbelian`,
  `tensorDegree_lt_exteriorDegree_elementaryAbelian` ($n \ge 1$),
  `exteriorDegree_lt_commProb_elementaryAbelian` ($n \ge 2$),
  `exteriorDegree_eq_commProb_fin_one_zmod` (erratum counterexample at $n = 1$).

## Source correspondence (`main.tex`)

- Proposition 4.1 (`main.tex:289-291`): `tensorDegree_fin_zmod`,
  `tensorDegree_of_mulEquiv_fin_zmod`, `exteriorDegree_fin_zmod`.
- Theorem 4.3(iii) & Corollary 4.4(i) (`main.tex:322,364`):
  `heisenbergGroup_zmod_degree_chain`, `tensorDegree_heisenbergGroup_zmod_two`,
  `exteriorDegree_heisenbergGroup_zmod_two`,
  `tensorDegree_lt_exteriorDegree_lt_commProb_heisenbergGroup_zmod`,
  `tensorDegree_heisenbergGroup_zmod_two_ne_printed`,
  `exteriorDegree_heisenbergGroup_zmod_two_ne_printed`, `isMulCommutative_of_pow_two_eq_one`.
- Corollary 4.4(ii) (`main.tex:365`): `quaternionGroup_two_degree_chain`,
  `quaternionGroup_degree_chain`, `tensorDegree_lt_exteriorDegree_eq_commProb_quaternionGroup`.
- Corollary 4.4(iii) (`main.tex:366`): `dihedralGroup_four_degree_chain`,
  `dihedralGroup_degree_chain`, `tensorDegree_lt_exteriorDegree_lt_commProb_dihedralGroup`.
- Corollary 4.4(iv) (`main.tex:367-368`): `commProb_elementaryAbelian`,
  `tensorDegree_lt_exteriorDegree_elementaryAbelian`,
  `exteriorDegree_lt_commProb_elementaryAbelian`, `exteriorDegree_eq_commProb_fin_one_zmod`.
-/

public section

namespace Papers.arxiv_1303_1364

/-! ### 1. Concrete Elementary Abelian $p$-Groups $C_p^{(n)}$ -/

section ElementaryAbelianConcrete

private lemma natCard_fin_zmod (p n : ℕ) :
    Nat.card (Fin n → Multiplicative (ZMod p)) = p ^ n := by
  rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma isPGroup_fin_zmod (p n : ℕ) [Fact p.Prime] :
    IsPGroup p (Fin n → Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := n) (natCard_fin_zmod p n)

private lemma pow_prime_eq_one_fin_zmod (p n : ℕ)
    (x : Fin n → Multiplicative (ZMod p)) : x ^ p = 1 := by
  ext i
  rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (x i), ← ofAdd_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, ofAdd_zero]

/-- Explicit tensor degree formula on the canonical elementary abelian model
`Fin n → Multiplicative (ZMod p)`: $d^\otimes(C_p^{(n)}) = (2 p^n - 1) / p^{2n}$. -/
theorem tensorDegree_fin_zmod (p n : ℕ) [Fact p.Prime] :
    tensorDegree (Fin n → Multiplicative (ZMod p)) =
      (2 * (p : ℚ) ^ n - 1) / (p : ℚ) ^ (2 * n) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact tensorDegree_elementaryAbelian (isPGroup_fin_zmod p n) (natCard_fin_zmod p n)
    (pow_prime_eq_one_fin_zmod p n)

/-- Transfer of the elementary abelian tensor degree formula along any group isomorphism
$G \simeq_* C_p^{(n)}$. -/
theorem tensorDegree_of_mulEquiv_fin_zmod {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (e : G ≃* (Fin n → Multiplicative (ZMod p))) :
    tensorDegree G = (2 * (p : ℚ) ^ n - 1) / (p : ℚ) ^ (2 * n) := by
  rw [tensorDegree_congr e, tensorDegree_fin_zmod]

/-- Explicit exterior degree formula on the canonical elementary abelian model
`Fin n → Multiplicative (ZMod p)` for $n \ge 1$:
$d^\wedge(C_p^{(n)}) = (p^n + p^{n-1} - 1) / p^{2n-1}$. -/
theorem exteriorDegree_fin_zmod {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    exteriorDegree (Fin n → Multiplicative (ZMod p)) =
      ((p : ℚ) ^ n + (p : ℚ) ^ (n - 1) - 1) / (p : ℚ) ^ (2 * n - 1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact exteriorDegree_elementaryAbelian (isPGroup_fin_zmod p n) (natCard_fin_zmod p n)
    (pow_prime_eq_one_fin_zmod p n) hn

end ElementaryAbelianConcrete

/-! ### 2. Heisenberg Groups $E_1(p)$ and $p = 2$ Errata -/

section HeisenbergComparison

private lemma commProb_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    commProb G = commProb H := by
  rw [commProb_def, commProb_def, Nat.card_congr e.toEquiv]
  have heq : { p : G × G // Commute p.1 p.2 } ≃ { q : H × H // Commute q.1 q.2 } :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(e x, e y), by
        rw [commute_iff_eq, ← map_mul, h.eq, map_mul]⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(e.symm x, e.symm y), by
        rw [commute_iff_eq, ← map_mul, h.eq, map_mul]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  rw [Nat.card_congr heq]

private noncomputable def heisenbergTwoMulEquivDihedralFour :
    TauCeti.HeisenbergGroup (ZMod 2) ≃* DihedralGroup 4 :=
  (ExtraspecialPlus.mulEquivHeisenbergGroup 2).symm.trans
    ExtraspecialPlus.mulEquivDihedralGroupFour

private lemma commProb_heisenbergGroup_zmod_two :
    commProb (TauCeti.HeisenbergGroup (ZMod 2)) = 5 / 8 := by
  rw [commProb_congr heisenbergTwoMulEquivDihedralFour, DihedralGroup.commProb_four]

/-- Degree formulas and strict comparison chain $d^\otimes(E_1(p)) < d^\wedge(E_1(p)) < d(E_1(p))$
for `TauCeti.HeisenbergGroup (ZMod p)` at every odd prime $p$. -/
theorem heisenbergGroup_zmod_degree_chain {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    tensorDegree (TauCeti.HeisenbergGroup (ZMod p)) =
        (2 * (p : ℚ) ^ 2 + p - 2) / (p : ℚ) ^ 5 ∧
      exteriorDegree (TauCeti.HeisenbergGroup (ZMod p)) =
        ((p : ℚ) ^ 3 + p ^ 2 - 1) / (p : ℚ) ^ 5 ∧
      commProb (TauCeti.HeisenbergGroup (ZMod p)) =
        ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3 ∧
      tensorDegree (TauCeti.HeisenbergGroup (ZMod p)) <
        exteriorDegree (TauCeti.HeisenbergGroup (ZMod p)) ∧
      exteriorDegree (TauCeti.HeisenbergGroup (ZMod p)) <
        commProb (TauCeti.HeisenbergGroup (ZMod p)) := by
  have ht := tensorDegree_heisenbergGroup_zmod hp2
  have he := exteriorDegree_heisenbergGroup_zmod hp2
  have hc := commProb_heisenbergGroup_zmod (p := p)
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hppos1 : (0 : ℚ) < p := by linarith
  have hppos : (0 : ℚ) < (p : ℚ) ^ 5 := pow_pos hppos1 5
  have h1 : tensorDegree (TauCeti.HeisenbergGroup (ZMod p)) <
      exteriorDegree (TauCeti.HeisenbergGroup (ZMod p)) := by
    rw [ht, he, div_lt_div_iff_of_pos_right hppos]
    have hdiff : ((p : ℚ) ^ 3 + p ^ 2 - 1) - (2 * (p : ℚ) ^ 2 + p - 2) =
        ((p : ℚ) - 1) ^ 2 * (p + 1) := by ring
    have hpos : (0 : ℚ) < ((p : ℚ) - 1) ^ 2 * (p + 1) :=
      mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith
  have h2 : exteriorDegree (TauCeti.HeisenbergGroup (ZMod p)) <
      commProb (TauCeti.HeisenbergGroup (ZMod p)) := by
    rw [he, hc]
    have hrewrite : ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3 =
        (((p : ℚ) ^ 2 + p - 1) * (p : ℚ) ^ 2) / (p : ℚ) ^ 5 := by
      have hpne : (p : ℚ) ≠ 0 := hppos1.ne'
      field_simp
    rw [hrewrite, div_lt_div_iff_of_pos_right hppos]
    have hdiff : ((p : ℚ) ^ 2 + p - 1) * (p : ℚ) ^ 2 - ((p : ℚ) ^ 3 + p ^ 2 - 1) =
        ((p : ℚ) ^ 2 - 1) ^ 2 := by ring
    have hp1 : (0 : ℚ) < (p : ℚ) ^ 2 - 1 := by nlinarith
    have hpos : (0 : ℚ) < ((p : ℚ) ^ 2 - 1) ^ 2 := sq_pos_of_pos hp1
    linarith
  exact ⟨ht, he, hc, h1, h2⟩

/-- At $p = 2$, `TauCeti.HeisenbergGroup (ZMod 2)` is isomorphic to `DihedralGroup 4` and has
tensor degree $5 / 16$. -/
theorem tensorDegree_heisenbergGroup_zmod_two :
    tensorDegree (TauCeti.HeisenbergGroup (ZMod 2)) = 5 / 16 := by
  rw [tensorDegree_congr heisenbergTwoMulEquivDihedralFour, tensorDegree_dihedralGroup_four]

/-- At $p = 2$, `TauCeti.HeisenbergGroup (ZMod 2)` is isomorphic to `DihedralGroup 4` and has
exterior degree $7 / 16$. -/
theorem exteriorDegree_heisenbergGroup_zmod_two :
    exteriorDegree (TauCeti.HeisenbergGroup (ZMod 2)) = 7 / 16 := by
  rw [exteriorDegree_congr heisenbergTwoMulEquivDihedralFour, exteriorDegree_dihedralGroup_four]

/-- For every prime $p \ge 2$ (including $p = 2$), `TauCeti.HeisenbergGroup (ZMod p)` satisfies
the strict inequality chain $d^\otimes(E_1(p)) < d^\wedge(E_1(p)) < d(E_1(p))$. -/
theorem tensorDegree_lt_exteriorDegree_lt_commProb_heisenbergGroup_zmod
    {p : ℕ} [Fact p.Prime] :
    tensorDegree (TauCeti.HeisenbergGroup (ZMod p)) <
        exteriorDegree (TauCeti.HeisenbergGroup (ZMod p)) ∧
      exteriorDegree (TauCeti.HeisenbergGroup (ZMod p)) <
        commProb (TauCeti.HeisenbergGroup (ZMod p)) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [tensorDegree_heisenbergGroup_zmod_two, exteriorDegree_heisenbergGroup_zmod_two,
      commProb_heisenbergGroup_zmod_two]
    norm_num
  · exact ⟨(heisenbergGroup_zmod_degree_chain hp2).2.2.2.1,
      (heisenbergGroup_zmod_degree_chain hp2).2.2.2.2⟩

/-- At $p = 2$, the actual tensor degree $5/16$ of `TauCeti.HeisenbergGroup (ZMod 2)` differs from
the specialization of $(2p^2 + p - 2)/p^5$ ($1/4$). -/
theorem tensorDegree_heisenbergGroup_zmod_two_ne_printed :
    tensorDegree (TauCeti.HeisenbergGroup (ZMod 2)) ≠
      (2 * (2 : ℚ) ^ 2 + 2 - 2) / (2 : ℚ) ^ 5 := by
  rw [tensorDegree_heisenbergGroup_zmod_two]
  norm_num

/-- At $p = 2$, the actual exterior degree $7/16$ of `TauCeti.HeisenbergGroup (ZMod 2)` differs
from the specialization of $(p^3 + p^2 - 1)/p^5$ ($11/32$). -/
theorem exteriorDegree_heisenbergGroup_zmod_two_ne_printed :
    exteriorDegree (TauCeti.HeisenbergGroup (ZMod 2)) ≠
      ((2 : ℚ) ^ 3 + 2 ^ 2 - 1) / (2 : ℚ) ^ 5 := by
  rw [exteriorDegree_heisenbergGroup_zmod_two]
  norm_num

/-- Every group $G$ satisfying $x^2 = 1$ for all $x \in G$ is commutative; in particular, no
nonabelian group of exponent $2$ exists. -/
theorem isMulCommutative_of_pow_two_eq_one {G : Type*} [Group G] (h : ∀ x : G, x ^ 2 = 1) :
    IsMulCommutative G := by
  have hinv (z : G) : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa [sq] using h z)
  exact ⟨⟨fun x y ↦ by
    calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]⟩⟩

end HeisenbergComparison

/-! ### 3. Generalized Quaternion Groups $Q_{2^n}$ ($n \ge 3$) -/

section QuaternionComparison

/-- Exact degree values and strict comparison $d^\otimes(Q_8) < d^\wedge(Q_8) = d(Q_8)$ for
$Q_8 = \mathrm{QuaternionGroup}\ 2$. -/
theorem quaternionGroup_two_degree_chain :
    tensorDegree (QuaternionGroup 2) = 1 / 4 ∧
      exteriorDegree (QuaternionGroup 2) = 5 / 8 ∧
      commProb (QuaternionGroup 2) = 5 / 8 ∧
      tensorDegree (QuaternionGroup 2) < exteriorDegree (QuaternionGroup 2) := by
  refine ⟨tensorDegree_quaternionGroup_two, exteriorDegree_quaternionGroup_two,
    commProb_quaternionGroup_two, ?_⟩
  rw [tensorDegree_quaternionGroup_two, exteriorDegree_quaternionGroup_two]
  norm_num

/-- Exact degree values and strict comparison
$d^\otimes(Q_{2^n}) < d^\wedge(Q_{2^n}) = d(Q_{2^n})$ for `QuaternionGroup (2 ^ (n - 2))` whenever
$n > 3$. -/
theorem quaternionGroup_degree_chain {n : ℕ} (hn : 3 < n) :
    tensorDegree (QuaternionGroup (2 ^ (n - 2))) =
        ((2 ^ (n - 3) + 2 ^ (n - 4) + 1 : ℕ) : ℚ) / (2 ^ n : ℚ) ∧
      exteriorDegree (QuaternionGroup (2 ^ (n - 2))) =
        ((2 ^ (n - 2) + 3 : ℕ) : ℚ) / (2 ^ n : ℚ) ∧
      commProb (QuaternionGroup (2 ^ (n - 2))) =
        ((2 ^ (n - 2) + 3 : ℕ) : ℚ) / (2 ^ n : ℚ) ∧
      tensorDegree (QuaternionGroup (2 ^ (n - 2))) <
        exteriorDegree (QuaternionGroup (2 ^ (n - 2))) := by
  have ht := tensorDegree_quaternionGroup hn
  have he := exteriorDegree_quaternionGroup hn.le
  have hc := commProb_quaternionGroup hn.le
  refine ⟨ht, he, hc, ?_⟩
  rw [ht, he, div_lt_div_iff_of_pos_right (by positivity)]
  norm_cast
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n from hn)
  rw [show 4 + k - 3 = k + 1 by omega, show 4 + k - 4 = k by omega,
    show 4 + k - 2 = k + 2 by omega, pow_succ, pow_add]
  have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

/-- For every $n \ge 3$, `QuaternionGroup (2 ^ (n - 2))` satisfies
$d^\otimes(Q_{2^n}) < d^\wedge(Q_{2^n}) = d(Q_{2^n})$. -/
theorem tensorDegree_lt_exteriorDegree_eq_commProb_quaternionGroup {n : ℕ} (hn : 3 ≤ n) :
    tensorDegree (QuaternionGroup (2 ^ (n - 2))) <
        exteriorDegree (QuaternionGroup (2 ^ (n - 2))) ∧
      exteriorDegree (QuaternionGroup (2 ^ (n - 2))) =
        commProb (QuaternionGroup (2 ^ (n - 2))) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact ⟨by simpa using quaternionGroup_two_degree_chain.2.2.2,
      exteriorDegree_quaternionGroup_eq_commProb hn⟩
  · exact ⟨(quaternionGroup_degree_chain hgt).2.2.2,
      exteriorDegree_quaternionGroup_eq_commProb hn⟩

end QuaternionComparison

/-! ### 4. Dihedral Groups $D_{2^n}$ ($n \ge 3$) -/

section DihedralComparison

/-- Exact degree values and strict comparison chain $d^\otimes(D_8) < d^\wedge(D_8) < d(D_8)$ for
$D_8 = \mathrm{DihedralGroup}\ 4$. -/
theorem dihedralGroup_four_degree_chain :
    tensorDegree (DihedralGroup 4) = 5 / 16 ∧
      exteriorDegree (DihedralGroup 4) = 7 / 16 ∧
      commProb (DihedralGroup 4) = 5 / 8 ∧
      tensorDegree (DihedralGroup 4) < exteriorDegree (DihedralGroup 4) ∧
      exteriorDegree (DihedralGroup 4) < commProb (DihedralGroup 4) := by
  refine ⟨tensorDegree_dihedralGroup_four, exteriorDegree_dihedralGroup_four,
    DihedralGroup.commProb_four, ?_, ?_⟩
  · rw [tensorDegree_dihedralGroup_four, exteriorDegree_dihedralGroup_four]; norm_num
  · rw [exteriorDegree_dihedralGroup_four, DihedralGroup.commProb_four]; norm_num

/-- Exact degree values and strict comparison chain
$d^\otimes(D_{2^n}) < d^\wedge(D_{2^n}) < d(D_{2^n})$ for `DihedralGroup (2 ^ (n - 1))`
whenever $n > 3$. -/
theorem dihedralGroup_degree_chain {n : ℕ} (hn : 3 < n) :
    tensorDegree (DihedralGroup (2 ^ (n - 1))) =
        ((2 ^ (n - 3) + 2 ^ (n - 4) + 1 : ℕ) : ℚ) / (2 ^ n : ℚ) ∧
      exteriorDegree (DihedralGroup (2 ^ (n - 1))) =
        ((2 ^ (n - 1) + 3 : ℕ) : ℚ) / (2 ^ (n + 1) : ℚ) ∧
      commProb (DihedralGroup (2 ^ (n - 1))) =
        ((2 ^ (n - 2) + 3 : ℕ) : ℚ) / (2 ^ n : ℚ) ∧
      tensorDegree (DihedralGroup (2 ^ (n - 1))) <
        exteriorDegree (DihedralGroup (2 ^ (n - 1))) ∧
      exteriorDegree (DihedralGroup (2 ^ (n - 1))) <
        commProb (DihedralGroup (2 ^ (n - 1))) := by
  have ht := tensorDegree_dihedralGroup hn
  have he := exteriorDegree_dihedralGroup hn.le
  have hc := commProb_dihedralGroup hn.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n from hn)
  have h1 : tensorDegree (DihedralGroup (2 ^ (4 + k - 1))) <
      exteriorDegree (DihedralGroup (2 ^ (4 + k - 1))) := by
    rw [ht, he, show (2 : ℚ) ^ (4 + k + 1) = (2 : ℚ) ^ (4 + k) * 2 by rw [pow_succ],
      div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_cast
    rw [show 4 + k - 3 = k + 1 by omega, show 4 + k - 4 = k by omega,
      show 4 + k - 1 = k + 3 by omega, show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ'],
      show 2 ^ (k + 3) = 8 * 2 ^ k by rw [pow_add]; ring]
    have hpow : 0 < 2 ^ (4 + k) := pow_pos (by decide) _
    have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hlt : (2 * 2 ^ k + 2 ^ k + 1) * 2 < 8 * 2 ^ k + 3 := by omega
    calc (2 * 2 ^ k + 2 ^ k + 1) * (2 ^ (4 + k) * 2)
        = ((2 * 2 ^ k + 2 ^ k + 1) * 2) * 2 ^ (4 + k) := by ring
      _ < (8 * 2 ^ k + 3) * 2 ^ (4 + k) := Nat.mul_lt_mul_of_pos_right hlt hpow
  have h2 : exteriorDegree (DihedralGroup (2 ^ (4 + k - 1))) <
      commProb (DihedralGroup (2 ^ (4 + k - 1))) := by
    rw [he, hc, show (2 : ℚ) ^ (4 + k + 1) = (2 : ℚ) ^ (4 + k) * 2 by rw [pow_succ],
      div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_cast
    rw [show 4 + k - 1 = k + 3 by omega, show 4 + k - 2 = k + 2 by omega,
      show 2 ^ (k + 3) = 2 * 2 ^ (k + 2) by rw [pow_succ']]
    have hpow : 0 < 2 ^ (4 + k) := pow_pos (by decide) _
    have hlt : 2 * 2 ^ (k + 2) + 3 < (2 ^ (k + 2) + 3) * 2 := by omega
    calc (2 * 2 ^ (k + 2) + 3) * 2 ^ (4 + k)
        < ((2 ^ (k + 2) + 3) * 2) * 2 ^ (4 + k) := Nat.mul_lt_mul_of_pos_right hlt hpow
      _ = (2 ^ (k + 2) + 3) * (2 ^ (4 + k) * 2) := by ring
  exact ⟨ht, he, hc, h1, h2⟩

/-- For every $n \ge 3$, `DihedralGroup (2 ^ (n - 1))` satisfies the strict chain
$d^\otimes(D_{2^n}) < d^\wedge(D_{2^n}) < d(D_{2^n})$. -/
theorem tensorDegree_lt_exteriorDegree_lt_commProb_dihedralGroup {n : ℕ} (hn : 3 ≤ n) :
    tensorDegree (DihedralGroup (2 ^ (n - 1))) <
        exteriorDegree (DihedralGroup (2 ^ (n - 1))) ∧
      exteriorDegree (DihedralGroup (2 ^ (n - 1))) <
        commProb (DihedralGroup (2 ^ (n - 1))) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact ⟨by simpa using dihedralGroup_four_degree_chain.2.2.2.1,
      by simpa using dihedralGroup_four_degree_chain.2.2.2.2⟩
  · exact ⟨(dihedralGroup_degree_chain hgt).2.2.2.1,
      (dihedralGroup_degree_chain hgt).2.2.2.2⟩

end DihedralComparison

/-! ### 5. Elementary Abelian Comparison Chains and $n = 1$ Counterexample -/

section ElementaryAbelianComparison

/-- Every finite commutative group $G$ has commutativity degree $d(G) = 1$. -/
theorem commProb_elementaryAbelian {G : Type*} [CommGroup G] [Finite G] : commProb G = 1 :=
  commProb_eq_one

/-- For every finite elementary abelian $p$-group $G$ of order $p^n$ with $n \ge 1$,
$d^\otimes(G) < d^\wedge(G)$. -/
theorem tensorDegree_lt_exteriorDegree_elementaryAbelian {p : ℕ} [Fact p.Prime] {G : Type*}
    [CommGroup G] [Finite G] (hG : IsPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n)
    (hexp : ∀ x : G, x ^ p = 1) (hn : 1 ≤ n) :
    tensorDegree G < exteriorDegree G := by
  rw [tensorDegree_elementaryAbelian hG hcard hexp,
    exteriorDegree_elementaryAbelian hG hcard hexp hn]
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hppos : (0 : ℚ) < p := by linarith
  have hpne : (p : ℚ) ≠ 0 := hppos.ne'
  have hn_split : n = (n - 1) + 1 := by omega
  have h2n_split : 2 * n = (2 * n - 1) + 1 := by omega
  have hpn : (p : ℚ) ^ n = (p : ℚ) ^ (n - 1) * (p : ℚ) := by
    conv_lhs => rw [hn_split, pow_succ]
  have hp2n : (p : ℚ) ^ (2 * n) = (p : ℚ) ^ (2 * n - 1) * (p : ℚ) := by
    conv_lhs => rw [h2n_split, pow_succ]
  have hrewrite : ((p : ℚ) ^ n + (p : ℚ) ^ (n - 1) - 1) / (p : ℚ) ^ (2 * n - 1) =
      (((p : ℚ) ^ n + (p : ℚ) ^ (n - 1) - 1) * (p : ℚ)) / (p : ℚ) ^ (2 * n) := by
    rw [hp2n, mul_div_mul_right _ _ hpne]
  rw [hrewrite, div_lt_div_iff_of_pos_right (by positivity)]
  have hqn : (2 : ℚ) ≤ (p : ℚ) ^ n := by
    have h1 : (p : ℚ) ^ 1 ≤ (p : ℚ) ^ n := pow_le_pow_right₀ (by linarith) hn
    linarith [show (p : ℚ) ≤ (p : ℚ) ^ n by simpa using h1]
  have hdiff : ((p : ℚ) ^ n + (p : ℚ) ^ (n - 1) - 1) * (p : ℚ) - (2 * (p : ℚ) ^ n - 1) =
      ((p : ℚ) ^ n - 1) * ((p : ℚ) - 1) := by
    calc ((p : ℚ) ^ n + (p : ℚ) ^ (n - 1) - 1) * (p : ℚ) - (2 * (p : ℚ) ^ n - 1)
        = (p : ℚ) ^ n * (p : ℚ) + (p : ℚ) ^ (n - 1) * (p : ℚ) - (p : ℚ) -
            2 * (p : ℚ) ^ n + 1 := by ring
      _ = (p : ℚ) ^ n * (p : ℚ) + (p : ℚ) ^ n - (p : ℚ) - 2 * (p : ℚ) ^ n + 1 := by rw [← hpn]
      _ = ((p : ℚ) ^ n - 1) * ((p : ℚ) - 1) := by ring
  have hpos : (0 : ℚ) < ((p : ℚ) ^ n - 1) * ((p : ℚ) - 1) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- For every finite elementary abelian $p$-group $G$ of order $p^n$ with $n \ge 2$,
$d^\wedge(G) < d(G)$. -/
theorem exteriorDegree_lt_commProb_elementaryAbelian {p : ℕ} [Fact p.Prime] {G : Type*}
    [CommGroup G] [Finite G] (hG : IsPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n)
    (hexp : ∀ x : G, x ^ p = 1) (hn : 2 ≤ n) :
    exteriorDegree G < commProb G := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hppos : (0 : ℚ) < p := by linarith
  rw [exteriorDegree_elementaryAbelian hG hcard hexp (by omega), commProb_elementaryAbelian,
    div_lt_one (by positivity)]
  have hsplit : 2 * n - 1 = (n - 1) + n := by omega
  have hmul : (p : ℚ) ^ (2 * n - 1) = (p : ℚ) ^ (n - 1) * (p : ℚ) ^ n := by
    rw [hsplit, pow_add]
  have hqm1 : (2 : ℚ) ≤ (p : ℚ) ^ (n - 1) := by
    have h1 : (p : ℚ) ^ 1 ≤ (p : ℚ) ^ (n - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith [show (p : ℚ) ≤ (p : ℚ) ^ (n - 1) by simpa using h1]
  have hqn : (p : ℚ) ^ (n - 1) * 2 ≤ (p : ℚ) ^ n := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn1, pow_succ]
    exact mul_le_mul_of_nonneg_left hpq (by positivity)
  have h2qn : 2 * (p : ℚ) ^ n ≤ (p : ℚ) ^ (2 * n - 1) := by
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hqm1 (by positivity)
  linarith

/-- Counterexample at $n = 1$: `Fin 1 → Multiplicative (ZMod p)` is an elementary abelian
$p$-group of order $p^1$ satisfying $x^p = 1$, yet $d^\wedge(C_p) = 1 = d(C_p)$ so
$\neg(d^\wedge(C_p) < d(C_p))$. -/
theorem exteriorDegree_eq_commProb_fin_one_zmod (p : ℕ) [Fact p.Prime] :
    IsPGroup p (Fin 1 → Multiplicative (ZMod p)) ∧
      Nat.card (Fin 1 → Multiplicative (ZMod p)) = p ^ 1 ∧
      (∀ x : Fin 1 → Multiplicative (ZMod p), x ^ p = 1) ∧
      ¬ (exteriorDegree (Fin 1 → Multiplicative (ZMod p)) <
        commProb (Fin 1 → Multiplicative (ZMod p))) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨isPGroup_fin_zmod p 1, natCard_fin_zmod p 1, pow_prime_eq_one_fin_zmod p 1, ?_⟩
  have hext : exteriorDegree (Fin 1 → Multiplicative (ZMod p)) = 1 := by
    rw [exteriorDegree_fin_zmod (p := p) (le_refl 1)]
    norm_num
  rw [hext, commProb_elementaryAbelian]
  exact lt_irrefl 1

end ElementaryAbelianComparison

end Papers.arxiv_1303_1364
