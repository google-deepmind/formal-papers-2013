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

public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import Papers.arxiv_1303_1364.DegreeComparisons
public import Papers.arxiv_1303_1364.QuotientsBounds

/-!
# Extraspecial $p$-Group Tensor Degrees, Theorem 4.3(iv) Repair, and Non-Vacuity Witnesses

This module completes Section 4 of Niroomand and Russo, *On the tensor degree of finite groups*
(`arXiv:1303.1364`), together with concrete non-vacuity witnesses for Section 3, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Sharp repair of Theorem 4.3(iv) (`main.tex:323-325`): for every finite extraspecial
   $p$-group $H$ of order $p^{2m+1}$ not isomorphic to $E_1(p)$, $Q_8$, or $D_8$, we have
   $Z^\otimes(H) = Z(H) = H'$ and $H/H' \simeq C_p^{(2m)}$, yielding
   $$d^\otimes(H) = \frac{2 p^{2m} - 1}{p^{4m}}.$$
2. Universal refutation of the printed exponent in Theorem 4.3(iv) (`main.tex:324`):
   $d^\otimes(H) \ne (2 p^m - 1) / p^{4m}$ for every such group $H$, together with explicit
   counterexample witnesses on `ExtraspecialPlus 2 2` ($p = 2, m = 2, |H| = 32$) and
   `ExtraspecialPlus 3 2` ($p = 3, m = 2, |H| = 243$).
3. Non-vacuity witnesses for Proposition 3.3 (`DihedralGroup 4`) and the odd-prime intersecting
   case $Z(G) \cap [G, G] \ne 1$ of Theorem 3.4 (`TauCeti.HeisenbergGroup (ZMod 3)`).

## Source correspondence (`main.tex`)

- Theorem 4.3(iv) (`main.tex:323-325,357`): `tensorDegree_isExtraspecialPGroup`,
  `tensorDegree_isExtraspecialPGroup_ne_printed`, `extraspecialPlus_two_two_counterexample`,
  `extraspecialPlus_three_two_counterexample`.
- Proposition 3.3 (`main.tex:250-254`) non-vacuity:
  `exists_not_mem_center_and_tensorCentralizer_ne_dihedralFour`.
- Theorem 3.4 (`main.tex:266-267`) odd-prime intersecting-case non-vacuity:
  `exists_not_isMulCommutative_tensorCenter_eq_bot_center_inf_commutator_ne_bot`.
-/

public section

namespace Papers.arxiv_1303_1364

/-! ### 1. Extraspecial $p$-Groups (Theorem 4.3(iv) Repair and Counterexamples) -/

section ExtraspecialTheoremFourThreeIV

private lemma extraspecial_quotient_center_card_and_rank_pos {p m : ℕ} [Fact p.Prime]
    {H : Type*} [Group H] [Finite H] (hH : IsExtraspecialPGroup p H)
    (hcard : Nat.card H = p ^ (2 * m + 1)) :
    1 ≤ m ∧ Nat.card (H ⧸ Subgroup.center H) = p ^ (2 * m) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr1, _, hQcard, hHcard⟩ := hH.exists_rank_and_natCard
  have hexp_eq : 2 * m + 1 = 2 * r + 1 :=
    Nat.pow_right_injective hp.one_lt (hcard.symm.trans hHcard)
  have hm_eq : m = r := by omega
  subst hm_eq
  exact ⟨hr1, hQcard⟩

private lemma tensorDegree_of_mulEquiv_comm_isPGroup {p m : ℕ} [Fact p.Prime]
    {Q₁ Q₂ : Type*} [Group Q₁] [CommGroup Q₂] [Finite Q₂] (e : Q₁ ≃* Q₂)
    (hQ : IsPGroup p Q₁) (hcard : Nat.card Q₂ = p ^ m) (hexp : ∀ q : Q₁, q ^ p = 1) :
    tensorDegree Q₁ = (2 * (p : ℚ) ^ m - 1) / (p : ℚ) ^ (2 * m) := by
  rw [tensorDegree_congr e]
  refine tensorDegree_elementaryAbelian (hQ.of_surjective e.toMonoidHom e.surjective) hcard
    fun y ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← map_pow, hexp x, map_one]

private lemma tensorDegree_of_isMulCommutative_isPGroup {p m : ℕ} [Fact p.Prime]
    {Q : Type*} [Group Q] [Finite Q] (hcomm : IsMulCommutative Q) (hQ : IsPGroup p Q)
    (hcard : Nat.card Q = p ^ m) (hexp : ∀ q : Q, q ^ p = 1) :
    tensorDegree Q = (2 * (p : ℚ) ^ m - 1) / (p : ℚ) ^ (2 * m) := by
  let instG := ‹Group Q›
  let hCG : CommGroup Q := { instG with mul_comm := mul_comm' }
  let e : @MulEquiv Q Q instG.toMul hCG.toMul :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact @tensorDegree_of_mulEquiv_comm_isPGroup p m ‹Fact p.Prime› Q Q instG hCG ‹Finite Q›
    e hQ hcard hexp

/-- Sharp repair of Theorem 4.3(iv) (`main.tex:323-325`): for every finite extraspecial
$p$-group $H$ of order $p^{2m+1}$ not isomorphic to $E_1(p) = \mathrm{Heisenberg}(\mathbb{Z}/p)$,
$Q_8$, or $D_8$, its tensor degree is $d^\otimes(H) = (2 p^{2m} - 1) / p^{4m}$. -/
theorem tensorDegree_isExtraspecialPGroup {p m : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    [Finite H] (hH : IsExtraspecialPGroup p H) (hcard : Nat.card H = p ^ (2 * m + 1))
    (hne1 : IsEmpty (H ≃* TauCeti.HeisenbergGroup (ZMod p)))
    (hne2 : IsEmpty (H ≃* QuaternionGroup 2))
    (hne3 : IsEmpty (H ≃* DihedralGroup 4)) :
    tensorDegree H = (2 * (p : ℚ) ^ (2 * m) - 1) / (p : ℚ) ^ (4 * m) := by
  have ⟨_, hQcard⟩ := extraspecial_quotient_center_card_and_rank_pos hH hcard
  have hTZ : tensorCenter H = Subgroup.center H :=
    (tensorCenter_eq_center_of_isExtraspecialPGroup hH hne1 hne2 hne3).1
  rw [tensorDegree_eq_quotient_of_le_tensorCenter H (Subgroup.center H) hTZ.ge]
  have hQ_pg : IsPGroup p (H ⧸ Subgroup.center H) :=
    (isExtraspecialPGroup_iff.mp hH).1.to_quotient (Subgroup.center H)
  rw [tensorDegree_of_isMulCommutative_isPGroup hH.isMulCommutative_quotient_center hQ_pg hQcard
    hH.quotient_center_pow_prime_eq_one, show 2 * (2 * m) = 4 * m by ring]

/-- Universal refutation of the literal printed formula in Theorem 4.3(iv) (`main.tex:324`):
for every finite extraspecial $p$-group $H$ of order $p^{2m+1}$ not isomorphic to $E_1(p)$,
$Q_8$, or $D_8$, $d^\otimes(H) \ne (2 p^m - 1) / p^{4m}$. -/
theorem tensorDegree_isExtraspecialPGroup_ne_printed {p m : ℕ} [Fact p.Prime] {H : Type*}
    [Group H] [Finite H] (hH : IsExtraspecialPGroup p H) (hcard : Nat.card H = p ^ (2 * m + 1))
    (hne1 : IsEmpty (H ≃* TauCeti.HeisenbergGroup (ZMod p)))
    (hne2 : IsEmpty (H ≃* QuaternionGroup 2))
    (hne3 : IsEmpty (H ≃* DihedralGroup 4)) :
    tensorDegree H ≠ (2 * (p : ℚ) ^ m - 1) / (p : ℚ) ^ (4 * m) := by
  have hp : p.Prime := Fact.out
  have ⟨hm1, _⟩ := extraspecial_quotient_center_card_and_rank_pos hH hcard
  rw [tensorDegree_isExtraspecialPGroup hH hcard hne1 hne2 hne3]
  intro heq
  have hden : (p : ℚ) ^ (4 * m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hnum : 2 * (p : ℚ) ^ (2 * m) - 1 = 2 * (p : ℚ) ^ m - 1 :=
    (div_left_inj₀ hden).mp heq
  have hpowq : (p : ℚ) ^ (2 * m) = (p : ℚ) ^ m := by linarith
  have hpownat : p ^ (2 * m) = p ^ m := by exact_mod_cast hpowq
  have hm_eq : 2 * m = m := Nat.pow_right_injective hp.one_lt hpownat
  omega

private lemma isEmpty_mulEquiv_of_natCard_ne {G H : Type*} [Group G] [Group H]
    (h : Nat.card G ≠ Nat.card H) : IsEmpty (G ≃* H) :=
  ⟨fun e ↦ h (Nat.card_congr e.toEquiv)⟩

/-- Explicit counterexample to the printed exponent in Theorem 4.3(iv) (`main.tex:324`) at
$p = 2, m = 2$: `ExtraspecialPlus 2 2` is an extraspecial $2$-group of order $32$ not isomorphic
to $E_1(2)$, $Q_8$, or $D_8$, with $d^\otimes(2_+^{1+4}) = 31 / 256 \ne (2 \cdot 2^2 - 1)/2^8$. -/
theorem extraspecialPlus_two_two_counterexample :
    IsExtraspecialPGroup 2 (ExtraspecialPlus 2 2) ∧
      Nat.card (ExtraspecialPlus 2 2) = 2 ^ (2 * 2 + 1) ∧
      IsEmpty (ExtraspecialPlus 2 2 ≃* TauCeti.HeisenbergGroup (ZMod 2)) ∧
      IsEmpty (ExtraspecialPlus 2 2 ≃* QuaternionGroup 2) ∧
      IsEmpty (ExtraspecialPlus 2 2 ≃* DihedralGroup 4) ∧
      tensorDegree (ExtraspecialPlus 2 2) = 31 / 256 ∧
      tensorDegree (ExtraspecialPlus 2 2) ≠
        (2 * (2 : ℚ) ^ 2 - 1) / (2 : ℚ) ^ (4 * 2) := by
  have hH : IsExtraspecialPGroup 2 (ExtraspecialPlus 2 2) :=
    ExtraspecialPlus.isExtraspecialPGroup (p := 2) (by decide)
  have hcard : Nat.card (ExtraspecialPlus 2 2) = 2 ^ (2 * 2 + 1) :=
    ExtraspecialPlus.natCard_eq
  have hne1 : IsEmpty (ExtraspecialPlus 2 2 ≃* TauCeti.HeisenbergGroup (ZMod 2)) :=
    isEmpty_mulEquiv_of_natCard_ne (by
      rw [hcard, TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]; decide)
  have hne2 : IsEmpty (ExtraspecialPlus 2 2 ≃* QuaternionGroup 2) :=
    isEmpty_mulEquiv_of_natCard_ne (by rw [hcard, QuaternionGroup.nat_card]; decide)
  have hne3 : IsEmpty (ExtraspecialPlus 2 2 ≃* DihedralGroup 4) :=
    isEmpty_mulEquiv_of_natCard_ne (by rw [hcard, DihedralGroup.nat_card]; decide)
  have htd := tensorDegree_isExtraspecialPGroup hH hcard hne1 hne2 hne3
  norm_num at htd
  have hne := tensorDegree_isExtraspecialPGroup_ne_printed hH hcard hne1 hne2 hne3
  exact ⟨hH, hcard, hne1, hne2, hne3, htd, hne⟩

/-- Explicit odd-prime counterexample to the printed exponent in Theorem 4.3(iv) (`main.tex:324`)
at $p = 3, m = 2$: `ExtraspecialPlus 3 2` is an extraspecial $3$-group of order $243$ not
isomorphic to $E_1(3)$, $Q_8$, or $D_8$, with
$d^\otimes(3_+^{1+4}) = 161 / 6561 \ne (2 \cdot 3^2 - 1)/3^8$. -/
theorem extraspecialPlus_three_two_counterexample :
    IsExtraspecialPGroup 3 (ExtraspecialPlus 3 2) ∧
      Nat.card (ExtraspecialPlus 3 2) = 3 ^ (2 * 2 + 1) ∧
      IsEmpty (ExtraspecialPlus 3 2 ≃* TauCeti.HeisenbergGroup (ZMod 3)) ∧
      IsEmpty (ExtraspecialPlus 3 2 ≃* QuaternionGroup 2) ∧
      IsEmpty (ExtraspecialPlus 3 2 ≃* DihedralGroup 4) ∧
      tensorDegree (ExtraspecialPlus 3 2) = 161 / 6561 ∧
      tensorDegree (ExtraspecialPlus 3 2) ≠
        (2 * (3 : ℚ) ^ 2 - 1) / (3 : ℚ) ^ (4 * 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hH : IsExtraspecialPGroup 3 (ExtraspecialPlus 3 2) :=
    ExtraspecialPlus.isExtraspecialPGroup (p := 3) (by decide)
  have hcard : Nat.card (ExtraspecialPlus 3 2) = 3 ^ (2 * 2 + 1) :=
    ExtraspecialPlus.natCard_eq
  have hne1 : IsEmpty (ExtraspecialPlus 3 2 ≃* TauCeti.HeisenbergGroup (ZMod 3)) :=
    isEmpty_mulEquiv_of_natCard_ne (by
      rw [hcard, TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]; decide)
  have hne2 : IsEmpty (ExtraspecialPlus 3 2 ≃* QuaternionGroup 2) :=
    isEmpty_mulEquiv_of_natCard_ne (by rw [hcard, QuaternionGroup.nat_card]; decide)
  have hne3 : IsEmpty (ExtraspecialPlus 3 2 ≃* DihedralGroup 4) :=
    isEmpty_mulEquiv_of_natCard_ne (by rw [hcard, DihedralGroup.nat_card]; decide)
  have htd := tensorDegree_isExtraspecialPGroup hH hcard hne1 hne2 hne3
  norm_num at htd
  have hne := tensorDegree_isExtraspecialPGroup_ne_printed hH hcard hne1 hne2 hne3
  exact ⟨hH, hcard, hne1, hne2, hne3, htd, hne⟩

end ExtraspecialTheoremFourThreeIV

/-! ### 2. Additional Section 3 Non-Vacuity Witnesses -/

section SectionThreeWitnesses

/-- Non-vacuity witness for Proposition 3.3 (`main.tex:250-254`): in `DihedralGroup 4` ($D_8$),
the rotation $x = r_1$ is non-central and satisfies $C_{D_8}^\otimes(x) \ne C_{D_8}(x)$. -/
theorem exists_not_mem_center_and_tensorCentralizer_ne_dihedralFour :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (x : G),
      x ∉ Subgroup.center G ∧
        tensorCentralizer G x ≠ Subgroup.centralizer {x} ∧
        tensorDegree G ≤
          commProb G -
            (1 - 1 / ((Nat.card G).minFac : ℚ)) *
              (((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ) + 1) /
                (Nat.card G : ℚ)) := by
  let x : DihedralGroup 4 := DihedralGroup.r 1
  have hxZ : x ∉ Subgroup.center (DihedralGroup 4) := by
    intro hx
    have hcomm := Subgroup.mem_center_iff.mp hx (DihedralGroup.sr 0)
    revert hcomm
    decide
  have hxC : tensorCentralizer (DihedralGroup 4) x ≠ Subgroup.centralizer {x} := by
    intro heq
    have hx_mem : x ∈ Subgroup.centralizer {x} := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
    have hx_tensor : x ∈ tensorCentralizer (DihedralGroup 4) x := heq.symm ▸ hx_mem
    rw [mem_tensorCentralizer_iff] at hx_tensor
    have hiff := (tprod_eq_one_dihedral_iff (n := 3) (le_refl 3) x x).mp hx_tensor
    change 2 ∣ (1 : ZMod 4).val ∨ 2 ∣ (1 : ZMod 4).val at hiff
    revert hiff
    decide
  exact ⟨DihedralGroup 4, inferInstance, inferInstance, x, hxZ, hxC,
    tensorDegree_le_sub_of_tensorCentralizer_ne_sharp hxZ hxC⟩

/-- Non-vacuity witness for the intersecting branch $Z(G) \cap [G, G] \ne 1$ of Theorem 3.4:
`TauCeti.HeisenbergGroup (ZMod 3)` is a nonabelian group of order $27$ with
$Z^\otimes(G) = 1$, $Z(G) \cap [G, G] \ne 1$, smallest prime divisor $3$, and
$d^\otimes(G) \le 1/3$. -/
theorem exists_not_isMulCommutative_tensorCenter_eq_bot_center_inf_commutator_ne_bot :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      ¬ IsMulCommutative G ∧
        tensorCenter G = ⊥ ∧
        Subgroup.center G ⊓ commutator G ≠ ⊥ ∧
        (Nat.card G).minFac = 3 ∧
        tensorDegree G ≤ 1 / ((Nat.card G).minFac : ℚ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let H := TauCeti.HeisenbergGroup (ZMod 3)
  have hH : IsExtraspecialPGroup 3 H := isExtraspecialPGroup_heisenbergGroup_zmod
  have hnonab : ¬ IsMulCommutative H := hH.not_isMulCommutative
  have hTZ : tensorCenter H = ⊥ := tensorCenter_heisenbergGroup_zmod
  have hinter : Subgroup.center H ⊓ commutator H ≠ ⊥ := by
    obtain ⟨_, _, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hH
    rw [hZ, inf_idem]
    intro hbot
    rw [hbot, Subgroup.card_bot] at hZcard
    omega
  have hmin : (Nat.card H).minFac = 3 := by
    have hcard : Nat.card H = 3 ^ 3 := by
      rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
    rw [hcard]
    exact (by decide : Nat.Prime 3).pow_minFac (by decide)
  exact ⟨H, inferInstance, inferInstance, hnonab, hTZ, hinter, hmin,
    tensorDegree_le_inv_minFac_of_tensorCenter_eq_bot H hnonab hTZ⟩

end SectionThreeWitnesses

end Papers.arxiv_1303_1364
