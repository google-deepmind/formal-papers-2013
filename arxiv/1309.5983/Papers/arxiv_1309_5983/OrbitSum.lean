module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad M. A. Alghamdi and Francesco G. Russo,
   "Remarks on the tensor degree of finite groups", arXiv:1309.5983 (v1; Filomat 28 (2014),
   1929-1933), https://arxiv.org/abs/1309.5983 (DOI: 10.2298/FIL1409929A). Original paper
   copyright (c) 2013-2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_5983.Defs

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FieldSimp

/-!
# Conjugacy-Orbit Decompositions and Centralizer-Quotient Embedding into $J(G, H, K)$

Formalization of the $K$-conjugacy class-count identities of Section 1 (`main.tex`, lines 71–72)
and the orbit-sum and centralizer-quotient embedding of Section 2 (Lemma 2.1, `main.tex`, lines
112–124) from Ahmad M. A. Alghamdi and Francesco G. Russo, *"Remarks on the tensor degree of finite
groups"* (`arXiv:1309.5983v1`):

1. **$K$-conjugacy orbits and $d(H, K) = k_K(H) / |H|$**: for any normal subgroup
   $H \trianglelefteq G$ and arbitrary subgroup $K \le G$ of a finite group $G$,
   `Papers.«arxiv-1309.5983».conjActionSetoid` and `Papers.«arxiv-1309.5983».conjOrbitCount`
   ($k_K(H)$) satisfy $d(H, K) = k_K(H) / |H|$ (`relCommProb_eq_conjOrbitCount_div`), with
   specialization $d(G) = k_G(G) / |G|$ (`commProb_eq_conjOrbitCount_div`).
2. **Orbit-sum formulas for $d^\otimes(H, K)$ and $d^\wedge(H, K)$**: for normal subgroups
   $H, K \trianglelefteq G$ of a finite group $G$, both canonical quotient-indexed sums and
   `Fin (conjOrbitCount H K)`-indexed sums establish
   $d^\otimes(H, K) = \frac{1}{|H|} \sum_{i=1}^{k_K(H)} \frac{|C_K^\otimes(h_i)|}{|C_K(h_i)|}$ and
   $d^\wedge(H, K) = \frac{1}{|H|} \sum_{i=1}^{k_K(H)} \frac{|C_K^\wedge(h_i)|}{|C_K(h_i)|}$.
3. **Centralizer-quotient embedding into $J(G, H, K)$ (Lemma 2.1)**: for every
   $h \in H$, the map $k \in C_K(h) \mapsto h \otimes k \in J(G, H, K)$ is a group homomorphism
   with kernel $C_K^\otimes(h)$, inducing an isomorphism from $C_K(h) / C_K^\otimes(h)$ onto a
   subgroup of $J(G, H, K)$ and yielding $|C_K(h) : C_K^\otimes(h)| \le |J(G, H, K)|$ (proved
   without requiring $G = H K$).

## Main declarations

* `Papers.«arxiv-1309.5983».conjActionSetoid`, `Papers.«arxiv-1309.5983».conjActionSetoid_iff`,
  `Papers.«arxiv-1309.5983».conjOrbitCount`, `Papers.«arxiv-1309.5983».conjOrbitCount_def`,
  `Papers.«arxiv-1309.5983».relCommProb_eq_conjOrbitCount_div`,
  `Papers.«arxiv-1309.5983».commProb_eq_conjOrbitCount_div`.
* `Papers.«arxiv-1309.5983».relTensorDegree_eq_sum_orbit_of_rep`,
  `Papers.«arxiv-1309.5983».relTensorDegree_eq_sum_orbit`,
  `Papers.«arxiv-1309.5983».exists_bijective_conjOrbit_rep`,
  `Papers.«arxiv-1309.5983».relTensorDegree_eq_sum_fin_conjOrbitCount`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_eq_sum_orbit_of_rep`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_eq_sum_orbit`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_eq_sum_fin_conjOrbitCount`.
* `Papers.«arxiv-1309.5983».centralizerToTensorKernel`,
  `Papers.«arxiv-1309.5983».ker_centralizerToTensorKernel`,
  `Papers.«arxiv-1309.5983».quotientTensorCentralizerElemEquivRange`,
  `Papers.«arxiv-1309.5983».quotientTensorCentralizerElemEmbed`,
  `Papers.«arxiv-1309.5983».quotientTensorCentralizerElemEmbed_injective`,
  `Papers.«arxiv-1309.5983».natCard_tensorCentralizerElem_mul_index`,
  `Papers.«arxiv-1309.5983».index_tensorCentralizerElem_dvd_natCard_tensorKernel`,
  `Papers.«arxiv-1309.5983».index_tensorCentralizerElem_le_natCard_tensorKernel`,
  `Papers.«arxiv-1309.5983».natCard_tensorKernel_inv_le_ratio`,
  `Papers.«arxiv-1309.5983».lemma_two_one`.

## Source correspondence

* `main.tex` (`arXiv:1309.5983v1`):
  - Section 1, lines 71–72 (`d(H, K) = k_K(H) / |H|`, `d(G) = k_G(G) / |G|`):
    `Papers.«arxiv-1309.5983».conjActionSetoid`, `Papers.«arxiv-1309.5983».conjOrbitCount`,
    `Papers.«arxiv-1309.5983».relCommProb_eq_conjOrbitCount_div`,
    `Papers.«arxiv-1309.5983».commProb_eq_conjOrbitCount_div`.
  - Section 2, Lemma 2.1 (lines 112–124) and orbit sums in Theorem 1.2 (lines 156, 161):
    `Papers.«arxiv-1309.5983».relTensorDegree_eq_sum_orbit_of_rep`,
    `Papers.«arxiv-1309.5983».relTensorDegree_eq_sum_orbit`,
    `Papers.«arxiv-1309.5983».relTensorDegree_eq_sum_fin_conjOrbitCount`,
    `Papers.«arxiv-1309.5983».relExteriorDegree_eq_sum_orbit`,
    `Papers.«arxiv-1309.5983».relExteriorDegree_eq_sum_fin_conjOrbitCount`,
    `Papers.«arxiv-1309.5983».centralizerToTensorKernel`,
    `Papers.«arxiv-1309.5983».quotientTensorCentralizerElemEquivRange`,
    `Papers.«arxiv-1309.5983».quotientTensorCentralizerElemEmbed`,
    `Papers.«arxiv-1309.5983».index_tensorCentralizerElem_le_natCard_tensorKernel`,
    `Papers.«arxiv-1309.5983».lemma_two_one`.

## Formalization notes

* Line 71 states $d(H, K) = k_K(H) / |H|$ without requiring $H$ to be normalized by $K$;
  `relCommProb_eq_conjOrbitCount_div` makes `[H.Normal]` explicit (disproved without normality in
  `ErrataCounterexamples.lean`).
* Line 115 writes $|C_G(h_i) : C_G^\otimes(h_i)| \le |J(G, H, K)|$ in place of
  $|C_K(h_i) : C_K^\otimes(h_i)| \le |J(G, H, K)|$; `lemma_two_one` proves the repaired bound on
  $C_K(h_i) / C_K^\otimes(h_i)$ without requiring $G = H K$.
-/

public section

open scoped BigOperators commutatorElement

namespace Papers.arxiv_1309_5983

open Group

/-! ### $K$-conjugacy orbits in $H$ and orbit-sum formulas -/

section ConjugacyOrbits

variable {G : Type*} [Group G]

/-- Equivalence relation on a normal subgroup $H \trianglelefteq G$ partitioning $H$ into
$K$-conjugacy classes under left conjugation $(k, h) \mapsto k h k^{-1}$. -/
def conjActionSetoid (H K : Subgroup G) [H.Normal] : Setoid H :=
  @MulAction.orbitRel K H _ (MulAction.compHom H (K.conjActionOn H))

/-- Orbit-membership characterization of `conjActionSetoid`. -/
theorem conjActionSetoid_iff {H K : Subgroup G} [H.Normal] {h₁ h₂ : H} :
    (conjActionSetoid H K).r h₁ h₂ ↔ ∃ k : K, K.conjActionOn H k h₁ = h₂ := by
  let _ : MulAction K H := MulAction.compHom H (K.conjActionOn H)
  change h₁ ∈ MulAction.orbit K h₂ ↔ _
  rw [MulAction.mem_orbit_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k⁻¹, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k⁻¹, ?_⟩⟩
  · rw [← hk]
    change (K.conjActionOn H k⁻¹) (K.conjActionOn H k h₂) = h₂
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  · change (K.conjActionOn H k⁻¹) h₂ = h₁
    rw [← hk, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

/-- Number $k_K(H)$ of $K$-conjugacy classes partitioning a normal subgroup $H \trianglelefteq G$.
-/
noncomputable def conjOrbitCount (H K : Subgroup G) [H.Normal] : ℕ :=
  Nat.card (Quotient (conjActionSetoid H K))

/-- Definitional unfolding of `conjOrbitCount`. -/
theorem conjOrbitCount_def (H K : Subgroup G) [H.Normal] :
    conjOrbitCount H K = Nat.card (Quotient (conjActionSetoid H K)) := by
  rfl

private lemma stabilizer_conjAction_eq {H K : Subgroup G} [H.Normal] (h : H) :
    @MulAction.stabilizer K H _ (MulAction.compHom H (K.conjActionOn H)) h =
      (Subgroup.centralizer {(h : G)}).subgroupOf K := by
  let _ : MulAction K H := MulAction.compHom H (K.conjActionOn H)
  ext k
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
  change K.conjActionOn H k h = h ↔ (k : G) * (h : G) = (h : G) * (k : G)
  rw [Subtype.ext_iff, Subgroup.coe_conjActionOn_apply, mul_inv_eq_iff_eq_mul, eq_comm]

private lemma sum_eq_sum_orbit_mul_div_centralizer [Finite G] (H K : Subgroup G) [H.Normal]
    (rep : Quotient (conjActionSetoid H K) → H)
    (hrep : ∀ C, Quotient.mk (conjActionSetoid H K) (rep C) = C)
    (f : H → ℚ) (hf : ∀ (h : H) (k : K), f (K.conjActionOn H k h) = f h) :
    let _ := Fintype.ofFinite H
    let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
    ∑ h : H, f h =
      (Nat.card K : ℚ) *
        ∑ C : Quotient (conjActionSetoid H K),
          f (rep C) / (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ) := by
  intro hFinH hFinQ
  classical
  let _ : MulAction K H := MulAction.compHom H (K.conjActionOn H)
  let _ := Fintype.ofFinite K
  let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer K H
  have heq_f : ∀ C : Quotient (conjActionSetoid H K),
      ∀ q : K ⧸ MulAction.stabilizer K C.out, f (e.symm ⟨C, q⟩) = f C.out := by
    intro C q
    refine Quotient.inductionOn q fun k ↦ ?_
    change f (k • C.out) = f C.out
    exact hf C.out k
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_sigma]
  have hterm : ∀ C : Quotient (conjActionSetoid H K),
      (∑ q : K ⧸ MulAction.stabilizer K C.out, f (e.symm ⟨C, q⟩)) =
        (Nat.card K : ℚ) *
          (f (rep C) / (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ)) := by
    intro C
    have hrel : (conjActionSetoid H K).r (rep C) C.out :=
      Quotient.exact ((hrep C).trans (Quotient.out_eq C).symm)
    obtain ⟨k₀, hk₀⟩ := conjActionSetoid_iff.mp hrel
    have hf_rep : f C.out = f (rep C) := by
      rw [← hk₀]
      exact hf (rep C) k₀
    have hcent_rep :
        Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) =
          Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) := by
      rw [← hk₀]
      exact Subgroup.natCard_centralizer_conj H K (rep C) k₀
    rw [Finset.sum_congr rfl fun q _ ↦ heq_f C q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul :
        (Fintype.card (K ⧸ MulAction.stabilizer K C.out) : ℚ) *
          (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ) =
          (Nat.card K : ℚ) := by
      have hcard : Nat.card (K ⧸ MulAction.stabilizer K C.out) *
          Nat.card ↥(MulAction.stabilizer K C.out) = Nat.card K :=
        (Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer K C.out)).symm
      have hstab : Nat.card ↥(MulAction.stabilizer K C.out) =
          Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) := by
        rw [stabilizer_conjAction_eq, hcent_rep]
      rw [← hstab, ← Nat.card_eq_fintype_card]
      exact_mod_cast hcard
    have hpos : (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ) ≠ 0 :=
      (Nat.cast_pos.mpr Nat.card_pos).ne'
    calc
      (Fintype.card (K ⧸ MulAction.stabilizer K C.out) : ℚ) * f C.out
          = ((Fintype.card (K ⧸ MulAction.stabilizer K C.out) : ℚ) *
              (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ)) *
              (f (rep C) /
                (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ)) := by
            rw [hf_rep]
            field_simp [hpos]
      _ = (Nat.card K : ℚ) *
            (f (rep C) / (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ)) := by
          rw [hmul]
  calc
    ∑ x : Quotient (MulAction.orbitRel ↥K ↥H),
        ∑ y : K ⧸ MulAction.stabilizer K x.out, f (e.symm ⟨x, y⟩)
        = @Finset.sum (Quotient (conjActionSetoid H K)) ℚ _ (@Finset.univ _ hFinQ) fun C ↦
            (Nat.card K : ℚ) *
              (f (rep C) / (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ)) :=
          @Fintype.sum_equiv (Quotient (MulAction.orbitRel ↥K ↥H))
            (Quotient (conjActionSetoid H K)) ℚ
            (Quotient.fintype (MulAction.orbitRel ↥K ↥H)) hFinQ inferInstance (Equiv.refl _) _ _
            fun C ↦ hterm C
    _ = _ := (@Finset.mul_sum _ _ _ (@Finset.univ _ hFinQ) _ _).symm

private lemma rel_eq_sum_orbit_div_of_rep [Finite G] (H K : Subgroup G) [H.Normal]
    (rep : Quotient (conjActionSetoid H K) → H)
    (hrep : ∀ C, Quotient.mk (conjActionSetoid H K) (rep C) = C)
    (d : ℚ) (f : H → ℚ)
    (hdeg : let _ := Fintype.ofFinite H
      (Nat.card H : ℚ) * (Nat.card K : ℚ) * d = ∑ h : H, f h)
    (hf : ∀ (h : H) (k : K), f (K.conjActionOn H k h) = f h) :
    let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
    d =
      (∑ C : Quotient (conjActionSetoid H K),
        f (rep C) / (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ)) /
        (Nat.card H : ℚ) := by
  intro hFinQ
  let _ := Fintype.ofFinite H
  have hH : (Nat.card H : ℚ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hK : (Nat.card K : ℚ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hsum := sum_eq_sum_orbit_mul_div_centralizer H K rep hrep f hf
  dsimp only at hdeg hsum
  rw [← hdeg] at hsum
  calc
    d = ((Nat.card H : ℚ) * (Nat.card K : ℚ) * d) / ((Nat.card H : ℚ) * (Nat.card K : ℚ)) :=
        (mul_div_cancel_left₀ _ (mul_ne_zero hH hK)).symm
    _ = _ := by
        rw [hsum]
        field_simp [hH, hK]

/-- Relative commutativity degree expressed via the number of $K$-conjugacy classes partitioning
$H$: $d(H, K) = k_K(H) / |H|$ for $H \trianglelefteq G$ (without requiring $K \trianglelefteq G$).
-/
theorem relCommProb_eq_conjOrbitCount_div [Finite G] (H K : Subgroup G) [H.Normal] :
    Group.relCommProb H K = (conjOrbitCount H K : ℚ) / (Nat.card H : ℚ) := by
  classical
  let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
  have horb := rel_eq_sum_orbit_div_of_rep H K Quotient.out Quotient.out_eq
    (Group.relCommProb H K)
    (fun h : H ↦ (Nat.card ↥((Subgroup.centralizer {(h : G)}).subgroupOf K) : ℚ))
    (Group.card_mul_relCommProb_eq_sum_natCard_centralizer H K)
    fun h k ↦ by exact_mod_cast Subgroup.natCard_centralizer_conj H K h k
  dsimp only at horb
  have hdiv : ∀ C : Quotient (conjActionSetoid H K),
      (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ) /
        (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ) = 1 := fun _ ↦
    div_self (Nat.cast_pos.mpr Nat.card_pos).ne'
  simp_rw [hdiv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at horb
  rwa [conjOrbitCount_def, Nat.card_eq_fintype_card]

variable (G) in
/-- Absolute commutativity degree formula $d(G) = k_G(G) / |G|$ as the $H = K = G$ specialization
of `relCommProb_eq_conjOrbitCount_div`. -/
theorem commProb_eq_conjOrbitCount_div [Finite G] :
    commProb G = (conjOrbitCount (⊤ : Subgroup G) (⊤ : Subgroup G) : ℚ) / (Nat.card G : ℚ) := by
  rw [← Group.relCommProb_top_top_eq_commProb, relCommProb_eq_conjOrbitCount_div,
    Subgroup.card_top]

/-- Representative-independent orbit-sum formula for the relative tensor degree: for any choice of
orbit representatives `rep : Quotient (conjActionSetoid H K) → H`,
$d^\otimes(H, K) = \frac{1}{|H|} \sum_C |C_K^\otimes(\mathrm{rep}(C))| / |C_K(\mathrm{rep}(C))|$. -/
theorem relTensorDegree_eq_sum_orbit_of_rep [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal]
    (rep : Quotient (conjActionSetoid H K) → H)
    (hrep : ∀ C, Quotient.mk (conjActionSetoid H K) (rep C) = C) :
    let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
    relTensorDegree H K =
      (∑ C : Quotient (conjActionSetoid H K),
        (Nat.card ↥(H.tensorCentralizerElem K (rep C)) : ℚ) /
          (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ)) /
        (Nat.card H : ℚ) :=
  rel_eq_sum_orbit_div_of_rep H K rep hrep (relTensorDegree H K)
    (fun h : H ↦ (Nat.card ↥(H.tensorCentralizerElem K h) : ℚ))
    (card_mul_relTensorDegree_eq_sum_natCard_tensorCentralizerElem H K)
    fun h k ↦ by exact_mod_cast Subgroup.natCard_tensorCentralizerElem_conj H K h k

/-- Canonical orbit-sum formula for the relative tensor degree:
$d^\otimes(H, K) = \frac{1}{|H|} \sum_C |C_K^\otimes(C.\mathrm{out})| / |C_K(C.\mathrm{out})|$. -/
theorem relTensorDegree_eq_sum_orbit [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
    relTensorDegree H K =
      (∑ C : Quotient (conjActionSetoid H K),
        (Nat.card ↥(H.tensorCentralizerElem K C.out) : ℚ) /
          (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ)) /
        (Nat.card H : ℚ) :=
  relTensorDegree_eq_sum_orbit_of_rep H K Quotient.out Quotient.out_eq

/-- Existence of a `Fin (conjOrbitCount H K)`-indexed system of distinct $K$-conjugacy orbit
representatives in $H$. -/
theorem exists_bijective_conjOrbit_rep [Finite G] (H K : Subgroup G) [H.Normal] :
    ∃ h : Fin (conjOrbitCount H K) → H,
      Function.Bijective (fun i ↦ Quotient.mk (conjActionSetoid H K) (h i)) := by
  classical
  let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
  have hcard : Fintype.card (Quotient (conjActionSetoid H K)) = conjOrbitCount H K := by
    rw [conjOrbitCount_def, Nat.card_eq_fintype_card]
  let e : Fin (conjOrbitCount H K) ≃ Quotient (conjActionSetoid H K) :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).out, ?_⟩
  have heq : (fun i ↦ Quotient.mk (conjActionSetoid H K) (e i).out) = e :=
    funext fun i ↦ Quotient.out_eq (e i)
  rw [heq]
  exact e.bijective

/-- `Fin (conjOrbitCount H K)`-indexed orbit-sum formula
$d^\otimes(H, K) = \frac{1}{|H|} \sum_{i=1}^{k_K(H)} \frac{|C_K^\otimes(h_i)|}{|C_K(h_i)|}$ for
any bijective indexing `h : Fin (conjOrbitCount H K) → H` of the $K$-conjugacy classes in $H$. -/
theorem relTensorDegree_eq_sum_fin_conjOrbitCount [Finite G] (H K : Subgroup G)
    [H.Normal] [K.Normal] (h : Fin (conjOrbitCount H K) → H)
    (hh : Function.Bijective (fun i ↦ Quotient.mk (conjActionSetoid H K) (h i))) :
    relTensorDegree H K =
      (∑ i : Fin (conjOrbitCount H K),
        (Nat.card ↥(H.tensorCentralizerElem K (h i)) : ℚ) /
          (Nat.card ↥((Subgroup.centralizer {(h i : G)}).subgroupOf K) : ℚ)) /
        (Nat.card H : ℚ) := by
  classical
  let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
  let e := Equiv.ofBijective _ hh
  have horb := relTensorDegree_eq_sum_orbit_of_rep H K (fun C ↦ h (e.symm C))
    fun C ↦ e.apply_symm_apply C
  dsimp only at horb
  rw [horb]
  congr 1
  exact Equiv.sum_comp e.symm fun i ↦
    (Nat.card ↥(H.tensorCentralizerElem K (h i)) : ℚ) /
      (Nat.card ↥((Subgroup.centralizer {(h i : G)}).subgroupOf K) : ℚ)

/-- Representative-independent orbit-sum formula for the relative exterior degree: for any choice
of orbit representatives `rep : Quotient (conjActionSetoid H K) → H`,
$d^\wedge(H, K) = \frac{1}{|H|} \sum_C |C_K^\wedge(\mathrm{rep}(C))| / |C_K(\mathrm{rep}(C))|$. -/
theorem relExteriorDegree_eq_sum_orbit_of_rep [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal]
    (rep : Quotient (conjActionSetoid H K) → H)
    (hrep : ∀ C, Quotient.mk (conjActionSetoid H K) (rep C) = C) :
    let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
    relExteriorDegree H K =
      (∑ C : Quotient (conjActionSetoid H K),
        (Nat.card ↥(H.exteriorCentralizerElem K (rep C)) : ℚ) /
          (Nat.card ↥((Subgroup.centralizer {(rep C : G)}).subgroupOf K) : ℚ)) /
        (Nat.card H : ℚ) :=
  rel_eq_sum_orbit_div_of_rep H K rep hrep (relExteriorDegree H K)
    (fun h : H ↦ (Nat.card ↥(H.exteriorCentralizerElem K h) : ℚ))
    (card_mul_relExteriorDegree_eq_sum_natCard_exteriorCentralizerElem H K)
    fun h k ↦ by exact_mod_cast Subgroup.natCard_exteriorCentralizerElem_conj H K h k

/-- Canonical orbit-sum formula for the relative exterior degree:
$d^\wedge(H, K) = \frac{1}{|H|} \sum_C |C_K^\wedge(C.\mathrm{out})| / |C_K(C.\mathrm{out})|$. -/
theorem relExteriorDegree_eq_sum_orbit [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
    relExteriorDegree H K =
      (∑ C : Quotient (conjActionSetoid H K),
        (Nat.card ↥(H.exteriorCentralizerElem K C.out) : ℚ) /
          (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ)) /
        (Nat.card H : ℚ) :=
  relExteriorDegree_eq_sum_orbit_of_rep H K Quotient.out Quotient.out_eq

/-- `Fin (conjOrbitCount H K)`-indexed orbit-sum formula
$d^\wedge(H, K) = \frac{1}{|H|} \sum_{i=1}^{k_K(H)} \frac{|C_K^\wedge(h_i)|}{|C_K(h_i)|}$ for any
bijective indexing `h : Fin (conjOrbitCount H K) → H` of the $K$-conjugacy classes in $H$. -/
theorem relExteriorDegree_eq_sum_fin_conjOrbitCount [Finite G] (H K : Subgroup G)
    [H.Normal] [K.Normal] (h : Fin (conjOrbitCount H K) → H)
    (hh : Function.Bijective (fun i ↦ Quotient.mk (conjActionSetoid H K) (h i))) :
    relExteriorDegree H K =
      (∑ i : Fin (conjOrbitCount H K),
        (Nat.card ↥(H.exteriorCentralizerElem K (h i)) : ℚ) /
          (Nat.card ↥((Subgroup.centralizer {(h i : G)}).subgroupOf K) : ℚ)) /
        (Nat.card H : ℚ) := by
  classical
  let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
  let e := Equiv.ofBijective _ hh
  have horb := relExteriorDegree_eq_sum_orbit_of_rep H K (fun C ↦ h (e.symm C))
    fun C ↦ e.apply_symm_apply C
  dsimp only at horb
  rw [horb]
  congr 1
  exact Equiv.sum_comp e.symm fun i ↦
    (Nat.card ↥(H.exteriorCentralizerElem K (h i)) : ℚ) /
      (Nat.card ↥((Subgroup.centralizer {(h i : G)}).subgroupOf K) : ℚ)

end ConjugacyOrbits

/-! ### Centralizer-quotient embedding $C_K(h) / C_K^\otimes(h) \hookrightarrow J(G, H, K)$ -/

section CentralizerQuotientEmbedding

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]

/-- Canonical group homomorphism $C_K(h) \to_* J(G, H, K)$ sending $k \in C_K(h)$ to
$h \otimes k \in J(G, H, K)$. -/
def centralizerToTensorKernel (h : H) :
    ↥((Subgroup.centralizer {(h : G)}).subgroupOf K) →* ↥(H.tensorKernel K) where
  toFun k :=
    ⟨NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k.1,
      (Subgroup.mem_tensorKernel_tprod_iff H K).mpr
        (Subgroup.mem_centralizer_singleton_iff.mp k.2).symm⟩
  map_one' := Subtype.ext (NonabelianTensorProduct.tprod_one_right h)
  map_mul' k₁ k₂ := by
    apply Subtype.ext
    have hfix : K.conjActionOn H k₂.1 h = h := by
      apply Subtype.ext
      have hc : (k₂.1 : G) * (h : G) = (h : G) * (k₂.1 : G) :=
        Subgroup.mem_centralizer_singleton_iff.mp k₂.2
      rw [Subgroup.coe_conjActionOn_apply, hc, mul_inv_cancel_right]
    exact NonabelianTensorProduct.tprod_mul_right_of_fix k₁.1 hfix

@[simp, grind =]
theorem coe_centralizerToTensorKernel_apply (h : H)
    (k : ↥((Subgroup.centralizer {(h : G)}).subgroupOf K)) :
    (centralizerToTensorKernel H K h k :
        NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) =
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k.1 := by
  rfl

/-- The kernel of `centralizerToTensorKernel H K h` is $C_K^\otimes(h)$ viewed as a subgroup of
$C_K(h)$. -/
theorem ker_centralizerToTensorKernel (h : H) :
    (centralizerToTensorKernel H K h).ker =
      (H.tensorCentralizerElem K h).subgroupOf
        ((Subgroup.centralizer {(h : G)}).subgroupOf K) := by
  ext k
  rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one,
    coe_centralizerToTensorKernel_apply, Subgroup.mem_subgroupOf,
    Subgroup.mem_tensorCentralizerElem_iff]

/-- Normality of $C_K^\otimes(h)$ inside $C_K(h)$ as the kernel of `centralizerToTensorKernel`. -/
instance instNormalSubgroupOfTensorCentralizerElem (h : H) :
    ((H.tensorCentralizerElem K h).subgroupOf
      ((Subgroup.centralizer {(h : G)}).subgroupOf K)).Normal := by
  rw [← ker_centralizerToTensorKernel H K h]
  infer_instance

/-- First-isomorphism equivalence identifying $C_K(h) \mathbin{\!/\!} C_K^\otimes(h)$ with the
subgroup `(centralizerToTensorKernel H K h).range` of $J(G, H, K)$. -/
noncomputable def quotientTensorCentralizerElemEquivRange (h : H) :
    (↥((Subgroup.centralizer {(h : G)}).subgroupOf K) ⧸
        (H.tensorCentralizerElem K h).subgroupOf
          ((Subgroup.centralizer {(h : G)}).subgroupOf K)) ≃*
      ↥(centralizerToTensorKernel H K h).range :=
  (QuotientGroup.quotientMulEquivOfEq (ker_centralizerToTensorKernel H K h).symm).trans
    (QuotientGroup.quotientKerEquivRange (centralizerToTensorKernel H K h))

@[simp, grind =]
theorem coe_quotientTensorCentralizerElemEquivRange_mk (h : H)
    (k : ↥((Subgroup.centralizer {(h : G)}).subgroupOf K)) :
    ((quotientTensorCentralizerElemEquivRange H K h (QuotientGroup.mk k) :
        ↥(centralizerToTensorKernel H K h).range) :
        ↥(H.tensorKernel K)) =
      centralizerToTensorKernel H K h k := by
  rfl

/-- Canonical injective homomorphism from $C_K(h) \mathbin{\!/\!} C_K^\otimes(h)$ into $J(G, H, K)$
(without requiring $G = H K$). -/
noncomputable def quotientTensorCentralizerElemEmbed (h : H) :
    (↥((Subgroup.centralizer {(h : G)}).subgroupOf K) ⧸
        (H.tensorCentralizerElem K h).subgroupOf
          ((Subgroup.centralizer {(h : G)}).subgroupOf K)) →* ↥(H.tensorKernel K) :=
  (Subgroup.subtype _).comp (quotientTensorCentralizerElemEquivRange H K h).toMonoidHom

@[simp, grind =]
theorem quotientTensorCentralizerElemEmbed_mk (h : H)
    (k : ↥((Subgroup.centralizer {(h : G)}).subgroupOf K)) :
    quotientTensorCentralizerElemEmbed H K h (QuotientGroup.mk k) =
      centralizerToTensorKernel H K h k := by
  rfl

/-- Ambient non-abelian tensor evaluation of `quotientTensorCentralizerElemEmbed` on a coset
`QuotientGroup.mk k`. -/
theorem coe_quotientTensorCentralizerElemEmbed_mk (h : H)
    (k : ↥((Subgroup.centralizer {(h : G)}).subgroupOf K)) :
    (quotientTensorCentralizerElemEmbed H K h (QuotientGroup.mk k) :
        NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) =
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k.1 := by
  rfl

/-- Injectivity of `quotientTensorCentralizerElemEmbed`. -/
theorem quotientTensorCentralizerElemEmbed_injective (h : H) :
    Function.Injective (quotientTensorCentralizerElemEmbed H K h) :=
  (Subgroup.subtype_injective _).comp (quotientTensorCentralizerElemEquivRange H K h).injective

/-- Lagrange cardinality identity $|C_K^\otimes(h)| \cdot |C_K(h) : C_K^\otimes(h)| = |C_K(h)|$.
-/
theorem natCard_tensorCentralizerElem_mul_index (h : H) :
    Nat.card ↥(H.tensorCentralizerElem K h) *
        ((H.tensorCentralizerElem K h).subgroupOf
          ((Subgroup.centralizer {(h : G)}).subgroupOf K)).index =
      Nat.card ↥((Subgroup.centralizer {(h : G)}).subgroupOf K) := by
  have heq :
      Nat.card ↥((H.tensorCentralizerElem K h).subgroupOf
        ((Subgroup.centralizer {(h : G)}).subgroupOf K)) =
        Nat.card ↥(H.tensorCentralizerElem K h) :=
    Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (H.tensorCentralizerElem_le_centralizer K h)).toEquiv
  rw [← heq]
  exact ((H.tensorCentralizerElem K h).subgroupOf
    ((Subgroup.centralizer {(h : G)}).subgroupOf K)).card_mul_index

/-- Divisibility $|C_K(h) : C_K^\otimes(h)| \mid |J(G, H, K)|$ (without requiring $G = H K$). -/
theorem index_tensorCentralizerElem_dvd_natCard_tensorKernel (h : H) :
    ((H.tensorCentralizerElem K h).subgroupOf
      ((Subgroup.centralizer {(h : G)}).subgroupOf K)).index ∣
      Nat.card ↥(H.tensorKernel K) := by
  rw [Subgroup.index_eq_card,
    Nat.card_congr (quotientTensorCentralizerElemEquivRange H K h).toEquiv]
  exact Subgroup.card_subgroup_dvd_card (centralizerToTensorKernel H K h).range

/-- Repaired index bound $|C_K(h) : C_K^\otimes(h)| \le |J(G, H, K)|$ for normal subgroups
$H, K \trianglelefteq G$ of a finite group $G$ (without requiring $G = H K$). -/
theorem index_tensorCentralizerElem_le_natCard_tensorKernel [Finite G] (h : H) :
    ((H.tensorCentralizerElem K h).subgroupOf
      ((Subgroup.centralizer {(h : G)}).subgroupOf K)).index ≤
      Nat.card ↥(H.tensorKernel K) :=
  Nat.le_of_dvd Nat.card_pos (index_tensorCentralizerElem_dvd_natCard_tensorKernel H K h)

/-- Reciprocal lower bound $1 / |J(G, H, K)| \le |C_K^\otimes(h)| / |C_K(h)|$ for normal subgroups
$H, K \trianglelefteq G$ of a finite group $G$. -/
theorem natCard_tensorKernel_inv_le_ratio [Finite G] (h : H) :
    (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹ ≤
      (Nat.card ↥(H.tensorCentralizerElem K h) : ℚ) /
        (Nat.card ↥((Subgroup.centralizer {(h : G)}).subgroupOf K) : ℚ) := by
  have hmul :
      (Nat.card ↥(H.tensorCentralizerElem K h) : ℚ) *
          (((H.tensorCentralizerElem K h).subgroupOf
            ((Subgroup.centralizer {(h : G)}).subgroupOf K)).index : ℚ) =
        (Nat.card ↥((Subgroup.centralizer {(h : G)}).subgroupOf K) : ℚ) := by
    exact_mod_cast natCard_tensorCentralizerElem_mul_index H K h
  have hle :
      (((H.tensorCentralizerElem K h).subgroupOf
        ((Subgroup.centralizer {(h : G)}).subgroupOf K)).index : ℚ) ≤
        (Nat.card ↥(H.tensorKernel K) : ℚ) := by
    exact_mod_cast index_tensorCentralizerElem_le_natCard_tensorKernel H K h
  have hten_pos : (0 : ℚ) < Nat.card ↥(H.tensorCentralizerElem K h) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hcent_pos : (0 : ℚ) < Nat.card ↥((Subgroup.centralizer {(h : G)}).subgroupOf K) :=
    Nat.cast_pos.mpr Nat.card_pos
  rw [← hmul]
  calc
    (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹
        ≤ (((H.tensorCentralizerElem K h).subgroupOf
            ((Subgroup.centralizer {(h : G)}).subgroupOf K)).index : ℚ)⁻¹ := by
          gcongr
          rw [← hmul] at hcent_pos
          exact pos_of_mul_pos_right hcent_pos hten_pos.le
    _ = (Nat.card ↥(H.tensorCentralizerElem K h) : ℚ) /
          ((Nat.card ↥(H.tensorCentralizerElem K h) : ℚ) *
            (((H.tensorCentralizerElem K h).subgroupOf
              ((Subgroup.centralizer {(h : G)}).subgroupOf K)).index : ℚ)) := by
          field_simp [hten_pos.ne']

/-- Repaired orbit-sum formula, subgroup-of-$J(G, H, K)$ isomorphism, and centralizer index bound
(Lemma 2.1) for normal subgroups $H, K \trianglelefteq G$ of a finite group $G$
(proved without requiring $G = H K$). -/
theorem lemma_two_one [Finite G] :
    (let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
     relTensorDegree H K =
       (∑ C : Quotient (conjActionSetoid H K),
         (Nat.card ↥(H.tensorCentralizerElem K C.out) : ℚ) /
           (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ)) /
         (Nat.card H : ℚ)) ∧
      (∀ h : H,
        ∃ M : Subgroup ↥(H.tensorKernel K),
          Nonempty
            ((↥((Subgroup.centralizer {(h : G)}).subgroupOf K) ⧸
                (H.tensorCentralizerElem K h).subgroupOf
                  ((Subgroup.centralizer {(h : G)}).subgroupOf K)) ≃* ↥M)) ∧
      (∀ h : H,
        Function.Injective (quotientTensorCentralizerElemEmbed H K h) ∧
        ((H.tensorCentralizerElem K h).subgroupOf
          ((Subgroup.centralizer {(h : G)}).subgroupOf K)).index ≤
          Nat.card ↥(H.tensorKernel K)) :=
  ⟨relTensorDegree_eq_sum_orbit H K,
   fun h ↦ ⟨(centralizerToTensorKernel H K h).range,
     ⟨quotientTensorCentralizerElemEquivRange H K h⟩⟩,
   fun h ↦ ⟨quotientTensorCentralizerElemEmbed_injective H K h,
     index_tensorCentralizerElem_le_natCard_tensorKernel H K h⟩⟩

end CentralizerQuotientEmbedding

end Papers.arxiv_1309_5983
