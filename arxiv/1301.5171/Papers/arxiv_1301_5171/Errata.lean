module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorin Popescu, Andrei Zarojanu, "Depth of
   some special monomial ideals", arXiv:1301.5171, https://arxiv.org/abs/1301.5171. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.StanleyDepth.Basic

import PaperLib.RingTheory.StanleyDepth.DegreeTruncation
import PaperLib.RingTheory.StanleyDepth.IntervalPartition
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Counterexamples and Formalization Notes for Popescu--Zarojanu (`arXiv:1301.5171v1`)

This module proves four counterexample theorems under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) verifying local discrepancies in Popescu--Zarojanu (*Depth of
some special monomial ideals*, `arXiv:1301.5171v1`):

- `Papers.arxiv_1301_5171.erratum1_example2_C_disproof`: in Example 1.3 of the paper
  (`n = 5`, `main.tex:302–303`), the degree-3 layer `C` of `I \ J` has cardinality `10` (strictly
  containing the seven monomials listed in the paper together with `{0, 2, 4}`, `{0, 3, 4}`, and
  `{2, 3, 4}`), so `q = 10 ≠ 7` and `s = 8 ≠ q + 1`.
- `Papers.arxiv_1301_5171.erratum1_example2_intersection_cover_disproof`: in the same example
  (`main.tex:303–304`), `{0, 2, 4}`, `{0, 3, 4}`, and `{2, 3, 4}` lie in `C \ rhs`, refuting the
  displayed intersection-cover inclusion for the literal ideal `J`.
- `Papers.arxiv_1301_5171.erratum2_naive_In_disproof`: when the minimal generating set `E`
  contains a generator of degree at least `d + 2` (permitted by the theorem statement,
  `main.tex:240`), the naive definition `I_n = (B \ {f x_n})` (`main.tex:255–257`) leaves a
  degree-`d + 2` minimal generator outside `(f) + I_n + J`, so the poset of `I \ (I_n + J)`
  strictly contains `[u_f, u]`.
- `Papers.arxiv_1301_5171.erratum3_C_subset_reduction_disproof`: under the same hypothesis
  allowing generators of degree at least `d + 2`, the reduction `C ⊆ (f, B)` (`main.tex:250`)
  fails literally, and adjoining `C \ (f, B)` to `J` can drop `q` to `q' = s - 1`, violating
  `s ≠ q' + 1`.
-/

public section

namespace Papers.arxiv_1301_5171

open MvPolynomial

/-! ### Private squarefree-membership and minimal-generation helpers -/

private lemma mem_span_squarefreeMonomial_image_iff
    {σ K : Type*} [CommSemiring K] [Nontrivial K] (S : Set (Finset σ)) (w : Finset σ) :
    squarefreeMonomial K w ∈ Ideal.span ((squarefreeMonomial K) '' S) ↔ ∃ s ∈ S, s ⊆ w := by
  classical
  have hI : Ideal.span ((squarefreeMonomial K) '' S) =
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) '' (finsetExp '' S)) := by
    rw [Set.image_image]
    congr 1
    ext p
    simp [squarefreeMonomial_eq_monomial_finsetExp]
  rw [hI, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : (monomial (finsetExp w) (1 : K)).support = {finsetExp w} := by
    rw [support_monomial]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [finsetExp_le_iff, support_finsetExp, Finset.coe_subset]

private lemma minimalMonomialExponents_span_squarefreeMonomial_of_antichain
    {σ K : Type*} [CommSemiring K] [Nontrivial K] {G : Set (Finset σ)}
    (hanti : IsAntichain (· ⊆ ·) G) :
    minimalMonomialExponents (Ideal.span ((squarefreeMonomial K) '' G)) =
      (fun w : Finset σ ↦ w.sum fun i ↦ Finsupp.single i 1) '' G := by
  have hI : IsMonomialIdeal (Ideal.span ((squarefreeMonomial K) '' G)) :=
    (isSquarefreeMonomialIdeal_span_image G).isMonomialIdeal
  have hfin : (fun w : Finset σ ↦ w.sum fun i ↦ Finsupp.single i 1) '' G = finsetExp '' G := rfl
  rw [hfin]
  refine (hI.eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩).symm
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne hle
    have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg finsetExp h)
    have hsub : s₁ ⊆ s₂ := by
      rw [← Finset.coe_subset, ← support_finsetExp s₂]
      exact finsetExp_le_iff.mp hle
    exact hanti hs₁ hs₂ hsne hsub
  · rw [Set.image_image]
    congr 1
    ext p
    simp [squarefreeMonomial_eq_monomial_finsetExp]

private lemma span_squarefree_pair_lt_of_witness
    {σ K : Type*} [CommSemiring K] [Nontrivial K] {G_I G_J : Set (Finset σ)}
    (hle : ∀ t ∈ G_J, ∃ s ∈ G_I, s ⊆ t) {w₀ : Finset σ} (hw₀I : ∃ s ∈ G_I, s ⊆ w₀)
    (hw₀J : ¬ ∃ t ∈ G_J, t ⊆ w₀) :
    Ideal.span ((squarefreeMonomial K) '' G_J) <
      Ideal.span ((squarefreeMonomial K) '' G_I) := by
  refine lt_of_le_not_ge (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact (mem_span_squarefreeMonomial_image_iff G_I t).mpr (hle t ht)
  · intro hIJ
    have hmem : squarefreeMonomial K w₀ ∈ Ideal.span ((squarefreeMonomial K) '' G_J) :=
      hIJ ((mem_span_squarefreeMonomial_image_iff G_I w₀).mpr hw₀I)
    exact hw₀J ((mem_span_squarefreeMonomial_image_iff G_J w₀).mp hmem)

private lemma forall_card_ge_of_mem_span
    {σ K : Type*} [CommSemiring K] [Nontrivial K] {G : Set (Finset σ)} {k : ℕ}
    (hk : ∀ t ∈ G, k ≤ t.card) {w : Finset σ}
    (hw : squarefreeMonomial K w ∈ Ideal.span ((squarefreeMonomial K) '' G)) :
    k ≤ w.card := by
  obtain ⟨t, htG, htw⟩ := (mem_span_squarefreeMonomial_image_iff G w).mp hw
  exact le_trans (hk t htG) (Finset.card_le_card htw)

private lemma isIntervalPartition_coe_of_forall {n r : ℕ}
    {P : Finset (Finset (Fin n))} {u v : Fin r → Finset (Fin n)}
    (h1 : ∀ i : Fin r, u i ⊆ v i ∧ ∀ w : Finset (Fin n), u i ⊆ w → w ⊆ v i → w ∈ P)
    (h2 : ∀ w ∈ P, ∃ i : Fin r, (u i ⊆ w ∧ w ⊆ v i) ∧
      ∀ j : Fin r, u j ⊆ w → w ⊆ v j → j = i) :
    IsIntervalPartition (P : Set (Finset (Fin n))) u v := by
  rw [isIntervalPartition_iff]
  refine ⟨fun i ↦ ⟨(h1 i).1, fun w huw hwv ↦ (h1 i).2 w huw hwv⟩, fun w hwP ↦ ?_⟩
  obtain ⟨i, hi, huniq⟩ := h2 w hwP
  exact ⟨i, hi, fun j hj ↦ huniq j hj.1 hj.2⟩

private lemma stanleyDepth_le_two_of_zero_mem_upper_le_two
    {n : ℕ} {K : Type*} [Field K] {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    {P : Finset (Finset (Fin n))}
    (hP_eq : {w : Finset (Fin n) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J} =
      (P : Set (Finset (Fin n))))
    {a : Fin n} (ha : ({a} : Finset (Fin n)) ∈ P)
    (hbound : ∀ w ∈ P, a ∈ w → w.card ≤ 2) :
    stanleyDepth (quotientMultigradedPiece
      (submoduleMultigradedPiece (multigradedPiece K (Fin n))
        (I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)))
      (Submodule.comap
        (I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)).subtype
        (J : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)))) ≤ (2 : ℕ∞) := by
  refine stanleyDepth_monomialSubquotient_le_of_intervalPartition hJ hI fun r u v hpart ↦ ?_
  have ha_mem : ({a} : Finset (Fin n)) ∈
      {w : Finset (Fin n) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J} := by
    rw [hP_eq]
    exact ha
  obtain ⟨i, hi, _⟩ := hpart.2 {a} ha_mem
  have hvi_mem : v i ∈ P := by
    rw [← Finset.mem_coe, ← hP_eq]
    exact hpart.right_mem i
  have hvi_a : a ∈ v i := hi.2 (Finset.mem_singleton_self a)
  have hcard : (v i).card ≤ 2 := hbound (v i) hvi_mem hvi_a
  exact (iInf_le (fun j : Fin r ↦ ((v j).card : ℕ∞)) i).trans (Nat.cast_le.mpr hcard)

/-! ### Erratum 1: Omitted degree-3 monomials in Example 1.3 (`main.tex:302-303`) -/

/-- Counterexample refuting the paper's computation of `C` in Example 1.3
(`main.tex:302–303`): for `I = (X 0, X 1 * X 2, X 1 * X 3, X 1 * X 4, X 2 * X 3)` and `J`
spanned by all degree-4 squarefree monomials of `I`, the degree-3 layer `C` strictly contains
the seven monomials listed in the paper together with `{0, 2, 4}`, `{0, 3, 4}`, and
`{2, 3, 4}`, so `Set.ncard C = 10 ≠ 7` and `Set.ncard B = 8 ≠ 11 = Set.ncard C + 1`. -/
theorem erratum1_example2_C_disproof (K : Type*) [Field K] :
    let I : Ideal (MvPolynomial (Fin 5) K) :=
      Ideal.span
        { X 0
        , squarefreeMonomial K ({1, 2} : Finset (Fin 5))
        , squarefreeMonomial K ({1, 3} : Finset (Fin 5))
        , squarefreeMonomial K ({1, 4} : Finset (Fin 5))
        , squarefreeMonomial K ({2, 3} : Finset (Fin 5)) }
    let J : Ideal (MvPolynomial (Fin 5) K) :=
      Ideal.span ((squarefreeMonomial K) ''
        {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ w.card = 4})
    let B : Set (Finset (Fin 5)) :=
      {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = 2}
    let C : Set (Finset (Fin 5)) :=
      {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = 3}
    let C_paper : Set (Finset (Fin 5)) :=
      { ({0, 1, 2} : Finset (Fin 5)), {0, 1, 3}, {0, 1, 4}, {0, 2, 3},
        {1, 2, 3}, {1, 2, 4}, {1, 3, 4} }
    C_paper ⊂ C ∧
      ({0, 2, 4} : Finset (Fin 5)) ∈ C ∧
      ({0, 3, 4} : Finset (Fin 5)) ∈ C ∧
      ({2, 3, 4} : Finset (Fin 5)) ∈ C ∧
      ({0, 2, 4} : Finset (Fin 5)) ∉ C_paper ∧
      ({0, 3, 4} : Finset (Fin 5)) ∉ C_paper ∧
      ({2, 3, 4} : Finset (Fin 5)) ∉ C_paper ∧
      Set.ncard B = 8 ∧
      Set.ncard C = 10 ∧
      Set.ncard C ≠ 7 ∧
      Set.ncard B ≠ Set.ncard C + 1 := by
  intro I J B C C_paper
  let G_I : Finset (Finset (Fin 5)) := {{0}, {1, 2}, {1, 3}, {1, 4}, {2, 3}}
  have hI_eq : I = Ideal.span ((squarefreeMonomial K) '' (G_I : Set (Finset (Fin 5)))) := by
    dsimp only [I, G_I]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, squarefreeMonomial_singleton]
  have hmemI_iff (w : Finset (Fin 5)) :
      squarefreeMonomial K w ∈ I ↔ ∃ s ∈ G_I, s ⊆ w := by
    rw [hI_eq]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_I : Set (Finset (Fin 5))) w
  let G_J : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ w.card = 4
  have hJ_set : {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ w.card = 4} =
      (G_J : Set (Finset (Fin 5))) := by
    ext w
    simp [G_J, hmemI_iff]
  have hmemJ_iff (w : Finset (Fin 5)) :
      squarefreeMonomial K w ∈ J ↔ ∃ t ∈ G_J, t ⊆ w := by
    dsimp only [J]
    rw [hJ_set]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_J : Set (Finset (Fin 5))) w
  let B_fin : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J, t ⊆ w) ∧ w.card = 2
  let C_fin : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J, t ⊆ w) ∧ w.card = 3
  have hB_eq : B = (B_fin : Set (Finset (Fin 5))) := by
    ext w
    simp [B, B_fin, hmemI_iff, hmemJ_iff]
  have hC_eq : C = (C_fin : Set (Finset (Fin 5))) := by
    ext w
    simp [C, C_fin, hmemI_iff, hmemJ_iff]
  let C_paper_fin : Finset (Finset (Fin 5)) :=
    {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}}
  have hC_paper_eq : C_paper = (C_paper_fin : Set (Finset (Fin 5))) := by
    ext w
    simp [C_paper, C_paper_fin]
  have hsub : C_paper_fin ⊂ C_fin := by decide
  have hc024 : ({0, 2, 4} : Finset (Fin 5)) ∈ C_fin := by decide
  have hc034 : ({0, 3, 4} : Finset (Fin 5)) ∈ C_fin := by decide
  have hc234 : ({2, 3, 4} : Finset (Fin 5)) ∈ C_fin := by decide
  have hnp024 : ({0, 2, 4} : Finset (Fin 5)) ∉ C_paper_fin := by decide
  have hnp034 : ({0, 3, 4} : Finset (Fin 5)) ∉ C_paper_fin := by decide
  have hnp234 : ({2, 3, 4} : Finset (Fin 5)) ∉ C_paper_fin := by decide
  have hBcard : B_fin.card = 8 := by decide
  have hCcard : C_fin.card = 10 := by decide
  rw [hB_eq, hC_eq, hC_paper_eq, Set.ncard_coe_finset, Set.ncard_coe_finset, hBcard, hCcard]
  refine ⟨Finset.coe_ssubset.mpr hsub, hc024, hc034, hc234, hnp024, hnp034, hnp234,
    rfl, rfl, by omega, by omega⟩

/-!
### Erratum 2: Failure of `I_n = (B \ {f x_n})` when `E` has degree `≥ d + 2` (`main.tex:255-257`)
-/

/-- Counterexample refuting the paper's claim (`main.tex:255–257`) that `I / (I_n + J)` has
poset `[u_f, u]` (equivalently `(f) / ((f) ∩ (I_n + J))`) for `I_n = (B \ {u})` when `E`
contains a minimal generator of degree at least `d + 2`. Every hypothesis of the theorem holds on
`Fin 4` with `d = 1`, `u_f = {0}`, `E = {{1, 2, 3}}`, `J = (x_0 x_1, x_0 x_2)`, and `u = {0, 3}`,
yet `I_n = ⊥`, `{1, 2, 3} ∈ P(I \ (I_n + J))`, `{1, 2, 3} ∉ [u_f, u]`, and
`x_1 x_2 x_3 ∉ (X 0) ⊔ I_n ⊔ J`. -/
theorem erratum2_naive_In_disproof (K : Type*) [Field K] :
    let d : ℕ := 1
    let u_f : Finset (Fin 4) := {0}
    let E : Set (Finset (Fin 4)) := {({1, 2, 3} : Finset (Fin 4))}
    let I : Ideal (MvPolynomial (Fin 4) K) :=
      Ideal.span {X 0, squarefreeMonomial K ({1, 2, 3} : Finset (Fin 4))}
    let J : Ideal (MvPolynomial (Fin 4) K) :=
      Ideal.span
        { squarefreeMonomial K ({0, 1} : Finset (Fin 4))
        , squarefreeMonomial K ({0, 2} : Finset (Fin 4)) }
    let B : Set (Finset (Fin 4)) :=
      {w : Finset (Fin 4) |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = d + 1}
    let C : Set (Finset (Fin 4)) :=
      {w : Finset (Fin 4) |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = d + 2}
    let u : Finset (Fin 4) := {0, 3}
    let I_n : Ideal (MvPolynomial (Fin 4) K) := Ideal.span ((squarefreeMonomial K) '' (B \ {u}))
    0 < d ∧
      IsSquarefreeMonomialIdeal I ∧
      IsSquarefreeMonomialIdeal J ∧
      J < I ∧
      (∀ w : Finset (Fin 4), squarefreeMonomial K w ∈ J → d + 1 ≤ w.card) ∧
      u_f.card = d ∧
      u_f ∉ E ∧
      (∀ w ∈ E, d + 1 ≤ w.card) ∧
      I = Ideal.span ((squarefreeMonomial K) '' insert u_f E) ∧
      minimalMonomialExponents I =
        (fun w : Finset (Fin 4) ↦ w.sum fun i ↦ Finsupp.single i 1) '' insert u_f E ∧
      Set.ncard {w : Finset (Fin 4) | squarefreeMonomial K w ∈ I ∧ w.card = d} = 1 ∧
      u ∈ B ∧
      Set.ncard B = 1 ∧
      Set.ncard C = 1 ∧
      Set.ncard B ≠ Set.ncard C + 1 ∧
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K (Fin 4))
          (I : Submodule (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K)))
        (Submodule.comap
          (I : Submodule (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K)).subtype
          (J : Submodule (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K)))) =
        ((d + 1 : ℕ) : ℕ∞) ∧
      I_n = ⊥ ∧
      ({1, 2, 3} : Finset (Fin 4)) ∈
        {w : Finset (Fin 4) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ I_n ⊔ J} ∧
      ({1, 2, 3} : Finset (Fin 4)) ∉ {w : Finset (Fin 4) | u_f ⊆ w ∧ w ⊆ u} ∧
      {w : Finset (Fin 4) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ I_n ⊔ J} ≠
        {w : Finset (Fin 4) | u_f ⊆ w ∧ w ⊆ u} ∧
      squarefreeMonomial K ({1, 2, 3} : Finset (Fin 4)) ∉ Ideal.span {X 0} ⊔ I_n ⊔ J := by
  intro d u_f E I J B C u I_n
  let G_I : Finset (Finset (Fin 4)) := {{0}, {1, 2, 3}}
  let G_J : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}}
  have hI_eq : I = Ideal.span ((squarefreeMonomial K) '' (G_I : Set (Finset (Fin 4)))) := by
    dsimp only [I, G_I]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, squarefreeMonomial_singleton]
  have hJ_eq : J = Ideal.span ((squarefreeMonomial K) '' (G_J : Set (Finset (Fin 4)))) := by
    dsimp only [J, G_J]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  have hI_sqf : IsSquarefreeMonomialIdeal I :=
    hI_eq ▸ isSquarefreeMonomialIdeal_span_image (G_I : Set (Finset (Fin 4)))
  have hJ_sqf : IsSquarefreeMonomialIdeal J :=
    hJ_eq ▸ isSquarefreeMonomialIdeal_span_image (G_J : Set (Finset (Fin 4)))
  have hmemI_iff (w : Finset (Fin 4)) : squarefreeMonomial K w ∈ I ↔ ∃ s ∈ G_I, s ⊆ w := by
    rw [hI_eq]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_I : Set (Finset (Fin 4))) w
  have hmemJ_iff (w : Finset (Fin 4)) : squarefreeMonomial K w ∈ J ↔ ∃ t ∈ G_J, t ⊆ w := by
    rw [hJ_eq]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_J : Set (Finset (Fin 4))) w
  have hJI : J < I := by
    rw [hI_eq, hJ_eq]
    exact span_squarefree_pair_lt_of_witness (by decide) (w₀ := {0}) (by decide) (by decide)
  have hJ_deg : ∀ w : Finset (Fin 4), squarefreeMonomial K w ∈ J → d + 1 ≤ w.card := by
    intro w hw
    rw [hJ_eq] at hw
    exact forall_card_ge_of_mem_span (by decide) hw
  have hI_ins : (G_I : Set (Finset (Fin 4))) = insert u_f E := by
    ext w
    simp [G_I, u_f, E]
  have hI_min : minimalMonomialExponents I =
      (fun w : Finset (Fin 4) ↦ w.sum fun i ↦ Finsupp.single i 1) '' insert u_f E := by
    rw [hI_eq, hI_ins]
    exact minimalMonomialExponents_span_squarefreeMonomial_of_antichain (by
      intro a ha b hb hne hsub
      rw [← hI_ins, Finset.mem_coe] at ha hb
      revert a b ha hb hne hsub
      decide)
  let Deg1_fin : Finset (Finset (Fin 4)) :=
    (Finset.univ : Finset (Finset (Fin 4))).filter fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ w.card = 1
  have hDeg1_val : Deg1_fin = {{0}} := by decide
  have hDeg1 : {w : Finset (Fin 4) | squarefreeMonomial K w ∈ I ∧ w.card = d} =
      (({({0} : Finset (Fin 4))} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
    rw [← hDeg1_val]
    ext w
    simp [Deg1_fin, hmemI_iff, d]
  let B_flt : Finset (Finset (Fin 4)) :=
    (Finset.univ : Finset (Finset (Fin 4))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J, t ⊆ w) ∧ w.card = 2
  let C_flt : Finset (Finset (Fin 4)) :=
    (Finset.univ : Finset (Finset (Fin 4))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J, t ⊆ w) ∧ w.card = 3
  let P_flt : Finset (Finset (Fin 4)) :=
    (Finset.univ : Finset (Finset (Fin 4))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J, t ⊆ w)
  let B_fin : Finset (Finset (Fin 4)) := {{0, 3}}
  let C_fin : Finset (Finset (Fin 4)) := {{1, 2, 3}}
  let P_fin : Finset (Finset (Fin 4)) := {{0}, {0, 3}, {1, 2, 3}}
  have hB_flt : B_flt = B_fin := by decide
  have hC_flt : C_flt = C_fin := by decide
  have hP_flt : P_flt = P_fin := by decide
  have hB_eq : B = (B_fin : Set (Finset (Fin 4))) := by
    rw [← hB_flt]
    ext w
    simp [B, B_flt, hmemI_iff, hmemJ_iff, d]
  have hC_eq : C = (C_fin : Set (Finset (Fin 4))) := by
    rw [← hC_flt]
    ext w
    simp [C, C_flt, hmemI_iff, hmemJ_iff, d]
  have hP_eq : {w : Finset (Fin 4) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J} =
      (P_fin : Set (Finset (Fin 4))) := by
    rw [← hP_flt]
    ext w
    simp [P_flt, hmemI_iff, hmemJ_iff]
  have hB_diff : B \ {u} = ∅ := by
    rw [hB_eq]
    ext w
    simp [B_fin, u]
  have hIn_bot : I_n = ⊥ := by
    dsimp only [I_n]
    rw [hB_diff, Set.image_empty, Ideal.span_empty]
  have hsdepth :
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K (Fin 4))
          (I : Submodule (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K)))
        (Submodule.comap
          (I : Submodule (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K)).subtype
          (J : Submodule (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K)))) =
        ((d + 1 : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · exact stanleyDepth_le_two_of_zero_mem_upper_le_two hI_sqf hJ_sqf hP_eq (a := 0)
        (by decide) (by decide)
    · let u₀ : Fin 2 → Finset (Fin 4) := ![{0}, {1, 2, 3}]
      let v₀ : Fin 2 → Finset (Fin 4) := ![{0, 3}, {1, 2, 3}]
      have hpart : IsIntervalPartition
          {w : Finset (Fin 4) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J}
          u₀ v₀ := by
        rw [hP_eq]
        exact isIntervalPartition_coe_of_forall (by decide) (by decide)
      have hle := hpart.le_stanleyDepth_monomialSubquotient hJ_sqf hI_sqf
      have hv_ge : ((d + 1 : ℕ) : ℕ∞) ≤ decompStanleyDepth v₀ := by
        rw [le_decompStanleyDepth_iff]
        intro i
        fin_cases i <;> decide
      exact hv_ge.trans hle
  have h123_mem : ({1, 2, 3} : Finset (Fin 4)) ∈
      {w : Finset (Fin 4) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ I_n ⊔ J} := by
    rw [hIn_bot, bot_sup_eq]
    simp only [Set.mem_ofPred_eq, hmemI_iff, hmemJ_iff]
    decide
  have h123_not_int : ({1, 2, 3} : Finset (Fin 4)) ∉ {w : Finset (Fin 4) | u_f ⊆ w ∧ w ⊆ u} := by
    simp only [Set.mem_ofPred_eq, u_f, u]
    decide
  have hposet_ne :
      {w : Finset (Fin 4) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ I_n ⊔ J} ≠
        {w : Finset (Fin 4) | u_f ⊆ w ∧ w ⊆ u} := fun h ↦
    h123_not_int (h ▸ h123_mem)
  have h123_not_fInJ :
      squarefreeMonomial K ({1, 2, 3} : Finset (Fin 4)) ∉ Ideal.span {X 0} ⊔ I_n ⊔ J := by
    rw [hIn_bot, sup_bot_eq]
    have hsup_eq : Ideal.span ({X 0} : Set (MvPolynomial (Fin 4) K)) ⊔ J =
        Ideal.span ((squarefreeMonomial K) '' (({({0} : Finset (Fin 4)), {0, 1}, {0, 2}} :
          Finset (Finset (Fin 4))) : Set (Finset (Fin 4)))) := by
      have hf : Ideal.span ({X 0} : Set (MvPolynomial (Fin 4) K)) =
          Ideal.span ((squarefreeMonomial K) ''
            (({({0} : Finset (Fin 4))} : Finset _) : Set (Finset (Fin 4)))) := by
        simp [squarefreeMonomial_singleton]
      rw [hf, hJ_eq, ← Ideal.span_union, ← Set.image_union]
      congr 2
      ext w
      simp [G_J]
      tauto
    rw [hsup_eq, mem_span_squarefreeMonomial_image_iff]
    simp only [Finset.mem_coe]
    decide
  refine ⟨by decide, hI_sqf, hJ_sqf, hJI, hJ_deg, by decide, by decide, by decide,
    ?_, hI_min, ?_, ?_, ?_, ?_, ?_, hsdepth, hIn_bot, h123_mem, h123_not_int,
    hposet_ne, h123_not_fInJ⟩
  · rw [← hI_ins]; exact hI_eq
  · rw [hDeg1, Set.ncard_coe_finset]; decide
  · rw [hB_eq]; decide
  · rw [hB_eq, Set.ncard_coe_finset]; decide
  · rw [hC_eq, Set.ncard_coe_finset]; decide
  · rw [hB_eq, hC_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]; decide

/-! ### Erratum 3: Failure of `C ⊆ (f, B)` and `[PZ, Lemma 1.6]` reduction (`main.tex:250`) -/

/-- Counterexample refuting the proof reduction `"Also we may suppose that C ⊂ (f, B)"`
(`main.tex:250`) when `E` contains a minimal generator of degree at least `d + 2`. On `Fin 5` with
`d = 1`, `u_f = {0}`, `E = {{1, 2}, {1, 3, 4}}`, and
`J = (x_0 x_2, x_0 x_3, x_0 x_4, x_1 x_2 x_4)`:
1. All theorem hypotheses hold (`0 < d`, `J < I`, `J` generated in degree `≥ 2`, `I` minimally
   generated by `u_f` and `E`, `B = {{0, 1}, {1, 2}}` with `s = 2`, `C = {{1, 2, 3}, {1, 3, 4}}`
   with `q = 2`, `s ≠ q + 1`, and `stanleyDepth (I / J) = 2 = d + 1`).
2. `{1, 3, 4} ∈ C` does not lie in `(X 0, B)`, refuting `C ⊆ (f, B)`.
3. Removing `C \ (f, B)` by adjoining it to `J` (`J' = J ⊔ ({1, 3, 4})`) preserves
   `stanleyDepth (I / J') = 2`, yet produces `B' = B` (`s' = 2`) and `C' = {{1, 2, 3}}`
   (`q' = 1`), forcing `s' = q' + 1` and breaking `s ≠ q + 1`. -/
theorem erratum3_C_subset_reduction_disproof (K : Type*) [Field K] :
    let d : ℕ := 1
    let u_f : Finset (Fin 5) := {0}
    let E : Set (Finset (Fin 5)) := {({1, 2} : Finset (Fin 5)), {1, 3, 4}}
    let I : Ideal (MvPolynomial (Fin 5) K) :=
      Ideal.span
        { X 0
        , squarefreeMonomial K ({1, 2} : Finset (Fin 5))
        , squarefreeMonomial K ({1, 3, 4} : Finset (Fin 5)) }
    let J : Ideal (MvPolynomial (Fin 5) K) :=
      Ideal.span
        { squarefreeMonomial K ({0, 2} : Finset (Fin 5))
        , squarefreeMonomial K ({0, 3} : Finset (Fin 5))
        , squarefreeMonomial K ({0, 4} : Finset (Fin 5))
        , squarefreeMonomial K ({1, 2, 4} : Finset (Fin 5)) }
    let B : Set (Finset (Fin 5)) :=
      {w : Finset (Fin 5) |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = d + 1}
    let C : Set (Finset (Fin 5)) :=
      {w : Finset (Fin 5) |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = d + 2}
    let I_fB : Ideal (MvPolynomial (Fin 5) K) :=
      Ideal.span (insert (X 0) ((squarefreeMonomial K) '' B))
    let J' : Ideal (MvPolynomial (Fin 5) K) :=
      J ⊔ Ideal.span ((squarefreeMonomial K) ''
        {w ∈ C | squarefreeMonomial K w ∉ I_fB})
    let B' : Set (Finset (Fin 5)) :=
      {w : Finset (Fin 5) |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J' ∧ w.card = d + 1}
    let C' : Set (Finset (Fin 5)) :=
      {w : Finset (Fin 5) |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J' ∧ w.card = d + 2}
    0 < d ∧
      IsSquarefreeMonomialIdeal I ∧
      IsSquarefreeMonomialIdeal J ∧
      J < I ∧
      (∀ w : Finset (Fin 5), squarefreeMonomial K w ∈ J → d + 1 ≤ w.card) ∧
      u_f.card = d ∧
      u_f ∉ E ∧
      (∀ w ∈ E, d + 1 ≤ w.card) ∧
      I = Ideal.span ((squarefreeMonomial K) '' insert u_f E) ∧
      minimalMonomialExponents I =
        (fun w : Finset (Fin 5) ↦ w.sum fun i ↦ Finsupp.single i 1) '' insert u_f E ∧
      Set.ncard {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ w.card = d} = 1 ∧
      B = {({0, 1} : Finset (Fin 5)), {1, 2}} ∧
      Set.ncard B = 2 ∧
      C = {({1, 2, 3} : Finset (Fin 5)), {1, 3, 4}} ∧
      Set.ncard C = 2 ∧
      Set.ncard B ≠ Set.ncard C + 1 ∧
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K (Fin 5))
          (I : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)))
        (Submodule.comap
          (I : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)).subtype
          (J : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)))) =
        ((d + 1 : ℕ) : ℕ∞) ∧
      ({1, 3, 4} : Finset (Fin 5)) ∈ C ∧
      squarefreeMonomial K ({1, 3, 4} : Finset (Fin 5)) ∉ I_fB ∧
      ¬ (C ⊆ {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I_fB}) ∧
      J' = J ⊔ Ideal.span {squarefreeMonomial K ({1, 3, 4} : Finset (Fin 5))} ∧
      IsSquarefreeMonomialIdeal J' ∧
      J' < I ∧
      Set.ncard B' = 2 ∧
      Set.ncard C' = 1 ∧
      Set.ncard B' = Set.ncard C' + 1 ∧
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K (Fin 5))
          (I : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)))
        (Submodule.comap
          (I : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)).subtype
          (J' : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)))) =
        ((d + 1 : ℕ) : ℕ∞) := by
  intro d u_f E I J B C I_fB J' B' C'
  let G_I : Finset (Finset (Fin 5)) := {{0}, {1, 2}, {1, 3, 4}}
  let G_J : Finset (Finset (Fin 5)) := {{0, 2}, {0, 3}, {0, 4}, {1, 2, 4}}
  have hI_eq : I = Ideal.span ((squarefreeMonomial K) '' (G_I : Set (Finset (Fin 5)))) := by
    dsimp only [I, G_I]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, squarefreeMonomial_singleton]
  have hJ_eq : J = Ideal.span ((squarefreeMonomial K) '' (G_J : Set (Finset (Fin 5)))) := by
    dsimp only [J, G_J]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  have hI_sqf : IsSquarefreeMonomialIdeal I :=
    hI_eq ▸ isSquarefreeMonomialIdeal_span_image (G_I : Set (Finset (Fin 5)))
  have hJ_sqf : IsSquarefreeMonomialIdeal J :=
    hJ_eq ▸ isSquarefreeMonomialIdeal_span_image (G_J : Set (Finset (Fin 5)))
  have hmemI_iff (w : Finset (Fin 5)) : squarefreeMonomial K w ∈ I ↔ ∃ s ∈ G_I, s ⊆ w := by
    rw [hI_eq]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_I : Set (Finset (Fin 5))) w
  have hmemJ_iff (w : Finset (Fin 5)) : squarefreeMonomial K w ∈ J ↔ ∃ t ∈ G_J, t ⊆ w := by
    rw [hJ_eq]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_J : Set (Finset (Fin 5))) w
  have hJI : J < I := by
    rw [hI_eq, hJ_eq]
    exact span_squarefree_pair_lt_of_witness (by decide) (w₀ := {0}) (by decide) (by decide)
  have hJ_deg : ∀ w : Finset (Fin 5), squarefreeMonomial K w ∈ J → d + 1 ≤ w.card := by
    intro w hw
    rw [hJ_eq] at hw
    exact forall_card_ge_of_mem_span (by decide) hw
  have hI_ins : (G_I : Set (Finset (Fin 5))) = insert u_f E := by
    ext w
    simp [G_I, u_f, E]
  have hI_min : minimalMonomialExponents I =
      (fun w : Finset (Fin 5) ↦ w.sum fun i ↦ Finsupp.single i 1) '' insert u_f E := by
    rw [hI_eq, hI_ins]
    exact minimalMonomialExponents_span_squarefreeMonomial_of_antichain (by
      intro a ha b hb hne hsub
      rw [← hI_ins, Finset.mem_coe] at ha hb
      revert a b ha hb hne hsub
      decide)
  let Deg1_fin : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ w.card = 1
  have hDeg1_val : Deg1_fin = {{0}} := by decide
  have hDeg1 : {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ w.card = d} =
      (({({0} : Finset (Fin 5))} : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) := by
    rw [← hDeg1_val]
    ext w
    simp [Deg1_fin, hmemI_iff, d]
  let B_flt : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J, t ⊆ w) ∧ w.card = 2
  let C_flt : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J, t ⊆ w) ∧ w.card = 3
  let P_flt : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J, t ⊆ w)
  let B_fin : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}}
  let C_fin : Finset (Finset (Fin 5)) := {{1, 2, 3}, {1, 3, 4}}
  let P_fin : Finset (Finset (Fin 5)) := {{0}, {0, 1}, {1, 2}, {1, 2, 3}, {1, 3, 4}}
  have hB_flt : B_flt = B_fin := by decide
  have hC_flt : C_flt = C_fin := by decide
  have hP_flt : P_flt = P_fin := by decide
  have hB_eq : B = (B_fin : Set (Finset (Fin 5))) := by
    rw [← hB_flt]
    ext w
    simp [B, B_flt, hmemI_iff, hmemJ_iff, d]
  have hC_eq : C = (C_fin : Set (Finset (Fin 5))) := by
    rw [← hC_flt]
    ext w
    simp [C, C_flt, hmemI_iff, hmemJ_iff, d]
  have hP_eq : {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J} =
      (P_fin : Set (Finset (Fin 5))) := by
    rw [← hP_flt]
    ext w
    simp [P_flt, hmemI_iff, hmemJ_iff]
  have hsdepth :
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K (Fin 5))
          (I : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)))
        (Submodule.comap
          (I : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)).subtype
          (J : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)))) =
        ((d + 1 : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · exact stanleyDepth_le_two_of_zero_mem_upper_le_two hI_sqf hJ_sqf hP_eq (a := 0)
        (by decide) (by decide)
    · let u₀ : Fin 3 → Finset (Fin 5) := ![{0}, {1, 2}, {1, 3, 4}]
      let v₀ : Fin 3 → Finset (Fin 5) := ![{0, 1}, {1, 2, 3}, {1, 3, 4}]
      have hpart : IsIntervalPartition
          {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J}
          u₀ v₀ := by
        rw [hP_eq]
        exact isIntervalPartition_coe_of_forall (by decide) (by decide)
      have hle := hpart.le_stanleyDepth_monomialSubquotient hJ_sqf hI_sqf
      have hv_ge : ((d + 1 : ℕ) : ℕ∞) ≤ decompStanleyDepth v₀ := by
        rw [le_decompStanleyDepth_iff]
        intro i
        fin_cases i <;> decide
      exact hv_ge.trans hle
  let G_fB : Finset (Finset (Fin 5)) := {{0}, {0, 1}, {1, 2}}
  have hIfB_eq : I_fB = Ideal.span ((squarefreeMonomial K) '' (G_fB : Set (Finset (Fin 5)))) := by
    dsimp only [I_fB, G_fB]
    rw [hB_eq, ← squarefreeMonomial_singleton K (0 : Fin 5), ← Set.image_insert_eq]
    congr 2
    ext w
    simp [B_fin]
  have hmemIfB_iff (w : Finset (Fin 5)) :
      squarefreeMonomial K w ∈ I_fB ↔ ∃ s ∈ G_fB, s ⊆ w := by
    rw [hIfB_eq]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_fB : Set (Finset (Fin 5))) w
  have h134_C : ({1, 3, 4} : Finset (Fin 5)) ∈ C := by
    rw [hC_eq]
    decide
  have h134_not_IfB : squarefreeMonomial K ({1, 3, 4} : Finset (Fin 5)) ∉ I_fB := by
    rw [hmemIfB_iff]
    decide
  have hnot_sub : ¬ (C ⊆ {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I_fB}) := fun hsub ↦
    h134_not_IfB (hsub h134_C)
  let Cdiff_flt : Finset (Finset (Fin 5)) :=
    C_fin.filter fun w ↦ ¬ ∃ s ∈ G_fB, s ⊆ w
  have hCdiff_val : Cdiff_flt = {{1, 3, 4}} := by decide
  have hC_diff : {w ∈ C | squarefreeMonomial K w ∉ I_fB} = {({1, 3, 4} : Finset (Fin 5))} := by
    rw [hC_eq]
    have hset : {w : Finset (Fin 5) | w ∈ (C_fin : Set (Finset (Fin 5))) ∧
        squarefreeMonomial K w ∉ I_fB} = (Cdiff_flt : Set (Finset (Fin 5))) := by
      ext w
      simp [Cdiff_flt, hmemIfB_iff]
    rw [hset, hCdiff_val]
    simp
  have hJ'_eq_sup : J' = J ⊔ Ideal.span {squarefreeMonomial K ({1, 3, 4} : Finset (Fin 5))} := by
    dsimp only [J']
    rw [hC_diff, Set.image_singleton]
  let G_J' : Finset (Finset (Fin 5)) := insert {1, 3, 4} G_J
  have hJ'_eq : J' = Ideal.span ((squarefreeMonomial K) '' (G_J' : Set (Finset (Fin 5)))) := by
    rw [hJ'_eq_sup, hJ_eq]
    have hsp : Ideal.span {squarefreeMonomial K ({1, 3, 4} : Finset (Fin 5))} =
        Ideal.span ((squarefreeMonomial K) '' {({1, 3, 4} : Finset (Fin 5))}) := by
      simp
    rw [hsp, ← Ideal.span_union, ← Set.image_union]
    congr 2
    ext w
    simp [G_J']
  have hJ'_sqf : IsSquarefreeMonomialIdeal J' :=
    hJ'_eq ▸ isSquarefreeMonomialIdeal_span_image (G_J' : Set (Finset (Fin 5)))
  have hmemJ'_iff (w : Finset (Fin 5)) :
      squarefreeMonomial K w ∈ J' ↔ ∃ t ∈ G_J', t ⊆ w := by
    rw [hJ'_eq]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_J' : Set (Finset (Fin 5))) w
  have hJ'I : J' < I := by
    rw [hI_eq, hJ'_eq]
    exact span_squarefree_pair_lt_of_witness (by decide) (w₀ := {0}) (by decide) (by decide)
  let B'_flt : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J', t ⊆ w) ∧ w.card = 2
  let C'_flt : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J', t ⊆ w) ∧ w.card = 3
  let P'_flt : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter
      fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J', t ⊆ w)
  let B'_fin : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}}
  let C'_fin : Finset (Finset (Fin 5)) := {{1, 2, 3}}
  let P'_fin : Finset (Finset (Fin 5)) := {{0}, {0, 1}, {1, 2}, {1, 2, 3}}
  have hB'_flt : B'_flt = B'_fin := by decide
  have hC'_flt : C'_flt = C'_fin := by decide
  have hP'_flt : P'_flt = P'_fin := by decide
  have hB'_eq : B' = (B'_fin : Set (Finset (Fin 5))) := by
    rw [← hB'_flt]
    ext w
    simp [B', B'_flt, hmemI_iff, hmemJ'_iff, d]
  have hC'_eq : C' = (C'_fin : Set (Finset (Fin 5))) := by
    rw [← hC'_flt]
    ext w
    simp [C', C'_flt, hmemI_iff, hmemJ'_iff, d]
  have hP'_eq :
      {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J'} =
        (P'_fin : Set (Finset (Fin 5))) := by
    rw [← hP'_flt]
    ext w
    simp [P'_flt, hmemI_iff, hmemJ'_iff]
  have hsdepth' :
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K (Fin 5))
          (I : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)))
        (Submodule.comap
          (I : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)).subtype
          (J' : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K)))) =
        ((d + 1 : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · exact stanleyDepth_le_two_of_zero_mem_upper_le_two hI_sqf hJ'_sqf hP'_eq (a := 0)
        (by decide) (by decide)
    · let u₀ : Fin 2 → Finset (Fin 5) := ![{0}, {1, 2}]
      let v₀ : Fin 2 → Finset (Fin 5) := ![{0, 1}, {1, 2, 3}]
      have hpart : IsIntervalPartition
          {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J'}
          u₀ v₀ := by
        rw [hP'_eq]
        exact isIntervalPartition_coe_of_forall (by decide) (by decide)
      have hle := hpart.le_stanleyDepth_monomialSubquotient hJ'_sqf hI_sqf
      have hv_ge : ((d + 1 : ℕ) : ℕ∞) ≤ decompStanleyDepth v₀ := by
        rw [le_decompStanleyDepth_iff]
        intro i
        fin_cases i <;> decide
      exact hv_ge.trans hle
  refine ⟨by decide, hI_sqf, hJ_sqf, hJI, hJ_deg, by decide, by decide, by decide,
    ?_, hI_min, ?_, ?_, ?_, ?_, ?_, ?_, hsdepth, h134_C, h134_not_IfB, hnot_sub,
    hJ'_eq_sup, hJ'_sqf, hJ'I, ?_, ?_, ?_, hsdepth'⟩
  · rw [← hI_ins]; exact hI_eq
  · rw [hDeg1, Set.ncard_coe_finset]; decide
  · rw [hB_eq]; ext w; simp [B_fin]
  · rw [hB_eq, Set.ncard_coe_finset]; decide
  · rw [hC_eq]; ext w; simp [C_fin]
  · rw [hC_eq, Set.ncard_coe_finset]; decide
  · rw [hB_eq, hC_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]; decide
  · rw [hB'_eq, Set.ncard_coe_finset]; decide
  · rw [hC'_eq, Set.ncard_coe_finset]; decide
  · rw [hB'_eq, hC'_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]; decide

/-- Counterexample refuting the displayed intersection-cover inclusion of Example 1.3
(`main.tex:303–304`) for literal `J`: the degree-3 elements `{0, 2, 4}`, `{0, 3, 4}`, and
`{2, 3, 4}` lie in `C \ rhs`, so `¬ (C ⊆ rhs)`. -/
theorem erratum1_example2_intersection_cover_disproof (K : Type*) [Field K] :
    let S := MvPolynomial (Fin 5) K
    let E : Set (Finset (Fin 5)) := {{1, 2}, {1, 3}, {1, 4}, {2, 3}}
    let I : Ideal S := Ideal.span ((squarefreeMonomial K) '' insert {0} E)
    let J : Ideal S :=
      Ideal.span ((squarefreeMonomial K) ''
        {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ w.card = 4})
    let C : Set (Finset (Fin 5)) :=
      {w | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = 3}
    let rhs : Set (Finset (Fin 5)) :=
      {w ∈ C |
        (∃ a ∈ E, squarefreeMonomial K w ∈
          Ideal.span {X (0 : Fin 5)} ⊓ Ideal.span {squarefreeMonomial K a}) ∨
        (∃ a ∈ E, ∃ a' ∈ E, a ≠ a' ∧ squarefreeMonomial K w ∈
          Ideal.span {squarefreeMonomial K a} ⊓ Ideal.span {squarefreeMonomial K a'})}
    ({0, 2, 4} : Finset (Fin 5)) ∈ C \ rhs ∧
      ({0, 3, 4} : Finset (Fin 5)) ∈ C \ rhs ∧
      ({2, 3, 4} : Finset (Fin 5)) ∈ C \ rhs ∧
      ¬ (C ⊆ rhs) := by
  intro S E I J C rhs
  let E_fin : Finset (Finset (Fin 5)) := {{1, 2}, {1, 3}, {1, 4}, {2, 3}}
  let G_I : Finset (Finset (Fin 5)) := insert {0} E_fin
  have hE_eq : E = (E_fin : Set (Finset (Fin 5))) := by ext a; simp [E, E_fin]
  have hI_eq : I = Ideal.span ((squarefreeMonomial K) '' (G_I : Set (Finset (Fin 5)))) := by
    change Ideal.span ((squarefreeMonomial K) '' insert {0} E) = _
    rw [hE_eq, ← Finset.coe_insert]
  have hmemI_iff (w : Finset (Fin 5)) : squarefreeMonomial K w ∈ I ↔ ∃ s ∈ G_I, s ⊆ w := by
    rw [hI_eq]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_I : Set (Finset (Fin 5))) w
  let G_J : Finset (Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).filter fun w ↦ (∃ s ∈ G_I, s ⊆ w) ∧ w.card = 4
  have hmemJ_iff (w : Finset (Fin 5)) : squarefreeMonomial K w ∈ J ↔ ∃ t ∈ G_J, t ⊆ w := by
    have hJ_set : {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ w.card = 4} =
        (G_J : Set (Finset (Fin 5))) := by ext w; simp [G_J, hmemI_iff]
    change squarefreeMonomial K w ∈
      Ideal.span ((squarefreeMonomial K) ''
        {w : Finset (Fin 5) | squarefreeMonomial K w ∈ I ∧ w.card = 4}) ↔ _
    rw [hJ_set]
    simpa [Finset.mem_coe] using
      mem_span_squarefreeMonomial_image_iff (G_J : Set (Finset (Fin 5))) w
  have hmem_sing (a w : Finset (Fin 5)) :
      squarefreeMonomial K w ∈ Ideal.span {squarefreeMonomial K a} ↔ a ⊆ w := by
    simpa using mem_span_squarefreeMonomial_image_iff ({a} : Set (Finset (Fin 5))) w
  have hmem_X0 (w : Finset (Fin 5)) :
      squarefreeMonomial K w ∈ Ideal.span {X (0 : Fin 5)} ↔ ({0} : Finset (Fin 5)) ⊆ w := by
    rw [← squarefreeMonomial_singleton]
    exact hmem_sing {0} w
  have hdiff_mem : ∀ w : Finset (Fin 5),
      ((∃ s ∈ G_I, s ⊆ w) ∧ ¬ (∃ t ∈ G_J, t ⊆ w) ∧ w.card = 3) →
      ¬ ((∃ a ∈ E_fin, ({0} : Finset (Fin 5)) ⊆ w ∧ a ⊆ w) ∨
        (∃ a ∈ E_fin, ∃ a' ∈ E_fin, a ≠ a' ∧ a ⊆ w ∧ a' ⊆ w)) →
      w ∈ C \ rhs := by
    intro w h1 h2
    have hwC : w ∈ C := by
      simp only [C, Set.mem_ofPred_eq, hmemI_iff, hmemJ_iff]
      exact h1
    refine ⟨hwC, fun hwR ↦ h2 ?_⟩
    simp only [rhs, Set.mem_sep_iff, Ideal.mem_inf, hmem_X0, hmem_sing, hE_eq, Finset.mem_coe]
      at hwR
    exact hwR.2
  have h024 : ({0, 2, 4} : Finset (Fin 5)) ∈ C \ rhs := hdiff_mem _ (by decide) (by decide)
  have h034 : ({0, 3, 4} : Finset (Fin 5)) ∈ C \ rhs := hdiff_mem _ (by decide) (by decide)
  have h234 : ({2, 3, 4} : Finset (Fin 5)) ∈ C \ rhs := hdiff_mem _ (by decide) (by decide)
  exact ⟨h024, h034, h234, fun hsub ↦ h024.2 (hsub h024.1)⟩

end Papers.arxiv_1301_5171
