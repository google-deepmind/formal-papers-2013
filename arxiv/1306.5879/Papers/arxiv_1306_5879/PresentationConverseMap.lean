module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v2), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_1306_5879.ExpandingMaps

import Mathlib.Tactic

/-!
# Converse Realization Helpers: Translated Partition and Symbolic Coding

This module constructs the disjointly translated Markov subintervals and expanding map
`conversePsi` for a `TypeSigmaExpandingMap B`, together with the symbolic coding lemmas linking
orbits of `conversePsi` to cylinder intervals `g.wordInterval` (`H.tex`, Section 2, line 205), in
Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.converseOffset`, `Papers.arxiv_1306_5879.converseOffset_disjoint`:
  translation offsets separating base intervals $I(a)$ along $\mathbb{R}$.
* `Papers.arxiv_1306_5879.converseLeft`, `Papers.arxiv_1306_5879.converseRight`,
  `Papers.arxiv_1306_5879.conversePsi`: translated subinterval endpoints and piecewise expanding
  map $\psi$.
* `Papers.arxiv_1306_5879.seqWord`, `Papers.arxiv_1306_5879.orbit_iff_seq`,
  `Papers.arxiv_1306_5879.exists_orbit_of_seq`,
  `Papers.arxiv_1306_5879.wordInvBranch_conversePsi`: symbolic coding between orbits of $\psi$
  and contracting inverse branches of `g`.

## Source correspondence

* Section 2, Part 1 (`H.tex`, line 205): embedding `{I(a, b) | (a, b) ∈ B}` as a Markov
  partition on an abstract real line.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function Metric Set Topology
open scoped NNReal

section OffsetAndSeparation

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

/-- Canonical bijection `Fin B.card ≃ B`. -/
noncomputable def converseEquiv (B : Finset (A × A)) : Fin B.card ≃ B :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm

/-- Translation offset placing `g.baseInterval a` into `[idx a * (L + 1), idx a * (L + 1) + L]`
so distinct base intervals lie at distance `≥ 1` along `ℝ`. -/
noncomputable def converseOffset (g : TypeSigmaExpandingMap B) (a : A) : ℝ :=
  ((Fintype.equivFin A a : ℕ) : ℝ) * (g.maxBaseLength + 1) - g.baseLeft a

lemma converseOffset_disjoint (g : TypeSigmaExpandingMap B) {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    Disjoint ((fun x ↦ x + converseOffset g a₁) '' g.baseInterval a₁)
      ((fun x ↦ x + converseOffset g a₂) '' g.baseInterval a₂) := by
  let k₁ : ℕ := Fintype.equivFin A a₁
  let k₂ : ℕ := Fintype.equivFin A a₂
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hne ((Fintype.equivFin A).injective (Fin.ext h))
  have hsub : ∀ a : A, ∀ y ∈ (fun x ↦ x + converseOffset g a) '' g.baseInterval a,
      ((Fintype.equivFin A a : ℕ) : ℝ) * (g.maxBaseLength + 1) ≤ y ∧
        y ≤ ((Fintype.equivFin A a : ℕ) : ℝ) * (g.maxBaseLength + 1) + g.maxBaseLength := by
    rintro a _ ⟨x, hx, rfl⟩
    rw [TypeSigmaExpandingMap.mem_baseInterval_iff] at hx
    have hlen := g.baseLength_le_maxBaseLength a
    rw [TypeSigmaExpandingMap.baseLength_def] at hlen
    dsimp [converseOffset]
    exact ⟨by linarith, by linarith⟩
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  have hb₁ := hsub a₁ y hy₁
  have hb₂ := hsub a₂ y hy₂
  have hM : 0 < g.maxBaseLength + 1 := by linarith [g.maxBaseLength_pos]
  rcases hk_ne.lt_or_gt with hlt | hgt
  · have hle : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : ((k₁ : ℝ) + 1) * (g.maxBaseLength + 1) ≤ (k₂ : ℝ) * (g.maxBaseLength + 1) :=
      mul_le_mul_of_nonneg_right hle hM.le
    linarith [hb₁.2, hb₂.1]
  · have hle : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have : ((k₂ : ℝ) + 1) * (g.maxBaseLength + 1) ≤ (k₁ : ℝ) * (g.maxBaseLength + 1) :=
      mul_le_mul_of_nonneg_right hle hM.le
    linarith [hb₂.2, hb₁.1]

/-- Minimum gap between distinct translated subintervals `I(e) + offset(e.1)`. -/
noncomputable def pairMinSep (g : TypeSigmaExpandingMap B) : ℝ :=
  if h : ∃ p : B × B, p.1 ≠ p.2 then
    Finset.inf' (Finset.univ.filter fun p : B × B ↦ p.1 ≠ p.2)
      (by rcases h with ⟨p, hp⟩; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
      fun p ↦ max (g.subLeft p.1 + converseOffset g p.1.1.1 -
          (g.subRight p.2 + converseOffset g p.2.1.1))
        (g.subLeft p.2 + converseOffset g p.2.1.1 -
          (g.subRight p.1 + converseOffset g p.1.1.1))
  else 1

lemma pairMinSep_pos (g : TypeSigmaExpandingMap B) : 0 < pairMinSep g := by
  unfold pairMinSep; split_ifs with h
  · rw [Finset.lt_inf'_iff]; intro p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hdisj : Disjoint
        (Icc (g.subLeft p.1 + converseOffset g p.1.1.1)
          (g.subRight p.1 + converseOffset g p.1.1.1))
        (Icc (g.subLeft p.2 + converseOffset g p.2.1.1)
          (g.subRight p.2 + converseOffset g p.2.1.1)) := by
      by_cases ha : p.1.1.1 = p.2.1.1
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        have h1 : x - converseOffset g p.1.1.1 ∈ g.subInterval p.1 :=
          ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
        have h2 : x - converseOffset g p.1.1.1 ∈ g.subInterval p.2 := by
          rw [ha]; exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
        exact Set.disjoint_left.mp (g.pairwise_disjoint_sub hpne ha) h1 h2
      · refine (converseOffset_disjoint g ha).mono ?_ ?_
        · rintro x ⟨hx1, hx2⟩
          exact ⟨x - converseOffset g p.1.1.1,
            g.sub_subset_base p.1 ⟨by linarith, by linarith⟩, by ring⟩
        · rintro x ⟨hx1, hx2⟩
          exact ⟨x - converseOffset g p.2.1.1,
            g.sub_subset_base p.2 ⟨by linarith, by linarith⟩, by ring⟩
    by_contra hle; push Not at hle
    have h1 : g.subLeft p.1 + converseOffset g p.1.1.1 ≤
        g.subRight p.2 + converseOffset g p.2.1.1 := by
      linarith [le_max_left (g.subLeft p.1 + converseOffset g p.1.1.1 -
          (g.subRight p.2 + converseOffset g p.2.1.1))
        (g.subLeft p.2 + converseOffset g p.2.1.1 -
          (g.subRight p.1 + converseOffset g p.1.1.1))]
    have h2 : g.subLeft p.2 + converseOffset g p.2.1.1 ≤
        g.subRight p.1 + converseOffset g p.1.1.1 := by
      linarith [le_max_right (g.subLeft p.1 + converseOffset g p.1.1.1 -
          (g.subRight p.2 + converseOffset g p.2.1.1))
        (g.subLeft p.2 + converseOffset g p.2.1.1 -
          (g.subRight p.1 + converseOffset g p.1.1.1))]
    exact Set.disjoint_left.mp hdisj
      ⟨le_max_left _ _, max_le (by linarith [g.lt_sub p.1]) h2⟩
      ⟨le_max_right _ _, max_le h1 (by linarith [g.lt_sub p.2])⟩
  · norm_num

lemma pairMinSep_le (g : TypeSigmaExpandingMap B) {e₁ e₂ : B} (hne : e₁ ≠ e₂) :
    pairMinSep g ≤ max (g.subLeft e₁ + converseOffset g e₁.1.1 -
        (g.subRight e₂ + converseOffset g e₂.1.1))
      (g.subLeft e₂ + converseOffset g e₂.1.1 -
        (g.subRight e₁ + converseOffset g e₁.1.1)) := by
  have h : ∃ p : B × B, p.1 ≠ p.2 := ⟨(e₁, e₂), hne⟩
  unfold pairMinSep; rw [dite_eq_left h]
  exact Finset.inf'_le (f := fun p : B × B ↦ max (g.subLeft p.1 + converseOffset g p.1.1.1 -
      (g.subRight p.2 + converseOffset g p.2.1.1))
    (g.subLeft p.2 + converseOffset g p.2.1.1 -
      (g.subRight p.1 + converseOffset g p.1.1.1)))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (e₁, e₂), hne⟩)

/-- Isolating open neighborhood around the translated subinterval `I(e) + offset(e.1)`. -/
noncomputable def branchOpenNbhd (g : TypeSigmaExpandingMap B) (e : B) : Set ℝ :=
  Ioo (g.subLeft e + converseOffset g e.1.1 - pairMinSep g / 3)
    (g.subRight e + converseOffset g e.1.1 + pairMinSep g / 3) ∩
    (fun x ↦ x - converseOffset g e.1.1) ⁻¹' g.branchNbhd e

lemma isOpen_branchOpenNbhd (g : TypeSigmaExpandingMap B) (e : B) :
    IsOpen (branchOpenNbhd g e) :=
  isOpen_Ioo.inter ((g.isOpen_branchNbhd e).preimage (continuous_id.sub continuous_const))

lemma disjoint_branchOpenNbhd (g : TypeSigmaExpandingMap B) {e₁ e₂ : B} (hne : e₁ ≠ e₂) :
    Disjoint (branchOpenNbhd g e₁) (branchOpenNbhd g e₂) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hsep := pairMinSep_le g hne
  have hpos := pairMinSep_pos g
  rcases le_max_iff.mp hsep with h12 | h21
  · linarith [hx₁.1.1, hx₂.1.2]
  · linarith [hx₂.1.1, hx₁.1.2]

lemma exists_two_outgoing_at_maxBaseLength (g : TypeSigmaExpandingMap B) [Nonempty A]
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e)) :
    ∃ aMax : A, ∃ e₁ e₂ : B, e₁ ≠ e₂ ∧ e₁.1.1 = aMax ∧ e₂.1.1 = aMax := by
  obtain ⟨aMax, -, haMax⟩ := Finset.exists_max_image (Finset.univ : Finset A) g.baseLength
    Finset.univ_nonempty
  have hne_out : (Finset.univ.filter fun e : B ↦ e.1.1 = aMax).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hU : (⋃ (e : B) (_ : e.1.1 = aMax), g.subInterval e) = ∅ := by
      ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
      intro e he _; exact Finset.eq_empty_iff_forall_notMem.mp hemp e
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have hch := hcov aMax
    rw [hU, convexHull_empty] at hch
    have hL : g.baseLeft aMax ∈ g.baseInterval aMax := by
      rw [TypeSigmaExpandingMap.mem_baseInterval_iff]; exact ⟨le_rfl, (g.lt_base aMax).le⟩
    rw [hch] at hL; exact hL
  by_contra hno; push Not at hno
  obtain ⟨e₀, he₀_mem⟩ := hne_out
  have he₀_fst : e₀.1.1 = aMax := (Finset.mem_filter.mp he₀_mem).2
  have hU : (⋃ (e : B) (_ : e.1.1 = aMax), g.subInterval e) = g.subInterval e₀ := by
    ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨e, he, hxe⟩
      have heq : e = e₀ := by
        by_contra hne; exact hno aMax e₀ e (Ne.symm hne) he₀_fst he
      exact heq ▸ hxe
    · intro hx; exact ⟨e₀, he₀_fst, hx⟩
  have hIcc : g.baseInterval aMax = g.subInterval e₀ := by
    rw [hcov aMax, hU, TypeSigmaExpandingMap.subInterval_def, (convex_Icc _ _).convexHull_eq]
  have hlen_sub : g.subRight e₀ - g.subLeft e₀ = g.baseLength aMax := by
    rw [TypeSigmaExpandingMap.baseInterval_def, TypeSigmaExpandingMap.subInterval_def] at hIcc
    rcases (Icc_eq_Icc_iff (g.lt_base aMax).le).mp hIcc with ⟨hL, hR⟩
    rw [TypeSigmaExpandingMap.baseLength_def, hL, hR]
  have hlen_b : g.minExpansion * g.baseLength aMax ≤ g.baseLength e₀.1.2 := by
    have hmvt : g.minExpansion * (g.subRight e₀ - g.subLeft e₀) ≤
        |g.branch e₀ (g.subRight e₀) - g.branch e₀ (g.subLeft e₀)| := by
      let f := g.branch e₀
      have hdiff : ∀ t ∈ Ioo (g.subLeft e₀) (g.subRight e₀), DifferentiableAt ℝ f t :=
        fun t ht ↦ g.differentiableAt_branch e₀ (Ioo_subset_Icc_self ht)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (deriv f) (g.lt_sub e₀)
        (g.continuousOn_branch e₀) fun t ht ↦ (hdiff t ht).hasDerivAt
      have hderiv_c := g.minExpansion_le_abs_deriv_branch e₀ (Ioo_subset_Icc_self hc)
      have hlen_pos : 0 < g.subRight e₀ - g.subLeft e₀ := sub_pos.mpr (g.lt_sub e₀)
      have h_eq : |f (g.subRight e₀) - f (g.subLeft e₀)| =
          |deriv f c| * (g.subRight e₀ - g.subLeft e₀) := by
        rw [← abs_of_pos hlen_pos, ← abs_mul, hmv, div_mul_cancel₀ _ hlen_pos.ne']
      rw [h_eq]; exact mul_le_mul_of_nonneg_right hderiv_c hlen_pos.le
    have hImg : |g.branch e₀ (g.subRight e₀) - g.branch e₀ (g.subLeft e₀)| =
        g.baseLength e₀.1.2 := by
      have hle : g.subLeft e₀ ≤ g.subRight e₀ := (g.lt_sub e₀).le
      rcases g.strictMonoOn_or_strictAntiOn_branch e₀ with hm | ha
      · have heq := (g.continuousOn_branch e₀).image_Icc_of_monotoneOn hle hm.monotoneOn
        have hI : Icc (g.branch e₀ (g.subLeft e₀)) (g.branch e₀ (g.subRight e₀)) =
            Icc (g.baseLeft e₀.1.2) (g.baseRight e₀.1.2) := by
          rw [← heq]; exact g.image_branch e₀
        rcases (Icc_eq_Icc_iff (hm (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
          (g.lt_sub e₀)).le).mp hI with ⟨hL, hR⟩
        rw [TypeSigmaExpandingMap.baseLength_def, ← hL, ← hR, abs_of_pos (sub_pos.mpr
          (hm (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) (g.lt_sub e₀)))]
      · have heq := (g.continuousOn_branch e₀).image_Icc_of_antitoneOn hle ha.antitoneOn
        have hI : Icc (g.branch e₀ (g.subRight e₀)) (g.branch e₀ (g.subLeft e₀)) =
            Icc (g.baseLeft e₀.1.2) (g.baseRight e₀.1.2) := by
          rw [← heq]; exact g.image_branch e₀
        rcases (Icc_eq_Icc_iff (ha (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
          (g.lt_sub e₀)).le).mp hI with ⟨hL, hR⟩
        rw [TypeSigmaExpandingMap.baseLength_def, ← hL, ← hR, abs_sub_comm, abs_of_pos
          (sub_pos.mpr (ha (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) (g.lt_sub e₀)))]
    rw [hlen_sub, hImg] at hmvt; exact hmvt
  have hlt : g.baseLength aMax < g.minExpansion * g.baseLength aMax :=
    lt_mul_left (g.baseLength_pos aMax) g.one_lt_minExpansion
  linarith [haMax e₀.1.2 (Finset.mem_univ _)]

/-- Left endpoint of the `i`-th translated Markov subinterval. -/
noncomputable def converseLeft (g : TypeSigmaExpandingMap B) (i : Fin B.card) : ℝ :=
  g.subLeft (converseEquiv B i) + converseOffset g (converseEquiv B i).1.1

lemma converseLeft_def (g : TypeSigmaExpandingMap B) (i : Fin B.card) :
    converseLeft g i =
      g.subLeft (converseEquiv B i) + converseOffset g (converseEquiv B i).1.1 := rfl

/-- Right endpoint of the `i`-th translated Markov subinterval. -/
noncomputable def converseRight (g : TypeSigmaExpandingMap B) (i : Fin B.card) : ℝ :=
  g.subRight (converseEquiv B i) + converseOffset g (converseEquiv B i).1.1

lemma converseRight_def (g : TypeSigmaExpandingMap B) (i : Fin B.card) :
    converseRight g i =
      g.subRight (converseEquiv B i) + converseOffset g (converseEquiv B i).1.1 := rfl

/-- Piecewise expanding map gluing `g.branch e` onto the disjointly embedded neighborhoods
`branchOpenNbhd g e`. -/
noncomputable def conversePsi (g : TypeSigmaExpandingMap B) (x : ℝ) : ℝ := by
  classical
  exact if hx : ∃ i : Fin B.card, x ∈ branchOpenNbhd g (converseEquiv B i) then
    let i := Classical.choose hx
    g.branch (converseEquiv B i) (x - converseOffset g (converseEquiv B i).1.1) +
      converseOffset g (converseEquiv B i).1.2
  else 0

lemma conversePsi_eq (g : TypeSigmaExpandingMap B) (i : Fin B.card) {x : ℝ}
    (hx : x ∈ branchOpenNbhd g (converseEquiv B i)) :
    conversePsi g x = g.branch (converseEquiv B i)
      (x - converseOffset g (converseEquiv B i).1.1) +
      converseOffset g (converseEquiv B i).1.2 := by
  classical
  have hex : ∃ j : Fin B.card, x ∈ branchOpenNbhd g (converseEquiv B j) := ⟨i, hx⟩
  have hj_mem := Classical.choose_spec hex
  have hij : Classical.choose hex = i := by
    by_contra hne
    exact Set.disjoint_left.mp
      (disjoint_branchOpenNbhd g fun heq ↦ hne ((converseEquiv B).injective heq)) hj_mem hx
  unfold conversePsi; rw [dite_eq_left hex]; dsimp only; rw [hij]

lemma converseIcc_subset_nbhd (g : TypeSigmaExpandingMap B) (i : Fin B.card) :
    Icc (converseLeft g i) (converseRight g i) ⊆ branchOpenNbhd g (converseEquiv B i) := by
  intro x hx
  refine ⟨⟨by dsimp [converseLeft] at hx; linarith [hx.1, pairMinSep_pos g],
      by dsimp [converseRight] at hx; linarith [hx.2, pairMinSep_pos g]⟩, ?_⟩
  exact g.sub_subset_branchNbhd (converseEquiv B i)
    ⟨by dsimp [converseLeft] at hx; linarith [hx.1],
     by dsimp [converseRight] at hx; linarith [hx.2]⟩

lemma conversePsi_image_Icc (g : TypeSigmaExpandingMap B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e)) (i : Fin B.card) :
    conversePsi g '' Icc (converseLeft g i) (converseRight g i) =
      convexHull ℝ (⋃ (j : Fin B.card)
        (_ : (converseEquiv B j).1.1 = (converseEquiv B i).1.2),
        Icc (converseLeft g j) (converseRight g j)) := by
  have hL_img : conversePsi g '' Icc (converseLeft g i) (converseRight g i) =
      (fun y ↦ y + converseOffset g (converseEquiv B i).1.2) ''
        g.baseInterval (converseEquiv B i).1.2 := by
    ext y; simp only [mem_image, mem_Icc]; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [conversePsi_eq g i (converseIcc_subset_nbhd g i hx)]
      refine ⟨g.branch (converseEquiv B i) (x - converseOffset g (converseEquiv B i).1.1),
        ?_, rfl⟩
      rw [TypeSigmaExpandingMap.baseInterval_def, ← g.image_branch (converseEquiv B i)]
      exact ⟨x - converseOffset g (converseEquiv B i).1.1,
        ⟨by dsimp [converseLeft] at hx; linarith [hx.1],
         by dsimp [converseRight] at hx; linarith [hx.2]⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [TypeSigmaExpandingMap.baseInterval_def, ← g.image_branch (converseEquiv B i)] at hz
      rcases hz with ⟨t, ht, rfl⟩
      have hx_mem : t + converseOffset g (converseEquiv B i).1.1 ∈
          Icc (converseLeft g i) (converseRight g i) :=
        ⟨by dsimp [converseLeft]; linarith [ht.1], by dsimp [converseRight]; linarith [ht.2]⟩
      refine ⟨t + converseOffset g (converseEquiv B i).1.1, hx_mem, ?_⟩
      rw [conversePsi_eq g i (converseIcc_subset_nbhd g i hx_mem)]
      simp
  have hR_img : (⋃ (j : Fin B.card) (_ : (converseEquiv B j).1.1 = (converseEquiv B i).1.2),
        Icc (converseLeft g j) (converseRight g j)) =
      (fun y ↦ y + converseOffset g (converseEquiv B i).1.2) ''
        (⋃ (e : B) (_ : e.1.1 = (converseEquiv B i).1.2), g.subInterval e) := by
    ext y; simp only [mem_iUnion, mem_image, TypeSigmaExpandingMap.mem_subInterval_iff]
    constructor
    · rintro ⟨j, hj, hy⟩
      refine ⟨y - converseOffset g (converseEquiv B i).1.2, ⟨converseEquiv B j, hj, ?_⟩,
        by ring⟩
      dsimp [converseLeft, converseRight] at hy; rw [hj] at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rintro ⟨t, ⟨e, he, ht⟩, rfl⟩
      refine ⟨(converseEquiv B).symm e, by simpa using he, ?_⟩
      dsimp [converseLeft, converseRight]; rw [(converseEquiv B).apply_symm_apply, he]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmap : (fun y : ℝ ↦ y + converseOffset g (converseEquiv B i).1.2) =
      (AffineEquiv.vaddConst ℝ (converseOffset g (converseEquiv B i).1.2)).toAffineMap := by
    ext y; simp
  rw [hL_img, hR_img, hcov (converseEquiv B i).1.2, hmap]
  exact AffineMap.image_convexHull _ _

end OffsetAndSeparation

section SeqWordCoding

variable {A : Type*} {B : Finset (A × A)}

/-- Admissible word of length `d + 1` extracted from a compatible infinite sequence `seq`
starting at step `m`. -/
def seqWord (eqB : Fin B.card ≃ B) (seq : ℕ → Fin B.card)
    (hcomp : ∀ k, (eqB (seq k)).1.2 = (eqB (seq (k + 1))).1.1)
    (m d : ℕ) : AdmissibleWord B (d + 1) where
  toFun j :=
    if j.1 = 0 then (eqB (seq m)).1.1
    else (eqB (seq (m + j.1 - 1))).1.2
  step_mem j := by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have h0 : j.castSucc.1 = 0 := by simp [hj0]
      have h1 : j.succ.1 ≠ 0 := by simp
      have h1' : j.succ.1 = 1 := by simp [hj0]
      rw [ite_eq_left h0, ite_eq_right h1, h1', Nat.add_sub_cancel]
      exact (eqB (seq m)).2
    · have h0 : j.castSucc.1 ≠ 0 := by rw [Fin.val_castSucc]; omega
      have h1 : j.succ.1 ≠ 0 := by simp
      rw [ite_eq_right h0, ite_eq_right h1]
      have ha : m + j.castSucc.1 - 1 + 1 = m + j.1 := by simp; omega
      have hb : m + j.succ.1 - 1 = m + j.1 := by simp
      rw [hcomp (m + j.castSucc.1 - 1), ha, hb]
      exact (eqB (seq (m + j.1))).2

lemma seqWord_head (eqB : Fin B.card ≃ B) (seq : ℕ → Fin B.card)
    (hcomp : ∀ k, (eqB (seq k)).1.2 = (eqB (seq (k + 1))).1.1) (m d : ℕ) :
    (seqWord eqB seq hcomp m d).head = (eqB (seq m)).1.1 := rfl

lemma seqWord_last (eqB : Fin B.card ≃ B) (seq : ℕ → Fin B.card)
    (hcomp : ∀ k, (eqB (seq k)).1.2 = (eqB (seq (k + 1))).1.1) (m d : ℕ) :
    (seqWord eqB seq hcomp m d).last = (eqB (seq (m + d))).1.2 := by
  rw [AdmissibleWord.last_def, seqWord]
  dsimp only
  rw [ite_eq_right (by simp)]
  simp

lemma seqWord_tail (eqB : Fin B.card ≃ B) (seq : ℕ → Fin B.card)
    (hcomp : ∀ k, (eqB (seq k)).1.2 = (eqB (seq (k + 1))).1.1) (m d : ℕ) :
    (seqWord eqB seq hcomp m (d + 1)).tail = seqWord eqB seq hcomp (m + 1) d := by
  ext j
  rw [AdmissibleWord.tail_apply, seqWord, seqWord]
  dsimp only
  by_cases hj : j.1 = 0
  · have hj1 : j.succ.1 ≠ 0 := by simp
    have hj1' : j.succ.1 = 1 := by simp [hj]
    rw [ite_eq_right hj1, ite_eq_left hj, hj1', Nat.add_sub_cancel, hcomp m]
  · have hj1 : j.succ.1 ≠ 0 := by simp
    rw [ite_eq_right hj1, ite_eq_right hj]
    have hidx : m + j.succ.1 - 1 = m + 1 + j.1 - 1 := by simp
    rw [hidx]

lemma seqWord_init (eqB : Fin B.card ≃ B) (seq : ℕ → Fin B.card)
    (hcomp : ∀ k, (eqB (seq k)).1.2 = (eqB (seq (k + 1))).1.1) (m d : ℕ) :
    (seqWord eqB seq hcomp m (d + 1)).init = seqWord eqB seq hcomp m d := rfl

lemma seqWord_edge0 (eqB : Fin B.card ≃ B) (seq : ℕ → Fin B.card)
    (hcomp : ∀ k, (eqB (seq k)).1.2 = (eqB (seq (k + 1))).1.1) (m d : ℕ) :
    (⟨(seqWord eqB seq hcomp m d 0, seqWord eqB seq hcomp m d 1),
      (seqWord eqB seq hcomp m d).step_mem 0⟩ : B) = eqB (seq m) := by
  ext <;> simp [seqWord]

end SeqWordCoding

section OrbitCoding

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

lemma orbit_iff_seq (g : TypeSigmaExpandingMap B)
    (hcov : ∀ a : A, g.baseInterval a =
      convexHull ℝ (⋃ (e : B) (_ : e.1.1 = a), g.subInterval e)) (x : ℝ) :
    (∀ k : ℕ, ((conversePsi g)^[k]) x ∈ ⋃ j : Fin B.card,
        Icc (converseLeft g j) (converseRight g j)) ↔
      ∃ seq : ℕ → Fin B.card,
        (∀ k, (converseEquiv B (seq k)).1.2 = (converseEquiv B (seq (k + 1))).1.1) ∧
        (∀ k, ((conversePsi g)^[k]) x ∈
          Icc (converseLeft g (seq k)) (converseRight g (seq k))) := by
  constructor
  · intro hx
    choose seq hseq using fun k ↦ mem_iUnion.mp (hx k)
    refine ⟨seq, fun k ↦ ?_, hseq⟩
    have hsucc := hseq (k + 1)
    rw [Function.iterate_succ_apply'] at hsucc
    have himg : ((conversePsi g)^[k + 1]) x ∈
        conversePsi g '' Icc (converseLeft g (seq k)) (converseRight g (seq k)) := by
      rw [Function.iterate_succ_apply']; exact mem_image_of_mem _ (hseq k)
    rw [conversePsi_image_Icc g hcov (seq k)] at himg
    have hmem1 : ((conversePsi g)^[k + 1]) x ∈
        (fun z ↦ z + converseOffset g (converseEquiv B (seq k)).1.2) ''
          g.baseInterval (converseEquiv B (seq k)).1.2 := by
      have hch_sub : convexHull ℝ (⋃ (j : Fin B.card)
          (_ : (converseEquiv B j).1.1 = (converseEquiv B (seq k)).1.2),
            Icc (converseLeft g j) (converseRight g j)) ⊆
          (fun z ↦ z + converseOffset g (converseEquiv B (seq k)).1.2) ''
            g.baseInterval (converseEquiv B (seq k)).1.2 := by
        refine convexHull_min (iUnion₂_subset fun j hj ↦ ?_) ?_
        · rintro y hy
          dsimp [converseLeft, converseRight] at hy; rw [hj] at hy
          have hsub : y - converseOffset g (converseEquiv B (seq k)).1.2 ∈
              Icc (g.baseLeft (converseEquiv B j).1.1) (g.baseRight (converseEquiv B j).1.1) :=
            g.sub_subset_base (converseEquiv B j) ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [hj] at hsub
          exact ⟨y - converseOffset g (converseEquiv B (seq k)).1.2, hsub, by ring⟩
        · exact ((convex_Icc _ _).affine_image
            (AffineEquiv.vaddConst ℝ
              (converseOffset g (converseEquiv B (seq k)).1.2)).toAffineMap)
      exact hch_sub himg
    have hmem2 : ((conversePsi g)^[k + 1]) x ∈
        (fun z ↦ z + converseOffset g (converseEquiv B (seq (k + 1))).1.1) ''
          g.baseInterval (converseEquiv B (seq (k + 1))).1.1 := by
      dsimp [converseLeft, converseRight] at hsucc
      rw [Function.iterate_succ_apply']
      exact ⟨conversePsi g (((conversePsi g)^[k]) x) -
          converseOffset g (converseEquiv B (seq (k + 1))).1.1,
        g.sub_subset_base (converseEquiv B (seq (k + 1)))
          ⟨by linarith [hsucc.1], by linarith [hsucc.2]⟩, by ring⟩
    by_contra hne
    exact Set.disjoint_left.mp (converseOffset_disjoint g hne) hmem1 hmem2
  · rintro ⟨seq, -, hseq⟩ k; exact mem_iUnion.mpr ⟨seq k, hseq k⟩

lemma mem_wordInterval_seqWord (g : TypeSigmaExpandingMap B)
    (seq : ℕ → Fin B.card)
    (hcomp : ∀ k, (converseEquiv B (seq k)).1.2 = (converseEquiv B (seq (k + 1))).1.1) :
    ∀ d m (y : ℝ),
      (∀ k ≤ d, ((conversePsi g)^[m + k]) y ∈
        Icc (converseLeft g (seq (m + k))) (converseRight g (seq (m + k)))) →
      ((conversePsi g)^[m]) y - converseOffset g (converseEquiv B (seq m)).1.1 ∈
        g.wordInterval (seqWord (converseEquiv B) seq hcomp m d)
  | 0, m, y, hy => by
    have hth : (seqWord (converseEquiv B) seq hcomp m 0).tail.head =
        (converseEquiv B (seq m)).1.2 := rfl
    rw [TypeSigmaExpandingMap.wordInterval_succ_eq_image, seqWord_edge0,
      TypeSigmaExpandingMap.wordInterval_zero, hth,
      TypeSigmaExpandingMap.image_invBranch_baseInterval,
      TypeSigmaExpandingMap.mem_subInterval_iff]
    have hm := hy 0 (Nat.zero_le 0)
    rw [Nat.add_zero] at hm
    dsimp [converseLeft, converseRight] at hm
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  | d + 1, m, y, hy => by
    have hih := mem_wordInterval_seqWord g seq hcomp d (m + 1) y fun k hk ↦ by
      rw [Nat.add_right_comm]; exact hy (k + 1) (by omega)
    rw [TypeSigmaExpandingMap.wordInterval_succ_eq_image, seqWord_edge0, seqWord_tail]
    have hm := hy 0 (Nat.zero_le _)
    rw [Nat.add_zero] at hm
    have hsub : ((conversePsi g)^[m]) y - converseOffset g (converseEquiv B (seq m)).1.1 ∈
        g.subInterval (converseEquiv B (seq m)) := by
      dsimp [converseLeft, converseRight] at hm; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hpe := conversePsi_eq g (seq m) (converseIcc_subset_nbhd g (seq m) hm)
    refine ⟨((conversePsi g)^[m + 1]) y - converseOffset g (converseEquiv B (seq (m + 1))).1.1,
      hih, ?_⟩
    rw [Function.iterate_succ_apply', hpe, ← hcomp m, add_sub_cancel_right]
    exact g.invBranch_branch (converseEquiv B (seq m)) hsub

lemma iterate_mem_of_wordInterval_seqWord (g : TypeSigmaExpandingMap B)
    (seq : ℕ → Fin B.card)
    (hcomp : ∀ k, (converseEquiv B (seq k)).1.2 = (converseEquiv B (seq (k + 1))).1.1) :
    ∀ k m (y : ℝ),
      (∀ d : ℕ, ((conversePsi g)^[m]) y - converseOffset g (converseEquiv B (seq m)).1.1 ∈
        g.wordInterval (seqWord (converseEquiv B) seq hcomp m d)) →
      ((conversePsi g)^[m + k]) y ∈
        Icc (converseLeft g (seq (m + k))) (converseRight g (seq (m + k)))
  | 0, m, y, hy => by
    have h0 := hy 0
    have hth : (seqWord (converseEquiv B) seq hcomp m 0).tail.head =
        (converseEquiv B (seq m)).1.2 := rfl
    rw [TypeSigmaExpandingMap.wordInterval_succ_eq_image, seqWord_edge0,
      TypeSigmaExpandingMap.wordInterval_zero, hth,
      TypeSigmaExpandingMap.image_invBranch_baseInterval,
      TypeSigmaExpandingMap.mem_subInterval_iff] at h0
    rw [Nat.add_zero]
    dsimp [converseLeft, converseRight]; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  | k + 1, m, y, hy => by
    have hm0 : ((conversePsi g)^[m]) y ∈
        Icc (converseLeft g (seq m)) (converseRight g (seq m)) := by
      simpa using iterate_mem_of_wordInterval_seqWord g seq hcomp 0 m y hy
    have hpe := conversePsi_eq g (seq m) (converseIcc_subset_nbhd g (seq m) hm0)
    have htail : ∀ d : ℕ,
        ((conversePsi g)^[m + 1]) y - converseOffset g (converseEquiv B (seq (m + 1))).1.1 ∈
          g.wordInterval (seqWord (converseEquiv B) seq hcomp (m + 1) d) := fun d ↦ by
      have hd := hy (d + 1)
      rw [TypeSigmaExpandingMap.wordInterval_succ_eq_image, seqWord_edge0, seqWord_tail] at hd
      rcases hd with ⟨z, hz, hfz⟩
      have hz_sub : z ∈ g.baseInterval (converseEquiv B (seq m)).1.2 := by
        have hsub := g.wordInterval_subset_base _ hz
        rw [seqWord_head, ← hcomp m] at hsub
        exact hsub
      have hbr := congrArg (g.branch (converseEquiv B (seq m))) hfz
      rw [g.branch_invBranch (converseEquiv B (seq m)) hz_sub] at hbr
      rw [Function.iterate_succ_apply', hpe, ← hcomp m, add_sub_cancel_right, ← hbr]
      exact hz
    have hres := iterate_mem_of_wordInterval_seqWord g seq hcomp k (m + 1) y htail
    rw [Nat.add_assoc, Nat.add_comm 1 k] at hres
    exact hres

lemma exists_orbit_of_seq (g : TypeSigmaExpandingMap B)
    (seq : ℕ → Fin B.card)
    (hcomp : ∀ k, (converseEquiv B (seq k)).1.2 = (converseEquiv B (seq (k + 1))).1.1) :
    ∃ x : ℝ, ∀ k : ℕ,
      ((conversePsi g)^[k]) x ∈ Icc (converseLeft g (seq k)) (converseRight g (seq k)) := by
  let K_n : ℕ → Set ℝ := fun d ↦
    (fun t ↦ t + converseOffset g (converseEquiv B (seq 0)).1.1) ''
      g.wordInterval (seqWord (converseEquiv B) seq hcomp 0 d)
  have hK_comp : ∀ d, IsCompact (K_n d) := fun d ↦ by
    dsimp [K_n]; rw [TypeSigmaExpandingMap.wordInterval_eq_Icc]
    exact isCompact_Icc.image (continuous_id.add continuous_const)
  have hK_ne : ∀ d, (K_n d).Nonempty := fun d ↦ by
    dsimp [K_n]; rw [TypeSigmaExpandingMap.wordInterval_eq_Icc]
    exact (nonempty_Icc.mpr (g.lt_wordInterval _).le).image _
  have hK_anti : ∀ d : ℕ, K_n (d + 1) ⊆ K_n d := fun d y hy ↦ by
    rcases hy with ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rw [TypeSigmaExpandingMap.wordInterval_def, TypeSigmaExpandingMap.wordInvBranch_init_comp,
      seqWord_init, image_comp] at ht
    have he_last :
        (⟨(seqWord (converseEquiv B) seq hcomp 0 (d + 1) (Fin.last (d + 1)).castSucc,
            seqWord (converseEquiv B) seq hcomp 0 (d + 1) (Fin.last (d + 1)).succ),
          (seqWord (converseEquiv B) seq hcomp 0 (d + 1)).step_mem (Fin.last (d + 1))⟩ : B) =
          converseEquiv B (seq (d + 1)) := by
      ext <;> simp [seqWord, ← hcomp d]
    have hmaps : g.invBranch
          ⟨(seqWord (converseEquiv B) seq hcomp 0 (d + 1) (Fin.last (d + 1)).castSucc,
            seqWord (converseEquiv B) seq hcomp 0 (d + 1) (Fin.last (d + 1)).succ),
          (seqWord (converseEquiv B) seq hcomp 0 (d + 1)).step_mem (Fin.last (d + 1))⟩ ''
        g.baseInterval (seqWord (converseEquiv B) seq hcomp 0 (d + 1)).last ⊆
        g.baseInterval (seqWord (converseEquiv B) seq hcomp 0 d).last := by
      rw [he_last, seqWord_last, seqWord_last, zero_add, zero_add, hcomp d]
      exact (g.mapsTo_invBranch _).image_subset.trans (g.sub_subset_base _)
    exact image_mono hmaps ht
  obtain ⟨x, hx_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K_n hK_anti hK_ne (hK_comp 0) fun d ↦ (hK_comp d).isClosed
  have hx_sub : ∀ d, x - converseOffset g (converseEquiv B (seq 0)).1.1 ∈
      g.wordInterval (seqWord (converseEquiv B) seq hcomp 0 d) := fun d ↦ by
    obtain ⟨t, ht, htx⟩ := (mem_iInter.mp hx_inter) d
    have : x - converseOffset g (converseEquiv B (seq 0)).1.1 = t := by linarith
    rwa [this]
  exact ⟨x, fun k ↦ by simpa using iterate_mem_of_wordInterval_seqWord g seq hcomp k 0 x hx_sub⟩

lemma wordInvBranch_conversePsi (g : TypeSigmaExpandingMap B) :
    ∀ (L : ℕ) (w' : AdmissibleWord B L) (u : ℝ),
      u ∈ g.baseInterval w'.last →
      (∀ k < L, ((conversePsi g)^[k]) (g.wordInvBranch w' u + converseOffset g w'.head) ∈
        ⋃ l : Fin B.card, Icc (converseLeft g l) (converseRight g l)) ∧
      ((conversePsi g)^[L]) (g.wordInvBranch w' u + converseOffset g w'.head) =
        u + converseOffset g w'.last
  | 0, w', u, _ => ⟨fun k hk ↦ False.elim (Nat.not_lt_zero k hk), by
      simp [TypeSigmaExpandingMap.wordInvBranch_zero_apply]⟩
  | L + 1, w', u, hu => by
    let e0 : B := ⟨(w' 0, w' 1), w'.step_mem 0⟩
    let i0 : Fin B.card := (converseEquiv B).symm e0
    have he0_eq : converseEquiv B i0 = e0 := (converseEquiv B).apply_symm_apply e0
    have htail_maps : g.wordInvBranch w'.tail u ∈ g.baseInterval (w' 1) := by
      simpa using g.mapsTo_wordInvBranch w'.tail (by simpa using hu)
    have hx_in_i0 : g.wordInvBranch w' u + converseOffset g w'.head ∈
        Icc (converseLeft g i0) (converseRight g i0) := by
      have hinv : g.wordInvBranch w' u ∈ g.subInterval e0 := by
        rw [TypeSigmaExpandingMap.wordInvBranch_succ_apply]
        exact g.mapsTo_invBranch e0 htail_maps
      rw [TypeSigmaExpandingMap.mem_subInterval_iff] at hinv
      have hw_head : w'.head = e0.1.1 := rfl
      rw [hw_head]
      change g.wordInvBranch w' u + converseOffset g e0.1.1 ∈
        Icc (g.subLeft (converseEquiv B i0) + converseOffset g (converseEquiv B i0).1.1)
          (g.subRight (converseEquiv B i0) + converseOffset g (converseEquiv B i0).1.1)
      rw [he0_eq]
      exact ⟨by linarith [hinv.1], by linarith [hinv.2]⟩
    have hpsi_step : conversePsi g (g.wordInvBranch w' u + converseOffset g w'.head) =
        g.wordInvBranch w'.tail u + converseOffset g w'.tail.head := by
      rw [conversePsi_eq g i0 (converseIcc_subset_nbhd g i0 hx_in_i0), he0_eq]
      have hhead0 : w'.head = e0.1.1 := rfl
      have hhead1 : w'.tail.head = e0.1.2 := rfl
      rw [hhead0, add_sub_cancel_right, TypeSigmaExpandingMap.wordInvBranch_succ_apply,
        g.branch_invBranch e0 htail_maps, hhead1]
    have hih := wordInvBranch_conversePsi g L w'.tail u (by simpa using hu)
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · cases k with
      | zero => exact mem_iUnion.mpr ⟨i0, hx_in_i0⟩
      | succ k =>
        rw [Function.iterate_succ_apply, hpsi_step]
        exact hih.1 k (Nat.succ_lt_succ_iff.mp hk)
    · rw [Function.iterate_succ_apply, hpsi_step]
      simpa [AdmissibleWord.tail_last] using hih.2

end OrbitCoding

end Papers.arxiv_1306_5879
