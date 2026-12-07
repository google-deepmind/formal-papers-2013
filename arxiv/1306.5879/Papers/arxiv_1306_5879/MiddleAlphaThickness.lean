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

public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Middle-$\alpha$ Cantor Sets, Regular Presentations, and Lateral/Newhouse Thickness
Foundational objects for regular and middle-$\alpha$ Cantor sets in $\mathbb{R}$ in Lean with
standard axioms: arithmetic differences vs translates, Markov-domain regular Cantor presentations
and $C^{1+\varepsilon}$ stable intersection, middle-$\alpha$ Cantor sets $C_\alpha$ with dynamical
coding and $\dim_H(C_\alpha) = \log 2 / \log p$, and lateral/Newhouse thicknesses
$\tau_L(C_\alpha) = \tau_R(C_\alpha) = \tau(C_\alpha) = 1 / (p - 2)$.
## Main declarations
- `Papers.arxiv_1306_5879.sub_eq_setOf_inter_translate_nonempty`,
  `Papers.arxiv_1306_5879.RegularCantorPresentation`,
  `Papers.arxiv_1306_5879.HasStableIntersection`
- `Papers.arxiv_1306_5879.middleAlphaCantor`, `Papers.arxiv_1306_5879.middleAlphaHomeomorph`,
  `Papers.arxiv_1306_5879.middleAlphaPresentation`,
  `Papers.arxiv_1306_5879.dimH_middleAlphaCantor`
- `Papers.arxiv_1306_5879.IsBoundedGap`, `Papers.arxiv_1306_5879.leftThickness`,
  `Papers.arxiv_1306_5879.rightThickness`, `Papers.arxiv_1306_5879.newhouseThickness`
- `Papers.arxiv_1306_5879.leftThickness_middleAlphaCantor`,
  `Papers.arxiv_1306_5879.rightThickness_middleAlphaCantor`,
  `Papers.arxiv_1306_5879.newhouseThickness_middleAlphaCantor`
## Source correspondence
- `H.tex`, Section 1 (lines 58–166) and Section 4 (lines 736–740).
## Formalization Notes
None.
-/
@[expose] public section
open Filter Function Metric Set Topology
open scoped ENNReal NNReal Pointwise
namespace Papers.arxiv_1306_5879
/-! ### Arithmetic difference and translates -/
/-- A real parameter `t` belongs to `K - K'` if and only if `K` meets `(· + t) '' K'`. -/
@[simp, grind =] theorem mem_sub_iff_inter_translate_nonempty {K K' : Set ℝ} {t : ℝ} :
    t ∈ K - K' ↔ (K ∩ (fun y ↦ y + t) '' K').Nonempty := by
  rw [Set.mem_sub]; exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, by linarith⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, by linarith⟩⟩
/-- Arithmetic difference `K - K'` as the set of `t : ℝ` for which `K ∩ (K' + t)` is nonempty. -/
theorem sub_eq_setOf_inter_translate_nonempty (K K' : Set ℝ) :
    K - K' = {t : ℝ | (K ∩ (fun y ↦ y + t) '' K').Nonempty} :=
  Set.ext fun _ ↦ mem_sub_iff_inter_translate_nonempty
/-! ### Markov-domain regular Cantor presentations and $C^{1+\varepsilon}$ stable intersection -/
/-- Markov-domain presentation of a dynamically defined regular Cantor set in `ℝ` with `r` pairwise
disjoint compact intervals and a $C^{1+\varepsilon}$ expanding map on an open neighborhood. -/
structure RegularCantorPresentation (r : ℕ) where
  /-- Left endpoints of the `r` Markov intervals. -/
  leftEnd : Fin r → ℝ
  /-- Right endpoints of the `r` Markov intervals. -/
  rightEnd : Fin r → ℝ
  lt_end : ∀ i, leftEnd i < rightEnd i
  pairwise_disjoint : Pairwise fun i j ↦
    Disjoint (Set.Icc (leftEnd i) (rightEnd i)) (Set.Icc (leftEnd j) (rightEnd j))
  /-- Open neighborhood of the Markov domain where `expandingMap` is $C^1$. -/
  domainNbhd : Set ℝ
  isOpen_domainNbhd : IsOpen domainNbhd
  markov_subset_domainNbhd : (⋃ i, Set.Icc (leftEnd i) (rightEnd i)) ⊆ domainNbhd
  /-- $C^{1+\varepsilon}$ expanding map on `domainNbhd`. -/
  expandingMap : ℝ → ℝ
  /-- Uniform Hölder exponent $\varepsilon > 0$ of `deriv expandingMap`. -/
  holderExp : ℝ
  holderExp_pos : 0 < holderExp
  /-- Uniform Hölder constant $C \ge 0$ of `deriv expandingMap`. -/
  holderConst : ℝ≥0
  contDiffOn_nbhd : ContDiffOn ℝ 1 expandingMap domainNbhd
  holderOn_deriv : ∀ i, HolderOnWith holderConst (Real.toNNReal holderExp) (deriv expandingMap)
    (Set.Icc (leftEnd i) (rightEnd i))
  one_lt_abs_deriv : ∀ i, ∀ x ∈ Set.Icc (leftEnd i) (rightEnd i), 1 < |deriv expandingMap x|
  image_eq_convexHull : ∀ i, ∃ S : Finset (Fin r), S.Nonempty ∧
    expandingMap '' Set.Icc (leftEnd i) (rightEnd i) =
      convexHull ℝ (⋃ j ∈ S, Set.Icc (leftEnd j) (rightEnd j))
  boundary_mem : ∀ i,
    leftEnd i ∈ {x : ℝ | ∀ n : ℕ, (expandingMap^[n]) x ∈ ⋃ j, Set.Icc (leftEnd j) (rightEnd j)} ∧
    rightEnd i ∈ {x : ℝ | ∀ n : ℕ, (expandingMap^[n]) x ∈ ⋃ j, Set.Icc (leftEnd j) (rightEnd j)}
  mixing : ∃ N : ℕ, ∀ n ≥ N, ∀ i,
    (expandingMap^[n]) ''
      ({x : ℝ | ∀ m : ℕ, (expandingMap^[m]) x ∈ ⋃ j, Set.Icc (leftEnd j) (rightEnd j)} ∩
        Set.Icc (leftEnd i) (rightEnd i)) =
      {x : ℝ | ∀ m : ℕ, (expandingMap^[m]) x ∈ ⋃ j, Set.Icc (leftEnd j) (rightEnd j)}
  isCantorSet : Descriptive.IsCantorSet
    {x : ℝ | ∀ n : ℕ, (expandingMap^[n]) x ∈ ⋃ j, Set.Icc (leftEnd j) (rightEnd j)}
namespace RegularCantorPresentation
/-- The `i`-th compact Markov interval `[P.leftEnd i, P.rightEnd i]`. -/
def markovInterval {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) : Set ℝ :=
  Set.Icc (P.leftEnd i) (P.rightEnd i)
lemma markovInterval_def {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) :
    P.markovInterval i = Set.Icc (P.leftEnd i) (P.rightEnd i) := rfl
@[simp, grind =] lemma markovInterval_apply {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) :
    P.markovInterval i = Set.Icc (P.leftEnd i) (P.rightEnd i) := rfl
/-- The Markov domain `⋃ i, P.markovInterval i` of `P`. -/
def markovDomain {r : ℕ} (P : RegularCantorPresentation r) : Set ℝ := ⋃ i, P.markovInterval i
lemma markovDomain_def {r : ℕ} (P : RegularCantorPresentation r) :
    P.markovDomain = ⋃ i, P.markovInterval i := rfl
@[simp, grind =] lemma mem_markovDomain {r : ℕ} {P : RegularCantorPresentation r} {x : ℝ} :
    x ∈ P.markovDomain ↔ ∃ i, x ∈ P.markovInterval i := Set.mem_iUnion
/-- Dynamically defined Cantor set `⋂_{n ≥ 0} ψ^{-n}(D)` associated to `P`. -/
def cantorSet {r : ℕ} (P : RegularCantorPresentation r) : Set ℝ :=
  {x : ℝ | ∀ n : ℕ, (P.expandingMap^[n]) x ∈ P.markovDomain}
lemma cantorSet_def {r : ℕ} (P : RegularCantorPresentation r) :
    P.cantorSet = {x : ℝ | ∀ n : ℕ, (P.expandingMap^[n]) x ∈ P.markovDomain} := rfl
@[simp, grind =] lemma mem_cantorSet {r : ℕ} {P : RegularCantorPresentation r} {x : ℝ} :
    x ∈ P.cantorSet ↔ ∀ n : ℕ, (P.expandingMap^[n]) x ∈ P.markovDomain := Iff.rfl
theorem cantorSet_eq_iInter {r : ℕ} (P : RegularCantorPresentation r) :
    P.cantorSet = ⋂ n : ℕ, (P.expandingMap^[n]) ⁻¹' P.markovDomain := by ext x; simp
lemma cantorSet_subset_markovDomain {r : ℕ} (P : RegularCantorPresentation r) :
    P.cantorSet ⊆ P.markovDomain := fun _ hx ↦ hx 0
lemma markovInterval_subset_domainNbhd {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) :
    P.markovInterval i ⊆ P.domainNbhd :=
  (Set.subset_iUnion (fun j ↦ Set.Icc (P.leftEnd j) (P.rightEnd j)) i).trans
    P.markov_subset_domainNbhd
lemma leftEnd_mem_cantorSet {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) :
    P.leftEnd i ∈ P.cantorSet := (P.boundary_mem i).1
lemma rightEnd_mem_cantorSet {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) :
    P.rightEnd i ∈ P.cantorSet := (P.boundary_mem i).2
lemma isCantorSet_cantorSet {r : ℕ} (P : RegularCantorPresentation r) :
    Descriptive.IsCantorSet P.cantorSet := P.isCantorSet
/-- `P` is affine when `deriv P.expandingMap` is constant on each Markov interval. -/
def IsAffine {r : ℕ} (P : RegularCantorPresentation r) : Prop :=
  ∀ i : Fin r, ∃ c : ℝ, ∀ x ∈ P.markovInterval i, deriv P.expandingMap x = c
lemma isAffine_def {r : ℕ} (P : RegularCantorPresentation r) :
    P.IsAffine = ∀ i : Fin r, ∃ c : ℝ, ∀ x ∈ P.markovInterval i, deriv P.expandingMap x = c := rfl
@[grind =] lemma isAffine_iff {r : ℕ} {P : RegularCantorPresentation r} :
    P.IsAffine ↔ ∀ i : Fin r, ∃ c : ℝ, ∀ x ∈ P.markovInterval i, deriv P.expandingMap x = c :=
  Iff.rfl
private lemma iterate_conj_add (f : ℝ → ℝ) (t : ℝ) (n : ℕ) (x : ℝ) :
    ((fun z ↦ f (z - t) + t)^[n]) x = (f^[n]) (x - t) + t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, add_sub_cancel_right, Function.iterate_succ_apply']
private lemma deriv_conj_add (f : ℝ → ℝ) (t x : ℝ) :
    deriv (fun z ↦ f (z - t) + t) x = deriv f (x - t) := by
  rw [deriv_add_const, deriv_comp_sub_const]
private lemma invSet_translate_eq {r : ℕ} (P : RegularCantorPresentation r) (t : ℝ) :
    {x : ℝ | ∀ n : ℕ, ((fun z ↦ P.expandingMap (z - t) + t)^[n]) x ∈
        ⋃ j, Set.Icc (P.leftEnd j + t) (P.rightEnd j + t)} = (fun y ↦ y + t) '' P.cantorSet := by
  ext x; simp only [cantorSet, markovDomain, markovInterval, iterate_conj_add, Set.mem_ofPred_eq,
    Set.mem_iUnion, Set.mem_Icc, Set.mem_image]
  refine ⟨fun hx ↦ ⟨x - t, fun n ↦ ?_, sub_add_cancel x t⟩, ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := hx n; exact ⟨j, by linarith, by linarith⟩
  · rintro ⟨y, hy, rfl⟩ n; rw [add_sub_cancel_right]
    obtain ⟨j, hj1, hj2⟩ := hy n; exact ⟨j, by linarith, by linarith⟩
/-- Translation of `P` by `t : ℝ`, shifting Markov intervals by `+ t` and conjugating `expandingMap`
to `x ↦ P.expandingMap (x - t) + t`. -/
noncomputable def translate {r : ℕ} (P : RegularCantorPresentation r) (t : ℝ) :
    RegularCantorPresentation r where
  leftEnd i := P.leftEnd i + t
  rightEnd i := P.rightEnd i + t
  lt_end i := by linarith [P.lt_end i]
  pairwise_disjoint := by
    intro i j hij; refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hxi' : x - t ∈ Set.Icc (P.leftEnd i) (P.rightEnd i) :=
      ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hxj' : x - t ∈ Set.Icc (P.leftEnd j) (P.rightEnd j) :=
      ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
    exact Set.disjoint_left.mp (P.pairwise_disjoint hij) hxi' hxj'
  domainNbhd := (fun x ↦ x - t) ⁻¹' P.domainNbhd
  isOpen_domainNbhd := by exact P.isOpen_domainNbhd.preimage (continuous_id.sub continuous_const)
  markov_subset_domainNbhd := by
    intro x hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact P.markovInterval_subset_domainNbhd i ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  expandingMap x := P.expandingMap (x - t) + t
  holderExp := P.holderExp
  holderExp_pos := P.holderExp_pos
  holderConst := P.holderConst
  contDiffOn_nbhd := by
    exact ContDiffOn.add
      (P.contDiffOn_nbhd.comp (ContDiff.sub contDiff_id contDiff_const).contDiffOn fun _ hx ↦ hx)
      contDiffOn_const
  holderOn_deriv := by
    intro i x hx y hy; rw [deriv_conj_add, deriv_conj_add]
    have hx' : x - t ∈ Set.Icc (P.leftEnd i) (P.rightEnd i) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y - t ∈ Set.Icc (P.leftEnd i) (P.rightEnd i) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hed : edist (x - t) (y - t) = edist x y := by simp [edist_dist, Real.dist_eq]
    simpa [hed] using (P.holderOn_deriv i).edist_le hx' hy'
  one_lt_abs_deriv := by
    intro i x hx; rw [deriv_conj_add]
    exact P.one_lt_abs_deriv i (x - t) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  image_eq_convexHull := by
    intro i; obtain ⟨S, hSne, hS⟩ := P.image_eq_convexHull i; refine ⟨S, hSne, ?_⟩
    have himg : (fun x ↦ P.expandingMap (x - t) + t) '' Set.Icc (P.leftEnd i + t) (P.rightEnd i + t)
        = (fun y ↦ t + y) '' (P.expandingMap '' Set.Icc (P.leftEnd i) (P.rightEnd i)) := by
      ext z; simp only [Set.mem_image, Set.mem_Icc]; constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨P.expandingMap (x - t), ⟨x - t, ⟨by linarith, by linarith⟩, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩
        exact ⟨u + t, ⟨by linarith, by linarith⟩, by simp [add_comm]⟩
    have hcup : (⋃ j ∈ S, Set.Icc (P.leftEnd j + t) (P.rightEnd j + t)) =
        t +ᵥ (⋃ j ∈ S, Set.Icc (P.leftEnd j) (P.rightEnd j)) := by
      ext z; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_vadd_set, vadd_eq_add]; constructor
      · rintro ⟨j, hj, hz1, hz2⟩; exact ⟨z - t, ⟨j, hj, by linarith, by linarith⟩, by ring⟩
      · rintro ⟨u, ⟨j, hj, hu1, hu2⟩, rfl⟩; exact ⟨j, hj, by linarith, by linarith⟩
    rw [himg, hS, hcup, convexHull_vadd]; rfl
  boundary_mem := by
    intro i; rw [invSet_translate_eq]
    exact ⟨⟨P.leftEnd i, P.leftEnd_mem_cantorSet i, rfl⟩,
      ⟨P.rightEnd i, P.rightEnd_mem_cantorSet i, rfl⟩⟩
  mixing := by
    obtain ⟨N, hN⟩ := P.mixing; refine ⟨N, fun n hn i ↦ ?_⟩; rw [invSet_translate_eq]
    have hNi := hN n hn i
    change (P.expandingMap^[n]) '' (P.cantorSet ∩ Set.Icc (P.leftEnd i) (P.rightEnd i)) =
      P.cantorSet at hNi
    ext z; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Icc, iterate_conj_add]; constructor
    · rintro ⟨x, ⟨⟨y, hy, rfl⟩, hx1, hx2⟩, rfl⟩; rw [add_sub_cancel_right]
      exact ⟨(P.expandingMap^[n]) y, hNi ▸ ⟨y, ⟨hy, by linarith, by linarith⟩, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩; obtain ⟨y, ⟨hy, hy1, hy2⟩, rfl⟩ := hNi ▸ hw
      exact ⟨y + t, ⟨⟨y, hy, rfl⟩, by linarith, by linarith⟩, by simp⟩
  isCantorSet := by
    rw [invSet_translate_eq]; exact P.isCantorSet.image_homeomorph (Homeomorph.addRight t)
@[simp, grind =] lemma translate_leftEnd {r : ℕ} (P : RegularCantorPresentation r) (t : ℝ)
    (i : Fin r) : (P.translate t).leftEnd i = P.leftEnd i + t := rfl
@[simp, grind =] lemma translate_rightEnd {r : ℕ} (P : RegularCantorPresentation r) (t : ℝ)
    (i : Fin r) : (P.translate t).rightEnd i = P.rightEnd i + t := rfl
@[simp, grind =] lemma translate_expandingMap {r : ℕ} (P : RegularCantorPresentation r)
    (t x : ℝ) : (P.translate t).expandingMap x = P.expandingMap (x - t) + t := rfl
@[simp, grind =] lemma translate_holderExp {r : ℕ} (P : RegularCantorPresentation r) (t : ℝ) :
    (P.translate t).holderExp = P.holderExp := rfl
@[simp, grind =] lemma translate_holderConst {r : ℕ} (P : RegularCantorPresentation r) (t : ℝ) :
    (P.translate t).holderConst = P.holderConst := rfl
@[simp, grind =] theorem cantorSet_translate {r : ℕ} (P : RegularCantorPresentation r) (t : ℝ) :
    (P.translate t).cantorSet = (fun y ↦ y + t) '' P.cantorSet := invSet_translate_eq P t
end RegularCantorPresentation
/-- Quantitative $C^{1+\varepsilon}$ `δ`-closeness between two `r`-branch presentations. -/
def IsCloseRegularCantor {r : ℕ} (P Q : RegularCantorPresentation r) (δ : ℝ) : Prop :=
  (∀ i, |Q.leftEnd i - P.leftEnd i| < δ ∧ |Q.rightEnd i - P.rightEnd i| < δ) ∧
  |(Q.holderConst : ℝ) - (P.holderConst : ℝ)| < δ ∧ |Q.holderExp - P.holderExp| < δ ∧
  (∀ i, Q.markovInterval i ⊆ P.domainNbhd ∧ ∀ x ∈ Q.markovInterval i,
    |Q.expandingMap x - P.expandingMap x| < δ ∧
    |deriv Q.expandingMap x - deriv P.expandingMap x| < δ)
lemma isCloseRegularCantor_def {r : ℕ} (P Q : RegularCantorPresentation r) (δ : ℝ) :
    IsCloseRegularCantor P Q δ =
      ((∀ i, |Q.leftEnd i - P.leftEnd i| < δ ∧ |Q.rightEnd i - P.rightEnd i| < δ) ∧
      |(Q.holderConst : ℝ) - (P.holderConst : ℝ)| < δ ∧ |Q.holderExp - P.holderExp| < δ ∧
      (∀ i, Q.markovInterval i ⊆ P.domainNbhd ∧ ∀ x ∈ Q.markovInterval i,
        |Q.expandingMap x - P.expandingMap x| < δ ∧
        |deriv Q.expandingMap x - deriv P.expandingMap x| < δ)) := rfl
@[grind =] lemma isCloseRegularCantor_iff {r : ℕ} {P Q : RegularCantorPresentation r} {δ : ℝ} :
    IsCloseRegularCantor P Q δ ↔
      (∀ i, |Q.leftEnd i - P.leftEnd i| < δ ∧ |Q.rightEnd i - P.rightEnd i| < δ) ∧
      |(Q.holderConst : ℝ) - (P.holderConst : ℝ)| < δ ∧ |Q.holderExp - P.holderExp| < δ ∧
      (∀ i, Q.markovInterval i ⊆ P.domainNbhd ∧ ∀ x ∈ Q.markovInterval i,
        |Q.expandingMap x - P.expandingMap x| < δ ∧
        |deriv Q.expandingMap x - deriv P.expandingMap x| < δ) := Iff.rfl
lemma IsCloseRegularCantor.refl {r : ℕ} (P : RegularCantorPresentation r) {δ : ℝ} (hδ : 0 < δ) :
    IsCloseRegularCantor P P δ :=
  ⟨fun _ ↦ by simp [hδ], by simp [hδ], by simp [hδ],
    fun i ↦ ⟨P.markovInterval_subset_domainNbhd i, fun _ _ ↦ by simp [hδ]⟩⟩
/-- Two regular Cantor presentations `P` and `P'` have **stable intersection** if all nearby pairs
`(Q, Q')` have nonempty Cantor-set intersection. -/
def HasStableIntersection {r r' : ℕ} (P : RegularCantorPresentation r)
    (P' : RegularCantorPresentation r') : Prop :=
  ∃ δ > 0, ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r'),
    IsCloseRegularCantor P Q δ → IsCloseRegularCantor P' Q' δ →
      (Q.cantorSet ∩ Q'.cantorSet).Nonempty
lemma hasStableIntersection_def {r r' : ℕ} (P : RegularCantorPresentation r)
    (P' : RegularCantorPresentation r') :
    HasStableIntersection P P' =
      (∃ δ > 0, ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r'),
        IsCloseRegularCantor P Q δ → IsCloseRegularCantor P' Q' δ →
          (Q.cantorSet ∩ Q'.cantorSet).Nonempty) := rfl
@[grind =] lemma hasStableIntersection_iff {r r' : ℕ} {P : RegularCantorPresentation r}
    {P' : RegularCantorPresentation r'} :
    HasStableIntersection P P' ↔
      ∃ δ > 0, ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r'),
        IsCloseRegularCantor P Q δ → IsCloseRegularCantor P' Q' δ →
          (Q.cantorSet ∩ Q'.cantorSet).Nonempty := Iff.rfl
lemma HasStableIntersection.symm {r r' : ℕ} {P : RegularCantorPresentation r}
    {P' : RegularCantorPresentation r'} (h : HasStableIntersection P P') :
    HasStableIntersection P' P := by
  obtain ⟨δ, hδ, hint⟩ := h
  exact ⟨δ, hδ, fun Q' Q hQ' hQ ↦ Set.inter_comm Q.cantorSet Q'.cantorSet ▸ hint Q Q' hQ hQ'⟩
private lemma exists_Icc_thickening_subset_of_isOpen {a b : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hsub : Set.Icc a b ⊆ U) : ∃ η > 0, Set.Icc (a - η) (b + η) ⊆ U := by
  by_contra hno; push Not at hno
  let F : ℕ → Set ℝ := fun n ↦ Set.Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)) ∩ Uᶜ
  have hstep : ∀ n, F (n + 1) ⊆ F n := fun n x hx ↦ by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (by exact_mod_cast Nat.le_succ (n + 1) : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1)
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hstep
    (fun n ↦ Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity)))
    (isCompact_Icc.inter_right hU.isClosed_compl) (fun _ ↦ isClosed_Icc.inter hU.isClosed_compl)
  have hx_mem : ∀ n : ℕ, x ∈ F n := Set.mem_iInter.mp hx
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hax : a ≤ x := by
    simpa using le_of_tendsto (tendsto_const_nhds.sub hlim) (.of_forall fun n ↦ (hx_mem n).1.1)
  have hxb : x ≤ b := by
    simpa using ge_of_tendsto (tendsto_const_nhds.add hlim) (.of_forall fun n ↦ (hx_mem n).1.2)
  exact (hx_mem 0).2 (hsub ⟨hax, hxb⟩)
/-- Small translations `P.translate t` are $C^{1+\varepsilon}$-close to `P`. -/
theorem exists_isCloseRegularCantor_translate {r : ℕ} (P : RegularCantorPresentation r) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε > 0, ∀ t : ℝ, |t| < ε → IsCloseRegularCantor P (P.translate t) δ := by
  have hcf := P.contDiffOn_nbhd.continuousOn
  have hcd := P.contDiffOn_nbhd.continuousOn_deriv_of_isOpen P.isOpen_domainNbhd le_rfl
  have hbranch : ∀ i : Fin r, ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      (P.translate t).markovInterval i ⊆ P.domainNbhd ∧ ∀ x ∈ (P.translate t).markovInterval i,
        |(P.translate t).expandingMap x - P.expandingMap x| < δ ∧
        |deriv (P.translate t).expandingMap x - deriv P.expandingMap x| < δ := fun i ↦ by
    obtain ⟨η, hη, hW⟩ := exists_Icc_thickening_subset_of_isOpen P.isOpen_domainNbhd
      (P.markovInterval_subset_domainNbhd i)
    let W := Set.Icc (P.leftEnd i - η) (P.rightEnd i + η)
    obtain ⟨ε₁, hε₁, hf_cl⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hcf.mono hW)) (δ / 2) (half_pos hδ)
    obtain ⟨ε₂, hε₂, hd_cl⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hcd.mono hW)) δ hδ
    refine ⟨min (min η (δ / 2)) (min ε₁ ε₂),
      lt_min (lt_min hη (half_pos hδ)) (lt_min hε₁ hε₂), fun t ht ↦ ?_⟩
    have ht_η := abs_lt.mp (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have ht_δ : |t| < δ / 2 := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have ht_ε₁ : |t| < ε₁ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have ht_ε₂ : |t| < ε₂ := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsubW : (P.translate t).markovInterval i ⊆ W := fun x hx ↦ by
      simp only [RegularCantorPresentation.markovInterval_apply,
        RegularCantorPresentation.translate_leftEnd,
        RegularCantorPresentation.translate_rightEnd, Set.mem_Icc] at hx
      exact ⟨by linarith [hx.1, ht_η.1], by linarith [hx.2, ht_η.2]⟩
    refine ⟨hsubW.trans hW, fun x hx ↦ ?_⟩
    have hx_bds : P.leftEnd i + t ≤ x ∧ x ≤ P.rightEnd i + t := by
      simpa only [RegularCantorPresentation.markovInterval_apply,
        RegularCantorPresentation.translate_leftEnd,
        RegularCantorPresentation.translate_rightEnd, Set.mem_Icc] using hx
    have hxtW : x - t ∈ W := ⟨by linarith [hx_bds.1, hη], by linarith [hx_bds.2, hη]⟩
    have hdist : dist (x - t) x = |t| := by
      rw [Real.dist_eq, show (x - t) - x = -t by ring, abs_neg]
    have hfd : |P.expandingMap (x - t) - P.expandingMap x| < δ / 2 := by
      simpa [Real.dist_eq] using hf_cl (x - t) hxtW x (hsubW hx) (hdist.trans_lt ht_ε₁)
    have hdd : |deriv P.expandingMap (x - t) - deriv P.expandingMap x| < δ := by
      simpa [Real.dist_eq] using hd_cl (x - t) hxtW x (hsubW hx) (hdist.trans_lt ht_ε₂)
    refine ⟨?_, ?_⟩
    · rw [RegularCantorPresentation.translate_expandingMap, show P.expandingMap (x - t) + t -
          P.expandingMap x = (P.expandingMap (x - t) - P.expandingMap x) + t by ring]
      linarith [abs_add_le (P.expandingMap (x - t) - P.expandingMap x) t]
    · have hexp : (P.translate t).expandingMap = fun z ↦ P.expandingMap (z - t) + t :=
        funext fun z ↦ RegularCantorPresentation.translate_expandingMap P t z
      rwa [hexp, deriv_add_const, deriv_comp_sub_const]
  choose εf hεf_pos hεf using hbranch
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin r)) with hemp | hne
  · exact ⟨δ, hδ, fun _ _ ↦ ⟨fun i ↦ False.elim (Finset.notMem_empty i (hemp ▸ Finset.mem_univ i)),
      by simp [hδ], by simp [hδ],
      fun i ↦ False.elim (Finset.notMem_empty i (hemp ▸ Finset.mem_univ i))⟩⟩
  · refine ⟨min δ ((Finset.univ : Finset (Fin r)).inf' hne εf),
      lt_min hδ ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hεf_pos i), fun t ht ↦ ?_⟩
    have ht_δ : |t| < δ := ht.trans_le (min_le_left _ _)
    exact ⟨fun _ ↦ ⟨by simpa using ht_δ, by simpa using ht_δ⟩, by simp [hδ], by simp [hδ],
      fun i ↦ hεf i t (ht.trans_le ((min_le_right _ _).trans
        (Finset.inf'_le εf (Finset.mem_univ i))))⟩
/-- Stable intersection implies `P.cantorSet - P'.cantorSet` contains an open interval around `0`.
-/
theorem HasStableIntersection.exists_Ioo_subset_sub {r r' : ℕ}
    {P : RegularCantorPresentation r} {P' : RegularCantorPresentation r'}
    (h : HasStableIntersection P P') : ∃ ε > 0, Set.Ioo (-ε) ε ⊆ P.cantorSet - P'.cantorSet := by
  obtain ⟨δ, hδ, hstab⟩ := h
  obtain ⟨ε, hε, htrans⟩ := exists_isCloseRegularCantor_translate P' hδ
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  rw [mem_sub_iff_inter_translate_nonempty, ← RegularCantorPresentation.cantorSet_translate]
  exact hstab P (P'.translate t) (IsCloseRegularCantor.refl P hδ)
    (htrans t (abs_lt.mpr ⟨ht.1, ht.2⟩))
/-! ### Middle-$\alpha$ Cantor sets $C_\alpha$ -/
/-- Central removed-interval proportion $\alpha = 1 - 2 / p$ for expansion slope $p > 2$. -/
noncomputable def middleAlphaRatio (p : ℝ) : ℝ := 1 - 2 / p
lemma middleAlphaRatio_def (p : ℝ) : middleAlphaRatio p = 1 - 2 / p := rfl
@[simp, grind =] lemma middleAlphaRatio_apply (p : ℝ) : middleAlphaRatio p = 1 - 2 / p := rfl
lemma middleAlphaRatio_mem_Ioo {p : ℝ} (hp : 2 < p) : middleAlphaRatio p ∈ Set.Ioo 0 1 := by
  have hp0 : 0 < p := by linarith
  rw [Set.mem_Ioo, middleAlphaRatio_apply]
  exact ⟨sub_pos.mpr ((div_lt_one hp0).mpr hp), by linarith [div_pos zero_lt_two hp0]⟩
/-- Middle-$\alpha$ Cantor set $C_\alpha \subseteq [0, 1]$ with parameter $p > 2$. -/
def middleAlphaCantor (p : ℝ) : Set ℝ :=
  {x : ℝ | ∃ a : ℕ → ℝ, (∀ i, a i = 0 ∨ a i = 1) ∧ x = (1 - 1 / p) * ∑' i : ℕ, a i / p ^ i}
lemma middleAlphaCantor_def (p : ℝ) : middleAlphaCantor p =
    {x : ℝ | ∃ a : ℕ → ℝ, (∀ i, a i = 0 ∨ a i = 1) ∧
      x = (1 - 1 / p) * ∑' i : ℕ, a i / p ^ i} := rfl
@[simp, grind =] lemma mem_middleAlphaCantor {p x : ℝ} :
    x ∈ middleAlphaCantor p ↔
      ∃ a : ℕ → ℝ, (∀ i, a i = 0 ∨ a i = 1) ∧ x = (1 - 1 / p) * ∑' i : ℕ, a i / p ^ i := Iff.rfl
/-- Piecewise affine expanding map $\phi_p$ associated to `middleAlphaCantor p`. -/
noncomputable def middleAlphaMap (p x : ℝ) : ℝ := if x ≤ 1 / 2 then p * x else p * x - p + 1
lemma middleAlphaMap_def (p : ℝ) :
    middleAlphaMap p = fun x : ℝ ↦ if x ≤ 1 / 2 then p * x else p * x - p + 1 := rfl
@[simp, grind =] lemma middleAlphaMap_apply (p x : ℝ) :
    middleAlphaMap p x = if x ≤ 1 / 2 then p * x else p * x - p + 1 := rfl
lemma middleAlphaMap_eq_left {p x : ℝ} (hp : 2 < p) (hx : x ∈ Set.Icc 0 (1 / p)) :
    middleAlphaMap p x = p * x := by
  have hle : x ≤ 1 / 2 := hx.2.trans (one_div_lt_one_div_of_lt zero_lt_two hp).le
  rw [middleAlphaMap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
lemma middleAlphaMap_eq_right {p x : ℝ} (hp : 2 < p) (hx : x ∈ Set.Icc (1 - 1 / p) 1) :
    middleAlphaMap p x = p * x - p + 1 := by
  have hnot : ¬ x ≤ 1 / 2 := by linarith [hx.1, one_div_lt_one_div_of_lt zero_lt_two hp]
  rw [middleAlphaMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
theorem summable_div_pow_of_zero_or_one {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ}
    (ha : ∀ i, a i = 0 ∨ a i = 1) : Summable fun i : ℕ ↦ a i / p ^ i := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine (summable_geometric_of_lt_one (by positivity) ((div_lt_one hp0).mpr hp)).of_nonneg_of_le
    (fun i ↦ (ha i).elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1, hp0.le])) fun i ↦ by
      rw [one_div_pow]; exact (ha i).elim (fun h0 ↦ by simp [h0, hp0.le]) fun h1 ↦ by simp [h1]
/-- Symbolic coding map from Cantor space `ℕ → Bool` to `ℝ` for `middleAlphaCantor p`. -/
noncomputable def middleAlphaCode (p : ℝ) (b : ℕ → Bool) : ℝ :=
  (1 - 1 / p) * ∑' i : ℕ, (if b i then (1 : ℝ) else 0) / p ^ i
lemma middleAlphaCode_def (p : ℝ) (b : ℕ → Bool) :
    middleAlphaCode p b = (1 - 1 / p) * ∑' i : ℕ, (if b i then (1 : ℝ) else 0) / p ^ i := rfl
private lemma summable_bool_div_pow {p : ℝ} (hp : 2 < p) (b : ℕ → Bool) :
    Summable fun i : ℕ ↦ (if b i then (1 : ℝ) else 0) / p ^ i :=
  summable_div_pow_of_zero_or_one (by linarith) fun i ↦ by cases b i <;> simp
lemma mem_middleAlphaCantor_iff_exists_code {p x : ℝ} :
    x ∈ middleAlphaCantor p ↔ ∃ b : ℕ → Bool, middleAlphaCode p b = x := by
  rw [mem_middleAlphaCantor]
  refine ⟨?_, fun ⟨b, h⟩ ↦ ⟨fun i ↦ if b i then 1 else 0, fun i ↦ by cases b i <;> simp, h.symm⟩⟩
  rintro ⟨a, ha, rfl⟩; refine ⟨fun i ↦ decide (a i = 1), ?_⟩
  rw [middleAlphaCode_def]; congr 1
  exact tsum_congr fun i ↦ (ha i).elim (fun h0 ↦ by simp [h0]) fun h1 ↦ by simp [h1]
private lemma middleAlphaCode_head_tail {p : ℝ} (hp : 2 < p) (b : ℕ → Bool) :
    middleAlphaCode p b =
      (1 - 1 / p) * (if b 0 then 1 else 0) + middleAlphaCode p (fun i ↦ b (i + 1)) / p := by
  rw [middleAlphaCode_def, middleAlphaCode_def, (summable_bool_div_pow hp b).tsum_eq_zero_add]
  have htail : (∑' i : ℕ, (if b (i + 1) then (1 : ℝ) else 0) / p ^ (i + 1)) =
      (1 / p) * ∑' i : ℕ, (if b (i + 1) then (1 : ℝ) else 0) / p ^ i := by
    rw [← tsum_mul_left]; exact tsum_congr fun i ↦ by rw [pow_succ]; ring
  rw [pow_zero, div_one, htail]; ring
private lemma middleAlphaCode_mem_Icc {p : ℝ} (hp : 2 < p) (b : ℕ → Bool) :
    middleAlphaCode p b ∈ Set.Icc 0 1 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hfac : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
  have hgeom := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / p)
    ((div_lt_one hp0).mpr hp1)
  refine ⟨mul_nonneg hfac.le (tsum_nonneg fun i ↦ by cases b i <;> positivity), ?_⟩
  have hle := (summable_bool_div_pow hp b).tsum_le_tsum
    (fun i ↦ by rw [one_div_pow]; cases b i <;> simp [hp0.le]) hgeom
  exact (mul_le_mul_of_nonneg_left hle hfac.le).trans_eq <| by
    rw [tsum_geometric_of_lt_one (by positivity) ((div_lt_one hp0).mpr hp1),
      mul_inv_cancel₀ hfac.ne']
theorem middleAlphaCantor_subset_Icc {p : ℝ} (hp : 2 < p) :
    middleAlphaCantor p ⊆ Set.Icc 0 1 := fun _ hx ↦ by
  obtain ⟨b, rfl⟩ := mem_middleAlphaCantor_iff_exists_code.mp hx; exact middleAlphaCode_mem_Icc hp b
private lemma middleAlphaCode_false (p : ℝ) : middleAlphaCode p (fun _ ↦ false) = 0 := by
  simp [middleAlphaCode]
private lemma middleAlphaCode_true {p : ℝ} (hp : 2 < p) : middleAlphaCode p (fun _ ↦ true) = 1 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  rw [middleAlphaCode_def]; simp only [↓reduceIte, ← one_div_pow,
    tsum_geometric_of_lt_one (by positivity) ((div_lt_one hp0).mpr hp1)]
  exact mul_inv_cancel₀ (sub_pos.mpr ((div_lt_one hp0).mpr hp1)).ne'
theorem zero_mem_middleAlphaCantor (p : ℝ) : 0 ∈ middleAlphaCantor p :=
  mem_middleAlphaCantor_iff_exists_code.mpr ⟨fun _ ↦ false, middleAlphaCode_false p⟩
theorem one_mem_middleAlphaCantor {p : ℝ} (hp : 2 < p) : 1 ∈ middleAlphaCantor p :=
  mem_middleAlphaCantor_iff_exists_code.mpr ⟨fun _ ↦ true, middleAlphaCode_true hp⟩
theorem one_div_mem_middleAlphaCantor {p : ℝ} (hp : 2 < p) : 1 / p ∈ middleAlphaCantor p := by
  refine mem_middleAlphaCantor_iff_exists_code.mpr ⟨fun i ↦ decide (0 < i), ?_⟩
  rw [middleAlphaCode_head_tail hp, show (fun i : ℕ ↦ decide (0 < i + 1)) = fun _ ↦ true by
    ext i; simp, middleAlphaCode_true hp]; simp
theorem one_sub_one_div_mem_middleAlphaCantor {p : ℝ} (hp : 2 < p) :
    1 - 1 / p ∈ middleAlphaCantor p := by
  refine mem_middleAlphaCantor_iff_exists_code.mpr ⟨fun i ↦ decide (i = 0), ?_⟩
  rw [middleAlphaCode_head_tail hp, show (fun i : ℕ ↦ decide (i + 1 = 0)) = fun _ ↦ false by
    ext i; simp, middleAlphaCode_false p]; simp
theorem convexHull_middleAlphaCantor {p : ℝ} (hp : 2 < p) :
    convexHull ℝ (middleAlphaCantor p) = Set.Icc 0 1 := by
  refine le_antisymm (convexHull_min (middleAlphaCantor_subset_Icc hp) (convex_Icc 0 1)) ?_
  rw [← segment_eq_Icc zero_le_one]
  exact (convex_convexHull ℝ (middleAlphaCantor p)).segment_subset
    (subset_convexHull ℝ _ (zero_mem_middleAlphaCantor p))
    (subset_convexHull ℝ _ (one_mem_middleAlphaCantor hp))
private lemma middleAlphaCode_not {p : ℝ} (hp : 2 < p) (b : ℕ → Bool) :
    middleAlphaCode p (fun i ↦ !b i) = 1 - middleAlphaCode p b := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hgeom : Summable fun i : ℕ ↦ (1 : ℝ) / p ^ i := by
    simpa only [one_div_pow] using
      summable_geometric_of_lt_one (by positivity) ((div_lt_one hp0).mpr hp1)
  have hterm : (fun i : ℕ ↦ (if (!b i) = true then (1 : ℝ) else 0) / p ^ i) =
      fun i : ℕ ↦ 1 / p ^ i - (if b i = true then 1 else 0) / p ^ i := by ext i; cases b i <;> simp
  rw [middleAlphaCode_def, middleAlphaCode_def, hterm, hgeom.tsum_sub (summable_bool_div_pow hp b),
    mul_sub, show (1 - 1 / p) * (∑' i : ℕ, (1 : ℝ) / p ^ i) = 1 by
      simpa [middleAlphaCode, one_div_pow] using middleAlphaCode_true hp]
theorem one_sub_mem_middleAlphaCantor_iff {p x : ℝ} (hp : 2 < p) :
    1 - x ∈ middleAlphaCantor p ↔ x ∈ middleAlphaCantor p := by
  constructor <;> intro hx
  · obtain ⟨b, hb⟩ := mem_middleAlphaCantor_iff_exists_code.mp hx
    exact mem_middleAlphaCantor_iff_exists_code.mpr ⟨fun i ↦ !b i,
      by rw [middleAlphaCode_not hp, hb, sub_sub_cancel]⟩
  · obtain ⟨b, rfl⟩ := mem_middleAlphaCantor_iff_exists_code.mp hx
    exact mem_middleAlphaCantor_iff_exists_code.mpr ⟨fun i ↦ !b i, middleAlphaCode_not hp b⟩
theorem image_one_sub_middleAlphaCantor {p : ℝ} (hp : 2 < p) :
    (fun x ↦ 1 - x) '' middleAlphaCantor p = middleAlphaCantor p := by
  ext x; simp only [Set.mem_image]
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ (one_sub_mem_middleAlphaCantor_iff hp).mpr hy,
    fun hx ↦ ⟨1 - x, (one_sub_mem_middleAlphaCantor_iff hp).mpr hx, sub_sub_cancel 1 x⟩⟩
theorem middleAlphaCantor_eq_union_images {p : ℝ} (hp : 2 < p) :
    middleAlphaCantor p = (fun x ↦ x / p) '' middleAlphaCantor p ∪
      (fun x ↦ x / p + (1 - 1 / p)) '' middleAlphaCantor p := by
  ext x; simp only [Set.mem_union, Set.mem_image, mem_middleAlphaCantor_iff_exists_code]
  constructor
  · rintro ⟨b, rfl⟩; rw [middleAlphaCode_head_tail hp]; cases b 0
    · exact Or.inl ⟨_, ⟨fun i ↦ b (i + 1), rfl⟩, by simp⟩
    · exact Or.inr ⟨_, ⟨fun i ↦ b (i + 1), rfl⟩, by simp [add_comm]⟩
  · rintro (⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
    · exact ⟨fun i ↦ match i with | 0 => false | j + 1 => b j,
        by rw [middleAlphaCode_head_tail hp]; simp⟩
    · exact ⟨fun i ↦ match i with | 0 => true | j + 1 => b j,
        by rw [middleAlphaCode_head_tail hp]; simp [add_comm]⟩
private lemma middleAlphaCode_mem_left_or_right {p : ℝ} (hp : 2 < p) (b : ℕ → Bool) :
    (b 0 = false ∧ middleAlphaCode p b ∈ Set.Icc 0 (1 / p)) ∨
      (b 0 = true ∧ middleAlphaCode p b ∈ Set.Icc (1 - 1 / p) 1) := by
  have hp0 : 0 < p := by linarith
  have htail := middleAlphaCode_mem_Icc hp (fun i ↦ b (i + 1))
  have hdiv0 : 0 ≤ middleAlphaCode p (fun i ↦ b (i + 1)) / p := div_nonneg htail.1 hp0.le
  have hdiv1 : middleAlphaCode p (fun i ↦ b (i + 1)) / p ≤ 1 / p :=
    div_le_div_of_nonneg_right htail.2 hp0.le
  by_cases hb0 : b 0 = true
  · refine Or.inr ⟨hb0, ?_⟩; rw [middleAlphaCode_head_tail hp, hb0]
    simp only [↓reduceIte, mul_one]; exact ⟨by linarith, by linarith⟩
  · have hbf : b 0 = false := Bool.eq_false_iff.mpr hb0
    refine Or.inl ⟨hbf, ?_⟩; rw [middleAlphaCode_head_tail hp, hbf]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]; exact ⟨hdiv0, hdiv1⟩
private lemma middleAlphaMap_middleAlphaCode {p : ℝ} (hp : 2 < p) (b : ℕ → Bool) :
    middleAlphaMap p (middleAlphaCode p b) = middleAlphaCode p (fun i ↦ b (i + 1)) := by
  have hp0 : p ≠ 0 := by linarith
  rcases middleAlphaCode_mem_left_or_right hp b with ⟨hb0, hmem⟩ | ⟨hb0, hmem⟩
  · rw [middleAlphaMap_eq_left hp hmem, middleAlphaCode_head_tail hp, hb0]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_div_cancel₀ _ hp0]
  · rw [middleAlphaMap_eq_right hp hmem, middleAlphaCode_head_tail hp, hb0]
    simp only [↓reduceIte, mul_one]; field_simp; ring
private lemma iterate_middleAlphaMap_middleAlphaCode {p : ℝ} (hp : 2 < p) (n : ℕ) (b : ℕ → Bool) :
    ((middleAlphaMap p)^[n]) (middleAlphaCode p b) = middleAlphaCode p (fun i ↦ b (i + n)) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, middleAlphaMap_middleAlphaCode hp, ih]
    exact congrArg (middleAlphaCode p) (funext fun i ↦ congrArg b (by omega))
/-- Dynamical characterization of `middleAlphaCantor p` ($p > 2$) as the maximal invariant set of
`middleAlphaMap p` inside `[0, 1 / p] ∪ [1 - 1 / p, 1]`. -/
theorem middleAlphaCantor_eq_invariantSet {p : ℝ} (hp : 2 < p) :
    middleAlphaCantor p =
      {x : ℝ | ∀ n : ℕ, (middleAlphaMap p)^[n] x ∈ Set.Icc 0 (1 / p) ∪ Set.Icc (1 - 1 / p) 1} := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hhalf_l : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hp
  ext x; rw [mem_middleAlphaCantor_iff_exists_code, Set.mem_ofPred_eq]; constructor
  · rintro ⟨b, rfl⟩ n; rw [iterate_middleAlphaMap_middleAlphaCode hp]
    rcases middleAlphaCode_mem_left_or_right hp (fun i ↦ b (i + n)) with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · intro hx
    let b : ℕ → Bool := fun n ↦ decide (1 / 2 < (middleAlphaMap p)^[n] x); refine ⟨b, ?_⟩
    have hstep : ∀ n : ℕ, (middleAlphaMap p)^[n] x =
        (1 - 1 / p) * (if b n then 1 else 0) + (middleAlphaMap p)^[n + 1] x / p := fun n ↦ by
      rw [Function.iterate_succ_apply']; rcases hx n with hl | hr
      · rw [show b n = false from decide_eq_false (by linarith [hl.2]),
          middleAlphaMap_eq_left hp hl]; simp [hp0.ne']
      · rw [show b n = true from decide_eq_true (by linarith [hr.1]),
          middleAlphaMap_eq_right hp hr]; simp only [↓reduceIte, mul_one]; field_simp; ring
    have hdiff : ∀ n : ℕ, x - middleAlphaCode p b =
        ((middleAlphaMap p)^[n] x - middleAlphaCode p (fun i ↦ b (i + n))) * (1 / p) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [ih, hstep n, middleAlphaCode_head_tail hp (fun i ↦ b (i + n)), Nat.zero_add,
          show (fun i ↦ b (i + 1 + n)) = fun i ↦ b (i + (n + 1)) from funext fun _ ↦
            congrArg b (by omega), pow_succ]; field_simp; ring
    have hbnd : ∀ n : ℕ, |x - middleAlphaCode p b| ≤ (1 / p) ^ n := fun n ↦ by
      rw [hdiff n, abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) n)]
      have hxn : (middleAlphaMap p)^[n] x ∈ Set.Icc 0 1 :=
        (hx n).elim (fun hl ↦ ⟨hl.1, hl.2.trans (by linarith)⟩)
          (fun hr ↦ ⟨by linarith [hr.1], hr.2⟩)
      have hyn := middleAlphaCode_mem_Icc hp (fun i ↦ b (i + n))
      have habs : |(middleAlphaMap p)^[n] x - middleAlphaCode p (fun i ↦ b (i + n))| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hxn.1, hyn.2], by linarith [hxn.2, hyn.1]⟩
      simpa using mul_le_mul_of_nonneg_right habs (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) n)
    have hzero : |x - middleAlphaCode p b| = 0 := le_antisymm (ge_of_tendsto'
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hp0).mpr hp1)) hbnd)
      (abs_nonneg _)
    exact (sub_eq_zero.mp (abs_eq_zero.mp hzero)).symm
lemma continuous_middleAlphaCode {p : ℝ} (hp : 2 < p) : Continuous (middleAlphaCode p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  refine Dynamics.continuous_of_dist_le_mul_pow (L₀ := 1) (r := 1 / p) (by positivity)
    ((div_lt_one hp0).mpr hp1) fun α β n hagree ↦ ?_
  have hrec : ∀ (m : ℕ) (u v : ℕ → Bool), (∀ k < m, u k = v k) →
      middleAlphaCode p u - middleAlphaCode p v =
        (middleAlphaCode p (fun i ↦ u (i + m)) - middleAlphaCode p (fun i ↦ v (i + m))) *
          (1 / p) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      intro u v huv
      rw [middleAlphaCode_head_tail hp u, middleAlphaCode_head_tail hp v,
        huv 0 (Nat.zero_lt_succ m)]
      have hsub := ih (fun i ↦ u (i + 1)) (fun i ↦ v (i + 1))
        fun k hk ↦ huv (k + 1) (Nat.succ_lt_succ hk)
      have h1 : (fun i ↦ u (i + m + 1)) = fun i ↦ u (i + (m + 1)) := funext fun _ ↦
        congrArg u (by omega)
      have h2 : (fun i ↦ v (i + m + 1)) = fun i ↦ v (i + (m + 1)) := funext fun _ ↦
        congrArg v (by omega)
      have h_cancel : ((1 - 1 / p) * (if v 0 = true then 1 else 0) +
          middleAlphaCode p (fun i ↦ u (i + 1)) / p) -
        ((1 - 1 / p) * (if v 0 = true then 1 else 0) +
          middleAlphaCode p (fun i ↦ v (i + 1)) / p) =
          (middleAlphaCode p (fun i ↦ u (i + 1)) - middleAlphaCode p (fun i ↦ v (i + 1))) / p := by
        ring
      change ((1 - 1 / p) * (if v 0 = true then 1 else 0) +
          middleAlphaCode p (fun i ↦ u (i + 1)) / p) -
        ((1 - 1 / p) * (if v 0 = true then 1 else 0) +
          middleAlphaCode p (fun i ↦ v (i + 1)) / p) = _
      rw [h_cancel, hsub, h1, h2, pow_succ]; ring
  rw [Real.dist_eq, hrec n α β hagree, abs_mul,
    abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) n)]
  have hα := middleAlphaCode_mem_Icc hp (fun i ↦ α (i + n))
  have hβ := middleAlphaCode_mem_Icc hp (fun i ↦ β (i + n)); exact mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩)
    (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) n)
lemma injective_middleAlphaCode {p : ℝ} (hp : 2 < p) : Injective (middleAlphaCode p) := by
  have hsep : 1 / p < 1 - 1 / p := by linarith [one_div_lt_one_div_of_lt zero_lt_two hp]
  intro α β hαβ; ext n
  have hit := congrArg ((middleAlphaMap p)^[n]) hαβ
  rw [iterate_middleAlphaMap_middleAlphaCode hp, iterate_middleAlphaMap_middleAlphaCode hp] at hit
  rcases middleAlphaCode_mem_left_or_right hp (fun i ↦ α (i + n)) with ⟨hα0, hαm⟩ | ⟨hα1, hαm⟩ <;>
    rcases middleAlphaCode_mem_left_or_right hp (fun i ↦ β (i + n)) with ⟨hβ0, hβm⟩ | ⟨hβ1, hβm⟩
  · simpa only [Nat.zero_add] using hα0.trans hβ0.symm
  · exfalso; linarith [hαm.2, hβm.1]
  · exfalso; linarith [hαm.1, hβm.2]
  · simpa only [Nat.zero_add] using hα1.trans hβ1.symm
/-- Explicit coding homeomorphism `(ℕ → Bool) ≃ₜ middleAlphaCantor p` for $p > 2$. -/
noncomputable def middleAlphaHomeomorph (p : ℝ) (hp : 2 < p) :
    (ℕ → Bool) ≃ₜ middleAlphaCantor p := by
  let f : (ℕ → Bool) → middleAlphaCantor p :=
    fun b ↦ ⟨middleAlphaCode p b, mem_middleAlphaCantor_iff_exists_code.mpr ⟨b, rfl⟩⟩
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fun α β h ↦
    injective_middleAlphaCode hp (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ ?_⟩)
    ((continuous_middleAlphaCode hp).subtype_mk _)
  obtain ⟨b, hb⟩ := mem_middleAlphaCantor_iff_exists_code.mp hx; exact ⟨b, Subtype.ext hb⟩
theorem isCantorSet_middleAlphaCantor {p : ℝ} (hp : 2 < p) :
    Descriptive.IsCantorSet (middleAlphaCantor p) :=
  Descriptive.isCantorSet_of_homeomorph_cantorSpace ⟨(middleAlphaHomeomorph p hp).symm⟩
private lemma deriv_middleAlphaMap_of_lt_half {p x : ℝ} (hx : x < 1 / 2) :
    deriv (middleAlphaMap p) x = p := by
  have hev : middleAlphaMap p =ᶠ[𝓝 x] fun z ↦ p * z := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
    exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hz) h
  rw [hev.deriv_eq]; simp
private lemma deriv_middleAlphaMap_of_gt_half {p x : ℝ} (hx : 1 / 2 < x) :
    deriv (middleAlphaMap p) x = p := by
  have hev : middleAlphaMap p =ᶠ[𝓝 x] fun z ↦ p * z - p + 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with z hz
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)
  rw [hev.deriv_eq, deriv_add_const, deriv_sub_const]; simp
private lemma iUnion_middleAlphaIntervals (p : ℝ) :
    (⋃ j : Fin 2, Set.Icc (if j.1 = 0 then (0 : ℝ) else 1 - 1 / p)
      (if j.1 = 0 then 1 / p else 1)) = Set.Icc 0 (1 / p) ∪ Set.Icc (1 - 1 / p) 1 := by
  ext x; simp [Fin.exists_fin_two]
/-- Canonical two-branch `RegularCantorPresentation 2` of `middleAlphaCantor p` for $p > 2$. -/
noncomputable def middleAlphaPresentation (p : ℝ) (hp : 2 < p) :
    RegularCantorPresentation 2 where
  leftEnd i := if i.1 = 0 then 0 else 1 - 1 / p
  rightEnd i := if i.1 = 0 then 1 / p else 1
  lt_end i := by
    have : 0 < 1 / p := by positivity
    fin_cases i <;> dsimp <;> linarith
  pairwise_disjoint := by
    have hlt : 1 / p < 1 - 1 / p := by linarith [one_div_lt_one_div_of_lt zero_lt_two hp]
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun x hx0 hx1 ↦ by dsimp at hx0 hx1; linarith [hx0.2, hx1.1]
    · exact Set.disjoint_left.mpr fun x hx1 hx0 ↦ by dsimp at hx0 hx1; linarith [hx0.2, hx1.1]
    · exact absurd rfl hij
  domainNbhd := Set.Iio (1 / 2) ∪ Set.Ioi (1 / 2)
  isOpen_domainNbhd := by exact isOpen_Iio.union isOpen_Ioi
  markov_subset_domainNbhd := by
    have hlt := one_div_lt_one_div_of_lt zero_lt_two hp
    intro x hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; fin_cases i <;> dsimp at hxi
    · exact Or.inl (show x < 1 / 2 by linarith [hxi.2])
    · exact Or.inr (show 1 / 2 < x by linarith [hxi.1])
  expandingMap := middleAlphaMap p
  holderExp := 1
  holderExp_pos := zero_lt_one
  holderConst := 0
  contDiffOn_nbhd := by
    refine contDiffOn_of_locally_contDiffOn fun x hx ↦ hx.elim
      (fun hxl ↦ ⟨Set.Iio (1 / 2), isOpen_Iio, hxl, ?_⟩)
      (fun hxr ↦ ⟨Set.Ioi (1 / 2), isOpen_Ioi, hxr, ?_⟩)
    · have hlin : ContDiffOn ℝ 1 (fun z : ℝ ↦ p * z)
          ((Set.Iio (1 / 2) ∪ Set.Ioi (1 / 2)) ∩ Set.Iio (1 / 2)) :=
        ContDiffOn.mul contDiffOn_const contDiffOn_id
      exact hlin.congr fun z hz ↦ ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hz.2) h
    · have hlin : ContDiffOn ℝ 1 (fun z : ℝ ↦ p * z - p + 1)
          ((Set.Iio (1 / 2) ∪ Set.Ioi (1 / 2)) ∩ Set.Ioi (1 / 2)) :=
        ContDiffOn.add (ContDiffOn.sub (ContDiffOn.mul contDiffOn_const contDiffOn_id)
          contDiffOn_const) contDiffOn_const
      exact hlin.congr fun z hz ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz.2)
  holderOn_deriv i := by
    have hlt := one_div_lt_one_div_of_lt zero_lt_two hp
    intro x hx y hy; fin_cases i <;> dsimp at hx hy
    · rw [deriv_middleAlphaMap_of_lt_half (by linarith [hx.2]),
        deriv_middleAlphaMap_of_lt_half (by linarith [hy.2])]; simp
    · rw [deriv_middleAlphaMap_of_gt_half (by linarith [hx.1]),
        deriv_middleAlphaMap_of_gt_half (by linarith [hy.1])]; simp
  one_lt_abs_deriv i x hx := by
    have hlt := one_div_lt_one_div_of_lt zero_lt_two hp
    have habsp : 1 < |p| := by rw [abs_of_pos (by linarith)]; linarith
    fin_cases i <;> dsimp at hx
    · rwa [deriv_middleAlphaMap_of_lt_half (by linarith [hx.2])]
    · rwa [deriv_middleAlphaMap_of_gt_half (by linarith [hx.1])]
  image_eq_convexHull i := by
    have hp0 : 0 < p := by linarith
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    have hch : convexHull ℝ (⋃ j ∈ (Finset.univ : Finset (Fin 2)),
        Set.Icc (if j.1 = 0 then 0 else 1 - 1 / p) (if j.1 = 0 then 1 / p else 1)) =
        Set.Icc 0 1 := by
      refine le_antisymm (convexHull_min ?_ (convex_Icc 0 1)) ?_
      · intro x hx; obtain ⟨j, -, hxj⟩ := Set.mem_iUnion₂.mp hx; fin_cases j <;> dsimp at hxj
        · exact ⟨hxj.1, hxj.2.trans ((div_le_one hp0).mpr (by linarith))⟩
        · exact ⟨(sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))).trans hxj.1, hxj.2⟩
      · rw [← segment_eq_Icc zero_le_one]
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨0, Finset.mem_univ 0, by simp [hp0.le]⟩))
          (subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨1, Finset.mem_univ 1, by simp [hp0.le]⟩))
    rw [hch]; fin_cases i <;> dsimp <;> ext y <;> simp only [Set.mem_image, Set.mem_Icc]
    · refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by rw [middleAlphaMap_eq_left hp hx]; exact
        ⟨mul_nonneg hp0.le hx.1,
          (mul_le_mul_of_nonneg_left hx.2 hp0.le).trans_eq (mul_one_div_cancel hp0.ne')⟩,
        fun ⟨hy0, hy1⟩ ↦ ?_⟩
      have hm : y / p ∈ Set.Icc 0 (1 / p) :=
        ⟨div_nonneg hy0 hp0.le, div_le_div_of_nonneg_right hy1 hp0.le⟩
      exact ⟨y / p, hm, by rw [middleAlphaMap_eq_left hp hm, mul_div_cancel₀ _ hp0.ne']⟩
    · refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by
        rw [middleAlphaMap_eq_right hp hx]
        have : p * (1 - 1 / p) = p - 1 := by field_simp
        exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 hp0.le],
          by linarith [mul_le_mul_of_nonneg_left hx.2 hp0.le]⟩, fun ⟨hy0, hy1⟩ ↦ ?_⟩
      have hm : y / p + (1 - 1 / p) ∈ Set.Icc (1 - 1 / p) 1 :=
        ⟨by linarith [div_nonneg hy0 hp0.le], by linarith [div_le_div_of_nonneg_right hy1 hp0.le]⟩
      exact ⟨y / p + (1 - 1 / p), hm, by rw [middleAlphaMap_eq_right hp hm]; field_simp; ring⟩
  boundary_mem i := by
    have hset : {x : ℝ | ∀ n : ℕ, (middleAlphaMap p)^[n] x ∈
        ⋃ j : Fin 2, Set.Icc (if j.1 = 0 then (0 : ℝ) else 1 - 1 / p)
          (if j.1 = 0 then 1 / p else 1)} = middleAlphaCantor p := by
      simp_rw [iUnion_middleAlphaIntervals, ← middleAlphaCantor_eq_invariantSet hp]
    rw [hset]; fin_cases i <;> dsimp
    · exact ⟨zero_mem_middleAlphaCantor p, one_div_mem_middleAlphaCantor hp⟩
    · exact ⟨one_sub_one_div_mem_middleAlphaCantor hp, one_mem_middleAlphaCantor hp⟩
  mixing := by
    have hset : {x : ℝ | ∀ m : ℕ, (middleAlphaMap p)^[m] x ∈
        ⋃ j : Fin 2, Set.Icc (if j.1 = 0 then (0 : ℝ) else 1 - 1 / p)
          (if j.1 = 0 then 1 / p else 1)} = middleAlphaCantor p := by
      simp_rw [iUnion_middleAlphaIntervals, ← middleAlphaCantor_eq_invariantSet hp]
    rw [hset]; refine ⟨1, fun n hn i ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_add_of_le' hn
    ext y; simp only [Set.mem_image, Set.mem_inter_iff, mem_middleAlphaCantor_iff_exists_code]
    refine ⟨fun ⟨_, ⟨⟨b, hb⟩, _⟩, hy⟩ ↦ ⟨fun k ↦ b (k + (m + 1)),
      hy ▸ hb ▸ (iterate_middleAlphaMap_middleAlphaCode hp (m + 1) b).symm⟩, ?_⟩
    rintro ⟨b, rfl⟩
    let c : ℕ → Bool :=
      fun k ↦ if k = 0 then decide (i.1 ≠ 0) else if k < m + 1 then false else b (k - (m + 1))
    refine ⟨middleAlphaCode p c, ⟨⟨c, rfl⟩, ?_⟩, ?_⟩
    · fin_cases i <;> dsimp
      · rcases middleAlphaCode_mem_left_or_right hp c with ⟨-, hm⟩ | ⟨h1, -⟩
        · exact hm
        · simp [c] at h1
      · rcases middleAlphaCode_mem_left_or_right hp c with ⟨h0, -⟩ | ⟨-, hm⟩
        · simp [c] at h0
        · exact hm
    · rw [iterate_middleAlphaMap_middleAlphaCode hp (m + 1) c]; congr 1; ext k
      have h0 : ¬ k + (m + 1) = 0 := by omega
      have h1 : ¬ k + (m + 1) < m + 1 := by omega
      change c (k + (m + 1)) = b k; dsimp only [c]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1, Nat.add_sub_cancel]
  isCantorSet := by
    simp_rw [iUnion_middleAlphaIntervals, ← middleAlphaCantor_eq_invariantSet hp]
    exact isCantorSet_middleAlphaCantor hp
@[simp, grind =] lemma middleAlphaPresentation_leftEnd {p : ℝ} (hp : 2 < p) (i : Fin 2) :
    (middleAlphaPresentation p hp).leftEnd i = if i.1 = 0 then 0 else 1 - 1 / p := rfl
@[simp, grind =] lemma middleAlphaPresentation_rightEnd {p : ℝ} (hp : 2 < p) (i : Fin 2) :
    (middleAlphaPresentation p hp).rightEnd i = if i.1 = 0 then 1 / p else 1 := rfl
@[simp, grind =] lemma middleAlphaPresentation_expandingMap {p : ℝ} (hp : 2 < p) :
    (middleAlphaPresentation p hp).expandingMap = middleAlphaMap p := rfl
@[simp, grind =] theorem cantorSet_middleAlphaPresentation {p : ℝ} (hp : 2 < p) :
    (middleAlphaPresentation p hp).cantorSet = middleAlphaCantor p := by
  rw [RegularCantorPresentation.cantorSet_def, middleAlphaPresentation_expandingMap,
    RegularCantorPresentation.markovDomain_def]
  simp_rw [RegularCantorPresentation.markovInterval_apply, middleAlphaPresentation_leftEnd,
    middleAlphaPresentation_rightEnd, iUnion_middleAlphaIntervals,
    ← middleAlphaCantor_eq_invariantSet hp]
theorem isAffine_middleAlphaPresentation {p : ℝ} (hp : 2 < p) :
    (middleAlphaPresentation p hp).IsAffine := by
  have hlt := one_div_lt_one_div_of_lt zero_lt_two hp
  intro i; refine ⟨p, fun x hx ↦ ?_⟩; fin_cases i
  · simp only [RegularCantorPresentation.markovInterval_apply, middleAlphaPresentation_leftEnd,
      middleAlphaPresentation_rightEnd, ↓reduceIte, Set.mem_Icc] at hx
    exact deriv_middleAlphaMap_of_lt_half (by linarith [hx.2])
  · simp only [RegularCantorPresentation.markovInterval_apply, middleAlphaPresentation_leftEnd,
      middleAlphaPresentation_rightEnd, one_ne_zero, ↓reduceIte, Set.mem_Icc] at hx
    exact deriv_middleAlphaMap_of_gt_half (by linarith [hx.1])
/-! #### Exact Hausdorff dimension of `middleAlphaCantor p` -/
private noncomputable def middleAlphaIFS (p : ℝ) : Fin 2 → ℝ → ℝ :=
  fun i u ↦ if i.1 = 0 then u / p else u / p + (1 - 1 / p)
private lemma middleAlphaIFS_slope (p : ℝ) (i : Fin 2) (u v : ℝ) :
    middleAlphaIFS p i u - middleAlphaIFS p i v = (1 / p) * (u - v) := by
  simp only [middleAlphaIFS]; split_ifs <;> ring
private lemma middleAlphaCode_mem_ifsEval_Icc {p : ℝ} (hp : 2 < p) (n : ℕ) (b : ℕ → Bool) :
    middleAlphaCode p b ∈ Set.Icc
      (Dynamics.ifsEval (middleAlphaIFS p) n (fun k ↦ if b k then (1 : Fin 2) else 0) 0)
      (Dynamics.ifsEval (middleAlphaIFS p) n (fun k ↦ if b k then (1 : Fin 2) else 0) 1) := by
  have hp0 : 0 < p := by linarith
  induction n generalizing b with
  | zero => exact middleAlphaCode_mem_Icc hp b
  | succ n ih =>
    have hstep : middleAlphaCode p b =
        middleAlphaIFS p (if b 0 then 1 else 0) (middleAlphaCode p (fun k ↦ b (k + 1))) := by
      rw [middleAlphaCode_head_tail hp]; cases b 0 <;> simp [middleAlphaIFS, add_comm]
    have hmono : ∀ {u v : ℝ}, u ≤ v → middleAlphaIFS p (if b 0 then 1 else 0) u ≤
        middleAlphaIFS p (if b 0 then 1 else 0) v := fun {u v} huv ↦ by
      have := middleAlphaIFS_slope p (if b 0 then 1 else 0) v u
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) (sub_nonneg.mpr huv)]
    have hih := ih (fun k ↦ b (k + 1))
    rw [Dynamics.ifsEval_succ_left, Dynamics.ifsEval_succ_left, hstep]
    exact ⟨hmono hih.1, hmono hih.2⟩
/-- Exact Hausdorff dimension `dimH (middleAlphaCantor p) = ENNReal.ofReal (log 2 / log p)`. -/
theorem dimH_middleAlphaCantor {p : ℝ} (hp : 2 < p) :
    dimH (middleAlphaCantor p) = ENNReal.ofReal (Real.log 2 / Real.log p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos hp1; let d : ℝ := Real.log 2 / Real.log p
  have hd : 0 ≤ d := div_nonneg (Real.log_nonneg one_le_two) hlogp.le; refine le_antisymm ?_ ?_
  · let wExt : ∀ n : ℕ, (Fin n → Bool) → ℕ → Fin 2 :=
      fun n w k ↦ if hk : k < n then (if w ⟨k, hk⟩ then 1 else 0) else 0
    let t : ∀ n : ℕ, (Fin n → Bool) → Set ℝ := fun n w ↦
      Set.Icc (Dynamics.ifsEval (middleAlphaIFS p) n (wExt n w) 0)
        (Dynamics.ifsEval (middleAlphaIFS p) n (wExt n w) 1)
    have hediam : ∀ n w, Metric.ediam (t n w) ≤ ENNReal.ofReal ((1 / p) ^ n) := fun n w ↦ by
      refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
      have hlen := Dynamics.ifsEval_sub (middleAlphaIFS_slope p) n (wExt n w) 1 0
      rw [Real.dist_eq]; exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hrpow : ∀ n : ℕ, ENNReal.ofReal ((1 / p) ^ n) ^ d = ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) :=
      fun n ↦ by
        have hu : 0 < (1 / p) ^ n := pow_pos (by positivity) n
        rw [ENNReal.ofReal_rpow_of_pos hu, Real.rpow_def_of_pos hu]; congr 1
        have hcalc : Real.log ((1 / p) ^ n) * d = Real.log ((2⁻¹ : ℝ) ^ n) := by
          rw [Real.log_pow, one_div, Real.log_inv, Real.log_pow, Real.log_inv]
          dsimp only [d]; field_simp [hlogp.ne']
        rw [hcalc, Real.exp_log (pow_pos (by positivity) n)]
    have hr_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / p) ^ n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hp0).mpr hp1))
    refine Dynamics.dimH_le_of_forall_ediam_le_tsum hd hr_lim t (M := 1) ENNReal.one_ne_top hediam
      (fun n x hx ↦ ?_) (fun n ↦ ?_)
    · obtain ⟨b, rfl⟩ := mem_middleAlphaCantor_iff_exists_code.mp hx
      let w : Fin n → Bool := fun j ↦ b j.1; refine Set.mem_iUnion.mpr ⟨w, ?_⟩; dsimp only [t]
      rw [Dynamics.ifsEval_congr (middleAlphaIFS p) (n := n) (α := wExt n w)
          (β := fun k ↦ if b k then 1 else 0) (fun k hk ↦ by simp [wExt, hk, w]) 0,
        Dynamics.ifsEval_congr (middleAlphaIFS p) (n := n) (α := wExt n w)
          (β := fun k ↦ if b k then 1 else 0) (fun k hk ↦ by simp [wExt, hk, w]) 1]
      exact middleAlphaCode_mem_ifsEval_Icc hp n b
    · rw [tsum_fintype]
      refine (Finset.sum_le_sum fun w _ ↦ ENNReal.rpow_le_rpow (hediam n w) hd).trans_eq ?_
      simp_rw [hrpow n]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow,
        ENNReal.ofReal_one]
  · rw [← show -Real.log (2 : ℕ) / Real.log (1 / p) = Real.log 2 / Real.log p by
      rw [Nat.cast_ofNat, one_div, Real.log_inv, neg_div_neg_eq]]
    refine Dynamics.le_dimH_of_affine_ifs (T := middleAlphaIFS p) le_rfl (by positivity)
      ((div_lt_one hp0).mpr hp1) (middleAlphaIFS_slope p)
      (fun i ↦ by
        simp only [middleAlphaIFS, zero_div, zero_add]; split_ifs
        · rfl
        · exact sub_nonneg.mpr ((div_le_one hp0).mpr hp1.le))
      (fun i ↦ by
        simp only [middleAlphaIFS]; split_ifs
        · exact (div_le_one hp0).mpr hp1.le
        · linarith)
      (fun i j hij ↦ ?_) (fun α x hx ↦ ?_)
    · have hsep : 1 / p < 1 - 1 / p := by linarith [one_div_lt_one_div_of_lt zero_lt_two hp]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · left; simpa [middleAlphaIFS] using hsep
      · right; simpa [middleAlphaIFS] using hsep
      · exact absurd rfl hij
    · let b : ℕ → Bool := fun k ↦ decide (α k = 1)
      have hαeq : (fun k ↦ if b k then (1 : Fin 2) else 0) = α := funext fun k ↦ by
        rcases Nat.eq_zero_or_pos (α k).1 with h0 | h1
        · have : α k = 0 := Fin.ext h0; simp [b, this]
        · have : α k = 1 := Fin.ext (by have := (α k).2; omega); simp [b, this]
      have hbnd : ∀ n : ℕ, |x - middleAlphaCode p b| ≤ (1 / p) ^ n := fun n ↦ by
        have hxn := hx n; have hyn := middleAlphaCode_mem_ifsEval_Icc hp n b; rw [hαeq] at hyn
        have hlen := Dynamics.ifsEval_sub (middleAlphaIFS_slope p) n α 1 0
        exact abs_le.mpr ⟨by linarith [hxn.1, hyn.2], by linarith [hxn.2, hyn.1]⟩
      have hzero : |x - middleAlphaCode p b| = 0 := le_antisymm (ge_of_tendsto'
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hp0).mpr hp1)) hbnd)
        (abs_nonneg _)
      exact mem_middleAlphaCantor_iff_exists_code.mpr
        ⟨b, (sub_eq_zero.mp (abs_eq_zero.mp hzero)).symm⟩
/-! ### Bounded gaps, lateral thicknesses $\tau_L, \tau_R$, and Newhouse thickness $\tau$ -/
/-- `(a, b)` is a bounded gap of `K ⊆ ℝ` when `a < b`, `a ∈ K`, `b ∈ K`, and `Disjoint (Ioo a b) K`.
-/
def IsBoundedGap (K : Set ℝ) (a b : ℝ) : Prop := a < b ∧ a ∈ K ∧ b ∈ K ∧ Disjoint (Set.Ioo a b) K
lemma isBoundedGap_def (K : Set ℝ) (a b : ℝ) :
    IsBoundedGap K a b = (a < b ∧ a ∈ K ∧ b ∈ K ∧ Disjoint (Set.Ioo a b) K) := rfl
@[simp, grind =] lemma isBoundedGap_iff {K : Set ℝ} {a b : ℝ} :
    IsBoundedGap K a b ↔ a < b ∧ a ∈ K ∧ b ∈ K ∧ Disjoint (Set.Ioo a b) K := Iff.rfl
lemma IsBoundedGap.eq_or_le_or_le {K : Set ℝ} {a b c d : ℝ} (hab : IsBoundedGap K a b)
    (hcd : IsBoundedGap K c d) : (a = c ∧ b = d) ∨ b ≤ c ∨ d ≤ a := by
  rcases le_or_gt b c with hbc | hcb; · exact Or.inr (Or.inl hbc)
  rcases le_or_gt d a with hda | had; · exact Or.inr (Or.inr hda)
  have hac : a = c := (lt_trichotomy a c).elim
    (fun hlt ↦ False.elim (Set.disjoint_left.mp hab.2.2.2 ⟨hlt, hcb⟩ hcd.2.1))
    (fun h ↦ h.elim id fun hgt ↦ False.elim (Set.disjoint_left.mp hcd.2.2.2 ⟨hgt, had⟩ hab.2.1))
  have hbd : b = d := (lt_trichotomy b d).elim
    (fun hlt ↦ False.elim (Set.disjoint_left.mp hcd.2.2.2 ⟨hac ▸ hab.1, hlt⟩ hab.2.2.1))
    (fun h ↦ h.elim id fun hgt ↦ False.elim (Set.disjoint_left.mp hab.2.2.2 ⟨had, hgt⟩ hcd.2.2.1))
  exact Or.inl ⟨hac, hbd⟩
/-- For closed `K ⊆ ℝ`, `U = Ioo a b` for a bounded gap `(a, b)` iff `U` is a bounded connected
component of `Kᶜ`. -/
theorem exists_isBoundedGap_iff_bounded_connectedComponentIn_compl {K U : Set ℝ} (hK : IsClosed K) :
    (∃ a b : ℝ, IsBoundedGap K a b ∧ U = Set.Ioo a b) ↔
      ∃ x ∈ Kᶜ, U = connectedComponentIn Kᶜ x ∧ Bornology.IsBounded U := by
  constructor
  · rintro ⟨a, b, ⟨hab, haK, hbK, hdisj⟩, rfl⟩
    let m := (a + b) / 2
    have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hsub : Set.Ioo a b ⊆ Kᶜ := Set.subset_compl_iff_disjoint_right.mpr hdisj
    refine ⟨m, hsub hm, le_antisymm
      ((isConnected_Ioo hab).isPreconnected.subset_connectedComponentIn hm hsub) fun z hz ↦ ?_,
      Metric.isBounded_Ioo a b⟩
    have hzc := connectedComponentIn_subset Kᶜ m; have hm_c := mem_connectedComponentIn (hsub hm)
    exact ⟨by by_contra hna; push Not at hna
              exact hzc (isPreconnected_connectedComponentIn.Icc_subset hz hm_c ⟨hna, hm.1.le⟩) haK,
      by by_contra hnb; push Not at hnb
         exact hzc (isPreconnected_connectedComponentIn.Icc_subset hm_c hz ⟨hm.2.le, hnb⟩) hbK⟩
  · rintro ⟨x, hx, rfl, hbnd⟩
    let C := connectedComponentIn Kᶜ x
    have hC_open : IsOpen C := hK.isOpen_compl.connectedComponentIn
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hC_sub : C ⊆ Kᶜ := connectedComponentIn_subset Kᶜ x; let a := sInf C; let b := sSup C
    obtain ⟨ε, hε, hx_nhd⟩ := Metric.isOpen_iff.mp hC_open x hxC
    have hxl : x - ε / 2 ∈ C :=
      hx_nhd (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hxr : x + ε / 2 ∈ C :=
      hx_nhd (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hab : a < b := by linarith [csInf_le hbnd.bddBelow hxl, le_csSup hbnd.bddAbove hxr]
    have hC_eq : C = Set.Ioo a b := Set.ext fun z ↦ ⟨fun hz ↦ by
      obtain ⟨δ, hδ, hz_nhd⟩ := Metric.isOpen_iff.mp hC_open z hz
      have hzl : z - δ / 2 ∈ C :=
        hz_nhd (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have hzr : z + δ / 2 ∈ C :=
        hz_nhd (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hbnd.bddBelow hzl) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hbnd.bddAbove hzr)⟩, fun ⟨haz, hzb⟩ ↦ by
      obtain ⟨u, huC, huz⟩ := exists_lt_of_csInf_lt ⟨x, hxC⟩ haz
      obtain ⟨v, hvC, hzv⟩ := exists_lt_of_lt_csSup ⟨x, hxC⟩ hzb
      exact isPreconnected_connectedComponentIn.Icc_subset huC hvC ⟨huz.le, hzv.le⟩⟩
    have hxI : x ∈ Set.Ioo a b := hC_eq ▸ hxC
    have haK : a ∈ K := by
      by_contra ha_not
      obtain ⟨δ, hδ, ha_nhd⟩ := Metric.isOpen_iff.mp hK.isOpen_compl a ha_not
      have hV : Set.Ioo (a - δ / 2) b ⊆ Kᶜ := fun w hw ↦ (lt_or_ge w (a + δ / 2)).elim
        (fun hwl ↦ ha_nhd (Metric.mem_ball.mpr (abs_sub_lt_iff.mpr
          ⟨by linarith [hwl], by linarith [hw.1]⟩)))
        (fun hwr ↦ hC_sub (hC_eq.symm ▸ ⟨by linarith, hw.2⟩))
      have hmem : a - δ / 4 ∈ Set.Ioo a b :=
        hC_eq ▸ isPreconnected_Ioo.subset_connectedComponentIn ⟨by linarith [hxI.1], hxI.2⟩
          hV ⟨by linarith, by linarith⟩
      linarith [hmem.1]
    have hbK : b ∈ K := by
      by_contra hb_not
      obtain ⟨δ, hδ, hb_nhd⟩ := Metric.isOpen_iff.mp hK.isOpen_compl b hb_not
      have hV : Set.Ioo a (b + δ / 2) ⊆ Kᶜ := fun w hw ↦ (le_or_gt w (b - δ / 2)).elim
        (fun hwl ↦ hC_sub (hC_eq.symm ▸ ⟨hw.1, by linarith⟩))
        (fun hwr ↦ hb_nhd (Metric.mem_ball.mpr (abs_sub_lt_iff.mpr
          ⟨by linarith [hw.2], by linarith [hwr]⟩)))
      have hmem : b + δ / 4 ∈ Set.Ioo a b :=
        hC_eq ▸ isPreconnected_Ioo.subset_connectedComponentIn ⟨hxI.1, by linarith [hxI.2]⟩
          hV ⟨by linarith, by linarith⟩
      linarith [hmem.2]
    exact ⟨a, b, ⟨hab, haK, hbK, Set.subset_compl_iff_disjoint_right.mp (hC_eq ▸ hC_sub)⟩, hC_eq⟩
theorem exists_isBoundedGap_of_isCantorSet {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    ∃ a b : ℝ, IsBoundedGap K a b := by
  have hB := hK.isCompact.bddBelow; have hA := hK.isCompact.bddAbove
  let m := sInf K; let M := sSup K
  have hm := hK.isClosed.csInf_mem hK.nonempty hB; have hM := hK.isClosed.csSup_mem hK.nonempty hA
  have hlt : m < M := (lt_or_eq_of_le (csInf_le hB hM)).resolve_right fun heq ↦ by
    have hsing : K = {m} := Set.ext fun x ↦ ⟨fun hx ↦ Set.mem_singleton_iff.mpr
      (by have : m = M := heq; linarith [le_csSup hA hx, csInf_le hB hx]), fun h ↦ h.symm ▸ hm⟩
    exact Descriptive.not_isCantorSet_singleton m (hsing ▸ hK)
  obtain ⟨x, hxI, hxK⟩ := Set.not_subset.mp fun hsub ↦
    hlt.ne ((hK.isTotallyDisconnected _ hsub isPreconnected_Icc) ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩)
  have hmx : m < x := lt_of_le_of_ne hxI.1 fun h ↦ hxK (h ▸ hm)
  have hxM : x < M := lt_of_le_of_ne hxI.2 fun h ↦ hxK (h.symm ▸ hM)
  have hbnd : Bornology.IsBounded (connectedComponentIn Kᶜ x) :=
    (Metric.isBounded_Ioo m M).subset fun z hz ↦
      ⟨by by_contra hnm; push Not at hnm; exact connectedComponentIn_subset Kᶜ x
            (isPreconnected_connectedComponentIn.Icc_subset hz (mem_connectedComponentIn hxK)
              ⟨hnm, hmx.le⟩) hm,
       by by_contra hnM; push Not at hnM; exact connectedComponentIn_subset Kᶜ x
            (isPreconnected_connectedComponentIn.Icc_subset (mem_connectedComponentIn hxK) hz
              ⟨hxM.le, hnM⟩) hM⟩
  obtain ⟨a, b, hab, -⟩ :=
    (exists_isBoundedGap_iff_bounded_connectedComponentIn_compl hK.isClosed).mpr ⟨x, hxK, rfl, hbnd⟩
  exact ⟨a, b, hab⟩
/-- Left endpoint of the left bridge interval $L_U$ separating $(a, b)$ from larger gaps. -/
noncomputable def leftBridgeEnd (K : Set ℝ) (a b : ℝ) : ℝ :=
  sSup ({sInf K} ∪ {d : ℝ | ∃ c : ℝ, IsBoundedGap K c d ∧ d ≤ a ∧ b - a < d - c})
lemma leftBridgeEnd_def (K : Set ℝ) (a b : ℝ) : leftBridgeEnd K a b =
    sSup ({sInf K} ∪ {d : ℝ | ∃ c : ℝ, IsBoundedGap K c d ∧ d ≤ a ∧ b - a < d - c}) := rfl
/-- Right endpoint of the right bridge interval $R_U$ separating $(a, b)$ from larger gaps. -/
noncomputable def rightBridgeEnd (K : Set ℝ) (a b : ℝ) : ℝ :=
  sInf ({sSup K} ∪ {c : ℝ | ∃ d : ℝ, IsBoundedGap K c d ∧ b ≤ c ∧ b - a < d - c})
lemma rightBridgeEnd_def (K : Set ℝ) (a b : ℝ) : rightBridgeEnd K a b =
    sInf ({sSup K} ∪ {c : ℝ | ∃ d : ℝ, IsBoundedGap K c d ∧ b ≤ c ∧ b - a < d - c}) := rfl
/-- Left gap thickness $\tau_L(U) = |L_U| / |U|$. -/
noncomputable def leftGapThickness (K : Set ℝ) (a b : ℝ) : ℝ := (a - leftBridgeEnd K a b) / (b - a)
lemma leftGapThickness_def (K : Set ℝ) (a b : ℝ) :
    leftGapThickness K a b = (a - leftBridgeEnd K a b) / (b - a) := rfl
@[simp, grind =] lemma leftGapThickness_apply (K : Set ℝ) (a b : ℝ) :
    leftGapThickness K a b = (a - leftBridgeEnd K a b) / (b - a) := rfl
/-- Right gap thickness $\tau_R(U) = |R_U| / |U|$. -/
noncomputable def rightGapThickness (K : Set ℝ) (a b : ℝ) : ℝ :=
  (rightBridgeEnd K a b - b) / (b - a)
lemma rightGapThickness_def (K : Set ℝ) (a b : ℝ) :
    rightGapThickness K a b = (rightBridgeEnd K a b - b) / (b - a) := rfl
@[simp, grind =] lemma rightGapThickness_apply (K : Set ℝ) (a b : ℝ) :
    rightGapThickness K a b = (rightBridgeEnd K a b - b) / (b - a) := rfl
/-- Left thickness $\tau_L(K) = \inf_U \tau_L(U)$ over all bounded gaps $U = (a, b)$ of `K`. -/
noncomputable def leftThickness (K : Set ℝ) : ℝ :=
  sInf {t : ℝ | ∃ a b : ℝ, IsBoundedGap K a b ∧ t = leftGapThickness K a b}
lemma leftThickness_def (K : Set ℝ) :
    leftThickness K = sInf {t : ℝ | ∃ a b : ℝ, IsBoundedGap K a b ∧ t = leftGapThickness K a b} :=
  rfl
/-- Right thickness $\tau_R(K) = \inf_U \tau_R(U)$ over all bounded gaps $U = (a, b)$ of `K`. -/
noncomputable def rightThickness (K : Set ℝ) : ℝ :=
  sInf {t : ℝ | ∃ a b : ℝ, IsBoundedGap K a b ∧ t = rightGapThickness K a b}
lemma rightThickness_def (K : Set ℝ) :
    rightThickness K = sInf {t : ℝ | ∃ a b : ℝ, IsBoundedGap K a b ∧ t = rightGapThickness K a b} :=
  rfl
/-- Newhouse thickness $\tau(K) = \min(\tau_R(K), \tau_L(K))$ of `K ⊆ ℝ`. -/
noncomputable def newhouseThickness (K : Set ℝ) : ℝ := min (rightThickness K) (leftThickness K)
lemma newhouseThickness_def (K : Set ℝ) :
    newhouseThickness K = min (rightThickness K) (leftThickness K) := rfl
@[simp, grind =] lemma newhouseThickness_apply (K : Set ℝ) :
    newhouseThickness K = min (rightThickness K) (leftThickness K) := rfl
/-! #### `sSup`/`sInf` nonemptiness and boundedness guards for Cantor sets -/
theorem nonempty_leftBridgeSet (K : Set ℝ) (a b : ℝ) :
    ({sInf K} ∪ {d : ℝ | ∃ c : ℝ, IsBoundedGap K c d ∧ d ≤ a ∧ b - a < d - c}).Nonempty :=
  ⟨sInf K, Or.inl rfl⟩
theorem bddAbove_leftBridgeSet {K : Set ℝ} (hB : BddBelow K) {a : ℝ} (ha : a ∈ K) (b : ℝ) :
    BddAbove ({sInf K} ∪ {d : ℝ | ∃ c : ℝ, IsBoundedGap K c d ∧ d ≤ a ∧ b - a < d - c}) :=
  ⟨a, fun _ h ↦ h.elim (fun hd ↦ hd.symm ▸ csInf_le hB ha) fun ⟨_, _, hda, _⟩ ↦ hda⟩
theorem nonempty_rightBridgeSet (K : Set ℝ) (a b : ℝ) :
    ({sSup K} ∪ {c : ℝ | ∃ d : ℝ, IsBoundedGap K c d ∧ b ≤ c ∧ b - a < d - c}).Nonempty :=
  ⟨sSup K, Or.inl rfl⟩
theorem bddBelow_rightBridgeSet {K : Set ℝ} (hA : BddAbove K) (a : ℝ) {b : ℝ} (hb : b ∈ K) :
    BddBelow ({sSup K} ∪ {c : ℝ | ∃ d : ℝ, IsBoundedGap K c d ∧ b ≤ c ∧ b - a < d - c}) :=
  ⟨b, fun _ h ↦ h.elim (fun hc ↦ hc.symm ▸ le_csSup hA hb) fun ⟨_, _, hbc, _⟩ ↦ hbc⟩
lemma leftBridgeEnd_bounds {K : Set ℝ} (hB : BddBelow K) {a b : ℝ} (hab : IsBoundedGap K a b) :
    sInf K ≤ leftBridgeEnd K a b ∧ leftBridgeEnd K a b ≤ a ∧ 0 ≤ leftGapThickness K a b := by
  have h1 : sInf K ≤ leftBridgeEnd K a b :=
    le_csSup (bddAbove_leftBridgeSet hB hab.2.1 b) (Or.inl rfl)
  have h2 : leftBridgeEnd K a b ≤ a := csSup_le (nonempty_leftBridgeSet K a b)
    (fun _ h ↦ h.elim (fun hd ↦ hd.symm ▸ csInf_le hB hab.2.1) fun ⟨_, _, hda, _⟩ ↦ hda)
  exact ⟨h1, h2, div_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hab.1.le)⟩
lemma rightBridgeEnd_bounds {K : Set ℝ} (hA : BddAbove K) {a b : ℝ} (hab : IsBoundedGap K a b) :
    b ≤ rightBridgeEnd K a b ∧ rightBridgeEnd K a b ≤ sSup K ∧ 0 ≤ rightGapThickness K a b := by
  have h1 : b ≤ rightBridgeEnd K a b := le_csInf (nonempty_rightBridgeSet K a b)
    (fun _ h ↦ h.elim (fun hc ↦ hc.symm ▸ le_csSup hA hab.2.2.1) fun ⟨_, _, hbc, _⟩ ↦ hbc)
  have h2 : rightBridgeEnd K a b ≤ sSup K :=
    csInf_le (bddBelow_rightBridgeSet hA a hab.2.2.1) (Or.inl rfl)
  exact ⟨h1, h2, div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hab.1.le)⟩
theorem nonempty_leftThicknessSet_of_isCantorSet {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    {t : ℝ | ∃ a b : ℝ, IsBoundedGap K a b ∧ t = leftGapThickness K a b}.Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_isBoundedGap_of_isCantorSet hK
  exact ⟨leftGapThickness K a b, a, b, hab, rfl⟩
theorem bddBelow_leftThicknessSet {K : Set ℝ} (hB : BddBelow K) :
    BddBelow {t : ℝ | ∃ a b : ℝ, IsBoundedGap K a b ∧ t = leftGapThickness K a b} :=
  ⟨0, by rintro _ ⟨a, b, hab, rfl⟩; exact (leftBridgeEnd_bounds hB hab).2.2⟩
theorem nonempty_rightThicknessSet_of_isCantorSet {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    {t : ℝ | ∃ a b : ℝ, IsBoundedGap K a b ∧ t = rightGapThickness K a b}.Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_isBoundedGap_of_isCantorSet hK
  exact ⟨rightGapThickness K a b, a, b, hab, rfl⟩
theorem bddBelow_rightThicknessSet {K : Set ℝ} (hA : BddAbove K) :
    BddBelow {t : ℝ | ∃ a b : ℝ, IsBoundedGap K a b ∧ t = rightGapThickness K a b} :=
  ⟨0, by rintro _ ⟨a, b, hab, rfl⟩; exact (rightBridgeEnd_bounds hA hab).2.2⟩
lemma leftThickness_nonneg_of_isCantorSet {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    0 ≤ leftThickness K :=
  le_csInf (nonempty_leftThicknessSet_of_isCantorSet hK)
    (by rintro _ ⟨a, b, hab, rfl⟩; exact (leftBridgeEnd_bounds hK.isCompact.bddBelow hab).2.2)
lemma rightThickness_nonneg_of_isCantorSet {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    0 ≤ rightThickness K :=
  le_csInf (nonempty_rightThicknessSet_of_isCantorSet hK)
    (by rintro _ ⟨a, b, hab, rfl⟩; exact (rightBridgeEnd_bounds hK.isCompact.bddAbove hab).2.2)
/-! #### Central-gap upper bounds for two-branch regular Cantor presentations -/
namespace RegularCantorPresentation
theorem isBoundedGap_central (P : RegularCantorPresentation 2) (hord : P.rightEnd 0 < P.leftEnd 1) :
    IsBoundedGap P.cantorSet (P.rightEnd 0) (P.leftEnd 1) := by
  refine ⟨hord, P.rightEnd_mem_cantorSet 0, P.leftEnd_mem_cantorSet 1,
    Set.disjoint_left.mpr fun x hx hK ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_markovDomain.mp (P.cantorSet_subset_markovDomain hK); fin_cases i
  · change x ∈ Set.Icc (P.leftEnd 0) (P.rightEnd 0) at hxi; linarith [hx.1, hxi.2]
  · change x ∈ Set.Icc (P.leftEnd 1) (P.rightEnd 1) at hxi; linarith [hx.2, hxi.1]
private lemma sInf_cantorSet_two (P : RegularCantorPresentation 2)
    (hord : P.rightEnd 0 < P.leftEnd 1) : sInf P.cantorSet = P.leftEnd 0 := by
  have hmem := P.leftEnd_mem_cantorSet 0
  refine le_antisymm (csInf_le P.isCantorSet.isCompact.bddBelow hmem)
    (le_csInf ⟨P.leftEnd 0, hmem⟩ fun x hx ↦ ?_)
  obtain ⟨i, hxi⟩ := mem_markovDomain.mp (P.cantorSet_subset_markovDomain hx); fin_cases i
  · change x ∈ Set.Icc (P.leftEnd 0) (P.rightEnd 0) at hxi; exact hxi.1
  · change x ∈ Set.Icc (P.leftEnd 1) (P.rightEnd 1) at hxi; linarith [P.lt_end 0, hord, hxi.1]
private lemma sSup_cantorSet_two (P : RegularCantorPresentation 2)
    (hord : P.rightEnd 0 < P.leftEnd 1) : sSup P.cantorSet = P.rightEnd 1 := by
  have hmem := P.rightEnd_mem_cantorSet 1
  refine le_antisymm (csSup_le ⟨P.rightEnd 1, hmem⟩ fun x hx ↦ ?_)
    (le_csSup P.isCantorSet.isCompact.bddAbove hmem)
  obtain ⟨i, hxi⟩ := mem_markovDomain.mp (P.cantorSet_subset_markovDomain hx); fin_cases i
  · change x ∈ Set.Icc (P.leftEnd 0) (P.rightEnd 0) at hxi; linarith [P.lt_end 1, hord, hxi.2]
  · change x ∈ Set.Icc (P.leftEnd 1) (P.rightEnd 1) at hxi; exact hxi.2
theorem leftThickness_le_central_gap (P : RegularCantorPresentation 2)
    (hord : P.rightEnd 0 < P.leftEnd 1) :
    leftThickness P.cantorSet ≤ (P.rightEnd 0 - P.leftEnd 0) / (P.leftEnd 1 - P.rightEnd 0) := by
  have hgap := P.isBoundedGap_central hord
  have hbr : P.leftEnd 0 ≤ leftBridgeEnd P.cantorSet (P.rightEnd 0) (P.leftEnd 1) :=
    P.sInf_cantorSet_two hord ▸ (leftBridgeEnd_bounds P.isCantorSet.isCompact.bddBelow hgap).1
  refine (csInf_le (bddBelow_leftThicknessSet P.isCantorSet.isCompact.bddBelow)
    ⟨P.rightEnd 0, P.leftEnd 1, hgap, rfl⟩).trans ?_
  rw [leftGapThickness_apply]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hbr _) (sub_pos.mpr hord).le
theorem rightThickness_le_central_gap (P : RegularCantorPresentation 2)
    (hord : P.rightEnd 0 < P.leftEnd 1) :
    rightThickness P.cantorSet ≤ (P.rightEnd 1 - P.leftEnd 1) / (P.leftEnd 1 - P.rightEnd 0) := by
  have hgap := P.isBoundedGap_central hord
  have hbr : rightBridgeEnd P.cantorSet (P.rightEnd 0) (P.leftEnd 1) ≤ P.rightEnd 1 :=
    P.sSup_cantorSet_two hord ▸ (rightBridgeEnd_bounds P.isCantorSet.isCompact.bddAbove hgap).2.1
  refine (csInf_le (bddBelow_rightThicknessSet P.isCantorSet.isCompact.bddAbove)
    ⟨P.rightEnd 0, P.leftEnd 1, hgap, rfl⟩).trans ?_
  rw [rightGapThickness_apply]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hbr _) (sub_pos.mpr hord).le
end RegularCantorPresentation
/-! #### Reflection symmetry and exact thicknesses of `middleAlphaCantor p` -/
private lemma isBoundedGap_image_one_sub {K : Set ℝ} {a b : ℝ} :
    IsBoundedGap ((fun x ↦ 1 - x) '' K) a b ↔ IsBoundedGap K (1 - b) (1 - a) := by
  simp only [isBoundedGap_iff, Set.mem_image]; constructor
  · rintro ⟨hab, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hdisj⟩
    exact ⟨by linarith, by simpa using hv, by simpa using hu, Set.disjoint_left.mpr fun x hx hxK ↦
      Set.disjoint_left.mp hdisj ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨x, hxK, rfl⟩⟩
  · rintro ⟨hab, hbK, haK, hdisj⟩
    exact ⟨by linarith, ⟨1 - a, haK, by ring⟩, ⟨1 - b, hbK, by ring⟩,
      Set.disjoint_left.mpr fun x hx ⟨y, hyK, hyx⟩ ↦
        Set.disjoint_left.mp hdisj ⟨by linarith [hx.2, hyx], by linarith [hx.1, hyx]⟩ hyK⟩
private lemma rightGapThickness_image_one_sub {K : Set ℝ} (hne : K.Nonempty) (hB : BddBelow K)
    {a b : ℝ} (hab : IsBoundedGap ((fun x ↦ 1 - x) '' K) a b) :
    rightGapThickness ((fun x ↦ 1 - x) '' K) a b = leftGapThickness K (1 - b) (1 - a) := by
  have hab' := isBoundedGap_image_one_sub.mp hab
  have hsup : sSup ((fun x ↦ 1 - x) '' K) = 1 - sInf K := by
    refine le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦ by linarith [csInf_le hB hx]) ?_
    obtain ⟨m, hm⟩ := hB
    have hA : BddAbove ((fun x ↦ 1 - x) '' K) := ⟨1 - m, fun _ ⟨x, hx, h⟩ ↦ by linarith [hm hx]⟩
    linarith [le_csInf hne fun x hx ↦ show 1 - sSup ((fun x ↦ 1 - x) '' K) ≤ x by
      linarith [le_csSup hA ⟨x, hx, rfl⟩]]
  let SL := {sInf K} ∪ {d : ℝ | ∃ c, IsBoundedGap K c d ∧ d ≤ 1 - b ∧ (1 - a) - (1 - b) < d - c}
  let SR := {sSup ((fun x ↦ 1 - x) '' K)} ∪
    {c : ℝ | ∃ d, IsBoundedGap ((fun x ↦ 1 - x) '' K) c d ∧ b ≤ c ∧ b - a < d - c}
  have hSR_eq : SR = (fun u ↦ 1 - u) '' SL := by
    ext z; simp only [SR, SL, hsup, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_image, isBoundedGap_image_one_sub]; constructor
    · rintro (rfl | ⟨d, hcd, hbz, hlen⟩)
      · exact ⟨sInf K, Or.inl rfl, rfl⟩
      · exact ⟨1 - z, Or.inr ⟨1 - d, hcd, by linarith, by linarith⟩, by ring⟩
    · rintro ⟨u, rfl | ⟨c, hcd, hub, hlen⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨1 - c, by simpa using hcd, by linarith, by linarith⟩
  have hSL_bdd : BddAbove SL := bddAbove_leftBridgeSet hB hab'.2.1 (1 - a)
  have hSR_bdd : BddBelow SR := ⟨b, by
    rw [hSR_eq]; rintro _ ⟨u, hu, rfl⟩
    linarith [(le_csSup hSL_bdd hu).trans (leftBridgeEnd_bounds hB hab').2.1]⟩
  have hbr : rightBridgeEnd ((fun x ↦ 1 - x) '' K) a b = 1 - leftBridgeEnd K (1 - b) (1 - a) := by
    change sInf SR = 1 - sSup SL; refine le_antisymm ?_ ?_
    · have hle : sSup SL ≤ 1 - sInf SR := csSup_le (nonempty_leftBridgeSet K (1 - b) (1 - a))
        fun u hu ↦ by linarith [csInf_le hSR_bdd (by rw [hSR_eq]; exact ⟨u, hu, rfl⟩)]
      linarith
    · refine le_csInf (nonempty_rightBridgeSet _ a b) fun z hz ↦ ?_
      rw [hSR_eq] at hz; obtain ⟨u, hu, rfl⟩ := hz; linarith [le_csSup hSL_bdd hu]
  rw [rightGapThickness_apply, leftGapThickness_apply, hbr]; ring
private lemma rightThickness_image_one_sub {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    rightThickness ((fun x ↦ 1 - x) '' K) = leftThickness K := by
  rw [rightThickness_def, leftThickness_def]; congr 1; ext t
  refine ⟨fun ⟨a, b, hab, ht⟩ ↦ ⟨1 - b, 1 - a, isBoundedGap_image_one_sub.mp hab,
      ht.trans (rightGapThickness_image_one_sub hK.nonempty hK.isCompact.bddBelow hab)⟩,
    fun ⟨a, b, hab, ht⟩ ↦ ?_⟩
  have hab' : IsBoundedGap ((fun x ↦ 1 - x) '' K) (1 - b) (1 - a) := by
    rw [isBoundedGap_image_one_sub]; simpa using hab
  exact ⟨1 - b, 1 - a, hab', ht.trans
    (by simpa using (rightGapThickness_image_one_sub hK.nonempty hK.isCompact.bddBelow hab').symm)⟩
private lemma isBoundedGap_central_middleAlpha {p : ℝ} (hp : 2 < p) :
    IsBoundedGap (middleAlphaCantor p) (1 / p) (1 - 1 / p) := by
  have hord : (middleAlphaPresentation p hp).rightEnd 0 <
      (middleAlphaPresentation p hp).leftEnd 1 := by
    simp only [middleAlphaPresentation_rightEnd, middleAlphaPresentation_leftEnd, Fin.val_zero,
      ↓reduceIte, Fin.val_one, one_ne_zero]
    linarith [one_div_lt_one_div_of_lt zero_lt_two hp]
  simpa using (middleAlphaPresentation p hp).isBoundedGap_central hord
private lemma sInf_middleAlphaCantor {p : ℝ} (hp : 2 < p) : sInf (middleAlphaCantor p) = 0 := by
  have hord : (middleAlphaPresentation p hp).rightEnd 0 <
      (middleAlphaPresentation p hp).leftEnd 1 := by
    simp only [middleAlphaPresentation_rightEnd, middleAlphaPresentation_leftEnd, Fin.val_zero,
      ↓reduceIte, Fin.val_one, one_ne_zero]
    linarith [one_div_lt_one_div_of_lt zero_lt_two hp]
  simpa using (middleAlphaPresentation p hp).sInf_cantorSet_two hord
private lemma mem_middleAlphaCantor_mul_of_le_one_div {p x : ℝ} (hp : 2 < p)
    (hx : x ∈ middleAlphaCantor p) (hle : x ≤ 1 / p) : p * x ∈ middleAlphaCantor p := by
  have hlt : 1 / p < 1 - 1 / p := by linarith [one_div_lt_one_div_of_lt zero_lt_two hp]
  obtain ⟨b, rfl⟩ := mem_middleAlphaCantor_iff_exists_code.mp hx
  rcases middleAlphaCode_mem_left_or_right hp b with ⟨-, hmem⟩ | ⟨-, hmem⟩
  · have h := middleAlphaMap_middleAlphaCode hp b; rw [middleAlphaMap_eq_left hp hmem] at h
    exact mem_middleAlphaCantor_iff_exists_code.mpr ⟨fun i ↦ b (i + 1), h.symm⟩
  · exfalso; linarith [hmem.1]
private lemma mem_middleAlphaCantor_mul_sub_of_ge {p x : ℝ} (hp : 2 < p)
    (hx : x ∈ middleAlphaCantor p) (hge : 1 - 1 / p ≤ x) : p * x - p + 1 ∈ middleAlphaCantor p := by
  have hlt : 1 / p < 1 - 1 / p := by linarith [one_div_lt_one_div_of_lt zero_lt_two hp]
  obtain ⟨b, rfl⟩ := mem_middleAlphaCantor_iff_exists_code.mp hx
  rcases middleAlphaCode_mem_left_or_right hp b with ⟨-, hmem⟩ | ⟨-, hmem⟩
  · exfalso; linarith [hmem.2]
  · have h := middleAlphaMap_middleAlphaCode hp b; rw [middleAlphaMap_eq_right hp hmem] at h
    exact mem_middleAlphaCantor_iff_exists_code.mpr ⟨fun i ↦ b (i + 1), h.symm⟩
private lemma isBoundedGap_mul_left_iff {p a b : ℝ} (hp : 2 < p) (hb : b ≤ 1 / p) :
    IsBoundedGap (middleAlphaCantor p) a b ↔
      IsBoundedGap (middleAlphaCantor p) (p * a) (p * b) := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun ⟨hab, haK, hbK, hdisj⟩ ↦ ⟨mul_lt_mul_of_pos_left hab hp0,
    mem_middleAlphaCantor_mul_of_le_one_div hp haK (hab.le.trans hb),
    mem_middleAlphaCantor_mul_of_le_one_div hp hbK hb, Set.disjoint_left.mpr fun y hy hyK ↦ ?_⟩,
    fun ⟨hab', ha'K, hb'K, hdisj'⟩ ↦ ⟨lt_of_mul_lt_mul_left hab' hp0.le,
      by rw [← mul_div_cancel_left₀ a hp0.ne', middleAlphaCantor_eq_union_images hp]
         exact Or.inl ⟨p * a, ha'K, rfl⟩,
      by rw [← mul_div_cancel_left₀ b hp0.ne', middleAlphaCantor_eq_union_images hp]
         exact Or.inl ⟨p * b, hb'K, rfl⟩,
      Set.disjoint_left.mpr fun x hx hxK ↦ Set.disjoint_left.mp hdisj'
        ⟨mul_lt_mul_of_pos_left hx.1 hp0, mul_lt_mul_of_pos_left hx.2 hp0⟩
        (mem_middleAlphaCantor_mul_of_le_one_div hp hxK (hx.2.le.trans hb))⟩⟩
  have hydiv : y / p ∈ middleAlphaCantor p := by
    rw [middleAlphaCantor_eq_union_images hp]; exact Or.inl ⟨y, hyK, rfl⟩
  exact Set.disjoint_left.mp hdisj
    ⟨(lt_div_iff₀ hp0).mpr (by linarith [hy.1]), (div_lt_iff₀ hp0).mpr (by linarith [hy.2])⟩ hydiv
private lemma isBoundedGap_mul_right_iff {p a b : ℝ} (hp : 2 < p) (ha : 1 - 1 / p ≤ a) :
    IsBoundedGap (middleAlphaCantor p) a b ↔
      IsBoundedGap (middleAlphaCantor p) (p * a - p + 1) (p * b - p + 1) := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun ⟨hab, haK, hbK, hdisj⟩ ↦ ⟨by nlinarith,
    mem_middleAlphaCantor_mul_sub_of_ge hp haK ha,
    mem_middleAlphaCantor_mul_sub_of_ge hp hbK (ha.trans hab.le),
    Set.disjoint_left.mpr fun y hy hyK ↦ ?_⟩, fun ⟨hab', ha'K, hb'K, hdisj'⟩ ↦ ?_⟩
  · let x := y / p + (1 - 1 / p)
    have hxK : x ∈ middleAlphaCantor p := by
      rw [middleAlphaCantor_eq_union_images hp]; exact Or.inr ⟨y, hyK, rfl⟩
    have hxy : p * x - p + 1 = y := by dsimp [x]; field_simp; ring
    exact Set.disjoint_left.mp hdisj ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩ hxK
  · refine ⟨by nlinarith,
      by rw [← show (p * a - p + 1) / p + (1 - 1 / p) = a by field_simp; ring,
           middleAlphaCantor_eq_union_images hp]; exact Or.inr ⟨p * a - p + 1, ha'K, rfl⟩,
      by rw [← show (p * b - p + 1) / p + (1 - 1 / p) = b by field_simp; ring,
           middleAlphaCantor_eq_union_images hp]; exact Or.inr ⟨p * b - p + 1, hb'K, rfl⟩,
      Set.disjoint_left.mpr fun x hx hxK ↦ Set.disjoint_left.mp hdisj'
        ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
        (mem_middleAlphaCantor_mul_sub_of_ge hp hxK (ha.trans hx.1.le))⟩
private lemma gap_length_le_central_middleAlpha {p a b : ℝ} (hp : 2 < p)
    (hab : IsBoundedGap (middleAlphaCantor p) a b) : b - a ≤ 1 - 2 / p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hcent_len : (1 - 1 / p) - 1 / p = 1 - 2 / p := by ring
  have h2 : (1 - 2 / p) / p ≤ 1 - 2 / p := div_le_self (middleAlphaRatio_mem_Ioo hp).1.le hp1.le
  have hstep : ∀ (k : ℕ) (c d : ℝ), IsBoundedGap (middleAlphaCantor p) c d →
      (1 / p) ^ k < d - c → d - c ≤ 1 - 2 / p := by
    intro k; induction k with
    | zero =>
      intro c d hcd hgt; rw [pow_zero] at hgt
      linarith [(middleAlphaCantor_subset_Icc hp hcd.2.1).1,
        (middleAlphaCantor_subset_Icc hp hcd.2.2.1).2]
    | succ k ih =>
      intro c d hcd hgt
      have hgt_mul : (1 / p) ^ k < p * (d - c) := by
        rw [pow_succ] at hgt
        have heq : p * ((1 / p) ^ k * (1 / p)) = (1 / p) ^ k := by field_simp
        linarith [mul_lt_mul_of_pos_left hgt hp0]
      rcases hcd.eq_or_le_or_le (isBoundedGap_central_middleAlpha hp) with ⟨rfl, rfl⟩ | hdl | hcr
      · linarith
      · have hle := ih (p * c) (p * d) ((isBoundedGap_mul_left_iff hp hdl).mp hcd) (by linarith)
        have : (p * d - p * c) / p = d - c := by field_simp
        linarith [div_le_div_of_nonneg_right hle hp0.le]
      · have hle := ih (p * c - p + 1) (p * d - p + 1)
          ((isBoundedGap_mul_right_iff hp hcr).mp hcd) (by linarith)
        have : ((p * d - p + 1) - (p * c - p + 1)) / p = d - c := by field_simp; ring
        linarith [div_le_div_of_nonneg_right hle hp0.le]
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hp0).mpr hp1)).eventually (gt_mem_nhds (sub_pos.mpr hab.1))).exists
  exact hstep k a b hab hk
private lemma leftGapThickness_eq_of_isBoundedGap_middleAlpha {p a b : ℝ} (hp : 2 < p)
    (hab : IsBoundedGap (middleAlphaCantor p) a b) :
    leftGapThickness (middleAlphaCantor p) a b = 1 / (p - 2) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hcent_len : (1 - 1 / p) - 1 / p = 1 - 2 / p := by ring
  have hB := (isCantorSet_middleAlphaCantor hp).isCompact.bddBelow
  have hinf := sInf_middleAlphaCantor hp; have hcent := isBoundedGap_central_middleAlpha hp
  have hind : ∀ (k : ℕ) (u v : ℝ), IsBoundedGap (middleAlphaCantor p) u v →
      (1 / p) ^ k < v - u → leftGapThickness (middleAlphaCantor p) u v = 1 / (p - 2) := by
    intro k; induction k with
    | zero =>
      intro u v huv hgt; rw [pow_zero] at hgt
      linarith [(middleAlphaCantor_subset_Icc hp huv.2.1).1,
        (middleAlphaCantor_subset_Icc hp huv.2.2.1).2]
    | succ k ih =>
      intro u v huv hgt
      have hgt_mul : (1 / p) ^ k < p * (v - u) := by
        rw [pow_succ] at hgt
        have : p * ((1 / p) ^ k * (1 / p)) = (1 / p) ^ k := by field_simp
        linarith [mul_lt_mul_of_pos_left hgt hp0]
      rcases huv.eq_or_le_or_le hcent with ⟨rfl, rfl⟩ | hvl | hur
      · have hbr0 : leftBridgeEnd (middleAlphaCantor p) (1 / p) (1 - 1 / p) = 0 :=
          le_antisymm (csSup_le (nonempty_leftBridgeSet _ _ _) fun _ h ↦
            h.elim (fun hd ↦ (hd.trans hinf).le) fun ⟨_, hcd, _, _⟩ ↦
              False.elim (by linarith [gap_length_le_central_middleAlpha hp hcd]))
            (hinf ▸ (leftBridgeEnd_bounds hB hcent).1)
        rw [leftGapThickness_apply, hbr0, sub_zero, hcent_len,
          show 1 - 2 / p = (p - 2) / p by field_simp [hp0.ne'], div_div_eq_mul_div,
          one_div_mul_cancel hp0.ne']
      · have huv' := (isBoundedGap_mul_left_iff hp hvl).mp huv
        have hbr : leftBridgeEnd (middleAlphaCantor p) u v =
            leftBridgeEnd (middleAlphaCantor p) (p * u) (p * v) / p := by
          let S1 := {sInf (middleAlphaCantor p)} ∪
            {d : ℝ | ∃ c, IsBoundedGap (middleAlphaCantor p) c d ∧ d ≤ u ∧ v - u < d - c}
          let S2 := {sInf (middleAlphaCantor p)} ∪
            {d' : ℝ | ∃ c', IsBoundedGap (middleAlphaCantor p) c' d' ∧
              d' ≤ p * u ∧ p * v - p * u < d' - c'}
          have hS1 : BddAbove S1 := bddAbove_leftBridgeSet hB huv.2.1 v
          have hS2 : BddAbove S2 := bddAbove_leftBridgeSet hB huv'.2.1 (p * v)
          change sSup S1 = sSup S2 / p; refine le_antisymm ?_ ((div_le_iff₀ hp0).mpr ?_)
          · refine csSup_le (nonempty_leftBridgeSet _ u v) ?_; rintro d (rfl | ⟨c, hcd, hdu, hlen⟩)
            · rw [hinf]; exact div_nonneg (hinf ▸ (leftBridgeEnd_bounds hB huv').1) hp0.le
            · have hd' : p * d ∈ S2 := Or.inr ⟨p * c,
                (isBoundedGap_mul_left_iff hp (hdu.trans (huv.1.le.trans hvl))).mp hcd,
                mul_le_mul_of_nonneg_left hdu hp0.le, by nlinarith⟩
              have hdiv := div_le_div_of_nonneg_right (le_csSup hS2 hd') hp0.le
              rwa [mul_div_cancel_left₀ d hp0.ne'] at hdiv
          · rw [mul_comm]; refine csSup_le (nonempty_leftBridgeSet _ (p * u) (p * v)) ?_
            rintro d' (rfl | ⟨c', hc'd', hd'u, hlen'⟩)
            · rw [hinf]; exact mul_nonneg hp0.le (hinf ▸ (leftBridgeEnd_bounds hB huv).1)
            · have hd_le :=
                div_le_div_of_nonneg_right (middleAlphaCantor_subset_Icc hp hc'd'.2.2.1).2 hp0.le
              have hcd : IsBoundedGap (middleAlphaCantor p) (c' / p) (d' / p) := by
                rwa [isBoundedGap_mul_left_iff hp hd_le, mul_div_cancel₀ _ hp0.ne',
                  mul_div_cancel₀ _ hp0.ne']
              have hmem : d' / p ∈ S1 := Or.inr ⟨c' / p, hcd, (div_le_iff₀ hp0).mpr (by linarith),
                by rw [← sub_div]; exact (lt_div_iff₀ hp0).mpr (by linarith)⟩
              have hmul := mul_le_mul_of_nonneg_left (le_csSup hS1 hmem) hp0.le
              rwa [mul_div_cancel₀ _ hp0.ne'] at hmul
        have hth : leftGapThickness (middleAlphaCantor p) u v =
            leftGapThickness (middleAlphaCantor p) (p * u) (p * v) := by
          let L := leftBridgeEnd (middleAlphaCantor p) (p * u) (p * v)
          rw [leftGapThickness_apply, leftGapThickness_apply, hbr]
          change (u - L / p) / (v - u) = (p * u - L) / (p * v - p * u)
          have hvu : v - u ≠ 0 := (sub_pos.mpr huv.1).ne'
          rw [show p * v - p * u = p * (v - u) by ring]; field_simp [hp0.ne', hvu]
        rw [hth]; exact ih (p * u) (p * v) huv' (by linarith)
      · have huv' := (isBoundedGap_mul_right_iff hp hur).mp huv
        have hlen_lt : v - u < (1 - 1 / p) - 1 / p := by
          have hle' := gap_length_le_central_middleAlpha hp huv'
          have hlt1 : (1 - 2 / p) / p < 1 - 2 / p :=
            div_lt_self (middleAlphaRatio_mem_Ioo hp).1 hp1
          have heq : v - u = ((p * v - p + 1) - (p * u - p + 1)) / p := by field_simp; ring
          linarith [heq ▸ div_le_div_of_nonneg_right hle' hp0.le]
        have hbr : leftBridgeEnd (middleAlphaCantor p) u v =
            leftBridgeEnd (middleAlphaCantor p) (p * u - p + 1) (p * v - p + 1) / p +
              (1 - 1 / p) := by
          let S1 := {sInf (middleAlphaCantor p)} ∪
            {d : ℝ | ∃ c, IsBoundedGap (middleAlphaCantor p) c d ∧ d ≤ u ∧ v - u < d - c}
          let S2 := {sInf (middleAlphaCantor p)} ∪
            {d' : ℝ | ∃ c', IsBoundedGap (middleAlphaCantor p) c' d' ∧
              d' ≤ p * u - p + 1 ∧ (p * v - p + 1) - (p * u - p + 1) < d' - c'}
          have hS1 : BddAbove S1 := bddAbove_leftBridgeSet hB huv.2.1 v
          have hS2 : BddAbove S2 := bddAbove_leftBridgeSet hB huv'.2.1 (p * v - p + 1)
          have hge0 : 0 ≤ sSup S2 := hinf ▸ (leftBridgeEnd_bounds hB huv').1
          change sSup S1 = sSup S2 / p + (1 - 1 / p); refine le_antisymm ?_ ?_
          · refine csSup_le (nonempty_leftBridgeSet _ u v) ?_; rintro d (rfl | ⟨c, hcd, hdu, hlen⟩)
            · rw [hinf]; linarith [sub_nonneg.mpr ((div_le_one hp0).mpr hp1.le),
                div_nonneg hge0 hp0.le]
            · rcases hcd.eq_or_le_or_le hcent with ⟨_, rfl⟩ | hdl | hcr
              · linarith [div_nonneg hge0 hp0.le]
              · linarith [one_div_lt_one_div_of_lt zero_lt_two hp, div_nonneg hge0 hp0.le]
              · have hd' : p * d - p + 1 ∈ S2 := Or.inr ⟨p * c - p + 1,
                  (isBoundedGap_mul_right_iff hp hcr).mp hcd, by nlinarith, by nlinarith⟩
                have : (p * d - p + 1) / p + (1 - 1 / p) = d := by field_simp; ring
                linarith [div_le_div_of_nonneg_right (le_csSup hS2 hd') hp0.le]
          · have hmul : sSup S2 ≤ p * (sSup S1 - (1 - 1 / p)) := by
              refine csSup_le (nonempty_leftBridgeSet _ (p * u - p + 1) (p * v - p + 1)) ?_
              rintro d' (rfl | ⟨c', hc'd', hd'u, hlen'⟩)
              · rw [hinf]; exact mul_nonneg hp0.le
                  (sub_nonneg.mpr (le_csSup hS1 (Or.inr ⟨1 / p, hcent, hur, hlen_lt⟩)))
              · let c := c' / p + (1 - 1 / p); let d := d' / p + (1 - 1 / p)
                have hc_ge : 1 - 1 / p ≤ c := by
                  have hc'0 := (middleAlphaCantor_subset_Icc hp hc'd'.2.1).1
                  dsimp [c]; linarith [div_nonneg hc'0 hp0.le]
                have hcd : IsBoundedGap (middleAlphaCantor p) c d := by
                  rwa [isBoundedGap_mul_right_iff hp hc_ge,
                    show p * c - p + 1 = c' by dsimp [c]; field_simp; ring,
                    show p * d - p + 1 = d' by dsimp [d]; field_simp; ring]
                have hdu : d ≤ u := by
                  have : (p * u - p + 1) / p + (1 - 1 / p) = u := by field_simp; ring
                  dsimp [d]; linarith [div_le_div_of_nonneg_right hd'u hp0.le]
                have hlen : v - u < d - c := by
                  rw [show d - c = (d' - c') / p by dsimp [c, d]; ring,
                    show v - u = ((p * v - p + 1) - (p * u - p + 1)) / p by field_simp; ring]
                  exact div_lt_div_of_pos_right hlen' hp0
                have hle := mul_le_mul_of_nonneg_left
                  (sub_le_sub_right (le_csSup hS1 (Or.inr ⟨c, hcd, hdu, hlen⟩)) (1 - 1 / p)) hp0.le
                have : p * (d - (1 - 1 / p)) = d' := by dsimp [d]; field_simp; ring
                linarith
            linarith [(div_le_iff₀ hp0).mpr (by linarith : sSup S2 ≤ (sSup S1 - (1 - 1 / p)) * p)]
        have hth : leftGapThickness (middleAlphaCantor p) u v =
            leftGapThickness (middleAlphaCantor p) (p * u - p + 1) (p * v - p + 1) := by
          let L := leftBridgeEnd (middleAlphaCantor p) (p * u - p + 1) (p * v - p + 1)
          rw [leftGapThickness_apply, leftGapThickness_apply, hbr]
          change (u - (L / p + (1 - 1 / p))) / (v - u) =
            (p * u - p + 1 - L) / ((p * v - p + 1) - (p * u - p + 1))
          have hvu : v - u ≠ 0 := (sub_pos.mpr huv.1).ne'
          rw [show (p * v - p + 1) - (p * u - p + 1) = p * (v - u) by ring]
          field_simp [hp0.ne', hvu]; ring
        rw [hth]; exact ih (p * u - p + 1) (p * v - p + 1) huv' (by linarith)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hp0).mpr hp1)).eventually (gt_mem_nhds (sub_pos.mpr hab.1))).exists
  exact hind k a b hab hk
/-- Exact left thickness `leftThickness (middleAlphaCantor p) = 1 / (p - 2)` ($p > 2$). -/
theorem leftThickness_middleAlphaCantor {p : ℝ} (hp : 2 < p) :
    leftThickness (middleAlphaCantor p) = 1 / (p - 2) := by
  rw [leftThickness_def, show {t : ℝ | ∃ a b, IsBoundedGap (middleAlphaCantor p) a b ∧
      t = leftGapThickness (middleAlphaCantor p) a b} = {1 / (p - 2)} from Set.ext fun t ↦
    ⟨fun ⟨a, b, hab, ht⟩ ↦ Set.mem_singleton_iff.mpr
      (ht.trans (leftGapThickness_eq_of_isBoundedGap_middleAlpha hp hab)),
     fun ht ↦ ⟨1 / p, 1 - 1 / p, isBoundedGap_central_middleAlpha hp,
      (Set.mem_singleton_iff.mp ht).trans (leftGapThickness_eq_of_isBoundedGap_middleAlpha hp
        (isBoundedGap_central_middleAlpha hp)).symm⟩⟩, csInf_singleton]
/-- Exact right thickness `rightThickness (middleAlphaCantor p) = 1 / (p - 2)` ($p > 2$). -/
theorem rightThickness_middleAlphaCantor {p : ℝ} (hp : 2 < p) :
    rightThickness (middleAlphaCantor p) = 1 / (p - 2) := by
  rw [← image_one_sub_middleAlphaCantor hp,
    rightThickness_image_one_sub (isCantorSet_middleAlphaCantor hp),
    leftThickness_middleAlphaCantor hp]
/-- Exact Newhouse thickness `newhouseThickness (middleAlphaCantor p) = 1 / (p - 2)` ($p > 2$). -/
theorem newhouseThickness_middleAlphaCantor {p : ℝ} (hp : 2 < p) :
    newhouseThickness (middleAlphaCantor p) = 1 / (p - 2) := by
  rw [newhouseThickness_apply, rightThickness_middleAlphaCantor hp,
    leftThickness_middleAlphaCantor hp, min_self]
/-! ### Invariant characterizations for pairs `(C_α, C_β)` -/
theorem one_lt_dimH_middleAlphaCantor_add_iff {p q : ℝ} (hp : 2 < p) (hq : 2 < q) :
    1 < dimH (middleAlphaCantor p) + dimH (middleAlphaCantor q) ↔
      1 < Real.log 2 / Real.log p + Real.log 2 / Real.log q := by
  have hp_nn : 0 ≤ Real.log 2 / Real.log p :=
    div_nonneg (Real.log_nonneg one_le_two) (Real.log_pos (by linarith)).le
  have hq_nn : 0 ≤ Real.log 2 / Real.log q :=
    div_nonneg (Real.log_nonneg one_le_two) (Real.log_pos (by linarith)).le
  rw [dimH_middleAlphaCantor hp, dimH_middleAlphaCantor hq, ← ENNReal.ofReal_add hp_nn hq_nn,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (add_pos_of_pos_of_nonneg
      (div_pos (Real.log_pos one_lt_two) (Real.log_pos (by linarith))) hq_nn)]
theorem newhouseThickness_middleAlphaCantor_mul_lt_one_iff {p q : ℝ} (hp : 2 < p) (hq : 2 < q) :
    newhouseThickness (middleAlphaCantor p) * newhouseThickness (middleAlphaCantor q) < 1 ↔
      1 < (p - 2) * (q - 2) := by
  rw [newhouseThickness_middleAlphaCantor hp, newhouseThickness_middleAlphaCantor hq,
    one_div_mul_one_div, div_lt_one (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq))]
theorem rightThickness_mul_leftThickness_middleAlphaCantor_lt_one_iff {p q : ℝ}
    (hp : 2 < p) (hq : 2 < q) :
    rightThickness (middleAlphaCantor p) * leftThickness (middleAlphaCantor q) < 1 ↔
      1 < (p - 2) * (q - 2) := by
  rw [rightThickness_middleAlphaCantor hp, leftThickness_middleAlphaCantor hq,
    one_div_mul_one_div, div_lt_one (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq))]
end Papers.arxiv_1306_5879
