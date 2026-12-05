module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Song, Yongcai Wang, "Locating Multiple
   Ultrasound Targets in Chorus", arXiv:1312.5138 (v1), https://arxiv.org/abs/1312.5138.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Mathlib.Data.List.Chain
public import Papers.arxiv_1312_5138.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Chorus Ranging Comparator Detection and Blind-Region Geometry

This module formalizes the ultrasound wave-arrival comparator detection theorems, multi-target
sorted-distance separation conditions, blind-region measurability, Euclidean rigid-motion
invariance, and half-disk area bounds from Lei Song and Yongcai Wang, *Locating Multiple
Ultrasound Targets in Chorus* (`arXiv:1312.5138v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1312.5138».dist_targets_gt_of_canDetectTwoTOAs`: triangle-inequality necessity
  `ω < dist x_a x_b` for conflict-free two-target TOA detection.
- `Papers.«arxiv-1312.5138».detectedTargets_pair_of_canDetectTwoTOAs`: physical comparator proof
  that two concurrent targets within audible range whose range difference exceeds `ω` both trigger
  detected TOA rising edges.
- `Papers.«arxiv-1312.5138».mem_and_notMem_detectedTargets_of_mem_blindRegion`: converse masking
  property on the physical comparator showing that in `blindRegion r ω (pos a) (pos b)`, target
  `b` is detected while target `a` is masked by `b`'s aftershock.
- `Papers.«arxiv-1312.5138».canDetectAllTOAs_iff_sortedByDist_isChain`,
  `Papers.«arxiv-1312.5138».detectedTargets_eq_sortedByDist_of_isChain`,
  `Papers.«arxiv-1312.5138».detectedTargets_eq_sortedByDist_of_canDetectAllTOAs`: multi-target
  ascending-distance detection characterization and exact recovery of all sorted targets.
- `Papers.«arxiv-1312.5138».measurableSet_blindRegion`,
  `Papers.«arxiv-1312.5138».blindArea_eq_canonical`,
  `Papers.«arxiv-1312.5138».blindArea_congr_dist`,
  `Papers.«arxiv-1312.5138».blindArea_le_half_pi_sq`,
  `Papers.«arxiv-1312.5138».blindArea_eq_zero_of_two_mul_le_dist`: measurability, Euclidean
  rigid-motion invariance, half-disk upper bound `π r² / 2`, and `2 r` cutoff of `blindArea`.

## Source correspondence

- `chorus-2.tex` lines 410–432 (Theorem 1, Eq. (1)): `dist_targets_gt_of_canDetectTwoTOAs`,
  `detectedTargets_pair_of_canDetectTwoTOAs`, `mem_and_notMem_detectedTargets_of_mem_blindRegion`.
- `chorus-2.tex` lines 448–449: `canDetectAllTOAs_iff_sortedByDist_isChain`,
  `detectedTargets_eq_sortedByDist_of_isChain`,
  `detectedTargets_eq_sortedByDist_of_canDetectAllTOAs`.
- `chorus-2.tex` lines 528–614: `measurableSet_blindRegion`, `blindArea_eq_canonical`,
  `blindArea_congr_dist`, `blindArea_le_half_pi_sq`, `blindArea_eq_zero_of_two_mul_le_dist`.

## Formalization Notes

None in this module; the closed-form blind-region area integration and Appendix statement
counterexamples are established in `Papers.«arxiv-1312.5138».BlindArea`.
-/

public section

namespace Papers.arxiv_1312_5138

open EuclideanGeometry MeasureTheory Metric ProbabilityTheory Set

/-! ### Comparator Rising-Edge Detection and Multi-Target Separation -/

/-- Symmetry of the two-target TOA detection condition in the two target locations. -/
theorem canDetectTwoTOAs_symm {r ω : ℝ} {x_a x_b x_r : Plane} :
    CanDetectTwoTOAs r ω x_a x_b x_r ↔ CanDetectTwoTOAs r ω x_b x_a x_r := by
  rw [canDetectTwoTOAs_iff, canDetectTwoTOAs_iff, abs_sub_comm]
  tauto

/-- By the reverse triangle inequality, conflict-free TOA detection of two concurrent targets at
any receiver requires the inter-target Euclidean distance to exceed `ω`. -/
theorem dist_targets_gt_of_canDetectTwoTOAs {r ω : ℝ} {x_a x_b x_r : Plane}
    (h : CanDetectTwoTOAs r ω x_a x_b x_r) :
    ω < dist x_a x_b := by
  rw [canDetectTwoTOAs_iff] at h
  exact h.1.trans_le (abs_dist_sub_le x_a x_b x_r)

/-- If two concurrent targets lie within distance `ω` of each other, no receiver location can
satisfy the two-target TOA detection condition. -/
theorem not_canDetectTwoTOAs_of_dist_le {r ω : ℝ} {x_a x_b : Plane}
    (h : dist x_a x_b ≤ ω) (x_r : Plane) :
    ¬CanDetectTwoTOAs r ω x_a x_b x_r :=
  fun hdet ↦ (dist_targets_gt_of_canDetectTwoTOAs hdet).not_ge h

private lemma comparatorScanAux_some_eq_map_fst {ι : Type*} {L t_max : ℝ}
    (arrivals : List (ι × ℝ)) :
    ∀ {readyAt : ℝ},
      (∀ p ∈ arrivals, p.2 ≤ t_max) →
      arrivals.IsChain (fun p q ↦ p.2 + L < q.2) →
      (∀ p ∈ arrivals.head?, readyAt < p.2) →
      comparatorScanAux L t_max (some readyAt) arrivals = arrivals.map Prod.fst := by
  induction arrivals with
  | nil =>
      intro _ _ _ _
      simp only [comparatorScanAux_nil, List.map_nil]
  | cons hd tl ih =>
      rcases hd with ⟨a, t⟩
      intro readyAt haud hchain hhead
      have ht : t ≤ t_max := haud (a, t) List.mem_cons_self
      have hready : readyAt < t := hhead (a, t) rfl
      rw [comparatorScanAux_some_cons]
      simp only [ht, hready, ↓reduceIte, List.map_cons]
      congr 1
      exact ih (fun p hp ↦ haud p (List.mem_cons_of_mem _ hp)) hchain.tail hchain.rel_head?

private lemma comparatorDetectedSorted_eq_map_fst {ι : Type*} {L t_max : ℝ}
    {arrivals : List (ι × ℝ)} (haud : ∀ p ∈ arrivals, p.2 ≤ t_max)
    (hchain : arrivals.IsChain (fun p q ↦ p.2 + L < q.2)) :
    comparatorDetectedSorted L t_max arrivals = arrivals.map Prod.fst := by
  cases arrivals with
  | nil =>
      simp only [comparatorDetectedSorted_nil, List.map_nil]
  | cons hd tl =>
      rcases hd with ⟨a, t⟩
      have ht : t ≤ t_max := haud (a, t) List.mem_cons_self
      rw [comparatorDetectedSorted_def, comparatorScanAux_none_cons]
      simp only [ht, ↓reduceIte, List.map_cons]
      congr 1
      exact comparatorScanAux_some_eq_map_fst tl
        (fun p hp ↦ haud p (List.mem_cons_of_mem _ hp)) hchain.tail hchain.rel_head?

private lemma pairwise_of_isChain_trans {α : Type*} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) {l : List α} (h : l.IsChain R) :
    l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
      have htl : tl.Pairwise R := ih h.tail
      refine List.pairwise_cons.mpr ⟨?_, htl⟩
      cases tl with
      | nil => intro x hx; cases hx
      | cons b tl' =>
          have hab : R a b := h.rel_head? rfl
          have hb_all : ∀ c ∈ tl', R b c := (List.pairwise_cons.mp htl).1
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact hab
          · exact htrans a b c hab (hb_all c hmem)

private lemma isChain_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) : l.IsChain R := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
      exact ih.cons fun b hb ↦ ha b (List.mem_of_mem_head? hb)

private lemma pairwise_symm_forall {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ a b, R a b → R b a) {l : List α} (hp : l.Pairwise R)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y := by
  induction hp with
  | nil => cases hx
  | cons ha _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx' <;>
        rcases List.mem_cons.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · exact ha y hy'
      · exact hsymm _ x (ha x hx')
      · exact ih hx' hy'

/-- Multi-target TOA detectability at receiver `x_r` (for `0 ≤ ω`) is equivalent to every target
in `S` lying within audible distance `r` of `x_r` and adjacent sorted distances in `sortedByDist`
differing by strictly more than `ω`. -/
theorem canDetectAllTOAs_iff_sortedByDist_isChain {ι : Type*} {r ω : ℝ} (hω : 0 ≤ ω)
    (pos : ι → Plane) (S : Finset ι) (x_r : Plane) :
    CanDetectAllTOAs r ω pos S x_r ↔
      (∀ i ∈ S, dist (pos i) x_r ≤ r) ∧
        (sortedByDist S (fun i ↦ dist (pos i) x_r)).IsChain
          (fun i j ↦ dist (pos i) x_r + ω < dist (pos j) x_r) := by
  set d : ι → ℝ := fun i ↦ dist (pos i) x_r
  rw [canDetectAllTOAs_iff]
  constructor
  · rintro ⟨haud, hpair⟩
    refine ⟨haud, ?_⟩
    have hp : (sortedByDist S d).Pairwise (fun i j ↦ d i + ω < d j) := by
      refine ((sortedByDist_pairwise_le S d).and (sortedByDist_nodup S d)).imp_of_mem ?_
      intro i j hi hj ⟨hle, hne⟩
      have hlt : ω < |d i - d j| :=
        hpair (mem_sortedByDist.mp hi) (mem_sortedByDist.mp hj) hne
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlt
      linarith
    exact isChain_of_pairwise hp
  · rintro ⟨haud, hchain⟩
    refine ⟨haud, ?_⟩
    have hp : (sortedByDist S d).Pairwise (fun i j ↦ d i + ω < d j) :=
      pairwise_of_isChain_trans (fun _ _ _ h1 h2 ↦ by linarith) hchain
    have hp_abs : (sortedByDist S d).Pairwise (fun i j ↦ ω < |d i - d j|) := by
      refine hp.imp ?_
      intro i j hij
      have hsub : ω < d j - d i := by linarith
      exact hsub.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
    intro i hi j hj hne
    exact pairwise_symm_forall (fun _ _ h ↦ by rwa [abs_sub_comm]) hp_abs
      (mem_sortedByDist.mpr hi) (mem_sortedByDist.mpr hj) hne

/-- When every target in `S` lies within audible range `r` of receiver `x_r` and adjacent sorted
distances in `sortedByDist` differ by strictly more than `confidentSeparationDist L_max v_u`
(`0 < v_u`), the physical comparator detects all targets in `S` in ascending distance order. -/
theorem detectedTargets_eq_sortedByDist_of_isChain {ι : Type*} {L_max v_u r : ℝ}
    (hv_u : 0 < v_u) {pos : ι → Plane} {S : Finset ι} {x_r : Plane}
    (haud : ∀ i ∈ S, dist (pos i) x_r ≤ r)
    (hchain : (sortedByDist S (fun i ↦ dist (pos i) x_r)).IsChain
      (fun i j ↦ dist (pos i) x_r + confidentSeparationDist L_max v_u < dist (pos j) x_r)) :
    detectedTargets L_max v_u r pos S x_r = sortedByDist S (fun i ↦ dist (pos i) x_r) := by
  set d : ι → ℝ := fun i ↦ dist (pos i) x_r
  rw [detectedTargets_def]
  have haud_map : ∀ p ∈ (sortedByDist S d).map (fun i ↦ (i, d i / v_u)), p.2 ≤ r / v_u := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    exact div_le_div_of_nonneg_right (haud i (mem_sortedByDist.mp hi)) hv_u.le
  have hchain_map :
      ((sortedByDist S d).map (fun i ↦ (i, d i / v_u))).IsChain
        (fun p q ↦ p.2 + L_max < q.2) := by
    rw [List.isChain_map]
    refine hchain.imp ?_
    intro i j hij
    rw [confidentSeparationDist_apply] at hij
    have hdiv : (d i + L_max * v_u) / v_u < d j / v_u :=
      div_lt_div_of_pos_right hij hv_u
    rwa [add_div, mul_div_cancel_right₀ _ hv_u.ne'] at hdiv
  rw [comparatorDetectedSorted_eq_map_fst haud_map hchain_map, List.map_map]
  simp only [Function.comp_def, List.map_id']

/-- When a finite set `S` of concurrent targets satisfies `CanDetectAllTOAs` with confident
separation `ω = confidentSeparationDist L_max v_u` (`0 < v_u`, `0 ≤ L_max`), the physical
comparator detects every target in `S` in ascending order of distance to `x_r`. -/
theorem detectedTargets_eq_sortedByDist_of_canDetectAllTOAs {ι : Type*} {L_max v_u r : ℝ}
    (hv_u : 0 < v_u) (hL : 0 ≤ L_max) (pos : ι → Plane) (S : Finset ι) (x_r : Plane)
    (h : CanDetectAllTOAs r (confidentSeparationDist L_max v_u) pos S x_r) :
    detectedTargets L_max v_u r pos S x_r = sortedByDist S (fun i ↦ dist (pos i) x_r) := by
  have hω : 0 ≤ confidentSeparationDist L_max v_u := by
    rw [confidentSeparationDist_apply]
    exact mul_nonneg hL hv_u.le
  obtain ⟨haud, hchain⟩ := (canDetectAllTOAs_iff_sortedByDist_isChain hω pos S x_r).mp h
  exact detectedTargets_eq_sortedByDist_of_isChain hv_u haud hchain

/-- Two distinct concurrent targets `a ≠ b` satisfying `CanDetectTwoTOAs` with confident separation
`confidentSeparationDist L_max v_u` (`0 < v_u`, `0 ≤ L_max`) both have their wavefront rising
edges detected by the receiver comparator, producing a permutation of `[a, b]` of length `2`. -/
theorem detectedTargets_pair_of_canDetectTwoTOAs {ι : Type*} [DecidableEq ι] {L_max v_u r : ℝ}
    (hv_u : 0 < v_u) (hL : 0 ≤ L_max) {pos : ι → Plane} {a b : ι} (hab : a ≠ b) {x_r : Plane}
    (h : CanDetectTwoTOAs r (confidentSeparationDist L_max v_u) (pos a) (pos b) x_r) :
    (detectedTargets L_max v_u r pos {a, b} x_r).Perm [a, b] ∧
      (detectedTargets L_max v_u r pos {a, b} x_r).length = 2 ∧
      a ∈ detectedTargets L_max v_u r pos {a, b} x_r ∧
      b ∈ detectedTargets L_max v_u r pos {a, b} x_r := by
  rw [canDetectTwoTOAs_iff] at h
  obtain ⟨hsep, ha, hb⟩ := h
  have hall : CanDetectAllTOAs r (confidentSeparationDist L_max v_u) pos {a, b} x_r := by
    rw [canDetectAllTOAs_iff]
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact ha
      · rw [Finset.mem_singleton.mp hi']
        exact hb
    · intro i hi j hj hne
      rcases Finset.mem_insert.mp hi with rfl | hi' <;>
        rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact (hne rfl).elim
      · rw [Finset.mem_singleton.mp hj']
        exact hsep
      · rw [Finset.mem_singleton.mp hi', abs_sub_comm]
        exact hsep
      · rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hne
        exact (hne rfl).elim
  rw [detectedTargets_eq_sortedByDist_of_canDetectAllTOAs hv_u hL pos {a, b} x_r hall]
  have hperm_ab : ({a, b} : Finset ι).toList.Perm [a, b] := by
    rw [← Finset.cons_eq_insert a {b} (Finset.notMem_singleton.mpr hab)]
    simpa only [Finset.toList_singleton] using
      Finset.toList_cons (Finset.notMem_singleton.mpr hab)
  have hperm : (sortedByDist {a, b} (fun i ↦ dist (pos i) x_r)).Perm [a, b] :=
    (sortedByDist_perm {a, b} _).trans hperm_ab
  refine ⟨hperm, hperm.length_eq, ?_, ?_⟩
  · exact hperm.mem_iff.mpr List.mem_cons_self
  · exact hperm.mem_iff.mpr (List.mem_cons_of_mem a List.mem_cons_self)

/-- Exact comparator output in the blind region: if `a ≠ b` and receiver `x_r` lies in
`blindRegion r (confidentSeparationDist L_max v_u) (pos a) (pos b)` (`0 < v_u`), then
`detectedTargets L_max v_u r pos {a, b} x_r = [b]`. -/
theorem detectedTargets_pair_eq_singleton_of_mem_blindRegion {ι : Type*} [DecidableEq ι]
    {L_max v_u r : ℝ} (hv_u : 0 < v_u) {pos : ι → Plane} {a b : ι} (hab : a ≠ b) {x_r : Plane}
    (hblind : x_r ∈ blindRegion r (confidentSeparationDist L_max v_u) (pos a) (pos b)) :
    detectedTargets L_max v_u r pos {a, b} x_r = [b] := by
  set d : ι → ℝ := fun i ↦ dist (pos i) x_r
  rw [mem_blindRegion_iff, confidentSeparationDist_apply] at hblind
  obtain ⟨ha_aud, hpos_diff, hle_ω⟩ := hblind
  have hda : d a ≤ r := by simpa only [d, dist_comm] using ha_aud
  have hdba : d b < d a := by
    simp only [d, dist_comm (pos _)]
    linarith
  have hdb : d b ≤ r := hdba.le.trans hda
  have hdba_ω : d a ≤ d b + L_max * v_u := by
    simp only [d, dist_comm (pos _)]
    linarith
  have hperm_ab : ({a, b} : Finset ι).toList.Perm [a, b] := by
    rw [← Finset.cons_eq_insert a {b} (Finset.notMem_singleton.mpr hab)]
    simpa only [Finset.toList_singleton] using
      Finset.toList_cons (Finset.notMem_singleton.mpr hab)
  have hperm_ba : ([b, a] : List ι).Perm ({a, b} : Finset ι).toList :=
    (List.Perm.swap a b []).trans hperm_ab.symm
  have hpair_ba : ([b, a] : List ι).Pairwise (fun i j ↦ d i ≤ d j) := by
    simp [hdba.le]
  have hinj : Set.InjOn d ({a, b} : Finset ι) := by
    intro i hi j hj heq
    rcases Finset.mem_insert.mp hi with rfl | hi' <;>
      rcases Finset.mem_insert.mp hj with rfl | hj'
    · rfl
    · rw [Finset.mem_singleton.mp hj'] at heq
      linarith
    · rw [Finset.mem_singleton.mp hi'] at heq
      linarith
    · rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj']
  have hsorted : sortedByDist {a, b} d = [b, a] :=
    (sortedByDist_eq_of_perm_of_pairwise hperm_ba hpair_ba hinj).symm
  rw [detectedTargets_def, hsorted]
  simp only [List.map_cons, List.map_nil]
  have htb : dist (pos b) x_r / v_u ≤ r / v_u := div_le_div_of_nonneg_right hdb hv_u.le
  have hta : dist (pos a) x_r / v_u ≤ r / v_u := div_le_div_of_nonneg_right hda hv_u.le
  have hnot_lt : ¬(dist (pos b) x_r / v_u + L_max < dist (pos a) x_r / v_u) := by
    rw [not_lt]
    have hdiv : d a / v_u ≤ (d b + L_max * v_u) / v_u :=
      div_le_div_of_nonneg_right hdba_ω hv_u.le
    rw [add_div, mul_div_cancel_right₀ _ hv_u.ne'] at hdiv
    exact hdiv
  rw [comparatorDetectedSorted_def, comparatorScanAux_none_cons]
  simp only [htb, ↓reduceIte, comparatorScanAux_some_cons, hta, hnot_lt, comparatorScanAux_nil]

/-- Converse masking theorem on the physical comparator: when receiver `x_r` lies in the blind
region of `a` caused by `b` (`a ≠ b`, `0 < v_u`), `b`'s wavefront is detected while `a`'s
wavefront is masked by `b`'s aftershock. -/
theorem mem_and_notMem_detectedTargets_of_mem_blindRegion {ι : Type*} [DecidableEq ι]
    {L_max v_u r : ℝ} (hv_u : 0 < v_u) {pos : ι → Plane} {a b : ι} (hab : a ≠ b) {x_r : Plane}
    (hblind : x_r ∈ blindRegion r (confidentSeparationDist L_max v_u) (pos a) (pos b)) :
    b ∈ detectedTargets L_max v_u r pos {a, b} x_r ∧
      a ∉ detectedTargets L_max v_u r pos {a, b} x_r := by
  rw [detectedTargets_pair_eq_singleton_of_mem_blindRegion hv_u hab hblind]
  simp [hab]

/-! ### Blind-Region Measurability, Euclidean Invariance, and Half-Disk Bound -/

/-- The blind region `blindRegion r ω x_a x_b` is Borel-measurable in `ℝ²`. -/
theorem measurableSet_blindRegion (r ω : ℝ) (x_a x_b : Plane) :
    MeasurableSet (blindRegion r ω x_a x_b) := by
  rw [blindRegion_def]
  have hcdist : Continuous (fun x : Plane ↦ dist x x_a) :=
    continuous_id'.dist continuous_const
  have hcdiff : Continuous (fun x : Plane ↦ dist x x_a - dist x x_b) :=
    hcdist.sub (continuous_id'.dist continuous_const)
  exact (isClosed_le hcdist continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const hcdiff).measurableSet.inter
      (isClosed_le hcdiff continuous_const).measurableSet)

/-- Every point of `blindRegion r ω x_a x_b` lies inside the audible disk `audibleRegion r x_a`. -/
theorem blindRegion_subset_audibleRegion (r ω : ℝ) (x_a x_b : Plane) :
    blindRegion r ω x_a x_b ⊆ audibleRegion r x_a := by
  intro x hx
  rw [mem_blindRegion_iff] at hx
  rw [mem_audibleRegion_iff]
  exact hx.1

/-- The blind-region area `blindArea r ω x_a x_b` is always non-negative. -/
theorem blindArea_nonneg (r ω : ℝ) (x_a x_b : Plane) :
    0 ≤ blindArea r ω x_a x_b := by
  rw [blindArea_def]
  exact measureReal_nonneg

private lemma blindRegion_eq_empty_of_eq (r ω : ℝ) (x_a : Plane) :
    blindRegion r ω x_a x_a = ∅ := by
  ext x
  rw [mem_blindRegion_iff]
  simp

private noncomputable def unitVecRotLIE (u : Plane) (hu : ‖u‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane := by
  have hcs : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := dist_sq_eq u 0
    simp only [dist_zero_right, hu, one_pow, PiLp.zero_apply, sub_zero] at h
    exact h.symm
  refine
    { toFun := fun p ↦ planarPoint (u 0 * p 0 - u 1 * p 1) (u 1 * p 0 + u 0 * p 1)
      map_add' := fun p q ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      invFun := fun q ↦ planarPoint (u 0 * q 0 + u 1 * q 1) (-u 1 * q 0 + u 0 * q 1)
      left_inv := fun p ↦ by
        ext i
        fin_cases i
        · simp
          linear_combination p 0 * hcs
        · simp
          linear_combination p 1 * hcs
      right_inv := fun q ↦ by
        ext i
        fin_cases i
        · simp
          linear_combination q 0 * hcs
        · simp
          linear_combination q 1 * hcs
      norm_map' := fun p ↦ by
        have hsq :
            ‖planarPoint (u 0 * p 0 - u 1 * p 1) (u 1 * p 0 + u 0 * p 1)‖ ^ 2 = ‖p‖ ^ 2 := by
          have h1 := dist_sq_eq (planarPoint (u 0 * p 0 - u 1 * p 1) (u 1 * p 0 + u 0 * p 1)) 0
          have h2 := dist_sq_eq p 0
          simp only [dist_zero_right, PiLp.zero_apply, sub_zero, planarPoint_apply_zero,
            planarPoint_apply_one] at h1 h2
          rw [h1, h2]
          linear_combination (p 0 ^ 2 + p 1 ^ 2) * hcs
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma unitVecRotLIE_e0 (u : Plane) (hu : ‖u‖ = 1) :
    unitVecRotLIE u hu (planarPoint 1 0) = u := by
  ext i
  fin_cases i <;> simp [unitVecRotLIE]

/-- Rigid-motion invariance of `blindArea`: for any targets `x_a, x_b ∈ ℝ²` at distance
`d = dist x_a x_b`, `blindArea r ω x_a x_b` equals the blind-region area of the canonical
horizontally aligned pair `(-d / 2, 0)` and `(d / 2, 0)`. -/
theorem blindArea_eq_canonical (r ω : ℝ) (x_a x_b : Plane) :
    blindArea r ω x_a x_b =
      blindArea r ω (planarPoint (-dist x_a x_b / 2) 0) (planarPoint (dist x_a x_b / 2) 0) := by
  by_cases hne : x_a = x_b
  · subst hne
    simp [blindArea_def, blindRegion_eq_empty_of_eq]
  · set d := dist x_a x_b
    have hd_pos : 0 < d := dist_pos.mpr hne
    have hnorm : ‖x_b - x_a‖ = d := by
      rw [← dist_eq_norm, dist_comm]
    set u : Plane := d⁻¹ • (x_b - x_a)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), hnorm,
        inv_mul_cancel₀ hd_pos.ne']
    set R := unitVecRotLIE u hu
    set m : Plane := (2⁻¹ : ℝ) • (x_a + x_b)
    set T : Plane → Plane := fun p ↦ R p + m
    have hT_mp : MeasurePreserving T volume volume :=
      (measurePreserving_add_right volume m).comp R.measurePreserving
    have hT_dist : ∀ p q : Plane, dist (T p) (T q) = dist p q := by
      intro p q
      simp only [T, dist_add_right, R.dist_map]
    have ha0 : T (planarPoint (-d / 2) 0) = x_a := by
      have hp : planarPoint (-d / 2) 0 = (-d / 2) • planarPoint 1 0 := by
        ext i
        fin_cases i <;> simp
      simp only [T, R, hp, map_smul, unitVecRotLIE_e0, u, m, smul_smul]
      have hd_cancel : (-d / 2) * d⁻¹ = -(2⁻¹ : ℝ) := by
        field_simp [hd_pos.ne']
      rw [hd_cancel]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hb0 : T (planarPoint (d / 2) 0) = x_b := by
      have hp : planarPoint (d / 2) 0 = (d / 2) • planarPoint 1 0 := by
        ext i
        fin_cases i <;> simp
      simp only [T, R, hp, map_smul, unitVecRotLIE_e0, u, m, smul_smul]
      have hd_cancel : (d / 2) * d⁻¹ = (2⁻¹ : ℝ) := by
        field_simp [hd_pos.ne']
      rw [hd_cancel]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hpre :
        T ⁻¹' blindRegion r ω x_a x_b =
          blindRegion r ω (planarPoint (-d / 2) 0) (planarPoint (d / 2) 0) := by
      ext p
      simp only [mem_preimage, mem_blindRegion_iff]
      rw [← ha0, ← hb0, hT_dist, hT_dist]
    rw [blindArea_def, blindArea_def, measureReal_def, measureReal_def,
      ← hT_mp.measure_preimage (measurableSet_blindRegion r ω x_a x_b).nullMeasurableSet, hpre]

/-- The blind-region area `blindArea r ω x_a x_b` depends on the target locations `x_a, x_b`
solely through their Euclidean separation `dist x_a x_b`. -/
theorem blindArea_congr_dist (r ω : ℝ) {x_a x_b y_a y_b : Plane}
    (hd : dist x_a x_b = dist y_a y_b) :
    blindArea r ω x_a x_b = blindArea r ω y_a y_b := by
  rw [blindArea_eq_canonical r ω x_a x_b, blindArea_eq_canonical r ω y_a y_b, hd]

private lemma pos_first_coord_of_dist_lt {d : ℝ} (hd : 0 < d) {p : Plane}
    (h : dist p (planarPoint (d / 2) 0) < dist p (planarPoint (-d / 2) 0)) :
    0 < p 0 := by
  have hsq : dist p (planarPoint (d / 2) 0) ^ 2 < dist p (planarPoint (-d / 2) 0) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr h
  rw [dist_sq_eq, dist_sq_eq] at hsq
  simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero] at hsq
  nlinarith

/-- For any non-negative audible range `0 ≤ r`, the blind-region area `blindArea r ω x_a x_b` is
at most half the audible disk area `π r² / 2`. -/
theorem blindArea_le_half_pi_sq {r : ℝ} (hr : 0 ≤ r) (ω : ℝ) (x_a x_b : Plane) :
    blindArea r ω x_a x_b ≤ Real.pi * r ^ 2 / 2 := by
  by_cases hne : x_a = x_b
  · subst hne
    rw [blindArea_def, blindRegion_eq_empty_of_eq, measureReal_empty]
    positivity
  · rw [blindArea_eq_canonical, blindArea_def]
    set d := dist x_a x_b
    have hd : 0 < d := dist_pos.mpr hne
    set a₀ := planarPoint (-d / 2) 0
    set b₀ := planarPoint (d / 2) 0
    have hsub : blindRegion r ω a₀ b₀ ⊆ closedBall a₀ r ∩ {p | a₀ 0 ≤ p 0} := by
      intro p hp
      rw [mem_blindRegion_iff] at hp
      refine ⟨mem_closedBall.mpr hp.1, ?_⟩
      have hp0 : 0 < p 0 := pos_first_coord_of_dist_lt hd (sub_pos.mp hp.2.1)
      simp only [a₀, mem_ofPred_eq, planarPoint_apply_zero]
      linarith
    have hfin : volume (closedBall a₀ r ∩ {p | a₀ 0 ≤ p 0}) ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_closedBall_lt_top (x := a₀) (r := r)).ne
        (measure_mono inter_subset_left)
    exact (measureReal_mono hsub hfin).trans_eq (volume_real_closedBall_inter_halfPlane_right a₀ hr)

/-- For targets separated by `2 * r ≤ dist x_a x_b`, the blind region is empty and
`blindArea r ω x_a x_b = 0`. -/
theorem blindArea_eq_zero_of_two_mul_le_dist {r ω : ℝ} {x_a x_b : Plane}
    (hd : 2 * r ≤ dist x_a x_b) :
    blindArea r ω x_a x_b = 0 := by
  have hempty : blindRegion r ω x_a x_b = ∅ := by
    ext x
    rw [mem_blindRegion_iff]
    simp only [mem_empty_iff_false, iff_false, not_and]
    intro h1 h2 _
    have hlt : dist x x_b < dist x x_a := sub_pos.mp h2
    have htri : dist x_a x_b ≤ dist x_a x + dist x x_b := dist_triangle x_a x x_b
    rw [dist_comm x_a x] at htri
    linarith
  rw [blindArea_def, hempty, measureReal_empty]

end Papers.arxiv_1312_5138
