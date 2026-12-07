module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Fixed point theorems for
   nonconvex valued correspondences and applications in game theory", arXiv:1304.0716,
   https://arxiv.org/abs/1304.0716. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1304_0716.Defs
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Selection and Fixed Point Theorems on Simplices for Nonconvex-Valued Correspondences

This module formalizes the simplex-domain selection and fixed point theorems in Section 3 of
Monica Patriche, *Fixed point theorems for nonconvex valued correspondences and applications in
game theory* (`arXiv:1304.0716v1`), working under standard Lean axioms:

- Barycentric homeomorphism `simplexHomeomorph` between the standard simplex
  $\Delta_m = \mathrm{kkmSimplex}(\mathrm{Fin}\,(m + 1))$ and the closed simplex
  $s.\mathrm{closedInterior}$ in an arbitrary Hausdorff real topological vector space, yielding
  compactness (`isCompact_simplex_closedInterior`) and Brouwer's fixed point theorem on any
  simplex (`exists_isFixedPt_simplex_closedInterior`).
- Remark 1 (`main.tex:228-231`): explicit witnesses that a weakly naturally quasiconvex (WNQ)
  correspondence need neither be upper semicontinuous nor convex-valued
  (`exists_wnq_not_continuous_not_convex_valued`), together with a nonlinear simplex
  reparametrization (`exists_nonlinear_isSimplexReparametrization`).
- Theorem 3 (`main.tex:273-279`): continuous selection theorem for WNQ correspondences on a
  simplex (`exists_continuousOn_selection_of_wnq`), together with a counterexample showing
  `[T2Space F]` is necessary (`theorem3_fails_without_t2`).
- Theorem 4 (`main.tex:321-326`): fixed point theorem for WNQ correspondences on a simplex in
  any real topological vector space (`exists_fixedPt_of_wnq`).
- Lemma 2 (`main.tex:351-359`, Yuan [20]): graph-adherence intersection criterion for thickened
  correspondences (`mem_graphAdherence_of_forall_mem_nhds_zero`).
- Theorem 5 (`main.tex:340-347`): approximate WNQ fixed point theorem for graph adherence
  (`exists_fixedPt_graphAdherence_of_approx_wnq`).
- Theorem 6 (`main.tex:437-441`) and Corollary 1 (`main.tex:445-457`): fixed point theorems for
  correspondences with $*$-weakly convex graph (`exists_fixedPt_graphAdherence_of_star_wcg`,
  `exists_fixedPt_of_graphAdherence_subset_of_star_wcg`).
- Theorem 7 (`main.tex:474-479`): fixed point theorem for $*$-weakly naturally quasiconvex
  correspondences (`exists_fixedPt_graphAdherence_of_star_wnq`).
-/

public section

namespace Papers.arxiv_1304_0716

open Set Filter Topology
open scoped Pointwise

/-! ## Barycentric Homeomorphism and Brouwer's Fixed Point Theorem on a Simplex -/

/-- The barycentric combination map sends the standard simplex `kkmSimplex (Fin (m + 1))` into
the closed simplex `s.closedInterior`. -/
theorem simplexBarycenter_mapsTo_closedInterior {F : Type*} [AddCommGroup F] [Module ℝ F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) :
    MapsTo (simplexBarycenter s.points) (kkmSimplex (Fin (m + 1))) s.closedInterior := by
  intro w hw
  rcases mem_kkmSimplex_iff.mp hw with ⟨hw0, hw1⟩
  rw [simplexBarycenter_apply, ← Finset.affineCombination_eq_linear_combination _ _ _ hw1,
    Affine.Simplex.affineCombination_mem_closedInterior_iff hw1]
  intro i
  exact ⟨hw0 i, (Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ i)).trans_eq hw1⟩

/-- The barycentric combination map is a bijection from `kkmSimplex (Fin (m + 1))` onto
`s.closedInterior`. -/
theorem simplexBarycenter_bijOn_closedInterior {F : Type*} [AddCommGroup F] [Module ℝ F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) :
    BijOn (simplexBarycenter s.points) (kkmSimplex (Fin (m + 1))) s.closedInterior := by
  refine ⟨simplexBarycenter_mapsTo_closedInterior s, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    rcases mem_kkmSimplex_iff.mp hw₁ with ⟨_, hw₁_sum⟩
    rcases mem_kkmSimplex_iff.mp hw₂ with ⟨_, hw₂_sum⟩
    rw [simplexBarycenter_apply, simplexBarycenter_apply,
      ← Finset.affineCombination_eq_linear_combination _ _ _ hw₁_sum,
      ← Finset.affineCombination_eq_linear_combination _ _ _ hw₂_sum] at heq
    have hind := s.independent.indicator_eq_of_affineCombination_eq
      Finset.univ Finset.univ w₁ w₂ hw₁_sum hw₂_sum heq
    simpa only [Finset.coe_univ, Set.indicator_univ] using hind
  · rintro x ⟨w, hw1, hw01, rfl⟩
    refine ⟨w, mem_kkmSimplex_iff.mpr ⟨fun i ↦ (hw01 i).1, hw1⟩, ?_⟩
    rw [simplexBarycenter_apply, Finset.affineCombination_eq_linear_combination _ _ _ hw1]

/-- The closed simplex `s.closedInterior` is convex. -/
theorem convex_simplex_closedInterior {F : Type*} [AddCommGroup F] [Module ℝ F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) :
    Convex ℝ s.closedInterior := by
  intro x hx y hy a b ha hb hab
  rcases (simplexBarycenter_bijOn_closedInterior s).surjOn hx with ⟨w₁, hw₁, rfl⟩
  rcases (simplexBarycenter_bijOn_closedInterior s).surjOn hy with ⟨w₂, hw₂, rfl⟩
  have hw : a • w₁ + b • w₂ ∈ kkmSimplex (Fin (m + 1)) :=
    convex_kkmSimplex (Fin (m + 1)) hw₁ hw₂ ha hb hab
  have hcomb : a • simplexBarycenter s.points w₁ + b • simplexBarycenter s.points w₂ =
      simplexBarycenter s.points (a • w₁ + b • w₂) := by
    rw [simplexBarycenter_add, simplexBarycenter_smul, simplexBarycenter_smul]
  rw [hcomb]
  exact simplexBarycenter_mapsTo_closedInterior s hw

/-- The barycentric homeomorphism between the standard simplex `kkmSimplex (Fin (m + 1))` and
the closed simplex `s.closedInterior` in a Hausdorff real topological vector space. -/
noncomputable def simplexHomeomorph {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) :
    kkmSimplex (Fin (m + 1)) ≃ₜ s.closedInterior :=
  let _ : CompactSpace (kkmSimplex (Fin (m + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (m + 1)))
  let e : kkmSimplex (Fin (m + 1)) ≃ s.closedInterior :=
    (simplexBarycenter_bijOn_closedInterior s).equiv (simplexBarycenter s.points)
  Continuous.homeoOfEquivCompactToT2 (f := e)
    ((continuous_simplexBarycenter s.points).comp continuous_subtype_val |>.subtype_mk _)

@[simp]
lemma simplexHomeomorph_apply_coe {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) (w : kkmSimplex (Fin (m + 1))) :
    (simplexHomeomorph s w : F) = simplexBarycenter s.points w.1 := by rfl

lemma simplexBarycenter_simplexHomeomorph_symm {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) (x : s.closedInterior) :
    simplexBarycenter s.points ((simplexHomeomorph s).symm x).1 = x.1 := by
  have h := congrArg Subtype.val ((simplexHomeomorph s).apply_symm_apply x)
  simpa only [simplexHomeomorph_apply_coe] using h

lemma simplexHomeomorph_symm_simplexBarycenter {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) (w : kkmSimplex (Fin (m + 1))) :
    (simplexHomeomorph s).symm
        ⟨simplexBarycenter s.points w.1, simplexBarycenter_mapsTo_closedInterior s w.2⟩ = w := by
  have h : (⟨simplexBarycenter s.points w.1,
      simplexBarycenter_mapsTo_closedInterior s w.2⟩ : s.closedInterior) =
      simplexHomeomorph s w :=
    Subtype.ext (simplexHomeomorph_apply_coe s w).symm
  rw [h]
  exact (simplexHomeomorph s).symm_apply_apply w

/-- Every closed simplex in a real topological vector space is compact. -/
theorem isCompact_simplex_closedInterior {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) :
    IsCompact s.closedInterior := by
  rw [← (simplexBarycenter_bijOn_closedInterior s).image_eq]
  exact (isCompact_kkmSimplex (Fin (m + 1))).image (continuous_simplexBarycenter s.points)

/-- Brouwer's fixed point theorem on an arbitrary closed simplex in a Hausdorff real topological
vector space. -/
theorem exists_isFixedPt_simplex_closedInterior {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) {f : F → F}
    (hf : ContinuousOn f s.closedInterior)
    (hmap : MapsTo f s.closedInterior s.closedInterior) :
    ∃ xStar ∈ s.closedInterior, f xStar = xStar := by
  let h := simplexHomeomorph s
  let fSub : C(s.closedInterior, s.closedInterior) :=
    ⟨hmap.restrict f s.closedInterior s.closedInterior, hf.mapsToRestrict hmap⟩
  let g : C(kkmSimplex (Fin (m + 1)), kkmSimplex (Fin (m + 1))) :=
    (ContinuousMap.mk h.symm h.symm.continuous).comp
      (fSub.comp (ContinuousMap.mk h h.continuous))
  obtain ⟨w, hw⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_kkmSimplex (Fin (m + 1)))
    (convex_kkmSimplex (Fin (m + 1)))
    (kkmSimplex_nonempty (Fin (m + 1))) g
  refine ⟨(h w).1, (h w).2, ?_⟩
  have hfix : fSub (h w) = h w := by
    have hgw : h (g w) = h w := congrArg h hw
    simpa [g] using hgw
  exact congrArg Subtype.val hfix

/-! ## Remark 1 and Nonlinear Reparametrization Witness (`main.tex:228-231`) -/

/-- Remark 1 (`main.tex:228-231`): A weakly naturally quasiconvex correspondence need not be
upper semicontinuous or convex-valued. -/
theorem exists_wnq_not_continuous_not_convex_valued :
    ∃ T : ℝ → Set ℝ,
      (∀ x ∈ Icc (0 : ℝ) 1, T x ⊆ Icc (0 : ℝ) 1) ∧
      IsWeaklyNaturallyQuasiconvexOn (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) T ∧
      ¬ IsUpperSemicontinuousOn (Icc (0 : ℝ) 1) T ∧
      ∃ x ∈ Icc (0 : ℝ) 1, ¬ Convex ℝ (T x) := by
  classical
  let T : ℝ → Set ℝ := fun x ↦ if x = 0 then {(0 : ℝ)} else {(0 : ℝ), 1}
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro x _ y hy
    dsimp [T] at hy
    split_ifs at hy with hx
    · rcases mem_singleton_iff.mp hy with rfl
      exact ⟨le_rfl, zero_le_one⟩
    · rcases hy with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
  · have hinter : (⋂ x ∈ Icc (0 : ℝ) 1, T x ∩ Icc (0 : ℝ) 1).Nonempty := by
      refine ⟨0, mem_iInter₂.mpr fun x _ ↦ ⟨?_, ⟨le_rfl, zero_le_one⟩⟩⟩
      dsimp [T]
      split_ifs <;> simp
    exact (hasWeaklyConvexGraphOn_of_nonempty_biInter (convex_Icc 0 1)
      hinter).isWeaklyNaturallyQuasiconvexOn
  · intro husc
    have h0Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hT0 : T 0 ⊆ Iio (1 / 2 : ℝ) := by
      intro y hy
      have hy0 : y = 0 := by simpa [T] using hy
      subst hy0
      norm_num
    rcases (isUpperSemicontinuousOn_iff.mp husc) 0 h0Icc (Iio (1 / 2 : ℝ)) isOpen_Iio hT0 with
      ⟨U, hUo, h0U, hU⟩
    rcases Metric.isOpen_iff.mp hUo 0 h0U with ⟨ε, hε, hball⟩
    let y : ℝ := min (ε / 2) 1
    have hy_pos : 0 < y := lt_min (half_pos hε) zero_lt_one
    have hy_Icc : y ∈ Icc (0 : ℝ) 1 := ⟨hy_pos.le, min_le_right _ _⟩
    have hy_ball : y ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have h1_mem : (1 : ℝ) ∈ T y := by
      have hy_ne : y ≠ 0 := hy_pos.ne'
      simp [T, hy_ne]
    have h1_lt : (1 : ℝ) < 1 / 2 := hU y hy_Icc (hball hy_ball) h1_mem
    linarith
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun hconv ↦ ?_⟩
    have h0 : (0 : ℝ) ∈ T 1 := by simp [T]
    have h1 : (1 : ℝ) ∈ T 1 := by simp [T]
    have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ T 1 :=
      hconv h0 h1 (by norm_num) (by norm_num) (by norm_num)
    simp [T] at hmid

/-- A concrete nonlinear simplex reparametrization on `Fin 2`, namely
$g_0(t) = t^2$ and $g_1(t) = 1 - (1 - t)^2$. -/
theorem exists_nonlinear_isSimplexReparametrization :
    ∃ g : Fin 2 → ℝ → ℝ, IsSimplexReparametrization g ∧ g 0 (1 / 2) ≠ 1 / 2 := by
  let g : Fin 2 → ℝ → ℝ := ![fun t ↦ t ^ 2, fun t ↦ 1 - (1 - t) ^ 2]
  have hmaps : MapsTo (fun w i ↦ g i (w i)) (kkmSimplex (Fin 2)) (kkmSimplex (Fin 2)) := by
    intro w hw
    rcases mem_kkmSimplex_iff.mp hw with ⟨hw0, hw1⟩
    rw [Fin.sum_univ_two] at hw1
    have hw0_le : w 0 ≤ 1 := by linarith [hw0 1]
    rw [mem_kkmSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact sq_nonneg (w 0)
      · have h1 : 1 - w 1 = w 0 := by linarith
        change 0 ≤ 1 - (1 - w 1) ^ 2
        rw [h1]
        nlinarith [hw0 0, hw0_le]
    · rw [Fin.sum_univ_two]
      have h1 : 1 - w 1 = w 0 := by linarith
      change (w 0) ^ 2 + (1 - (1 - w 1) ^ 2) = 1
      rw [h1]
      ring
  refine ⟨g, ⟨?_, ?_, ?_, hmaps, hmaps, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · change Continuous fun t : ℝ ↦ t ^ 2
      fun_prop
    · change Continuous fun t : ℝ ↦ 1 - (1 - t) ^ 2
      fun_prop
  · intro i
    fin_cases i <;> norm_num [g]
  · intro i
    fin_cases i <;> norm_num [g]
  · intro w₁ hw₁ w₂ hw₂ heq
    rcases mem_kkmSimplex_iff.mp hw₁ with ⟨hw₁0, hw₁1⟩
    rcases mem_kkmSimplex_iff.mp hw₂ with ⟨hw₂0, hw₂1⟩
    rw [Fin.sum_univ_two] at hw₁1 hw₂1
    have h0 : (w₁ 0) ^ 2 = (w₂ 0) ^ 2 := congrFun heq 0
    have hw0_eq : w₁ 0 = w₂ 0 := (sq_eq_sq₀ (hw₁0 0) (hw₂0 0)).mp h0
    have hw1_eq : w₁ 1 = w₂ 1 := by linarith
    funext i
    fin_cases i
    · exact hw0_eq
    · exact hw1_eq
  · intro u hu
    rcases mem_kkmSimplex_iff.mp hu with ⟨hu0, hu1⟩
    rw [Fin.sum_univ_two] at hu1
    have hu0_le : u 0 ≤ 1 := by linarith [hu0 1]
    let w : Fin 2 → ℝ := ![Real.sqrt (u 0), 1 - Real.sqrt (u 0)]
    have hsqrt_le : Real.sqrt (u 0) ≤ 1 := by
      calc Real.sqrt (u 0) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hu0_le
        _ = 1 := Real.sqrt_one
    have hw_mem : w ∈ kkmSimplex (Fin 2) := by
      rw [mem_kkmSimplex_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact Real.sqrt_nonneg (u 0)
        · exact sub_nonneg.mpr hsqrt_le
      · simp [w, Fin.sum_univ_two]
    refine ⟨w, hw_mem, ?_⟩
    funext i
    fin_cases i
    · change (Real.sqrt (u 0)) ^ 2 = u 0
      exact Real.sq_sqrt (hu0 0)
    · change 1 - (1 - (1 - Real.sqrt (u 0))) ^ 2 = u 1
      have hsub : 1 - (1 - Real.sqrt (u 0)) = Real.sqrt (u 0) := by ring
      rw [hsub, Real.sq_sqrt (hu0 0)]
      linarith
  · change (1 / 2 : ℝ) ^ 2 ≠ 1 / 2
    norm_num

/-! ## Theorem 3: Continuous Selection Theorem for WNQ Correspondences (`main.tex:273-279`) -/

private lemma continuous_finset_sum_aux {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Theorem 3 (`main.tex:273-279`): Every weakly naturally quasiconvex correspondence
$T : K \to 2^Y$ from a closed simplex $K$ in a Hausdorff real topological vector space $F$ into
a convex subset $Y$ of a real topological vector space $E$ admits a continuous selection on $K$. -/
theorem exists_continuousOn_selection_of_wnq {F E : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {m : ℕ} (s : Affine.Simplex ℝ F m) {Y : Set E} (hY : Convex ℝ Y)
    {T : F → Set E} (hT : IsWeaklyNaturallyQuasiconvexOn s.closedInterior Y T) :
    ∃ f : F → E, ContinuousOn f s.closedInterior ∧
      ∀ x ∈ s.closedInterior, f x ∈ T x ∧ f x ∈ Y := by
  classical
  rcases (isWeaklyNaturallyQuasiconvexOn_iff.mp hT) s.points
      (fun i ↦ s.point_mem_closedInterior i) with ⟨y, g, hy, hg, hcomb⟩
  let fSub : s.closedInterior → E :=
    fun x ↦ ∑ i : Fin (m + 1), g i (((simplexHomeomorph s).symm x).1 i) • y i
  have hfSub_cont : Continuous fSub := by
    refine continuous_finset_sum_aux Finset.univ fun i _ ↦ ?_
    have hcoord : Continuous fun x : s.closedInterior ↦ ((simplexHomeomorph s).symm x).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (simplexHomeomorph s).symm.continuous)
    exact ((hg.continuous_comp i).comp hcoord).smul continuous_const
  let f : F → E := fun x ↦ if hx : x ∈ s.closedInterior then fSub ⟨x, hx⟩ else 0
  refine ⟨f, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : s.closedInterior.domRestrict f = fSub := by
      ext x
      simp [f, x.2]
    rw [hEq]
    exact hfSub_cont
  · intro x hx
    have hfx : f x = ∑ i : Fin (m + 1), g i (((simplexHomeomorph s).symm ⟨x, hx⟩).1 i) • y i := by
      simp [f, fSub, hx]
    let w : Fin (m + 1) → ℝ := ((simplexHomeomorph s).symm ⟨x, hx⟩).1
    have hw : w ∈ kkmSimplex (Fin (m + 1)) := ((simplexHomeomorph s).symm ⟨x, hx⟩).2
    have hx_eq : ∑ i : Fin (m + 1), w i • s.points i = x := by
      simpa only [simplexBarycenter_apply] using
        simplexBarycenter_simplexHomeomorph_symm s ⟨x, hx⟩
    rw [hfx]
    refine ⟨?_, ?_⟩
    · have hmem := hcomb w hw
      rwa [hx_eq] at hmem
    · rcases mem_kkmSimplex_iff.mp (hg.mapsTo_stdSimplex hw) with ⟨hg0, hg1⟩
      exact hY.sum_mem (fun i _ ↦ hg0 i) hg1 fun i _ ↦ (hy i).2

/-- Counterexample showing that Theorem 3 (`main.tex:273-279`) fails without the Hausdorff
assumption `[T2Space F]`: on $\mathbb{R}$ endowed with the indiscrete topology, the correspondence
$T(x) = \{x\}$ on the $1$-simplex $[0, 1]$ into Euclidean $[0, 1]$ is weakly naturally quasiconvex
yet admits no continuous selection. -/
theorem theorem3_fails_without_t2 :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module ℝ F)
      (instTop : TopologicalSpace F) (_ : @ContinuousAdd F instTop _)
      (_ : @ContinuousSMul ℝ F _ _ instTop)
      (s : Affine.Simplex ℝ F 1) (Y : Set ℝ) (T : F → Set ℝ),
      Convex ℝ Y ∧ Y.Nonempty ∧
      IsWeaklyNaturallyQuasiconvexOn s.closedInterior Y T ∧
      ¬ ∃ f : F → ℝ, @ContinuousOn F ℝ instTop _ f s.closedInterior ∧
        ∀ x ∈ s.closedInterior, f x ∈ T x ∧ f x ∈ Y := by
  let hCAdd : @ContinuousAdd ℝ ⊤ _ := @ContinuousAdd.mk ℝ ⊤ _ continuous_top
  let hCSMul : @ContinuousSMul ℝ ℝ _ _ ⊤ := @ContinuousSMul.mk ℝ ℝ _ _ ⊤ continuous_top
  let pts : Fin 2 → ℝ := ![0, 1]
  have hpts_indep : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_comb i
    have h0 : (Finset.univ.weightedVSub pts w : ℝ) = 0 := hw_comb
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum] at h0
    simp only [Fin.sum_univ_two, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_zero, zero_add, mul_one] at h0
    rw [Fin.sum_univ_two] at hw_sum
    fin_cases i
    · dsimp; linarith
    · exact h0
  let s : Affine.Simplex ℝ ℝ 1 := ⟨pts, hpts_indep⟩
  let Y : Set ℝ := Set.Icc (0 : ℝ) 1
  let T : ℝ → Set ℝ := fun x ↦ {x}
  have hT_wnq : IsWeaklyNaturallyQuasiconvexOn s.closedInterior Y T := by
    rw [isWeaklyNaturallyQuasiconvexOn_iff]
    intro n x hx
    refine ⟨x, fun _ t ↦ t, fun i ↦ ⟨rfl, ?_⟩, isSimplexReparametrization_id (n + 1), ?_⟩
    · rcases (simplexBarycenter_bijOn_closedInterior s).surjOn (hx i) with ⟨w, hw, hwx⟩
      rcases mem_kkmSimplex_iff.mp hw with ⟨hw0, hw1⟩
      rw [← hwx, simplexBarycenter_apply, Fin.sum_univ_two]
      simp only [s, pts, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        mul_zero, zero_add, mul_one]
      rw [Fin.sum_univ_two] at hw1
      exact ⟨hw0 1, by linarith [hw0 0]⟩
    · intro w _
      rfl
  refine ⟨ℝ, inferInstance, inferInstance, ⊤, hCAdd, hCSMul, s, Y, T,
    convex_Icc 0 1, ⟨0, left_mem_Icc.mpr zero_le_one⟩, hT_wnq, ?_⟩
  rintro ⟨f, hf_cont, hf_sel⟩
  have h0_mem : (0 : ℝ) ∈ s.closedInterior := s.point_mem_closedInterior 0
  have h1_mem : (1 : ℝ) ∈ s.closedInterior := s.point_mem_closedInterior 1
  have hf0 : f 0 = 0 := by simpa [T] using (hf_sel 0 h0_mem).1
  have hf1 : f 1 = 1 := by simpa [T] using (hf_sel 1 h1_mem).1
  have hf_sub : @Continuous s.closedInterior ℝ
      (@instTopologicalSpaceSubtype ℝ (· ∈ s.closedInterior) ⊤) _
      (s.closedInterior.domRestrict f) :=
    (@continuousOn_iff_continuous_domRestrict ℝ ℝ ⊤ _ f s.closedInterior).mp hf_cont
  have hpre_open : @IsOpen s.closedInterior
      (@instTopologicalSpaceSubtype ℝ (· ∈ s.closedInterior) ⊤)
      ((s.closedInterior.domRestrict f) ⁻¹' Set.Iio (1 / 2 : ℝ)) :=
    (@continuous_def _ _ (@instTopologicalSpaceSubtype ℝ (· ∈ s.closedInterior) ⊤) _).mp
      hf_sub (Set.Iio (1 / 2 : ℝ)) isOpen_Iio
  rcases hpre_open with ⟨U, hU_open, hU_eq⟩
  rcases (@TopologicalSpace.isOpen_top_iff ℝ U).mp hU_open with rfl | rfl
  · have h0_in : (⟨0, h0_mem⟩ : s.closedInterior) ∈
        (s.closedInterior.domRestrict f) ⁻¹' Set.Iio (1 / 2 : ℝ) := by
      change f 0 < 1 / 2
      rw [hf0]; norm_num
    rw [← hU_eq] at h0_in
    exact h0_in
  · have h1_in : (⟨1, h1_mem⟩ : s.closedInterior) ∈ Subtype.val ⁻¹' (univ : Set ℝ) := trivial
    rw [hU_eq] at h1_in
    change f 1 < 1 / 2 at h1_in
    rw [hf1] at h1_in
    norm_num at h1_in

/-! ## Theorem 4: Fixed Point Theorem for WNQ Correspondences (`main.tex:321-326`) -/

/-- Theorem 4 (`main.tex:321-326`): Every weakly naturally quasiconvex self-correspondence on a
closed simplex in a real vector space (and hence in any real topological vector space) has a fixed
point. -/
theorem exists_fixedPt_of_wnq {F : Type*}
    [AddCommGroup F] [Module ℝ F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) {T : F → Set F}
    (hT : IsWeaklyNaturallyQuasiconvexOn s.closedInterior s.closedInterior T) :
    ∃ xStar ∈ s.closedInterior, xStar ∈ T xStar := by
  classical
  rcases (isWeaklyNaturallyQuasiconvexOn_iff.mp hT) s.points
      (fun i ↦ s.point_mem_closedInterior i) with ⟨y, g, hy, hg, hcomb⟩
  have hc_ex : ∀ i : Fin (m + 1), ∃ c ∈ kkmSimplex (Fin (m + 1)),
      simplexBarycenter s.points c = y i := fun i ↦
    (simplexBarycenter_bijOn_closedInterior s).surjOn (hy i).2
  choose c hc_mem hc_eq using hc_ex
  have hmaps : MapsTo (fun (w : Fin (m + 1) → ℝ) (j : Fin (m + 1)) ↦
      ∑ i : Fin (m + 1), g i (w i) * c i j)
      (kkmSimplex (Fin (m + 1))) (kkmSimplex (Fin (m + 1))) := by
    intro w hw
    rcases mem_kkmSimplex_iff.mp (hg.mapsTo_stdSimplex hw) with ⟨hg0, hg1⟩
    rw [mem_kkmSimplex_iff]
    refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
    · exact mul_nonneg (hg0 i) ((mem_kkmSimplex_iff.mp (hc_mem i)).1 j)
    · calc
        ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), g i (w i) * c i j
            = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), g i (w i) * c i j := Finset.sum_comm
        _ = ∑ i : Fin (m + 1), g i (w i) * ∑ j : Fin (m + 1), c i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
        _ = ∑ i : Fin (m + 1), g i (w i) * 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(mem_kkmSimplex_iff.mp (hc_mem i)).2]
        _ = 1 := by simpa only [mul_one] using hg1
  let φ : C(kkmSimplex (Fin (m + 1)), kkmSimplex (Fin (m + 1))) :=
    ⟨hmaps.restrict _ _ _, Continuous.subtype_mk (continuous_pi fun j ↦
      continuous_finset_sum_aux Finset.univ fun i _ ↦
        ((hg.continuous_comp i).comp ((continuous_apply i).comp continuous_subtype_val)).mul
          continuous_const) _⟩
  obtain ⟨wStar, hwStar⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_kkmSimplex (Fin (m + 1)))
    (convex_kkmSimplex (Fin (m + 1)))
    (kkmSimplex_nonempty (Fin (m + 1))) φ
  let xStar : F := simplexBarycenter s.points wStar.1
  refine ⟨xStar, simplexBarycenter_mapsTo_closedInterior s wStar.2, ?_⟩
  have hmem : ∑ i : Fin (m + 1), g i (wStar.1 i) • y i ∈ T xStar := by
    simpa only [xStar, simplexBarycenter_apply] using hcomb wStar.1 wStar.2
  have hsum_eq : ∑ i : Fin (m + 1), g i (wStar.1 i) • y i = xStar := by
    calc
      ∑ i : Fin (m + 1), g i (wStar.1 i) • y i
          = ∑ i : Fin (m + 1), g i (wStar.1 i) • ∑ j : Fin (m + 1), c i j • s.points j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hc_eq i, simplexBarycenter_apply]
      _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (g i (wStar.1 i) * c i j) • s.points j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
      _ = ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), (g i (wStar.1 i) * c i j) • s.points j :=
        Finset.sum_comm
      _ = ∑ j : Fin (m + 1), (∑ i : Fin (m + 1), g i (wStar.1 i) * c i j) • s.points j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul]
      _ = ∑ j : Fin (m + 1), wStar.1 j • s.points j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : ∑ i : Fin (m + 1), g i (wStar.1 i) * c i j = wStar.1 j :=
          congrArg (fun u ↦ u.1 j) hwStar
        exact congrArg (· • s.points j) hj
      _ = xStar := by simp [xStar, simplexBarycenter_apply]
  rwa [hsum_eq] at hmem

/-! ## Lemma 2: Graph Adherence of Thickened Correspondences (`main.tex:351-359`) -/

/-- Lemma 2 (`main.tex:351-359`, Yuan [20]): If $\mathcal{B}$ is a neighborhood basis of $0$ in a
topological additive group $E$ and $\widehat{y} \in \overline{T_V}(x^*)$ for every
$V \in \mathcal{B}$, where $T : A \to 2^Y$, then $\widehat{y} \in \overline{T}(x^*)$. -/
theorem mem_graphAdherence_of_forall_mem_nhds_zero {X E : Type*}
    [TopologicalSpace X] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {A : Set X} {Y : Set E} {T : X → Set E}
    (hTY : ∀ x ∈ A, T x ⊆ Y)
    {ℬ : Set (Set E)} (hℬ : (𝓝 (0 : E)).HasBasis (· ∈ ℬ) id)
    {xStar : X} {yHat : E}
    (hyHat : ∀ V ∈ ℬ, yHat ∈ graphAdherence A Y (thickenedCorrespondence Y T V) xStar) :
    yHat ∈ graphAdherence A Y T xStar := by
  obtain ⟨V₀, hV₀, _⟩ := hℬ.mem_iff.mp (Filter.univ_mem : (univ : Set E) ∈ 𝓝 (0 : E))
  have hyHatY : yHat ∈ Y := (mem_graphAdherence_iff.mp (hyHat V₀ hV₀)).1
  rw [mem_graphAdherence_iff]
  refine ⟨hyHatY, mem_closure_iff.mpr fun W hWo hxyW ↦ ?_⟩
  rcases isOpen_prod_iff.mp hWo xStar yHat hxyW with ⟨U, O, hUo, hOo, hxU, hyO, hUOW⟩
  have hsub_cont : Continuous (fun p : E × E ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
  have hpre : (fun p : E × E ↦ p.1 - p.2) ⁻¹' O ∈ 𝓝 (yHat, (0 : E)) :=
    hsub_cont.continuousAt.preimage_mem_nhds (by simpa only [sub_zero] using hOo.mem_nhds hyO)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  rcases hpre with ⟨O₁, hO₁, V₁, hV₁, hsub_O⟩
  rcases mem_nhds_iff.mp hO₁ with ⟨O₂, hO₂_sub, hO₂o, hyO₂⟩
  rcases hℬ.mem_iff.mp hV₁ with ⟨V, hVℬ, hVV₁⟩
  have hcl : (xStar, yHat) ∈ closure (correspondenceSubGraph A Y
      (thickenedCorrespondence Y T V)) := (mem_graphAdherence_iff.mp (hyHat V hVℬ)).2
  rcases mem_closure_iff.mp hcl (U ×ˢ O₂) (hUo.prod hO₂o) ⟨hxU, hyO₂⟩ with
    ⟨⟨x, z⟩, ⟨hxU', hzO₂⟩, hmem⟩
  rcases mem_correspondenceSubGraph_iff.mp hmem with ⟨hxA, _, hzTV⟩
  rcases (mem_thickenedCorrespondence_iff.mp hzTV).1 with ⟨t, htTx, v, hvV, htvz⟩
  have ht_eq : t = z - v := eq_sub_of_add_eq htvz
  have htO : t ∈ O := by
    rw [ht_eq]
    exact hsub_O (show (z, v) ∈ O₁ ×ˢ V₁ from ⟨hO₂_sub hzO₂, hVV₁ hvV⟩)
  exact ⟨(x, t), hUOW ⟨hxU', htO⟩, mem_correspondenceSubGraph_iff.mpr ⟨hxA, hTY x hxA htTx, htTx⟩⟩

/-! ## Theorems 5–7 and Corollary 1: Approximate, *-WCG, and *-WNQ Fixed Point Theorems -/

private lemma correspondenceSubGraph_thickened_mono {X F : Type*} [Add F]
    {A : Set X} {Y : Set F} {T : X → Set F} {V W : Set F} (hVW : V ⊆ W) :
    correspondenceSubGraph A Y (thickenedCorrespondence Y T V) ⊆
      correspondenceSubGraph A Y (thickenedCorrespondence Y T W) := by
  rintro ⟨x, y⟩ hmem
  rcases mem_correspondenceSubGraph_iff.mp hmem with ⟨hxA, hyY, hyTV⟩
  rw [mem_correspondenceSubGraph_iff]
  refine ⟨hxA, hyY, ?_⟩
  rcases mem_thickenedCorrespondence_iff.mp hyTV with ⟨hyadd, hyY'⟩
  exact mem_thickenedCorrespondence_iff.mpr ⟨add_subset_add_left hVW hyadd, hyY'⟩

/-- Theorem 5 (`main.tex:340-347`): If a correspondence $T : K \to 2^K$ on a closed simplex $K$ in
a real topological vector space is approximated on every neighborhood $V$ of $0$ by a WNQ
correspondence $T^V : K \to 2^K$ with
$\mathrm{Gr}(T^V) \subseteq \mathrm{cl}\,\mathrm{Gr}(T_V)$, then $\overline{T}$ has a fixed point
$x^* \in K$. -/
theorem exists_fixedPt_graphAdherence_of_approx_wnq {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) {T : F → Set F}
    (hTsub : ∀ x ∈ s.closedInterior, T x ⊆ s.closedInterior)
    (happrox : ∀ V ∈ 𝓝 (0 : F), ∃ T_V : F → Set F,
      IsWeaklyNaturallyQuasiconvexOn s.closedInterior s.closedInterior T_V ∧
      correspondenceSubGraph s.closedInterior s.closedInterior T_V ⊆
        closure (correspondenceSubGraph s.closedInterior s.closedInterior
          (thickenedCorrespondence s.closedInterior T V))) :
    ∃ xStar ∈ s.closedInterior,
      xStar ∈ graphAdherence s.closedInterior s.closedInterior T xStar := by
  let Q : {V : Set F // V ∈ 𝓝 (0 : F)} → Set F := fun V ↦
    (fun x : F ↦ (x, x)) ⁻¹' closure (correspondenceSubGraph s.closedInterior s.closedInterior
      (thickenedCorrespondence s.closedInterior T V.1))
  have hQ_closed : ∀ V : {V : Set F // V ∈ 𝓝 (0 : F)}, IsClosed (Q V) := fun V ↦
    isClosed_closure.preimage (continuous_id.prodMk continuous_id)
  have hQ_fip : ∀ t : Finset {V : Set F // V ∈ 𝓝 (0 : F)},
      (s.closedInterior ∩ ⋂ V ∈ t, Q V).Nonempty := by
    intro t
    let W : Set F := ⋂ V ∈ t, V.1
    have hW_nhds : W ∈ 𝓝 (0 : F) :=
      (Filter.biInter_finset_mem t).mpr fun V _ ↦ V.2
    rcases happrox W hW_nhds with ⟨T_W, hTW_wnq, hTW_sub⟩
    rcases exists_fixedPt_of_wnq s hTW_wnq with ⟨xW, hxW, hxW_fix⟩
    refine ⟨xW, hxW, mem_iInter₂.mpr fun V hVt ↦ ?_⟩
    have hWV : W ⊆ V.1 := biInter_subset_of_mem hVt
    have hcl_W : (xW, xW) ∈ closure (correspondenceSubGraph s.closedInterior s.closedInterior
        (thickenedCorrespondence s.closedInterior T W)) :=
      hTW_sub (mem_correspondenceSubGraph_iff.mpr ⟨hxW, hxW, hxW_fix⟩)
    exact closure_mono (correspondenceSubGraph_thickened_mono hWV) hcl_W
  rcases (isCompact_simplex_closedInterior s).inter_iInter_nonempty Q hQ_closed hQ_fip with
    ⟨xStar, hxStar, hxStar_Q⟩
  refine ⟨xStar, hxStar, ?_⟩
  refine mem_graphAdherence_of_forall_mem_nhds_zero hTsub (𝓝 (0 : F)).basis_sets ?_
  intro V hV
  exact mem_graphAdherence_iff.mpr ⟨hxStar, mem_iInter.mp hxStar_Q ⟨V, hV⟩⟩

/-- Theorem 6 (`main.tex:437-441`): Every correspondence $T : K \to 2^K$ with a $*$-weakly convex
graph on a closed simplex $K$ in a real topological vector space has a graph-adherence fixed point
$x^* \in \overline{T}(x^*)$. -/
theorem exists_fixedPt_graphAdherence_of_star_wcg {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) {T : F → Set F}
    (hTsub : ∀ x ∈ s.closedInterior, T x ⊆ s.closedInterior)
    (hT : HasStarWeaklyConvexGraphOn s.closedInterior s.closedInterior T) :
    ∃ xStar ∈ s.closedInterior,
      xStar ∈ graphAdherence s.closedInterior s.closedInterior T xStar :=
  exists_fixedPt_graphAdherence_of_approx_wnq s hTsub fun V hV ↦
    ⟨thickenedCorrespondence s.closedInterior T V,
      isStarWeaklyNaturallyQuasiconvexOn_iff.mp hT.isStarWeaklyNaturallyQuasiconvexOn V hV,
      subset_closure⟩

/-- Corollary 1 (`main.tex:445-457`): If $S, T : K \to 2^K$ on a closed simplex $K$ satisfy
$\overline{S}(x) \subseteq T(x)$ for all $x \in K$ and $S$ has a $*$-weakly convex graph, then
$T$ has a fixed point $x^* \in T(x^*)$. -/
theorem exists_fixedPt_of_graphAdherence_subset_of_star_wcg {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) {S T : F → Set F}
    (hSsub : ∀ x ∈ s.closedInterior, S x ⊆ s.closedInterior)
    (hST : ∀ x ∈ s.closedInterior,
      graphAdherence s.closedInterior s.closedInterior S x ⊆ T x)
    (hS : HasStarWeaklyConvexGraphOn s.closedInterior s.closedInterior S) :
    ∃ xStar ∈ s.closedInterior, xStar ∈ T xStar := by
  rcases exists_fixedPt_graphAdherence_of_star_wcg s hSsub hS with ⟨xStar, hxStar, hmem⟩
  exact ⟨xStar, hxStar, hST xStar hxStar hmem⟩

/-- Theorem 7 (`main.tex:474-479`): Every $*$-weakly naturally quasiconvex correspondence
$T : K \to 2^K$ on a closed simplex $K$ in a real topological vector space has a graph-adherence
fixed point $x^* \in \overline{T}(x^*)$. -/
theorem exists_fixedPt_graphAdherence_of_star_wnq {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {m : ℕ} (s : Affine.Simplex ℝ F m) {T : F → Set F}
    (hTsub : ∀ x ∈ s.closedInterior, T x ⊆ s.closedInterior)
    (hT : IsStarWeaklyNaturallyQuasiconvexOn s.closedInterior s.closedInterior T) :
    ∃ xStar ∈ s.closedInterior,
      xStar ∈ graphAdherence s.closedInterior s.closedInterior T xStar :=
  exists_fixedPt_graphAdherence_of_approx_wnq s hTsub fun V hV ↦
    ⟨thickenedCorrespondence s.closedInterior T V,
      isStarWeaklyNaturallyQuasiconvexOn_iff.mp hT V hV, subset_closure⟩

end Papers.arxiv_1304_0716
