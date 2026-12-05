module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v1), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1306_5879.ConfigurationSpace
public import Papers.arxiv_1306_5879.PresentationForward

import Mathlib.Tactic

/-!
# Moreira–Yoccoz Recurrence Implies Limit-Geometry Intersection (Proposition 1, Part 1)

This module formalizes the unperturbed intersection and open-neighborhood persistence halves of
Proposition 1 (`H.tex`, lines 262–265; cf. [MY] §2.3) for any pair of $C^{1+\varepsilon}$
expanding maps of type $\Sigma$ whose subshifts have `EveryLetterOccurs`: every relative
configuration in a recurrent compact set `L` has intersecting limit Cantor geometries, and this
property persists on an open neighborhood of each `u ∈ L`. It also provides cylinder-slice
compactness, Lipschitz bounds for limit geometries, and word-concatenation / rescaling helpers
used by the $C^{1+\varepsilon}$ perturbation bridge.

## Main declarations

* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.cantorSetSlice`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.isCompact_cantorSetSlice`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.nonempty_cantorSetSlice_of_everyLetterOccurs`:
  compactness and nonemptiness of each $K \cap I(a)$ under `EveryLetterOccurs`.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.lipschitz_limitGeom`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.wordInvBranch_concat`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.rescalingAffineEquiv`: uniform Lipschitz bound
  for `limitGeom`, word concatenation compatibility, and invertible affine rescalings.
* `Papers.arxiv_1306_5879.hasIntersectingLimitGeoms_of_isRecurrentCompact`,
  `Papers.arxiv_1306_5879.exists_isOpen_hasIntersectingLimitGeoms_of_isRecurrentCompact`:
  Proposition 1 (unperturbed limit-geometry intersection and open-neighborhood persistence).

## Source correspondence

* Section 2, Part 2 (`H.tex`, lines 262–265, Proposition 1): relative configurations in a
  recurrent compact set have intersecting limit geometries on a neighborhood.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine

section SliceAndWordHelpers

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

namespace TypeSigmaExpandingMap

/-- Fiber of the Cantor set `g.cantorSet` over a base letter `a : A`. -/
def cantorSetSlice (g : TypeSigmaExpandingMap B) (a : A) : Set ℝ :=
  {x : ℝ | (x, a) ∈ g.cantorSet}

lemma cantorSetSlice_def (g : TypeSigmaExpandingMap B) (a : A) :
    g.cantorSetSlice a = {x : ℝ | (x, a) ∈ g.cantorSet} := rfl

@[simp, grind =] lemma mem_cantorSetSlice_iff (g : TypeSigmaExpandingMap B) (a : A) (x : ℝ) :
    x ∈ g.cantorSetSlice a ↔ (x, a) ∈ g.cantorSet := Iff.rfl

lemma cantorSetSlice_subset_baseInterval (g : TypeSigmaExpandingMap B) (a : A) :
    g.cantorSetSlice a ⊆ g.baseInterval a := fun x hx ↦ by
  obtain ⟨w0, hw0, hxw0⟩ := (g.mem_cantorSet_iff (x, a)).mp hx 0
  rw [g.wordInterval_zero, hw0] at hxw0
  exact hxw0

theorem isCompact_cantorSetSlice (g : TypeSigmaExpandingMap B) (a : A) :
    IsCompact (g.cantorSetSlice a) := by
  have heq : g.cantorSetSlice a =
      ⋂ n : ℕ, ⋃ (w : {w : AdmissibleWord B n // w.head = a}), g.wordInterval w.1 := by
    ext x
    simp only [mem_cantorSetSlice_iff, mem_cantorSet_iff, mem_iInter, mem_iUnion, Subtype.exists,
      exists_prop]
  have hclosed : IsClosed (g.cantorSetSlice a) := by
    rw [heq]
    refine isClosed_iInter fun n ↦ ?_
    let _ : Finite (AdmissibleWord B n) :=
      Finite.of_injective (fun w : AdmissibleWord B n ↦ (w : Fin (n + 1) → A)) fun w₁ w₂ h ↦
        AdmissibleWord.ext fun i ↦ congrFun h i
    refine isClosed_iUnion_of_finite fun w ↦ ?_
    rw [g.wordInterval_eq_Icc]
    exact isClosed_Icc
  exact (isCompact_Icc.of_isClosed_subset hclosed
    ((g.cantorSetSlice_subset_baseInterval a).trans (by rw [g.baseInterval_def])))

private lemma wordInterval_subset_init' (g : TypeSigmaExpandingMap B) {k : ℕ}
    (u : AdmissibleWord B (k + 1)) : g.wordInterval u ⊆ g.wordInterval u.init := by
  rintro _ ⟨z, hz, rfl⟩
  let e : B := ⟨(u (Fin.last k).castSucc, u (Fin.last k).succ), u.step_mem (Fin.last k)⟩
  have he1 : e.1.1 = u.init.last := rfl
  rw [g.wordInvBranch_init_comp u, Function.comp_apply]
  exact ⟨g.invBranch e z, he1 ▸ g.sub_subset_base e (g.mapsTo_invBranch e hz), rfl⟩

theorem nonempty_cantorSetSlice_of_everyLetterOccurs (g : TypeSigmaExpandingMap B)
    (hB : EveryLetterOccurs B) (a : A) : (g.cantorSetSlice a).Nonempty := by
  obtain ⟨ω, hω, n₀, hn₀⟩ := hB a
  let w : ∀ m : ℕ, AdmissibleWord B m := fun m ↦
    { toFun := fun k ↦ ω (n₀ + (k.1 : ℤ))
      step_mem := fun k ↦ by
        simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
          hω (n₀ + (k.1 : ℤ)) }
  have hw_init : ∀ m : ℕ, (w (m + 1)).init = w m := fun m ↦ by
    ext i; rfl
  have hanti : ∀ m : ℕ, g.wordInterval (w (m + 1)) ⊆ g.wordInterval (w m) := fun m ↦ by
    simpa [hw_init m] using wordInterval_subset_init' g (w (m + 1))
  have hne : ∀ m : ℕ, (g.wordInterval (w m)).Nonempty := fun m ↦ by
    rw [g.wordInterval_eq_Icc]
    exact nonempty_Icc.mpr (g.lt_wordInterval (w m)).le
  have hcomp : IsCompact (g.wordInterval (w 0)) := by
    rw [g.wordInterval_eq_Icc]; exact isCompact_Icc
  have hclosed : ∀ m : ℕ, IsClosed (g.wordInterval (w m)) := fun m ↦ by
    rw [g.wordInterval_eq_Icc]; exact isClosed_Icc
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m ↦ g.wordInterval (w m)) hanti hne hcomp hclosed
  refine ⟨x, fun m ↦ ⟨w m, ?_, mem_iInter.mp hx m⟩⟩
  change ω (n₀ + ((0 : Fin (m + 1)).1 : ℤ)) = a
  simpa using hn₀

lemma limitGeom_mem_baseInterval (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    g.limitGeom θ x ∈ g.baseInterval (thetaZero θ) :=
  (g.bijOn_limitGeom θ).mapsTo hx

/-- Uniform Lipschitz bound for `g.limitGeom θ` on `g.baseInterval (thetaZero θ)`. -/
theorem lipschitz_limitGeom (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    {x y : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ))
    (hy : y ∈ g.baseInterval (thetaZero θ)) :
    |g.limitGeom θ x - g.limitGeom θ y| ≤
      (g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst)) * |x - y| := by
  let L : ℝ := g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst)
  have hL_pos : 0 < L := by
    have := g.maxBaseLength_pos; have := g.minBaseLength_pos; positivity
  have hlip : LipschitzOnWith (Real.toNNReal L) (g.limitGeom θ)
      (g.baseInterval (thetaZero θ)) := by
    rw [baseInterval_def]
    refine Convex.lipschitzOnWith_of_nnNorm_derivWithin_le (convex_Icc _ _)
      (fun t ht ↦ (g.hasDerivWithinAt_limitGeom θ ht).differentiableWithinAt) fun t ht ↦ ?_
    rw [← baseInterval_def] at ht ⊢
    rw [g.derivWithin_limitGeom θ ht, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ hL_pos.le]
    have hnum_pos : 0 < g.baseLength (thetaZero θ) * g.limitDensity θ t :=
      mul_pos (g.baseLength_pos _) (g.limitDensity_pos θ t)
    have hden_pos : 0 < g.limitGeomNorm θ := g.limitGeomNorm_pos θ
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    have h1 : g.baseLength (thetaZero θ) * g.limitDensity θ t ≤
        g.maxBaseLength * Real.exp g.distortionTailConst :=
      mul_le_mul (g.baseLength_le_maxBaseLength _) (g.limitDensity_bounds θ ht).2
        (g.limitDensity_pos θ t).le g.maxBaseLength_pos.le
    have h2 : g.minBaseLength * Real.exp (-g.distortionTailConst) ≤ g.limitGeomNorm θ :=
      (g.limitGeomNorm_bounds θ).1
    have h2_pos : 0 < g.minBaseLength * Real.exp (-g.distortionTailConst) :=
      mul_pos g.minBaseLength_pos (Real.exp_pos _)
    refine (div_le_div₀ (mul_nonneg g.maxBaseLength_pos.le (Real.exp_pos _).le)
      h1 h2_pos h2).trans_eq ?_
    dsimp only [L]
    rw [mul_div_mul_comm, ← Real.exp_sub, sub_neg_eq_add, two_mul]
  simpa [Real.dist_eq, Real.coe_toNNReal _ hL_pos.le] using hlip.dist_le_mul x hx y hy

/-- Word inverse branches compose anti-homomorphically with word concatenation. -/
theorem wordInvBranch_concat (g : TypeSigmaExpandingMap B) {m n : ℕ} :
    ∀ (w₁ : AdmissibleWord B m) (w₂ : AdmissibleWord B n) (h : w₁.last = w₂.head) (x : ℝ),
      g.wordInvBranch (w₁.concat w₂ h) x = g.wordInvBranch w₁ (g.wordInvBranch w₂ x) := by
  induction n with
  | zero =>
    intro w₁ w₂ h x
    have hw₂ : w₂ = AdmissibleWord.nil B w₁.last := by
      ext i; rw [Fin.eq_zero i]; simpa [AdmissibleWord.head_def] using h.symm
    subst hw₂
    have hc : w₁.concat (AdmissibleWord.nil B w₁.last) h = w₁ := by
      ext i
      change (if hi : i.val ≤ m then w₁ ⟨i.val, _⟩ else _) = w₁ i
      rw [dite_eq_left (Nat.le_of_lt_succ i.isLt)]
    rw [hc, g.wordInvBranch_zero_apply]
  | succ k ih =>
    intro w₁ w₂ h x
    have hinit_eq : (w₁.concat w₂ h).init = w₁.concat w₂.init (by simpa using h) := by
      ext i
      change (if hi : i.castSucc.val ≤ m then _ else _) = if hi : i.val ≤ m then _ else _
      simp only [Fin.val_castSucc]; split_ifs <;> rfl
    have hlast : (⟨((w₁.concat w₂ h) (Fin.last (m + k)).castSucc,
          (w₁.concat w₂ h) (Fin.last (m + k)).succ),
        (w₁.concat w₂ h).step_mem (Fin.last (m + k))⟩ : B) =
        ⟨(w₂ (Fin.last k).castSucc, w₂ (Fin.last k).succ), w₂.step_mem (Fin.last k)⟩ := by
      ext
      · change (w₁.concat w₂ h).init.last = w₂.init.last
        rw [hinit_eq, AdmissibleWord.concat_last]
      · change (w₁.concat w₂ h).last = w₂.last
        exact AdmissibleWord.concat_last w₁ w₂ h
    have hcomp1 := g.wordInvBranch_init_comp (n := m + k) (w₁.concat w₂ h)
    have hcomp2 := g.wordInvBranch_init_comp (n := k) w₂
    rw [congrFun hcomp1 x, congrFun hcomp2 x, Function.comp_apply, Function.comp_apply,
      hinit_eq, hlast]
    exact ih w₁ w₂.init (by simpa using h) _

/-- Invertible affine rescaling $B(\underline{a}) \in (\mathbb{R} \simeqᵃ[\mathbb{R}] \mathbb{R})$
associated with `g.rescalingAffine w`. -/
noncomputable def rescalingAffineEquiv (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) : ℝ ≃ᵃ[ℝ] ℝ :=
  mkAffineEquiv (g.rescalingSlope w) (g.rescalingSlope_ne_zero w)
    (g.baseLeft w.last - g.rescalingSlope w * g.wordInvBranch w (g.baseLeft w.last))

@[simp, grind =] lemma rescalingAffineEquiv_apply (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) (y : ℝ) :
    g.rescalingAffineEquiv w y = g.rescalingAffine w y := by
  rw [rescalingAffineEquiv, mkAffineEquiv_apply, rescalingAffine_apply]; ring

@[simp, grind =] lemma affineSlope_rescalingAffineEquiv (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) :
    affineSlope (g.rescalingAffineEquiv w) = g.rescalingSlope w := by
  simp [rescalingAffineEquiv]

lemma affineSlope_rescalingAffineEquiv_symm (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) :
    affineSlope (g.rescalingAffineEquiv w)⁻¹ = (g.rescalingSlope w)⁻¹ := by
  simp

lemma abs_affineSlope_rescalingAffineEquiv_symm (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) :
    |affineSlope (g.rescalingAffineEquiv w)⁻¹| = g.wordLength w / g.baseLength w.last := by
  rw [affineSlope_rescalingAffineEquiv_symm, abs_inv, g.abs_rescalingSlope, inv_div]

end TypeSigmaExpandingMap

lemma isCompact_affineLimitCantor (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) :
    IsCompact (affineLimitCantor g u) := by
  rw [affineLimitCantor_def]
  have hcomp_sl := g.isCompact_cantorSetSlice (thetaZero u.1)
  have hsub := g.cantorSetSlice_subset_baseInterval (thetaZero u.1)
  have hcomp_k : IsCompact (g.limitGeom u.1 '' g.cantorSetSlice (thetaZero u.1)) :=
    hcomp_sl.image_of_continuousOn ((g.continuousOn_limitGeom u.1).mono hsub)
  have hcont_aff : Continuous (fun x : ℝ ↦ u.2 x) :=
    by simp_rw [affineEquiv_apply_eq]; fun_prop
  exact hcomp_k.image hcont_aff

lemma nonempty_affineLimitCantor_of_everyLetterOccurs (g : TypeSigmaExpandingMap B)
    (hB : EveryLetterOccurs B) (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) :
    (affineLimitCantor g u).Nonempty := by
  obtain ⟨x, hx⟩ := g.nonempty_cantorSetSlice_of_everyLetterOccurs hB (thetaZero u.1)
  exact ⟨u.2 (g.limitGeom u.1 x), g.limitGeom u.1 x, ⟨x, hx, rfl⟩, rfl⟩

end SliceAndWordHelpers

/-! ### 1. Proposition 1 (unperturbed limit-geometry intersection and neighborhood persistence) -/

section PropositionOneUnperturbed

variable {A A' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {B : Finset (A × A)} {B' : Finset (A' × A')}

private structure RecChainState (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B')
    (p₀ : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ)))
    (L : Set (AffinePairQuotient B B')) (k : ℕ) where
  len₁ : ℕ
  len₂ : ℕ
  len_ge : k ≤ len₁ + len₂
  word₁ : AdmissibleWord B len₁
  word₂ : AdmissibleWord B' len₂
  hw₁ : word₁.head = thetaZero p₀.1.1
  hw₂ : word₂.head = thetaZero p₀.2.1
  mem_L : affinePairMk B B' (g.renormWord p₀.1 word₁ hw₁, g'.renormWord p₀.2 word₂ hw₂) ∈ L

private noncomputable def stepRecChain (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B')
    {p₀ : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ))}
    {L : Set (AffinePairQuotient B B')} (hL : IsRecurrentCompact g g' L)
    (k : ℕ) (s : RecChainState g g' p₀ L k) : RecChainState g g' p₀ L (k + 1) := by
  classical
  let p_k := (g.renormWord p₀.1 s.word₁ s.hw₁, g'.renormWord p₀.2 s.word₂ s.hw₂)
  let u_k := affinePairMk B B' p_k
  have hrec := hL.2.2 u_k s.mem_L
  let ℓ := Classical.choose hrec
  have h1 := Classical.choose_spec hrec
  let ℓ' := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let w := Classical.choose h2
  have h3 := Classical.choose_spec h2
  let w' := Classical.choose h3
  have h4 := Classical.choose_spec h3
  let hw : w.head = thetaZero (leftShiftProj u_k) := Classical.choose h4
  have h5 := Classical.choose_spec h4
  let hw' : w'.head = thetaZero (rightShiftProj u_k) := Classical.choose h5
  have hspec := Classical.choose_spec h5
  have hc₁ : s.word₁.last = w.head := by
    rw [hw, leftShiftProj_mk, TypeSigmaExpandingMap.thetaZero_renormWord]
  have hc₂ : s.word₂.last = w'.head := by
    rw [hw', rightShiftProj_mk, TypeSigmaExpandingMap.thetaZero_renormWord]
  let W₁ := s.word₁.concat w hc₁
  let W₂ := s.word₂.concat w' hc₂
  have hW₁ : W₁.head = thetaZero p₀.1.1 := by
    rw [AdmissibleWord.concat_head]; exact s.hw₁
  have hW₂ : W₂.head = thetaZero p₀.2.1 := by
    rw [AdmissibleWord.concat_head]; exact s.hw₂
  have hmem : affinePairMk B B'
      (g.renormWord p₀.1 W₁ hW₁, g'.renormWord p₀.2 W₂ hW₂) ∈ L := by
    have hren1 : g.renormWord p₀.1 W₁ hW₁ =
        g.renormWord p_k.1 w (leftShiftProj_mk p_k ▸ hw) :=
      g.renormWord_concat p₀.1 s.word₁ w hc₁ s.hw₁ hW₁ (leftShiftProj_mk p_k ▸ hw)
    have hren2 : g'.renormWord p₀.2 W₂ hW₂ =
        g'.renormWord p_k.2 w' (rightShiftProj_mk p_k ▸ hw') :=
      g'.renormWord_concat p₀.2 s.word₂ w' hc₂ s.hw₂ hW₂ (rightShiftProj_mk p_k ▸ hw')
    have hq := (quotientRenormWord_mk g g' p_k w w' hw hw').symm
    rw [← hren1, ← hren2] at hq
    exact interior_subset (hq ▸ hspec.2)
  exact
    { len₁ := s.len₁ + ℓ
      len₂ := s.len₂ + ℓ'
      len_ge := by have := s.len_ge; have := hspec.1; omega
      word₁ := W₁
      word₂ := W₂
      hw₁ := hW₁
      hw₂ := hW₂
      mem_L := hmem }

private lemma abs_affineSlope_renormWord_le (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) {n : ℕ} (w : AdmissibleWord B n)
    (hw : w.head = thetaZero u.1) :
    |affineSlope (g.renormWord u w hw).2| ≤
      (|affineSlope u.2| *
        (g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst)) *
        g.maxBaseLength / g.minBaseLength) * g.contractionRate ^ n := by
  have himg := g.image_renormWord_baseInterval u w hw
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hL : (g.renormWord u w hw).2 (g.baseLeft w.last) ∈
      (fun x ↦ u.2 (g.limitGeom u.1 x)) '' g.wordInterval w := by
    rw [← himg]; exact Set.mem_image_of_mem _ (left_mem_Icc.mpr hle)
  have hR : (g.renormWord u w hw).2 (g.baseRight w.last) ∈
      (fun x ↦ u.2 (g.limitGeom u.1 x)) '' g.wordInterval w := by
    rw [← himg]; exact Set.mem_image_of_mem _ (right_mem_Icc.mpr hle)
  rcases hL with ⟨xL, hxL, hxL_eq⟩
  rcases hR with ⟨xR, hxR, hxR_eq⟩
  have hxL_base : xL ∈ g.baseInterval (thetaZero u.1) :=
    hw ▸ g.wordInterval_subset_base w hxL
  have hxR_base : xR ∈ g.baseInterval (thetaZero u.1) :=
    hw ▸ g.wordInterval_subset_base w hxR
  have hsub_len : (g.renormWord u w hw).2 (g.baseRight w.last) -
      (g.renormWord u w hw).2 (g.baseLeft w.last) =
      affineSlope (g.renormWord u w hw).2 * g.baseLength w.last := by
    rw [affineEquiv_apply_eq, affineEquiv_apply_eq, TypeSigmaExpandingMap.baseLength_def]; ring
  have hsub_u : u.2 (g.limitGeom u.1 xR) - u.2 (g.limitGeom u.1 xL) =
      affineSlope u.2 * (g.limitGeom u.1 xR - g.limitGeom u.1 xL) := by
    rw [affineEquiv_apply_eq, affineEquiv_apply_eq]; ring
  have hx_dist : |xR - xL| ≤ g.wordLength w := by
    rw [g.wordInterval_eq_Icc w] at hxL hxR
    rw [TypeSigmaExpandingMap.wordLength_def]
    exact abs_le.mpr ⟨by linarith [hxL.2, hxR.1], by linarith [hxL.1, hxR.2]⟩
  have hlip := g.lipschitz_limitGeom u.1 hxR_base hxL_base
  have hwlen := g.wordLength_le_geometric w
  have hdiff_bd : |affineSlope (g.renormWord u w hw).2 * g.baseLength w.last| ≤
      |affineSlope u.2| *
        (g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst)) *
        (g.contractionRate ^ n * g.maxBaseLength) := by
    rw [← hsub_len, ← hxL_eq, ← hxR_eq, hsub_u, abs_mul]
    have hL_nn : 0 ≤ g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst) := by
      have := g.maxBaseLength_pos; have := g.minBaseLength_pos; positivity
    calc
      |affineSlope u.2| * |g.limitGeom u.1 xR - g.limitGeom u.1 xL|
        ≤ |affineSlope u.2| *
            ((g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst)) *
              |xR - xL|) :=
          mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
      _ ≤ |affineSlope u.2| *
            ((g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst)) *
              (g.contractionRate ^ n * g.maxBaseLength)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hx_dist.trans hwlen) hL_nn) (abs_nonneg _)
      _ = _ := by ring
  rw [abs_mul, abs_of_pos (g.baseLength_pos w.last)] at hdiff_bd
  have hmin_mul : |affineSlope (g.renormWord u w hw).2| * g.minBaseLength ≤
      |affineSlope u.2| *
        (g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst)) *
        (g.contractionRate ^ n * g.maxBaseLength) :=
    (mul_le_mul_of_nonneg_left (g.minBaseLength_le_baseLength w.last) (abs_nonneg _)).trans
      hdiff_bd
  calc
    |affineSlope (g.renormWord u w hw).2|
      ≤ (|affineSlope u.2| *
          (g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst)) *
          (g.contractionRate ^ n * g.maxBaseLength)) / g.minBaseLength :=
        (le_div_iff₀ g.minBaseLength_pos).mpr hmin_mul
    _ = _ := by ring

private noncomputable def maxBaseAbsEndpoint (g : TypeSigmaExpandingMap B) : ℝ :=
  if hA : (Finset.univ : Finset A).Nonempty then
    Finset.univ.sup' hA fun a ↦ max |g.baseLeft a| |g.baseRight a|
  else 1

private lemma abs_le_maxBaseAbsEndpoint (g : TypeSigmaExpandingMap B) {a : A} {x : ℝ}
    (hx : x ∈ g.baseInterval a) : |x| ≤ maxBaseAbsEndpoint g := by
  have hA : (Finset.univ : Finset A).Nonempty := ⟨a, Finset.mem_univ a⟩
  unfold maxBaseAbsEndpoint
  rw [dite_eq_left hA]
  refine le_trans ?_ (Finset.le_sup' (fun b : A ↦ max |g.baseLeft b| |g.baseRight b|)
    (Finset.mem_univ a))
  rw [g.baseInterval_def] at hx
  have hL : |g.baseLeft a| ≤ max |g.baseLeft a| |g.baseRight a| := le_max_left _ _
  have hR : |g.baseRight a| ≤ max |g.baseLeft a| |g.baseRight a| := le_max_right _ _
  exact abs_le.mpr ⟨by linarith [neg_abs_le (g.baseLeft a), hx.1],
    by linarith [le_abs_self (g.baseRight a), hx.2]⟩

private lemma maxBaseAbsEndpoint_nonneg (g : TypeSigmaExpandingMap B) :
    0 ≤ maxBaseAbsEndpoint g := by
  by_cases hA : (Finset.univ : Finset A).Nonempty
  · obtain ⟨a, _⟩ := hA
    exact (abs_nonneg _).trans (abs_le_maxBaseAbsEndpoint g (left_mem_Icc.mpr (g.lt_base a).le))
  · simp [maxBaseAbsEndpoint, hA]

private lemma invBranch_cantorSet_mem' (g : TypeSigmaExpandingMap B) (e : B) {x : ℝ}
    (hx : (x, e.1.2) ∈ g.cantorSet) : (g.invBranch e x, e.1.1) ∈ g.cantorSet := by
  intro n
  rcases (g.mem_cantorSet_iff _).mp hx n with ⟨wn, hwn, hxwn⟩
  let u : AdmissibleWord B (n + 1) :=
    { toFun := Fin.cases e.1.1 wn
      step_mem := fun j ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · have heq : wn 0 = e.1.2 := hwn
          change (e.1.1, wn 0) ∈ B
          rw [heq]; exact e.2
        · exact wn.step_mem i }
  have hutail : u.tail = wn := by ext i; rfl
  have huhead : u.head = e.1.1 := rfl
  have hu1 : u 1 = wn 0 := by
    have h1 : (1 : Fin (n + 2)) = Fin.succ 0 := Fin.ext (by simp)
    change Fin.cases e.1.1 wn 1 = wn 0
    rw [h1, Fin.cases_succ]
  have he01 : (⟨(u 0, u 1), u.step_mem 0⟩ : B) = e := by
    have heq : wn 0 = e.1.2 := hwn
    ext <;> [rfl; exact hu1.trans heq]
  have hu_mem : g.invBranch e x ∈ g.wordInterval u := by
    rw [g.wordInterval_succ_eq_image u, hutail, he01]
    exact Set.mem_image_of_mem _ hxwn
  exact ⟨u.init, by simpa using huhead, g.wordInterval_subset_init' u hu_mem⟩

private lemma wordInvBranch_cantorSet_mem' (g : TypeSigmaExpandingMap B) :
    ∀ {m : ℕ} (w : AdmissibleWord B m) {x : ℝ},
      (x, w.last) ∈ g.cantorSet → (g.wordInvBranch w x, w.head) ∈ g.cantorSet
  | 0, w, x, hx => by
      have h0 : w.head = w.last := rfl
      simpa [h0] using hx
  | _ + 1, w, x, hx => by
      have htail := wordInvBranch_cantorSet_mem' g w.tail (by simpa using hx)
      rw [g.wordInvBranch_succ_apply]
      exact invBranch_cantorSet_mem' g ⟨(w 0, w 1), w.step_mem 0⟩ (by simpa using htail)

/-- **Proposition 1** (unperturbed limit-geometry intersection, `H.tex` lines 262–265; cf. [MY]
§2.3): under `EveryLetterOccurs` on both subshifts, every relative configuration `u` in a recurrent
compact set `L ⊆ AffinePairQuotient B B'` has intersecting limit Cantor geometries. -/
theorem hasIntersectingLimitGeoms_of_isRecurrentCompact
    (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B')
    (hB : EveryLetterOccurs B) (hB' : EveryLetterOccurs B')
    {L : Set (AffinePairQuotient B B')} (hL : IsRecurrentCompact g g' L)
    {u : AffinePairQuotient B B'} (hu : u ∈ L) :
    hasIntersectingLimitGeoms g g' u := by
  let x₀ := relativeHomeomorph B B' u
  let p₀ : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ)) :=
    ((x₀.1, 1), (x₀.2.1, mkAffineEquiv x₀.2.2.1.1 x₀.2.2.1.2 x₀.2.2.2))
  have hu_eq : affinePairMk B B' p₀ = u := by
    have hsym : (relativeHomeomorph B B').symm (relativeHomeomorph B B' u) = u :=
      (relativeHomeomorph B B').symm_apply_apply u
    rwa [relativeHomeomorph_symm_apply] at hsym
  let s₀ : RecChainState g g' p₀ L 0 :=
    { len₁ := 0
      len₂ := 0
      len_ge := le_rfl
      word₁ := AdmissibleWord.nil B (thetaZero p₀.1.1)
      word₂ := AdmissibleWord.nil B' (thetaZero p₀.2.1)
      hw₁ := rfl
      hw₂ := rfl
      mem_L := by change affinePairMk B B' p₀ ∈ L; rw [hu_eq]; exact hu }
  let seq : ∀ k : ℕ, RecChainState g g' p₀ L k :=
    Nat.rec s₀ fun k s ↦ stepRecChain g g' hL k s
  let sAbs : AffinePairQuotient B B' → ℝ := fun v ↦ |(relativeHomeomorph B B' v).2.2.1.1|
  let tAbs : AffinePairQuotient B B' → ℝ := fun v ↦ |(relativeHomeomorph B B' v).2.2.2|
  have hsAbs_cont : Continuous sAbs :=
    (continuous_subtype_val.comp (continuous_fst.comp
      ((continuous_snd.comp continuous_snd).comp (relativeHomeomorph B B').continuous))).abs
  have htAbs_cont : Continuous tAbs :=
    (continuous_snd.comp ((continuous_snd.comp continuous_snd).comp
      (relativeHomeomorph B B').continuous)).abs
  obtain ⟨v_min, hv_min, hs_min⟩ := hL.2.1.exists_isMinOn hL.1 hsAbs_cont.continuousOn
  obtain ⟨v_max, hv_max, hs_max⟩ := hL.2.1.exists_isMaxOn hL.1 hsAbs_cont.continuousOn
  obtain ⟨w_max, hw_max, ht_max⟩ := hL.2.1.exists_isMaxOn hL.1 htAbs_cont.continuousOn
  set sMin := sAbs v_min
  set sMax := sAbs v_max
  set tMax := tAbs w_max
  have hsMin_pos : 0 < sMin := abs_pos.mpr (relativeHomeomorph B B' v_min).2.2.1.2
  have hsMax_nn : 0 ≤ sMax := abs_nonneg _
  have htMax_nn : 0 ≤ tMax := abs_nonneg _
  let K₁ := |affineSlope p₀.1.2| *
    (g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst)) *
    g.maxBaseLength / g.minBaseLength
  let K₂ := |affineSlope p₀.2.2| *
    (g'.maxBaseLength / g'.minBaseLength * Real.exp (2 * g'.distortionTailConst)) *
    g'.maxBaseLength / g'.minBaseLength
  let K₀ := max K₁ (K₂ / sMin)
  let ρ := max g.contractionRate g'.contractionRate
  have hρ_nn : 0 ≤ ρ := le_max_of_le_left g.contractionRate_pos.le
  have hρ_lt : ρ < 1 := max_lt g.contractionRate_lt_one g'.contractionRate_lt_one
  have hK₀_nn : 0 ≤ K₀ := by
    refine le_max_of_le_left ?_
    have := g.maxBaseLength_pos; have := g.minBaseLength_pos; positivity
  have hslope_bd : ∀ k : ℕ,
      |affineSlope (g.renormWord p₀.1 (seq k).word₁ (seq k).hw₁).2| ≤ K₀ * ρ ^ (k / 2) := by
    intro k
    let p_k := (g.renormWord p₀.1 (seq k).word₁ (seq k).hw₁,
      g'.renormWord p₀.2 (seq k).word₂ (seq k).hw₂)
    have hs_mem : sMin ≤ |affineSlope p_k.2.2 / affineSlope p_k.1.2| ∧
        |affineSlope p_k.2.2 / affineSlope p_k.1.2| ≤ sMax :=
      ⟨hs_min (seq k).mem_L, hs_max (seq k).mem_L⟩
    have ha1_pos : 0 < |affineSlope p_k.1.2| := abs_pos.mpr (affineSlope_ne_zero _)
    have hcases : k / 2 ≤ (seq k).len₁ ∨ k / 2 ≤ (seq k).len₂ := by
      have := (seq k).len_ge; omega
    rcases hcases with h1 | h2
    · have hbd1 := abs_affineSlope_renormWord_le g p₀.1 (seq k).word₁ (seq k).hw₁
      have hpow : g.contractionRate ^ (seq k).len₁ ≤ ρ ^ (k / 2) :=
        (pow_le_pow_of_le_one g.contractionRate_pos.le g.contractionRate_lt_one.le h1).trans
          (pow_le_pow_left₀ g.contractionRate_pos.le (le_max_left _ _) _)
      have hK₁_nn : 0 ≤ K₁ := by
        have := g.maxBaseLength_pos; have := g.minBaseLength_pos; positivity
      exact hbd1.trans (mul_le_mul (le_max_left K₁ (K₂ / sMin)) hpow
        (pow_nonneg g.contractionRate_pos.le _) hK₀_nn)
    · have hbd2 := abs_affineSlope_renormWord_le g' p₀.2 (seq k).word₂ (seq k).hw₂
      have hpow : g'.contractionRate ^ (seq k).len₂ ≤ ρ ^ (k / 2) :=
        (pow_le_pow_of_le_one g'.contractionRate_pos.le g'.contractionRate_lt_one.le h2).trans
          (pow_le_pow_left₀ g'.contractionRate_pos.le (le_max_right _ _) _)
      have hs1_le : |affineSlope p_k.1.2| ≤ |affineSlope p_k.2.2| / sMin := by
        rw [abs_div] at hs_mem
        have hs' : sMin * |affineSlope p_k.1.2| ≤ |affineSlope p_k.2.2| :=
          (le_div_iff₀ ha1_pos).mp hs_mem.1
        exact (le_div_iff₀ hsMin_pos).mpr (by linarith)
      have hbd2' : |affineSlope p_k.2.2| / sMin ≤ (K₂ / sMin) * ρ ^ (k / 2) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (hbd2.trans (mul_le_mul_of_nonneg_left hpow (by
            have := g'.maxBaseLength_pos; have := g'.minBaseLength_pos; positivity)))
          hsMin_pos.le
      exact (hs1_le.trans hbd2').trans (mul_le_mul_of_nonneg_right (le_max_right K₁ (K₂ / sMin))
        (pow_nonneg hρ_nn _))
  let pts : ℕ → ℝ × ℝ := fun k ↦
    let p_k := (g.renormWord p₀.1 (seq k).word₁ (seq k).hw₁,
      g'.renormWord p₀.2 (seq k).word₂ (seq k).hw₂)
    let u_k :=
      Classical.choose (g.nonempty_cantorSetSlice_of_everyLetterOccurs hB (seq k).word₁.last)
    let v_k :=
      Classical.choose (g'.nonempty_cantorSetSlice_of_everyLetterOccurs hB' (seq k).word₂.last)
    (p_k.1.2 (g.limitGeom p_k.1.1 u_k), p_k.2.2 (g'.limitGeom p_k.2.1 v_k))
  have hpts_mem : ∀ k : ℕ, pts k ∈ affineLimitCantor g p₀.1 ×ˢ affineLimitCantor g' p₀.2 := by
    intro k
    let u_k :=
      Classical.choose (g.nonempty_cantorSetSlice_of_everyLetterOccurs hB (seq k).word₁.last)
    let v_k :=
      Classical.choose (g'.nonempty_cantorSetSlice_of_everyLetterOccurs hB' (seq k).word₂.last)
    have hu_k : u_k ∈ g.cantorSetSlice (seq k).word₁.last :=
      Classical.choose_spec (g.nonempty_cantorSetSlice_of_everyLetterOccurs hB (seq k).word₁.last)
    have hv_k : v_k ∈ g'.cantorSetSlice (seq k).word₂.last :=
      Classical.choose_spec
        (g'.nonempty_cantorSetSlice_of_everyLetterOccurs hB' (seq k).word₂.last)
    have hu_base : u_k ∈ g.baseInterval (seq k).word₁.last :=
      g.cantorSetSlice_subset_baseInterval _ hu_k
    have hv_base : v_k ∈ g'.baseInterval (seq k).word₂.last :=
      g'.cantorSetSlice_subset_baseInterval _ hv_k
    have hinv1 : g.wordInvBranch (seq k).word₁ u_k ∈ g.cantorSetSlice (thetaZero p₀.1.1) := by
      rw [← (seq k).hw₁, g.mem_cantorSetSlice_iff]
      exact wordInvBranch_cantorSet_mem' g (seq k).word₁ hu_k
    have hinv2 : g'.wordInvBranch (seq k).word₂ v_k ∈ g'.cantorSetSlice (thetaZero p₀.2.1) := by
      rw [← (seq k).hw₂, g'.mem_cantorSetSlice_iff]
      exact wordInvBranch_cantorSet_mem' g' (seq k).word₂ hv_k
    refine ⟨?_, ?_⟩
    · dsimp only [pts]
      rw [← g.renormWord_limitGeom_eq p₀.1 (seq k).word₁ (seq k).hw₁ hu_base]
      exact ⟨g.limitGeom p₀.1.1 _, ⟨_, hinv1, rfl⟩, rfl⟩
    · dsimp only [pts]
      rw [← g'.renormWord_limitGeom_eq p₀.2 (seq k).word₂ (seq k).hw₂ hv_base]
      exact ⟨g'.limitGeom p₀.2.1 _, ⟨_, hinv2, rfl⟩, rfl⟩
  let M₁ := maxBaseAbsEndpoint g
  let M₂ := maxBaseAbsEndpoint g'
  let C_diff := K₀ * (M₁ + sMax * M₂ + tMax)
  have hdiff_bd : ∀ k : ℕ, |(pts k).1 - (pts k).2| ≤ C_diff * ρ ^ (k / 2) := by
    intro k
    let p_k := (g.renormWord p₀.1 (seq k).word₁ (seq k).hw₁,
      g'.renormWord p₀.2 (seq k).word₂ (seq k).hw₂)
    let u_k :=
      Classical.choose (g.nonempty_cantorSetSlice_of_everyLetterOccurs hB (seq k).word₁.last)
    let v_k :=
      Classical.choose (g'.nonempty_cantorSetSlice_of_everyLetterOccurs hB' (seq k).word₂.last)
    have hu_k : u_k ∈ g.cantorSetSlice (seq k).word₁.last :=
      Classical.choose_spec (g.nonempty_cantorSetSlice_of_everyLetterOccurs hB (seq k).word₁.last)
    have hv_k : v_k ∈ g'.cantorSetSlice (seq k).word₂.last :=
      Classical.choose_spec
        (g'.nonempty_cantorSetSlice_of_everyLetterOccurs hB' (seq k).word₂.last)
    have hα : g.limitGeom p_k.1.1 u_k ∈ g.baseInterval (seq k).word₁.last := by
      have hth : thetaZero p_k.1.1 = (seq k).word₁.last := g.thetaZero_renormWord _ _ _
      rw [← hth]
      exact g.limitGeom_mem_baseInterval p_k.1.1 (hth ▸ g.cantorSetSlice_subset_baseInterval _ hu_k)
    have hβ : g'.limitGeom p_k.2.1 v_k ∈ g'.baseInterval (seq k).word₂.last := by
      have hth : thetaZero p_k.2.1 = (seq k).word₂.last := g'.thetaZero_renormWord _ _ _
      rw [← hth]
      exact g'.limitGeom_mem_baseInterval p_k.2.1
        (hth ▸ g'.cantorSetSlice_subset_baseInterval _ hv_k)
    have hM₁ : |g.limitGeom p_k.1.1 u_k| ≤ M₁ := abs_le_maxBaseAbsEndpoint g hα
    have hM₂ : |g'.limitGeom p_k.2.1 v_k| ≤ M₂ := abs_le_maxBaseAbsEndpoint g' hβ
    have ha1_pos : 0 < |affineSlope p_k.1.2| := abs_pos.mpr (affineSlope_ne_zero _)
    have hs_bd : |affineSlope p_k.2.2| ≤ sMax * |affineSlope p_k.1.2| := by
      have hm := hs_max (seq k).mem_L
      change |affineSlope p_k.2.2 / affineSlope p_k.1.2| ≤ sMax at hm
      rw [abs_div, div_le_iff₀ ha1_pos] at hm
      exact hm
    have ht_bd : |affineOffset p_k.2.2 - affineOffset p_k.1.2| ≤ tMax * |affineSlope p_k.1.2| := by
      have hm := ht_max (seq k).mem_L
      change |(affineOffset p_k.2.2 - affineOffset p_k.1.2) / affineSlope p_k.1.2| ≤ tMax at hm
      rw [abs_div, div_le_iff₀ ha1_pos] at hm
      exact hm
    have hsub : (pts k).1 - (pts k).2 =
        affineSlope p_k.1.2 * g.limitGeom p_k.1.1 u_k -
          affineSlope p_k.2.2 * g'.limitGeom p_k.2.1 v_k -
          (affineOffset p_k.2.2 - affineOffset p_k.1.2) := by
      dsimp only [pts, p_k]
      rw [affineEquiv_apply_eq, affineEquiv_apply_eq]; ring
    have hbd1 : |(pts k).1 - (pts k).2| ≤
        |affineSlope p_k.1.2| * (M₁ + sMax * M₂ + tMax) := by
      rw [hsub]
      calc
        |affineSlope p_k.1.2 * g.limitGeom p_k.1.1 u_k -
            affineSlope p_k.2.2 * g'.limitGeom p_k.2.1 v_k -
            (affineOffset p_k.2.2 - affineOffset p_k.1.2)|
          ≤ |affineSlope p_k.1.2 * g.limitGeom p_k.1.1 u_k -
              affineSlope p_k.2.2 * g'.limitGeom p_k.2.1 v_k| +
              |affineOffset p_k.2.2 - affineOffset p_k.1.2| := abs_sub _ _
        _ ≤ (|affineSlope p_k.1.2| * |g.limitGeom p_k.1.1 u_k| +
              |affineSlope p_k.2.2| * |g'.limitGeom p_k.2.1 v_k|) +
              |affineOffset p_k.2.2 - affineOffset p_k.1.2| := by
            gcongr; exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ |affineSlope p_k.1.2| * M₁ + (sMax * |affineSlope p_k.1.2|) * M₂ +
              tMax * |affineSlope p_k.1.2| := by
            refine add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hM₁ (abs_nonneg _))
              (mul_le_mul hs_bd hM₂ (abs_nonneg _) (mul_nonneg hsMax_nn (abs_nonneg _)))) ht_bd
        _ = |affineSlope p_k.1.2| * (M₁ + sMax * M₂ + tMax) := by ring
    have hMsum : 0 ≤ M₁ + sMax * M₂ + tMax :=
      add_nonneg (add_nonneg (maxBaseAbsEndpoint_nonneg g)
        (mul_nonneg hsMax_nn (maxBaseAbsEndpoint_nonneg g'))) htMax_nn
    exact hbd1.trans ((mul_le_mul_of_nonneg_right (hslope_bd k) hMsum).trans_eq
      (by dsimp [C_diff]; ring))
  have hcomp_prod : IsCompact (affineLimitCantor g p₀.1 ×ˢ affineLimitCantor g' p₀.2) :=
    (isCompact_affineLimitCantor g p₀.1).prod (isCompact_affineLimitCantor g' p₀.2)
  obtain ⟨z, hz_mem, φ, hφ_mono, hφ_lim⟩ := hcomp_prod.tendsto_subseq hpts_mem
  have hzero : Tendsto (fun k : ℕ ↦ (pts (φ k)).1 - (pts (φ k)).2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ C_diff * ρ ^ (φ k / 2)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun k : ℕ ↦ φ k / 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m, fun k hk ↦
          (Nat.le_div_iff_mul_le (by norm_num)).mpr (by
            have hkφ : k ≤ φ k := hφ_mono.id_le k
            omega)⟩
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).comp hdiv).const_mul C_diff
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa [Real.norm_eq_abs] using hdiff_bd (φ k)) hpow)
  have hz_diff : Tendsto (fun k : ℕ ↦ (pts (φ k)).1 - (pts (φ k)).2) atTop (𝓝 (z.1 - z.2)) :=
    (continuous_fst.tendsto z |>.comp hφ_lim).sub (continuous_snd.tendsto z |>.comp hφ_lim)
  have hz_eq : z.1 = z.2 := sub_eq_zero.mp (tendsto_nhds_unique hz_diff hzero)
  rw [← hu_eq, hasIntersectingLimitGeoms_mk]
  exact ⟨z.1, hz_mem.1, hz_eq ▸ hz_mem.2⟩

/-- Open-neighborhood persistence for Proposition 1 (`H.tex`, lines 262–265): every `u ∈ L` admits
an open neighborhood in `AffinePairQuotient B B'` all of whose configurations have intersecting
limit Cantor geometries. -/
theorem exists_isOpen_hasIntersectingLimitGeoms_of_isRecurrentCompact
    (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B')
    (hB : EveryLetterOccurs B) (hB' : EveryLetterOccurs B')
    {L : Set (AffinePairQuotient B B')} (hL : IsRecurrentCompact g g' L)
    {u : AffinePairQuotient B B'} (hu : u ∈ L) :
    ∃ U : Set (AffinePairQuotient B B'), IsOpen U ∧ u ∈ U ∧
      ∀ v ∈ U, hasIntersectingLimitGeoms g g' v := by
  obtain ⟨ℓ, ℓ', w, w', hw, hw', _, hint⟩ := hL.2.2 u hu
  let _ : TopologicalSpace A := ⊥; have _ : DiscreteTopology A := ⟨rfl⟩
  let _ : TopologicalSpace A' := ⊥; have _ : DiscreteTopology A' := ⟨rfl⟩
  let dom : Set (AffinePairQuotient B B') :=
    {v | thetaZero (leftShiftProj v) = w.head ∧ thetaZero (rightShiftProj v) = w'.head}
  have hcont_th1 : Continuous (fun θ : LeftShiftSpace B ↦ thetaZero θ) :=
    continuous_eval_leftShift ⟨0, le_rfl⟩
  have hcont_th2 : Continuous (fun θ' : LeftShiftSpace B' ↦ thetaZero θ') :=
    continuous_eval_leftShift ⟨0, le_rfl⟩
  have hdom_open : IsOpen dom :=
    ((isOpen_discrete ({w.head} : Set A)).preimage
        (hcont_th1.comp continuous_leftShiftProj)).inter
      ((isOpen_discrete ({w'.head} : Set A')).preimage
        (hcont_th2.comp continuous_rightShiftProj))
  have hu_dom : u ∈ dom := ⟨hw.symm, hw'.symm⟩
  let f : dom → AffinePairQuotient B B' := fun v ↦
    quotientRenormWord g g' v.1 w w' v.2.1.symm v.2.2.symm
  have hf_cont : Continuous f := continuous_quotientRenormWord g g' w w'
  have hf_pre : IsOpen (Subtype.val '' (f ⁻¹' interior L)) :=
    hdom_open.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp
      (isOpen_interior.preimage hf_cont)
  refine ⟨Subtype.val '' (f ⁻¹' interior L), hf_pre, ⟨⟨u, hu_dom⟩, hint, rfl⟩, ?_⟩
  rintro _ ⟨⟨v, hv_dom⟩, hv_int, rfl⟩
  exact hasIntersectingLimitGeoms_of_quotientRenormWord g g' v w w' hv_dom.1.symm hv_dom.2.symm
    (hasIntersectingLimitGeoms_of_isRecurrentCompact g g' hB hB' hL (interior_subset hv_int))

end PropositionOneUnperturbed

end Papers.arxiv_1306_5879
