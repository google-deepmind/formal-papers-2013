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

public import Papers.arxiv_1306_5879.TransitionMaps

import Mathlib.Tactic

/-!
# Real 1D Affine Automorphism Group and Word Renormalization Operators

Formalizes the real 1D affine automorphism group $\mathbb{R} \simeqᵃ[\mathbb{R}] \mathbb{R}$
with its `(slope, offset)` topology (`H.tex`, Section 2, lines 241–246, Section 3) together with
the single-step and multi-step renormalization operators $T_{\theta_1, \theta_0}$ and
$T_{\underline{a}}$ on $\mathcal{A} = \Sigma^- \times (\mathbb{R} \simeqᵃ[\mathbb{R}]
\mathbb{R})$ and the Moreira–Yoccoz word conjugation identity, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.affineSlope`, `Papers.arxiv_1306_5879.affineOffset`,
  `Papers.arxiv_1306_5879.mkAffineEquiv`,
  `Papers.arxiv_1306_5879.affineEquivRealHomeomorph`: slope/offset coordinates and homeomorphism
  $(\mathbb{R} \simeqᵃ[\mathbb{R}] \mathbb{R}) \simeqₜ \mathbb{R}^* \times \mathbb{R}$.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.transitionAffineEquiv`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.renormStep`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.renormWord`: affine transition
  automorphisms and single-step and multi-step renormalization operators $T_{\theta_1, \theta_0}$
  and $T_{\underline{a}}$.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.renormWord_limitGeom_eq`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.image_renormWord_baseInterval`: multi-step
  conjugation identity $A \circ k^{\underline{\theta}} \circ f_{\underline{a}} =
  A_{\underline{a}} \circ k^{\underline{\theta}\underline{a}}$ and cylinder image equality.

## Source correspondence

* Section 2, Part 2 (`H.tex`, lines 241–246): configuration space $\mathcal{A}$ and
  renormalization operators $T_{\theta_1, \theta_0}$ and $T_{\underline{a}}$.

## Formalization Notes

See `SourceErrata.lean` and `README.md` (`## Formalization Notes`) for the nonlinear transition
target (`H.tex`, lines 239–240).
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine

/-! ### 1. One-dimensional real affine automorphism group and its topology -/

section AffineGroup

/-- Slope `A 1 - A 0` of a real affine automorphism `A : ℝ ≃ᵃ[ℝ] ℝ`. -/
def affineSlope (A : ℝ ≃ᵃ[ℝ] ℝ) : ℝ := A 1 - A 0

lemma affineSlope_def (A : ℝ ≃ᵃ[ℝ] ℝ) : affineSlope A = A 1 - A 0 := rfl

/-- Constant offset `A 0` of a real affine automorphism `A : ℝ ≃ᵃ[ℝ] ℝ`. -/
def affineOffset (A : ℝ ≃ᵃ[ℝ] ℝ) : ℝ := A 0

lemma affineOffset_def (A : ℝ ≃ᵃ[ℝ] ℝ) : affineOffset A = A 0 := rfl

theorem affineEquiv_apply_eq (A : ℝ ≃ᵃ[ℝ] ℝ) (x : ℝ) :
    A x = affineSlope A * x + affineOffset A := by
  have h1 : A x = A.linear x + A 0 := by simpa [vadd_eq_add] using A.map_vadd 0 x
  have h2 : A.linear x = x * A.linear 1 := by
    have hsm : x • (1 : ℝ) = x := (smul_eq_mul x 1).trans (mul_one x)
    calc A.linear x = A.linear (x • (1 : ℝ)) := by rw [hsm]
      _ = x • A.linear 1 := A.linear.map_smul x 1
      _ = x * A.linear 1 := smul_eq_mul x _
  have h3 : A.linear 1 = A 1 - A 0 := by
    have h := A.map_vadd 0 1
    simp only [vadd_eq_add, add_zero] at h
    linarith
  rw [h1, h2, h3, affineSlope_def, affineOffset_def]; ring

theorem affineSlope_ne_zero (A : ℝ ≃ᵃ[ℝ] ℝ) : affineSlope A ≠ 0 := by
  rw [affineSlope_def, sub_ne_zero]
  exact A.injective.ne one_ne_zero

theorem affineEquiv_ext_slope_offset {A B : ℝ ≃ᵃ[ℝ] ℝ} (hs : affineSlope A = affineSlope B)
    (ho : affineOffset A = affineOffset B) : A = B := by
  ext x; rw [affineEquiv_apply_eq A x, affineEquiv_apply_eq B x, hs, ho]

@[simp, grind =] lemma affineSlope_one : affineSlope (1 : ℝ ≃ᵃ[ℝ] ℝ) = 1 := by
  simp [affineSlope_def]

@[simp, grind =] lemma affineOffset_one : affineOffset (1 : ℝ ≃ᵃ[ℝ] ℝ) = 0 := by
  simp [affineOffset_def]

@[simp, grind =] lemma affineSlope_mul (M A : ℝ ≃ᵃ[ℝ] ℝ) :
    affineSlope (M * A) = affineSlope M * affineSlope A := by
  rw [affineSlope_def, AffineEquiv.coe_mul, Function.comp_apply, Function.comp_apply,
    affineEquiv_apply_eq M (A 1), affineEquiv_apply_eq M (A 0), affineSlope_def A]; ring

@[simp, grind =] lemma affineOffset_mul (M A : ℝ ≃ᵃ[ℝ] ℝ) :
    affineOffset (M * A) = affineSlope M * affineOffset A + affineOffset M := by
  rw [affineOffset_def, AffineEquiv.coe_mul, Function.comp_apply, affineEquiv_apply_eq M (A 0),
    affineOffset_def A, affineOffset_def M]

@[simp, grind =] lemma affineSlope_inv (A : ℝ ≃ᵃ[ℝ] ℝ) :
    affineSlope A⁻¹ = (affineSlope A)⁻¹ := by
  have h : affineSlope A * affineSlope A⁻¹ = 1 := by
    rw [← affineSlope_mul, mul_inv_cancel, affineSlope_one]
  exact eq_inv_of_mul_eq_one_right h

@[simp, grind =] lemma affineOffset_inv (A : ℝ ≃ᵃ[ℝ] ℝ) :
    affineOffset A⁻¹ = -affineOffset A / affineSlope A := by
  have h : affineSlope A * affineOffset A⁻¹ + affineOffset A = 0 := by
    rw [← affineOffset_mul, mul_inv_cancel, affineOffset_one]
  exact eq_div_of_mul_eq (affineSlope_ne_zero A) (by linarith)

/-- Construct the real affine automorphism `x ↦ a * x + b` from `a ≠ 0` and `b : ℝ`. -/
noncomputable def mkAffineEquiv (a : ℝ) (ha : a ≠ 0) (b : ℝ) : ℝ ≃ᵃ[ℝ] ℝ where
  toFun x := a * x + b
  invFun y := a⁻¹ * (y - b)
  left_inv x := by simp [ha]
  right_inv y := by simp [ha]
  linear := LinearEquiv.smulOfNeZero ℝ ℝ a ha
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearEquiv.smulOfNeZero_apply, smul_eq_mul]
    change a * (v + p) + b = a * v + (a * p + b)
    ring

@[simp, grind =] lemma mkAffineEquiv_apply (a : ℝ) (ha : a ≠ 0) (b x : ℝ) :
    mkAffineEquiv a ha b x = a * x + b := rfl

@[simp, grind =] lemma mkAffineEquiv_symm_apply (a : ℝ) (ha : a ≠ 0) (b y : ℝ) :
    (mkAffineEquiv a ha b).symm y = a⁻¹ * (y - b) := rfl

@[simp, grind =] lemma affineSlope_mkAffineEquiv (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    affineSlope (mkAffineEquiv a ha b) = a := by
  simp [affineSlope_def]

@[simp, grind =] lemma affineOffset_mkAffineEquiv (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    affineOffset (mkAffineEquiv a ha b) = b := by
  simp [affineOffset_def]

lemma mkAffineEquiv_affineSlope_affineOffset (A : ℝ ≃ᵃ[ℝ] ℝ) :
    mkAffineEquiv (affineSlope A) (affineSlope_ne_zero A) (affineOffset A) = A := by
  apply affineEquiv_ext_slope_offset <;> simp

/-- Explicit bijection `(ℝ ≃ᵃ[ℝ] ℝ) ≃ {s : ℝ // s ≠ 0} × ℝ` via `(slope, offset)`. -/
noncomputable def affineEquivRealEquiv : (ℝ ≃ᵃ[ℝ] ℝ) ≃ {s : ℝ // s ≠ 0} × ℝ where
  toFun A := (⟨affineSlope A, affineSlope_ne_zero A⟩, affineOffset A)
  invFun p := mkAffineEquiv p.1.1 p.1.2 p.2
  left_inv := mkAffineEquiv_affineSlope_affineOffset
  right_inv p := by ext <;> simp

@[simp, grind =] lemma affineEquivRealEquiv_apply (A : ℝ ≃ᵃ[ℝ] ℝ) :
    affineEquivRealEquiv A = (⟨affineSlope A, affineSlope_ne_zero A⟩, affineOffset A) := rfl

@[simp, grind =] lemma affineEquivRealEquiv_symm_apply (p : {s : ℝ // s ≠ 0} × ℝ) :
    affineEquivRealEquiv.symm p = mkAffineEquiv p.1.1 p.1.2 p.2 := rfl

/-- Standard induced Euclidean topology on the 1D affine automorphism group `ℝ ≃ᵃ[ℝ] ℝ`. -/
@[instance_reducible]
noncomputable scoped instance instTopologicalSpaceAffineEquivReal :
    TopologicalSpace (ℝ ≃ᵃ[ℝ] ℝ) :=
  TopologicalSpace.induced affineEquivRealEquiv inferInstance

/-- Homeomorphism `(ℝ ≃ᵃ[ℝ] ℝ) ≃ₜ {s : ℝ // s ≠ 0} × ℝ` identifying 1D affine maps with their
`(slope, offset)` coordinates. -/
noncomputable def affineEquivRealHomeomorph : (ℝ ≃ᵃ[ℝ] ℝ) ≃ₜ {s : ℝ // s ≠ 0} × ℝ where
  toEquiv := affineEquivRealEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    have heq : (affineEquivRealEquiv ∘ affineEquivRealEquiv.invFun) = id :=
      funext affineEquivRealEquiv.right_inv
    rw [heq]; exact continuous_id)

lemma continuous_affineSlope : Continuous affineSlope :=
  (continuous_subtype_val.comp (continuous_fst.comp affineEquivRealHomeomorph.continuous)).congr
    fun _ ↦ rfl

lemma continuous_affineOffset : Continuous affineOffset :=
  (continuous_snd.comp affineEquivRealHomeomorph.continuous).congr fun _ ↦ rfl

lemma continuous_affineEquiv_mul :
    Continuous (fun p : (ℝ ≃ᵃ[ℝ] ℝ) × (ℝ ≃ᵃ[ℝ] ℝ) ↦ p.1 * p.2) := by
  refine continuous_induced_rng.mpr ?_
  have h1 : Continuous (fun p : (ℝ ≃ᵃ[ℝ] ℝ) × (ℝ ≃ᵃ[ℝ] ℝ) ↦
      (⟨affineSlope (p.1 * p.2), affineSlope_ne_zero (p.1 * p.2)⟩ : {s : ℝ // s ≠ 0})) := by
    refine Continuous.subtype_mk ?_ _
    simp_rw [affineSlope_mul]
    exact (continuous_affineSlope.comp continuous_fst).mul
      (continuous_affineSlope.comp continuous_snd)
  have h2 : Continuous (fun p : (ℝ ≃ᵃ[ℝ] ℝ) × (ℝ ≃ᵃ[ℝ] ℝ) ↦ affineOffset (p.1 * p.2)) := by
    simp_rw [affineOffset_mul]
    exact ((continuous_affineSlope.comp continuous_fst).mul
      (continuous_affineOffset.comp continuous_snd)).add
      (continuous_affineOffset.comp continuous_fst)
  exact h1.prodMk h2

lemma continuous_affineEquiv_inv : Continuous (fun A : ℝ ≃ᵃ[ℝ] ℝ ↦ A⁻¹) := by
  refine continuous_induced_rng.mpr ?_
  have h1 : Continuous (fun A : ℝ ≃ᵃ[ℝ] ℝ ↦
      (⟨affineSlope A⁻¹, affineSlope_ne_zero A⁻¹⟩ : {s : ℝ // s ≠ 0})) := by
    refine Continuous.subtype_mk ?_ _
    simp_rw [affineSlope_inv]
    exact continuous_affineSlope.inv₀ affineSlope_ne_zero
  have h2 : Continuous (fun A : ℝ ≃ᵃ[ℝ] ℝ ↦ affineOffset A⁻¹) := by
    simp_rw [affineOffset_inv]
    exact continuous_affineOffset.neg.div continuous_affineSlope affineSlope_ne_zero
  exact h1.prodMk h2

lemma continuous_affineEquiv_eval :
    Continuous (fun p : (ℝ ≃ᵃ[ℝ] ℝ) × ℝ ↦ p.1 p.2) := by
  have heq : (fun p : (ℝ ≃ᵃ[ℝ] ℝ) × ℝ ↦ p.1 p.2) =
      fun p ↦ affineSlope p.1 * p.2 + affineOffset p.1 :=
    funext fun p ↦ affineEquiv_apply_eq p.1 p.2
  rw [heq]
  exact ((continuous_affineSlope.comp continuous_fst).mul continuous_snd).add
    (continuous_affineOffset.comp continuous_fst)

end AffineGroup

/-! ### 2. Renormalization operators $T_{\theta_1, \theta_0}$ and $T_{\underline{a}}$ -/

namespace TypeSigmaExpandingMap

section RenormOperators

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

/-- Invertible affine transition map $F^{\underline{\theta} a_1} \in (\mathbb{R} \simeqᵃ[\mathbb{R}]
\mathbb{R})$ associated with `g.transitionAffine θ a₁ h`. -/
noncomputable def transitionAffineEquiv (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) : ℝ ≃ᵃ[ℝ] ℝ :=
  mkAffineEquiv (g.transitionAffineSlope θ a₁ h) (g.transitionAffineSlope_ne_zero θ a₁ h)
    (g.limitGeom θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ (g.baseLeft a₁)) -
      g.transitionAffineSlope θ a₁ h * g.baseLeft a₁)

@[simp, grind =] lemma transitionAffineEquiv_apply (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) (x : ℝ) :
    g.transitionAffineEquiv θ a₁ h x = g.transitionAffine θ a₁ h x := by
  rw [transitionAffineEquiv, mkAffineEquiv_apply, transitionAffine_apply]; ring

@[simp, grind =] lemma affineSlope_transitionAffineEquiv (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) :
    affineSlope (g.transitionAffineEquiv θ a₁ h) = g.transitionAffineSlope θ a₁ h := by
  simp [transitionAffineEquiv]

lemma transitionAffineEquiv_congr_theta (g : TypeSigmaExpandingMap B)
    {θ₁ θ₂ : LeftShiftSpace B} (hθ : θ₁ = θ₂) (a₁ : A)
    (h₁ : (thetaZero θ₁, a₁) ∈ B) (h₂ : (thetaZero θ₂, a₁) ∈ B) :
    g.transitionAffineEquiv θ₁ a₁ h₁ = g.transitionAffineEquiv θ₂ a₁ h₂ := by
  subst hθ; rfl

theorem continuous_transitionAffineEquiv (g : TypeSigmaExpandingMap B) (a₀ a₁ : A)
    (h : (a₀, a₁) ∈ B) :
    Continuous (fun θ : {θ : LeftShiftSpace B // thetaZero θ = a₀} ↦
      g.transitionAffineEquiv θ.1 a₁ (θ.2.symm ▸ h)) := by
  refine continuous_induced_rng.mpr ?_
  have hs : Continuous (fun θ : {θ : LeftShiftSpace B // thetaZero θ = a₀} ↦
      (⟨affineSlope (g.transitionAffineEquiv θ.1 a₁ (θ.2.symm ▸ h)),
        affineSlope_ne_zero _⟩ : {s : ℝ // s ≠ 0})) := by
    refine Continuous.subtype_mk ?_ _
    simpa [affineSlope_transitionAffineEquiv] using g.continuous_transitionAffineSlope a₀ a₁ h
  have ho : Continuous (fun θ : {θ : LeftShiftSpace B // thetaZero θ = a₀} ↦
      affineOffset (g.transitionAffineEquiv θ.1 a₁ (θ.2.symm ▸ h))) := by
    have heq : (fun θ : {θ : LeftShiftSpace B // thetaZero θ = a₀} ↦
        affineOffset (g.transitionAffineEquiv θ.1 a₁ (θ.2.symm ▸ h))) =
        fun θ ↦ g.transitionAffine θ.1 a₁ (θ.2.symm ▸ h) (g.baseLeft a₁) -
          g.transitionAffineSlope θ.1 a₁ (θ.2.symm ▸ h) * g.baseLeft a₁ := by
      ext θ
      simp only [transitionAffineEquiv, affineOffset_mkAffineEquiv, transitionAffine_baseLeft]
    rw [heq]
    exact (g.continuous_transitionAffine_baseLeft a₀ a₁ h).sub
      ((g.continuous_transitionAffineSlope a₀ a₁ h).mul continuous_const)
  exact hs.prodMk ho

/-- Single-step renormalization operator $T_{a_1, \theta_0}(\underline{\theta}, A) =
(\underline{\theta} a_1, A \circ F^{\underline{\theta} a_1})$ on $\mathcal{A}$. -/
noncomputable def renormStep (g : TypeSigmaExpandingMap B) (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ))
    (a₁ : A) (h : (thetaZero u.1, a₁) ∈ B) : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ) :=
  (appendRight u.1 a₁ h, u.2 * g.transitionAffineEquiv u.1 a₁ h)

lemma renormStep_def (g : TypeSigmaExpandingMap B) (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ))
    (a₁ : A) (h : (thetaZero u.1, a₁) ∈ B) :
    g.renormStep u a₁ h = (appendRight u.1 a₁ h, u.2 * g.transitionAffineEquiv u.1 a₁ h) := rfl

@[simp, grind =] lemma renormStep_fst (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) (a₁ : A) (h : (thetaZero u.1, a₁) ∈ B) :
    (g.renormStep u a₁ h).1 = appendRight u.1 a₁ h := rfl

@[simp, grind =] lemma renormStep_snd (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) (a₁ : A) (h : (thetaZero u.1, a₁) ∈ B) :
    (g.renormStep u a₁ h).2 = u.2 * g.transitionAffineEquiv u.1 a₁ h := rfl

lemma renormStep_smul (g : TypeSigmaExpandingMap B) (M : ℝ ≃ᵃ[ℝ] ℝ)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) (a₁ : A) (h : (thetaZero u.1, a₁) ∈ B) :
    g.renormStep (u.1, M * u.2) a₁ h = ((g.renormStep u a₁ h).1, M * (g.renormStep u a₁ h).2) := by
  simp [renormStep_def, mul_assoc]

theorem continuous_renormStep (g : TypeSigmaExpandingMap B) (a₀ a₁ : A) (h : (a₀, a₁) ∈ B) :
    Continuous (fun p : {θ : LeftShiftSpace B // thetaZero θ = a₀} × (ℝ ≃ᵃ[ℝ] ℝ) ↦
      g.renormStep (p.1.1, p.2) a₁ (p.1.2.symm ▸ h)) := by
  have hfst : Continuous (fun p : {θ : LeftShiftSpace B // thetaZero θ = a₀} × (ℝ ≃ᵃ[ℝ] ℝ) ↦
      appendRight p.1.1 a₁ (p.1.2.symm ▸ h)) := by
    let _ : TopologicalSpace A := ⊥
    refine continuous_induced_rng.mpr (continuous_pi fun z ↦ ?_)
    change Continuous (fun p : {θ : LeftShiftSpace B // thetaZero θ = a₀} × (ℝ ≃ᵃ[ℝ] ℝ) ↦
      appendRight p.1.1 a₁ (p.1.2.symm ▸ h) z)
    by_cases hz : z.1 = 0
    · have heq : (fun p : {θ : LeftShiftSpace B // thetaZero θ = a₀} × (ℝ ≃ᵃ[ℝ] ℝ) ↦
          appendRight p.1.1 a₁ (p.1.2.symm ▸ h) z) = fun _ ↦ a₁ := funext fun _ ↦ dite_eq_left hz
      rw [heq]; exact continuous_const
    · have heq : (fun p : {θ : LeftShiftSpace B // thetaZero θ = a₀} × (ℝ ≃ᵃ[ℝ] ℝ) ↦
          appendRight p.1.1 a₁ (p.1.2.symm ▸ h) z) =
          fun p ↦ p.1.1 ⟨z.1 + 1, by have := z.2; omega⟩ := funext fun _ ↦ dite_eq_right hz
      rw [heq]
      exact (continuous_eval_leftShift ⟨z.1 + 1, by have := z.2; omega⟩).comp
        (continuous_subtype_val.comp continuous_fst)
  have hsnd : Continuous (fun p : {θ : LeftShiftSpace B // thetaZero θ = a₀} × (ℝ ≃ᵃ[ℝ] ℝ) ↦
      p.2 * g.transitionAffineEquiv p.1.1 a₁ (p.1.2.symm ▸ h)) :=
    continuous_affineEquiv_mul.comp
      (continuous_snd.prodMk ((g.continuous_transitionAffineEquiv a₀ a₁ h).comp continuous_fst))
  exact hfst.prodMk hsnd

end RenormOperators

section RenormWords

variable {A : Type*} {B : Finset (A × A)}

lemma appendRight_appendWord_init {θ : LeftShiftSpace B} {k : ℕ}
    (w : AdmissibleWord B (k + 1)) (hw : w.head = thetaZero θ)
    (h_last : (thetaZero (appendWord θ w.init (by simpa using hw)), w.last) ∈ B) :
    appendRight (appendWord θ w.init (by simpa using hw)) w.last h_last = appendWord θ w hw := by
  ext z; rw [appendRight_def, appendWord_def]
  by_cases hz : z.1 = 0
  · have hlt : -((k + 1 : ℕ) : ℤ) < z.1 := by omega
    rw [dite_eq_left hz, dite_eq_left hlt, AdmissibleWord.last_def]
    congr 1; ext; simp [hz]
  · rw [dite_eq_right hz, appendWord_def]
    by_cases hk : -(k : ℤ) < z.1 + 1
    · have hk1 : -((k + 1 : ℕ) : ℤ) < z.1 := by omega
      rw [dite_eq_left hk, dite_eq_left hk1, AdmissibleWord.init_apply]
      congr 1; ext; simp only [Fin.val_castSucc]; omega
    · have hk1 : ¬ -((k + 1 : ℕ) : ℤ) < z.1 := by omega
      rw [dite_eq_right hk, dite_eq_right hk1]
      exact congrArg _ (Subtype.ext (by dsimp; omega))

private lemma concat_init_eq {m k : ℕ} (w₁ : AdmissibleWord B m)
    (w₂ : AdmissibleWord B (k + 1)) (h : w₁.last = w₂.head) :
    (w₁.concat w₂ h).init = w₁.concat w₂.init (by simpa using h) := by
  ext i
  change (if hi : i.castSucc.val ≤ m then _ else _) = if hi : i.val ≤ m then _ else _
  simp only [Fin.val_castSucc]; split_ifs <;> rfl

end RenormWords

section RenormWordDefs

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

/-- Recursive helper computing `(g.renormWord u w hw, ...)` together with the invariant that its
first coordinate equals `appendWord u.1 w hw`. -/
noncomputable def renormWordCore (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) :
    ∀ {ℓ : ℕ} (w : AdmissibleWord B ℓ) (_ : w.head = thetaZero u.1),
      {v : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ) // v.1 = appendWord u.1 w ‹_›}
  | 0, w, hw => ⟨u, by
      have hw0 : w = AdmissibleWord.nil B (thetaZero u.1) := by
        ext i; rw [Fin.eq_zero i]; simpa [AdmissibleWord.head_def] using hw
      subst hw0; exact (appendWord_nil u.1 hw).symm⟩
  | k + 1, w, hw => by
      let prev := renormWordCore g u w.init (by simpa using hw)
      have h0 : thetaZero prev.1.1 = w (Fin.last k).castSucc := by
        rw [prev.2, thetaZero_appendWord]; rfl
      have h_last : (thetaZero prev.1.1, w.last) ∈ B := by
        rw [h0, AdmissibleWord.last_def]; exact w.step_mem (Fin.last k)
      refine ⟨g.renormStep prev.1 w.last h_last, ?_⟩
      rw [TypeSigmaExpandingMap.renormStep_fst]
      have hp1 : prev.1.1 = appendWord u.1 w.init (by simpa using hw) := prev.2
      have h_last' :
          (thetaZero (appendWord u.1 w.init (by simpa using hw)), w.last) ∈ B := by
        rw [← hp1]; exact h_last
      have h' := appendRight_appendWord_init w hw h_last'
      refine Eq.trans ?_ h'
      ext z
      change (appendRight prev.1.1 w.last h_last) z =
        (appendRight (appendWord u.1 w.init (by simpa using hw)) w.last h_last') z
      simp only [appendRight_def]
      split_ifs with hz
      · rfl
      · exact congrArg (fun τ ↦ τ ⟨z.1 + 1, by have := z.2; omega⟩) hp1

/-- Multi-step renormalization operator $T_{\underline{a}}(\underline{\theta}, A)$ on $\mathcal{A}$
for an admissible word $\underline{a}$ of length $\ell$ with `w.head = thetaZero u.1`. -/
noncomputable def renormWord (g : TypeSigmaExpandingMap B) (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ))
    {ℓ : ℕ} (w : AdmissibleWord B ℓ) (hw : w.head = thetaZero u.1) :
    LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ) :=
  (renormWordCore g u w hw).1

lemma renormWord_congr (g : TypeSigmaExpandingMap B) (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ))
    {ℓ : ℕ} {w₁ w₂ : AdmissibleWord B ℓ} (h : w₁ = w₂)
    (hw₁ : w₁.head = thetaZero u.1) (hw₂ : w₂.head = thetaZero u.1) :
    g.renormWord u w₁ hw₁ = g.renormWord u w₂ hw₂ := by
  subst h; rfl

@[simp, grind =] lemma renormWord_fst (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) {ℓ : ℕ} (w : AdmissibleWord B ℓ)
    (hw : w.head = thetaZero u.1) :
    (g.renormWord u w hw).1 = appendWord u.1 w hw :=
  (renormWordCore g u w hw).2

@[grind =] lemma thetaZero_renormWord (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) {ℓ : ℕ} (w : AdmissibleWord B ℓ)
    (hw : w.head = thetaZero u.1) :
    thetaZero (g.renormWord u w hw).1 = w.last := by
  rw [renormWord_fst, thetaZero_appendWord]

@[simp, grind =] lemma renormWord_zero (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) (w : AdmissibleWord B 0)
    (hw : w.head = thetaZero u.1) :
    g.renormWord u w hw = u := rfl

lemma renormWord_succ (g : TypeSigmaExpandingMap B) (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ))
    {k : ℕ} (w : AdmissibleWord B (k + 1)) (hw : w.head = thetaZero u.1) :
    g.renormWord u w hw =
      g.renormStep (g.renormWord u w.init (by simpa using hw)) w.last
        (by rw [thetaZero_renormWord]; exact w.step_mem (Fin.last k)) := rfl

private lemma renormStep_congr (g : TypeSigmaExpandingMap B)
    {u₁ u₂ : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)} (hu : u₁ = u₂)
    {a₁ a₂ : A} (ha : a₁ = a₂)
    (h₁ : (thetaZero u₁.1, a₁) ∈ B) (h₂ : (thetaZero u₂.1, a₂) ∈ B) :
    g.renormStep u₁ a₁ h₁ = g.renormStep u₂ a₂ h₂ := by
  subst hu; subst ha; rfl

@[simp, grind =] lemma renormWord_single (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) (a₁ : A) (h : (thetaZero u.1, a₁) ∈ B)
    (hw : (AdmissibleWord.single (thetaZero u.1) a₁ h).head = thetaZero u.1) :
    g.renormWord u (AdmissibleWord.single (thetaZero u.1) a₁ h) hw = g.renormStep u a₁ h := by
  rw [renormWord_succ]
  exact g.renormStep_congr (g.renormWord_zero u _ _) (AdmissibleWord.single_last _ _ h) _ h

lemma renormWord_smul (g : TypeSigmaExpandingMap B) (M : ℝ ≃ᵃ[ℝ] ℝ)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) {ℓ : ℕ} (w : AdmissibleWord B ℓ)
    (hw : w.head = thetaZero u.1) :
    g.renormWord (u.1, M * u.2) w hw =
      ((g.renormWord u w hw).1, M * (g.renormWord u w hw).2) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    have hw_i : w.init.head = thetaZero u.1 := by simpa using hw
    have h1 : (g.renormWord (u.1, M * u.2) w.init hw_i).1 =
        (g.renormWord u w.init hw_i).1 := by simp
    have h2 : (g.renormWord (u.1, M * u.2) w.init hw_i).2 =
        M * (g.renormWord u w.init hw_i).2 := by rw [ih w.init hw_i]
    refine Prod.ext (by simp) ?_
    rw [renormWord_succ, renormWord_succ]
    simp only [renormStep_snd, h2, mul_assoc]
    congr 2
    exact g.transitionAffineEquiv_congr_theta h1 w.last _ _

lemma renormWord_concat (g : TypeSigmaExpandingMap B) (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ))
    {m n : ℕ} (w₁ : AdmissibleWord B m) (w₂ : AdmissibleWord B n) (h : w₁.last = w₂.head)
    (hw₁ : w₁.head = thetaZero u.1)
    (hwc : (w₁.concat w₂ h).head = thetaZero u.1)
    (hw₂ : w₂.head = thetaZero (g.renormWord u w₁ hw₁).1) :
    g.renormWord u (w₁.concat w₂ h) hwc =
      g.renormWord (g.renormWord u w₁ hw₁) w₂ hw₂ := by
  induction n with
  | zero =>
    have hw2_nil : w₂ = AdmissibleWord.nil B w₁.last := by
      ext i; rw [Fin.eq_zero i]; simpa [AdmissibleWord.head_def] using h.symm
    subst hw2_nil
    rw [renormWord_zero]
    have hc : w₁.concat (AdmissibleWord.nil B w₁.last) h = w₁ := by
      ext i
      change (if hi : i.val ≤ m then w₁ ⟨i.val, _⟩ else _) = w₁ i
      rw [dite_eq_left (Nat.le_of_lt_succ i.isLt)]
    exact g.renormWord_congr u hc hwc hw₁
  | succ k ih =>
    have hwc_i : (w₁.concat w₂.init (by simpa using h)).head = thetaZero u.1 := by
      rw [AdmissibleWord.concat_head]; exact hw₁
    have hw2_i : w₂.init.head = thetaZero (g.renormWord u w₁ hw₁).1 := by simpa using hw₂
    have h_ih := ih w₂.init (by simpa using h) hwc_i hw2_i
    have h_init_eq : g.renormWord u (w₁.concat w₂ h).init (by simpa using hwc) =
        g.renormWord (g.renormWord u w₁ hw₁) w₂.init hw2_i :=
      (g.renormWord_congr u (concat_init_eq w₁ w₂ h) (by simpa using hwc) hwc_i).trans h_ih
    have h_last_eq : (w₁.concat w₂ h).last = w₂.last := AdmissibleWord.concat_last w₁ w₂ h
    rw [renormWord_succ, renormWord_succ]
    exact g.renormStep_congr h_init_eq h_last_eq _ _

/-- Multi-step Moreira–Yoccoz conjugation identity: for all `x ∈ I(w.last)`,
$A(k^{\underline{\theta}}(f_{\underline{a}}(x))) = A_{\underline{a}}(k^{\underline{\theta}
\underline{a}}(x))$. -/
theorem renormWord_limitGeom_eq (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) {ℓ : ℕ} (w : AdmissibleWord B ℓ)
    (hw : w.head = thetaZero u.1) {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    u.2 (g.limitGeom u.1 (g.wordInvBranch w x)) =
      (g.renormWord u w hw).2 (g.limitGeom (g.renormWord u w hw).1 x) := by
  induction ℓ generalizing x with
  | zero => simp
  | succ k ih =>
    let u₀ := g.renormWord u w.init (by simpa using hw)
    let e : B := ⟨(w (Fin.last k).castSucc, w (Fin.last k).succ), w.step_mem (Fin.last k)⟩
    have he1 : e.1.1 = thetaZero u₀.1 := by
      rw [thetaZero_renormWord]; rfl
    have h_last : (thetaZero u₀.1, w.last) ∈ B := he1 ▸ e.2
    have hx_e : x ∈ g.baseInterval e.1.2 := by simpa [e] using hx
    have hinv_mem : g.invBranch e x ∈ g.baseInterval w.init.last := by
      have hsub := g.sub_subset_base e (g.mapsTo_invBranch e hx_e)
      simpa [e] using hsub
    have ih_eval := ih w.init (by simpa using hw) hinv_mem
    have hconj := g.limitGeom_comp_invBranch_eq_transitionAffine u₀.1 w.last h_last hx
    have he_eq : (⟨(thetaZero u₀.1, w.last), h_last⟩ : B) = e :=
      Subtype.ext (Prod.ext he1.symm rfl)
    rw [he_eq] at hconj
    rw [g.wordInvBranch_init_comp w, Function.comp_apply]
    change u.2 (g.limitGeom u.1 (g.wordInvBranch w.init (g.invBranch e x))) = _
    rw [ih_eval, hconj, renormWord_succ]
    simp only [renormStep_fst, renormStep_snd, AffineEquiv.coe_mul, Function.comp_apply,
      transitionAffineEquiv_apply]
    rfl

/-- Multi-step image compatibility: the renormalized affine image of the terminal base interval
equals `(u.2 ∘ g.limitGeom u.1) '' I(w)`. -/
theorem image_renormWord_baseInterval (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) {ℓ : ℕ} (w : AdmissibleWord B ℓ)
    (hw : w.head = thetaZero u.1) :
    (g.renormWord u w hw).2 '' g.baseInterval w.last =
      (fun x ↦ u.2 (g.limitGeom u.1 x)) '' g.wordInterval w := by
  have hbij := g.bijOn_limitGeom (g.renormWord u w hw).1
  rw [thetaZero_renormWord] at hbij
  rw [← hbij.image_eq, ← Set.image_comp, wordInterval_def, ← Set.image_comp]
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, g.renormWord_limitGeom_eq u w hw hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (g.renormWord_limitGeom_eq u w hw hx).symm⟩

theorem continuous_renormWord (g : TypeSigmaExpandingMap B) {ℓ : ℕ} (w : AdmissibleWord B ℓ) :
    Continuous (fun p : {θ : LeftShiftSpace B // thetaZero θ = w.head} × (ℝ ≃ᵃ[ℝ] ℝ) ↦
      g.renormWord (p.1.1, p.2) w p.1.2.symm) := by
  induction ℓ with
  | zero =>
    have heq : (fun p : {θ : LeftShiftSpace B // thetaZero θ = w.head} × (ℝ ≃ᵃ[ℝ] ℝ) ↦
        g.renormWord (p.1.1, p.2) w p.1.2.symm) = fun p ↦ (p.1.1, p.2) := by
      ext1 p; simp [renormWord_zero]
    rw [heq]; exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  | succ k ih =>
    let f_prev : {θ : LeftShiftSpace B // thetaZero θ = w.head} × (ℝ ≃ᵃ[ℝ] ℝ) →
        {θ : LeftShiftSpace B // thetaZero θ = w.init.last} × (ℝ ≃ᵃ[ℝ] ℝ) := fun p ↦
      let v := g.renormWord (p.1.1, p.2) w.init (by simpa using p.1.2.symm)
      (⟨v.1, g.thetaZero_renormWord (p.1.1, p.2) w.init (by simpa using p.1.2.symm)⟩, v.2)
    have hf_prev : Continuous f_prev := by
      have h_init : Continuous (fun p : {θ : LeftShiftSpace B // thetaZero θ = w.head} ×
          (ℝ ≃ᵃ[ℝ] ℝ) ↦ g.renormWord (p.1.1, p.2) w.init (by simpa using p.1.2.symm)) :=
        ih w.init
      exact ((continuous_fst.comp h_init).subtype_mk _).prodMk (continuous_snd.comp h_init)
    have hstep := g.continuous_renormStep w.init.last w.last (w.step_mem (Fin.last k))
    refine (hstep.comp hf_prev).congr fun p ↦ ?_
    rw [renormWord_succ]; rfl

end RenormWordDefs

end TypeSigmaExpandingMap

end Papers.arxiv_1306_5879
