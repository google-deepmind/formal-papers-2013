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

public import Papers.arxiv_1306_5879.AffineRenormalization

import Mathlib.Tactic

/-!
# Relative Configuration Quotient, Theorem 1, and Affine Transfer

Formalizes Section 2, Part 2 (`H.tex`, lines 248–272) and Section 3 (`H.tex`, lines 273–395) of
M. Pourbarat, *Stable intersection of middle-$\alpha$ Cantor sets* (`arXiv:1306.5879v2`), in Lean
with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.AffinePairQuotient`, `Papers.arxiv_1306_5879.affinePairMk`,
  `Papers.arxiv_1306_5879.relativeHomeomorph`: relative configuration space
  $\mathcal{C} = (\mathcal{A} \times \mathcal{A}') / \mathrm{Aff}$ and Theorem 1 homeomorphism
  onto $\Sigma^- \times \Sigma'^- \times \mathbb{R}^* \times \mathbb{R}$.
* `Papers.arxiv_1306_5879.quotientRenormWord`,
  `Papers.arxiv_1306_5879.hasIntersectingLimitGeoms`,
  `Papers.arxiv_1306_5879.IsRecurrentCompact`: induced quotient renormalization, limit-geometry
  intersection, and the recurrent compact set condition.
* `Papers.arxiv_1306_5879.relativeHomeomorph_renormStep_of_isAffine`: Section 3 explicit
  transferred renormalization formula on $\mathcal{S} \times \mathbb{R}$.

## Source correspondence

* Section 2, Part 2 (`H.tex`, lines 248–272): configuration quotient $\mathcal{C}$, recurrent
  compact sets, and trivialization $\mathcal{C} \cong \mathcal{S} \times \mathbb{R}$.
* Section 3 (`H.tex`, lines 309–395): Theorem 1 homeomorphism and transferred affine formulas.

## Formalization Notes

See `SourceErrata.lean` and `README.md` (`## Formalization Notes`) for the existential quantifier
$(\exists \ell, \ell', \ell + \ell' > 0)$ in `IsRecurrentCompact` (`H.tex`, lines 252–259).
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine
open scoped Papers.arxiv_1306_5879

/-! ### 1. Relative configuration quotient $\mathcal{C}$ and Theorem 1 trivialization -/

section RelativeQuotientBase

variable {A A' : Type*} {B : Finset (A × A)} {B' : Finset (A' × A')}

/-- Diagonal left affine equivalence relation on $\mathcal{A} \times \mathcal{A}'$. -/
def affinePairRel (B : Finset (A × A)) (B' : Finset (A' × A'))
    (p q : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ))) : Prop :=
  p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 ∧ ∃ M : ℝ ≃ᵃ[ℝ] ℝ, q.1.2 = M * p.1.2 ∧ q.2.2 = M * p.2.2

/-- Setoid for the relative configuration quotient $\mathcal{C} = (\mathcal{A} \times
\mathcal{A}') / \mathrm{Aff}$. -/
def affinePairSetoid (B : Finset (A × A)) (B' : Finset (A' × A')) :
    Setoid ((LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ))) where
  r := affinePairRel B B'
  iseqv :=
    { refl := fun _ ↦ ⟨rfl, rfl, 1, by simp, by simp⟩
      symm := fun ⟨h1, h2, M, hA, hA'⟩ ↦
        ⟨h1.symm, h2.symm, M⁻¹, by rw [hA, ← mul_assoc, inv_mul_cancel, one_mul],
          by rw [hA', ← mul_assoc, inv_mul_cancel, one_mul]⟩
      trans := fun ⟨h12, h12', M₁, hA1, hA1'⟩ ⟨h23, h23', M₂, hA2, hA2'⟩ ↦
        ⟨h12.trans h23, h12'.trans h23', M₂ * M₁,
          by rw [hA2, hA1, mul_assoc], by rw [hA2', hA1', mul_assoc]⟩ }

/-- Relative configuration space $\mathcal{C} = (\mathcal{A} \times \mathcal{A}') /
\mathrm{Aff}$ (`H.tex`, line 250). -/
def AffinePairQuotient (B : Finset (A × A)) (B' : Finset (A' × A')) : Type _ :=
  Quotient (affinePairSetoid B B')

/-- Canonical quotient map $\mathcal{A} \times \mathcal{A}' \to \mathcal{C}$. -/
def affinePairMk (B : Finset (A × A)) (B' : Finset (A' × A'))
    (p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ))) :
    AffinePairQuotient B B' :=
  Quotient.mk (affinePairSetoid B B') p

@[elab_as_elim]
private lemma affinePair_inductionOn {motive : AffinePairQuotient B B' → Prop}
    (u : AffinePairQuotient B B') (h : ∀ p, motive (affinePairMk B B' p)) : motive u :=
  Quotient.inductionOn u h

lemma affinePairMk_eq_iff
    {p q : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ))} :
    affinePairMk B B' p = affinePairMk B B' q ↔ affinePairRel B B' p q :=
  Quotient.eq (r := affinePairSetoid B B')

/-- Quotient topology on `AffinePairQuotient B B'`. -/
@[instance_reducible]
noncomputable instance instTopologicalSpaceAffinePairQuotient
    (B : Finset (A × A)) (B' : Finset (A' × A')) :
    TopologicalSpace (AffinePairQuotient B B') :=
  instTopologicalSpaceQuotient

lemma continuous_affinePairMk :
    Continuous (affinePairMk B B') :=
  continuous_quotient_mk'

/-- First symbolic coordinate $\underline{\theta} \in \Sigma^-$ of a relative configuration. -/
def leftShiftProj (u : AffinePairQuotient B B') : LeftShiftSpace B :=
  @Quotient.lift _ _ (affinePairSetoid B B') (fun p ↦ p.1.1) (fun _ _ h ↦ h.1) u

/-- Second symbolic coordinate $\underline{\theta}' \in \Sigma'^-$ of a relative configuration. -/
def rightShiftProj (u : AffinePairQuotient B B') : LeftShiftSpace B' :=
  @Quotient.lift _ _ (affinePairSetoid B B') (fun p ↦ p.2.1) (fun _ _ h ↦ h.2.1) u

@[simp, grind =] lemma leftShiftProj_mk
    (p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ))) :
    leftShiftProj (affinePairMk B B' p) = p.1.1 := rfl

@[simp, grind =] lemma rightShiftProj_mk
    (p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ))) :
    rightShiftProj (affinePairMk B B' p) = p.2.1 := rfl

/-- **Theorem 1** (`H.tex`, lines 314–355): the map
$[(\underline{\theta}, a x + b), (\underline{\theta}', a' x + b')] \mapsto
(\underline{\theta}, \underline{\theta}', a' / a, (b' - b) / a)$ is a homeomorphism
$\mathcal{C} \simeqₜ \Sigma^- \times \Sigma'^- \times \mathbb{R}^* \times \mathbb{R}$. -/
noncomputable def relativeHomeomorph (B : Finset (A × A)) (B' : Finset (A' × A')) :
    AffinePairQuotient B B' ≃ₜ
      LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ where
  toFun := @Quotient.lift _ _ (affinePairSetoid B B')
    (fun p ↦ (p.1.1, p.2.1,
      ⟨affineSlope p.2.2 / affineSlope p.1.2,
        div_ne_zero (affineSlope_ne_zero p.2.2) (affineSlope_ne_zero p.1.2)⟩,
      (affineOffset p.2.2 - affineOffset p.1.2) / affineSlope p.1.2))
    fun p q h ↦ by
      rcases h with ⟨h1, h2, M, hA, hA'⟩
      have hc : affineSlope M ≠ 0 := affineSlope_ne_zero M
      have ha : affineSlope p.1.2 ≠ 0 := affineSlope_ne_zero p.1.2
      simp only [Prod.mk.injEq, Subtype.mk.injEq, h1, h2, hA, hA', affineSlope_mul,
        affineOffset_mul, true_and]
      constructor
      · field_simp [hc, ha]
      · field_simp [hc, ha]; ring
  invFun x := affinePairMk B B' ((x.1, 1), (x.2.1, mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2))
  left_inv u := by
    induction u using affinePair_inductionOn with
    | h p =>
      change affinePairMk B B' _ = affinePairMk B B' p
      rw [affinePairMk_eq_iff]
      refine ⟨rfl, rfl, p.1.2, ?_, ?_⟩
      · simp
      · apply affineEquiv_ext_slope_offset
        · dsimp only [affinePairMk]
          simp only [Quotient.lift_mk, affineSlope_mul, affineSlope_mkAffineEquiv]
          field_simp [affineSlope_ne_zero p.1.2]
        · dsimp only [affinePairMk]
          simp only [Quotient.lift_mk, affineOffset_mul, affineOffset_mkAffineEquiv]
          field_simp [affineSlope_ne_zero p.1.2]; ring
  right_inv x := by
    rcases x with ⟨θ, θ', s, t⟩
    change (θ, θ', ⟨affineSlope (mkAffineEquiv s.1 s.2 t) / affineSlope (1 : ℝ ≃ᵃ[ℝ] ℝ), _⟩,
      (affineOffset (mkAffineEquiv s.1 s.2 t) - affineOffset (1 : ℝ ≃ᵃ[ℝ] ℝ)) /
        affineSlope (1 : ℝ ≃ᵃ[ℝ] ℝ)) = (θ, θ', s, t)
    simp
  continuous_toFun := by
    refine (isQuotientMap_quotient_mk' (s := affinePairSetoid B B')).continuous_iff.mpr ?_
    have h1 : Continuous
        (fun p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ)) ↦
          p.1.1) := continuous_fst.comp continuous_fst
    have h2 : Continuous
        (fun p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ)) ↦
          p.2.1) := continuous_fst.comp continuous_snd
    have hs : Continuous
        (fun p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ)) ↦
          (⟨affineSlope p.2.2 / affineSlope p.1.2,
            div_ne_zero (affineSlope_ne_zero p.2.2) (affineSlope_ne_zero p.1.2)⟩ :
              {s : ℝ // s ≠ 0})) := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_affineSlope.comp (continuous_snd.comp continuous_snd)).div
        (continuous_affineSlope.comp (continuous_snd.comp continuous_fst))
        fun p ↦ affineSlope_ne_zero p.1.2
    have ht : Continuous
        (fun p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ)) ↦
          (affineOffset p.2.2 - affineOffset p.1.2) / affineSlope p.1.2) :=
      ((continuous_affineOffset.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_affineOffset.comp (continuous_snd.comp continuous_fst))).div
        (continuous_affineSlope.comp (continuous_snd.comp continuous_fst))
        fun p ↦ affineSlope_ne_zero p.1.2
    exact h1.prodMk (h2.prodMk (hs.prodMk ht))
  continuous_invFun := by
    refine (continuous_affinePairMk (B := B) (B' := B')).comp ?_
    have hA : Continuous
        (fun x : LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ ↦
          (x.1, (1 : ℝ ≃ᵃ[ℝ] ℝ))) :=
      continuous_fst.prodMk continuous_const
    have hmk : Continuous (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ mkAffineEquiv p.1.1 p.1.2 p.2) :=
      affineEquivRealHomeomorph.continuous_symm
    have hA' : Continuous
        (fun x : LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ ↦
          (x.2.1, mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2)) :=
      (continuous_fst.comp continuous_snd).prodMk
        (hmk.comp (continuous_snd.comp continuous_snd))
    exact hA.prodMk hA'

@[simp, grind =] lemma relativeHomeomorph_mk
    (p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ))) :
    relativeHomeomorph B B' (affinePairMk B B' p) =
      (p.1.1, p.2.1,
        ⟨affineSlope p.2.2 / affineSlope p.1.2,
          div_ne_zero (affineSlope_ne_zero p.2.2) (affineSlope_ne_zero p.1.2)⟩,
        (affineOffset p.2.2 - affineOffset p.1.2) / affineSlope p.1.2) := rfl

@[simp, grind =] lemma relativeHomeomorph_symm_apply
    (x : LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ) :
    (relativeHomeomorph B B').symm x =
      affinePairMk B B' ((x.1, 1), (x.2.1, mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2)) := rfl

lemma relativeHomeomorph_fst (u : AffinePairQuotient B B') :
    (relativeHomeomorph B B' u).1 = leftShiftProj u := by
  induction u using affinePair_inductionOn with
  | h _ => rfl

lemma relativeHomeomorph_snd_fst (u : AffinePairQuotient B B') :
    (relativeHomeomorph B B' u).2.1 = rightShiftProj u := by
  induction u using affinePair_inductionOn with
  | h _ => rfl

instance instT2SpaceAffinePairQuotient (B : Finset (A × A)) (B' : Finset (A' × A')) :
    T2Space (AffinePairQuotient B B') :=
  (relativeHomeomorph B B').symm.t2Space

lemma continuous_leftShiftProj : Continuous (leftShiftProj (B := B) (B' := B')) := by
  have heq : leftShiftProj (B := B) (B' := B') = Prod.fst ∘ relativeHomeomorph B B' :=
    funext fun u ↦ (relativeHomeomorph_fst u).symm
  rw [heq]
  exact continuous_fst.comp (relativeHomeomorph B B').continuous

lemma continuous_rightShiftProj : Continuous (rightShiftProj (B := B) (B' := B')) := by
  have heq : rightShiftProj (B := B) (B' := B') =
      (Prod.fst ∘ Prod.snd) ∘ relativeHomeomorph B B' :=
    funext fun u ↦ (relativeHomeomorph_snd_fst u).symm
  rw [heq]
  exact (continuous_fst.comp continuous_snd).comp (relativeHomeomorph B B').continuous

end RelativeQuotientBase

section RelativeQuotientDynamics

variable {A A' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {B : Finset (A × A)} {B' : Finset (A' × A')}

/-- Induced multi-step renormalization operator $(T_{\underline{a}}, T'_{\underline{a}'})$ on the
relative configuration quotient `AffinePairQuotient B B'`. -/
noncomputable def quotientRenormWord (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B') (u : AffinePairQuotient B B') {m n : ℕ}
    (w : AdmissibleWord B m) (w' : AdmissibleWord B' n)
    (hw : w.head = thetaZero (leftShiftProj u)) (hw' : w'.head = thetaZero (rightShiftProj u)) :
    AffinePairQuotient B B' :=
  let x := relativeHomeomorph B B' u
  affinePairMk B B'
    (g.renormWord (x.1, 1) w ((relativeHomeomorph_fst u).symm ▸ hw),
      g'.renormWord (x.2.1, mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2) w'
        ((relativeHomeomorph_snd_fst u).symm ▸ hw'))

@[simp, grind =] lemma quotientRenormWord_mk (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B')
    (p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ)))
    {m n : ℕ} (w : AdmissibleWord B m) (w' : AdmissibleWord B' n)
    (hw : w.head = thetaZero (leftShiftProj (affinePairMk B B' p)))
    (hw' : w'.head = thetaZero (rightShiftProj (affinePairMk B B' p))) :
    quotientRenormWord g g' (affinePairMk B B' p) w w' hw hw' =
      affinePairMk B B'
        (g.renormWord p.1 w (leftShiftProj_mk p ▸ hw),
          g'.renormWord p.2 w' (rightShiftProj_mk p ▸ hw')) := by
  have hrel : affinePairRel B B'
      (((relativeHomeomorph B B' (affinePairMk B B' p)).1, 1),
        ((relativeHomeomorph B B' (affinePairMk B B' p)).2.1,
          mkAffineEquiv
            (relativeHomeomorph B B' (affinePairMk B B' p)).2.2.1.1
            (relativeHomeomorph B B' (affinePairMk B B' p)).2.2.1.2
            (relativeHomeomorph B B' (affinePairMk B B' p)).2.2.2)) p :=
    affinePairMk_eq_iff.mp ((relativeHomeomorph B B').left_inv (affinePairMk B B' p))
  rcases hrel with ⟨h1, h2, M, hA, hA'⟩
  dsimp only at h1 h2 hA hA'
  let x := relativeHomeomorph B B' (affinePairMk B B' p)
  have hw_p : w.head = thetaZero p.1.1 := leftShiftProj_mk p ▸ hw
  have hw'_p : w'.head = thetaZero p.2.1 := rightShiftProj_mk p ▸ hw'
  dsimp only [quotientRenormWord]
  rw [affinePairMk_eq_iff]
  refine ⟨?_, ?_, M, ?_, ?_⟩
  · rw [TypeSigmaExpandingMap.renormWord_fst, TypeSigmaExpandingMap.renormWord_fst]; rfl
  · rw [TypeSigmaExpandingMap.renormWord_fst, TypeSigmaExpandingMap.renormWord_fst]; rfl
  · change (g.renormWord (p.1.1, p.1.2) w hw_p).2 = M * (g.renormWord (p.1.1, 1) w hw_p).2
    rw [hA, g.renormWord_smul M (p.1.1, 1) w hw_p]
  · change (g'.renormWord (p.2.1, p.2.2) w' hw'_p).2 =
      M * (g'.renormWord (p.2.1, mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2) w' hw'_p).2
    rw [hA', g'.renormWord_smul M (p.2.1, mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2) w' hw'_p]

@[simp, grind =] lemma leftShiftProj_quotientRenormWord (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B') (u : AffinePairQuotient B B') {m n : ℕ}
    (w : AdmissibleWord B m) (w' : AdmissibleWord B' n)
    (hw : w.head = thetaZero (leftShiftProj u)) (hw' : w'.head = thetaZero (rightShiftProj u)) :
    leftShiftProj (quotientRenormWord g g' u w w' hw hw') =
      appendWord (leftShiftProj u) w hw := by
  induction u using affinePair_inductionOn with
  | h p =>
    rw [quotientRenormWord_mk, leftShiftProj_mk, TypeSigmaExpandingMap.renormWord_fst]
    rfl

@[simp, grind =] lemma rightShiftProj_quotientRenormWord (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B') (u : AffinePairQuotient B B') {m n : ℕ}
    (w : AdmissibleWord B m) (w' : AdmissibleWord B' n)
    (hw : w.head = thetaZero (leftShiftProj u)) (hw' : w'.head = thetaZero (rightShiftProj u)) :
    rightShiftProj (quotientRenormWord g g' u w w' hw hw') =
      appendWord (rightShiftProj u) w' hw' := by
  induction u using affinePair_inductionOn with
  | h p =>
    rw [quotientRenormWord_mk, rightShiftProj_mk, TypeSigmaExpandingMap.renormWord_fst]
    rfl

lemma quotientRenormWord_concat (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B') (u : AffinePairQuotient B B') {m₁ m₂ n₁ n₂ : ℕ}
    (w₁ : AdmissibleWord B m₁) (w₂ : AdmissibleWord B m₂)
    (w'₁ : AdmissibleWord B' n₁) (w'₂ : AdmissibleWord B' n₂)
    (hc : w₁.last = w₂.head) (hc' : w'₁.last = w'₂.head)
    (hw₁ : w₁.head = thetaZero (leftShiftProj u)) (hw'₁ : w'₁.head = thetaZero (rightShiftProj u))
    (hwc : (w₁.concat w₂ hc).head = thetaZero (leftShiftProj u))
    (hw'c : (w'₁.concat w'₂ hc').head = thetaZero (rightShiftProj u))
    (hw₂ : w₂.head = thetaZero (leftShiftProj (quotientRenormWord g g' u w₁ w'₁ hw₁ hw'₁)))
    (hw'₂ : w'₂.head = thetaZero (rightShiftProj (quotientRenormWord g g' u w₁ w'₁ hw₁ hw'₁))) :
    quotientRenormWord g g' u (w₁.concat w₂ hc) (w'₁.concat w'₂ hc') hwc hw'c =
      quotientRenormWord g g' (quotientRenormWord g g' u w₁ w'₁ hw₁ hw'₁) w₂ w'₂ hw₂ hw'₂ := by
  induction u using affinePair_inductionOn with
  | h p =>
    have h1 := quotientRenormWord_mk g g' p w₁ w'₁ hw₁ hw'₁
    have hc_eq := quotientRenormWord_mk g g' p (w₁.concat w₂ hc) (w'₁.concat w'₂ hc') hwc hw'c
    have hw2' : w₂.head = thetaZero (leftShiftProj (affinePairMk B B'
        (g.renormWord p.1 w₁ (leftShiftProj_mk p ▸ hw₁),
          g'.renormWord p.2 w'₁ (rightShiftProj_mk p ▸ hw'₁)))) :=
      h1 ▸ hw₂
    have hw'2' : w'₂.head = thetaZero (rightShiftProj (affinePairMk B B'
        (g.renormWord p.1 w₁ (leftShiftProj_mk p ▸ hw₁),
          g'.renormWord p.2 w'₁ (rightShiftProj_mk p ▸ hw'₁)))) :=
      h1 ▸ hw'₂
    have h2 : quotientRenormWord g g'
          (quotientRenormWord g g' (affinePairMk B B' p) w₁ w'₁ hw₁ hw'₁) w₂ w'₂ hw₂ hw'₂ =
        quotientRenormWord g g' (affinePairMk B B'
          (g.renormWord p.1 w₁ (leftShiftProj_mk p ▸ hw₁),
            g'.renormWord p.2 w'₁ (rightShiftProj_mk p ▸ hw'₁))) w₂ w'₂ hw2' hw'2' := by
      congr 1
    rw [hc_eq, h2, quotientRenormWord_mk]
    congr 1
    ext1
    · exact g.renormWord_concat p.1 w₁ w₂ hc _ _ _
    · exact g'.renormWord_concat p.2 w'₁ w'₂ hc' _ _ _

theorem continuous_quotientRenormWord (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B') {m n : ℕ}
    (w : AdmissibleWord B m) (w' : AdmissibleWord B' n) :
    Continuous (fun u : {v : AffinePairQuotient B B' //
        thetaZero (leftShiftProj v) = w.head ∧ thetaZero (rightShiftProj v) = w'.head} ↦
      quotientRenormWord g g' u.1 w w' u.2.1.symm u.2.2.symm) := by
  let emb : {v : AffinePairQuotient B B' //
      thetaZero (leftShiftProj v) = w.head ∧ thetaZero (rightShiftProj v) = w'.head} →
      ({θ : LeftShiftSpace B // thetaZero θ = w.head} × (ℝ ≃ᵃ[ℝ] ℝ)) ×
        ({θ' : LeftShiftSpace B' // thetaZero θ' = w'.head} × (ℝ ≃ᵃ[ℝ] ℝ)) :=
    fun u ↦
      let x := relativeHomeomorph B B' u.1
      ((⟨x.1, (relativeHomeomorph_fst u.1).symm ▸ u.2.1⟩, 1),
        (⟨x.2.1, (relativeHomeomorph_snd_fst u.1).symm ▸ u.2.2⟩,
          mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2))
  have hemb : Continuous emb := by
    have hrel : Continuous (fun u : {v : AffinePairQuotient B B' //
        thetaZero (leftShiftProj v) = w.head ∧ thetaZero (rightShiftProj v) = w'.head} ↦
        relativeHomeomorph B B' u.1) :=
      (relativeHomeomorph B B').continuous.comp continuous_subtype_val
    have h1 : Continuous (fun u : {v : AffinePairQuotient B B' //
        thetaZero (leftShiftProj v) = w.head ∧ thetaZero (rightShiftProj v) = w'.head} ↦
        (⟨(relativeHomeomorph B B' u.1).1, (relativeHomeomorph_fst u.1).symm ▸ u.2.1⟩ :
          {θ : LeftShiftSpace B // thetaZero θ = w.head})) :=
      (continuous_fst.comp hrel).subtype_mk _
    have h2 : Continuous (fun u : {v : AffinePairQuotient B B' //
        thetaZero (leftShiftProj v) = w.head ∧ thetaZero (rightShiftProj v) = w'.head} ↦
        (⟨(relativeHomeomorph B B' u.1).2.1, (relativeHomeomorph_snd_fst u.1).symm ▸ u.2.2⟩ :
          {θ' : LeftShiftSpace B' // thetaZero θ' = w'.head})) :=
      ((continuous_fst.comp continuous_snd).comp hrel).subtype_mk _
    have hmk : Continuous (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ mkAffineEquiv p.1.1 p.1.2 p.2) :=
      affineEquivRealHomeomorph.continuous_symm
    have ha' : Continuous (fun u : {v : AffinePairQuotient B B' //
        thetaZero (leftShiftProj v) = w.head ∧ thetaZero (rightShiftProj v) = w'.head} ↦
        mkAffineEquiv (relativeHomeomorph B B' u.1).2.2.1.1
          (relativeHomeomorph B B' u.1).2.2.1.2 (relativeHomeomorph B B' u.1).2.2.2) :=
      hmk.comp ((continuous_snd.comp continuous_snd).comp hrel)
    exact (h1.prodMk continuous_const).prodMk (h2.prodMk ha')
  have hren1 := (g.continuous_renormWord w).comp (continuous_fst.comp hemb)
  have hren2 := (g'.continuous_renormWord w').comp (continuous_snd.comp hemb)
  exact (continuous_affinePairMk (B := B) (B' := B')).comp (hren1.prodMk hren2)

/-- Affine-embedded limit Cantor geometry $(A \circ k^{\underline{\theta}})(K \cap I(\theta_0))$
associated with $(\underline{\theta}, A) \in \mathcal{A}$. -/
noncomputable def affineLimitCantor (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) : Set ℝ :=
  u.2 '' (g.limitGeom u.1 '' {x : ℝ | (x, thetaZero u.1) ∈ g.cantorSet})

lemma affineLimitCantor_def (g : TypeSigmaExpandingMap B)
    (u : LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) :
    affineLimitCantor g u =
      u.2 '' (g.limitGeom u.1 '' {x : ℝ | (x, thetaZero u.1) ∈ g.cantorSet}) := rfl

/-- Intersection of limit Cantor geometries for a relative configuration $u \in \mathcal{C}$
(invariant under diagonal left affine action). -/
def hasIntersectingLimitGeoms (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B') :
    AffinePairQuotient B B' → Prop :=
  @Quotient.lift _ _ (affinePairSetoid B B')
    (fun p ↦ (affineLimitCantor g p.1 ∩ affineLimitCantor g' p.2).Nonempty)
    fun p q h ↦ by
      rcases h with ⟨h1, h2, M, hA, hA'⟩
      apply propext
      have h_eq1 : affineLimitCantor g q.1 = M '' affineLimitCantor g p.1 := by
        ext z
        simp only [affineLimitCantor_def, h1, hA, AffineEquiv.coe_mul, Function.comp_apply,
          Set.mem_image, exists_exists_and_eq_and]
      have h_eq2 : affineLimitCantor g' q.2 = M '' affineLimitCantor g' p.2 := by
        ext z
        simp only [affineLimitCantor_def, h2, hA', AffineEquiv.coe_mul, Function.comp_apply,
          Set.mem_image, exists_exists_and_eq_and]
      rw [h_eq1, h_eq2, ← Set.image_inter M.injective]
      exact Set.image_nonempty.symm

@[simp, grind =] lemma hasIntersectingLimitGeoms_mk (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B')
    (p : (LeftShiftSpace B × (ℝ ≃ᵃ[ℝ] ℝ)) × (LeftShiftSpace B' × (ℝ ≃ᵃ[ℝ] ℝ))) :
    hasIntersectingLimitGeoms g g' (affinePairMk B B' p) ↔
      (affineLimitCantor g p.1 ∩ affineLimitCantor g' p.2).Nonempty := Iff.rfl

private lemma wordInterval_subset_init (g : TypeSigmaExpandingMap B) {k : ℕ}
    (u : AdmissibleWord B (k + 1)) : g.wordInterval u ⊆ g.wordInterval u.init := by
  rintro _ ⟨z, hz, rfl⟩
  let e : B := ⟨(u (Fin.last k).castSucc, u (Fin.last k).succ), u.step_mem (Fin.last k)⟩
  have hz_e : z ∈ g.baseInterval e.1.2 := hz
  have he1 : e.1.1 = u.init.last := rfl
  rw [g.wordInvBranch_init_comp u, Function.comp_apply]
  exact ⟨g.invBranch e z, he1 ▸ g.sub_subset_base e (g.mapsTo_invBranch e hz_e), rfl⟩

private lemma invBranch_cantorSet_mem (g : TypeSigmaExpandingMap B) (e : B) {x : ℝ}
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
  exact ⟨u.init, by simpa using huhead, wordInterval_subset_init g u hu_mem⟩

private lemma wordInvBranch_cantorSet_mem (g : TypeSigmaExpandingMap B) :
    ∀ {m : ℕ} (w : AdmissibleWord B m) {x : ℝ},
      (x, w.last) ∈ g.cantorSet → (g.wordInvBranch w x, w.head) ∈ g.cantorSet
  | 0, w, x, hx => by
      have h0 : w.head = w.last := rfl
      simpa [h0] using hx
  | _ + 1, w, x, hx => by
      have htail := wordInvBranch_cantorSet_mem g w.tail (by simpa using hx)
      rw [g.wordInvBranch_succ_apply]
      exact invBranch_cantorSet_mem g ⟨(w 0, w 1), w.step_mem 0⟩ (by simpa using htail)

/-- Backward renormalization invariance of `hasIntersectingLimitGeoms`: if a renormalized
configuration intersects, then so does the original configuration. -/
theorem hasIntersectingLimitGeoms_of_quotientRenormWord (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B') (u : AffinePairQuotient B B') {m n : ℕ}
    (w : AdmissibleWord B m) (w' : AdmissibleWord B' n)
    (hw : w.head = thetaZero (leftShiftProj u)) (hw' : w'.head = thetaZero (rightShiftProj u))
    (hinter : hasIntersectingLimitGeoms g g' (quotientRenormWord g g' u w w' hw hw')) :
    hasIntersectingLimitGeoms g g' u := by
  induction u using affinePair_inductionOn with
  | h p =>
    rw [quotientRenormWord_mk, hasIntersectingLimitGeoms_mk] at hinter
    rw [hasIntersectingLimitGeoms_mk]
    rcases hinter with ⟨z, hz1, hz2⟩
    rcases hz1 with ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
    rcases hz2 with ⟨_, ⟨y, hyK, rfl⟩, hxy⟩
    have hxbase : x ∈ g.baseInterval w.last := by
      rcases (g.mem_cantorSet_iff _).mp hxK 0 with ⟨w0, hw0, hxw0⟩
      rw [g.wordInterval_zero, hw0] at hxw0
      simpa [TypeSigmaExpandingMap.thetaZero_renormWord] using hxw0
    have hybase : y ∈ g'.baseInterval w'.last := by
      rcases (g'.mem_cantorSet_iff _).mp hyK 0 with ⟨w0, hw0, hyw0⟩
      rw [g'.wordInterval_zero, hw0] at hyw0
      simpa [TypeSigmaExpandingMap.thetaZero_renormWord] using hyw0
    have hw_p : w.head = thetaZero p.1.1 := leftShiftProj_mk p ▸ hw
    have hw'_p : w'.head = thetaZero p.2.1 := rightShiftProj_mk p ▸ hw'
    have hxK' : (g.wordInvBranch w x, thetaZero p.1.1) ∈ g.cantorSet := by
      rw [← hw_p]
      exact wordInvBranch_cantorSet_mem g w (by
        simpa [TypeSigmaExpandingMap.thetaZero_renormWord] using hxK)
    have hyK' : (g'.wordInvBranch w' y, thetaZero p.2.1) ∈ g'.cantorSet := by
      rw [← hw'_p]
      exact wordInvBranch_cantorSet_mem g' w' (by
        simpa [TypeSigmaExpandingMap.thetaZero_renormWord] using hyK)
    have hleft := g.renormWord_limitGeom_eq p.1 w hw_p hxbase
    have hright := g'.renormWord_limitGeom_eq p.2 w' hw'_p hybase
    refine ⟨_, ⟨_, ⟨_, hxK', rfl⟩, rfl⟩, ?_⟩
    change (g'.renormWord p.2 w' hw'_p).2 (g'.limitGeom (g'.renormWord p.2 w' hw'_p).1 y) =
      (g.renormWord p.1 w hw_p).2 (g.limitGeom (g.renormWord p.1 w hw_p).1 x) at hxy
    rw [hleft, ← hxy, ← hright]
    exact ⟨_, ⟨_, hyK', rfl⟩, rfl⟩

/-- Recurrent compact set (`H.tex`, lines 252–259, repaired to Moreira–Yoccoz existential
quantification $\exists \ell, \ell', \ell + \ell' > 0$ matching line 513): nonempty compact
$L \subseteq \mathcal{C}$ whose elements all renormalize by some nonempty pair of admissible words
$(\underline{a}, \underline{a}')$ into `interior L`. -/
def IsRecurrentCompact (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B')
    (L : Set (AffinePairQuotient B B')) : Prop :=
  L.Nonempty ∧ IsCompact L ∧
    ∀ u ∈ L, ∃ (ℓ ℓ' : ℕ) (w : AdmissibleWord B ℓ) (w' : AdmissibleWord B' ℓ')
      (hw : w.head = thetaZero (leftShiftProj u)) (hw' : w'.head = thetaZero (rightShiftProj u)),
      0 < ℓ + ℓ' ∧ quotientRenormWord g g' u w w' hw hw' ∈ interior L

lemma isRecurrentCompact_def (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B')
    (L : Set (AffinePairQuotient B B')) :
    IsRecurrentCompact g g' L =
      (L.Nonempty ∧ IsCompact L ∧
        ∀ u ∈ L, ∃ (ℓ ℓ' : ℕ) (w : AdmissibleWord B ℓ) (w' : AdmissibleWord B' ℓ')
          (hw : w.head = thetaZero (leftShiftProj u))
          (hw' : w'.head = thetaZero (rightShiftProj u)),
          0 < ℓ + ℓ' ∧ quotientRenormWord g g' u w w' hw hw' ∈ interior L) := rfl

@[simp, grind =] lemma isRecurrentCompact_iff (g : TypeSigmaExpandingMap B)
    (g' : TypeSigmaExpandingMap B') (L : Set (AffinePairQuotient B B')) :
    IsRecurrentCompact g g' L ↔
      L.Nonempty ∧ IsCompact L ∧
        ∀ u ∈ L, ∃ (ℓ ℓ' : ℕ) (w : AdmissibleWord B ℓ) (w' : AdmissibleWord B' ℓ')
          (hw : w.head = thetaZero (leftShiftProj u))
          (hw' : w'.head = thetaZero (rightShiftProj u)),
          0 < ℓ + ℓ' ∧ quotientRenormWord g g' u w w' hw hw' ∈ interior L := Iff.rfl

end RelativeQuotientDynamics

/-! ### 2. Section 3 explicit affine transfer formulas -/

section AffineTransfer

theorem transitionAffineEquiv_eq_of_isAffine {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) (hg : g.IsAffine)
    (θ : LeftShiftSpace B) (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) {p q : ℝ}
    (hpq : ∀ t ∈ g.subInterval ⟨(thetaZero θ, a₁), h⟩,
      g.branch ⟨(thetaZero θ, a₁), h⟩ t = p * t + q) (hp : p ≠ 0) :
    g.transitionAffineEquiv θ a₁ h = mkAffineEquiv p⁻¹ (inv_ne_zero hp) (-q / p) := by
  apply affineEquiv_ext_slope_offset
  · have h1 := g.transitionAffine_eq_of_isAffine hg θ a₁ h hpq 1
    have h0 := g.transitionAffine_eq_of_isAffine hg θ a₁ h hpq 0
    rw [affineSlope_def, TypeSigmaExpandingMap.transitionAffineEquiv_apply,
      TypeSigmaExpandingMap.transitionAffineEquiv_apply, h1, h0, affineSlope_mkAffineEquiv]
    ring
  · have h0 := g.transitionAffine_eq_of_isAffine hg θ a₁ h hpq 0
    rw [affineOffset_def, TypeSigmaExpandingMap.transitionAffineEquiv_apply, h0,
      affineOffset_mkAffineEquiv]
    ring

/-- Section 3 explicit transferred renormalization formula (`H.tex`, lines 371–376) for two affine
expanding maps on `S × ℝ`. -/
theorem relativeHomeomorph_renormStep_of_isAffine
    {A A' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    {B : Finset (A × A)} {B' : Finset (A' × A')}
    (g : TypeSigmaExpandingMap B) (hg : g.IsAffine)
    (g' : TypeSigmaExpandingMap B') (hg' : g'.IsAffine)
    (θ : LeftShiftSpace B) (θ' : LeftShiftSpace B') (s : {s : ℝ // s ≠ 0}) (t : ℝ)
    (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) (a'₁ : A') (h' : (thetaZero θ', a'₁) ∈ B')
    {p q p' q' : ℝ}
    (hpq : ∀ x ∈ g.subInterval ⟨(thetaZero θ, a₁), h⟩,
      g.branch ⟨(thetaZero θ, a₁), h⟩ x = p * x + q) (hp : p ≠ 0)
    (hp'q' : ∀ x ∈ g'.subInterval ⟨(thetaZero θ', a'₁), h'⟩,
      g'.branch ⟨(thetaZero θ', a'₁), h'⟩ x = p' * x + q') (hp' : p' ≠ 0) :
    relativeHomeomorph B B'
      (affinePairMk B B'
        (g.renormStep (θ, 1) a₁ h,
          g'.renormStep (θ', mkAffineEquiv s.1 s.2 t) a'₁ h')) =
      (appendRight θ a₁ h, appendRight θ' a'₁ h',
        ⟨p / p' * s.1, mul_ne_zero (div_ne_zero hp hp') s.2⟩,
        p * t - (q' / p') * p * s.1 + q) := by
  have hF := transitionAffineEquiv_eq_of_isAffine g hg θ a₁ h hpq hp
  have hF' := transitionAffineEquiv_eq_of_isAffine g' hg' θ' a'₁ h' hp'q' hp'
  rw [relativeHomeomorph_mk, TypeSigmaExpandingMap.renormStep_def,
    TypeSigmaExpandingMap.renormStep_def, hF, hF', one_mul]
  simp only [affineSlope_mul, affineSlope_mkAffineEquiv, affineOffset_mul,
    affineOffset_mkAffineEquiv, Prod.mk.injEq, Subtype.mk.injEq, true_and]
  exact ⟨by field_simp [hp, hp'], by field_simp [hp, hp']; ring⟩

/-- Section 3 single-sided left renormalization (`H.tex`, lines 383–386). -/
theorem relativeHomeomorph_renormLeftOnly_of_isAffine
    {A A' : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {B' : Finset (A' × A')}
    (g : TypeSigmaExpandingMap B) (hg : g.IsAffine)
    (θ : LeftShiftSpace B) (θ' : LeftShiftSpace B') (s : {s : ℝ // s ≠ 0}) (t : ℝ)
    (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) {p q : ℝ}
    (hpq : ∀ x ∈ g.subInterval ⟨(thetaZero θ, a₁), h⟩,
      g.branch ⟨(thetaZero θ, a₁), h⟩ x = p * x + q) (hp : p ≠ 0) :
    relativeHomeomorph B B'
      (affinePairMk B B'
        (g.renormStep (θ, 1) a₁ h, (θ', mkAffineEquiv s.1 s.2 t))) =
      (appendRight θ a₁ h, θ', ⟨p * s.1, mul_ne_zero hp s.2⟩, p * t + q) := by
  have hF := transitionAffineEquiv_eq_of_isAffine g hg θ a₁ h hpq hp
  rw [relativeHomeomorph_mk, TypeSigmaExpandingMap.renormStep_def, hF, one_mul]
  simp only [affineSlope_mkAffineEquiv, affineOffset_mkAffineEquiv, Prod.mk.injEq,
    Subtype.mk.injEq, true_and]
  exact ⟨by field_simp [hp], by field_simp [hp]; ring⟩

/-- Section 3 single-sided right renormalization (`H.tex`, lines 389–393). -/
theorem relativeHomeomorph_renormRightOnly_of_isAffine
    {A A' : Type*} [Fintype A'] [DecidableEq A']
    {B : Finset (A × A)} {B' : Finset (A' × A')}
    (g' : TypeSigmaExpandingMap B') (hg' : g'.IsAffine)
    (θ : LeftShiftSpace B) (θ' : LeftShiftSpace B') (s : {s : ℝ // s ≠ 0}) (t : ℝ)
    (a'₁ : A') (h' : (thetaZero θ', a'₁) ∈ B') {p' q' : ℝ}
    (hp'q' : ∀ x ∈ g'.subInterval ⟨(thetaZero θ', a'₁), h'⟩,
      g'.branch ⟨(thetaZero θ', a'₁), h'⟩ x = p' * x + q') (hp' : p' ≠ 0) :
    relativeHomeomorph B B'
      (affinePairMk B B'
        ((θ, 1), g'.renormStep (θ', mkAffineEquiv s.1 s.2 t) a'₁ h')) =
      (θ, appendRight θ' a'₁ h', ⟨s.1 / p', div_ne_zero s.2 hp'⟩, t - (q' / p') * s.1) := by
  have hF' := transitionAffineEquiv_eq_of_isAffine g' hg' θ' a'₁ h' hp'q' hp'
  rw [relativeHomeomorph_mk, TypeSigmaExpandingMap.renormStep_def, hF']
  simp only [affineSlope_one, affineOffset_one, affineSlope_mul, affineSlope_mkAffineEquiv,
    affineOffset_mul, affineOffset_mkAffineEquiv, Prod.mk.injEq, Subtype.mk.injEq, true_and]
  exact ⟨by ring, by field_simp [hp']; ring⟩

end AffineTransfer

end Papers.arxiv_1306_5879
