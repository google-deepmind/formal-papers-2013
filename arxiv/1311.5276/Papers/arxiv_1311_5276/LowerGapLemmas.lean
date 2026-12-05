module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanfang Zhang, Jinchuan Hou, Xiaofei Qi,
   "Characterizing derivations for any nest algebras on Banach spaces by their behaviors at an
   injective operator", arXiv:1311.5276 (v1), https://arxiv.org/abs/1311.5276. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1311_5276.Defs

/-!
# Lower-Gap Structure Lemmas (`arXiv:1311.5276v1`)

This module formalizes Lemma 2.3 (`main.tex:363-462`), including its Claims 1–3 and combined
conclusions, for a Banach-space nest `𝒩` with nontrivial immediate successor `succSubspace 𝒩 ⊥ ≠ ⊥`
of `{0}` (`dim X ≥ 2`).

## Main declarations

- `Papers.«arxiv-1311.5276».kappaSuccSubspace`, `Papers.«arxiv-1311.5276».kappaSuccSubspace_def`,
  `Papers.«arxiv-1311.5276».mem_kappaSuccSubspace_iff`: the canonical image `κ({0}_+)` inside the
  bidual `StrongDual 𝕜 (StrongDual 𝕜 X)`.
- `Papers.«arxiv-1311.5276».smulRight_mem_nestAlgebra_of_mem_succSubspace`: membership of rank-one
  operators `f.smulRight x` (`x ∈ {0}_+`) in `BanachNest.nestAlgebra 𝒩`.
- `Papers.«arxiv-1311.5276».lemma_2_3_part1`: Lemma 2.3(1), invariance of `span {f}` under
  `precomp 𝕜 (δ(f.smulRight x))` restricted to `ker (inclusionInDoubleDual 𝕜 X x)`.
- `Papers.«arxiv-1311.5276».lemma_2_3_claim1`, `Papers.«arxiv-1311.5276».lemma_2_3_claim2`,
  `Papers.«arxiv-1311.5276».lemma_2_3_claim3`: Claims 1–3 of Lemma 2.3(2).
- `Papers.«arxiv-1311.5276».lemma_2_3`: combined statement of Lemma 2.3(1)–(2).

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Lemma 2.3 (`main.tex:363-462`): `kappaSuccSubspace`, `lemma_2_3_part1`, `lemma_2_3_claim1`,
  `lemma_2_3_claim2`, `lemma_2_3_claim3`, `lemma_2_3`.
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap
open scoped Ring

/-! ### Bidual Image of `{0}_+` and Rank-One Membership -/

section KappaSuccSubspace

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The image of `BanachNest.succSubspace 𝒩 ⊥` under the canonical embedding
`NormedSpace.inclusionInDoubleDual 𝕜 X` into the bidual `StrongDual 𝕜 (StrongDual 𝕜 X)`. -/
noncomputable def kappaSuccSubspace (𝒩 : Set (ClosedSubmodule 𝕜 X)) :
    Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
  Submodule.map
    ((NormedSpace.inclusionInDoubleDual 𝕜 X :
        X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) :
      X →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X))
    (BanachNest.succSubspace 𝒩 ⊥).toSubmodule

lemma kappaSuccSubspace_def (𝒩 : Set (ClosedSubmodule 𝕜 X)) :
    kappaSuccSubspace 𝒩 =
      Submodule.map
        ((NormedSpace.inclusionInDoubleDual 𝕜 X :
            X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) :
          X →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X))
        (BanachNest.succSubspace 𝒩 ⊥).toSubmodule := by
  unfold kappaSuccSubspace
  rfl

@[simp]
lemma mem_kappaSuccSubspace_iff {𝒩 : Set (ClosedSubmodule 𝕜 X)}
    {ξ : StrongDual 𝕜 (StrongDual 𝕜 X)} :
    ξ ∈ kappaSuccSubspace 𝒩 ↔
      ∃ x ∈ BanachNest.succSubspace 𝒩 ⊥,
        NormedSpace.inclusionInDoubleDual 𝕜 X x = ξ := by
  rw [kappaSuccSubspace_def, Submodule.mem_map]
  simp only [ContinuousLinearMap.coe_coe, ClosedSubmodule.mem_toSubmodule_iff]

/-- Every rank-one operator `f.smulRight x` with `x ∈ BanachNest.succSubspace 𝒩 ⊥` belongs to
`BanachNest.nestAlgebra 𝒩`. -/
theorem smulRight_mem_nestAlgebra_of_mem_succSubspace {𝒩 : Set (ClosedSubmodule 𝕜 X)}
    (h𝒩 : BanachNest.IsNest 𝒩) {x : X} (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥)
    (f : StrongDual 𝕜 X) :
    f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 := by
  refine (lemma_2_1 h𝒩 x f).mpr ⟨BanachNest.succSubspace 𝒩 ⊥, h𝒩.succSubspace_mem ⊥, hx, ?_⟩
  have hpred : BanachNest.predSubspace 𝒩 (BanachNest.succSubspace 𝒩 ⊥) = ⊥ := by
    rw [BanachNest.predSubspace_def]
    refine le_bot_iff.mp (sSup_le fun K ⟨hK, hKlt⟩ ↦ ?_)
    exact h𝒩.le_of_lt_succSubspace h𝒩.bot_mem hK hKlt
  rw [hpred, BanachNest.dualAnnihilator_bot]
  trivial

end KappaSuccSubspace

/-! ### Internal Algebraic and Duality Helpers -/

section InternalHelpers

section PrecompAndSmulRight

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma precomp_mul (T S : X →L[𝕜] X) :
    (ContinuousLinearMap.precomp 𝕜 (T * S) :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
      (ContinuousLinearMap.precomp 𝕜 S : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) *
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) := by
  ext g y; simp [mul_apply_eq_comp]

private lemma precomp_add (T S : X →L[𝕜] X) :
    (ContinuousLinearMap.precomp 𝕜 (T + S) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
      ContinuousLinearMap.precomp 𝕜 T + ContinuousLinearMap.precomp 𝕜 S := by
  ext g y; simp

private lemma precomp_smul (c : 𝕜) (T : X →L[𝕜] X) :
    (ContinuousLinearMap.precomp 𝕜 (c • T) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
      c • ContinuousLinearMap.precomp 𝕜 T := by
  ext g y; simp

private lemma precomp_zero :
    (ContinuousLinearMap.precomp 𝕜 (0 : X →L[𝕜] X) :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) = 0 := by
  ext g y; simp

private lemma smulRight_add_left (f₁ f₂ : StrongDual 𝕜 X) (x : X) :
    (f₁ + f₂).smulRight x = f₁.smulRight x + f₂.smulRight x := by
  ext y; simp [add_smul]

private lemma smulRight_sub_left (f₁ f₂ : StrongDual 𝕜 X) (x : X) :
    (f₁ - f₂).smulRight x = f₁.smulRight x - f₂.smulRight x := by
  ext y; simp [sub_smul]

private lemma smulRight_smul_left (c : 𝕜) (f : StrongDual 𝕜 X) (x : X) :
    (c • f).smulRight x = c • f.smulRight x := by
  ext y; simp [smul_smul]

private lemma smulRight_add_right (f : StrongDual 𝕜 X) (x₁ x₂ : X) :
    f.smulRight (x₁ + x₂) = f.smulRight x₁ + f.smulRight x₂ := by
  ext y; simp [smul_add]

private lemma smulRight_smul_right (f : StrongDual 𝕜 X) (c : 𝕜) (x : X) :
    f.smulRight (c • x) = c • f.smulRight x := by
  ext y; simp [smul_smul, mul_comm]

private lemma inclusionInDoubleDual_injective :
    Function.Injective (NormedSpace.inclusionInDoubleDual 𝕜 X :
      X → StrongDual 𝕜 (StrongDual 𝕜 X)) := by
  intro x y hxy
  rw [← sub_eq_zero]
  by_contra hne
  have hbot : x - y ∉ (⊥ : ClosedSubmodule 𝕜 X) := by
    simpa [ClosedSubmodule.mem_bot] using hne
  obtain ⟨f, -, hf1⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hbot
  have h0 : NormedSpace.inclusionInDoubleDual 𝕜 X (x - y) f = 0 := by
    rw [map_sub, hxy, sub_self, zero_apply]
  simp only [NormedSpace.dual_def] at h0
  rw [h0] at hf1
  exact zero_ne_one hf1

private noncomputable def evalOne (f : StrongDual 𝕜 X) (hf0 : f ≠ 0) : X :=
  let u := Classical.choose (ContinuousLinearMap.exists_ne_zero hf0)
  (f u)⁻¹ • u

private lemma evalOne_apply (f : StrongDual 𝕜 X) (hf0 : f ≠ 0) :
    f (evalOne f hf0) = 1 := by
  have hu : f (Classical.choose (ContinuousLinearMap.exists_ne_zero hf0)) ≠ 0 :=
    Classical.choose_spec (ContinuousLinearMap.exists_ne_zero hf0)
  simp [evalOne, map_smul, smul_eq_mul, inv_mul_cancel₀ hu]

private noncomputable def kappaSuccEquiv (𝒩 : Set (ClosedSubmodule 𝕜 X)) :
    (BanachNest.succSubspace 𝒩 ⊥).toSubmodule ≃ₗ[𝕜] kappaSuccSubspace 𝒩 :=
  let κ_sub : (BanachNest.succSubspace 𝒩 ⊥).toSubmodule →ₗ[𝕜] kappaSuccSubspace 𝒩 :=
    { toFun := fun v ↦
        ⟨NormedSpace.inclusionInDoubleDual 𝕜 X v.1,
          mem_kappaSuccSubspace_iff.mpr ⟨v.1, v.2, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c v ↦ Subtype.ext (map_smul _ _ _) }
  LinearEquiv.ofBijective κ_sub
    ⟨fun u v h ↦ Subtype.ext (inclusionInDoubleDual_injective (congrArg Subtype.val h)),
      fun ξ ↦ by
        obtain ⟨x, hx, hxeq⟩ := mem_kappaSuccSubspace_iff.mp ξ.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxeq⟩⟩

end PrecompAndSmulRight

private noncomputable def dualOne (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : X) (hx0 : x ≠ 0) : StrongDual 𝕜 X :=
  Classical.choose <|
    BanachNest.exists_mem_dualAnnihilator_apply_eq_one
      (N := (⊥ : ClosedSubmodule 𝕜 X)) (by simpa [ClosedSubmodule.mem_bot] using hx0)

private lemma dualOne_apply (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : X) (hx0 : x ≠ 0) : dualOne 𝕜 x hx0 x = 1 :=
  (Classical.choose_spec <|
    BanachNest.exists_mem_dualAnnihilator_apply_eq_one
      (N := (⊥ : ClosedSubmodule 𝕜 X)) (by simpa [ClosedSubmodule.mem_bot] using hx0)).2

private lemma dualOne_ne_zero (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : X) (hx0 : x ≠ 0) : dualOne 𝕜 x hx0 ≠ 0 := by
  intro h0
  have h1 := dualOne_apply 𝕜 x hx0
  simp [h0] at h1

section PrecompDelta

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)} (h𝒩 : BanachNest.IsNest 𝒩)
variable (δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩)

private noncomputable def precompAlg (u : BanachNest.nestAlgebra 𝒩) :
    StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
  ContinuousLinearMap.precomp 𝕜 (δ u : X →L[𝕜] X)

private noncomputable def precompDelta
    (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (f : StrongDual 𝕜 X) :
    StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
  precompAlg δ ⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩

private lemma precompAlg_add (u v : BanachNest.nestAlgebra 𝒩) :
    precompAlg δ (u + v) = precompAlg δ u + precompAlg δ v := by
  simp only [precompAlg, map_add]; exact precomp_add _ _

private lemma precompAlg_smul (c : 𝕜) (u : BanachNest.nestAlgebra 𝒩) :
    precompAlg δ (c • u) = c • precompAlg δ u := by
  simp only [precompAlg, map_smul]; exact precomp_smul _ _

private lemma precompAlg_zero : precompAlg δ 0 = 0 := by
  simp only [precompAlg, map_zero]; exact precomp_zero

private lemma precompDelta_add_left (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥)
    (f₁ f₂ : StrongDual 𝕜 X) :
    precompDelta h𝒩 δ x hx (f₁ + f₂) =
      precompDelta h𝒩 δ x hx f₁ + precompDelta h𝒩 δ x hx f₂ := by
  have h1 : (⟨(f₁ + f₂).smulRight x,
      smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx (f₁ + f₂)⟩ :
        BanachNest.nestAlgebra 𝒩) =
      ⟨f₁.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f₁⟩ +
      ⟨f₂.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f₂⟩ :=
    Subtype.ext (smulRight_add_left f₁ f₂ x)
  exact (congrArg (precompAlg δ) h1).trans (precompAlg_add δ _ _)

private lemma precompDelta_smul_left (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥)
    (c : 𝕜) (f : StrongDual 𝕜 X) :
    precompDelta h𝒩 δ x hx (c • f) = c • precompDelta h𝒩 δ x hx f := by
  have h1 : (⟨(c • f).smulRight x,
      smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx (c • f)⟩ :
        BanachNest.nestAlgebra 𝒩) =
      c • ⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ :=
    Subtype.ext (smulRight_smul_left c f x)
  exact (congrArg (precompAlg δ) h1).trans (precompAlg_smul δ _ _)

private lemma precompDelta_zero_left (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) :
    precompDelta h𝒩 δ x hx 0 = 0 := by
  have h1 : (⟨(0 : StrongDual 𝕜 X).smulRight x,
      smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx 0⟩ : BanachNest.nestAlgebra 𝒩) = 0 :=
    Subtype.ext (by simp)
  exact (congrArg (precompAlg δ) h1).trans (precompAlg_zero δ)

private lemma precompDelta_add_right {x₁ x₂ : X}
    (hx₁ : x₁ ∈ BanachNest.succSubspace 𝒩 ⊥) (hx₂ : x₂ ∈ BanachNest.succSubspace 𝒩 ⊥)
    (f : StrongDual 𝕜 X) :
    precompDelta h𝒩 δ (x₁ + x₂) (add_mem hx₁ hx₂) f =
      precompDelta h𝒩 δ x₁ hx₁ f + precompDelta h𝒩 δ x₂ hx₂ f := by
  have h1 : (⟨f.smulRight (x₁ + x₂),
      smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 (add_mem hx₁ hx₂) f⟩ :
        BanachNest.nestAlgebra 𝒩) =
      ⟨f.smulRight x₁, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx₁ f⟩ +
      ⟨f.smulRight x₂, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx₂ f⟩ :=
    Subtype.ext (smulRight_add_right f x₁ x₂)
  exact (congrArg (precompAlg δ) h1).trans (precompAlg_add δ _ _)

private lemma precompDelta_smul_right (c : 𝕜) {x : X}
    (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (f : StrongDual 𝕜 X) :
    precompDelta h𝒩 δ (c • x) ((BanachNest.succSubspace 𝒩 ⊥).smul_mem c hx) f =
      c • precompDelta h𝒩 δ x hx f := by
  have h1 : (⟨f.smulRight (c • x),
      smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩
        ((BanachNest.succSubspace 𝒩 ⊥).smul_mem c hx) f⟩ : BanachNest.nestAlgebra 𝒩) =
      c • ⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ :=
    Subtype.ext (smulRight_smul_right f c x)
  exact (congrArg (precompAlg δ) h1).trans (precompAlg_smul δ _ _)

private lemma precompDelta_zero_right
    (hx : (0 : X) ∈ BanachNest.succSubspace 𝒩 ⊥) (f : StrongDual 𝕜 X) :
    precompDelta h𝒩 δ 0 hx f = 0 := by
  have h1 : (⟨f.smulRight 0,
      smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ : BanachNest.nestAlgebra 𝒩) = 0 :=
    Subtype.ext (by simp)
  exact (congrArg (precompAlg δ) h1).trans (precompAlg_zero δ)

end PrecompDelta

end InternalHelpers

/-! ### Part (1) of Lemma 2.3 -/

section Part1

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

private noncomputable def preOp (T : X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
  ContinuousLinearMap.precomp 𝕜 T

private lemma preOp_smulRight (x : X) (f : StrongDual 𝕜 X) :
    preOp (f.smulRight x) = (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight f :=
  BanachNest.precomp_smulRight x f

/-- For any `f : StrongDual 𝕜 X` and `x ∈ BanachNest.succSubspace 𝒩 ⊥`, the adjoint
`ContinuousLinearMap.precomp 𝕜 (δ ⟨f.smulRight x, ...⟩ : X →L[𝕜] X)` sends
`ker (NormedSpace.inclusionInDoubleDual 𝕜 X x)` into `Submodule.span 𝕜 {f}`. -/
theorem lemma_2_3_part1
    (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {f : StrongDual 𝕜 X} {x : X} (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥)
    {g : StrongDual 𝕜 X} (hg : NormedSpace.inclusionInDoubleDual 𝕜 X x g = 0) :
    (ContinuousLinearMap.precomp 𝕜
      (δ ⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ :
        X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) g ∈
      Submodule.span 𝕜 {f} := by
  change precompDelta h𝒩 δ x hx f g ∈ Submodule.span 𝕜 {f}
  by_cases hx0 : x = 0
  · subst hx0
    rw [precompDelta_zero_right, zero_apply]
    exact zero_mem _
  · by_cases hfx : f x = 0
    · by_cases hf0 : f = 0
      · subst hf0
        rw [precompDelta_zero_left, zero_apply]
        exact zero_mem _
      · have hxf := smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f
        let f₁ : StrongDual 𝕜 X := dualOne 𝕜 x hx0
        have hf₁x : f₁ x = 1 := dualOne_apply 𝕜 x hx0
        let N : X →L[𝕜] X := f.smulRight x
        let P₁ : X →L[𝕜] X := f₁.smulRight x
        let P₂ : X →L[𝕜] X := (f + f₁).smulRight x
        have hP₁mem : P₁ ∈ BanachNest.nestAlgebra 𝒩 :=
          smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f₁
        have hP₂mem : P₂ ∈ BanachNest.nestAlgebra 𝒩 :=
          smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx (f + f₁)
        have hP₂eq : P₂ = N + P₁ := smulRight_add_left f f₁ x
        have hP₁idem : IsIdempotentElem (⟨P₁, hP₁mem⟩ : BanachNest.nestAlgebra 𝒩) :=
          (isIdempotentElem_nestAlgebra_iff hP₁mem).mpr
            (BanachNest.isIdempotentElem_smulRight_of_apply_eq_one hf₁x)
        have hP₂idem : IsIdempotentElem (⟨P₂, hP₂mem⟩ : BanachNest.nestAlgebra 𝒩) :=
          (isIdempotentElem_nestAlgebra_iff hP₂mem).mpr
            (BanachNest.isIdempotentElem_smulRight_of_apply_eq_one (by simp [hfx, hf₁x]))
        have hNsq : (⟨N, hxf⟩ : BanachNest.nestAlgebra 𝒩) ^ 2 = 0 :=
          (sq_eq_zero_nestAlgebra_iff hxf).mpr
            (BanachNest.smulRight_sq_eq_zero_of_apply_eq_zero hfx)
        let D : X →L[𝕜] X := δ ⟨N, hxf⟩
        let D₁ : X →L[𝕜] X := δ ⟨P₁, hP₁mem⟩
        have hδP₁ : D₁ = D₁ * P₁ + P₁ * D₁ := congrArg Subtype.val (hidem _ hP₁idem)
        have hδN : D * N + N * D = 0 := congrArg Subtype.val (hnil _ hNsq)
        have hδP₂ : D + D₁ = (D + D₁) * (N + P₁) + (N + P₁) * (D + D₁) := by
          have h1 := congrArg Subtype.val (hidem ⟨P₂, hP₂mem⟩ hP₂idem)
          have hP₂' : (⟨P₂, hP₂mem⟩ : BanachNest.nestAlgebra 𝒩) = ⟨N, hxf⟩ + ⟨P₁, hP₁mem⟩ :=
            Subtype.ext hP₂eq
          rw [hP₂', map_add] at h1
          simpa [D, D₁, hP₂eq] using h1
        have hD_eq : D = D * P₁ + P₁ * D + D₁ * N + N * D₁ := by
          have hexp : (D + D₁) * (N + P₁) + (N + P₁) * (D + D₁) =
              (D * N + N * D) + (D₁ * P₁ + P₁ * D₁) +
                (D * P₁ + P₁ * D + D₁ * N + N * D₁) := by
            simp only [add_mul, mul_add]; abel
          rw [hexp, hδN, zero_add, ← hδP₁, add_comm D₁] at hδP₂
          exact add_right_cancel hδP₂
        have hNg : preOp N g = 0 := by simp [N, preOp_smulRight, hg]
        have hP₁g : preOp P₁ g = 0 := by simp [P₁, preOp_smulRight, hg]
        have hκDg : NormedSpace.inclusionInDoubleDual 𝕜 X x (preOp D g) = 0 := by
          have hpre := congrArg (fun T ↦ preOp T g) hδN
          simp only [preOp, precomp_add, precomp_mul, precomp_zero, add_apply, zero_apply,
            mul_apply_eq_comp] at hpre
          change preOp N (preOp D g) + preOp D (preOp N g) = 0 at hpre
          rw [hNg, map_zero, add_zero] at hpre
          simp only [N, preOp_smulRight, smulRight_apply] at hpre
          exact (smul_eq_zero.mp hpre).resolve_right hf0
        have hfin : precompDelta h𝒩 δ x hx f g =
            (NormedSpace.inclusionInDoubleDual 𝕜 X x (preOp D₁ g)) • f := by
          have hpre := congrArg (fun T ↦ preOp T g) hD_eq
          simp only [preOp, precomp_add, precomp_mul, add_apply, mul_apply_eq_comp] at hpre
          change preOp D g = preOp P₁ (preOp D g) + preOp D (preOp P₁ g) +
            preOp N (preOp D₁ g) + preOp D₁ (preOp N g) at hpre
          rw [hP₁g, hNg, map_zero, map_zero, add_zero, add_zero] at hpre
          simp only [P₁, N, preOp_smulRight, smulRight_apply, hκDg, zero_smul, zero_add] at hpre
          exact hpre
        rw [hfin]
        exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · let c : 𝕜 := (f x)⁻¹
      let P : X →L[𝕜] X := (c • f).smulRight x
      have hPmem : P ∈ BanachNest.nestAlgebra 𝒩 :=
        smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx (c • f)
      have hPidem : IsIdempotentElem (⟨P, hPmem⟩ : BanachNest.nestAlgebra 𝒩) :=
        (isIdempotentElem_nestAlgebra_iff hPmem).mpr
          (BanachNest.isIdempotentElem_smulRight_of_apply_eq_one
            (by simp [c, inv_mul_cancel₀ hfx]))
      let DP : X →L[𝕜] X := δ ⟨P, hPmem⟩
      have hδP : DP = DP * P + P * DP := congrArg Subtype.val (hidem ⟨P, hPmem⟩ hPidem)
      have hPg : preOp P g = 0 := by simp [P, preOp_smulRight, hg]
      have hDPg : preOp DP g = (NormedSpace.inclusionInDoubleDual 𝕜 X x (preOp DP g) * c) • f := by
        have hpre := congrArg (fun T ↦ preOp T g) hδP
        simp only [preOp, precomp_add, precomp_mul, add_apply, mul_apply_eq_comp] at hpre
        change preOp DP g = preOp P (preOp DP g) + preOp DP (preOp P g) at hpre
        rw [hPg, map_zero, add_zero] at hpre
        simp only [P, preOp_smulRight, smulRight_apply, smul_smul] at hpre
        exact hpre
      have hfxP : f.smulRight x = f x • P := by
        simp only [P, c, smulRight_smul_left, smul_smul, mul_inv_cancel₀ hfx, one_smul]
      have hD_eq : precompDelta h𝒩 δ x hx f = f x • preOp DP := by
        have h1 : (⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ :
            BanachNest.nestAlgebra 𝒩) = f x • ⟨P, hPmem⟩ := Subtype.ext hfxP
        exact (congrArg (precompAlg δ) h1).trans (precompAlg_smul δ _ _)
      rw [hD_eq, smul_apply, hDPg, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

end Part1

/-! ### Constructive Decomposition and Claims 1–3 of Lemma 2.3 -/

section Part2

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

section LocalBasic

variable (h𝒩 : BanachNest.IsNest 𝒩) (δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩)

private noncomputable def localB
    (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (hx0 : x ≠ 0) :
    StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X where
  toFun f := precompDelta h𝒩 δ x hx f (dualOne 𝕜 x hx0)
  map_add' f₁ f₂ := by rw [precompDelta_add_left, add_apply]
  map_smul' c f := by rw [precompDelta_smul_left, smul_apply, RingHom.id_apply]

private noncomputable def localPhi
    (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (hx0 : x ≠ 0)
    (f : StrongDual 𝕜 X) (hf0 : f ≠ 0) :
    StrongDual 𝕜 (StrongDual 𝕜 X) :=
  (ContinuousLinearMap.apply 𝕜 𝕜 (evalOne f hf0)).comp
    ((precompDelta h𝒩 δ x hx f).comp
      (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
        (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight (dualOne 𝕜 x hx0)))

private noncomputable def localPhiX
    (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (hx0 : x ≠ 0) :
    StrongDual 𝕜 (StrongDual 𝕜 X) :=
  localPhi h𝒩 δ x hx hx0 (dualOne 𝕜 x hx0) (dualOne_ne_zero 𝕜 x hx0)

end LocalBasic

private lemma precompDelta_eq_local
    (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {x : X} (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (hx0 : x ≠ 0)
    {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) :
    precompDelta h𝒩 δ x hx f =
      (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight (localB h𝒩 δ x hx hx0 f) +
        (localPhi h𝒩 δ x hx hx0 f hf0).smulRight f := by
  ext g y
  let h : StrongDual 𝕜 X := dualOne 𝕜 x hx0
  let z : StrongDual 𝕜 X := g - g x • h
  have hz : NormedSpace.inclusionInDoubleDual 𝕜 X x z = 0 := by
    simp [z, h, dualOne_apply 𝕜 x hx0]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (lemma_2_3_part1 (f := f) h𝒩 hidem hnil hx hz)
  have hc_eq : c = localPhi h𝒩 δ x hx hx0 f hf0 g := by
    have hval := DFunLike.congr_fun hc (evalOne f hf0)
    simp only [smul_apply, smul_eq_mul, evalOne_apply f hf0, mul_one] at hval
    rw [hval]; simp [localPhi, z, h, precompDelta, precompAlg]
  have hc' : precompDelta h𝒩 δ x hx f z = c • f := hc.symm
  have hpre : precompDelta h𝒩 δ x hx f g =
      (localPhi h𝒩 δ x hx hx0 f hf0 g) • f + g x • localB h𝒩 δ x hx hx0 f := by
    have hg_eq : g = z + g x • h := by simp [z]
    calc precompDelta h𝒩 δ x hx f g
        = precompDelta h𝒩 δ x hx f (z + g x • h) := by rw [← hg_eq]
      _ = precompDelta h𝒩 δ x hx f z + g x • precompDelta h𝒩 δ x hx f h := by
          rw [map_add, map_smul]
      _ = (localPhi h𝒩 δ x hx hx0 f hf0 g) • f + g x • localB h𝒩 δ x hx hx0 f := by
          rw [hc', hc_eq]; rfl
  simpa [add_comm] using DFunLike.congr_fun hpre y

private lemma localPhi_eq_of_ne_zero
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {x : X} (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (hx0 : x ≠ 0)
    {f₁ f₂ : StrongDual 𝕜 X} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    localPhi h𝒩 δ x hx hx0 f₁ hf₁ = localPhi h𝒩 δ x hx hx0 f₂ hf₂ := by
  have hindep : ∀ {u v : StrongDual 𝕜 X} (hu : u ≠ 0) (hv : v ≠ 0),
      v ∉ Submodule.span 𝕜 {u} →
      localPhi h𝒩 δ x hx hx0 u hu = localPhi h𝒩 δ x hx hx0 v hv := by
    intro u v hu hv hvu
    have huv : u + v ≠ 0 := fun h0 ↦ hvu <| Submodule.mem_span_singleton.mpr
      ⟨-1, by simpa using (eq_neg_of_add_eq_zero_right h0).symm⟩
    have hadd := precompDelta_add_left h𝒩 δ x hx u v
    rw [precompDelta_eq_local h𝒩 hidem hnil hx hx0 huv,
      precompDelta_eq_local h𝒩 hidem hnil hx hx0 hu,
      precompDelta_eq_local h𝒩 hidem hnil hx hx0 hv,
      map_add, smulRight_add_right, smulRight_add_right] at hadd
    have hzero :
        (localPhi h𝒩 δ x hx hx0 (u + v) huv - localPhi h𝒩 δ x hx hx0 u hu).smulRight u +
        (localPhi h𝒩 δ x hx hx0 (u + v) huv - localPhi h𝒩 δ x hx hx0 v hv).smulRight v = 0 := by
      simp only [smulRight_sub_left]
      have hsub := sub_eq_zero.mpr hadd
      rw [← hsub]; abel
    obtain ⟨hleft, hright⟩ := eq_zero_of_smulRight_add_smulRight_left hu hvu hzero
    rw [sub_eq_zero] at hleft hright
    exact hleft.symm.trans hright
  by_cases hdep : f₂ ∈ Submodule.span 𝕜 {f₁}
  · obtain ⟨f₃, hf₃not⟩ := exists_dual_not_mem_span_singleton hdim f₁
    have hf₃ : f₃ ≠ 0 := fun h0 ↦ hf₃not (h0 ▸ zero_mem _)
    have hf₃not₂ : f₃ ∉ Submodule.span 𝕜 {f₂} := fun hmem ↦
      hf₃not ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hdep)) hmem)
    exact (hindep hf₁ hf₃ hf₃not).trans (hindep hf₂ hf₃ hf₃not₂).symm
  · exact hindep hf₁ hf₂ hdep

private lemma precompDelta_eq_localPhiX
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {x : X} (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (hx0 : x ≠ 0)
    (f : StrongDual 𝕜 X) :
    precompDelta h𝒩 δ x hx f =
      (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight (localB h𝒩 δ x hx hx0 f) +
        (localPhiX h𝒩 δ x hx hx0).smulRight f := by
  by_cases hf : f = 0
  · subst hf
    rw [precompDelta_zero_left, map_zero, smulRight_zero, smulRight_zero, add_zero]
  · rw [localPhiX, ← localPhi_eq_of_ne_zero h𝒩 hdim hidem hnil hx hx0 hf
      (dualOne_ne_zero 𝕜 x hx0)]
    exact precompDelta_eq_local h𝒩 hidem hnil hx hx0 hf

/-- For every nonzero `x ∈ BanachNest.succSubspace 𝒩 ⊥`, there exist a linear map
`Bx : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X` and a bidual functional
`Φx : StrongDual 𝕜 (StrongDual 𝕜 X)` (depending only on `x`) such that
`precomp 𝕜 (δ ⟨f.smulRight x, ...⟩) = (inclusionInDoubleDual 𝕜 X x).smulRight (Bx f) +`
`Φx.smulRight f` for all `f : StrongDual 𝕜 X`. -/
theorem lemma_2_3_claim1
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {x : X} (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (hx0 : x ≠ 0) :
    ∃ (Bx : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X)
      (Φx : StrongDual 𝕜 (StrongDual 𝕜 X)),
      ∀ f : StrongDual 𝕜 X,
        (ContinuousLinearMap.precomp 𝕜
          (δ ⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ :
            X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
          (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight (Bx f) +
            Φx.smulRight f :=
  ⟨localB h𝒩 δ x hx hx0, localPhiX h𝒩 δ x hx hx0,
    precompDelta_eq_localPhiX h𝒩 hdim hidem hnil hx hx0⟩

private lemma localB_sub_eq_smul
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {x₁ x₀ : X} (hx₁ : x₁ ∈ BanachNest.succSubspace 𝒩 ⊥) (hx₁0 : x₁ ≠ 0)
    (hx₀ : x₀ ∈ BanachNest.succSubspace 𝒩 ⊥) (hx₀0 : x₀ ≠ 0) :
    ∃ b : 𝕜, ∀ f : StrongDual 𝕜 X,
      localB h𝒩 δ x₁ hx₁ hx₁0 f - localB h𝒩 δ x₀ hx₀ hx₀0 f = b • f := by
  by_cases hdep : x₀ ∈ Submodule.span 𝕜 {x₁}
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdep
    refine ⟨-(localPhiX h𝒩 δ x₁ hx₁ hx₁0 (c • dualOne 𝕜 x₀ hx₀0)), fun f ↦ ?_⟩
    have hsm : precompDelta h𝒩 δ x₀ hx₀ f = c • precompDelta h𝒩 δ x₁ hx₁ f := by
      have h0 : precompDelta h𝒩 δ x₀ hx₀ f =
          precompDelta h𝒩 δ (c • x₁) ((BanachNest.succSubspace 𝒩 ⊥).smul_mem c hx₁) f := by
        subst hc; rfl
      rw [h0, precompDelta_smul_right]
    have hBf : localB h𝒩 δ x₀ hx₀ hx₀0 f =
        precompDelta h𝒩 δ x₁ hx₁ f (c • dualOne 𝕜 x₀ hx₀0) := by
      change precompDelta h𝒩 δ x₀ hx₀ f (dualOne 𝕜 x₀ hx₀0) = _
      rw [hsm, smul_apply, map_smul]
    rw [hBf, precompDelta_eq_localPhiX h𝒩 hdim hidem hnil hx₁ hx₁0 f,
      add_apply, smulRight_apply, smulRight_apply]
    have hκ : NormedSpace.inclusionInDoubleDual 𝕜 X x₁ (c • dualOne 𝕜 x₀ hx₀0) = 1 := by
      simp only [NormedSpace.dual_def, smul_apply, smul_eq_mul]
      calc c * dualOne 𝕜 x₀ hx₀0 x₁ = dualOne 𝕜 x₀ hx₀0 (c • x₁) := by
            rw [map_smul, smul_eq_mul]
        _ = dualOne 𝕜 x₀ hx₀0 x₀ := by rw [hc]
        _ = 1 := dualOne_apply 𝕜 x₀ hx₀0
    rw [hκ, one_smul, neg_smul]; abel
  · obtain ⟨h₁, h₂, h11, h12, h21, h22⟩ := exists_dual_eq_one_eq_zero hx₁0 hdep
    have hx₁₀ : x₁ + x₀ ∈ BanachNest.succSubspace 𝒩 ⊥ := add_mem hx₁ hx₀
    have hx₁₀0 : x₁ + x₀ ≠ 0 := fun h0 ↦ hdep <| Submodule.mem_span_singleton.mpr
      ⟨-1, by simpa using (eq_neg_of_add_eq_zero_right h0).symm⟩
    refine ⟨localPhiX h𝒩 δ (x₁ + x₀) hx₁₀ hx₁₀0 (h₁ - h₂) -
        localPhiX h𝒩 δ x₁ hx₁ hx₁0 (h₁ - h₂) - localPhiX h𝒩 δ x₀ hx₀ hx₀0 (h₁ - h₂),
      fun f ↦ ?_⟩
    have hpre := congrArg (fun T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X ↦ T (h₁ - h₂))
      (precompDelta_add_right h𝒩 δ hx₁ hx₀ f)
    rw [add_apply,
      precompDelta_eq_localPhiX h𝒩 hdim hidem hnil hx₁₀ hx₁₀0 f,
      precompDelta_eq_localPhiX h𝒩 hdim hidem hnil hx₁ hx₁0 f,
      precompDelta_eq_localPhiX h𝒩 hdim hidem hnil hx₀ hx₀0 f] at hpre
    simp only [add_apply, smulRight_apply, NormedSpace.dual_def, sub_apply, map_add,
      h11, h12, h21, h22, sub_zero, zero_sub, add_neg_cancel, zero_smul, zero_add,
      one_smul, neg_one_smul] at hpre
    simp only [sub_smul]
    have hsub := sub_eq_zero.mpr hpre.symm
    rw [← sub_eq_zero, ← hsub]; abel

section GluedC

variable (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
variable {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
variable (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
variable (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
variable {x₀ : X} (hx₀ : x₀ ∈ BanachNest.succSubspace 𝒩 ⊥) (hx₀0 : x₀ ≠ 0)

private noncomputable def gluedCFun (x : X) : StrongDual 𝕜 (StrongDual 𝕜 X) := by
  classical
  exact if hx : x ∈ BanachNest.succSubspace 𝒩 ⊥ then
    if hx0 : x = 0 then 0
    else
      let b := Classical.choose (localB_sub_eq_smul h𝒩 hdim hidem hnil hx hx0 hx₀ hx₀0)
      b • NormedSpace.inclusionInDoubleDual 𝕜 X x + localPhiX h𝒩 δ x hx hx0
  else 0

private lemma gluedCFun_spec {x : X} (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥)
    (f : StrongDual 𝕜 X) :
    precompDelta h𝒩 δ x hx f =
      (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight (localB h𝒩 δ x₀ hx₀ hx₀0 f) +
        (gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 x).smulRight f := by
  by_cases hx0 : x = 0
  · subst hx0
    have hc0 : gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 0 = 0 := by simp [gluedCFun]
    rw [precompDelta_zero_right, hc0, map_zero, zero_smulRight, zero_smulRight, add_zero]
  · classical
    have hcval : gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 x =
        Classical.choose (localB_sub_eq_smul h𝒩 hdim hidem hnil hx hx0 hx₀ hx₀0) •
          NormedSpace.inclusionInDoubleDual 𝕜 X x + localPhiX h𝒩 δ x hx hx0 := by
      simp [gluedCFun, hx, hx0]
    have hb := Classical.choose_spec
      (localB_sub_eq_smul h𝒩 hdim hidem hnil hx hx0 hx₀ hx₀0) f
    have hBf : localB h𝒩 δ x hx hx0 f =
        localB h𝒩 δ x₀ hx₀ hx₀0 f +
          Classical.choose (localB_sub_eq_smul h𝒩 hdim hidem hnil hx hx0 hx₀ hx₀0) • f := by
      rw [← hb]; abel
    rw [precompDelta_eq_localPhiX h𝒩 hdim hidem hnil hx hx0 f, hBf, hcval,
      smulRight_add_right, smulRight_add_left, smulRight_smul_right, smulRight_smul_left]
    abel

private lemma gluedCFun_add {x₁ x₂ : X} (hx₁ : x₁ ∈ BanachNest.succSubspace 𝒩 ⊥)
    (hx₂ : x₂ ∈ BanachNest.succSubspace 𝒩 ⊥) :
    gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 (x₁ + x₂) =
      gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 x₁ +
        gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 x₂ := by
  let f_star : StrongDual 𝕜 X := dualOne 𝕜 x₀ hx₀0
  have hpre := precompDelta_add_right h𝒩 δ hx₁ hx₂ f_star
  rw [gluedCFun_spec h𝒩 hdim hidem hnil hx₀ hx₀0 (add_mem hx₁ hx₂) f_star,
    gluedCFun_spec h𝒩 hdim hidem hnil hx₀ hx₀0 hx₁ f_star,
    gluedCFun_spec h𝒩 hdim hidem hnil hx₀ hx₀0 hx₂ f_star,
    map_add, smulRight_add_left] at hpre
  have hsm_eq : (gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 (x₁ + x₂) -
      (gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 x₁ +
        gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 x₂)).smulRight f_star = 0 := by
    rw [smulRight_sub_left, smulRight_add_left]
    have hsub := sub_eq_zero.mpr hpre
    rw [← hsub]; abel
  exact sub_eq_zero.mp
    ((BanachNest.smulRight_eq_zero_iff.mp hsm_eq).resolve_left (dualOne_ne_zero 𝕜 x₀ hx₀0))

private lemma gluedCFun_smul (a : 𝕜) {x : X} (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) :
    gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 (a • x) =
      a • gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 x := by
  let f_star : StrongDual 𝕜 X := dualOne 𝕜 x₀ hx₀0
  have hpre := precompDelta_smul_right h𝒩 δ a hx f_star
  rw [gluedCFun_spec h𝒩 hdim hidem hnil hx₀ hx₀0
      ((BanachNest.succSubspace 𝒩 ⊥).smul_mem a hx) f_star,
    gluedCFun_spec h𝒩 hdim hidem hnil hx₀ hx₀0 hx f_star,
    map_smul, smul_add, smulRight_smul_left] at hpre
  have hsm_eq : (gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 (a • x) -
      a • gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 x).smulRight f_star = 0 := by
    rw [smulRight_sub_left, smulRight_smul_left]
    have hsub := sub_eq_zero.mpr hpre
    rw [← hsub]; abel
  exact sub_eq_zero.mp
    ((BanachNest.smulRight_eq_zero_iff.mp hsm_eq).resolve_left (dualOne_ne_zero 𝕜 x₀ hx₀0))

end GluedC

/-- There exist linear maps `B : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X` and
`C : kappaSuccSubspace 𝒩 →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)` representing
`precomp 𝕜 (δ ⟨f.smulRight x, ...⟩)` as `(inclusionInDoubleDual 𝕜 X x).smulRight (B f) +`
`(C ⟨inclusionInDoubleDual 𝕜 X x, ...⟩).smulRight f` for all `x ∈ BanachNest.succSubspace 𝒩 ⊥`
and `f : StrongDual 𝕜 X`. -/
theorem lemma_2_3_claim2
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ ≠ ⊥) :
    ∃ (B : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X)
      (C : kappaSuccSubspace 𝒩 →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)),
      ∀ (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (f : StrongDual 𝕜 X),
        (ContinuousLinearMap.precomp 𝕜
          (δ ⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ :
            X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
          (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight (B f) +
            (C ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x,
              mem_kappaSuccSubspace_iff.mpr ⟨x, hx, rfl⟩⟩).smulRight f := by
  have hne : ∃ x₀ ∈ BanachNest.succSubspace 𝒩 ⊥, x₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hsucc (le_bot_iff.mp fun x hx ↦ ClosedSubmodule.mem_bot.mpr (hnone x hx))
  obtain ⟨x₀, hx₀, hx₀0⟩ := hne
  let cLin : (BanachNest.succSubspace 𝒩 ⊥).toSubmodule →ₗ[𝕜]
      StrongDual 𝕜 (StrongDual 𝕜 X) :=
    { toFun := fun v ↦ gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 v.1
      map_add' := fun u v ↦ gluedCFun_add h𝒩 hdim hidem hnil hx₀ hx₀0 u.2 v.2
      map_smul' := fun a v ↦ gluedCFun_smul h𝒩 hdim hidem hnil hx₀ hx₀0 a v.2 }
  let e := kappaSuccEquiv (𝕜 := 𝕜) (X := X) 𝒩
  let C : kappaSuccSubspace 𝒩 →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    cLin.comp e.symm.toLinearMap
  refine ⟨localB h𝒩 δ x₀ hx₀ hx₀0, C, fun x hx f ↦ ?_⟩
  have he : e ⟨x, (ClosedSubmodule.mem_toSubmodule_iff _ _).mpr hx⟩ =
      ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x,
        mem_kappaSuccSubspace_iff.mpr ⟨x, hx, rfl⟩⟩ := rfl
  have hC : C ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x,
      mem_kappaSuccSubspace_iff.mpr ⟨x, hx, rfl⟩⟩ =
      gluedCFun h𝒩 hdim hidem hnil hx₀ hx₀0 x := by
    change cLin (e.symm ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x,
      mem_kappaSuccSubspace_iff.mpr ⟨x, hx, rfl⟩⟩) = _
    rw [← he, e.symm_apply_apply]; rfl
  rw [hC]
  exact gluedCFun_spec h𝒩 hdim hidem hnil hx₀ hx₀0 hx f

/-- For any linear maps `B : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X` and
`C : kappaSuccSubspace 𝒩 →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)` satisfying the adjoint
representation of Lemma 2.3(2), the pairing identity
`(NormedSpace.inclusionInDoubleDual 𝕜 X x) (B f) +`
`C ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x, ...⟩ f = 0` holds for all
`x ∈ BanachNest.succSubspace 𝒩 ⊥` and `f : StrongDual 𝕜 X`. -/
theorem lemma_2_3_claim3
    (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (B : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X)
    (C : kappaSuccSubspace 𝒩 →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X))
    (hBC : ∀ (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (f : StrongDual 𝕜 X),
      (ContinuousLinearMap.precomp 𝕜
        (δ ⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ :
          X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
        (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight (B f) +
          (C ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x,
            mem_kappaSuccSubspace_iff.mpr ⟨x, hx, rfl⟩⟩).smulRight f) :
    ∀ (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (f : StrongDual 𝕜 X),
      (NormedSpace.inclusionInDoubleDual 𝕜 X x) (B f) +
        C ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x,
          mem_kappaSuccSubspace_iff.mpr ⟨x, hx, rfl⟩⟩ f = 0 := by
  intro x hx f
  by_cases hx0 : x = 0
  · subst hx0
    have hsub0 : (⟨NormedSpace.inclusionInDoubleDual 𝕜 X (0 : X),
        mem_kappaSuccSubspace_iff.mpr ⟨0, hx, rfl⟩⟩ : kappaSuccSubspace 𝒩) = 0 :=
      Subtype.ext (map_zero _)
    rw [hsub0]; simp
  · by_cases hf0 : f = 0
    · subst hf0; simp
    · have hκne : NormedSpace.inclusionInDoubleDual 𝕜 X x ≠ 0 := fun h0 ↦
        hx0 (inclusionInDoubleDual_injective (h0.trans (map_zero _).symm))
      have hsr_ne : (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight f ≠ 0 := by
        intro h0
        rcases BanachNest.smulRight_eq_zero_iff.mp h0 with rfl | hκ0
        · exact hf0 rfl
        · exact hκne hκ0
      have hxf := smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f
      let D : X →L[𝕜] X := δ ⟨f.smulRight x, hxf⟩
      by_cases hfx : f x = 0
      · have hNsq : (⟨f.smulRight x, hxf⟩ : BanachNest.nestAlgebra 𝒩) ^ 2 = 0 :=
          (sq_eq_zero_nestAlgebra_iff hxf).mpr
            (BanachNest.smulRight_sq_eq_zero_of_apply_eq_zero hfx)
        have hδN : D * f.smulRight x + f.smulRight x * D = 0 :=
          congrArg Subtype.val (hnil _ hNsq)
        have hpre := congrArg
          (fun T ↦ (ContinuousLinearMap.precomp 𝕜 T :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)) hδN
        rw [precomp_add, precomp_mul, precomp_mul, precomp_zero,
          BanachNest.precomp_smulRight, hBC x hx f] at hpre
        simp only [mul_add, add_mul, BanachNest.smulRight_mul_smulRight] at hpre
        have hκf : NormedSpace.inclusionInDoubleDual 𝕜 X x f = 0 := by
          simpa [NormedSpace.dual_def] using hfx
        rw [hκf, zero_smul, add_zero, zero_smul, zero_add, ← add_smul] at hpre
        exact (smul_eq_zero.mp hpre).resolve_right hsr_ne
      · let c : 𝕜 := (f x)⁻¹
        let P : X →L[𝕜] X := (c • f).smulRight x
        have hPmem : P ∈ BanachNest.nestAlgebra 𝒩 :=
          smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx (c • f)
        let PP : BanachNest.nestAlgebra 𝒩 := ⟨P, hPmem⟩
        have hPidem : IsIdempotentElem PP :=
          (isIdempotentElem_nestAlgebra_iff hPmem).mpr
            (BanachNest.isIdempotentElem_smulRight_of_apply_eq_one
              (by simp [c, inv_mul_cancel₀ hfx]))
        have hPmul : PP * δ PP * PP = 0 := by
          have hl := congrArg (fun u ↦ PP * u) (hidem PP hPidem)
          rw [mul_add, ← mul_assoc PP PP (δ PP), hPidem.eq] at hl
          have hl' : PP * δ PP * PP + PP * δ PP = 0 + PP * δ PP := by
            rw [zero_add, mul_assoc PP (δ PP) PP]; exact hl.symm
          exact add_right_cancel hl'
        have hPmul_val : P * (δ PP : X →L[𝕜] X) * P = 0 := congrArg Subtype.val hPmul
        have hfxP : f.smulRight x = f x • P := by
          simp only [P, c, smulRight_smul_left, smul_smul, mul_inv_cancel₀ hfx, one_smul]
        have hD_eq : D = f x • (δ PP : X →L[𝕜] X) := by
          have h1 : (⟨f.smulRight x, hxf⟩ : BanachNest.nestAlgebra 𝒩) = f x • PP :=
            Subtype.ext hfxP
          change (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) = f x • (δ PP : X →L[𝕜] X)
          rw [h1, map_smul]; rfl
        have htrip : f.smulRight x * D * f.smulRight x = 0 := by
          rw [hfxP, hD_eq]
          simp only [smul_mul_assoc, mul_smul_comm, hPmul_val, smul_zero]
        have hpre := congrArg
          (fun T ↦ (ContinuousLinearMap.precomp 𝕜 T :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)) htrip
        rw [precomp_mul, precomp_mul, precomp_zero,
          BanachNest.precomp_smulRight, hBC x hx f] at hpre
        simp only [mul_add, add_mul, mul_smul_comm, BanachNest.smulRight_mul_smulRight,
          smul_smul] at hpre
        rw [← add_smul] at hpre
        have hcoeff := (smul_eq_zero.mp hpre).resolve_right hsr_ne
        have hκf : NormedSpace.inclusionInDoubleDual 𝕜 X x f ≠ 0 := by
          simpa [NormedSpace.dual_def] using hfx
        have hcomb : NormedSpace.inclusionInDoubleDual 𝕜 X x f *
            (NormedSpace.inclusionInDoubleDual 𝕜 X x (B f) +
              C ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x,
                mem_kappaSuccSubspace_iff.mpr ⟨x, hx, rfl⟩⟩ f) = 0 := by
          linear_combination hcoeff
        exact (mul_eq_zero.mp hcomb).resolve_left hκf

end Part2

/-! ### Combined Statement of Lemma 2.3 -/

section Combined

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

/-- **Lower-gap characterization** (`main.tex:363-462`): for a nest `𝒩` on a Banach space `X`
of rank at least `2` with `BanachNest.succSubspace 𝒩 ⊥ ≠ ⊥` and a linear map
`δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩` satisfying the idempotent and
square-zero identities:
(1) `precomp 𝕜 (δ ⟨f.smulRight x, ...⟩)` maps `ker (inclusionInDoubleDual 𝕜 X x)` into
`Submodule.span 𝕜 {f}` for all `f : StrongDual 𝕜 X` and `x ∈ succSubspace 𝒩 ⊥`;
(2) there exist linear maps `B : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X` and
`C : kappaSuccSubspace 𝒩 →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)` such that
`precomp 𝕜 (δ ⟨f.smulRight x, ...⟩) = (inclusionInDoubleDual 𝕜 X x).smulRight (B f) +`
`(C ⟨inclusionInDoubleDual 𝕜 X x, ...⟩).smulRight f` and
`inclusionInDoubleDual 𝕜 X x (B f) + C ⟨inclusionInDoubleDual 𝕜 X x, ...⟩ f = 0` for all
`x ∈ succSubspace 𝒩 ⊥` and `f : StrongDual 𝕜 X`. -/
theorem lemma_2_3
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ ≠ ⊥) :
    (∀ (f : StrongDual 𝕜 X) {x : X} (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥)
      {g : StrongDual 𝕜 X}, NormedSpace.inclusionInDoubleDual 𝕜 X x g = 0 →
      (ContinuousLinearMap.precomp 𝕜
        (δ ⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ :
          X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) g ∈
        Submodule.span 𝕜 {f}) ∧
    (∃ (B : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 X)
        (C : kappaSuccSubspace 𝒩 →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)),
      ∀ (x : X) (hx : x ∈ BanachNest.succSubspace 𝒩 ⊥) (f : StrongDual 𝕜 X),
        (ContinuousLinearMap.precomp 𝕜
          (δ ⟨f.smulRight x, smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx f⟩ :
            X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
          (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight (B f) +
            (C ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x,
              mem_kappaSuccSubspace_iff.mpr ⟨x, hx, rfl⟩⟩).smulRight f ∧
        (NormedSpace.inclusionInDoubleDual 𝕜 X x) (B f) +
          C ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x,
            mem_kappaSuccSubspace_iff.mpr ⟨x, hx, rfl⟩⟩ f = 0) := by
  refine ⟨fun f x hx g hg ↦ lemma_2_3_part1 h𝒩 hidem hnil hx hg, ?_⟩
  obtain ⟨B, C, hBC⟩ := lemma_2_3_claim2 h𝒩 hdim hidem hnil hsucc
  exact ⟨B, C, fun x hx f ↦ ⟨hBC x hx f, lemma_2_3_claim3 h𝒩 hidem hnil B C hBC x hx f⟩⟩

end Combined

end Papers.arxiv_1311_5276
