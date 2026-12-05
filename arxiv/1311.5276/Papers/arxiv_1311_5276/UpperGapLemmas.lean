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
# Upper-Gap Rank-One Structure: Lemma 2.2 (`arXiv:1311.5276v1`)

This module formalizes Lemma 2.2 (`main.tex:210-361`) from Yanfang Zhang, Jinchuan Hou, and
Xiaofei Qi (`arXiv:1311.5276v1`), analyzing linear maps `δ : Alg 𝒩 →ₗ[𝕜] Alg 𝒩` that satisfy
the idempotent and square-zero identities when `predSubspace 𝒩 ⊤ ≠ ⊤` (`X_- ≠ X`).

## Main declarations

- `Papers.«arxiv-1311.5276».lemma_2_2_part1`: for `f ∈ dualAnnihilator (predSubspace 𝒩 ⊤)` and
  `y` in `ker f`, `δ (f.smulRight x) y ∈ Submodule.span 𝕜 {x}`.
- `Papers.«arxiv-1311.5276».lemma_2_2_claim1`: Claim 1 / Eq. (2.5), showing that for each
  `f ∈ dualAnnihilator (predSubspace 𝒩 ⊤)` there exist `B_f : X →ₗ[𝕜] X` and
  `φ_f : StrongDual 𝕜 X` with `δ (f.smulRight x) = f.smulRight (B_f x) + φ_f.smulRight x`.
- `Papers.«arxiv-1311.5276».lemma_2_2_claim2`: Claim 2, assembling global linear maps
  `B : X →ₗ[𝕜] X` and `C : (dualAnnihilator (predSubspace 𝒩 ⊤)).toSubmodule →ₗ[𝕜] StrongDual 𝕜 X`
  such that `δ (f.smulRight x) = f.smulRight (B x) + (C ⟨f, hf⟩).smulRight x`.
- `Papers.«arxiv-1311.5276».lemma_2_2_claim3`: Claim 3, proving the trace cancellation identity
  `f (B x) + C ⟨f, hf⟩ x = 0`.
- `Papers.«arxiv-1311.5276».lemma_2_2`: combined Lemma 2.2 bundling parts (1) and (2).

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Lemma 2.2(1) (`main.tex:218-254`): `lemma_2_2_part1`.
- Lemma 2.2(2), Claim 1 & Eq. (2.5) (`main.tex:256-308`): `lemma_2_2_claim1`.
- Lemma 2.2(2), Claim 2 (`main.tex:310-342`): `lemma_2_2_claim2`.
- Lemma 2.2(2), Claim 3 (`main.tex:345-359`): `lemma_2_2_claim3`.
- Lemma 2.2 (`main.tex:210-361`): `lemma_2_2`.
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap

/-! ### Private Rank-One Helpers -/

section RankOneAlgebra

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma smulRight_add_right (f : StrongDual 𝕜 X) (x y : X) :
    f.smulRight (x + y) = f.smulRight x + f.smulRight y := by
  ext z
  simp [smul_add]

private lemma smulRight_smul_right (f : StrongDual 𝕜 X) (c : 𝕜) (x : X) :
    f.smulRight (c • x) = c • f.smulRight x := by
  ext z
  simp only [smulRight_apply, smul_apply]
  exact smul_comm (f z) c x

private lemma add_smulRight (f g : StrongDual 𝕜 X) (x : X) :
    (f + g).smulRight x = f.smulRight x + g.smulRight x := by
  ext z
  simp [add_smul]

private lemma sub_smulRight (f g : StrongDual 𝕜 X) (x : X) :
    (f - g).smulRight x = f.smulRight x - g.smulRight x := by
  ext z
  simp [sub_smul]

private lemma smul_smulRight (c : 𝕜) (f : StrongDual 𝕜 X) (x : X) :
    (c • f).smulRight x = c • f.smulRight x := by
  ext z
  simp [smul_smul]

private lemma smulRight_smul_eq (f : StrongDual 𝕜 X) (c : 𝕜) (x : X) :
    f.smulRight (c • x) = (c • f).smulRight x := by
  rw [smulRight_smul_right, smul_smulRight]

private lemma smulRight_mem_top {𝒩 : Set (ClosedSubmodule 𝕜 X)} (h𝒩 : BanachNest.IsNest 𝒩)
    (x : X) {f : StrongDual 𝕜 X}
    (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)) :
    f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 :=
  (lemma_2_1 h𝒩 x f).mpr ⟨⊤, h𝒩.top_mem, trivial, hf⟩

private lemma exists_apply_eq_one {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) :
    ∃ w : X, f w = 1 := by
  obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero hf0
  refine ⟨(f u)⁻¹ • u, ?_⟩
  simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]

end RankOneAlgebra

section DualOneHelper

private lemma exists_dual_apply_eq_one (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx0 : x ≠ 0) :
    ∃ g : StrongDual 𝕜 X, g x = 1 := by
  have hx_bot : x ∉ (⊥ : ClosedSubmodule 𝕜 X) := by
    simpa [ClosedSubmodule.mem_bot] using hx0
  obtain ⟨g, -, hgx⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hx_bot
  exact ⟨g, hgx⟩

private noncomputable def gOf (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx0 : x ≠ 0) : StrongDual 𝕜 X :=
  (exists_dual_apply_eq_one 𝕜 hx0).choose

private lemma apply_gOf (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx0 : x ≠ 0) : gOf 𝕜 hx0 x = 1 :=
  (exists_dual_apply_eq_one 𝕜 hx0).choose_spec

end DualOneHelper

/-! ### Lemma 2.2(1): Action on the Kernel of `f` -/

section Part1

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

/-- **Lemma 2.2(1)** (`main.tex:218-254`): if `δ : Alg 𝒩 →ₗ[𝕜] Alg 𝒩` satisfies the idempotent
and square-zero identities and `f ∈ dualAnnihilator (predSubspace 𝒩 ⊤)`, then
`δ (f.smulRight x)` maps `ker f` into `Submodule.span 𝕜 {x}` for all `x : X`. -/
theorem lemma_2_2_part1 (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (x : X) (f : StrongDual 𝕜 X)
    (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤))
    (y : X) (hy : f y = 0) :
    (δ ⟨f.smulRight x, (lemma_2_1 h𝒩 x f).mpr ⟨⊤, h𝒩.top_mem, trivial, hf⟩⟩ : X →L[𝕜] X) y ∈
      Submodule.span 𝕜 {x} := by
  by_cases hx0 : x = 0
  · have h0 : (⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : BanachNest.nestAlgebra 𝒩) = 0 := by
      ext1; simp [hx0]
    rw [h0, map_zero]
    exact zero_mem _
  · by_cases hf0 : f = 0
    · have h0 : (⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : BanachNest.nestAlgebra 𝒩) = 0 := by
        ext1; simp [hf0]
      rw [h0, map_zero]
      exact zero_mem _
    · by_cases hfx : f x = 0
      · obtain ⟨z, hfz⟩ := exists_apply_eq_one hf0
        have hfxz : f (x + z) = 1 := by simp [map_add, hfx, hfz]
        let N : BanachNest.nestAlgebra 𝒩 := ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩
        let Pz : BanachNest.nestAlgebra 𝒩 := ⟨f.smulRight z, smulRight_mem_top h𝒩 z hf⟩
        let Pxz : BanachNest.nestAlgebra 𝒩 :=
          ⟨f.smulRight (x + z), smulRight_mem_top h𝒩 (x + z) hf⟩
        have hN_sq : N ^ 2 = 0 := (sq_eq_zero_nestAlgebra_iff _).mpr
          (BanachNest.smulRight_sq_eq_zero_of_apply_eq_zero hfx)
        have hPz_idem : IsIdempotentElem Pz := (isIdempotentElem_nestAlgebra_iff _).mpr
          (BanachNest.isIdempotentElem_smulRight_of_apply_eq_one hfz)
        have hPxz_idem : IsIdempotentElem Pxz := (isIdempotentElem_nestAlgebra_iff _).mpr
          (BanachNest.isIdempotentElem_smulRight_of_apply_eq_one hfxz)
        have hPxz_eq : Pxz = N + Pz := by
          ext1; exact smulRight_add_right f x z
        have h22 : δ N = δ N * Pz + N * δ Pz + δ Pz * N + Pz * δ N := by
          have h1 := hidem Pxz hPxz_idem
          have h2 := hidem Pz hPz_idem
          have h3 := hnil N hN_sq
          rw [hPxz_eq, map_add] at h1
          have h1' : δ N + δ Pz = (δ N * N + N * δ N) + (δ Pz * Pz + Pz * δ Pz) +
              (δ N * Pz + N * δ Pz + δ Pz * N + Pz * δ N) := by
            rw [h1]; noncomm_ring
          rw [h3, ← h2] at h1'
          exact add_right_cancel (b := δ Pz) (by rw [h1']; abel)
        have h23_val : f ((δ N : X →L[𝕜] X) y) • x = 0 := by
          have h23 := DFunLike.congr_fun (congrArg Subtype.val (hnil N hN_sq)) y
          simpa [N, mul_apply_eq_comp, hy] using h23
        have hf_dy : f ((δ N : X →L[𝕜] X) y) = 0 := (smul_eq_zero.mp h23_val).resolve_right hx0
        have hev := DFunLike.congr_fun (congrArg Subtype.val h22) y
        have hNy : (δ N : X →L[𝕜] X) y = f ((δ Pz : X →L[𝕜] X) y) • x := by
          simpa [N, Pz, mul_apply_eq_comp, hy, hf_dy] using hev
        rw [hNy]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
      · let xbar : X := (f x)⁻¹ • x
        have hxbar : f xbar = 1 := by simp [xbar, map_smul, smul_eq_mul, inv_mul_cancel₀ hfx]
        let P : BanachNest.nestAlgebra 𝒩 := ⟨f.smulRight xbar, smulRight_mem_top h𝒩 xbar hf⟩
        have hP_idem : IsIdempotentElem P := (isIdempotentElem_nestAlgebra_iff _).mpr
          (BanachNest.isIdempotentElem_smulRight_of_apply_eq_one hxbar)
        have h21 := DFunLike.congr_fun (congrArg Subtype.val (hidem P hP_idem)) y
        have hPy : (δ P : X →L[𝕜] X) y = f ((δ P : X →L[𝕜] X) y) • xbar := by
          simpa [P, mul_apply_eq_comp, hy] using h21
        have hNx : (⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : BanachNest.nestAlgebra 𝒩) =
            (f x) • P := by
          ext1
          have hxx : x = (f x) • xbar := by
            simp [xbar, smul_smul, mul_inv_cancel₀ hfx]
          calc f.smulRight x = f.smulRight ((f x) • xbar) := by rw [← hxx]
            _ = (f x) • f.smulRight xbar := smulRight_smul_right f (f x) xbar
        have hdy : (δ ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : X →L[𝕜] X) y =
            f ((δ P : X →L[𝕜] X) y) • x := by
          rw [hNx, map_smul]
          change (f x) • (δ P : X →L[𝕜] X) y = f ((δ P : X →L[𝕜] X) y) • x
          have hxx : (f x) • xbar = x := by simp [xbar, smul_smul, mul_inv_cancel₀ hfx]
          conv_lhs => rw [hPy, smul_smul, mul_comm (f x) _, ← smul_smul, hxx]
        rw [hdy]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))

end Part1

/-! ### Private Constructive Family (`w_f`, `B_f`, `g_x`, `φ_{x,f}`) and Claim 1 -/

section Claim1Section

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

private noncomputable def wOf {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) : X :=
  (exists_apply_eq_one hf0).choose

private lemma apply_wOf {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) : f (wOf hf0) = 1 :=
  (exists_apply_eq_one hf0).choose_spec

private noncomputable def BOf (h𝒩 : BanachNest.IsNest 𝒩)
    (δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩)
    {f : StrongDual 𝕜 X} (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤))
    (hf0 : f ≠ 0) : X →ₗ[𝕜] X where
  toFun x := (δ ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : X →L[𝕜] X) (wOf hf0)
  map_add' x y := by
    have hadd : (⟨f.smulRight (x + y), smulRight_mem_top h𝒩 (x + y) hf⟩ :
          BanachNest.nestAlgebra 𝒩) =
        ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ +
          ⟨f.smulRight y, smulRight_mem_top h𝒩 y hf⟩ := by
      ext1; exact smulRight_add_right f x y
    rw [hadd, map_add]
    rfl
  map_smul' c x := by
    have hsmul : (⟨f.smulRight (c • x), smulRight_mem_top h𝒩 (c • x) hf⟩ :
          BanachNest.nestAlgebra 𝒩) =
        c • ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ := by
      ext1; exact smulRight_smul_right f c x
    rw [hsmul, map_smul]
    rfl

private noncomputable def phiOf (h𝒩 : BanachNest.IsNest 𝒩)
    (δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩)
    {x : X} (hx0 : x ≠ 0) {f : StrongDual 𝕜 X}
    (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤))
    (hf0 : f ≠ 0) : StrongDual 𝕜 X :=
  (gOf 𝕜 hx0).comp
    ((δ ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : X →L[𝕜] X).comp
      (ContinuousLinearMap.id 𝕜 X - f.smulRight (wOf hf0)))

private lemma eq_2_4 (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {x : X} (hx0 : x ≠ 0) {f : StrongDual 𝕜 X}
    (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)) (hf0 : f ≠ 0) :
    (δ ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : X →L[𝕜] X) =
      f.smulRight (BOf h𝒩 δ hf hf0 x) + (phiOf h𝒩 δ hx0 hf hf0).smulRight x := by
  ext y
  set z : X := y - f y • wOf hf0
  have hfz : f z = 0 := by simp [z, map_sub, map_smul, smul_eq_mul, apply_wOf hf0]
  have hmem := lemma_2_2_part1 h𝒩 hidem hnil x f hf z hfz
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨α, hα⟩ := hmem
  have hφy : phiOf h𝒩 δ hx0 hf hf0 y = α := by
    have hev : phiOf h𝒩 δ hx0 hf hf0 y =
        gOf 𝕜 hx0 ((δ ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : X →L[𝕜] X) z) := by
      simp [phiOf, z]
    rw [hev, ← hα, map_smul, apply_gOf 𝕜 hx0, smul_eq_mul, mul_one]
  have hy_split : y = z + f y • wOf hf0 := by simp [z]
  have hT := congrArg (δ ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : X →L[𝕜] X) hy_split
  rw [map_add, map_smul, ← hα, ← hφy] at hT
  calc (δ ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : X →L[𝕜] X) y
      = phiOf h𝒩 δ hx0 hf hf0 y • x + f y • BOf h𝒩 δ hf hf0 x := hT
    _ = (f.smulRight (BOf h𝒩 δ hf hf0 x) + (phiOf h𝒩 δ hx0 hf hf0).smulRight x) y := by
        simp [add_comm]

private lemma phiOf_eq_of_not_mem_span (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {f : StrongDual 𝕜 X}
    (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)) (hf0 : f ≠ 0)
    {x₁ x₂ : X} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₂_nspan : x₂ ∉ Submodule.span 𝕜 {x₁}) :
    phiOf h𝒩 δ hx₁ hf hf0 = phiOf h𝒩 δ hx₂ hf hf0 := by
  have hx₁₂ : x₁ + x₂ ≠ 0 := by
    intro h0
    apply hx₂_nspan
    rw [Submodule.mem_span_singleton]
    exact ⟨-1, by simpa using (eq_neg_of_add_eq_zero_right h0).symm⟩
  have hadd : (⟨f.smulRight (x₁ + x₂), smulRight_mem_top h𝒩 (x₁ + x₂) hf⟩ :
        BanachNest.nestAlgebra 𝒩) =
      ⟨f.smulRight x₁, smulRight_mem_top h𝒩 x₁ hf⟩ +
        ⟨f.smulRight x₂, smulRight_mem_top h𝒩 x₂ hf⟩ := by
    ext1; exact smulRight_add_right f x₁ x₂
  have hδadd : (δ ⟨f.smulRight (x₁ + x₂), smulRight_mem_top h𝒩 (x₁ + x₂) hf⟩ : X →L[𝕜] X) =
      (δ ⟨f.smulRight x₁, smulRight_mem_top h𝒩 x₁ hf⟩ : X →L[𝕜] X) +
        (δ ⟨f.smulRight x₂, smulRight_mem_top h𝒩 x₂ hf⟩ : X →L[𝕜] X) := by
    rw [hadd, map_add]; rfl
  rw [eq_2_4 h𝒩 hidem hnil hx₁₂ hf hf0, eq_2_4 h𝒩 hidem hnil hx₁ hf hf0,
    eq_2_4 h𝒩 hidem hnil hx₂ hf hf0, map_add, smulRight_add_right, smulRight_add_right] at hδadd
  have hlin : (phiOf h𝒩 δ hx₁₂ hf hf0 - phiOf h𝒩 δ hx₁ hf hf0).smulRight x₁ +
      (phiOf h𝒩 δ hx₁₂ hf hf0 - phiOf h𝒩 δ hx₂ hf hf0).smulRight x₂ = 0 := by
    rw [sub_smulRight, sub_smulRight]
    have hdiff : (phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₁ +
          (phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₂ =
        (phiOf h𝒩 δ hx₁ hf hf0).smulRight x₁ +
          (phiOf h𝒩 δ hx₂ hf hf0).smulRight x₂ := by
      calc (phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₁ +
            (phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₂
          = (f.smulRight (BOf h𝒩 δ hf hf0 x₁) + f.smulRight (BOf h𝒩 δ hf hf0 x₂) +
              ((phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₁ +
                (phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₂)) -
            (f.smulRight (BOf h𝒩 δ hf hf0 x₁) + f.smulRight (BOf h𝒩 δ hf hf0 x₂)) := by abel
        _ = ((f.smulRight (BOf h𝒩 δ hf hf0 x₁) + (phiOf h𝒩 δ hx₁ hf hf0).smulRight x₁) +
              (f.smulRight (BOf h𝒩 δ hf hf0 x₂) + (phiOf h𝒩 δ hx₂ hf hf0).smulRight x₂)) -
            (f.smulRight (BOf h𝒩 δ hf hf0 x₁) + f.smulRight (BOf h𝒩 δ hf hf0 x₂)) := by
            rw [← hδadd]
        _ = (phiOf h𝒩 δ hx₁ hf hf0).smulRight x₁ +
              (phiOf h𝒩 δ hx₂ hf hf0).smulRight x₂ := by abel
    calc ((phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₁ - (phiOf h𝒩 δ hx₁ hf hf0).smulRight x₁) +
          ((phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₂ - (phiOf h𝒩 δ hx₂ hf hf0).smulRight x₂)
        = ((phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₁ +
            (phiOf h𝒩 δ hx₁₂ hf hf0).smulRight x₂) -
          ((phiOf h𝒩 δ hx₁ hf hf0).smulRight x₁ +
            (phiOf h𝒩 δ hx₂ hf hf0).smulRight x₂) := by abel
      _ = 0 := sub_eq_zero.mpr hdiff
  obtain ⟨h1, h2⟩ := eq_zero_of_smulRight_add_smulRight_left hx₁ hx₂_nspan hlin
  exact (sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2)

private lemma phiOf_eq_of_ne_zero (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {f : StrongDual 𝕜 X}
    (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)) (hf0 : f ≠ 0)
    {x₁ x₂ : X} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    phiOf h𝒩 δ hx₁ hf hf0 = phiOf h𝒩 δ hx₂ hf hf0 := by
  by_cases hx₂_span : x₂ ∈ Submodule.span 𝕜 {x₁}
  · obtain ⟨x₃, hx₃⟩ := exists_not_mem_span_singleton hdim x₁
    have hx₃_ne : x₃ ≠ 0 := fun h0 ↦ hx₃ (h0.symm ▸ zero_mem _)
    rw [Submodule.mem_span_singleton] at hx₂_span
    obtain ⟨c, rfl⟩ := hx₂_span
    have hx₃_2 : x₃ ∉ Submodule.span 𝕜 {c • x₁} := by
      intro hmem
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨d, hd⟩ := hmem
      apply hx₃
      rw [Submodule.mem_span_singleton]
      exact ⟨d * c, by rw [← hd, smul_smul]⟩
    exact (phiOf_eq_of_not_mem_span h𝒩 hidem hnil hf hf0 hx₁ hx₃_ne hx₃).trans
      (phiOf_eq_of_not_mem_span h𝒩 hidem hnil hf hf0 hx₂ hx₃_ne hx₃_2).symm
  · exact phiOf_eq_of_not_mem_span h𝒩 hidem hnil hf hf0 hx₁ hx₂ hx₂_span

private noncomputable def phiOfF (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    (δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩)
    {f : StrongDual 𝕜 X} (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤))
    (hf0 : f ≠ 0) : StrongDual 𝕜 X :=
  have : Nontrivial X := nontrivial_of_two_le_rank hdim
  phiOf h𝒩 δ (exists_ne (0 : X)).choose_spec hf hf0

private lemma eq_2_5 (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {f : StrongDual 𝕜 X}
    (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)) (hf0 : f ≠ 0) (x : X) :
    (δ ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : X →L[𝕜] X) =
      f.smulRight (BOf h𝒩 δ hf hf0 x) + (phiOfF h𝒩 hdim δ hf hf0).smulRight x := by
  by_cases hx0 : x = 0
  · have h0 : (⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : BanachNest.nestAlgebra 𝒩) = 0 := by
      ext1; simp [hx0]
    rw [h0, map_zero, hx0, map_zero]
    simp
  · have : Nontrivial X := nontrivial_of_two_le_rank hdim
    have hphi : phiOfF h𝒩 hdim δ hf hf0 = phiOf h𝒩 δ hx0 hf hf0 :=
      phiOf_eq_of_ne_zero h𝒩 hdim hidem hnil hf hf0 (exists_ne (0 : X)).choose_spec hx0
    rw [hphi]
    exact eq_2_4 h𝒩 hidem hnil hx0 hf hf0

/-- **Lemma 2.2(2), Claim 1** (`main.tex:287-308`): for each
`f ∈ dualAnnihilator (predSubspace 𝒩 ⊤)`, the functional `φ_{x, f}` in Eq. (2.4) does not
depend on nonzero `x`, giving Eq. (2.5):
`δ (f.smulRight x) = f.smulRight (B_f x) + φ_f.smulRight x` for all `x : X`. -/
theorem lemma_2_2_claim1 (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (f : StrongDual 𝕜 X) (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)) :
    ∃ (B_f : X →ₗ[𝕜] X) (φ_f : StrongDual 𝕜 X), ∀ x : X,
      (δ ⟨f.smulRight x, (lemma_2_1 h𝒩 x f).mpr ⟨⊤, h𝒩.top_mem, trivial, hf⟩⟩ : X →L[𝕜] X) =
        f.smulRight (B_f x) + φ_f.smulRight x := by
  by_cases hf0 : f = 0
  · refine ⟨0, 0, fun x ↦ ?_⟩
    have h0 : (⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩ : BanachNest.nestAlgebra 𝒩) = 0 := by
      ext1; simp [hf0]
    rw [h0, map_zero]
    simp [hf0]
  · exact ⟨BOf h𝒩 δ hf hf0, phiOfF h𝒩 hdim δ hf hf0, eq_2_5 h𝒩 hdim hidem hnil hf hf0⟩

end Claim1Section

/-! ### Claims 2 and 3, and Combined Lemma 2.2 -/

section Claims2And3

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

private lemma BOf_sub_BOf (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    {f₁ : StrongDual 𝕜 X} (hf₁ : f₁ ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤))
    (hf₁0 : f₁ ≠ 0)
    {f₂ : StrongDual 𝕜 X} (hf₂ : f₂ ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤))
    (hf₂0 : f₂ ≠ 0) :
    ∃ lam : 𝕜, ∀ x : X, BOf h𝒩 δ hf₂ hf₂0 x - BOf h𝒩 δ hf₁ hf₁0 x = lam • x := by
  by_cases hf₂_span : f₂ ∈ Submodule.span 𝕜 {f₁}
  · rw [Submodule.mem_span_singleton] at hf₂_span
    obtain ⟨c, hc⟩ := hf₂_span
    refine ⟨phiOfF h𝒩 hdim δ hf₁ hf₁0 (c • wOf hf₂0), fun x ↦ ?_⟩
    have hsmul : (⟨f₂.smulRight x, smulRight_mem_top h𝒩 x hf₂⟩ : BanachNest.nestAlgebra 𝒩) =
        c • ⟨f₁.smulRight x, smulRight_mem_top h𝒩 x hf₁⟩ := by
      ext1; simp [← hc, smul_smulRight]
    have hB2 : BOf h𝒩 δ hf₂ hf₂0 x =
        (δ ⟨f₁.smulRight x, smulRight_mem_top h𝒩 x hf₁⟩ : X →L[𝕜] X) (c • wOf hf₂0) := by
      change (δ ⟨f₂.smulRight x, smulRight_mem_top h𝒩 x hf₂⟩ : X →L[𝕜] X) (wOf hf₂0) = _
      rw [hsmul, map_smul]
      change c • (δ ⟨f₁.smulRight x, smulRight_mem_top h𝒩 x hf₁⟩ : X →L[𝕜] X) (wOf hf₂0) = _
      rw [← map_smul]
    have h25 := DFunLike.congr_fun
      (eq_2_5 h𝒩 hdim hidem hnil hf₁ hf₁0 x) (c • wOf hf₂0)
    have hf1_cw : f₁ (c • wOf hf₂0) = 1 := by
      have hcw : f₁ (c • wOf hf₂0) = (c • f₁) (wOf hf₂0) := by simp [map_smul, smul_eq_mul]
      rw [hcw, hc, apply_wOf hf₂0]
    rw [hB2, h25]
    simp only [add_apply, smulRight_apply, hf1_cw, one_smul, add_sub_cancel_left]
  · obtain ⟨x₁, x₂, h11, h12, h21, h22⟩ := exists_pair_eq_one_eq_zero_of_dual hf₁0 hf₂_span
    have hf₁₂ : f₁ + f₂ ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤) :=
      add_mem hf₁ hf₂
    have hf₁₂0 : f₁ + f₂ ≠ 0 := by
      intro h0
      apply hf₂_span
      rw [Submodule.mem_span_singleton]
      exact ⟨-1, by simpa using (eq_neg_of_add_eq_zero_right h0).symm⟩
    let y : X := x₁ - x₂
    have hy1 : f₁ y = 1 := by simp [y, map_sub, h11, h12]
    have hy2 : f₂ y = -1 := by simp [y, map_sub, h21, h22]
    have hy12 : (f₁ + f₂) y = 0 := by simp [hy1, hy2]
    refine ⟨phiOfF h𝒩 hdim δ hf₁ hf₁0 y + phiOfF h𝒩 hdim δ hf₂ hf₂0 y -
        phiOfF h𝒩 hdim δ hf₁₂ hf₁₂0 y, fun x ↦ ?_⟩
    have hadd : (⟨(f₁ + f₂).smulRight x, smulRight_mem_top h𝒩 x hf₁₂⟩ :
          BanachNest.nestAlgebra 𝒩) =
        ⟨f₁.smulRight x, smulRight_mem_top h𝒩 x hf₁⟩ +
          ⟨f₂.smulRight x, smulRight_mem_top h𝒩 x hf₂⟩ := by
      ext1; exact add_smulRight f₁ f₂ x
    have hδadd : (δ ⟨(f₁ + f₂).smulRight x, smulRight_mem_top h𝒩 x hf₁₂⟩ : X →L[𝕜] X) =
        (δ ⟨f₁.smulRight x, smulRight_mem_top h𝒩 x hf₁⟩ : X →L[𝕜] X) +
          (δ ⟨f₂.smulRight x, smulRight_mem_top h𝒩 x hf₂⟩ : X →L[𝕜] X) := by
      rw [hadd, map_add]; rfl
    rw [eq_2_5 h𝒩 hdim hidem hnil hf₁₂ hf₁₂0 x, eq_2_5 h𝒩 hdim hidem hnil hf₁ hf₁0 x,
      eq_2_5 h𝒩 hdim hidem hnil hf₂ hf₂0 x] at hδadd
    have hev := DFunLike.congr_fun hδadd y
    simp only [add_apply, smulRight_apply, hy12, zero_smul, zero_add, hy1, one_smul, hy2,
      neg_smul] at hev
    calc BOf h𝒩 δ hf₂ hf₂0 x - BOf h𝒩 δ hf₁ hf₁0 x
        = (BOf h𝒩 δ hf₂ hf₂0 x - BOf h𝒩 δ hf₁ hf₁0 x) +
            (BOf h𝒩 δ hf₁ hf₁0 x + phiOfF h𝒩 hdim δ hf₁ hf₁0 y • x +
              (-BOf h𝒩 δ hf₂ hf₂0 x + phiOfF h𝒩 hdim δ hf₂ hf₂0 y • x)) -
            phiOfF h𝒩 hdim δ hf₁₂ hf₁₂0 y • x := by rw [← hev]; abel
      _ = (phiOfF h𝒩 hdim δ hf₁ hf₁0 y + phiOfF h𝒩 hdim δ hf₂ hf₂0 y -
            phiOfF h𝒩 hdim δ hf₁₂ hf₁₂0 y) • x := by
          simp only [add_smul, sub_smul]; abel

/-- **Lemma 2.2(2), Claim 2** (`main.tex:310-342`): when `predSubspace 𝒩 ⊤ ≠ ⊤` and
`2 ≤ Module.rank 𝕜 X`, there exist linear maps `B : X →ₗ[𝕜] X` and
`C : (dualAnnihilator (predSubspace 𝒩 ⊤)).toSubmodule →ₗ[𝕜] StrongDual 𝕜 X` such that
`δ (f.smulRight x) = f.smulRight (B x) + (C ⟨f, hf⟩).smulRight x` for all `x : X` and
`f ∈ dualAnnihilator (predSubspace 𝒩 ⊤)`. -/
theorem lemma_2_2_claim2 (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ ≠ ⊤) :
    ∃ (B : X →ₗ[𝕜] X)
      (C : (BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)).toSubmodule →ₗ[𝕜]
        StrongDual 𝕜 X),
      ∀ (x : X) (f : StrongDual 𝕜 X)
        (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)),
        (δ ⟨f.smulRight x, (lemma_2_1 h𝒩 x f).mpr ⟨⊤, h𝒩.top_mem, trivial, hf⟩⟩ : X →L[𝕜] X) =
          f.smulRight (B x) + (C ⟨f, hf⟩).smulRight x := by
  classical
  have hlt : BanachNest.predSubspace 𝒩 ⊤ < ⊤ := lt_of_le_of_ne le_top hpred
  obtain ⟨f₀, hf₀, hf₀0⟩ := BanachNest.exists_ne_zero_mem_dualAnnihilator_of_lt_top hlt
  let B : X →ₗ[𝕜] X := BOf h𝒩 δ hf₀ hf₀0
  let Cfun : (BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)).toSubmodule →
      StrongDual 𝕜 X := fun u ↦
    if hu0 : u.1 = 0 then 0
    else
      let hu := (ClosedSubmodule.mem_toSubmodule_iff u.1 _).mp u.2
      let b : 𝕜 := (BOf_sub_BOf h𝒩 hdim hidem hnil hf₀ hf₀0 hu hu0).choose
      b • u.1 + phiOfF h𝒩 hdim δ hu hu0
  have hBC_pt : ∀ (x : X) (u : (BanachNest.dualAnnihilator
      (BanachNest.predSubspace 𝒩 ⊤)).toSubmodule),
      (δ ⟨u.1.smulRight x,
          smulRight_mem_top h𝒩 x ((ClosedSubmodule.mem_toSubmodule_iff u.1 _).mp u.2)⟩ :
        X →L[𝕜] X) = u.1.smulRight (B x) + (Cfun u).smulRight x := by
    intro x u
    by_cases hu0 : u.1 = 0
    · have h0 : (⟨u.1.smulRight x,
          smulRight_mem_top h𝒩 x ((ClosedSubmodule.mem_toSubmodule_iff u.1 _).mp u.2)⟩ :
            BanachNest.nestAlgebra 𝒩) = 0 := by
        ext1; simp [hu0]
      have hC0 : Cfun u = 0 := by
        dsimp only [Cfun]; rw [dite_eq_left_of_eq_true (eq_true hu0)]
      rw [h0, map_zero, hC0, zero_smulRight, add_zero]
      change (0 : X →L[𝕜] X) = u.1.smulRight (B x)
      rw [hu0, zero_smulRight]
    · have hu : u.1 ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤) :=
        (ClosedSubmodule.mem_toSubmodule_iff u.1 _).mp u.2
      have hb := (BOf_sub_BOf h𝒩 hdim hidem hnil hf₀ hf₀0 hu hu0).choose_spec x
      set b : 𝕜 := (BOf_sub_BOf h𝒩 hdim hidem hnil hf₀ hf₀0 hu hu0).choose
      have hB_eq : BOf h𝒩 δ hu hu0 x = B x + b • x := eq_add_of_sub_eq' hb
      have hC_eq : Cfun u = b • u.1 + phiOfF h𝒩 hdim δ hu hu0 := by
        dsimp only [Cfun]; rw [dite_eq_right_of_eq_false (eq_false hu0)]
      rw [eq_2_5 h𝒩 hdim hidem hnil hu hu0 x, hB_eq, hC_eq, smulRight_add_right,
        smulRight_smul_eq, add_smulRight, add_assoc]
  have : Nontrivial X := nontrivial_of_two_le_rank hdim
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let C : (BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)).toSubmodule →ₗ[𝕜]
      StrongDual 𝕜 X :=
    { toFun := Cfun
      map_add' := fun u v ↦ by
        have hadd : (⟨(u + v).1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff (u + v).1 _).mp (u + v).2)⟩ :
            BanachNest.nestAlgebra 𝒩) =
            ⟨u.1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff u.1 _).mp u.2)⟩ +
            ⟨v.1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff v.1 _).mp v.2)⟩ := by
          ext1; exact add_smulRight u.1 v.1 x₀
        have hδadd : (δ ⟨(u + v).1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff (u + v).1 _).mp (u + v).2)⟩ : X →L[𝕜] X) =
            (δ ⟨u.1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff u.1 _).mp u.2)⟩ : X →L[𝕜] X) +
            (δ ⟨v.1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff v.1 _).mp v.2)⟩ : X →L[𝕜] X) := by
          rw [hadd, map_add]; rfl
        rw [hBC_pt x₀ (u + v), hBC_pt x₀ u, hBC_pt x₀ v] at hδadd
        have huv : (u + v).1 = u.1 + v.1 := rfl
        rw [huv, add_smulRight] at hδadd
        have hdiff : (Cfun (u + v) - (Cfun u + Cfun v)).smulRight x₀ = 0 := by
          rw [sub_smulRight, add_smulRight]
          calc (Cfun (u + v)).smulRight x₀ - ((Cfun u).smulRight x₀ + (Cfun v).smulRight x₀)
              = (u.1.smulRight (B x₀) + v.1.smulRight (B x₀) + (Cfun (u + v)).smulRight x₀) -
                  ((u.1.smulRight (B x₀) + (Cfun u).smulRight x₀) +
                    (v.1.smulRight (B x₀) + (Cfun v).smulRight x₀)) := by abel
            _ = 0 := sub_eq_zero.mpr hδadd
        exact sub_eq_zero.mp ((BanachNest.smulRight_eq_zero_iff.mp hdiff).resolve_left hx₀)
      map_smul' := fun c u ↦ by
        have hsmul : (⟨(c • u).1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff (c • u).1 _).mp (c • u).2)⟩ :
            BanachNest.nestAlgebra 𝒩) =
            c • ⟨u.1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff u.1 _).mp u.2)⟩ := by
          ext1; exact smul_smulRight c u.1 x₀
        have hδsmul : (δ ⟨(c • u).1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff (c • u).1 _).mp (c • u).2)⟩ : X →L[𝕜] X) =
            c • (δ ⟨u.1.smulRight x₀, smulRight_mem_top h𝒩 x₀
              ((ClosedSubmodule.mem_toSubmodule_iff u.1 _).mp u.2)⟩ : X →L[𝕜] X) := by
          rw [hsmul, map_smul]; rfl
        rw [hBC_pt x₀ (c • u), hBC_pt x₀ u] at hδsmul
        have hcu : (c • u).1 = c • u.1 := rfl
        rw [hcu, smul_smulRight, smul_add, ← smul_smulRight] at hδsmul
        have hcancel : (Cfun (c • u)).smulRight x₀ = (c • Cfun u).smulRight x₀ := by
          rw [smul_smulRight]
          exact add_left_cancel hδsmul
        have hdiff : (Cfun (c • u) - c • Cfun u).smulRight x₀ = 0 := by
          rw [sub_smulRight, hcancel, sub_self]
        exact sub_eq_zero.mp ((BanachNest.smulRight_eq_zero_iff.mp hdiff).resolve_left hx₀) }
  refine ⟨B, C, fun x f hf ↦ ?_⟩
  exact hBC_pt x ⟨f, (ClosedSubmodule.mem_toSubmodule_iff f _).mpr hf⟩

/-- **Lemma 2.2(2), Claim 3** (`main.tex:345-359`): any linear maps `B : X →ₗ[𝕜] X` and
`C : (dualAnnihilator (predSubspace 𝒩 ⊤)).toSubmodule →ₗ[𝕜] StrongDual 𝕜 X` satisfying
Claim 2 satisfy `f (B x) + C ⟨f, hf⟩ x = 0` for all `x : X` and
`f ∈ dualAnnihilator (predSubspace 𝒩 ⊤)`. -/
theorem lemma_2_2_claim3 (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (B : X →ₗ[𝕜] X)
    (C : (BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)).toSubmodule →ₗ[𝕜]
      StrongDual 𝕜 X)
    (hBC : ∀ (x : X) (f : StrongDual 𝕜 X)
      (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)),
      (δ ⟨f.smulRight x, (lemma_2_1 h𝒩 x f).mpr ⟨⊤, h𝒩.top_mem, trivial, hf⟩⟩ : X →L[𝕜] X) =
        f.smulRight (B x) + (C ⟨f, hf⟩).smulRight x) :
    ∀ (x : X) (f : StrongDual 𝕜 X)
      (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)),
      f (B x) + C ⟨f, hf⟩ x = 0 := by
  intro x f hf
  by_cases hx0 : x = 0
  · simp [hx0, map_zero]
  · by_cases hf0 : f = 0
    · have h0 : (⟨f, (ClosedSubmodule.mem_toSubmodule_iff f _).mpr hf⟩ :
          (BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)).toSubmodule) = 0 := by
        ext1; exact hf0
      have hC0 : C ⟨f, (ClosedSubmodule.mem_toSubmodule_iff f _).mpr hf⟩ = 0 := by
        rw [h0, map_zero]
      have hC0' : C ⟨f, hf⟩ = 0 := hC0
      rw [hC0', hf0]
      simp
    · have hne0 : f.smulRight x ≠ 0 := fun h ↦ by
        rcases BanachNest.smulRight_eq_zero_iff.mp h with h1 | h2
        · exact hx0 h1
        · exact hf0 h2
      let N : BanachNest.nestAlgebra 𝒩 := ⟨f.smulRight x, smulRight_mem_top h𝒩 x hf⟩
      have hδN : (δ N : X →L[𝕜] X) = f.smulRight (B x) + (C ⟨f, hf⟩).smulRight x := hBC x f hf
      by_cases hfx : f x = 0
      · have hN2 : N ^ 2 = 0 := (sq_eq_zero_nestAlgebra_iff _).mpr
          (BanachNest.smulRight_sq_eq_zero_of_apply_eq_zero hfx)
        have hsum0 : (δ N : X →L[𝕜] X) * f.smulRight x +
            f.smulRight x * (δ N : X →L[𝕜] X) = 0 :=
          congrArg Subtype.val (hnil N hN2)
        rw [hδN, add_mul, mul_add, BanachNest.smulRight_mul_smulRight,
          BanachNest.smulRight_mul_smulRight, BanachNest.smulRight_mul_smulRight,
          BanachNest.smulRight_mul_smulRight] at hsum0
        simp only [hfx, zero_smul, zero_add, add_zero] at hsum0
        rw [add_comm (C ⟨f, hf⟩ x • f.smulRight x), ← add_smul] at hsum0
        exact (smul_eq_zero.mp hsum0).resolve_right hne0
      · let xbar : X := (f x)⁻¹ • x
        have hxbar : f xbar = 1 := by simp [xbar, map_smul, smul_eq_mul, inv_mul_cancel₀ hfx]
        let P : BanachNest.nestAlgebra 𝒩 := ⟨f.smulRight xbar, smulRight_mem_top h𝒩 xbar hf⟩
        have hP_idem : IsIdempotentElem P := (isIdempotentElem_nestAlgebra_iff _).mpr
          (BanachNest.isIdempotentElem_smulRight_of_apply_eq_one hxbar)
        have hP_mid : P * δ P * P = 0 := by
          have h1 := hidem P hP_idem
          have h2 : P * δ P * P = P * δ P * P + P * δ P * P := by
            calc P * δ P * P = P * (δ P * P + P * δ P) * P := by rw [← h1]
              _ = P * δ P * (P * P) + (P * P) * δ P * P := by noncomm_ring
              _ = P * δ P * P + P * δ P * P := by rw [hP_idem.eq]
          exact add_left_cancel (a := P * δ P * P) (by rw [← h2, add_zero])
        have hNx : N = (f x) • P := by
          ext1
          have hxx : x = (f x) • xbar := by simp [xbar, smul_smul, mul_inv_cancel₀ hfx]
          calc f.smulRight x = f.smulRight ((f x) • xbar) := by rw [← hxx]
            _ = (f x) • f.smulRight xbar := smulRight_smul_right f (f x) xbar
        have hN_mid : N * δ N * N = 0 := by
          rw [hNx, map_smul]
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
          rw [← mul_assoc P (δ P) P, hP_mid, smul_zero]
        have hmid_val : f.smulRight x * (δ N : X →L[𝕜] X) * f.smulRight x = 0 :=
          congrArg Subtype.val hN_mid
        rw [hδN, mul_add, add_mul, BanachNest.smulRight_mul_smulRight,
          BanachNest.smulRight_mul_smulRight, smul_mul_assoc, smul_mul_assoc,
          BanachNest.smulRight_mul_smulRight, BanachNest.smulRight_mul_smulRight,
          smul_smul, smul_smul, mul_comm (f (B x)) (f x), ← add_smul, ← mul_add] at hmid_val
        have hprod0 := (smul_eq_zero.mp hmid_val).resolve_right hne0
        exact (mul_eq_zero.mp hprod0).resolve_left hfx

/-- **Lemma 2.2** (`main.tex:210-361`): if `𝒩` is a nest on a Banach space `X` with
`2 ≤ Module.rank 𝕜 X` and `predSubspace 𝒩 ⊤ ≠ ⊤`, and `δ : Alg 𝒩 →ₗ[𝕜] Alg 𝒩` satisfies the
idempotent and square-zero identities, then:
(1) `δ (f.smulRight x) y ∈ Submodule.span 𝕜 {x}` for all `x : X`,
    `f ∈ dualAnnihilator (predSubspace 𝒩 ⊤)`, and `y ∈ ker f`;
(2) there exist linear maps `B : X →ₗ[𝕜] X` and
    `C : (dualAnnihilator (predSubspace 𝒩 ⊤)).toSubmodule →ₗ[𝕜] StrongDual 𝕜 X` such that
    `δ (f.smulRight x) = f.smulRight (B x) + (C ⟨f, hf⟩).smulRight x` and
    `f (B x) + C ⟨f, hf⟩ x = 0` for all `x : X` and `f ∈ dualAnnihilator (predSubspace 𝒩 ⊤)`. -/
theorem lemma_2_2 (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank 𝕜 X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ ≠ ⊤) :
    (∀ (x : X) (f : StrongDual 𝕜 X)
        (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)) (y : X),
        f y = 0 →
        (δ ⟨f.smulRight x, (lemma_2_1 h𝒩 x f).mpr ⟨⊤, h𝒩.top_mem, trivial, hf⟩⟩ :
          X →L[𝕜] X) y ∈ Submodule.span 𝕜 {x}) ∧
    (∃ (B : X →ₗ[𝕜] X)
        (C : (BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)).toSubmodule →ₗ[𝕜]
          StrongDual 𝕜 X),
        ∀ (x : X) (f : StrongDual 𝕜 X)
          (hf : f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤)),
          (δ ⟨f.smulRight x, (lemma_2_1 h𝒩 x f).mpr ⟨⊤, h𝒩.top_mem, trivial, hf⟩⟩ :
            X →L[𝕜] X) = f.smulRight (B x) + (C ⟨f, hf⟩).smulRight x ∧
          f (B x) + C ⟨f, hf⟩ x = 0) := by
  refine ⟨fun x f hf y hy ↦ lemma_2_2_part1 h𝒩 hidem hnil x f hf y hy, ?_⟩
  obtain ⟨B, C, hBC⟩ := lemma_2_2_claim2 h𝒩 hdim hidem hnil hpred
  exact ⟨B, C, fun x f hf ↦ ⟨hBC x f hf, lemma_2_2_claim3 h𝒩 hidem hnil B C hBC x f hf⟩⟩

end Claims2And3

end Papers.arxiv_1311_5276
