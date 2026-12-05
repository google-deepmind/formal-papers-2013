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

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Continuous-End Nest Algebra Decomposition: Lemma 2.4 (`arXiv:1311.5276v1`)

This module formalizes Lemma 2.4 (`main.tex:463-665`) of Yanfang Zhang, Jinchuan Hou, and
Xiaofei Qi, *Characterizing derivations for any nest algebras on Banach spaces by their behaviors at
an injective operator* (`arXiv:1311.5276v1`), covering the continuous-end case
`predSubspace 𝒩 ⊤ = ⊤` and `succSubspace 𝒩 ⊥ = ⊥`.

## Main declarations

- `Papers.«arxiv-1311.5276».not_finiteDimensional_of_bot_lt`,
  `Papers.«arxiv-1311.5276».not_finiteDimensional_dualAnnihilator_of_lt_top`,
  `Papers.«arxiv-1311.5276».not_finiteDimensional_inf_ker`,
  `Papers.«arxiv-1311.5276».not_finiteDimensional_inf_ker_two`:
  infinite-dimensionality of nontrivial nest elements, proper dual annihilators, and kernel
  intersections when `X₋ = X` and `{0}₊ = {0}`.
- `Papers.«arxiv-1311.5276».mem_leftDenseSubspace_and_rightAnnihilatorSubspace_of_smulRight_mem`:
  nonzero rank-one membership in `nestAlgebra 𝒩` forces membership in `𝒟₁(𝒩) × 𝒟₂(𝒩)`.
- `Papers.«arxiv-1311.5276».lemma_2_4_part1`: Lemma 2.4(1), constructing the partial-bilinear
  scalar map `β` with `(δ(f.smulRight x) - β x f • 1) y ∈ span {x}` for all `y ∈ ker f`.
- `Papers.«arxiv-1311.5276».lemma_2_4`: Lemma 2.4(2), constructing linear maps
  `B : 𝒟₁(𝒩) →ₗ[𝕜] 𝒟₁(𝒩)` and `C : 𝒟₂(𝒩) →ₗ[𝕜] 𝒟₂(𝒩)` satisfying
  `δ(f.smulRight x) - β x f • 1 = f.smulRight (B x) + (C f).smulRight x`.

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Lemma 2.4 (`main.tex:463-665`), including Equations (2.10)–(2.15):
  `not_finiteDimensional_of_bot_lt`, `not_finiteDimensional_dualAnnihilator_of_lt_top`,
  `not_finiteDimensional_inf_ker`, `lemma_2_4_part1`, `lemma_2_4`.
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap

/-! ### Infinite-Dimensionality and Rank-One Domain Helpers -/

section InfiniteDimHelpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

private lemma not_finiteDimensional_ker_inf {S : Submodule 𝕜 X}
    (hS : ¬ FiniteDimensional 𝕜 S) (f : StrongDual 𝕜 X) :
    ¬ FiniteDimensional 𝕜 (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ S : Submodule 𝕜 X) := by
  intro hfin
  let g : S →ₗ[𝕜] 𝕜 := (f : X →ₗ[𝕜] 𝕜).domRestrict S
  let φ : LinearMap.ker g →ₗ[𝕜] (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ S : Submodule 𝕜 X) :=
    { toFun := fun v ↦ ⟨v.1.1, v.2, v.1.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ : Function.Injective φ := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg
      (fun z : (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ S : Submodule 𝕜 X) ↦ (z : X)) hab))
  have _ : FiniteDimensional 𝕜 (LinearMap.ker g) := FiniteDimensional.of_injective φ hφ
  have _ : FiniteDimensional 𝕜 (LinearMap.range g) := Submodule.finiteDimensional_of_le le_top
  have _ : FiniteDimensional 𝕜 (S ⧸ LinearMap.ker g) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange g).symm
  exact hS (Module.Finite.of_submodule_quotient (LinearMap.ker g))

/-- When `{0}₊ = {0}`, every nest subspace `N ∈ 𝒩` strictly above `⊥` is infinite-dimensional.
-/
theorem not_finiteDimensional_of_bot_lt
    (h𝒩 : BanachNest.IsNest 𝒩) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)
    {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩) (hbot : ⊥ < N) :
    ¬ FiniteDimensional 𝕜 N := by
  classical
  intro hfin
  have hP : ∃ n : ℕ, ∃ K ∈ 𝒩, ⊥ < K ∧ K ≤ N ∧ Module.finrank 𝕜 K.toSubmodule = n :=
    ⟨Module.finrank 𝕜 N.toSubmodule, N, hN, hbot, le_rfl, rfl⟩
  obtain ⟨K, hK, hKbot, hKN, hKrank⟩ := Nat.find_spec hP
  obtain ⟨K', hK', hK'bot, hK'lt⟩ := h𝒩.exists_between_of_succSubspace_eq_bot hsucc hK hKbot
  have _ : FiniteDimensional 𝕜 N.toSubmodule := hfin
  have _ : FiniteDimensional 𝕜 K.toSubmodule := Submodule.finiteDimensional_of_le hKN
  have hlt_rank : Module.finrank 𝕜 K'.toSubmodule < Nat.find hP := by
    rw [← hKrank]
    exact Submodule.finrank_lt_finrank_of_lt (show K'.toSubmodule < K.toSubmodule from hK'lt)
  exact Nat.find_min hP hlt_rank ⟨K', hK', hK'bot, hK'lt.le.trans hKN, rfl⟩

/-- When `X₋ = X`, the dual annihilator `N⊥` of every proper nest subspace `N < ⊤` is
infinite-dimensional. -/
theorem not_finiteDimensional_dualAnnihilator_of_lt_top
    (h𝒩 : BanachNest.IsNest 𝒩) (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤)
    {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩) (htop : N < ⊤) :
    ¬ FiniteDimensional 𝕜 (BanachNest.dualAnnihilator N) := by
  classical
  intro hfin
  have hP : ∃ n : ℕ, ∃ M ∈ 𝒩, N ≤ M ∧ M < ⊤ ∧
      Module.finrank 𝕜 (BanachNest.dualAnnihilator M).toSubmodule = n :=
    ⟨Module.finrank 𝕜 (BanachNest.dualAnnihilator N).toSubmodule, N, hN, le_rfl, htop, rfl⟩
  obtain ⟨M, hM, hNM, hMtop, hMrank⟩ := Nat.find_spec hP
  obtain ⟨K, hK, hMK, hKtop⟩ := h𝒩.exists_between_of_predSubspace_eq_top hpred hM hMtop
  obtain ⟨x, hxK, hxM⟩ := IsConcreteLE.exists_of_lt hMK
  obtain ⟨g, hgM, hgx⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hxM
  have hgK : g ∉ BanachNest.dualAnnihilator K := fun hmem ↦ by
    have h0 := BanachNest.mem_dualAnnihilator_iff.mp hmem x hxK
    simp [h0] at hgx
  have hlt_ann : BanachNest.dualAnnihilator K < BanachNest.dualAnnihilator M :=
    lt_of_le_of_ne (BanachNest.dualAnnihilator_anti hMK.le) fun heq ↦ hgK (heq ▸ hgM)
  have _ : FiniteDimensional 𝕜 (BanachNest.dualAnnihilator N).toSubmodule := hfin
  have _ : FiniteDimensional 𝕜 (BanachNest.dualAnnihilator M).toSubmodule :=
    Submodule.finiteDimensional_of_le (BanachNest.dualAnnihilator_anti hNM)
  have hlt_rank : Module.finrank 𝕜 (BanachNest.dualAnnihilator K).toSubmodule < Nat.find hP := by
    rw [← hMrank]
    exact Submodule.finrank_lt_finrank_of_lt hlt_ann
  exact Nat.find_min hP hlt_rank ⟨K, hK, hNM.trans hMK.le, hKtop, rfl⟩

/-- When `{0}₊ = {0}`, `ker f ⊓ N` is infinite-dimensional for every `N ∈ 𝒩` with `⊥ < N` and
every `f : StrongDual 𝕜 X`. -/
theorem not_finiteDimensional_inf_ker
    (h𝒩 : BanachNest.IsNest 𝒩) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)
    {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩) (hbot : ⊥ < N) (f : StrongDual 𝕜 X) :
    ¬ FiniteDimensional 𝕜 (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ N.toSubmodule : Submodule 𝕜 X) :=
  not_finiteDimensional_ker_inf (not_finiteDimensional_of_bot_lt h𝒩 hsucc hN hbot) f

/-- When `{0}₊ = {0}`, `ker f₁ ⊓ ker f₂ ⊓ N` is infinite-dimensional for every `N ∈ 𝒩` with
`⊥ < N` and all `f₁, f₂ : StrongDual 𝕜 X`. -/
theorem not_finiteDimensional_inf_ker_two
    (h𝒩 : BanachNest.IsNest 𝒩) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)
    {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩) (hbot : ⊥ < N) (f₁ f₂ : StrongDual 𝕜 X) :
    ¬ FiniteDimensional 𝕜
      (LinearMap.ker (f₁ : X →ₗ[𝕜] 𝕜) ⊓ LinearMap.ker (f₂ : X →ₗ[𝕜] 𝕜) ⊓ N.toSubmodule :
        Submodule 𝕜 X) := by
  have hS : ¬ FiniteDimensional 𝕜
      (LinearMap.ker (f₂ : X →ₗ[𝕜] 𝕜) ⊓ N.toSubmodule : Submodule 𝕜 X) :=
    not_finiteDimensional_inf_ker h𝒩 hsucc hN hbot f₂
  rw [inf_assoc]
  exact not_finiteDimensional_ker_inf hS f₁

/-- Every nonzero rank-one operator `f.smulRight x ∈ nestAlgebra 𝒩` satisfies `x ∈ 𝒟₁(𝒩)` and
`f ∈ 𝒟₂(𝒩)`. -/
theorem mem_leftDenseSubspace_and_rightAnnihilatorSubspace_of_smulRight_mem
    (h𝒩 : BanachNest.IsNest 𝒩) {x : X} {f : StrongDual 𝕜 X}
    (hx : x ≠ 0) (hf : f ≠ 0) (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) :
    x ∈ BanachNest.leftDenseSubspace 𝒩 ∧ f ∈ BanachNest.rightAnnihilatorSubspace 𝒩 := by
  obtain ⟨N, hN, hxN, hfN⟩ := (lemma_2_1 h𝒩 x f).mp hxf
  have hN_ne_bot : N ≠ ⊥ := fun h0 ↦ hx (ClosedSubmodule.mem_bot.mp (h0 ▸ hxN))
  have hpred_ne_top : BanachNest.predSubspace 𝒩 N ≠ ⊤ := fun htop ↦ hf (by
    rw [htop, BanachNest.dualAnnihilator_top] at hfN
    exact ClosedSubmodule.mem_bot.mp hfN)
  exact ⟨BanachNest.mem_leftDenseSubspace_of_mem hN hpred_ne_top hxN,
    BanachNest.mem_rightAnnihilatorSubspace_of_mem hN hN_ne_bot hfN⟩

private lemma bot_lt_top_of_nontrivial [Nontrivial X] : (⊥ : ClosedSubmodule 𝕜 X) < ⊤ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact lt_of_le_of_ne bot_le fun h ↦ hx (ClosedSubmodule.mem_bot.mp (by rw [h]; trivial))

private lemma lt_top_of_predSubspace_ne_top
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) {N : ClosedSubmodule 𝕜 X}
    (h : BanachNest.predSubspace 𝒩 N ≠ ⊤) : N < ⊤ :=
  lt_of_le_of_ne le_top fun htop ↦ h (htop ▸ hpred)

private lemma exists_mem_ne_zero_of_bot_lt {N : ClosedSubmodule 𝕜 X} (h : ⊥ < N) :
    ∃ x ∈ N, x ≠ 0 := by
  by_contra hnone
  push Not at hnone
  exact h.ne' (le_bot_iff.mp fun x hx ↦ ClosedSubmodule.mem_bot.mpr (hnone x hx))

private lemma inf_mem_of_nest (h𝒩 : BanachNest.IsNest 𝒩) {M N : ClosedSubmodule 𝕜 X}
    (hM : M ∈ 𝒩) (hN : N ∈ 𝒩) (hMb : ⊥ < M) (hNb : ⊥ < N) :
    ∃ K ∈ 𝒩, ⊥ < K ∧ K ≤ M ∧ K ≤ N := by
  rcases h𝒩.total hM hN with h | h
  · exact ⟨M, hM, hMb, le_rfl, h⟩
  · exact ⟨N, hN, hNb, h, le_rfl⟩

private lemma sup_mem_of_nest (h𝒩 : BanachNest.IsNest 𝒩) {M N : ClosedSubmodule 𝕜 X}
    (hM : M ∈ 𝒩) (hN : N ∈ 𝒩) (hMt : M < ⊤) (hNt : N < ⊤) :
    ∃ K ∈ 𝒩, K < ⊤ ∧ M ≤ K ∧ N ≤ K := by
  rcases h𝒩.total hM hN with h | h
  · exact ⟨N, hN, hNt, h, le_rfl⟩
  · exact ⟨M, hM, hMt, le_rfl, h⟩

private lemma not_finiteDimensional_top [Nontrivial X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥) :
    ¬ FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 X) :=
  not_finiteDimensional_of_bot_lt h𝒩 hsucc h𝒩.top_mem bot_lt_top_of_nontrivial

private lemma exists_mem_leftDenseSubspace_apply_eq_one
    (h𝒩 : BanachNest.IsNest 𝒩) {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) :
    ∃ w ∈ BanachNest.leftDenseSubspace 𝒩, f w = 1 := by
  have hne : Set.Nonempty {v : X | f v ≠ 0} := ContinuousLinearMap.exists_ne_zero hf0
  have hopen : IsOpen {v : X | f v ≠ 0} := isOpen_ne.preimage f.continuous
  obtain ⟨v, hfv, hvD⟩ :=
    (BanachNest.dense_leftDenseSubspace h𝒩).inter_open_nonempty {v : X | f v ≠ 0} hopen hne
  exact ⟨(f v)⁻¹ • v, (BanachNest.leftDenseSubspace 𝒩).smul_mem (f v)⁻¹ hvD,
    by simp [map_smul, inv_mul_cancel₀ hfv]⟩

private lemma smulRight_add_left_mem {x₁ x₂ : X} {f : StrongDual 𝕜 X}
    (h₁ : f.smulRight x₁ ∈ BanachNest.nestAlgebra 𝒩)
    (h₂ : f.smulRight x₂ ∈ BanachNest.nestAlgebra 𝒩) :
    f.smulRight (x₁ + x₂) ∈ BanachNest.nestAlgebra 𝒩 := by
  rw [show f.smulRight (x₁ + x₂) = f.smulRight x₁ + f.smulRight x₂ by ext z; simp [smul_add]]
  exact add_mem h₁ h₂

private lemma smulRight_smul_left_mem (c : 𝕜) {x : X} {f : StrongDual 𝕜 X}
    (hx : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) :
    f.smulRight (c • x) ∈ BanachNest.nestAlgebra 𝒩 := by
  rw [show f.smulRight (c • x) = c • f.smulRight x by ext z; simp [smul_smul, mul_comm]]
  exact (BanachNest.nestAlgebra 𝒩).smul_mem hx c

private lemma smulRight_add_right_mem {x : X} {f₁ f₂ : StrongDual 𝕜 X}
    (h₁ : f₁.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    (h₂ : f₂.smulRight x ∈ BanachNest.nestAlgebra 𝒩) :
    (f₁ + f₂).smulRight x ∈ BanachNest.nestAlgebra 𝒩 := by
  rw [show (f₁ + f₂).smulRight x = f₁.smulRight x + f₂.smulRight x by ext z; simp [add_smul]]
  exact add_mem h₁ h₂

private lemma smulRight_smul_right_mem (c : 𝕜) {x : X} {f : StrongDual 𝕜 X}
    (hf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) :
    (c • f).smulRight x ∈ BanachNest.nestAlgebra 𝒩 := by
  rw [show (c • f).smulRight x = c • f.smulRight x by ext z; simp [smul_smul]]
  exact (BanachNest.nestAlgebra 𝒩).smul_mem hf c

end InfiniteDimHelpers

/-! ### Lemma 2.4(1): Partial-Bilinear Scalar `β` -/

section Lemma24Part1

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

private lemma exists_coeff_of_forall_mem_span_add {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    {S : Submodule 𝕜 E} (hS : ¬ FiniteDimensional 𝕜 S) (T : E →ₗ[𝕜] E) (x : E)
    (hT : ∀ y ∈ S, ∃ a b : 𝕜, T y = a • x + b • y) :
    ∃ β : 𝕜, ∀ y ∈ S, T y - β • y ∈ Submodule.span 𝕜 {x} := by
  classical
  let Kx : Submodule 𝕜 E := Submodule.span 𝕜 {x}
  let q : E →ₗ[𝕜] E ⧸ Kx := Kx.mkQ
  have hq_eq : ∀ {z : E}, z ∈ Kx ↔ q z = 0 := fun {z} ↦
    (Submodule.mkQ_apply Kx z ▸ Submodule.Quotient.mk_eq_zero Kx).symm
  have hqT : ∀ y ∈ S, ∃ b : 𝕜, q (T y) = b • q y := fun y hy ↦ by
    obtain ⟨a, b, hab⟩ := hT y hy
    refine ⟨b, ?_⟩
    have hax : q (a • x) = 0 := hq_eq.mp (Submodule.smul_mem Kx a (Submodule.subset_span rfl))
    rw [hab, map_add, hax, zero_add, map_smul]
  obtain ⟨y₀, hy₀S, hy₀_not⟩ := exists_mem_not_mem_span_finset hS ({x} : Finset E)
  have hy₀_not' : y₀ ∉ Kx := by simpa [Kx] using hy₀_not
  have hqy₀_ne : q y₀ ≠ 0 := fun h0 ↦ hy₀_not' (hq_eq.mpr h0)
  obtain ⟨β, hβ⟩ := hqT y₀ hy₀S
  have h_out : ∀ y ∈ S, y ∉ Submodule.span 𝕜 ({x, y₀} : Set E) → q (T y) = β • q y := by
    intro y hyS hy_not
    have hqy_not : q y ∉ Submodule.span 𝕜 {q y₀} := by
      intro hmem
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hyc : y - c • y₀ ∈ Kx := hq_eq.mpr (by rw [map_sub, map_smul, hc, sub_self])
      apply hy_not
      have hsub_le : Kx ≤ Submodule.span 𝕜 ({x, y₀} : Set E) :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      have hy₀_mem : c • y₀ ∈ Submodule.span 𝕜 ({x, y₀} : Set E) :=
        Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      simpa using add_mem (hsub_le hyc) hy₀_mem
    obtain ⟨b, hb⟩ := hqT y hyS
    obtain ⟨b', hb'⟩ := hqT (y₀ + y) (add_mem hy₀S hyS)
    have hsum : (b' - β) • q y₀ + (b' - b) • q y = 0 := by
      calc (b' - β) • q y₀ + (b' - b) • q y
          = b' • q (y₀ + y) - (β • q y₀ + b • q y) := by
            rw [map_add, smul_add, sub_smul, sub_smul]; abel
        _ = q (T (y₀ + y)) - (q (T y₀) + q (T y)) := by rw [hb', hβ, hb]
        _ = 0 := by rw [map_add, map_add, sub_self]
    have hb'_eq_b : b' - b = 0 := by
      by_contra hnz
      apply hqy_not
      rw [Submodule.mem_span_singleton]
      refine ⟨-(b' - b)⁻¹ * (b' - β), ?_⟩
      have h1 : (b' - b) • q y = -((b' - β) • q y₀) := eq_neg_of_add_eq_zero_right hsum
      calc (-(b' - b)⁻¹ * (b' - β)) • q y₀
          = (b' - b)⁻¹ • (-((b' - β) • q y₀)) := by
            rw [neg_mul, neg_smul, mul_smul, smul_neg]
        _ = (b' - b)⁻¹ • ((b' - b) • q y) := by rw [← h1]
        _ = q y := inv_smul_smul₀ hnz (q y)
    have hb'_eq_β : b' - β = 0 := by
      rw [hb'_eq_b, zero_smul, add_zero, smul_eq_zero] at hsum
      exact hsum.resolve_right hqy₀_ne
    rw [hb, (sub_eq_zero.mp hb'_eq_b).symm.trans (sub_eq_zero.mp hb'_eq_β)]
  refine ⟨β, fun y hyS ↦ hq_eq.mpr ?_⟩
  rw [map_sub, map_smul, sub_eq_zero]
  by_cases hy_not : y ∉ Submodule.span 𝕜 ({x, y₀} : Set E)
  · exact h_out y hyS hy_not
  · push Not at hy_not
    obtain ⟨y₃, hy₃S, hy₃_not⟩ := exists_mem_not_mem_span_finset hS ({x, y₀} : Finset E)
    have hy₃_not' : y₃ ∉ Submodule.span 𝕜 ({x, y₀} : Set E) := by simpa using hy₃_not
    have hyy₃_not : y + y₃ ∉ Submodule.span 𝕜 ({x, y₀} : Set E) := fun hmem ↦
      hy₃_not' (by simpa using sub_mem hmem hy_not)
    have h1 := h_out y₃ hy₃S hy₃_not'
    have h2 := h_out (y + y₃) (add_mem hyS hy₃S) hyy₃_not
    have hadd : q (T y) + q (T y₃) = β • q y + β • q y₃ := by
      simpa only [map_add, smul_add] using h2
    rw [h1] at hadd
    exact add_right_cancel hadd

private lemma eq_2_13_of_lt_top (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤)
    {x : X} {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) (hfx : f x = 0)
    (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) {N₀ N : ClosedSubmodule 𝕜 X}
    (hxN₀ : x ∈ N₀) (hN : N ∈ 𝒩) (hN₀N : N₀ ≤ N) (hNtop : N < ⊤)
    {y : X} (hyf : f y = 0) (hyN : y ∈ N) :
    ∃ a b : 𝕜, (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) y = a • x + b • y := by
  classical
  have hinf_ann : ¬ FiniteDimensional 𝕜 (BanachNest.dualAnnihilator N).toSubmodule :=
    not_finiteDimensional_dualAnnihilator_of_lt_top h𝒩 hpred hN hNtop
  obtain ⟨g, hgN, hg_not⟩ :=
    exists_mem_not_mem_span_finset hinf_ann ({f} : Finset (StrongDual 𝕜 X))
  have hgN' : g ∈ BanachNest.dualAnnihilator N := hgN
  have hg_not' : g ∉ Submodule.span 𝕜 {f} := by simpa using hg_not
  have hyg : g.smulRight y ∈ BanachNest.nestAlgebra 𝒩 :=
    BanachNest.smulRight_mem_nestAlgebra_of_mem_dualAnnihilator h𝒩 hN hyN hgN'
  have hgx : g x = 0 := BanachNest.mem_dualAnnihilator_iff.mp hgN' x (hN₀N hxN₀)
  have hgy : g y = 0 := BanachNest.mem_dualAnnihilator_iff.mp hgN' y hyN
  have hsum_mem : f.smulRight x + g.smulRight y ∈ BanachNest.nestAlgebra 𝒩 := add_mem hxf hyg
  have hsq_xf : (f.smulRight x) ^ 2 = 0 := BanachNest.smulRight_sq_eq_zero_of_apply_eq_zero hfx
  have hsq_yg : (g.smulRight y) ^ 2 = 0 := BanachNest.smulRight_sq_eq_zero_of_apply_eq_zero hgy
  have hsq_sum : (f.smulRight x + g.smulRight y) ^ 2 = 0 := by
    rw [sq, add_mul, mul_add, mul_add, ← sq, hsq_xf, ← sq, hsq_yg,
      BanachNest.smulRight_mul_smulRight, BanachNest.smulRight_mul_smulRight,
      hyf, hgx, zero_smul, zero_smul]
    simp
  have hnil_xf : (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) * f.smulRight x +
      f.smulRight x * (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) = 0 :=
    congrArg Subtype.val (hnil ⟨f.smulRight x, hxf⟩ ((sq_eq_zero_nestAlgebra_iff hxf).mpr hsq_xf))
  have hnil_yg : (δ ⟨g.smulRight y, hyg⟩ : X →L[𝕜] X) * g.smulRight y +
      g.smulRight y * (δ ⟨g.smulRight y, hyg⟩ : X →L[𝕜] X) = 0 :=
    congrArg Subtype.val (hnil ⟨g.smulRight y, hyg⟩ ((sq_eq_zero_nestAlgebra_iff hyg).mpr hsq_yg))
  have hnil_sum :
      (δ ⟨f.smulRight x + g.smulRight y, hsum_mem⟩ : X →L[𝕜] X) * (f.smulRight x + g.smulRight y) +
        (f.smulRight x + g.smulRight y) *
          (δ ⟨f.smulRight x + g.smulRight y, hsum_mem⟩ : X →L[𝕜] X) = 0 :=
    congrArg Subtype.val (hnil ⟨f.smulRight x + g.smulRight y, hsum_mem⟩
      ((sq_eq_zero_nestAlgebra_iff hsum_mem).mpr hsq_sum))
  rw [coe_delta_add δ hxf hyg] at hnil_sum
  let DA : X →L[𝕜] X := (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X)
  let DB : X →L[𝕜] X := (δ ⟨g.smulRight y, hyg⟩ : X →L[𝕜] X)
  have h210 : DA * g.smulRight y + DB * f.smulRight x +
      g.smulRight y * DA + f.smulRight x * DB = 0 := by
    have hsub : (DA + DB) * (f.smulRight x + g.smulRight y) +
        (f.smulRight x + g.smulRight y) * (DA + DB) - (DA * f.smulRight x + f.smulRight x * DA) -
        (DB * g.smulRight y + g.smulRight y * DB) = 0 := by
      rw [hnil_sum, hnil_xf, hnil_yg, sub_zero, sub_zero]
    rw [← hsub]; noncomm_ring
  obtain ⟨u₁, u₂, hfu₁, hfu₂, hgu₁, hgu₂⟩ := exists_pair_eq_one_eq_zero_of_dual hf0 hg_not'
  let z₁ : X := -u₁ + u₂
  let z₂ : X := u₁ + u₂
  have hev₁ : DA y - DB x + g (DA z₁) • y + f (DB z₁) • x = 0 := by
    simpa [z₁, hfu₁, hfu₂, hgu₁, hgu₂, mul_apply_eq_comp, sub_eq_add_neg, add_assoc] using
      DFunLike.congr_fun h210 z₁
  have hev₂ : DA y + DB x + g (DA z₂) • y + f (DB z₂) • x = 0 := by
    simpa [z₂, hfu₁, hfu₂, hgu₁, hgu₂, mul_apply_eq_comp, add_assoc] using
      DFunLike.congr_fun h210 z₂
  have hcomb : (2 : 𝕜) • DA y + (g (DA z₁) + g (DA z₂)) • y +
      (f (DB z₁) + f (DB z₂)) • x = 0 := by
    have hev₁₂ := congrArg₂ (· + ·) hev₁ hev₂
    rw [add_zero] at hev₁₂
    rw [← hev₁₂, two_smul, add_smul, add_smul]; abel
  refine ⟨-(2 : 𝕜)⁻¹ * (f (DB z₁) + f (DB z₂)), -(2 : 𝕜)⁻¹ * (g (DA z₁) + g (DA z₂)), ?_⟩
  have hinv := congrArg (fun v ↦ (2 : 𝕜)⁻¹ • v) hcomb
  rw [smul_zero, smul_add, smul_add, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
    smul_smul, smul_smul, add_assoc] at hinv
  rw [eq_neg_of_add_eq_zero_left hinv]; module

private lemma extend_ker_of_leftDenseSubspace (h𝒩 : BanachNest.IsNest 𝒩)
    {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) (T : X →L[𝕜] X) (x : X)
    (hdense : ∀ y ∈ (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ BanachNest.leftDenseSubspace 𝒩 :
      Submodule 𝕜 X), T y ∈ Submodule.span 𝕜 {x}) :
    ∀ y : X, f y = 0 → T y ∈ Submodule.span 𝕜 {x} := by
  obtain ⟨w, hwD, hfw⟩ := exists_mem_leftDenseSubspace_apply_eq_one h𝒩 hf0
  let P : X →L[𝕜] X := 1 - f.smulRight w
  have hP_mem : ∀ z ∈ BanachNest.leftDenseSubspace 𝒩,
      P z ∈ (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ BanachNest.leftDenseSubspace 𝒩 :
        Submodule 𝕜 X) := fun z hzD ↦
    ⟨by simp [P, LinearMap.mem_ker, map_sub, map_smul, hfw],
      sub_mem hzD ((BanachNest.leftDenseSubspace 𝒩).smul_mem (f z) hwD)⟩
  have hclosed : IsClosed (T ⁻¹' (Submodule.span 𝕜 {x} : Set X)) :=
    (Submodule.isClosed_of_finiteDimensional (Submodule.span 𝕜 {x})).preimage T.continuous
  intro y hy
  have hy_clos : y ∈ closure (BanachNest.leftDenseSubspace 𝒩 : Set X) :=
    (BanachNest.dense_leftDenseSubspace h𝒩).closure_eq ▸ Set.mem_univ y
  have hPy_clos : P y ∈ closure (P '' (BanachNest.leftDenseSubspace 𝒩 : Set X)) :=
    image_closure_subset_closure_image P.continuous (Set.mem_image_of_mem P hy_clos)
  have himg_sub : P '' (BanachNest.leftDenseSubspace 𝒩 : Set X) ⊆
      T ⁻¹' (Submodule.span 𝕜 {x} : Set X) := by
    rintro _ ⟨z, hzD, rfl⟩; exact hdense (P z) (hP_mem z hzD)
  rw [← show P y = y by simp [P, hy]]
  exact closure_minimal himg_sub hclosed hPy_clos

private lemma eq_of_sub_smul_mem_span {S : Submodule 𝕜 X} (hS : ¬ FiniteDimensional 𝕜 S)
    {s : Finset X} {a b : 𝕜} (h : ∀ y ∈ S, (a - b) • y ∈ Submodule.span 𝕜 (s : Set X)) :
    a = b := by
  by_contra hne
  obtain ⟨y, hyS, hy_not⟩ := exists_mem_not_mem_span_finset hS s
  apply hy_not
  rw [← inv_smul_smul₀ (sub_ne_zero.mpr hne) y]
  exact Submodule.smul_mem _ _ (h y hyS)

section CorePart1

variable (h𝒩 : BanachNest.IsNest 𝒩)
  {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
  (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
  (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)

include h𝒩 hnil hpred hsucc

private lemma exists_beta_of_null_kernel [Nontrivial X]
    {x : X} {f : StrongDual 𝕜 X} (hx0 : x ≠ 0) (hf0 : f ≠ 0) (hfx : f x = 0)
    (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) :
    ∃ β : 𝕜, ∀ y ∈ (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ BanachNest.leftDenseSubspace 𝒩 :
        Submodule 𝕜 X),
      (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) y - β • y ∈ Submodule.span 𝕜 {x} := by
  obtain ⟨N₀, hN₀, hxN₀, hfN₀⟩ := (lemma_2_1 h𝒩 x f).mp hxf
  have hN₀_bot : ⊥ < N₀ := lt_of_le_of_ne bot_le fun h ↦ hx0 (ClosedSubmodule.mem_bot.mp (h ▸ hxN₀))
  have hN₀_pred : BanachNest.predSubspace 𝒩 N₀ ≠ ⊤ := fun htop ↦ hf0 (by
    rw [htop, BanachNest.dualAnnihilator_top] at hfN₀
    exact ClosedSubmodule.mem_bot.mp hfN₀)
  have hN₀top : N₀ < ⊤ := lt_top_of_predSubspace_ne_top hpred hN₀_pred
  have hS : ¬ FiniteDimensional 𝕜
      (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ BanachNest.leftDenseSubspace 𝒩 : Submodule 𝕜 X) := by
    intro hfin
    have hle : (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ N₀.toSubmodule : Submodule 𝕜 X) ≤
        LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ BanachNest.leftDenseSubspace 𝒩 :=
      inf_le_inf_left _ fun z hz ↦ BanachNest.mem_leftDenseSubspace_of_mem hN₀ hN₀_pred hz
    exact not_finiteDimensional_inf_ker h𝒩 hsucc hN₀ hN₀_bot f
      (Submodule.finiteDimensional_of_le hle)
  refine exists_coeff_of_forall_mem_span_add hS
    ((δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) : X →ₗ[𝕜] X) x fun y ⟨hyf, hyD⟩ ↦ ?_
  obtain ⟨M, hM, hMp, hyM⟩ := (BanachNest.mem_leftDenseSubspace_iff h𝒩).mp hyD
  have hMtop : M < ⊤ := lt_top_of_predSubspace_ne_top hpred hMp
  rcases h𝒩.total hN₀ hM with hle | hle
  · exact eq_2_13_of_lt_top h𝒩 hnil hpred hf0 hfx hxf hxN₀ hM hle hMtop
      (LinearMap.mem_ker.mp hyf) hyM
  · exact eq_2_13_of_lt_top h𝒩 hnil hpred hf0 hfx hxf hxN₀ hN₀ le_rfl hN₀top
      (LinearMap.mem_ker.mp hyf) (hle hyM)

private noncomputable def betaFnNontrivial [Nontrivial X] (x : X) (f : StrongDual 𝕜 X) : 𝕜 := by
  classical
  exact if h : x ≠ 0 ∧ f ≠ 0 ∧ f x = 0 ∧ f.smulRight x ∈ BanachNest.nestAlgebra 𝒩
    then Classical.choose (exists_beta_of_null_kernel h𝒩 hnil hpred hsucc h.1 h.2.1 h.2.2.1 h.2.2.2)
    else 0

private lemma betaFnNontrivial_ker [Nontrivial X]
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (x : X) (f : StrongDual 𝕜 X) (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    (y : X) (hy : f y = 0) :
    (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) y -
        betaFnNontrivial h𝒩 hnil hpred hsucc x f • y ∈ Submodule.span 𝕜 {x} := by
  classical
  by_cases h : x ≠ 0 ∧ f ≠ 0 ∧ f x = 0 ∧ f.smulRight x ∈ BanachNest.nestAlgebra 𝒩
  · have hβ_eq : betaFnNontrivial h𝒩 hnil hpred hsucc x f = Classical.choose
        (exists_beta_of_null_kernel h𝒩 hnil hpred hsucc h.1 h.2.1 h.2.2.1 h.2.2.2) := by
      dsimp only [betaFnNontrivial]; split_ifs with h'
      · rfl
      · exact absurd h h'
    have hdense := Classical.choose_spec
      (exists_beta_of_null_kernel h𝒩 hnil hpred hsucc h.1 h.2.1 h.2.2.1 h.2.2.2)
    rw [hβ_eq]
    let T : X →L[𝕜] X := (δ ⟨f.smulRight x, h.2.2.2⟩ : X →L[𝕜] X) -
      Classical.choose
        (exists_beta_of_null_kernel h𝒩 hnil hpred hsucc h.1 h.2.1 h.2.2.1 h.2.2.2) •
        (1 : X →L[𝕜] X)
    exact extend_ker_of_leftDenseSubspace h𝒩 h.2.1 T x hdense y hy
  · have hβ0 : betaFnNontrivial h𝒩 hnil hpred hsucc x f = 0 := by
      dsimp only [betaFnNontrivial]; split_ifs with h'
      · exact absurd h' h
      · rfl
    rw [hβ0, zero_smul, sub_zero]
    by_cases hx0 : x = 0
    · have hsub : (⟨f.smulRight x, hxf⟩ : BanachNest.nestAlgebra 𝒩) = ⟨0, zero_mem _⟩ :=
        Subtype.ext (by simp [hx0])
      rw [hsub, coe_delta_zero]; simp
    · by_cases hf0 : f = 0
      · have hsub : (⟨f.smulRight x, hxf⟩ : BanachNest.nestAlgebra 𝒩) = ⟨0, zero_mem _⟩ :=
          Subtype.ext (by simp [hf0])
        rw [hsub, coe_delta_zero]; simp
      · have hfx_ne : f x ≠ 0 := fun hfx0 ↦ h ⟨hx0, hf0, hfx0, hxf⟩
        let c : 𝕜 := (f x)⁻¹
        let P : X →L[𝕜] X := f.smulRight (c • x)
        have hP_eq : P = c • f.smulRight x := by ext z; simp [P, c, smul_smul, mul_comm]
        have hP_mem : P ∈ BanachNest.nestAlgebra 𝒩 := by
          rw [hP_eq]; exact (BanachNest.nestAlgebra 𝒩).smul_mem hxf c
        have hP_idem : IsIdempotentElem (⟨P, hP_mem⟩ : BanachNest.nestAlgebra 𝒩) :=
          (isIdempotentElem_nestAlgebra_iff hP_mem).mpr
            (BanachNest.isIdempotentElem_smulRight_of_apply_eq_one
              (by simp [c, map_smul, inv_mul_cancel₀ hfx_ne]))
        have hid := congrArg Subtype.val (hidem ⟨P, hP_mem⟩ hP_idem)
        have hid_y := DFunLike.congr_fun hid y
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, add_apply, mul_apply_eq_comp,
          show P y = 0 by simp [P, hy], map_zero, zero_add] at hid_y
        have hP_span : (δ ⟨P, hP_mem⟩ : X →L[𝕜] X) y ∈ Submodule.span 𝕜 {x} := by
          rw [hid_y]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ c (Submodule.subset_span rfl))
        have hd_eq : (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) =
            f x • (δ ⟨P, hP_mem⟩ : X →L[𝕜] X) := by
          have hsub : (⟨f.smulRight x, hxf⟩ : BanachNest.nestAlgebra 𝒩) =
              ⟨f x • P, (BanachNest.nestAlgebra 𝒩).smul_mem hP_mem (f x)⟩ :=
            Subtype.ext (show f.smulRight x = f x • P by
              rw [hP_eq, smul_smul, mul_inv_cancel₀ hfx_ne, one_smul])
          rw [hsub, coe_delta_smul]
        rw [hd_eq, smul_apply]
        exact Submodule.smul_mem _ (f x) hP_span

private lemma betaFnNontrivial_bilinear [Nontrivial X]
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P) :
    let β := betaFnNontrivial h𝒩 hnil hpred hsucc
    (∀ x₁ x₂ : X, ∀ f : StrongDual 𝕜 X,
      f.smulRight x₁ ∈ BanachNest.nestAlgebra 𝒩 →
      f.smulRight x₂ ∈ BanachNest.nestAlgebra 𝒩 → β (x₁ + x₂) f = β x₁ f + β x₂ f) ∧
    (∀ (c : 𝕜) (x : X) (f : StrongDual 𝕜 X),
      f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 → β (c • x) f = c * β x f) ∧
    (∀ x : X, ∀ f₁ f₂ : StrongDual 𝕜 X,
      f₁.smulRight x ∈ BanachNest.nestAlgebra 𝒩 →
      f₂.smulRight x ∈ BanachNest.nestAlgebra 𝒩 → β x (f₁ + f₂) = β x f₁ + β x f₂) ∧
    (∀ (c : 𝕜) (x : X) (f : StrongDual 𝕜 X),
      f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 → β x (c • f) = c * β x f) ∧
    (∀ (x : X) (f : StrongDual 𝕜 X),
      x = 0 ∨ f = 0 ∨ f x ≠ 0 ∨ f.smulRight x ∉ BanachNest.nestAlgebra 𝒩 → β x f = 0) := by
  classical
  intro β
  have hker := betaFnNontrivial_ker h𝒩 hnil hpred hsucc hidem
  have hβ0 : ∀ (x : X) (f : StrongDual 𝕜 X),
      x = 0 ∨ f = 0 ∨ f x ≠ 0 ∨ f.smulRight x ∉ BanachNest.nestAlgebra 𝒩 → β x f = 0 := by
    intro x f h
    have hnot : ¬ (x ≠ 0 ∧ f ≠ 0 ∧ f x = 0 ∧ f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) := by
      rcases h with rfl | rfl | hne | hnot <;> simp [*]
    dsimp only [β, betaFnNontrivial]; split_ifs with h'
    · exact absurd h' hnot
    · rfl
  have hinf_top : ¬ FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 X) := not_finiteDimensional_top h𝒩 hsucc
  have hinf_ker : ∀ f : StrongDual 𝕜 X, ¬ FiniteDimensional 𝕜 (LinearMap.ker (f : X →ₗ[𝕜] 𝕜)) :=
    fun f ↦ by
      have heq : (LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ⊓ (⊤ : Submodule 𝕜 X) : Submodule 𝕜 X) =
          LinearMap.ker (f : X →ₗ[𝕜] 𝕜) := inf_top_eq _
      rw [← heq]; exact not_finiteDimensional_ker_inf hinf_top f
  refine ⟨?_, ?_, ?_, ?_, hβ0⟩
  · intro x₁ x₂ f h₁ h₂
    have h12 := smulRight_add_left_mem h₁ h₂
    refine eq_of_sub_smul_mem_span (hinf_ker f) (s := {x₁, x₂}) fun y hy_ker ↦ ?_
    have hfy : f y = 0 := LinearMap.mem_ker.mp hy_ker
    have hs1 : (δ ⟨f.smulRight x₁, h₁⟩ : X →L[𝕜] X) y - β x₁ f • y ∈
        Submodule.span 𝕜 ({x₁, x₂} : Finset X) :=
      Submodule.span_mono (by simp) (hker x₁ f h₁ y hfy)
    have hs2 : (δ ⟨f.smulRight x₂, h₂⟩ : X →L[𝕜] X) y - β x₂ f • y ∈
        Submodule.span 𝕜 ({x₁, x₂} : Finset X) :=
      Submodule.span_mono (by simp) (hker x₂ f h₂ y hfy)
    have hs12 : (δ ⟨f.smulRight (x₁ + x₂), h12⟩ : X →L[𝕜] X) y - β (x₁ + x₂) f • y ∈
        Submodule.span 𝕜 ({x₁, x₂} : Finset X) := by
      refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_) (hker (x₁ + x₂) f h12 y hfy)
      exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    have hd_eq : (δ ⟨f.smulRight (x₁ + x₂), h12⟩ : X →L[𝕜] X) =
        (δ ⟨f.smulRight x₁, h₁⟩ : X →L[𝕜] X) + (δ ⟨f.smulRight x₂, h₂⟩ : X →L[𝕜] X) := by
      have hsub : (⟨f.smulRight (x₁ + x₂), h12⟩ : BanachNest.nestAlgebra 𝒩) =
          ⟨f.smulRight x₁ + f.smulRight x₂, add_mem h₁ h₂⟩ :=
        Subtype.ext (by ext z; simp [smul_add])
      rw [hsub, coe_delta_add]
    have heq : (β (x₁ + x₂) f - (β x₁ f + β x₂ f)) • y =
        ((δ ⟨f.smulRight x₁, h₁⟩ : X →L[𝕜] X) y - β x₁ f • y) +
          ((δ ⟨f.smulRight x₂, h₂⟩ : X →L[𝕜] X) y - β x₂ f • y) -
          ((δ ⟨f.smulRight (x₁ + x₂), h12⟩ : X →L[𝕜] X) y - β (x₁ + x₂) f • y) := by
      rw [hd_eq, add_apply]; module
    rw [heq]; exact sub_mem (add_mem hs1 hs2) hs12
  · intro c x f hxf
    have hcx := smulRight_smul_left_mem c hxf
    refine eq_of_sub_smul_mem_span (hinf_ker f) (s := {x}) fun y hy_ker ↦ ?_
    have hfy : f y = 0 := LinearMap.mem_ker.mp hy_ker
    have hs1 := hker x f hxf y hfy
    have hs2 : (δ ⟨f.smulRight (c • x), hcx⟩ : X →L[𝕜] X) y - β (c • x) f • y ∈
        Submodule.span 𝕜 {x} := by
      refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_) (hker (c • x) f hcx y hfy)
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have hd_eq : (δ ⟨f.smulRight (c • x), hcx⟩ : X →L[𝕜] X) =
        c • (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) := by
      have hsub : (⟨f.smulRight (c • x), hcx⟩ : BanachNest.nestAlgebra 𝒩) =
          ⟨c • f.smulRight x, (BanachNest.nestAlgebra 𝒩).smul_mem hxf c⟩ :=
        Subtype.ext (by ext z; simp [smul_smul, mul_comm])
      rw [hsub, coe_delta_smul]
    have heq : (β (c • x) f - c * β x f) • y =
        c • ((δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) y - β x f • y) -
          ((δ ⟨f.smulRight (c • x), hcx⟩ : X →L[𝕜] X) y - β (c • x) f • y) := by
      rw [hd_eq, smul_apply]; module
    rw [heq]; simpa using sub_mem (Submodule.smul_mem _ c hs1) hs2
  · intro x f₁ f₂ h₁ h₂
    have h12 := smulRight_add_right_mem h₁ h₂
    have hinf12 : ¬ FiniteDimensional 𝕜
        (LinearMap.ker (f₁ : X →ₗ[𝕜] 𝕜) ⊓ LinearMap.ker (f₂ : X →ₗ[𝕜] 𝕜) : Submodule 𝕜 X) :=
      not_finiteDimensional_ker_inf (hinf_ker f₂) f₁
    refine eq_of_sub_smul_mem_span hinf12 (s := {x}) fun y hy_ker ↦ ?_
    have hf₁y : f₁ y = 0 := LinearMap.mem_ker.mp hy_ker.1
    have hf₂y : f₂ y = 0 := LinearMap.mem_ker.mp hy_ker.2
    have hd_eq : (δ ⟨(f₁ + f₂).smulRight x, h12⟩ : X →L[𝕜] X) =
        (δ ⟨f₁.smulRight x, h₁⟩ : X →L[𝕜] X) + (δ ⟨f₂.smulRight x, h₂⟩ : X →L[𝕜] X) := by
      have hsub : (⟨(f₁ + f₂).smulRight x, h12⟩ : BanachNest.nestAlgebra 𝒩) =
          ⟨f₁.smulRight x + f₂.smulRight x, add_mem h₁ h₂⟩ :=
        Subtype.ext (by ext z; simp [add_smul])
      rw [hsub, coe_delta_add]
    have heq : (β x (f₁ + f₂) - (β x f₁ + β x f₂)) • y =
        ((δ ⟨f₁.smulRight x, h₁⟩ : X →L[𝕜] X) y - β x f₁ • y) +
          ((δ ⟨f₂.smulRight x, h₂⟩ : X →L[𝕜] X) y - β x f₂ • y) -
          ((δ ⟨(f₁ + f₂).smulRight x, h12⟩ : X →L[𝕜] X) y - β x (f₁ + f₂) • y) := by
      rw [hd_eq, add_apply]; module
    rw [heq]
    simpa using sub_mem (add_mem (hker x f₁ h₁ y hf₁y) (hker x f₂ h₂ y hf₂y))
      (hker x (f₁ + f₂) h12 y (by simp [hf₁y, hf₂y]))
  · intro c x f hxf
    have hcf := smulRight_smul_right_mem c hxf
    refine eq_of_sub_smul_mem_span (hinf_ker f) (s := {x}) fun y hy_ker ↦ ?_
    have hfy : f y = 0 := LinearMap.mem_ker.mp hy_ker
    have hd_eq : (δ ⟨(c • f).smulRight x, hcf⟩ : X →L[𝕜] X) =
        c • (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) := by
      have hsub : (⟨(c • f).smulRight x, hcf⟩ : BanachNest.nestAlgebra 𝒩) =
          ⟨c • f.smulRight x, (BanachNest.nestAlgebra 𝒩).smul_mem hxf c⟩ :=
        Subtype.ext (by ext z; simp [smul_smul])
      rw [hsub, coe_delta_smul]
    have heq : (β x (c • f) - c * β x f) • y =
        c • ((δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) y - β x f • y) -
          ((δ ⟨(c • f).smulRight x, hcf⟩ : X →L[𝕜] X) y - β x (c • f) • y) := by
      rw [hd_eq, smul_apply]; module
    rw [heq]
    simpa using sub_mem (Submodule.smul_mem _ c (hker x f hxf y hfy))
      (hker x (c • f) hcf y (by simp [hfy]))

end CorePart1

/-- **Lemma 2.4(1)** (`main.tex:472-476`): under `X₋ = X` and `{0}₊ = {0}`, there exists a
partial-bilinear scalar map `β : X → StrongDual 𝕜 X → 𝕜` (vanishing when `x = 0`, `f = 0`,
`f x ≠ 0`, or `f.smulRight x ∉ Alg 𝒩`) such that `(δ(f.smulRight x) - β x f • 1) y ∈ span {x}`
for all `f.smulRight x ∈ Alg 𝒩` and `y ∈ ker f`. -/
theorem lemma_2_4_part1
    (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥) :
    ∃ β : X → StrongDual 𝕜 X → 𝕜,
      (∀ x₁ x₂ : X, ∀ f : StrongDual 𝕜 X,
        f.smulRight x₁ ∈ BanachNest.nestAlgebra 𝒩 →
        f.smulRight x₂ ∈ BanachNest.nestAlgebra 𝒩 →
        β (x₁ + x₂) f = β x₁ f + β x₂ f) ∧
      (∀ (c : 𝕜) (x : X) (f : StrongDual 𝕜 X),
        f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 →
        β (c • x) f = c * β x f) ∧
      (∀ x : X, ∀ f₁ f₂ : StrongDual 𝕜 X,
        f₁.smulRight x ∈ BanachNest.nestAlgebra 𝒩 →
        f₂.smulRight x ∈ BanachNest.nestAlgebra 𝒩 →
        β x (f₁ + f₂) = β x f₁ + β x f₂) ∧
      (∀ (c : 𝕜) (x : X) (f : StrongDual 𝕜 X),
        f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 →
        β x (c • f) = c * β x f) ∧
      (∀ (x : X) (f : StrongDual 𝕜 X),
        x = 0 ∨ f = 0 ∨ f x ≠ 0 ∨ f.smulRight x ∉ BanachNest.nestAlgebra 𝒩 →
        β x f = 0) ∧
      (∀ (x : X) (f : StrongDual 𝕜 X) (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
        (y : X), f y = 0 →
        (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) y - β x f • y ∈ Submodule.span 𝕜 {x}) := by
  by_cases hnt : Nontrivial X
  · refine ⟨betaFnNontrivial h𝒩 hnil hpred hsucc, ?_⟩
    have hbil := betaFnNontrivial_bilinear h𝒩 hnil hpred hsucc hidem
    have hker := betaFnNontrivial_ker h𝒩 hnil hpred hsucc hidem
    exact ⟨hbil.1, hbil.2.1, hbil.2.2.1, hbil.2.2.2.1, hbil.2.2.2.2, hker⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp,
      fun _ _ _ _ ↦ by simp, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ ?_⟩
    rw [Subsingleton.elim (_ - _) 0]; exact zero_mem _

end Lemma24Part1

/-! ### Lemma 2.4(2): Gluing `B : 𝒟₁(𝒩) →ₗ[𝕜] 𝒟₁(𝒩)` and `C : 𝒟₂(𝒩) →ₗ[𝕜] 𝒟₂(𝒩)` -/

section Lemma24Part2

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

private noncomputable def pickLeftOne (h𝒩 : BanachNest.IsNest 𝒩) {f : StrongDual 𝕜 X}
    (hf0 : f ≠ 0) : X :=
  Classical.choose (exists_mem_leftDenseSubspace_apply_eq_one h𝒩 hf0)

private lemma pickLeftOne_mem (h𝒩 : BanachNest.IsNest 𝒩) {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) :
    pickLeftOne h𝒩 hf0 ∈ BanachNest.leftDenseSubspace 𝒩 :=
  (Classical.choose_spec (exists_mem_leftDenseSubspace_apply_eq_one h𝒩 hf0)).1

private lemma pickLeftOne_apply (h𝒩 : BanachNest.IsNest 𝒩) {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) :
    f (pickLeftOne h𝒩 hf0) = 1 :=
  (Classical.choose_spec (exists_mem_leftDenseSubspace_apply_eq_one h𝒩 hf0)).2

private lemma exists_witness_of_mem_rightAnnihilatorSubspace [Nontrivial X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤)
    {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) (hfD : f ∈ BanachNest.rightAnnihilatorSubspace 𝒩) :
    ∃ N ∈ 𝒩, ⊥ < N ∧ N < ⊤ ∧ f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 N) := by
  obtain ⟨N, hN, hN_ne, hfN⟩ := (BanachNest.mem_rightAnnihilatorSubspace_iff h𝒩).mp hfD
  have hpred_ne : BanachNest.predSubspace 𝒩 N ≠ ⊤ := fun htop ↦ hf0 (by
    rw [htop, BanachNest.dualAnnihilator_top] at hfN; exact ClosedSubmodule.mem_bot.mp hfN)
  exact ⟨N, hN, lt_of_le_of_ne bot_le hN_ne.symm, lt_top_of_predSubspace_ne_top hpred hpred_ne, hfN⟩

private lemma exists_nonzero_rankOne_of_mem_rightAnnihilatorSubspace [Nontrivial X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤)
    {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) (hfD : f ∈ BanachNest.rightAnnihilatorSubspace 𝒩) :
    ∃ x : X, x ≠ 0 ∧ f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 := by
  obtain ⟨N, hN, hN_bot, -, hfN⟩ :=
    exists_witness_of_mem_rightAnnihilatorSubspace h𝒩 hpred hf0 hfD
  obtain ⟨x, hxN, hx0⟩ := exists_mem_ne_zero_of_bot_lt hN_bot
  exact ⟨x, hx0, (lemma_2_1 h𝒩 x f).mpr ⟨N, hN, hxN, hfN⟩⟩

private lemma exists_base_dual [Nontrivial X] (h𝒩 : BanachNest.IsNest 𝒩)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) :
    ∃ f₀ : StrongDual 𝕜 X, f₀ ≠ 0 ∧ f₀ ∈ BanachNest.rightAnnihilatorSubspace 𝒩 := by
  obtain ⟨N₀, hN₀, hN₀_bot, hN₀_top⟩ := h𝒩.exists_nontrivial_of_predSubspace_eq_top hpred
  obtain ⟨f₀, hf₀_ann, hf₀_ne⟩ := BanachNest.exists_ne_zero_mem_dualAnnihilator_of_lt_top hN₀_top
  exact ⟨f₀, hf₀_ne, BanachNest.mem_rightAnnihilatorSubspace_of_mem hN₀ hN₀_bot.ne'
    (BanachNest.dualAnnihilator_anti (BanachNest.predSubspace_le 𝒩 N₀) hf₀_ann)⟩

private noncomputable def baseDual [Nontrivial X] (h𝒩 : BanachNest.IsNest 𝒩)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) : StrongDual 𝕜 X :=
  Classical.choose (exists_base_dual h𝒩 hpred)

private lemma baseDual_ne_zero [Nontrivial X] (h𝒩 : BanachNest.IsNest 𝒩)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) : baseDual h𝒩 hpred ≠ 0 :=
  (Classical.choose_spec (exists_base_dual h𝒩 hpred)).1

private lemma baseDual_mem [Nontrivial X] (h𝒩 : BanachNest.IsNest 𝒩)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) :
    baseDual h𝒩 hpred ∈ BanachNest.rightAnnihilatorSubspace 𝒩 :=
  (Classical.choose_spec (exists_base_dual h𝒩 hpred)).2

private lemma exists_dual_compatible_with_left [Nontrivial X] (h𝒩 : BanachNest.IsNest 𝒩)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) {x : X} (hx : x ∈ BanachNest.leftDenseSubspace 𝒩) :
    ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ f ∈ BanachNest.rightAnnihilatorSubspace 𝒩 ∧
      f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 := by
  obtain ⟨M₀, hM₀, hM₀_bot, hM₀_top⟩ := h𝒩.exists_nontrivial_of_predSubspace_eq_top hpred
  obtain ⟨N, hN, hNp, hxN⟩ := (BanachNest.mem_leftDenseSubspace_iff h𝒩).mp hx
  obtain ⟨K, hK, hK_top, hNK, hM₀K⟩ :=
    sup_mem_of_nest h𝒩 hN hM₀ (lt_top_of_predSubspace_ne_top hpred hNp) hM₀_top
  obtain ⟨f, hfK, hf0⟩ := BanachNest.exists_ne_zero_mem_dualAnnihilator_of_lt_top hK_top
  have hfK_pred := BanachNest.dualAnnihilator_anti (BanachNest.predSubspace_le 𝒩 K) hfK
  exact ⟨f, hf0, BanachNest.mem_rightAnnihilatorSubspace_of_mem hK
      (lt_of_lt_of_le hM₀_bot hM₀K).ne' hfK_pred,
    BanachNest.smulRight_mem_nestAlgebra_of_mem_dualAnnihilator h𝒩 hK (hNK hxN) hfK⟩

section CorePart2

variable [Nontrivial X] (h𝒩 : BanachNest.IsNest 𝒩)
  {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
  (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
  (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)

include h𝒩 hnil hpred hsucc

private noncomputable def deltaMinusBeta (x : X) (f : StrongDual 𝕜 X)
    (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) : X →L[𝕜] X :=
  (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) -
    betaFnNontrivial h𝒩 hnil hpred hsucc x f • (1 : X →L[𝕜] X)

private lemma deltaMinusBeta_mem_nestAlgebra {x : X} {f : StrongDual 𝕜 X}
    (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) :
    deltaMinusBeta h𝒩 hnil hpred hsucc x f hxf ∈ BanachNest.nestAlgebra 𝒩 :=
  sub_mem (δ ⟨f.smulRight x, hxf⟩).2 ((BanachNest.nestAlgebra 𝒩).smul_mem (one_mem _) _)

private noncomputable def localB {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) (u : X)
    (huf : f.smulRight u ∈ BanachNest.nestAlgebra 𝒩) : X :=
  deltaMinusBeta h𝒩 hnil hpred hsucc u f huf (pickLeftOne h𝒩 hf0)

private lemma localB_mem_leftDenseSubspace {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) (u : X)
    (huf : f.smulRight u ∈ BanachNest.nestAlgebra 𝒩) :
    localB h𝒩 hnil hpred hsucc hf0 u huf ∈ BanachNest.leftDenseSubspace 𝒩 :=
  BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra
    (deltaMinusBeta_mem_nestAlgebra h𝒩 hnil hpred hsucc huf) (pickLeftOne_mem h𝒩 hf0)

private noncomputable def localPhiXF {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) {x : X} (hx0 : x ≠ 0)
    (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) : StrongDual 𝕜 X :=
  let hx_bot : x ∉ (⊥ : ClosedSubmodule 𝕜 X) := fun h ↦ hx0 (ClosedSubmodule.mem_bot.mp h)
  let gx := Classical.choose (BanachNest.exists_mem_dualAnnihilator_apply_eq_one hx_bot)
  gx.comp ((deltaMinusBeta h𝒩 hnil hpred hsucc x f hxf).comp
    (1 - f.smulRight (pickLeftOne h𝒩 hf0)))

private noncomputable def localPhi {f : StrongDual 𝕜 X} (hf0 : f ≠ 0)
    (hfD : f ∈ BanachNest.rightAnnihilatorSubspace 𝒩) : StrongDual 𝕜 X :=
  let h := exists_nonzero_rankOne_of_mem_rightAnnihilatorSubspace h𝒩 hpred hf0 hfD
  localPhiXF h𝒩 hnil hpred hsucc hf0 (Classical.choose_spec h).1 (Classical.choose_spec h).2

end CorePart2

section GluingPart2

variable [Nontrivial X] (h𝒩 : BanachNest.IsNest 𝒩)
  {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
  (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
  (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
  (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)

include h𝒩 hidem hnil hpred hsucc

private lemma deltaMinusBeta_add_left {x₁ x₂ : X} {f : StrongDual 𝕜 X}
    (h₁ : f.smulRight x₁ ∈ BanachNest.nestAlgebra 𝒩)
    (h₂ : f.smulRight x₂ ∈ BanachNest.nestAlgebra 𝒩)
    (h12 : f.smulRight (x₁ + x₂) ∈ BanachNest.nestAlgebra 𝒩) :
    deltaMinusBeta h𝒩 hnil hpred hsucc (x₁ + x₂) f h12 =
      deltaMinusBeta h𝒩 hnil hpred hsucc x₁ f h₁ +
        deltaMinusBeta h𝒩 hnil hpred hsucc x₂ f h₂ := by
  have hbil := (betaFnNontrivial_bilinear h𝒩 hnil hpred hsucc hidem).1 x₁ x₂ f h₁ h₂
  have hd_eq : (δ ⟨f.smulRight (x₁ + x₂), h12⟩ : X →L[𝕜] X) =
      (δ ⟨f.smulRight x₁, h₁⟩ : X →L[𝕜] X) + (δ ⟨f.smulRight x₂, h₂⟩ : X →L[𝕜] X) := by
    have hsub : (⟨f.smulRight (x₁ + x₂), h12⟩ : BanachNest.nestAlgebra 𝒩) =
        ⟨f.smulRight x₁ + f.smulRight x₂, add_mem h₁ h₂⟩ :=
      Subtype.ext (by ext z; simp [smul_add])
    rw [hsub, coe_delta_add]
  simp only [deltaMinusBeta, hd_eq, hbil, add_smul]; abel

private lemma deltaMinusBeta_smul_left (c : 𝕜) {x : X} {f : StrongDual 𝕜 X}
    (hx : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    (hcx : f.smulRight (c • x) ∈ BanachNest.nestAlgebra 𝒩) :
    deltaMinusBeta h𝒩 hnil hpred hsucc (c • x) f hcx =
      c • deltaMinusBeta h𝒩 hnil hpred hsucc x f hx := by
  have hbil := (betaFnNontrivial_bilinear h𝒩 hnil hpred hsucc hidem).2.1 c x f hx
  have hd_eq : (δ ⟨f.smulRight (c • x), hcx⟩ : X →L[𝕜] X) =
      c • (δ ⟨f.smulRight x, hx⟩ : X →L[𝕜] X) := by
    have hsub : (⟨f.smulRight (c • x), hcx⟩ : BanachNest.nestAlgebra 𝒩) =
        ⟨c • f.smulRight x, (BanachNest.nestAlgebra 𝒩).smul_mem hx c⟩ :=
      Subtype.ext (by ext z; simp [smul_smul, mul_comm])
    rw [hsub, coe_delta_smul]
  simp only [deltaMinusBeta, hd_eq, hbil, smul_sub, smul_smul]

private lemma deltaMinusBeta_add_right {x : X} {f₁ f₂ : StrongDual 𝕜 X}
    (h₁ : f₁.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    (h₂ : f₂.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    (h12 : (f₁ + f₂).smulRight x ∈ BanachNest.nestAlgebra 𝒩) :
    deltaMinusBeta h𝒩 hnil hpred hsucc x (f₁ + f₂) h12 =
      deltaMinusBeta h𝒩 hnil hpred hsucc x f₁ h₁ +
        deltaMinusBeta h𝒩 hnil hpred hsucc x f₂ h₂ := by
  have hbil := (betaFnNontrivial_bilinear h𝒩 hnil hpred hsucc hidem).2.2.1 x f₁ f₂ h₁ h₂
  have hd_eq : (δ ⟨(f₁ + f₂).smulRight x, h12⟩ : X →L[𝕜] X) =
      (δ ⟨f₁.smulRight x, h₁⟩ : X →L[𝕜] X) + (δ ⟨f₂.smulRight x, h₂⟩ : X →L[𝕜] X) := by
    have hsub : (⟨(f₁ + f₂).smulRight x, h12⟩ : BanachNest.nestAlgebra 𝒩) =
        ⟨f₁.smulRight x + f₂.smulRight x, add_mem h₁ h₂⟩ :=
      Subtype.ext (by ext z; simp [add_smul])
    rw [hsub, coe_delta_add]
  simp only [deltaMinusBeta, hd_eq, hbil, add_smul]; abel

private lemma deltaMinusBeta_smul_right (c : 𝕜) {x : X} {f : StrongDual 𝕜 X}
    (hf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    (hcf : (c • f).smulRight x ∈ BanachNest.nestAlgebra 𝒩) :
    deltaMinusBeta h𝒩 hnil hpred hsucc x (c • f) hcf =
      c • deltaMinusBeta h𝒩 hnil hpred hsucc x f hf := by
  have hbil := (betaFnNontrivial_bilinear h𝒩 hnil hpred hsucc hidem).2.2.2.1 c x f hf
  have hd_eq : (δ ⟨(c • f).smulRight x, hcf⟩ : X →L[𝕜] X) =
      c • (δ ⟨f.smulRight x, hf⟩ : X →L[𝕜] X) := by
    have hsub : (⟨(c • f).smulRight x, hcf⟩ : BanachNest.nestAlgebra 𝒩) =
        ⟨c • f.smulRight x, (BanachNest.nestAlgebra 𝒩).smul_mem hf c⟩ :=
      Subtype.ext (by ext z; simp [smul_smul])
    rw [hsub, coe_delta_smul]
  simp only [deltaMinusBeta, hd_eq, hbil, smul_sub, smul_smul]

private lemma deltaMinusBeta_zero_left (f : StrongDual 𝕜 X)
    (h0 : f.smulRight (0 : X) ∈ BanachNest.nestAlgebra 𝒩) :
    deltaMinusBeta h𝒩 hnil hpred hsucc 0 f h0 = 0 := by
  have hβ0 := (betaFnNontrivial_bilinear h𝒩 hnil hpred hsucc hidem).2.2.2.2 0 f (Or.inl rfl)
  have hsub : (⟨f.smulRight 0, h0⟩ : BanachNest.nestAlgebra 𝒩) = ⟨0, zero_mem _⟩ :=
    Subtype.ext (by simp)
  simp [deltaMinusBeta, hβ0, coe_delta_zero]

private lemma localB_add {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) {u₁ u₂ : X}
    (h₁ : f.smulRight u₁ ∈ BanachNest.nestAlgebra 𝒩)
    (h₂ : f.smulRight u₂ ∈ BanachNest.nestAlgebra 𝒩)
    (h12 : f.smulRight (u₁ + u₂) ∈ BanachNest.nestAlgebra 𝒩) :
    localB h𝒩 hnil hpred hsucc hf0 (u₁ + u₂) h12 =
      localB h𝒩 hnil hpred hsucc hf0 u₁ h₁ + localB h𝒩 hnil hpred hsucc hf0 u₂ h₂ := by
  simp only [localB, deltaMinusBeta_add_left h𝒩 hidem hnil hpred hsucc h₁ h₂ h12, add_apply]

private lemma deltaMinusBeta_eq_localB_add_localPhiXF {f : StrongDual 𝕜 X} (hf0 : f ≠ 0)
    {x : X} (hx0 : x ≠ 0) (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) :
    deltaMinusBeta h𝒩 hnil hpred hsucc x f hxf =
      f.smulRight (localB h𝒩 hnil hpred hsucc hf0 x hxf) +
        (localPhiXF h𝒩 hnil hpred hsucc hf0 hx0 hxf).smulRight x := by
  have hx_bot : x ∉ (⊥ : ClosedSubmodule 𝕜 X) := fun h ↦ hx0 (ClosedSubmodule.mem_bot.mp h)
  have hgx : (Classical.choose (BanachNest.exists_mem_dualAnnihilator_apply_eq_one hx_bot)) x = 1 :=
    (Classical.choose_spec (BanachNest.exists_mem_dualAnnihilator_apply_eq_one hx_bot)).2
  ext y
  let w := pickLeftOne h𝒩 hf0
  have hker_y : f (y - f y • w) = 0 := by simp [w, map_sub, map_smul, pickLeftOne_apply h𝒩 hf0]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (betaFnNontrivial_ker h𝒩 hnil hpred hsucc hidem x f hxf (y - f y • w) hker_y)
  have hΔ_ker : deltaMinusBeta h𝒩 hnil hpred hsucc x f hxf (y - f y • w) = c • x := by
    simpa only [deltaMinusBeta, sub_apply, smul_apply, one_apply_eq_self] using hc.symm
  have hphi_eq : localPhiXF h𝒩 hnil hpred hsucc hf0 hx0 hxf y = c := by
    dsimp only [localPhiXF, comp_apply]
    rw [show (1 - f.smulRight w) y = y - f y • w by simp, hΔ_ker, map_smul, hgx,
      smul_eq_mul, mul_one]
  calc deltaMinusBeta h𝒩 hnil hpred hsucc x f hxf y
      = deltaMinusBeta h𝒩 hnil hpred hsucc x f hxf ((y - f y • w) + f y • w) := by
        rw [sub_add_cancel]
    _ = deltaMinusBeta h𝒩 hnil hpred hsucc x f hxf (y - f y • w) +
          f y • deltaMinusBeta h𝒩 hnil hpred hsucc x f hxf w := by rw [map_add, map_smul]
    _ = c • x + f y • localB h𝒩 hnil hpred hsucc hf0 x hxf := by rw [hΔ_ker]; rfl
    _ = _ := by simp [hphi_eq, add_comm]

private lemma localPhiXF_indep_of_not_mem_span {f : StrongDual 𝕜 X} (hf0 : f ≠ 0)
    {x₁ x₂ : X} (hx₁0 : x₁ ≠ 0) (hx₂0 : x₂ ≠ 0) (hx₂_not : x₂ ∉ Submodule.span 𝕜 {x₁})
    (hx₁ : f.smulRight x₁ ∈ BanachNest.nestAlgebra 𝒩)
    (hx₂ : f.smulRight x₂ ∈ BanachNest.nestAlgebra 𝒩) :
    localPhiXF h𝒩 hnil hpred hsucc hf0 hx₁0 hx₁ =
      localPhiXF h𝒩 hnil hpred hsucc hf0 hx₂0 hx₂ := by
  have h12_ne : x₁ + x₂ ≠ 0 := fun h0 ↦ hx₂_not (by
    rw [eq_neg_of_add_eq_zero_right h0]; exact neg_mem (Submodule.subset_span rfl))
  have h12 := smulRight_add_left_mem hx₁ hx₂
  have hadd := deltaMinusBeta_add_left h𝒩 hidem hnil hpred hsucc hx₁ hx₂ h12
  rw [deltaMinusBeta_eq_localB_add_localPhiXF h𝒩 hidem hnil hpred hsucc hf0 h12_ne h12,
    deltaMinusBeta_eq_localB_add_localPhiXF h𝒩 hidem hnil hpred hsucc hf0 hx₁0 hx₁,
    deltaMinusBeta_eq_localB_add_localPhiXF h𝒩 hidem hnil hpred hsucc hf0 hx₂0 hx₂,
    localB_add h𝒩 hidem hnil hpred hsucc hf0 hx₁ hx₂ h12] at hadd
  have hsum :
      (localPhiXF h𝒩 hnil hpred hsucc hf0 h12_ne h12 -
          localPhiXF h𝒩 hnil hpred hsucc hf0 hx₁0 hx₁).smulRight x₁ +
        (localPhiXF h𝒩 hnil hpred hsucc hf0 h12_ne h12 -
          localPhiXF h𝒩 hnil hpred hsucc hf0 hx₂0 hx₂).smulRight x₂ = 0 := by
    ext y
    have hy := DFunLike.congr_fun hadd y
    simp only [add_apply, smulRight_apply, sub_apply, zero_apply] at hy ⊢
    have h0 : f y • localB h𝒩 hnil hpred hsucc hf0 x₁ hx₁ +
          f y • localB h𝒩 hnil hpred hsucc hf0 x₂ hx₂ +
          (localPhiXF h𝒩 hnil hpred hsucc hf0 h12_ne h12 y • x₁ +
            localPhiXF h𝒩 hnil hpred hsucc hf0 h12_ne h12 y • x₂) =
        f y • localB h𝒩 hnil hpred hsucc hf0 x₁ hx₁ +
          f y • localB h𝒩 hnil hpred hsucc hf0 x₂ hx₂ +
          (localPhiXF h𝒩 hnil hpred hsucc hf0 hx₁0 hx₁ y • x₁ +
            localPhiXF h𝒩 hnil hpred hsucc hf0 hx₂0 hx₂ y • x₂) := by
      calc _ = f y • (localB h𝒩 hnil hpred hsucc hf0 x₁ hx₁ +
              localB h𝒩 hnil hpred hsucc hf0 x₂ hx₂) +
              localPhiXF h𝒩 hnil hpred hsucc hf0 h12_ne h12 y • (x₁ + x₂) := by
            rw [smul_add, smul_add]
        _ = _ := by rw [hy]; abel
    have hc := sub_eq_zero.mpr (add_left_cancel h0)
    rw [sub_smul, sub_smul, ← hc]; abel
  obtain ⟨h1, h2⟩ := eq_zero_of_smulRight_add_smulRight_left hx₁0 hx₂_not hsum
  exact (sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2)

private lemma localPhiXF_indep {f : StrongDual 𝕜 X} (hf0 : f ≠ 0) {x₁ x₂ : X}
    (hx₁0 : x₁ ≠ 0) (hx₂0 : x₂ ≠ 0)
    (hx₁ : f.smulRight x₁ ∈ BanachNest.nestAlgebra 𝒩)
    (hx₂ : f.smulRight x₂ ∈ BanachNest.nestAlgebra 𝒩) :
    localPhiXF h𝒩 hnil hpred hsucc hf0 hx₁0 hx₁ =
      localPhiXF h𝒩 hnil hpred hsucc hf0 hx₂0 hx₂ := by
  by_cases hnot : x₂ ∉ Submodule.span 𝕜 {x₁}
  · exact localPhiXF_indep_of_not_mem_span h𝒩 hidem hnil hpred hsucc hf0 hx₁0 hx₂0 hnot hx₁ hx₂
  · push Not at hnot
    obtain ⟨N₁, hN₁, hx₁N₁, hfN₁⟩ := (lemma_2_1 h𝒩 x₁ f).mp hx₁
    have hN₁_bot : ⊥ < N₁ := lt_of_le_of_ne bot_le fun h ↦
      hx₁0 (ClosedSubmodule.mem_bot.mp (h ▸ hx₁N₁))
    obtain ⟨x₃, hx₃N₁, hx₃_not⟩ := exists_mem_not_mem_span_finset
      (not_finiteDimensional_of_bot_lt h𝒩 hsucc hN₁ hN₁_bot) ({x₁} : Finset X)
    have hx₃_not₁ : x₃ ∉ Submodule.span 𝕜 {x₁} := by simpa using hx₃_not
    have hx₃0 : x₃ ≠ 0 := fun h0 ↦ hx₃_not₁ (by rw [h0]; exact zero_mem _)
    have hx₃ : f.smulRight x₃ ∈ BanachNest.nestAlgebra 𝒩 :=
      (lemma_2_1 h𝒩 x₃ f).mpr ⟨N₁, hN₁, hx₃N₁, hfN₁⟩
    have hx₃_not₂ : x₃ ∉ Submodule.span 𝕜 {x₂} := by
      intro hmem
      rw [Submodule.mem_span_singleton] at hnot hmem
      obtain ⟨c, rfl⟩ := hnot
      obtain ⟨d, rfl⟩ := hmem
      exact hx₃_not₁ (Submodule.mem_span_singleton.mpr ⟨d * c, by rw [smul_smul]⟩)
    exact (localPhiXF_indep_of_not_mem_span h𝒩 hidem hnil hpred hsucc hf0 hx₁0 hx₃0
        hx₃_not₁ hx₁ hx₃).trans
      (localPhiXF_indep_of_not_mem_span h𝒩 hidem hnil hpred hsucc hf0 hx₂0 hx₃0
        hx₃_not₂ hx₂ hx₃).symm

private lemma deltaMinusBeta_eq_localB_add_localPhi {f : StrongDual 𝕜 X} (hf0 : f ≠ 0)
    (hfD : f ∈ BanachNest.rightAnnihilatorSubspace 𝒩) (u : X)
    (huf : f.smulRight u ∈ BanachNest.nestAlgebra 𝒩) :
    deltaMinusBeta h𝒩 hnil hpred hsucc u f huf =
      f.smulRight (localB h𝒩 hnil hpred hsucc hf0 u huf) +
        (localPhi h𝒩 hnil hpred hsucc hf0 hfD).smulRight u := by
  by_cases hu0 : u = 0
  · subst hu0
    have hΔ0 := deltaMinusBeta_zero_left h𝒩 hidem hnil hpred hsucc f huf
    have hB0 : localB h𝒩 hnil hpred hsucc hf0 0 huf = 0 := by simp [localB, hΔ0]
    simp [hΔ0, hB0]
  · have hind := localPhiXF_indep h𝒩 hidem hnil hpred hsucc hf0 hu0
      (Classical.choose_spec (exists_nonzero_rankOne_of_mem_rightAnnihilatorSubspace
        h𝒩 hpred hf0 hfD)).1 huf
      (Classical.choose_spec (exists_nonzero_rankOne_of_mem_rightAnnihilatorSubspace
        h𝒩 hpred hf0 hfD)).2
    have h1 := deltaMinusBeta_eq_localB_add_localPhiXF h𝒩 hidem hnil hpred hsucc hf0 hu0 huf
    simpa only [localPhi, hind] using h1

private lemma exists_scalar_sub_localB {f₁ f₂ : StrongDual 𝕜 X}
    (hf₁0 : f₁ ≠ 0) (hf₁D : f₁ ∈ BanachNest.rightAnnihilatorSubspace 𝒩)
    (hf₂0 : f₂ ≠ 0) (hf₂D : f₂ ∈ BanachNest.rightAnnihilatorSubspace 𝒩) :
    ∃ lam : 𝕜, ∀ (u : X) (hu₁ : f₁.smulRight u ∈ BanachNest.nestAlgebra 𝒩)
      (hu₂ : f₂.smulRight u ∈ BanachNest.nestAlgebra 𝒩),
      localB h𝒩 hnil hpred hsucc hf₁0 u hu₁ - localB h𝒩 hnil hpred hsucc hf₂0 u hu₂ = lam • u := by
  by_cases hnot : f₂ ∉ Submodule.span 𝕜 {f₁}
  · have h12_ne : f₁ + f₂ ≠ 0 := fun h0 ↦ hnot (by
      rw [eq_neg_of_add_eq_zero_right h0]; exact neg_mem (Submodule.subset_span rfl))
    have h12D : f₁ + f₂ ∈ BanachNest.rightAnnihilatorSubspace 𝒩 := add_mem hf₁D hf₂D
    obtain ⟨x₁, x₂, hf₁x₁, hf₁x₂, hf₂x₁, hf₂x₂⟩ := exists_pair_eq_one_eq_zero_of_dual hf₁0 hnot
    refine ⟨(localPhi h𝒩 hnil hpred hsucc h12_ne h12D -
        localPhi h𝒩 hnil hpred hsucc hf₁0 hf₁D -
        localPhi h𝒩 hnil hpred hsucc hf₂0 hf₂D) (x₁ - x₂), fun u hu₁ hu₂ ↦ ?_⟩
    have hu12 := smulRight_add_right_mem hu₁ hu₂
    have hadd := deltaMinusBeta_add_right h𝒩 hidem hnil hpred hsucc hu₁ hu₂ hu12
    rw [deltaMinusBeta_eq_localB_add_localPhi h𝒩 hidem hnil hpred hsucc h12_ne h12D u hu12,
      deltaMinusBeta_eq_localB_add_localPhi h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D u hu₁,
      deltaMinusBeta_eq_localB_add_localPhi h𝒩 hidem hnil hpred hsucc hf₂0 hf₂D u hu₂] at hadd
    have hev := DFunLike.congr_fun hadd (x₁ - x₂)
    have hf1_val : f₁ (x₁ - x₂) = 1 := by simp [hf₁x₁, hf₁x₂]
    have hf2_val : f₂ (x₁ - x₂) = -1 := by simp [hf₂x₁, hf₂x₂]
    have hf12_val : (f₁ + f₂) (x₁ - x₂) = 0 := by simp [hf1_val, hf2_val]
    simp only [add_apply, smulRight_apply, hf12_val, hf1_val, hf2_val, zero_smul, zero_add,
      one_smul, neg_smul, sub_apply] at hev ⊢
    rw [sub_smul, sub_smul, hev]; abel
  · push Not at hnot
    rw [Submodule.mem_span_singleton] at hnot
    obtain ⟨c, rfl⟩ := hnot
    let w₂ := pickLeftOne h𝒩 hf₂0
    refine ⟨-(c * localPhi h𝒩 hnil hpred hsucc hf₁0 hf₁D w₂), fun u hu₁ hu₂ ↦ ?_⟩
    have hsm := deltaMinusBeta_smul_right h𝒩 hidem hnil hpred hsucc c hu₁ hu₂
    have hev := DFunLike.congr_fun hsm w₂
    rw [deltaMinusBeta_eq_localB_add_localPhi h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D u hu₁] at hev
    have hcw : c * f₁ w₂ = 1 := by
      have := pickLeftOne_apply h𝒩 hf₂0; simpa only [smul_apply, smul_eq_mul] using this
    have hB₂ : localB h𝒩 hnil hpred hsucc hf₂0 u hu₂ =
        localB h𝒩 hnil hpred hsucc hf₁0 u hu₁ +
          (c * localPhi h𝒩 hnil hpred hsucc hf₁0 hf₁D w₂) • u := by
      calc localB h𝒩 hnil hpred hsucc hf₂0 u hu₂
          = c • (f₁ w₂ • localB h𝒩 hnil hpred hsucc hf₁0 u hu₁ +
              localPhi h𝒩 hnil hpred hsucc hf₁0 hf₁D w₂ • u) := by
            simpa [localB, w₂] using hev
        _ = (c * f₁ w₂) • localB h𝒩 hnil hpred hsucc hf₁0 u hu₁ +
              (c * localPhi h𝒩 hnil hpred hsucc hf₁0 hf₁D w₂) • u := by
            rw [smul_add, smul_smul, smul_smul]
        _ = _ := by rw [hcw, one_smul]
    rw [hB₂, neg_smul]; abel

private noncomputable def shiftCoeff {f : StrongDual 𝕜 X} (hf0 : f ≠ 0)
    (hfD : f ∈ BanachNest.rightAnnihilatorSubspace 𝒩) : 𝕜 :=
  Classical.choose (exists_scalar_sub_localB h𝒩 hidem hnil hpred hsucc
    hf0 hfD (baseDual_ne_zero h𝒩 hpred) (baseDual_mem h𝒩 hpred))

private lemma localB_cocycle {f₁ f₂ : StrongDual 𝕜 X}
    (hf₁0 : f₁ ≠ 0) (hf₁D : f₁ ∈ BanachNest.rightAnnihilatorSubspace 𝒩)
    (hf₂0 : f₂ ≠ 0) (hf₂D : f₂ ∈ BanachNest.rightAnnihilatorSubspace 𝒩)
    (u : X) (hu₁ : f₁.smulRight u ∈ BanachNest.nestAlgebra 𝒩)
    (hu₂ : f₂.smulRight u ∈ BanachNest.nestAlgebra 𝒩) :
    localB h𝒩 hnil hpred hsucc hf₁0 u hu₁ -
        shiftCoeff h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D • u =
      localB h𝒩 hnil hpred hsucc hf₂0 u hu₂ -
        shiftCoeff h𝒩 hidem hnil hpred hsucc hf₂0 hf₂D • u := by
  let f₀ := baseDual h𝒩 hpred
  have hf₀0 := baseDual_ne_zero h𝒩 hpred
  have hf₀D := baseDual_mem h𝒩 hpred
  have hb₁ : ∀ (u : X) (hu₁ : f₁.smulRight u ∈ BanachNest.nestAlgebra 𝒩)
      (hu₀ : f₀.smulRight u ∈ BanachNest.nestAlgebra 𝒩),
      localB h𝒩 hnil hpred hsucc hf₁0 u hu₁ - localB h𝒩 hnil hpred hsucc hf₀0 u hu₀ =
        shiftCoeff h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D • u :=
    Classical.choose_spec
      (exists_scalar_sub_localB h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D hf₀0 hf₀D)
  have hb₂ : ∀ (u : X) (hu₂ : f₂.smulRight u ∈ BanachNest.nestAlgebra 𝒩)
      (hu₀ : f₀.smulRight u ∈ BanachNest.nestAlgebra 𝒩),
      localB h𝒩 hnil hpred hsucc hf₂0 u hu₂ - localB h𝒩 hnil hpred hsucc hf₀0 u hu₀ =
        shiftCoeff h𝒩 hidem hnil hpred hsucc hf₂0 hf₂D • u :=
    Classical.choose_spec
      (exists_scalar_sub_localB h𝒩 hidem hnil hpred hsucc hf₂0 hf₂D hf₀0 hf₀D)
  obtain ⟨lam, hlam⟩ := exists_scalar_sub_localB h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D hf₂0 hf₂D
  obtain ⟨N₀, hN₀, hN₀_bot, -, hf₀N₀⟩ :=
    exists_witness_of_mem_rightAnnihilatorSubspace h𝒩 hpred hf₀0 hf₀D
  obtain ⟨N₁, hN₁, hN₁_bot, -, hf₁N₁⟩ :=
    exists_witness_of_mem_rightAnnihilatorSubspace h𝒩 hpred hf₁0 hf₁D
  obtain ⟨N₂, hN₂, hN₂_bot, -, hf₂N₂⟩ :=
    exists_witness_of_mem_rightAnnihilatorSubspace h𝒩 hpred hf₂0 hf₂D
  obtain ⟨M₁₂, hM₁₂, hM₁₂_bot, hM₁₂_1, hM₁₂_2⟩ := inf_mem_of_nest h𝒩 hN₁ hN₂ hN₁_bot hN₂_bot
  obtain ⟨M, _, hM_bot, hM_0, hM_12⟩ := inf_mem_of_nest h𝒩 hN₀ hM₁₂ hN₀_bot hM₁₂_bot
  obtain ⟨v, hvM, hv0⟩ := exists_mem_ne_zero_of_bot_lt hM_bot
  have hv₀ : f₀.smulRight v ∈ BanachNest.nestAlgebra 𝒩 :=
    (lemma_2_1 h𝒩 v f₀).mpr ⟨N₀, hN₀, hM_0 hvM, hf₀N₀⟩
  have hv₁ : f₁.smulRight v ∈ BanachNest.nestAlgebra 𝒩 :=
    (lemma_2_1 h𝒩 v f₁).mpr ⟨N₁, hN₁, hM₁₂_1 (hM_12 hvM), hf₁N₁⟩
  have hv₂ : f₂.smulRight v ∈ BanachNest.nestAlgebra 𝒩 :=
    (lemma_2_1 h𝒩 v f₂).mpr ⟨N₂, hN₂, hM₁₂_2 (hM_12 hvM), hf₂N₂⟩
  have h_eval : (lam - (shiftCoeff h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D -
      shiftCoeff h𝒩 hidem hnil hpred hsucc hf₂0 hf₂D)) • v = 0 := by
    rw [sub_smul, sub_smul, ← hlam v hv₁ hv₂, ← hb₁ v hv₁ hv₀, ← hb₂ v hv₂ hv₀]; abel
  have hlam_eq : lam = shiftCoeff h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D -
      shiftCoeff h𝒩 hidem hnil hpred hsucc hf₂0 hf₂D :=
    sub_eq_zero.mp ((smul_eq_zero.mp h_eval).resolve_right hv0)
  have hu_eq := hlam u hu₁ hu₂
  rw [hlam_eq, sub_smul] at hu_eq
  calc localB h𝒩 hnil hpred hsucc hf₁0 u hu₁ -
        shiftCoeff h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D • u
      = localB h𝒩 hnil hpred hsucc hf₂0 u hu₂ +
          (localB h𝒩 hnil hpred hsucc hf₁0 u hu₁ - localB h𝒩 hnil hpred hsucc hf₂0 u hu₂) -
          shiftCoeff h𝒩 hidem hnil hpred hsucc hf₁0 hf₁D • u := by abel
    _ = _ := by rw [hu_eq]; abel

private noncomputable def gluedBVal (x : BanachNest.leftDenseSubspace 𝒩) : X :=
  let hf := Classical.choose_spec (exists_dual_compatible_with_left h𝒩 hpred x.2)
  localB h𝒩 hnil hpred hsucc hf.1 (x : X) hf.2.2 -
    shiftCoeff h𝒩 hidem hnil hpred hsucc hf.1 hf.2.1 • (x : X)

private lemma gluedBVal_eq (x : BanachNest.leftDenseSubspace 𝒩) {f : StrongDual 𝕜 X}
    (hf0 : f ≠ 0) (hfD : f ∈ BanachNest.rightAnnihilatorSubspace 𝒩)
    (hxf : f.smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩) :
    gluedBVal h𝒩 hidem hnil hpred hsucc x =
      localB h𝒩 hnil hpred hsucc hf0 (x : X) hxf -
        shiftCoeff h𝒩 hidem hnil hpred hsucc hf0 hfD • (x : X) := by
  have hf := Classical.choose_spec (exists_dual_compatible_with_left h𝒩 hpred x.2)
  exact localB_cocycle h𝒩 hidem hnil hpred hsucc hf.1 hf.2.1 hf0 hfD (x : X) hf.2.2 hxf

private lemma gluedBVal_mem (x : BanachNest.leftDenseSubspace 𝒩) :
    gluedBVal h𝒩 hidem hnil hpred hsucc x ∈ BanachNest.leftDenseSubspace 𝒩 := by
  let hf := Classical.choose_spec (exists_dual_compatible_with_left h𝒩 hpred x.2)
  exact sub_mem (localB_mem_leftDenseSubspace h𝒩 hnil hpred hsucc hf.1 (x : X) hf.2.2)
    ((BanachNest.leftDenseSubspace 𝒩).smul_mem _ x.2)

private noncomputable def gluedB :
    BanachNest.leftDenseSubspace 𝒩 →ₗ[𝕜] BanachNest.leftDenseSubspace 𝒩 where
  toFun x := ⟨gluedBVal h𝒩 hidem hnil hpred hsucc x, gluedBVal_mem h𝒩 hidem hnil hpred hsucc x⟩
  map_add' x₁ x₂ := by
    apply Subtype.ext
    change gluedBVal h𝒩 hidem hnil hpred hsucc (x₁ + x₂) =
      gluedBVal h𝒩 hidem hnil hpred hsucc x₁ + gluedBVal h𝒩 hidem hnil hpred hsucc x₂
    obtain ⟨M₀, hM₀, hM₀_bot, hM₀_top⟩ := h𝒩.exists_nontrivial_of_predSubspace_eq_top hpred
    obtain ⟨N₁, hN₁, hN₁p, hx₁⟩ := (BanachNest.mem_leftDenseSubspace_iff h𝒩).mp x₁.2
    obtain ⟨N₂, hN₂, hN₂p, hx₂⟩ := (BanachNest.mem_leftDenseSubspace_iff h𝒩).mp x₂.2
    obtain ⟨N₁₂, hN₁₂, hN₁₂_top, hN₁_12, hN₂_12⟩ := sup_mem_of_nest h𝒩 hN₁ hN₂
      (lt_top_of_predSubspace_ne_top hpred hN₁p) (lt_top_of_predSubspace_ne_top hpred hN₂p)
    obtain ⟨N, hN, hN_top, hN₁₂_N, hM₀N⟩ := sup_mem_of_nest h𝒩 hN₁₂ hM₀ hN₁₂_top hM₀_top
    obtain ⟨f, hfN, hf0⟩ := BanachNest.exists_ne_zero_mem_dualAnnihilator_of_lt_top hN_top
    have hfD : f ∈ BanachNest.rightAnnihilatorSubspace 𝒩 :=
      BanachNest.mem_rightAnnihilatorSubspace_of_mem hN (lt_of_lt_of_le hM₀_bot hM₀N).ne'
        (BanachNest.dualAnnihilator_anti (BanachNest.predSubspace_le 𝒩 N) hfN)
    have h1 := BanachNest.smulRight_mem_nestAlgebra_of_mem_dualAnnihilator h𝒩 hN
      (hN₁₂_N (hN₁_12 hx₁)) hfN
    have h2 := BanachNest.smulRight_mem_nestAlgebra_of_mem_dualAnnihilator h𝒩 hN
      (hN₁₂_N (hN₂_12 hx₂)) hfN
    have h12 : f.smulRight ((x₁ + x₂ : BanachNest.leftDenseSubspace 𝒩) : X) ∈
        BanachNest.nestAlgebra 𝒩 := smulRight_add_left_mem h1 h2
    rw [gluedBVal_eq h𝒩 hidem hnil hpred hsucc (x₁ + x₂) hf0 hfD h12,
      gluedBVal_eq h𝒩 hidem hnil hpred hsucc x₁ hf0 hfD h1,
      gluedBVal_eq h𝒩 hidem hnil hpred hsucc x₂ hf0 hfD h2]
    change localB h𝒩 hnil hpred hsucc hf0 ((x₁ : X) + (x₂ : X)) h12 -
        shiftCoeff h𝒩 hidem hnil hpred hsucc hf0 hfD • ((x₁ : X) + (x₂ : X)) = _
    rw [localB_add h𝒩 hidem hnil hpred hsucc hf0 h1 h2 h12, smul_add]; abel
  map_smul' c x := by
    apply Subtype.ext
    change gluedBVal h𝒩 hidem hnil hpred hsucc (c • x) =
      c • gluedBVal h𝒩 hidem hnil hpred hsucc x
    obtain ⟨f, hf0, hfD, hxf⟩ := exists_dual_compatible_with_left h𝒩 hpred x.2
    have hcx : f.smulRight ((c • x : BanachNest.leftDenseSubspace 𝒩) : X) ∈
        BanachNest.nestAlgebra 𝒩 := smulRight_smul_left_mem c hxf
    rw [gluedBVal_eq h𝒩 hidem hnil hpred hsucc (c • x) hf0 hfD hcx,
      gluedBVal_eq h𝒩 hidem hnil hpred hsucc x hf0 hfD hxf]
    change localB h𝒩 hnil hpred hsucc hf0 (c • (x : X)) hcx -
        shiftCoeff h𝒩 hidem hnil hpred hsucc hf0 hfD • (c • (x : X)) = _
    have hB : localB h𝒩 hnil hpred hsucc hf0 (c • (x : X)) hcx =
        c • localB h𝒩 hnil hpred hsucc hf0 (x : X) hxf := by
      simp only [localB, deltaMinusBeta_smul_left h𝒩 hidem hnil hpred hsucc c hxf hcx, smul_apply]
    rw [hB, smul_sub, smul_comm c]

private noncomputable def gluedCVal (f : StrongDual 𝕜 X) : StrongDual 𝕜 X := by
  classical
  exact if h : f ≠ 0 ∧ f ∈ BanachNest.rightAnnihilatorSubspace 𝒩
    then shiftCoeff h𝒩 hidem hnil hpred hsucc h.1 h.2 • f +
      localPhi h𝒩 hnil hpred hsucc h.1 h.2
    else 0

private lemma gluedCVal_eq {f : StrongDual 𝕜 X} (hf0 : f ≠ 0)
    (hfD : f ∈ BanachNest.rightAnnihilatorSubspace 𝒩) :
    gluedCVal h𝒩 hidem hnil hpred hsucc f =
      shiftCoeff h𝒩 hidem hnil hpred hsucc hf0 hfD • f +
        localPhi h𝒩 hnil hpred hsucc hf0 hfD := by
  dsimp only [gluedCVal]; split_ifs with h'
  · rfl
  · exact absurd ⟨hf0, hfD⟩ h'

private lemma gluedCVal_zero : gluedCVal h𝒩 hidem hnil hpred hsucc 0 = 0 := by
  dsimp only [gluedCVal]; split_ifs with h
  · exact absurd rfl h.1
  · rfl

private lemma deltaMinusBeta_eq_gluedB_add_gluedC (x : BanachNest.leftDenseSubspace 𝒩)
    (f : BanachNest.rightAnnihilatorSubspace 𝒩)
    (hxf : (f : StrongDual 𝕜 X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩) :
    deltaMinusBeta h𝒩 hnil hpred hsucc (x : X) (f : StrongDual 𝕜 X) hxf =
      (f : StrongDual 𝕜 X).smulRight ((gluedB h𝒩 hidem hnil hpred hsucc x : X)) +
        (gluedCVal h𝒩 hidem hnil hpred hsucc (f : StrongDual 𝕜 X)).smulRight (x : X) := by
  by_cases hf0 : (f : StrongDual 𝕜 X) = 0
  · have hΔ0 : deltaMinusBeta h𝒩 hnil hpred hsucc (x : X) (f : StrongDual 𝕜 X) hxf = 0 := by
      have heq : (⟨(f : StrongDual 𝕜 X).smulRight (x : X), hxf⟩ : BanachNest.nestAlgebra 𝒩) =
          ⟨0, zero_mem _⟩ := Subtype.ext (by simp [hf0])
      have hβ0 := (betaFnNontrivial_bilinear h𝒩 hnil hpred hsucc hidem).2.2.2.2
        (x : X) (f : StrongDual 𝕜 X) (Or.inr (Or.inl hf0))
      simp [deltaMinusBeta, heq, coe_delta_zero, hβ0]
    rw [hΔ0, hf0, gluedCVal_zero]; simp
  · rw [deltaMinusBeta_eq_localB_add_localPhi h𝒩 hidem hnil hpred hsucc hf0 f.2 (x : X) hxf,
      gluedCVal_eq h𝒩 hidem hnil hpred hsucc hf0 f.2]
    have hB_eq : localB h𝒩 hnil hpred hsucc hf0 (x : X) hxf =
        (gluedB h𝒩 hidem hnil hpred hsucc x : X) +
          shiftCoeff h𝒩 hidem hnil hpred hsucc hf0 f.2 • (x : X) := by
      change localB h𝒩 hnil hpred hsucc hf0 (x : X) hxf =
        gluedBVal h𝒩 hidem hnil hpred hsucc x + _
      rw [gluedBVal_eq h𝒩 hidem hnil hpred hsucc x hf0 f.2 hxf]; abel
    rw [hB_eq]
    ext y
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, smul_add, add_smul, smul_smul]
    rw [mul_comm (shiftCoeff h𝒩 hidem hnil hpred hsucc hf0 f.2) ((f : StrongDual 𝕜 X) y)]
    abel

private lemma gluedCVal_mem (f : BanachNest.rightAnnihilatorSubspace 𝒩) :
    gluedCVal h𝒩 hidem hnil hpred hsucc (f : StrongDual 𝕜 X) ∈
      BanachNest.rightAnnihilatorSubspace 𝒩 := by
  by_cases hf0 : (f : StrongDual 𝕜 X) = 0
  · rw [hf0, gluedCVal_zero]; exact zero_mem _
  · obtain ⟨N_f, hNf, hNf_bot, hNf_top, hfNf⟩ :=
      exists_witness_of_mem_rightAnnihilatorSubspace h𝒩 hpred hf0 f.2
    let Cf := gluedCVal h𝒩 hidem hnil hpred hsucc (f : StrongDual 𝕜 X)
    let K_ker : ClosedSubmodule 𝕜 X :=
      ⟨LinearMap.ker (Cf : X →ₗ[𝕜] 𝕜), isClosed_singleton.preimage Cf.continuous⟩
    have hpred_le : BanachNest.predSubspace 𝒩 N_f ≤ K_ker := by
      rw [BanachNest.predSubspace_def]
      refine sSup_le fun K ⟨hK, hKN⟩ y hyK ↦ ?_
      obtain ⟨x, hxNf, hxK⟩ := IsConcreteLE.exists_of_lt hKN
      have hpred_ne : BanachNest.predSubspace 𝒩 N_f ≠ ⊤ := fun htop ↦
        hNf_top.ne (le_antisymm le_top (htop ▸ BanachNest.predSubspace_le 𝒩 N_f))
      have hxD : x ∈ BanachNest.leftDenseSubspace 𝒩 :=
        BanachNest.mem_leftDenseSubspace_of_mem hNf hpred_ne hxNf
      have hxf : (f : StrongDual 𝕜 X).smulRight x ∈ BanachNest.nestAlgebra 𝒩 :=
        (lemma_2_1 h𝒩 x (f : StrongDual 𝕜 X)).mpr ⟨N_f, hNf, hxNf, hfNf⟩
      have hev := DFunLike.congr_fun
        (deltaMinusBeta_eq_gluedB_add_gluedC h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ f hxf) y
      have hΔ_mem : deltaMinusBeta h𝒩 hnil hpred hsucc x (f : StrongDual 𝕜 X) hxf y ∈ K :=
        BanachNest.mem_nestAlgebra_iff.mp
          (deltaMinusBeta_mem_nestAlgebra h𝒩 hnil hpred hsucc hxf) K hK y hyK
      have hfy : (f : StrongDual 𝕜 X) y = 0 := BanachNest.mem_dualAnnihilator_iff.mp hfNf y
        (BanachNest.le_predSubspace_of_lt hK hKN hyK)
      have hCf_mem : Cf y • x ∈ K := by
        rw [show Cf y • x = deltaMinusBeta h𝒩 hnil hpred hsucc x (f : StrongDual 𝕜 X) hxf y by
          simpa [Cf, hfy] using hev.symm]
        exact hΔ_mem
      change Cf y = 0
      by_contra hnz
      exact hxK (by rw [← inv_smul_smul₀ hnz x]; exact K.smul_mem (Cf y)⁻¹ hCf_mem)
    exact BanachNest.mem_rightAnnihilatorSubspace_of_mem hNf hNf_bot.ne'
      (BanachNest.mem_dualAnnihilator_iff.mpr fun y hy ↦ hpred_le hy)

private noncomputable def gluedC :
    BanachNest.rightAnnihilatorSubspace 𝒩 →ₗ[𝕜] BanachNest.rightAnnihilatorSubspace 𝒩 where
  toFun f := ⟨gluedCVal h𝒩 hidem hnil hpred hsucc (f : StrongDual 𝕜 X),
    gluedCVal_mem h𝒩 hidem hnil hpred hsucc f⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    change gluedCVal h𝒩 hidem hnil hpred hsucc ((f₁ : StrongDual 𝕜 X) + f₂) =
      gluedCVal h𝒩 hidem hnil hpred hsucc (f₁ : StrongDual 𝕜 X) +
        gluedCVal h𝒩 hidem hnil hpred hsucc (f₂ : StrongDual 𝕜 X)
    by_cases hf₁0 : (f₁ : StrongDual 𝕜 X) = 0
    · simp [hf₁0, gluedCVal_zero]
    · by_cases hf₂0 : (f₂ : StrongDual 𝕜 X) = 0
      · simp [hf₂0, gluedCVal_zero]
      · obtain ⟨N₁, hN₁, hN₁_bot, hN₁_top, hf₁N₁⟩ :=
          exists_witness_of_mem_rightAnnihilatorSubspace h𝒩 hpred hf₁0 f₁.2
        obtain ⟨N₂, hN₂, hN₂_bot, hN₂_top, hf₂N₂⟩ :=
          exists_witness_of_mem_rightAnnihilatorSubspace h𝒩 hpred hf₂0 f₂.2
        obtain ⟨M, hM, hM_bot, hM_1, hM_2⟩ := inf_mem_of_nest h𝒩 hN₁ hN₂ hN₁_bot hN₂_bot
        have hM_top : M < ⊤ := lt_of_le_of_lt hM_1 hN₁_top
        obtain ⟨x, hxM, hx0⟩ := exists_mem_ne_zero_of_bot_lt hM_bot
        have hM_pred : BanachNest.predSubspace 𝒩 M ≠ ⊤ := fun htop ↦
          hM_top.ne (le_antisymm le_top (htop ▸ BanachNest.predSubspace_le 𝒩 M))
        have hxD : x ∈ BanachNest.leftDenseSubspace 𝒩 :=
          BanachNest.mem_leftDenseSubspace_of_mem hM hM_pred hxM
        have h1 : (f₁ : StrongDual 𝕜 X).smulRight x ∈ BanachNest.nestAlgebra 𝒩 :=
          (lemma_2_1 h𝒩 x (f₁ : StrongDual 𝕜 X)).mpr ⟨N₁, hN₁, hM_1 hxM, hf₁N₁⟩
        have h2 : (f₂ : StrongDual 𝕜 X).smulRight x ∈ BanachNest.nestAlgebra 𝒩 :=
          (lemma_2_1 h𝒩 x (f₂ : StrongDual 𝕜 X)).mpr ⟨N₂, hN₂, hM_2 hxM, hf₂N₂⟩
        have h12 : ((f₁ + f₂ : BanachNest.rightAnnihilatorSubspace 𝒩) : StrongDual 𝕜 X).smulRight
            x ∈ BanachNest.nestAlgebra 𝒩 := smulRight_add_right_mem h1 h2
        have hadd : deltaMinusBeta h𝒩 hnil hpred hsucc (⟨x, hxD⟩ : BanachNest.leftDenseSubspace 𝒩)
              ((f₁ + f₂ : BanachNest.rightAnnihilatorSubspace 𝒩) : StrongDual 𝕜 X) h12 =
            deltaMinusBeta h𝒩 hnil hpred hsucc (⟨x, hxD⟩ : BanachNest.leftDenseSubspace 𝒩)
              (f₁ : StrongDual 𝕜 X) h1 +
            deltaMinusBeta h𝒩 hnil hpred hsucc (⟨x, hxD⟩ : BanachNest.leftDenseSubspace 𝒩)
              (f₂ : StrongDual 𝕜 X) h2 :=
          deltaMinusBeta_add_right h𝒩 hidem hnil hpred hsucc h1 h2 h12
        rw [deltaMinusBeta_eq_gluedB_add_gluedC h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ (f₁ + f₂) h12,
          deltaMinusBeta_eq_gluedB_add_gluedC h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ f₁ h1,
          deltaMinusBeta_eq_gluedB_add_gluedC h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ f₂ h2] at hadd
        have hsm_eq :
            (gluedCVal h𝒩 hidem hnil hpred hsucc ((f₁ : StrongDual 𝕜 X) + f₂) -
              gluedCVal h𝒩 hidem hnil hpred hsucc (f₁ : StrongDual 𝕜 X) -
              gluedCVal h𝒩 hidem hnil hpred hsucc (f₂ : StrongDual 𝕜 X)).smulRight x = 0 := by
          ext y
          have hev := DFunLike.congr_fun hadd y
          simp only [Submodule.coe_add, add_apply, smulRight_apply, sub_apply, zero_apply] at hev ⊢
          have h' : ((f₁ : StrongDual 𝕜 X) y + (f₂ : StrongDual 𝕜 X) y) •
                (gluedB h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ : X) +
              gluedCVal h𝒩 hidem hnil hpred hsucc ((f₁ : StrongDual 𝕜 X) + f₂) y • x =
              ((f₁ : StrongDual 𝕜 X) y + (f₂ : StrongDual 𝕜 X) y) •
                (gluedB h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ : X) +
              (gluedCVal h𝒩 hidem hnil hpred hsucc (f₁ : StrongDual 𝕜 X) y • x +
                gluedCVal h𝒩 hidem hnil hpred hsucc (f₂ : StrongDual 𝕜 X) y • x) := by
            rw [hev, add_smul]; abel
          rw [sub_smul, sub_smul, add_left_cancel h']; abel
        have hzero := (BanachNest.smulRight_eq_zero_iff.mp hsm_eq).resolve_left hx0
        rw [eq_add_of_sub_eq (sub_eq_zero.mp hzero), add_comm]
  map_smul' c f := by
    apply Subtype.ext
    change gluedCVal h𝒩 hidem hnil hpred hsucc (c • (f : StrongDual 𝕜 X)) =
      c • gluedCVal h𝒩 hidem hnil hpred hsucc (f : StrongDual 𝕜 X)
    by_cases hf0 : (f : StrongDual 𝕜 X) = 0
    · simp [hf0, gluedCVal_zero]
    · obtain ⟨N, hN, hN_bot, hN_top, hfN⟩ :=
        exists_witness_of_mem_rightAnnihilatorSubspace h𝒩 hpred hf0 f.2
      obtain ⟨x, hxN, hx0⟩ := exists_mem_ne_zero_of_bot_lt hN_bot
      have hN_pred : BanachNest.predSubspace 𝒩 N ≠ ⊤ := fun htop ↦
        hN_top.ne (le_antisymm le_top (htop ▸ BanachNest.predSubspace_le 𝒩 N))
      have hxD : x ∈ BanachNest.leftDenseSubspace 𝒩 :=
        BanachNest.mem_leftDenseSubspace_of_mem hN hN_pred hxN
      have h1 : (f : StrongDual 𝕜 X).smulRight x ∈ BanachNest.nestAlgebra 𝒩 :=
        (lemma_2_1 h𝒩 x (f : StrongDual 𝕜 X)).mpr ⟨N, hN, hxN, hfN⟩
      have hcf : ((c • f : BanachNest.rightAnnihilatorSubspace 𝒩) : StrongDual 𝕜 X).smulRight x ∈
          BanachNest.nestAlgebra 𝒩 := smulRight_smul_right_mem c h1
      have hsm : deltaMinusBeta h𝒩 hnil hpred hsucc (⟨x, hxD⟩ : BanachNest.leftDenseSubspace 𝒩)
            ((c • f : BanachNest.rightAnnihilatorSubspace 𝒩) : StrongDual 𝕜 X) hcf =
          c • deltaMinusBeta h𝒩 hnil hpred hsucc (⟨x, hxD⟩ : BanachNest.leftDenseSubspace 𝒩)
            (f : StrongDual 𝕜 X) h1 :=
        deltaMinusBeta_smul_right h𝒩 hidem hnil hpred hsucc c h1 hcf
      rw [deltaMinusBeta_eq_gluedB_add_gluedC h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ (c • f) hcf,
        deltaMinusBeta_eq_gluedB_add_gluedC h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ f h1] at hsm
      have hsm_eq : (gluedCVal h𝒩 hidem hnil hpred hsucc (c • (f : StrongDual 𝕜 X)) -
            c • gluedCVal h𝒩 hidem hnil hpred hsucc (f : StrongDual 𝕜 X)).smulRight x = 0 := by
        ext y
        have hev := DFunLike.congr_fun hsm y
        simp only [SetLike.val_smul, add_apply, smulRight_apply, smul_apply, smul_eq_mul,
          sub_apply, zero_apply] at hev ⊢
        have h' : (c * (f : StrongDual 𝕜 X) y) •
              (gluedB h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ : X) +
            gluedCVal h𝒩 hidem hnil hpred hsucc (c • (f : StrongDual 𝕜 X)) y • x =
            (c * (f : StrongDual 𝕜 X) y) •
              (gluedB h𝒩 hidem hnil hpred hsucc ⟨x, hxD⟩ : X) +
            (c * gluedCVal h𝒩 hidem hnil hpred hsucc (f : StrongDual 𝕜 X) y) • x := by
          rw [hev, smul_add, smul_smul, smul_smul]
        rw [sub_smul, add_left_cancel h', sub_self]
      exact sub_eq_zero.mp ((BanachNest.smulRight_eq_zero_iff.mp hsm_eq).resolve_left hx0)

end GluingPart2

/-- **Lemma 2.4** (`main.tex:463-665`): under `X₋ = X` and `{0}₊ = {0}`, there exist a
partial-bilinear functional `β : X → StrongDual 𝕜 X → 𝕜` (vanishing when `x = 0`, `f = 0`,
`f x ≠ 0`, or `f.smulRight x ∉ Alg 𝒩`) and linear maps
`B : 𝒟₁(𝒩) →ₗ[𝕜] 𝒟₁(𝒩)` and `C : 𝒟₂(𝒩) →ₗ[𝕜] 𝒟₂(𝒩)` such that
`δ(f.smulRight x) - β x f • 1 = f.smulRight (B x) + (C f).smulRight x`
for all `x ∈ 𝒟₁(𝒩)` and `f ∈ 𝒟₂(𝒩)` with `f.smulRight x ∈ Alg 𝒩`. -/
theorem lemma_2_4
    (h𝒩 : BanachNest.IsNest 𝒩)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥) :
    ∃ (β : X → StrongDual 𝕜 X → 𝕜)
      (B : BanachNest.leftDenseSubspace 𝒩 →ₗ[𝕜] BanachNest.leftDenseSubspace 𝒩)
      (C : BanachNest.rightAnnihilatorSubspace 𝒩 →ₗ[𝕜]
        BanachNest.rightAnnihilatorSubspace 𝒩),
      (∀ x₁ x₂ : X, ∀ f : StrongDual 𝕜 X,
        f.smulRight x₁ ∈ BanachNest.nestAlgebra 𝒩 →
        f.smulRight x₂ ∈ BanachNest.nestAlgebra 𝒩 →
        β (x₁ + x₂) f = β x₁ f + β x₂ f) ∧
      (∀ (c : 𝕜) (x : X) (f : StrongDual 𝕜 X),
        f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 →
        β (c • x) f = c * β x f) ∧
      (∀ x : X, ∀ f₁ f₂ : StrongDual 𝕜 X,
        f₁.smulRight x ∈ BanachNest.nestAlgebra 𝒩 →
        f₂.smulRight x ∈ BanachNest.nestAlgebra 𝒩 →
        β x (f₁ + f₂) = β x f₁ + β x f₂) ∧
      (∀ (c : 𝕜) (x : X) (f : StrongDual 𝕜 X),
        f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 →
        β x (c • f) = c * β x f) ∧
      (∀ (x : X) (f : StrongDual 𝕜 X),
        x = 0 ∨ f = 0 ∨ f x ≠ 0 ∨ f.smulRight x ∉ BanachNest.nestAlgebra 𝒩 →
        β x f = 0) ∧
      (∀ (x : X) (f : StrongDual 𝕜 X) (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
        (y : X), f y = 0 →
        (δ ⟨f.smulRight x, hxf⟩ : X →L[𝕜] X) y - β x f • y ∈ Submodule.span 𝕜 {x}) ∧
      (∀ (x : BanachNest.leftDenseSubspace 𝒩)
        (f : BanachNest.rightAnnihilatorSubspace 𝒩)
        (hxf : (f : StrongDual 𝕜 X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
        (δ ⟨(f : StrongDual 𝕜 X).smulRight (x : X), hxf⟩ : X →L[𝕜] X) - β x f • 1 =
          (f : StrongDual 𝕜 X).smulRight (B x : X) +
            (C f : StrongDual 𝕜 X).smulRight (x : X)) := by
  by_cases hnt : Nontrivial X
  · refine ⟨betaFnNontrivial h𝒩 hnil hpred hsucc,
      gluedB h𝒩 hidem hnil hpred hsucc,
      gluedC h𝒩 hidem hnil hpred hsucc, ?_⟩
    have hbil := betaFnNontrivial_bilinear h𝒩 hnil hpred hsucc hidem
    have hker := betaFnNontrivial_ker h𝒩 hnil hpred hsucc hidem
    refine ⟨hbil.1, hbil.2.1, hbil.2.2.1, hbil.2.2.2.1, hbil.2.2.2.2, hker, fun x f hxf ↦ ?_⟩
    exact deltaMinusBeta_eq_gluedB_add_gluedC h𝒩 hidem hnil hpred hsucc x f hxf
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, 0, 0, fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
      fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ ↦ rfl,
      fun _ _ _ _ _ ↦ ?_, fun x f hxf ↦ ?_⟩
    · rw [Subsingleton.elim (_ - _) 0]; exact zero_mem _
    · ext y; exact Subsingleton.elim _ _

end Lemma24Part2

end Papers.arxiv_1311_5276
