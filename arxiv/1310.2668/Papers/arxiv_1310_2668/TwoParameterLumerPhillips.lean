module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasoul Abazari, Assadollah Niknam, Mahmoud
   Hassani, "The Lumer-Phillips Theorem For Two--parameter $C_0$--semigroups", arXiv:1310.2668
   (v1), https://arxiv.org/abs/1310.2668. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1310_2668.DissipativeHilleYosida
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining

import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# The Two-Parameter Lumer--Phillips Theorem

This module formalizes the main theorem (Theorem 2.4(a) and Theorem 2.4(b)) and the $m$-dissipative
restatement (Remark 2.1) of Rasoul Abazari, Assadollah Niknam, and Mahmoud Hassani, *The
Lumer--Phillips Theorem For Two--parameter $C_0$--semigroups* (`arXiv:1310.2668v1`).

## Main declarations

* `Papers.«arxiv-1310.2668».isDissipative_toPMap_top_iff`: equivalence between dissipativity of
  `(A₂ : X →ₗ[ℝ] X).toPMap ⊤` and the standard norm / duality-set inequalities for a bounded
  operator `A₂ : X →L[ℝ] X`.
* `Papers.«arxiv-1310.2668».smul_sub_comm_of_intertwines`: algebraic commutation
  `(λ I - A₁)((λ' I - A₂) x) = (λ' I - A₂)((λ I - A₁) x)` on `D(A₁)` when `A₂` commutes with `A₁`
  (Equation (1) of the paper).
* `Papers.«arxiv-1310.2668».resolvent_comm_of_dissipative_bounded_comm`: commutation of the
  resolvents `R(λ', A₂) ∘ R(λ, A₁) = R(λ, A₁) ∘ R(λ', A₂)` for all `λ, λ' > 0`.
* `Papers.«arxiv-1310.2668».twoParameterLumerPhillips_of_dissipative`: sufficiency direction of the
  two-parameter Lumer--Phillips theorem (Theorem 2.4(a)).
* `Papers.«arxiv-1310.2668».twoParameterLumerPhillips_to_dissipative`: necessity direction of the
  two-parameter Lumer--Phillips theorem (Theorem 2.4(b)).
* `Papers.«arxiv-1310.2668».twoParameterLumerPhillips_iff`: combined necessary and sufficient
  characterization when `A₂` is bounded (Theorem 2.4).
* `Papers.«arxiv-1310.2668».twoParameterContraction_iff_mDissipative_comm` and
  `Papers.«arxiv-1310.2668».twoParameterContraction_iff_mDissipative_resolvent_comm`:
  $m$-dissipative characterizations of two-parameter contraction $C_0$-semigroup generators
  (Remark 2.1).

## Source correspondence

* `main.tex`:
  - Theorem 2.4(a) statement & proof (lines 157–160, 172–197) —
    `smul_sub_comm_of_intertwines`, `resolvent_comm_of_dissipative_bounded_comm`,
    `twoParameterLumerPhillips_of_dissipative`.
  - Theorem 2.4(b) statement & proof (lines 162–167, 199–215) —
    `twoParameterLumerPhillips_to_dissipative`, `twoParameterLumerPhillips_iff`.
  - Remark 2.1 characterization (lines 243–245) —
    `twoParameterContraction_iff_mDissipative_comm`,
    `twoParameterContraction_iff_mDissipative_resolvent_comm`.

## Formalization notes

In `main.tex` (lines 173 and 200), the proof of Theorem 2.4 writes
$\rho(A_1) \supset [0, \infty)$ and $\rho(A_2) \supset [0, \infty)$. The endpoint $\lambda = 0$
need not lie in $\rho(A_i)$ (for example, when $A_1 = A_2 = 0$), and the proof uses the open
ray $(0, \infty) \subset \rho(A_i)$ from Theorem 2.2(ii). In Remark 2.1 (lines 243–245), the
unbounded restatement drops boundedness of $A_2$ while retaining $A_1 A_2 = A_2 A_1$; here we
formalize both the bounded-$A_2$ intertwining characterization
(`twoParameterContraction_iff_mDissipative_comm`) and the general resolvent-commutativity
characterization (`twoParameterContraction_iff_mDissipative_resolvent_comm`) over real Banach
spaces `[NormedSpace ℝ X]`. See `Papers/arxiv-1310.2668/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped NNReal Topology
open TauCeti.Semigroups

namespace Papers.arxiv_1310_2668

section BoundedDissipative

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A bounded linear operator `A₂ : X →L[ℝ] X` has dissipative graph `(A₂ : X →ₗ[ℝ] X).toPMap ⊤`
if and only if `λ ‖x‖ ≤ ‖λ • x - A₂ x‖` for all `λ > 0` and `x ∈ X`. -/
theorem isDissipative_toPMap_top_iff (A₂ : X →L[ℝ] X) :
    IsDissipative ((A₂ : X →ₗ[ℝ] X).toPMap ⊤) ↔
      (∀ (lambda : ℝ) (x : X), 0 < lambda → lambda * ‖x‖ ≤ ‖lambda • x - A₂ x‖) := by
  rw [isDissipative_iff]
  refine ⟨fun h lambda x hlam => ?_, fun h lambda hlam x => h lambda (x : X) hlam⟩
  simpa using h lambda hlam ⟨x, trivial⟩

/-- **Equation (1) of Theorem 2.4**: When `A₂ : X →L[ℝ] X` intertwines `A₁ : X →ₗ.[ℝ] X` with
itself (`x ∈ D(A₁) → A₂ x ∈ D(A₁) ∧ A₁ (A₂ x) = A₂ (A₁ x)`), the shifted operators `λ I - A₁`
and `λ' I - A₂` commute on `D(A₁)` for all scalars `λ, λ' : ℝ`. -/
theorem smul_sub_comm_of_intertwines {A₁ : X →ₗ.[ℝ] X} {A₂ : X →L[ℝ] X}
    (hcomm : A₁.Intertwines A₁ A₂) (lambda lambda' : ℝ) (x : A₁.domain) :
    lambda • (lambda' • (x : X) - A₂ (x : X)) -
        A₁ ⟨lambda' • (x : X) - A₂ (x : X),
          A₁.domain.sub_mem (A₁.domain.smul_mem lambda' x.2) (hcomm.mem_domain x)⟩ =
      lambda' • (lambda • (x : X) - A₁ x) - A₂ (lambda • (x : X) - A₁ x) := by
  have h1 : A₁ ⟨lambda' • (x : X) - A₂ (x : X),
      A₁.domain.sub_mem (A₁.domain.smul_mem lambda' x.2) (hcomm.mem_domain x)⟩ =
      lambda' • A₁ x - A₁ ⟨A₂ (x : X), hcomm.mem_domain x⟩ := by
    have heq : (⟨lambda' • (x : X) - A₂ (x : X),
        A₁.domain.sub_mem (A₁.domain.smul_mem lambda' x.2) (hcomm.mem_domain x)⟩ : A₁.domain) =
        lambda' • x - ⟨A₂ (x : X), hcomm.mem_domain x⟩ :=
      Subtype.ext rfl
    rw [heq, A₁.map_sub, A₁.map_smul]
  rw [h1, ← hcomm.apply_eq x, map_sub, map_smul, smul_sub, smul_sub, smul_comm]
  abel

end BoundedDissipative

section MainTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem isClosed_of_isMDissipative {A : X →ₗ.[ℝ] X} (hm : IsMDissipative A) :
    A.IsClosed :=
  (dissipative_isClosed_iff_isClosed_range_at hm.isDissipative one_pos).mpr
    ((hm.smul_sub_surjective one_pos).range_eq ▸ isClosed_univ)

private theorem norm_resolvent_pow_le_of_isMDissipative {A : X →ₗ.[ℝ] X} (hm : IsMDissipative A)
    {n : ℕ} (hn : 1 ≤ n) {lambda : ℝ} (hlam : 0 < lambda) :
    ‖LinearPMap.resolvent A lambda ^ n‖ ≤ 1 / (lambda - 0) ^ n := by
  calc
    ‖LinearPMap.resolvent A lambda ^ n‖ ≤ ‖LinearPMap.resolvent A lambda‖ ^ n :=
      norm_pow_le' _ (by omega)
    _ ≤ (lambda⁻¹) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) (hm.norm_resolvent_le hlam) n
    _ = 1 / (lambda - 0) ^ n := by rw [sub_zero, inv_pow, one_div]

/-- **Resolvent commutation in Theorem 2.4(a)**: Let `A₁ : X →ₗ.[ℝ] X` and `A₂ : X →L[ℝ] X` be
dissipative operators on a Banach space such that `λ₁ I - A₁` and `λ₂ I - A₂` are surjective for
some `λ₁, λ₂ > 0` and `A₁ A₂ = A₂ A₁` (`A₁.Intertwines A₁ A₂`). Then for all `λ, λ' > 0`,
`R(λ', A₂) ∘ R(λ, A₁) = R(λ, A₁) ∘ R(λ', A₂)`. -/
theorem resolvent_comm_of_dissipative_bounded_comm
    {A₁ : X →ₗ.[ℝ] X} {A₂ : X →L[ℝ] X}
    (hdisp₁ : IsDissipative A₁)
    (hdisp₂ : IsDissipative ((A₂ : X →ₗ[ℝ] X).toPMap ⊤))
    (hsurj₁ : ∃ lambda₁ : ℝ, 0 < lambda₁ ∧
      Function.Surjective fun x : A₁.domain => lambda₁ • (x : X) - A₁ x)
    (hsurj₂ : ∃ lambda₂ : ℝ, 0 < lambda₂ ∧
      Function.Surjective fun x : X => lambda₂ • x - A₂ x)
    (hcomm : A₁.Intertwines A₁ A₂)
    {lambda lambda' : ℝ} (hlam : 0 < lambda) (hlam' : 0 < lambda') :
    LinearPMap.resolvent ((A₂ : X →ₗ[ℝ] X).toPMap ⊤) lambda' ∘L LinearPMap.resolvent A₁ lambda =
      LinearPMap.resolvent A₁ lambda ∘L
        LinearPMap.resolvent ((A₂ : X →ₗ[ℝ] X).toPMap ⊤) lambda' := by
  let A₂Op : X →ₗ.[ℝ] X := (A₂ : X →ₗ[ℝ] X).toPMap ⊤
  obtain ⟨lam₁, hlam₁, hs₁⟩ := hsurj₁
  obtain ⟨lam₂, hlam₂, hs₂⟩ := hsurj₂
  have hs₂Op : Function.Surjective fun x : A₂Op.domain => lam₂ • (x : X) - A₂Op x := by
    intro y
    obtain ⟨x, hx⟩ := hs₂ y
    exact ⟨⟨x, trivial⟩, hx⟩
  have hm₁ : IsMDissipative A₁ := hdisp₁.isMDissipative hlam₁ hs₁
  have hm₂ : IsMDissipative A₂Op := hdisp₂.isMDissipative hlam₂ hs₂Op
  have hres₁ : LinearPMap.IsResolventAt A₁ lambda (LinearPMap.resolvent A₁ lambda) :=
    LinearPMap.isResolventAt_resolvent (hm₁.mem_resolventSet hlam)
  have hres₂ : LinearPMap.IsResolventAt A₂Op lambda' (LinearPMap.resolvent A₂Op lambda') :=
    LinearPMap.isResolventAt_resolvent (hm₂.mem_resolventSet hlam')
  have hsurj_lam : Function.Surjective fun x : A₁.domain => lambda • (x : X) - A₁ x :=
    hm₁.smul_sub_surjective hlam
  have hsurj_lam' : Function.Surjective fun x : X => lambda' • x - A₂ x := by
    intro y
    obtain ⟨x, hx⟩ := hm₂.smul_sub_surjective hlam' y
    exact ⟨(x : X), hx⟩
  ext y
  obtain ⟨z, hz⟩ := hsurj_lam' y
  obtain ⟨x, hx⟩ := hsurj_lam z
  dsimp only at hz hx
  have hy_left : y = lambda' • (lambda • (x : X) - A₁ x) - A₂ (lambda • (x : X) - A₁ x) := by
    rw [hx, hz]
  let w : A₁.domain := ⟨lambda' • (x : X) - A₂ (x : X),
    A₁.domain.sub_mem (A₁.domain.smul_mem lambda' x.2) (hcomm.mem_domain x)⟩
  have hy_right : y = lambda • (w : X) - A₁ w := by
    rw [hy_left]
    exact (smul_sub_comm_of_intertwines hcomm lambda lambda' x).symm
  have hL : LinearPMap.resolvent A₂Op lambda' (LinearPMap.resolvent A₁ lambda y) = (x : X) := by
    have h1 : LinearPMap.resolvent A₁ lambda y = (w : X) := by
      rw [hy_right]
      exact hres₁.apply_smul_sub w
    rw [h1]
    exact hres₂.apply_smul_sub ⟨(x : X), trivial⟩
  have hR : LinearPMap.resolvent A₁ lambda (LinearPMap.resolvent A₂Op lambda' y) = (x : X) := by
    have h2 : LinearPMap.resolvent A₂Op lambda' y = lambda • (x : X) - A₁ x := by
      rw [hy_left]
      exact hres₂.apply_smul_sub ⟨lambda • (x : X) - A₁ x, trivial⟩
    rw [h2]
    exact hres₁.apply_smul_sub x
  simp only [ContinuousLinearMap.comp_apply]
  rw [hL, hR]

/-- **Theorem 2.4(a) (Two-parameter Lumer--Phillips theorem, sufficiency)**: Let `A₁` be a densely
defined dissipative linear operator on a real Banach space `X` and `A₂ : X →L[ℝ] X` be a bounded
dissipative linear operator on `X`. If there exist `λ₁, λ₂ > 0` such that `R(λ₁ I - A₁) = X` and
`R(λ₂ I - A₂) = X`, and `A₁ A₂ = A₂ A₁` (`A₁.Intertwines A₁ A₂`), then `(A₁, A₂)` is the
infinitesimal generator of a two-parameter $C_0$-semigroup of contractions on `X`. -/
theorem twoParameterLumerPhillips_of_dissipative
    {A₁ : X →ₗ.[ℝ] X} {A₂ : X →L[ℝ] X}
    (hdense₁ : Dense (A₁.domain : Set X))
    (hdisp₁ : IsDissipative A₁)
    (hdisp₂ : IsDissipative ((A₂ : X →ₗ[ℝ] X).toPMap ⊤))
    (hsurj₁ : ∃ lambda₁ : ℝ, 0 < lambda₁ ∧
      Function.Surjective fun x : A₁.domain => lambda₁ • (x : X) - A₁ x)
    (hsurj₂ : ∃ lambda₂ : ℝ, 0 < lambda₂ ∧
      Function.Surjective fun x : X => lambda₂ • x - A₂ x)
    (hcomm : A₁.Intertwines A₁ A₂) :
    ∃ W : TwoParameterContractionSemigroup X,
      W.toTwoParameterC0Semigroup.IsGeneratorOf A₁ ((A₂ : X →ₗ[ℝ] X).toPMap ⊤) := by
  let A₂Op : X →ₗ.[ℝ] X := (A₂ : X →ₗ[ℝ] X).toPMap ⊤
  obtain ⟨lam₁, hlam₁, hs₁⟩ := hsurj₁
  obtain ⟨lam₂, hlam₂, hs₂⟩ := hsurj₂
  have hs₂Op : Function.Surjective fun x : A₂Op.domain => lam₂ • (x : X) - A₂Op x := by
    intro y
    obtain ⟨x, hx⟩ := hs₂ y
    exact ⟨⟨x, trivial⟩, hx⟩
  have hm₁ : IsMDissipative A₁ := hdisp₁.isMDissipative hlam₁ hs₁
  have hm₂ : IsMDissipative A₂Op := hdisp₂.isMDissipative hlam₂ hs₂Op
  have hdense₂ : Dense (A₂Op.domain : Set X) := by
    have htop : (A₂Op.domain : Set X) = Set.univ := by
      ext x
      simp [A₂Op]
    rw [htop]
    exact dense_univ
  have hhy :
      (A₁.IsClosed ∧ Dense (A₁.domain : Set X) ∧
        A₂Op.IsClosed ∧ Dense (A₂Op.domain : Set X) ∧
        (∀ lambda lambda' : ℝ, 0 < lambda → 0 < lambda' →
          LinearPMap.resolvent A₂Op lambda' ∘L LinearPMap.resolvent A₁ lambda =
            LinearPMap.resolvent A₁ lambda ∘L LinearPMap.resolvent A₂Op lambda')) ∧
      (Set.Ioi (0 : ℝ) ⊆ LinearPMap.resolventSet A₁ ∧
        Set.Ioi (0 : ℝ) ⊆ LinearPMap.resolventSet A₂Op ∧
        ∃ M : ℝ, 1 ≤ M ∧
          (∀ (n : ℕ) (lambda : ℝ), 1 ≤ n → 0 < lambda →
            ‖LinearPMap.resolvent A₁ lambda ^ n‖ ≤ M / (lambda - 0) ^ n) ∧
          (∀ (n : ℕ) (lambda' : ℝ), 1 ≤ n → 0 < lambda' →
            ‖LinearPMap.resolvent A₂Op lambda' ^ n‖ ≤ M / (lambda' - 0) ^ n)) := by
    refine ⟨⟨isClosed_of_isMDissipative hm₁, hdense₁, isClosed_of_isMDissipative hm₂, hdense₂,
        fun _ _ hlam hlam' => resolvent_comm_of_dissipative_bounded_comm hdisp₁ hdisp₂
          ⟨lam₁, hlam₁, hs₁⟩ ⟨lam₂, hlam₂, hs₂⟩ hcomm hlam hlam'⟩,
      ⟨fun _ h => hm₁.mem_resolventSet h, fun _ h => hm₂.mem_resolventSet h, 1, le_rfl,
        fun _ _ hn hlam => norm_resolvent_pow_le_of_isMDissipative hm₁ hn hlam,
        fun _ _ hn hlam' => norm_resolvent_pow_le_of_isMDissipative hm₂ hn hlam'⟩⟩
  obtain ⟨T, _, hgen, _⟩ := (twoParameter_hilleYosida_generation_iff A₁ A₂Op 0 0).mpr hhy
  obtain ⟨hgen₁, hgen₂⟩ := (T.isGeneratorOf_iff A₁ A₂Op).mp hgen
  obtain ⟨u, hu⟩ := hm₁.exists_contractionSemigroup_generator_eq hdense₁
  obtain ⟨v, hv⟩ := hm₂.exists_contractionSemigroup_generator_eq hdense₂
  have hu_eq : u.toStronglyContinuousSemigroup = T.fstSemigroup :=
    StronglyContinuousSemigroup.eq_of_generator_eq (hu.trans hgen₁.symm)
  have hv_eq : v.toStronglyContinuousSemigroup = T.sndSemigroup :=
    StronglyContinuousSemigroup.eq_of_generator_eq (hv.trans hgen₂.symm)
  refine ⟨⟨T, fun p => ?_⟩, hgen⟩
  change ‖T p‖ ≤ 1
  rw [T.map_eq_comp_fstSemigroup_sndSemigroup p.1 p.2, ← hu_eq, ← hv_eq]
  calc
    ‖(u.toStronglyContinuousSemigroup p.1).comp (v.toStronglyContinuousSemigroup p.2)‖ ≤
        ‖u p.1‖ * ‖v p.2‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (u.contracting p.1) (v.contracting p.2) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- **Theorem 2.4(b) (Two-parameter Lumer--Phillips theorem, necessity)**: If `(A₁, A₂)` is the
infinitesimal generator of a two-parameter $C_0$-semigroup `W` of contractions on a real Banach
space `X`, then for all `λ > 0`, `R(λ I - A₁) = R(λ I - A₂) = X`, `A₁` and `A₂` are dissipative,
and `x* (A₁ x) ≤ 0` and `y* (A₂ y) ≤ 0` for all `x ∈ D(A₁)`, `y ∈ D(A₂)`, `x* ∈ F(x)`, and
`y* ∈ F(y)`. -/
theorem twoParameterLumerPhillips_to_dissipative
    (W : TwoParameterContractionSemigroup X) {A₁ A₂ : X →ₗ.[ℝ] X}
    (hgen : W.toTwoParameterC0Semigroup.IsGeneratorOf A₁ A₂) :
    (∀ lambda : ℝ, 0 < lambda →
        Function.Surjective fun x : A₁.domain => lambda • (x : X) - A₁ x) ∧
      (∀ lambda : ℝ, 0 < lambda →
        Function.Surjective fun y : A₂.domain => lambda • (y : X) - A₂ y) ∧
      IsDissipative A₁ ∧
      IsDissipative A₂ ∧
      (∀ (x : A₁.domain) (xstar : X →L[ℝ] ℝ),
        xstar ∈ TauCeti.dualitySet ℝ (x : X) → xstar (A₁ x) ≤ 0) ∧
      (∀ (y : A₂.domain) (ystar : X →L[ℝ] ℝ),
        ystar ∈ TauCeti.dualitySet ℝ (y : X) → ystar (A₂ y) ≤ 0) := by
  obtain ⟨hgen₁, hgen₂⟩ := (W.toTwoParameterC0Semigroup.isGeneratorOf_iff A₁ A₂).mp hgen
  have hdisp₁ : IsDissipative A₁ := by
    rw [← hgen₁, ← W.fstContractionSemigroup_toStronglyContinuousSemigroup]
    exact W.fstContractionSemigroup.isDissipative_generator
  have hdisp₂ : IsDissipative A₂ := by
    rw [← hgen₂, ← W.sndContractionSemigroup_toStronglyContinuousSemigroup]
    exact W.sndContractionSemigroup.isDissipative_generator
  have hm₁ : IsMDissipative A₁ := by
    rw [← hgen₁, ← W.fstContractionSemigroup_toStronglyContinuousSemigroup]
    exact W.fstContractionSemigroup.isMDissipative_generator
  have hm₂ : IsMDissipative A₂ := by
    rw [← hgen₂, ← W.sndContractionSemigroup_toStronglyContinuousSemigroup]
    exact W.sndContractionSemigroup.isMDissipative_generator
  refine ⟨fun _ hlam => hm₁.smul_sub_surjective hlam,
    fun _ hlam => hm₂.smul_sub_surjective hlam,
    hdisp₁, hdisp₂, fun x xstar hxstar => ?_, fun y ystar hystar => ?_⟩
  · have hgen₁' : W.fstContractionSemigroup.toStronglyContinuousSemigroup.generator = A₁ := by
      simpa using hgen₁
    subst hgen₁'
    exact W.fstContractionSemigroup.apply_generator_nonpos_of_mem_dualitySet x hxstar
  · have hgen₂' : W.sndContractionSemigroup.toStronglyContinuousSemigroup.generator = A₂ := by
      simpa using hgen₂
    subst hgen₂'
    exact W.sndContractionSemigroup.apply_generator_nonpos_of_mem_dualitySet y hystar

/-- **Theorem 2.4 (Two-parameter Lumer--Phillips theorem, combined)**: For a densely defined
operator `A₁ : X →ₗ.[ℝ] X` and a bounded operator `A₂ : X →L[ℝ] X` with `A₁ A₂ = A₂ A₁`
(`A₁.Intertwines A₁ A₂`) on a real Banach space `X`, `(A₁, A₂)` generates a two-parameter
contraction $C_0$-semigroup if and only if `A₁` and `A₂` are dissipative and `λ₁ I - A₁` and
`λ₂ I - A₂` are surjective for some (equivalently, every) `λ₁, λ₂ > 0`. -/
theorem twoParameterLumerPhillips_iff
    {A₁ : X →ₗ.[ℝ] X} {A₂ : X →L[ℝ] X}
    (hdense₁ : Dense (A₁.domain : Set X))
    (hcomm : A₁.Intertwines A₁ A₂) :
    (∃ W : TwoParameterContractionSemigroup X,
        W.toTwoParameterC0Semigroup.IsGeneratorOf A₁ ((A₂ : X →ₗ[ℝ] X).toPMap ⊤)) ↔
      IsDissipative A₁ ∧
        IsDissipative ((A₂ : X →ₗ[ℝ] X).toPMap ⊤) ∧
        (∃ lambda₁ : ℝ, 0 < lambda₁ ∧
          Function.Surjective fun x : A₁.domain => lambda₁ • (x : X) - A₁ x) ∧
        (∃ lambda₂ : ℝ, 0 < lambda₂ ∧
          Function.Surjective fun x : X => lambda₂ • x - A₂ x) := by
  constructor
  · rintro ⟨W, hgen⟩
    obtain ⟨hs₁, hs₂, hd₁, hd₂, _, _⟩ := twoParameterLumerPhillips_to_dissipative W hgen
    refine ⟨hd₁, hd₂, ⟨1, one_pos, hs₁ 1 one_pos⟩, ⟨1, one_pos, fun y => ?_⟩⟩
    obtain ⟨x, hx⟩ := hs₂ 1 one_pos y
    exact ⟨(x : X), hx⟩
  · rintro ⟨hd₁, hd₂, hs₁, hs₂⟩
    exact twoParameterLumerPhillips_of_dissipative hdense₁ hd₁ hd₂ hs₁ hs₂ hcomm

/-- **Remark 2.1 (m-Dissipative restatement for bounded `A₂`)**: A pair `(A₁, A₂)` with `A₁`
densely defined and `A₂ : X →L[ℝ] X` bounded satisfying `A₁ A₂ = A₂ A₁` generates a
two-parameter contraction $C_0$-semigroup if and only if both `A₁` and `A₂` are m-dissipative. -/
theorem twoParameterContraction_iff_mDissipative_comm
    {A₁ : X →ₗ.[ℝ] X} {A₂ : X →L[ℝ] X}
    (hdense₁ : Dense (A₁.domain : Set X))
    (hcomm : A₁.Intertwines A₁ A₂) :
    (∃ W : TwoParameterContractionSemigroup X,
        W.toTwoParameterC0Semigroup.IsGeneratorOf A₁ ((A₂ : X →ₗ[ℝ] X).toPMap ⊤)) ↔
      IsMDissipative A₁ ∧ IsMDissipative ((A₂ : X →ₗ[ℝ] X).toPMap ⊤) := by
  rw [twoParameterLumerPhillips_iff hdense₁ hcomm]
  constructor
  · rintro ⟨hd₁, hd₂, ⟨lam₁, hlam₁, hs₁⟩, ⟨lam₂, hlam₂, hs₂⟩⟩
    refine ⟨hd₁.isMDissipative hlam₁ hs₁, hd₂.isMDissipative hlam₂ fun y => ?_⟩
    obtain ⟨x, hx⟩ := hs₂ y
    exact ⟨⟨x, trivial⟩, hx⟩
  · rintro ⟨hm₁, hm₂⟩
    refine ⟨hm₁.isDissipative, hm₂.isDissipative,
      ⟨1, one_pos, hm₁.smul_sub_surjective one_pos⟩, ⟨1, one_pos, fun y => ?_⟩⟩
    obtain ⟨x, hx⟩ := hm₂.smul_sub_surjective one_pos y
    exact ⟨(x : X), hx⟩

/-- **Remark 2.1 (General m-dissipative characterization)**: A pair `(A₁, A₂)` of densely defined
linear operators on a real Banach space `X` is the infinitesimal generator of a two-parameter
contraction $C_0$-semigroup if and only if `A₁` and `A₂` are m-dissipative and their resolvents
commute (`R(λ', A₂) ∘ R(λ, A₁) = R(λ, A₁) ∘ R(λ', A₂)` for all `λ, λ' > 0`). -/
theorem twoParameterContraction_iff_mDissipative_resolvent_comm
    {A₁ A₂ : X →ₗ.[ℝ] X}
    (hdense₁ : Dense (A₁.domain : Set X))
    (hdense₂ : Dense (A₂.domain : Set X)) :
    (∃ W : TwoParameterContractionSemigroup X,
        W.toTwoParameterC0Semigroup.IsGeneratorOf A₁ A₂) ↔
      IsMDissipative A₁ ∧ IsMDissipative A₂ ∧
        ∀ lambda lambda' : ℝ, 0 < lambda → 0 < lambda' →
          LinearPMap.resolvent A₂ lambda' ∘L LinearPMap.resolvent A₁ lambda =
            LinearPMap.resolvent A₁ lambda ∘L LinearPMap.resolvent A₂ lambda' := by
  constructor
  · rintro ⟨W, hgen⟩
    obtain ⟨hgen₁, hgen₂⟩ := (W.toTwoParameterC0Semigroup.isGeneratorOf_iff A₁ A₂).mp hgen
    have hm₁ : IsMDissipative A₁ := by
      rw [← hgen₁, ← W.fstContractionSemigroup_toStronglyContinuousSemigroup]
      exact W.fstContractionSemigroup.isMDissipative_generator
    have hm₂ : IsMDissipative A₂ := by
      rw [← hgen₂, ← W.sndContractionSemigroup_toStronglyContinuousSemigroup]
      exact W.sndContractionSemigroup.isMDissipative_generator
    have hhy := (twoParameter_hilleYosida_generation_iff A₁ A₂ 0 0).mp
      ⟨W.toTwoParameterC0Semigroup, 1, hgen, W.hasGrowthBound_zero_zero_one⟩
    exact ⟨hm₁, hm₂, hhy.1.2.2.2.2⟩
  · rintro ⟨hm₁, hm₂, hcomm⟩
    obtain ⟨u, hu⟩ := hm₁.exists_contractionSemigroup_generator_eq hdense₁
    obtain ⟨v, hv⟩ := hm₂.exists_contractionSemigroup_generator_eq hdense₂
    have hhy :
        (A₁.IsClosed ∧ Dense (A₁.domain : Set X) ∧
          A₂.IsClosed ∧ Dense (A₂.domain : Set X) ∧
          (∀ lambda lambda' : ℝ, 0 < lambda → 0 < lambda' →
            LinearPMap.resolvent A₂ lambda' ∘L LinearPMap.resolvent A₁ lambda =
              LinearPMap.resolvent A₁ lambda ∘L LinearPMap.resolvent A₂ lambda')) ∧
        (Set.Ioi (0 : ℝ) ⊆ LinearPMap.resolventSet A₁ ∧
          Set.Ioi (0 : ℝ) ⊆ LinearPMap.resolventSet A₂ ∧
          ∃ M : ℝ, 1 ≤ M ∧
            (∀ (n : ℕ) (lambda : ℝ), 1 ≤ n → 0 < lambda →
              ‖LinearPMap.resolvent A₁ lambda ^ n‖ ≤ M / (lambda - 0) ^ n) ∧
            (∀ (n : ℕ) (lambda' : ℝ), 1 ≤ n → 0 < lambda' →
              ‖LinearPMap.resolvent A₂ lambda' ^ n‖ ≤ M / (lambda' - 0) ^ n)) := by
      refine ⟨⟨isClosed_of_isMDissipative hm₁, hdense₁, isClosed_of_isMDissipative hm₂, hdense₂,
          hcomm⟩,
        ⟨fun _ h => hm₁.mem_resolventSet h, fun _ h => hm₂.mem_resolventSet h, 1, le_rfl,
          fun _ _ hn hlam => norm_resolvent_pow_le_of_isMDissipative hm₁ hn hlam,
          fun _ _ hn hlam' => norm_resolvent_pow_le_of_isMDissipative hm₂ hn hlam'⟩⟩
    obtain ⟨T, _, hgen, _⟩ := (twoParameter_hilleYosida_generation_iff A₁ A₂ 0 0).mpr hhy
    obtain ⟨hgen₁, hgen₂⟩ := (T.isGeneratorOf_iff A₁ A₂).mp hgen
    have hu_eq : u.toStronglyContinuousSemigroup = T.fstSemigroup :=
      StronglyContinuousSemigroup.eq_of_generator_eq (hu.trans hgen₁.symm)
    have hv_eq : v.toStronglyContinuousSemigroup = T.sndSemigroup :=
      StronglyContinuousSemigroup.eq_of_generator_eq (hv.trans hgen₂.symm)
    refine ⟨⟨T, fun p => ?_⟩, hgen⟩
    change ‖T p‖ ≤ 1
    rw [T.map_eq_comp_fstSemigroup_sndSemigroup p.1 p.2, ← hu_eq, ← hv_eq]
    calc
      ‖(u.toStronglyContinuousSemigroup p.1).comp (v.toStronglyContinuousSemigroup p.2)‖ ≤
          ‖u p.1‖ * ‖v p.2‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (u.contracting p.1) (v.contracting p.2) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1

end MainTheorem

end Papers.arxiv_1310_2668

end
