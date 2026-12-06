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
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# The Two-Parameter Lumer--Phillips Theorem

This module formalizes the main theorem (Theorem 2.4(a) and Theorem 2.4(b)) and the $m$-dissipative
restatement (Remark 2.1) of Rasoul Abazari, Assadollah Niknam, and Mahmoud Hassani, *The
Lumer--Phillips Theorem For Two--parameter $C_0$--semigroups* (`arXiv:1310.2668v1`), in both the
real Banach-space setting (`[NormedSpace ℝ X]`) and the complex Banach-space setting
(`[NormedSpace ℂ X]`).

## Main declarations

* `Papers.arxiv_1310_2668.isDissipative_toPMap_top_iff`,
  `Papers.arxiv_1310_2668.isDissipative_toPMap_top_complex_iff`: equivalence between dissipativity
  and the standard norm inequality for a bounded operator `A₂`.
* `Papers.arxiv_1310_2668.smul_sub_comm_of_intertwines`,
  `Papers.arxiv_1310_2668.smul_sub_comm_of_intertwines_complex`: algebraic commutation
  `(λ I - A₁)((λ' I - A₂) x) = (λ' I - A₂)((λ I - A₁) x)` on `D(A₁)` when `A₂` commutes with `A₁`
  (Equation (1) of the paper).
* `Papers.arxiv_1310_2668.resolvent_comm_of_dissipative_bounded_comm`,
  `Papers.arxiv_1310_2668.resolvent_comm_of_dissipative_bounded_comm_complex`: commutation of the
  resolvents `R(λ', A₂) ∘ R(λ, A₁) = R(λ, A₁) ∘ R(λ', A₂)` for all `λ, λ' > 0`.
* `Papers.arxiv_1310_2668.twoParameterLumerPhillips_of_dissipative`,
  `Papers.arxiv_1310_2668.twoParameterLumerPhillips_of_dissipative_complex`: sufficiency direction
  of the two-parameter Lumer--Phillips theorem (Theorem 2.4(a)).
* `Papers.arxiv_1310_2668.twoParameterLumerPhillips_to_dissipative`,
  `Papers.arxiv_1310_2668.twoParameterLumerPhillips_to_dissipative_complex`: necessity direction
  of the two-parameter Lumer--Phillips theorem (Theorem 2.4(b)).
* `Papers.arxiv_1310_2668.twoParameterLumerPhillips_iff`,
  `Papers.arxiv_1310_2668.twoParameterLumerPhillips_iff_complex`: combined necessary and
  sufficient characterization when `A₂` is bounded (Theorem 2.4).
* `Papers.arxiv_1310_2668.twoParameterContraction_iff_mDissipative_comm`,
  `Papers.arxiv_1310_2668.twoParameterContraction_iff_mDissipative_resolvent_comm`,
  `Papers.arxiv_1310_2668.twoParameterContraction_iff_mDissipative_comm_complex`, and
  `Papers.arxiv_1310_2668.twoParameterContraction_iff_mDissipative_resolvent_comm_complex`:
  $m$-dissipative characterizations of two-parameter contraction $C_0$-semigroup generators
  (Remark 2.1).

## Source correspondence

* `main.tex`:
  - Theorem 2.4(a) statement & proof (lines 157–160, 172–197) —
    `smul_sub_comm_of_intertwines`, `smul_sub_comm_of_intertwines_complex`,
    `resolvent_comm_of_dissipative_bounded_comm`,
    `resolvent_comm_of_dissipative_bounded_comm_complex`,
    `twoParameterLumerPhillips_of_dissipative`, `twoParameterLumerPhillips_of_dissipative_complex`.
  - Theorem 2.4(b) statement & proof (lines 162–167, 199–215) —
    `twoParameterLumerPhillips_to_dissipative`, `twoParameterLumerPhillips_to_dissipative_complex`,
    `twoParameterLumerPhillips_iff`, `twoParameterLumerPhillips_iff_complex`.
  - Remark 2.1 characterization (lines 243–245) —
    `twoParameterContraction_iff_mDissipative_comm`,
    `twoParameterContraction_iff_mDissipative_resolvent_comm`,
    `twoParameterContraction_iff_mDissipative_comm_complex`,
    `twoParameterContraction_iff_mDissipative_resolvent_comm_complex`.

## Formalization notes

In `main.tex` (lines 173 and 200), the proof of Theorem 2.4 writes
$\rho(A_1) \supset [0, \infty)$ and $\rho(A_2) \supset [0, \infty)$. The endpoint $\lambda = 0$
need not lie in $\rho(A_i)$ (for example, when $A_1 = A_2 = 0$), and the proof uses the open
ray $(0, \infty) \subset \rho(A_i)$ (respectively $\{\mathrm{Re}\,\lambda > 0\} \subset
\rho(A_i)$ over $\mathbb{C}$). In Remark 2.1 (lines 243–245), the unbounded restatement drops
boundedness of $A_2$ while retaining $A_1 A_2 = A_2 A_1$; here we formalize both the bounded-$A_2$
characterization and the general resolvent-commutativity characterization over both real and
complex Banach spaces. See `README.md` (`## Formalization Notes`).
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

/-! ### Complex Banach-space versions: Theorem 2.4 and Remark 2.1 over `ℂ` -/

section ComplexLumerPhillips

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bounded complex linear operator `A₂ : X →L[ℂ] X` is complex dissipative if and only if
`λ ‖x‖ ≤ ‖(λ : ℂ) • x - A₂ x‖` for all `λ > 0` and `x ∈ X`. -/
theorem isDissipative_toPMap_top_complex_iff (A₂ : X →L[ℂ] X) :
    IsComplexDissipative ((A₂ : X →ₗ[ℂ] X).toPMap ⊤) ↔
      (∀ (lambda : ℝ) (x : X), 0 < lambda → lambda * ‖x‖ ≤ ‖(lambda : ℂ) • x - A₂ x‖) := by
  rw [isComplexDissipative_iff, dissipative_iff_norm_le_complex]
  refine ⟨fun h lambda x hlam => ?_, fun h x lambda hlam => h lambda (x : X) hlam⟩
  simpa using h ⟨x, trivial⟩ lambda hlam

/-- **Equation (1) of Theorem 2.4 (complex Banach space)**: When `A₂ : X →L[ℂ] X` intertwines
`A₁ : X →ₗ.[ℂ] X` with itself, the shifted operators `λ I - A₁` and `λ' I - A₂` commute on
`D(A₁)` for all complex scalars `λ, λ' : ℂ`. -/
theorem smul_sub_comm_of_intertwines_complex {A₁ : X →ₗ.[ℂ] X} {A₂ : X →L[ℂ] X}
    (hcomm : A₁.Intertwines A₁ A₂) (lambda lambda' : ℂ) (x : A₁.domain) :
    lambda • (lambda' • (x : X) - A₂ (x : X)) -
        A₁ ⟨lambda' • (x : X) - A₂ (x : X),
          A₁.domain.sub_mem (A₁.domain.smul_mem lambda' x.2) (hcomm.mem_domain x)⟩ =
      lambda' • (lambda • (x : X) - A₁ x) - A₂ (lambda • (x : X) - A₁ x) := by
  have h1 : A₁ ⟨lambda' • (x : X) - A₂ (x : X),
      A₁.domain.sub_mem (A₁.domain.smul_mem lambda' x.2) (hcomm.mem_domain x)⟩ =
      lambda' • A₁ x - A₁ ⟨A₂ (x : X), hcomm.mem_domain x⟩ := by
    have heq : (⟨lambda' • (x : X) - A₂ (x : X),
        A₁.domain.sub_mem (A₁.domain.smul_mem lambda' x.2) (hcomm.mem_domain x)⟩ :
        A₁.domain) =
        lambda' • x - ⟨A₂ (x : X), hcomm.mem_domain x⟩ :=
      Subtype.ext rfl
    rw [heq, A₁.map_sub, A₁.map_smul]
  rw [h1, ← hcomm.apply_eq x, map_sub, map_smul, smul_sub, smul_sub, smul_comm]
  abel

private theorem restricts_toPMap_top_eq (A₂ : X →L[ℂ] X) :
    ((A₂ : X →ₗ[ℂ] X).toPMap ⊤).restrictScalars ℝ =
      ((A₂.restrictScalars ℝ : X →ₗ[ℝ] X).toPMap ⊤) := by
  refine LinearPMap.ext (by ext x; simp [LinearPMap.restrictScalars_domain]) fun x y hxy => ?_
  simp [LinearPMap.restrictScalars_apply]

private theorem intertwines_restrictScalars {A₁ : X →ₗ.[ℂ] X} {A₂ : X →L[ℂ] X}
    (hcomm : A₁.Intertwines A₁ A₂) :
    (A₁.restrictScalars ℝ).Intertwines (A₁.restrictScalars ℝ) (A₂.restrictScalars ℝ) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · exact (A₁.mem_restrictScalars_domain ℝ).mpr
      (hcomm.mem_domain ⟨(x : X), (A₁.mem_restrictScalars_domain ℝ).mp x.2⟩)
  · simpa [LinearPMap.restrictScalars_apply] using
      hcomm.apply_eq ⟨(x : X), (A₁.mem_restrictScalars_domain ℝ).mp x.2⟩

variable [CompleteSpace X]

/-- **Resolvent commutation in Theorem 2.4(a) (complex Banach space)**: For complex dissipative
operators `A₁ : X →ₗ.[ℂ] X` and `A₂ : X →L[ℂ] X` with `λ₁ I - A₁` and `λ₂ I - A₂` surjective for
some `λ₁, λ₂ > 0` and `A₁.Intertwines A₁ A₂`, the complex resolvents commute for all `λ, λ' > 0`. -/
theorem resolvent_comm_of_dissipative_bounded_comm_complex
    {A₁ : X →ₗ.[ℂ] X} {A₂ : X →L[ℂ] X}
    (hdisp₁ : IsComplexDissipative A₁)
    (hdisp₂ : IsComplexDissipative ((A₂ : X →ₗ[ℂ] X).toPMap ⊤))
    (hsurj₁ : ∃ lambda₁ : ℝ, 0 < lambda₁ ∧
      Function.Surjective fun x : A₁.domain => (lambda₁ : ℂ) • (x : X) - A₁ x)
    (hsurj₂ : ∃ lambda₂ : ℝ, 0 < lambda₂ ∧
      Function.Surjective fun x : X => (lambda₂ : ℂ) • x - A₂ x)
    (hcomm : A₁.Intertwines A₁ A₂)
    {lambda lambda' : ℝ} (hlam : 0 < lambda) (hlam' : 0 < lambda') :
    LinearPMap.resolvent ((A₂ : X →ₗ[ℂ] X).toPMap ⊤) (lambda' : ℂ) ∘L
        LinearPMap.resolvent A₁ (lambda : ℂ) =
      LinearPMap.resolvent A₁ (lambda : ℂ) ∘L
        LinearPMap.resolvent ((A₂ : X →ₗ[ℂ] X).toPMap ⊤) (lambda' : ℂ) := by
  have hd₁ : IsDissipative (A₁.restrictScalars ℝ) :=
    (isComplexDissipative_iff_isDissipative_restrictScalars A₁).mp hdisp₁
  have hd₂ : IsDissipative ((A₂.restrictScalars ℝ : X →ₗ[ℝ] X).toPMap ⊤) := by
    rw [← restricts_toPMap_top_eq]
    exact (isComplexDissipative_iff_isDissipative_restrictScalars
      ((A₂ : X →ₗ[ℂ] X).toPMap ⊤)).mp hdisp₂
  have hs₁ : ∃ lambda₁ : ℝ, 0 < lambda₁ ∧
      Function.Surjective fun x : (A₁.restrictScalars ℝ).domain =>
        lambda₁ • (x : X) - (A₁.restrictScalars ℝ) x := by
    obtain ⟨lam₁, hlam₁, h⟩ := hsurj₁
    refine ⟨lam₁, hlam₁, fun y => ?_⟩
    obtain ⟨x, hx⟩ := h y
    exact ⟨⟨(x : X), (A₁.mem_restrictScalars_domain ℝ).mpr x.2⟩,
      by simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using hx⟩
  have hs₂ : ∃ lambda₂ : ℝ, 0 < lambda₂ ∧
      Function.Surjective fun x : X => lambda₂ • x - (A₂.restrictScalars ℝ) x := by
    obtain ⟨lam₂, hlam₂, h⟩ := hsurj₂
    refine ⟨lam₂, hlam₂, fun y => ?_⟩
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, by simpa [Complex.coe_smul] using hx⟩
  have hcomm_r := resolvent_comm_of_dissipative_bounded_comm hd₁ hd₂ hs₁ hs₂
    (intertwines_restrictScalars hcomm) hlam hlam'
  have hm₁ : IsMDissipative (A₁.restrictScalars ℝ) := hd₁.isMDissipative hs₁.choose_spec.1
    hs₁.choose_spec.2
  have hm₂ : IsMDissipative ((A₂.restrictScalars ℝ : X →ₗ[ℝ] X).toPMap ⊤) := by
    refine hd₂.isMDissipative hs₂.choose_spec.1 fun y => ?_
    obtain ⟨x, hx⟩ := hs₂.choose_spec.2 y
    exact ⟨⟨x, trivial⟩, hx⟩
  have hr₁ : (LinearPMap.resolvent A₁ (lambda : ℂ)).restrictScalars ℝ =
      LinearPMap.resolvent (A₁.restrictScalars ℝ) lambda :=
    LinearPMap.restrictScalars_resolvent (hm₁.mem_resolventSet hlam)
  have hr₂ : (LinearPMap.resolvent ((A₂ : X →ₗ[ℂ] X).toPMap ⊤) (lambda' : ℂ)).restrictScalars ℝ =
      LinearPMap.resolvent ((A₂.restrictScalars ℝ : X →ₗ[ℝ] X).toPMap ⊤) lambda' := by
    rw [← restricts_toPMap_top_eq]
    exact LinearPMap.restrictScalars_resolvent (by
      rw [restricts_toPMap_top_eq]
      exact hm₂.mem_resolventSet hlam')
  ext x
  have hpt := DFunLike.congr_fun hcomm_r x
  simp only [ContinuousLinearMap.comp_apply, ← hr₁, ← hr₂,
    ContinuousLinearMap.coe_restrictScalars'] at hpt
  exact hpt

/-- **Theorem 2.4(a) (Two-parameter Lumer--Phillips theorem, sufficiency, complex Banach space)**:
Let `A₁ : X →ₗ.[ℂ] X` be densely defined and dissipative (`Re⟨A₁ x, x*⟩ ≤ 0`) and `A₂ : X →L[ℂ] X`
be bounded and dissipative on a complex Banach space `X`. If there exist `λ₁, λ₂ > 0` such that
`R(λ₁ I - A₁) = X` and `R(λ₂ I - A₂) = X`, and `A₁ A₂ = A₂ A₁` (`A₁.Intertwines A₁ A₂`), then
`(A₁, A₂)` is the complex infinitesimal generator of a complex-linear two-parameter
$C_0$-semigroup of contractions on `X`. -/
theorem twoParameterLumerPhillips_of_dissipative_complex
    {A₁ : X →ₗ.[ℂ] X} {A₂ : X →L[ℂ] X}
    (hdense₁ : Dense (A₁.domain : Set X))
    (hdisp₁ : IsComplexDissipative A₁)
    (hdisp₂ : IsComplexDissipative ((A₂ : X →ₗ[ℂ] X).toPMap ⊤))
    (hsurj₁ : ∃ lambda₁ : ℝ, 0 < lambda₁ ∧
      Function.Surjective fun x : A₁.domain => (lambda₁ : ℂ) • (x : X) - A₁ x)
    (hsurj₂ : ∃ lambda₂ : ℝ, 0 < lambda₂ ∧
      Function.Surjective fun x : X => (lambda₂ : ℂ) • x - A₂ x)
    (hcomm : A₁.Intertwines A₁ A₂) :
    ∃ W : TwoParameterContractionSemigroup X,
      W.toTwoParameterC0Semigroup.IsComplexGeneratorOf A₁ ((A₂ : X →ₗ[ℂ] X).toPMap ⊤) := by
  have hdense₁_r : Dense ((A₁.restrictScalars ℝ).domain : Set X) := by
    simpa [LinearPMap.restrictScalars_domain] using hdense₁
  have hd₁ : IsDissipative (A₁.restrictScalars ℝ) :=
    (isComplexDissipative_iff_isDissipative_restrictScalars A₁).mp hdisp₁
  have hd₂ : IsDissipative ((A₂.restrictScalars ℝ : X →ₗ[ℝ] X).toPMap ⊤) := by
    rw [← restricts_toPMap_top_eq]
    exact (isComplexDissipative_iff_isDissipative_restrictScalars
      ((A₂ : X →ₗ[ℂ] X).toPMap ⊤)).mp hdisp₂
  have hs₁ : ∃ lambda₁ : ℝ, 0 < lambda₁ ∧
      Function.Surjective fun x : (A₁.restrictScalars ℝ).domain =>
        lambda₁ • (x : X) - (A₁.restrictScalars ℝ) x := by
    obtain ⟨lam₁, hlam₁, h⟩ := hsurj₁
    refine ⟨lam₁, hlam₁, fun y => ?_⟩
    obtain ⟨x, hx⟩ := h y
    exact ⟨⟨(x : X), (A₁.mem_restrictScalars_domain ℝ).mpr x.2⟩,
      by simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using hx⟩
  have hs₂ : ∃ lambda₂ : ℝ, 0 < lambda₂ ∧
      Function.Surjective fun x : X => lambda₂ • x - (A₂.restrictScalars ℝ) x := by
    obtain ⟨lam₂, hlam₂, h⟩ := hsurj₂
    refine ⟨lam₂, hlam₂, fun y => ?_⟩
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, by simpa [Complex.coe_smul] using hx⟩
  obtain ⟨W, hgen⟩ := twoParameterLumerPhillips_of_dissipative hdense₁_r hd₁ hd₂ hs₁ hs₂
    (intertwines_restrictScalars hcomm)
  refine ⟨W, (W.toTwoParameterC0Semigroup.isComplexGeneratorOf_iff _ _).mpr ?_⟩
  simpa [restricts_toPMap_top_eq] using hgen

/-- **Theorem 2.4(b) (Two-parameter Lumer--Phillips theorem, necessity, complex Banach space)**:
If `(A₁, A₂)` is the complex infinitesimal generator of a complex-linear two-parameter
$C_0$-semigroup `W` of contractions on a complex Banach space `X`, then for all `λ > 0`,
`R(λ I - A₁) = R(λ I - A₂) = X`, `{z : ℂ | 0 < z.re} ⊆ ρ(A₁), ρ(A₂)`, `A₁` and `A₂` are
complex dissipative, and `Re(x* (A₁ x)) ≤ 0` and `Re(y* (A₂ y)) ≤ 0` for every `x ∈ D(A₁)`,
`y ∈ D(A₂)`, `x* ∈ F(x)`, and `y* ∈ F(y)`. -/
theorem twoParameterLumerPhillips_to_dissipative_complex
    (W : TwoParameterContractionSemigroup X) {A₁ A₂ : X →ₗ.[ℂ] X}
    (hgen : W.toTwoParameterC0Semigroup.IsComplexGeneratorOf A₁ A₂) :
    (∀ lambda : ℝ, 0 < lambda →
        Function.Surjective fun x : A₁.domain => (lambda : ℂ) • (x : X) - A₁ x) ∧
      (∀ lambda : ℝ, 0 < lambda →
        Function.Surjective fun y : A₂.domain => (lambda : ℂ) • (y : X) - A₂ y) ∧
      ({z : ℂ | 0 < z.re} ⊆ LinearPMap.resolventSet A₁ ∧
        {z : ℂ | 0 < z.re} ⊆ LinearPMap.resolventSet A₂) ∧
      IsComplexDissipative A₁ ∧
      IsComplexDissipative A₂ ∧
      (∀ (x : A₁.domain) (xstar : StrongDual ℂ X),
        xstar ∈ TauCeti.dualitySet ℂ (x : X) → Complex.re (xstar (A₁ x)) ≤ 0) ∧
      (∀ (y : A₂.domain) (ystar : StrongDual ℂ X),
        ystar ∈ TauCeti.dualitySet ℂ (y : X) → Complex.re (ystar (A₂ y)) ≤ 0) := by
  have hgen_r : W.toTwoParameterC0Semigroup.IsGeneratorOf
      (A₁.restrictScalars ℝ) (A₂.restrictScalars ℝ) :=
    (W.toTwoParameterC0Semigroup.isComplexGeneratorOf_iff A₁ A₂).mp hgen
  obtain ⟨hs₁, hs₂, hd₁, hd₂, hall₁, hall₂⟩ :=
    twoParameterLumerPhillips_to_dissipative W hgen_r
  have hhy := (twoParameter_hilleYosida_generation_iff_complex A₁ A₂ 0 0).mp
    ⟨W.toTwoParameterC0Semigroup, 1, hgen, W.hasGrowthBound_zero_zero_one⟩
  refine ⟨fun lam hlam y => ?_, fun lam hlam y => ?_, ⟨hhy.2.1, hhy.2.2.1⟩,
    (isComplexDissipative_iff_isDissipative_restrictScalars A₁).mpr hd₁,
    (isComplexDissipative_iff_isDissipative_restrictScalars A₂).mpr hd₂,
    fun x xstar hxstar => ?_, fun y ystar hystar => ?_⟩
  · obtain ⟨x, hx⟩ := hs₁ lam hlam y
    exact ⟨⟨(x : X), (A₁.mem_restrictScalars_domain ℝ).mp x.2⟩,
      by simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using hx⟩
  · obtain ⟨y', hy'⟩ := hs₂ lam hlam y
    exact ⟨⟨(y' : X), (A₂.mem_restrictScalars_domain ℝ).mp y'.2⟩,
      by simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using hy'⟩
  · have h := hall₁ ⟨(x : X), (A₁.mem_restrictScalars_domain ℝ).mpr x.2⟩
      (Complex.reCLM.comp (xstar.restrictScalars ℝ)) (dualitySet_re_restrictScalars_mem hxstar)
    simpa [LinearPMap.restrictScalars_apply] using h
  · have h := hall₂ ⟨(y : X), (A₂.mem_restrictScalars_domain ℝ).mpr y.2⟩
      (Complex.reCLM.comp (ystar.restrictScalars ℝ)) (dualitySet_re_restrictScalars_mem hystar)
    simpa [LinearPMap.restrictScalars_apply] using h

/-- **Theorem 2.4 (Two-parameter Lumer--Phillips theorem, combined, complex Banach space)**:
For a densely defined operator `A₁ : X →ₗ.[ℂ] X` and a bounded operator `A₂ : X →L[ℂ] X` with
`A₁ A₂ = A₂ A₁` (`A₁.Intertwines A₁ A₂`) on a complex Banach space `X`, `(A₁, A₂)` is the
complex generator of a complex-linear two-parameter contraction $C_0$-semigroup if and only if
`A₁` and `A₂` are complex dissipative and `λ₁ I - A₁` and `λ₂ I - A₂` are surjective for some
(equivalently, every) `λ₁, λ₂ > 0`. -/
theorem twoParameterLumerPhillips_iff_complex
    {A₁ : X →ₗ.[ℂ] X} {A₂ : X →L[ℂ] X}
    (hdense₁ : Dense (A₁.domain : Set X))
    (hcomm : A₁.Intertwines A₁ A₂) :
    (∃ W : TwoParameterContractionSemigroup X,
        W.toTwoParameterC0Semigroup.IsComplexGeneratorOf A₁ ((A₂ : X →ₗ[ℂ] X).toPMap ⊤)) ↔
      IsComplexDissipative A₁ ∧
        IsComplexDissipative ((A₂ : X →ₗ[ℂ] X).toPMap ⊤) ∧
        (∃ lambda₁ : ℝ, 0 < lambda₁ ∧
          Function.Surjective fun x : A₁.domain => (lambda₁ : ℂ) • (x : X) - A₁ x) ∧
        (∃ lambda₂ : ℝ, 0 < lambda₂ ∧
          Function.Surjective fun x : X => (lambda₂ : ℂ) • x - A₂ x) := by
  constructor
  · rintro ⟨W, hgen⟩
    obtain ⟨hs₁, hs₂, _, hd₁, hd₂, _, _⟩ := twoParameterLumerPhillips_to_dissipative_complex W hgen
    refine ⟨hd₁, hd₂, ⟨1, one_pos, hs₁ 1 one_pos⟩, ⟨1, one_pos, fun y => ?_⟩⟩
    obtain ⟨x, hx⟩ := hs₂ 1 one_pos y
    exact ⟨(x : X), hx⟩
  · rintro ⟨hd₁, hd₂, hs₁, hs₂⟩
    exact twoParameterLumerPhillips_of_dissipative_complex hdense₁ hd₁ hd₂ hs₁ hs₂ hcomm

/-- **Remark 2.1 (m-Dissipative restatement for bounded `A₂`, complex Banach space)**:
A pair `(A₁, A₂)` with `A₁ : X →ₗ.[ℂ] X` densely defined and `A₂ : X →L[ℂ] X` bounded satisfying
`A₁ A₂ = A₂ A₁` generates a complex-linear two-parameter contraction $C_0$-semigroup if and only
if both `A₁` and `A₂` are complex m-dissipative. -/
theorem twoParameterContraction_iff_mDissipative_comm_complex
    {A₁ : X →ₗ.[ℂ] X} {A₂ : X →L[ℂ] X}
    (hdense₁ : Dense (A₁.domain : Set X))
    (hcomm : A₁.Intertwines A₁ A₂) :
    (∃ W : TwoParameterContractionSemigroup X,
        W.toTwoParameterC0Semigroup.IsComplexGeneratorOf A₁ ((A₂ : X →ₗ[ℂ] X).toPMap ⊤)) ↔
      IsComplexMDissipative A₁ ∧ IsComplexMDissipative ((A₂ : X →ₗ[ℂ] X).toPMap ⊤) := by
  rw [twoParameterLumerPhillips_iff_complex hdense₁ hcomm]
  simp only [isComplexMDissipative_iff]
  constructor
  · rintro ⟨hd₁, hd₂, ⟨lam₁, hlam₁, hs₁⟩, ⟨lam₂, hlam₂, hs₂⟩⟩
    refine ⟨⟨hd₁, lam₁, hlam₁, hs₁⟩, ⟨hd₂, lam₂, hlam₂, fun y => ?_⟩⟩
    obtain ⟨x, hx⟩ := hs₂ y
    exact ⟨⟨x, trivial⟩, hx⟩
  · rintro ⟨⟨hd₁, hm₁⟩, ⟨hd₂, hm₂⟩⟩
    have hm₁' : IsComplexMDissipative A₁ := (isComplexMDissipative_iff A₁).mpr ⟨hd₁, hm₁⟩
    have hm₂' : IsComplexMDissipative ((A₂ : X →ₗ[ℂ] X).toPMap ⊤) :=
      (isComplexMDissipative_iff _).mpr ⟨hd₂, hm₂⟩
    refine ⟨hd₁, hd₂,
      ⟨1, one_pos, complexMDissipative_surjective_forall_pos hm₁' one_pos⟩,
      ⟨1, one_pos, fun y => ?_⟩⟩
    obtain ⟨x, hx⟩ := complexMDissipative_surjective_forall_pos hm₂' one_pos y
    exact ⟨(x : X), hx⟩

/-- **Remark 2.1 (General m-dissipative characterization, complex Banach space)**:
A pair `(A₁, A₂)` of densely defined complex linear operators on a complex Banach space `X` is
the complex infinitesimal generator of a complex-linear two-parameter contraction $C_0$-semigroup
if and only if `A₁` and `A₂` are complex m-dissipative and their complex resolvents commute
(`R(λ', A₂) ∘ R(λ, A₁) = R(λ, A₁) ∘ R(λ', A₂)` for all `λ, λ' ∈ ℂ` with `Re λ > 0`,
`Re λ' > 0`). -/
theorem twoParameterContraction_iff_mDissipative_resolvent_comm_complex
    {A₁ A₂ : X →ₗ.[ℂ] X}
    (hdense₁ : Dense (A₁.domain : Set X))
    (hdense₂ : Dense (A₂.domain : Set X)) :
    (∃ W : TwoParameterContractionSemigroup X,
        W.toTwoParameterC0Semigroup.IsComplexGeneratorOf A₁ A₂) ↔
      IsComplexMDissipative A₁ ∧ IsComplexMDissipative A₂ ∧
        ∀ lambda lambda' : ℂ, 0 < lambda.re → 0 < lambda'.re →
          LinearPMap.resolvent A₂ lambda' ∘L LinearPMap.resolvent A₁ lambda =
            LinearPMap.resolvent A₁ lambda ∘L LinearPMap.resolvent A₂ lambda' := by
  have hdense₁_r : Dense ((A₁.restrictScalars ℝ).domain : Set X) := by
    simpa [LinearPMap.restrictScalars_domain] using hdense₁
  have hdense₂_r : Dense ((A₂.restrictScalars ℝ).domain : Set X) := by
    simpa [LinearPMap.restrictScalars_domain] using hdense₂
  constructor
  · rintro ⟨W, hgen⟩
    obtain ⟨hs₁, hs₂, _, hd₁, hd₂, _, _⟩ :=
      twoParameterLumerPhillips_to_dissipative_complex W hgen
    have hhy := (twoParameter_hilleYosida_generation_iff_complex A₁ A₂ 0 0).mp
      ⟨W.toTwoParameterC0Semigroup, 1, hgen, W.hasGrowthBound_zero_zero_one⟩
    exact ⟨(isComplexMDissipative_iff A₁).mpr ⟨hd₁, 1, one_pos, hs₁ 1 one_pos⟩,
      (isComplexMDissipative_iff A₂).mpr ⟨hd₂, 1, one_pos, hs₂ 1 one_pos⟩,
      hhy.1.2.2.2.2⟩
  · rintro ⟨hm₁, hm₂, hcomm⟩
    have hm₁_r : IsMDissipative (A₁.restrictScalars ℝ) :=
      (isComplexMDissipative_iff_isMDissipative_restrictScalars A₁).mp hm₁
    have hm₂_r : IsMDissipative (A₂.restrictScalars ℝ) :=
      (isComplexMDissipative_iff_isMDissipative_restrictScalars A₂).mp hm₂
    have hcomm_r : ∀ lambda lambda' : ℝ, 0 < lambda → 0 < lambda' →
        LinearPMap.resolvent (A₂.restrictScalars ℝ) lambda' ∘L
          LinearPMap.resolvent (A₁.restrictScalars ℝ) lambda =
        LinearPMap.resolvent (A₁.restrictScalars ℝ) lambda ∘L
          LinearPMap.resolvent (A₂.restrictScalars ℝ) lambda' := by
      intro lambda lambda' hlam hlam'
      have hc := hcomm (lambda : ℂ) (lambda' : ℂ) (by simpa using hlam) (by simpa using hlam')
      have hr₁ : (LinearPMap.resolvent A₁ (lambda : ℂ)).restrictScalars ℝ =
          LinearPMap.resolvent (A₁.restrictScalars ℝ) lambda :=
        LinearPMap.restrictScalars_resolvent (hm₁_r.mem_resolventSet hlam)
      have hr₂ : (LinearPMap.resolvent A₂ (lambda' : ℂ)).restrictScalars ℝ =
          LinearPMap.resolvent (A₂.restrictScalars ℝ) lambda' :=
        LinearPMap.restrictScalars_resolvent (hm₂_r.mem_resolventSet hlam')
      ext x
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hr₁, ← hr₂]
      exact DFunLike.congr_fun hc x
    obtain ⟨W, hgen⟩ := (twoParameterContraction_iff_mDissipative_resolvent_comm
      (A₁ := A₁.restrictScalars ℝ) (A₂ := A₂.restrictScalars ℝ) hdense₁_r hdense₂_r).mpr
      ⟨hm₁_r, hm₂_r, hcomm_r⟩
    exact ⟨W, (W.toTwoParameterC0Semigroup.isComplexGeneratorOf_iff A₁ A₂).mpr hgen⟩

end ComplexLumerPhillips

end Papers.arxiv_1310_2668

end
