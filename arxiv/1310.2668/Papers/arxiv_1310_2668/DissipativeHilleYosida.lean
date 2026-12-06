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

public import Papers.arxiv_1310_2668.Defs
public import TauCeti.Analysis.Semigroups.Dissipative.Duality
public import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
public import TauCeti.Analysis.Semigroups.Generator.Closed

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.PhaseShift
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Dissipative Operators, Hille--Yosida Generation, and m-Dissipative Properties

This module formalizes the dissipative-operator characterization (Theorem 2.1), the four
fundamental properties of dissipative operators (Theorem 2.2), the two-parameter Hille--Yosida
generation theorem (Theorem 2.3), and the basic scaling and surjectivity properties of
$m$-dissipative operators (Remark 2.1) of Rasoul Abazari, Assadollah Niknam, and Mahmoud Hassani,
*The Lumer--Phillips Theorem For Two--parameter $C_0$--semigroups* (`arXiv:1310.2668v1`), in both
the real Banach-space setting (`[NormedSpace ℝ X]`) and the complex Banach-space setting
(`[NormedSpace ℂ X]`).

## Main declarations

* `Papers.arxiv_1310_2668.dualitySet_nonempty_real`,
  `Papers.arxiv_1310_2668.dualitySet_nonempty_complex`: Hahn--Banach nonemptiness of the
  normalized duality set $F(x)$.
* `Papers.arxiv_1310_2668.dissipative_iff_norm_le`,
  `Papers.arxiv_1310_2668.IsComplexDissipative`,
  `Papers.arxiv_1310_2668.dissipative_iff_norm_le_complex`: duality-set dissipativity is
  equivalent to $\|(\lambda I - A)x\| \ge \lambda \|x\|$ for all $x \in D(A)$ and $\lambda > 0$,
  both over $\mathbb{R}$ and via $\mathrm{Re}\langle Ax, x^* \rangle \le 0$ over $\mathbb{C}$
  (Theorem 2.1).
* `Papers.arxiv_1310_2668.dissipative_smul_sub_injective`,
  `Papers.arxiv_1310_2668.dissipative_norm_inv_le`,
  `Papers.arxiv_1310_2668.dissipative_surjective_iff_forall_and_mem_resolventSet`,
  `Papers.arxiv_1310_2668.dissipative_surjective_iff_forall_and_mem_resolventSet_complex`,
  `Papers.arxiv_1310_2668.dissipative_isClosed_iff_isClosed_range_at`,
  `Papers.arxiv_1310_2668.dissipative_isClosed_iff_isClosed_range`,
  `Papers.arxiv_1310_2668.dissipative_isClosable_of_range_subset_closure_domain`,
  `Papers.arxiv_1310_2668.dissipative_closure`, and
  `Papers.arxiv_1310_2668.dissipative_closure_range_smul_sub_eq`: the four structural properties
  of dissipative operators (Theorem 2.2(i)–(iv)).
* `Papers.arxiv_1310_2668.twoParameter_hilleYosida_generation_iff`,
  `Papers.arxiv_1310_2668.twoParameter_hilleYosida_generation_iff_complex`: two-parameter
  Hille--Yosida generation theorem characterizing generators $(A_1, A_2)$ of two-parameter
  $C_0$-semigroups with exponential growth bound $M_0 e^{\omega s + \omega' t}$, on real rays
  over $\mathbb{R}$ and on open complex half-planes $\{\mathrm{Re}\,\lambda > \omega\}$ over
  $\mathbb{C}$ (Theorem 2.3).
* `Papers.arxiv_1310_2668.dissipative_smul_nonneg`,
  `Papers.arxiv_1310_2668.isMDissipative_iff_dissipative_and_surjective_one_sub`,
  `Papers.arxiv_1310_2668.mDissipative_surjective_forall_pos`,
  `Papers.arxiv_1310_2668.IsComplexMDissipative`,
  `Papers.arxiv_1310_2668.isComplexMDissipative_iff_dissipative_and_surjective_one_sub`, and
  `Papers.arxiv_1310_2668.complexMDissipative_surjective_forall_pos`: scaling and surjectivity
  properties of $m$-dissipative operators (Remark 2.1; the $m$-dissipative restatements of
  Theorem 2.4 are in `Papers.arxiv_1310_2668.TwoParameterLumerPhillips`).

## Source correspondence

* `main.tex`:
  - Duality set nonemptiness (lines 106–108) — `dualitySet_nonempty_real`,
    `dualitySet_nonempty_complex`.
  - Theorem 2.1 (lines 118–122) — `dissipative_iff_norm_le`, `dissipative_iff_norm_le_complex`.
  - Theorem 2.2 (lines 124–136) — `dissipative_smul_sub_injective`, `dissipative_norm_inv_le`,
    `dissipative_surjective_iff_forall_and_mem_resolventSet`,
    `dissipative_surjective_iff_forall_and_mem_resolventSet_complex`,
    `dissipative_isClosed_iff_isClosed_range_at`, `dissipative_isClosed_iff_isClosed_range`,
    `dissipative_isClosable_of_range_subset_closure_domain`, `dissipative_closure`,
    `dissipative_closure_range_smul_sub_eq`.
  - Theorem 2.3 (lines 139–153) — `twoParameter_hilleYosida_generation_iff`,
    `twoParameter_hilleYosida_generation_iff_complex`.
  - Remark 2.1 (lines 239–242) — `dissipative_smul_nonneg`,
    `isMDissipative_iff_dissipative_and_surjective_one_sub`,
    `mDissipative_surjective_forall_pos`,
    `isComplexMDissipative_iff_dissipative_and_surjective_one_sub`,
    `complexMDissipative_surjective_forall_pos`.

## Formalization notes

In `main.tex` (lines 145–151), Theorem 2.3 writes closed rays
$[\omega, \infty) \subset \rho(A_1)$, $[\omega', \infty) \subset \rho(A_2)$, and
$\mathrm{Re}\,\lambda \ge \omega$ in the denominator $(\mathrm{Re}\,\lambda - \omega)^n$.
At the endpoint $\lambda = \omega$ the denominator vanishes and $\omega \notin \rho(A_1)$ in
general (e.g., for $T(s, t) = I$ with $\omega = 0$). Both the real-Banach-space theorem
`twoParameter_hilleYosida_generation_iff` (on open real rays $(\omega, \infty)$ and
$(\omega', \infty)$) and the complex-Banach-space theorem
`twoParameter_hilleYosida_generation_iff_complex` (on open complex half-planes
$\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda > \omega\}$ and
$\{\lambda' \in \mathbb{C} : \mathrm{Re}\,\lambda' > \omega'\}$) generalize
$\omega, \omega' > 0$ to all $\omega, \omega' \in \mathbb{R}$. See `README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open scoped NNReal Topology
open Filter TauCeti.Semigroups

namespace Papers.arxiv_1310_2668

/-! ### Duality set and Theorem 2.1 -/

/-- By the Hahn--Banach theorem, the normalized duality set `TauCeti.dualitySet ℝ x` is nonempty
for every vector `x` in a real normed space. -/
theorem dualitySet_nonempty_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    (TauCeti.dualitySet ℝ x).Nonempty :=
  TauCeti.dualitySet_nonempty ℝ x

/-- By the Hahn--Banach theorem, the normalized duality set `TauCeti.dualitySet ℂ x` is nonempty
for every vector `x` in a complex normed space. -/
theorem dualitySet_nonempty_complex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) :
    (TauCeti.dualitySet ℂ x).Nonempty :=
  TauCeti.dualitySet_nonempty ℂ x

/-- **Theorem 2.1 (Dissipativity characterization)**: A linear operator `A : X →ₗ.[ℝ] X` on a real
normed space is dissipative (for each `x ∈ D(A)` there exists `x* ∈ F(x)` with `x* (A x) ≤ 0`)
if and only if `λ ‖x‖ ≤ ‖(λ I - A) x‖` for all `x ∈ D(A)` and `λ > 0`. -/
theorem dissipative_iff_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →ₗ.[ℝ] X) :
    (∀ x : A.domain, ∃ f ∈ TauCeti.dualitySet ℝ (x : X), f (A x) ≤ 0) ↔
      ∀ (x : A.domain) (lambda : ℝ), 0 < lambda →
        lambda * ‖(x : X)‖ ≤ ‖lambda • (x : X) - A x‖ := by
  rw [← isDissipative_iff_exists_mem_dualitySet_apply_nonpos, isDissipative_iff]
  exact ⟨fun h x lambda hlam => h lambda hlam x, fun h lambda hlam x => h x lambda hlam⟩

/-! ### Theorem 2.2: Properties of dissipative operators -/

section DissipativeProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Theorem 2.2(i), injectivity**: For a dissipative operator `A`, `λ I - A` is injective on
`D(A)` for every `λ > 0`. -/
theorem dissipative_smul_sub_injective {A : X →ₗ.[ℝ] X} (hA : IsDissipative A)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Injective fun x : A.domain => lambda • (x : X) - A x :=
  hA.smul_sub_injective hlambda

/-- **Theorem 2.2(i), resolvent bound on the range**: For a dissipative operator `A`, every
`x ∈ D(A)` and `λ > 0` satisfy `‖x‖ ≤ (1 / λ) ‖(λ I - A) x‖`. -/
theorem dissipative_norm_inv_le {A : X →ₗ.[ℝ] X} (hA : IsDissipative A)
    {lambda : ℝ} (hlambda : 0 < lambda) (x : A.domain) :
    ‖(x : X)‖ ≤ (1 / lambda) * ‖lambda • (x : X) - A x‖ := by
  rw [one_div, inv_mul_eq_div]
  exact hA.norm_le_of_smul_sub_eq hlambda rfl

variable [CompleteSpace X]

/-- **Theorem 2.2(ii)**: For a dissipative operator `A` on a Banach space, `λ I - A` is surjective
for some `λ > 0` if and only if it is surjective for every `λ > 0`, in which case
`(0, ∞) ⊆ ρ(A)`. -/
theorem dissipative_surjective_iff_forall_and_mem_resolventSet {A : X →ₗ.[ℝ] X}
    (hA : IsDissipative A) :
    (∃ lambda : ℝ, 0 < lambda ∧
        Function.Surjective fun x : A.domain => lambda • (x : X) - A x) ↔
      (∀ lambda : ℝ, 0 < lambda →
        Function.Surjective fun x : A.domain => lambda • (x : X) - A x) ∧
      Set.Ioi (0 : ℝ) ⊆ LinearPMap.resolventSet A := by
  refine ⟨fun ⟨lam₀, hlam₀, hsurj₀⟩ => ?_, fun ⟨hall, _⟩ => ⟨1, one_pos, hall 1 one_pos⟩⟩
  have hm : IsMDissipative A := hA.isMDissipative hlam₀ hsurj₀
  exact ⟨fun _ hlam => hm.smul_sub_surjective hlam, fun _ hlam => hm.mem_resolventSet hlam⟩

/-- For a dissipative operator `A` on a Banach space and any fixed `λ > 0`, `A` is closed if and
only if the range of `λ I - A` is closed. -/
theorem dissipative_isClosed_iff_isClosed_range_at {A : X →ₗ.[ℝ] X} (hA : IsDissipative A)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    A.IsClosed ↔ IsClosed (Set.range fun x : A.domain => lambda • (x : X) - A x) := by
  constructor
  · intro hclosed
    rw [← isSeqClosed_iff_isClosed]
    intro z y hz hy
    choose u hu using hz
    dsimp only at hu
    have hdiff : ∀ n m : ℕ,
        lambda * ‖(u n : X) - (u m : X)‖ ≤ ‖z n - z m‖ := fun n m => by
      have hsub := hA lambda hlambda (u n - u m)
      have harg : lambda • ((u n : X) - (u m : X)) - A (u n - u m) = z n - z m := by
        rw [A.map_sub, smul_sub, ← hu n, ← hu m]
        abel
      rw [Submodule.coe_sub] at hsub
      rwa [harg] at hsub
    have hcauchy_u : CauchySeq (fun n : ℕ => (u n : X)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (lambda * ε) (mul_pos hlambda hε)
      refine ⟨N, fun n hn m hm => ?_⟩
      have hdist : ‖z n - z m‖ < lambda * ε := by
        simpa only [dist_eq_norm] using hN n hn m hm
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left ((hdiff n m).trans_lt hdist) hlambda.le
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy_u
    have hAu : Tendsto (fun n : ℕ => A (u n)) atTop (𝓝 (lambda • x - y)) := by
      have heq : (fun n : ℕ => A (u n)) = fun n : ℕ => lambda • (u n : X) - z n := by
        funext n
        rw [← hu n]
        abel
      rw [heq]
      exact (hx.const_smul lambda).sub hy
    obtain ⟨hxdom, hAx⟩ := hclosed.mem_domain_of_tendsto (fun n => (u n).property) hx hAu
    refine ⟨⟨x, hxdom⟩, ?_⟩
    dsimp only
    rw [hAx]
    abel
  · intro hrange_closed
    rw [LinearPMap.IsClosed, ← isSeqClosed_iff_isClosed]
    intro p q hp hq
    choose u hu1 hu2 using fun n => A.mem_graph_iff.mp (hp n)
    have hq1 : Tendsto (fun n : ℕ => (u n : X)) atTop (𝓝 q.1) := by
      have h := continuous_fst.continuousAt.tendsto.comp hq
      simpa only [Function.comp_def, hu1] using h
    have hq2 : Tendsto (fun n : ℕ => A (u n)) atTop (𝓝 q.2) := by
      have h := continuous_snd.continuousAt.tendsto.comp hq
      simpa only [Function.comp_def, hu2] using h
    have hz : Tendsto (fun n : ℕ => lambda • (u n : X) - A (u n)) atTop
        (𝓝 (lambda • q.1 - q.2)) :=
      (hq1.const_smul lambda).sub hq2
    obtain ⟨x₀, hx₀⟩ := hrange_closed.mem_of_tendsto hz (Eventually.of_forall fun n => ⟨u n, rfl⟩)
    dsimp only at hx₀
    have hu_lim : Tendsto (fun n : ℕ => (u n : X)) atTop (𝓝 (x₀ : X)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hz).div_const lambda)
      have hsub := hA lambda hlambda (u n - x₀)
      have harg : lambda • ((u n : X) - (x₀ : X)) - A (u n - x₀) =
          (lambda • (u n : X) - A (u n)) - (lambda • q.1 - q.2) := by
        rw [A.map_sub, smul_sub, ← hx₀]
        abel
      rw [Submodule.coe_sub] at hsub
      rw [harg] at hsub
      rwa [le_div_iff₀' hlambda]
    have hq1_eq : q.1 = (x₀ : X) := tendsto_nhds_unique hq1 hu_lim
    have hq2_eq : q.2 = A x₀ := by
      rw [hq1_eq] at hx₀
      exact sub_right_inj.mp hx₀.symm
    exact A.mem_graph_iff.mpr ⟨x₀, hq1_eq.symm, hq2_eq.symm⟩

/-- **Theorem 2.2(iii)**: A dissipative operator `A` on a Banach space is closed if and only if
the range of `λ I - A` is closed for every (equivalently, for some) `λ > 0`. -/
theorem dissipative_isClosed_iff_isClosed_range {A : X →ₗ.[ℝ] X} (hA : IsDissipative A) :
    A.IsClosed ↔
      ∀ lambda : ℝ, 0 < lambda → IsClosed (Set.range fun x : A.domain => lambda • (x : X) - A x) :=
  ⟨fun h _ hlam => (dissipative_isClosed_iff_isClosed_range_at hA hlam).mp h,
    fun h => (dissipative_isClosed_iff_isClosed_range_at hA one_pos).mpr (h 1 one_pos)⟩

omit [CompleteSpace X] in
/-- **Theorem 2.2(iv), closability**: If `A` is dissipative on a real normed space and
`R(A) ⊆ closure D(A)`, then `A` is closable. -/
theorem dissipative_isClosable_of_range_subset_closure_domain {A : X →ₗ.[ℝ] X}
    (hA : IsDissipative A) (hrange : (A.toFun.range : Set X) ⊆ closure (A.domain : Set X)) :
    A.IsClosable := by
  have hsingle : ∀ p ∈ A.graph.topologicalClosure, p.1 = 0 → p.2 = 0 := by
    rintro ⟨x, y⟩ hxy rfl
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, ← seqClosure_eq_closure] at hxy
    obtain ⟨p, hp, hplim⟩ := hxy
    choose u hu1 hu2 using fun n => A.mem_graph_iff.mp (hp n)
    have hu_zero : Tendsto (fun n : ℕ => (u n : X)) atTop (𝓝 0) := by
      have h := continuous_fst.continuousAt.tendsto.comp hplim
      simpa only [Function.comp_def, hu1] using h
    have hAu_y : Tendsto (fun n : ℕ => A (u n)) atTop (𝓝 y) := by
      have h := continuous_snd.continuousAt.tendsto.comp hplim
      simpa only [Function.comp_def, hu2] using h
    have hy_mem : y ∈ closure (A.domain : Set X) := by
      refine isClosed_closure.mem_of_tendsto hAu_y (Eventually.of_forall fun n => ?_)
      exact hrange ⟨u n, rfl⟩
    have hbound : ∀ (z : A.domain) (m : ℕ),
        ‖(z : X)‖ ≤ ‖(z : X) - y - ((m : ℝ) + 1)⁻¹ • A z‖ := by
      intro z m
      have hlam : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      let c : ℝ := ((m : ℝ) + 1)⁻¹
      have hstep : ∀ n : ℕ, ((m : ℝ) + 1) * ‖(u n : X) + c • (z : X)‖ ≤
          ‖((m : ℝ) + 1) • (u n : X) - A (u n) + (z : X) - c • A z‖ := by
        intro n
        have hd := hA ((m : ℝ) + 1) hlam (u n + c • z)
        have harg : ((m : ℝ) + 1) • ((u n : X) + c • (z : X)) - A (u n + c • z) =
            ((m : ℝ) + 1) • (u n : X) - A (u n) + (z : X) - c • A z := by
          rw [A.map_add, A.map_smul, smul_add,
            smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
          abel
        rw [Submodule.coe_add, Submodule.coe_smul] at hd
        rwa [harg] at hd
      have hlhs : Tendsto (fun n : ℕ => ((m : ℝ) + 1) * ‖(u n : X) + c • (z : X)‖) atTop
          (𝓝 ‖(z : X)‖) := by
        have h1 : Tendsto (fun n : ℕ => ((m : ℝ) + 1) * ‖(u n : X) + c • (z : X)‖) atTop
            (𝓝 (((m : ℝ) + 1) * ‖(0 : X) + c • (z : X)‖)) :=
          ((hu_zero.add tendsto_const_nhds).norm).const_mul _
        have hval : ((m : ℝ) + 1) * ‖(0 : X) + c • (z : X)‖ = ‖(z : X)‖ := by
          rw [zero_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le),
            ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
        rwa [hval] at h1
      have hrhs : Tendsto
          (fun n : ℕ => ‖((m : ℝ) + 1) • (u n : X) - A (u n) + (z : X) - c • A z‖) atTop
          (𝓝 ‖(z : X) - y - c • A z‖) := by
        have h1 : Tendsto (fun n : ℕ => ((m : ℝ) + 1) • (u n : X) - A (u n) + (z : X) - c • A z)
            atTop (𝓝 (((m : ℝ) + 1) • (0 : X) - y + (z : X) - c • A z)) :=
          (((hu_zero.const_smul ((m : ℝ) + 1)).sub hAu_y).add tendsto_const_nhds).sub
            tendsto_const_nhds
        have hval : ((m : ℝ) + 1) • (0 : X) - y + (z : X) - c • A z =
            (z : X) - y - c • A z := by
          rw [smul_zero]
          abel
        rw [hval] at h1
        exact h1.norm
      exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)
    have hnorm_le : ∀ z : A.domain, ‖(z : X)‖ ≤ ‖(z : X) - y‖ := by
      intro z
      have hlim : Tendsto (fun m : ℕ => ‖(z : X) - y - ((m : ℝ) + 1)⁻¹ • A z‖) atTop
          (𝓝 ‖(z : X) - y‖) := by
        have h0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹ • A z) atTop (𝓝 (0 : X)) := by
          have h0' : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1)) • A z)
              atTop (𝓝 ((0 : ℝ) • A z)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.smul_const (A z)
          simp only [one_div, zero_smul] at h0'
          exact h0'
        have hsub := tendsto_const_nhds (x := (z : X) - y) |>.sub h0
        simpa only [sub_zero] using hsub.norm
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Eventually.of_forall fun m => hbound z m)
    obtain ⟨w, hw, hwlim⟩ := seqClosure_eq_closure (s := (A.domain : Set X)) ▸ hy_mem
    have hy0 : ‖y‖ ≤ 0 := by
      have h1 : Tendsto (fun k : ℕ => ‖w k‖) atTop (𝓝 ‖y‖) := hwlim.norm
      have h2 : Tendsto (fun k : ℕ => ‖w k - y‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hwlim
      exact le_of_tendsto_of_tendsto h1 h2
        (Eventually.of_forall fun k => hnorm_le ⟨w k, hw k⟩)
    exact norm_le_zero_iff.mp hy0
  exact ⟨A.graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq A.graph.topologicalClosure hsingle).symm⟩

omit [CompleteSpace X] in
/-- **Theorem 2.2(iv), dissipativity of the closure**: The closure of a closable dissipative
operator `A` on a real normed space is again dissipative. -/
theorem dissipative_closure {A : X →ₗ.[ℝ] X} (hA : IsDissipative A) (hclos : A.IsClosable) :
    IsDissipative A.closure := by
  intro lambda hlambda x
  have hmem : ((x : X), A.closure x) ∈ A.closure.graph := A.closure.mem_graph x
  rw [← SetLike.mem_coe, ← hclos.graph_closure_eq_closure_graph,
    Submodule.topologicalClosure_coe, ← seqClosure_eq_closure] at hmem
  obtain ⟨p, hp, hplim⟩ := hmem
  choose u hu1 hu2 using fun n => A.mem_graph_iff.mp (hp n)
  have hf : Tendsto (fun n : ℕ => (u n : X)) atTop (𝓝 (x : X)) := by
    have h := continuous_fst.continuousAt.tendsto.comp hplim
    simpa only [Function.comp_def, hu1] using h
  have hs : Tendsto (fun n : ℕ => A (u n)) atTop (𝓝 (A.closure x)) := by
    have h := continuous_snd.continuousAt.tendsto.comp hplim
    simpa only [Function.comp_def, hu2] using h
  have h1 : Tendsto (fun n : ℕ => lambda • ‖(u n : X)‖) atTop (𝓝 (lambda * ‖(x : X)‖)) := by
    simpa only [smul_eq_mul] using (hf.norm).const_mul lambda
  have h2 : Tendsto (fun n : ℕ => ‖lambda • (u n : X) - A (u n)‖) atTop
      (𝓝 ‖lambda • (x : X) - A.closure x‖) :=
    ((hf.const_smul lambda).sub hs).norm
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => hA lambda hlambda (u n))

/-- **Theorem 2.2(iv), range of the closure**: For a closable dissipative operator `A` on a Banach
space and every `λ > 0`, `R(λ I - A.closure) = closure R(λ I - A)`. -/
theorem dissipative_closure_range_smul_sub_eq {A : X →ₗ.[ℝ] X} (hA : IsDissipative A)
    (hclos : A.IsClosable) {lambda : ℝ} (hlambda : 0 < lambda) :
    (Set.range fun x : A.closure.domain => lambda • (x : X) - A.closure x) =
      closure (Set.range fun x : A.domain => lambda • (x : X) - A x) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hmem : ((x : X), A.closure x) ∈ A.closure.graph := A.closure.mem_graph x
    rw [← SetLike.mem_coe, ← hclos.graph_closure_eq_closure_graph,
      Submodule.topologicalClosure_coe, ← seqClosure_eq_closure] at hmem
    obtain ⟨p, hp, hplim⟩ := hmem
    choose u hu1 hu2 using fun n => A.mem_graph_iff.mp (hp n)
    have hf : Tendsto (fun n : ℕ => (u n : X)) atTop (𝓝 (x : X)) := by
      have h := continuous_fst.continuousAt.tendsto.comp hplim
      simpa only [Function.comp_def, hu1] using h
    have hs : Tendsto (fun n : ℕ => A (u n)) atTop (𝓝 (A.closure x)) := by
      have h := continuous_snd.continuousAt.tendsto.comp hplim
      simpa only [Function.comp_def, hu2] using h
    refine isClosed_closure.mem_of_tendsto
      ((hf.const_smul lambda).sub hs) (Eventually.of_forall fun n => ?_)
    exact subset_closure ⟨u n, rfl⟩
  · have hclosed_range : IsClosed
        (Set.range fun x : A.closure.domain => lambda • (x : X) - A.closure x) :=
      (dissipative_isClosed_iff_isClosed_range_at (dissipative_closure hA hclos) hlambda).mp
        hclos.closure_isClosed
    refine closure_minimal ?_ hclosed_range
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hAy⟩ := LinearPMap.exists_of_le A.le_closure x
    refine ⟨y, ?_⟩
    dsimp only
    rw [hAy, hy]

end DissipativeProperties

/-! ### Theorem 2.3: Two-parameter Hille--Yosida generation theorem -/

section TwoParameterHilleYosida

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If a bounded operator `B` commutes with `C` in `X →L[ℝ] X`, then `B` commutes with
`NormedSpace.exp C`. -/
private theorem commute_exp_of_commute (B C : X →L[ℝ] X) (hBC : B * C = C * B) :
    B * NormedSpace.exp C = NormedSpace.exp C * B := by
  have hpow : ∀ n : ℕ, B * (C ^ n) = (C ^ n) * B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        B * (C ^ (n + 1)) = (B * C ^ n) * C := by rw [pow_succ, mul_assoc]
        _ = (C ^ n * B) * C := by rw [ih]
        _ = C ^ n * (B * C) := by rw [mul_assoc]
        _ = C ^ n * (C * B) := by rw [hBC]
        _ = (C ^ (n + 1)) * B := by rw [pow_succ, mul_assoc]
  have hsumm := NormedSpace.expSeries_summable' (𝕂 := ℝ) C
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hL : B * ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • C ^ n =
      ∑' n : ℕ, B * ((n.factorial : ℝ)⁻¹ • C ^ n) :=
    (ContinuousLinearMap.mul ℝ (X →L[ℝ] X) B).map_tsum hsumm
  have hR : (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • C ^ n) * B =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • C ^ n) * B :=
    (ContinuousLinearMap.mul ℝ (X →L[ℝ] X)).flip B |>.map_tsum hsumm
  rw [hL, hR]
  congr 1
  funext n
  simp [hpow n]

/-- If `B : X →L[ℝ] X` commutes with `A.resolvent lambda₀` at a single `lambda₀ > ω`, then `B`
commutes with `hilleYosidaSemigroup hM hres hpow hdense t` for every `t : ℝ≥0`. -/
private theorem hilleYosidaSemigroup_comm_of_resolvent_comm
    {A : X →ₗ.[ℝ] X} {M omega lambda₀ : ℝ}
    (hM : 1 ≤ M)
    (hres : ∀ lambda : ℝ, omega < lambda → lambda ∈ LinearPMap.resolventSet A)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ lambda : ℝ, omega < lambda →
      ‖LinearPMap.resolvent A lambda ^ n‖ ≤ M / (lambda - omega) ^ n)
    (hdense : Dense (A.domain : Set X))
    (hlam₀ : omega < lambda₀) (B : X →L[ℝ] X)
    (hB : B ∘L LinearPMap.resolvent A lambda₀ = LinearPMap.resolvent A lambda₀ ∘L B)
    (t : ℝ≥0) :
    B.comp (hilleYosidaSemigroup hM hres hpow hdense t) =
      (hilleYosidaSemigroup hM hres hpow hdense t).comp B := by
  have hintA : A.Intertwines A B :=
    LinearPMap.intertwines_of_comp_eq_of_isResolventAt
      (LinearPMap.isResolventAt_resolvent (hres lambda₀ hlam₀))
      (LinearPMap.isResolventAt_resolvent (hres lambda₀ hlam₀)) hB
  let Aω := LinearPMap.subScalar A omega
  have hintAω : Aω.Intertwines Aω B := by
    refine ⟨fun x => by simpa [Aω] using hintA.mem_domain ⟨(x : X), by simpa [Aω] using x.2⟩,
      fun x => ?_⟩
    have hxA : (x : X) ∈ A.domain := by simpa [Aω] using x.2
    have hBxA : B (x : X) ∈ A.domain := hintA.mem_domain ⟨(x : X), hxA⟩
    have h1 : Aω x = A ⟨(x : X), hxA⟩ - omega • (x : X) := LinearPMap.subScalar_apply A omega _
    have h2 : Aω ⟨B (x : X), by simpa [Aω] using hBxA⟩ =
        A ⟨B (x : X), hBxA⟩ - omega • B (x : X) := LinearPMap.subScalar_apply A omega _
    rw [h1, h2, map_sub, map_smul, hintA.apply_eq ⟨(x : X), hxA⟩]
  have hresAω : ∀ mu : ℝ, 0 < mu → mu ∈ LinearPMap.resolventSet Aω := by
    intro mu hmu
    rw [TauCeti.LinearPMap.mem_resolventSet_subScalar_iff]
    exact hres (mu + omega) (by linarith)
  have hB_exp : ∀ mu : ℝ, 0 < mu →
      B * NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation Aω mu) =
        NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation Aω mu) * B := by
    intro mu hmu
    have hB_res : B ∘L LinearPMap.resolvent Aω mu = LinearPMap.resolvent Aω mu ∘L B :=
      hintAω.comp_eq_of_isResolventAt
        (LinearPMap.isResolventAt_resolvent (hresAω mu hmu))
        (LinearPMap.isResolventAt_resolvent (hresAω mu hmu))
    have hB_yos : B * LinearPMap.yosidaApproximation Aω mu =
        LinearPMap.yosidaApproximation Aω mu * B := by
      rw [LinearPMap.yosidaApproximation_def]
      ext x
      have hpt : B (LinearPMap.resolvent Aω mu x) = LinearPMap.resolvent Aω mu (B x) :=
        DFunLike.congr_fun hB_res x
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        _root_.sub_apply, _root_.smul_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        map_sub, map_smul, hpt]
    refine commute_exp_of_commute B ((t : ℝ) • LinearPMap.yosidaApproximation Aω mu) ?_
    calc
      B * ((t : ℝ) • LinearPMap.yosidaApproximation Aω mu) =
          (t : ℝ) • (B * LinearPMap.yosidaApproximation Aω mu) := mul_smul_comm _ _ _
      _ = (t : ℝ) • (LinearPMap.yosidaApproximation Aω mu * B) := by rw [hB_yos]
      _ = ((t : ℝ) • LinearPMap.yosidaApproximation Aω mu) * B :=
          (smul_mul_assoc (t : ℝ) (LinearPMap.yosidaApproximation Aω mu) B).symm
  ext x
  let S := hilleYosidaSemigroup hM hres hpow hdense
  have hlim1 : Tendsto
      (fun mu : ℝ => B (Real.exp (omega * (t : ℝ)) •
        NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation Aω mu) x))
      atTop (𝓝 (B (S t x))) :=
    (B.continuous.continuousAt.tendsto).comp (tendsto_hilleYosidaSemigroup hM hres hpow hdense t x)
  have hlim2 : Tendsto
      (fun mu : ℝ => Real.exp (omega * (t : ℝ)) •
        NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation Aω mu) (B x))
      atTop (𝓝 (S t (B x))) :=
    tendsto_hilleYosidaSemigroup hM hres hpow hdense t (B x)
  have hev : ∀ᶠ mu : ℝ in atTop,
      B (Real.exp (omega * (t : ℝ)) •
        NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation Aω mu) x) =
      Real.exp (omega * (t : ℝ)) •
        NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation Aω mu) (B x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu
    have hpt := DFunLike.congr_fun (hB_exp mu hmu) x
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hpt
    rw [map_smul, hpt]
  exact tendsto_nhds_unique (hlim1.congr' hev) hlim2

/-- **Theorem 2.3 (Two-parameter Hille--Yosida generation theorem)**: A pair `(A₁, A₂)` of linear
operators on a real Banach space `X` is the infinitesimal generator of a two-parameter
$C_0$-semigroup `T` satisfying `‖T(s, t)‖ ≤ M₀ exp(ω s + ω' t)` for some `M₀ ≥ 1` if and only if:
(i) `A₁` and `A₂` are closed and densely defined, and
`R(λ', A₂) ∘ R(λ, A₁) = R(λ, A₁) ∘ R(λ', A₂)` for all `λ > ω` and `λ' > ω'`;
(ii) `(ω, ∞) ⊆ ρ(A₁)`, `(ω', ∞) ⊆ ρ(A₂)`, and there exists `M ≥ 1` such that
`‖R(λ, A₁) ^ n‖ ≤ M / (λ - ω) ^ n` and `‖R(λ', A₂) ^ n‖ ≤ M / (λ' - ω') ^ n`
for all `n ≥ 1`, `λ > ω`, and `λ' > ω'`. -/
theorem twoParameter_hilleYosida_generation_iff
    (A₁ A₂ : X →ₗ.[ℝ] X) (omega omega' : ℝ) :
    (∃ (T : TwoParameterC0Semigroup X) (M₀ : ℝ),
        T.IsGeneratorOf A₁ A₂ ∧ T.toTwoParameterSemigroup.HasGrowthBound omega omega' M₀) ↔
      (A₁.IsClosed ∧ Dense (A₁.domain : Set X) ∧
        A₂.IsClosed ∧ Dense (A₂.domain : Set X) ∧
        (∀ lambda lambda' : ℝ, omega < lambda → omega' < lambda' →
          LinearPMap.resolvent A₂ lambda' ∘L LinearPMap.resolvent A₁ lambda =
            LinearPMap.resolvent A₁ lambda ∘L LinearPMap.resolvent A₂ lambda')) ∧
      (Set.Ioi omega ⊆ LinearPMap.resolventSet A₁ ∧
        Set.Ioi omega' ⊆ LinearPMap.resolventSet A₂ ∧
        ∃ M : ℝ, 1 ≤ M ∧
          (∀ (n : ℕ) (lambda : ℝ), 1 ≤ n → omega < lambda →
            ‖LinearPMap.resolvent A₁ lambda ^ n‖ ≤ M / (lambda - omega) ^ n) ∧
          (∀ (n : ℕ) (lambda' : ℝ), 1 ≤ n → omega' < lambda' →
            ‖LinearPMap.resolvent A₂ lambda' ^ n‖ ≤ M / (lambda' - omega') ^ n)) := by
  simp only [TwoParameterC0Semigroup.isGeneratorOf_iff,
    TwoParameterSemigroup.hasGrowthBound_iff]
  constructor
  · rintro ⟨T, M₀, ⟨hgen₁, hgen₂⟩, hM₀, hbT⟩
    have hb₁ : T.fstSemigroup.HasGrowthBound omega M₀ := by
      refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hM₀ fun s hs => ?_
      have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs
      have h1 := hbT s.toNNReal 0
      simpa [StronglyContinuousSemigroup.realOperator_def, hs_coe] using h1
    have hb₂ : T.sndSemigroup.HasGrowthBound omega' M₀ := by
      refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hM₀ fun t ht => ?_
      have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
      have h2 := hbT 0 t.toNNReal
      simpa [StronglyContinuousSemigroup.realOperator_def, ht_coe] using h2
    have hhy₁ := (hilleYosida_generation_iff A₁ M₀ omega).mp ⟨T.fstSemigroup, hgen₁, hb₁⟩
    have hhy₂ := (hilleYosida_generation_iff A₂ M₀ omega').mp ⟨T.sndSemigroup, hgen₂, hb₂⟩
    obtain ⟨_, hdense₁, hres₁, hpow₁⟩ := hhy₁
    obtain ⟨_, hdense₂, hres₂, hpow₂⟩ := hhy₂
    have hclosed₁ : A₁.IsClosed := hgen₁ ▸ T.fstSemigroup.isClosed_generator
    have hclosed₂ : A₂.IsClosed := hgen₂ ▸ T.sndSemigroup.isClosed_generator
    refine ⟨⟨hclosed₁, hdense₁, hclosed₂, hdense₂, fun lambda lambda' hlam hlam' => ?_⟩,
      ⟨fun _ h => hres₁ _ h, fun _ h => hres₂ _ h, M₀, hM₀,
        fun n lambda hn hlam => hpow₁ n hn lambda hlam,
        fun n lambda' hn hlam' => hpow₂ n hn lambda' hlam'⟩⟩
    have hcomm_res₁ : ∀ t : ℝ≥0,
        (T.sndSemigroup t) ∘L LinearPMap.resolvent A₁ lambda =
          LinearPMap.resolvent A₁ lambda ∘L (T.sndSemigroup t) := by
      intro t
      have hcomm_pt : ∀ (s : ℝ≥0) (y : X),
          T.fstSemigroup s (T.sndSemigroup t y) = T.sndSemigroup t (T.fstSemigroup s y) :=
        fun s y => DFunLike.congr_fun (T.fst_snd_semigroup_comm s t) y
      have hint : A₁.Intertwines A₁ (T.sndSemigroup t) := by
        rw [← hgen₁]
        refine ⟨fun x => ?_, fun x => ?_⟩
        · have hx' : (x : X) ∈ T.fstSemigroup.domain := T.fstSemigroup.generator_domain ▸ x.2
          have hmem : (T.sndSemigroup t) (x : X) ∈ T.fstSemigroup.domain :=
            (T.fstSemigroup.generator_commute_of_commute (T.sndSemigroup t)
              hcomm_pt ⟨(x : X), hx'⟩).1
          exact (SetLike.ext_iff.mp T.fstSemigroup.generator_domain _).mpr hmem
        · have hx' : (x : X) ∈ T.fstSemigroup.domain := T.fstSemigroup.generator_domain ▸ x.2
          have hc := T.fstSemigroup.generator_commute_of_commute (T.sndSemigroup t)
            hcomm_pt ⟨(x : X), hx'⟩
          exact hc.2.symm
      exact hint.comp_eq_of_isResolventAt
        (LinearPMap.isResolventAt_resolvent (hres₁ lambda hlam))
        (LinearPMap.isResolventAt_resolvent (hres₁ lambda hlam))
    have hint₂ : A₂.Intertwines A₂ (LinearPMap.resolvent A₁ lambda) := by
      rw [← hgen₂]
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have hx' : (x : X) ∈ T.sndSemigroup.domain := T.sndSemigroup.generator_domain ▸ x.2
        have hmem : (LinearPMap.resolvent A₁ lambda) (x : X) ∈ T.sndSemigroup.domain :=
          (T.sndSemigroup.generator_commute_of_commute
            (LinearPMap.resolvent A₁ lambda)
            (fun t y => DFunLike.congr_fun (hcomm_res₁ t) y) ⟨(x : X), hx'⟩).1
        exact (SetLike.ext_iff.mp T.sndSemigroup.generator_domain _).mpr hmem
      · have hx' : (x : X) ∈ T.sndSemigroup.domain := T.sndSemigroup.generator_domain ▸ x.2
        have hc := T.sndSemigroup.generator_commute_of_commute
          (LinearPMap.resolvent A₁ lambda)
          (fun t y => DFunLike.congr_fun (hcomm_res₁ t) y) ⟨(x : X), hx'⟩
        exact hc.2.symm
    exact (hint₂.comp_eq_of_isResolventAt
      (LinearPMap.isResolventAt_resolvent (hres₂ lambda' hlam'))
      (LinearPMap.isResolventAt_resolvent (hres₂ lambda' hlam'))).symm
  · rintro ⟨⟨_, hdense₁, _, hdense₂, hcomm_res⟩, ⟨hres₁, hres₂, M, hM, hpow₁, hpow₂⟩⟩
    have hres₁' : ∀ lambda : ℝ, omega < lambda → lambda ∈ LinearPMap.resolventSet A₁ :=
      fun _ h => hres₁ h
    have hres₂' : ∀ lambda' : ℝ, omega' < lambda' → lambda' ∈ LinearPMap.resolventSet A₂ :=
      fun _ h => hres₂ h
    have hpow₁' : ∀ n : ℕ, 1 ≤ n → ∀ lambda : ℝ, omega < lambda →
        ‖LinearPMap.resolvent A₁ lambda ^ n‖ ≤ M / (lambda - omega) ^ n :=
      fun n hn lambda hlam => hpow₁ n lambda hn hlam
    have hpow₂' : ∀ n : ℕ, 1 ≤ n → ∀ lambda' : ℝ, omega' < lambda' →
        ‖LinearPMap.resolvent A₂ lambda' ^ n‖ ≤ M / (lambda' - omega') ^ n :=
      fun n hn lambda' hlam' => hpow₂ n lambda' hn hlam'
    let u := hilleYosidaSemigroup hM hres₁' hpow₁' hdense₁
    let v := hilleYosidaSemigroup hM hres₂' hpow₂' hdense₂
    have hcomm_res₀ :
        LinearPMap.resolvent A₂ (omega' + 1) ∘L LinearPMap.resolvent A₁ (omega + 1) =
          LinearPMap.resolvent A₁ (omega + 1) ∘L LinearPMap.resolvent A₂ (omega' + 1) :=
      hcomm_res (omega + 1) (omega' + 1) (by linarith) (by linarith)
    have hcomm_res₂_u : ∀ s : ℝ≥0,
        (u s) ∘L LinearPMap.resolvent A₂ (omega' + 1) =
          LinearPMap.resolvent A₂ (omega' + 1) ∘L (u s) := fun s =>
      (hilleYosidaSemigroup_comm_of_resolvent_comm hM hres₁' hpow₁' hdense₁
        (by linarith) (LinearPMap.resolvent A₂ (omega' + 1)) hcomm_res₀ s).symm
    have hcomm_uv : ∀ s t : ℝ≥0, (u s).comp (v t) = (v t).comp (u s) := fun s t =>
      hilleYosidaSemigroup_comm_of_resolvent_comm hM hres₂' hpow₂' hdense₂
        (by linarith) (u s) (hcomm_res₂_u s) t
    let T := TwoParameterC0Semigroup.ofCommuting u v hcomm_uv
    refine ⟨T, M * M, ⟨?_, ?_⟩, one_le_mul_of_one_le_of_one_le hM hM, fun s t => ?_⟩
    · rw [TwoParameterC0Semigroup.ofCommuting_fstSemigroup]
      exact hilleYosidaSemigroup_generator hM hres₁' hpow₁' hdense₁
    · rw [TwoParameterC0Semigroup.ofCommuting_sndSemigroup]
      exact hilleYosidaSemigroup_generator hM hres₂' hpow₂' hdense₂
    · have hbu := hasGrowthBound_hilleYosidaSemigroup hM hres₁' hpow₁' hdense₁
      have hbv := hasGrowthBound_hilleYosidaSemigroup hM hres₂' hpow₂' hdense₂
      have h1 : ‖u s‖ ≤ M * Real.exp (omega * (s : ℝ)) := by
        simpa [StronglyContinuousSemigroup.realOperator_coe] using
          hbu.bound (s : ℝ) (NNReal.coe_nonneg s)
      have h2 : ‖v t‖ ≤ M * Real.exp (omega' * (t : ℝ)) := by
        simpa [StronglyContinuousSemigroup.realOperator_coe] using
          hbv.bound (t : ℝ) (NNReal.coe_nonneg t)
      calc
        ‖T.toTwoParameterSemigroup (s, t)‖ = ‖(u s).comp (v t)‖ := by
          rw [TwoParameterC0Semigroup.toTwoParameterSemigroup_apply,
            TwoParameterC0Semigroup.ofCommuting_apply]
        _ ≤ ‖u s‖ * ‖v t‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M * Real.exp (omega * (s : ℝ))) * (M * Real.exp (omega' * (t : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (zero_le_one.trans hM) (Real.exp_nonneg _))
        _ = (M * M) * Real.exp (omega * (s : ℝ) + omega' * (t : ℝ)) := by
          rw [Real.exp_add]
          ring

end TwoParameterHilleYosida

/-! ### Remark 2.1: m-Dissipativity and rescaling -/

section RemarkMDissipative

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Remark 2.1 (scaling)**: If `A` is dissipative and `μ ≥ 0`, then `μ • A` is dissipative. -/
theorem dissipative_smul_nonneg {A : X →ₗ.[ℝ] X} (hA : IsDissipative A) {mu : ℝ} (hmu : 0 ≤ mu) :
    IsDissipative (mu • A) :=
  hA.smul hmu

variable [CompleteSpace X]

/-- **Remark 2.1 (m-dissipativity)**: On a real Banach space, an operator `A` is m-dissipative if
and only if `A` is dissipative and `I - A` maps `D(A)` onto `X`. -/
theorem isMDissipative_iff_dissipative_and_surjective_one_sub (A : X →ₗ.[ℝ] X) :
    IsMDissipative A ↔
      IsDissipative A ∧ Function.Surjective fun x : A.domain => (x : X) - A x := by
  refine ⟨fun h => ⟨h.isDissipative, ?_⟩, fun ⟨hA, hsurj⟩ => hA.isMDissipative one_pos ?_⟩
  · simpa only [one_smul] using h.smul_sub_surjective one_pos
  · simpa only [one_smul] using hsurj

/-- **Remark 2.1 (surjectivity)**: If `A` is m-dissipative on a real Banach space, then `λ I - A`
maps `D(A)` onto `X` for every `λ > 0`. -/
theorem mDissipative_surjective_forall_pos {A : X →ₗ.[ℝ] X} (hA : IsMDissipative A)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Surjective fun x : A.domain => lambda • (x : X) - A x :=
  hA.smul_sub_surjective hlambda

end RemarkMDissipative

/-! ### Complex Banach-space versions: Theorems 2.1–2.3 and Remark 2.1 over `ℂ` -/

section ComplexHilleYosida

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem dualitySet_extendRCLike_mem {x : X} {fr : StrongDual ℝ X}
    (hfr : fr ∈ TauCeti.dualitySet ℝ x) :
    fr.extendRCLike (𝕜 := ℂ) ∈ TauCeti.dualitySet ℂ x := by
  rw [TauCeti.mem_dualitySet_iff] at hfr ⊢
  have hnorm : ‖(fr.extendRCLike (𝕜 := ℂ) : StrongDual ℂ X)‖ = ‖x‖ := by
    rw [StrongDual.norm_extendRCLike, hfr.2]
  refine ⟨?_, hnorm⟩
  have hre : Complex.re (fr.extendRCLike (𝕜 := ℂ) x) = ‖x‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, StrongDual.re_extendRCLike_apply, hfr.1]
    norm_cast
  have hle : ‖(fr.extendRCLike (𝕜 := ℂ) x : ℂ)‖ ≤ ‖x‖ ^ 2 := by
    calc
      ‖(fr.extendRCLike (𝕜 := ℂ) x : ℂ)‖ ≤
          ‖(fr.extendRCLike (𝕜 := ℂ) : StrongDual ℂ X)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖x‖ ^ 2 := by rw [hnorm, sq]
  have him : Complex.im (fr.extendRCLike (𝕜 := ℂ) x) = 0 := by
    have hnormSq : ‖(fr.extendRCLike (𝕜 := ℂ) x : ℂ)‖ ^ 2 =
        Complex.re (fr.extendRCLike (𝕜 := ℂ) x) ^ 2 +
          Complex.im (fr.extendRCLike (𝕜 := ℂ) x) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hsq : Complex.re (fr.extendRCLike (𝕜 := ℂ) x) ^ 2 +
        Complex.im (fr.extendRCLike (𝕜 := ℂ) x) ^ 2 ≤ (‖x‖ ^ 2) ^ 2 := by
      rw [← hnormSq]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hre] at hsq
    nlinarith [sq_nonneg (Complex.im (fr.extendRCLike (𝕜 := ℂ) x))]
  apply Complex.ext
  · rw [hre]
    simp [sq]
  · rw [him]
    simp [sq]

/-- Restricting a complex duality functional `f ∈ F_ℂ(x)` via `Complex.re` produces a real
duality functional in `F_ℝ(x)`. -/
theorem dualitySet_re_restrictScalars_mem {x : X} {f : StrongDual ℂ X}
    (hf : f ∈ TauCeti.dualitySet ℂ x) :
    Complex.reCLM.comp (f.restrictScalars ℝ) ∈ TauCeti.dualitySet ℝ x := by
  rw [TauCeti.mem_dualitySet_iff] at hf
  rw [TauCeti.mem_dualitySet_iff_norm_le]
  refine ⟨?_, ?_⟩
  · change Complex.re (f x) = ‖x‖ ^ 2
    rw [hf.1]
    norm_cast
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y => ?_
    change ‖(f y).re‖ ≤ ‖x‖ * ‖y‖
    calc
      ‖(f y).re‖ ≤ ‖f y‖ := Complex.abs_re_le_norm (f y)
      _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
      _ = ‖x‖ * ‖y‖ := by rw [hf.2]

/-- Complex dissipativity of `A : X →ₗ.[ℂ] X`: for every `x ∈ D(A)` there exists `x* ∈ F(x)`
with `Re ⟨A x, x*⟩ ≤ 0`. -/
def IsComplexDissipative (A : X →ₗ.[ℂ] X) : Prop :=
  ∀ x : A.domain, ∃ f ∈ TauCeti.dualitySet ℂ (x : X), Complex.re (f (A x)) ≤ 0

/-- Unfolding lemma for `IsComplexDissipative`. -/
theorem isComplexDissipative_iff (A : X →ₗ.[ℂ] X) :
    IsComplexDissipative A ↔
      ∀ x : A.domain, ∃ f ∈ TauCeti.dualitySet ℂ (x : X), Complex.re (f (A x)) ≤ 0 :=
  Iff.rfl

/-- A complex linear operator `A : X →ₗ.[ℂ] X` is complex dissipative
(`∃ x* ∈ F(x), Re(x*(Ax)) ≤ 0`) if and only if its real restriction `A.restrictScalars ℝ` is
dissipative. -/
theorem isComplexDissipative_iff_isDissipative_restrictScalars (A : X →ₗ.[ℂ] X) :
    IsComplexDissipative A ↔ IsDissipative (A.restrictScalars ℝ) := by
  rw [isComplexDissipative_iff, isDissipative_iff_exists_mem_dualitySet_apply_nonpos]
  constructor
  · intro h x
    obtain ⟨f, hf, hle⟩ := h ⟨(x : X), (A.mem_restrictScalars_domain ℝ).mp x.2⟩
    refine ⟨Complex.reCLM.comp (f.restrictScalars ℝ), dualitySet_re_restrictScalars_mem hf, ?_⟩
    simpa [LinearPMap.restrictScalars_apply] using hle
  · intro h x
    obtain ⟨fr, hfr, hle⟩ := h ⟨(x : X), (A.mem_restrictScalars_domain ℝ).mpr x.2⟩
    refine ⟨fr.extendRCLike (𝕜 := ℂ), dualitySet_extendRCLike_mem hfr, ?_⟩
    rw [← RCLike.re_eq_complex_re, StrongDual.re_extendRCLike_apply]
    simpa [LinearPMap.restrictScalars_apply] using hle

/-- **Theorem 2.1 (Dissipativity characterization, complex Banach space)**: A complex linear
operator `A : X →ₗ.[ℂ] X` is dissipative (`∀ x ∈ D(A), ∃ x* ∈ F(x), Re⟨A x, x*⟩ ≤ 0`) if and only
if `λ ‖x‖ ≤ ‖(λ I - A) x‖` for all `x ∈ D(A)` and `λ > 0`. -/
theorem dissipative_iff_norm_le_complex (A : X →ₗ.[ℂ] X) :
    (∀ x : A.domain, ∃ f ∈ TauCeti.dualitySet ℂ (x : X), Complex.re (f (A x)) ≤ 0) ↔
      ∀ (x : A.domain) (lambda : ℝ), 0 < lambda →
        lambda * ‖(x : X)‖ ≤ ‖(lambda : ℂ) • (x : X) - A x‖ := by
  rw [← isComplexDissipative_iff, isComplexDissipative_iff_isDissipative_restrictScalars,
    isDissipative_iff]
  constructor
  · intro h x lambda hlam
    have h1 := h lambda hlam ⟨(x : X), (A.mem_restrictScalars_domain ℝ).mpr x.2⟩
    simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using h1
  · intro h lambda hlam x
    have h1 := h ⟨(x : X), (A.mem_restrictScalars_domain ℝ).mp x.2⟩ lambda hlam
    simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using h1

/-- For a complex dissipative operator `A : X →ₗ.[ℂ] X`, `(Re λ) ‖x‖ ≤ ‖(λ I - A) x‖` holds for
every `λ : ℂ` with `0 < λ.re` and every `x ∈ D(A)`. -/
theorem dissipative_norm_le_complex_re {A : X →ₗ.[ℂ] X} (hA : IsComplexDissipative A)
    (x : A.domain) {lambda : ℂ} (_hlam : 0 < lambda.re) :
    lambda.re * ‖(x : X)‖ ≤ ‖lambda • (x : X) - A x‖ := by
  by_cases hx : (x : X) = 0
  · simp [hx]
  have hx_pos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx
  obtain ⟨f, hf, hle⟩ := hA x
  have hf_mem := (TauCeti.mem_dualitySet_iff).mp hf
  have hre : lambda.re * ‖(x : X)‖ ^ 2 ≤ Complex.re (f (lambda • (x : X) - A x)) := by
    have hsq : Complex.re (lambda * f (x : X)) = lambda.re * ‖(x : X)‖ ^ 2 := by
      rw [hf_mem.1]
      simp [sq]
    rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, hsq]
    linarith
  have hnorm : Complex.re (f (lambda • (x : X) - A x)) ≤ ‖(x : X)‖ * ‖lambda • (x : X) - A x‖ := by
    calc
      Complex.re (f (lambda • (x : X) - A x)) ≤ ‖f (lambda • (x : X) - A x)‖ :=
        Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖lambda • (x : X) - A x‖ := f.le_opNorm _
      _ = ‖(x : X)‖ * ‖lambda • (x : X) - A x‖ := by rw [hf_mem.2]
  have hsq : ‖(x : X)‖ * (lambda.re * ‖(x : X)‖) ≤ ‖(x : X)‖ * ‖lambda • (x : X) - A x‖ := by
    calc
      ‖(x : X)‖ * (lambda.re * ‖(x : X)‖) = lambda.re * ‖(x : X)‖ ^ 2 := by ring
      _ ≤ Complex.re (f (lambda • (x : X) - A x)) := hre
      _ ≤ ‖(x : X)‖ * ‖lambda • (x : X) - A x‖ := hnorm
  exact le_of_mul_le_mul_left hsq hx_pos

/-- Complex m-dissipativity of `A : X →ₗ.[ℂ] X`: `A` is complex dissipative and `(λ I - A)` maps
`D(A)` onto `X` for some `λ > 0`. -/
def IsComplexMDissipative (A : X →ₗ.[ℂ] X) : Prop :=
  IsComplexDissipative A ∧
    ∃ lambda : ℝ, 0 < lambda ∧
      Function.Surjective fun x : A.domain => (lambda : ℂ) • (x : X) - A x

/-- Unfolding lemma for `IsComplexMDissipative`. -/
theorem isComplexMDissipative_iff (A : X →ₗ.[ℂ] X) :
    IsComplexMDissipative A ↔
      IsComplexDissipative A ∧
        ∃ lambda : ℝ, 0 < lambda ∧
          Function.Surjective fun x : A.domain => (lambda : ℂ) • (x : X) - A x :=
  Iff.rfl

/-- A complex operator `A : X →ₗ.[ℂ] X` is complex m-dissipative if and only if its real
restriction `A.restrictScalars ℝ` is m-dissipative. -/
theorem isComplexMDissipative_iff_isMDissipative_restrictScalars (A : X →ₗ.[ℂ] X) :
    IsComplexMDissipative A ↔ IsMDissipative (A.restrictScalars ℝ) := by
  rw [IsComplexMDissipative, isMDissipative_iff,
    isComplexDissipative_iff_isDissipative_restrictScalars]
  refine and_congr_right fun _ => exists_congr fun lambda => and_congr_right fun _ => ?_
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h y
    exact ⟨⟨(x : X), (A.mem_restrictScalars_domain ℝ).mpr x.2⟩,
      by simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using hx⟩
  · intro h y
    obtain ⟨x, hx⟩ := h y
    exact ⟨⟨(x : X), (A.mem_restrictScalars_domain ℝ).mp x.2⟩,
      by simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using hx⟩

variable [CompleteSpace X]

/-- **Theorem 2.2(ii) (complex Banach space)**: For a complex dissipative operator `A`,
`λ I - A` is surjective for some `λ > 0` if and only if it is surjective for every `λ > 0`, in
which case `(0, ∞) ⊆ ρ(A)` in `ℂ`. -/
theorem dissipative_surjective_iff_forall_and_mem_resolventSet_complex {A : X →ₗ.[ℂ] X}
    (hA : IsComplexDissipative A) :
    (∃ lambda : ℝ, 0 < lambda ∧
        Function.Surjective fun x : A.domain => (lambda : ℂ) • (x : X) - A x) ↔
      (∀ lambda : ℝ, 0 < lambda →
        Function.Surjective fun x : A.domain => (lambda : ℂ) • (x : X) - A x) ∧
      (Complex.ofReal '' Set.Ioi (0 : ℝ)) ⊆ LinearPMap.resolventSet A := by
  have hAr : IsDissipative (A.restrictScalars ℝ) :=
    (isComplexDissipative_iff_isDissipative_restrictScalars A).mp hA
  have hreal := dissipative_surjective_iff_forall_and_mem_resolventSet hAr
  constructor
  · rintro ⟨lam, hlam, hsurj⟩
    have hm : IsMDissipative (A.restrictScalars ℝ) := by
      refine hAr.isMDissipative hlam fun y => ?_
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨⟨(x : X), (A.mem_restrictScalars_domain ℝ).mpr x.2⟩,
        by simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using hx⟩
    refine ⟨fun mu hmu y => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hm.smul_sub_surjective hmu y
      exact ⟨⟨(x : X), (A.mem_restrictScalars_domain ℝ).mp x.2⟩,
        by simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using hx⟩
    · rintro _ ⟨mu, hmu, rfl⟩
      exact (LinearPMap.mem_resolventSet_restrictScalars_iff).mp (hm.mem_resolventSet hmu)
  · rintro ⟨hall, _⟩
    exact ⟨1, one_pos, hall 1 one_pos⟩

private theorem resolvent_comm_of_commuting_semigroups
    {u v : StronglyContinuousSemigroup X} {omega omega' M₀ : ℝ}
    (hbu : u.HasGrowthBound omega M₀) (hbv : v.HasGrowthBound omega' M₀)
    (hcomm : ∀ s t : ℝ≥0, (u s).comp (v t) = (v t).comp (u s))
    {lambda lambda' : ℝ} (hlam : omega < lambda) (hlam' : omega' < lambda') :
    LinearPMap.resolvent v.generator lambda' ∘L LinearPMap.resolvent u.generator lambda =
      LinearPMap.resolvent u.generator lambda ∘L LinearPMap.resolvent v.generator lambda' := by
  have hres₁ : lambda ∈ LinearPMap.resolventSet u.generator :=
    u.mem_resolventSet_generator hbu hlam
  have hres₂ : lambda' ∈ LinearPMap.resolventSet v.generator :=
    v.mem_resolventSet_generator hbv hlam'
  have hcomm_res₁ : ∀ t : ℝ≥0,
      (v t) ∘L LinearPMap.resolvent u.generator lambda =
        LinearPMap.resolvent u.generator lambda ∘L (v t) := by
    intro t
    have hcomm_pt : ∀ (s : ℝ≥0) (y : X), u s (v t y) = v t (u s y) :=
      fun s y => DFunLike.congr_fun (hcomm s t) y
    have hint : u.generator.Intertwines u.generator (v t) := by
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have hx' : (x : X) ∈ u.domain := u.generator_domain ▸ x.2
        have hmem : (v t) (x : X) ∈ u.domain :=
          (u.generator_commute_of_commute (v t) hcomm_pt ⟨(x : X), hx'⟩).1
        exact (SetLike.ext_iff.mp u.generator_domain _).mpr hmem
      · have hx' : (x : X) ∈ u.domain := u.generator_domain ▸ x.2
        have hc := u.generator_commute_of_commute (v t) hcomm_pt ⟨(x : X), hx'⟩
        exact hc.2.symm
    exact hint.comp_eq_of_isResolventAt
      (LinearPMap.isResolventAt_resolvent hres₁) (LinearPMap.isResolventAt_resolvent hres₁)
  have hint₂ : v.generator.Intertwines v.generator (LinearPMap.resolvent u.generator lambda) := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have hx' : (x : X) ∈ v.domain := v.generator_domain ▸ x.2
      have hmem : (LinearPMap.resolvent u.generator lambda) (x : X) ∈ v.domain :=
        (v.generator_commute_of_commute (LinearPMap.resolvent u.generator lambda)
          (fun t y => DFunLike.congr_fun (hcomm_res₁ t) y) ⟨(x : X), hx'⟩).1
      exact (SetLike.ext_iff.mp v.generator_domain _).mpr hmem
    · have hx' : (x : X) ∈ v.domain := v.generator_domain ▸ x.2
      have hc := v.generator_commute_of_commute (LinearPMap.resolvent u.generator lambda)
        (fun t y => DFunLike.congr_fun (hcomm_res₁ t) y) ⟨(x : X), hx'⟩
      exact hc.2.symm
  exact (hint₂.comp_eq_of_isResolventAt
    (LinearPMap.isResolventAt_resolvent hres₂) (LinearPMap.isResolventAt_resolvent hres₂)).symm

/-- **Theorem 2.3 (Two-parameter Hille--Yosida generation theorem, complex Banach space)**:
A pair `(A₁, A₂)` of complex linear operators on a complex Banach space `X` is the complex
infinitesimal generator of a complex-linear two-parameter $C_0$-semigroup `T` satisfying
`‖T(s, t)‖ ≤ M₀ exp(ω s + ω' t)` for some `M₀ ≥ 1` if and only if:
(i) `A₁` and `A₂` are closed and densely defined, and
`R(λ', A₂) ∘ R(λ, A₁) = R(λ, A₁) ∘ R(λ', A₂)` for all `λ, λ' ∈ ℂ` with `Re λ > ω`, `Re λ' > ω'`;
(ii) `{λ ∈ ℂ | ω < Re λ} ⊆ ρ(A₁)`, `{λ' ∈ ℂ | ω' < Re λ'} ⊆ ρ(A₂)`, and there exists `M ≥ 1`
such that `‖R(λ, A₁) ^ n‖ ≤ M / (Re λ - ω) ^ n` and `‖R(λ', A₂) ^ n‖ ≤ M / (Re λ' - ω') ^ n`
for all `n ≥ 1`, `Re λ > ω`, and `Re λ' > ω'`. -/
theorem twoParameter_hilleYosida_generation_iff_complex
    (A₁ A₂ : X →ₗ.[ℂ] X) (omega omega' : ℝ) :
    (∃ (T : TwoParameterC0Semigroup X) (M₀ : ℝ),
        T.IsComplexGeneratorOf A₁ A₂ ∧
          T.toTwoParameterSemigroup.HasGrowthBound omega omega' M₀) ↔
      (A₁.IsClosed ∧ Dense (A₁.domain : Set X) ∧
        A₂.IsClosed ∧ Dense (A₂.domain : Set X) ∧
        (∀ lambda lambda' : ℂ, omega < lambda.re → omega' < lambda'.re →
          LinearPMap.resolvent A₂ lambda' ∘L LinearPMap.resolvent A₁ lambda =
            LinearPMap.resolvent A₁ lambda ∘L LinearPMap.resolvent A₂ lambda')) ∧
      ({lambda : ℂ | omega < lambda.re} ⊆ LinearPMap.resolventSet A₁ ∧
        {lambda' : ℂ | omega' < lambda'.re} ⊆ LinearPMap.resolventSet A₂ ∧
        ∃ M : ℝ, 1 ≤ M ∧
          (∀ (n : ℕ) (lambda : ℂ), 1 ≤ n → omega < lambda.re →
            ‖LinearPMap.resolvent A₁ lambda ^ n‖ ≤ M / (lambda.re - omega) ^ n) ∧
          (∀ (n : ℕ) (lambda' : ℂ), 1 ≤ n → omega' < lambda'.re →
            ‖LinearPMap.resolvent A₂ lambda' ^ n‖ ≤ M / (lambda'.re - omega') ^ n)) := by
  constructor
  · rintro ⟨T, M₀, hgen, hbT⟩
    obtain ⟨h₁, h₂, hc₁, hc₂⟩ := (T.isComplexGeneratorOf_iff_complexGenerator A₁ A₂).mp hgen
    have hb₁ : T.fstSemigroup.HasGrowthBound omega M₀ := by
      refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hbT.one_le fun s hs => ?_
      have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs
      simpa [StronglyContinuousSemigroup.realOperator_def, hs_coe] using
        hbT.bound s.toNNReal 0
    have hb₂ : T.sndSemigroup.HasGrowthBound omega' M₀ := by
      refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hbT.one_le fun t ht => ?_
      have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
      simpa [StronglyContinuousSemigroup.realOperator_def, ht_coe] using
        hbT.bound 0 t.toNNReal
    have hclosed₁ : A₁.IsClosed := hc₁ ▸ T.fstSemigroup.isClosed_complexGenerator h₁
    have hclosed₂ : A₂.IsClosed := hc₂ ▸ T.sndSemigroup.isClosed_complexGenerator h₂
    have hdense₁ : Dense (A₁.domain : Set X) := by
      rw [← hc₁, T.fstSemigroup.complexGenerator_domain h₁, T.fstSemigroup.coe_complexDomain h₁]
      exact T.fstSemigroup.dense_domain
    have hdense₂ : Dense (A₂.domain : Set X) := by
      rw [← hc₂, T.sndSemigroup.complexGenerator_domain h₂, T.sndSemigroup.coe_complexDomain h₂]
      exact T.sndSemigroup.dense_domain
    have hres₁ : {lambda : ℂ | omega < lambda.re} ⊆ LinearPMap.resolventSet A₁ := by
      rw [← hc₁]
      exact T.fstSemigroup.setOf_lt_re_subset_resolventSet_complexGenerator h₁ hb₁
    have hres₂ : {lambda' : ℂ | omega' < lambda'.re} ⊆ LinearPMap.resolventSet A₂ := by
      rw [← hc₂]
      exact T.sndSemigroup.setOf_lt_re_subset_resolventSet_complexGenerator h₂ hb₂
    have hpow₁ : ∀ (n : ℕ) (lambda : ℂ), 1 ≤ n → omega < lambda.re →
        ‖LinearPMap.resolvent A₁ lambda ^ n‖ ≤ M₀ / (lambda.re - omega) ^ n := by
      intro n lambda _ hlam
      rw [← hc₁]
      exact T.fstSemigroup.norm_resolvent_complexGenerator_pow_le h₁ hb₁ hlam n
    have hpow₂ : ∀ (n : ℕ) (lambda' : ℂ), 1 ≤ n → omega' < lambda'.re →
        ‖LinearPMap.resolvent A₂ lambda' ^ n‖ ≤ M₀ / (lambda'.re - omega') ^ n := by
      intro n lambda' _ hlam'
      rw [← hc₂]
      exact T.sndSemigroup.norm_resolvent_complexGenerator_pow_le h₂ hb₂ hlam' n
    refine ⟨⟨hclosed₁, hdense₁, hclosed₂, hdense₂, fun lambda lambda' hlam hlam' => ?_⟩,
      ⟨hres₁, hres₂, M₀, hbT.one_le, hpow₁, hpow₂⟩⟩
    let u' := T.fstSemigroup.phaseShift h₁ lambda.im
    let v' := T.sndSemigroup.phaseShift h₂ lambda'.im
    have hcomm_uv' : ∀ s t : ℝ≥0, (u' s).comp (v' t) = (v' t).comp (u' s) := by
      intro s t
      ext x
      simp only [u', v', ContinuousLinearMap.comp_apply,
        StronglyContinuousSemigroup.phaseShift_apply_apply]
      rw [h₁.map_smul, h₂.map_smul, smul_smul, smul_smul, mul_comm]
      congr 1
      exact DFunLike.congr_fun (T.fst_snd_semigroup_comm s t) x
    have hcomm_gen := resolvent_comm_of_commuting_semigroups
      (hb₁.phaseShift h₁ lambda.im) (hb₂.phaseShift h₂ lambda'.im) hcomm_uv' hlam hlam'
    have hres_u' : LinearPMap.resolvent u'.generator lambda.re =
        (LinearPMap.resolvent A₁ lambda).restrictScalars ℝ := by
      rw [u'.generator_resolvent_eq (hb₁.phaseShift h₁ lambda.im) hlam, ← hc₁,
        ← T.fstSemigroup.restrictScalars_resolvent_complexGenerator h₁ hb₁ hlam]
    have hres_v' : LinearPMap.resolvent v'.generator lambda'.re =
        (LinearPMap.resolvent A₂ lambda').restrictScalars ℝ := by
      rw [v'.generator_resolvent_eq (hb₂.phaseShift h₂ lambda'.im) hlam', ← hc₂,
        ← T.sndSemigroup.restrictScalars_resolvent_complexGenerator h₂ hb₂ hlam']
    rw [hres_u', hres_v'] at hcomm_gen
    ext x
    exact DFunLike.congr_fun hcomm_gen x
  · rintro ⟨⟨hclosed₁, hdense₁, hclosed₂, hdense₂, hcomm⟩, ⟨hres₁, hres₂, M, hM, hpow₁, hpow₂⟩⟩
    have hclosed₁_r : (A₁.restrictScalars ℝ).IsClosed := by
      rw [LinearPMap.IsClosed, LinearPMap.restrictScalars_coe_graph]
      exact hclosed₁
    have hclosed₂_r : (A₂.restrictScalars ℝ).IsClosed := by
      rw [LinearPMap.IsClosed, LinearPMap.restrictScalars_coe_graph]
      exact hclosed₂
    have hdense₁_r : Dense ((A₁.restrictScalars ℝ).domain : Set X) := by
      simpa [LinearPMap.restrictScalars_domain] using hdense₁
    have hdense₂_r : Dense ((A₂.restrictScalars ℝ).domain : Set X) := by
      simpa [LinearPMap.restrictScalars_domain] using hdense₂
    have hres₁_r : Set.Ioi omega ⊆ LinearPMap.resolventSet (A₁.restrictScalars ℝ) := by
      intro lambda hlam
      rw [LinearPMap.mem_resolventSet_restrictScalars_iff]
      exact hres₁ (by simpa using hlam)
    have hres₂_r : Set.Ioi omega' ⊆ LinearPMap.resolventSet (A₂.restrictScalars ℝ) := by
      intro lambda' hlam'
      rw [LinearPMap.mem_resolventSet_restrictScalars_iff]
      exact hres₂ (by simpa using hlam')
    have hcomm_r : ∀ lambda lambda' : ℝ, omega < lambda → omega' < lambda' →
        LinearPMap.resolvent (A₂.restrictScalars ℝ) lambda' ∘L
          LinearPMap.resolvent (A₁.restrictScalars ℝ) lambda =
        LinearPMap.resolvent (A₁.restrictScalars ℝ) lambda ∘L
          LinearPMap.resolvent (A₂.restrictScalars ℝ) lambda' := by
      intro lambda lambda' hlam hlam'
      have hc := hcomm (lambda : ℂ) (lambda' : ℂ) (by simpa using hlam) (by simpa using hlam')
      ext x
      have hr₁ : (LinearPMap.resolvent A₁ (lambda : ℂ)).restrictScalars ℝ =
          LinearPMap.resolvent (A₁.restrictScalars ℝ) lambda :=
        LinearPMap.restrictScalars_resolvent (hres₁_r hlam)
      have hr₂ : (LinearPMap.resolvent A₂ (lambda' : ℂ)).restrictScalars ℝ =
          LinearPMap.resolvent (A₂.restrictScalars ℝ) lambda' :=
        LinearPMap.restrictScalars_resolvent (hres₂_r hlam')
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hr₁, ← hr₂]
      exact DFunLike.congr_fun hc x
    have hpow₁_r : ∀ (n : ℕ) (lambda : ℝ), 1 ≤ n → omega < lambda →
        ‖LinearPMap.resolvent (A₁.restrictScalars ℝ) lambda ^ n‖ ≤ M / (lambda - omega) ^ n := by
      intro n lambda hn hlam
      have hr₁ : (LinearPMap.resolvent A₁ (lambda : ℂ)).restrictScalars ℝ =
          LinearPMap.resolvent (A₁.restrictScalars ℝ) lambda :=
        LinearPMap.restrictScalars_resolvent (hres₁_r hlam)
      rw [← hr₁]
      have hpow_eq : ((LinearPMap.resolvent A₁ (lambda : ℂ)).restrictScalars ℝ) ^ n =
          ((LinearPMap.resolvent A₁ (lambda : ℂ)) ^ n).restrictScalars ℝ := by
        clear hn
        induction n with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, pow_succ, ih]
          rfl
      rw [hpow_eq, ContinuousLinearMap.norm_restrictScalars]
      simpa using hpow₁ n (lambda : ℂ) hn (by simpa using hlam)
    have hpow₂_r : ∀ (n : ℕ) (lambda' : ℝ), 1 ≤ n → omega' < lambda' →
        ‖LinearPMap.resolvent (A₂.restrictScalars ℝ) lambda' ^ n‖ ≤ M / (lambda' - omega') ^ n := by
      intro n lambda' hn hlam'
      have hr₂ : (LinearPMap.resolvent A₂ (lambda' : ℂ)).restrictScalars ℝ =
          LinearPMap.resolvent (A₂.restrictScalars ℝ) lambda' :=
        LinearPMap.restrictScalars_resolvent (hres₂_r hlam')
      rw [← hr₂]
      have hpow_eq : ((LinearPMap.resolvent A₂ (lambda' : ℂ)).restrictScalars ℝ) ^ n =
          ((LinearPMap.resolvent A₂ (lambda' : ℂ)) ^ n).restrictScalars ℝ := by
        clear hn
        induction n with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, pow_succ, ih]
          rfl
      rw [hpow_eq, ContinuousLinearMap.norm_restrictScalars]
      simpa using hpow₂ n (lambda' : ℂ) hn (by simpa using hlam')
    obtain ⟨T, M₀, hgen, hb⟩ :=
      (twoParameter_hilleYosida_generation_iff
        (A₁.restrictScalars ℝ) (A₂.restrictScalars ℝ) omega omega').mpr
        ⟨⟨hclosed₁_r, hdense₁_r, hclosed₂_r, hdense₂_r, hcomm_r⟩,
          ⟨hres₁_r, hres₂_r, M, hM, hpow₁_r, hpow₂_r⟩⟩
    exact ⟨T, M₀, (T.isComplexGeneratorOf_iff A₁ A₂).mpr hgen, hb⟩

/-- **Remark 2.1 (m-dissipativity, complex Banach space)**: On a complex Banach space, an
operator `A : X →ₗ.[ℂ] X` is complex m-dissipative if and only if it is complex dissipative and
`I - A` maps `D(A)` onto `X`. -/
theorem isComplexMDissipative_iff_dissipative_and_surjective_one_sub (A : X →ₗ.[ℂ] X) :
    IsComplexMDissipative A ↔
      IsComplexDissipative A ∧ Function.Surjective fun x : A.domain => (x : X) - A x := by
  constructor
  · intro h
    have hm : IsMDissipative (A.restrictScalars ℝ) :=
      (isComplexMDissipative_iff_isMDissipative_restrictScalars A).mp h
    refine ⟨h.1, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hm.smul_sub_surjective one_pos y
    exact ⟨⟨(x : X), (A.mem_restrictScalars_domain ℝ).mp x.2⟩,
      by simpa [LinearPMap.restrictScalars_apply] using hx⟩
  · rintro ⟨hA, hsurj⟩
    exact ⟨hA, 1, one_pos, fun y => by simpa using hsurj y⟩

/-- **Remark 2.1 (surjectivity, complex Banach space)**: If `A : X →ₗ.[ℂ] X` is complex
m-dissipative on a complex Banach space, then `λ I - A` maps `D(A)` onto `X` for every
`λ > 0`. -/
theorem complexMDissipative_surjective_forall_pos {A : X →ₗ.[ℂ] X}
    (hA : IsComplexMDissipative A) {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Surjective fun x : A.domain => (lambda : ℂ) • (x : X) - A x := by
  have hm : IsMDissipative (A.restrictScalars ℝ) :=
    (isComplexMDissipative_iff_isMDissipative_restrictScalars A).mp hA
  intro y
  obtain ⟨x, hx⟩ := hm.smul_sub_surjective hlambda y
  exact ⟨⟨(x : X), (A.mem_restrictScalars_domain ℝ).mp x.2⟩,
    by simpa [LinearPMap.restrictScalars_apply, Complex.coe_smul] using hx⟩

end ComplexHilleYosida

end Papers.arxiv_1310_2668

end
