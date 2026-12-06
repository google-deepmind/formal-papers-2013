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

public import Papers.arxiv_1310_2668.TwoParameterLumerPhillips
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Example 2.5, Repaired Banach-Space Realization, Joint Non-Vacuity, and Counterexamples

This module formalizes Example 2.5 of Rasoul Abazari, Assadollah Niknam, and Mahmoud Hassani,
*The Lumer--Phillips Theorem For Two--parameter $C_0$--semigroups* (`arXiv:1310.2668v1`, lines
220–236), together with:
1. the algebraic translation semigroup $T(s, t) f(x, y) = f(x + s, y + t)$ and commuting partial
   derivatives $A_1 f = f_x$, $A_2 f = f_y$ on
   $X_{\mathrm{exp}} = \mathrm{span}_{\mathbb{R}}\{e^{\alpha x + \beta y} :
   \alpha, \beta \in \mathbb{R}\}$;
2. a repaired infinite-dimensional Banach-space realization on
   $\ell^1(\mathbb{R}_{\ge 0} \times [0, 1]; \mathbb{R})$ (corresponding to decaying exponential
   modes $e^{-\alpha x - \beta y}$ with $\alpha \ge 0$ and bounded vertical rate $\beta \in [0, 1]$)
   jointly satisfying all hypotheses of Theorem 2.4(a); and
3. formal counterexamples documenting two statement discrepancies in
   `main.tex` (the closed-ray endpoint $\lambda = \omega$ /
   $\lambda = 0$ in Theorem 2.3 and Theorem 2.4, and exponential growth for $\alpha > 0$ in
   Example 2.5).

## Main declarations

* `Papers.arxiv_1310_2668.expMode`, `Papers.arxiv_1310_2668.expSpan`,
  `Papers.arxiv_1310_2668.expShift`, `Papers.arxiv_1310_2668.expPartialX`,
  `Papers.arxiv_1310_2668.expPartialY`, and
  `Papers.arxiv_1310_2668.expPartialX_comp_expPartialY`: algebraic exponential span,
  two-parameter translation semigroup laws, and commuting partial derivatives (Example 2.5).
* `Papers.arxiv_1310_2668.RateSpace`, `Papers.arxiv_1310_2668.rateOp₁`,
  `Papers.arxiv_1310_2668.rateOp₂`, `Papers.arxiv_1310_2668.theorem2_4_joint_nonvacuity`,
  `Papers.arxiv_1310_2668.RateSpaceComplex`, `Papers.arxiv_1310_2668.rateOpComplex₁`,
  `Papers.arxiv_1310_2668.rateOpComplex₂`, and
  `Papers.arxiv_1310_2668.theorem2_4_joint_nonvacuity_complex`: real and complex Banach-space
  contraction realizations and joint non-vacuity witnesses for Theorem 2.4(a).
* `Papers.arxiv_1310_2668.trivialTwoParameterContraction`,
  `Papers.arxiv_1310_2668.zero_not_mem_resolventSet_zero`,
  `Papers.arxiv_1310_2668.zero_not_mem_resolventSet_zero_complex`, and
  `Papers.arxiv_1310_2668.expMode_growth_counterexample`: counterexamples for the statement
  discrepancies documented in `README.md` (`## Formalization Notes`).

## Source correspondence

* `main.tex`:
  - Example 2.5 (lines 220–236) — `expMode`, `expSpan`, `expShift`, `expPartialX`,
    `expPartialY`, `expPartialX_comp_expPartialY`.
  - Discrepancy counterexamples for lines 145–151, 173, 200, and 221–227 —
    `zero_not_mem_resolventSet_zero`, `zero_not_mem_resolventSet_zero_complex`,
    `expMode_growth_counterexample`.

## Formalization notes

In `main.tex` (lines 221–227), Example 2.5 takes
$X = \mathrm{span}\{e^{\alpha x + \beta y} : -\infty < \alpha, \beta < \infty\}$ without specifying
a complete Banach norm and claims $\{T(s, t)\}$ is a $C_0$-semigroup of contractions on $X$. For
$\alpha > 0$ or $\beta > 0$,
$T(s, t)(e^{\alpha x + \beta y}) = e^{\alpha s + \beta t} e^{\alpha x + \beta y}$ grows with
factor $e^{\alpha s + \beta t} > 1$ (`expMode_growth_counterexample`). Restricting to decaying
modes $\alpha \ge 0$, $\beta \in [0, 1]$ in the $\ell^1$ Banach completions `RateSpace` and
`RateSpaceComplex` yields genuine real and complex two-parameter contraction $C_0$-semigroups
satisfying all hypotheses of Theorem 2.4(a) (`theorem2_4_joint_nonvacuity`,
`theorem2_4_joint_nonvacuity_complex`). See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped NNReal ENNReal Topology
open Filter TauCeti.Semigroups

namespace Papers.arxiv_1310_2668

/-! ### Part 1: Algebraic exponential span and translation operators (Example 2.5) -/

/-- The exponential plane wave `(x, y) ↦ exp (α * x + β * y)` on `ℝ × ℝ`. -/
def expMode (α β : ℝ) : ℝ × ℝ → ℝ :=
  fun p => Real.exp (α * p.1 + β * p.2)

/-- Evaluation of `expMode α β p`. -/
@[simp]
theorem expMode_apply (α β : ℝ) (p : ℝ × ℝ) :
    expMode α β p = Real.exp (α * p.1 + β * p.2) := by
  rw [expMode]

/-- The linear span `X = span { exp (α x + β y) : α, β ∈ ℝ }` in `ℝ × ℝ → ℝ` (Example 2.5). -/
def expSpan : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun q : ℝ × ℝ => expMode q.1 q.2)

/-- Every generator `expMode α β` lies in `expSpan`. -/
theorem expMode_mem_expSpan (α β : ℝ) : expMode α β ∈ expSpan :=
  Submodule.subset_span ⟨(α, β), rfl⟩

/-- Translating `expMode α β` by `(s, t)` scales it by `exp (α s + β t)`. -/
theorem shift_expMode (s t α β : ℝ) :
    (fun p : ℝ × ℝ => expMode α β (p.1 + s, p.2 + t)) =
      Real.exp (α * s + β * t) • expMode α β := by
  funext p
  simp only [expMode_apply, Pi.smul_apply, smul_eq_mul, ← Real.exp_add]
  congr 1
  ring

/-- `expSpan` is invariant under planar translations `(x, y) ↦ (x + s, y + t)`. -/
theorem shift_mem_expSpan (s t : ℝ) {f : ℝ × ℝ → ℝ} (hf : f ∈ expSpan) :
    (fun p : ℝ × ℝ => f (p.1 + s, p.2 + t)) ∈ expSpan := by
  rw [expSpan] at hf ⊢
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨⟨α, β⟩, rfl⟩
    rw [shift_expMode]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, β), rfl⟩)
  | zero =>
    exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    exact Submodule.smul_mem _ c ih

/-- The translation operator `(T (s, t) f) (x, y) = f (x + s, y + t)` on `expSpan`. -/
def expShift (s t : ℝ) : expSpan →ₗ[ℝ] expSpan where
  toFun f := ⟨fun p => (f : ℝ × ℝ → ℝ) (p.1 + s, p.2 + t), shift_mem_expSpan s t f.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Evaluation of `expShift s t f` at `p : ℝ × ℝ`. -/
@[simp]
theorem expShift_apply (s t : ℝ) (f : expSpan) (p : ℝ × ℝ) :
    (expShift s t f : ℝ × ℝ → ℝ) p = (f : ℝ × ℝ → ℝ) (p.1 + s, p.2 + t) := by
  rw [expShift]
  rfl

/-- `expShift 0 0` is the identity operator on `expSpan`. -/
theorem expShift_zero : expShift 0 0 = LinearMap.id := by
  ext f p
  simp [expShift_apply]

/-- Two-parameter semigroup law `expShift (s + s') (t + t') = expShift s t ∘ expShift s' t'`. -/
theorem expShift_add (s s' t t' : ℝ) :
    expShift (s + s') (t + t') = (expShift s t).comp (expShift s' t') := by
  ext f p
  simp [expShift_apply, add_assoc]

/-- Partial derivative `f_x (x, y)` with respect to the first coordinate. -/
def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => f (x, p.2)) p.1

/-- Partial derivative `f_y (x, y)` with respect to the second coordinate. -/
def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => f (p.1, y)) p.2

/-- Differentiability of `expMode α β` in `x`. -/
theorem hasDerivAt_expMode_fst (α β x y : ℝ) :
    HasDerivAt (fun u => expMode α β (u, y)) (α * expMode α β (x, y)) x := by
  have hlin : HasDerivAt (fun u : ℝ => α * u + β * y) α x := by
    simpa using ((hasDerivAt_id x).const_mul α).add_const (β * y)
  simpa [expMode_apply, mul_comm] using hlin.exp

/-- Differentiability of `expMode α β` in `y`. -/
theorem hasDerivAt_expMode_snd (α β x y : ℝ) :
    HasDerivAt (fun v => expMode α β (x, v)) (β * expMode α β (x, y)) y := by
  have hlin : HasDerivAt (fun v : ℝ => α * x + β * v) β y := by
    simpa using ((hasDerivAt_id y).const_mul β).const_add (α * x)
  simpa [expMode_apply, mul_comm] using hlin.exp

/-- `partialX (expMode α β) = α • expMode α β`. -/
theorem partialX_expMode (α β : ℝ) :
    partialX (expMode α β) = α • expMode α β := by
  funext p
  rw [partialX, (hasDerivAt_expMode_fst α β p.1 p.2).deriv, Pi.smul_apply, smul_eq_mul]

/-- `partialY (expMode α β) = β • expMode α β`. -/
theorem partialY_expMode (α β : ℝ) :
    partialY (expMode α β) = β • expMode α β := by
  funext p
  rw [partialY, (hasDerivAt_expMode_snd α β p.1 p.2).deriv, Pi.smul_apply, smul_eq_mul]

/-- Every function in `expSpan` is differentiable in `x` with derivative `partialX f`. -/
theorem expSpan_hasDerivAt_fst {f : ℝ × ℝ → ℝ} (hf : f ∈ expSpan) (p : ℝ × ℝ) :
    HasDerivAt (fun u => f (u, p.2)) (partialX f p) p.1 := by
  rw [expSpan] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨⟨α, β⟩, rfl⟩
    rw [partialX_expMode, Pi.smul_apply, smul_eq_mul]
    exact hasDerivAt_expMode_fst α β p.1 p.2
  | zero =>
    have h0 : partialX (0 : ℝ × ℝ → ℝ) p = 0 := by simp [partialX]
    rw [h0]
    exact hasDerivAt_const p.1 (0 : ℝ)
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have hadd : partialX (g₁ + g₂) p = partialX g₁ p + partialX g₂ p :=
      (ih₁.add ih₂).deriv
    rw [hadd]
    exact ih₁.add ih₂
  | smul c g _ ih =>
    have hsmul : partialX (c • g) p = c * partialX g p :=
      (ih.const_smul c).deriv
    rw [hsmul]
    exact ih.const_smul c

/-- Every function in `expSpan` is differentiable in `y` with derivative `partialY f`. -/
theorem expSpan_hasDerivAt_snd {f : ℝ × ℝ → ℝ} (hf : f ∈ expSpan) (p : ℝ × ℝ) :
    HasDerivAt (fun v => f (p.1, v)) (partialY f p) p.2 := by
  rw [expSpan] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨⟨α, β⟩, rfl⟩
    rw [partialY_expMode, Pi.smul_apply, smul_eq_mul]
    exact hasDerivAt_expMode_snd α β p.1 p.2
  | zero =>
    have h0 : partialY (0 : ℝ × ℝ → ℝ) p = 0 := by simp [partialY]
    rw [h0]
    exact hasDerivAt_const p.2 (0 : ℝ)
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have hadd : partialY (g₁ + g₂) p = partialY g₁ p + partialY g₂ p :=
      (ih₁.add ih₂).deriv
    rw [hadd]
    exact ih₁.add ih₂
  | smul c g _ ih =>
    have hsmul : partialY (c • g) p = c * partialY g p :=
      (ih.const_smul c).deriv
    rw [hsmul]
    exact ih.const_smul c

/-- `expSpan` is closed under `partialX` (`f ∈ X → f_x ∈ X`). -/
theorem partialX_mem_expSpan {f : ℝ × ℝ → ℝ} (hf : f ∈ expSpan) :
    partialX f ∈ expSpan := by
  rw [expSpan] at hf ⊢
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨⟨α, β⟩, rfl⟩
    rw [partialX_expMode]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, β), rfl⟩)
  | zero =>
    have h0 : partialX (0 : ℝ × ℝ → ℝ) = 0 := by
      funext p
      simp [partialX]
    rw [h0]
    exact Submodule.zero_mem _
  | add g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    have hadd : partialX (g₁ + g₂) = partialX g₁ + partialX g₂ := by
      funext p
      exact ((expSpan_hasDerivAt_fst hg₁ p).add (expSpan_hasDerivAt_fst hg₂ p)).deriv
    rw [hadd]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c g hg ih =>
    have hsmul : partialX (c • g) = c • partialX g := by
      funext p
      exact ((expSpan_hasDerivAt_fst hg p).const_smul c).deriv
    rw [hsmul]
    exact Submodule.smul_mem _ c ih

/-- `expSpan` is closed under `partialY` (`f ∈ X → f_y ∈ X`). -/
theorem partialY_mem_expSpan {f : ℝ × ℝ → ℝ} (hf : f ∈ expSpan) :
    partialY f ∈ expSpan := by
  rw [expSpan] at hf ⊢
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨⟨α, β⟩, rfl⟩
    rw [partialY_expMode]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, β), rfl⟩)
  | zero =>
    have h0 : partialY (0 : ℝ × ℝ → ℝ) = 0 := by
      funext p
      simp [partialY]
    rw [h0]
    exact Submodule.zero_mem _
  | add g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    have hadd : partialY (g₁ + g₂) = partialY g₁ + partialY g₂ := by
      funext p
      exact ((expSpan_hasDerivAt_snd hg₁ p).add (expSpan_hasDerivAt_snd hg₂ p)).deriv
    rw [hadd]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c g hg ih =>
    have hsmul : partialY (c • g) = c • partialY g := by
      funext p
      exact ((expSpan_hasDerivAt_snd hg p).const_smul c).deriv
    rw [hsmul]
    exact Submodule.smul_mem _ c ih

/-- The partial differentiation operator `A₁ f = f_x` on `expSpan`. -/
def expPartialX : expSpan →ₗ[ℝ] expSpan where
  toFun f := ⟨partialX f, partialX_mem_expSpan f.2⟩
  map_add' f g := by
    ext p
    exact ((expSpan_hasDerivAt_fst f.2 p).add (expSpan_hasDerivAt_fst g.2 p)).deriv
  map_smul' c f := by
    ext p
    exact ((expSpan_hasDerivAt_fst f.2 p).const_smul c).deriv

/-- The partial differentiation operator `A₂ f = f_y` on `expSpan`. -/
def expPartialY : expSpan →ₗ[ℝ] expSpan where
  toFun f := ⟨partialY f, partialY_mem_expSpan f.2⟩
  map_add' f g := by
    ext p
    exact ((expSpan_hasDerivAt_snd f.2 p).add (expSpan_hasDerivAt_snd g.2 p)).deriv
  map_smul' c f := by
    ext p
    exact ((expSpan_hasDerivAt_snd f.2 p).const_smul c).deriv

/-- On `expSpan`, the partial derivatives `A₁ f = f_x` and `A₂ f = f_y` commute
(`A₁ A₂ = A₂ A₁`). -/
theorem expPartialX_comp_expPartialY :
    expPartialX.comp expPartialY = expPartialY.comp expPartialX := by
  ext f p
  rcases f with ⟨f, hf⟩
  rw [expSpan] at hf
  induction hf using Submodule.span_induction generalizing p with
  | mem g hg =>
    rcases hg with ⟨⟨α, β⟩, rfl⟩
    dsimp only
    have h1 : partialX (β • expMode α β) p = β * partialX (expMode α β) p :=
      ((expSpan_hasDerivAt_fst (expMode_mem_expSpan α β) p).const_smul β).deriv
    have h2 : partialY (α • expMode α β) p = α * partialY (expMode α β) p :=
      ((expSpan_hasDerivAt_snd (expMode_mem_expSpan α β) p).const_smul α).deriv
    simp only [LinearMap.comp_apply, expPartialX, expPartialY, LinearMap.coe_mk, AddHom.coe_mk,
      partialX_expMode, partialY_expMode, h1, h2, Pi.smul_apply, smul_eq_mul]
    ring
  | zero =>
    simp [expPartialX, expPartialY, partialX, partialY]
  | add g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    have h1 := ih₁ p hg₁
    have h2 := ih₂ p hg₂
    have hx₁ : partialX (g₁ + g₂) = partialX g₁ + partialX g₂ := by
      funext q
      exact ((expSpan_hasDerivAt_fst hg₁ q).add (expSpan_hasDerivAt_fst hg₂ q)).deriv
    have hy₁ : partialY (g₁ + g₂) = partialY g₁ + partialY g₂ := by
      funext q
      exact ((expSpan_hasDerivAt_snd hg₁ q).add (expSpan_hasDerivAt_snd hg₂ q)).deriv
    have hxy : partialX (partialY (g₁ + g₂)) p =
        partialX (partialY g₁) p + partialX (partialY g₂) p := by
      rw [hy₁]
      exact ((expSpan_hasDerivAt_fst (partialY_mem_expSpan hg₁) p).add
        (expSpan_hasDerivAt_fst (partialY_mem_expSpan hg₂) p)).deriv
    have hyx : partialY (partialX (g₁ + g₂)) p =
        partialY (partialX g₁) p + partialY (partialX g₂) p := by
      rw [hx₁]
      exact ((expSpan_hasDerivAt_snd (partialX_mem_expSpan hg₁) p).add
        (expSpan_hasDerivAt_snd (partialX_mem_expSpan hg₂) p)).deriv
    dsimp only [LinearMap.comp_apply, expPartialX, expPartialY,
      LinearMap.coe_mk, AddHom.coe_mk] at h1 h2 ⊢
    linarith
  | smul c g hg ih =>
    have h1 := ih p hg
    have hx₁ : partialX (c • g) = c • partialX g := by
      funext q
      exact ((expSpan_hasDerivAt_fst hg q).const_smul c).deriv
    have hy₁ : partialY (c • g) = c • partialY g := by
      funext q
      exact ((expSpan_hasDerivAt_snd hg q).const_smul c).deriv
    have hxy : partialX (partialY (c • g)) p = c * partialX (partialY g) p := by
      rw [hy₁]
      exact ((expSpan_hasDerivAt_fst (partialY_mem_expSpan hg) p).const_smul c).deriv
    have hyx : partialY (partialX (c • g)) p = c * partialY (partialX g) p := by
      rw [hx₁]
      exact ((expSpan_hasDerivAt_snd (partialX_mem_expSpan hg) p).const_smul c).deriv
    dsimp only [LinearMap.comp_apply, expPartialX, expPartialY,
      LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
    rw [hxy, hyx, h1]

/-! ### Part 2: Repaired Banach-space realization & joint non-vacuity witness for Theorem 2.4(a) -/

/-- Decay-rate index set `ℝ≥0 × [0, 1]` corresponding to decaying exponential modes
`e^{-α x - β y}` with `α ≥ 0` and bounded vertical decay rate `β ∈ [0, 1]`. -/
abbrev RateIndex : Type :=
  ℝ≥0 × Set.Icc (0 : ℝ) 1

/-- The real Banach space `ℓ¹(ℝ≥0 × [0, 1]; ℝ)` completing the decaying exponential span. -/
abbrev RateSpace : Type :=
  lp (fun _ : RateIndex => ℝ) 1

private theorem norm_rateSpace_eq_tsum (f : RateSpace) :
    ‖f‖ = ∑' i : RateIndex, ‖f i‖ := by
  have h := lp.norm_rpow_eq_tsum (p := (1 : ℝ≥0∞)) (by norm_num) f
  simpa using h

private theorem summable_norm_rateSpace (f : RateSpace) :
    Summable (fun i : RateIndex => ‖f i‖) := by
  have h := f.property.summable (p := (1 : ℝ≥0∞)) (by norm_num)
  simpa using h

private theorem rateSpace_le_norm_of_pointwise {f g : RateSpace}
    (hpt : ∀ i : RateIndex, ‖f i‖ ≤ ‖g i‖) : ‖f‖ ≤ ‖g‖ := by
  rw [norm_rateSpace_eq_tsum f, norm_rateSpace_eq_tsum g]
  exact (summable_norm_rateSpace f).tsum_le_tsum hpt (summable_norm_rateSpace g)

/-- The bounded dissipative operator `(A₂ f) (α, β) = -β f (α, β)` on `RateSpace`. -/
def rateOp₂ : RateSpace →L[ℝ] RateSpace :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun i => -(i.2 : ℝ) * f i,
          f.property.mono' fun i => by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg i.2.2.1]
            exact mul_le_of_le_one_left (abs_nonneg _) i.2.2.2⟩
      map_add' := fun f g => by
        ext i
        change -(i.2 : ℝ) * (f i + g i) = -(i.2 : ℝ) * f i + -(i.2 : ℝ) * g i
        ring
      map_smul' := fun c f => by
        ext i
        simp [mul_left_comm] }
    1
    (fun f => by
      rw [one_mul]
      refine rateSpace_le_norm_of_pointwise fun i => ?_
      change ‖-(i.2 : ℝ) * f i‖ ≤ ‖f i‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg i.2.2.1]
      exact mul_le_of_le_one_left (abs_nonneg _) i.2.2.2)

/-- Pointwise evaluation of `rateOp₂ f`. -/
@[simp]
theorem rateOp₂_apply (f : RateSpace) (i : RateIndex) :
    rateOp₂ f i = -(i.2 : ℝ) * f i := by
  rw [rateOp₂]
  rfl

/-- `rateOp₂` is dissipative on `RateSpace`. -/
theorem isDissipative_rateOp₂ :
    IsDissipative ((rateOp₂ : RateSpace →ₗ[ℝ] RateSpace).toPMap ⊤) := by
  rw [isDissipative_toPMap_top_iff]
  intro lambda f hlam
  have h1 : ‖lambda • f‖ ≤ ‖lambda • f - rateOp₂ f‖ := by
    refine rateSpace_le_norm_of_pointwise fun i => ?_
    simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      rateOp₂_apply, Real.norm_eq_abs]
    have hcoeff : lambda ≤ lambda + (i.2 : ℝ) := by linarith [i.2.2.1]
    have hnonneg : 0 ≤ lambda + (i.2 : ℝ) := by linarith [i.2.2.1]
    calc
      |lambda * f i| = lambda * |f i| := by rw [abs_mul, abs_of_pos hlam]
      _ ≤ (lambda + (i.2 : ℝ)) * |f i| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ = |(lambda + (i.2 : ℝ)) * f i| := by rw [abs_mul, abs_of_nonneg hnonneg]
      _ = |lambda * f i - -(i.2 : ℝ) * f i| := by ring_nf
  rwa [norm_smul, Real.norm_of_nonneg hlam.le] at h1

/-- `I - rateOp₂` is surjective onto `RateSpace`. -/
theorem surjective_one_sub_rateOp₂ :
    Function.Surjective fun f : RateSpace => (1 : ℝ) • f - rateOp₂ f := by
  intro g
  refine ⟨⟨fun i => (1 + (i.2 : ℝ))⁻¹ * g i,
    g.property.mono' fun i => by
      have hpos : 0 < 1 + (i.2 : ℝ) := by linarith [i.2.2.1]
      have hle : (1 + (i.2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [i.2.2.1])
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      exact mul_le_of_le_one_left (abs_nonneg _) hle⟩, ?_⟩
  ext i
  have hne : 1 + (i.2 : ℝ) ≠ 0 := by linarith [i.2.2.1]
  simp only [one_smul, lp.coeFn_sub, Pi.sub_apply, rateOp₂_apply]
  change (1 + (i.2 : ℝ))⁻¹ * g i - -(i.2 : ℝ) * ((1 + (i.2 : ℝ))⁻¹ * g i) = g i
  field_simp [hne]
  ring

/-- The domain of the unbounded partial differentiation operator `(A₁ f) (α, β) = -α f (α, β)` on
`RateSpace`, consisting of sequences `f` with `(-α f (α, β)) ∈ ℓ¹`. -/
@[expose] def rateOp₁Domain : Submodule ℝ RateSpace where
  carrier := {f : RateSpace | Memℓp (fun i : RateIndex => -(i.1 : ℝ) * f i) 1}
  zero_mem' := by
    have hz : (fun i : RateIndex => -(i.1 : ℝ) * (0 : RateSpace) i) = 0 := by
      funext i
      simp
    rw [Set.mem_ofPred_eq, hz]
    exact zero_memℓp
  add_mem' {f g} hf hg := by
    have hfun : (fun i : RateIndex => -(i.1 : ℝ) * (f + g) i) =
        (fun i : RateIndex => -(i.1 : ℝ) * f i) + (fun i : RateIndex => -(i.1 : ℝ) * g i) := by
      funext i
      simp [mul_add]
    rw [Set.mem_ofPred_eq, hfun]
    exact hf.add hg
  smul_mem' c {f} hf := by
    have hfun : (fun i : RateIndex => -(i.1 : ℝ) * (c • f) i) =
        c • (fun i : RateIndex => -(i.1 : ℝ) * f i) := by
      funext i
      simp [mul_left_comm]
    rw [Set.mem_ofPred_eq, hfun]
    exact hf.const_smul c

/-- The unbounded dissipative operator `(A₁ f) (α, β) = -α f (α, β)` on `RateSpace`. -/
@[expose] def rateOp₁ : RateSpace →ₗ.[ℝ] RateSpace where
  domain := rateOp₁Domain
  toFun :=
    { toFun := fun f => ⟨fun i => -(i.1 : ℝ) * (f : RateSpace) i, f.2⟩
      map_add' := fun f g => by
        ext i
        change -(i.1 : ℝ) * ((f : RateSpace) i + (g : RateSpace) i) =
          -(i.1 : ℝ) * (f : RateSpace) i + -(i.1 : ℝ) * (g : RateSpace) i
        ring
      map_smul' := fun c f => by
        ext i
        simp [mul_left_comm] }

/-- Pointwise evaluation of `rateOp₁ f`. -/
@[simp]
theorem rateOp₁_apply (f : rateOp₁.domain) (i : RateIndex) :
    rateOp₁ f i = -(i.1 : ℝ) * (f : RateSpace) i :=
  rfl

/-- `rateOp₁` is densely defined in `RateSpace` (approximated by finitely-supported truncations). -/
theorem dense_domain_rateOp₁ : Dense (rateOp₁.domain : Set RateSpace) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hsum := summable_norm_rateSpace f
  have hhas : Tendsto (fun s : Finset RateIndex => ∑ i ∈ s, ‖f i‖) atTop
      (𝓝 (∑' i : RateIndex, ‖f i‖)) := by
    simpa [HasSum, SummationFilter.unconditional_filter] using hsum.hasSum
  have htend := Metric.tendsto_nhds.mp hhas ε hε
  rw [Filter.eventually_atTop] at htend
  obtain ⟨s, hs⟩ := htend
  have hs_le : ∑ i ∈ s, ‖f i‖ ≤ ∑' i : RateIndex, ‖f i‖ :=
    hsum.sum_le_tsum s (fun _ _ => norm_nonneg _)
  have hdiff : ∑' i : RateIndex, ‖f i‖ - ∑ i ∈ s, ‖f i‖ < ε := by
    have hdist := hs s le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_le), neg_sub] at hdist
    exact hdist
  let g : RateSpace :=
    ⟨fun i => if i ∈ s then f i else 0,
      f.property.mono' fun i => by
        by_cases hi : i ∈ s <;> simp [hi]⟩
  have hg_dom : g ∈ rateOp₁.domain := by
    change Memℓp (fun i : RateIndex => -(i.1 : ℝ) * g i) 1
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine summable_of_ne_finset_zero (s := s) fun i hi => ?_
    simp [g, hi]
  refine ⟨g, ?_, hg_dom⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, norm_rateSpace_eq_tsum (f - g)]
  have hcompl := (summable_norm_rateSpace (f - g)).sum_add_tsum_compl (s := s)
  have hsum_s : ∑ i ∈ s, ‖(f - g) i‖ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    change ‖f i - (if i ∈ s then f i else 0)‖ = 0
    simp [hi]
  have hcompl_f := hsum.sum_add_tsum_compl (s := s)
  have htsum_eq : (∑' x : ((s : Set RateIndex)ᶜ : Set RateIndex), ‖(f - g) x‖) =
      ∑' x : ((s : Set RateIndex)ᶜ : Set RateIndex), ‖f x‖ := by
    congr 1
    funext x
    have hx : x.1 ∉ s := x.2
    change ‖f x.1 - (if x.1 ∈ s then f x.1 else 0)‖ = ‖f x.1‖
    simp [hx]
  rw [← hcompl, hsum_s, zero_add, htsum_eq]
  linarith

/-- `rateOp₁` is dissipative on `RateSpace`. -/
theorem isDissipative_rateOp₁ : IsDissipative rateOp₁ := by
  rw [isDissipative_iff]
  intro lambda hlam f
  have h1 : ‖lambda • (f : RateSpace)‖ ≤ ‖lambda • (f : RateSpace) - rateOp₁ f‖ := by
    refine rateSpace_le_norm_of_pointwise fun i => ?_
    simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      rateOp₁_apply, Real.norm_eq_abs]
    have hcoeff : lambda ≤ lambda + (i.1 : ℝ) := by linarith [i.1.coe_nonneg]
    have hnonneg : 0 ≤ lambda + (i.1 : ℝ) := by linarith [i.1.coe_nonneg]
    calc
      |lambda * (f : RateSpace) i| = lambda * |(f : RateSpace) i| := by
        rw [abs_mul, abs_of_pos hlam]
      _ ≤ (lambda + (i.1 : ℝ)) * |(f : RateSpace) i| :=
        mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ = |(lambda + (i.1 : ℝ)) * (f : RateSpace) i| := by
        rw [abs_mul, abs_of_nonneg hnonneg]
      _ = |lambda * (f : RateSpace) i - -(i.1 : ℝ) * (f : RateSpace) i| := by ring_nf
  rwa [norm_smul, Real.norm_of_nonneg hlam.le] at h1

/-- `I - rateOp₁` maps `D(rateOp₁)` onto `RateSpace`. -/
theorem surjective_one_sub_rateOp₁ :
    Function.Surjective fun f : rateOp₁.domain => (1 : ℝ) • (f : RateSpace) - rateOp₁ f := by
  intro g
  let f : RateSpace :=
    ⟨fun i => (1 + (i.1 : ℝ))⁻¹ * g i,
      g.property.mono' fun i => by
        have hpos : 0 < 1 + (i.1 : ℝ) := by linarith [i.1.coe_nonneg]
        have hle : (1 + (i.1 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [i.1.coe_nonneg])
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        exact mul_le_of_le_one_left (abs_nonneg _) hle⟩
  have hf_dom : f ∈ rateOp₁.domain := by
    change Memℓp (fun i : RateIndex => -(i.1 : ℝ) * f i) 1
    refine g.property.mono' fun i => ?_
    have hpos : 0 < 1 + (i.1 : ℝ) := by linarith [i.1.coe_nonneg]
    have hratio : (i.1 : ℝ) * (1 + (i.1 : ℝ))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpos]
      linarith
    have hfi : f i = (1 + (i.1 : ℝ))⁻¹ * g i := rfl
    rw [hfi, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc, neg_mul, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg i.1.coe_nonneg (inv_nonneg.mpr hpos.le))]
    exact mul_le_of_le_one_left (abs_nonneg _) hratio
  refine ⟨⟨f, hf_dom⟩, ?_⟩
  ext i
  have hne : 1 + (i.1 : ℝ) ≠ 0 := by linarith [i.1.coe_nonneg]
  simp only [one_smul, lp.coeFn_sub, Pi.sub_apply, rateOp₁_apply]
  have hfi : f i = (1 + (i.1 : ℝ))⁻¹ * g i := rfl
  rw [hfi]
  field_simp [hne]
  ring

/-- `rateOp₂` commutes with `rateOp₁` on `D(rateOp₁)` (`rateOp₁.Intertwines rateOp₁ rateOp₂`). -/
theorem rateOp₁_intertwines_rateOp₂ : rateOp₁.Intertwines rateOp₁ rateOp₂ := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · change Memℓp (fun i : RateIndex => -(i.1 : ℝ) * rateOp₂ (f : RateSpace) i) 1
    refine f.2.mono' fun i => ?_
    rw [rateOp₂_apply]
    have heq : -(i.1 : ℝ) * (-(i.2 : ℝ) * (f : RateSpace) i) =
        -((i.2 : ℝ) * (-(i.1 : ℝ) * (f : RateSpace) i)) := by ring
    rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg i.2.2.1]
    exact mul_le_of_le_one_left (abs_nonneg _) i.2.2.2
  · ext i
    simp only [rateOp₂_apply, rateOp₁_apply]
    ring

/-- The standard basis vectors at decay rates `(n, 0)` in `RateSpace` are linearly independent for
all `n : ℕ`, witnessing that `RateSpace` is infinite-dimensional. -/
theorem rateSpace_linearIndependent_nat :
    LinearIndependent ℝ (fun n : ℕ =>
      lp.single (E := fun _ : RateIndex => ℝ) 1
        ((n : ℝ≥0), ⟨0, le_rfl, zero_le_one⟩) (1 : ℝ)) := by
  rw [linearIndependent_iff']
  intro s c hc n hn
  have heval := congrArg (fun f : RateSpace => f ((n : ℝ≥0), ⟨0, le_rfl, zero_le_one⟩)) hc
  simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_zero, Pi.zero_apply] at heval
  have hsum :
      ∑ k ∈ s, c k * lp.single (E := fun _ : RateIndex => ℝ) 1
        ((k : ℝ≥0), ⟨0, le_rfl, zero_le_one⟩) (1 : ℝ) ((n : ℝ≥0), ⟨0, le_rfl, zero_le_one⟩) =
      c n := by
    rw [Finset.sum_eq_single n]
    · simp [lp.single_apply]
    · intro k _ hkn
      simp [lp.single_apply, hkn.symm]
    · intro hnot
      exact False.elim (hnot hn)
  linarith

/-- **Joint non-vacuity witness for Theorem 2.4(a)**: On the infinite-dimensional real Banach
space `RateSpace = ℓ¹(ℝ≥0 × [0, 1]; ℝ)`, the operators `rateOp₁` and `rateOp₂` jointly satisfy
every hypothesis of Theorem 2.4(a) and generate a genuine two-parameter $C_0$-semigroup of
contractions. -/
theorem theorem2_4_joint_nonvacuity :
    Dense (rateOp₁.domain : Set RateSpace) ∧
      IsDissipative rateOp₁ ∧
      IsDissipative ((rateOp₂ : RateSpace →ₗ[ℝ] RateSpace).toPMap ⊤) ∧
      (∃ lambda₁ : ℝ, 0 < lambda₁ ∧
        Function.Surjective fun x : rateOp₁.domain => lambda₁ • (x : RateSpace) - rateOp₁ x) ∧
      (∃ lambda₂ : ℝ, 0 < lambda₂ ∧
        Function.Surjective fun x : RateSpace => lambda₂ • x - rateOp₂ x) ∧
      rateOp₁.Intertwines rateOp₁ rateOp₂ ∧
      ∃ W : TwoParameterContractionSemigroup RateSpace,
        W.toTwoParameterC0Semigroup.IsGeneratorOf
          rateOp₁ ((rateOp₂ : RateSpace →ₗ[ℝ] RateSpace).toPMap ⊤) := by
  refine ⟨dense_domain_rateOp₁, isDissipative_rateOp₁, isDissipative_rateOp₂,
    ⟨1, one_pos, surjective_one_sub_rateOp₁⟩, ⟨1, one_pos, surjective_one_sub_rateOp₂⟩,
    rateOp₁_intertwines_rateOp₂,
    twoParameterLumerPhillips_of_dissipative dense_domain_rateOp₁ isDissipative_rateOp₁
      isDissipative_rateOp₂ ⟨1, one_pos, surjective_one_sub_rateOp₁⟩
      ⟨1, one_pos, surjective_one_sub_rateOp₂⟩ rateOp₁_intertwines_rateOp₂⟩

/-- The complex Banach space `ℓ¹(ℝ≥0 × [0, 1]; ℂ)` completing the decaying exponential span over
`ℂ`. -/
abbrev RateSpaceComplex : Type :=
  lp (fun _ : RateIndex => ℂ) 1

private theorem norm_rateSpaceComplex_eq_tsum (f : RateSpaceComplex) :
    ‖f‖ = ∑' i : RateIndex, ‖f i‖ := by
  have h := lp.norm_rpow_eq_tsum (p := (1 : ℝ≥0∞)) (by norm_num) f
  simpa using h

private theorem summable_norm_rateSpaceComplex (f : RateSpaceComplex) :
    Summable (fun i : RateIndex => ‖f i‖) := by
  have h := f.property.summable (p := (1 : ℝ≥0∞)) (by norm_num)
  simpa using h

private theorem rateSpaceComplex_le_norm_of_pointwise {f g : RateSpaceComplex}
    (hpt : ∀ i : RateIndex, ‖f i‖ ≤ ‖g i‖) : ‖f‖ ≤ ‖g‖ := by
  rw [norm_rateSpaceComplex_eq_tsum f, norm_rateSpaceComplex_eq_tsum g]
  exact (summable_norm_rateSpaceComplex f).tsum_le_tsum hpt (summable_norm_rateSpaceComplex g)

/-- The bounded complex dissipative operator `(A₂ f) (α, β) = -β f (α, β)` on
`RateSpaceComplex`. -/
def rateOpComplex₂ : RateSpaceComplex →L[ℂ] RateSpaceComplex :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun i => ((-(i.2 : ℝ) : ℝ) : ℂ) * f i,
          f.property.mono' fun i => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg i.2.2.1]
            exact mul_le_of_le_one_left (norm_nonneg _) i.2.2.2⟩
      map_add' := fun f g => by
        ext i
        change ((-(i.2 : ℝ) : ℝ) : ℂ) * (f i + g i) =
          ((-(i.2 : ℝ) : ℝ) : ℂ) * f i + ((-(i.2 : ℝ) : ℝ) : ℂ) * g i
        ring
      map_smul' := fun c f => by
        ext i
        simp [mul_left_comm] }
    1
    (fun f => by
      rw [one_mul]
      refine rateSpaceComplex_le_norm_of_pointwise fun i => ?_
      change ‖((-(i.2 : ℝ) : ℝ) : ℂ) * f i‖ ≤ ‖f i‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg i.2.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) i.2.2.2)

/-- Pointwise evaluation of `rateOpComplex₂ f`. -/
@[simp]
theorem rateOpComplex₂_apply (f : RateSpaceComplex) (i : RateIndex) :
    rateOpComplex₂ f i = ((-(i.2 : ℝ) : ℝ) : ℂ) * f i := by
  rw [rateOpComplex₂]
  rfl

/-- `rateOpComplex₂` is complex dissipative on `RateSpaceComplex`. -/
theorem isComplexDissipative_rateOpComplex₂ :
    IsComplexDissipative ((rateOpComplex₂ : RateSpaceComplex →ₗ[ℂ] RateSpaceComplex).toPMap ⊤) := by
  rw [isDissipative_toPMap_top_complex_iff]
  intro lambda f hlam
  have h1 : ‖(lambda : ℂ) • f‖ ≤ ‖(lambda : ℂ) • f - rateOpComplex₂ f‖ := by
    refine rateSpaceComplex_le_norm_of_pointwise fun i => ?_
    simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      rateOpComplex₂_apply]
    have hcoeff : lambda ≤ lambda + (i.2 : ℝ) := by linarith [i.2.2.1]
    have hnonneg : 0 ≤ lambda + (i.2 : ℝ) := by linarith [i.2.2.1]
    calc
      ‖(lambda : ℂ) * f i‖ = lambda * ‖f i‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      _ ≤ (lambda + (i.2 : ℝ)) * ‖f i‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = ‖(((lambda + (i.2 : ℝ) : ℝ) : ℂ) * f i)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ = ‖(lambda : ℂ) * f i - ((-(i.2 : ℝ) : ℝ) : ℂ) * f i‖ := by
        push_cast
        ring_nf
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le] at h1

/-- `I - rateOpComplex₂` is surjective onto `RateSpaceComplex`. -/
theorem surjective_one_sub_rateOpComplex₂ :
    Function.Surjective fun f : RateSpaceComplex => (1 : ℂ) • f - rateOpComplex₂ f := by
  intro g
  refine ⟨⟨fun i => (((1 + (i.2 : ℝ))⁻¹ : ℝ) : ℂ) * g i,
    g.property.mono' fun i => by
      have hpos : 0 < 1 + (i.2 : ℝ) := by linarith [i.2.2.1]
      have hle : (1 + (i.2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [i.2.2.1])
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) hle⟩, ?_⟩
  ext i
  have hne : (1 + (i.2 : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [i.2.2.1]
  simp only [one_smul, lp.coeFn_sub, Pi.sub_apply, rateOpComplex₂_apply]
  change (((1 + (i.2 : ℝ))⁻¹ : ℝ) : ℂ) * g i -
      ((-(i.2 : ℝ) : ℝ) : ℂ) * ((((1 + (i.2 : ℝ))⁻¹ : ℝ) : ℂ) * g i) = g i
  push_cast
  field_simp [hne]
  ring

/-- The domain of the unbounded complex partial differentiation operator
`(A₁ f) (α, β) = -α f (α, β)` on `RateSpaceComplex`. -/
@[expose] def rateOpComplex₁Domain : Submodule ℂ RateSpaceComplex where
  carrier := {f : RateSpaceComplex | Memℓp (fun i : RateIndex => ((-(i.1 : ℝ) : ℝ) : ℂ) * f i) 1}
  zero_mem' := by
    have hz : (fun i : RateIndex => ((-(i.1 : ℝ) : ℝ) : ℂ) * (0 : RateSpaceComplex) i) = 0 := by
      funext i
      simp
    rw [Set.mem_ofPred_eq, hz]
    exact zero_memℓp
  add_mem' {f g} hf hg := by
    have hfun : (fun i : RateIndex => ((-(i.1 : ℝ) : ℝ) : ℂ) * (f + g) i) =
        (fun i : RateIndex => ((-(i.1 : ℝ) : ℝ) : ℂ) * f i) +
          (fun i : RateIndex => ((-(i.1 : ℝ) : ℝ) : ℂ) * g i) := by
      funext i
      simp [mul_add]
    rw [Set.mem_ofPred_eq, hfun]
    exact hf.add hg
  smul_mem' c {f} hf := by
    have hfun : (fun i : RateIndex => ((-(i.1 : ℝ) : ℝ) : ℂ) * (c • f) i) =
        c • (fun i : RateIndex => ((-(i.1 : ℝ) : ℝ) : ℂ) * f i) := by
      funext i
      simp [mul_left_comm]
    rw [Set.mem_ofPred_eq, hfun]
    exact hf.const_smul c

/-- The unbounded complex dissipative operator `(A₁ f) (α, β) = -α f (α, β)` on
`RateSpaceComplex`. -/
@[expose] def rateOpComplex₁ : RateSpaceComplex →ₗ.[ℂ] RateSpaceComplex where
  domain := rateOpComplex₁Domain
  toFun :=
    { toFun := fun f => ⟨fun i => ((-(i.1 : ℝ) : ℝ) : ℂ) * (f : RateSpaceComplex) i, f.2⟩
      map_add' := fun f g => by
        ext i
        change ((-(i.1 : ℝ) : ℝ) : ℂ) * ((f : RateSpaceComplex) i + (g : RateSpaceComplex) i) =
          ((-(i.1 : ℝ) : ℝ) : ℂ) * (f : RateSpaceComplex) i +
            ((-(i.1 : ℝ) : ℝ) : ℂ) * (g : RateSpaceComplex) i
        ring
      map_smul' := fun c f => by
        ext i
        simp [mul_left_comm] }

/-- Pointwise evaluation of `rateOpComplex₁ f`. -/
@[simp]
theorem rateOpComplex₁_apply (f : rateOpComplex₁.domain) (i : RateIndex) :
    rateOpComplex₁ f i = ((-(i.1 : ℝ) : ℝ) : ℂ) * (f : RateSpaceComplex) i :=
  rfl

/-- `rateOpComplex₁` is densely defined in `RateSpaceComplex`. -/
theorem dense_domain_rateOpComplex₁ : Dense (rateOpComplex₁.domain : Set RateSpaceComplex) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hsum := summable_norm_rateSpaceComplex f
  have hhas : Tendsto (fun s : Finset RateIndex => ∑ i ∈ s, ‖f i‖) atTop
      (𝓝 (∑' i : RateIndex, ‖f i‖)) := by
    simpa [HasSum, SummationFilter.unconditional_filter] using hsum.hasSum
  have htend := Metric.tendsto_nhds.mp hhas ε hε
  rw [Filter.eventually_atTop] at htend
  obtain ⟨s, hs⟩ := htend
  have hs_le : ∑ i ∈ s, ‖f i‖ ≤ ∑' i : RateIndex, ‖f i‖ :=
    hsum.sum_le_tsum s (fun _ _ => norm_nonneg _)
  have hdiff : ∑' i : RateIndex, ‖f i‖ - ∑ i ∈ s, ‖f i‖ < ε := by
    have hdist := hs s le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_le), neg_sub] at hdist
    exact hdist
  let g : RateSpaceComplex :=
    ⟨fun i => if i ∈ s then f i else 0,
      f.property.mono' fun i => by
        by_cases hi : i ∈ s <;> simp [hi]⟩
  have hg_dom : g ∈ rateOpComplex₁.domain := by
    change Memℓp (fun i : RateIndex => ((-(i.1 : ℝ) : ℝ) : ℂ) * g i) 1
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine summable_of_ne_finset_zero (s := s) fun i hi => ?_
    simp [g, hi]
  refine ⟨g, ?_, hg_dom⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, norm_rateSpaceComplex_eq_tsum (f - g)]
  have hcompl := (summable_norm_rateSpaceComplex (f - g)).sum_add_tsum_compl (s := s)
  have hsum_s : ∑ i ∈ s, ‖(f - g) i‖ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    change ‖f i - (if i ∈ s then f i else 0)‖ = 0
    simp [hi]
  have hcompl_f := hsum.sum_add_tsum_compl (s := s)
  have htsum_eq : (∑' x : ((s : Set RateIndex)ᶜ : Set RateIndex), ‖(f - g) x‖) =
      ∑' x : ((s : Set RateIndex)ᶜ : Set RateIndex), ‖f x‖ := by
    congr 1
    funext x
    have hx : x.1 ∉ s := x.2
    change ‖f x.1 - (if x.1 ∈ s then f x.1 else 0)‖ = ‖f x.1‖
    simp [hx]
  rw [← hcompl, hsum_s, zero_add, htsum_eq]
  linarith

/-- `rateOpComplex₁` is complex dissipative on `RateSpaceComplex`. -/
theorem isComplexDissipative_rateOpComplex₁ : IsComplexDissipative rateOpComplex₁ := by
  rw [isComplexDissipative_iff, dissipative_iff_norm_le_complex]
  intro f lambda hlam
  have h1 : ‖(lambda : ℂ) • (f : RateSpaceComplex)‖ ≤
      ‖(lambda : ℂ) • (f : RateSpaceComplex) - rateOpComplex₁ f‖ := by
    refine rateSpaceComplex_le_norm_of_pointwise fun i => ?_
    simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      rateOpComplex₁_apply]
    have hcoeff : lambda ≤ lambda + (i.1 : ℝ) := by linarith [i.1.coe_nonneg]
    have hnonneg : 0 ≤ lambda + (i.1 : ℝ) := by linarith [i.1.coe_nonneg]
    calc
      ‖(lambda : ℂ) * (f : RateSpaceComplex) i‖ = lambda * ‖(f : RateSpaceComplex) i‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      _ ≤ (lambda + (i.1 : ℝ)) * ‖(f : RateSpaceComplex) i‖ :=
        mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = ‖(((lambda + (i.1 : ℝ) : ℝ) : ℂ) * (f : RateSpaceComplex) i)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ = ‖(lambda : ℂ) * (f : RateSpaceComplex) i -
          ((-(i.1 : ℝ) : ℝ) : ℂ) * (f : RateSpaceComplex) i‖ := by
        push_cast
        ring_nf
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le] at h1

/-- `I - rateOpComplex₁` maps `D(rateOpComplex₁)` onto `RateSpaceComplex`. -/
theorem surjective_one_sub_rateOpComplex₁ :
    Function.Surjective fun f : rateOpComplex₁.domain =>
      (1 : ℂ) • (f : RateSpaceComplex) - rateOpComplex₁ f := by
  intro g
  let f : RateSpaceComplex :=
    ⟨fun i => (((1 + (i.1 : ℝ))⁻¹ : ℝ) : ℂ) * g i,
      g.property.mono' fun i => by
        have hpos : 0 < 1 + (i.1 : ℝ) := by linarith [i.1.coe_nonneg]
        have hle : (1 + (i.1 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [i.1.coe_nonneg])
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        exact mul_le_of_le_one_left (norm_nonneg _) hle⟩
  have hf_dom : f ∈ rateOpComplex₁.domain := by
    change Memℓp (fun i : RateIndex => ((-(i.1 : ℝ) : ℝ) : ℂ) * f i) 1
    refine g.property.mono' fun i => ?_
    have hpos : 0 < 1 + (i.1 : ℝ) := by linarith [i.1.coe_nonneg]
    have hratio : (i.1 : ℝ) * (1 + (i.1 : ℝ))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpos]
      linarith
    have hfi : f i = (((1 + (i.1 : ℝ))⁻¹ : ℝ) : ℂ) * g i := rfl
    rw [hfi, ← mul_assoc]
    have hreal : ((-(i.1 : ℝ) : ℝ) : ℂ) * (((1 + (i.1 : ℝ))⁻¹ : ℝ) : ℂ) =
        (((-(i.1 : ℝ) * (1 + (i.1 : ℝ))⁻¹ : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hreal, norm_mul, Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg i.1.coe_nonneg (inv_nonneg.mpr hpos.le))]
    exact mul_le_of_le_one_left (norm_nonneg _) hratio
  refine ⟨⟨f, hf_dom⟩, ?_⟩
  ext i
  have hne : (1 + (i.1 : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [i.1.coe_nonneg]
  simp only [one_smul, lp.coeFn_sub, Pi.sub_apply, rateOpComplex₁_apply]
  have hfi : f i = (((1 + (i.1 : ℝ))⁻¹ : ℝ) : ℂ) * g i := rfl
  rw [hfi]
  push_cast
  field_simp [hne]
  ring

/-- `rateOpComplex₂` commutes with `rateOpComplex₁` on `D(rateOpComplex₁)`. -/
theorem rateOpComplex₁_intertwines_rateOpComplex₂ :
    rateOpComplex₁.Intertwines rateOpComplex₁ rateOpComplex₂ := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · change Memℓp (fun i : RateIndex =>
      ((-(i.1 : ℝ) : ℝ) : ℂ) * rateOpComplex₂ (f : RateSpaceComplex) i) 1
    refine f.2.mono' fun i => ?_
    rw [rateOpComplex₂_apply]
    have heq : ((-(i.1 : ℝ) : ℝ) : ℂ) * (((-(i.2 : ℝ) : ℝ) : ℂ) * (f : RateSpaceComplex) i) =
        ((-(i.2 : ℝ) : ℝ) : ℂ) * (((-(i.1 : ℝ) : ℝ) : ℂ) * (f : RateSpaceComplex) i) := by
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg i.2.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) i.2.2.2
  · ext i
    simp only [rateOpComplex₂_apply, rateOpComplex₁_apply]
    ring

/-- The standard basis vectors at decay rates `(n, 0)` in `RateSpaceComplex` are `ℂ`-linearly
independent for all `n : ℕ`, witnessing that `RateSpaceComplex` is infinite-dimensional. -/
theorem rateSpaceComplex_linearIndependent_nat :
    LinearIndependent ℂ (fun n : ℕ =>
      lp.single (E := fun _ : RateIndex => ℂ) 1
        ((n : ℝ≥0), ⟨0, le_rfl, zero_le_one⟩) (1 : ℂ)) := by
  rw [linearIndependent_iff']
  intro s c hc n hn
  have heval := congrArg
    (fun f : RateSpaceComplex => f ((n : ℝ≥0), ⟨0, le_rfl, zero_le_one⟩)) hc
  simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_zero, Pi.zero_apply] at heval
  have hsum :
      ∑ k ∈ s, c k * lp.single (E := fun _ : RateIndex => ℂ) 1
        ((k : ℝ≥0), ⟨0, le_rfl, zero_le_one⟩) (1 : ℂ) ((n : ℝ≥0), ⟨0, le_rfl, zero_le_one⟩) =
      c n := by
    rw [Finset.sum_eq_single n]
    · simp [lp.single_apply]
    · intro k _ hkn
      simp [lp.single_apply, hkn.symm]
    · intro hnot
      exact False.elim (hnot hn)
  rw [hsum] at heval
  exact heval

/-- **Joint non-vacuity witness for complex Theorem 2.4(a)**: On the infinite-dimensional complex
Banach space `RateSpaceComplex = ℓ¹(ℝ≥0 × [0, 1]; ℂ)`, the operators `rateOpComplex₁` and
`rateOpComplex₂` jointly satisfy every hypothesis of
`twoParameterLumerPhillips_of_dissipative_complex` and generate a genuine complex-linear
two-parameter $C_0$-semigroup of contractions. -/
theorem theorem2_4_joint_nonvacuity_complex :
    Dense (rateOpComplex₁.domain : Set RateSpaceComplex) ∧
      IsComplexDissipative rateOpComplex₁ ∧
      IsComplexDissipative
        ((rateOpComplex₂ : RateSpaceComplex →ₗ[ℂ] RateSpaceComplex).toPMap ⊤) ∧
      (∃ lambda₁ : ℝ, 0 < lambda₁ ∧
        Function.Surjective fun x : rateOpComplex₁.domain =>
          (lambda₁ : ℂ) • (x : RateSpaceComplex) - rateOpComplex₁ x) ∧
      (∃ lambda₂ : ℝ, 0 < lambda₂ ∧
        Function.Surjective fun x : RateSpaceComplex =>
          (lambda₂ : ℂ) • x - rateOpComplex₂ x) ∧
      rateOpComplex₁.Intertwines rateOpComplex₁ rateOpComplex₂ ∧
      ∃ W : TwoParameterContractionSemigroup RateSpaceComplex,
        W.toTwoParameterC0Semigroup.IsComplexGeneratorOf
          rateOpComplex₁ ((rateOpComplex₂ : RateSpaceComplex →ₗ[ℂ] RateSpaceComplex).toPMap ⊤) :=
  ⟨dense_domain_rateOpComplex₁, isComplexDissipative_rateOpComplex₁,
    isComplexDissipative_rateOpComplex₂, ⟨1, one_pos, surjective_one_sub_rateOpComplex₁⟩,
    ⟨1, one_pos, surjective_one_sub_rateOpComplex₂⟩, rateOpComplex₁_intertwines_rateOpComplex₂,
    twoParameterLumerPhillips_of_dissipative_complex dense_domain_rateOpComplex₁
      isComplexDissipative_rateOpComplex₁ isComplexDissipative_rateOpComplex₂
      ⟨1, one_pos, surjective_one_sub_rateOpComplex₁⟩
      ⟨1, one_pos, surjective_one_sub_rateOpComplex₂⟩ rateOpComplex₁_intertwines_rateOpComplex₂⟩

/-! ### Part 3: Counterexamples for source statement discrepancies -/

/-- The trivial identity two-parameter contraction $C_0$-semigroup `T(s, t) = id` on any real
normed space `X`. -/
def trivialTwoParameterContraction (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    TwoParameterContractionSemigroup X where
  toFun _ := ContinuousLinearMap.id ℝ X
  map_zero' := rfl
  map_add' _ _ _ _ := by simp
  continuous_apply' _ := continuous_const
  contracting' _ := ContinuousLinearMap.norm_id_le

/-- The trivial identity semigroup has infinitesimal generator `(0, 0)` on any normed space. -/
theorem trivialTwoParameterContraction_isGeneratorOf
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (trivialTwoParameterContraction X).toTwoParameterC0Semigroup.IsGeneratorOf
      ((0 : X →ₗ[ℝ] X).toPMap ⊤) ((0 : X →ₗ[ℝ] X).toPMap ⊤) := by
  rw [(trivialTwoParameterContraction X).toTwoParameterC0Semigroup.isGeneratorOf_iff]
  refine ⟨?_, ?_⟩
  · refine
      ((trivialTwoParameterContraction X).fstSemigroup.generator_eq_toPMap_top_of_forall_tendsto
        (0 : X →ₗ[ℝ] X) fun x => ?_).2
    have hconst : (fun t : ℝ => (1 / t) •
        ((trivialTwoParameterContraction X).fstSemigroup.realOperator t x - x)) =
        fun _ : ℝ => (0 : X) := by
      funext t
      rw [StronglyContinuousSemigroup.realOperator_def,
        TwoParameterC0Semigroup.fstSemigroup_apply]
      have hsub : (trivialTwoParameterContraction X).toTwoParameterC0Semigroup
          (t.toNNReal, 0) x - x = 0 := sub_self x
      rw [hsub, smul_zero]
    rw [hconst]
    simp
  · refine
      ((trivialTwoParameterContraction X).sndSemigroup.generator_eq_toPMap_top_of_forall_tendsto
        (0 : X →ₗ[ℝ] X) fun x => ?_).2
    have hconst : (fun t : ℝ => (1 / t) •
        ((trivialTwoParameterContraction X).sndSemigroup.realOperator t x - x)) =
        fun _ : ℝ => (0 : X) := by
      funext t
      rw [StronglyContinuousSemigroup.realOperator_def,
        TwoParameterC0Semigroup.sndSemigroup_apply]
      have hsub : (trivialTwoParameterContraction X).toTwoParameterC0Semigroup
          (0, t.toNNReal) x - x = 0 := sub_self x
      rw [hsub, smul_zero]
    rw [hconst]
    simp

/-- **Discrepancy 1 counterexample (closed-ray endpoint `λ = ω = 0`)**: On `X = ℝ`, the zero
operator `A = 0` generates the trivial contraction semigroup `trivialTwoParameterContraction ℝ`
with growth parameters `ω = ω' = 0` and `M₀ = 1`, yet `0 ∉ ρ(A)`. Thus the closed intervals
`[ω, ∞) ⊆ ρ(Aᵢ)` in Theorem 2.3 and `[0, ∞) ⊆ ρ(Aᵢ)` in the proof of Theorem 2.4 fail at the
left endpoint `λ = ω` (respectively `λ = 0`). -/
theorem zero_not_mem_resolventSet_zero :
    (0 : ℝ) ∉ LinearPMap.resolventSet ((0 : ℝ →ₗ[ℝ] ℝ).toPMap ⊤) := by
  rw [LinearPMap.mem_resolventSet_iff]
  rintro ⟨R, hR⟩
  have h1 := hR.smul_sub_apply (1 : ℝ)
  simp at h1

/-- On any complex Banach space `X`, `trivialTwoParameterContraction X` has complex infinitesimal
generator `(0, 0)`. -/
theorem trivialTwoParameterContraction_complex_isGeneratorOf
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    (trivialTwoParameterContraction X).toTwoParameterC0Semigroup.IsComplexGeneratorOf
      ((0 : X →ₗ[ℂ] X).toPMap ⊤) ((0 : X →ₗ[ℂ] X).toPMap ⊤) := by
  rw [(trivialTwoParameterContraction X).toTwoParameterC0Semigroup.isComplexGeneratorOf_iff]
  have h0 : ((0 : X →ₗ[ℂ] X).toPMap ⊤).restrictScalars ℝ = ((0 : X →ₗ[ℝ] X).toPMap ⊤) := by
    refine LinearPMap.ext (by ext x; simp [LinearPMap.restrictScalars_domain]) fun x _ _ => ?_
    simp [LinearPMap.restrictScalars_apply]
  rw [h0]
  exact trivialTwoParameterContraction_isGeneratorOf X

/-- **Discrepancy 1 counterexample (complex closed-ray endpoint `λ = ω = 0`)**: On `X = ℂ`,
the zero operator `A = 0` generates the trivial complex-linear contraction semigroup
`trivialTwoParameterContraction ℂ`, yet `(0 : ℂ) ∉ ρ(0)`. -/
theorem zero_not_mem_resolventSet_zero_complex :
    (0 : ℂ) ∉ LinearPMap.resolventSet ((0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) := by
  rw [LinearPMap.mem_resolventSet_iff]
  rintro ⟨R, hR⟩
  have h1 := hR.smul_sub_apply (1 : ℂ)
  simp at h1

/-- **Discrepancy 2 counterexample (exponential growth for `α > 0` in Example 2.5)**: For `α = 1`
and `β = 0`, the mode `f₀(x, y) = exp x` in `expSpan` satisfies `T(1, 0) f₀ = exp 1 • f₀` with
`1 < exp 1`. Consequently, under any homogeneous seminorm `normFn` on `expSpan` with
`0 < normFn f₀`, `normFn f₀ < normFn (T(1, 0) f₀)`, so `{T(s, t)}` is not a contraction semigroup
on the unrestricted span `expSpan`. -/
theorem expMode_growth_counterexample (normFn : expSpan → ℝ)
    (hhom : ∀ (c : ℝ) (f : expSpan), normFn (c • f) = |c| * normFn f) :
    let f₀ : expSpan := ⟨expMode 1 0, expMode_mem_expSpan 1 0⟩
    0 < normFn f₀ → normFn f₀ < normFn (expShift 1 0 f₀) := by
  intro f₀ hf₀
  have heq : expShift 1 0 f₀ = Real.exp 1 • f₀ := by
    ext p
    simp only [f₀, expShift_apply, expMode_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      ← Real.exp_add]
    congr 1
    ring
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  rw [heq, hhom, abs_of_pos (Real.exp_pos 1)]
  exact lt_mul_of_one_lt_left hf₀ hexp

end Papers.arxiv_1310_2668

end
