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

public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.GrowthBound
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Two-Parameter Semigroups, $C_0$-Semigroups, Growth Bounds, and Contractions

This module formalizes Section 1 (Preliminaries) of Rasoul Abazari, Assadollah Niknam, and
Mahmoud Hassani, *The Lumer--Phillips Theorem For Two--parameter $C_0$--semigroups*
(`arXiv:1310.2668v1`), building directly on `TauCeti.Semigroups.StronglyContinuousSemigroup` and
`TauCeti.Semigroups.ContractionSemigroup`.

## Main declarations

* `Papers.arxiv_1310_2668.TwoParameterSemigroup`: two-parameter semigroup of bounded linear
  operators $T : \mathbb{R}_+ \times \mathbb{R}_+ \to B(X)$ satisfying $T(0,0) = I$ and
  $T(s+s', t+t') = T(s,t) T(s',t')$, together with its factorization $T(s,t) = u(s) v(t)$ into
  commuting marginal semigroups $u(s) = T(s,0)$ and $v(t) = T(0,t)$.
* `Papers.arxiv_1310_2668.TwoParameterC0Semigroup`: strongly continuous two-parameter
  $C_0$-semigroup, its marginal one-parameter $C_0$-semigroups `fstSemigroup` and `sndSemigroup`,
  construction `ofCommuting` from commuting one-parameter $C_0$-semigroups, equivalence of
  joint strong/uniform continuity with marginal continuity, and infinitesimal generator pair
  `generatorPair` / `IsGeneratorOf`.
* `Papers.arxiv_1310_2668.TwoParameterSemigroup.IsComplexLinear`,
  `Papers.arxiv_1310_2668.TwoParameterSemigroup.complexLinearOperator`,
  `Papers.arxiv_1310_2668.TwoParameterC0Semigroup.IsComplexLinear`,
  `Papers.arxiv_1310_2668.TwoParameterC0Semigroup.ofComplex`,
  `Papers.arxiv_1310_2668.TwoParameterC0Semigroup.IsComplexGeneratorOf`, and
  `Papers.arxiv_1310_2668.TwoParameterContractionSemigroup.ofComplex`: complex-linear
  two-parameter semigroups and complex generator pairs on complex Banach spaces.
* `Papers.arxiv_1310_2668.TwoParameterSemigroup.HasGrowthBound`,
  `Papers.arxiv_1310_2668.oneParameter_exists_growthBound`,
  `Papers.arxiv_1310_2668.TwoParameterC0Semigroup.exists_growthBound`,
  `Papers.arxiv_1310_2668.TwoParameterSemigroup.IsUniformlyBounded`, and
  `Papers.arxiv_1310_2668.TwoParameterContractionSemigroup`: exponential growth bounds,
  uniformly bounded two-parameter semigroups, and two-parameter contraction $C_0$-semigroups.

## Source correspondence

* `main.tex` (Section 1, lines 55–99):
  - Definition 1.1 (lines 55–64) — `TwoParameterSemigroup`,
    `TwoParameterSemigroup.IsUniformlyContinuous`, `TwoParameterC0Semigroup`,
    `TwoParameterC0Semigroup.ofComplex`.
  - Marginal decomposition & continuity equivalence (lines 68–74) —
    `TwoParameterSemigroup.map_eq_comp_fst_snd`, `TwoParameterSemigroup.fst_snd_comm`,
    `TwoParameterC0Semigroup.fstSemigroup`, `TwoParameterC0Semigroup.sndSemigroup`,
    `TwoParameterC0Semigroup.ofCommuting`,
    `TwoParameterSemigroup.isStronglyContinuous_iff_fst_snd`,
    `TwoParameterSemigroup.isUniformlyContinuous_iff_fst_snd`,
    `TwoParameterC0Semigroup.generatorPair`, `TwoParameterC0Semigroup.IsGeneratorOf`,
    `TwoParameterC0Semigroup.IsComplexGeneratorOf`.
  - Theorem 1.1 (lines 76–79) — `oneParameter_exists_growthBound`.
  - Two-parameter growth estimate (lines 82–93) — `TwoParameterC0Semigroup.exists_growthBound`.
  - Definition 1.2 (lines 96–99) — `TwoParameterSemigroup.HasGrowthBound`,
    `TwoParameterSemigroup.IsUniformlyBounded`, `TwoParameterContractionSemigroup`,
    `TwoParameterContractionSemigroup.ofComplex`.

## Formalization notes

Following `TauCeti.Semigroups`, `TwoParameterSemigroup` acts by real continuous linear operators
on `[NormedSpace ℝ X]`, and on complex Banach spaces `[NormedSpace ℂ X]` complex linearity is
recorded via `IsComplexLinear` (yielding `complexLinearOperator : X →L[ℂ] X`) and
`IsComplexGeneratorOf`; `IsUniformlyContinuous` captures operator-norm continuity of
`(s, t) ↦ T (s, t)` (correcting the `T(s,t)x` typo in `main.tex` line 63). See `README.md`
(`## Formalization Notes`) for all formalization notes on `arXiv:1310.2668v1`.
-/

public section

noncomputable section

open scoped NNReal Topology
open TauCeti.Semigroups

namespace Papers.arxiv_1310_2668

/-! ### Two-parameter semigroups and marginal decomposition -/

section Real

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A two-parameter semigroup of bounded linear operators $T : \mathbb{R}_+ \times \mathbb{R}_+
\to B(X)$ satisfying $T(0, 0) = I$ and $T(s + s', t + t') = T(s, t) T(s', t')$. -/
structure TwoParameterSemigroup where
  /-- The bounded linear operator at parameter pair `(s, t) : ℝ≥0 × ℝ≥0`. -/
  toFun : ℝ≥0 × ℝ≥0 → X →L[ℝ] X
  /-- Identity at `(0, 0)`. -/
  map_zero' : toFun (0, 0) = ContinuousLinearMap.id ℝ X
  /-- Two-parameter semigroup law. -/
  map_add' : ∀ s s' t t' : ℝ≥0,
    toFun (s + s', t + t') = (toFun (s, t)).comp (toFun (s', t'))

variable {X}

namespace TwoParameterSemigroup

instance instFunLike : FunLike (TwoParameterSemigroup X) (ℝ≥0 × ℝ≥0) (X →L[ℝ] X) where
  coe := toFun
  coe_injective := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    congr

@[ext]
theorem ext {S T : TwoParameterSemigroup X} (h : ∀ p : ℝ≥0 × ℝ≥0, S p = T p) : S = T :=
  DFunLike.ext _ _ h

/-- Evaluation of `TwoParameterSemigroup` at `(0, 0)` is the identity operator. -/
@[simp]
theorem map_zero (T : TwoParameterSemigroup X) :
    T (0, 0) = ContinuousLinearMap.id ℝ X :=
  T.map_zero'

/-- Pointwise evaluation at `(0, 0)` fixes every vector. -/
theorem map_zero_apply (T : TwoParameterSemigroup X) (x : X) :
    T (0, 0) x = x := by
  rw [T.map_zero, ContinuousLinearMap.id_apply]

/-- Two-parameter semigroup law `T (s + s', t + t') = T (s, t) ∘ T (s', t')`. -/
@[simp]
theorem map_add (T : TwoParameterSemigroup X) (s s' t t' : ℝ≥0) :
    T (s + s', t + t') = (T (s, t)).comp (T (s', t')) :=
  T.map_add' s s' t t'

/-- Pointwise two-parameter semigroup law. -/
theorem map_add_apply (T : TwoParameterSemigroup X) (s s' t t' : ℝ≥0) (x : X) :
    T (s + s', t + t') x = T (s, t) (T (s', t') x) := by
  rw [T.map_add, ContinuousLinearMap.comp_apply]

/-- Factorization `T (s, t) = T (s, 0) ∘ T (0, t)` via `(s, t) = (s + 0, 0 + t)`. -/
theorem map_eq_comp_fst_snd (T : TwoParameterSemigroup X) (s t : ℝ≥0) :
    T (s, t) = (T (s, 0)).comp (T (0, t)) := by
  have h := T.map_add s 0 0 t
  rwa [add_zero, zero_add] at h

/-- Reverse factorization `T (s, t) = T (0, t) ∘ T (s, 0)` via `(s, t) = (0 + s, t + 0)`. -/
theorem map_eq_comp_snd_fst (T : TwoParameterSemigroup X) (s t : ℝ≥0) :
    T (s, t) = (T (0, t)).comp (T (s, 0)) := by
  have h := T.map_add 0 s t 0
  rwa [zero_add, add_zero] at h

/-- The marginal semigroups `s ↦ T (s, 0)` and `t ↦ T (0, t)` commute at all times. -/
theorem fst_snd_comm (T : TwoParameterSemigroup X) (s t : ℝ≥0) :
    (T (s, 0)).comp (T (0, t)) = (T (0, t)).comp (T (s, 0)) := by
  rw [← T.map_eq_comp_fst_snd, ← T.map_eq_comp_snd_fst]

/-- Pointwise commutation of the marginal semigroups `s ↦ T (s, 0)` and `t ↦ T (0, t)`. -/
theorem fst_snd_comm_apply (T : TwoParameterSemigroup X) (s t : ℝ≥0) (x : X) :
    T (s, 0) (T (0, t) x) = T (0, t) (T (s, 0) x) :=
  DFunLike.congr_fun (T.fst_snd_comm s t) x

/-- One-parameter semigroup law for the first marginal `s ↦ T (s, 0)`. -/
theorem fst_map_add (T : TwoParameterSemigroup X) (s s' : ℝ≥0) :
    T (s + s', 0) = (T (s, 0)).comp (T (s', 0)) := by
  have h := T.map_add s s' 0 0
  rwa [add_zero] at h

/-- One-parameter semigroup law for the second marginal `t ↦ T (0, t)`. -/
theorem snd_map_add (T : TwoParameterSemigroup X) (t t' : ℝ≥0) :
    T (0, t + t') = (T (0, t)).comp (T (0, t')) := by
  have h := T.map_add 0 0 t t'
  rwa [zero_add] at h

/-- Joint strong continuity of a two-parameter semigroup: `(s, t) ↦ T (s, t) x` is continuous
on `ℝ≥0 × ℝ≥0` for every `x ∈ X`. -/
def IsStronglyContinuous (T : TwoParameterSemigroup X) : Prop :=
  ∀ x : X, Continuous (fun p : ℝ≥0 × ℝ≥0 => T p x)

/-- Joint uniform (operator-norm) continuity of a two-parameter semigroup: `(s, t) ↦ T (s, t)` is
continuous in operator norm on `ℝ≥0 × ℝ≥0`. -/
def IsUniformlyContinuous (T : TwoParameterSemigroup X) : Prop :=
  Continuous (fun p : ℝ≥0 × ℝ≥0 => T p)

/-- A two-parameter semigroup is uniformly continuous iff both marginal one-parameter semigroups
`s ↦ T (s, 0)` and `t ↦ T (0, t)` are uniformly continuous. -/
theorem isUniformlyContinuous_iff_fst_snd (T : TwoParameterSemigroup X) :
    T.IsUniformlyContinuous ↔
      Continuous (fun s : ℝ≥0 => T (s, 0)) ∧ Continuous (fun t : ℝ≥0 => T (0, t)) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hu, hv⟩ => ?_⟩
  · exact h.comp (continuous_id.prodMk continuous_const)
  · exact h.comp (continuous_const.prodMk continuous_id)
  · have heq : (fun p : ℝ≥0 × ℝ≥0 => T p) =
        fun p : ℝ≥0 × ℝ≥0 =>
          (ContinuousLinearMap.mul ℝ (X →L[ℝ] X)) (T (p.1, 0)) (T (0, p.2)) := by
      funext p
      exact T.map_eq_comp_fst_snd p.1 p.2
    rw [IsUniformlyContinuous, heq]
    exact (ContinuousLinearMap.mul ℝ (X →L[ℝ] X)).continuous₂.comp
      ((hu.comp continuous_fst).prodMk (hv.comp continuous_snd))

/-- Exponential growth bound `‖T (s, t)‖ ≤ M * exp (ω₁ * s + ω₂ * t)` with `1 ≤ M`. -/
def HasGrowthBound (T : TwoParameterSemigroup X) (ω₁ ω₂ M : ℝ) : Prop :=
  1 ≤ M ∧ ∀ s t : ℝ≥0, ‖T (s, t)‖ ≤ M * Real.exp (ω₁ * (s : ℝ) + ω₂ * (t : ℝ))

/-- Unfolding lemma for `TwoParameterSemigroup.HasGrowthBound`. -/
@[simp]
theorem hasGrowthBound_iff (T : TwoParameterSemigroup X) (ω₁ ω₂ M : ℝ) :
    T.HasGrowthBound ω₁ ω₂ M ↔
      1 ≤ M ∧ ∀ s t : ℝ≥0, ‖T (s, t)‖ ≤ M * Real.exp (ω₁ * (s : ℝ) + ω₂ * (t : ℝ)) := by rfl

/-- The multiplicative constant in a growth bound is at least one. -/
theorem HasGrowthBound.one_le {T : TwoParameterSemigroup X} {ω₁ ω₂ M : ℝ}
    (hb : T.HasGrowthBound ω₁ ω₂ M) : 1 ≤ M :=
  hb.1

/-- The operator-norm estimate supplied by a growth bound. -/
theorem HasGrowthBound.bound {T : TwoParameterSemigroup X} {ω₁ ω₂ M : ℝ}
    (hb : T.HasGrowthBound ω₁ ω₂ M) (s t : ℝ≥0) :
    ‖T (s, t)‖ ≤ M * Real.exp (ω₁ * (s : ℝ) + ω₂ * (t : ℝ)) :=
  hb.2 s t

/-- Constructor for `TwoParameterSemigroup.HasGrowthBound`. -/
theorem hasGrowthBound_of_bound {T : TwoParameterSemigroup X} {ω₁ ω₂ M : ℝ} (hM : 1 ≤ M)
    (hbound : ∀ s t : ℝ≥0, ‖T (s, t)‖ ≤ M * Real.exp (ω₁ * (s : ℝ) + ω₂ * (t : ℝ))) :
    T.HasGrowthBound ω₁ ω₂ M :=
  ⟨hM, hbound⟩

/-- A two-parameter semigroup is uniformly bounded when it satisfies an exponential growth bound
with `ω₁ = ω₂ = 0`, i.e., `‖T (s, t)‖ ≤ M` for some `M ≥ 1`. -/
def IsUniformlyBounded (T : TwoParameterSemigroup X) : Prop :=
  ∃ M : ℝ, T.HasGrowthBound 0 0 M

end TwoParameterSemigroup

/-! ### Two-parameter $C_0$-semigroups and infinitesimal generator pairs -/

variable (X)

/-- A strongly continuous two-parameter semigroup (two-parameter $C_0$-semigroup): a two-parameter
semigroup $T : \mathbb{R}_+ \times \mathbb{R}_+ \to B(X)$ such that $(s, t) \mapsto T(s, t) x$ is
continuous for every $x \in X$. -/
structure TwoParameterC0Semigroup extends TwoParameterSemigroup X where
  /-- Strong continuity of every orbit `(s, t) ↦ T (s, t) x`. -/
  continuous_apply' : ∀ x : X, Continuous (fun p : ℝ≥0 × ℝ≥0 => toFun p x)

variable {X}

namespace TwoParameterC0Semigroup

instance instFunLike : FunLike (TwoParameterC0Semigroup X) (ℝ≥0 × ℝ≥0) (X →L[ℝ] X) where
  coe T := T.toTwoParameterSemigroup
  coe_injective := by
    rintro ⟨S, _⟩ ⟨T, _⟩ h
    have hST : S = T := DFunLike.ext S T (fun p => congrFun h p)
    cases hST
    congr

@[ext]
theorem ext {S T : TwoParameterC0Semigroup X} (h : ∀ p : ℝ≥0 × ℝ≥0, S p = T p) : S = T :=
  DFunLike.ext _ _ h

/-- Coercion to `TwoParameterSemigroup` preserves evaluation. -/
@[simp]
theorem toTwoParameterSemigroup_apply (T : TwoParameterC0Semigroup X) (p : ℝ≥0 × ℝ≥0) :
    T.toTwoParameterSemigroup p = T p :=
  rfl

/-- Strong continuity of orbits `(s, t) ↦ T (s, t) x`. -/
theorem continuous_apply (T : TwoParameterC0Semigroup X) (x : X) :
    Continuous (fun p : ℝ≥0 × ℝ≥0 => T p x) :=
  T.continuous_apply' x

/-- The first marginal one-parameter $C_0$-semigroup $u(s) = T(s, 0)$. -/
def fstSemigroup (T : TwoParameterC0Semigroup X) : StronglyContinuousSemigroup X where
  toFun s := T (s, 0)
  map_zero' := T.map_zero
  map_add' s s' := T.toTwoParameterSemigroup.fst_map_add s s'
  continuousAt_zero' x :=
    ((T.continuous_apply x).comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Evaluation of the first marginal semigroup `T.fstSemigroup s = T (s, 0)`. -/
@[simp]
theorem fstSemigroup_apply (T : TwoParameterC0Semigroup X) (s : ℝ≥0) :
    T.fstSemigroup s = T (s, 0) := by
  rw [fstSemigroup]
  rfl

/-- The second marginal one-parameter $C_0$-semigroup $v(t) = T(0, t)$. -/
def sndSemigroup (T : TwoParameterC0Semigroup X) : StronglyContinuousSemigroup X where
  toFun t := T (0, t)
  map_zero' := T.map_zero
  map_add' t t' := T.toTwoParameterSemigroup.snd_map_add t t'
  continuousAt_zero' x :=
    ((T.continuous_apply x).comp (continuous_const.prodMk continuous_id)).continuousAt

/-- Evaluation of the second marginal semigroup `T.sndSemigroup t = T (0, t)`. -/
@[simp]
theorem sndSemigroup_apply (T : TwoParameterC0Semigroup X) (t : ℝ≥0) :
    T.sndSemigroup t = T (0, t) := by
  rw [sndSemigroup]
  rfl

/-- Factorization `T (s, t) = (T.fstSemigroup s).comp (T.sndSemigroup t)`. -/
theorem map_eq_comp_fstSemigroup_sndSemigroup (T : TwoParameterC0Semigroup X) (s t : ℝ≥0) :
    T (s, t) = (T.fstSemigroup s).comp (T.sndSemigroup t) :=
  T.toTwoParameterSemigroup.map_eq_comp_fst_snd s t

/-- Reverse factorization `T (s, t) = (T.sndSemigroup t).comp (T.fstSemigroup s)`. -/
theorem map_eq_comp_sndSemigroup_fstSemigroup (T : TwoParameterC0Semigroup X) (s t : ℝ≥0) :
    T (s, t) = (T.sndSemigroup t).comp (T.fstSemigroup s) :=
  T.toTwoParameterSemigroup.map_eq_comp_snd_fst s t

/-- Commutation of the marginal one-parameter $C_0$-semigroups `fstSemigroup` and `sndSemigroup`. -/
theorem fst_snd_semigroup_comm (T : TwoParameterC0Semigroup X) (s t : ℝ≥0) :
    (T.fstSemigroup s).comp (T.sndSemigroup t) = (T.sndSemigroup t).comp (T.fstSemigroup s) :=
  T.toTwoParameterSemigroup.fst_snd_comm s t

section CompleteSpace

variable [CompleteSpace X]

/-- Construct a two-parameter $C_0$-semigroup $T(s, t) = u(s) v(t)$ on a Banach space from two
commuting one-parameter $C_0$-semigroups $u$ and $v$. -/
def ofCommuting (u v : StronglyContinuousSemigroup X)
    (hcomm : ∀ s t : ℝ≥0, (u s).comp (v t) = (v t).comp (u s)) :
    TwoParameterC0Semigroup X where
  toFun p := (u p.1).comp (v p.2)
  map_zero' := by
    rw [u.map_zero, v.map_zero, ContinuousLinearMap.id_comp]
  map_add' s s' t t' := by
    ext x
    simp only [u.map_add, v.map_add, ContinuousLinearMap.comp_apply]
    exact congrArg (u s) (DFunLike.congr_fun (hcomm s' t) (v t' x))
  continuous_apply' x := by
    rw [continuous_iff_continuousAt]
    intro p
    have hf : Filter.Tendsto (fun q : ℝ≥0 × ℝ≥0 => (q.1 : ℝ)) (𝓝 p) (𝓝 (p.1 : ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    have hg : Filter.Tendsto (fun q : ℝ≥0 × ℝ≥0 => v q.2 x) (𝓝 p) (𝓝 (v p.2 x)) := by
      have hg' : Filter.Tendsto (fun q : ℝ≥0 × ℝ≥0 => v.realOperator (q.2 : ℝ) x)
          (𝓝 p) (𝓝 (v.realOperator (p.2 : ℝ) x)) :=
        ((v.continuous_realOperator_apply x).comp
          (continuous_subtype_val.comp continuous_snd)).continuousAt
      simpa only [StronglyContinuousSemigroup.realOperator_coe] using hg'
    have hlim := u.tendsto_realOperator_apply hf hg
    have hlim' : Filter.Tendsto (fun q : ℝ≥0 × ℝ≥0 => ((u q.1).comp (v q.2)) x)
        (𝓝 p) (𝓝 (((u p.1).comp (v p.2)) x)) := by
      simpa only [StronglyContinuousSemigroup.realOperator_coe, ContinuousLinearMap.comp_apply]
        using hlim
    exact hlim'

/-- Evaluation of `TwoParameterC0Semigroup.ofCommuting u v hcomm (s, t)`. -/
@[simp]
theorem ofCommuting_apply (u v : StronglyContinuousSemigroup X)
    (hcomm : ∀ s t : ℝ≥0, (u s).comp (v t) = (v t).comp (u s)) (s t : ℝ≥0) :
    ofCommuting u v hcomm (s, t) = (u s).comp (v t) := by
  rw [ofCommuting]
  rfl

/-- The first marginal semigroup of `ofCommuting u v hcomm` is `u`. -/
@[simp]
theorem ofCommuting_fstSemigroup (u v : StronglyContinuousSemigroup X)
    (hcomm : ∀ s t : ℝ≥0, (u s).comp (v t) = (v t).comp (u s)) :
    (ofCommuting u v hcomm).fstSemigroup = u := by
  ext s
  simp [ContinuousLinearMap.comp_id]

/-- The second marginal semigroup of `ofCommuting u v hcomm` is `v`. -/
@[simp]
theorem ofCommuting_sndSemigroup (u v : StronglyContinuousSemigroup X)
    (hcomm : ∀ s t : ℝ≥0, (u s).comp (v t) = (v t).comp (u s)) :
    (ofCommuting u v hcomm).sndSemigroup = v := by
  ext t
  simp [ContinuousLinearMap.id_comp]

/-- The infinitesimal generator pair `(A₁, A₂)` of a two-parameter $C_0$-semigroup, consisting of
the infinitesimal generators of its two marginal one-parameter $C_0$-semigroups. -/
def generatorPair (T : TwoParameterC0Semigroup X) : (X →ₗ.[ℝ] X) × (X →ₗ.[ℝ] X) :=
  (T.fstSemigroup.generator, T.sndSemigroup.generator)

/-- Predicate asserting that `(A₁, A₂)` is the infinitesimal generator of `T`, meaning `A₁` is the
generator of `s ↦ T (s, 0)` and `A₂` is the generator of `t ↦ T (0, t)`. -/
def IsGeneratorOf (T : TwoParameterC0Semigroup X) (A₁ A₂ : X →ₗ.[ℝ] X) : Prop :=
  T.fstSemigroup.generator = A₁ ∧ T.sndSemigroup.generator = A₂

omit [CompleteSpace X] in
/-- Unfolding lemma for `TwoParameterC0Semigroup.IsGeneratorOf`. -/
@[simp]
theorem isGeneratorOf_iff (T : TwoParameterC0Semigroup X) (A₁ A₂ : X →ₗ.[ℝ] X) :
    T.IsGeneratorOf A₁ A₂ ↔ T.fstSemigroup.generator = A₁ ∧ T.sndSemigroup.generator = A₂ :=
  Iff.rfl

end CompleteSpace

end TwoParameterC0Semigroup

/-- On a Banach space, a two-parameter semigroup `T` is strongly continuous if and only if its two
marginal one-parameter semigroups `s ↦ T (s, 0)` and `t ↦ T (0, t)` are strongly continuous at
zero. -/
theorem TwoParameterSemigroup.isStronglyContinuous_iff_fst_snd [CompleteSpace X]
    (T : TwoParameterSemigroup X) :
    T.IsStronglyContinuous ↔
      (∀ x : X, ContinuousAt (fun s : ℝ≥0 => T (s, 0) x) 0) ∧
        (∀ x : X, ContinuousAt (fun t : ℝ≥0 => T (0, t) x) 0) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hu, hv⟩ x => ?_⟩
  · intro x
    exact ((h x).comp (continuous_id.prodMk continuous_const)).continuousAt
  · intro x
    exact ((h x).comp (continuous_const.prodMk continuous_id)).continuousAt
  · let u : StronglyContinuousSemigroup X :=
      { toFun := fun s => T (s, 0)
        map_zero' := T.map_zero
        map_add' := T.fst_map_add
        continuousAt_zero' := hu }
    let v : StronglyContinuousSemigroup X :=
      { toFun := fun t => T (0, t)
        map_zero' := T.map_zero
        map_add' := T.snd_map_add
        continuousAt_zero' := hv }
    let T₀ := TwoParameterC0Semigroup.ofCommuting u v T.fst_snd_comm
    have hT₀ : (fun p : ℝ≥0 × ℝ≥0 => T p x) = fun p : ℝ≥0 × ℝ≥0 => T₀ p x := by
      ext p
      exact DFunLike.congr_fun (T.map_eq_comp_fst_snd p.1 p.2) x
    rw [hT₀]
    exact T₀.continuous_apply x

/-! ### Exponential growth bounds and contraction two-parameter semigroups -/

/-- Every one-parameter $C_0$-semigroup on a Banach space admits nonnegative growth parameters
`ω ≥ 0` and `M ≥ 1` with `‖S(t)‖ ≤ M exp(ω t)` for all `t ≥ 0` (Pazy, Theorem 1.2.2). -/
theorem oneParameter_exists_growthBound [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    ∃ (ω M : ℝ), 0 ≤ ω ∧ 1 ≤ M ∧ S.HasGrowthBound ω M := by
  obtain ⟨ω, M, hω, hb⟩ := S.existsGrowthBound_ge_omega 0
  exact ⟨ω, M, hω, hb.one_le, hb⟩

/-- Every two-parameter $C_0$-semigroup on a Banach space admits growth parameters `ω₁, ω₂ ≥ 0`
and `M₁, M₂ ≥ 1` (with `M = M₁ * M₂ ≥ 1`) such that `‖T(s, t)‖ ≤ M exp(ω₁ s + ω₂ t)` for all
`s, t ≥ 0`. -/
theorem TwoParameterC0Semigroup.exists_growthBound [CompleteSpace X]
    (T : TwoParameterC0Semigroup X) :
    ∃ (ω₁ ω₂ M₁ M₂ : ℝ), 0 ≤ ω₁ ∧ 0 ≤ ω₂ ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
      T.toTwoParameterSemigroup.HasGrowthBound ω₁ ω₂ (M₁ * M₂) := by
  obtain ⟨ω₁, M₁, hω₁, hM₁, hb₁⟩ := oneParameter_exists_growthBound T.fstSemigroup
  obtain ⟨ω₂, M₂, hω₂, hM₂, hb₂⟩ := oneParameter_exists_growthBound T.sndSemigroup
  refine ⟨ω₁, ω₂, M₁, M₂, hω₁, hω₂, hM₁, hM₂, one_le_mul_of_one_le_of_one_le hM₁ hM₂, ?_⟩
  intro s t
  have h1 : ‖T.fstSemigroup s‖ ≤ M₁ * Real.exp (ω₁ * (s : ℝ)) := by
    simpa [StronglyContinuousSemigroup.realOperator_coe] using
      hb₁.bound (s : ℝ) (NNReal.coe_nonneg s)
  have h2 : ‖T.sndSemigroup t‖ ≤ M₂ * Real.exp (ω₂ * (t : ℝ)) := by
    simpa [StronglyContinuousSemigroup.realOperator_coe] using
      hb₂.bound (t : ℝ) (NNReal.coe_nonneg t)
  calc
    ‖T.toTwoParameterSemigroup (s, t)‖ = ‖(T.fstSemigroup s).comp (T.sndSemigroup t)‖ := by
      rw [toTwoParameterSemigroup_apply, T.map_eq_comp_fstSemigroup_sndSemigroup]
    _ ≤ ‖T.fstSemigroup s‖ * ‖T.sndSemigroup t‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (M₁ * Real.exp (ω₁ * (s : ℝ))) * (M₂ * Real.exp (ω₂ * (t : ℝ))) :=
      mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (zero_le_one.trans hM₁) (Real.exp_nonneg _))
    _ = (M₁ * M₂) * Real.exp (ω₁ * (s : ℝ) + ω₂ * (t : ℝ)) := by
      rw [Real.exp_add]
      ring

variable (X)

/-- A two-parameter $C_0$-semigroup of contractions: a two-parameter $C_0$-semigroup satisfying
`‖T(s, t)‖ ≤ 1` for all `s, t ≥ 0`. -/
structure TwoParameterContractionSemigroup extends TwoParameterC0Semigroup X where
  /-- Operator-norm contraction bound `‖T(s, t)‖ ≤ 1`. -/
  contracting' : ∀ p : ℝ≥0 × ℝ≥0, ‖toFun p‖ ≤ 1

variable {X}

namespace TwoParameterContractionSemigroup

instance instFunLike : FunLike (TwoParameterContractionSemigroup X) (ℝ≥0 × ℝ≥0) (X →L[ℝ] X) where
  coe T := T.toTwoParameterC0Semigroup
  coe_injective := by
    rintro ⟨S, _⟩ ⟨T, _⟩ h
    have hST : S = T := DFunLike.ext S T (fun p => congrFun h p)
    cases hST
    congr

@[ext]
theorem ext {S T : TwoParameterContractionSemigroup X} (h : ∀ p : ℝ≥0 × ℝ≥0, S p = T p) : S = T :=
  DFunLike.ext _ _ h

/-- Coercion to `TwoParameterC0Semigroup` preserves evaluation. -/
@[simp]
theorem toTwoParameterC0Semigroup_apply (T : TwoParameterContractionSemigroup X) (p : ℝ≥0 × ℝ≥0) :
    T.toTwoParameterC0Semigroup p = T p :=
  rfl

/-- Every operator in a two-parameter contraction semigroup has norm at most `1`. -/
theorem contracting (T : TwoParameterContractionSemigroup X) (p : ℝ≥0 × ℝ≥0) :
    ‖T p‖ ≤ 1 :=
  T.contracting' p

/-- The first marginal one-parameter contraction semigroup `s ↦ T (s, 0)`. -/
def fstContractionSemigroup (T : TwoParameterContractionSemigroup X) : ContractionSemigroup X where
  toStronglyContinuousSemigroup := T.fstSemigroup
  contracting s := T.contracting (s, 0)

/-- Coercion of `fstContractionSemigroup` to `StronglyContinuousSemigroup` is `fstSemigroup`. -/
@[simp]
theorem fstContractionSemigroup_toStronglyContinuousSemigroup
    (T : TwoParameterContractionSemigroup X) :
    T.fstContractionSemigroup.toStronglyContinuousSemigroup = T.fstSemigroup := by
  rw [fstContractionSemigroup]

/-- The second marginal one-parameter contraction semigroup `t ↦ T (0, t)`. -/
def sndContractionSemigroup (T : TwoParameterContractionSemigroup X) : ContractionSemigroup X where
  toStronglyContinuousSemigroup := T.sndSemigroup
  contracting t := T.contracting (0, t)

/-- Coercion of `sndContractionSemigroup` to `StronglyContinuousSemigroup` is `sndSemigroup`. -/
@[simp]
theorem sndContractionSemigroup_toStronglyContinuousSemigroup
    (T : TwoParameterContractionSemigroup X) :
    T.sndContractionSemigroup.toStronglyContinuousSemigroup = T.sndSemigroup := by
  rw [sndContractionSemigroup]

/-- A two-parameter contraction semigroup has growth bound `(0, 0, 1)`. -/
theorem hasGrowthBound_zero_zero_one (T : TwoParameterContractionSemigroup X) :
    T.toTwoParameterSemigroup.HasGrowthBound 0 0 1 := by
  refine ⟨le_rfl, fun s t => ?_⟩
  simpa using T.contracting (s, t)

/-- A two-parameter contraction semigroup is uniformly bounded. -/
theorem isUniformlyBounded (T : TwoParameterContractionSemigroup X) :
    T.toTwoParameterSemigroup.IsUniformlyBounded :=
  ⟨1, T.hasGrowthBound_zero_zero_one⟩

/-- Construct a two-parameter contraction $C_0$-semigroup on a Banach space from two commuting
one-parameter contraction $C_0$-semigroups. -/
def ofCommuting [CompleteSpace X] (u v : ContractionSemigroup X)
    (hcomm : ∀ s t : ℝ≥0, (u s).comp (v t) = (v t).comp (u s)) :
    TwoParameterContractionSemigroup X where
  toTwoParameterC0Semigroup :=
    TwoParameterC0Semigroup.ofCommuting
      u.toStronglyContinuousSemigroup v.toStronglyContinuousSemigroup hcomm
  contracting' p := by
    change ‖(u p.1).comp (v p.2)‖ ≤ 1
    calc
      ‖(u p.1).comp (v p.2)‖ ≤ ‖u p.1‖ * ‖v p.2‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (u.contracting p.1) (v.contracting p.2) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1

/-- Evaluation of `TwoParameterContractionSemigroup.ofCommuting u v hcomm (s, t)`. -/
@[simp]
theorem ofCommuting_apply [CompleteSpace X] (u v : ContractionSemigroup X)
    (hcomm : ∀ s t : ℝ≥0, (u s).comp (v t) = (v t).comp (u s)) (s t : ℝ≥0) :
    ofCommuting u v hcomm (s, t) = (u s).comp (v t) := by
  rw [ofCommuting]
  rfl

/-- The generator pair of `TwoParameterContractionSemigroup.ofCommuting u v hcomm`. -/
theorem ofCommuting_isGeneratorOf [CompleteSpace X] (u v : ContractionSemigroup X)
    (hcomm : ∀ s t : ℝ≥0, (u s).comp (v t) = (v t).comp (u s)) :
    (ofCommuting u v hcomm).toTwoParameterC0Semigroup.IsGeneratorOf
      u.toStronglyContinuousSemigroup.generator v.toStronglyContinuousSemigroup.generator := by
  refine ⟨?_, ?_⟩
  · change (TwoParameterC0Semigroup.ofCommuting u.toStronglyContinuousSemigroup
      v.toStronglyContinuousSemigroup hcomm).fstSemigroup.generator =
      u.toStronglyContinuousSemigroup.generator
    rw [TwoParameterC0Semigroup.ofCommuting_fstSemigroup]
  · change (TwoParameterC0Semigroup.ofCommuting u.toStronglyContinuousSemigroup
      v.toStronglyContinuousSemigroup hcomm).sndSemigroup.generator =
      v.toStronglyContinuousSemigroup.generator
    rw [TwoParameterC0Semigroup.ofCommuting_sndSemigroup]

end TwoParameterContractionSemigroup

end Real

/-! ### Complex-linear two-parameter semigroups and generators -/

section Complex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A two-parameter semigroup on a complex normed space is complex linear when every operator
`T (s, t)` commutes with complex scalar multiplication. -/
def TwoParameterSemigroup.IsComplexLinear (T : TwoParameterSemigroup X) : Prop :=
  ∀ (p : ℝ≥0 × ℝ≥0) (z : ℂ) (x : X), T p (z • x) = z • T p x

/-- Unfolding lemma for `TwoParameterSemigroup.IsComplexLinear`. -/
theorem TwoParameterSemigroup.isComplexLinear_iff (T : TwoParameterSemigroup X) :
    T.IsComplexLinear ↔ ∀ (p : ℝ≥0 × ℝ≥0) (z : ℂ) (x : X), T p (z • x) = z • T p x := by rfl

/-- Bundle an operator `T p` of a complex-linear two-parameter semigroup as a complex continuous
linear map `X →L[ℂ] X`. -/
def TwoParameterSemigroup.complexLinearOperator (T : TwoParameterSemigroup X)
    (hT : T.IsComplexLinear) (p : ℝ≥0 × ℝ≥0) : X →L[ℂ] X where
  toFun := T p
  map_add' := (T p).map_add
  map_smul' := hT p
  cont := (T p).continuous

/-- Pointwise evaluation of `TwoParameterSemigroup.complexLinearOperator`. -/
@[simp]
theorem TwoParameterSemigroup.complexLinearOperator_apply (T : TwoParameterSemigroup X)
    (hT : T.IsComplexLinear) (p : ℝ≥0 × ℝ≥0) (x : X) :
    T.complexLinearOperator hT p x = T p x := by
  rw [complexLinearOperator]
  change (T p) x = (T p) x
  rfl

/-- Restricting `complexLinearOperator` to real scalars recovers `T p`. -/
@[simp]
theorem TwoParameterSemigroup.complexLinearOperator_restrictScalars (T : TwoParameterSemigroup X)
    (hT : T.IsComplexLinear) (p : ℝ≥0 × ℝ≥0) :
    (T.complexLinearOperator hT p).restrictScalars ℝ = T p :=
  ContinuousLinearMap.ext fun x => T.complexLinearOperator_apply hT p x

/-- A two-parameter $C_0$-semigroup on a complex normed space is complex linear when every
operator `T (s, t)` commutes with complex scalar multiplication. -/
def TwoParameterC0Semigroup.IsComplexLinear (T : TwoParameterC0Semigroup X) : Prop :=
  T.toTwoParameterSemigroup.IsComplexLinear

/-- Unfolding lemma for `TwoParameterC0Semigroup.IsComplexLinear`. -/
theorem TwoParameterC0Semigroup.isComplexLinear_iff (T : TwoParameterC0Semigroup X) :
    T.IsComplexLinear ↔ ∀ (p : ℝ≥0 × ℝ≥0) (z : ℂ) (x : X), T p (z • x) = z • T p x :=
  Iff.rfl

/-- A two-parameter $C_0$-semigroup on a complex normed space is complex linear if and only if
both marginal one-parameter $C_0$-semigroups are complex linear. -/
theorem TwoParameterC0Semigroup.isComplexLinear_iff_fst_snd (T : TwoParameterC0Semigroup X) :
    T.IsComplexLinear ↔ T.fstSemigroup.IsComplexLinear ∧ T.sndSemigroup.IsComplexLinear := by
  rw [T.isComplexLinear_iff, T.fstSemigroup.isComplexLinear_iff, T.sndSemigroup.isComplexLinear_iff]
  constructor
  · intro h
    exact ⟨fun s z x => by simpa using h (s, 0) z x, fun t z x => by simpa using h (0, t) z x⟩
  · rintro ⟨hf, hs⟩ ⟨s, t⟩ z x
    rw [← T.toTwoParameterSemigroup_apply (s, t),
      T.toTwoParameterSemigroup.map_eq_comp_fst_snd s t, ContinuousLinearMap.comp_apply]
    simpa [T.fstSemigroup_apply, T.sndSemigroup_apply] using
      (congrArg (T.fstSemigroup s) (hs t z x)).trans (hf s z (T.sndSemigroup t x))

/-- First marginal complex linearity extracted from `TwoParameterC0Semigroup.IsComplexLinear`. -/
theorem TwoParameterC0Semigroup.IsComplexLinear.fst {T : TwoParameterC0Semigroup X}
    (hT : T.IsComplexLinear) : T.fstSemigroup.IsComplexLinear :=
  ((T.isComplexLinear_iff_fst_snd).mp hT).1

/-- Second marginal complex linearity extracted from `TwoParameterC0Semigroup.IsComplexLinear`. -/
theorem TwoParameterC0Semigroup.IsComplexLinear.snd {T : TwoParameterC0Semigroup X}
    (hT : T.IsComplexLinear) : T.sndSemigroup.IsComplexLinear :=
  ((T.isComplexLinear_iff_fst_snd).mp hT).2

/-- Construct a complex-linear two-parameter $C_0$-semigroup from a family of complex continuous
linear operators `T : ℝ≥0 × ℝ≥0 → X →L[ℂ] X`. -/
def TwoParameterC0Semigroup.ofComplex (toFun : ℝ≥0 × ℝ≥0 → X →L[ℂ] X)
    (hzero : toFun (0, 0) = ContinuousLinearMap.id ℂ X)
    (hadd : ∀ s s' t t' : ℝ≥0,
      toFun (s + s', t + t') = (toFun (s, t)).comp (toFun (s', t')))
    (hcont : ∀ x : X, Continuous (fun p : ℝ≥0 × ℝ≥0 => toFun p x)) :
    TwoParameterC0Semigroup X where
  toFun p := (toFun p).restrictScalars ℝ
  map_zero' := by
    rw [hzero]
    ext x
    rfl
  map_add' s s' t t' := by
    rw [hadd s s' t t']
    ext x
    rfl
  continuous_apply' := hcont

/-- Pointwise evaluation of `TwoParameterC0Semigroup.ofComplex`. -/
@[simp]
theorem TwoParameterC0Semigroup.ofComplex_apply (toFun : ℝ≥0 × ℝ≥0 → X →L[ℂ] X)
    (hzero : toFun (0, 0) = ContinuousLinearMap.id ℂ X)
    (hadd : ∀ s s' t t' : ℝ≥0,
      toFun (s + s', t + t') = (toFun (s, t)).comp (toFun (s', t')))
    (hcont : ∀ x : X, Continuous (fun p : ℝ≥0 × ℝ≥0 => toFun p x))
    (p : ℝ≥0 × ℝ≥0) (x : X) :
    TwoParameterC0Semigroup.ofComplex toFun hzero hadd hcont p x = toFun p x := by
  rw [ofComplex]
  rfl

/-- Every two-parameter semigroup constructed via `TwoParameterC0Semigroup.ofComplex` is complex
linear. -/
theorem TwoParameterC0Semigroup.ofComplex_isComplexLinear (toFun : ℝ≥0 × ℝ≥0 → X →L[ℂ] X)
    (hzero : toFun (0, 0) = ContinuousLinearMap.id ℂ X)
    (hadd : ∀ s s' t t' : ℝ≥0,
      toFun (s + s', t + t') = (toFun (s, t)).comp (toFun (s', t')))
    (hcont : ∀ x : X, Continuous (fun p : ℝ≥0 × ℝ≥0 => toFun p x)) :
    (TwoParameterC0Semigroup.ofComplex toFun hzero hadd hcont).IsComplexLinear :=
  fun p z x => by
    change (TwoParameterC0Semigroup.ofComplex toFun hzero hadd hcont p) (z • x) =
      z • (TwoParameterC0Semigroup.ofComplex toFun hzero hadd hcont p x)
    rw [TwoParameterC0Semigroup.ofComplex_apply, (toFun p).map_smul,
      TwoParameterC0Semigroup.ofComplex_apply]

/-- Construct a complex-linear two-parameter contraction $C_0$-semigroup from complex continuous
linear operators `T : ℝ≥0 × ℝ≥0 → X →L[ℂ] X` satisfying `‖T (s, t)‖ ≤ 1`. -/
def TwoParameterContractionSemigroup.ofComplex (toFun : ℝ≥0 × ℝ≥0 → X →L[ℂ] X)
    (hzero : toFun (0, 0) = ContinuousLinearMap.id ℂ X)
    (hadd : ∀ s s' t t' : ℝ≥0,
      toFun (s + s', t + t') = (toFun (s, t)).comp (toFun (s', t')))
    (hcont : ∀ x : X, Continuous (fun p : ℝ≥0 × ℝ≥0 => toFun p x))
    (hcontr : ∀ p : ℝ≥0 × ℝ≥0, ‖toFun p‖ ≤ 1) :
    TwoParameterContractionSemigroup X where
  toTwoParameterC0Semigroup := TwoParameterC0Semigroup.ofComplex toFun hzero hadd hcont
  contracting' p := by
    change ‖(toFun p).restrictScalars ℝ‖ ≤ 1
    simpa [ContinuousLinearMap.norm_restrictScalars] using hcontr p

/-- On a complex Banach space, if `(A₁.restrictScalars ℝ, A₂.restrictScalars ℝ)` is the
generator pair of `T`, then `T` is automatically complex linear. -/
theorem TwoParameterC0Semigroup.isComplexLinear_of_isGeneratorOf_restrictScalars [CompleteSpace X]
    {T : TwoParameterC0Semigroup X} {A₁ A₂ : X →ₗ.[ℂ] X}
    (hgen : T.IsGeneratorOf (A₁.restrictScalars ℝ) (A₂.restrictScalars ℝ)) :
    T.IsComplexLinear := by
  obtain ⟨h₁, h₂⟩ := (T.isGeneratorOf_iff _ _).mp hgen
  exact (T.isComplexLinear_iff_fst_snd).mpr
    ⟨StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars T.fstSemigroup h₁,
      StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars
        T.sndSemigroup h₂⟩

/-- Predicate asserting that `(A₁, A₂)` of complex linear operators is the complex infinitesimal
generator of a complex-linear two-parameter $C_0$-semigroup `T`. -/
def TwoParameterC0Semigroup.IsComplexGeneratorOf
    (T : TwoParameterC0Semigroup X) (A₁ A₂ : X →ₗ.[ℂ] X) : Prop :=
  T.IsComplexLinear ∧ T.IsGeneratorOf (A₁.restrictScalars ℝ) (A₂.restrictScalars ℝ)

/-- On a complex Banach space, `T.IsComplexGeneratorOf A₁ A₂` is equivalent to
`T.IsGeneratorOf (A₁.restrictScalars ℝ) (A₂.restrictScalars ℝ)`. -/
@[simp]
theorem TwoParameterC0Semigroup.isComplexGeneratorOf_iff [CompleteSpace X]
    (T : TwoParameterC0Semigroup X) (A₁ A₂ : X →ₗ.[ℂ] X) :
    T.IsComplexGeneratorOf A₁ A₂ ↔
      T.IsGeneratorOf (A₁.restrictScalars ℝ) (A₂.restrictScalars ℝ) :=
  ⟨fun h => h.2, fun h => ⟨T.isComplexLinear_of_isGeneratorOf_restrictScalars h, h⟩⟩

/-- Complex generator characterization in terms of
`StronglyContinuousSemigroup.complexGenerator`. -/
theorem TwoParameterC0Semigroup.isComplexGeneratorOf_iff_complexGenerator
    (T : TwoParameterC0Semigroup X) (A₁ A₂ : X →ₗ.[ℂ] X) :
    T.IsComplexGeneratorOf A₁ A₂ ↔
      ∃ (h₁ : T.fstSemigroup.IsComplexLinear) (h₂ : T.sndSemigroup.IsComplexLinear),
        T.fstSemigroup.complexGenerator h₁ = A₁ ∧
          T.sndSemigroup.complexGenerator h₂ = A₂ := by
  constructor
  · rintro ⟨hT, hgen⟩
    obtain ⟨hgen₁, hgen₂⟩ := (T.isGeneratorOf_iff _ _).mp hgen
    exact ⟨hT.fst, hT.snd,
      T.fstSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars hT.fst hgen₁,
      T.sndSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars hT.snd hgen₂⟩
  · rintro ⟨h₁, h₂, hc₁, hc₂⟩
    refine ⟨(T.isComplexLinear_iff_fst_snd).mpr ⟨h₁, h₂⟩, ?_⟩
    rw [T.isGeneratorOf_iff, ← hc₁, ← hc₂]
    exact ⟨(T.fstSemigroup.complexGenerator_restrictScalars h₁).symm,
      (T.sndSemigroup.complexGenerator_restrictScalars h₂).symm⟩

end Complex

end Papers.arxiv_1310_2668

end
