module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, "Characterization of
   derivations through their actions on certain elementary functions", arXiv:1307.4277 (v1),
   https://arxiv.org/abs/1307.4277. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.KannappanKurepa
public import PaperLib.Analysis.Real.CauchyFunctional
public import PaperLib.Topology.Semicontinuity.Envelope
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Regularity, Diffeomorphism Pullbacks, and Automatic Linearity on Open Domains

This module formalizes the notion of a **regular** real-valued function on a domain `D ⊆ ℝ`
(meaning locally bounded on `D` via `IsLocallyBoundedOn`, continuous on `D`, or Lebesgue
measurable on `D`), establishes its stability under linear combinations, multiplication by
continuous functions, affine coordinate changes, and `C¹` diffeomorphisms between open subsets of
`ℝ`, proves that any additive homomorphism `f : ℝ →+ ℝ` that is regular on a nonempty open interval
is `ℝ`-linear, and deduces the interval-local square characterization of real derivations.

## Main declarations

- `Papers.«arxiv-1307.4277».IsRegularOn`:
  three-branch regularity (`IsLocallyBoundedOn`, `ContinuousOn`, or Lebesgue
  `MeasureTheory.NullMeasurable`) on a domain `D ⊆ ℝ`.
- `Papers.«arxiv-1307.4277».IsRegularOn.comp_of_bijOn_hasDerivAt`,
  `Papers.«arxiv-1307.4277».IsRegularOn.finset_sum_comp_bijOn_hasDerivAt`:
  preservation of regularity under differentiable bijections and finite combinations of such
  pullbacks with continuous weights.
- `Papers.«arxiv-1307.4277».eq_mul_one_of_isRegularOn_Ioo`:
  every additive homomorphism `f : ℝ →+ ℝ` regular on a nonempty open interval `Set.Ioo a b`
  satisfies `f x = f 1 * x` for all `x : ℝ`.
- `Papers.«arxiv-1307.4277».isAdditiveDerivation_sub_linear_of_sq_regularOn_Ioo`:
  if `f : ℝ →+ ℝ` is additive and `u ↦ f (u ^ 2) - 2 * u * f u` is regular on a nonempty open
  interval `Set.Ioo a b`, then `x ↦ f x - f 1 * x` is an additive real derivation.

## Source correspondence

- `main.tex` (`arXiv:1307.4277v1`), Section 1:
  definition of regularity (`IsRegularOn`, reusing `IsLocallyBoundedOn`), automatic
  linearity of regular additive functions (`eq_mul_one_of_isRegularOn_Ioo`), and the interval-local
  square characterization used throughout Sections 1–2.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_1307_4277

/-! ### Regularity on Subsets of `ℝ` -/

/-- A function `f : ℝ → ℝ` is **regular on `D ⊆ ℝ`** if at least one of the following holds:
(i) `f` is locally bounded on `D` (`IsLocallyBoundedOn f D`);
(ii) `f` is continuous on `D` (`ContinuousOn f D`);
(iii) `f` is Lebesgue measurable on `D` (`MeasureTheory.NullMeasurable f (volume.restrict D)`). -/
def IsRegularOn (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  IsLocallyBoundedOn f D ∨ ContinuousOn f D ∨ NullMeasurable f (volume.restrict D)

/-- Definitional equality for `IsRegularOn`. -/
theorem isRegularOn_def (f : ℝ → ℝ) (D : Set ℝ) :
    IsRegularOn f D =
      (IsLocallyBoundedOn f D ∨ ContinuousOn f D ∨ NullMeasurable f (volume.restrict D)) := by
  rfl

/-- Characterization of `IsRegularOn`. -/
@[simp, grind =]
theorem isRegularOn_iff (f : ℝ → ℝ) (D : Set ℝ) :
    IsRegularOn f D ↔
      IsLocallyBoundedOn f D ∨ ContinuousOn f D ∨ NullMeasurable f (volume.restrict D) := by
  rfl

/-- Every function locally bounded on `D` is regular on `D`. -/
theorem IsRegularOn.of_isLocallyBoundedOn {f : ℝ → ℝ} {D : Set ℝ} (hf : IsLocallyBoundedOn f D) :
    IsRegularOn f D := by
  exact Or.inl hf

/-- Every function continuous on `D` is regular on `D`. -/
theorem IsRegularOn.of_continuousOn {f : ℝ → ℝ} {D : Set ℝ} (hf : ContinuousOn f D) :
    IsRegularOn f D := by
  exact Or.inr (Or.inl hf)

/-- Every function Lebesgue measurable on `D` is regular on `D`. -/
theorem IsRegularOn.of_nullMeasurable {f : ℝ → ℝ} {D : Set ℝ}
    (hf : NullMeasurable f (volume.restrict D)) :
    IsRegularOn f D := by
  exact Or.inr (Or.inr hf)

/-! ### Private Local-Boundedness Glue and Algebraic Closure of Regularity -/

private lemma isLocallyBoundedOn_congr {f g : ℝ → ℝ} {D : Set ℝ}
    (hf : IsLocallyBoundedOn f D) (hfg : EqOn f g D) : IsLocallyBoundedOn g D := by
  intro x hx
  obtain ⟨U, hU, M, hM⟩ := hf x hx
  exact ⟨U, hU, M, fun y hy ↦ by rw [← hfg hy.2]; exact hM y hy⟩

private lemma isLocallyBoundedOn_of_continuousOn {f : ℝ → ℝ} {D : Set ℝ} (hf : ContinuousOn f D) :
    IsLocallyBoundedOn f D := by
  rw [isLocallyBoundedOn_real_iff]
  intro x hx
  have hev := (hf x hx).eventually (Metric.ball_mem_nhds (f x) zero_lt_one)
  rw [nhdsWithin, eventually_inf_principal] at hev
  refine ⟨{y : ℝ | dist (f y) (f x) < 1 ∨ y ∉ D}, ?_, |f x| + 1, fun y hy ↦ ?_⟩
  · filter_upwards [hev] with y hy
    by_cases hyD : y ∈ D
    · exact Or.inl (hy hyD)
    · exact Or.inr hyD
  · rcases hy.1 with hfy | hnotD
    · rw [Real.dist_eq] at hfy
      have htri : |f y| ≤ |f y - f x| + |f x| := by
        simpa [sub_add_cancel] using abs_add_le (f y - f x) (f x)
      linarith
    · exact (hnotD hy.2).elim

private lemma isLocallyBoundedOn_comp_continuousOn {φ η : ℝ → ℝ} {I J : Set ℝ}
    (hφ : IsLocallyBoundedOn φ I) (hη_maps : MapsTo η J I) (hη_cont : ContinuousOn η J) :
    IsLocallyBoundedOn (fun u ↦ φ (η u)) J := by
  intro u hu
  obtain ⟨U, hU, M, hM⟩ := hφ (η u) (hη_maps hu)
  have hev := (hη_cont u hu).eventually hU
  rw [nhdsWithin, eventually_inf_principal] at hev
  refine ⟨{v : ℝ | η v ∈ U ∨ v ∉ J}, ?_, M, fun v hv ↦ ?_⟩
  · filter_upwards [hev] with v hv
    by_cases hvJ : v ∈ J
    · exact Or.inl (hv hvJ)
    · exact Or.inr hvJ
  · rcases hv.1 with hηU | hnotJ
    · exact hM (η v) ⟨hηU, hη_maps hv.2⟩
    · exact (hnotJ hv.2).elim

/-- Congruence for `IsRegularOn` under pointwise equality on a measurable set `D`. -/
theorem IsRegularOn.congr {f g : ℝ → ℝ} {D : Set ℝ} (hD : MeasurableSet D)
    (hf : IsRegularOn f D) (hfg : EqOn f g D) : IsRegularOn g D := by
  rcases hf with hlb | hc | hm
  · exact Or.inl (isLocallyBoundedOn_congr hlb hfg)
  · exact Or.inr (Or.inl (hc.congr hfg.symm))
  · exact Or.inr (Or.inr (hm.congr ((ae_restrict_iff' hD).mpr (Eventually.of_forall hfg))))

/-- Monotonicity of `IsRegularOn` with respect to subsets. -/
theorem IsRegularOn.mono {f : ℝ → ℝ} {U D : Set ℝ}
    (hf : IsRegularOn f D) (hUD : U ⊆ D) : IsRegularOn f U := by
  rcases hf with hlb | hc | hm
  · exact Or.inl (hlb.mono hUD)
  · exact Or.inr (Or.inl (hc.mono hUD))
  · exact Or.inr (Or.inr
      (hm.aemeasurable.mono_measure (Measure.restrict_mono hUD le_rfl)).nullMeasurable)

/-- Pointwise negation preserves `IsRegularOn`. -/
theorem IsRegularOn.neg {f : ℝ → ℝ} {D : Set ℝ} (hf : IsRegularOn f D) : IsRegularOn (-f) D := by
  rcases hf with hlb | hc | hm
  · exact Or.inl hlb.neg
  · exact Or.inr (Or.inl hc.neg)
  · exact Or.inr (Or.inr hm.aemeasurable.neg.nullMeasurable)

/-- Adding a function continuous on a measurable set `D` preserves `IsRegularOn`. -/
theorem IsRegularOn.add_continuousOn {f g : ℝ → ℝ} {D : Set ℝ} (hD : MeasurableSet D)
    (hf : IsRegularOn f D) (hg : ContinuousOn g D) :
    IsRegularOn (fun x ↦ f x + g x) D := by
  rcases hf with hlb | hc | hm
  · exact Or.inl (isLocallyBoundedOn_congr (hlb.add (isLocallyBoundedOn_of_continuousOn hg))
      fun _ _ ↦ rfl)
  · exact Or.inr (Or.inl (hc.add hg))
  · exact Or.inr (Or.inr (hm.aemeasurable.add (hg.aemeasurable hD)).nullMeasurable)

/-- Subtracting a function continuous on a measurable set `D` preserves `IsRegularOn`. -/
theorem IsRegularOn.sub_continuousOn {f g : ℝ → ℝ} {D : Set ℝ} (hD : MeasurableSet D)
    (hf : IsRegularOn f D) (hg : ContinuousOn g D) :
    IsRegularOn (fun x ↦ f x - g x) D := by
  simpa [sub_eq_add_neg] using hf.add_continuousOn hD hg.neg

/-- Multiplying on the left by a function continuous on a measurable set `D` preserves
`IsRegularOn`. -/
theorem IsRegularOn.continuousOn_mul {g f : ℝ → ℝ} {D : Set ℝ} (hD : MeasurableSet D)
    (hg : ContinuousOn g D) (hf : IsRegularOn f D) :
    IsRegularOn (fun x ↦ g x * f x) D := by
  rcases hf with hlb | hc | hm
  · exact Or.inl (isLocallyBoundedOn_congr ((isLocallyBoundedOn_of_continuousOn hg).smul hlb)
      fun _ _ ↦ rfl)
  · exact Or.inr (Or.inl (hg.mul hc))
  · exact Or.inr (Or.inr ((hg.aemeasurable hD).mul hm.aemeasurable).nullMeasurable)

/-- Multiplying by a constant preserves `IsRegularOn` on any measurable set `D`. -/
theorem IsRegularOn.const_mul {f : ℝ → ℝ} {D : Set ℝ} (hD : MeasurableSet D) (c : ℝ)
    (hf : IsRegularOn f D) : IsRegularOn (fun x ↦ c * f x) D := by
  exact IsRegularOn.continuousOn_mul hD continuousOn_const hf

/-- Dividing by a constant preserves `IsRegularOn` on any measurable set `D`. -/
theorem IsRegularOn.div_const {f : ℝ → ℝ} {D : Set ℝ} (hD : MeasurableSet D)
    (hf : IsRegularOn f D) (c : ℝ) : IsRegularOn (fun x ↦ f x / c) D := by
  simpa [div_eq_mul_inv, mul_comm] using hf.const_mul hD c⁻¹

/-! ### Differentiable Bijections and `C¹` Regularity Transfer -/

private theorem nullMeasurable_comp_of_bijOn_hasDerivAt {φ : ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J)
    {ξ η ξ' η' : ℝ → ℝ} (hξ_bij : BijOn ξ I J) (hη_bij : BijOn η J I)
    (hξη : ∀ u ∈ J, ξ (η u) = u)
    (hξ' : ∀ x ∈ I, HasDerivAt ξ (ξ' x) x) (hη' : ∀ u ∈ J, HasDerivAt η (η' u) u)
    (hm : NullMeasurable φ (volume.restrict I)) :
    NullMeasurable (fun u ↦ φ (η u)) (volume.restrict J) := by
  have hη_cont : ContinuousOn η J :=
    fun u hu ↦ (hη' u hu).continuousAt.continuousWithinAt
  have hae : AEMeasurable φ (volume.restrict I) := hm.aemeasurable
  let g := hae.mk φ
  have hg_meas : Measurable g := hae.measurable_mk
  have hφg : φ =ᵐ[volume.restrict I] g := hae.ae_eq_mk
  let N : Set ℝ := toMeasurable volume {x ∈ I | φ x ≠ g x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
  have hN_zero : volume N = 0 := by
    rw [measure_toMeasurable]
    have hsub : {x ∈ I | φ x ≠ g x} = {x | φ x ≠ g x} ∩ I := by ext x; simp [and_comm]
    rw [hsub, ← Measure.restrict_apply' hI.measurableSet]
    exact hφg
  have hsub_N : {x ∈ I | φ x ≠ g x} ⊆ N := subset_toMeasurable volume _
  have hae_comp : (fun u ↦ φ (η u)) =ᵐ[volume.restrict J] (fun u ↦ g (η u)) := by
    change ∀ᵐ u ∂volume.restrict J, φ (η u) = g (η u)
    rw [ae_restrict_iff' hJ.measurableSet]
    have hpre_sub : {u | u ∈ J ∧ φ (η u) ≠ g (η u)} ⊆ ξ '' (N ∩ I) := by
      rintro u ⟨huJ, hne⟩
      refine ⟨η u, ⟨hsub_N ⟨hη_bij.1 huJ, hne⟩, hη_bij.1 huJ⟩, hξη u huJ⟩
    have hNI_meas : MeasurableSet (N ∩ I) := hN_meas.inter hI.measurableSet
    have hNI_zero : volume (N ∩ I) = 0 := measure_mono_null inter_subset_left hN_zero
    have hlint := lintegral_image_eq_lintegral_abs_deriv_mul hNI_meas
      (fun x hx ↦ (hξ' x hx.2).hasDerivWithinAt)
      (hξ_bij.injOn.mono inter_subset_right) 1
    simp only [Pi.one_apply, lintegral_one, mul_one, Measure.restrict_apply_univ] at hlint
    have hvol_img : volume (ξ '' (N ∩ I)) = 0 := by
      rw [hlint]
      have hzero : volume.restrict (N ∩ I) = 0 := Measure.restrict_eq_zero.mpr hNI_zero
      simp [hzero]
    have hvol_bad : volume {u | u ∈ J ∧ φ (η u) ≠ g (η u)} = 0 :=
      measure_mono_null hpre_sub hvol_img
    rw [ae_iff]
    have hcompl :
        {u | ¬ (u ∈ J → φ (η u) = g (η u))} = {u | u ∈ J ∧ φ (η u) ≠ g (η u)} := by
      ext u; simp [not_imp]
    rwa [hcompl]
  exact ((hg_meas.comp_aemeasurable (hη_cont.aemeasurable hJ.measurableSet)).congr
    hae_comp.symm).nullMeasurable

/-- Regularity is preserved under pullback along a differentiable bijection `η : J → I` whose
inverse `ξ : I → J` is also differentiable on open sets `I, J ⊆ ℝ`. -/
theorem IsRegularOn.comp_of_bijOn_hasDerivAt {φ : ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J)
    {ξ η ξ' η' : ℝ → ℝ} (hξ_bij : BijOn ξ I J) (hη_bij : BijOn η J I)
    (hξη : ∀ u ∈ J, ξ (η u) = u)
    (hξ' : ∀ x ∈ I, HasDerivAt ξ (ξ' x) x) (hη' : ∀ u ∈ J, HasDerivAt η (η' u) u)
    (hφ : IsRegularOn φ I) :
    IsRegularOn (fun u ↦ φ (η u)) J := by
  have hη_cont : ContinuousOn η J :=
    fun u hu ↦ (hη' u hu).continuousAt.continuousWithinAt
  rcases hφ with hlb | hc | hm
  · exact Or.inl (isLocallyBoundedOn_comp_continuousOn hlb hη_bij.1 hη_cont)
  · exact Or.inr (Or.inl (hc.comp hη_cont hη_bij.1))
  · exact Or.inr (Or.inr
      (nullMeasurable_comp_of_bijOn_hasDerivAt hI hJ hξ_bij hη_bij hξη hξ' hη' hm))

/-- Translation invariance of `IsRegularOn` on open sets. -/
theorem IsRegularOn.comp_add_right {φ : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) (c : ℝ)
    (hφ : IsRegularOn φ D) :
    IsRegularOn (fun x ↦ φ (x + c)) ((fun x ↦ x + c) ⁻¹' D) := by
  have hpre : IsOpen ((fun x ↦ x + c) ⁻¹' D) :=
    (continuous_id.add continuous_const).isOpen_preimage D hD
  refine hφ.comp_of_bijOn_hasDerivAt hD hpre
    (ξ := fun y ↦ y - c) (η := fun x ↦ x + c)
    (ξ' := fun _ ↦ 1) (η' := fun _ ↦ 1)
    ⟨fun y hy ↦ by change y - c + c ∈ D; simpa using hy,
     fun y₁ _ y₂ _ h ↦ by linarith,
     fun x hx ↦ ⟨x + c, hx, by ring⟩⟩
    ⟨fun x hx ↦ hx, fun x₁ _ x₂ _ h ↦ by linarith,
     fun y hy ↦ ⟨y - c, by change y - c + c ∈ D; simpa using hy, by ring⟩⟩
    (fun x _ ↦ by ring)
    (fun y _ ↦ (hasDerivAt_id y).sub_const c)
    (fun x _ ↦ (hasDerivAt_id x).add_const c)

/-- Nonzero scalar dilation invariance of `IsRegularOn` on open sets. -/
theorem IsRegularOn.comp_mul_left {φ : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {r : ℝ} (hr : r ≠ 0)
    (hφ : IsRegularOn φ D) :
    IsRegularOn (fun x ↦ φ (r * x)) ((fun x ↦ r * x) ⁻¹' D) := by
  have hpre : IsOpen ((fun x ↦ r * x) ⁻¹' D) :=
    (continuous_const.mul continuous_id).isOpen_preimage D hD
  refine hφ.comp_of_bijOn_hasDerivAt hD hpre
    (ξ := fun y ↦ r⁻¹ * y) (η := fun x ↦ r * x)
    (ξ' := fun _ ↦ r⁻¹) (η' := fun _ ↦ r)
    ⟨fun y hy ↦ by change r * (r⁻¹ * y) ∈ D; rwa [mul_inv_cancel_left₀ hr],
     fun y₁ _ y₂ _ h ↦ mul_left_cancel₀ (inv_ne_zero hr) h,
     fun x hx ↦ ⟨r * x, hx, inv_mul_cancel_left₀ hr x⟩⟩
    ⟨fun x hx ↦ hx, fun x₁ _ x₂ _ h ↦ mul_left_cancel₀ hr h,
     fun y hy ↦ ⟨r⁻¹ * y, by change r * (r⁻¹ * y) ∈ D; rwa [mul_inv_cancel_left₀ hr],
       mul_inv_cancel_left₀ hr y⟩⟩
    (fun x _ ↦ inv_mul_cancel_left₀ hr x)
    (fun y _ ↦ by simpa using (hasDerivAt_id y).const_mul r⁻¹)
    (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul r)

private theorem nullMeasurable_comp_add_right {φ : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) (c : ℝ)
    (hm : NullMeasurable φ (volume.restrict D)) :
    NullMeasurable (fun x ↦ φ (x + c)) (volume.restrict ((fun x ↦ x + c) ⁻¹' D)) := by
  have hpre : IsOpen ((fun x ↦ x + c) ⁻¹' D) :=
    (continuous_id.add continuous_const).isOpen_preimage D hD
  refine nullMeasurable_comp_of_bijOn_hasDerivAt hD hpre
    (ξ := fun y ↦ y - c) (η := fun x ↦ x + c)
    (ξ' := fun _ ↦ 1) (η' := fun _ ↦ 1)
    ⟨fun y hy ↦ by change y - c + c ∈ D; simpa using hy,
     fun y₁ _ y₂ _ h ↦ by linarith,
     fun x hx ↦ ⟨x + c, hx, by ring⟩⟩
    ⟨fun x hx ↦ hx, fun x₁ _ x₂ _ h ↦ by linarith,
     fun y hy ↦ ⟨y - c, by change y - c + c ∈ D; simpa using hy, by ring⟩⟩
    (fun x _ ↦ by ring)
    (fun y _ ↦ (hasDerivAt_id y).sub_const c)
    (fun x _ ↦ (hasDerivAt_id x).add_const c)
    hm

private theorem nullMeasurable_comp_mul_left {φ : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D)
    {r : ℝ} (hr : r ≠ 0) (hm : NullMeasurable φ (volume.restrict D)) :
    NullMeasurable (fun x ↦ φ (r * x)) (volume.restrict ((fun x ↦ r * x) ⁻¹' D)) := by
  have hpre : IsOpen ((fun x ↦ r * x) ⁻¹' D) :=
    (continuous_const.mul continuous_id).isOpen_preimage D hD
  refine nullMeasurable_comp_of_bijOn_hasDerivAt hD hpre
    (ξ := fun y ↦ r⁻¹ * y) (η := fun x ↦ r * x)
    (ξ' := fun _ ↦ r⁻¹) (η' := fun _ ↦ r)
    ⟨fun y hy ↦ by change r * (r⁻¹ * y) ∈ D; rwa [mul_inv_cancel_left₀ hr],
     fun y₁ _ y₂ _ h ↦ mul_left_cancel₀ (inv_ne_zero hr) h,
     fun x hx ↦ ⟨r * x, hx, inv_mul_cancel_left₀ hr x⟩⟩
    ⟨fun x hx ↦ hx, fun x₁ _ x₂ _ h ↦ mul_left_cancel₀ hr h,
     fun y hy ↦ ⟨r⁻¹ * y, by change r * (r⁻¹ * y) ∈ D; rwa [mul_inv_cancel_left₀ hr],
       mul_inv_cancel_left₀ hr y⟩⟩
    (fun x _ ↦ inv_mul_cancel_left₀ hr x)
    (fun y _ ↦ by simpa using (hasDerivAt_id y).const_mul r⁻¹)
    (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul r)
    hm

/-- Finite `ℝ`-linear combination of translates of a single regular function `φ` on an open set `D`
is regular on any open set `U` whose shifts lie inside `D`. -/
theorem IsRegularOn.finset_sum_comp_add_right {ι : Type*} (s : Finset ι) {φ : ℝ → ℝ}
    {D U : Set ℝ} (hD : IsOpen D) (hU : IsOpen U) (c : ι → ℝ) (w : ι → ℝ → ℝ)
    (hmaps : ∀ i ∈ s, MapsTo (fun x ↦ x + c i) U D)
    (hw : ∀ i ∈ s, ContinuousOn (w i) U)
    (hφ : IsRegularOn φ D) :
    IsRegularOn (fun x ↦ ∑ i ∈ s, w i x * φ (x + c i)) U := by
  classical
  rcases hφ with hlb | hc | hm
  · left
    have hsum : ∀ t : Finset ι, (∀ i ∈ t, MapsTo (fun x ↦ x + c i) U D) →
        (∀ i ∈ t, ContinuousOn (w i) U) →
        IsLocallyBoundedOn (fun x ↦ ∑ i ∈ t, w i x * φ (x + c i)) U := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _ _
        simpa using isLocallyBoundedOn_const (0 : ℝ) U
      | @insert a t ha ih =>
        intro hm' hw'
        have ha_maps := hm' a (Finset.mem_insert_self a t)
        have ha_w := hw' a (Finset.mem_insert_self a t)
        have hcomp : IsLocallyBoundedOn (fun x ↦ φ (x + c a)) U :=
          isLocallyBoundedOn_comp_continuousOn hlb ha_maps
            (continuous_id.add continuous_const).continuousOn
        have hterm : IsLocallyBoundedOn (fun x ↦ w a x * φ (x + c a)) U :=
          isLocallyBoundedOn_congr ((isLocallyBoundedOn_of_continuousOn ha_w).smul hcomp)
            fun _ _ ↦ smul_eq_mul _ _
        have hrest := ih (fun i hi ↦ hm' i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hw' i (Finset.mem_insert_of_mem hi))
        exact isLocallyBoundedOn_congr (hterm.add hrest) fun x _ ↦ by
          simp [Finset.sum_insert ha]
    exact hsum s hmaps hw
  · right
    left
    have hsum : ∀ t : Finset ι, (∀ i ∈ t, MapsTo (fun x ↦ x + c i) U D) →
        (∀ i ∈ t, ContinuousOn (w i) U) →
        ContinuousOn (fun x ↦ ∑ i ∈ t, w i x * φ (x + c i)) U := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _ _; simpa using continuousOn_const
      | @insert a t ha ih =>
        intro hm' hw'
        have hcomp : ContinuousOn (fun x ↦ φ (x + c a)) U :=
          hc.comp (continuous_id.add continuous_const).continuousOn
            (hm' a (Finset.mem_insert_self a t))
        have hterm : ContinuousOn (fun x ↦ w a x * φ (x + c a)) U :=
          (hw' a (Finset.mem_insert_self a t)).mul hcomp
        have hrest := ih (fun i hi ↦ hm' i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hw' i (Finset.mem_insert_of_mem hi))
        have hadd : ContinuousOn (fun x ↦ w a x * φ (x + c a) +
            ∑ i ∈ t, w i x * φ (x + c i)) U := hterm.add hrest
        simpa [Finset.sum_insert ha] using hadd
    exact hsum s hmaps hw
  · right
    right
    have hae : AEMeasurable (fun x ↦ ∑ i ∈ s, w i x * φ (x + c i)) (volume.restrict U) := by
      refine Finset.aemeasurable_fun_sum s fun i hi ↦ ?_
      have hsub : U ⊆ (fun x ↦ x + c i) ⁻¹' D := hmaps i hi
      have hterm := (nullMeasurable_comp_add_right hD (c i) hm).aemeasurable.mono_measure
        (Measure.restrict_mono hsub le_rfl)
      exact ((hw i hi).aemeasurable hU.measurableSet).mul hterm
    exact hae.nullMeasurable

/-- Combination `x ↦ w₁ x * φ (r₁ * x + c₁) + w₂ x * φ (r₂ * x + c₂)` of a single regular
function `φ` on `ℝ` with nonzero dilations and continuous weights is regular on `ℝ`. -/
theorem IsRegularOn.two_affine_comb_univ {φ : ℝ → ℝ}
    {w₁ w₂ : ℝ → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (c₁ c₂ : ℝ)
    (hφ : IsRegularOn φ univ) :
    IsRegularOn (fun x ↦ w₁ x * φ (r₁ * x + c₁) + w₂ x * φ (r₂ * x + c₂)) univ := by
  have h1_aff : ∀ r : ℝ, r ≠ 0 → ∀ c : ℝ,
      Continuous (fun x ↦ r * x + c) :=
    fun r _ c ↦ (continuous_const.mul continuous_id).add continuous_const
  rcases hφ with hlb | hc | hm
  · left
    have hlb1 : IsLocallyBoundedOn (fun x ↦ φ (r₁ * x + c₁)) univ :=
      isLocallyBoundedOn_comp_continuousOn hlb (mapsTo_univ _ _) (h1_aff r₁ hr₁ c₁).continuousOn
    have hlb2 : IsLocallyBoundedOn (fun x ↦ φ (r₂ * x + c₂)) univ :=
      isLocallyBoundedOn_comp_continuousOn hlb (mapsTo_univ _ _) (h1_aff r₂ hr₂ c₂).continuousOn
    exact isLocallyBoundedOn_congr
      (((isLocallyBoundedOn_of_continuousOn hw₁.continuousOn).smul hlb1).add
        ((isLocallyBoundedOn_of_continuousOn hw₂.continuousOn).smul hlb2))
      fun _ _ ↦ by simp [Pi.add_apply, smul_eq_mul]
  · right
    left
    have hc1 : ContinuousOn (fun x ↦ φ (r₁ * x + c₁)) univ :=
      hc.comp (h1_aff r₁ hr₁ c₁).continuousOn (mapsTo_univ _ _)
    have hc2 : ContinuousOn (fun x ↦ φ (r₂ * x + c₂)) univ :=
      hc.comp (h1_aff r₂ hr₂ c₂).continuousOn (mapsTo_univ _ _)
    exact (hw₁.continuousOn.mul hc1).add (hw₂.continuousOn.mul hc2)
  · right
    right
    have hm_aff : ∀ (r : ℝ), r ≠ 0 → ∀ c : ℝ,
        NullMeasurable (fun x ↦ φ (r * x + c)) (volume.restrict univ) := by
      intro r hr c
      have hsh : NullMeasurable (fun x ↦ φ (x + c)) (volume.restrict univ) := by
        simpa [preimage_univ] using nullMeasurable_comp_add_right isOpen_univ c hm
      simpa [preimage_univ] using nullMeasurable_comp_mul_left isOpen_univ hr hsh
    have h1 := (hw₁.aemeasurable.mul (hm_aff r₁ hr₁ c₁).aemeasurable)
    have h2 := (hw₂.aemeasurable.mul (hm_aff r₂ hr₂ c₂).aemeasurable)
    exact (h1.add h2).nullMeasurable

/-! ### Automatic Linearity of Regular Additive Functions on Open Intervals -/

/-- **Automatic Linearity on a Nonempty Open Interval.** If `f : ℝ →+ ℝ` is an additive
endomorphism that is regular (`IsRegularOn f (Set.Ioo a b)`) on a nonempty open interval
`Set.Ioo a b` (`a < b`), then `f x = f 1 * x` for all `x : ℝ`. -/
theorem eq_mul_one_of_isRegularOn_Ioo {f : ℝ →+ ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRegularOn f (Ioo a b)) (x : ℝ) : f x = f 1 * x := by
  rcases hf with hlb | hc | hm
  · let m : ℝ := (a + b) / 2
    have hm_mem : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    obtain ⟨U, hU, M, hM⟩ := isLocallyBoundedOn_real_iff.mp hlb m hm_mem
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    let δ : ℝ := min ((b - a) / 2) r
    have hδ : 0 < δ := lt_min (by linarith) hr
    refine Real.eq_mul_one_of_bddAbove_Ioo (a := m - δ) (b := m + δ) (M := M)
      (by linarith) (fun y hy ↦ ?_) x
    have hy_ab : y ∈ Ioo a b := by
      have hδ1 : δ ≤ (b - a) / 2 := min_le_left _ _
      rw [mem_Ioo] at hy ⊢
      dsimp [m] at hy
      exact ⟨by linarith, by linarith⟩
    have hy_dist : |y - m| < r := by
      have hδ2 : δ ≤ r := min_le_right _ _
      rw [mem_Ioo] at hy
      rw [abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hyU : y ∈ U := hrU (by simpa [Metric.mem_ball, Real.dist_eq] using hy_dist)
    exact (le_abs_self (f y)).trans (hM y ⟨hyU, hy_ab⟩)
  · let m : ℝ := (a + b) / 2
    have hm_mem : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    exact Real.eq_mul_one_of_continuousAt
      ((hc m hm_mem).continuousAt (Ioo_mem_nhds hm_mem.1 hm_mem.2)) x
  · have hae : AEMeasurable f (volume.restrict (Ioo a b)) := hm.aemeasurable
    let g := hae.mk f
    have hg_meas : Measurable g := hae.measurable_mk
    have hfg : f =ᵐ[volume.restrict (Ioo a b)] g := hae.ae_eq_mk
    let N : Set ℝ := toMeasurable volume {y ∈ Ioo a b | f y ≠ g y}
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
    have hN_zero : volume N = 0 := by
      rw [measure_toMeasurable]
      have hsub : {y ∈ Ioo a b | f y ≠ g y} = {y | f y ≠ g y} ∩ Ioo a b := by
        ext y; simp [and_comm]
      rw [hsub, ← Measure.restrict_apply' measurableSet_Ioo]
      exact hfg
    have hsub_N : {y ∈ Ioo a b | f y ≠ g y} ⊆ N := subset_toMeasurable volume _
    let S : ℕ → Set ℝ := fun n ↦ (Ioo a b ∩ {y : ℝ | g y ≤ n}) \ N
    have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
      (measurableSet_Ioo.inter (measurableSet_le hg_meas measurable_const)).diff hN_meas
    have hcov : Ioo a b \ N ⊆ ⋃ n : ℕ, S n := by
      intro y hy
      obtain ⟨n, hn⟩ := exists_nat_ge (g y)
      exact mem_iUnion.mpr ⟨n, ⟨hy.1, hn⟩, hy.2⟩
    have hIoo_pos : 0 < volume (Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hdiff_pos : 0 < volume (Ioo a b \ N) := by
      have hunion : Ioo a b ⊆ (Ioo a b \ N) ∪ N := fun y hy ↦ by
        by_cases hyN : y ∈ N
        · exact Or.inr hyN
        · exact Or.inl ⟨hy, hyN⟩
      have hle : volume (Ioo a b) ≤ volume (Ioo a b \ N) + volume N :=
        (measure_mono hunion).trans (measure_union_le _ _)
      rw [hN_zero, add_zero] at hle
      exact lt_of_lt_of_le hIoo_pos hle
    have hnot_all_zero : ¬ ∀ n : ℕ, volume (S n) = 0 := by
      intro hall
      have h0 : volume (⋃ n : ℕ, S n) = 0 := measure_iUnion_null hall
      have hd0 : volume (Ioo a b \ N) = 0 := measure_mono_null hcov h0
      rw [hd0] at hdiff_pos
      exact lt_irrefl 0 hdiff_pos
    push Not at hnot_all_zero
    obtain ⟨n, hn⟩ := hnot_all_zero
    refine Real.eq_mul_one_of_bddAbove_nullMeasurableSet_volume_pos (M := (n : ℝ))
      (hS_meas n).nullMeasurableSet (pos_iff_ne_zero.mpr hn) (fun y hy ↦ ?_) x
    have hfy_eq : f y = g y := by
      by_contra hne
      exact hy.2 (hsub_N ⟨hy.1.1, hne⟩)
    exact hfy_eq ▸ hy.1.2

/-! ### Finite Diffeomorphism-Pullback Combinations and Interval-Local Square Derivations -/

private theorem isLocallyBoundedOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {U : Set ℝ} (hf : ∀ i ∈ s, IsLocallyBoundedOn (f i) U) :
    IsLocallyBoundedOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Finset.sum_empty] using isLocallyBoundedOn_const (0 : ℝ) U
  | @insert a t ha ih =>
    have h1 : IsLocallyBoundedOn (f a) U := hf a (Finset.mem_insert_self a t)
    have h2 : IsLocallyBoundedOn (fun x ↦ ∑ i ∈ t, f i x) U :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact isLocallyBoundedOn_congr (h1.add h2) fun x _ ↦ by
      simp [Finset.sum_insert ha]

/-- Finite linear combination of pullbacks of a single regular function `φ` on `D` along
differentiable bijections `η i : U → V i` (`V i ⊆ D`) with continuous weights `w i` is regular
on `U`. -/
theorem IsRegularOn.finset_sum_comp_bijOn_hasDerivAt {ι : Type*} (s : Finset ι) {φ : ℝ → ℝ}
    {D U : Set ℝ} (hU : IsOpen U) (V : ι → Set ℝ) (ξ η ξ' η' w : ι → ℝ → ℝ)
    (hV_open : ∀ i ∈ s, IsOpen (V i))
    (hV_sub : ∀ i ∈ s, V i ⊆ D)
    (hξ_bij : ∀ i ∈ s, BijOn (ξ i) (V i) U)
    (hη_bij : ∀ i ∈ s, BijOn (η i) U (V i))
    (hξη : ∀ i ∈ s, ∀ u ∈ U, ξ i (η i u) = u)
    (hξ' : ∀ i ∈ s, ∀ y ∈ V i, HasDerivAt (ξ i) (ξ' i y) y)
    (hη' : ∀ i ∈ s, ∀ u ∈ U, HasDerivAt (η i) (η' i u) u)
    (hw : ∀ i ∈ s, ContinuousOn (w i) U)
    (hφ : IsRegularOn φ D) :
    IsRegularOn (fun u ↦ ∑ i ∈ s, w i u * φ (η i u)) U := by
  have hη_cont : ∀ i ∈ s, ContinuousOn (η i) U :=
    fun i hi u hu ↦ (hη' i hi u hu).continuousAt.continuousWithinAt
  rcases hφ with hlb | hc | hm
  · left
    refine isLocallyBoundedOn_finset_sum s fun i hi ↦ ?_
    have hcomp : IsLocallyBoundedOn (fun u ↦ φ (η i u)) U :=
      isLocallyBoundedOn_comp_continuousOn hlb ((hη_bij i hi).1.mono_right (hV_sub i hi))
        (hη_cont i hi)
    exact isLocallyBoundedOn_congr ((isLocallyBoundedOn_of_continuousOn (hw i hi)).smul hcomp)
      fun _ _ ↦ smul_eq_mul _ _
  · right
    left
    classical
    have hsum : ∀ t : Finset ι, (∀ i ∈ t, i ∈ s) →
        ContinuousOn (fun u ↦ ∑ i ∈ t, w i u * φ (η i u)) U := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simpa using continuousOn_const
      | @insert a t ha ih =>
        intro ht
        have ha_s : a ∈ s := ht a (Finset.mem_insert_self a t)
        have hcomp : ContinuousOn (fun u ↦ φ (η a u)) U :=
          hc.comp (hη_cont a ha_s) ((hη_bij a ha_s).1.mono_right (hV_sub a ha_s))
        have hterm : ContinuousOn (fun u ↦ w a u * φ (η a u)) U := (hw a ha_s).mul hcomp
        have hrest := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
        have hadd : ContinuousOn (fun u ↦ w a u * φ (η a u) +
            ∑ i ∈ t, w i u * φ (η i u)) U := hterm.add hrest
        simpa [Finset.sum_insert ha] using hadd
    exact hsum s fun _ hi ↦ hi
  · right
    right
    have hae : AEMeasurable (fun u ↦ ∑ i ∈ s, w i u * φ (η i u)) (volume.restrict U) := by
      refine Finset.aemeasurable_fun_sum s fun i hi ↦ ?_
      have hmV : NullMeasurable φ (volume.restrict (V i)) :=
        (hm.aemeasurable.mono_measure (Measure.restrict_mono (hV_sub i hi) le_rfl)).nullMeasurable
      have hcomp := nullMeasurable_comp_of_bijOn_hasDerivAt (hV_open i hi) hU
        (hξ_bij i hi) (hη_bij i hi) (hξη i hi) (hξ' i hi) (hη' i hi) hmV
      exact ((hw i hi).aemeasurable hU.measurableSet).mul hcomp.aemeasurable
    exact hae.nullMeasurable

/-- Finite combination `x ↦ ∑ i ∈ s, w i x * φ (r i * x + c i)` of a single regular function `φ`
on `ℝ` with nonzero dilations `r i` and continuous weights `w i` is regular on `ℝ`. -/
theorem IsRegularOn.finset_sum_affine_univ {ι : Type*} (s : Finset ι) {φ : ℝ → ℝ}
    (w : ι → ℝ → ℝ) (r c : ι → ℝ)
    (hw : ∀ i ∈ s, Continuous (w i))
    (hr : ∀ i ∈ s, r i ≠ 0)
    (hφ : IsRegularOn φ univ) :
    IsRegularOn (fun x ↦ ∑ i ∈ s, w i x * φ (r i * x + c i)) univ := by
  refine hφ.finset_sum_comp_bijOn_hasDerivAt s isOpen_univ (fun _ ↦ univ)
    (fun i y ↦ (r i)⁻¹ * (y - c i)) (fun i x ↦ r i * x + c i)
    (fun i _ ↦ (r i)⁻¹) (fun i _ ↦ r i) w
    (fun _ _ ↦ isOpen_univ) (fun _ _ ↦ Subset.rfl)
    (fun i hi ↦ ⟨mapsTo_univ _ _,
      fun y₁ _ y₂ _ h ↦ by
        have h' := mul_left_cancel₀ (inv_ne_zero (hr i hi)) h
        linarith,
      fun x _ ↦ ⟨r i * x + c i, trivial, by
        have hri := hr i hi; field_simp [hri]; ring⟩⟩)
    (fun i hi ↦ ⟨mapsTo_univ _ _,
      fun x₁ _ x₂ _ h ↦ mul_left_cancel₀ (hr i hi) (by linarith),
      fun y _ ↦ ⟨(r i)⁻¹ * (y - c i), trivial, by
        have hri := hr i hi; field_simp [hri]; ring⟩⟩)
    (fun i hi x _ ↦ by have hri := hr i hi; field_simp [hri]; ring)
    (fun i _ y _ ↦ by
      simpa using ((hasDerivAt_id y).sub_const (c i)).const_mul (r i)⁻¹)
    (fun i _ x _ ↦ by
      simpa using ((hasDerivAt_id x).const_mul (r i)).add_const (c i))
    (fun i hi ↦ (hw i hi).continuousOn)

/-- **Interval-Local Square Characterization of Real Derivations.** If `f : ℝ →+ ℝ` is additive
and `u ↦ f (u ^ 2) - 2 * u * f u` is regular on a nonempty open interval `Set.Ioo a b`, then
`x ↦ f x - f 1 * x` is an additive real derivation. -/
theorem isAdditiveDerivation_sub_linear_of_sq_regularOn_Ioo {f : ℝ →+ ℝ} {a b : ℝ} (hab : a < b)
    (hreg : IsRegularOn (fun u ↦ f (u ^ 2) - 2 * u * f u) (Ioo a b)) :
    Real.IsAdditiveDerivation (fun x ↦ f x - f 1 * x) := by
  let F : ℝ →+ ℝ :=
    ⟨⟨fun x ↦ f x - f 1 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  have hF_apply : ∀ x : ℝ, F x = f x - f 1 * x := fun _ ↦ rfl
  have hF1 : F 1 = 0 := by simp [F]
  have hF_rat : ∀ q : ℚ, F (q : ℝ) = 0 := fun q ↦ by
    simpa [hF1] using Real.addMonoidHom_ratCast_mul F q 1
  have hF_add_rat : ∀ (x : ℝ) (q : ℚ), F (x + (q : ℝ)) = F x := fun x q ↦ by
    rw [map_add, hF_rat q, add_zero]
  let ψ : ℝ → ℝ := fun u ↦ F (u ^ 2) - 2 * u * F u
  have hψ_reg : IsRegularOn ψ (Ioo a b) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ f 1 * u ^ 2) (Ioo a b) :=
      continuousOn_const.mul (continuousOn_pow 2)
    have hadd := hreg.add_continuousOn measurableSet_Ioo hcont
    refine hadd.congr measurableSet_Ioo fun u _ ↦ ?_
    change (f (u ^ 2) - 2 * u * f u) + f 1 * u ^ 2 = F (u ^ 2) - 2 * u * F u
    rw [hF_apply, hF_apply]; ring
  have hψ_rat : ∀ (u : ℝ) (q : ℚ), ψ (u + (q : ℝ)) = ψ u := by
    intro u q
    have hsq : (u + (q : ℝ)) ^ 2 = u ^ 2 + ((2 * q : ℚ) : ℝ) * u + ((q ^ 2 : ℚ) : ℝ) := by
      push_cast; ring
    have hF_sq : F ((u + (q : ℝ)) ^ 2) = F (u ^ 2) + 2 * (q : ℝ) * F u := by
      rw [hsq, map_add, map_add, Real.addMonoidHom_ratCast_mul, hF_rat (q ^ 2), add_zero]
      push_cast; ring
    dsimp [ψ]
    rw [hF_sq, hF_add_rat u q]
    ring
  refine ⟨F.map_add, fun u v ↦ ?_⟩
  let B : ℝ →+ ℝ :=
    ⟨⟨fun t ↦ 2 * (F (t * v) - t * F v - v * F t), by simp⟩,
     fun t₁ t₂ ↦ by
       dsimp
       rw [add_mul, map_add, map_add]
       ring⟩
  have hB_one : B 1 = 0 := by simp [B, hF1]
  have hB_eq : ∀ t : ℝ, B t = ψ (t + v) - ψ t - ψ v := fun t ↦ by
    have hsq : (t + v) ^ 2 = t ^ 2 + ((2 : ℚ) : ℝ) * (t * v) + v ^ 2 := by push_cast; ring
    have hFsq : F ((t + v) ^ 2) = F (t ^ 2) + 2 * F (t * v) + F (v ^ 2) := by
      rw [hsq, map_add, map_add, Real.addMonoidHom_ratCast_mul]
      push_cast; rfl
    dsimp [B, ψ]
    rw [hFsq, map_add]
    ring
  let m : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show -v - δ < -v + δ by linarith)
  have hB_reg : IsRegularOn B (Ioo (m - δ) (m + δ)) := by
    let c : Fin 2 → ℝ := ![v + (q : ℝ), 0]
    let w : Fin 2 → ℝ → ℝ := ![fun _ ↦ (1 : ℝ), fun _ ↦ (-1 : ℝ)]
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        MapsTo (fun t ↦ t + c i) (Ioo (m - δ) (m + δ)) (Ioo a b) := by
      intro i _ t ht
      fin_cases i
      · simp only [c, mem_Ioo] at ht ⊢
        dsimp [m, δ] at ht hq1 hq2 ⊢
        exact ⟨by linarith, by linarith⟩
      · simp only [c, mem_Ioo] at ht ⊢
        dsimp [m, δ] at ht ⊢
        exact ⟨by linarith, by linarith⟩
    have hcomb := hψ_reg.finset_sum_comp_add_right Finset.univ isOpen_Ioo isOpen_Ioo c w hmaps
      (fun i _ ↦ by fin_cases i <;> exact continuousOn_const)
    have hsub := hcomb.sub_continuousOn measurableSet_Ioo (continuousOn_const (c := ψ v))
    refine hsub.congr measurableSet_Ioo fun t _ ↦ ?_
    simp only [Fin.sum_univ_two, c, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, neg_mul, add_zero]
    rw [hB_eq t, ← hψ_rat (t + v) q, add_assoc]
    ring
  have hBu : B u = 0 := by
    have hlin := eq_mul_one_of_isRegularOn_Ioo (show m - δ < m + δ by linarith) hB_reg u
    rw [hB_one, zero_mul] at hlin
    exact hlin
  dsimp [B] at hBu
  change F (u * v) = u * F v + v * F u
  linarith

end Papers.arxiv_1307_4277
