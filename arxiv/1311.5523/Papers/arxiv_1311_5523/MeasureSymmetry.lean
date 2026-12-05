module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexisz Tamás Gaál, "Long range order in a hard disk model in statistical mechanics",
arXiv:1311.5523 (v1), https://arxiv.org/abs/1311.5523, DOI: 10.1214/ECP.v19-3047.
Original paper copyright (c) 2013 Alexisz Tamás Gaál, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_1311_5523.PiecewiseAffine

/-!
# Reference Measure and Lattice Symmetries of the Hard Disk Model

This module formalizes the finite-volume reference measure `δ_0 ⊗ λ^{I_N \ {0}}` on `BoxConfig N`
together with its pinned Euclidean Haar representation, positivity on open neighborhoods, and
finiteness on norm-bounded slices, as well as the lattice translation transformations `ψ_b` and the
lattice point-reflection transformation `ϕ` on infinite and periodic configurations, their actions
on the piecewise-affine extension `ω̂` and per-triangle Jacobian `∇ω̂(△)`, and invariance of the
reference measure under `ψ_b` and `ϕ`.

## Main declarations

- `refFactorMeasure`, `refMeasure`: finite-volume reference measure
  `δ_0 ⊗ λ^{I_N \ {0}}` on `BoxConfig N` and its `SigmaFinite` instances.
- `PinnedBoxConfig`, `pinZero`, `unpinZero`,
  `map_pinZero_volume`: pinned coordinate space `(ℝ²)^{I_N \ {0}}` and pushforward
  representation of `refMeasure N` from Lebesgue measure `volume`.
- `refMeasure_pos_of_isOpen`, `refMeasure_lt_top_of_norm_le`:
  strict positivity of `refMeasure N` on open sets containing a pinned configuration and finiteness
  on sets whose pinned elements are norm-bounded.
- `translateConfig`, `translateBoxConfig`,
  `periodicExtend_translateBoxConfig`: lattice translation
  `ψ_b(ω)(x) = ω(x + b) - ω(b)` on `Config` and `BoxConfig N`.
- `affineExt_translateConfig`, `triJacobian_translateConfig`,
  `measurePreserving_translateBoxConfig`: action of `ψ_b` on `affineExt` and
  `triJacobian`, and `refMeasure N`-invariance of `translateBoxConfig`.
- `reflectConfig`, `reflectBoxConfig`,
  `periodicExtend_reflectBoxConfig`: lattice point-reflection `ϕ(ω)(x) = -ω(-x)` on
  `Config` and `BoxConfig N`.
- `affineExt_reflectConfig`, `triJacobian_reflectConfig_e1`,
  `triJacobian_reflectConfig_tau`,
  `measurePreserving_reflectBoxConfig`: action of `ϕ` on `affineExt` and
  `triJacobian`, and `refMeasure N`-invariance of `reflectBoxConfig`.

## Source correspondence

Corresponds to Section 3 (reference measure `δ_0 ⊗ λ^{I_N \ {0}}`), Section 4, and Section 5
(reflection `ϕ` and invariance of `δ_0 ⊗ λ^{I_N \ {0}}`)
of arXiv:1311.5523v1.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_1311_5523

/-! ### Reference measure `δ_0 ⊗ λ^{I_N \ {0}}` and pinned Haar representation -/

/-- Factor measure on `Plane` at site `r ∈ boxLattice N`: `Measure.dirac 0` when `(r : I) = 0` and
Lebesgue `volume` otherwise. -/
noncomputable def refFactorMeasure (N : ℕ) (r : boxLattice N) : Measure Plane :=
  if (r : triangularLattice) = 0 then Measure.dirac 0 else volume

/-- Definitional unfolding lemma for `refFactorMeasure`. -/
theorem refFactorMeasure_def (N : ℕ) (r : boxLattice N) :
    refFactorMeasure N r = if (r : triangularLattice) = 0 then Measure.dirac 0 else volume := by rfl

@[simp, grind =] theorem refFactorMeasure_of_eq_zero {N : ℕ} {r : boxLattice N}
    (hr : (r : triangularLattice) = 0) : refFactorMeasure N r = Measure.dirac 0 := by
  rw [refFactorMeasure_def]; simp [hr]

@[simp, grind =] theorem refFactorMeasure_of_ne_zero {N : ℕ} {r : boxLattice N}
    (hr : (r : triangularLattice) ≠ 0) : refFactorMeasure N r = volume := by
  rw [refFactorMeasure_def]; simp [hr]

/-- Every factor `refFactorMeasure N r` is σ-finite. -/
instance instSigmaFiniteRefFactorMeasure (N : ℕ) (r : boxLattice N) :
    SigmaFinite (refFactorMeasure N r) := by
  rw [refFactorMeasure_def]; split_ifs <;> infer_instance

/-- Reference measure `δ_0 ⊗ λ^{I_N \ {0}}` on `BoxConfig N`. -/
noncomputable def refMeasure (N : ℕ) : Measure (BoxConfig N) := Measure.pi (refFactorMeasure N)

/-- Definitional unfolding lemma for `refMeasure`. -/
theorem refMeasure_def (N : ℕ) : refMeasure N = Measure.pi (refFactorMeasure N) := by rfl

/-- The reference measure `refMeasure N` is σ-finite for every `N : ℕ`. -/
instance instSigmaFiniteRefMeasure (N : ℕ) : SigmaFinite (refMeasure N) := by
  rw [refMeasure_def]; infer_instance

/-- Space of finite-box configurations indexed by the non-origin sites `I_N \ {0}`. -/
abbrev PinnedBoxConfig (N : ℕ) := {r : boxLattice N // (r : triangularLattice) ≠ 0} → Plane

/-- Extend `u : PinnedBoxConfig N` to `BoxConfig N` by pinning the origin site `r = 0` to `0`. -/
noncomputable def pinZero (N : ℕ) (u : PinnedBoxConfig N) : BoxConfig N :=
  fun r ↦ if hr : (r : triangularLattice) = 0 then 0 else u ⟨r, hr⟩

/-- Definitional unfolding lemma for `pinZero`. -/
theorem pinZero_def (N : ℕ) (u : PinnedBoxConfig N) (r : boxLattice N) :
    pinZero N u r = if hr : (r : triangularLattice) = 0 then 0 else u ⟨r, hr⟩ := by rfl

@[simp, grind =] theorem pinZero_of_eq_zero {N : ℕ} (u : PinnedBoxConfig N) {r : boxLattice N}
    (hr : (r : triangularLattice) = 0) : pinZero N u r = 0 := by
  rw [pinZero_def]; simp [hr]

@[simp, grind =] theorem pinZero_of_ne_zero {N : ℕ} (u : PinnedBoxConfig N) {r : boxLattice N}
    (hr : (r : triangularLattice) ≠ 0) : pinZero N u r = u ⟨r, hr⟩ := by
  rw [pinZero_def]; simp [hr]

/-- Evaluating `pinZero N u` at the origin site `⟨0, zero_mem_boxLattice hN⟩` yields `0`. -/
@[grind =] theorem pinZero_zero_site {N : ℕ} (hN : 1 ≤ N) (u : PinnedBoxConfig N) :
    pinZero N u ⟨0, zero_mem_boxLattice hN⟩ = 0 :=
  pinZero_of_eq_zero u rfl

@[simp, grind =] theorem pinZero_coe_pinned {N : ℕ} (u : PinnedBoxConfig N)
    (r : {r : boxLattice N // (r : triangularLattice) ≠ 0}) :
    pinZero N u r.1 = u r :=
  pinZero_of_ne_zero u r.2

@[simp, grind =] theorem pinZero_zero (N : ℕ) : pinZero N 0 = 0 := by
  ext r i; rw [pinZero_def]; split_ifs <;> rfl

/-- `pinZero N` is continuous on the product topology. -/
theorem continuous_pinZero (N : ℕ) : Continuous (pinZero N) := by
  refine continuous_pi fun r ↦ ?_
  by_cases hr : (r : triangularLattice) = 0
  · simpa only [pinZero_of_eq_zero _ hr] using continuous_const
  · simpa only [pinZero_of_ne_zero _ hr] using
      continuous_apply (⟨r, hr⟩ : {r : boxLattice N // (r : triangularLattice) ≠ 0})

/-- `pinZero N` is measurable with respect to the product Borel σ-fields. -/
theorem measurable_pinZero (N : ℕ) : Measurable (pinZero N) := (continuous_pinZero N).measurable

/-- Forget the origin coordinate of `ω₀ : BoxConfig N` to obtain a `PinnedBoxConfig N`. -/
def unpinZero (N : ℕ) (ω₀ : BoxConfig N) : PinnedBoxConfig N := fun r ↦ ω₀ r.1

/-- Definitional unfolding lemma for `unpinZero`. -/
theorem unpinZero_def (N : ℕ) (ω₀ : BoxConfig N)
    (r : {r : boxLattice N // (r : triangularLattice) ≠ 0}) :
    unpinZero N ω₀ r = ω₀ r.1 := by rfl

@[simp, grind =] theorem unpinZero_apply (N : ℕ) (ω₀ : BoxConfig N)
    (r : {r : boxLattice N // (r : triangularLattice) ≠ 0}) :
    unpinZero N ω₀ r = ω₀ r.1 := by rfl

@[simp, grind =] theorem unpinZero_pinZero (N : ℕ) (u : PinnedBoxConfig N) :
    unpinZero N (pinZero N u) = u := by ext r; simp

/-- Any configuration `ω₀ : BoxConfig N` (`1 ≤ N`) satisfying `ω₀ 0 = 0` is recovered from its
restriction `unpinZero N ω₀` via `pinZero N`. -/
theorem pinZero_unpinZero_of_zero {N : ℕ} (hN : 1 ≤ N) {ω₀ : BoxConfig N}
    (h0 : ω₀ ⟨0, zero_mem_boxLattice hN⟩ = 0) :
    pinZero N (unpinZero N ω₀) = ω₀ := by
  ext r i
  by_cases hr : (r : triangularLattice) = 0
  · have hreq : r = ⟨0, zero_mem_boxLattice hN⟩ := Subtype.ext hr
    rw [pinZero_of_eq_zero _ hr, hreq, h0]
  · rw [pinZero_of_ne_zero _ hr, unpinZero_apply]

/-- For `1 ≤ N`, pushing forward Lebesgue `volume` on `PinnedBoxConfig N` along `pinZero N` yields
the reference measure `refMeasure N`. -/
theorem map_pinZero_volume (N : ℕ) (hN : 1 ≤ N) :
    Measure.map (pinZero N) volume = refMeasure N := by
  rw [refMeasure_def]; symm
  refine Measure.pi_eq fun S hS ↦ ?_
  rw [Measure.map_apply (measurable_pinZero N) (MeasurableSet.univ_pi hS)]
  set r₀ : boxLattice N := ⟨0, zero_mem_boxLattice hN⟩
  have hr₀ : (r₀ : triangularLattice) = 0 := rfl
  by_cases h0S : (0 : Plane) ∈ S r₀
  · have hpre : pinZero N ⁻¹' Set.univ.pi S =
        Set.univ.pi (fun r : {r : boxLattice N // (r : triangularLattice) ≠ 0} ↦ S r.1) := by
      ext u; simp only [mem_preimage, mem_pi, mem_univ, true_implies]
      refine ⟨fun h r ↦ by simpa only [pinZero_coe_pinned] using h r.1, fun h r ↦ ?_⟩
      by_cases hr : (r : triangularLattice) = 0
      · rwa [pinZero_of_eq_zero _ hr, (Subtype.ext hr : r = r₀)]
      · simpa only [pinZero_of_ne_zero _ hr] using h ⟨r, hr⟩
    rw [hpre, volume_pi_pi]; symm
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun r : boxLattice N ↦ (r : triangularLattice) = 0)
      (fun r ↦ refFactorMeasure N r (S r))]
    have hzero_prod : (∏ r : {r : boxLattice N // (r : triangularLattice) = 0},
        refFactorMeasure N r.1 (S r.1)) = 1 :=
      Finset.prod_eq_one fun r _ ↦ by
        rw [refFactorMeasure_of_eq_zero r.2, (Subtype.ext r.2 : r.1 = r₀),
          Measure.dirac_apply' 0 (hS r₀), Set.indicator_of_mem h0S, Pi.one_apply]
    have hne_prod : (∏ r : {r : boxLattice N // ¬(r : triangularLattice) = 0},
        refFactorMeasure N r.1 (S r.1)) =
        ∏ r : {r : boxLattice N // (r : triangularLattice) ≠ 0}, volume (S r.1) :=
      Finset.prod_congr rfl fun r _ ↦ by rw [refFactorMeasure_of_ne_zero r.2]
    rw [hzero_prod, one_mul, hne_prod]
  · have hpre : pinZero N ⁻¹' Set.univ.pi S = ∅ := by
      ext u; simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_empty_iff_false,
        iff_false]
      exact fun h ↦ h0S (by simpa only [pinZero_of_eq_zero u hr₀] using h r₀)
    rw [hpre, measure_empty]; symm
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rw [refFactorMeasure_of_eq_zero hr₀, Measure.dirac_apply' 0 (hS r₀),
      Set.indicator_of_notMem h0S]

/-- Any open set `U ⊆ BoxConfig N` (`1 ≤ N`) containing a configuration `ω₀` with `ω₀ 0 = 0` has
strictly positive `refMeasure N`. -/
theorem refMeasure_pos_of_isOpen {N : ℕ} (hN : 1 ≤ N) {U : Set (BoxConfig N)} (hU : IsOpen U)
    {ω₀ : BoxConfig N} (hmem : ω₀ ∈ U) (h0 : ω₀ ⟨0, zero_mem_boxLattice hN⟩ = 0) :
    0 < refMeasure N U := by
  rw [← map_pinZero_volume N hN, Measure.map_apply (measurable_pinZero N) hU.measurableSet]
  refine (hU.preimage (continuous_pinZero N)).measure_pos volume ⟨unpinZero N ω₀, ?_⟩
  rwa [mem_preimage, pinZero_unpinZero_of_zero hN h0]

/-- Any set `U ⊆ BoxConfig N` (`1 ≤ N`) whose elements with `ω₀ 0 = 0` satisfy `‖ω₀ r‖ ≤ B`
(`0 ≤ B`) at every site `r ∈ boxLattice N` has finite `refMeasure N`. -/
theorem refMeasure_lt_top_of_norm_le {N : ℕ} (hN : 1 ≤ N) {U : Set (BoxConfig N)} {B : ℝ}
    (hB : 0 ≤ B)
    (hsub : ∀ ω₀ ∈ U, ω₀ ⟨0, zero_mem_boxLattice hN⟩ = 0 → ∀ r : boxLattice N, ‖ω₀ r‖ ≤ B) :
    refMeasure N U < ⊤ := by
  set r₀ : boxLattice N := ⟨0, zero_mem_boxLattice hN⟩
  set A : Set (BoxConfig N) := Set.univ.pi (fun _ ↦ Metric.closedBall (0 : Plane) B)
  set Z : Set (BoxConfig N) :=
    Set.univ.pi (fun r : boxLattice N ↦ if (r : triangularLattice) = 0 then ({0}ᶜ : Set Plane)
      else Set.univ)
  have hUZ : U ⊆ A ∪ Z := fun ω₀ hω₀ ↦ by
    by_cases h0 : ω₀ r₀ = 0
    · exact Or.inl fun r _ ↦
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hsub ω₀ hω₀ h0 r
    · refine Or.inr fun r _ ↦ ?_
      dsimp only; split_ifs with hr
      · simpa only [(Subtype.ext hr : r = r₀), mem_compl_iff, mem_singleton_iff] using h0
      · trivial
  have hZ0 : refMeasure N Z = 0 := by
    rw [refMeasure_def, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    have hr₀ : (r₀ : triangularLattice) = 0 := rfl
    simp only [hr₀, ↓reduceIte, refFactorMeasure_of_eq_zero hr₀,
      Measure.dirac_apply' 0 (measurableSet_singleton (0 : Plane)).compl,
      Set.indicator_of_notMem (by simp : (0 : Plane) ∉ ({0}ᶜ : Set Plane))]
  have hAfin : refMeasure N A < ⊤ := by
    rw [refMeasure_def, Measure.pi_pi]
    refine ENNReal.prod_lt_top fun r _ ↦ ?_
    by_cases hr : (r : triangularLattice) = 0
    · rw [refFactorMeasure_of_eq_zero hr,
        Measure.dirac_apply_of_mem (Metric.mem_closedBall_self hB)]
      exact ENNReal.one_lt_top
    · rw [refFactorMeasure_of_ne_zero hr]; exact Metric.isBounded_closedBall.measure_lt_top
  calc refMeasure N U ≤ refMeasure N (A ∪ Z) := measure_mono hUZ
    _ ≤ refMeasure N A + refMeasure N Z := measure_union_le A Z
    _ = refMeasure N A := by rw [hZ0, add_zero]
    _ < ⊤ := hAfin

/-! ### Private helper for `refMeasure`-preserving pinned affine maps -/

private lemma measurable_boxRestrict (N : ℕ) : Measurable (boxRestrict N) :=
  measurable_pi_iff.mpr fun r ↦ by
    rw [show (fun ω : Config ↦ boxRestrict N ω r) = fun ω ↦ ω r.1 from
      funext fun ω ↦ boxRestrict_apply N ω r]
    exact measurable_pi_apply r.1

private lemma measurePreserving_refMeasure_of_pinned_affine {N : ℕ} (hN : 1 ≤ N)
    {F : BoxConfig N → BoxConfig N} (hF_meas : Measurable F)
    (L : PinnedBoxConfig N →ₗ[ℝ] PinnedBoxConfig N) (c : PinnedBoxConfig N)
    {k : ℕ} (hk : k ≠ 0) (hpow : L ^ k = 1)
    (hconj : ∀ u : PinnedBoxConfig N, F (pinZero N u) = pinZero N (L u + c)) :
    MeasurePreserving F (refMeasure N) (refMeasure N) := by
  have hdet_pow : |L.det| ^ k = 1 := by
    rw [← abs_pow, ← map_pow LinearMap.det L k, hpow, map_one LinearMap.det, abs_one]
  have hdet_abs : |L.det| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) hk).mp hdet_pow
  have hdet_ne : L.det ≠ 0 := fun h ↦ by simp [h] at hdet_abs
  have hL_meas : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hL_mp : MeasurePreserving L volume volume := by
    refine ⟨hL_meas, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hL_meas hs, Measure.addHaar_preimage_linearMap volume hdet_ne s,
      abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_mul]
  have hc_mp : MeasurePreserving (fun u : PinnedBoxConfig N ↦ u + c) volume volume :=
    measurePreserving_add_right volume c
  have hpin_mp : MeasurePreserving (pinZero N) volume (refMeasure N) :=
    ⟨measurable_pinZero N, map_pinZero_volume N hN⟩
  refine ⟨hF_meas, ?_⟩
  conv_lhs => rw [← map_pinZero_volume N hN, Measure.map_map hF_meas (measurable_pinZero N)]
  have hcomp : F ∘ pinZero N = pinZero N ∘ (fun u ↦ u + c) ∘ L := funext hconj
  rw [hcomp]
  exact (hpin_mp.comp (hc_mp.comp hL_mp)).map_eq

private lemma eq_of_toEuclideanLin_eq_on_edges {J₁ J₂ : Matrix (Fin 2) (Fin 2) ℝ} {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane))
    (h1 : Matrix.toEuclideanLin J₁ z = Matrix.toEuclideanLin J₂ z)
    (h2 : Matrix.toEuclideanLin J₁ (planeMul tau z) = Matrix.toEuclideanLin J₂ (planeMul tau z)) :
    J₁ = J₂ := by
  apply Matrix.toEuclideanLin.injective
  have he1_tau : Matrix.toEuclideanLin J₁ e1 = Matrix.toEuclideanLin J₂ e1 ∧
      Matrix.toEuclideanLin J₁ tau = Matrix.toEuclideanLin J₂ tau := by
    rcases hz with rfl | rfl
    · rw [planeMul_e1] at h2
      exact ⟨h1, h2⟩
    · rw [planeMul_tau_tau] at h2
      refine ⟨?_, h1⟩
      calc Matrix.toEuclideanLin J₁ e1
          = Matrix.toEuclideanLin J₁ (tau - (tau - e1)) := by rw [sub_sub_cancel]
        _ = Matrix.toEuclideanLin J₁ tau - Matrix.toEuclideanLin J₁ (tau - e1) := map_sub _ _ _
        _ = Matrix.toEuclideanLin J₂ tau - Matrix.toEuclideanLin J₂ (tau - e1) := by rw [h1, h2]
        _ = Matrix.toEuclideanLin J₂ (tau - (tau - e1)) := (map_sub _ _ _).symm
        _ = Matrix.toEuclideanLin J₂ e1 := by rw [sub_sub_cancel]
  ext v : 1
  rw [← latticeCoordEquiv.symm_apply_apply v, latticeCoordEquiv_symm_apply,
    map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1_tau.1, he1_tau.2]

private lemma periodicExtend_zero_add (N : ℕ) (hN : 1 ≤ N) (ω₁ ω₂ : BoxConfig N) :
    periodicExtend N hN 0 (ω₁ + ω₂) = periodicExtend N hN 0 ω₁ + periodicExtend N hN 0 ω₂ := by
  ext x i; simp [periodicExtend_def]

private lemma periodicExtend_zero_smul (N : ℕ) (hN : 1 ≤ N) (c : ℝ) (ω₀ : BoxConfig N) :
    periodicExtend N hN 0 (c • ω₀) = c • periodicExtend N hN 0 ω₀ := by
  ext x i; simp [periodicExtend_def]

private lemma periodicExtend_eq_zero_add_const (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (ω₀ : BoxConfig N) :
    periodicExtend N hN l ω₀ = periodicExtend N hN 0 ω₀ + periodicExtend N hN l 0 := by
  ext x i; simp [periodicExtend_def]

private lemma periodicExtend_zero_eq_zero {N : ℕ} (hN : 1 ≤ N) (l : ℝ) {ω₀ : BoxConfig N}
    (h0 : ω₀ ⟨0, zero_mem_boxLattice hN⟩ = 0) :
    periodicExtend N hN l ω₀ 0 = 0 := by
  have := congrFun (boxRestrict_periodicExtend N hN l ω₀) ⟨0, zero_mem_boxLattice hN⟩
  rwa [boxRestrict_apply, h0] at this

private lemma pinZero_add (N : ℕ) (u₁ u₂ : PinnedBoxConfig N) :
    pinZero N (u₁ + u₂) = pinZero N u₁ + pinZero N u₂ := by
  ext r i; by_cases hr : (r : triangularLattice) = 0 <;> simp [hr]

private lemma pinZero_smul (N : ℕ) (c : ℝ) (u : PinnedBoxConfig N) :
    pinZero N (c • u) = c • pinZero N u := by
  ext r i; by_cases hr : (r : triangularLattice) = 0 <;> simp [hr]

/-! ### Lattice translation symmetry `ψ_b` -/

/-- Lattice translation `ψ_b` on `Config`, mapping `ω` to `x ↦ ω (x + b) - ω b`. -/
noncomputable def translateConfig (b : triangularLattice) (ω : Config) : Config :=
  fun x ↦ ω (x + b) - ω b

/-- Definitional unfolding lemma for `translateConfig`. -/
theorem translateConfig_def (b : triangularLattice) (ω : Config) (x : triangularLattice) :
    translateConfig b ω x = ω (x + b) - ω b := by rfl

@[simp, grind =] theorem translateConfig_apply (b : triangularLattice) (ω : Config)
    (x : triangularLattice) : translateConfig b ω x = ω (x + b) - ω b := by rfl

/-- `translateConfig b` is measurable with respect to the product Borel σ-field on `Config`. -/
theorem measurable_translateConfig (b : triangularLattice) : Measurable (translateConfig b) :=
  measurable_pi_iff.mpr fun x ↦ (measurable_pi_apply (x + b)).sub (measurable_pi_apply b)

/-- Finite-box lattice translation `ψ_b` on `BoxConfig N` (`1 ≤ N`, side-length parameter `l`),
induced via periodic extension and restriction to `boxLattice N`. -/
noncomputable def translateBoxConfig (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (b : triangularLattice)
    (ω₀ : BoxConfig N) : BoxConfig N :=
  boxRestrict N (translateConfig b (periodicExtend N hN l ω₀))

/-- Definitional unfolding lemma for `translateBoxConfig`. -/
theorem translateBoxConfig_def (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (b : triangularLattice)
    (ω₀ : BoxConfig N) :
    translateBoxConfig N hN l b ω₀ =
      boxRestrict N (translateConfig b (periodicExtend N hN l ω₀)) := by rfl

/-- `translateBoxConfig N hN l b` is measurable on `BoxConfig N`. -/
theorem measurable_translateBoxConfig (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (b : triangularLattice) :
    Measurable (translateBoxConfig N hN l b) :=
  (measurable_boxRestrict N).comp
    ((measurable_translateConfig b).comp (measurable_periodicExtend N hN l))

/-- `translateConfig b` preserves the periodic boundary condition `IsPeriodic N l`. -/
theorem isPeriodic_translateConfig {N : ℕ} {l : ℝ} (b : triangularLattice) {ω : Config}
    (hω : IsPeriodic N l ω) : IsPeriodic N l (translateConfig b ω) := by
  rw [isPeriodic_iff] at hω ⊢; intro x y
  rw [translateConfig_apply, translateConfig_apply, add_right_comm x (N • y) b, hω (x + b) y]; abel

/-- Periodic extension intertwines `translateBoxConfig N hN l b` with `translateConfig b`. -/
theorem periodicExtend_translateBoxConfig (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (b : triangularLattice)
    (ω₀ : BoxConfig N) :
    periodicExtend N hN l (translateBoxConfig N hN l b ω₀) =
      translateConfig b (periodicExtend N hN l ω₀) := by
  rw [translateBoxConfig_def]
  exact periodicExtend_boxRestrict hN
    (isPeriodic_translateConfig b (isPeriodic_periodicExtend N hN l ω₀))

/-- Semigroup law `ψ_{b₁} ∘ ψ_{b₂} = ψ_{b₁ + b₂}` for `translateConfig`. -/
theorem translateConfig_comp (b₁ b₂ : triangularLattice) (ω : Config) :
    translateConfig b₁ (translateConfig b₂ ω) = translateConfig (b₁ + b₂) ω := by
  ext x i; simp only [translateConfig_apply, PiLp.sub_apply]; rw [add_assoc]; ring

/-- On configurations pinned at the origin (`ω 0 = 0`), `translateConfig (-b)` is left-inverse to
`translateConfig b`. -/
theorem translateConfig_neg_cancel_of_zero (b : triangularLattice) {ω : Config} (h0 : ω 0 = 0) :
    translateConfig (-b) (translateConfig b ω) = ω := by
  rw [translateConfig_comp, neg_add_cancel]
  ext x; rw [translateConfig_apply, add_zero, h0, sub_zero]

/-- Semigroup law for `translateBoxConfig` on `BoxConfig N`. -/
theorem translateBoxConfig_comp (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (b₁ b₂ : triangularLattice)
    (ω₀ : BoxConfig N) :
    translateBoxConfig N hN l b₁ (translateBoxConfig N hN l b₂ ω₀) =
      translateBoxConfig N hN l (b₁ + b₂) ω₀ := by
  rw [translateBoxConfig_def, periodicExtend_translateBoxConfig, translateConfig_comp,
    ← translateBoxConfig_def]

/-- On finite-box configurations pinned at the origin (`ω₀ 0 = 0`), `translateBoxConfig N hN l (-b)`
cancels `translateBoxConfig N hN l b`. -/
theorem translateBoxConfig_neg_cancel_of_zero {N : ℕ} (hN : 1 ≤ N) (l : ℝ) (b : triangularLattice)
    {ω₀ : BoxConfig N} (h0 : ω₀ ⟨0, zero_mem_boxLattice hN⟩ = 0) :
    translateBoxConfig N hN l (-b) (translateBoxConfig N hN l b ω₀) = ω₀ := by
  rw [translateBoxConfig_def, periodicExtend_translateBoxConfig,
    translateConfig_neg_cancel_of_zero b (periodicExtend_zero_eq_zero hN l h0),
    boxRestrict_periodicExtend]

/-- Piecewise-affine extension commutes with `translateConfig b` via spatial shift by `b` and
subtraction of `ω b`. -/
theorem affineExt_translateConfig (b : triangularLattice) (ω : Config) (p : Plane) :
    affineExt (translateConfig b ω) p = affineExt ω (p + (b : Plane)) - ω b := by
  rcases mem_iUnion.mp (by rw [iUnion_closedTriangle]; trivial : p ∈ _) with ⟨x, hp⟩
  rcases mem_iUnion₂.mp hp with ⟨z, hz, s, t, hs, ht, hst, rfl⟩
  have hshift : (x : Plane) + s • z + t • planeMul tau z + (b : Plane) =
      ((x + b : triangularLattice) : Plane) + s • z + t • planeMul tau z := by
    rw [AddSubgroup.coe_add]; abel
  rw [affineExt_closedTriangle (translateConfig b ω) x hz hs ht hst, hshift,
    affineExt_closedTriangle ω (x + b) hz hs ht hst]
  simp only [translateConfig_apply]; rw [add_right_comm x _ b, add_right_comm x _ b]; module

/-- Per-triangle Jacobian of `translateConfig b ω` at `(x, z)` (`z ∈ {e1, tau}`) equals the
per-triangle Jacobian of `ω` at `(x + b, z)`. -/
theorem triJacobian_translateConfig (b : triangularLattice) (ω : Config) (x : triangularLattice)
    {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    triJacobian (translateConfig b ω) x z = triJacobian ω (x + b) z := by
  refine eq_of_toEuclideanLin_eq_on_edges hz ?_ ?_
  · rw [toEuclideanLin_triJacobian_self _ x hz, toEuclideanLin_triJacobian_self _ (x + b) hz,
      translateConfig_apply, translateConfig_apply, add_right_comm x _ b]; abel
  · rw [toEuclideanLin_triJacobian_tau_mul _ x hz, toEuclideanLin_triJacobian_tau_mul _ (x + b) hz,
      translateConfig_apply, translateConfig_apply, add_right_comm x _ b]; abel

private noncomputable def pinnedTranslateLin (N : ℕ) (hN : 1 ≤ N) (b : triangularLattice) :
    PinnedBoxConfig N →ₗ[ℝ] PinnedBoxConfig N where
  toFun u := unpinZero N (translateBoxConfig N hN 0 b (pinZero N u))
  map_add' u₁ u₂ := by
    ext r i
    simp only [unpinZero_apply, translateBoxConfig_def, boxRestrict_apply, translateConfig_apply,
      pinZero_add, periodicExtend_zero_add, Pi.add_apply, PiLp.add_apply, PiLp.sub_apply]
    ring
  map_smul' c u := by
    ext r i
    simp only [unpinZero_apply, translateBoxConfig_def, boxRestrict_apply, translateConfig_apply,
      pinZero_smul, periodicExtend_zero_smul, Pi.smul_apply, PiLp.smul_apply, PiLp.sub_apply,
      RingHom.id_apply, smul_eq_mul]
    ring

private lemma translateBoxConfig_zero_site (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (b : triangularLattice)
    (ω₀ : BoxConfig N) :
    translateBoxConfig N hN l b ω₀ ⟨0, zero_mem_boxLattice hN⟩ = 0 := by
  rw [translateBoxConfig_def, boxRestrict_apply, translateConfig_apply, zero_add, sub_self]

/-- The reference measure `refMeasure N` (`1 ≤ N`) is invariant under `translateBoxConfig N hN l b`
for every pressure parameter `l : ℝ` and lattice translation vector `b ∈ triangularLattice`. -/
theorem measurePreserving_translateBoxConfig (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (b : triangularLattice) :
    MeasurePreserving (translateBoxConfig N hN l b) (refMeasure N) (refMeasure N) := by
  set L := pinnedTranslateLin N hN b
  have hpow_iter : ∀ k : ℕ, ∀ u : PinnedBoxConfig N,
      (L ^ k) u = unpinZero N (translateBoxConfig N hN 0 (k • b) (pinZero N u)) := by
    intro k
    induction k with
    | zero =>
      intro u
      have htr0 : translateConfig 0 (periodicExtend N hN 0 (pinZero N u)) =
          periodicExtend N hN 0 (pinZero N u) := funext fun x ↦ by
        rw [translateConfig_apply, add_zero,
          periodicExtend_zero_eq_zero hN 0 (pinZero_zero_site hN u), sub_zero]
      rw [pow_zero, one_apply_eq_self, zero_nsmul, translateBoxConfig_def, htr0,
        boxRestrict_periodicExtend, unpinZero_pinZero]
    | succ k ih =>
      intro u; rw [pow_succ', mul_apply_eq_comp, ih u]
      change unpinZero N (translateBoxConfig N hN 0 b
        (pinZero N (unpinZero N (translateBoxConfig N hN 0 (k • b) (pinZero N u))))) = _
      rw [pinZero_unpinZero_of_zero hN (translateBoxConfig_zero_site N hN 0 (k • b) (pinZero N u)),
        translateBoxConfig_comp, add_comm b (k • b), ← succ_nsmul]
  have hpow : L ^ N = 1 := LinearMap.ext fun u ↦ by
    rw [hpow_iter N u, one_apply_eq_self]
    set ω := periodicExtend N hN 0 (pinZero N u)
    have hper : IsPeriodic N 0 ω := isPeriodic_periodicExtend N hN 0 (pinZero N u)
    have h0_ext : ω 0 = 0 := periodicExtend_zero_eq_zero hN 0 (pinZero_zero_site hN u)
    have htrN : translateConfig (N • b) ω = ω := funext fun x ↦ by
      rw [translateConfig_apply, hper x b, zero_mul, zero_smul, add_zero]
      have hNb : ω (N • b) = 0 := by
        have := hper 0 b; rwa [zero_add, zero_mul, zero_smul, add_zero, h0_ext] at this
      rw [hNb, sub_zero]
    rw [translateBoxConfig_def, htrN, boxRestrict_periodicExtend, unpinZero_pinZero]
  refine measurePreserving_refMeasure_of_pinned_affine hN
    (measurable_translateBoxConfig N hN l b) L (unpinZero N (translateBoxConfig N hN l b 0))
    (by omega : N ≠ 0) hpow fun u ↦ ?_
  have hsplit : translateBoxConfig N hN l b (pinZero N u) =
      translateBoxConfig N hN 0 b (pinZero N u) + translateBoxConfig N hN l b 0 := by
    ext r i; simp only [translateBoxConfig_def, boxRestrict_apply, translateConfig_apply,
      periodicExtend_eq_zero_add_const N hN l (pinZero N u), Pi.add_apply, PiLp.add_apply,
      PiLp.sub_apply]; ring
  conv_lhs =>
    rw [← pinZero_unpinZero_of_zero hN (translateBoxConfig_zero_site N hN l b (pinZero N u)),
      hsplit]
  rfl

/-! ### Lattice point-reflection symmetry `ϕ` -/

/-- Lattice point-reflection `ϕ` on `Config`, mapping `ω` to `x ↦ -ω (-x)`. -/
noncomputable def reflectConfig (ω : Config) : Config := fun x ↦ -ω (-x)

/-- Definitional unfolding lemma for `reflectConfig`. -/
theorem reflectConfig_def (ω : Config) (x : triangularLattice) :
    reflectConfig ω x = -ω (-x) := by rfl

@[simp, grind =] theorem reflectConfig_apply (ω : Config) (x : triangularLattice) :
    reflectConfig ω x = -ω (-x) := by rfl

@[simp] theorem reflectConfig_reflectConfig (ω : Config) :
    reflectConfig (reflectConfig ω) = ω := by ext x; simp

/-- `reflectConfig` is measurable with respect to the product Borel σ-field on `Config`. -/
theorem measurable_reflectConfig : Measurable reflectConfig :=
  measurable_pi_iff.mpr fun x ↦ (measurable_pi_apply (-x)).neg

/-- Finite-box point-reflection `ϕ` on `BoxConfig N` (`1 ≤ N`, side-length parameter `l`),
induced via periodic extension and restriction to `boxLattice N`. -/
noncomputable def reflectBoxConfig (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (ω₀ : BoxConfig N) : BoxConfig N :=
  boxRestrict N (reflectConfig (periodicExtend N hN l ω₀))

/-- Definitional unfolding lemma for `reflectBoxConfig`. -/
theorem reflectBoxConfig_def (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (ω₀ : BoxConfig N) :
    reflectBoxConfig N hN l ω₀ = boxRestrict N (reflectConfig (periodicExtend N hN l ω₀)) := by rfl

/-- `reflectBoxConfig N hN l` is measurable on `BoxConfig N`. -/
theorem measurable_reflectBoxConfig (N : ℕ) (hN : 1 ≤ N) (l : ℝ) :
    Measurable (reflectBoxConfig N hN l) :=
  (measurable_boxRestrict N).comp (measurable_reflectConfig.comp (measurable_periodicExtend N hN l))

/-- `reflectConfig` preserves the periodic boundary condition `IsPeriodic N l`. -/
theorem isPeriodic_reflectConfig {N : ℕ} {l : ℝ} {ω : Config} (hω : IsPeriodic N l ω) :
    IsPeriodic N l (reflectConfig ω) := by
  rw [isPeriodic_iff] at hω ⊢; intro x y
  rw [reflectConfig_apply, reflectConfig_apply, show -(x + N • y) = -x + N • (-y) by
    rw [neg_add, smul_neg], hω (-x) (-y), AddSubgroup.coe_neg, smul_neg]; abel

/-- Periodic extension intertwines `reflectBoxConfig N hN l` with `reflectConfig`. -/
theorem periodicExtend_reflectBoxConfig (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (ω₀ : BoxConfig N) :
    periodicExtend N hN l (reflectBoxConfig N hN l ω₀) =
      reflectConfig (periodicExtend N hN l ω₀) := by
  rw [reflectBoxConfig_def]
  exact periodicExtend_boxRestrict hN
    (isPeriodic_reflectConfig (isPeriodic_periodicExtend N hN l ω₀))

@[simp] theorem reflectBoxConfig_reflectBoxConfig (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (ω₀ : BoxConfig N) :
    reflectBoxConfig N hN l (reflectBoxConfig N hN l ω₀) = ω₀ := by
  rw [reflectBoxConfig_def, periodicExtend_reflectBoxConfig, reflectConfig_reflectConfig,
    boxRestrict_periodicExtend]

private lemma neg_mem_closedTriangle_tau_of_e1 {x : triangularLattice} {q : Plane}
    (hq : q ∈ closedTriangle x e1) : -q ∈ closedTriangle (-x - latticeElem 0 1) tau := by
  rcases hq with ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨1 - s - t, s, by linarith, hs, by linarith, ?_⟩
  rw [planeMul_e1, planeMul_tau_tau, AddSubgroup.coe_sub, AddSubgroup.coe_neg, coe_latticeElem,
    show latticePt 0 1 = tau by simp [latticePt_def]]; module

private lemma neg_mem_closedTriangle_e1_of_tau {x : triangularLattice} {q : Plane}
    (hq : q ∈ closedTriangle x tau) : -q ∈ closedTriangle (-x - latticeElem 0 1) e1 := by
  rcases hq with ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨t, 1 - s - t, ht, by linarith, by linarith, ?_⟩
  rw [planeMul_e1, planeMul_tau_tau, AddSubgroup.coe_sub, AddSubgroup.coe_neg, coe_latticeElem,
    show latticePt 0 1 = tau by simp [latticePt_def]]; module

private noncomputable def negConjAffineMap (A₀ : Plane →ᵃ[ℝ] Plane) : Plane →ᵃ[ℝ] Plane where
  toFun q := -A₀ (-q)
  linear := A₀.linear
  map_vadd' q v := by
    simp only [vadd_eq_add]
    have h := A₀.map_vadd (-q) (-v)
    simp only [vadd_eq_add, map_neg] at h
    rw [show -(v + q) = -v + -q by abel, h]; abel

/-- Piecewise-affine extension commutes with point-reflection: `ω̂_{ϕ(ω)}(p) = -ω̂(−p)`. -/
theorem affineExt_reflectConfig (ω : Config) (p : Plane) :
    affineExt (reflectConfig ω) p = -affineExt ω (-p) := by
  have heq : (fun q : Plane ↦ -affineExt ω (-q)) = affineExt (reflectConfig ω) := by
    refine (existsUnique_affineExt (reflectConfig ω)).unique ⟨?_, ?_⟩
      ⟨affineExt_coe_lattice (reflectConfig ω), fun x z hz ↦
        ⟨triAffineMap (reflectConfig ω) x z, fun q hq ↦
          affineExt_eq_affine_on_closedTriangle (reflectConfig ω) x hz hq⟩⟩
    · intro x
      rw [← AddSubgroup.coe_neg, affineExt_coe_lattice, reflectConfig_apply]
    · intro x z hz
      set y : triangularLattice := -x - latticeElem 0 1
      have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
      have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
      rcases hz with rfl | rfl
      · refine ⟨negConjAffineMap (triAffineMap ω y tau), fun q hq ↦ ?_⟩
        change -affineExt ω (-q) = -triAffineMap ω y tau (-q)
        rw [affineExt_eq_affine_on_closedTriangle ω y htau (neg_mem_closedTriangle_tau_of_e1 hq)]
        rfl
      · refine ⟨negConjAffineMap (triAffineMap ω y e1), fun q hq ↦ ?_⟩
        change -affineExt ω (-q) = -triAffineMap ω y e1 (-q)
        rw [affineExt_eq_affine_on_closedTriangle ω y he1 (neg_mem_closedTriangle_e1_of_tau hq)]
        rfl
  exact (congrFun heq p).symm

/-- Per-triangle Jacobian of `reflectConfig ω` on `openTriangle x e1` equals the per-triangle
Jacobian of `ω` on `openTriangle (-x - latticeElem 0 1) tau`. -/
theorem triJacobian_reflectConfig_e1 (ω : Config) (x : triangularLattice) :
    triJacobian (reflectConfig ω) x e1 = triJacobian ω (-x - latticeElem 0 1) tau := by
  have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
  have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
  have htau_add : (-x - latticeElem 0 1) + ⟨tau, mem_triangularLattice_of_mem_pair htau⟩ = -x := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_neg, coe_latticeElem,
      show latticePt 0 1 = tau by simp [latticePt_def]]
    abel
  refine eq_of_toEuclideanLin_eq_on_edges he1 ?_ ?_
  · rw [toEuclideanLin_triJacobian_self _ x he1]
    conv_rhs => rw [show e1 = tau - planeMul tau tau by rw [planeMul_tau_tau]; abel]
    rw [toEuclideanLin_triJacobian_sub ω (-x - latticeElem 0 1) htau,
      reflectConfig_apply, reflectConfig_apply]
    have h1 : -(x + ⟨e1, mem_triangularLattice_of_mem_pair he1⟩) =
        (-x - latticeElem 0 1) +
          ⟨planeMul tau tau, planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
            (mem_triangularLattice_of_mem_pair htau)⟩ := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_neg, AddSubgroup.coe_add, AddSubgroup.coe_sub, coe_latticeElem,
        planeMul_tau_tau, show latticePt 0 1 = tau by simp [latticePt_def]]
      abel
    rw [h1, htau_add]; abel
  · rw [toEuclideanLin_triJacobian_tau_mul _ x he1]
    conv_rhs => rw [planeMul_e1]
    rw [toEuclideanLin_triJacobian_self ω (-x - latticeElem 0 1) htau,
      reflectConfig_apply, reflectConfig_apply]
    have h1 : -(x + ⟨planeMul tau e1, planeMul_mem_triangularLattice_of_mem
        tau_mem_triangularLattice (mem_triangularLattice_of_mem_pair he1)⟩) =
        -x - latticeElem 0 1 := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_neg, AddSubgroup.coe_add, AddSubgroup.coe_sub, coe_latticeElem,
        planeMul_e1, show latticePt 0 1 = tau by simp [latticePt_def]]
      abel
    rw [h1, htau_add]; abel

/-- Per-triangle Jacobian of `reflectConfig ω` on `openTriangle x tau` equals the per-triangle
Jacobian of `ω` on `openTriangle (-x - latticeElem 0 1) e1`. -/
theorem triJacobian_reflectConfig_tau (ω : Config) (x : triangularLattice) :
    triJacobian (reflectConfig ω) x tau = triJacobian ω (-x - latticeElem 0 1) e1 := by
  have h := triJacobian_reflectConfig_e1 (reflectConfig ω) (-x - latticeElem 0 1)
  rw [reflectConfig_reflectConfig, show -(-x - latticeElem 0 1) - latticeElem 0 1 = x by abel] at h
  exact h.symm

private noncomputable def pinnedReflectLin (N : ℕ) (hN : 1 ≤ N) :
    PinnedBoxConfig N →ₗ[ℝ] PinnedBoxConfig N where
  toFun u := unpinZero N (reflectBoxConfig N hN 0 (pinZero N u))
  map_add' u₁ u₂ := by
    ext r i; simp only [unpinZero_apply, reflectBoxConfig_def, boxRestrict_apply,
      reflectConfig_apply, pinZero_add, periodicExtend_zero_add, Pi.add_apply, PiLp.add_apply,
      PiLp.neg_apply]; ring
  map_smul' c u := by
    ext r i; simp only [unpinZero_apply, reflectBoxConfig_def, boxRestrict_apply,
      reflectConfig_apply, pinZero_smul, periodicExtend_zero_smul, Pi.smul_apply, PiLp.smul_apply,
      PiLp.neg_apply, RingHom.id_apply, smul_eq_mul]; ring

private lemma reflectBoxConfig_zero_site_of_zero {N : ℕ} (hN : 1 ≤ N) (l : ℝ)
    {ω₀ : BoxConfig N} (h0 : ω₀ ⟨0, zero_mem_boxLattice hN⟩ = 0) :
    reflectBoxConfig N hN l ω₀ ⟨0, zero_mem_boxLattice hN⟩ = 0 := by
  rw [reflectBoxConfig_def, boxRestrict_apply, reflectConfig_apply, neg_zero,
    periodicExtend_zero_eq_zero hN l h0, neg_zero]

/-- The reference measure `refMeasure N` (`1 ≤ N`) is invariant under `reflectBoxConfig N hN l` for
every pressure parameter `l : ℝ`. -/
theorem measurePreserving_reflectBoxConfig (N : ℕ) (hN : 1 ≤ N) (l : ℝ) :
    MeasurePreserving (reflectBoxConfig N hN l) (refMeasure N) (refMeasure N) := by
  set L := pinnedReflectLin N hN
  have hpow : L ^ 2 = 1 := LinearMap.ext fun u ↦ by
    rw [sq, mul_apply_eq_comp, one_apply_eq_self]
    change unpinZero N (reflectBoxConfig N hN 0
      (pinZero N (unpinZero N (reflectBoxConfig N hN 0 (pinZero N u))))) = u
    rw [pinZero_unpinZero_of_zero hN
        (reflectBoxConfig_zero_site_of_zero hN 0 (pinZero_zero_site hN u)),
      reflectBoxConfig_reflectBoxConfig, unpinZero_pinZero]
  refine measurePreserving_refMeasure_of_pinned_affine hN
    (measurable_reflectBoxConfig N hN l) L (unpinZero N (reflectBoxConfig N hN l 0))
    (by norm_num : (2 : ℕ) ≠ 0) hpow fun u ↦ ?_
  have hsplit : reflectBoxConfig N hN l (pinZero N u) =
      reflectBoxConfig N hN 0 (pinZero N u) + reflectBoxConfig N hN l 0 := by
    ext r i; simp only [reflectBoxConfig_def, boxRestrict_apply, reflectConfig_apply,
      periodicExtend_eq_zero_add_const N hN l (pinZero N u), Pi.add_apply, PiLp.add_apply,
      PiLp.neg_apply]; ring
  conv_lhs =>
    rw [← pinZero_unpinZero_of_zero hN
        (reflectBoxConfig_zero_site_of_zero hN l (pinZero_zero_site hN u)), hsplit]
  rfl

end Papers.arxiv_1311_5523

end
