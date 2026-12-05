module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Existence of equilibrium
   for an abstract economy with private information and a countable space of actions",
   arXiv:1304.0375, https://arxiv.org/abs/1304.0375. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1304_0375.AbstractEconomy
public import Papers.arxiv_1304_0375.Correspondences
public import Papers.arxiv_1304_0375.SelectionDistributions

import Mathlib.Probability.Independence.Basic
import Papers.arxiv_1304_0375.EquilibriumExistence
import Papers.arxiv_1304_0375.YuZhangNash

/-!
# Non-Vacuity Witnesses and Sharpness Counterexamples for `arXiv:1304.0375`

This module constructs concrete `[0, 1]` Lebesgue probability-space witnesses and real-carrier
counterexamples for the equilibrium existence theorems and source-errata repairs in Monica Patriche,
*Existence of equilibrium for an abstract economy with private information and a countable space of
actions* (`arXiv:1304.0375`).

## Main declarations

- `Papers.«arxiv-1304.0375».unitIntervalMeasure`: Lebesgue probability measure restricted to
  $[0, 1] \subseteq \mathbb{R}$.
- `Papers.«arxiv-1304.0375».nonvacuity_yuZhang_nash_equilibrium_exists`: concrete two-player
  non-vacuity witness for Theorem 2 (`yuZhang_nash_equilibrium_exists`).
- `Papers.«arxiv-1304.0375».nonvacuity_exists_equilibrium_of_upperHemicontinuous`: concrete
  two-player witness for Repaired Theorem 3 (`exists_equilibrium_of_upperHemicontinuous`).
- `Papers.«arxiv-1304.0375».nonvacuity_exists_equilibrium_of_selector`: concrete two-player
  witness for Repaired Theorem 4 (`exists_equilibrium_of_selector`).
- `Papers.«arxiv-1304.0375».counterexample_lemma1_open_large_piece_fails_uhc`,
  `Papers.«arxiv-1304.0375».counterexample_selectionDistSet_empty_without_nonempty`,
  `Papers.«arxiv-1304.0375».counterexampleJointAtomlessMeasure`,
  `Papers.«arxiv-1304.0375».counterexample_joint_atomless_marginal_atomic_nonconvex`,
  `Papers.«arxiv-1304.0375».counterexample_no_equilibrium_without_alpha_subset_D`,
  `Papers.«arxiv-1304.0375».counterexample_no_equilibrium_without_irreflexivity`,
  `Papers.«arxiv-1304.0375».counterexampleNoMarginalAtomlessEconomy`,
  `Papers.«arxiv-1304.0375».counterexample_no_equilibrium_without_marginal_atomless`: real-carrier
  counterexamples establishing the necessity of each repaired hypothesis.
-/

public section

namespace Papers.arxiv_1304_0375

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal BoundedContinuousFunction Papers.arxiv_1304_0375

section CanonicalSpacesAndMeasures

/-- Lebesgue probability measure restricted to the unit interval $[0, 1] \subseteq \mathbb{R}$. -/
@[expose] noncomputable def unitIntervalMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

/-- `unitIntervalMeasure` is a probability measure on $\mathbb{R}$. -/
scoped instance instIsProbabilityMeasureUnitInterval :
    IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- `unitIntervalMeasure` is atomless. -/
scoped instance instIsAtomlessUnitInterval : IsAtomless unitIntervalMeasure :=
  IsAtomless.restrict measurableSet_Icc

private lemma finite_pair_real : Finite ({0, 1} : Set ℝ) :=
  Set.Finite.to_subtype (by simp)

private lemma finite_triple_real : Finite ({0, 1, 2} : Set ℝ) :=
  Set.Finite.to_subtype (by simp)

private lemma isOpen_lt_half_prob_eval {a₀ : ({0, 1, 2} : Set ℝ)}
    {K : Set (Fin 2 → ProbabilityMeasure ({0, 1, 2} : Set ℝ))} :
    IsOpen {p : K | (p.1 0 : Measure ({0, 1, 2} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞)} := by
  let _ : Finite ({0, 1, 2} : Set ℝ) := finite_triple_real
  let f₀ : ({0, 1, 2} : Set ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun a ↦ if a = a₀ then (1 : ℝ) else 0, continuous_of_discreteTopology⟩
  let φ : (Fin 2 → ProbabilityMeasure ({0, 1, 2} : Set ℝ)) → ℝ :=
    fun lam ↦ ∫ a, f₀ a ∂(lam 0 : Measure ({0, 1, 2} : Set ℝ))
  have hφ_cont : Continuous φ :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f₀).comp
      (continuous_apply 0)
  have hφ_eq : ∀ lam : Fin 2 → ProbabilityMeasure ({0, 1, 2} : Set ℝ),
      φ lam = ((lam 0 : Measure ({0, 1, 2} : Set ℝ)) {a₀}).toReal := by
    intro lam
    have hind : (fun a ↦ f₀ a) = Set.indicator {a₀} (fun _ ↦ (1 : ℝ)) := by
      ext a
      by_cases ha : a = a₀ <;> simp [f₀, ha]
    simp only [φ, hind]
    rw [integral_indicator (measurableSet_singleton a₀), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]
  have hset_eq :
      {p : K | (p.1 0 : Measure ({0, 1, 2} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞)} =
        (φ ∘ Subtype.val) ⁻¹' Set.Iio (1 / 2 : ℝ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Set.mem_Iio, hφ_eq]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    constructor
    · intro hlt
      rw [hhalf] at hlt
      simpa using ENNReal.toReal_strict_mono (by simp) hlt
    · intro hlt
      have hne_top : (p.1 0 : Measure ({0, 1, 2} : Set ℝ)) {a₀} ≠ ⊤ := measure_ne_top _ _
      have h2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlt
      rwa [ENNReal.ofReal_toReal hne_top, ← hhalf] at h2
  rw [hset_eq]
  exact isOpen_Iio.preimage (hφ_cont.comp continuous_subtype_val)

end CanonicalSpacesAndMeasures

section JointNonVacuityWitnesses

/-- Concrete two-player finite game with private information on `[0, 1]` Lebesgue signals/states
and binary action spaces `{0, 1} ⊆ ℝ`, with signal-dependent feasible sets and interactive,
state-dependent payoffs. -/
@[expose] noncomputable def exampleFiniteGame : FiniteGameWithPrivateInfo (Fin 2) where
  Z := fun _ ↦ ℝ
  X := fun _ ↦ ℝ
  A := fun _ ↦ ({0, 1} : Set ℝ)
  measZ := fun _ ↦ inferInstance
  measX := fun _ ↦ inferInstance
  metricA := fun _ ↦ inferInstance
  completeA := fun _ ↦
    let _ : IsClosed ({0, 1} : Set ℝ) := (by simp : ({0, 1} : Set ℝ).Finite).isClosed
    IsClosed.completeSpace_coe
  countableA := fun _ ↦ (by simp : ({0, 1} : Set ℝ).Finite).countable
  measA := fun _ ↦ inferInstance
  borelA := fun _ ↦ inferInstance
  D := fun i z ↦
    if i = 0 then
      if z ≤ 1 / 2 then Set.univ else {⟨0, by simp⟩}
    else
      if z ≤ 1 / 3 then {⟨1, by simp⟩} else Set.univ
  u := fun _ a x ↦ (a 0 : ℝ) * (a 1 : ℝ) + x
  μ := Measure.pi (fun _ : Fin 2 ↦ unitIntervalMeasure.prod unitIntervalMeasure)

/-- **Non-vacuity witness for Theorem 2 (`yuZhang_nash_equilibrium_exists`)**: the concrete
two-player game `exampleFiniteGame` with signal-dependent constraints and interactive,
state-dependent utilities admits a pure-strategy Nash equilibrium. -/
theorem nonvacuity_yuZhang_nash_equilibrium_exists :
    ∃ g : Fin 2 → ℝ → ({0, 1} : Set ℝ), IsPureNashEquilibrium exampleFiniteGame g := by
  let _ : Finite ({0, 1} : Set ℝ) := finite_pair_real
  let νp : Measure (ℝ × ℝ) := unitIntervalMeasure.prod unitIntervalMeasure
  have hνp_prob : IsProbabilityMeasure νp := inferInstance
  have hμ_prob : IsProbabilityMeasure exampleFiniteGame.μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ νp)
    infer_instance
  have hD_ne : ∀ i (z_i : exampleFiniteGame.Z i), (exampleFiniteGame.D i z_i).Nonempty := by
    intro i z
    dsimp [exampleFiniteGame] at z ⊢
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [↓reduceIte]
      split_ifs
      · exact ⟨⟨0, by simp⟩, Set.mem_univ _⟩
      · exact ⟨⟨0, by simp⟩, Set.mem_singleton _⟩
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      split_ifs
      · exact ⟨⟨1, by simp⟩, Set.mem_singleton _⟩
      · exact ⟨⟨1, by simp⟩, Set.mem_univ _⟩
  have hD_cpt : ∀ i (z_i : exampleFiniteGame.Z i), IsCompact (exampleFiniteGame.D i z_i) := by
    intro i z
    dsimp [exampleFiniteGame] at z ⊢
    exact (Set.toFinite _).isCompact
  have hD_meas : ∀ i, IsClosedMeasurable (exampleFiniteGame.D i) := by
    intro i C _
    dsimp [exampleFiniteGame] at C ⊢
    let p0 : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
    let p1 : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
    have hsub : ∀ y : ({0, 1} : Set ℝ), y = p0 ∨ y = p1 := fun ⟨y, hy⟩ ↦ by
      rcases Set.mem_insert_iff.mp hy with hy0 | hy1
      · exact Or.inl (Subtype.ext hy0)
      · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp hy1))
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have h0_eq : (fun z : ℝ ↦ if (0 : Fin 2) = 0 then
          (if z ≤ 1 / 2 then (Set.univ : Set ({0, 1} : Set ℝ)) else {⟨0, by simp⟩})
          else (if z ≤ 1 / 3 then {⟨1, by simp⟩} else Set.univ)) =
          fun z : ℝ ↦ if z ≤ 1 / 2 then Set.univ else {p0} := by
        funext z
        simp only [↓reduceIte]
        rfl
      rw [h0_eq]
      by_cases hp0 : p0 ∈ C
      · have heq : lowerInverse (fun z : ℝ ↦ if z ≤ 1 / 2 then Set.univ else {p0}) C =
            Set.univ := by
          ext t
          simp only [mem_lowerInverse_iff, Set.mem_univ, iff_true]
          refine ⟨p0, ?_, hp0⟩
          split_ifs <;> simp
        rw [heq]
        exact MeasurableSet.univ
      · by_cases hp1 : p1 ∈ C
        · have heq : lowerInverse (fun z : ℝ ↦ if z ≤ 1 / 2 then Set.univ else {p0}) C =
              Set.Iic (1 / 2 : ℝ) := by
            ext t
            simp only [mem_lowerInverse_iff, Set.mem_Iic]
            split_ifs with h
            · exact iff_of_true ⟨p1, Set.mem_univ _, hp1⟩ h
            · refine iff_of_false (fun ⟨y, hyD, hyC⟩ ↦ hp0 ?_) h
              rw [Set.mem_singleton_iff.mp hyD] at hyC
              exact hyC
          rw [heq]
          change MeasurableSet (Set.Iic (1 / 2 : ℝ))
          exact measurableSet_Iic
        · have heq :
              lowerInverse (fun z : ℝ ↦ if z ≤ 1 / 2 then Set.univ else {p0}) C = ∅ := by
            ext t
            simp only [mem_lowerInverse_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨y, -, hyC⟩
            rcases hsub y with rfl | rfl <;> contradiction
          rw [heq]
          exact MeasurableSet.empty
    · have h1_eq : (fun z : ℝ ↦ if (1 : Fin 2) = 0 then
          (if z ≤ 1 / 2 then (Set.univ : Set ({0, 1} : Set ℝ)) else {⟨0, by simp⟩})
          else (if z ≤ 1 / 3 then {⟨1, by simp⟩} else Set.univ)) =
          fun z : ℝ ↦ if z ≤ 1 / 3 then {p1} else Set.univ := by
        funext z
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
        rfl
      rw [h1_eq]
      by_cases hp1 : p1 ∈ C
      · have heq : lowerInverse (fun z : ℝ ↦ if z ≤ 1 / 3 then {p1} else Set.univ) C =
            Set.univ := by
          ext t
          simp only [mem_lowerInverse_iff, Set.mem_univ, iff_true]
          refine ⟨p1, ?_, hp1⟩
          split_ifs <;> simp
        rw [heq]
        exact MeasurableSet.univ
      · by_cases hp0 : p0 ∈ C
        · have heq : lowerInverse (fun z : ℝ ↦ if z ≤ 1 / 3 then {p1} else Set.univ) C =
              (Set.Iic (1 / 3 : ℝ))ᶜ := by
            ext t
            simp only [mem_lowerInverse_iff, Set.mem_compl_iff, Set.mem_Iic]
            split_ifs with h
            · refine iff_of_false (fun ⟨y, hyD, hyC⟩ ↦ hp1 ?_) (not_not.mpr h)
              rw [Set.mem_singleton_iff.mp hyD] at hyC
              exact hyC
            · exact iff_of_true ⟨p0, Set.mem_univ _, hp0⟩ h
          rw [heq]
          change MeasurableSet (Set.Iic (1 / 3 : ℝ))ᶜ
          exact measurableSet_Iic.compl
        · have heq :
              lowerInverse (fun z : ℝ ↦ if z ≤ 1 / 3 then {p1} else Set.univ) C = ∅ := by
            ext t
            simp only [mem_lowerInverse_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨y, -, hyC⟩
            rcases hsub y with rfl | rfl <;> contradiction
          rw [heq]
          exact MeasurableSet.empty
  have ha : ∀ i, IsAtomless
      (exampleFiniteGame.μ.map fun ω : ∀ j, exampleFiniteGame.Z j × exampleFiniteGame.X j ↦
        (ω i).1) := by
    intro i
    have hmp : MeasurePreserving (fun ω : ∀ j : Fin 2, ℝ × ℝ ↦ (ω i).1)
        exampleFiniteGame.μ unitIntervalMeasure :=
      measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin 2 ↦ νp) i)
    change IsAtomless (exampleFiniteGame.μ.map fun ω : ∀ j : Fin 2, ℝ × ℝ ↦ (ω i).1)
    rw [hmp.map_eq]
    exact instIsAtomlessUnitInterval
  have hb : ∀ i, ProbabilityTheory.iIndep
      (fun j : Fin 2 ↦ if j = i then
        MeasurableSpace.comap
          (fun ω : ∀ k, exampleFiniteGame.Z k × exampleFiniteGame.X k ↦ ω i) inferInstance
      else
        MeasurableSpace.comap
          (fun ω : ∀ k, exampleFiniteGame.Z k × exampleFiniteGame.X k ↦ (ω j).1) inferInstance)
      exampleFiniteGame.μ := by
    intro i
    have hcoord : ProbabilityTheory.iIndepFun
        (fun (j : Fin 2) (ω : ∀ k : Fin 2, ℝ × ℝ) ↦ ω j) exampleFiniteGame.μ :=
      ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
    refine ProbabilityTheory.iIndep_of_iIndep_of_le hcoord.iIndep fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      exact le_rfl
    · simp only [hj, ↓reduceIte]
      change MeasurableSpace.comap (Prod.fst ∘ (fun ω : ∀ k : Fin 2, ℝ × ℝ ↦ ω j)) inferInstance ≤
        MeasurableSpace.comap (fun ω : ∀ k : Fin 2, ℝ × ℝ ↦ ω j) inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hc_cont : ∀ i (x_i : exampleFiniteGame.X i),
      Continuous (fun a : ∀ j, exampleFiniteGame.A j ↦ exampleFiniteGame.u i a x_i) := by
    intro i x_i
    let x_i' : ℝ := x_i
    change Continuous (fun a : Fin 2 → ({0, 1} : Set ℝ) ↦ (a 0 : ℝ) * (a 1 : ℝ) + x_i')
    exact ((continuous_subtype_val.comp (continuous_apply 0)).mul
      (continuous_subtype_val.comp (continuous_apply 1))).add continuous_const
  have hc_meas : ∀ i (a : ∀ j, exampleFiniteGame.A j),
      Measurable (exampleFiniteGame.u i a) := by
    intro i a
    let a' : Fin 2 → ({0, 1} : Set ℝ) := a
    change Measurable (fun x : ℝ ↦ (a' 0 : ℝ) * (a' 1 : ℝ) + x)
    exact measurable_const.add measurable_id
  have hd_ui : ∀ i, ∃ h : (∀ j, exampleFiniteGame.Z j × exampleFiniteGame.X j) → ℝ,
      Integrable h exampleFiniteGame.μ ∧
      ∀ᵐ ω ∂exampleFiniteGame.μ, ∀ a : ∀ j, exampleFiniteGame.A j,
        |exampleFiniteGame.u i a (ω i).2| ≤ h ω := by
    intro i
    refine ⟨fun _ ↦ (2 : ℝ), integrable_const (2 : ℝ), ?_⟩
    have hmp₂ : MeasurePreserving (fun ω : Fin 2 → ℝ × ℝ ↦ (ω i).2)
        exampleFiniteGame.μ unitIntervalMeasure :=
      measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin 2 ↦ νp) i)
    have hae_icc : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have hae_ω : ∀ᵐ ω ∂exampleFiniteGame.μ, ((ω i).2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      change ∀ᵐ ω : Fin 2 → ℝ × ℝ ∂exampleFiniteGame.μ, (ω i).2 ∈ Set.Icc (0 : ℝ) 1
      exact hmp₂.quasiMeasurePreserving.tendsto_ae.eventually hae_icc
    filter_upwards [hae_ω] with ω hω a
    let a' : Fin 2 → ({0, 1} : Set ℝ) := a
    let ω' : Fin 2 → ℝ × ℝ := ω
    have hω' : (ω' i).2 ∈ Set.Icc (0 : ℝ) 1 := hω
    have ha0 : |(a' 0 : ℝ)| ≤ 1 := by
      have hm := (a' 0).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    have ha1 : |(a' 1 : ℝ)| ≤ 1 := by
      have hm := (a' 1).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    have hprod : |(a' 0 : ℝ) * (a' 1 : ℝ)| ≤ 1 := by
      rw [abs_mul]
      calc |(a' 0 : ℝ)| * |(a' 1 : ℝ)| ≤ 1 * 1 := mul_le_mul ha0 ha1 (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hx : |(ω' i).2| ≤ 1 := abs_le.mpr ⟨by linarith [hω'.1], hω'.2⟩
    change |(a' 0 : ℝ) * (a' 1 : ℝ) + (ω' i).2| ≤ 2
    calc |(a' 0 : ℝ) * (a' 1 : ℝ) + (ω' i).2|
        ≤ |(a' 0 : ℝ) * (a' 1 : ℝ)| + |(ω' i).2| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add hprod hx
      _ = 2 := by norm_num
  exact yuZhang_nash_equilibrium_exists exampleFiniteGame hD_ne hD_cpt hD_meas
    ha hb hc_cont hc_meas hd_ui

/-- Concrete two-player abstract economy with private information on `[0, 1]` Lebesgue signals
and action spaces `{0, 1, 2} ⊆ ℝ`, signal-dependent feasible sets `D`, genuinely `λ`-dependent
constraints `α ⊆ D`, and nonempty preferences `P = {2}` outside `D`. -/
@[expose] noncomputable def exampleAbstractEconomy : AbstractEconomyWithPrivateInfo (Fin 2) where
  Z := fun _ ↦ ℝ
  A := fun _ ↦ ({0, 1, 2} : Set ℝ)
  measZ := fun _ ↦ inferInstance
  metricA := fun _ ↦ inferInstance
  completeA := fun _ ↦
    let _ : IsClosed ({0, 1, 2} : Set ℝ) := (by simp : ({0, 1, 2} : Set ℝ).Finite).isClosed
    IsClosed.completeSpace_coe
  countableA := fun _ ↦ (by simp : ({0, 1, 2} : Set ℝ).Finite).countable
  measA := fun _ ↦ inferInstance
  borelA := fun _ ↦ inferInstance
  μ := Measure.pi (fun _ : Fin 2 ↦ unitIntervalMeasure)
  D := fun _ z ↦ if z ≤ 1 / 2 then {⟨0, by simp⟩, ⟨1, by simp⟩} else {⟨1, by simp⟩}
  α := fun _ z lam ↦
    if (lam 0 : Measure ({0, 1, 2} : Set ℝ)) {⟨0, by simp⟩} < (1 / 2 : ℝ≥0∞) then
      {⟨1, by simp⟩}
    else
      if z ≤ 1 / 2 then {⟨0, by simp⟩, ⟨1, by simp⟩} else {⟨1, by simp⟩}
  P := fun _ _ _ ↦ {⟨2, by simp⟩}

scoped instance instIsProbabilityMeasureExampleEconomy :
    IsProbabilityMeasure exampleAbstractEconomy.μ := by
  change IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure)
  infer_instance

private lemma exampleEconomy_marginal_atomless (i : Fin 2) :
    IsAtomless (exampleAbstractEconomy.μ.map fun ω : ∀ j, exampleAbstractEconomy.Z j ↦ ω i) := by
  have hmp : MeasurePreserving (fun ω : ∀ j : Fin 2, ℝ ↦ ω i)
      exampleAbstractEconomy.μ unitIntervalMeasure :=
    measurePreserving_eval (fun _ : Fin 2 ↦ unitIntervalMeasure) i
  change IsAtomless (exampleAbstractEconomy.μ.map fun ω : ∀ j : Fin 2, ℝ ↦ ω i)
  rw [hmp.map_eq]
  exact instIsAtomlessUnitInterval

private lemma exampleEconomy_D_ne (i : Fin 2) (z : exampleAbstractEconomy.Z i) :
    (exampleAbstractEconomy.D i z).Nonempty := by
  dsimp [exampleAbstractEconomy] at z ⊢
  split_ifs
  · exact ⟨⟨1, by simp⟩, by simp⟩
  · exact ⟨⟨1, by simp⟩, by simp⟩

private lemma exampleEconomy_D_cpt (i : Fin 2) (z : exampleAbstractEconomy.Z i) :
    IsCompact (exampleAbstractEconomy.D i z) := by
  let _ : Finite ({0, 1, 2} : Set ℝ) := finite_triple_real
  dsimp [exampleAbstractEconomy] at z ⊢
  exact (Set.toFinite _).isCompact

private lemma exampleEconomy_D_meas (_i : Fin 2) :
    IsClosedMeasurable (exampleAbstractEconomy.D _i) := by
  let _ : Finite ({0, 1, 2} : Set ℝ) := finite_triple_real
  let e0 : ({0, 1, 2} : Set ℝ) := ⟨0, by simp⟩
  let e1 : ({0, 1, 2} : Set ℝ) := ⟨1, by simp⟩
  change IsClosedMeasurable
    (fun t : ℝ ↦ if t ≤ 1 / 2 then ({e0, e1} : Set ({0, 1, 2} : Set ℝ)) else {e1})
  refine isClosedMeasurable_of_forall_mem_countable fun y ↦ ?_
  rcases y with ⟨y, hy⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · have heq : {t : ℝ | e0 ∈
        (if t ≤ 1 / 2 then ({e0, e1} : Set ({0, 1, 2} : Set ℝ)) else {e1})} =
        Set.Iic (1 / 2 : ℝ) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      split_ifs with h
      · exact iff_of_true (by simp) h
      · refine iff_of_false (fun hs ↦ ?_) h
        have h01 : (0 : ℝ) = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hs)
        norm_num at h01
    rw [heq]
    exact measurableSet_Iic
  · have heq : {t : ℝ | e1 ∈
        (if t ≤ 1 / 2 then ({e0, e1} : Set ({0, 1, 2} : Set ℝ)) else {e1})} =
        Set.univ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      split_ifs <;> simp
    rw [heq]
    exact MeasurableSet.univ
  · have heq : {t : ℝ | (⟨2, by simp⟩ : ({0, 1, 2} : Set ℝ)) ∈
        (if t ≤ 1 / 2 then ({e0, e1} : Set ({0, 1, 2} : Set ℝ)) else {e1})} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> intro hs
      · rcases Set.mem_insert_iff.mp hs with h20 | h21
        · have : (2 : ℝ) = 0 := congrArg Subtype.val h20
          norm_num at this
        · have : (2 : ℝ) = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp h21)
          norm_num at this
      · have : (2 : ℝ) = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hs)
        norm_num at this
    rw [heq]
    exact MeasurableSet.empty

private lemma exampleEconomy_α_ne (i : Fin 2) (z : exampleAbstractEconomy.Z i)
    (lam : ∀ j, ProbabilityMeasure (exampleAbstractEconomy.A j)) :
    (exampleAbstractEconomy.α i z lam).Nonempty := by
  dsimp [exampleAbstractEconomy] at z ⊢
  split_ifs
  · exact ⟨⟨1, by simp⟩, by simp⟩
  · exact ⟨⟨1, by simp⟩, by simp⟩
  · exact ⟨⟨1, by simp⟩, by simp⟩

private lemma exampleEconomy_α_cpt (i : Fin 2) (z : exampleAbstractEconomy.Z i)
    (lam : ∀ j, ProbabilityMeasure (exampleAbstractEconomy.A j)) :
    IsCompact (exampleAbstractEconomy.α i z lam) := by
  let _ : Finite ({0, 1, 2} : Set ℝ) := finite_triple_real
  dsimp [exampleAbstractEconomy] at z ⊢
  exact (Set.toFinite _).isCompact

private lemma exampleEconomy_α_sub (i : Fin 2) (z : exampleAbstractEconomy.Z i)
    (lam : ∀ j, ProbabilityMeasure (exampleAbstractEconomy.A j)) :
    exampleAbstractEconomy.α i z lam ⊆ exampleAbstractEconomy.D i z := by
  let lam' : Fin 2 → ProbabilityMeasure ({0, 1, 2} : Set ℝ) := lam
  let z' : ℝ := z
  change (if (lam' 0 : Measure ({0, 1, 2} : Set ℝ)) {⟨0, by simp⟩} < (1 / 2 : ℝ≥0∞) then
      ({⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ))
    else if z' ≤ 1 / 2 then {⟨0, by simp⟩, ⟨1, by simp⟩} else {⟨1, by simp⟩}) ⊆
      (if z' ≤ 1 / 2 then ({⟨0, by simp⟩, ⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ))
        else {⟨1, by simp⟩})
  split_ifs <;> simp

private lemma exampleEconomy_α_meas (i : Fin 2)
    (lam : ∀ j, ProbabilityMeasure (exampleAbstractEconomy.A j)) :
    IsClosedMeasurable (fun z ↦ exampleAbstractEconomy.α i z lam) := by
  let lam' : ∀ _ : Fin 2, ProbabilityMeasure ({0, 1, 2} : Set ℝ) := lam
  by_cases hlt : (lam' 0 : Measure ({0, 1, 2} : Set ℝ)) {⟨0, by simp⟩} < (1 / 2 : ℝ≥0∞)
  · have heq : (fun z ↦ exampleAbstractEconomy.α i z lam) =
        fun _ : exampleAbstractEconomy.Z i ↦
          ({⟨1, by simp⟩} : Set (exampleAbstractEconomy.A i)) := by
      ext z a
      let z' : ℝ := z
      let a' : ({0, 1, 2} : Set ℝ) := a
      change a' ∈ (if (lam' 0 : Measure ({0, 1, 2} : Set ℝ)) {⟨0, by simp⟩} < (1 / 2 : ℝ≥0∞) then
        ({⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ))
        else if z' ≤ 1 / 2 then {⟨0, by simp⟩, ⟨1, by simp⟩} else {⟨1, by simp⟩}) ↔
        a' ∈ ({⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ))
      simp only [hlt, ↓reduceIte]
    rw [heq]
    exact isClosedMeasurable_const _
  · have heq : (fun z ↦ exampleAbstractEconomy.α i z lam) = exampleAbstractEconomy.D i := by
      ext z a
      let z' : ℝ := z
      let a' : ({0, 1, 2} : Set ℝ) := a
      change a' ∈ (if (lam' 0 : Measure ({0, 1, 2} : Set ℝ)) {⟨0, by simp⟩} < (1 / 2 : ℝ≥0∞) then
        ({⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ))
        else if z' ≤ 1 / 2 then {⟨0, by simp⟩, ⟨1, by simp⟩} else {⟨1, by simp⟩}) ↔
        a' ∈ (if z' ≤ 1 / 2 then ({⟨0, by simp⟩, ⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ))
          else {⟨1, by simp⟩})
      simp only [hlt, ↓reduceIte]
    rw [heq]
    exact exampleEconomy_D_meas i

private lemma exampleEconomy_α_uhc (i : Fin 2) (z : exampleAbstractEconomy.Z i) :
    UpperHemicontinuousOn (fun lam ↦ exampleAbstractEconomy.α i z lam)
      (Set.pi Set.univ fun j ↦
        selectionDistSet
          (exampleAbstractEconomy.μ.map fun ω : ∀ k, exampleAbstractEconomy.Z k ↦ ω j)
          (exampleAbstractEconomy.D j)) := by
  classical
  let K : Set (Fin 2 → ProbabilityMeasure ({0, 1, 2} : Set ℝ)) :=
    Set.pi Set.univ fun j ↦
      selectionDistSet
        (exampleAbstractEconomy.μ.map fun ω : ∀ k, exampleAbstractEconomy.Z k ↦ ω j)
        (exampleAbstractEconomy.D j)
  let A : Set (Fin 2 → ProbabilityMeasure ({0, 1, 2} : Set ℝ)) :=
    {lam | (lam 0 : Measure ({0, 1, 2} : Set ℝ)) {⟨0, by simp⟩} < (1 / 2 : ℝ≥0∞)}
  have hA_open : IsOpen {p : K | p.1 ∈ A} := isOpen_lt_half_prob_eval
  have hF₁ : UpperHemicontinuousOn (fun _ ↦ exampleAbstractEconomy.D i z) K :=
    (UpperHemicontinuous.of_forall_isOpen
      fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h).upperHemicontinuousOn K
  have hF₂ : UpperHemicontinuousOn
      (fun _ ↦ ({⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ))) (K ∩ A) :=
    (UpperHemicontinuous.of_forall_isOpen
      fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h).upperHemicontinuousOn (K ∩ A)
  have hsub : ∀ lam ∈ K ∩ A,
      ({⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ)) ⊆ exampleAbstractEconomy.D i z := fun _ _ ↦ by
    dsimp [exampleAbstractEconomy] at z ⊢
    split_ifs <;> simp
  have heq : (fun lam ↦ exampleAbstractEconomy.α i z lam) =
      fun lam ↦ if lam ∈ A then ({⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ)) else
        exampleAbstractEconomy.D i z := rfl
  change UpperHemicontinuousOn (fun lam ↦ exampleAbstractEconomy.α i z lam) K
  rw [heq]
  exact upperHemicontinuousOn_piecewise_of_subset hA_open hF₁ hF₂ hsub

private lemma exampleEconomy_inter_empty (i : Fin 2) (z : exampleAbstractEconomy.Z i)
    (lam : ∀ j, ProbabilityMeasure (exampleAbstractEconomy.A j)) :
    exampleAbstractEconomy.α i z lam ∩ exampleAbstractEconomy.P i z lam = ∅ := by
  ext a
  have hsub := exampleEconomy_α_sub i z lam
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro haα haP
  have haD := hsub haα
  let a' : ({0, 1, 2} : Set ℝ) := a
  let z' : ℝ := z
  have haP' : a' ∈ ({⟨2, by simp⟩} : Set ({0, 1, 2} : Set ℝ)) := haP
  have ha2 : (a' : ℝ) = 2 := congrArg Subtype.val (Set.mem_singleton_iff.mp haP')
  have haD' : a' ∈ if z' ≤ 1 / 2 then
      ({⟨0, by simp⟩, ⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ))
    else {⟨1, by simp⟩} := haD
  split_ifs at haD'
  · rcases Set.mem_insert_iff.mp haD' with h0 | h1
    · have h0' : (a' : ℝ) = 0 := congrArg Subtype.val h0
      linarith
    · have h1' : (a' : ℝ) = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp h1)
      linarith
  · have h1' : (a' : ℝ) = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp haD')
    linarith

private lemma exampleEconomy_P_irrefl (i : Fin 2) (z : exampleAbstractEconomy.Z i)
    (g : ∀ j, exampleAbstractEconomy.Z j → exampleAbstractEconomy.A j)
    (hg : ∀ j, IsFeasibleStrategy (exampleAbstractEconomy.D j) (g j)) :
    g i z ∉ exampleAbstractEconomy.P i z
      (fun j ↦ strategyActionDist exampleAbstractEconomy.μ j (g j) (hg j).1) := by
  intro hmem
  have hgD := (hg i).2 z
  let a' : ({0, 1, 2} : Set ℝ) := g i z
  let z' : ℝ := z
  have hmem' : a' ∈ ({⟨2, by simp⟩} : Set ({0, 1, 2} : Set ℝ)) := hmem
  have hg2 : (a' : ℝ) = 2 := congrArg Subtype.val (Set.mem_singleton_iff.mp hmem')
  have hgD' : a' ∈ if z' ≤ 1 / 2 then
      ({⟨0, by simp⟩, ⟨1, by simp⟩} : Set ({0, 1, 2} : Set ℝ))
    else {⟨1, by simp⟩} := hgD
  split_ifs at hgD'
  · rcases Set.mem_insert_iff.mp hgD' with h0 | h1
    · have h0' : (a' : ℝ) = 0 := congrArg Subtype.val h0
      linarith
    · have h1' : (a' : ℝ) = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp h1)
      linarith
  · have h1' : (a' : ℝ) = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hgD')
    linarith

private lemma exampleEconomy_U_closed (i : Fin 2) (z : exampleAbstractEconomy.Z i) :
    IsClosed {p : Set.pi Set.univ (fun j ↦
      selectionDistSet
        (exampleAbstractEconomy.μ.map fun ω : ∀ k, exampleAbstractEconomy.Z k ↦ ω j)
        (exampleAbstractEconomy.D j)) |
          exampleAbstractEconomy.α i z p.1 ∩ exampleAbstractEconomy.P i z p.1 = ∅} := by
  have heq : {p : Set.pi Set.univ (fun j ↦
      selectionDistSet
        (exampleAbstractEconomy.μ.map fun ω : ∀ k, exampleAbstractEconomy.Z k ↦ ω j)
        (exampleAbstractEconomy.D j)) |
          exampleAbstractEconomy.α i z p.1 ∩ exampleAbstractEconomy.P i z p.1 = ∅} = Set.univ := by
    ext p
    simp [exampleEconomy_inter_empty]
  rw [heq]
  exact isClosed_univ

/-- **Non-vacuity witness for Repaired Theorem 3 (`exists_equilibrium_of_upperHemicontinuous`)**:
the concrete two-player abstract economy `exampleAbstractEconomy` with signal-dependent `D`,
`λ`-dependent constraint `α ⊆ D`, and nonempty preference `P` admits an equilibrium. -/
theorem nonvacuity_exists_equilibrium_of_upperHemicontinuous :
    ∃ g : Fin 2 → ℝ → ({0, 1, 2} : Set ℝ), IsEquilibrium exampleAbstractEconomy g := by
  let _ : Finite ({0, 1, 2} : Set ℝ) := finite_triple_real
  have : ∀ i, IsAtomless (exampleAbstractEconomy.μ.map
      fun ω : ∀ j, exampleAbstractEconomy.Z j ↦ ω i) := exampleEconomy_marginal_atomless
  exact exists_equilibrium_of_upperHemicontinuous exampleAbstractEconomy
    exampleEconomy_D_ne exampleEconomy_D_cpt exampleEconomy_D_meas
    (fun i z lam _ ↦ exampleEconomy_α_ne i z lam)
    (fun i z lam _ ↦ exampleEconomy_α_cpt i z lam)
    (fun i z lam _ ↦ exampleEconomy_α_sub i z lam)
    (fun i lam _ ↦ exampleEconomy_α_meas i lam)
    exampleEconomy_α_uhc
    (fun i z lam _ ↦ by
      dsimp [exampleAbstractEconomy] at z ⊢
      exact (Set.toFinite _).isCompact)
    (fun _ _ _ ↦ isClosedMeasurable_const _)
    (fun _ _ ↦ (UpperHemicontinuous.of_forall_isOpen
      fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h).upperHemicontinuousOn _)
    exampleEconomy_P_irrefl
    exampleEconomy_U_closed

/-- **Non-vacuity witness for Repaired Theorem 4 (`exists_equilibrium_of_selector`)**: the same
concrete two-player abstract economy `exampleAbstractEconomy` admits an equilibrium via the
selector theorem with `G i z lam = α i z lam ∩ P i z lam`. -/
theorem nonvacuity_exists_equilibrium_of_selector :
    ∃ g : Fin 2 → ℝ → ({0, 1, 2} : Set ℝ), IsEquilibrium exampleAbstractEconomy g := by
  let _ : Finite ({0, 1, 2} : Set ℝ) := finite_triple_real
  have : ∀ i, IsAtomless (exampleAbstractEconomy.μ.map
      fun ω : ∀ j, exampleAbstractEconomy.Z j ↦ ω i) := exampleEconomy_marginal_atomless
  let G : ∀ i : Fin 2, exampleAbstractEconomy.Z i →
      (∀ j, ProbabilityMeasure (exampleAbstractEconomy.A j)) →
      Set (exampleAbstractEconomy.A i) :=
    fun i z lam ↦ exampleAbstractEconomy.α i z lam ∩ exampleAbstractEconomy.P i z lam
  exact exists_equilibrium_of_selector exampleAbstractEconomy G
    exampleEconomy_D_ne exampleEconomy_D_cpt exampleEconomy_D_meas
    (fun i z lam _ ↦ exampleEconomy_α_ne i z lam)
    (fun i z lam _ ↦ exampleEconomy_α_cpt i z lam)
    (fun i z lam _ ↦ exampleEconomy_α_sub i z lam)
    (fun i lam _ ↦ exampleEconomy_α_meas i lam)
    exampleEconomy_α_uhc
    (fun _ _ _ _ ↦ Subset.rfl)
    (fun _ _ _ _ h ↦ h)
    (fun i z lam _ _ ↦ by
      dsimp [G, exampleAbstractEconomy] at z ⊢
      exact (Set.toFinite _).isCompact)
    (fun i lam _ ↦ by
      have heq : (fun z ↦ G i z lam) = fun _ ↦ ∅ := by
        ext z a
        simp [G, exampleEconomy_inter_empty]
      rw [heq]
      exact isClosedMeasurable_const ∅)
    (fun i z ↦ by
      rw [upperHemicontinuousOn_iff_forall_isOpen]
      intro lam hlam
      exact absurd hlam.2 (by simp [exampleEconomy_inter_empty]))
    (fun i z g hg hmem ↦ exampleEconomy_P_irrefl i z g hg hmem.2)
    exampleEconomy_U_closed

end JointNonVacuityWitnesses

section ErrataCounterexamples

/-- **Counterexample for the reversed open/closed placement in Theorems 3(f) and 4(f)**
(sharpness of Lemma 1): Lemma 1 requires the smaller correspondence `F₂` to sit on the open
piece `A` and the larger `F₁` on `Aᶜ`, whereas Theorems 3(f) and 4(f) assume `U_i` is open
(putting the larger `α_i` on the open set `U_i` and the smaller `α_i ∩ P_i` / `G_i` on `U_iᶜ`).
When the larger `F₁ _ = Set.univ` sits on open `A = Set.Ioo (0 : ℝ) 2` and `F₂ _ = {a₀}` on
`Aᶜ`, the piecewise correspondence fails upper hemicontinuity at `0`. -/
theorem counterexample_lemma1_open_large_piece_fails_uhc :
    let a₀ : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
    let A : Set ℝ := Set.Ioo (0 : ℝ) 2
    let F₁ : ℝ → Set ({0, 1} : Set ℝ) := fun _ ↦ Set.univ
    let F₂ : ℝ → Set ({0, 1} : Set ℝ) := fun _ ↦ {a₀}
    IsOpen A ∧ UpperHemicontinuous F₁ ∧ UpperHemicontinuous F₂ ∧
      (∀ x ∈ A, F₂ x ⊆ F₁ x) ∧
      ¬ UpperHemicontinuous (fun x ↦ if x ∈ A then F₁ x else F₂ x) := by
  let _ : Finite ({0, 1} : Set ℝ) := finite_pair_real
  let a₀ : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let a₁ : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
  let A : Set ℝ := Set.Ioo (0 : ℝ) 2
  let F₁ : ℝ → Set ({0, 1} : Set ℝ) := fun _ ↦ Set.univ
  let F₂ : ℝ → Set ({0, 1} : Set ℝ) := fun _ ↦ {a₀}
  refine ⟨isOpen_Ioo,
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h,
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h,
    fun _ _ _ _ ↦ Set.mem_univ _, fun huhc ↦ ?_⟩
  have hV_open : IsOpen ({a₀} : Set ({0, 1} : Set ℝ)) := isOpen_discrete _
  have h0_mem : (0 : ℝ) ∉ A := by simp [A]
  have hF0 : (if (0 : ℝ) ∈ A then F₁ 0 else F₂ 0) ⊆ {a₀} := by simp [h0_mem, F₂]
  obtain ⟨U, hU_open, h0U, hU_sub⟩ :=
    upperHemicontinuous_iff_forall_open_nhds.mp huhc 0 {a₀} hV_open hF0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let y : ℝ := min (δ / 2) 1
  have hy_pos : 0 < y := lt_min (half_pos hδ_pos) one_pos
  have hy_lt : y < 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hyA : y ∈ A := ⟨hy_pos, hy_lt⟩
  have hy_ball : y ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hy_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have ha1_mem : a₁ ∈ (if y ∈ A then F₁ y else F₂ y) := by simp [hyA, F₁]
  have ha1_eq := Set.mem_singleton_iff.mp (hU_sub y (hball hy_ball) ha1_mem)
  have hval : (1 : ℝ) = 0 := congrArg Subtype.val ha1_eq
  norm_num at hval

/-- **Counterexample for Lemma 3 and Theorems 3(b), 4(b)**: without nonemptiness of `F`, a
compact-valued closed-set measurable correspondence `F _ = ∅` over `[0, 1]` Lebesgue measure has
empty selection distribution set. -/
theorem counterexample_selectionDistSet_empty_without_nonempty :
    let F : ℝ → Set ({0} : Set ℝ) := fun _ ↦ ∅
    IsProbabilityMeasure unitIntervalMeasure ∧ IsAtomless unitIntervalMeasure ∧
      (∀ t : ℝ, IsCompact (F t)) ∧ IsClosedMeasurable F ∧
      selectionDistSet unitIntervalMeasure F = ∅ := by
  refine ⟨instIsProbabilityMeasureUnitInterval, instIsAtomlessUnitInterval,
    fun _ ↦ isCompact_empty, isClosedMeasurable_const ∅, ?_⟩
  ext ν
  simp only [mem_selectionDistSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨f, _, hae, _⟩
  have hzero : unitIntervalMeasure = 0 := by simpa using hae
  have hone : unitIntervalMeasure Set.univ = 1 := measure_univ
  simp [hzero] at hone

/-- Concrete atomless product measure `dirac 0 × Lebesgue([0, 1])` on `Fin 2 → ℝ` whose
coordinate `0` marginal is a Dirac point mass. -/
@[expose] noncomputable def counterexampleJointAtomlessMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi ![Measure.dirac (0 : ℝ), unitIntervalMeasure]

private lemma isProbabilityMeasure_jointPair (i : Fin 2) :
    IsProbabilityMeasure (![Measure.dirac (0 : ℝ), unitIntervalMeasure] i) := by
  fin_cases i
  · exact Measure.dirac.isProbabilityMeasure
  · exact instIsProbabilityMeasureUnitInterval

scoped instance instIsProbabilityMeasureJointAtomless :
    IsProbabilityMeasure counterexampleJointAtomlessMeasure :=
  let _ := isProbabilityMeasure_jointPair
  Measure.pi.instIsProbabilityMeasure _

scoped instance instIsProbabilityMeasureJointAtomlessMarginal0 :
    IsProbabilityMeasure
      (counterexampleJointAtomlessMeasure.map fun ω : Fin 2 → ℝ ↦ ω 0) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance

private lemma isAtomless_counterexampleJointAtomless :
    IsAtomless counterexampleJointAtomlessMeasure := by
  let _ := isProbabilityMeasure_jointPair
  refine isAtomless_iff_nullSingletonClass.mpr ⟨fun ω ↦ ?_⟩
  have hsub : ({ω} : Set (Fin 2 → ℝ)) ⊆ (fun ω' : Fin 2 → ℝ ↦ ω' 1) ⁻¹' {ω 1} := by
    intro ω' hω'
    rw [Set.mem_singleton_iff.mp hω']
    simp
  have hmp₁ : MeasurePreserving (fun ω' : Fin 2 → ℝ ↦ ω' 1)
      counterexampleJointAtomlessMeasure unitIntervalMeasure :=
    measurePreserving_eval ![Measure.dirac (0 : ℝ), unitIntervalMeasure] 1
  have hle : counterexampleJointAtomlessMeasure {ω} ≤ unitIntervalMeasure {ω 1} := by
    calc counterexampleJointAtomlessMeasure {ω}
        ≤ counterexampleJointAtomlessMeasure ((fun ω' : Fin 2 → ℝ ↦ ω' 1) ⁻¹' {ω 1}) :=
            measure_mono hsub
      _ = (counterexampleJointAtomlessMeasure.map fun ω' : Fin 2 → ℝ ↦ ω' 1) {ω 1} :=
            (Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _)).symm
      _ = unitIntervalMeasure {ω 1} := by rw [hmp₁.map_eq]
  have hzero : unitIntervalMeasure {ω 1} = 0 :=
    IsAtomless.measure_singleton_eq_zero (measurableSet_singleton (ω 1))
  exact le_antisymm (hle.trans_eq hzero) bot_le

/-- **Counterexample for Theorems 3(a) and 4(a)**: an atomless joint product measure can have an
atomic coordinate marginal whose selection distribution set fails weak-$*$ convexity. -/
theorem counterexample_joint_atomless_marginal_atomic_nonconvex :
    let D : ℝ → Set ({0, 1} : Set ℝ) := fun _ ↦ Set.univ
    IsProbabilityMeasure counterexampleJointAtomlessMeasure ∧
      IsAtomless counterexampleJointAtomlessMeasure ∧
      ¬ IsAtomless (counterexampleJointAtomlessMeasure.map fun ω : Fin 2 → ℝ ↦ ω 0) ∧
      ¬ Convex ℝ (ProbabilityMeasure.toWeakDualBCF ''
        selectionDistSet
          (counterexampleJointAtomlessMeasure.map fun ω : Fin 2 → ℝ ↦ ω 0) D) := by
  let _ : Finite ({0, 1} : Set ℝ) := finite_pair_real
  let _ := isProbabilityMeasure_jointPair
  let ν₀ : Measure ℝ := Measure.dirac (0 : ℝ)
  let μ : Measure (Fin 2 → ℝ) := counterexampleJointAtomlessMeasure
  let D : ℝ → Set ({0, 1} : Set ℝ) := fun _ ↦ Set.univ
  have hμ_prob : IsProbabilityMeasure μ := instIsProbabilityMeasureJointAtomless
  have hμ_atomless : IsAtomless μ := isAtomless_counterexampleJointAtomless
  have hmp₀ : MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω 0) μ ν₀ :=
    measurePreserving_eval ![ν₀, unitIntervalMeasure] 0
  have hmarg_eq : (μ.map fun ω : Fin 2 → ℝ ↦ ω 0) = ν₀ := hmp₀.map_eq
  have hmarg_not_atomless : ¬ IsAtomless (μ.map fun ω : Fin 2 → ℝ ↦ ω 0) := by
    rw [hmarg_eq]
    exact not_isAtomless_dirac_real 0
  have hnonconv : ¬ Convex ℝ (ProbabilityMeasure.toWeakDualBCF ''
      selectionDistSet (μ.map fun ω : Fin 2 → ℝ ↦ ω 0) D) := by
    have hsel_eq : selectionDistSet (μ.map fun ω : Fin 2 → ℝ ↦ ω 0) D =
        selectionDistSet ν₀ D := by
      ext ν
      simp [mem_selectionDistSet_iff, hmarg_eq]
    rw [hsel_eq]
    intro hconv
    let a₀ : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
    let a₁ : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
    let δ₀ : ProbabilityMeasure ({0, 1} : Set ℝ) := ⟨Measure.dirac a₀, inferInstance⟩
    let δ₁ : ProbabilityMeasure ({0, 1} : Set ℝ) := ⟨Measure.dirac a₁, inferInstance⟩
    have hδ₀ : δ₀ ∈ selectionDistSet ν₀ D :=
      ⟨fun _ ↦ a₀, ⟨measurable_const, Eventually.of_forall fun _ ↦ Set.mem_univ _⟩,
        by simp [δ₀, Measure.map_const]⟩
    have hδ₁ : δ₁ ∈ selectionDistSet ν₀ D :=
      ⟨fun _ ↦ a₁, ⟨measurable_const, Eventually.of_forall fun _ ↦ Set.mem_univ _⟩,
        by simp [δ₁, Measure.map_const]⟩
    have hmid := hconv ⟨δ₀, hδ₀, rfl⟩ ⟨δ₁, hδ₁, rfl⟩ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    rcases hmid with ⟨ν, ⟨f, _, hmap⟩, hweak⟩
    have hν_dirac : (ν : Measure ({0, 1} : Set ℝ)) = Measure.dirac (f 0) := by
      rw [hmap]
      exact Measure.map_dirac 0
    let φ : ({0, 1} : Set ℝ) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun a ↦ if a = a₀ then (1 : ℝ) else 0, continuous_of_discreteTopology⟩
    have heval := DFunLike.congr_fun hweak φ
    have h_rhs : ((1 / 2 : ℝ) • δ₀.toWeakDualBCF + (1 / 2 : ℝ) • δ₁.toWeakDualBCF) φ =
        (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) * δ₀.toWeakDualBCF φ + (1 / 2 : ℝ) * δ₁.toWeakDualBCF φ = (1 / 2 : ℝ)
      rw [ProbabilityMeasure.toWeakDualBCF_apply, ProbabilityMeasure.toWeakDualBCF_apply]
      have h0 : ∫ a, φ a ∂(δ₀ : Measure ({0, 1} : Set ℝ)) = 1 := by
        simp [δ₀, φ, integral_dirac]
      have h1 : ∫ a, φ a ∂(δ₁ : Measure ({0, 1} : Set ℝ)) = 0 := by
        have hne : a₁ ≠ a₀ := fun h ↦ by
          have : (1 : ℝ) = 0 := congrArg Subtype.val h
          norm_num at this
        simp [δ₁, φ, integral_dirac, hne]
      rw [h0, h1]
      norm_num
    have h_lhs : ν.toWeakDualBCF φ = φ (f 0) := by
      rw [ProbabilityMeasure.toWeakDualBCF_apply, hν_dirac, integral_dirac]
    rw [h_lhs, h_rhs] at heval
    have hval : φ (f 0) = 1 ∨ φ (f 0) = 0 := by
      by_cases hf0 : f 0 = a₀ <;> simp [φ, hf0]
    rcases hval with h1 | h0 <;> linarith
  exact ⟨hμ_prob, hμ_atomless, hmarg_not_atomless, hnonconv⟩

/-- Concrete two-player economy violating `α_i ⊆ D_i` (`D i z = {0}`, `α i z lam = {1}`,
`P i z lam = ∅`). -/
@[expose] noncomputable def counterexampleNoAlphaSubsetEconomy :
    AbstractEconomyWithPrivateInfo (Fin 2) where
  Z := fun _ ↦ ℝ
  A := fun _ ↦ ({0, 1} : Set ℝ)
  measZ := fun _ ↦ inferInstance
  metricA := fun _ ↦ inferInstance
  completeA := fun _ ↦
    let _ : IsClosed ({0, 1} : Set ℝ) := (by simp : ({0, 1} : Set ℝ).Finite).isClosed
    IsClosed.completeSpace_coe
  countableA := fun _ ↦ (by simp : ({0, 1} : Set ℝ).Finite).countable
  measA := fun _ ↦ inferInstance
  borelA := fun _ ↦ inferInstance
  μ := Measure.pi (fun _ : Fin 2 ↦ unitIntervalMeasure)
  D := fun _ _ ↦ {⟨0, by simp⟩}
  α := fun _ _ _ ↦ {⟨1, by simp⟩}
  P := fun _ _ _ ↦ ∅

scoped instance instIsProbabilityMeasureNoAlphaSubset :
    IsProbabilityMeasure counterexampleNoAlphaSubsetEconomy.μ := by
  change IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure)
  infer_instance

/-- **Counterexample for Theorems 3(c) and 4(c)**: without `α_i ⊆ D_i`, every other hypothesis of
Theorem 3 holds, yet no equilibrium exists. -/
theorem counterexample_no_equilibrium_without_alpha_subset_D :
    (∀ i, IsAtomless (counterexampleNoAlphaSubsetEconomy.μ.map
      fun ω : ∀ j, counterexampleNoAlphaSubsetEconomy.Z j ↦ ω i)) ∧
    (∀ i z, (counterexampleNoAlphaSubsetEconomy.D i z).Nonempty) ∧
    (∀ i z, IsCompact (counterexampleNoAlphaSubsetEconomy.D i z)) ∧
    (∀ i, IsClosedMeasurable (counterexampleNoAlphaSubsetEconomy.D i)) ∧
    (∀ i z lam, (counterexampleNoAlphaSubsetEconomy.α i z lam).Nonempty) ∧
    (∀ i z lam, IsCompact (counterexampleNoAlphaSubsetEconomy.α i z lam)) ∧
    (∀ i lam, IsClosedMeasurable (fun z ↦ counterexampleNoAlphaSubsetEconomy.α i z lam)) ∧
    (∀ i z, UpperHemicontinuous (fun lam ↦ counterexampleNoAlphaSubsetEconomy.α i z lam)) ∧
    (∀ i z lam, IsCompact (counterexampleNoAlphaSubsetEconomy.P i z lam)) ∧
    (∀ i lam, IsClosedMeasurable (fun z ↦ counterexampleNoAlphaSubsetEconomy.P i z lam)) ∧
    (∀ i z, UpperHemicontinuous (fun lam ↦ counterexampleNoAlphaSubsetEconomy.P i z lam)) ∧
    (∀ (i : Fin 2) z
      (g : ∀ j, counterexampleNoAlphaSubsetEconomy.Z j → counterexampleNoAlphaSubsetEconomy.A j)
      (hg : ∀ j, Measurable (g j)),
      g i z ∉ counterexampleNoAlphaSubsetEconomy.P i z
        (fun j ↦ strategyActionDist counterexampleNoAlphaSubsetEconomy.μ j (g j) (hg j))) ∧
    ¬ ∃ g, IsEquilibrium counterexampleNoAlphaSubsetEconomy g := by
  have h1 : ∀ i, IsAtomless (counterexampleNoAlphaSubsetEconomy.μ.map
      fun ω : ∀ j, counterexampleNoAlphaSubsetEconomy.Z j ↦ ω i) := fun i ↦ by
    have hmp : MeasurePreserving (fun ω : ∀ j : Fin 2, ℝ ↦ ω i)
        counterexampleNoAlphaSubsetEconomy.μ unitIntervalMeasure :=
      measurePreserving_eval (fun _ : Fin 2 ↦ unitIntervalMeasure) i
    change IsAtomless (counterexampleNoAlphaSubsetEconomy.μ.map fun ω : ∀ j : Fin 2, ℝ ↦ ω i)
    rw [hmp.map_eq]
    exact instIsAtomlessUnitInterval
  have h2 : ∀ i z, (counterexampleNoAlphaSubsetEconomy.D i z).Nonempty := fun i z ↦ by
    dsimp [counterexampleNoAlphaSubsetEconomy] at z ⊢
    exact ⟨⟨0, by simp⟩, Set.mem_singleton _⟩
  have h3 : ∀ i z, IsCompact (counterexampleNoAlphaSubsetEconomy.D i z) := fun i z ↦ by
    dsimp [counterexampleNoAlphaSubsetEconomy] at z ⊢
    exact isCompact_singleton
  have h4 : ∀ i, IsClosedMeasurable (counterexampleNoAlphaSubsetEconomy.D i) := fun _ ↦
    isClosedMeasurable_const _
  have h5 : ∀ i z lam, (counterexampleNoAlphaSubsetEconomy.α i z lam).Nonempty :=
    fun i z lam ↦ by
      dsimp [counterexampleNoAlphaSubsetEconomy] at z lam ⊢
      exact ⟨⟨1, by simp⟩, Set.mem_singleton _⟩
  have h6 : ∀ i z lam, IsCompact (counterexampleNoAlphaSubsetEconomy.α i z lam) :=
    fun i z lam ↦ by
      dsimp [counterexampleNoAlphaSubsetEconomy] at z lam ⊢
      exact isCompact_singleton
  have h7 : ∀ i lam,
      IsClosedMeasurable (fun z ↦ counterexampleNoAlphaSubsetEconomy.α i z lam) :=
    fun _ _ ↦ isClosedMeasurable_const _
  have h8 : ∀ i z,
      UpperHemicontinuous (fun lam ↦ counterexampleNoAlphaSubsetEconomy.α i z lam) :=
    fun _ _ ↦ UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
  have h9 : ∀ i z lam, IsCompact (counterexampleNoAlphaSubsetEconomy.P i z lam) :=
    fun i z lam ↦ by
      dsimp [counterexampleNoAlphaSubsetEconomy] at z lam ⊢
      exact isCompact_empty
  have h10 : ∀ i lam,
      IsClosedMeasurable (fun z ↦ counterexampleNoAlphaSubsetEconomy.P i z lam) :=
    fun _ _ ↦ isClosedMeasurable_const _
  have h11 : ∀ i z,
      UpperHemicontinuous (fun lam ↦ counterexampleNoAlphaSubsetEconomy.P i z lam) :=
    fun _ _ ↦ UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
  have h12 : ∀ (i : Fin 2) z
      (g : ∀ j, counterexampleNoAlphaSubsetEconomy.Z j → counterexampleNoAlphaSubsetEconomy.A j)
      (hg : ∀ j, Measurable (g j)),
      g i z ∉ counterexampleNoAlphaSubsetEconomy.P i z
        (fun j ↦ strategyActionDist counterexampleNoAlphaSubsetEconomy.μ j (g j) (hg j)) :=
    fun i z g _ h ↦ by
      dsimp [counterexampleNoAlphaSubsetEconomy] at z g h
      exact h
  have h13 : ¬ ∃ g, IsEquilibrium counterexampleNoAlphaSubsetEconomy g := by
    rintro ⟨g, hg, hmem⟩
    have hgD : g 0 (0 : ℝ) ∈ counterexampleNoAlphaSubsetEconomy.D 0 (0 : ℝ) := (hg 0).2 (0 : ℝ)
    have hgα : g 0 (0 : ℝ) ∈ counterexampleNoAlphaSubsetEconomy.α 0 (0 : ℝ)
        (fun j ↦ strategyActionDist counterexampleNoAlphaSubsetEconomy.μ j (g j) (hg j).1) :=
      (hmem 0 (0 : ℝ)).1
    dsimp [counterexampleNoAlphaSubsetEconomy] at g hgD hgα
    have h0' : (g 0 (0 : ℝ) : ℝ) = 0 := congrArg Subtype.val (Set.mem_singleton_iff.mp hgD)
    have h1' : (g 0 (0 : ℝ) : ℝ) = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hgα)
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- Concrete two-player economy violating irreflexivity (`D = α = {0, 1}`, `P = {1}`), so
`U_i = ∅` is clopen and no equilibrium exists. -/
@[expose] noncomputable def counterexampleNonIrreflEconomy :
    AbstractEconomyWithPrivateInfo (Fin 2) where
  Z := fun _ ↦ ℝ
  A := fun _ ↦ ({0, 1} : Set ℝ)
  measZ := fun _ ↦ inferInstance
  metricA := fun _ ↦ inferInstance
  completeA := fun _ ↦
    let _ : IsClosed ({0, 1} : Set ℝ) := (by simp : ({0, 1} : Set ℝ).Finite).isClosed
    IsClosed.completeSpace_coe
  countableA := fun _ ↦ (by simp : ({0, 1} : Set ℝ).Finite).countable
  measA := fun _ ↦ inferInstance
  borelA := fun _ ↦ inferInstance
  μ := Measure.pi (fun _ : Fin 2 ↦ unitIntervalMeasure)
  D := fun _ _ ↦ Set.univ
  α := fun _ _ _ ↦ Set.univ
  P := fun _ _ _ ↦ {⟨1, by simp⟩}

scoped instance instIsProbabilityMeasureNonIrrefl :
    IsProbabilityMeasure counterexampleNonIrreflEconomy.μ := by
  change IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure)
  infer_instance

/-- **Counterexample for Theorems 3(e) and 4(e)**: without irreflexivity on feasible strategies,
hypotheses 3(a)–(d) and closedness (indeed clopenness) of `U_i = ∅` hold, yet no equilibrium
exists. -/
theorem counterexample_no_equilibrium_without_irreflexivity :
    (∀ i, IsAtomless (counterexampleNonIrreflEconomy.μ.map
      fun ω : ∀ j, counterexampleNonIrreflEconomy.Z j ↦ ω i)) ∧
    (∀ i z, (counterexampleNonIrreflEconomy.D i z).Nonempty) ∧
    (∀ i z, IsCompact (counterexampleNonIrreflEconomy.D i z)) ∧
    (∀ i, IsClosedMeasurable (counterexampleNonIrreflEconomy.D i)) ∧
    (∀ i z lam, (counterexampleNonIrreflEconomy.α i z lam).Nonempty) ∧
    (∀ i z lam, IsCompact (counterexampleNonIrreflEconomy.α i z lam)) ∧
    (∀ i z lam, counterexampleNonIrreflEconomy.α i z lam ⊆ counterexampleNonIrreflEconomy.D i z) ∧
    (∀ i lam, IsClosedMeasurable (fun z ↦ counterexampleNonIrreflEconomy.α i z lam)) ∧
    (∀ i z, UpperHemicontinuous (fun lam ↦ counterexampleNonIrreflEconomy.α i z lam)) ∧
    (∀ i z lam, IsCompact (counterexampleNonIrreflEconomy.P i z lam)) ∧
    (∀ i lam, IsClosedMeasurable (fun z ↦ counterexampleNonIrreflEconomy.P i z lam)) ∧
    (∀ i z, UpperHemicontinuous (fun lam ↦ counterexampleNonIrreflEconomy.P i z lam)) ∧
    (∀ i (z : counterexampleNonIrreflEconomy.Z i),
      let K := Set.pi Set.univ fun j ↦ selectionDistSet
        (counterexampleNonIrreflEconomy.μ.map fun ω : ∀ k, counterexampleNonIrreflEconomy.Z k ↦ ω j)
        (counterexampleNonIrreflEconomy.D j)
      IsClopen {p : K |
        counterexampleNonIrreflEconomy.α i z p.1 ∩
          counterexampleNonIrreflEconomy.P i z p.1 = ∅}) ∧
    ¬ ∃ g, IsEquilibrium counterexampleNonIrreflEconomy g := by
  let _ : Finite ({0, 1} : Set ℝ) := finite_pair_real
  have h1 : ∀ i, IsAtomless (counterexampleNonIrreflEconomy.μ.map
      fun ω : ∀ j, counterexampleNonIrreflEconomy.Z j ↦ ω i) := fun i ↦ by
    have hmp : MeasurePreserving (fun ω : ∀ j : Fin 2, ℝ ↦ ω i)
        counterexampleNonIrreflEconomy.μ unitIntervalMeasure :=
      measurePreserving_eval (fun _ : Fin 2 ↦ unitIntervalMeasure) i
    change IsAtomless (counterexampleNonIrreflEconomy.μ.map fun ω : ∀ j : Fin 2, ℝ ↦ ω i)
    rw [hmp.map_eq]
    exact instIsAtomlessUnitInterval
  have h2 : ∀ i z, (counterexampleNonIrreflEconomy.D i z).Nonempty := fun i z ↦ by
    dsimp [counterexampleNonIrreflEconomy] at z ⊢
    exact ⟨⟨0, by simp⟩, Set.mem_univ _⟩
  have h3 : ∀ i z, IsCompact (counterexampleNonIrreflEconomy.D i z) := fun i z ↦ by
    dsimp [counterexampleNonIrreflEconomy] at z ⊢
    exact (Set.toFinite _).isCompact
  have h4 : ∀ i, IsClosedMeasurable (counterexampleNonIrreflEconomy.D i) := fun _ ↦
    isClosedMeasurable_const _
  have h5 : ∀ i z lam, (counterexampleNonIrreflEconomy.α i z lam).Nonempty := fun i z lam ↦ by
    dsimp [counterexampleNonIrreflEconomy] at z lam ⊢
    exact ⟨⟨0, by simp⟩, Set.mem_univ _⟩
  have h6 : ∀ i z lam, IsCompact (counterexampleNonIrreflEconomy.α i z lam) := fun i z lam ↦ by
    dsimp [counterexampleNonIrreflEconomy] at z lam ⊢
    exact (Set.toFinite _).isCompact
  have h7 : ∀ i z lam,
      counterexampleNonIrreflEconomy.α i z lam ⊆ counterexampleNonIrreflEconomy.D i z :=
    fun _ _ _ ↦ Set.Subset.rfl
  have h8 : ∀ i lam, IsClosedMeasurable (fun z ↦ counterexampleNonIrreflEconomy.α i z lam) :=
    fun _ _ ↦ isClosedMeasurable_const _
  have h9 : ∀ i z,
      UpperHemicontinuous (fun lam ↦ counterexampleNonIrreflEconomy.α i z lam) :=
    fun _ _ ↦ UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
  have h10 : ∀ i z lam, IsCompact (counterexampleNonIrreflEconomy.P i z lam) := fun i z lam ↦ by
    dsimp [counterexampleNonIrreflEconomy] at z lam ⊢
    exact isCompact_singleton
  have h11 : ∀ i lam, IsClosedMeasurable (fun z ↦ counterexampleNonIrreflEconomy.P i z lam) :=
    fun _ _ ↦ isClosedMeasurable_const _
  have h12 : ∀ i z,
      UpperHemicontinuous (fun lam ↦ counterexampleNonIrreflEconomy.P i z lam) :=
    fun _ _ ↦ UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
  have h13 : ∀ i (z : counterexampleNonIrreflEconomy.Z i),
      let K := Set.pi Set.univ fun j ↦ selectionDistSet
        (counterexampleNonIrreflEconomy.μ.map fun ω : ∀ k, counterexampleNonIrreflEconomy.Z k ↦ ω j)
        (counterexampleNonIrreflEconomy.D j)
      IsClopen {p : K |
        counterexampleNonIrreflEconomy.α i z p.1 ∩
          counterexampleNonIrreflEconomy.P i z p.1 = ∅} := fun i z ↦ by
    dsimp only
    have hempty : {p : Set.pi Set.univ (fun j ↦ selectionDistSet
        (counterexampleNonIrreflEconomy.μ.map fun ω : ∀ k, counterexampleNonIrreflEconomy.Z k ↦ ω j)
        (counterexampleNonIrreflEconomy.D j)) |
          counterexampleNonIrreflEconomy.α i z p.1 ∩
            counterexampleNonIrreflEconomy.P i z p.1 = ∅} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hemp
      have hmem : (⟨1, by simp⟩ : ({0, 1} : Set ℝ)) ∈
          counterexampleNonIrreflEconomy.α i z p.1 ∩
            counterexampleNonIrreflEconomy.P i z p.1 := by
        dsimp [counterexampleNonIrreflEconomy] at z p ⊢
        exact ⟨Set.mem_univ _, Set.mem_singleton _⟩
      rw [hemp] at hmem
      exact hmem
    rw [hempty]
    exact isClopen_empty
  have h14 : ¬ ∃ g, IsEquilibrium counterexampleNonIrreflEconomy g := by
    rintro ⟨g, hg, hmem⟩
    have hemp := (hmem 0 (0 : ℝ)).2
    have h1_mem : (⟨1, by simp⟩ : ({0, 1} : Set ℝ)) ∈
        counterexampleNonIrreflEconomy.α 0 (0 : ℝ)
          (fun j ↦ strategyActionDist counterexampleNonIrreflEconomy.μ j (g j) (hg j).1) ∩
        counterexampleNonIrreflEconomy.P 0 (0 : ℝ)
          (fun j ↦ strategyActionDist counterexampleNonIrreflEconomy.μ j (g j) (hg j).1) := by
      dsimp [counterexampleNonIrreflEconomy]
      exact ⟨Set.mem_univ _, Set.mem_singleton _⟩
    rw [hemp] at h1_mem
    exact h1_mem
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- Concrete two-player economy with jointly atomless product measure `dirac 0 × Lebesgue([0, 1])`
whose coordinate `0` marginal is Dirac at `0`, satisfying all other hypotheses of Repaired
Theorems 3 and 4 yet admitting no equilibrium. -/
@[expose] noncomputable def counterexampleNoMarginalAtomlessEconomy :
    AbstractEconomyWithPrivateInfo (Fin 2) where
  Z := fun _ ↦ ℝ
  A := fun _ ↦ ({0, 1} : Set ℝ)
  measZ := fun _ ↦ inferInstance
  metricA := fun _ ↦ inferInstance
  completeA := fun _ ↦
    let _ : IsClosed ({0, 1} : Set ℝ) := (by simp : ({0, 1} : Set ℝ).Finite).isClosed
    IsClosed.completeSpace_coe
  countableA := fun _ ↦ (by simp : ({0, 1} : Set ℝ).Finite).countable
  measA := fun _ ↦ inferInstance
  borelA := fun _ ↦ inferInstance
  μ := counterexampleJointAtomlessMeasure
  D := fun i _ ↦ if i = 0 then Set.univ else {⟨0, by simp⟩}
  α := fun i _ lam ↦
    if i = 0 then
      if (1 / 2 : ℝ≥0∞) < (lam 0 : Measure ({0, 1} : Set ℝ)) {⟨0, by simp⟩} then
        {⟨1, by simp⟩}
      else if (lam 0 : Measure ({0, 1} : Set ℝ)) {⟨0, by simp⟩} < (1 / 2 : ℝ≥0∞) then
        {⟨0, by simp⟩}
      else Set.univ
    else {⟨0, by simp⟩}
  P := fun _ _ _ ↦ ∅

scoped instance instIsProbabilityMeasureNoMarginalAtomless :
    IsProbabilityMeasure counterexampleNoMarginalAtomlessEconomy.μ :=
  instIsProbabilityMeasureJointAtomless

/-- **Counterexample for Theorems 3(a) and 4(a) (full equilibrium non-existence)**: an economy
whose joint signal measure `μ` is atomless can fail to have an equilibrium when a coordinate
marginal fails to be atomless, even when all other hypotheses of Repaired Theorem 3 hold. -/
theorem counterexample_no_equilibrium_without_marginal_atomless :
    IsProbabilityMeasure counterexampleNoMarginalAtomlessEconomy.μ ∧
    IsAtomless counterexampleNoMarginalAtomlessEconomy.μ ∧
    ¬ IsAtomless (counterexampleNoMarginalAtomlessEconomy.μ.map
      fun ω : ∀ j, counterexampleNoMarginalAtomlessEconomy.Z j ↦ ω 0) ∧
    (∀ i z, (counterexampleNoMarginalAtomlessEconomy.D i z).Nonempty) ∧
    (∀ i z, IsCompact (counterexampleNoMarginalAtomlessEconomy.D i z)) ∧
    (∀ i, IsClosedMeasurable (counterexampleNoMarginalAtomlessEconomy.D i)) ∧
    (∀ i z lam, (counterexampleNoMarginalAtomlessEconomy.α i z lam).Nonempty) ∧
    (∀ i z lam, IsCompact (counterexampleNoMarginalAtomlessEconomy.α i z lam)) ∧
    (∀ i z lam,
      counterexampleNoMarginalAtomlessEconomy.α i z lam ⊆
        counterexampleNoMarginalAtomlessEconomy.D i z) ∧
    (∀ i lam, IsClosedMeasurable (fun z ↦ counterexampleNoMarginalAtomlessEconomy.α i z lam)) ∧
    (∀ i z, UpperHemicontinuous (fun lam ↦ counterexampleNoMarginalAtomlessEconomy.α i z lam)) ∧
    (∀ i z lam, IsCompact (counterexampleNoMarginalAtomlessEconomy.P i z lam)) ∧
    (∀ i lam, IsClosedMeasurable (fun z ↦ counterexampleNoMarginalAtomlessEconomy.P i z lam)) ∧
    (∀ i z, UpperHemicontinuous (fun lam ↦ counterexampleNoMarginalAtomlessEconomy.P i z lam)) ∧
    (∀ (i : Fin 2) z
      (g : ∀ j, counterexampleNoMarginalAtomlessEconomy.Z j →
        counterexampleNoMarginalAtomlessEconomy.A j)
      (hg : ∀ j, Measurable (g j)),
      g i z ∉ counterexampleNoMarginalAtomlessEconomy.P i z
        (fun j ↦ strategyActionDist counterexampleNoMarginalAtomlessEconomy.μ j (g j) (hg j))) ∧
    (∀ i (z : counterexampleNoMarginalAtomlessEconomy.Z i),
      let K := Set.pi Set.univ fun j ↦ selectionDistSet
        (counterexampleNoMarginalAtomlessEconomy.μ.map
          fun ω : ∀ k, counterexampleNoMarginalAtomlessEconomy.Z k ↦ ω j)
        (counterexampleNoMarginalAtomlessEconomy.D j)
      IsClopen {p : K |
        counterexampleNoMarginalAtomlessEconomy.α i z p.1 ∩
          counterexampleNoMarginalAtomlessEconomy.P i z p.1 = ∅}) ∧
    ¬ ∃ g, IsEquilibrium counterexampleNoMarginalAtomlessEconomy g := by
  let _ : Finite ({0, 1} : Set ℝ) := finite_pair_real
  let _ := isProbabilityMeasure_jointPair
  let a₀ : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let a₁ : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
  have h1 : IsProbabilityMeasure counterexampleNoMarginalAtomlessEconomy.μ :=
    instIsProbabilityMeasureJointAtomless
  have h2 : IsAtomless counterexampleNoMarginalAtomlessEconomy.μ :=
    isAtomless_counterexampleJointAtomless
  have hmp₀ : MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω 0)
      counterexampleJointAtomlessMeasure (Measure.dirac (0 : ℝ)) :=
    measurePreserving_eval ![Measure.dirac (0 : ℝ), unitIntervalMeasure] 0
  have h3 : ¬ IsAtomless (counterexampleNoMarginalAtomlessEconomy.μ.map
      fun ω : ∀ j, counterexampleNoMarginalAtomlessEconomy.Z j ↦ ω 0) := by
    change ¬ IsAtomless (counterexampleJointAtomlessMeasure.map fun ω : Fin 2 → ℝ ↦ ω 0)
    rw [hmp₀.map_eq]
    exact not_isAtomless_dirac_real 0
  have h4 : ∀ i z, (counterexampleNoMarginalAtomlessEconomy.D i z).Nonempty := fun i z ↦ by
    dsimp [counterexampleNoMarginalAtomlessEconomy] at z ⊢
    split_ifs
    · exact ⟨a₀, Set.mem_univ _⟩
    · exact ⟨a₀, Set.mem_singleton _⟩
  have h5 : ∀ i z, IsCompact (counterexampleNoMarginalAtomlessEconomy.D i z) := fun i z ↦ by
    dsimp [counterexampleNoMarginalAtomlessEconomy] at z ⊢
    exact (Set.toFinite _).isCompact
  have h6 : ∀ i, IsClosedMeasurable (counterexampleNoMarginalAtomlessEconomy.D i) := fun _ ↦
    isClosedMeasurable_const _
  have h7 : ∀ i z lam, (counterexampleNoMarginalAtomlessEconomy.α i z lam).Nonempty :=
    fun i z lam ↦ by
      dsimp [counterexampleNoMarginalAtomlessEconomy] at z lam ⊢
      split_ifs
      · exact ⟨a₁, Set.mem_singleton _⟩
      · exact ⟨a₀, Set.mem_singleton _⟩
      · exact ⟨a₀, Set.mem_univ _⟩
      · exact ⟨a₀, Set.mem_singleton _⟩
  have h8 : ∀ i z lam, IsCompact (counterexampleNoMarginalAtomlessEconomy.α i z lam) :=
    fun i z lam ↦ by
      dsimp [counterexampleNoMarginalAtomlessEconomy] at z lam ⊢
      exact (Set.toFinite _).isCompact
  have h9 : ∀ i z lam,
      counterexampleNoMarginalAtomlessEconomy.α i z lam ⊆
        counterexampleNoMarginalAtomlessEconomy.D i z := fun i z lam ↦ by
    let lam' : Fin 2 → ProbabilityMeasure ({0, 1} : Set ℝ) := lam
    change (if i = 0 then
        if (1 / 2 : ℝ≥0∞) < (lam' 0 : Measure ({0, 1} : Set ℝ)) {a₀} then
          ({a₁} : Set ({0, 1} : Set ℝ))
        else if (lam' 0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞) then
          {a₀}
        else Set.univ
      else {a₀}) ⊆ (if i = 0 then Set.univ else {a₀})
    split_ifs <;> simp
  have h10 : ∀ i lam,
      IsClosedMeasurable (fun z ↦ counterexampleNoMarginalAtomlessEconomy.α i z lam) :=
    fun _ _ ↦ isClosedMeasurable_const _
  have h11 : ∀ i z,
      UpperHemicontinuous (fun lam ↦ counterexampleNoMarginalAtomlessEconomy.α i z lam) := by
    intro i z
    fin_cases i
    · change UpperHemicontinuous (fun lam : Fin 2 → ProbabilityMeasure ({0, 1} : Set ℝ) ↦
        if (1 / 2 : ℝ≥0∞) < (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀} then
          ({a₁} : Set ({0, 1} : Set ℝ))
        else if (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞) then
          {a₀}
        else Set.univ)
      let f₀ : ({0, 1} : Set ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfCompact
          ⟨fun a ↦ if a = a₀ then (1 : ℝ) else 0, continuous_of_discreteTopology⟩
      let φ : (Fin 2 → ProbabilityMeasure ({0, 1} : Set ℝ)) → ℝ :=
        fun lam ↦ ∫ a, f₀ a ∂(lam 0 : Measure ({0, 1} : Set ℝ))
      have hφ_cont : Continuous φ :=
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f₀).comp
          (continuous_apply 0)
      have hφ_eq : ∀ lam : Fin 2 → ProbabilityMeasure ({0, 1} : Set ℝ),
          φ lam = ((lam 0 : Measure ({0, 1} : Set ℝ)) {a₀}).toReal := fun lam ↦ by
        have hind : (fun a ↦ f₀ a) = Set.indicator {a₀} (fun _ ↦ (1 : ℝ)) := by
          ext a
          by_cases ha : a = a₀ <;> simp [f₀, ha]
        simp only [φ, hind]
        rw [integral_indicator (measurableSet_singleton a₀), setIntegral_const, smul_eq_mul,
          mul_one, measureReal_def]
      have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have hU_gt : IsOpen {lam : Fin 2 → ProbabilityMeasure ({0, 1} : Set ℝ) |
          (1 / 2 : ℝ≥0∞) < (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀}} := by
        have heq : {lam : Fin 2 → ProbabilityMeasure ({0, 1} : Set ℝ) |
            (1 / 2 : ℝ≥0∞) < (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀}} =
            φ ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
          ext lam
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, hφ_eq]
          have hne_top : (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀} ≠ ⊤ := measure_ne_top _ _
          constructor
          · intro hlt
            rw [hhalf] at hlt
            simpa using ENNReal.toReal_strict_mono hne_top hlt
          · intro hlt
            have h2 := (ENNReal.ofReal_lt_ofReal_iff
              ((by norm_num : (0 : ℝ) < 1 / 2).trans hlt)).mpr hlt
            rwa [ENNReal.ofReal_toReal hne_top, ← hhalf] at h2
        rw [heq]
        exact isOpen_Ioi.preimage hφ_cont
      have hU_lt : IsOpen {lam : Fin 2 → ProbabilityMeasure ({0, 1} : Set ℝ) |
          (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞)} := by
        have heq : {lam : Fin 2 → ProbabilityMeasure ({0, 1} : Set ℝ) |
            (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞)} =
            φ ⁻¹' Set.Iio (1 / 2 : ℝ) := by
          ext lam
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, hφ_eq]
          have hne_top : (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀} ≠ ⊤ := measure_ne_top _ _
          constructor
          · intro hlt
            rw [hhalf] at hlt
            simpa using ENNReal.toReal_strict_mono (by simp) hlt
          · intro hlt
            have h2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlt
            rwa [ENNReal.ofReal_toReal hne_top, ← hhalf] at h2
        rw [heq]
        exact isOpen_Iio.preimage hφ_cont
      rw [upperHemicontinuous_iff_forall_open_nhds]
      intro lam V hV hsub
      by_cases hgt : (1 / 2 : ℝ≥0∞) < (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀}
      · simp only [hgt, ↓reduceIte] at hsub
        refine ⟨{p | (1 / 2 : ℝ≥0∞) < (p 0 : Measure ({0, 1} : Set ℝ)) {a₀}}, hU_gt, hgt, ?_⟩
        intro lam'' hlam''
        have hgt'' : (1 / 2 : ℝ≥0∞) < (lam'' 0 : Measure ({0, 1} : Set ℝ)) {a₀} := hlam''
        change (if (1 / 2 : ℝ≥0∞) < (lam'' 0 : Measure ({0, 1} : Set ℝ)) {a₀} then
            ({a₁} : Set ({0, 1} : Set ℝ))
          else if (lam'' 0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞) then
            {a₀}
          else Set.univ) ⊆ V
        simp only [hgt'', ↓reduceIte]
        exact hsub
      · by_cases hlt : (lam 0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞)
        · simp only [hgt, hlt, ↓reduceIte] at hsub
          refine ⟨{p | (p 0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞)}, hU_lt, hlt, ?_⟩
          intro lam'' hlam''
          have hlt'' : (lam'' 0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞) := hlam''
          have hnotgt : ¬ (1 / 2 : ℝ≥0∞) < (lam'' 0 : Measure ({0, 1} : Set ℝ)) {a₀} :=
            not_lt.mpr (le_of_lt hlt'')
          change (if (1 / 2 : ℝ≥0∞) < (lam'' 0 : Measure ({0, 1} : Set ℝ)) {a₀} then
              ({a₁} : Set ({0, 1} : Set ℝ))
            else if (lam'' 0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞) then
              {a₀}
            else Set.univ) ⊆ V
          simp only [hnotgt, hlt'', ↓reduceIte]
          exact hsub
        · simp only [hgt, hlt, ↓reduceIte] at hsub
          refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun lam'' _ ↦ ?_⟩
          exact (Set.subset_univ _).trans hsub
    · change UpperHemicontinuous
        (fun _ : Fin 2 → ProbabilityMeasure ({0, 1} : Set ℝ) ↦ ({a₀} : Set ({0, 1} : Set ℝ)))
      exact UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
  have h12 : ∀ i z lam, IsCompact (counterexampleNoMarginalAtomlessEconomy.P i z lam) :=
    fun i z lam ↦ by
      dsimp [counterexampleNoMarginalAtomlessEconomy] at z lam ⊢
      exact isCompact_empty
  have h13 : ∀ i lam,
      IsClosedMeasurable (fun z ↦ counterexampleNoMarginalAtomlessEconomy.P i z lam) :=
    fun _ _ ↦ isClosedMeasurable_const _
  have h14 : ∀ i z,
      UpperHemicontinuous (fun lam ↦ counterexampleNoMarginalAtomlessEconomy.P i z lam) :=
    fun _ _ ↦ UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
  have h15 : ∀ (i : Fin 2) z
      (g : ∀ j, counterexampleNoMarginalAtomlessEconomy.Z j →
        counterexampleNoMarginalAtomlessEconomy.A j)
      (hg : ∀ j, Measurable (g j)),
      g i z ∉ counterexampleNoMarginalAtomlessEconomy.P i z
        (fun j ↦ strategyActionDist counterexampleNoMarginalAtomlessEconomy.μ j (g j) (hg j)) :=
    fun i z g _ h ↦ by
      dsimp [counterexampleNoMarginalAtomlessEconomy] at z g h
      exact h
  have h16 : ∀ i (z : counterexampleNoMarginalAtomlessEconomy.Z i),
      let K := Set.pi Set.univ fun j ↦ selectionDistSet
        (counterexampleNoMarginalAtomlessEconomy.μ.map
          fun ω : ∀ k, counterexampleNoMarginalAtomlessEconomy.Z k ↦ ω j)
        (counterexampleNoMarginalAtomlessEconomy.D j)
      IsClopen {p : K |
        counterexampleNoMarginalAtomlessEconomy.α i z p.1 ∩
          counterexampleNoMarginalAtomlessEconomy.P i z p.1 = ∅} := fun i z ↦ by
    dsimp only
    have huniv : {p : Set.pi Set.univ (fun j ↦ selectionDistSet
        (counterexampleNoMarginalAtomlessEconomy.μ.map
          fun ω : ∀ k, counterexampleNoMarginalAtomlessEconomy.Z k ↦ ω j)
        (counterexampleNoMarginalAtomlessEconomy.D j)) |
          counterexampleNoMarginalAtomlessEconomy.α i z p.1 ∩
            counterexampleNoMarginalAtomlessEconomy.P i z p.1 = ∅} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      ext a
      exact ⟨fun h ↦ h.2, False.elim⟩
    rw [huniv]
    exact isClopen_univ
  have h17 : ¬ ∃ g, IsEquilibrium counterexampleNoMarginalAtomlessEconomy g := by
    rintro ⟨g, hg, hmem⟩
    let g0 : ℝ → ({0, 1} : Set ℝ) := g 0
    let lam : ∀ j, ProbabilityMeasure (counterexampleNoMarginalAtomlessEconomy.A j) :=
      fun j ↦ strategyActionDist counterexampleNoMarginalAtomlessEconomy.μ j (g j) (hg j).1
    have h0mem : g 0 (0 : ℝ) ∈ counterexampleNoMarginalAtomlessEconomy.α 0 (0 : ℝ) lam :=
      (hmem 0 (0 : ℝ)).1
    let lam0 : ProbabilityMeasure ({0, 1} : Set ℝ) := lam 0
    have hlam0 : (lam0 : Measure ({0, 1} : Set ℝ)) = Measure.dirac (g0 (0 : ℝ)) := by
      change (counterexampleJointAtomlessMeasure.map fun ω : Fin 2 → ℝ ↦ ω 0).map g0 =
        Measure.dirac (g0 (0 : ℝ))
      rw [hmp₀.map_eq]
      exact Measure.map_dirac (0 : ℝ)
    have hval := (g0 (0 : ℝ)).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hval
    change g0 (0 : ℝ) ∈ if (1 / 2 : ℝ≥0∞) < (lam0 : Measure ({0, 1} : Set ℝ)) {a₀} then
        ({a₁} : Set ({0, 1} : Set ℝ))
      else if (lam0 : Measure ({0, 1} : Set ℝ)) {a₀} < (1 / 2 : ℝ≥0∞) then
        ({a₀} : Set ({0, 1} : Set ℝ))
      else Set.univ at h0mem
    rw [hlam0] at h0mem
    rcases hval with h0 | h1
    · have hga0 : g0 (0 : ℝ) = a₀ := Subtype.ext h0
      rw [hga0, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton a₀), Pi.one_apply] at h0mem
      have hgt1 : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
      simp only [hgt1, ↓reduceIte] at h0mem
      have h01 : (0 : ℝ) = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp h0mem)
      norm_num at h01
    · have hga1 : g0 (0 : ℝ) = a₁ := Subtype.ext h1
      have hne : a₁ ≠ a₀ := fun h ↦ by
        have h01 : (1 : ℝ) = 0 := congrArg Subtype.val h
        norm_num at h01
      rw [hga1, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [hne])] at h0mem
      have hnotgt0 : ¬ (1 / 2 : ℝ≥0∞) < 0 := by norm_num
      have hlt0 : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
      simp only [hnotgt0, hlt0, ↓reduceIte] at h0mem
      have h10 : (1 : ℝ) = 0 := congrArg Subtype.val (Set.mem_singleton_iff.mp h0mem)
      norm_num at h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

end ErrataCounterexamples

end Papers.arxiv_1304_0375
