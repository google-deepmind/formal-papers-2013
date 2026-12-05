module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Parinya Chalermsook,
   Kurt Mehlhorn, Adrian Neumann, "New Approximability Results for the Robust k-Median Problem",
   arXiv:1309.4602, https://arxiv.org/abs/1309.4602. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_4602.Defs
public import CslibFrontier.Probability.Chernoff
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MCSP Equivalence on Uniform Metrics (Lemma 7) and Integrality Gap (Section 3.1)

This module formalizes Lemma 7 (`lm:equivalence`) and Section 3.1 (`sec:gap`: LP relaxation,
`Ω(log m / log log m)` integrality gap, and `O(log m / log log m)` Chernoff randomized rounding
tightness) of `arXiv:1309.4602`, strictly under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1309_4602.uniformMedianOfMCSP`: abstract construction mapping an MCSP instance
  `(U, X, t)` (with `t < |X|`) to a uniform-metric Robust `k`-Median instance (`k = |X| - t`).
* `Papers.arxiv_1309_4602.mcspToUniformMedian`,
  `Papers.arxiv_1309_4602.liftUniformMedianSol`: executable polynomial-time reduction from
  encoded `MCSPInst` to uniform-metric `RobustKMedianInst` (`lm:equivalence`).
* `Papers.arxiv_1309_4602.MCSPLPFeasible`: natural LP relaxation of MCSP (`sec:gap`).
* `Papers.arxiv_1309_4602.integralityGapInstance`: the `η = d²`, `U = C([η], d)` bad instance.
* `Papers.arxiv_1309_4602.roundingPMF`: independent Bernoulli randomized rounding
  `p(X) = min(1, 2 * y(X))` (`sec:gap`, L357-359).

## Main results

* `Papers.arxiv_1309_4602.objective_uniformMedianOfMCSP_eq`,
  `Papers.arxiv_1309_4602.optCost_uniformMedianOfMCSP_eq`: exact cost and optimum equality for
  Lemma 7 (`lm:equivalence`).
* `Papers.arxiv_1309_4602.computableInPolyTime_mcspToUniformMedian`,
  `Papers.arxiv_1309_4602.approxPreservingReducible_mcsp_uniformMedian`: polynomial-time
  exact approximation-preserving reduction (`lm:equivalence`).
* `Papers.arxiv_1309_4602.integralityGap_lp_opt_eq_one`,
  `Papers.arxiv_1309_4602.integralityGap_integral_opt_eq`,
  `Papers.arxiv_1309_4602.integralityGap_asymptotic`: exact LP opt `1`, integral opt `d`, and
  `d ≥ (1 / 2) * log m / log log m` (`sec:gap`).
* `Papers.arxiv_1309_4602.rounding_congestion_tail_le`: Chernoff bound showing each element's
  congestion exceeds `16 * z * log m / log log m` with probability at most `1 / (4 * m)`.
-/

public section

namespace Papers.arxiv_1309_4602

open Finset Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Cslib.Probability.PMF

/-! ### Lemma 7 (`lm:equivalence`): Abstract MCSP ↔ Uniform Robust k-Median Equivalence -/

/-- In a uniform metric, the distance from `v` to any nonempty `F` is `0` if `v ∈ F` else `1`. -/
theorem clientDist_uniformMetric {ι : Type*} [DecidableEq ι] (v : UniformMetric ι)
    (F : Finset (UniformMetric ι)) (hF : F.Nonempty) :
    RobustKMedianInstance.clientDist v F hF = if v ∈ F then (0 : ℝ) else 1 := by
  split_ifs with hv
  · exact RobustKMedianInstance.clientDist_eq_zero_of_mem hF hv
  · refine le_antisymm ?_ ?_
    · have ⟨u, hu⟩ := hF
      have hne : v ≠ u := fun h => hv (h ▸ hu)
      calc RobustKMedianInstance.clientDist v F hF
          ≤ dist v u := RobustKMedianInstance.clientDist_le hF hu
        _ = 1 := by rw [UniformMetric.dist_eq, ite_eq_right hne]
    · rw [RobustKMedianInstance.le_clientDist_iff]
      intro u hu
      have hne : v ≠ u := fun h => hv (h ▸ hu)
      rw [UniformMetric.dist_eq, ite_eq_right hne]

section AbstractEquivalence

variable {U ι : Type*} [Fintype U] [Fintype ι]

/-- Given an MCSP instance `(U, X, t)` with `t < |X|`, construct the corresponding uniform-metric
Robust `k`-Median instance `(V, S, d, k)` with `V = UniformMetric ι`, `S(e) = {X : e ∈ X}`, and
`k = |X| - t` (`lm:equivalence`). -/
noncomputable def uniformMedianOfMCSP (M : MCSPInstance U ι) (hlt : M.t < Fintype.card ι) :
    RobustKMedianInstance (UniformMetric ι) U where
  clientSets e := by
    classical
    exact Finset.univ.filter fun v : UniformMetric ι => e ∈ M.sets v.val
  k := Fintype.card ι - M.t
  hk_pos := Nat.sub_pos_of_lt hlt
  hk_le := by
    rw [Fintype.card_congr (UniformMetric.equiv ι)]
    exact Nat.sub_le _ _

/-- **Lemma 7 (`lm:equivalence`, per-solution cost equality)**: for every facility set
`F ⊆ UniformMetric ι` and its complement `X' = {i | mk i ∉ F}`,
the Robust `k`-Median objective equals the MCSP congestion `Cong(X')`. -/
theorem objective_uniformMedianOfMCSP_eq (M : MCSPInstance U ι) (hlt : M.t < Fintype.card ι)
    (F : Finset (UniformMetric ι)) (hF : F.Nonempty) (X' : Finset ι)
    (hX' : ∀ i : ι, i ∈ X' ↔ UniformMetric.mk i ∉ F) :
    (uniformMedianOfMCSP M hlt).objective F hF = (M.congestion X' : ℝ) := by
  classical
  have hinj : Function.Injective (UniformMetric.val (V := ι)) := fun a b h => by
    cases a; cases b; cases h; rfl
  have hcset : ∀ e : U,
      (uniformMedianOfMCSP M hlt).clientSetCost F hF e = (M.congestionAt X' e : ℝ) := by
    intro e
    rw [RobustKMedianInstance.clientSetCost_eq_sum, MCSPInstance.congestionAt_eq_card_filter]
    unfold uniformMedianOfMCSP
    dsimp only
    have hsum : ∑ v ∈ Finset.univ.filter (fun v : UniformMetric ι => e ∈ M.sets v.val),
        RobustKMedianInstance.clientDist v F hF =
        ∑ v ∈ Finset.univ.filter (fun v : UniformMetric ι => e ∈ M.sets v.val),
          (if v ∈ F then (0 : ℝ) else 1) :=
      Finset.sum_congr rfl fun v _ => clientDist_uniformMetric v F hF
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    congr 1
    have hbij : ((Finset.univ.filter fun v : UniformMetric ι => e ∈ M.sets v.val).filter
        fun v => v ∉ F).image UniformMetric.val = X'.filter (fun i => e ∈ M.sets i) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hX']
      exact ⟨fun ⟨v, ⟨he, hvF⟩, hvi⟩ => by cases v; cases hvi; exact ⟨hvF, he⟩,
        fun ⟨hiF, he⟩ => ⟨UniformMetric.mk i, ⟨he, hiF⟩, rfl⟩⟩
    rw [← hbij, Finset.card_image_of_injective _ hinj]
  rw [MCSPInstance.congestion_eq_sup]
  by_cases hU : (Finset.univ : Finset U).Nonempty
  · rw [(uniformMedianOfMCSP M hlt).objective_eq_max' F hF hU]
    refine le_antisymm ?_ ?_
    · rw [Finset.max'_le_iff]
      intro y hy
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hy
      rw [hcset e]
      exact_mod_cast Finset.le_sup (f := M.congestionAt X') (Finset.mem_univ e)
    · have hle : (Finset.univ : Finset U).sup (M.congestionAt X') ≤
          (Finset.univ.image (M.congestionAt X')).max' (hU.image _) :=
        Finset.sup_le fun e he => Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
      obtain ⟨e, -, he⟩ := Finset.mem_image.mp
        (Finset.max'_mem (Finset.univ.image (M.congestionAt X')) (hU.image _))
      calc (((Finset.univ : Finset U).sup (M.congestionAt X') : ℕ) : ℝ)
          ≤ ((Finset.univ.image (M.congestionAt X')).max' (hU.image _) : ℝ) := by
            exact_mod_cast hle
        _ = (M.congestionAt X' e : ℝ) := by rw [← he]
        _ = (uniformMedianOfMCSP M hlt).clientSetCost F hF e := (hcset e).symm
        _ ≤ _ := Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  · rw [(uniformMedianOfMCSP M hlt).objective_eq_zero_of_isEmpty F hF hU]
    have hempty : (Finset.univ : Finset U) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    simp [hempty]

/-- **Lemma 7 (`lm:equivalence`, exact optimal-value equality)**:
the optimal Robust `k`-Median cost of `uniformMedianOfMCSP M hlt` equals `M.optCongestion`. -/
theorem optCost_uniformMedianOfMCSP_eq (M : MCSPInstance U ι) (hlt : M.t < Fintype.card ι) :
    (uniformMedianOfMCSP M hlt).optCost = (M.optCongestion : ℝ) := by
  classical
  have hinj : Function.Injective (UniformMetric.val (V := ι)) := fun a b h => by
    cases a; cases b; cases h; rfl
  refine le_antisymm ?_ ?_
  · obtain ⟨X', hX'card, hX'opt⟩ := M.exists_opt
    let F : Finset (UniformMetric ι) := Finset.univ.filter fun v => v.val ∉ X'
    have hFcompl : ∀ i : ι, i ∈ X' ↔ UniformMetric.mk i ∉ F := by
      intro i
      simp [F]
    have hFcard : F.card = (uniformMedianOfMCSP M hlt).k := by
      have hmap : F.image UniformMetric.val = X'ᶜ := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_compl, F]
        exact ⟨fun ⟨v, hv, hvi⟩ => hvi ▸ hv, fun hi => ⟨UniformMetric.mk i, hi, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ hinj, hmap, Finset.card_compl, hX'card]
      rfl
    have hle := (uniformMedianOfMCSP M hlt).optCost_le hFcard
    rw [objective_uniformMedianOfMCSP_eq M hlt F _ X' hFcompl, hX'opt] at hle
    exact hle
  · obtain ⟨F, hFcard, hFopt⟩ := (uniformMedianOfMCSP M hlt).exists_opt
    let X' : Finset ι := Finset.univ.filter fun i => UniformMetric.mk i ∉ F
    have hX'spec : ∀ i : ι, i ∈ X' ↔ UniformMetric.mk i ∉ F := by
      intro i
      simp [X']
    have hX'card : X'.card = M.t := by
      have hFval : (F.image UniformMetric.val).card = Fintype.card ι - M.t := by
        rw [Finset.card_image_of_injective _ hinj, hFcard]
        rfl
      have hcompl : X' = (F.image UniformMetric.val)ᶜ := by
        ext i
        simp only [X', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
          Finset.mem_image]
        exact ⟨fun h ⟨v, hv, hvi⟩ => h (by cases v; simp only at hvi; subst hvi; exact hv),
          fun h hi => h ⟨UniformMetric.mk i, hi, rfl⟩⟩
      rw [hcompl, Finset.card_compl, hFval]
      omega
    have hle : (M.optCongestion : ℝ) ≤ (M.congestion X' : ℝ) := by
      exact_mod_cast M.optCongestion_le hX'card
    rw [← objective_uniformMedianOfMCSP_eq M hlt F
      (Finset.card_pos.mp (hFcard ▸ (uniformMedianOfMCSP M hlt).hk_pos)) X' hX'spec,
      hFopt] at hle
    exact hle

end AbstractEquivalence

/-! ### Lemma 7 (`lm:equivalence`): Executable Polynomial-Time Reduction -/

/-- Executable reduction mapping an encoded MCSP instance `(U, X, t)` to a uniform-metric
encoded Robust `k`-Median instance (`lm:equivalence`). -/
@[expose] def mcspToUniformMedian (M : MCSPInst) : RobustKMedianInst where
  numLocs := M.sets.length
  clientSets := (List.range M.univSize).map fun e =>
    (List.range M.sets.length).filter fun i => decide (e ∈ M.sets.getD i [])
  dist := (List.range M.sets.length).map fun u =>
    (List.range M.sets.length).map fun v => if u = v then (0 : ℚ) else 1
  k := M.sets.length - M.t

/-- Number of locations of `mcspToUniformMedian M`. -/
theorem mcspToUniformMedian_numLocs (M : MCSPInst) :
    (mcspToUniformMedian M).numLocs = M.sets.length := by rfl

/-- Client sets of `mcspToUniformMedian M`. -/
theorem mcspToUniformMedian_clientSets (M : MCSPInst) :
    (mcspToUniformMedian M).clientSets = (List.range M.univSize).map fun e =>
      (List.range M.sets.length).filter fun i => decide (e ∈ M.sets.getD i []) := by rfl

/-- Distance matrix of `mcspToUniformMedian M`. -/
theorem mcspToUniformMedian_dist (M : MCSPInst) :
    (mcspToUniformMedian M).dist = (List.range M.sets.length).map fun u =>
      (List.range M.sets.length).map fun v => if u = v then (0 : ℚ) else 1 := by rfl

/-- Facility count `k` of `mcspToUniformMedian M`. -/
theorem mcspToUniformMedian_k (M : MCSPInst) :
    (mcspToUniformMedian M).k = M.sets.length - M.t := by rfl

/-- Lift a facility list `F` of `mcspToUniformMedian M` back to the complementary MCSP selection
`X' = X \ F`. -/
@[expose] def liftUniformMedianSol (M : MCSPInst) (F : List ℕ) : List ℕ :=
  (List.range M.sets.length).filter fun i => decide (i ∉ F)

/-- Filter characterization of `liftUniformMedianSol M F`. -/
theorem liftUniformMedianSol_eq_filter (M : MCSPInst) (F : List ℕ) :
    liftUniformMedianSol M F = (List.range M.sets.length).filter fun i => decide (i ∉ F) := by rfl

/-- Auxiliary strict-validity MCSP problem (`t < |X|`) where `k = |V| - t ≥ 1`. -/
noncomputable def minMCSPStrict : MinOptProblem MCSPInst (List ℕ) where
  IsValid M := M.IsValid ∧ M.t < M.sets.length
  Feasible := MCSPInst.Feasible
  cost M I := (M.congestion I : ℝ)
  opt M := (M.opt : ℝ)
  opt_le M I hM hI := by exact_mod_cast M.opt_le hM.1.ht hI
  exists_opt M hM := by
    obtain ⟨I, hI, hopt⟩ := M.exists_opt hM.1.ht
    exact ⟨I, hI, by exact_mod_cast hopt⟩

/-- Lookup distance in `mcspToUniformMedian M` is `0` on the diagonal and `1` off the diagonal. -/
theorem distAt_mcspToUniformMedian (M : MCSPInst) {u v : ℕ}
    (hu : u < M.sets.length) (hv : v < M.sets.length) :
    (mcspToUniformMedian M).distAt u v = if u = v then 0 else 1 := by
  rw [RobustKMedianInst.distAt_eq]
  simp only [mcspToUniformMedian, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, Option.map_some, Option.getD_some, List.getElem?_range hv]

/-- For every `MCSPInst` with `M.t < M.sets.length`, `mcspToUniformMedian M` is a valid
uniform-metric Robust `k`-Median instance with `|V| = |X|`, `|S| = |U|`, and `k = |V| - t`. -/
theorem isUniformInst_mcspToUniformMedian {M : MCSPInst} (hlt : M.t < M.sets.length) :
    (mcspToUniformMedian M).IsUniformInst := by
  refine ⟨⟨?_, Nat.sub_pos_of_lt hlt, Nat.sub_le _ _, by simp [mcspToUniformMedian],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun u hu v hv => distAt_mcspToUniformMedian M hu hv⟩
  · change 0 < M.sets.length
    omega
  · intro u hu
    change u < M.sets.length at hu
    simp [mcspToUniformMedian, List.getD_eq_getElem?_getD, List.getElem?_range hu]
  · intro u hu
    rw [distAt_mcspToUniformMedian M hu hu, ite_eq_left rfl]
  · intro u hu v hv h0
    rw [distAt_mcspToUniformMedian M hu hv] at h0
    by_contra hne
    simp [hne] at h0
  · intro u hu v hv
    rw [distAt_mcspToUniformMedian M hu hv, distAt_mcspToUniformMedian M hv hu]
    by_cases h1 : u = v <;> simp [h1, eq_comm]
  · intro u hu v hv
    rw [distAt_mcspToUniformMedian M hu hv]
    split_ifs <;> norm_num
  · intro u hu v hv w hw
    rw [distAt_mcspToUniformMedian M hu hw, distAt_mcspToUniformMedian M hu hv,
      distAt_mcspToUniformMedian M hv hw]
    by_cases huv : u = v <;> by_cases hvw : v = w <;> by_cases huw : u = w <;> simp_all
  · intro S hS
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hS
    exact List.nodup_range.filter _
  · intro S hS v hv
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hS
    exact List.mem_range.mp (List.mem_filter.mp hv).1

/-- Lifting a feasible facility set `F` of `mcspToUniformMedian M` yields a feasible MCSP
selection of size `M.t`. -/
theorem feasible_liftUniformMedianSol {M : MCSPInst} (hlt : M.t < M.sets.length) {F : List ℕ}
    (hF : (mcspToUniformMedian M).Feasible F) :
    M.Feasible (liftUniformMedianSol M F) := by
  refine ⟨List.nodup_range.filter _, ?_, fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1⟩
  have hdisj : Disjoint (liftUniformMedianSol M F).toFinset F.toFinset := by
    rw [Finset.disjoint_left]
    intro i hiL hiF
    have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hiL)).2
    simp [List.mem_toFinset.mp hiF] at hmem
  have hunion : (liftUniformMedianSol M F).toFinset ∪ F.toFinset =
      (List.range M.sets.length).toFinset := by
    ext i
    simp only [Finset.mem_union, List.mem_toFinset, liftUniformMedianSol, List.mem_filter,
      decide_eq_true_eq, List.mem_range]
    constructor
    · rintro (⟨hi, _⟩ | hiF)
      · exact hi
      · exact hF.mem_lt i hiF
    · intro hi
      by_cases hiF : i ∈ F
      · exact Or.inr hiF
      · exact Or.inl ⟨hi, hiF⟩
  have hnodup : (liftUniformMedianSol M F).Nodup := List.nodup_range.filter _
  have hsum : (liftUniformMedianSol M F).length + F.length = M.sets.length := by
    rw [← List.toFinset_card_of_nodup hnodup,
      ← List.toFinset_card_of_nodup hF.nodup, ← Finset.card_union_of_disjoint hdisj, hunion,
      List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hFlen : F.length = M.sets.length - M.t := hF.length_eq
  omega

/-- Exact cost preservation for `mcspToUniformMedian` and `liftUniformMedianSol`. -/
theorem cost_liftUniformMedianSol_eq {M : MCSPInst} (hlt : M.t < M.sets.length) {F : List ℕ}
    (hF : (mcspToUniformMedian M).Feasible F) :
    (M.congestion (liftUniformMedianSol M F) : ℝ) = ((mcspToUniformMedian M).objRat F : ℝ) := by
  have hU := isUniformInst_mcspToUniformMedian hlt
  have hFne : F ≠ [] := by
    intro hnil
    have hlen := hF.length_eq
    simp [hnil, mcspToUniformMedian] at hlen
    omega
  have hcdist : ∀ v < M.sets.length,
      (mcspToUniformMedian M).clientDist F v = if v ∈ F then 0 else 1 := by
    intro v hv
    split_ifs with hvF
    · refine le_antisymm ?_ ?_
      · calc (mcspToUniformMedian M).clientDist F v
            ≤ (mcspToUniformMedian M).distAt v v := RobustKMedianInst.clientDist_le hvF
          _ = 0 := by rw [distAt_mcspToUniformMedian M hv hv, ite_eq_left rfl]
      · rw [RobustKMedianInst.le_clientDist_iff hFne]
        intro u hu
        exact hU.valid.dist_nonneg v hv u (hF.mem_lt u hu)
    · refine le_antisymm ?_ ?_
      · obtain ⟨u, huF⟩ := List.exists_mem_of_ne_nil F hFne
        have hne : v ≠ u := fun h => hvF (h ▸ huF)
        calc (mcspToUniformMedian M).clientDist F v
            ≤ (mcspToUniformMedian M).distAt v u := RobustKMedianInst.clientDist_le huF
          _ = 1 := by rw [distAt_mcspToUniformMedian M hv (hF.mem_lt u huF), ite_eq_right hne]
      · rw [RobustKMedianInst.le_clientDist_iff hFne]
        intro u hu
        have hne : v ≠ u := fun h => hvF (h ▸ hu)
        rw [distAt_mcspToUniformMedian M hv (hF.mem_lt u hu), ite_eq_right hne]
  have hcong_eq : ∀ e < M.univSize,
      (M.congestionAt (liftUniformMedianSol M F) e : ℚ) =
        (mcspToUniformMedian M).clientSetCost F
          ((List.range M.sets.length).filter fun i => decide (e ∈ M.sets.getD i [])) := by
    intro e _
    rw [RobustKMedianInst.clientSetCost_eq_sum, MCSPInst.congestionAt_eq_countP]
    unfold liftUniformMedianSol
    have hmap : (((List.range M.sets.length).filter fun i => decide (e ∈ M.sets.getD i [])).map
        ((mcspToUniformMedian M).clientDist F)) =
        (((List.range M.sets.length).filter fun i => decide (e ∈ M.sets.getD i [])).map
          fun i => if i ∈ F then (0 : ℚ) else 1) :=
      List.map_congr_left fun i hi => hcdist i (List.mem_range.mp (List.mem_filter.mp hi).1)
    rw [hmap]
    have hsum_filter : ∀ l : List ℕ,
        (l.map fun i => if i ∈ F then (0 : ℚ) else 1).sum =
          ((l.countP fun i => decide (i ∉ F)) : ℚ) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        by_cases ha : a ∈ F <;> simp [ha, add_comm]
    rw [hsum_filter, List.countP_filter, List.countP_filter]
    congr 1
    refine List.countP_congr fun i _ => ?_
    simp [Bool.and_comm]
  have hobj_eq : (M.congestion (liftUniformMedianSol M F) : ℚ) =
      (mcspToUniformMedian M).objRat F := by
    rw [MCSPInst.congestion_eq_foldl, RobustKMedianInst.objRat_eq_foldl]
    simp only [mcspToUniformMedian, List.map_map]
    have hlists : ((List.range M.univSize).map
        (fun e => (M.congestionAt (liftUniformMedianSol M F) e : ℚ))) =
        ((List.range M.univSize).map
          ((mcspToUniformMedian M).clientSetCost F ∘ fun e =>
            (List.range M.sets.length).filter fun i => decide (e ∈ M.sets.getD i []))) :=
      List.map_congr_left fun e he => hcong_eq e (List.mem_range.mp he)
    have hfold_cast : ∀ (l : List ℕ) (init : ℕ),
        ((l.foldl max init : ℕ) : ℚ) = (l.map (fun n : ℕ => (n : ℚ))).foldl max (init : ℚ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro init
        rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih, Nat.cast_max]
    rw [hfold_cast, List.map_map, Nat.cast_zero]
    exact congrArg (fun l => l.foldl max 0) hlists
  exact_mod_cast hobj_eq

/-- Exact optimum preservation for `mcspToUniformMedian`. -/
theorem opt_mcspToUniformMedian_eq {M : MCSPInst} (hM : M.IsValid) (hlt : M.t < M.sets.length) :
    (mcspToUniformMedian M).opt = (M.opt : ℝ) := by
  have hU := isUniformInst_mcspToUniformMedian hlt
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hIopt⟩ := M.exists_opt hM.ht
    let F := (List.range M.sets.length).filter fun i => decide (i ∉ I)
    have hF : (mcspToUniformMedian M).Feasible F := by
      refine ⟨List.nodup_range.filter _, ?_,
        fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1⟩
      have hdisj : Disjoint F.toFinset I.toFinset := by
        rw [Finset.disjoint_left]
        intro i hiF hiI
        have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hiF)).2
        simp [List.mem_toFinset.mp hiI] at hmem
      have hunion : F.toFinset ∪ I.toFinset = (List.range M.sets.length).toFinset := by
        ext i
        simp only [Finset.mem_union, List.mem_toFinset, F, List.mem_filter, decide_eq_true_eq,
          List.mem_range]
        constructor
        · rintro (⟨hi, _⟩ | hiI)
          · exact hi
          · exact hI.mem_lt i hiI
        · intro hi
          by_cases hiI : i ∈ I
          · exact Or.inr hiI
          · exact Or.inl ⟨hi, hiI⟩
      have hsum : F.length + I.length = M.sets.length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
          ← List.toFinset_card_of_nodup hI.nodup, ← Finset.card_union_of_disjoint hdisj, hunion,
          List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      have hIlen : I.length = M.t := hI.length_eq
      change F.length = M.sets.length - M.t
      omega
    have hlift_perm : (liftUniformMedianSol M F).toFinset = I.toFinset := by
      ext i
      simp only [liftUniformMedianSol, F, List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq, not_and, not_not]
      exact ⟨fun ⟨hi, h⟩ => h hi, fun hiI => ⟨hI.mem_lt i hiI, fun _ => hiI⟩⟩
    have hcong_same : M.congestion (liftUniformMedianSol M F) = M.congestion I := by
      rw [M.congestion_eq_sup, M.congestion_eq_sup]
      refine Finset.sup_congr rfl fun e _ => ?_
      rw [MCSPInst.congestionAt_eq_countP, MCSPInst.congestionAt_eq_countP]
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((feasible_liftUniformMedianSol hlt hF).nodup.filter _),
        ← List.toFinset_card_of_nodup (hI.nodup.filter _)]
      congr 1
      ext i
      simp only [List.mem_toFinset, List.mem_filter]
      have := congrArg (i ∈ ·) hlift_perm
      simp only [List.mem_toFinset] at this
      rw [this]
    calc (mcspToUniformMedian M).opt
        ≤ ((mcspToUniformMedian M).objRat F : ℝ) := RobustKMedianInst.opt_le hU.valid hF
      _ = (M.congestion (liftUniformMedianSol M F) : ℝ) :=
          (cost_liftUniformMedianSol_eq hlt hF).symm
      _ = (M.congestion I : ℝ) := by rw [hcong_same]
      _ = (M.opt : ℝ) := by exact_mod_cast hIopt
  · obtain ⟨F, hF, hFopt⟩ := RobustKMedianInst.exists_opt hU.valid
    rw [← hFopt, ← cost_liftUniformMedianSol_eq hlt hF]
    exact_mod_cast M.opt_le hM.ht (feasible_liftUniformMedianSol hlt hF)

/-! #### Polynomial-Time Certificates for `mcspToUniformMedian` and `liftUniformMedianSol` -/

private theorem computableInPolyTime_mcspFields :
    ComputableInPolyTime (fun M : MCSPInst => (M.univSize, M.sets, M.t))
      encMCSPInst (encPair encNat (encPair (encList (encList encNat)) encNat)) :=
  ComputableInPolyTime.of_eq fun M => (encMCSPInst_apply M).symm

private theorem computableInPolyTime_mcspUnivSize :
    ComputableInPolyTime MCSPInst.univSize encMCSPInst encNat :=
  computableInPolyTime_mcspFields.fst'

private theorem computableInPolyTime_mcspSets :
    ComputableInPolyTime MCSPInst.sets encMCSPInst (encList (encList encNat)) :=
  computableInPolyTime_mcspFields.snd'.fst'

private theorem computableInPolyTime_mcspT :
    ComputableInPolyTime MCSPInst.t encMCSPInst encNat :=
  computableInPolyTime_mcspFields.snd'.snd'

/-- Polynomial-time constructor for `RobustKMedianInst`. -/
theorem computableInPolyTime_robustKMedianMk {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {S : γ → List (List ℕ)} {d : γ → List (List ℚ)} {k : γ → ℕ}
    (hn : ComputableInPolyTime n enc encNat)
    (hS : ComputableInPolyTime S enc (encList (encList encNat)))
    (hd : ComputableInPolyTime d enc (encList (encList encRat)))
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => RobustKMedianInst.mk (n x) (S x) (d x) (k x))
      enc encRobustKMedianInst :=
  (hn.prod (hS.prod (hd.prod hk))).of_enc_eq fun _ => encRobustKMedianInst_apply _

/-- Polynomial-time projections for `RobustKMedianInst`. -/
theorem computableInPolyTime_robustKMedianFields :
    ComputableInPolyTime (fun I : RobustKMedianInst => (I.numLocs, I.clientSets, I.dist, I.k))
      encRobustKMedianInst
      (encPair encNat
        (encPair (encList (encList encNat)) (encPair (encList (encList encRat)) encNat))) :=
  ComputableInPolyTime.of_eq fun I => (encRobustKMedianInst_apply I).symm

/-- Helper: `List.range` with unary input and binary-encoded list output is polynomial-time. -/
theorem computableInPolyTime_range_encNat :
    ComputableInPolyTime List.range encUnary (encList encNat) := by
  have h1 : ComputableInPolyTime List.range encUnary (encList encUnary) := by fun_prop
  exact (ComputableInPolyTime.map unary_to_binary).comp h1 |>.of_enc_eq fun n => by
    simp

/-- Helper: `mcspToUniformMedian` runs in polynomial time in the size of the MCSP instance
(note `M.univSize` is bounded by the total number of elements listed in `M.sets` when `M.IsValid`,
so we cap `List.range M.univSize` by `min M.univSize M.sets.flatten.length` to ensure polynomial
runtime unconditionally on all `M : MCSPInst`, agreeing identically on every valid `M`!). -/
def mcspToUniformMedianPoly (M : MCSPInst) : RobustKMedianInst where
  numLocs := M.sets.length
  clientSets := (List.range (min M.univSize M.sets.flatten.length)).map fun e =>
    (List.range M.sets.length).filter fun i => decide (e ∈ M.sets.getD i [])
  dist := (List.range M.sets.length).map fun u =>
    (List.range M.sets.length).map fun v => if u = v then (0 : ℚ) else 1
  k := M.sets.length - M.t

/-- On every valid `MCSPInst`, `mcspToUniformMedianPoly M = mcspToUniformMedian M`. -/
theorem mcspToUniformMedianPoly_eq_of_isValid {M : MCSPInst} (hM : M.IsValid) :
    mcspToUniformMedianPoly M = mcspToUniformMedian M := by
  have hle : M.univSize ≤ M.sets.flatten.length := by
    have hsub : (List.range M.univSize).toFinset ⊆ M.sets.flatten.toFinset := by
      intro e he
      rw [List.mem_toFinset, List.mem_range] at he
      obtain ⟨X, hX, heX⟩ := hM.covering e he
      exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨X, hX, heX⟩)
    calc M.univSize
        = (List.range M.univSize).toFinset.card := by
          rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      _ ≤ M.sets.flatten.toFinset.card := Finset.card_le_card hsub
      _ ≤ M.sets.flatten.length := List.toFinset_card_le _
  simp only [mcspToUniformMedianPoly, mcspToUniformMedian, Nat.min_eq_left hle]

/-- **Lemma 7 (`lm:equivalence`, polynomial-time certificate)**: `mcspToUniformMedianPoly` is
computable in polynomial time under `encMCSPInst` and `encRobustKMedianInst`. -/
theorem computableInPolyTime_mcspToUniformMedianPoly :
    ComputableInPolyTime mcspToUniformMedianPoly encMCSPInst encRobustKMedianInst := by
  have hlenU : ComputableInPolyTime (fun M : MCSPInst => M.sets.length) encMCSPInst encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp computableInPolyTime_mcspSets
  have hlenN : ComputableInPolyTime (fun M : MCSPInst => M.sets.length) encMCSPInst encNat :=
    unary_to_binary.comp hlenU
  have hflat : ComputableInPolyTime (fun M : MCSPInst => M.sets.flatten.length)
      encMCSPInst encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.flatten encNat).comp computableInPolyTime_mcspSets)
  have hminU : ComputableInPolyTime (fun M : MCSPInst => min M.univSize M.sets.flatten.length)
      encMCSPInst encUnary := by
    have h := ComputableInPolyTime.binary_min_unary' hflat computableInPolyTime_mcspUnivSize
    convert h using 1
    funext M
    exact Nat.min_comm _ _
  have hrangeU : ComputableInPolyTime
      (fun M : MCSPInst => List.range (min M.univSize M.sets.flatten.length))
      encMCSPInst (encList encNat) :=
    computableInPolyTime_range_encNat.comp hminU
  have hrangeI : ComputableInPolyTime (fun M : MCSPInst => List.range M.sets.length)
      encMCSPInst (encList encNat) :=
    computableInPolyTime_range_encNat.comp hlenU
  have hrangeIU : ComputableInPolyTime (fun M : MCSPInst => List.range M.sets.length)
      encMCSPInst (encList encUnary) :=
    ComputableInPolyTime.range.comp hlenU
  have htestU : ComputableInPolyTime
      (fun p : (MCSPInst × ℕ) × ℕ => decide (p.1.2 ∈ p.1.1.sets.getD p.2 []))
      (encPair (encPair encMCSPInst encNat) encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun p : (MCSPInst × ℕ) × ℕ => p.1.2)
        (encPair (encPair encMCSPInst encNat) encUnary) encNat :=
      (ComputableInPolyTime.snd encMCSPInst encNat).comp (ComputableInPolyTime.fst _ _)
    have h2 : ComputableInPolyTime (fun p : (MCSPInst × ℕ) × ℕ => p.1.1.sets.getD p.2 [])
        (encPair (encPair encMCSPInst encNat) encUnary) (encList encNat) :=
      ComputableInPolyTime.listGetDWithInput
        ((computableInPolyTime_mcspSets.comp (ComputableInPolyTime.fst _ _)).comp
          (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) []
    exact ComputableInPolyTime.decide_mem h2 h1
  have hS_row : ComputableInPolyTime
      (fun p : MCSPInst × ℕ =>
        (List.range p.1.sets.length).filter fun i => decide (p.2 ∈ p.1.sets.getD i []))
      (encPair encMCSPInst encNat) (encList encNat) := by
    have hfiltU : ComputableInPolyTime
        (fun p : MCSPInst × ℕ =>
          (List.range p.1.sets.length).filter fun i => decide (p.2 ∈ p.1.sets.getD i []))
        (encPair encMCSPInst encNat) (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (hrangeIU.comp (ComputableInPolyTime.fst _ _)) htestU
    exact ((ComputableInPolyTime.map unary_to_binary).comp hfiltU).of_enc_eq fun p => by simp
  have hS : ComputableInPolyTime
      (fun M : MCSPInst =>
        (List.range (min M.univSize M.sets.flatten.length)).map fun e =>
          (List.range M.sets.length).filter fun i => decide (e ∈ M.sets.getD i []))
      encMCSPInst (encList (encList encNat)) :=
    ComputableInPolyTime.mapWith hS_row ComputableInPolyTime.id' hrangeU
  have hd_entry : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.1 = p.2 then (0 : ℚ) else 1)
      (encPair encNat encNat) encRat := by
    have heq : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
        (encPair encNat encNat) encBool := by fun_prop
    convert heq.ite (ComputableInPolyTime.const (0 : ℚ)) (ComputableInPolyTime.const (1 : ℚ))
      using 1
    funext p
    simp
  have hd_row : ComputableInPolyTime
      (fun p : MCSPInst × ℕ =>
        (List.range p.1.sets.length).map fun v => if p.2 = v then (0 : ℚ) else 1)
      (encPair encMCSPInst encNat) (encList encRat) :=
    ComputableInPolyTime.mapWith hd_entry (ComputableInPolyTime.snd _ _)
      (hrangeI.comp (ComputableInPolyTime.fst _ _))
  have hd : ComputableInPolyTime
      (fun M : MCSPInst =>
        (List.range M.sets.length).map fun u =>
          (List.range M.sets.length).map fun v => if u = v then (0 : ℚ) else 1)
      encMCSPInst (encList (encList encRat)) :=
    ComputableInPolyTime.mapWith hd_row ComputableInPolyTime.id' hrangeI
  have hk : ComputableInPolyTime (fun M : MCSPInst => M.sets.length - M.t) encMCSPInst encNat :=
    ComputableInPolyTime.binary_sub' hlenN computableInPolyTime_mcspT
  exact computableInPolyTime_robustKMedianMk hlenN hS hd hk

/-- Polynomial-time certificate for `liftUniformMedianSol`. -/
theorem computableInPolyTime_liftUniformMedianSol :
    ComputableInPolyTime (fun p : MCSPInst × List ℕ => liftUniformMedianSol p.1 p.2)
      (encPair encMCSPInst (encList encNat)) (encList encNat) := by
  have hlenU : ComputableInPolyTime (fun p : MCSPInst × List ℕ => p.1.sets.length)
      (encPair encMCSPInst (encList encNat)) encUnary :=
    ((ComputableInPolyTime.length_list (encList encNat)).comp computableInPolyTime_mcspSets).comp
      (ComputableInPolyTime.fst _ _)
  have hrange : ComputableInPolyTime (fun p : MCSPInst × List ℕ => List.range p.1.sets.length)
      (encPair encMCSPInst (encList encNat)) (encList encNat) :=
    computableInPolyTime_range_encNat.comp hlenU
  have hmem : ComputableInPolyTime
      (fun q : (MCSPInst × List ℕ) × ℕ => !(decide (q.2 ∈ q.1.2)))
      (encPair (encPair encMCSPInst (encList encNat)) encNat) encBool := by
    have h1 : ComputableInPolyTime
        (fun q : (MCSPInst × List ℕ) × ℕ => decide (q.2 ∈ q.1.2))
        (encPair (encPair encMCSPInst (encList encNat)) encNat) encBool :=
      ComputableInPolyTime.decide_mem
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_not.comp h1
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (p : MCSPInst × List ℕ) (i : ℕ) => !(decide (i ∈ p.2))) hrange hmem
  convert hfilt using 1
  funext p
  simp [liftUniformMedianSol]

/-- **Lemma 7 (`lm:equivalence`, full approximation-preserving reduction)**:
MCSP reduces in polynomial time to uniform-metric Robust `k`-Median with identical objective
values and approximation ratio `ρ ↦ ρ`. -/
theorem approxPreservingReducible_mcsp_uniformMedian :
    ApproxPreservingReducible minMCSPStrict minRobustKMedianUniform
      encMCSPInst encRobustKMedianInst (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨mcspToUniformMedianPoly, liftUniformMedianSol,
    computableInPolyTime_mcspToUniformMedianPoly, computableInPolyTime_liftUniformMedianSol,
    ?_, ?_, ?_⟩
  · intro M ⟨hM, hlt⟩
    rw [mcspToUniformMedianPoly_eq_of_isValid hM]
    exact isUniformInst_mcspToUniformMedian hlt
  · intro M F ⟨hM, hlt⟩ hF
    rw [mcspToUniformMedianPoly_eq_of_isValid hM] at hF
    exact feasible_liftUniformMedianSol hlt hF
  · intro M ρ F ⟨hM, hlt⟩ hF hbound
    rw [mcspToUniformMedianPoly_eq_of_isValid hM] at hF hbound
    change (M.congestion (liftUniformMedianSol M F) : ℝ) ≤ ρ * (M.opt : ℝ)
    rw [cost_liftUniformMedianSol_eq hlt hF, ← opt_mcspToUniformMedian_eq hM hlt]
    exact hbound

/-! ### Section 3.1 (`sec:gap`): Integrality Gap for the MCSP LP Relaxation -/

/-- Natural LP relaxation of MCSP (`main.tex` §3.1, L323-327):
fractional indicators `0 ≤ y(X) ≤ 1` summing to `t`, with fractional congestion `≤ z` on every
element `e ∈ U`. -/
def MCSPLPFeasible {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
    (M : MCSPInstance U ι) (y : ι → ℝ) (z : ℝ) : Prop :=
  (∀ i : ι, 0 ≤ y i ∧ y i ≤ 1) ∧
    (∑ i : ι, y i = (M.t : ℝ)) ∧
    (∀ e : U, ∑ i ∈ Finset.univ.filter (fun i => e ∈ M.sets i), y i ≤ z)

/-- The bad integrality-gap MCSP instance (`main.tex` §3.1, L329-332):
for `d ≥ 1`, `η = d²`, `U = {I ⊆ Fin η | |I| = d}`, `X_i = {I ∈ U | i ∈ I}`, `t = d`. -/
def integralityGapInstance (d : ℕ) (hd : 1 ≤ d) :
    MCSPInstance {I : Finset (Fin (d ^ 2)) // I.card = d} (Fin (d ^ 2)) where
  sets i := Finset.univ.filter fun I => i ∈ I.1
  t := d
  ht := by
    rw [Fintype.card_fin, sq]
    exact Nat.le_mul_of_pos_left d hd

/-- Universe size `|U| = (d²).choose d` of `integralityGapInstance d`. -/
theorem card_integralityGap_univ (d : ℕ) :
    Fintype.card {I : Finset (Fin (d ^ 2)) // I.card = d} = (d ^ 2).choose d := by
  have hfilt : (Finset.univ.filter fun I : Finset (Fin (d ^ 2)) => I.card = d) =
      (Finset.univ : Finset (Fin (d ^ 2))).powersetCard d := by
    ext I
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `integralityGapInstance d` is covering (`⋃ X_i = U`). -/
theorem integralityGap_isCovering (d : ℕ) (hd : 1 ≤ d) :
    (integralityGapInstance d hd).IsCovering := by
  rw [MCSPInstance.isCovering_iff]
  intro I
  have hne : I.1.Nonempty := Finset.card_pos.mp (by omega : 0 < I.1.card)
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- **Section 3.1 (fractional LP optimum = 1)**:
assigning `y(X_i) = 1 / d` is LP-feasible with `z = 1`, and every LP-feasible `(y, z)` satisfies
`1 ≤ z`. -/
theorem integralityGap_lp_opt_eq_one (d : ℕ) (hd : 1 ≤ d) :
    MCSPLPFeasible (integralityGapInstance d hd) (fun _ => (1 : ℝ) / d) 1 ∧
      ∀ y z, MCSPLPFeasible (integralityGapInstance d hd) y z → 1 ≤ z := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · refine ⟨fun _ => ⟨by positivity, (div_le_one hd_pos).mpr hd_ge1⟩, ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        integralityGapInstance]
      push_cast
      field_simp [hd_pos.ne']
    · intro I
      have hfilt : (Finset.univ.filter fun i : Fin (d ^ 2) =>
          I ∈ (integralityGapInstance d hd).sets i) = I.1 := by
        ext i
        simp [integralityGapInstance]
      rw [hfilt, Finset.sum_const, I.2, nsmul_eq_mul]
      field_simp [hd_pos.ne']
      exact le_rfl
  · intro y z ⟨_, hsum_y, hcong⟩
    have hdouble :
        ∑ I : {I : Finset (Fin (d ^ 2)) // I.card = d},
          ∑ i ∈ Finset.univ.filter (fun i : Fin (d ^ 2) =>
            I ∈ (integralityGapInstance d hd).sets i), y i =
        (Fintype.card {I : Finset (Fin (d ^ 2)) // I.card = d} : ℝ) := by
      have hswap :
          ∑ I : {I : Finset (Fin (d ^ 2)) // I.card = d},
            ∑ i ∈ Finset.univ.filter (fun i : Fin (d ^ 2) =>
              I ∈ (integralityGapInstance d hd).sets i), y i =
          ∑ i : Fin (d ^ 2), ((integralityGapInstance d hd).sets i).card * y i := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      have hcard_each : ∀ i : Fin (d ^ 2),
          ((integralityGapInstance d hd).sets i).card * d = (d ^ 2).choose d := by
        intro i
        have hbi : ((integralityGapInstance d hd).sets i).card = (d ^ 2 - 1).choose (d - 1) := by
          let e : {I : {I : Finset (Fin (d ^ 2)) // I.card = d} // i ∈ I.1} ≃
              {J : Finset (Fin (d ^ 2)) // J ⊆ Finset.univ.erase i ∧ J.card = d - 1} :=
            { toFun := fun I => ⟨I.1.1.erase i,
                ⟨Finset.erase_subset_erase i (Finset.subset_univ _), by
                  rw [Finset.card_erase_of_mem I.2, I.1.2]⟩⟩
              invFun := fun J => ⟨⟨insert i J.1, by
                  have hni : i ∉ J.1 := fun h => (Finset.mem_erase.mp (J.2.1 h)).1 rfl
                  rw [Finset.card_insert_of_notMem hni, J.2.2]
                  omega⟩, Finset.mem_insert_self i J.1⟩
              left_inv := fun I => by
                apply Subtype.ext
                apply Subtype.ext
                exact Finset.insert_erase I.2
              right_inv := fun J => by
                have hni : i ∉ J.1 := fun h => (Finset.mem_erase.mp (J.2.1 h)).1 rfl
                apply Subtype.ext
                exact Finset.erase_insert hni }
          have h1 : ((integralityGapInstance d hd).sets i).card =
              Fintype.card {I : {I : Finset (Fin (d ^ 2)) // I.card = d} // i ∈ I.1} := by
            rw [Fintype.card_subtype]
            rfl
          have h2 : Fintype.card
              {J : Finset (Fin (d ^ 2)) // J ⊆ Finset.univ.erase i ∧ J.card = d - 1} =
              ((Finset.univ.erase i : Finset (Fin (d ^ 2))).powersetCard (d - 1)).card := by
            rw [Fintype.card_subtype]
            congr 1
            ext J
            simp [Finset.mem_powersetCard]
          rw [h1, Fintype.card_congr e, h2, Finset.card_powersetCard,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [hbi]
        have hrec := Nat.add_one_mul_choose_eq (d ^ 2 - 1) (d - 1)
        have hsub1 : d ^ 2 - 1 + 1 = d ^ 2 := Nat.sub_add_cancel (by nlinarith)
        have hsub2 : d - 1 + 1 = d := Nat.sub_add_cancel hd
        rw [hsub1, hsub2] at hrec
        have hsq : d ^ 2 = d * d := sq d
        have hmul : (d ^ 2 - 1).choose (d - 1) * (d * d) = (d ^ 2).choose d * d := by
          calc (d ^ 2 - 1).choose (d - 1) * (d * d)
              = d ^ 2 * (d ^ 2 - 1).choose (d - 1) := by rw [← hsq, Nat.mul_comm]
            _ = (d ^ 2).choose d * d := hrec
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by linarith)
      rw [hswap, card_integralityGap_univ]
      have hterm : ∀ i : Fin (d ^ 2),
          (((integralityGapInstance d hd).sets i).card : ℝ) * y i =
            ((d ^ 2).choose d : ℝ) / d * y i := by
        intro i
        have hci : (((integralityGapInstance d hd).sets i).card : ℝ) * d =
            ((d ^ 2).choose d : ℝ) := by exact_mod_cast hcard_each i
        have hdiv : (((integralityGapInstance d hd).sets i).card : ℝ) =
            ((d ^ 2).choose d : ℝ) / d := (eq_div_iff hd_pos.ne').mpr hci
        rw [hdiv]
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, hsum_y]
      change ((d ^ 2).choose d : ℝ) / d * (d : ℝ) = ((d ^ 2).choose d : ℝ)
      field_simp [hd_pos.ne']
    have hbound : (Fintype.card {I : Finset (Fin (d ^ 2)) // I.card = d} : ℝ) ≤
        (Fintype.card {I : Finset (Fin (d ^ 2)) // I.card = d} : ℝ) * z := by
      calc (Fintype.card {I : Finset (Fin (d ^ 2)) // I.card = d} : ℝ)
          = ∑ I : {I : Finset (Fin (d ^ 2)) // I.card = d},
              ∑ i ∈ Finset.univ.filter (fun i : Fin (d ^ 2) =>
                I ∈ (integralityGapInstance d hd).sets i), y i := hdouble.symm
        _ ≤ ∑ _I : {I : Finset (Fin (d ^ 2)) // I.card = d}, z :=
            Finset.sum_le_sum fun I _ => hcong I
        _ = (Fintype.card {I : Finset (Fin (d ^ 2)) // I.card = d} : ℝ) * z := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < Fintype.card {I : Finset (Fin (d ^ 2)) // I.card = d} := by
      rw [card_integralityGap_univ]
      have hle : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left d hd
      exact_mod_cast Nat.choose_pos hle
    nlinarith

/-- **Section 3.1 (integral optimum = `d`)**: every integral solution of `integralityGapInstance d`
has congestion exactly `d`, so `optCongestion = d`. -/
theorem integralityGap_integral_opt_eq (d : ℕ) (hd : 1 ≤ d) :
    (∀ X' : Finset (Fin (d ^ 2)), X'.card = d →
      (integralityGapInstance d hd).congestion X' = d) ∧
    (integralityGapInstance d hd).optCongestion = d := by
  have hall : ∀ X' : Finset (Fin (d ^ 2)), X'.card = d →
      (integralityGapInstance d hd).congestion X' = d := by
    intro X' hcard
    refine le_antisymm ?_ ?_
    · rw [MCSPInstance.congestion_le_iff]
      intro I
      rw [MCSPInstance.congestionAt_eq_card_filter]
      exact (Finset.card_filter_le _ _).trans hcard.le
    · let I : {I : Finset (Fin (d ^ 2)) // I.card = d} := ⟨X', hcard⟩
      have hcongI : (integralityGapInstance d hd).congestionAt X' I = d := by
        rw [MCSPInstance.congestionAt_eq_card_filter]
        have hfilt : X'.filter (fun i => I ∈ (integralityGapInstance d hd).sets i) = X' := by
          ext i
          simp [integralityGapInstance, I]
        rw [hfilt, hcard]
      exact hcongI.ge.trans ((integralityGapInstance d hd).congestionAt_le_congestion X' I)
  refine ⟨hall, ?_⟩
  obtain ⟨X', hX'card, hX'opt⟩ := (integralityGapInstance d hd).exists_opt
  rw [← hX'opt]
  exact hall X' hX'card

/-- **Section 3.1 (asymptotic `Ω(log m / log log m)` gap)**: for `d ≥ 3`, with
`m = |U| = (d²).choose d`, we have `d ^ d ≤ m ≤ d ^ (2 * d)` and
`Real.log m / Real.log (Real.log m) ≤ 2 * d`. -/
theorem integralityGap_asymptotic {d : ℕ} (hd : 3 ≤ d) :
    let m := Fintype.card {I : Finset (Fin (d ^ 2)) // I.card = d}
    d ^ d ≤ m ∧ m ≤ d ^ (2 * d) ∧
      Real.log m / Real.log (Real.log m) ≤ 2 * (d : ℝ) := by
  intro m
  have hm_eq : m = (d ^ 2).choose d := card_integralityGap_univ d
  have hupper : m ≤ d ^ (2 * d) := by
    rw [hm_eq]
    have h1 : (d ^ 2).choose d ≤ (d ^ 2) ^ d := by
      have hfac1 : (1 : ℝ) ≤ (d.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos d)
      have hr : ((d ^ 2).choose d : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) ^ d :=
        (Nat.choose_le_pow_div d (d ^ 2)).trans (div_le_self (by positivity) hfac1)
      exact_mod_cast hr
    rw [← pow_mul] at h1
    exact h1
  have hlower : d ^ d ≤ m := by
    rw [hm_eq]
    have hfac : (d ^ 2).descFactorial d = d.factorial * (d ^ 2).choose d :=
      Nat.descFactorial_eq_factorial_mul_choose (d ^ 2) d
    have hdesc : ∀ k ≤ d, d ^ k * d.descFactorial k ≤ (d ^ 2).descFactorial k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
        have hih := ih (by omega)
        have hstep : d * (d - k) ≤ d ^ 2 - k := by
          have h1 : d * (d - k) = d * d - d * k := Nat.mul_sub_left_distrib d d k
          have h2 : k ≤ d * k := Nat.le_mul_of_pos_left k (by omega)
          rw [h1, sq]
          exact Nat.sub_le_sub_left h2 (d * d)
        calc d ^ k * d * ((d - k) * d.descFactorial k)
            = (d * (d - k)) * (d ^ k * d.descFactorial k) := by ring
          _ ≤ (d ^ 2 - k) * (d ^ 2).descFactorial k := Nat.mul_le_mul hstep hih
    have hge := hdesc d le_rfl
    rw [hfac, Nat.descFactorial_self, Nat.mul_comm] at hge
    exact Nat.le_of_mul_le_mul_left hge (Nat.factorial_pos d)
  refine ⟨hlower, hupper, ?_⟩
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < d ^ d := by positivity
    exact_mod_cast this.trans_le hlower
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hlog_m_le : Real.log m ≤ 2 * (d : ℝ) * Real.log (d : ℝ) := by
    calc Real.log m ≤ Real.log ((d : ℝ) ^ (2 * d)) :=
          Real.log_le_log hm_pos (by exact_mod_cast hupper)
      _ = ((2 * d : ℕ) : ℝ) * Real.log (d : ℝ) := Real.log_pow _ _
      _ = 2 * (d : ℝ) * Real.log (d : ℝ) := by push_cast; ring
  have hlog_m_ge : (d : ℝ) ≤ Real.log m := by
    have hlogd_ge1 : (1 : ℝ) ≤ Real.log (d : ℝ) := by
      have he : Real.exp 1 ≤ (d : ℝ) := by
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (d : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) * Real.log (d : ℝ) := mul_le_mul_of_nonneg_left hlogd_ge1 (by positivity)
      _ = Real.log ((d : ℝ) ^ d) := (Real.log_pow _ _).symm
      _ ≤ Real.log m := Real.log_le_log (by positivity) (by exact_mod_cast hlower)
  have hloglog_ge : Real.log (d : ℝ) ≤ Real.log (Real.log m) :=
    Real.log_le_log (by positivity) hlog_m_ge
  have hloglog_pos : 0 < Real.log (Real.log m) := hlog_d_pos.trans_le hloglog_ge
  rw [div_le_iff₀ hloglog_pos]
  calc Real.log m ≤ 2 * (d : ℝ) * Real.log (d : ℝ) := hlog_m_le
    _ ≤ 2 * (d : ℝ) * Real.log (Real.log m) := mul_le_mul_of_nonneg_left hloglog_ge (by positivity)

/-! ### Section 3.1 (`sec:gap`, L357-359): Randomized Rounding Tightness via Chernoff Bound -/

/-- Bernoulli `PMF Bool` with parameter `p ∈ [0, 1]`. -/
private noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => ENNReal.ofReal (if b then p else 1 - p), by
    convert hasSum_fintype (fun b : Bool => ENNReal.ofReal (if b then p else 1 - p))
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
      add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Independent Bernoulli randomized rounding distribution (`main.tex` §3.1, L358):
selects each set `i` independently with probability `min(1, 2 * y(i))`. -/
noncomputable def roundingPMF {ι : Type*} [Fintype ι] (y : ι → ℝ) : PMF (ι → Bool) :=
  Cslib.Probability.PMF.pi fun i =>
    bernoulliPMF (min 1 (max 0 (2 * y i))) (le_min zero_le_one (le_max_left _ _))
      (min_le_left _ _)

/-- **Section 3.1 (Chernoff randomized-rounding upper bound)**:
under `roundingPMF y` for an LP-feasible `(y, z)` with `1 ≤ z` and `m = |U| ≥ 16`, every element
`e ∈ U` has congestion at least `16 * z * (log m / log log m)` with probability at most
`1 / (4 * m)`. -/
theorem rounding_congestion_tail_le {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
    (M : MCSPInstance U ι) {y : ι → ℝ} {z : ℝ} (hLP : MCSPLPFeasible M y z)
    (hz : 1 ≤ z) (hm : 16 ≤ Fintype.card U) (e : U) :
    let m : ℝ := Fintype.card U
    let threshold : ℝ := 16 * z * (Real.log m / Real.log (Real.log m))
    ((roundingPMF y).toOuterMeasure
      {ω : ι → Bool | threshold ≤ ∑ i : ι, if ω i ∧ e ∈ M.sets i then (1 : ℝ) else 0}).toReal ≤
      1 / (4 * m) := by
  intro m threshold
  let p : ι → PMF Bool := fun i =>
    bernoulliPMF (min 1 (max 0 (2 * y i))) (le_min zero_le_one (le_max_left _ _))
      (min_le_left _ _)
  let score : ι → Bool → ℝ := fun i b => if b ∧ e ∈ M.sets i then 1 else 0
  have hscore : ∀ i b, b ∈ (p i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro i b _
    unfold score
    split_ifs <;> simp
  have hmean : ∑ i : ι, ∑ b : Bool, (p i b).toReal * score i b ≤ 2 * z := by
    have hterm : ∀ i : ι, ∑ b : Bool, (p i b).toReal * score i b ≤
        if e ∈ M.sets i then 2 * y i else 0 := by
      intro i
      rw [Fintype.sum_bool]
      by_cases he : e ∈ M.sets i
      · have hp0 : 0 ≤ min (1 : ℝ) (max 0 (2 * y i)) := le_min zero_le_one (le_max_left _ _)
        have htrue : (p i true).toReal = min (1 : ℝ) (max 0 (2 * y i)) := by
          change (ENNReal.ofReal (if true then min 1 (max 0 (2 * y i)) else _)).toReal = _
          rw [ite_eq_left rfl, ENNReal.toReal_ofReal hp0]
        simp only [score, he, and_true, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
          add_zero, htrue]
        have hy0 : 0 ≤ y i := (hLP.1 i).1
        exact (min_le_right _ _).trans (max_le (by linarith) le_rfl)
      · simp [score, he]
    calc ∑ i : ι, ∑ b : Bool, (p i b).toReal * score i b
        ≤ ∑ i : ι, if e ∈ M.sets i then 2 * y i else 0 := Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * ∑ i ∈ Finset.univ.filter (fun i => e ∈ M.sets i), y i := by
          rw [Finset.mul_sum, Finset.sum_filter]
      _ ≤ 2 * z := mul_le_mul_of_nonneg_left (hLP.2.2 e) (by norm_num)
  have hm16 : (16 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm
  have hlogm_gt2 : (2 : ℝ) < Real.log m := by
    have he2 : Real.exp 2 < (16 : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log 16 := Real.log_lt_log (Real.exp_pos 2) he2
      _ ≤ Real.log m := Real.log_le_log (by norm_num) hm16
  have hloglog_pos : 0 < Real.log (Real.log m) := Real.log_pos (by linarith)
  have hloglog_le : Real.log (Real.log m) ≤ Real.log m :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  let K : ℝ := 8 * (Real.log m / Real.log (Real.log m))
  have hK_ge8 : 8 ≤ K := by
    have hdiv : 1 ≤ Real.log m / Real.log (Real.log m) := (one_le_div hloglog_pos).mpr hloglog_le
    dsimp only [K]
    linarith
  have hδ_nonneg : 0 ≤ K - 1 := by linarith
  have hthresh : (1 + (K - 1)) * (2 * z) = threshold := by
    dsimp only [K, threshold]
    ring
  have hchernoff := pi_sum_ge_one_add_mul_le_exp_log p score hscore hmean hδ_nonneg
  rw [hthresh] at hchernoff
  refine hchernoff.trans ?_
  -- Bound `log K ≥ 2` and `log K ≥ (1 / 2) * log (log m)`.
  have hlog8_ge2 : (2 : ℝ) ≤ Real.log 8 := by
    have h1 := Real.exp_one_lt_d9
    have he2 : Real.exp 2 ≤ 8 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log 8 := Real.log_le_log (Real.exp_pos 2) he2
  have hlogK_ge2 : (2 : ℝ) ≤ Real.log K :=
    hlog8_ge2.trans (Real.log_le_log (by norm_num) hK_ge8)
  have hlogK_half : (1 / 2 : ℝ) * Real.log (Real.log m) ≤ Real.log K := by
    have hK_eq : K = 8 * Real.log m / Real.log (Real.log m) := by dsimp only [K]; ring
    rw [hK_eq, Real.log_div (by positivity) hloglog_pos.ne',
      Real.log_mul (by norm_num) (by linarith)]
    have hsub : Real.log (Real.log (Real.log m)) ≤ (1 / 2 : ℝ) * Real.log (Real.log m) := by
      have hhalf : Real.log (Real.log (Real.log m) / 2) ≤ Real.log (Real.log m) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hloglog_pos.ne' (by norm_num)] at hhalf
      have hlog2_lt1 : Real.log 2 < 1 := by
        calc Real.log 2 < Real.log (Real.exp 1) :=
              Real.log_lt_log (by norm_num)
                (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
          _ = 1 := Real.log_exp 1
      linarith
    linarith
  have hexp_arg : 2 * z * (K - 1 - (1 + (K - 1)) * Real.log (1 + (K - 1))) ≤
      -(4 * Real.log m) := by
    have h1 : 1 + (K - 1) = K := by ring
    rw [h1]
    have hbracket : K - 1 - K * Real.log K ≤ -(1 / 2 : ℝ) * K * Real.log K := by nlinarith
    have hprod : (1 / 2 : ℝ) * K * Real.log K ≥ 2 * Real.log m := by
      have hKm : (1 / 2 : ℝ) * K * ((1 / 2 : ℝ) * Real.log (Real.log m)) = 2 * Real.log m := by
        dsimp only [K]
        field_simp [hloglog_pos.ne']
        ring
      have hmono := mul_le_mul_of_nonneg_left hlogK_half
        (show (0 : ℝ) ≤ (1 / 2 : ℝ) * K by linarith)
      linarith
    nlinarith
  calc Real.exp (2 * z * (K - 1 - (1 + (K - 1)) * Real.log (1 + (K - 1))))
      ≤ Real.exp (-(4 * Real.log m)) := Real.exp_le_exp.mpr hexp_arg
    _ = 1 / m ^ 4 := by
        rw [Real.exp_neg,
          show (4 : ℝ) * Real.log m = ((4 : ℕ) : ℝ) * Real.log m by norm_num,
          Real.exp_nat_mul, Real.exp_log (by linarith), one_div]
    _ ≤ 1 / (4 * m) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hsq : (16 : ℝ) ≤ m ^ 2 := by nlinarith
        have hcube : (4 : ℝ) ≤ m ^ 3 := by nlinarith
        nlinarith

end Papers.arxiv_1309_4602
