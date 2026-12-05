module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelito Camacho Calderón, Adriana Ortiz
   Rodríguez, "On the realization problem of plane real algebraic curves as Hessian curves",
   arXiv:1306.3483, https://arxiv.org/abs/1306.3483. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1306_3483.CurveTopology
public import Papers.arxiv_1306_3483.OuterOvalsSetup
public import Papers.arxiv_1306_3483.PolynomialRoots
public import Papers.arxiv_1306_3483.SurfaceContact

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Sort

/-!
# Exterior Hyperbolicity, Non-Singularity, and Outer-Oval Decomposition

Formalization of Lemma `\label{lemas1}`, non-singularity of the Hessian curve, vertical tangent
count, and the outer-oval topological decomposition for the outer-oval polynomial family in
Section 1 (`ovalos-exteriores.tex:230-315`) of `arXiv:1306.3483v1`, proved under standard Lean
axioms.

## Main declarations

1. **Exterior set $W$, bowtie characterization, and Lemma `\label{lemas1}`**:
   - `outerOvalBoundedComplementUnion`, `outerOvalExteriorW`, `outerOvalBowtie`,
     `outerOvalBoundedComplementUnion_eq_bowtie`, `outerOvalExteriorW_eq_compl_bowtie`,
     `isHyperbolicPointAt_of_mem_outerOvalExteriorW`, `hessianCurve_outerOvalFn_subset_bowtie`.
2. **Roots and sign alternation of $\alpha(x)$**:
   - `exists_strictMono_roots_outerOvalAlpha`, `outerOvalAlpha_pos_on_even_Ioo`,
     `outerOvalAlpha_neg_off_even_Icc`.
3. **Non-singularity, vertical tangents, and outer-oval decomposition**:
   - `isNonSingularHessianCurve_outerOvalFn`, `verticalTangents_outerOvalFn`,
     `consistsOfOuterOvals_outerOvalFn`.

## Source correspondence

- Lemma `\label{lemas1}` (`ovalos-exteriores.tex:230-288`):
  `outerOvalBoundedComplementUnion`, `outerOvalExteriorW`,
  `isHyperbolicPointAt_of_mem_outerOvalExteriorW`.
- Outer-oval decomposition and vertical tangent count
  (`ovalos-exteriores.tex:290-315`):
  `exists_strictMono_roots_outerOvalAlpha`, `isNonSingularHessianCurve_outerOvalFn`,
  `verticalTangents_outerOvalFn`, `consistsOfOuterOvals_outerOvalFn`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_1306_3483

open Filter Metric Polynomial Set WithLp
open scoped ContDiff Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Exterior set $W$, bowtie characterization, and Lemma `\label{lemas1}` -/

/-- Union of the closures of all bounded connected components of the complement of
`{q : ℝ² | outerOvalFn a b aPts bPts q = 0}` in the plane. -/
def outerOvalBoundedComplementUnion (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) : Set ℝ² :=
  ⋃ (U : Set ℝ²) (_ : ∃ p ∈ {q : ℝ² | outerOvalFn a b aPts bPts q ≠ 0},
    U = connectedComponentIn {q : ℝ² | outerOvalFn a b aPts bPts q ≠ 0} p ∧
      Bornology.IsBounded U), closure U

/-- Definitional unfolding of `outerOvalBoundedComplementUnion`. -/
theorem outerOvalBoundedComplementUnion_def (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalBoundedComplementUnion a b aPts bPts =
      ⋃ (U : Set ℝ²) (_ : ∃ p ∈ {q : ℝ² | outerOvalFn a b aPts bPts q ≠ 0},
        U = connectedComponentIn {q : ℝ² | outerOvalFn a b aPts bPts q ≠ 0} p ∧
          Bornology.IsBounded U), closure U := by rfl

/-- Pointwise membership criterion for `outerOvalBoundedComplementUnion`. -/
theorem mem_outerOvalBoundedComplementUnion_iff (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    p ∈ outerOvalBoundedComplementUnion a b aPts bPts ↔
      ∃ U : Set ℝ², (∃ q ∈ {r : ℝ² | outerOvalFn a b aPts bPts r ≠ 0},
        U = connectedComponentIn {r : ℝ² | outerOvalFn a b aPts bPts r ≠ 0} q ∧
          Bornology.IsBounded U) ∧ p ∈ closure U := by
  rw [outerOvalBoundedComplementUnion_def, mem_iUnion₂]
  simp only [exists_prop]

/-- The exterior region `W`: the complement in `ℝ²` of the union of closures of all bounded
connected components of `{q : ℝ² | outerOvalFn a b aPts bPts q ≠ 0}`. -/
def outerOvalExteriorW (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) : Set ℝ² :=
  (outerOvalBoundedComplementUnion a b aPts bPts)ᶜ

/-- Definitional unfolding of `outerOvalExteriorW`. -/
theorem outerOvalExteriorW_def (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalExteriorW a b aPts bPts =
      (outerOvalBoundedComplementUnion a b aPts bPts)ᶜ := by rfl

/-- Pointwise membership criterion for `outerOvalExteriorW`. -/
@[simp, grind =] theorem mem_outerOvalExteriorW_iff (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    p ∈ outerOvalExteriorW a b aPts bPts ↔
      p ∉ outerOvalBoundedComplementUnion a b aPts bPts := by rfl

/-- The closed bowtie region bounded horizontally by the extremal abscissae of
`{0} ∪ range aPts ∪ range bPts` and vertically between the slanted lines `y = a x` and `y = b x`. -/
def outerOvalBowtie (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) : Set ℝ² :=
  let xMin : ℝ := if hm : 0 < m then aPts ⟨m - 1, by omega⟩ else 0
  let xMax : ℝ := if hn : 0 < n then bPts ⟨n - 1, by omega⟩ else 0
  {p : ℝ² | xMin ≤ p 0 ∧ p 0 ≤ xMax ∧
    min (a * p 0) (b * p 0) ≤ p 1 ∧ p 1 ≤ max (a * p 0) (b * p 0)}

/-- Definitional unfolding of `outerOvalBowtie`. -/
theorem outerOvalBowtie_def (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalBowtie a b aPts bPts =
      {p : ℝ² | (if hm : 0 < m then aPts ⟨m - 1, by omega⟩ else 0) ≤ p 0 ∧
        p 0 ≤ (if hn : 0 < n then bPts ⟨n - 1, by omega⟩ else 0) ∧
        min (a * p 0) (b * p 0) ≤ p 1 ∧ p 1 ≤ max (a * p 0) (b * p 0)} := by rfl

/-- Pointwise membership criterion for `outerOvalBowtie`. -/
theorem mem_outerOvalBowtie_iff (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    p ∈ outerOvalBowtie a b aPts bPts ↔
      (if hm : 0 < m then aPts ⟨m - 1, by omega⟩ else 0) ≤ p 0 ∧
        p 0 ≤ (if hn : 0 < n then bPts ⟨n - 1, by omega⟩ else 0) ∧
        min (a * p 0) (b * p 0) ≤ p 1 ∧ p 1 ≤ max (a * p 0) (b * p 0) := by rfl

private def outerOvalNodes {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    Fin (m + n + 1) → ℝ :=
  fun k ↦
    if hlt : k.val < m then aPts ⟨m - 1 - k.val, by omega⟩
    else if heq : k.val = m then 0
    else bPts ⟨k.val - m - 1, by omega⟩

private lemma outerOvalNodes_zero {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalNodes aPts bPts 0 = if hm : 0 < m then aPts ⟨m - 1, by omega⟩ else 0 := by
  by_cases hm : 0 < m
  · simp [outerOvalNodes, hm]
  · have hm0 : m = 0 := by omega
    simp [outerOvalNodes, hm0]

private lemma outerOvalNodes_last {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalNodes aPts bPts (Fin.last (m + n)) =
      if hn : 0 < n then bPts ⟨n - 1, by omega⟩ else 0 := by
  by_cases hn : 0 < n
  · have hlt : ¬ (m + n < m) := by omega
    have hne : m + n ≠ m := by omega
    simp only [outerOvalNodes, Fin.val_last, hlt, dite_false, hne, hn, dite_true]
    congr 1; ext; dsimp; omega
  · have hn0 : n = 0 := by omega
    have heq : m + n = m := by omega
    simp [outerOvalNodes, hn, heq]

private lemma outerOvalNodes_mid {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalNodes aPts bPts ⟨m, by omega⟩ = 0 := by
  simp [outerOvalNodes]

private lemma strictMono_outerOvalNodes {m n : ℕ} {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    StrictMono (outerOvalNodes aPts bPts) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  simp only [outerOvalNodes]
  split_ifs with hi1 hj1 hj2 hj1' hi2 hj1'' hj2'' hi2'
  · exact ha_anti (Fin.mk_lt_mk.mpr (by omega))
  · exact ha_neg _
  · exact (ha_neg _).trans (hb_pos _)
  · omega
  · omega
  · exact hb_pos _
  · omega
  · omega
  · exact hb_mono (Fin.mk_lt_mk.mpr (by omega))

private lemma outerOvalQ_eval_eq_zero_iff_nodes {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ)
    (x : ℝ) :
    (outerOvalQ aPts bPts).eval x = 0 ↔
      ∃ k : Fin (m + n + 1), k.val ≠ m ∧ x = outerOvalNodes aPts bPts k := by
  rw [outerOvalQ_eq_prod_outerOvalRoots, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
  constructor
  · rintro ⟨r, rfl⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · have hi := i.isLt
      refine ⟨⟨i.val, by omega⟩, by dsimp; omega, ?_⟩
      simp only [outerOvalRoots_castAdd, outerOvalNodes, hi, dite_true]
      congr 1; ext; simp [Fin.val_rev]; omega
    · have hj := j.isLt
      refine ⟨⟨m + 1 + j.val, by omega⟩, by dsimp; omega, ?_⟩
      have h1 : ¬ (m + 1 + j.val < m) := by omega
      have h2 : m + 1 + j.val ≠ m := by omega
      simp only [outerOvalRoots_natAdd, outerOvalNodes, h1, h2, dite_false]
      congr 1; ext; dsimp; omega
  · rintro ⟨k, hkm, rfl⟩
    by_cases hlt : k.val < m
    · refine ⟨Fin.castAdd n ⟨k.val, hlt⟩, ?_⟩
      simp only [outerOvalRoots_castAdd, outerOvalNodes, hlt, dite_true]
      congr 1; ext; simp [Fin.val_rev]; omega
    · refine ⟨Fin.natAdd m ⟨k.val - m - 1, by omega⟩, ?_⟩
      simp only [outerOvalRoots_natAdd, outerOvalNodes, hlt, hkm, dite_false]

private lemma outerOvalNodes_zero_le_roots {m n : ℕ} {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) (r : Fin (m + n)) :
    outerOvalNodes aPts bPts 0 ≤ outerOvalRoots aPts bPts r ∧
      outerOvalRoots aPts bPts r ≤ outerOvalNodes aPts bPts (Fin.last (m + n)) := by
  have hmono := (strictMono_outerOvalNodes ha_anti ha_neg hb_mono hb_pos).monotone
  have hQ0 : (outerOvalQ aPts bPts).eval (outerOvalRoots aPts bPts r) = 0 := by
    rw [outerOvalQ_eq_prod_outerOvalRoots, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  obtain ⟨k, _, hk⟩ := (outerOvalQ_eval_eq_zero_iff_nodes aPts bPts _).mp hQ0
  rw [hk]
  exact ⟨hmono (Fin.zero_le k), hmono (Fin.le_last k)⟩

private lemma exists_mem_Icc_of_strictMono {N : ℕ} (hN : 1 ≤ N) {g : Fin (N + 1) → ℝ}
    (hg : StrictMono g) {x : ℝ} (hlo : g 0 ≤ x) (hhi : x ≤ g (Fin.last N)) :
    ∃ k : Fin N, g k.castSucc ≤ x ∧ x ≤ g k.succ := by
  classical
  let s : Finset (Fin (N + 1)) := Finset.univ.filter fun i ↦ g i ≤ x
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hlo⟩⟩
  let i₀ := s.max' hs_ne
  have hi₀_le : g i₀ ≤ x := (Finset.mem_filter.mp (Finset.max'_mem s hs_ne)).2
  by_cases hlast : i₀ = Fin.last N
  · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
    · have hle : (⟨N - 1, by omega⟩ : Fin N).castSucc ≤ i₀ := by
        rw [hlast]; exact Fin.le_last _
      exact (hg.monotone hle).trans hi₀_le
    · have heq : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := by
        ext; simp [Fin.last]; omega
      rw [heq]; exact hhi
  · have hlt : i₀.val < N :=
      lt_of_le_of_ne (Nat.le_of_lt_succ i₀.isLt) fun h ↦ hlast (Fin.ext h)
    let k : Fin N := ⟨i₀.val, hlt⟩
    have hk_cast : k.castSucc = i₀ := Fin.ext rfl
    refine ⟨k, hk_cast.symm ▸ hi₀_le, ?_⟩
    by_contra! hx_gt
    have hk_mem : k.succ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_gt.le⟩
    have hle_max : k.succ ≤ i₀ := Finset.le_max' s k.succ hk_mem
    change i₀.val + 1 ≤ i₀.val at hle_max
    omega

private lemma isClosed_outerOvalBowtie (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    IsClosed (outerOvalBowtie a b aPts bPts) := by
  have hc0 : Continuous (fun p : ℝ² ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous
  have hc1 : Continuous (fun p : ℝ² ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous
  rw [outerOvalBowtie_def]
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le hc0 continuous_const).inter
      ((isClosed_le ((hc0.const_mul a).min (hc0.const_mul b)) hc1).inter
        (isClosed_le hc1 ((hc0.const_mul a).max (hc0.const_mul b)))))

private lemma not_isBounded_of_unbounded_coord {S : Set ℝ²} (i : Fin 2)
    (hunb : ∀ R : ℝ, ∃ p ∈ S, R < |p i|) : ¬ Bornology.IsBounded S := by
  intro hbdd
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  obtain ⟨p, hpS, hpR⟩ := hunb C
  have hnorm : ‖p‖ ≤ C := by simpa using hC hpS
  have hle : |p i| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
  linarith

private lemma outerOvalBoundedComplementUnion_subset_bowtie {a b : ℝ} {m n : ℕ}
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    outerOvalBoundedComplementUnion a b aPts bPts ⊆ outerOvalBowtie a b aPts bPts := by
  set S : Set ℝ² := {q : ℝ² | outerOvalFn a b aPts bPts q ≠ 0}
  set B : Set ℝ² := outerOvalBowtie a b aPts bPts
  have hB_closed : IsClosed B := isClosed_outerOvalBowtie a b aPts bPts
  have hmono_nodes := (strictMono_outerOvalNodes ha_anti ha_neg hb_mono hb_pos).monotone
  have hmin_le0 : outerOvalNodes aPts bPts 0 ≤ 0 := by
    rw [← outerOvalNodes_mid aPts bPts]; exact hmono_nodes (Fin.zero_le _)
  have h0_le_max : 0 ≤ outerOvalNodes aPts bPts (Fin.last (m + n)) := by
    rw [← outerOvalNodes_mid aPts bPts]; exact hmono_nodes (Fin.le_last _)
  rw [outerOvalBoundedComplementUnion_def]
  refine iUnion₂_subset fun U ⟨p, hpS, hU_eq, hU_bdd⟩ ↦ ?_
  refine hB_closed.closure_subset_iff.mpr fun q hqU ↦ ?_
  have hqS : q ∈ S := by
    rw [hU_eq] at hqU; exact connectedComponentIn_subset S p hqU
  have hU_eq_q : U = connectedComponentIn S q := by
    rw [hU_eq] at hqU ⊢
    dsimp only [S]
    exact connectedComponentIn_eq hqU
  have hq_fn : (q 1 - a * q 0) * (q 1 - b * q 0) * (outerOvalQ aPts bPts).eval (q 0) ≠ 0 := by
    simpa [S, outerOvalFn_apply] using hqS
  have hqa : q 1 - a * q 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hq_fn)
  have hqb : q 1 - b * q 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hq_fn)
  have hqQ : (outerOvalQ aPts bPts).eval (q 0) ≠ 0 := right_ne_zero_of_mul hq_fn
  by_contra hqB
  rw [mem_outerOvalBowtie_iff, ← outerOvalNodes_zero aPts bPts,
    ← outerOvalNodes_last aPts bPts] at hqB
  have hnot_ray : ∀ R : Set ℝ², q ∈ R → IsConnected R → R ⊆ S → ¬ Bornology.IsBounded R → False :=
    fun R hqR hR_conn hR_sub hR_unb ↦
      hR_unb (hU_bdd.subset
        (hU_eq_q ▸ hR_conn.isPreconnected.subset_connectedComponentIn hqR hR_sub))
  have hcont_line : ∀ v : ℝ², Continuous (fun t : ℝ ↦ q + t • v) := fun v ↦
    continuous_const.add (continuous_id.smul continuous_const)
  by_cases hhi_y : max (a * q 0) (b * q 0) < q 1
  · let R : Set ℝ² := (fun t : ℝ ↦ q + t • (toLp 2 ![0, 1] : ℝ²)) '' Ici 0
    refine hnot_ray R ⟨0, le_rfl, by simp⟩
      (isConnected_Ici.image _ (hcont_line _).continuousOn) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [S, mem_ofPred_eq, outerOvalFn_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
        mul_one]
      have h1 : a * q 0 < q 1 + t := by linarith [le_max_left (a * q 0) (b * q 0), mem_Ici.mp ht]
      have h2 : b * q 0 < q 1 + t := by linarith [le_max_right (a * q 0) (b * q 0), mem_Ici.mp ht]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ne_of_gt h1))
        (sub_ne_zero.mpr (ne_of_gt h2))) hqQ
    · refine not_isBounded_of_unbounded_coord 1 fun M ↦ ?_
      let t := max 0 (M + 1 - q 1)
      refine ⟨q + t • (toLp 2 ![0, 1] : ℝ²), ⟨t, le_max_left _ _, rfl⟩, ?_⟩
      have ht : M + 1 - q 1 ≤ t := le_max_right _ _
      have hy : M < q 1 + t := by linarith
      have hval : (q + t • (toLp 2 ![0, 1] : ℝ²)) 1 = q 1 + t := by simp
      rw [hval]
      exact lt_of_lt_of_le hy (le_abs_self _)
  · by_cases hlo_y : q 1 < min (a * q 0) (b * q 0)
    · let R : Set ℝ² := (fun t : ℝ ↦ q + t • (toLp 2 ![0, -1] : ℝ²)) '' Ici 0
      refine hnot_ray R ⟨0, le_rfl, by simp⟩
        (isConnected_Ici.image _ (hcont_line _).continuousOn) ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        simp only [S, mem_ofPred_eq, outerOvalFn_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_zero, add_zero, mul_neg, mul_one]
        have h1 : q 1 + -t < a * q 0 := by linarith [min_le_left (a * q 0) (b * q 0), mem_Ici.mp ht]
        have h2 : q 1 + -t < b * q 0 := by
          linarith [min_le_right (a * q 0) (b * q 0), mem_Ici.mp ht]
        exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ne_of_lt h1))
          (sub_ne_zero.mpr (ne_of_lt h2))) hqQ
      · refine not_isBounded_of_unbounded_coord 1 fun M ↦ ?_
        let t := max 0 (M + 1 + q 1)
        refine ⟨q + t • (toLp 2 ![0, -1] : ℝ²), ⟨t, le_max_left _ _, rfl⟩, ?_⟩
        have ht : M + 1 + q 1 ≤ t := le_max_right _ _
        have hval : (q + t • (toLp 2 ![0, -1] : ℝ²)) 1 = q 1 - t := by simp [sub_eq_add_neg]
        rw [hval]
        exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · push Not at hhi_y hlo_y
      have hx_out : q 0 < outerOvalNodes aPts bPts 0 ∨
          outerOvalNodes aPts bPts (Fin.last (m + n)) < q 0 := by
        by_contra! hx_in
        exact hqB ⟨hx_in.1, hx_in.2, hlo_y, hhi_y⟩
      have hq0_ne : q 0 ≠ 0 := by
        rcases hx_out with hlt | hgt
        · linarith
        · linarith
      let R : Set ℝ² := (fun t : ℝ ↦ t • q) '' Ici 1
      refine hnot_ray R ⟨1, le_rfl, one_smul ℝ q⟩
        (isConnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn) ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        have ht1 : (1 : ℝ) ≤ t := ht
        have ht_pos : 0 < t := by linarith
        simp only [S, mem_ofPred_eq, outerOvalFn_apply, PiLp.smul_apply, smul_eq_mul]
        have hta : t * q 1 - a * (t * q 0) ≠ 0 := by
          rw [show t * q 1 - a * (t * q 0) = t * (q 1 - a * q 0) by ring]
          exact mul_ne_zero ht_pos.ne' hqa
        have htb : t * q 1 - b * (t * q 0) ≠ 0 := by
          rw [show t * q 1 - b * (t * q 0) = t * (q 1 - b * q 0) by ring]
          exact mul_ne_zero ht_pos.ne' hqb
        have htQ : (outerOvalQ aPts bPts).eval (t * q 0) ≠ 0 := by
          rw [outerOvalQ_eq_prod_outerOvalRoots, eval_prod]
          refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
          simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
          have hr_bnd := outerOvalNodes_zero_le_roots ha_anti ha_neg hb_mono hb_pos r
          rcases hx_out with hlt | hgt
          · have : t * q 0 ≤ q 0 := by nlinarith
            linarith [hr_bnd.1]
          · have : q 0 ≤ t * q 0 := by nlinarith
            linarith [hr_bnd.2]
        exact mul_ne_zero (mul_ne_zero hta htb) htQ
      · refine not_isBounded_of_unbounded_coord 0 fun M ↦ ?_
        have hq0_pos : 0 < |q 0| := abs_pos.mpr hq0_ne
        let t := max 1 ((|M| + 1) / |q 0|)
        refine ⟨t • q, ⟨t, le_max_left _ _, rfl⟩, ?_⟩
        have ht_ge : (|M| + 1) / |q 0| ≤ t := le_max_right _ _
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hmul : |M| + 1 ≤ t * |q 0| := (div_le_iff₀ hq0_pos).mp ht_ge
        have hval : |(t • q) 0| = t * |q 0| := by
          simp [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
        rw [hval]
        linarith [le_abs_self M]

private lemma bowtie_subset_outerOvalBoundedComplementUnion {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    outerOvalBowtie a b aPts bPts ⊆ outerOvalBoundedComplementUnion a b aPts bPts := by
  set S : Set ℝ² := {q : ℝ² | outerOvalFn a b aPts bPts q ≠ 0}
  set g := outerOvalNodes aPts bPts
  have hg : StrictMono g := strictMono_outerOvalNodes ha_anti ha_neg hb_mono hb_pos
  have hc0 : Continuous (fun p : ℝ² ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous
  have hc1 : Continuous (fun p : ℝ² ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous
  intro p hpB
  rw [mem_outerOvalBowtie_iff, ← outerOvalNodes_zero aPts bPts,
    ← outerOvalNodes_last aPts bPts] at hpB
  obtain ⟨hp_lo, hp_hi, hp_ymin, hp_ymax⟩ := hpB
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_mem_Icc_of_strictMono hmn hg hp_lo hp_hi
  let u : ℝ := if k.val < m then max a b else min a b
  let v : ℝ := if k.val < m then min a b else max a b
  have hu_mem : u = a ∨ u = b := by
    dsimp [u]; split_ifs
    · exact max_choice a b
    · exact min_choice a b
  have hv_mem : v = a ∨ v = b := by
    dsimp [v]; split_ifs
    · exact min_choice a b
    · exact max_choice a b
  have hsign_x : ∀ x : ℝ, g k.castSucc ≤ x → x ≤ g k.succ →
      u * x = min (a * x) (b * x) ∧ v * x = max (a * x) (b * x) := by
    intro x hx1 hx2
    by_cases hkm : k.val < m
    · have hx_le0 : x ≤ 0 := by
        have hle : k.succ ≤ ⟨m, by omega⟩ := by change k.val + 1 ≤ m; omega
        exact hx2.trans ((hg.monotone hle).trans (outerOvalNodes_mid aPts bPts).le)
      dsimp [u, v]; simp only [hkm, ite_true]
      rcases le_total a b with hle | hle
      · have hmul : b * x ≤ a * x := by nlinarith
        rw [max_eq_right hle, min_eq_left hle, min_eq_right hmul, max_eq_left hmul]
        exact ⟨rfl, rfl⟩
      · have hmul : a * x ≤ b * x := by nlinarith
        rw [max_eq_left hle, min_eq_right hle, min_eq_left hmul, max_eq_right hmul]
        exact ⟨rfl, rfl⟩
    · have h0_le_x : 0 ≤ x := by
        have hle : (⟨m, by omega⟩ : Fin (m + n + 1)) ≤ k.castSucc := by change m ≤ k.val; omega
        exact ((outerOvalNodes_mid aPts bPts).symm.le.trans (hg.monotone hle)).trans hx1
      dsimp [u, v]; simp only [hkm, ite_false]
      rcases le_total a b with hle | hle
      · have hmul : a * x ≤ b * x := by nlinarith
        rw [min_eq_left hle, max_eq_right hle, min_eq_left hmul, max_eq_right hmul]
        exact ⟨rfl, rfl⟩
      · have hmul : b * x ≤ a * x := by nlinarith
        rw [min_eq_right hle, max_eq_left hle, min_eq_right hmul, max_eq_left hmul]
        exact ⟨rfl, rfl⟩
  let T : Set ℝ² := {q : ℝ² | g k.castSucc < q 0 ∧ q 0 < g k.succ ∧
    u * q 0 < q 1 ∧ q 1 < v * q 0}
  let C : Set ℝ² := {q : ℝ² | g k.castSucc ≤ q 0 ∧ q 0 ≤ g k.succ ∧
    u * q 0 ≤ q 1 ∧ q 1 ≤ v * q 0}
  have hT_sub_C : T ⊆ C := fun q ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le⟩
  have hT_open : IsOpen T :=
    (isOpen_lt continuous_const hc0).inter
      ((isOpen_lt hc0 continuous_const).inter
        ((isOpen_lt (hc0.const_mul u) hc1).inter (isOpen_lt hc1 (hc0.const_mul v))))
  have hC_closed : IsClosed C :=
    (isClosed_le continuous_const hc0).inter
      ((isClosed_le hc0 continuous_const).inter
        ((isClosed_le (hc0.const_mul u) hc1).inter (isClosed_le hc1 (hc0.const_mul v))))
  have hT_sub_S : T ⊆ S := by
    rintro q ⟨h1, h2, h3, h4⟩
    simp only [S, mem_ofPred_eq, outerOvalFn_apply]
    have hq_sign := hsign_x (q 0) h1.le h2.le
    have hmin_lt : min (a * q 0) (b * q 0) < q 1 := hq_sign.1 ▸ h3
    have hlt_max : q 1 < max (a * q 0) (b * q 0) := hq_sign.2 ▸ h4
    have hqa : q 1 - a * q 0 ≠ 0 := by
      rcases le_total (a * q 0) (b * q 0) with hle | hle
      · rw [min_eq_left hle] at hmin_lt; linarith
      · rw [max_eq_left hle] at hlt_max; linarith
    have hqb : q 1 - b * q 0 ≠ 0 := by
      rcases le_total (a * q 0) (b * q 0) with hle | hle
      · rw [max_eq_right hle] at hlt_max; linarith
      · rw [min_eq_right hle] at hmin_lt; linarith
    have hqQ : (outerOvalQ aPts bPts).eval (q 0) ≠ 0 := by
      intro hQ0
      obtain ⟨idx, _, hidx⟩ := (outerOvalQ_eval_eq_zero_iff_nodes aPts bPts (q 0)).mp hQ0
      by_cases hle : idx ≤ k.castSucc
      · linarith [hg.monotone hle]
      · have hge : k.succ ≤ idx := by
          change k.val + 1 ≤ idx.val
          have : ¬ idx.val ≤ k.val := hle
          omega
        linarith [hg.monotone hge]
    exact mul_ne_zero (mul_ne_zero hqa hqb) hqQ
  have hCS_sub_T : C ∩ S ⊆ T := by
    rintro q ⟨⟨h1, h2, h3, h4⟩, hqS⟩
    simp only [S, mem_ofPred_eq, outerOvalFn_apply] at hqS
    have hqa : q 1 - a * q 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hqS)
    have hqb : q 1 - b * q 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hqS)
    have hqQ : (outerOvalQ aPts bPts).eval (q 0) ≠ 0 := right_ne_zero_of_mul hqS
    have hu_lt : u * q 0 < q 1 := lt_of_le_of_ne h3 fun heq ↦ by
      rcases hu_mem with hu | hu <;> rw [hu] at heq
      · exact hqa (sub_eq_zero.mpr heq.symm)
      · exact hqb (sub_eq_zero.mpr heq.symm)
    have hv_lt : q 1 < v * q 0 := lt_of_le_of_ne h4 fun heq ↦ by
      rcases hv_mem with hv | hv <;> rw [hv] at heq
      · exact hqa (sub_eq_zero.mpr heq)
      · exact hqb (sub_eq_zero.mpr heq)
    have hq0_ne : q 0 ≠ 0 := fun h0 ↦ by simp [h0] at hu_lt hv_lt; linarith
    have h1_lt : g k.castSucc < q 0 := lt_of_le_of_ne h1 fun heq ↦ by
      by_cases hkm : k.castSucc.val = m
      · have hk_mid : k.castSucc = ⟨m, by omega⟩ := Fin.ext hkm
        dsimp only [g] at heq
        rw [hk_mid, outerOvalNodes_mid] at heq
        exact hq0_ne heq.symm
      · exact hqQ ((outerOvalQ_eval_eq_zero_iff_nodes aPts bPts (q 0)).mpr
          ⟨k.castSucc, hkm, heq.symm⟩)
    have h2_lt : q 0 < g k.succ := lt_of_le_of_ne h2 fun heq ↦ by
      by_cases hkm : k.succ.val = m
      · have hk_mid : k.succ = ⟨m, by omega⟩ := Fin.ext hkm
        dsimp only [g] at heq
        rw [hk_mid, outerOvalNodes_mid] at heq
        exact hq0_ne heq
      · exact hqQ ((outerOvalQ_eval_eq_zero_iff_nodes aPts bPts (q 0)).mpr ⟨k.succ, hkm, heq⟩)
    exact ⟨h1_lt, h2_lt, hu_lt, hv_lt⟩
  let xMid : ℝ := (g k.castSucc + g k.succ) / 2
  let qMid : ℝ² := toLp 2 ![xMid, (a + b) / 2 * xMid]
  have hgk_lt : g k.castSucc < g k.succ := hg Fin.castSucc_lt_succ
  have hxMid_lo : g k.castSucc < xMid := by dsimp [xMid]; linarith
  have hxMid_hi : xMid < g k.succ := by dsimp [xMid]; linarith
  have hxMid_ne : xMid ≠ 0 := by
    by_cases hkm : k.val < m
    · have hle : k.succ ≤ ⟨m, by omega⟩ := by change k.val + 1 ≤ m; omega
      have : g k.succ ≤ 0 := (hg.monotone hle).trans (outerOvalNodes_mid aPts bPts).le
      linarith
    · have hle : (⟨m, by omega⟩ : Fin (m + n + 1)) ≤ k.castSucc := by change m ≤ k.val; omega
      have : 0 ≤ g k.castSucc := (outerOvalNodes_mid aPts bPts).symm.le.trans (hg.monotone hle)
      linarith
  have hqMid_T : qMid ∈ T := by
    have hmin_lt_max : min (a * xMid) (b * xMid) < max (a * xMid) (b * xMid) := by
      have hne : a * xMid ≠ b * xMid := fun h ↦
        mul_ne_zero (sub_ne_zero.mpr hab) hxMid_ne (by linarith)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have havg : (a + b) / 2 * xMid =
        (min (a * xMid) (b * xMid) + max (a * xMid) (b * xMid)) / 2 := by
      linarith [min_add_max (a * xMid) (b * xMid)]
    have hsign_mid := hsign_x xMid hxMid_lo.le hxMid_hi.le
    refine ⟨by simpa [qMid] using hxMid_lo, by simpa [qMid] using hxMid_hi, ?_, ?_⟩
    · simp only [qMid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [hsign_mid.1, havg, hmin_lt_max]
    · simp only [qMid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [hsign_mid.2, havg, hmin_lt_max]
  have hT_convex : Convex ℝ T := by
    intro q₁ hq₁ q₂ hq₂ α β hα hβ hsum
    have hpos : 0 < α ∨ 0 < β := by
      by_contra! hle
      linarith
    have hcomb : ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ < y₁ → x₂ < y₂ →
        α * x₁ + β * x₂ < α * y₁ + β * y₂ := by
      intro x₁ x₂ y₁ y₂ h1 h2
      rcases hpos with hαp | hβp
      · linarith [mul_lt_mul_of_pos_left h1 hαp, mul_le_mul_of_nonneg_left h2.le hβ]
      · linarith [mul_le_mul_of_nonneg_left h1.le hα, mul_lt_mul_of_pos_left h2 hβp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h := hcomb (g k.castSucc) (g k.castSucc) (q₁ 0) (q₂ 0) hq₁.1 hq₂.1
      rw [← add_mul, hsum, one_mul] at h
      exact h
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h := hcomb (q₁ 0) (q₂ 0) (g k.succ) (g k.succ) hq₁.2.1 hq₂.2.1
      rw [← add_mul, hsum, one_mul] at h
      exact h
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have := hcomb (u * q₁ 0) (u * q₂ 0) (q₁ 1) (q₂ 1) hq₁.2.2.1 hq₂.2.2.1
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have := hcomb (q₁ 1) (q₂ 1) (v * q₁ 0) (v * q₂ 0) hq₁.2.2.2 hq₂.2.2.2
      linarith
  have hT_bdd : Bornology.IsBounded T := by
    let M0 : ℝ := max |g k.castSucc| |g k.succ|
    let M1 : ℝ := max |u| |v| * M0
    refine isBounded_iff_forall_norm_le.mpr ⟨M0 + M1, fun q hq ↦ ?_⟩
    have hq0 : |q 0| ≤ M0 := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (g k.castSucc), le_max_left |g k.castSucc| |g k.succ|, hq.1],
        by linarith [le_abs_self (g k.succ), le_max_right |g k.castSucc| |g k.succ|, hq.2.1]⟩
    have hq1 : |q 1| ≤ M1 := by
      have huM : |u * q 0| ≤ M1 := by
        rw [abs_mul]
        exact mul_le_mul (le_max_left |u| |v|) hq0 (abs_nonneg _)
          (le_trans (abs_nonneg u) (le_max_left |u| |v|))
      have hvM : |v * q 0| ≤ M1 := by
        rw [abs_mul]
        exact mul_le_mul (le_max_right |u| |v|) hq0 (abs_nonneg _)
          (le_trans (abs_nonneg u) (le_max_left |u| |v|))
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (u * q 0), hq.2.2.1],
        by linarith [le_abs_self (v * q 0), hq.2.2.2]⟩
    have hsq : ‖q‖ ^ 2 ≤ (M0 + M1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      have hM0 : 0 ≤ M0 := le_trans (abs_nonneg _) (le_max_left _ _)
      have hM1 : 0 ≤ M1 := mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hM0
      nlinarith [abs_nonneg (q 0), abs_nonneg (q 1)]
    have hM_nonneg : 0 ≤ M0 + M1 := by
      have hM0 : 0 ≤ M0 := le_trans (abs_nonneg _) (le_max_left _ _)
      have hM1 : 0 ≤ M1 := mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hM0
      linarith
    nlinarith [norm_nonneg q]
  have hT_comp : T = connectedComponentIn S qMid := by
    refine Subset.antisymm
      ((hT_convex.isConnected ⟨qMid, hqMid_T⟩).isPreconnected.subset_connectedComponentIn
        hqMid_T hT_sub_S) ?_
    set K := connectedComponentIn S qMid
    have hK_pre : IsPreconnected K := isPreconnected_connectedComponentIn
    have hK_sub : K ⊆ T ∪ Cᶜ := fun q hqK ↦ by
      by_cases hqC : q ∈ C
      · exact Or.inl (hCS_sub_T ⟨hqC, connectedComponentIn_subset S qMid hqK⟩)
      · exact Or.inr hqC
    intro q hqK
    by_contra hqT
    have hqCc : q ∈ Cᶜ := (hK_sub hqK).resolve_left hqT
    obtain ⟨w, _, hwT, hwCc⟩ := hK_pre T Cᶜ hT_open hC_closed.isOpen_compl hK_sub
      ⟨qMid, mem_connectedComponentIn (hT_sub_S hqMid_T), hqMid_T⟩ ⟨q, hqK, hqCc⟩
    exact hwCc (hT_sub_C hwT)
  have hp_C : p ∈ C := by
    have hsign_p := hsign_x (p 0) hk_lo hk_hi
    exact ⟨hk_lo, hk_hi, hsign_p.1.symm ▸ hp_ymin, hsign_p.2.symm ▸ hp_ymax⟩
  have hp_cl : p ∈ closure T := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (dist qMid p + 1)))
    have ht_pos : 0 < t :=
      lt_min (by norm_num) (div_pos hε (by linarith [dist_nonneg (x := qMid) (y := p)]))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let w : ℝ² := (1 - t) • p + t • qMid
    refine ⟨w, ?_, ?_⟩
    · have h1mt : 0 ≤ 1 - t := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [hp_C.1, hqMid_T.1]
      · simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [hp_C.2.1, hqMid_T.2.1]
      · simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [hp_C.2.2.1, hqMid_T.2.2.1]
      · simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [hp_C.2.2.2, hqMid_T.2.2.2]
    · have hw_sub : p - w = (-t) • (qMid - p) := by
        dsimp [w]; module
      rw [dist_eq_norm, hw_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
        ← dist_eq_norm]
      have ht_le : t ≤ ε / (2 * (dist qMid p + 1)) := min_le_right _ _
      have hd_pos : 0 < dist qMid p + 1 := by linarith [dist_nonneg (x := qMid) (y := p)]
      have hmul : t * (dist qMid p + 1) ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_right ht_le hd_pos.le
        have hEq : ε / (2 * (dist qMid p + 1)) * (dist qMid p + 1) = ε / 2 := by
          field_simp [hd_pos.ne']
        linarith
      nlinarith
  rw [outerOvalBoundedComplementUnion_def]
  exact mem_iUnion₂.mpr ⟨T, ⟨qMid, hT_sub_S hqMid_T, hT_comp, hT_bdd⟩, hp_cl⟩

/-- Exact geometric characterization of `outerOvalBoundedComplementUnion`: when `1 ≤ m + n`,
`a ≠ b`, and `a_m < ... < a_1 < 0 < b_1 < ... < b_n`, the union of closures of bounded connected
components of `{f ≠ 0}` is precisely the closed bowtie `outerOvalBowtie a b aPts bPts`. -/
theorem outerOvalBoundedComplementUnion_eq_bowtie {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    outerOvalBoundedComplementUnion a b aPts bPts = outerOvalBowtie a b aPts bPts :=
  Subset.antisymm
    (outerOvalBoundedComplementUnion_subset_bowtie ha_anti ha_neg hb_mono hb_pos)
    (bowtie_subset_outerOvalBoundedComplementUnion hmn hab ha_anti ha_neg hb_mono hb_pos)

/-- Exact geometric characterization of `outerOvalExteriorW` as the complement of the closed
bowtie `outerOvalBowtie a b aPts bPts`. -/
theorem outerOvalExteriorW_eq_compl_bowtie {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    outerOvalExteriorW a b aPts bPts = (outerOvalBowtie a b aPts bPts)ᶜ := by
  rw [outerOvalExteriorW_def,
    outerOvalBoundedComplementUnion_eq_bowtie hmn hab ha_anti ha_neg hb_mono hb_pos]

/-- **Exterior hyperbolicity (Lemma `\label{lemas1}`).** Every point of the exterior region
`outerOvalExteriorW a b aPts bPts` is a hyperbolic point of the graph of `outerOvalFn`. -/
theorem isHyperbolicPointAt_of_mem_outerOvalExteriorW {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    ∀ p ∈ outerOvalExteriorW a b aPts bPts, IsHyperbolicPointAt (outerOvalFn a b aPts bPts) p := by
  intro p hpW
  rw [outerOvalExteriorW_eq_compl_bowtie hmn hab ha_anti ha_neg hb_mono hb_pos, mem_compl_iff,
    mem_outerOvalBowtie_iff, ← outerOvalNodes_zero aPts bPts,
    ← outerOvalNodes_last aPts bPts] at hpW
  rw [isHyperbolicPointAt_iff_hessianFunc_neg (contDiff_outerOvalFn a b aPts bPts).contDiffAt]
  have hβ_neg : (outerOvalBeta aPts bPts).eval (p 0) < 0 :=
    outerOvalBeta_neg hmn ha_anti ha_neg hb_mono hb_pos (p 0)
  have hmono_nodes := (strictMono_outerOvalNodes ha_anti ha_neg hb_mono hb_pos).monotone
  have hmin_le0 : outerOvalNodes aPts bPts 0 ≤ 0 := by
    rw [← outerOvalNodes_mid aPts bPts]; exact hmono_nodes (Fin.zero_le _)
  have h0_le_max : 0 ≤ outerOvalNodes aPts bPts (Fin.last (m + n)) := by
    rw [← outerOvalNodes_mid aPts bPts]; exact hmono_nodes (Fin.le_last _)
  by_cases hy_out : p 1 < min (a * p 0) (b * p 0) ∨ max (a * p 0) (b * p 0) < p 1
  · have hprod_pos : 0 < (p 1 - (a + b) / 2 * p 0) ^ 2 - (a - b) ^ 2 / 4 * p 0 ^ 2 := by
      have hid : (p 1 - (a + b) / 2 * p 0) ^ 2 - (a - b) ^ 2 / 4 * p 0 ^ 2 =
          (p 1 - a * p 0) * (p 1 - b * p 0) := by ring
      rw [hid]
      rcases hy_out with hlt | hgt
      · have h1 : p 1 - a * p 0 < 0 := by linarith [min_le_left (a * p 0) (b * p 0)]
        have h2 : p 1 - b * p 0 < 0 := by linarith [min_le_right (a * p 0) (b * p 0)]
        exact mul_pos_of_neg_of_neg h1 h2
      · have h1 : 0 < p 1 - a * p 0 := by linarith [le_max_left (a * p 0) (b * p 0)]
        have h2 : 0 < p 1 - b * p 0 := by linarith [le_max_right (a * p 0) (b * p 0)]
        exact mul_pos h1 h2
    rw [hessianFunc_outerOvalFn_shifted]
    have hterm1 : (outerOvalBeta aPts bPts).eval (p 0) *
        ((p 1 - (a + b) / 2 * p 0) ^ 2 - (a - b) ^ 2 / 4 * p 0 ^ 2) < 0 :=
      mul_neg_of_neg_of_pos hβ_neg hprod_pos
    have hterm2 : 0 ≤ (a - b) ^ 2 * ((X * outerOvalQ aPts bPts).derivative.eval (p 0)) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  · push Not at hy_out
    have hx_out : p 0 < outerOvalNodes aPts bPts 0 ∨
        outerOvalNodes aPts bPts (Fin.last (m + n)) < p 0 := by
      by_contra! hx_in
      exact hpW ⟨hx_in.1, hx_in.2, hy_out.1, hy_out.2⟩
    have hQR_pos : 0 < (outerOvalQ aPts bPts).eval (p 0) *
        (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative.eval (p 0) := by
      rw [outerOvalQ_eq_prod_outerOvalRoots]
      rcases hx_out with hlt | hgt
      · exact pos_eval_prod_mul_second_derivative_lt (outerOvalRoots aPts bPts) (by linarith)
          fun r ↦ lt_of_lt_of_le hlt
            (outerOvalNodes_zero_le_roots ha_anti ha_neg hb_mono hb_pos r).1
      · exact pos_eval_prod_mul_second_derivative_gt (outerOvalRoots aPts bPts) (by linarith)
          fun r ↦ lt_of_le_of_lt
            (outerOvalNodes_zero_le_roots ha_anti ha_neg hb_mono hb_pos r).2 hgt
    have hα_neg : (outerOvalAlpha a b aPts bPts).eval (p 0) < 0 := by
      rw [outerOvalAlpha_eval, mul_assoc]
      have hc : 0 < (a - b) ^ 2 / 2 := by positivity [sub_ne_zero.mpr hab]
      nlinarith
    rw [hessianFunc_outerOvalFn]
    have hβ_sq : (outerOvalBeta aPts bPts).eval (p 0) * (p 1 - (a + b) / 2 * p 0) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hβ_neg.le (sq_nonneg _)
    linarith

/-- As an immediate consequence of Lemma `\label{lemas1}`, the Hessian curve of `outerOvalFn` is
contained in the closed bowtie `outerOvalBowtie a b aPts bPts`. -/
theorem hessianCurve_outerOvalFn_subset_bowtie {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    hessianCurve (outerOvalFn a b aPts bPts) ⊆ outerOvalBowtie a b aPts bPts := by
  intro p hp
  by_contra hpB
  have hpW : p ∈ outerOvalExteriorW a b aPts bPts := by
    rwa [outerOvalExteriorW_eq_compl_bowtie hmn hab ha_anti ha_neg hb_mono hb_pos]
  have hhyp := isHyperbolicPointAt_of_mem_outerOvalExteriorW hmn hab ha_anti ha_neg hb_mono hb_pos
    p hpW
  rw [isHyperbolicPointAt_iff_hessianFunc_neg (contDiff_outerOvalFn a b aPts bPts).contDiffAt]
    at hhyp
  rw [mem_hessianCurve_iff] at hp
  linarith

/-! ### 2. Roots and sign alternation of $\alpha(x)$ -/

private lemma natDegree_and_leadingCoeff_outerOvalAlpha {m n : ℕ} {a b : ℝ} (hab : a ≠ b)
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    (outerOvalAlpha a b aPts bPts).natDegree = 2 * (m + n) ∧
      (outerOvalAlpha a b aPts bPts).leadingCoeff =
        -((a - b) ^ 2 / 2) * ((m + n + 2 : ℝ) * (m + n + 1 : ℝ)) ∧
      (outerOvalAlpha a b aPts bPts).leadingCoeff < 0 := by
  set Q := outerOvalQ aPts bPts
  set R := X ^ 2 * Q
  have hQ_monic : Q.Monic := outerOvalQ_monic aPts bPts
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_deg : Q.natDegree = m + n := natDegree_outerOvalQ aPts bPts
  have hR_monic : R.Monic := (monic_X_pow 2).mul hQ_monic
  have hR_deg : R.natDegree = m + n + 2 := by
    rw [(monic_X_pow 2).natDegree_mul hQ_monic, natDegree_X_pow, hQ_deg]; omega
  have hR1_deg : R.derivative.natDegree = m + n + 1 := by
    rw [natDegree_derivative, hR_deg]; omega
  have hR2_deg : R.derivative.derivative.natDegree = m + n := by
    rw [natDegree_derivative, hR1_deg]; omega
  have hR2_lc : R.derivative.derivative.leadingCoeff = ((m + n + 2 : ℝ) * (m + n + 1 : ℝ)) := by
    rw [leadingCoeff_derivative, leadingCoeff_derivative, hR_monic.leadingCoeff, hR_deg, hR1_deg]
    push_cast; ring
  have hR2_ne : R.derivative.derivative ≠ 0 := by
    rw [← leadingCoeff_ne_zero, hR2_lc]; positivity
  set c : ℝ := -((a - b) ^ 2 / 2)
  have hc_neg : c < 0 := by
    dsimp [c]
    have : 0 < (a - b) ^ 2 / 2 := by positivity [sub_ne_zero.mpr hab]
    linarith
  have hc_ne : c ≠ 0 := hc_neg.ne
  have hα_eq : outerOvalAlpha a b aPts bPts = C c * (Q * R.derivative.derivative) := by
    rw [outerOvalAlpha_def, map_neg, mul_assoc]
  have hα_deg : (outerOvalAlpha a b aPts bPts).natDegree = 2 * (m + n) := by
    rw [hα_eq, natDegree_C_mul hc_ne, natDegree_mul hQ_ne hR2_ne, hQ_deg, hR2_deg]; omega
  have hα_lc : (outerOvalAlpha a b aPts bPts).leadingCoeff =
      c * ((m + n + 2 : ℝ) * (m + n + 1 : ℝ)) := by
    rw [hα_eq, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, hQ_monic.leadingCoeff,
      one_mul, hR2_lc]
  have hα_lc_neg : (outerOvalAlpha a b aPts bPts).leadingCoeff < 0 := by
    rw [hα_lc]
    exact mul_neg_of_neg_of_pos hc_neg (by positivity)
  exact ⟨hα_deg, hα_lc, hα_lc_neg⟩

private lemma eq_C_leadingCoeff_mul_prod_of_strictMono_roots {d : ℕ} {P : ℝ[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree = d) {r : Fin d → ℝ} (hr : StrictMono r)
    (hroots : ∀ j, P.eval (r j) = 0) :
    P = C P.leadingCoeff * ∏ j : Fin d, (X - C (r j)) := by
  classical
  let S : Finset ℝ := Finset.univ.image r
  have hS_card : S.card = d := by
    rw [Finset.card_image_of_injective _ hr.injective, Finset.card_fin]
  have hS_sub : S.val ⊆ P.roots := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨j, -, rfl⟩
    exact (mem_roots hP).mpr (hroots j)
  have hS_le : S.val ≤ P.roots := Finset.val_le_iff_val_subset.mpr hS_sub
  have hcard_le : P.roots.card ≤ S.val.card :=
    calc P.roots.card ≤ P.natDegree := P.card_roots'
      _ = d := hdeg
      _ = S.card := hS_card.symm
      _ = S.val.card := rfl
  have hroots_eq : P.roots = S.val := (Multiset.eq_of_le_of_card_le hS_le hcard_le).symm
  have hsplits : P.Splits := by
    rw [splits_iff_card_roots, hroots_eq, ← Finset.card_def, hS_card, hdeg]
  conv_lhs => rw [hsplits.eq_prod_roots, hroots_eq]
  congr 1
  rw [← Finset.prod_eq_multiset_prod, Finset.prod_image (fun i _ j _ hij ↦ hr.injective hij)]

/-- **Roots of $\alpha(x)$.** When the outer-oval lines are in good position, the polynomial
`outerOvalAlpha` has degree `2 * (m + n)`, strictly negative leading coefficient, and `2 * (m + n)`
strictly increasing simple real roots exhausting all of its real roots. -/
theorem exists_strictMono_roots_outerOvalAlpha {m n : ℕ}
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts)) :
    (outerOvalAlpha a b aPts bPts).natDegree = 2 * (m + n) ∧
      (outerOvalAlpha a b aPts bPts).leadingCoeff =
        -((a - b) ^ 2 / 2) * ((m + n + 2 : ℝ) * (m + n + 1 : ℝ)) ∧
      (outerOvalAlpha a b aPts bPts).leadingCoeff < 0 ∧
      ∃ r : Fin (2 * (m + n)) → ℝ, StrictMono r ∧
        (∀ x : ℝ, (outerOvalAlpha a b aPts bPts).eval x = 0 ↔ ∃ j, x = r j) ∧
        (∀ j : Fin (2 * (m + n)), (outerOvalAlpha a b aPts bPts).derivative.eval (r j) ≠ 0) := by
  classical
  obtain ⟨hα_deg, hα_lc, hα_lc_neg⟩ := natDegree_and_leadingCoeff_outerOvalAlpha hab aPts bPts
  have hα_ne : outerOvalAlpha a b aPts bPts ≠ 0 := by
    rw [← leadingCoeff_ne_zero]; exact hα_lc_neg.ne
  have hc_mono := strictMono_outerOvalRoots ha_anti ha_neg hb_mono hb_pos
  have hc_nz := outerOvalRoots_ne_zero ha_neg hb_pos
  obtain ⟨-, -, η, hη_mono, -, hη_roots, -, -⟩ :=
    roots_second_derivative_X_sq_mul_prod hc_mono.injective hc_nz
  rw [← outerOvalQ_eq_prod_outerOvalRoots] at hη_roots
  have hgp := (inGoodPosition_outerOvalLines_iff hab ha_anti ha_neg hb_mono hb_pos).mp hgood
  let S₁ : Finset ℝ := Finset.univ.image (outerOvalRoots aPts bPts)
  let S₂ : Finset ℝ := Finset.univ.image η
  have hS₁_card : S₁.card = m + n := by
    rw [Finset.card_image_of_injective _ hc_mono.injective, Finset.card_fin]
  have hS₂_card : S₂.card = m + n := by
    rw [Finset.card_image_of_injective _ hη_mono.injective, Finset.card_fin]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨l, -, hkl⟩ := Finset.mem_image.mp hx₂
    exact hgp k (hkl ▸ hη_roots l)
  let S : Finset ℝ := S₁ ∪ S₂
  have hS_card : S.card = 2 * (m + n) := by
    rw [Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card]; omega
  let e : Fin (2 * (m + n)) ≃o S := S.orderIsoOfFin hS_card
  let r : Fin (2 * (m + n)) → ℝ := fun j ↦ (e j : ℝ)
  have hr_mono : StrictMono r := fun i j hij ↦ e.strictMono hij
  have hr_roots : ∀ j : Fin (2 * (m + n)), (outerOvalAlpha a b aPts bPts).eval (r j) = 0 := by
    intro j
    rw [outerOvalAlpha_eval]
    rcases Finset.mem_union.mp (e j).2 with h1 | h2
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h1
      have hQ0 : (outerOvalQ aPts bPts).eval (r j) = 0 := by
        rw [outerOvalQ_eq_prod_outerOvalRoots, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [r, ← hk])
      rw [hQ0, mul_zero, zero_mul]
    · obtain ⟨l, -, hl⟩ := Finset.mem_image.mp h2
      have hR20 : (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative.eval (r j) = 0 := by
        simpa [r, ← hl] using hη_roots l
      rw [hR20, mul_zero]
  obtain ⟨-, hr_all, hr_simple⟩ :=
    eq_natDegree_and_simple_roots_of_strictMono hr_mono hα_ne hα_deg.le hr_roots
  exact ⟨hα_deg, hα_lc, hα_lc_neg, r, hr_mono, hr_all, hr_simple⟩

private lemma prod_fin_two_mul {N : ℕ} (g : Fin (2 * N) → ℝ) :
    ∏ j : Fin (2 * N), g j =
      ∏ k : Fin N, (g ⟨2 * k.val, by omega⟩ * g ⟨2 * k.val + 1, by omega⟩) := by
  let e : Fin N × Fin 2 ≃ Fin (2 * N) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun j ↦ (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
      left_inv := fun p ↦ by
        rcases p with ⟨⟨k, hk⟩, ⟨i, hi⟩⟩
        ext <;> dsimp <;> omega
      right_inv := fun j ↦ by
        ext; dsimp; omega }
  rw [← Fintype.prod_equiv e (fun p ↦ g (e p)) g (fun _ ↦ rfl), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_two]
  rfl

/-- **Sign positivity of $\alpha(x)$ on even-indexed open root intervals.** For every
`k : Fin (m + n)` and `x ∈ (r (2k), r (2k + 1))`, `(outerOvalAlpha a b aPts bPts).eval x > 0`. -/
theorem outerOvalAlpha_pos_on_even_Ioo {m n : ℕ} {a b : ℝ} (hab : a ≠ b)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    {r : Fin (2 * (m + n)) → ℝ} (hr : StrictMono r)
    (hroots : ∀ j, (outerOvalAlpha a b aPts bPts).eval (r j) = 0)
    (k : Fin (m + n)) {x : ℝ}
    (hx : x ∈ Ioo (r ⟨2 * k.val, by omega⟩) (r ⟨2 * k.val + 1, by omega⟩)) :
    0 < (outerOvalAlpha a b aPts bPts).eval x := by
  classical
  obtain ⟨hα_deg, -, hα_lc_neg⟩ := natDegree_and_leadingCoeff_outerOvalAlpha hab aPts bPts
  have hα_ne : outerOvalAlpha a b aPts bPts ≠ 0 := by
    rw [← leadingCoeff_ne_zero]; exact hα_lc_neg.ne
  have hfac := eq_C_leadingCoeff_mul_prod_of_strictMono_roots hα_ne hα_deg hr hroots
  rw [hfac, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [prod_fin_two_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hk_neg : (x - r ⟨2 * k.val, by omega⟩) * (x - r ⟨2 * k.val + 1, by omega⟩) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2)
  have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase k,
      ((x - r ⟨2 * j.val, by omega⟩) * (x - r ⟨2 * j.val + 1, by omega⟩)) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have h1 : r ⟨2 * j.val, by omega⟩ < r ⟨2 * k.val, by omega⟩ :=
        hr (Fin.mk_lt_mk.mpr (by omega))
      have h2 : r ⟨2 * j.val + 1, by omega⟩ < r ⟨2 * k.val, by omega⟩ :=
        hr (Fin.mk_lt_mk.mpr (by omega))
      exact mul_pos (by linarith [hx.1]) (by linarith [hx.1])
    · have h1 : r ⟨2 * k.val + 1, by omega⟩ < r ⟨2 * j.val, by omega⟩ :=
        hr (Fin.mk_lt_mk.mpr (by omega))
      have h2 : r ⟨2 * k.val + 1, by omega⟩ < r ⟨2 * j.val + 1, by omega⟩ :=
        hr (Fin.mk_lt_mk.mpr (by omega))
      exact mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
  exact mul_pos_of_neg_of_neg hα_lc_neg (mul_neg_of_neg_of_pos hk_neg hrest_pos)

/-- **Sign negativity of $\alpha(x)$ outside the closed even-indexed root intervals.** Whenever
`x ∉ ⋃ k : Fin (m + n), Icc (r (2k)) (r (2k + 1))`, `(outerOvalAlpha a b aPts bPts).eval x < 0`. -/
theorem outerOvalAlpha_neg_off_even_Icc {m n : ℕ} {a b : ℝ} (hab : a ≠ b)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    {r : Fin (2 * (m + n)) → ℝ} (hr : StrictMono r)
    (hroots : ∀ j, (outerOvalAlpha a b aPts bPts).eval (r j) = 0)
    {x : ℝ}
    (hx : x ∉ ⋃ k : Fin (m + n), Icc (r ⟨2 * k.val, by omega⟩) (r ⟨2 * k.val + 1, by omega⟩)) :
    (outerOvalAlpha a b aPts bPts).eval x < 0 := by
  obtain ⟨hα_deg, -, hα_lc_neg⟩ := natDegree_and_leadingCoeff_outerOvalAlpha hab aPts bPts
  have hα_ne : outerOvalAlpha a b aPts bPts ≠ 0 := by
    rw [← leadingCoeff_ne_zero]; exact hα_lc_neg.ne
  have hfac := eq_C_leadingCoeff_mul_prod_of_strictMono_roots hα_ne hα_deg hr hroots
  rw [hfac, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [prod_fin_two_mul]
  have hprod_pos : 0 < ∏ k : Fin (m + n),
      ((x - r ⟨2 * k.val, by omega⟩) * (x - r ⟨2 * k.val + 1, by omega⟩)) := by
    refine Finset.prod_pos fun k _ ↦ ?_
    have hnotk : x ∉ Icc (r ⟨2 * k.val, by omega⟩) (r ⟨2 * k.val + 1, by omega⟩) := fun hmem ↦
      hx (mem_iUnion.mpr ⟨k, hmem⟩)
    have hlt_pair : r ⟨2 * k.val, by omega⟩ < r ⟨2 * k.val + 1, by omega⟩ :=
      hr (Fin.mk_lt_mk.mpr (by omega))
    by_cases h1 : r ⟨2 * k.val, by omega⟩ ≤ x
    · have h2 : r ⟨2 * k.val + 1, by omega⟩ < x := by
        by_contra! hle
        exact hnotk ⟨h1, hle⟩
      exact mul_pos (by linarith) (by linarith)
    · push Not at h1
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos hα_lc_neg hprod_pos

/-! ### 3. Smoothness, non-singularity, vertical tangents, and outer-oval decomposition -/

private lemma contDiff_poly_eval' {k : WithTop ℕ∞} (P : ℝ[X]) :
    ContDiff ℝ k (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simpa [eval_add] using ihp.add ihq
  | monomial n c =>
    have hfun : (fun x : ℝ ↦ (monomial n c).eval x) = fun x : ℝ ↦ c * x ^ n := by
      funext x; simp [eval_monomial]
    rw [hfun]
    exact contDiff_const.mul (contDiff_id.pow n)

private lemma contDiff_hessianFunc_outerOvalFn {k : WithTop ℕ∞} (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    ContDiff ℝ k (hessianFunc (outerOvalFn a b aPts bPts)) := by
  have hfun : hessianFunc (outerOvalFn a b aPts bPts) = fun p : ℝ² ↦
      (outerOvalBeta aPts bPts).eval (EuclideanSpace.proj (0 : Fin 2) p) *
        (EuclideanSpace.proj (1 : Fin 2) p -
          ((a + b) / 2) * EuclideanSpace.proj (0 : Fin 2) p) ^ 2 +
        (outerOvalAlpha a b aPts bPts).eval (EuclideanSpace.proj (0 : Fin 2) p) := by
    funext p; exact hessianFunc_outerOvalFn a b aPts bPts p
  rw [hfun]
  have h0 : ContDiff ℝ k (EuclideanSpace.proj (0 : Fin 2) : ℝ² → ℝ) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ k (EuclideanSpace.proj (1 : Fin 2) : ℝ² → ℝ) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  exact (((contDiff_poly_eval' (outerOvalBeta aPts bPts)).comp h0).mul
    ((h1.sub (contDiff_const.mul h0)).pow 2)).add
    ((contDiff_poly_eval' (outerOvalAlpha a b aPts bPts)).comp h0)

private lemma partialV_hessianFunc_outerOvalFn (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    WaveFront.partialV (hessianFunc (outerOvalFn a b aPts bPts)) p =
      2 * (outerOvalBeta aPts bPts).eval (p 0) * (p 1 - (a + b) / 2 * p 0) := by
  have hdiff : Differentiable ℝ (hessianFunc (outerOvalFn a b aPts bPts)) :=
    (contDiff_hessianFunc_outerOvalFn (k := 1) a b aPts bPts).differentiable one_ne_zero
  rw [WaveFront.partialV_eq_deriv (hdiff p)]
  have hslice : (fun v : ℝ ↦ hessianFunc (outerOvalFn a b aPts bPts) (toLp 2 ![p 0, v])) =
      fun v : ℝ ↦ (outerOvalBeta aPts bPts).eval (p 0) * (v - (a + b) / 2 * p 0) ^ 2 +
        (outerOvalAlpha a b aPts bPts).eval (p 0) := by
    funext v; simp [hessianFunc_outerOvalFn]
  rw [hslice]
  have hd : HasDerivAt (fun v : ℝ ↦ (v - (a + b) / 2 * p 0) ^ 2)
      (2 * (p 1 - (a + b) / 2 * p 0) ^ (2 - 1) * 1) (p 1) :=
    ((hasDerivAt_id (p 1)).sub_const ((a + b) / 2 * p 0)).pow 2
  rw [((hd.const_mul ((outerOvalBeta aPts bPts).eval (p 0))).add_const _).deriv]
  ring

private lemma partialU_hessianFunc_outerOvalFn (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    WaveFront.partialU (hessianFunc (outerOvalFn a b aPts bPts)) p =
      (outerOvalBeta aPts bPts).derivative.eval (p 0) * (p 1 - (a + b) / 2 * p 0) ^ 2 -
        (a + b) * (outerOvalBeta aPts bPts).eval (p 0) * (p 1 - (a + b) / 2 * p 0) +
        (outerOvalAlpha a b aPts bPts).derivative.eval (p 0) := by
  have hdiff : Differentiable ℝ (hessianFunc (outerOvalFn a b aPts bPts)) :=
    (contDiff_hessianFunc_outerOvalFn (k := 1) a b aPts bPts).differentiable one_ne_zero
  rw [WaveFront.partialU_eq_deriv (hdiff p)]
  have hslice : (fun u : ℝ ↦ hessianFunc (outerOvalFn a b aPts bPts) (toLp 2 ![u, p 1])) =
      fun u : ℝ ↦ (outerOvalBeta aPts bPts).eval u * (p 1 - (a + b) / 2 * u) ^ 2 +
        (outerOvalAlpha a b aPts bPts).eval u := by
    funext u; simp [hessianFunc_outerOvalFn]
  rw [hslice]
  have hlin : HasDerivAt (fun u : ℝ ↦ p 1 - (a + b) / 2 * u) (-((a + b) / 2)) (p 0) := by
    simpa using ((hasDerivAt_id (p 0)).const_mul ((a + b) / 2)).const_sub (p 1)
  have hsq : HasDerivAt (fun u : ℝ ↦ (p 1 - (a + b) / 2 * u) ^ 2)
      (2 * (p 1 - (a + b) / 2 * p 0) ^ (2 - 1) * (-((a + b) / 2))) (p 0) :=
    hlin.pow 2
  have hprod := ((outerOvalBeta aPts bPts).hasDerivAt (p 0)).fun_mul hsq
  rw [(hprod.fun_add ((outerOvalAlpha a b aPts bPts).hasDerivAt (p 0))).deriv]
  ring

/-- **Non-singularity of the Hessian curve.** Under good position, every point on the Hessian
curve of `outerOvalFn` has nonvanishing Fréchet derivative of `hessianFunc`. -/
theorem isNonSingularHessianCurve_outerOvalFn {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts)) :
    IsNonSingularHessianCurve (outerOvalFn a b aPts bPts) := by
  obtain ⟨-, -, -, r, -, hr_all, hr_simple⟩ :=
    exists_strictMono_roots_outerOvalAlpha hab ha_anti ha_neg hb_mono hb_pos hgood
  rw [isNonSingularHessianCurve_iff]
  intro p hp
  rw [mem_hessianCurve_iff, hessianFunc_outerOvalFn] at hp
  rw [WaveFront.fderiv_ne_zero_iff_partialU_or_partialV]
  by_cases hmid : p 1 = (a + b) / 2 * p 0
  · left
    rw [partialU_hessianFunc_outerOvalFn, hmid, sub_self]
    have hα0 : (outerOvalAlpha a b aPts bPts).eval (p 0) = 0 := by
      rw [hmid, sub_self] at hp; linarith
    obtain ⟨j, hj⟩ := (hr_all (p 0)).mp hα0
    simpa [hj] using hr_simple j
  · right
    rw [partialV_hessianFunc_outerOvalFn]
    have hβ_ne : (outerOvalBeta aPts bPts).eval (p 0) ≠ 0 :=
      (outerOvalBeta_neg hmn ha_anti ha_neg hb_mono hb_pos (p 0)).ne
    exact mul_ne_zero (mul_ne_zero two_ne_zero hβ_ne) (sub_ne_zero.mpr hmid)

/-- **Vertical tangent count.** Under good position, the Hessian curve of `outerOvalFn` has
finitely many points with vertical tangent line (`WaveFront.partialV (hessianFunc f) p = 0`),
and their exact cardinality is `2 * (m + n)`. -/
theorem verticalTangents_outerOvalFn {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts)) :
    let f := outerOvalFn a b aPts bPts
    {p ∈ hessianCurve f | WaveFront.partialV (hessianFunc f) p = 0}.Finite ∧
      Nat.card ↥{p ∈ hessianCurve f | WaveFront.partialV (hessianFunc f) p = 0} = 2 * (m + n) := by
  intro f
  obtain ⟨-, -, -, r, hr_mono, hr_all, -⟩ :=
    exists_strictMono_roots_outerOvalAlpha hab ha_anti ha_neg hb_mono hb_pos hgood
  let γ : Fin (2 * (m + n)) → ℝ² := fun j ↦ toLp 2 ![r j, (a + b) / 2 * r j]
  have hγ_inj : Function.Injective γ := fun i j hij ↦
    hr_mono.injective (by simpa [γ] using congrArg (fun p : ℝ² ↦ p 0) hij)
  have hset_eq : {p ∈ hessianCurve f | WaveFront.partialV (hessianFunc f) p = 0} = range γ := by
    ext p
    simp only [mem_ofPred_eq, mem_hessianCurve_iff, mem_range]
    constructor
    · rintro ⟨hpH, hpV⟩
      rw [partialV_hessianFunc_outerOvalFn] at hpV
      have hβ_ne : (outerOvalBeta aPts bPts).eval (p 0) ≠ 0 :=
        (outerOvalBeta_neg hmn ha_anti ha_neg hb_mono hb_pos (p 0)).ne
      have hmid : p 1 = (a + b) / 2 * p 0 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hpV).resolve_left (mul_ne_zero two_ne_zero hβ_ne))
      rw [hessianFunc_outerOvalFn, hmid, sub_self] at hpH
      have hα0 : (outerOvalAlpha a b aPts bPts).eval (p 0) = 0 := by linarith
      obtain ⟨j, hj⟩ := (hr_all (p 0)).mp hα0
      refine ⟨j, ?_⟩
      ext i; fin_cases i <;> simp [γ, hj, hmid]
    · rintro ⟨j, rfl⟩
      have hα0 : (outerOvalAlpha a b aPts bPts).eval (r j) = 0 := (hr_all (r j)).mpr ⟨j, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hessianFunc_outerOvalFn]
        simp [γ, hα0]
      · rw [partialV_hessianFunc_outerOvalFn]
        simp [γ]
  rw [hset_eq]
  refine ⟨finite_range γ, ?_⟩
  rw [Nat.card_congr (Equiv.ofInjective γ hγ_inj).symm, Nat.card_fin]

/-- **Outer-oval decomposition of the Hessian curve.** Under good position and `1 ≤ m + n`, the
Hessian curve of `outerOvalFn a b aPts bPts` consists of exactly `m + n` smooth outer ovals. -/
theorem consistsOfOuterOvals_outerOvalFn {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts)) :
    ConsistsOfOuterOvals (hessianCurve (outerOvalFn a b aPts bPts)) (m + n) := by
  set f := outerOvalFn a b aPts bPts
  set α := outerOvalAlpha a b aPts bPts
  set β := outerOvalBeta aPts bPts
  obtain ⟨-, -, -, r, hr_mono, hr_all, -⟩ :=
    exists_strictMono_roots_outerOvalAlpha hab ha_anti ha_neg hb_mono hb_pos hgood
  have hr_roots : ∀ j, α.eval (r j) = 0 := fun j ↦ (hr_all (r j)).mpr ⟨j, rfl⟩
  have hβ_neg : ∀ x : ℝ, β.eval x < 0 := outerOvalBeta_neg hmn ha_anti ha_neg hb_mono hb_pos
  let s : ℝ → ℝ := fun x ↦ (a + b) / 2 * x
  let φ : ℝ → ℝ := fun x ↦ -α.eval x / β.eval x
  let O : Fin (m + n) → Set ℝ² := fun k ↦
    ovalSet (r ⟨2 * k.val, by omega⟩) (r ⟨2 * k.val + 1, by omega⟩) s φ
  have hsm : ∀ p ∈ hessianCurve f, IsLocallySmoothCurveAt (hessianCurve f) p := by
    intro p hp
    have hns := (isNonSingularHessianCurve_iff f).mp
      (isNonSingularHessianCurve_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos hgood) p hp
    rw [hessianCurve_def]
    exact isLocallySmoothCurveAt_zeroLocus_of_fderiv_ne_zero isOpen_univ (mem_univ p)
      (contDiff_hessianFunc_outerOvalFn a b aPts bPts).contDiffOn
      ((mem_hessianCurve_iff f p).mp hp) hns
  have hJ : ∀ k : Fin (m + n), TauCeti.IsJordanCurve (O k) := by
    intro k
    have hα_cont : Continuous (fun x : ℝ ↦ α.eval x) := (contDiff_poly_eval' (k := 0) α).continuous
    have hβ_cont : Continuous (fun x : ℝ ↦ β.eval x) := (contDiff_poly_eval' (k := 0) β).continuous
    refine isJordanCurve_ovalSet
      (hr_mono (Fin.mk_lt_mk.mpr (by omega)))
      (continuous_const.mul continuous_id).continuousOn
      (hα_cont.neg.div hβ_cont fun x ↦ (hβ_neg x).ne).continuousOn
      (by dsimp [φ]; rw [hr_roots]; simp)
      (by dsimp [φ]; rw [hr_roots]; simp)
      fun x hx ↦ ?_
    have hα_pos : 0 < α.eval x :=
      outerOvalAlpha_pos_on_even_Ioo hab hr_mono hr_roots k hx
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hα_pos) (hβ_neg x)
  have hdisj :
      Pairwise fun k₁ k₂ ↦ Disjoint (TauCeti.filledHull (O k₁)) (TauCeti.filledHull (O k₂)) := by
    let strip : Fin (m + n) → Set ℝ² := fun k ↦
      {p : ℝ² | p 0 ∈ Icc (r ⟨2 * k.val, by omega⟩) (r ⟨2 * k.val + 1, by omega⟩)}
    have hhull_sub : ∀ k : Fin (m + n), TauCeti.filledHull (O k) ⊆ strip k := fun k ↦ by
      have hO_sub : O k ⊆ strip k := fun p hp ↦ (mem_ovalSet.mp hp).1
      have hconv : Convex ℝ (strip k) :=
        (convex_Icc _ _).linear_preimage (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).toLinearMap
      have hclosed : IsClosed (strip k) :=
        isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous
      exact (TauCeti.filledHull_subset_closedConvexHull (hJ k).nonempty).trans
        (closedConvexHull_min hO_sub hconv hclosed)
    intro k₁ k₂ hne
    refine Disjoint.mono (hhull_sub k₁) (hhull_sub k₂) ?_
    rw [disjoint_left]
    intro p hp₁ hp₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep : r ⟨2 * k₁.val + 1, by omega⟩ < r ⟨2 * k₂.val, by omega⟩ :=
        hr_mono (Fin.mk_lt_mk.mpr (by omega))
      linarith [hp₁.2, hp₂.1]
    · have hsep : r ⟨2 * k₂.val + 1, by omega⟩ < r ⟨2 * k₁.val, by omega⟩ :=
        hr_mono (Fin.mk_lt_mk.mpr (by omega))
      linarith [hp₂.2, hp₁.1]
  have hH_iff : ∀ p : ℝ², p ∈ hessianCurve f ↔ (p 1 - s (p 0)) ^ 2 = φ (p 0) := by
    intro p
    rw [mem_hessianCurve_iff, hessianFunc_outerOvalFn]
    have hβ_ne : β.eval (p 0) ≠ 0 := (hβ_neg (p 0)).ne
    dsimp [s, φ]
    constructor
    · intro h0
      have hmul : β.eval (p 0) * (p 1 - (a + b) / 2 * p 0) ^ 2 = -α.eval (p 0) := by linarith
      exact (eq_div_iff hβ_ne).mpr (by linarith)
    · intro hdiv
      have hmul : (p 1 - (a + b) / 2 * p 0) ^ 2 * β.eval (p 0) = -α.eval (p 0) :=
        (eq_div_iff hβ_ne).mp hdiv
      linarith
  have hC : hessianCurve f = ⋃ k, O k := by
    ext p
    rw [hH_iff, mem_iUnion]
    constructor
    · intro hsq
      have hφ_nonneg : 0 ≤ φ (p 0) := hsq ▸ sq_nonneg _
      have hα_nonneg : 0 ≤ α.eval (p 0) := by
        by_contra! hα_neg
        have hφ_neg : φ (p 0) < 0 :=
          div_neg_of_pos_of_neg (neg_pos.mpr hα_neg) (hβ_neg (p 0))
        linarith
      have hp0_mem : p 0 ∈ ⋃ k : Fin (m + n),
          Icc (r ⟨2 * k.val, by omega⟩) (r ⟨2 * k.val + 1, by omega⟩) := by
        by_contra hnot
        have hα_neg := outerOvalAlpha_neg_off_even_Icc hab hr_mono hr_roots hnot
        linarith
      obtain ⟨k, hk⟩ := mem_iUnion.mp hp0_mem
      exact ⟨k, mem_ovalSet.mpr ⟨hk, hsq⟩⟩
    · rintro ⟨k, hk⟩
      exact (mem_ovalSet.mp hk).2
  exact consistsOfOuterOvals_of_disjoint_filledHull hsm hJ hdisj hC

end

end Papers.arxiv_1306_3483
