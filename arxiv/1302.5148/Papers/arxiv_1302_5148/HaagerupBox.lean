module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, "An obstruction to
   subfactor principal graphs from the graph planar algebra embedding theorem", arXiv:1302.5148
   (v2), https://arxiv.org/abs/1302.5148. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1302_5148.Main

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Explicit Haagerup 4-Box Generator on `haagerupGraph`

This module defines the explicit 4-box generator `haagerupS ∈ GPA4 haagerupGraph` corresponding
to Peters' construction of the Haagerup planar algebra (E. Peters, *A planar algebra construction
of the Haagerup subfactor*, Int. J. Math. 21 (2010), 987-1045, arXiv:0902.1294), and proves that
`haagerupS` is a lowest-weight rotational eigenvector with eigenvalue `ω = -1` normalized by
`S_{0123P, 0123P} = 1` (with respect to `haagerupEigen` from `Main.lean`).

In the unweighted lopsided basis `U(L) = S.toLopsided E.dim L`, the generator is supported on
loops with even basepoint and takes the closed form

    U(L) = 3 (t - 1)^3 * (a(L) + b(L) * λ),

where `t = δ^2 = (5 + √13) / 2` satisfies `t^2 = 5 t - 3`, `λ = i √(t - 2)` satisfies
`λ^2 = 2 - t`, and `a(L), b(L) ∈ {-1, 0, 1}` are sign-weighted cyclic functions of the four
arms visited at the even positions of `L`.

## Main results

* `haagerupS`: the explicit Haagerup 4-box generator in `GPA4 haagerupGraph`.
* `haagerupS_toLopsided`, `haagerupS_rot`, `haagerupS_lw`, `haagerupS_0123P`: lopsided
  evaluation, rotational eigenvalue `-1`, lowest weight (all 8 cap maps vanish), and
  normalization `S_{0123P, 0123P} = 1`.
-/

public section

namespace Papers.arxiv_1302_5148

open scoped BigOperators

section HaagerupBox

/-- Bipartite shading on `haagerupGraph`: `true` on even-depth vertices `{0, 2, 4, 6, 7, 9}`. -/
@[expose] def isEvenV (v : Fin 10) : Bool :=
  match v.val with
  | 0 | 2 | 4 | 6 | 7 | 9 => true
  | _ => false

/-- Arm index in `Fin 3` on `haagerupGraph`: `0` on `{0, 1, 2}`, `1` on `{4, 5, 6}`,
`2` on `{7, 8, 9}` (and `0` on vertex `3`, which is never evaluated at an even position). -/
@[expose] def armV (v : Fin 10) : Fin 3 :=
  match v.val with
  | 0 | 1 | 2 => 0
  | 4 | 5 | 6 => 1
  | 7 | 8 | 9 => 2
  | _ => 0

/-- Vertex sign on `haagerupGraph`: `-1` at distance `2` or `3` from the triple point `3`
(`{0, 1, 5, 6, 8, 9}`), and `+1` at distance `0` or `1` (`{2, 3, 4, 7}`). -/
@[expose] def signV (v : Fin 10) : ℤ :=
  match v.val with
  | 0 | 1 | 5 | 6 | 8 | 9 => -1
  | _ => 1

/-- Addition modulo 3 on `Fin 3`. -/
@[expose] def addMod3 (x y : Fin 3) : Fin 3 :=
  ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Cyclic antisymmetric sign on `Fin 3`: `0` if `x = y`, `+1` if `y ≡ x + 1`, `-1` if
`y ≡ x + 2` (mod 3). -/
@[expose] def cycSign (x y : Fin 3) : ℤ :=
  match (y.val + 3 - x.val) % 3 with
  | 0 => 0
  | 1 => 1
  | _ => -1

/-- Real integer coefficient `a(L) ∈ {-1, 0, 1}` of the lopsided Haagerup 4-box generator. -/
def haagerupLoopA (L : Loop8 haagerupGraph) : ℤ :=
  if isEvenV (L.v 0) then
    (∏ i : Fin 8, signV (L.v i)) *
      cycSign (addMod3 (armV (L.v 0)) (armV (L.v 4)))
              (addMod3 (armV (L.v 2)) (armV (L.v 6)))
  else 0

/-- Imaginary integer coefficient `b(L) ∈ {-1, 0, 1}` of the lopsided Haagerup 4-box generator. -/
def haagerupLoopB (L : Loop8 haagerupGraph) : ℤ :=
  if isEvenV (L.v 0) then
    (∏ i : Fin 8, signV (L.v i)) *
      cycSign (armV (L.v 0)) (armV (L.v 4)) *
      cycSign (armV (L.v 2)) (armV (L.v 6))
  else 0

lemma haagerupLoopA_ofPath4 {a b : Fin 10} (ha : isEvenV a = true)
    (p q : Path4 haagerupGraph a b) :
    haagerupLoopA (Loop8.ofPath4 p q) =
      signV a * signV p.v₁ * signV p.v₂ * signV p.v₃ *
        signV b * signV q.v₃ * signV q.v₂ * signV q.v₁ *
        cycSign (addMod3 (armV a) (armV b)) (addMod3 (armV p.v₂) (armV q.v₂)) := by
  rw [haagerupLoopA, Fin.prod_univ_eight]
  simp only [Loop8.ofPath4_v_0, Loop8.ofPath4_v_1, Loop8.ofPath4_v_2, Loop8.ofPath4_v_3,
    Loop8.ofPath4_v_4, Loop8.ofPath4_v_5, Loop8.ofPath4_v_6, Loop8.ofPath4_v_7, ha, ↓reduceIte]

lemma haagerupLoopB_ofPath4 {a b : Fin 10} (ha : isEvenV a = true)
    (p q : Path4 haagerupGraph a b) :
    haagerupLoopB (Loop8.ofPath4 p q) =
      signV a * signV p.v₁ * signV p.v₂ * signV p.v₃ *
        signV b * signV q.v₃ * signV q.v₂ * signV q.v₁ *
        cycSign (armV a) (armV b) * cycSign (armV p.v₂) (armV q.v₂) := by
  rw [haagerupLoopB, Fin.prod_univ_eight]
  simp only [Loop8.ofPath4_v_0, Loop8.ofPath4_v_1, Loop8.ofPath4_v_2, Loop8.ofPath4_v_3,
    Loop8.ofPath4_v_4, Loop8.ofPath4_v_5, Loop8.ofPath4_v_6, Loop8.ofPath4_v_7, ha, ↓reduceIte]

/-- The pure imaginary quadratic element `λ = i √(t - 2)` satisfying `λ^2 = 2 - t`. -/
noncomputable def haagerupLam (t : ℝ) : ℂ :=
  Complex.I * ((Real.sqrt (t - 2) : ℝ) : ℂ)

lemma haagerupLam_sq {t : ℝ} (ht : 2 ≤ t) :
    haagerupLam t ^ 2 = ((2 - t : ℝ) : ℂ) := by
  rw [haagerupLam, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  push_cast; ring

/-- The lopsided Haagerup 4-box `U(L) = 3 (t - 1)^3 * (a(L) + b(L) * λ)`. -/
noncomputable def haagerupU (t : ℝ) (L : Loop8 haagerupGraph) : ℂ :=
  ((3 * (t - 1) ^ 3 : ℝ) : ℂ) *
    ((haagerupLoopA L : ℂ) + (haagerupLoopB L : ℂ) * haagerupLam t)

lemma haagerupU_eq (t : ℝ) (L : Loop8 haagerupGraph) :
    haagerupU t L =
      ((3 * (t - 1) ^ 3 : ℝ) : ℂ) *
        ((haagerupLoopA L : ℂ) + (haagerupLoopB L : ℂ) * haagerupLam t) := by rfl

/-- The explicit Haagerup 4-box generator `S ∈ GPA4 haagerupGraph` in the rectangular/matrix
basis, obtained by rescaling `haagerupU` back from the lopsided basis. -/
noncomputable def haagerupS {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ) :
    GPA4 haagerupGraph := fun L ↦
  haagerupU (δ ^ 2) L /
    (((∏ i : Fin 8, Real.sqrt (E.dim (L.v i))) *
      Real.sqrt (E.dim (L.v 0) * E.dim (L.v 4)) : ℝ) : ℂ)

/-- Evaluating `haagerupS` in the lopsided basis recovers `haagerupU`. -/
lemma haagerupS_toLopsided {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ)
    (L : Loop8 haagerupGraph) :
    (haagerupS E).toLopsided E.dim L = haagerupU (δ ^ 2) L := by
  have hprod_pos : 0 < ∏ i : Fin 8, Real.sqrt (E.dim (L.v i)) :=
    Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (E.pos (L.v i))
  have hmid_pos : 0 < Real.sqrt (E.dim (L.v 0) * E.dim (L.v 4)) :=
    Real.sqrt_pos.mpr (mul_pos (E.pos (L.v 0)) (E.pos (L.v 4)))
  have hden_ne :
      (((∏ i : Fin 8, Real.sqrt (E.dim (L.v i))) *
        Real.sqrt (E.dim (L.v 0) * E.dim (L.v 4)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos hprod_pos hmid_pos))
  rw [GPA4.toLopsided_eq, haagerupS]
  exact mul_div_cancel₀ _ hden_ne

lemma haagerupAdj_isEvenV :
    ∀ u v : Fin 10, haagerupAdj u v → isEvenV u = !isEvenV v := by decide

private lemma loop8_isEvenV_add_two (L : Loop8 haagerupGraph) (i : Fin 8) :
    isEvenV (L.v (i + 2)) = isEvenV (L.v i) := by
  have h1 := haagerupAdj_isEvenV (L.v i) (L.v (i + 1)) (L.adj i)
  have h2 := haagerupAdj_isEvenV (L.v (i + 1)) (L.v (i + 1 + 1)) (L.adj (i + 1))
  have hadd : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  rw [hadd] at h2
  rw [h1, h2, Bool.not_not]

private lemma cycSign_antisymm : ∀ x y : Fin 3, cycSign y x = -cycSign x y := by decide

private lemma haagerupLoopA_rot (L : Loop8 haagerupGraph) :
    haagerupLoopA L.rot = -haagerupLoopA L := by
  simp only [haagerupLoopA, Loop8.rot_v]
  have heven : isEvenV (L.v (0 + 2)) = isEvenV (L.v 0) := loop8_isEvenV_add_two L 0
  have hprod : ∏ i : Fin 8, signV (L.v (i + 2)) = ∏ i : Fin 8, signV (L.v i) :=
    Equiv.prod_comp (Equiv.addRight (2 : Fin 8)) (fun i : Fin 8 ↦ signV (L.v i))
  have hadd_comm : ∀ x y : Fin 3, addMod3 x y = addMod3 y x := by decide
  rw [heven, hprod]
  split_ifs
  · have h62 : (6 : Fin 8) + 2 = 0 := by decide
    have h02 : (0 : Fin 8) + 2 = 2 := by decide
    have h22 : (2 : Fin 8) + 2 = 4 := by decide
    have h42 : (4 : Fin 8) + 2 = 6 := by decide
    rw [h02, h22, h42, h62, hadd_comm (armV (L.v 4)) (armV (L.v 0)), cycSign_antisymm]
    ring
  · ring

private lemma haagerupLoopB_rot (L : Loop8 haagerupGraph) :
    haagerupLoopB L.rot = -haagerupLoopB L := by
  simp only [haagerupLoopB, Loop8.rot_v]
  have heven : isEvenV (L.v (0 + 2)) = isEvenV (L.v 0) := loop8_isEvenV_add_two L 0
  have hprod : ∏ i : Fin 8, signV (L.v (i + 2)) = ∏ i : Fin 8, signV (L.v i) :=
    Equiv.prod_comp (Equiv.addRight (2 : Fin 8)) (fun i : Fin 8 ↦ signV (L.v i))
  rw [heven, hprod]
  split_ifs
  · have h62 : (6 : Fin 8) + 2 = 0 := by decide
    have h02 : (0 : Fin 8) + 2 = 2 := by decide
    have h22 : (2 : Fin 8) + 2 = 4 := by decide
    have h42 : (4 : Fin 8) + 2 = 6 := by decide
    rw [h02, h22, h42, h62, cycSign_antisymm (armV (L.v 0)) (armV (L.v 4))]
    ring
  · ring

/-- The Haagerup 4-box `haagerupS E` is a rotational eigenvector with eigenvalue `-1`. -/
theorem haagerupS_rot {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ) :
    (haagerupS E).IsRotationalEigenvector E.dim (-1) := by
  refine GPA4.isRotationalEigenvector_of_toLopsided E.pos fun L ↦ ?_
  rw [haagerupS_toLopsided, haagerupS_toLopsided]
  simp only [haagerupU, haagerupLoopA_rot, haagerupLoopB_rot, Int.cast_neg]
  ring

private lemma cap0_sumA_zero :
    ∀ (u : Fin 10) (x2 x4 x6 : Fin 3),
      (∑ w : Fin 10, if haagerupAdj u w then
        (if isEvenV w then
          signV w * cycSign (addMod3 (armV w) x4) (addMod3 x2 x6)
        else 0)
      else 0) = 0 := by decide

private lemma cap0_sumB_zero :
    ∀ (u : Fin 10) (x2 x4 x6 : Fin 3),
      (∑ w : Fin 10, if haagerupAdj u w then
        (if isEvenV w then
          signV w * cycSign (armV w) x4 * cycSign x2 x6
        else 0)
      else 0) = 0 := by decide

private lemma cap1_nonleaf_sum_zero :
    ∀ u : Fin 10, isEvenV u = true → u ≠ 0 → u ≠ 6 → u ≠ 9 →
      (∑ w : Fin 10, if haagerupAdj u w then signV w else 0) = 0 := by decide

private lemma dist2_arm_of_leaf :
    ∀ u a b : Fin 10, (u = 0 ∨ u = 6 ∨ u = 9) →
      haagerupAdj u a → haagerupAdj a b → armV b = armV u := by decide

private lemma cycSign_self : ∀ x : Fin 3, cycSign x x = 0 := by decide

/-- Cap sum of `haagerupLoopA` and `haagerupLoopB` at position `0`. -/
private lemma haagerupLoopAB_cap_zero (L : Loop8 haagerupGraph)
    (h : L.v ((0 : Fin 8) - 1) = L.v ((0 : Fin 8) + 1)) :
    (∑ β : haagerupGraph.neighborSet (L.v ((0 : Fin 8) - 1)),
      haagerupLoopA (L.replaceAt 0 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 ∧
    (∑ β : haagerupGraph.neighborSet (L.v ((0 : Fin 8) - 1)),
      haagerupLoopB (L.replaceAt 0 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 := by
  let P : ℤ := ∏ j ∈ Finset.univ.erase (0 : Fin 8), signV (L.v j)
  have hprod : ∀ (β : haagerupGraph.neighborSet (L.v ((0 : Fin 8) - 1))),
      ∏ j : Fin 8, signV ((L.replaceAt 0 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)).v j) =
      P * signV β.val := by
    intro β
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 8)), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Finset.mem_erase.mp hj |>.1]
    · simp
  have hne2 : (2 : Fin 8) ≠ 0 := by decide
  have hne4 : (4 : Fin 8) ≠ 0 := by decide
  have hne6 : (6 : Fin 8) ≠ 0 := by decide
  constructor
  · have hstep : ∀ β : haagerupGraph.neighborSet (L.v ((0 : Fin 8) - 1)),
        haagerupLoopA (L.replaceAt 0 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)) =
        P * (if isEvenV β.val then
          signV β.val * cycSign (addMod3 (armV β.val) (armV (L.v 4)))
            (addMod3 (armV (L.v 2)) (armV (L.v 6)))
        else 0) := by
      intro β
      simp only [haagerupLoopA, hprod β, Loop8.replaceAt_v_self,
        Loop8.replaceAt_v_ne _ _ _ hne2, Loop8.replaceAt_v_ne _ _ _ hne4,
        Loop8.replaceAt_v_ne _ _ _ hne6]
      split_ifs <;> ring
    simp_rw [hstep, ← Finset.mul_sum]
    rw [sum_haagerup_neighbors (L.v ((0 : Fin 8) - 1))
      (fun w ↦ if isEvenV w then
        signV w * cycSign (addMod3 (armV w) (armV (L.v 4)))
          (addMod3 (armV (L.v 2)) (armV (L.v 6)))
      else 0),
      cap0_sumA_zero, mul_zero]
  · have hstep : ∀ β : haagerupGraph.neighborSet (L.v ((0 : Fin 8) - 1)),
        haagerupLoopB (L.replaceAt 0 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)) =
        P * (if isEvenV β.val then
          signV β.val * cycSign (armV β.val) (armV (L.v 4)) *
            cycSign (armV (L.v 2)) (armV (L.v 6))
        else 0) := by
      intro β
      simp only [haagerupLoopB, hprod β, Loop8.replaceAt_v_self,
        Loop8.replaceAt_v_ne _ _ _ hne2, Loop8.replaceAt_v_ne _ _ _ hne4,
        Loop8.replaceAt_v_ne _ _ _ hne6]
      split_ifs <;> ring
    simp_rw [hstep, ← Finset.mul_sum]
    rw [sum_haagerup_neighbors (L.v ((0 : Fin 8) - 1))
      (fun w ↦ if isEvenV w then
        signV w * cycSign (armV w) (armV (L.v 4)) *
          cycSign (armV (L.v 2)) (armV (L.v 6))
      else 0),
      cap0_sumB_zero, mul_zero]

/-- Cap sum of `haagerupLoopA` and `haagerupLoopB` at position `1`. -/
private lemma haagerupLoopAB_cap_one (L : Loop8 haagerupGraph)
    (h : L.v ((1 : Fin 8) - 1) = L.v ((1 : Fin 8) + 1)) :
    (∑ β : haagerupGraph.neighborSet (L.v ((1 : Fin 8) - 1)),
      haagerupLoopA (L.replaceAt 1 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 ∧
    (∑ β : haagerupGraph.neighborSet (L.v ((1 : Fin 8) - 1)),
      haagerupLoopB (L.replaceAt 1 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 := by
  have hu2 : L.v 2 = L.v 0 := h.symm
  let P : ℤ := ∏ j ∈ Finset.univ.erase (1 : Fin 8), signV (L.v j)
  have hprod : ∀ (β : haagerupGraph.neighborSet (L.v ((1 : Fin 8) - 1))),
      ∏ j : Fin 8, signV ((L.replaceAt 1 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)).v j) =
      P * signV β.val := by
    intro β
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Fin 8)), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Finset.mem_erase.mp hj |>.1]
    · simp
  have hne0 : (0 : Fin 8) ≠ 1 := by decide
  have hne2 : (2 : Fin 8) ≠ 1 := by decide
  have hne4 : (4 : Fin 8) ≠ 1 := by decide
  have hne6 : (6 : Fin 8) ≠ 1 := by decide
  have hA : ∀ β : haagerupGraph.neighborSet (L.v ((1 : Fin 8) - 1)),
      haagerupLoopA (L.replaceAt 1 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)) =
      (if isEvenV (L.v 0) then
        P * cycSign (addMod3 (armV (L.v 0)) (armV (L.v 4)))
          (addMod3 (armV (L.v 2)) (armV (L.v 6)))
      else 0) * signV β.val := by
    intro β
    simp only [haagerupLoopA, hprod β, Loop8.replaceAt_v_ne _ _ _ hne0,
      Loop8.replaceAt_v_ne _ _ _ hne2, Loop8.replaceAt_v_ne _ _ _ hne4,
      Loop8.replaceAt_v_ne _ _ _ hne6]
    split_ifs <;> ring
  have hB : ∀ β : haagerupGraph.neighborSet (L.v ((1 : Fin 8) - 1)),
      haagerupLoopB (L.replaceAt 1 β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)) =
      (if isEvenV (L.v 0) then
        P * cycSign (armV (L.v 0)) (armV (L.v 4)) * cycSign (armV (L.v 2)) (armV (L.v 6))
      else 0) * signV β.val := by
    intro β
    simp only [haagerupLoopB, hprod β, Loop8.replaceAt_v_ne _ _ _ hne0,
      Loop8.replaceAt_v_ne _ _ _ hne2, Loop8.replaceAt_v_ne _ _ _ hne4,
      Loop8.replaceAt_v_ne _ _ _ hne6]
    split_ifs <;> ring
  simp_rw [hA, hB, ← Finset.mul_sum]
  by_cases heven : isEvenV (L.v 0) = true
  · by_cases hleaf : L.v 0 = 0 ∨ L.v 0 = 6 ∨ L.v 0 = 9
    · have harm4 : armV (L.v 4) = armV (L.v 0) :=
        dist2_arm_of_leaf (L.v 0) (L.v 3) (L.v 4) hleaf
          (by rw [← hu2]; exact L.adj 2) (L.adj 3)
      have harm6 : armV (L.v 6) = armV (L.v 0) :=
        dist2_arm_of_leaf (L.v 0) (L.v 7) (L.v 6) hleaf
          (L.adj 7).symm (L.adj 6).symm
      simp [heven, hu2, harm4, harm6, cycSign_self]
    · push Not at hleaf
      have hsum0 :
          ∑ β : haagerupGraph.neighborSet (L.v ((1 : Fin 8) - 1)), signV β.val = 0 := by
        rw [sum_haagerup_neighbors]
        exact cap1_nonleaf_sum_zero (L.v 0) heven hleaf.left hleaf.right.left hleaf.right.right
      simp [hsum0]
  · simp [heven]

/-- Shifting a cap position by `+2` corresponds to rotating the loop by `Loop8.rot`. -/
private lemma haagerupLoopAB_cap_add_two {i : Fin 8}
    (hi : ∀ (L : Loop8 haagerupGraph) (h : L.v (i - 1) = L.v (i + 1)),
      (∑ β : haagerupGraph.neighborSet (L.v (i - 1)),
        haagerupLoopA (L.replaceAt i β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 ∧
      (∑ β : haagerupGraph.neighborSet (L.v (i - 1)),
        haagerupLoopB (L.replaceAt i β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0)
    (L : Loop8 haagerupGraph) (h : L.v (i + 2 - 1) = L.v (i + 2 + 1)) :
    (∑ β : haagerupGraph.neighborSet (L.v (i + 2 - 1)),
      haagerupLoopA (L.replaceAt (i + 2) β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 ∧
    (∑ β : haagerupGraph.neighborSet (L.v (i + 2 - 1)),
      haagerupLoopB (L.replaceAt (i + 2) β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 := by
  have h1 : i - 1 + 2 = i + 2 - 1 := by fin_cases i <;> decide
  have h2 : i + 1 + 2 = i + 2 + 1 := by fin_cases i <;> decide
  have hrot_eq : L.rot.v (i - 1) = L.rot.v (i + 1) := by
    simp only [Loop8.rot_v, h1, h2]; exact h
  have hbase : L.rot.v (i - 1) = L.v (i + 2 - 1) := by
    simp only [Loop8.rot_v, h1]
  have hhi := hi L.rot hrot_eq
  let hequiv :
      haagerupGraph.neighborSet (L.v (i + 2 - 1)) ≃ haagerupGraph.neighborSet (L.rot.v (i - 1)) :=
    Equiv.subtypeEquivRight fun w ↦ by rw [hbase]
  have hloop_eq : ∀ (β : haagerupGraph.neighborSet (L.v (i + 2 - 1))),
      (L.replaceAt (i + 2) β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)).rot =
      L.rot.replaceAt i (hequiv β).val
        ((haagerupGraph.mem_neighborSet _ _).mp (hequiv β).property)
        (by rw [← hrot_eq]; exact ((haagerupGraph.mem_neighborSet _ _).mp (hequiv β).property).symm)
      := by
    intro β
    ext j
    simp only [Loop8.rot_v]
    by_cases hj : j = i
    · subst hj
      simp only [Loop8.replaceAt_v_self, hequiv]
      rfl
    · have hj2 : j + 2 ≠ i + 2 := fun h' ↦ hj (add_right_cancel h')
      simp only [Loop8.replaceAt_v_ne _ _ _ hj, Loop8.replaceAt_v_ne _ _ _ hj2, Loop8.rot_v]
  have hstep : ∀ (f : Loop8 haagerupGraph → ℤ),
      (∀ M, f M.rot = -f M) →
      (∑ β : haagerupGraph.neighborSet (L.rot.v (i - 1)),
        f (L.rot.replaceAt i β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
          (by rw [← hrot_eq]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) =
        0 →
      (∑ β : haagerupGraph.neighborSet (L.v (i + 2 - 1)),
        f (L.replaceAt (i + 2) β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 := by
    intro f hf h0
    have hneg :
        ∑ β : haagerupGraph.neighborSet (L.v (i + 2 - 1)),
          -f (L.replaceAt (i + 2) β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)) = 0 := by
      calc ∑ β : haagerupGraph.neighborSet (L.v (i + 2 - 1)),
            -f (L.replaceAt (i + 2) β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
              (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))
          = ∑ β : haagerupGraph.neighborSet (L.v (i + 2 - 1)),
              f ((L.replaceAt (i + 2) β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
                (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)).rot)
              := by simp_rw [hf]
        _ = ∑ β : haagerupGraph.neighborSet (L.rot.v (i - 1)),
              f (L.rot.replaceAt i β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
                (by rw [← hrot_eq]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))
              := Fintype.sum_equiv hequiv _ _ fun β ↦ congrArg f (hloop_eq β)
        _ = 0 := h0
    rw [Finset.sum_neg_distrib] at hneg
    linarith
  exact ⟨hstep haagerupLoopA haagerupLoopA_rot hhi.left,
    hstep haagerupLoopB haagerupLoopB_rot hhi.right⟩

/-- All 8 cap sums of `haagerupLoopA` and `haagerupLoopB` vanish identically. -/
private lemma haagerupLoopAB_cap (i : Fin 8) (L : Loop8 haagerupGraph)
    (h : L.v (i - 1) = L.v (i + 1)) :
    (∑ β : haagerupGraph.neighborSet (L.v (i - 1)),
      haagerupLoopA (L.replaceAt i β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 ∧
    (∑ β : haagerupGraph.neighborSet (L.v (i - 1)),
      haagerupLoopB (L.replaceAt i β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm))) = 0 := by
  have h2 := haagerupLoopAB_cap_add_two haagerupLoopAB_cap_zero
  have h3 := haagerupLoopAB_cap_add_two haagerupLoopAB_cap_one
  have h4 := haagerupLoopAB_cap_add_two h2
  have h5 := haagerupLoopAB_cap_add_two h3
  have h6 := haagerupLoopAB_cap_add_two h4
  have h7 := haagerupLoopAB_cap_add_two h5
  fin_cases i
  · exact haagerupLoopAB_cap_zero L h
  · exact haagerupLoopAB_cap_one L h
  · exact h2 L h
  · exact h3 L h
  · exact h4 L h
  · exact h5 L h
  · exact h6 L h
  · exact h7 L h

/-- The Haagerup 4-box `haagerupS E` is lowest weight (all 8 cap maps vanish). -/
theorem haagerupS_lw {δ : ℝ} (E : PositiveEigenvector haagerupGraph δ) :
    (haagerupS E).IsLowestWeight E.dim := by
  refine GPA4.isLowestWeight_of_toLopsided E.pos fun i L h ↦ ?_
  simp_rw [haagerupS_toLopsided, haagerupU, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  have hab := haagerupLoopAB_cap i L h
  have hA :
      (∑ β : haagerupGraph.neighborSet (L.v (i - 1)),
        (haagerupLoopA (L.replaceAt i β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)) : ℂ)) =
        0 := by
    rw [← Int.cast_sum, hab.left, Int.cast_zero]
  have hB :
      (∑ β : haagerupGraph.neighborSet (L.v (i - 1)),
        (haagerupLoopB (L.replaceAt i β.val ((haagerupGraph.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((haagerupGraph.mem_neighborSet _ _).mp β.property).symm)) : ℂ)) =
        0 := by
    rw [← Int.cast_sum, hab.right, Int.cast_zero]
  rw [hA, hB]
  ring

/-- Normalization of `haagerupS` at `(0123P, 0123P)`: `S_{0123P, 0123P} = 1`. -/
theorem haagerupS_0123P {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0) :
    haagerupS (haagerupEigen hq₀ hpoly)
      (Loop8.ofPath4 haagerupGraphBeginsLikeGamma.p0123P
        haagerupGraphBeginsLikeGamma.p0123P) = 1 := by
  set E := haagerupEigen hq₀ hpoly
  set p := haagerupGraphBeginsLikeGamma.p0123P
  set L := Loop8.ofPath4 p p
  have htop := haagerupS_toLopsided E L
  rw [GPA4.toLopsided_ofPath4 E.pos] at htop
  have hp1 : p.v₁ = 1 := rfl
  have hp2 : p.v₂ = 2 := rfl
  have hp3 : p.v₃ = 3 := rfl
  have hA : haagerupLoopA L = 1 := by
    rw [haagerupLoopA_ofPath4 rfl, hp1, hp2, hp3]; decide
  have hB : haagerupLoopB L = 0 := by
    rw [haagerupLoopB_ofPath4 rfl, hp1, hp2, hp3]; decide
  have hU : haagerupU ((q₀ + q₀⁻¹) ^ 2) L = ((3 * ((q₀ + q₀⁻¹) ^ 2 - 1) ^ 3 : ℝ) : ℂ) := by
    simp [haagerupU, hA, hB]
  have ht : ((q₀ + q₀⁻¹) ^ 2) ^ 2 = 5 * (q₀ + q₀⁻¹) ^ 2 - 3 := (haagerup_t_props hq₀ hpoly).left
  have hdim_eq :
      E.dim haagerupGraphBeginsLikeGamma.v0 * E.dim haagerupGraphBeginsLikeGamma.vP *
        Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ *
          (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃)) =
      3 * ((q₀ + q₀⁻¹) ^ 2 - 1) ^ 3 := by
    have hnn : 0 ≤ E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ := by
      have := E.pos p.v₁; have := E.pos p.v₂; have := E.pos p.v₃; positivity
    rw [Real.sqrt_mul_self hnn, hp1, hp2, hp3]
    simp only [E, haagerupEigen_dim, haagerupGraphBeginsLikeGamma, haagerupDim]
    linear_combination (((q₀ + q₀⁻¹) ^ 2 - 1) ^ 2) * ht
  have hcoeff_ne : (((3 * ((q₀ + q₀⁻¹) ^ 2 - 1) ^ 3 : ℝ) : ℂ)) ≠ 0 := by
    have htgt4 : 4 < (q₀ + q₀⁻¹) ^ 2 := (haagerup_t_props hq₀ hpoly).right
    exact Complex.ofReal_ne_zero.mpr (by nlinarith)
  rw [hU] at htop
  have hmul :
      ((3 * ((q₀ + q₀⁻¹) ^ 2 - 1) ^ 3 : ℝ) : ℂ) * haagerupS E L =
      ((3 * ((q₀ + q₀⁻¹) ^ 2 - 1) ^ 3 : ℝ) : ℂ) * 1 := by
    have hsq : E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ * E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ =
        E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ * (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) := by ring
    rw [hsq, hdim_eq] at htop
    simpa [mul_one] using htop
  exact mul_left_cancel₀ hcoeff_ne hmul

end HaagerupBox

end Papers.arxiv_1302_5148
