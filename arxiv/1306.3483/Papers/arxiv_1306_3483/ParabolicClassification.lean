module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelito Camacho Calderón, Adriana Ortiz
   Rodríguez, "On the realization problem of plane real algebraic curves as Hessian curves",
   arXiv:1306.3483, https://arxiv.org/abs/1306.3483. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_1306_3483.CurveTopology
public import Papers.arxiv_1306_3483.SurfaceContact
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Topology.Order.IntermediateValue

/-!
# Reduced 4-Jets, Parabolic Subtypes, and Parabolic-Inflexion Intersections

Classification of parabolic points into generic, special (godron / cusp of Gauss), and degenerate
parabolic points via the reduced 4-jet, affine invariance of reduced 4-jets, algebraic
non-squareness criteria, and Lemma `\label{lem4}` characterizing the intersection of the
parabolic curve with the inflexion curve, formalized under standard Lean axioms.

## Main declarations

1. **Iterated partials and reduced 4-jets**:
   `iterPartialUV`, `expFin2`, `reducedFourJet`, `coeff_reducedFourJet`,
   `coeff_reducedFourJet_eval_mvPolynomial`, `eval_reducedFourJet_eq_sum`,
   `eval_homogeneousComponent_reducedFourJet`, `reducedFourJet_comp_affineEquiv`,
   `isSquare_reducedFourJet_comp_affineEquiv_iff`.
2. **Parabolic subtypes and Lemma `\label{lem4}`**:
   `IsGenericParabolicPointAt`, `IsSpecialParabolicPointAt`, `IsDegenerateParabolicPointAt`,
   `mem_hessianCurve_inter_inflexionCurve_iff`.
3. **Algebraic non-squareness criteria for 4-jets**:
   `not_isSquare_of_coeff_one_two_ne_zero`, `not_isSquare_of_coeff_two_one_ne_zero`.

## Source correspondence

- Preliminaries (`ACC-AOR.tex`): generic, special, and degenerate
  parabolic points and their 4-jet characterization.
- Lemma `\label{lem4}` (`ovalos-exteriores.tex`):
  `mem_hessianCurve_inter_inflexionCurve_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1306_3483

open Filter Function MvPolynomial Set WithLp
open scoped ContDiff Matrix Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Iterated partials and reduced 4-jets -/

private lemma toLp_ne_zero_of_fst {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (toLp 2 ![x, y] : ℝ²) ≠ 0 := fun h ↦
  hx (by simpa using congrArg (fun q : ℝ² ↦ q 0) h)

private lemma toLp_ne_zero_of_snd (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (toLp 2 ![x, y] : ℝ²) ≠ 0 := fun h ↦
  hy (by simpa using congrArg (fun q : ℝ² ↦ q 1) h)

/-- Iterated partial derivative $\partial_x^a \partial_y^b f(p)$ of `f : ℝ² → ℝ` at `p`, applying
`a` times `WaveFront.partialU` to `b` times `WaveFront.partialV`. -/
def iterPartialUV (a b : ℕ) (f : ℝ² → ℝ) : ℝ² → ℝ :=
  WaveFront.partialU^[a] (WaveFront.partialV^[b] f)

/-- Definitional unfolding of `iterPartialUV`. -/
theorem iterPartialUV_def (a b : ℕ) (f : ℝ² → ℝ) :
    iterPartialUV a b f = WaveFront.partialU^[a] (WaveFront.partialV^[b] f) := by rfl

@[simp, grind =] theorem iterPartialUV_zero_zero (f : ℝ² → ℝ) :
    iterPartialUV 0 0 f = f := by rfl

theorem iterPartialUV_succ_left (a b : ℕ) (f : ℝ² → ℝ) :
    iterPartialUV (a + 1) b f = WaveFront.partialU (iterPartialUV a b f) :=
  Function.iterate_succ_apply' WaveFront.partialU a _

theorem iterPartialUV_zero_succ (b : ℕ) (f : ℝ² → ℝ) :
    iterPartialUV 0 (b + 1) f = WaveFront.partialV (iterPartialUV 0 b f) :=
  Function.iterate_succ_apply' WaveFront.partialV b f

/-- Monomial exponent `a • single 0 1 + b • single 1 1` for $X_0^a X_1^b$ in two variables. -/
def expFin2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- Definitional unfolding of `expFin2`. -/
theorem expFin2_def (a b : ℕ) :
    expFin2 a b = Finsupp.single 0 a + Finsupp.single 1 b := by rfl

private lemma expFin2_eq_iff {a₁ b₁ a₂ b₂ : ℕ} :
    expFin2 a₁ b₁ = expFin2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  · simpa [expFin2] using DFunLike.congr_fun h 0
  · simpa [expFin2] using DFunLike.congr_fun h 1

/-- The **reduced 4-jet** (Taylor polynomial of degrees $2, 3, 4$ centered at `p`, omitting constant
and linear terms) of `f : ℝ² → ℝ` at `p`, as an element of `MvPolynomial (Fin 2) ℝ`. -/
def reducedFourJet (f : ℝ² → ℝ) (p : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.Icc 2 4, ∑ a ∈ Finset.range (k + 1),
    monomial (expFin2 a (k - a))
      (iterPartialUV a (k - a) f p / ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ))

/-- Definitional unfolding of `reducedFourJet`. -/
theorem reducedFourJet_def (f : ℝ² → ℝ) (p : ℝ²) :
    reducedFourJet f p =
      ∑ k ∈ Finset.Icc 2 4, ∑ a ∈ Finset.range (k + 1),
        monomial (expFin2 a (k - a))
          (iterPartialUV a (k - a) f p /
            ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ)) := by rfl

/-- Coefficient of $X_0^{s_0} X_1^{s_1}$ in `reducedFourJet f p`. -/
theorem coeff_reducedFourJet (f : ℝ² → ℝ) (p : ℝ²) (s : Fin 2 →₀ ℕ) :
    (reducedFourJet f p).coeff s =
      if 2 ≤ s 0 + s 1 ∧ s 0 + s 1 ≤ 4 then
        iterPartialUV (s 0) (s 1) f p /
          ((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℝ)
      else 0 := by
  have hs_eq : expFin2 (s 0) (s 1) = s := by
    ext i; fin_cases i <;> simp [expFin2]
  rw [reducedFourJet_def, coeff_sum]
  simp_rw [coeff_sum, coeff_monomial]
  split_ifs with hdeg
  · rw [Finset.sum_eq_single (s 0 + s 1)]
    · rw [Finset.sum_eq_single (s 0)]
      · have hsub : s 0 + s 1 - s 0 = s 1 := Nat.add_sub_cancel_left _ _
        simp [hsub, hs_eq]
      · intro a _ hne
        split_ifs with heq
        · rw [← hs_eq, expFin2_eq_iff] at heq
          exact False.elim (hne heq.1)
        · rfl
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · intro k _ hne
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      split_ifs with heq
      · rw [← hs_eq, expFin2_eq_iff] at heq
        have hle : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        omega
      · rfl
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr hdeg))
  · refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun a ha ↦ ?_
    split_ifs with heq
    · rw [← hs_eq, expFin2_eq_iff] at heq
      have hk_mem := Finset.mem_Icc.mp hk
      have hle : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      exact False.elim (hdeg ⟨by omega, by omega⟩)
    · rfl

private lemma differentiableAt_eval_mvPoly (S : MvPolynomial (Fin 2) ℝ) (q : ℝ²) :
    DifferentiableAt ℝ (fun y : ℝ² ↦ MvPolynomial.eval y.ofLp S) q := by
  induction S using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiableAt_const c
  | add S₁ S₂ h₁ h₂ =>
    have hsum : (fun y : ℝ² ↦ MvPolynomial.eval y.ofLp (S₁ + S₂)) =
        fun y : ℝ² ↦ MvPolynomial.eval y.ofLp S₁ + MvPolynomial.eval y.ofLp S₂ := by
      funext y; simp
    rw [hsum]; exact h₁.add h₂
  | mul_X S₁ i h₁ =>
    let pr : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
    have hmul : (fun y : ℝ² ↦ MvPolynomial.eval y.ofLp (S₁ * X i)) =
        fun y : ℝ² ↦ MvPolynomial.eval y.ofLp S₁ * pr y := by
      funext y; simp [pr]
    rw [hmul]; exact h₁.mul pr.differentiableAt

private lemma fderiv_eval_mvPoly_single (j : Fin 2) (Q : MvPolynomial (Fin 2) ℝ) :
    (fun q : ℝ² ↦ fderiv ℝ (fun y : ℝ² ↦ MvPolynomial.eval y.ofLp Q) q
        (EuclideanSpace.single j 1)) =
      fun q : ℝ² ↦ MvPolynomial.eval (q : Fin 2 → ℝ) (pderiv j Q) := by
  funext q
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P R hP hR =>
    have hsum : (fun y : ℝ² ↦ MvPolynomial.eval y.ofLp (P + R)) =
        (fun y : ℝ² ↦ MvPolynomial.eval y.ofLp P) +
          fun y : ℝ² ↦ MvPolynomial.eval y.ofLp R := by
      funext y; simp
    rw [hsum, ((differentiableAt_eval_mvPoly P q).hasFDerivAt.add
      (differentiableAt_eval_mvPoly R q).hasFDerivAt).fderiv]
    simp [hP, hR]
  | mul_X P i hP =>
    let pr : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
    have hmul : (fun y : ℝ² ↦ MvPolynomial.eval y.ofLp (P * X i)) =
        fun y : ℝ² ↦ MvPolynomial.eval y.ofLp P * pr y := by
      funext y; simp [pr]
    rw [hmul, ((differentiableAt_eval_mvPoly P q).hasFDerivAt.fun_mul pr.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hP, Derivation.leibniz,
      pderiv_X, map_add, map_mul]
    fin_cases i <;> fin_cases j <;> simp [pr, mul_comm]

private lemma iterPartialUV_eval_mvPoly (a b : ℕ) (Q : MvPolynomial (Fin 2) ℝ) :
    iterPartialUV a b (fun q : ℝ² ↦ MvPolynomial.eval (q : Fin 2 → ℝ) Q) =
      fun q : ℝ² ↦ MvPolynomial.eval (q : Fin 2 → ℝ) ((pderiv 0)^[a] ((pderiv 1)^[b] Q)) := by
  have hb : ∀ m : ℕ, WaveFront.partialV^[m] (fun q : ℝ² ↦ MvPolynomial.eval (q : Fin 2 → ℝ) Q) =
      fun q : ℝ² ↦ MvPolynomial.eval (q : Fin 2 → ℝ) ((pderiv 1)^[m] Q) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact fderiv_eval_mvPoly_single 1 _
  rw [iterPartialUV_def, hb b]
  generalize (pderiv 1)^[b] Q = R
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact fderiv_eval_mvPoly_single 0 _

private lemma coeff_iterate_pderiv (i : Fin 2) (k : ℕ) (Q : MvPolynomial (Fin 2) ℝ)
    (m : Fin 2 →₀ ℕ) :
    (((pderiv i)^[k] Q).coeff m) =
      Q.coeff (m + Finsupp.single i k) *
        ((Nat.factorial (m i + k) / Nat.factorial (m i) : ℕ) : ℝ) := by
  induction k generalizing m with
  | zero => simp [Nat.div_self (Nat.factorial_pos _)]
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih]
    have hadd : m + Finsupp.single i 1 + Finsupp.single i k = m + Finsupp.single i (k + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 k]
    have hmi : ((m + Finsupp.single i 1 : Fin 2 →₀ ℕ) i) = m i + 1 := by simp
    rw [hadd, hmi, show m i + 1 + k = m i + (k + 1) by omega]
    have hdvd1 : Nat.factorial (m i + 1) ∣ Nat.factorial (m i + (k + 1)) :=
      Nat.factorial_dvd_factorial (by omega)
    have hdvd0 : Nat.factorial (m i) ∣ Nat.factorial (m i + 1) :=
      Nat.factorial_dvd_factorial (by omega)
    have hnat : Nat.factorial (m i + (k + 1)) / Nat.factorial (m i + 1) * (m i + 1) =
        Nat.factorial (m i + (k + 1)) / Nat.factorial (m i) := by
      have hpos0 : 0 < Nat.factorial (m i) := Nat.factorial_pos _
      apply Nat.eq_of_mul_eq_mul_right hpos0
      rw [Nat.div_mul_cancel (dvd_trans hdvd0 hdvd1), mul_assoc,
        show (m i + 1) * Nat.factorial (m i) = Nat.factorial (m i + 1) from
          (Nat.factorial_succ (m i)).symm,
        Nat.div_mul_cancel hdvd1]
    have hcast : ((Nat.factorial (m i + (k + 1)) / Nat.factorial (m i + 1) : ℕ) : ℝ) *
        ((m i : ℝ) + 1) =
        ((Nat.factorial (m i + (k + 1)) / Nat.factorial (m i) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [mul_assoc, hcast]

/-- For a polynomial function `q ↦ MvPolynomial.eval q Q` at the origin `0 : ℝ²`, `reducedFourJet`
extracts the exact degree-$2, 3, 4$ monomials of `Q`. -/
theorem coeff_reducedFourJet_eval_mvPolynomial (Q : MvPolynomial (Fin 2) ℝ) (s : Fin 2 →₀ ℕ) :
    (reducedFourJet (fun q : ℝ² ↦ MvPolynomial.eval (q : Fin 2 → ℝ) Q) 0).coeff s =
      if 2 ≤ s 0 + s 1 ∧ s 0 + s 1 ≤ 4 then Q.coeff s else 0 := by
  rw [coeff_reducedFourJet]
  split_ifs with hdeg
  · rw [iterPartialUV_eval_mvPoly]
    dsimp only
    have hev0 : MvPolynomial.eval ((0 : ℝ²) : Fin 2 → ℝ) ((pderiv 0)^[s 0] ((pderiv 1)^[s 1] Q)) =
        ((pderiv 0)^[s 0] ((pderiv 1)^[s 1] Q)).coeff 0 := by
      change MvPolynomial.eval (0 : Fin 2 → ℝ) _ = _
      rw [eval_zero]; rfl
    rw [hev0, coeff_iterate_pderiv, coeff_iterate_pderiv]
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.factorial_zero, Nat.div_one]
    have h01 : (Finsupp.single (0 : Fin 2) (s 0)) 1 = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    have hsum_s : Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single (1 : Fin 2) (s 1) = s := by
      ext i; fin_cases i <;> simp
    rw [hsum_s, h01]
    simp only [zero_add, Nat.factorial_zero, Nat.div_one]
    have hne : ((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    push_cast at hne ⊢
    field_simp [hne]
  · rfl

private lemma prod_expFin2 (a b : ℕ) (q : ℝ²) :
    (expFin2 a b).prod (fun i e ↦ q i ^ e) = q 0 ^ a * q 1 ^ b := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp [expFin2]

/-- Evaluating `reducedFourJet f p` at `q : Fin 2 → ℝ` gives the Taylor sum of orders `2, 3, 4`. -/
theorem eval_reducedFourJet_eq_sum (f : ℝ² → ℝ) (p q : ℝ²) :
    MvPolynomial.eval (q : Fin 2 → ℝ) (reducedFourJet f p) =
      ∑ k ∈ Finset.Icc 2 4, ∑ a ∈ Finset.range (k + 1),
        iterPartialUV a (k - a) f p /
          ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ) *
          q 0 ^ a * q 1 ^ (k - a) := by
  rw [reducedFourJet_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [eval_monomial, prod_expFin2]
  ring

private lemma fderiv_apply_eq_sum_fin2 (g : ℝ² → ℝ) (p v : ℝ²) :
    fderiv ℝ g p v = ∑ i : Fin 2, v i * fderiv ℝ g p (EuclideanSpace.single i 1) := by
  rw [WaveFront.fderiv_eq_partialU_add_partialV, Fin.sum_univ_two]
  rfl

private lemma fin2_eq_zero_or_one (u : Fin 2) : u = 0 ∨ u = 1 := by
  fin_cases u <;> simp

private lemma iteratedFDeriv_eq_sum_iterPartialUV :
    ∀ (k : ℕ) {f : ℝ² → ℝ} {p : ℝ²}, ContDiffAt ℝ k f p → ∀ (m : Fin k → ℝ²),
      iteratedFDeriv ℝ k f p m =
        ∑ idx : Fin k → Fin 2, (∏ r : Fin k, m r (idx r)) *
          iterPartialUV (Finset.univ.filter (fun r ↦ idx r = 0)).card
            (Finset.univ.filter (fun r ↦ idx r = 1)).card f p
  | 0, f, p, _, m => by
    simp
  | k + 1, f, p, hf, m => by
    have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) p :=
      hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ²) ℝ (Fin.tail m)
    have hcomp : HasFDerivAt (fun z ↦ iteratedFDeriv ℝ k f z (Fin.tail m))
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ k f) p)) p :=
      ev.hasFDerivAt.comp p h1.hasFDerivAt
    have hlhs : iteratedFDeriv ℝ (k + 1) f p m =
        fderiv ℝ (fun z ↦ iteratedFDeriv ℝ k f z (Fin.tail m)) p (m 0) := by
      rw [iteratedFDeriv_succ_apply_left, hcomp.fderiv]
      rfl
    have hev_nhds : (fun z ↦ iteratedFDeriv ℝ k f z (Fin.tail m)) =ᶠ[𝓝 p]
        fun z ↦ ∑ idx : Fin k → Fin 2, (∏ r : Fin k, Fin.tail m r (idx r)) *
          iterPartialUV (Finset.univ.filter (fun r ↦ idx r = 0)).card
            (Finset.univ.filter (fun r ↦ idx r = 1)).card f z := by
      have hck : ContDiffAt ℝ k f p := hf.of_le (by exact_mod_cast Nat.le_succ k)
      rcases eq_or_ne k 0 with rfl | hk0
      · filter_upwards [hck.eventually (by simp)] with z hz
        exact iteratedFDeriv_eq_sum_iterPartialUV 0 hz (Fin.tail m)
      · filter_upwards [hck.eventually (by simp)] with z hz
        exact iteratedFDeriv_eq_sum_iterPartialUV k hz (Fin.tail m)
    have h_uv_reg : ∀ {z : ℝ²} (hz : ContDiffAt ℝ (k + 1 : ℕ) f z) (a b : ℕ), a + b ≤ k →
        ContDiffAt ℝ (k + 1 - b - a : ℕ) (iterPartialUV a b f) z := by
      intro z hz a b hab
      have h_v : ∀ j ≤ b, ContDiffAt ℝ (k + 1 - j : ℕ) (WaveFront.partialV^[j] f) z := by
        intro j hj
        induction j with
        | zero => simpa using hz
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact (ih (by omega)).partialV (m := (k + 1 - (j + 1) : ℕ))
            (by exact_mod_cast (show k + 1 - (j + 1) + 1 ≤ k + 1 - j by omega))
      have h_u : ∀ i ≤ a, ContDiffAt ℝ (k + 1 - b - i : ℕ)
          (WaveFront.partialU^[i] (WaveFront.partialV^[b] f)) z := by
        intro i hi
        induction i with
        | zero => simpa using h_v b le_rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          exact (ih (by omega)).partialU (m := (k + 1 - b - (i + 1) : ℕ))
            (by exact_mod_cast (show k + 1 - b - (i + 1) + 1 ≤ k + 1 - b - i by omega))
      exact h_u a le_rfl
    have hcard01_le : ∀ idx : Fin k → Fin 2,
        (Finset.univ.filter (fun r ↦ idx r = 0)).card +
          (Finset.univ.filter (fun r ↦ idx r = 1)).card ≤ k := by
      intro idx
      have hdisj : Disjoint (Finset.univ.filter (fun r : Fin k ↦ idx r = 0))
          (Finset.univ.filter (fun r : Fin k ↦ idx r = 1)) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
      calc _ = (Finset.univ.filter (fun r ↦ idx r = 0) ∪
            Finset.univ.filter (fun r ↦ idx r = 1)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = k := Finset.card_fin k
    have hterm_diff : ∀ idx : Fin k → Fin 2,
        DifferentiableAt ℝ (iterPartialUV (Finset.univ.filter (fun r ↦ idx r = 0)).card
          (Finset.univ.filter (fun r ↦ idx r = 1)).card f) p := fun idx ↦
      (h_uv_reg hf _ _ (hcard01_le idx)).differentiableAt
        (by exact_mod_cast (show k + 1 - _ - _ ≠ 0 by have := hcard01_le idx; omega))
    have hfderiv_sum : ∀ j : Fin 2,
        fderiv ℝ (fun z ↦ ∑ idx : Fin k → Fin 2, (∏ r : Fin k, Fin.tail m r (idx r)) *
          iterPartialUV (Finset.univ.filter (fun r ↦ idx r = 0)).card
            (Finset.univ.filter (fun r ↦ idx r = 1)).card f z) p (EuclideanSpace.single j 1) =
        ∑ idx : Fin k → Fin 2, (∏ r : Fin k, Fin.tail m r (idx r)) *
          fderiv ℝ (iterPartialUV (Finset.univ.filter (fun r ↦ idx r = 0)).card
            (Finset.univ.filter (fun r ↦ idx r = 1)).card f) p (EuclideanSpace.single j 1) := by
      intro j
      have hhas : HasFDerivAt
          (fun z ↦ ∑ idx ∈ (Finset.univ : Finset (Fin k → Fin 2)),
            (∏ r : Fin k, Fin.tail m r (idx r)) *
              iterPartialUV (Finset.univ.filter (fun r ↦ idx r = 0)).card
                (Finset.univ.filter (fun r ↦ idx r = 1)).card f z)
          (∑ idx ∈ (Finset.univ : Finset (Fin k → Fin 2)),
            (∏ r : Fin k, Fin.tail m r (idx r)) •
              fderiv ℝ (iterPartialUV (Finset.univ.filter (fun r ↦ idx r = 0)).card
                (Finset.univ.filter (fun r ↦ idx r = 1)).card f) p) p :=
        HasFDerivAt.fun_sum fun idx _ ↦
          (hterm_diff idx).hasFDerivAt.const_mul (∏ r : Fin k, Fin.tail m r (idx r))
      rw [hhas.fderiv]
      simp [smul_eq_mul]
    have hcomm_uv : ∀ {z : ℝ²} (hz : ContDiffAt ℝ (k + 1 : ℕ) f z) (a b : ℕ), a + b ≤ k →
        WaveFront.partialV (iterPartialUV a b f) z = iterPartialUV a (b + 1) f z := by
      intro z hz a b hab
      induction a generalizing z with
      | zero => rw [iterPartialUV_zero_succ]
      | succ a iha =>
        have hc2 : ContDiffAt ℝ 2 (iterPartialUV a b f) z :=
          (h_uv_reg hz a b (by omega)).of_le
            (by exact_mod_cast (show 2 ≤ k + 1 - b - a by omega))
        rw [iterPartialUV_succ_left, ← WaveFront.partialU_partialV_eq_partialV_partialU hc2,
          iterPartialUV_succ_left]
        have hev : WaveFront.partialV (iterPartialUV a b f) =ᶠ[𝓝 z] iterPartialUV a (b + 1) f := by
          filter_upwards [hz.eventually (by simp)] with w hw
          exact iha hw (by omega)
        exact DFunLike.congr_fun hev.fderiv_eq (EuclideanSpace.single 0 1)
    rw [hlhs, hev_nhds.fderiv_eq, fderiv_apply_eq_sum_fin2]
    simp_rw [hfderiv_sum, Finset.mul_sum]
    let term : Fin 2 × (Fin k → Fin 2) → ℝ := fun p_idx ↦
      m 0 p_idx.1 * ((∏ r : Fin k, Fin.tail m r (p_idx.2 r)) *
        fderiv ℝ (iterPartialUV (Finset.univ.filter (fun r ↦ p_idx.2 r = 0)).card
          (Finset.univ.filter (fun r ↦ p_idx.2 r = 1)).card f) p
          (EuclideanSpace.single p_idx.1 1))
    change (∑ j : Fin 2, ∑ idx : Fin k → Fin 2, term (j, idx)) = _
    rw [← Fintype.sum_prod_type term, ← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 2)).sum_comp]
    refine Finset.sum_congr rfl fun ⟨j, idx⟩ _ ↦ ?_
    set a := (Finset.univ.filter (fun r : Fin k ↦ idx r = 0)).card
    set b := (Finset.univ.filter (fun r : Fin k ↦ idx r = 1)).card
    let cidx : Fin (k + 1) → Fin 2 := Fin.cons j idx
    have hprod : m 0 j * ∏ r : Fin k, Fin.tail m r (idx r) = ∏ r : Fin (k + 1), m r (cidx r) := by
      rw [Fin.prod_univ_succ]; rfl
    have hcard_eq : ∀ val : Fin 2,
        (Finset.univ.filter (fun r : Fin (k + 1) ↦ cidx r = val)).card =
          (if j = val then 1 else 0) +
            (Finset.univ.filter (fun r : Fin k ↦ idx r = val)).card := by
      intro val; rw [Fin.card_filter_univ_succ]
      simp only [cidx, Fin.cons_zero, Fin.cons_succ]; split_ifs <;> omega
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · change m 0 0 * ((∏ r : Fin k, Fin.tail m r (idx r)) *
          WaveFront.partialU (iterPartialUV a b f) p) =
        (∏ r : Fin (k + 1), m r (cidx r)) * _
      rw [← mul_assoc, hprod, ← iterPartialUV_succ_left]
      have hc0 := hcard_eq 0
      have hc1 := hcard_eq 1
      change (∏ r : Fin (k + 1), m r (cidx r)) * iterPartialUV (a + 1) b f p =
        (∏ r : Fin (k + 1), m r (cidx r)) *
          iterPartialUV (Finset.univ.filter (fun r : Fin (k + 1) ↦ cidx r = 0)).card
            (Finset.univ.filter (fun r : Fin (k + 1) ↦ cidx r = 1)).card f p
      rw [hc0, hc1]; simp [a, b, add_comm 1 a]
    · change m 0 1 * ((∏ r : Fin k, Fin.tail m r (idx r)) *
          WaveFront.partialV (iterPartialUV a b f) p) =
        (∏ r : Fin (k + 1), m r (cidx r)) * _
      rw [← mul_assoc, hprod, hcomm_uv hf a b (hcard01_le idx)]
      have hc0 := hcard_eq 0
      have hc1 := hcard_eq 1
      change (∏ r : Fin (k + 1), m r (cidx r)) * iterPartialUV a (b + 1) f p =
        (∏ r : Fin (k + 1), m r (cidx r)) *
          iterPartialUV (Finset.univ.filter (fun r : Fin (k + 1) ↦ cidx r = 0)).card
            (Finset.univ.filter (fun r : Fin (k + 1) ↦ cidx r = 1)).card f p
      rw [hc0, hc1]; simp [a, b, add_comm 1 b]

private lemma iteratedFDeriv_const_eq_sum_binomial {k : ℕ} {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ k f p) (q : ℝ²) :
    iteratedFDeriv ℝ k f p (fun _ ↦ q) =
      ∑ a ∈ Finset.range (k + 1),
        (Nat.choose k a : ℝ) * iterPartialUV a (k - a) f p * q 0 ^ a * q 1 ^ (k - a) := by
  rw [iteratedFDeriv_eq_sum_iterPartialUV k hf]
  have hpart : ∀ idx : Fin k → Fin 2,
      (Finset.univ.filter (fun r ↦ idx r = 1)).card =
        k - (Finset.univ.filter (fun r ↦ idx r = 0)).card := by
    intro idx
    have hcomp : Finset.univ.filter (fun r : Fin k ↦ idx r = 1) =
        (Finset.univ.filter (fun r : Fin k ↦ idx r = 0))ᶜ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      rcases fin2_eq_zero_or_one (idx r) with h | h <;> simp [h]
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
  have hprod : ∀ idx : Fin k → Fin 2,
      (∏ r : Fin k, q (idx r)) =
        q 0 ^ (Finset.univ.filter (fun r ↦ idx r = 0)).card *
          q 1 ^ (k - (Finset.univ.filter (fun r ↦ idx r = 0)).card) := by
    intro idx
    rw [← hpart idx, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r ↦ idx r = 0)]
    congr 1
    · rw [Finset.prod_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]), Finset.prod_const]
    · have h1 : Finset.univ.filter (fun r : Fin k ↦ ¬idx r = 0) =
          Finset.univ.filter (fun r : Fin k ↦ idx r = 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases fin2_eq_zero_or_one (idx r) with h | h <;> simp [h]
      rw [h1, Finset.prod_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]),
        Finset.prod_const]
  simp_rw [hpart, hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun idx : Fin k → Fin 2 ↦
    (Finset.univ.filter (fun r ↦ idx r = 0)).card) (t := Finset.range (k + 1))
    (fun idx _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun r : Fin k ↦ idx r = 0)))))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_congr rfl (fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]), Finset.sum_const,
    nsmul_eq_mul]
  have hcard_fiber : (Finset.univ.filter (fun idx : Fin k → Fin 2 ↦
      (Finset.univ.filter (fun r ↦ idx r = 0)).card = a)).card = Nat.choose k a := by
    let e : (Fin k → Fin 2) ≃ Finset (Fin k) :=
      { toFun := fun idx ↦ Finset.univ.filter (fun r ↦ idx r = 0)
        invFun := fun s r ↦ if r ∈ s then 0 else 1
        left_inv := fun idx ↦ by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases fin2_eq_zero_or_one (idx r) with h | h <;> simp [h]
        right_inv := fun s ↦ by ext r; simp }
    have hchoose :
        Nat.choose k a = (Finset.powersetCard a (Finset.univ : Finset (Fin k))).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hchoose]
    refine Finset.card_bij (fun idx _ ↦ e idx) (fun idx hidx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun s hs ↦ ⟨e.symm s, ?_, e.apply_symm_apply s⟩)
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hidx).2⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by
        change (e (e.symm s)).card = a
        rw [e.apply_symm_apply, (Finset.mem_powersetCard.mp hs).2]⟩
  rw [hcard_fiber]; ring

private lemma one_div_factorial_mul_choose (k a : ℕ) (ha : a ≤ k) :
    (k.factorial : ℝ)⁻¹ * (Nat.choose k a : ℝ) =
      ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ)⁻¹ := by
  have hchoose : Nat.choose k a * (Nat.factorial a * Nat.factorial (k - a)) = Nat.factorial k := by
    rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial ha]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hab_ne : ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero (k - a))
  have hcast : (Nat.choose k a : ℝ) * ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast hchoose
  field_simp [hk_ne, hab_ne]
  linarith

private lemma degree_fin2 (s : Fin 2 →₀ ℕ) : s.degree = s 0 + s 1 := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp

private lemma degree_expFin2 (a b : ℕ) : (expFin2 a b).degree = a + b := by
  rw [degree_fin2]
  simp [expFin2]

/-- Homogeneous degree-`k` component ($2 \le k \le 4$) of `reducedFourJet f p` evaluated at `q`
equals `(k!)⁻¹ • iteratedFDeriv ℝ k f p (fun _ ↦ q)`. -/
theorem eval_homogeneousComponent_reducedFourJet {f : ℝ² → ℝ} {p : ℝ²} {k : ℕ}
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hf : ContDiffAt ℝ k f p) (q : ℝ²) :
    MvPolynomial.eval (q : Fin 2 → ℝ) (homogeneousComponent k (reducedFourJet f p)) =
      (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f p (fun _ ↦ q) := by
  have hhom : homogeneousComponent k (reducedFourJet f p) =
      ∑ a ∈ Finset.range (k + 1),
        monomial (expFin2 a (k - a))
          (iterPartialUV a (k - a) f p /
            ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ)) := by
    ext s
    rw [coeff_homogeneousComponent, coeff_sum]
    simp_rw [coeff_monomial]
    by_cases hds : s.degree = k
    · simp only [hds, ↓reduceIte]
      rw [coeff_reducedFourJet]
      have hdeg_s : s.degree = s 0 + s 1 := degree_fin2 s
      have hs_eq : expFin2 (s 0) (s 1) = s := by ext i; fin_cases i <;> simp [expFin2]
      have hk_s : s 0 + s 1 = k := hdeg_s.symm.trans hds
      have hrange : 2 ≤ s 0 + s 1 ∧ s 0 + s 1 ≤ 4 := ⟨by omega, by omega⟩
      simp only [hrange, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (s 0)]
      · have hsub : k - s 0 = s 1 := by omega
        simp [hsub, hs_eq]
      · intro a _ hne
        split_ifs with heq
        · rw [← hs_eq, expFin2_eq_iff] at heq
          exact False.elim (hne heq.1)
        · rfl
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · simp only [hds, ↓reduceIte]
      refine (Finset.sum_eq_zero fun a ha ↦ ?_).symm
      split_ifs with heq
      · subst heq
        have hle : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        rw [degree_expFin2, Nat.add_sub_of_le hle] at hds
        exact False.elim (hds rfl)
      · rfl
  rw [hhom, map_sum, iteratedFDeriv_const_eq_sum_binomial hf q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hle : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  rw [eval_monomial, prod_expFin2]
  have hfac := one_div_factorial_mul_choose k a hle
  calc iterPartialUV a (k - a) f p / ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ) *
        (q 0 ^ a * q 1 ^ (k - a))
      = ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ)⁻¹ *
          iterPartialUV a (k - a) f p * q 0 ^ a * q 1 ^ (k - a) := by ring
    _ = (k.factorial : ℝ)⁻¹ * (Nat.choose k a : ℝ) *
          iterPartialUV a (k - a) f p * q 0 ^ a * q 1 ^ (k - a) := by rw [← hfac]
    _ = (k.factorial : ℝ)⁻¹ * ((Nat.choose k a : ℝ) *
          iterPartialUV a (k - a) f p * q 0 ^ a * q 1 ^ (k - a)) := by ring

private lemma mvPoly_eq_of_eval_eq {P Q : MvPolynomial (Fin 2) ℝ}
    (h : ∀ q : ℝ², MvPolynomial.eval (q : Fin 2 → ℝ) P =
      MvPolynomial.eval (q : Fin 2 → ℝ) Q) : P = Q := by
  have hd : ∀ m : Fin 2 →₀ ℕ,
      ((pderiv 0)^[m 0] ((pderiv 1)^[m 1] P)).coeff 0 =
        ((pderiv 0)^[m 0] ((pderiv 1)^[m 1] Q)).coeff 0 := by
    intro m
    have hfun : (fun q : ℝ² ↦ MvPolynomial.eval (q : Fin 2 → ℝ) P) =
        fun q : ℝ² ↦ MvPolynomial.eval (q : Fin 2 → ℝ) Q := funext h
    have hit := congrArg (fun g ↦ iterPartialUV (m 0) (m 1) g 0) hfun
    rw [iterPartialUV_eval_mvPoly, iterPartialUV_eval_mvPoly] at hit
    change MvPolynomial.eval (0 : Fin 2 → ℝ) _ = MvPolynomial.eval (0 : Fin 2 → ℝ) _ at hit
    rw [eval_zero] at hit
    rwa [constantCoeff_eq, constantCoeff_eq] at hit
  ext m
  have hm := hd m
  rw [coeff_iterate_pderiv, coeff_iterate_pderiv, coeff_iterate_pderiv, coeff_iterate_pderiv] at hm
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.factorial_zero, Nat.div_one] at hm
  have h01 : (Finsupp.single (0 : Fin 2) (m 0)) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have hsum_m : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) = m := by
    ext i; fin_cases i <;> simp
  rw [hsum_m, h01] at hm
  simp only [zero_add, Nat.factorial_zero, Nat.div_one] at hm
  have hne : ((Nat.factorial (m 0) : ℝ) * (Nat.factorial (m 1) : ℝ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
      (by exact_mod_cast Nat.factorial_ne_zero _)
  exact mul_right_cancel₀ hne (by linarith)

/-- Under a planar affine equivalence `T`, the reduced 4-jet of `f ∘ T` at `p` equals the linear
change of variables `linearSubst M` applied to `reducedFourJet f (T p)`. -/
theorem reducedFourJet_comp_affineEquiv {f : ℝ² → ℝ} (hf : ContDiff ℝ 4 f)
    (T : ℝ² ≃ᵃ[ℝ] ℝ²) (p : ℝ²) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let M := LinearMap.toMatrix b b T.linear.toLinearMap
    reducedFourJet (fun q ↦ f (T q)) p = linearSubst M (reducedFourJet f (T p)) := by
  intro b M
  apply mvPoly_eq_of_eval_eq
  intro q
  have hlin_eval : (M *ᵥ q.ofLp) = (T.linear q).ofLp := by
    have hq : q = q 0 • EuclideanSpace.single 0 1 + q 1 • EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp
    ext i
    conv_rhs => rw [hq, map_add, map_smul, map_smul]
    simp [M, b, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply,
      EuclideanSpace.basisFun_apply, Fin.sum_univ_two, mul_comm, smul_eq_mul]
  have heval_rhs : MvPolynomial.eval (q : Fin 2 → ℝ) (linearSubst M (reducedFourJet f (T p))) =
      MvPolynomial.eval ((T.linear q : ℝ²) : Fin 2 → ℝ) (reducedFourJet f (T p)) := by
    rw [eval_linearSubst, hlin_eval]
  have hsum_deg : ∀ R : MvPolynomial (Fin 2) ℝ, (∀ s ∈ R.support, 2 ≤ s.degree ∧ s.degree ≤ 4) →
      R = ∑ k ∈ Finset.Icc 2 4, homogeneousComponent k R := by
    intro R hsupp
    ext s
    rw [coeff_sum]
    by_cases hs : s ∈ R.support
    · obtain ⟨h2, h4⟩ := hsupp s hs
      rw [Finset.sum_eq_single s.degree]
      · simp [coeff_homogeneousComponent]
      · intro k _ hne; simp [coeff_homogeneousComponent, Ne.symm hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨h2, h4⟩))
    · rw [notMem_support_iff.mp hs]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      simp [coeff_homogeneousComponent, notMem_support_iff.mp hs]
  have hsupp_jet : ∀ (g : ℝ² → ℝ) (r : ℝ²),
      ∀ s ∈ (reducedFourJet g r).support, 2 ≤ s.degree ∧ s.degree ≤ 4 := by
    intro g r s hs
    have hc := mem_support_iff.mp hs
    rw [coeff_reducedFourJet] at hc
    split_ifs at hc with hdeg
    · have hds : s.degree = s 0 + s 1 := degree_fin2 s
      omega
    · exact False.elim (hc rfl)
  rw [heval_rhs, hsum_deg (reducedFourJet (fun q ↦ f (T q)) p) (hsupp_jet _ _),
    hsum_deg (reducedFourJet f (T p)) (hsupp_jet _ _), map_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk2, hk4⟩ := Finset.mem_Icc.mp hk
  have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast hk4)
  have hgk : ContDiff ℝ k (fun r ↦ f (T r)) := hfk.comp (contDiff_affineEquiv T)
  rw [eval_homogeneousComponent_reducedFourJet hk2 hk4 hgk.contDiffAt q,
    eval_homogeneousComponent_reducedFourJet hk2 hk4 hfk.contDiffAt (T.linear q)]
  congr 1
  let L : ℝ² →L[ℝ] ℝ² := T.linear.toContinuousLinearMap
  have hT_eq : (fun r : ℝ² ↦ f (T r)) = (fun z ↦ f (z + T 0)) ∘ L := by
    funext r; exact congrArg f (affineMap_apply_eq_linear_add T.toAffineMap r)
  have hshift : ContDiff ℝ k (fun z ↦ f (z + T 0)) := hfk.comp (contDiff_id.add contDiff_const)
  rw [hT_eq, L.iteratedFDeriv_comp_right hshift p le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_right k (T 0) (L p)]
  have hTp : L p + T 0 = T p := (affineMap_apply_eq_linear_add T.toAffineMap p).symm
  rw [hTp]; rfl

/-- Squareness of `reducedFourJet` is preserved by composition with any planar affine equivalence
and nonzero scalar division. -/
theorem isSquare_reducedFourJet_comp_affineEquiv_iff {f : ℝ² → ℝ} (hf : ContDiff ℝ 4 f)
    (T : ℝ² ≃ᵃ[ℝ] ℝ²) {c : ℝ} (hc : c ≠ 0) (p : ℝ²) :
    IsSquare (reducedFourJet (fun q ↦ c * f (T q)) p) ↔
      (0 < c ∧ IsSquare (reducedFourJet f (T p))) ∨
        (c < 0 ∧ IsSquare (-reducedFourJet f (T p))) := by
  have hsmul_fderiv : ∀ (g : ℝ² → ℝ) (q v : ℝ²),
      fderiv ℝ (fun z ↦ c * g z) q v = c * fderiv ℝ g q v := by
    intro g q v
    change fderiv ℝ (c • g) q v = c * fderiv ℝ g q v
    rw [fderiv_const_smul_field]
    rfl
  have hscale_iter : ∀ (a b : ℕ) (r : ℝ²),
      iterPartialUV a b (fun q ↦ c * f (T q)) r = c * iterPartialUV a b (fun q ↦ f (T q)) r := by
    intro a b
    have hv : ∀ m : ℕ, WaveFront.partialV^[m] (fun q ↦ c * f (T q)) =
        fun q ↦ c * WaveFront.partialV^[m] (fun r ↦ f (T r)) q := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        funext q
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        exact hsmul_fderiv _ q _
    intro r
    rw [iterPartialUV_def, iterPartialUV_def, hv b]
    generalize WaveFront.partialV^[b] (fun r ↦ f (T r)) = g
    induction a generalizing r with
    | zero => rfl
    | succ a ih =>
      have hfun : WaveFront.partialU^[a] (fun q ↦ c * g q) =
          fun q ↦ c * WaveFront.partialU^[a] g q := funext ih
      rw [Function.iterate_succ_apply', hfun, Function.iterate_succ_apply']
      exact hsmul_fderiv _ r _
  have hjet_scale : reducedFourJet (fun q ↦ c * f (T q)) p =
      C c * reducedFourJet (fun q ↦ f (T q)) p := by
    ext s
    rw [coeff_C_mul, coeff_reducedFourJet, coeff_reducedFourJet]
    split_ifs with hdeg
    · rw [hscale_iter]; ring
    · simp
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M := LinearMap.toMatrix b b T.linear.toLinearMap
  have hM_unit : IsUnit M.det := by
    rw [LinearMap.det_toMatrix]
    exact T.linear.isUnit_det'
  let eqv : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    AlgEquiv.ofAlgHom (linearSubst M) (linearSubst M⁻¹)
      (algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, ← linearSubst_mul_apply,
          Matrix.nonsing_inv_mul _ hM_unit, linearSubst_one, AlgHom.id_apply])
      (algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, ← linearSubst_mul_apply,
          Matrix.mul_nonsing_inv _ hM_unit, linearSubst_one, AlgHom.id_apply])
  have hsq_eqv : ∀ P : MvPolynomial (Fin 2) ℝ, IsSquare (eqv P) ↔ IsSquare P :=
    fun P ↦ ⟨fun ⟨R, hR⟩ ↦ ⟨eqv.symm R, by rw [← map_mul, ← hR, eqv.symm_apply_apply]⟩,
      fun ⟨R, hR⟩ ↦ ⟨eqv R, by rw [hR, map_mul]⟩⟩
  rw [hjet_scale, reducedFourJet_comp_affineEquiv hf T p]
  have hC_eqv : C c * linearSubst M (reducedFourJet f (T p)) =
      eqv (C c * reducedFourJet f (T p)) := by
    change C c * eqv (reducedFourJet f (T p)) = eqv (C c * reducedFourJet f (T p))
    rw [map_mul, ← algebraMap_eq, AlgEquiv.commutes]
  rw [hC_eqv, hsq_eqv]
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · have hc_pos : 0 < -c := neg_pos.mpr hneg
    have hsq_c : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt hc_pos.le
    constructor
    · rintro ⟨R, hR⟩
      refine Or.inr ⟨hneg, ⟨C (Real.sqrt (-c))⁻¹ * R, ?_⟩⟩
      have hc_inv : C (-c)⁻¹ * (C c * reducedFourJet f (T p)) = -reducedFourJet f (T p) := by
        rw [← mul_assoc, ← C_mul, inv_neg, neg_mul, inv_mul_cancel₀ hc, C_neg, C_1, neg_one_mul]
      rw [← hc_inv, hR]
      have hsq_inv : (C (-c)⁻¹ : MvPolynomial (Fin 2) ℝ) =
          C (Real.sqrt (-c))⁻¹ * C (Real.sqrt (-c))⁻¹ := by
        rw [← C_mul, ← mul_inv, ← sq, hsq_c]
      rw [hsq_inv]; ring
    · rintro (⟨hpos', _⟩ | ⟨_, ⟨R, hR⟩⟩)
      · linarith
      · refine ⟨C (Real.sqrt (-c)) * R, ?_⟩
        have h1 : C c * reducedFourJet f (T p) = C (-c) * (-reducedFourJet f (T p)) := by
          rw [C_neg, neg_mul_neg]
        have hsc : (C (-c) : MvPolynomial (Fin 2) ℝ) =
            C (Real.sqrt (-c)) * C (Real.sqrt (-c)) := by
          rw [← C_mul, ← sq, hsq_c]
        rw [h1, hR, hsc]; ring
  · exact False.elim (hc rfl)
  · have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hpos.le
    constructor
    · rintro ⟨R, hR⟩
      refine Or.inl ⟨hpos, ⟨C (Real.sqrt c)⁻¹ * R, ?_⟩⟩
      have hc_inv : C c⁻¹ * (C c * reducedFourJet f (T p)) = reducedFourJet f (T p) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      rw [← hc_inv, hR]
      have hsq_inv : (C c⁻¹ : MvPolynomial (Fin 2) ℝ) =
          C (Real.sqrt c)⁻¹ * C (Real.sqrt c)⁻¹ := by
        rw [← C_mul, ← mul_inv, ← sq, hsq_c]
      rw [hsq_inv]; ring
    · rintro (⟨_, ⟨R, hR⟩⟩ | ⟨hneg', _⟩)
      · refine ⟨C (Real.sqrt c) * R, ?_⟩
        have hsc : (C c : MvPolynomial (Fin 2) ℝ) = C (Real.sqrt c) * C (Real.sqrt c) := by
          rw [← C_mul, ← sq, hsq_c]
        rw [hR, hsc]; ring
      · linarith

/-- Point `p` is a **generic parabolic point** (fold / $A_2$) when `p` has a unique asymptotic
line and the order of contact of this line with the graph of `f` is `3`. -/
def IsGenericParabolicPointAt (f : ℝ² → ℝ) (p : ℝ²) : Prop :=
  (∃! d : Projectivization ℝ ℝ², d ∈ asymptoticLines f p) ∧
    ∀ d ∈ asymptoticLines f p, HasExactLineContactAt f p d 3

/-- Definitional unfolding of `IsGenericParabolicPointAt`. -/
theorem isGenericParabolicPointAt_def (f : ℝ² → ℝ) (p : ℝ²) :
    IsGenericParabolicPointAt f p ↔
      (∃! d : Projectivization ℝ ℝ², d ∈ asymptoticLines f p) ∧
        ∀ d ∈ asymptoticLines f p, HasExactLineContactAt f p d 3 := by
  rfl

@[simp, grind =] theorem isGenericParabolicPointAt_iff (f : ℝ² → ℝ) (p : ℝ²) :
    IsGenericParabolicPointAt f p ↔
      (∃! d : Projectivization ℝ ℝ², d ∈ asymptoticLines f p) ∧
        ∀ d ∈ asymptoticLines f p, HasExactLineContactAt f p d 3 := by
  rfl

/-- Every generic parabolic point is a parabolic point. -/
theorem IsGenericParabolicPointAt.isParabolicPointAt {f : ℝ² → ℝ} {p : ℝ²}
    (h : IsGenericParabolicPointAt f p) : IsParabolicPointAt f p := by
  obtain ⟨⟨d₀, hd₀, huniq⟩, _⟩ := h
  rw [isParabolicPointAt_iff]
  refine ⟨fun hell ↦ ?_, fun hhyp ↦ ?_⟩
  · rw [isEllipticPointAt_iff] at hell
    have hd0' : ∀ i < 3, iteratedDeriv i (tangentDeviation f p d₀.rep) 0 = 0 := by
      simpa using hd₀
    exact ((hasExactLineContactAt_iff ..).mp (hell d₀)).2 (hd0' 2 (by omega))
  · obtain ⟨_, hcard⟩ := (isHyperbolicPointAt_iff ..).mp hhyp
    have hsub : asymptoticLines f p = {d₀} :=
      Subset.antisymm (fun d hd ↦ mem_singleton_iff.mpr (huniq d hd))
        (singleton_subset_iff.mpr hd₀)
    rw [hsub, Nat.card_unique] at hcard
    omega

/-- Point `p` is a **special parabolic point** (godron / cusp of Gauss) when `p` is parabolic,
`hessianCurve f` is locally a smooth curve at `p`, `p` has a unique asymptotic line and its
contact order is at least `4`, and neither `reducedFourJet f p` nor `-reducedFourJet f p` is a
square in `ℝ[x, y]`. -/
def IsSpecialParabolicPointAt (f : ℝ² → ℝ) (p : ℝ²) : Prop :=
  IsParabolicPointAt f p ∧ IsLocallySmoothCurveAt (hessianCurve f) p ∧
    (∃! d : Projectivization ℝ ℝ², d ∈ asymptoticLines f p) ∧
    (∀ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4) ∧
    ¬ IsSquare (reducedFourJet f p) ∧ ¬ IsSquare (-reducedFourJet f p)

/-- Definitional unfolding of `IsSpecialParabolicPointAt`. -/
theorem isSpecialParabolicPointAt_def (f : ℝ² → ℝ) (p : ℝ²) :
    IsSpecialParabolicPointAt f p ↔
      IsParabolicPointAt f p ∧ IsLocallySmoothCurveAt (hessianCurve f) p ∧
        (∃! d : Projectivization ℝ ℝ², d ∈ asymptoticLines f p) ∧
        (∀ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4) ∧
        ¬ IsSquare (reducedFourJet f p) ∧ ¬ IsSquare (-reducedFourJet f p) := by rfl

@[simp, grind =] theorem isSpecialParabolicPointAt_iff (f : ℝ² → ℝ) (p : ℝ²) :
    IsSpecialParabolicPointAt f p ↔
      IsParabolicPointAt f p ∧ IsLocallySmoothCurveAt (hessianCurve f) p ∧
        (∃! d : Projectivization ℝ ℝ², d ∈ asymptoticLines f p) ∧
        (∀ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4) ∧
        ¬ IsSquare (reducedFourJet f p) ∧ ¬ IsSquare (-reducedFourJet f p) := by rfl

/-- Point `p` is a **degenerate parabolic point** when `p` is parabolic and is neither a generic
parabolic point nor a special parabolic point. -/
def IsDegenerateParabolicPointAt (f : ℝ² → ℝ) (p : ℝ²) : Prop :=
  IsParabolicPointAt f p ∧ ¬ IsGenericParabolicPointAt f p ∧ ¬ IsSpecialParabolicPointAt f p

/-- Definitional unfolding of `IsDegenerateParabolicPointAt`. -/
theorem isDegenerateParabolicPointAt_def (f : ℝ² → ℝ) (p : ℝ²) :
    IsDegenerateParabolicPointAt f p ↔
      IsParabolicPointAt f p ∧ ¬ IsGenericParabolicPointAt f p ∧
        ¬ IsSpecialParabolicPointAt f p := by rfl

@[simp, grind =] theorem isDegenerateParabolicPointAt_iff (f : ℝ² → ℝ) (p : ℝ²) :
    IsDegenerateParabolicPointAt f p ↔
      IsParabolicPointAt f p ∧ ¬ IsGenericParabolicPointAt f p ∧
        ¬ IsSpecialParabolicPointAt f p := by rfl

private lemma exists_real_cubic_root {a b c d : ℝ} (ha : a ≠ 0) :
    ∃ t : ℝ, a * t ^ 3 + b * t ^ 2 + c * t + d = 0 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 3 + b / a * t ^ 2 + c / a * t + d / a
  have hg_cont : Continuous g := by fun_prop
  set M := |b / a| + |c / a| + |d / a| + 1
  have hM1 : 1 ≤ M := by
    have : 0 ≤ |b / a| + |c / a| + |d / a| := by positivity
    linarith
  have hbound : ∀ t : ℝ, |t| = M → |b / a * t ^ 2 + c / a * t + d / a| ≤ (M - 1) * M ^ 2 := by
    intro t ht
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have h1 : |b / a * t ^ 2| ≤ |b / a| * M ^ 2 := by
      rw [abs_mul, abs_pow, ht]
    have h2 : |c / a * t| ≤ |c / a| * M ^ 2 := by
      rw [abs_mul, ht]
      exact mul_le_mul_of_nonneg_left hM2 (abs_nonneg _)
    have h3 : |d / a| ≤ |d / a| * M ^ 2 := by
      nlinarith [abs_nonneg (d / a)]
    calc |b / a * t ^ 2 + c / a * t + d / a|
        ≤ |b / a * t ^ 2 + c / a * t| + |d / a| := abs_add_le _ _
      _ ≤ |b / a * t ^ 2| + |c / a * t| + |d / a| := by
        linarith [abs_add_le (b / a * t ^ 2) (c / a * t)]
      _ ≤ |b / a| * M ^ 2 + |c / a| * M ^ 2 + |d / a| * M ^ 2 := by linarith
      _ = (M - 1) * M ^ 2 := by simp only [M]; ring
  have hg_neg : g (-M) ≤ 0 := by
    have hb := (abs_le.mp (hbound (-M) (by rw [abs_neg, abs_of_nonneg (by linarith)]))).2
    simp only [g]
    have : (-M) ^ 3 = -M ^ 3 := by ring
    nlinarith
  have hg_pos : 0 ≤ g M := by
    have hb := (abs_le.mp (hbound M (abs_of_nonneg (by linarith)))).1
    simp only [g]
    nlinarith
  obtain ⟨t, _, ht0⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hg_cont.continuousOn
    ⟨hg_neg, hg_pos⟩
  refine ⟨t, ?_⟩
  have hmul : a * g t = a * t ^ 3 + b * t ^ 2 + c * t + d := by
    simp only [g]; field_simp [ha]
  rw [← hmul, ht0, mul_zero]

private lemma iteratedDeriv_ray_eq_iteratedFDeriv {k : ℕ} {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ k f p) (v : ℝ²) :
    iteratedDeriv k (fun t : ℝ ↦ f (p + t • v)) 0 =
      iteratedFDeriv ℝ k f p (fun _ ↦ v) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · let L : ℝ →L[ℝ] ℝ² := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
    let g : ℝ² → ℝ := fun q ↦ f (q + p)
    have hg0 : ContDiffAt ℝ k g 0 := by
      have hp : ContDiffAt ℝ k f ((0 : ℝ²) + p) := by simpa using hf
      exact hp.comp 0 (contDiff_id.add contDiff_const).contDiffAt
    obtain ⟨U₀, hU₀_nhds, hcU₀⟩ := hg0.contDiffOn (m := k) le_rfl (by simp)
    obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
    have hcU : ContDiffOn ℝ k g U := hcU₀.mono hU_sub
    have hLU_open : IsOpen (L ⁻¹' U) := hU_open.preimage L.continuous
    have h0LU : (0 : ℝ) ∈ L ⁻¹' U := by simpa [L] using h0U
    have hray_eq : (fun t : ℝ ↦ f (p + t • v)) = g ∘ L := by
      funext t; simp [g, L, add_comm]
    rw [iteratedDeriv_eq_iteratedFDeriv, hray_eq,
      ← iteratedFDerivWithin_of_isOpen k hLU_open h0LU,
      L.iteratedFDerivWithin_comp_right hcU hU_open.uniqueDiffOn hLU_open.uniqueDiffOn
        (by simpa [L] using h0U) le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [map_zero]
    rw [iteratedFDerivWithin_of_isOpen k hU_open h0U]
    have hg_iter : iteratedFDeriv ℝ k g 0 = iteratedFDeriv ℝ k f p := by
      simpa [g] using iteratedFDeriv_comp_add_right k p (0 : ℝ²) (f := f)
    rw [hg_iter]
    congr 1; ext i; simp [L]

/-- **Intersection of the Hessian curve and the inflexion curve.** For a $C^3$ function `f` at
`p`, `p` lies in `hessianCurve f ∩ inflexionCurve f` if and only if `p` is a special parabolic
point or a degenerate parabolic point. -/
theorem mem_hessianCurve_inter_inflexionCurve_iff {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 3 f p) :
    p ∈ hessianCurve f ∩ inflexionCurve f ↔
      IsSpecialParabolicPointAt f p ∨ IsDegenerateParabolicPointAt f p := by
  have hf2 : ContDiffAt ℝ 2 f p := hf.of_le (by norm_num)
  have h3 : ContDiffAt ℝ (↑(3 : ℕ)) f p := hf
  constructor
  · rintro ⟨hp_hess, hp_infl⟩
    obtain ⟨d, hd_asymp, hd4⟩ := (mem_inflexionCurve_iff f p).mp hp_infl
    have hp_para : IsParabolicPointAt f p :=
      (isParabolicPointAt_iff_mem_hessianCurve hf2).mpr hp_hess
    by_cases hspec : IsSpecialParabolicPointAt f p
    · exact Or.inl hspec
    · refine Or.inr ⟨hp_para, fun ⟨_, hall⟩ ↦ ?_, hspec⟩
      exact ((hasExactLineContactAt_iff ..).mp (hall d hd_asymp)).2
        ((hasAtLeastLineContactAt_iff ..).mp hd4 3 (by omega))
  · intro hsp_deg
    have hp_para : IsParabolicPointAt f p := hsp_deg.elim (fun h ↦ h.1) (fun h ↦ h.1)
    have hp_hess : p ∈ hessianCurve f :=
      (isParabolicPointAt_iff_mem_hessianCurve hf2).mp hp_para
    refine ⟨hp_hess, ?_⟩
    rcases hsp_deg with ⟨_, _, ⟨d₀, hd₀, _⟩, hall, _, _⟩ | ⟨_, hnot_gen, _⟩
    · exact (mem_inflexionCurve_iff f p).mpr ⟨d₀, hd₀, hall d₀ hd₀⟩
    · have hΔ : secondFundDiscriminant f p = 0 :=
        (isParabolicPointAt_iff_discriminant_zero hf2).mp hp_para
      by_cases hzero : ∀ v : ℝ², secondFundForm f p v = 0
      · rw [mem_inflexionCurve_iff_exists_vec hf]
        have h2_zero : ∀ v : ℝ², iteratedDeriv 2 (fun t : ℝ ↦ f (p + t • v)) 0 = 0 := fun v ↦ by
          rw [← iteratedDeriv_tangentDeviation_of_two_le le_rfl hf2 v,
            iteratedDeriv_two_tangentDeviation hf2 v, hzero v]
        have h3_poly : ∀ v : ℝ², iteratedDeriv 3 (fun t : ℝ ↦ f (p + t • v)) 0 =
            iterPartialUV 0 3 f p * v 1 ^ 3 +
              3 * iterPartialUV 1 2 f p * v 0 * v 1 ^ 2 +
              3 * iterPartialUV 2 1 f p * v 0 ^ 2 * v 1 +
              iterPartialUV 3 0 f p * v 0 ^ 3 := fun v ↦ by
          rw [iteratedDeriv_ray_eq_iteratedFDeriv h3 v,
            iteratedFDeriv_const_eq_sum_binomial h3 v]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          norm_num
        by_cases hc03 : iterPartialUV 0 3 f p = 0
        · refine ⟨toLp 2 ![0, 1], toLp_ne_zero_of_snd 0 one_ne_zero, h2_zero _, ?_⟩
          rw [h3_poly]; simp [hc03]
        · obtain ⟨t, ht⟩ := exists_real_cubic_root hc03 (b := 3 * iterPartialUV 1 2 f p)
            (c := 3 * iterPartialUV 2 1 f p) (d := iterPartialUV 3 0 f p)
          refine ⟨toLp 2 ![1, t], toLp_ne_zero_of_fst one_ne_zero t, h2_zero _, ?_⟩
          rw [h3_poly]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
      · push Not at hzero
        obtain ⟨d₀, hd₀_eq⟩ := asymptoticLines_eq_singleton_of_disc_zero_of_ne_zero hf2 hΔ hzero
        have hd₀_mem : d₀ ∈ asymptoticLines f p := by rw [hd₀_eq]; exact mem_singleton d₀
        have hunique : ∃! d : Projectivization ℝ ℝ², d ∈ asymptoticLines f p :=
          ⟨d₀, hd₀_mem, fun d hd ↦ by rw [hd₀_eq] at hd; exact hd⟩
        by_contra hnot_infl
        apply hnot_gen
        refine ⟨hunique, fun d hd ↦ (hasExactLineContactAt_iff ..).mpr
          ⟨(isAsymptoticLineAt_iff ..).mp ((mem_asymptoticLines_iff ..).mp hd),
            fun h3_zero ↦ hnot_infl ((mem_inflexionCurve_iff f p).mpr ⟨d, hd, ?_⟩)⟩⟩
        rw [hasAtLeastLineContactAt_iff]
        have hd3 : ∀ i < 3, iteratedDeriv i (tangentDeviation f p d.rep) 0 = 0 := by
          simpa using hd
        intro i hi
        rcases lt_trichotomy i 3 with hlt | rfl | hgt
        · exact hd3 i hlt
        · exact h3_zero
        · omega


/-! ### 3. Algebraic non-squareness criteria for reduced 4-jets -/

private lemma not_isSquare_of_coeff_one_two_ne_zero_aux {P : MvPolynomial (Fin 2) ℝ}
    (h00 : P.coeff 0 = 0) (h02 : P.coeff (expFin2 0 2) = 0)
    (h04 : P.coeff (expFin2 0 4) = 0) (h12 : P.coeff (expFin2 1 2) ≠ 0) :
    ¬ IsSquare P := by
  rintro ⟨S, hS⟩
  have hS00 : S.coeff 0 = 0 := by
    have h := congr_arg (fun Q : MvPolynomial (Fin 2) ℝ ↦ Q.coeff 0) hS
    rw [h00, MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)] at h
    · exact mul_self_eq_zero.mp h.symm
    · rintro ⟨u, v⟩ huv hne
      rw [Finset.mem_antidiagonal, add_eq_zero] at huv
      exact False.elim (hne (Prod.ext huv.1 huv.2))
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add 0)))
  have hS01 : S.coeff (expFin2 0 1) = 0 := by
    have h := congr_arg (fun Q : MvPolynomial (Fin 2) ℝ ↦ Q.coeff (expFin2 0 2)) hS
    rw [h02, MvPolynomial.coeff_mul] at h
    have hsum : ∑ x ∈ Finset.antidiagonal (expFin2 0 2), S.coeff x.1 * S.coeff x.2 =
        S.coeff (expFin2 0 1) * S.coeff (expFin2 0 1) := by
      rw [Finset.sum_eq_single (expFin2 0 1, expFin2 0 1)]
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_antidiagonal] at huv
        have hu0 : u 0 + v 0 = 0 := by simpa [expFin2] using DFunLike.congr_fun huv 0
        have hu1 : u 1 + v 1 = 2 := by simpa [expFin2] using DFunLike.congr_fun huv 1
        have hu0' : u 0 = 0 := by omega
        have hv0' : v 0 = 0 := by omega
        have huv1 : u 1 = 0 ∨ v 1 = 0 := by
          by_contra h'
          push Not at h'
          apply hne
          have h1 : u 1 = 1 := by omega
          have h2 : v 1 = 1 := by omega
          exact Prod.ext (by ext i; fin_cases i <;> simp [expFin2, hu0', h1])
            (by ext i; fin_cases i <;> simp [expFin2, hv0', h2])
        rcases huv1 with hu1' | hv1'
        · have hu_eq : u = 0 := by ext i; fin_cases i <;> simp [hu0', hu1']
          simp [hu_eq, hS00]
        · have hv_eq : v = 0 := by ext i; fin_cases i <;> simp [hv0', hv1']
          simp [hv_eq, hS00]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal]
        ext i; fin_cases i <;> simp [expFin2]
    rw [hsum] at h
    exact mul_self_eq_zero.mp h.symm
  have hS02 : S.coeff (expFin2 0 2) = 0 := by
    have h := congr_arg (fun Q : MvPolynomial (Fin 2) ℝ ↦ Q.coeff (expFin2 0 4)) hS
    rw [h04, MvPolynomial.coeff_mul] at h
    have hsum : ∑ x ∈ Finset.antidiagonal (expFin2 0 4), S.coeff x.1 * S.coeff x.2 =
        S.coeff (expFin2 0 2) * S.coeff (expFin2 0 2) := by
      rw [Finset.sum_eq_single (expFin2 0 2, expFin2 0 2)]
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_antidiagonal] at huv
        have hu0 : u 0 + v 0 = 0 := by simpa [expFin2] using DFunLike.congr_fun huv 0
        have hu1 : u 1 + v 1 = 4 := by simpa [expFin2] using DFunLike.congr_fun huv 1
        have hu0' : u 0 = 0 := by omega
        have hv0' : v 0 = 0 := by omega
        have hcases : u 1 = 0 ∨ u 1 = 1 ∨ v 1 = 0 ∨ v 1 = 1 := by
          by_contra h'
          push Not at h'
          apply hne
          have h1 : u 1 = 2 := by omega
          have h2 : v 1 = 2 := by omega
          exact Prod.ext (by ext i; fin_cases i <;> simp [expFin2, hu0', h1])
            (by ext i; fin_cases i <;> simp [expFin2, hv0', h2])
        rcases hcases with hu1' | hu1' | hv1' | hv1'
        · have hu_eq : u = 0 := by ext i; fin_cases i <;> simp [hu0', hu1']
          simp [hu_eq, hS00]
        · have hu_eq : u = expFin2 0 1 := by ext i; fin_cases i <;> simp [expFin2, hu0', hu1']
          simp [hu_eq, hS01]
        · have hv_eq : v = 0 := by ext i; fin_cases i <;> simp [hv0', hv1']
          simp [hv_eq, hS00]
        · have hv_eq : v = expFin2 0 1 := by ext i; fin_cases i <;> simp [expFin2, hv0', hv1']
          simp [hv_eq, hS01]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal]
        ext i; fin_cases i <;> simp [expFin2]
    rw [hsum] at h
    exact mul_self_eq_zero.mp h.symm
  have h12_eq := congr_arg (fun Q : MvPolynomial (Fin 2) ℝ ↦ Q.coeff (expFin2 1 2)) hS
  rw [MvPolynomial.coeff_mul] at h12_eq
  have hzero : ∑ x ∈ Finset.antidiagonal (expFin2 1 2), S.coeff x.1 * S.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have h0 : u 0 + v 0 = 1 := by simpa [expFin2] using DFunLike.congr_fun huv 0
    have h1 : u 1 + v 1 = 2 := by simpa [expFin2] using DFunLike.congr_fun huv 1
    have h0cases : u 0 = 0 ∨ v 0 = 0 := by omega
    rcases h0cases with hu0 | hv0
    · have hu1 : u 1 = 0 ∨ u 1 = 1 ∨ u 1 = 2 := by omega
      rcases hu1 with hu1 | hu1 | hu1
      · have hu_eq : u = 0 := by ext i; fin_cases i <;> simp [hu0, hu1]
        simp [hu_eq, hS00]
      · have hu_eq : u = expFin2 0 1 := by ext i; fin_cases i <;> simp [expFin2, hu0, hu1]
        simp [hu_eq, hS01]
      · have hu_eq : u = expFin2 0 2 := by ext i; fin_cases i <;> simp [expFin2, hu0, hu1]
        simp [hu_eq, hS02]
    · have hv1 : v 1 = 0 ∨ v 1 = 1 ∨ v 1 = 2 := by omega
      rcases hv1 with hv1 | hv1 | hv1
      · have hv_eq : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1]
        simp [hv_eq, hS00]
      · have hv_eq : v = expFin2 0 1 := by ext i; fin_cases i <;> simp [expFin2, hv0, hv1]
        simp [hv_eq, hS01]
      · have hv_eq : v = expFin2 0 2 := by ext i; fin_cases i <;> simp [expFin2, hv0, hv1]
        simp [hv_eq, hS02]
  exact h12 (h12_eq.trans hzero)

/-- If a bivariate polynomial `P` vanishes at monomials `1`, `Y^2`, and `Y^4` while having nonzero
`X Y^2` coefficient, then neither `P` nor `-P` is a square in `ℝ[X, Y]`. -/
theorem not_isSquare_of_coeff_one_two_ne_zero {P : MvPolynomial (Fin 2) ℝ}
    (h00 : P.coeff 0 = 0) (h02 : P.coeff (expFin2 0 2) = 0)
    (h04 : P.coeff (expFin2 0 4) = 0) (h12 : P.coeff (expFin2 1 2) ≠ 0) :
    ¬ IsSquare P ∧ ¬ IsSquare (-P) :=
  ⟨not_isSquare_of_coeff_one_two_ne_zero_aux h00 h02 h04 h12,
    not_isSquare_of_coeff_one_two_ne_zero_aux
      (by simp [h00]) (by simp [h02]) (by simp [h04]) (by simp [h12])⟩

/-- Symmetric non-squareness criterion: if `P` vanishes at monomials `1`, `X^2`, and `X^4` while
having nonzero `X^2 Y` coefficient, then neither `P` nor `-P` is a square in `ℝ[X, Y]`. -/
theorem not_isSquare_of_coeff_two_one_ne_zero {P : MvPolynomial (Fin 2) ℝ}
    (h00 : P.coeff 0 = 0) (h20 : P.coeff (expFin2 2 0) = 0)
    (h40 : P.coeff (expFin2 4 0) = 0) (h21 : P.coeff (expFin2 2 1) ≠ 0) :
    ¬ IsSquare P ∧ ¬ IsSquare (-P) := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let e : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.renameEquiv ℝ σ
  have hcoeff : ∀ (a b : ℕ), (e P).coeff (expFin2 a b) = P.coeff (expFin2 b a) := by
    intro a b
    have hmap : Finsupp.mapDomain σ (expFin2 b a) = expFin2 a b := by
      ext i
      rw [Finsupp.mapDomain_equiv_apply]
      fin_cases i <;> simp [expFin2, σ]
    rw [← hmap]
    exact MvPolynomial.coeff_rename_mapDomain σ σ.injective P (expFin2 b a)
  have h00' : (e P).coeff 0 = 0 := by
    have := hcoeff 0 0
    simpa [expFin2] using this.trans (by simpa [expFin2] using h00)
  obtain ⟨hn1, hn2⟩ := not_isSquare_of_coeff_one_two_ne_zero h00'
    ((hcoeff 0 2).trans h20) ((hcoeff 0 4).trans h40) ((hcoeff 1 2).symm ▸ h21)
  refine ⟨fun ⟨S, hS⟩ ↦ hn1 ⟨e S, by rw [hS, map_mul]⟩,
    fun ⟨S, hS⟩ ↦ hn2 ⟨e S, by rw [← map_neg, hS, map_mul]⟩⟩


end

end Papers.arxiv_1306_3483
