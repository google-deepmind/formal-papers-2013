module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import TauCeti.Analysis.Calculus.Taylor.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor

/-!
# Algebraic Curves, Multiplicity, and Contact Order in the Plane

Plane algebraic functions and curves over `MvPolynomial (Fin 2) ℝ`, smooth Taylor vanishing
order (`taylorOrderAt`), algebraic multiplicity `mult_C(p)` (`curveMultiplicity`), and
reparametrization-invariant contact order (`HasContactOfOrderGe` and `curveContactOrder`) between
regular `C^∞` curves in `ℝ × ℝ`.

## Main declarations

* `Papers.arxiv_1304_5772.SingularTwoWeb.evalPlane`: evaluation of `p : MvPolynomial (Fin 2) ℝ`
  at `(x, y) : ℝ × ℝ`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.IsAlgebraicOn` and
  `Papers.arxiv_1304_5772.SingularTwoWeb.IsRationalOn`: polynomial and rational regularity
  predicates on planar subsets.
* `Papers.arxiv_1304_5772.SingularTwoWeb.curveMultiplicity`: multiplicity `mult_C(p)` of a
  polynomial curve `C = {f = 0}` via `MvPolynomial.orderAt`, with regular (`mult = 1`) and
  singular (`2 ≤ mult`) characterizations.
* `Papers.arxiv_1304_5772.SingularTwoWeb.taylorOrderAt`: smooth Taylor vanishing order via
  `iteratedFDeriv`, proved equal to `curveMultiplicity` on polynomials
  (`taylorOrderAt_evalPlane_eq_curveMultiplicity`).
* `Papers.arxiv_1304_5772.SingularTwoWeb.HasContactOfOrderGe` and
  `Papers.arxiv_1304_5772.SingularTwoWeb.curveContactOrder`: geometric contact order of regular
  plane curves, proved symmetric (`HasContactOfOrderGe.symm`), equivalent to graph derivative
  agreement (`hasContactOfOrderGe_graph_iff`, `curveContactOrder_graph_eq`), and equivalent to
  vanishing order along regular level sets (`hasContactOfOrderGe_iff_levelCurve_vanishing`,
  `le_curveContactOrder_of_levelCurve_vanishing`).

## Source correspondence

* `main.tex`:
  - Section 2: algebraic `1`-forms and rational `(1, 1)`-tensor fields;
  - Section 3: contact of order `k` (`ord_{α β}(p) = k`), multiplicity `mult_C(p)`, regular vs
    singular points of `C = {f(x, y) = 0}`.
-/

@[expose] public section

open Filter MvPolynomial Set
open scoped ContDiff Nat Topology

noncomputable section

namespace Papers.arxiv_1304_5772.SingularTwoWeb

/-! ### 1. Planar polynomial evaluation, algebraic and rational functions -/

section PlanarPoly

/-- Evaluation of a bivariate polynomial `p : MvPolynomial (Fin 2) ℝ` at a point `z : ℝ × ℝ`. -/
def evalPlane (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![z.1, z.2] p

/-- Definitional unfolding of `evalPlane`. -/
theorem evalPlane_def (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    evalPlane p z = MvPolynomial.eval ![z.1, z.2] p :=
  rfl

@[simp, grind =]
theorem evalPlane_C (r : ℝ) (z : ℝ × ℝ) : evalPlane (C r) z = r := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_X_zero (z : ℝ × ℝ) : evalPlane (X 0) z = z.1 := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_X_one (z : ℝ × ℝ) : evalPlane (X 1) z = z.2 := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_zero (z : ℝ × ℝ) : evalPlane 0 z = 0 := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_one (z : ℝ × ℝ) : evalPlane 1 z = 1 := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_add (p q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    evalPlane (p + q) z = evalPlane p z + evalPlane q z := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_sub (p q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    evalPlane (p - q) z = evalPlane p z - evalPlane q z := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_mul (p q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    evalPlane (p * q) z = evalPlane p z * evalPlane q z := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_neg (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    evalPlane (-p) z = -evalPlane p z := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_pow (p : MvPolynomial (Fin 2) ℝ) (n : ℕ) (z : ℝ × ℝ) :
    evalPlane (p ^ n) z = evalPlane p z ^ n := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_natCast (n : ℕ) (z : ℝ × ℝ) :
    evalPlane (n : MvPolynomial (Fin 2) ℝ) z = (n : ℝ) := by
  simp [evalPlane]

@[simp, grind =]
theorem evalPlane_ofNat (n : ℕ) [n.AtLeastTwo] (z : ℝ × ℝ) :
    evalPlane (OfNat.ofNat n : MvPolynomial (Fin 2) ℝ) z = (OfNat.ofNat n : ℝ) := by
  simp [evalPlane]

/-- Every bivariate polynomial evaluates to a `C^∞` function on `ℝ × ℝ`. -/
theorem contDiff_evalPlane (p : MvPolynomial (Fin 2) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (evalPlane p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hc : evalPlane (C r) = fun _ ↦ r := funext (evalPlane_C r)
    rw [hc]
    exact contDiff_const
  | add p q hp hq =>
    have h : evalPlane (p + q) = fun z ↦ evalPlane p z + evalPlane q z := funext (evalPlane_add p q)
    rw [h]
    exact hp.add hq
  | mul_X p i hp =>
    have hm : evalPlane (p * X i) = fun z ↦ evalPlane p z * evalPlane (X i) z :=
      funext (evalPlane_mul p (X i))
    rw [hm]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have h0 : evalPlane (X 0) = Prod.fst := funext evalPlane_X_zero
      rw [h0]
      exact hp.mul contDiff_fst
    · have h1 : evalPlane (X 1) = Prod.snd := funext evalPlane_X_one
      rw [h1]
      exact hp.mul contDiff_snd

/-- The Fréchet derivative of `evalPlane p` at `z` is given by the partial derivatives
`pderiv 0 p` and `pderiv 1 p`. -/
theorem hasFDerivAt_evalPlane (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (evalPlane p)
      (evalPlane (pderiv 0 p) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        evalPlane (pderiv 1 p) z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hc : evalPlane (C r) = fun _ ↦ r := funext (evalPlane_C r)
    rw [hc]
    simpa [evalPlane] using hasFDerivAt_const (𝕜 := ℝ) r z
  | add p q hp hq =>
    have hadd : evalPlane (p + q) = fun w ↦ evalPlane p w + evalPlane q w :=
      funext (evalPlane_add p q)
    rw [hadd]
    refine (hp.add hq).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', evalPlane_add, map_add]
    ring
  | mul_X p i hp =>
    have hm : evalPlane (p * X i) = fun w ↦ evalPlane p w * evalPlane (X i) w :=
      funext (evalPlane_mul p (X i))
    rw [hm]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hx0 : evalPlane (X 0) = Prod.fst := funext evalPlane_X_zero
      have h0 : HasFDerivAt (evalPlane (X 0)) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
        rw [hx0]
        exact hasFDerivAt_fst
      refine (hp.mul h0).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', evalPlane_X_zero, pderiv_mul, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, add_zero,
        evalPlane_add, evalPlane_mul]
      ring
    · have hx1 : evalPlane (X 1) = Prod.snd := funext evalPlane_X_one
      have h1 : HasFDerivAt (evalPlane (X 1)) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
        rw [hx1]
        exact hasFDerivAt_snd
      refine (hp.mul h1).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', evalPlane_X_one, pderiv_mul, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero,
        evalPlane_add, evalPlane_mul]
      ring

@[simp]
theorem fderiv_evalPlane_fst (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (evalPlane p) z (1, 0) = evalPlane (pderiv 0 p) z := by
  rw [(hasFDerivAt_evalPlane p z).fderiv]
  simp

@[simp]
theorem fderiv_evalPlane_snd (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (evalPlane p) z (0, 1) = evalPlane (pderiv 1 p) z := by
  rw [(hasFDerivAt_evalPlane p z).fderiv]
  simp

/-- A real-valued function `f : ℝ × ℝ → ℝ` is **algebraic** (polynomial) on `s` if it agrees on
`s` with the evaluation of some `p : MvPolynomial (Fin 2) ℝ`. -/
def IsAlgebraicOn (f : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ∃ p : MvPolynomial (Fin 2) ℝ, ∀ z ∈ s, f z = evalPlane p z

/-- Definitional unfolding of `IsAlgebraicOn`. -/
theorem isAlgebraicOn_def (f : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) :
    IsAlgebraicOn f s ↔ ∃ p : MvPolynomial (Fin 2) ℝ, ∀ z ∈ s, f z = evalPlane p z :=
  Iff.rfl

/-- A real-valued function `f : ℝ × ℝ → ℝ` is **rational** on `s` if there exist polynomials
`p, q : MvPolynomial (Fin 2) ℝ` with `q` nonvanishing on `s` such that `f = p / q` on `s`. -/
def IsRationalOn (f : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ∃ p q : MvPolynomial (Fin 2) ℝ,
    ∀ z ∈ s, evalPlane q z ≠ 0 ∧ f z = evalPlane p z / evalPlane q z

/-- Definitional unfolding of `IsRationalOn`. -/
theorem isRationalOn_def (f : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) :
    IsRationalOn f s ↔
      ∃ p q : MvPolynomial (Fin 2) ℝ,
        ∀ z ∈ s, evalPlane q z ≠ 0 ∧ f z = evalPlane p z / evalPlane q z :=
  Iff.rfl

/-- Every algebraic function on `s` is rational on `s`. -/
theorem IsAlgebraicOn.isRationalOn {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (hf : IsAlgebraicOn f s) :
    IsRationalOn f s := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨p, 1, fun z hz ↦ ⟨by simp [evalPlane], by simpa [evalPlane] using hp z hz⟩⟩

end PlanarPoly

/-! ### 2. Multiplicity of algebraic curves and smooth Taylor vanishing order -/

section MultiplicityAndOrder

/-- Multiplicity `mult_C(p)` of an algebraic curve `C = {f = 0}` at `p : ℝ × ℝ`: the order of the
first non-vanishing term in the Taylor expansion of `f` at `p` (`⊤` when `f = 0`). -/
def curveMultiplicity (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℕ∞ :=
  f.orderAt ![p.1, p.2]

/-- Definitional unfolding of `curveMultiplicity`. -/
theorem curveMultiplicity_def (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    curveMultiplicity f p = f.orderAt ![p.1, p.2] :=
  rfl

/-- `p` lies on the curve `{f = 0}` if and only if `curveMultiplicity f p > 0`. -/
@[simp]
theorem curveMultiplicity_pos_iff (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    0 < curveMultiplicity f p ↔ evalPlane f p = 0 :=
  MvPolynomial.orderAt_pos_iff

/-- A point `p` on `{f = 0}` is **regular** (`mult = 1`) if and only if `f p = 0` and at least one
first partial derivative of `f` is nonzero at `p`. -/
theorem curveMultiplicity_eq_one_iff (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    curveMultiplicity f p = 1 ↔
      evalPlane f p = 0 ∧ (evalPlane (pderiv 0 f) p ≠ 0 ∨ evalPlane (pderiv 1 f) p ≠ 0) := by
  rw [curveMultiplicity_def]
  constructor
  · intro h
    have hf0 : evalPlane f p = 0 := MvPolynomial.orderAt_pos_iff.mp (h ▸ zero_lt_one)
    refine ⟨hf0, ?_⟩
    by_contra! hboth
    have h2 : (2 : ℕ∞) ≤ f.orderAt ![p.1, p.2] := by
      rw [show (2 : ℕ∞) = 1 + 1 from rfl, MvPolynomial.succ_le_orderAt_iff]
      refine ⟨hf0, fun i ↦ ?_⟩
      fin_cases i
      · exact Order.one_le_iff_pos.mpr (MvPolynomial.orderAt_pos_iff.mpr hboth.1)
      · exact Order.one_le_iff_pos.mpr (MvPolynomial.orderAt_pos_iff.mpr hboth.2)
    rw [h] at h2
    exact absurd h2 (by decide)
  · rintro ⟨hf0, hpd⟩
    refine le_antisymm ?_ (Order.one_le_iff_pos.mpr (MvPolynomial.orderAt_pos_iff.mpr hf0))
    rcases hpd with h0 | h1
    · exact (MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hf0 (i := 0) h0).le
    · exact (MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hf0 (i := 1) h1).le

/-- A point `p` has multiplicity `≥ 2` on `{f = 0}` (singular when `f ≠ 0`) if and only if
`f p = 0` and both first partial derivatives of `f` vanish at `p`. -/
theorem two_le_curveMultiplicity_iff (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    2 ≤ curveMultiplicity f p ↔
      evalPlane f p = 0 ∧ evalPlane (pderiv 0 f) p = 0 ∧ evalPlane (pderiv 1 f) p = 0 := by
  rw [curveMultiplicity_def, show (2 : ℕ∞) = 1 + 1 from rfl, MvPolynomial.succ_le_orderAt_iff]
  constructor
  · rintro ⟨hf0, h⟩
    exact ⟨hf0, MvPolynomial.orderAt_pos_iff.mp (Order.one_le_iff_pos.mp (h 0)),
      MvPolynomial.orderAt_pos_iff.mp (Order.one_le_iff_pos.mp (h 1))⟩
  · rintro ⟨hf0, h0, h1⟩
    refine ⟨hf0, fun i ↦ ?_⟩
    fin_cases i
    · exact Order.one_le_iff_pos.mpr (MvPolynomial.orderAt_pos_iff.mpr h0)
    · exact Order.one_le_iff_pos.mpr (MvPolynomial.orderAt_pos_iff.mpr h1)

/-- The smooth Taylor vanishing order of `f : ℝ × ℝ → ℝ` at `p`: the least `n : ℕ` such that
`iteratedFDeriv ℝ n f p ≠ 0`, or `⊤` if all Fréchet derivatives vanish at `p`. -/
def taylorOrderAt (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : iteratedFDeriv ℝ n f p ≠ 0), (n : ℕ∞)

/-- `m ≤ taylorOrderAt f p` holds if and only if all iterated Fréchet derivatives of `f` of order
less than `m` vanish at `p`. -/
theorem le_taylorOrderAt_iff {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {m : ℕ∞} :
    m ≤ taylorOrderAt f p ↔ ∀ n : ℕ, (n : ℕ∞) < m → iteratedFDeriv ℝ n f p = 0 := by
  simp only [taylorOrderAt, le_iInf_iff]
  constructor
  · intro h n hn
    by_contra hne
    exact absurd (h n hne) (not_le_of_gt hn)
  · intro h n hne
    by_contra! hlt
    exact hne (h n hlt)

/-- Standard basis vector `(1, 0)` or `(0, 1)` of `ℝ × ℝ` indexed by `Fin 2`. -/
private def planeBasisVec : Fin 2 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (0, 1)

private theorem iteratedFDeriv_evalPlane_basis (k : ℕ) :
    ∀ (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) (v : Fin k → Fin 2),
      iteratedFDeriv ℝ k (evalPlane f) p (fun i ↦ planeBasisVec (v i)) =
        evalPlane ((List.ofFn v).foldl (fun q i ↦ pderiv i q) f) p := by
  induction k with
  | zero =>
    intro f p v
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro f p v
    rw [iteratedFDeriv_succ_apply_left]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (evalPlane f)) p :=
      ((contDiff_evalPlane f (n := ((k + 1 : ℕ) : WithTop ℕ∞))).iteratedFDeriv_right
        (by rw [add_comm]; exact le_rfl)).differentiable one_ne_zero p
    rw [← fderiv_continuousMultilinear_apply_const_apply hdiff
      (Fin.tail fun i ↦ planeBasisVec (v i)) (planeBasisVec (v 0))]
    have hfn : (fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ k (evalPlane f) z
        (Fin.tail fun i ↦ planeBasisVec (v i))) =
        evalPlane ((List.ofFn fun i : Fin k ↦ v i.succ).foldl (fun q i ↦ pderiv i q) f) := by
      funext z
      exact ih f z (fun i ↦ v i.succ)
    rw [hfn]
    have hstep : pderiv (v 0)
        ((List.ofFn fun i : Fin k ↦ v i.succ).foldl (fun q i ↦ pderiv i q) f) =
        (List.ofFn v).foldl (fun q i ↦ pderiv i q) f := by
      rw [List.ofFn_succ, List.foldl_cons]
      let rec foldComm (m : ℕ) (g : MvPolynomial (Fin 2) ℝ) (a : Fin 2)
          (w : Fin m → Fin 2) :
          pderiv a ((List.ofFn w).foldl (fun q i ↦ pderiv i q) g) =
            (List.ofFn w).foldl (fun q i ↦ pderiv i q) (pderiv a g) := by
        cases m with
        | zero => simp
        | succ m =>
          simp only [List.ofFn_succ, List.foldl_cons]
          rw [foldComm m (pderiv (w 0) g) a (fun i ↦ w i.succ), MvPolynomial.pderiv_comm]
      exact foldComm k f (v 0) (fun i ↦ v i.succ)
    have h0 : v 0 = 0 ∨ v 0 = 1 := match v 0 with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    rcases h0 with h0 | h0
    · rw [h0, planeBasisVec, fderiv_evalPlane_fst, ← h0, hstep]
    · rw [h0, planeBasisVec, fderiv_evalPlane_snd, ← h0, hstep]

private theorem iteratedFDeriv_eq_zero_iff_basis {k : ℕ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    iteratedFDeriv ℝ k f p = 0 ↔
      ∀ v : Fin k → Fin 2, iteratedFDeriv ℝ k f p (fun i ↦ planeBasisVec (v i)) = 0 := by
  constructor
  · intro h v
    simp [h]
  · intro h
    ext w
    let M := iteratedFDeriv ℝ k f p
    have hgen : ∀ (m : ℕ) (hm : m ≤ k) (u : Fin k → ℝ × ℝ),
        (∀ i : Fin k, m ≤ i.1 → ∃ j : Fin 2, u i = planeBasisVec j) →
        M u = 0 := by
      intro m
      induction m with
      | zero =>
        intro _ u hu
        choose v hv using fun i ↦ hu i (Nat.zero_le _)
        have hu_eq : u = fun i ↦ planeBasisVec (v i) := funext hv
        rw [hu_eq]
        exact h v
      | succ m ih =>
        intro hm u hu
        have hm_lt : m < k := Nat.lt_of_succ_le hm
        let idx : Fin k := ⟨m, hm_lt⟩
        have hdecomp : u idx = (u idx).1 • planeBasisVec 0 + (u idx).2 • planeBasisVec 1 := by
          ext <;> simp [planeBasisVec]
        have heq : u = Function.update u idx ((u idx).1 • planeBasisVec 0 +
            (u idx).2 • planeBasisVec 1) := by
          rw [← hdecomp, Function.update_eq_self]
        rw [heq, M.map_update_add, M.map_update_smul, M.map_update_smul]
        have h0 : M (Function.update u idx (planeBasisVec 0)) = 0 := by
          apply ih (Nat.le_of_succ_le hm)
          intro i hi
          by_cases hii : i = idx
          · subst hii; exact ⟨0, by simp⟩
          · rw [Function.update_of_ne hii]
            exact hu i (lt_of_le_of_ne hi (fun he ↦ hii (Fin.ext he.symm)))
        have h1 : M (Function.update u idx (planeBasisVec 1)) = 0 := by
          apply ih (Nat.le_of_succ_le hm)
          intro i hi
          by_cases hii : i = idx
          · subst hii; exact ⟨1, by simp⟩
          · rw [Function.update_of_ne hii]
            exact hu i (lt_of_le_of_ne hi (fun he ↦ hii (Fin.ext he.symm)))
        rw [h0, h1, smul_zero, smul_zero, add_zero]
    exact hgen k le_rfl w (fun i hi ↦ absurd i.isLt (not_lt_of_ge hi))

/-- For any polynomial `f : MvPolynomial (Fin 2) ℝ`, its smooth Taylor vanishing order equals its
algebraic curve multiplicity `curveMultiplicity f p`. -/
theorem taylorOrderAt_evalPlane_eq_curveMultiplicity (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    taylorOrderAt (evalPlane f) p = curveMultiplicity f p := by
  refine eq_of_forall_le_iff fun m ↦ ?_
  induction m using ENat.recTopCoe with
  | top =>
    rw [le_taylorOrderAt_iff, top_le_iff, curveMultiplicity_def,
      MvPolynomial.orderAt_eq_top_iff]
    constructor
    · intro h
      by_contra hne
      have hle := MvPolynomial.orderAt_le_totalDegree hne ![p.1, p.2]
      have hsucc : ((f.totalDegree + 1 : ℕ) : ℕ∞) ≤ f.orderAt ![p.1, p.2] := by
        rw [MvPolynomial.le_orderAt_iff_eval_foldl_pderiv]
        intro l _
        let v : Fin l.length → Fin 2 := fun i ↦ l.get i
        have hof : List.ofFn v = l := List.ofFn_get l
        have h0 := congrArg
          (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin l.length ↦ ℝ × ℝ) ℝ ↦
            A (fun i ↦ planeBasisVec (v i)))
          (h l.length (by simp))
        rw [iteratedFDeriv_evalPlane_basis, hof] at h0
        simpa [evalPlane] using h0
      have hcontr : ((f.totalDegree + 1 : ℕ) : ℕ∞) ≤ (f.totalDegree : ℕ∞) := hsucc.trans hle
      exact absurd (Nat.cast_le.mp hcontr) (by omega)
    · rintro rfl n _
      have hev : evalPlane (0 : MvPolynomial (Fin 2) ℝ) = 0 := by
        funext z
        simp [evalPlane]
      rw [hev]
      simp
  | coe m =>
    rw [le_taylorOrderAt_iff, curveMultiplicity_def, MvPolynomial.le_orderAt_iff_eval_foldl_pderiv]
    constructor
    · intro h l hl
      let v : Fin l.length → Fin 2 := fun i ↦ l.get i
      have hof : List.ofFn v = l := List.ofFn_get l
      have h0 := congrArg
        (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin l.length ↦ ℝ × ℝ) ℝ ↦
          A (fun i ↦ planeBasisVec (v i)))
        (h l.length (by exact_mod_cast hl))
      rw [iteratedFDeriv_evalPlane_basis, hof] at h0
      simpa [evalPlane] using h0
    · intro h n hn
      rw [iteratedFDeriv_eq_zero_iff_basis]
      intro v
      rw [iteratedFDeriv_evalPlane_basis]
      exact h (List.ofFn v) (by simpa using Nat.cast_lt.mp hn)

/-- Composing a function `f` whose Taylor order at `p` is at least `m` with a smooth curve `γ`
through `p = γ t₀` produces a 1D function whose derivatives of order `j < m` vanish at `t₀`. -/
theorem iteratedDeriv_comp_eq_zero_of_lt_taylorOrderAt {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {t₀ : ℝ} {m : ℕ∞} {j : ℕ} (hm : m ≤ taylorOrderAt f (γ t₀)) (hjm : (j : ℕ∞) < m)
    (hf : ContDiffAt ℝ j f (γ t₀)) (hγ : ContDiffAt ℝ j γ t₀) :
    iteratedDeriv j (f ∘ γ) t₀ = 0 := by
  have hord := le_taylorOrderAt_iff.mp hm
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hf hγ le_rfl]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hc : (c.length : ℕ∞) < m := lt_of_le_of_lt (by exact_mod_cast c.length_le) hjm
  rw [hord c.length hc]
  simp

end MultiplicityAndOrder

/-! ### 3. Contact order between regular smooth plane curves -/

section ContactOrder

/-- Regular smooth curves `α, β : ℝ → ℝ × ℝ` have **contact of order at least `k`** at `t₀` and
`s₀` if there exists a `C^(k+1)` local reparametrization `ρ` sending `t₀` to `s₀` with `ρ'(t₀) ≠ 0`
such that `α` and `β ∘ ρ` agree in derivatives of order `0, 1, ..., k` at `t₀`. -/
def HasContactOfOrderGe (α β : ℝ → ℝ × ℝ) (t₀ s₀ : ℝ) (k : ℕ) : Prop :=
  ∃ ρ : ℝ → ℝ, ContDiffAt ℝ (k + 1) ρ t₀ ∧ ρ t₀ = s₀ ∧ deriv ρ t₀ ≠ 0 ∧
    ∀ j ≤ k, iteratedDeriv j α t₀ = iteratedDeriv j (β ∘ ρ) t₀

/-- Definitional unfolding of `HasContactOfOrderGe`. -/
theorem hasContactOfOrderGe_def (α β : ℝ → ℝ × ℝ) (t₀ s₀ : ℝ) (k : ℕ) :
    HasContactOfOrderGe α β t₀ s₀ k ↔
      ∃ ρ : ℝ → ℝ, ContDiffAt ℝ (k + 1) ρ t₀ ∧ ρ t₀ = s₀ ∧ deriv ρ t₀ ≠ 0 ∧
        ∀ j ≤ k, iteratedDeriv j α t₀ = iteratedDeriv j (β ∘ ρ) t₀ :=
  Iff.rfl

/-- Contact of order `≥ k` implies contact of order `≥ m` for every `m ≤ k`. -/
theorem HasContactOfOrderGe.mono {α β : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ} {m k : ℕ}
    (h : HasContactOfOrderGe α β t₀ s₀ k) (hmk : m ≤ k) :
    HasContactOfOrderGe α β t₀ s₀ m := by
  obtain ⟨ρ, hρ, h0, hd, heq⟩ := h
  exact ⟨ρ, hρ.of_le (by exact_mod_cast Nat.succ_le_succ hmk), h0, hd,
    fun j hj ↦ heq j (hj.trans hmk)⟩

/-- Contact of order `≥ 0` is equivalent to passing through the same point `α t₀ = β s₀`. -/
@[simp]
theorem hasContactOfOrderGe_zero_iff (α β : ℝ → ℝ × ℝ) (t₀ s₀ : ℝ) :
    HasContactOfOrderGe α β t₀ s₀ 0 ↔ α t₀ = β s₀ := by
  constructor
  · rintro ⟨ρ, _, h0, _, heq⟩
    simpa [iteratedDeriv_zero, h0] using heq 0 le_rfl
  · intro hp
    refine ⟨fun t ↦ s₀ + (t - t₀), ?_, by simp, ?_, fun j hj ↦ ?_⟩
    · exact contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)
    · have hd : HasDerivAt (fun t : ℝ ↦ s₀ + (t - t₀)) 1 t₀ :=
        ((hasDerivAt_id t₀).sub_const t₀).const_add s₀
      rw [hd.deriv]
      exact one_ne_zero
    · obtain rfl : j = 0 := Nat.le_zero.mp hj
      simp [iteratedDeriv_zero, hp]

/-- Any curve has contact of order `≥ k` with itself at matching parameters. -/
theorem hasContactOfOrderGe_refl (α : ℝ → ℝ × ℝ) (t₀ : ℝ) (k : ℕ) :
    HasContactOfOrderGe α α t₀ t₀ k :=
  ⟨id, contDiffAt_id, rfl, by simp, fun _ _ ↦ rfl⟩

/-- The geometric **contact order** `ord_{α β}(p)` of two curves at `α t₀ = β s₀ = p`: the least
`k : ℕ` for which `HasContactOfOrderGe α β t₀ s₀ (k + 1)` fails, or `⊤` if it holds for all `k`. -/
def curveContactOrder (α β : ℝ → ℝ × ℝ) (t₀ s₀ : ℝ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ¬ HasContactOfOrderGe α β t₀ s₀ (k + 1)), (k : ℕ∞)

/-- Definitional unfolding of `curveContactOrder`. -/
theorem curveContactOrder_def (α β : ℝ → ℝ × ℝ) (t₀ s₀ : ℝ) :
    curveContactOrder α β t₀ s₀ =
      ⨅ (k : ℕ) (_ : ¬ HasContactOfOrderGe α β t₀ s₀ (k + 1)), (k : ℕ∞) :=
  rfl

/-- At a common point `α t₀ = β s₀`, `(m : ℕ∞) ≤ curveContactOrder α β t₀ s₀` if and only if
`HasContactOfOrderGe α β t₀ s₀ m`. -/
theorem le_curveContactOrder_iff {α β : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ} (hp : α t₀ = β s₀) {m : ℕ} :
    (m : ℕ∞) ≤ curveContactOrder α β t₀ s₀ ↔ HasContactOfOrderGe α β t₀ s₀ m := by
  simp only [curveContactOrder_def, le_iInf_iff]
  constructor
  · intro h
    cases m with
    | zero => exact (hasContactOfOrderGe_zero_iff α β t₀ s₀).mpr hp
    | succ k =>
      by_contra hnot
      have hk := h k hnot
      exact absurd (Nat.cast_le.mp hk) (by omega)
  · intro hm k hk
    by_contra! hlt
    have hk' : k + 1 ≤ m := Nat.cast_lt.mp hlt
    exact hk (hm.mono hk')

/-- At a common point `α t₀ = β s₀`, `curveContactOrder α β t₀ s₀ = k` if and only if
`HasContactOfOrderGe α β t₀ s₀ k` and `¬ HasContactOfOrderGe α β t₀ s₀ (k + 1)`. -/
theorem curveContactOrder_eq_coe_iff {α β : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ} (hp : α t₀ = β s₀) {k : ℕ} :
    curveContactOrder α β t₀ s₀ = (k : ℕ∞) ↔
      HasContactOfOrderGe α β t₀ s₀ k ∧ ¬ HasContactOfOrderGe α β t₀ s₀ (k + 1) := by
  constructor
  · intro h
    have hle : (k : ℕ∞) ≤ curveContactOrder α β t₀ s₀ := h.ge
    have hnot : ¬ (k + 1 : ℕ∞) ≤ curveContactOrder α β t₀ s₀ := by
      rw [h]
      exact not_le_of_gt (by norm_cast; omega)
    exact ⟨(le_curveContactOrder_iff hp).mp hle,
      mt (le_curveContactOrder_iff hp).mpr hnot⟩
  · rintro ⟨hk, hk1⟩
    refine le_antisymm ?_ ((le_curveContactOrder_iff hp).mpr hk)
    exact iInf₂_le k hk1

/-- Two locally agreeing curves have infinite contact order. -/
theorem curveContactOrder_eq_top_of_eventuallyEq {α β : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (hev : (fun t ↦ α (t₀ + t)) =ᶠ[𝓝 0] fun t ↦ β (s₀ + t)) :
    curveContactOrder α β t₀ s₀ = ⊤ := by
  rw [eq_top_iff]
  refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
  exfalso
  apply hk
  let ρ : ℝ → ℝ := fun t ↦ s₀ + (t - t₀)
  refine ⟨ρ, contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const), by simp [ρ], ?_, ?_⟩
  · have hd : HasDerivAt ρ 1 t₀ := ((hasDerivAt_id t₀).sub_const t₀).const_add s₀
    rw [hd.deriv]
    exact one_ne_zero
  · intro j _
    have heq : α =ᶠ[𝓝 t₀] β ∘ ρ := by
      have hshift : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ t - t₀) t₀ := continuousAt_id.sub_const t₀
        simpa [ContinuousAt, sub_self] using hcont
      filter_upwards [hshift.eventually hev] with t ht
      simpa [ρ, Function.comp_apply] using ht
    exact heq.iteratedDeriv_eq j

/-! #### Taylor little-o equivalence for jet matching and composition invariance -/

private theorem contDiffAt_taylor_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t₀ : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f t₀) :
    (fun t ↦ f t - taylorWithinEval f n Set.univ t₀ t) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ n := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hfB : ContDiffOn ℝ n f (Metric.ball t₀ r) := hfU.mono hrU
  have ho := taylor_isLittleO (convex_ball t₀ r) (Metric.mem_ball_self hr) hfB
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds t₀ hr)] at ho
  have hteq : taylorWithinEval f n (Metric.ball t₀ r) t₀ = taylorWithinEval f n Set.univ t₀ := by
    funext t
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : (k : ℕ∞ω) ≤ n := mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [iteratedDerivWithin_eq_iteratedDeriv (Metric.isOpen_ball.uniqueDiffOn)
      (hf.of_le hk') (Metric.mem_ball_self hr)]
  rwa [hteq] at ho

private theorem iteratedDeriv_eq_zero_of_isLittleO_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ → E} {t₀ : ℝ} {n : ℕ} (hh : ContDiffAt ℝ n h t₀)
    (ho : h =o[𝓝 t₀] fun t ↦ (t - t₀) ^ n) :
    ∀ j ≤ n, iteratedDeriv j h t₀ = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjn
    have hpow : (fun t : ℝ ↦ (t - t₀) ^ n) =O[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ j := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      have hdist : ‖t - t₀‖ ≤ 1 := by
        simpa [Real.dist_eq, Real.norm_eq_abs] using (Metric.mem_ball.mp ht).le
      simpa only [one_mul, norm_pow] using pow_le_pow_of_le_one (norm_nonneg _) hdist hjn
    have hoj : h =o[𝓝 t₀] fun t ↦ (t - t₀) ^ j := ho.trans_isBigO hpow
    have htoj := contDiffAt_taylor_isLittleO (hh.of_le (by exact_mod_cast hjn))
    have hsub : taylorWithinEval h j Set.univ t₀ =o[𝓝 t₀] fun t ↦ (t - t₀) ^ j := by
      simpa using hoj.sub htoj
    have hpoly : ∀ t : ℝ, taylorWithinEval h j Set.univ t₀ t =
        ((j ! : ℝ)⁻¹ * (t - t₀) ^ j) • iteratedDeriv j h t₀ := by
      intro t
      rw [taylor_within_apply, Finset.sum_range_succ, iteratedDerivWithin_univ]
      have hzero : ∑ k ∈ Finset.range j,
          ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDerivWithin k h Set.univ t₀ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k < j := Finset.mem_range.mp hk
        rw [iteratedDerivWithin_univ, ih k hkj (hkj.le.trans hjn), smul_zero]
      rw [hzero, zero_add]
    let c : E := ((j ! : ℝ)⁻¹ : ℝ) • iteratedDeriv j h t₀
    have hc_zero : c = 0 := by
      by_contra hc
      have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hbd := hsub.bound (half_pos hcn)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hbd
      have hhalf : dist (t₀ + δ / 2) t₀ < δ := by
        simp only [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδpos)]
        exact half_lt_self hδpos
      have hle := hδ hhalf
      rw [hpoly (t₀ + δ / 2), show t₀ + δ / 2 - t₀ = δ / 2 by ring,
        mul_comm, mul_smul, norm_smul] at hle
      change ‖(δ / 2) ^ j‖ * ‖c‖ ≤ (‖c‖ / 2) * ‖(δ / 2) ^ j‖ at hle
      have hpowpos : 0 < ‖(δ / 2) ^ j‖ := by
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_pos (abs_pos.mpr (half_pos hδpos).ne') j
      nlinarith
    have hfac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hmul := congrArg (fun x : E ↦ (j ! : ℝ) • x) hc_zero
    simpa only [c, smul_smul, mul_inv_cancel₀ hfac, one_smul, smul_zero] using hmul

/-- Two `C^k` curves at `t₀` have identical iterated derivatives up to order `k` if and only if
their difference is `o((t - t₀)^k)` as `t → t₀`. -/
private theorem iteratedDeriv_eq_iff_sub_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₁ f₂ : ℝ → E} {t₀ : ℝ} {k : ℕ}
    (hf₁ : ContDiffAt ℝ k f₁ t₀) (hf₂ : ContDiffAt ℝ k f₂ t₀) :
    (∀ j ≤ k, iteratedDeriv j f₁ t₀ = iteratedDeriv j f₂ t₀) ↔
      (fun t ↦ f₁ t - f₂ t) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ k := by
  constructor
  · intro heq
    have hteq : taylorWithinEval f₁ k Set.univ t₀ = taylorWithinEval f₂ k Set.univ t₀ := by
      funext t
      simp only [taylor_within_apply, iteratedDerivWithin_univ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [heq j hjk]
    have hsub := (contDiffAt_taylor_isLittleO hf₁).sub (contDiffAt_taylor_isLittleO hf₂)
    simpa [hteq] using hsub
  · intro ho j hj
    have hz := iteratedDeriv_eq_zero_of_isLittleO_pow (hf₁.sub hf₂) ho j hj
    have h1j : ContDiffAt ℝ j f₁ t₀ := hf₁.of_le (by exact_mod_cast hj)
    have h2j : ContDiffAt ℝ j f₂ t₀ := hf₂.of_le (by exact_mod_cast hj)
    rw [iteratedDeriv_fun_sub h1j h2j] at hz
    exact sub_eq_zero.mp hz

/-- Post-composition by a `C^(max 1 k)` map preserves `k`-jet agreement at `t₀`. -/
theorem iteratedDeriv_comp_left_eq_of_iteratedDeriv_eq {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f₁ f₂ : ℝ → E} {F : E → E'} {t₀ : ℝ} {k : ℕ}
    (hf₁ : ContDiffAt ℝ k f₁ t₀) (hf₂ : ContDiffAt ℝ k f₂ t₀)
    (hF : ContDiffAt ℝ ((max 1 k : ℕ) : WithTop ℕ∞) F (f₁ t₀))
    (heq : ∀ j ≤ k, iteratedDeriv j f₁ t₀ = iteratedDeriv j f₂ t₀) :
    ∀ j ≤ k, iteratedDeriv j (F ∘ f₁) t₀ = iteratedDeriv j (F ∘ f₂) t₀ := by
  have h0 : f₁ t₀ = f₂ t₀ := by simpa [iteratedDeriv_zero] using heq 0 (Nat.zero_le k)
  have ho : (fun t ↦ f₁ t - f₂ t) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ k :=
    (iteratedDeriv_eq_iff_sub_isLittleO hf₁ hf₂).mp heq
  have hF1 : ContDiffAt ℝ 1 F (f₁ t₀) := hF.of_le (by exact_mod_cast le_max_left 1 k)
  have hFk : ContDiffAt ℝ k F (f₁ t₀) := hF.of_le (by exact_mod_cast le_max_right 1 k)
  obtain ⟨K, s, hs, hLip⟩ := hF1.exists_lipschitzOnWith
  have hf1_ev : ∀ᶠ t in 𝓝 t₀, f₁ t ∈ s := hf₁.continuousAt.preimage_mem_nhds hs
  have hf2_ev : ∀ᶠ t in 𝓝 t₀, f₂ t ∈ s := by
    rw [h0] at hs
    exact hf₂.continuousAt.preimage_mem_nhds hs
  have hBigO : (fun t ↦ F (f₁ t) - F (f₂ t)) =O[𝓝 t₀] fun t ↦ f₁ t - f₂ t := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨K, ?_⟩
    filter_upwards [hf1_ev, hf2_ev] with t ht1 ht2
    simpa only [← dist_eq_norm] using hLip.dist_le_mul (f₁ t) ht1 (f₂ t) ht2
  have hoF : (fun t ↦ F (f₁ t) - F (f₂ t)) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ k :=
    hBigO.trans_isLittleO ho
  exact (iteratedDeriv_eq_iff_sub_isLittleO (hFk.comp t₀ hf₁)
    ((h0 ▸ hFk).comp t₀ hf₂)).mpr hoF

/-- Pre-composition by a `C^(max 1 k)` reparametrization preserves `k`-jet agreement. -/
theorem iteratedDeriv_comp_right_eq_of_iteratedDeriv_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₁ f₂ : ℝ → E} {ψ : ℝ → ℝ} {t₀ s₀ : ℝ} {k : ℕ}
    (hf₁ : ContDiffAt ℝ k f₁ t₀) (hf₂ : ContDiffAt ℝ k f₂ t₀)
    (hψ : ContDiffAt ℝ ((max 1 k : ℕ) : WithTop ℕ∞) ψ s₀) (hψ0 : ψ s₀ = t₀)
    (heq : ∀ j ≤ k, iteratedDeriv j f₁ t₀ = iteratedDeriv j f₂ t₀) :
    ∀ j ≤ k, iteratedDeriv j (f₁ ∘ ψ) s₀ = iteratedDeriv j (f₂ ∘ ψ) s₀ := by
  have ho : (fun t ↦ f₁ t - f₂ t) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ k :=
    (iteratedDeriv_eq_iff_sub_isLittleO hf₁ hf₂).mp heq
  have hoψ : (fun s ↦ f₁ (ψ s) - f₂ (ψ s)) =o[𝓝 s₀] fun s ↦ (ψ s - t₀) ^ k :=
    ho.comp_tendsto (hψ0 ▸ hψ.continuousAt)
  have hψ1 : ContDiffAt ℝ 1 ψ s₀ := hψ.of_le (by exact_mod_cast le_max_left 1 k)
  have hψk : ContDiffAt ℝ k ψ s₀ := hψ.of_le (by exact_mod_cast le_max_right 1 k)
  obtain ⟨K, u, hu, hLip⟩ := hψ1.exists_lipschitzOnWith
  have hpowBigO : (fun s ↦ (ψ s - t₀) ^ k) =O[𝓝 s₀] fun s ↦ (s - s₀) ^ k := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(K : ℝ) ^ k, ?_⟩
    filter_upwards [hu] with s hs
    have hdist : ‖ψ s - t₀‖ ≤ (K : ℝ) * ‖s - s₀‖ := by
      simpa only [← dist_eq_norm, hψ0] using hLip.dist_le_mul s hs s₀ (mem_of_mem_nhds hu)
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hdist k
    simpa only [norm_pow, mul_pow] using hpow
  have ho_final : (fun s ↦ f₁ (ψ s) - f₂ (ψ s)) =o[𝓝 s₀] fun s ↦ (s - s₀) ^ k :=
    hoψ.trans_isBigO hpowBigO
  exact (iteratedDeriv_eq_iff_sub_isLittleO ((hψ0 ▸ hf₁).comp s₀ hψk)
    ((hψ0 ▸ hf₂).comp s₀ hψk)).mpr ho_final

private def equivOfMulNeZero (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp [smul_eq_mul, inv_mul_cancel_left₀ hc])
    (fun x ↦ by simp [smul_eq_mul, mul_inv_cancel_left₀ hc])

private def equivOfDetNeZero (w₁ w₂ g₁ g₂ : ℝ) (hdet : w₁ * g₂ - w₂ * g₁ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let det := w₁ * g₂ - w₂ * g₁
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (w₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + w₂ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((g₂ / det) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-w₂ / det) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-g₁ / det) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (w₁ / det) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  ContinuousLinearEquiv.equivOfInverse L R
    (fun v ↦ by
      have hd : det ≠ 0 := hdet
      apply Prod.ext <;>
        simp only [L, R, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
        field_simp [hd] <;> dsimp [det] <;> ring)
    (fun v ↦ by
      have hd : det ≠ 0 := hdet
      apply Prod.ext <;>
        simp only [L, R, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
        field_simp [hd] <;> dsimp [det] <;> ring)

/-- Contact of order `≥ k` is symmetric for `C^(k+1)` curves. -/
theorem HasContactOfOrderGe.symm {α β : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ} {k : ℕ}
    (hα : ContDiffAt ℝ (k + 1) α t₀) (hβ : ContDiffAt ℝ (k + 1) β s₀)
    (h : HasContactOfOrderGe α β t₀ s₀ k) :
    HasContactOfOrderGe β α s₀ t₀ k := by
  obtain ⟨ρ, hρ, hρ0, hρd, heq⟩ := h
  let dρ := equivOfMulNeZero (deriv ρ t₀) hρd
  have hdρ : HasFDerivAt ρ (dρ : ℝ →L[ℝ] ℝ) t₀ := by
    have hda : HasDerivAt ρ (deriv ρ t₀) t₀ :=
      (hρ.differentiableAt (by simp)).hasDerivAt
    convert hda.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [dρ, equivOfMulNeZero, smul_eq_mul, mul_comm]
  have hne : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hρ.localInverse hdρ hne
  have hψ_at : ψ s₀ = t₀ := by simpa [ψ, hρ0] using hρ.localInverse_apply_image hdρ hne
  have hψ_smooth : ContDiffAt ℝ (k + 1) ψ s₀ := by
    simpa [ψ, hρ0] using hρ.to_localInverse hdρ hne
  have hψ_ev : ∀ᶠ s in 𝓝 s₀, ρ (ψ s) = s := by
    simpa only [ψ, ContDiffAt.localInverse, hρ0] using
      (hρ.hasStrictFDerivAt hdρ hne).eventually_right_inverse
  have hψ_deriv : deriv ψ s₀ ≠ 0 := by
    have hs := ((hρ.hasStrictFDerivAt hdρ hne).to_localInverse).hasFDerivAt.hasDerivAt.deriv
    have hev : (dρ.symm : ℝ →L[ℝ] ℝ) 1 = (deriv ρ t₀)⁻¹ := by
      simp [dρ, equivOfMulNeZero, smul_eq_mul]
    rw [hρ0] at hs
    change deriv (hρ.localInverse hdρ hne) s₀ ≠ 0
    dsimp only [ContDiffAt.localInverse]
    rw [hs, hev]
    exact inv_ne_zero hρd
  refine ⟨ψ, hψ_smooth, hψ_at, hψ_deriv, fun j hj ↦ ?_⟩
  have hcomp := iteratedDeriv_comp_right_eq_of_iteratedDeriv_eq
    (hα.of_le (by exact_mod_cast Nat.le_succ k))
    ((hρ0 ▸ hβ.of_le (by exact_mod_cast Nat.le_succ k)).comp t₀
      (hρ.of_le (by exact_mod_cast Nat.le_succ k)))
    (hψ_smooth.of_le (by exact_mod_cast show max 1 k ≤ k + 1 by omega)) hψ_at heq j hj
  have hβeq : (β ∘ ρ) ∘ ψ =ᶠ[𝓝 s₀] β := by
    filter_upwards [hψ_ev] with s hs
    simp [Function.comp_apply, hs]
  rw [hβeq.iteratedDeriv_eq j] at hcomp
  exact hcomp.symm

/-- Contact of order `≥ k` for graphs `(t, u t)` and `(t, v t)` at `(x₀, u x₀) = (x₀, v x₀)` is
equivalent to equality of derivatives `iteratedDeriv j u x₀ = iteratedDeriv j v x₀` for `j ≤ k`. -/
theorem hasContactOfOrderGe_graph_iff {u v : ℝ → ℝ} {x₀ : ℝ} {k : ℕ}
    (hu : ContDiffAt ℝ (k + 1) u x₀) (hv : ContDiffAt ℝ (k + 1) v x₀) :
    HasContactOfOrderGe (fun t ↦ (t, u t)) (fun t ↦ (t, v t)) x₀ x₀ k ↔
      ∀ j ≤ k, iteratedDeriv j u x₀ = iteratedDeriv j v x₀ := by
  constructor
  · rintro ⟨ρ, hρ, hρ0, _, heq⟩
    have hαk : ContDiffAt ℝ k (fun t ↦ (t, u t)) x₀ :=
      (contDiffAt_id.prodMk hu).of_le (by exact_mod_cast Nat.le_succ k)
    have hβk : ContDiffAt ℝ k (fun t ↦ (ρ t, v (ρ t))) x₀ :=
      ((hρ.prodMk ((hρ0 ▸ hv).comp x₀ hρ)).of_le (by exact_mod_cast Nat.le_succ k))
    have hfst : ∀ j ≤ k, iteratedDeriv j (fun t : ℝ ↦ t) x₀ = iteratedDeriv j ρ x₀ := by
      have hf := iteratedDeriv_comp_left_eq_of_iteratedDeriv_eq hαk hβk
        (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt heq
      simpa [Function.comp_def] using hf
    have hsnd : ∀ j ≤ k, iteratedDeriv j u x₀ = iteratedDeriv j (v ∘ ρ) x₀ := by
      simpa [Function.comp_def] using iteratedDeriv_comp_left_eq_of_iteratedDeriv_eq hαk hβk
        (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt heq
    have hvcomp := iteratedDeriv_comp_left_eq_of_iteratedDeriv_eq
      ((contDiffAt_id : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t) x₀).of_le (by simp))
      (hρ.of_le (by exact_mod_cast Nat.le_succ k))
      (hv.of_le (by exact_mod_cast show max 1 k ≤ k + 1 by omega)) hfst
    intro j hj
    exact (hsnd j hj).trans (hvcomp j hj).symm
  · intro heq
    refine ⟨id, contDiffAt_id, rfl, by simp, fun j hj ↦ ?_⟩
    have houv : (fun t ↦ (t, u t) - (t, v t)) =o[𝓝 x₀] fun t ↦ (t - x₀) ^ k := by
      have ho := (iteratedDeriv_eq_iff_sub_isLittleO
        (hu.of_le (by exact_mod_cast Nat.le_succ k))
        (hv.of_le (by exact_mod_cast Nat.le_succ k))).mp heq
      have hinr := ((ContinuousLinearMap.inr ℝ ℝ ℝ).isBigO_comp (fun t ↦ u t - v t)
        (𝓝 x₀)).trans_isLittleO ho
      simpa only [Function.comp_apply, ContinuousLinearMap.inr_apply, Prod.mk_sub_mk,
        sub_self] using hinr
    exact (iteratedDeriv_eq_iff_sub_isLittleO
      ((contDiffAt_id.prodMk hu).of_le (by exact_mod_cast Nat.le_succ k))
      ((contDiffAt_id.prodMk hv).of_le (by exact_mod_cast Nat.le_succ k))).mpr houv j hj

/-- For smooth graphs `(t, u t)` and `(t, v t)` meeting at `(x₀, u x₀) = (x₀, v x₀)`, their
contact order is the least `k` where `iteratedDeriv (k + 1) u x₀ ≠ iteratedDeriv (k + 1) v x₀`
(or `⊤` if all derivatives agree). -/
theorem curveContactOrder_graph_eq_coe_iff {u v : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiffAt ℝ ∞ u x₀) (hv : ContDiffAt ℝ ∞ v x₀) (h0 : u x₀ = v x₀) {k : ℕ} :
    curveContactOrder (fun t ↦ (t, u t)) (fun t ↦ (t, v t)) x₀ x₀ = (k : ℕ∞) ↔
      (∀ j ≤ k, iteratedDeriv j u x₀ = iteratedDeriv j v x₀) ∧
        iteratedDeriv (k + 1) u x₀ ≠ iteratedDeriv (k + 1) v x₀ := by
  have hp : (fun t : ℝ ↦ (t, u t)) x₀ = (fun t : ℝ ↦ (t, v t)) x₀ := Prod.ext rfl h0
  rw [curveContactOrder_eq_coe_iff (α := fun t ↦ (t, u t)) (β := fun t ↦ (t, v t)) hp,
    hasContactOfOrderGe_graph_iff (hu.of_le (by simp)) (hv.of_le (by simp)),
    hasContactOfOrderGe_graph_iff (hu.of_le (by simp)) (hv.of_le (by simp))]
  constructor
  · rintro ⟨hk, hk1⟩
    refine ⟨hk, ?_⟩
    intro heq
    apply hk1
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact heq
    · exact hk j (Nat.lt_succ_iff.mp hlt)
  · rintro ⟨hk, hne⟩
    exact ⟨hk, fun h ↦ hne (h (k + 1) le_rfl)⟩

private theorem exists_straightening_localInverse {G : ℝ × ℝ → ℝ} {β : ℝ → ℝ × ℝ}
    {p : ℝ × ℝ} {s₀ c : ℝ} (hG : ContDiffAt ℝ ∞ G p) (hβ : ContDiffAt ℝ ∞ β s₀)
    (hp : p = β s₀) (hβd : deriv β s₀ ≠ 0) (hGd : fderiv ℝ G p ≠ 0)
    (hlevel : (fun s ↦ G (β s)) =ᶠ[𝓝 s₀] fun _ ↦ c) :
    ∃ (L : (ℝ × ℝ) →L[ℝ] ℝ) (ψInv : ℝ × ℝ → ℝ × ℝ),
      ContDiffAt ℝ ∞ (fun z ↦ (L (z - p), G z - c)) p ∧
      ContDiffAt ℝ ∞ ψInv (0, 0) ∧
      (L (p - p), G p - c) = (0, 0) ∧
      (∀ᶠ z in 𝓝 p, ψInv (L (z - p), G z - c) = z) ∧
      L (deriv β s₀) ≠ 0 ∧
      (∀ v : ℝ × ℝ, L v = 0 → fderiv ℝ G p v = 0 → v = 0) := by
  have hc_val : G p = c := by simpa [hp] using hlevel.self_of_nhds
  let w := deriv β s₀
  let g₁ := fderiv ℝ G p (1, 0)
  let g₂ := fderiv ℝ G p (0, 1)
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hGp : ContDiffAt ℝ ∞ G (β s₀) := hp ▸ hG
  have hGw : fderiv ℝ G p w = 0 := by
    have hgβ : HasDerivAt (fun s ↦ G (β s)) (fderiv ℝ G (β s₀) (deriv β s₀)) s₀ :=
      (hGp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀
        ((hβ.differentiableAt (by simp)).hasDerivAt)
    rw [← hp] at hgβ
    exact hgβ.unique ((hasDerivAt_const s₀ c).congr_of_eventuallyEq hlevel)
  have hG_split : ∀ v : ℝ × ℝ, fderiv ℝ G p v = g₁ * v.1 + g₂ * v.2 := fun v ↦ by
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hgw0 : g₁ * w.1 + g₂ * w.2 = 0 := by simpa [hG_split w] using hGw
  have hw0 : w.1 ^ 2 + w.2 ^ 2 > 0 := by
    by_contra! hle
    have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact hβd (Prod.ext h1 h2)
  have hg0 : g₁ ^ 2 + g₂ ^ 2 > 0 := by
    by_contra! hle
    apply hGd
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ G p v = 0
    rw [hG_split v, show g₁ = 0 by nlinarith [sq_nonneg g₁, sq_nonneg g₂],
      show g₂ = 0 by nlinarith [sq_nonneg g₁, sq_nonneg g₂]]
    ring
  have hdet : w.1 * g₂ - w.2 * g₁ ≠ 0 := by
    have hid : (w.1 * g₂ - w.2 * g₁) ^ 2 + (g₁ * w.1 + g₂ * w.2) ^ 2 =
        (w.1 ^ 2 + w.2 ^ 2) * (g₁ ^ 2 + g₂ ^ 2) := by ring
    rw [hgw0, zero_pow two_ne_zero, add_zero] at hid
    have hsq : (w.1 * g₂ - w.2 * g₁) ^ 2 > 0 := hid ▸ mul_pos hw0 hg0
    intro hz
    exact hsq.ne' (by rw [hz, zero_pow two_ne_zero])
  let dΨ := equivOfDetNeZero w.1 w.2 g₁ g₂ hdet
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (L (z - p), G z - c)
  have hΨ_smooth : ContDiffAt ℝ ∞ Ψ p :=
    ((L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt).prodMk (hG.sub contDiffAt_const)
  have hΨ_deriv : HasFDerivAt Ψ (dΨ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    have hL' : HasFDerivAt (fun z ↦ L (z - p)) L p := by
      have h1 := L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h1
    have hG' : HasFDerivAt (fun z ↦ G z - c) (fderiv ℝ G p) p :=
      ((hG.differentiableAt (by simp)).hasFDerivAt).sub_const c
    refine (hL'.prodMk hG').congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    have hfv : (ContinuousLinearMap.prod L (fderiv ℝ G p)) v = (L v, fderiv ℝ G p v) := rfl
    rw [hfv]
    apply Prod.ext <;> simp [dΨ, equivOfDetNeZero, L, hG_split v, smul_eq_mul]
  let ψInv := hΨ_smooth.localInverse hΨ_deriv (by simp)
  have hΨp : Ψ p = (0, 0) := by simp [Ψ, hc_val]
  have hψInv_smooth : ContDiffAt ℝ ∞ ψInv (0, 0) := by
    simpa [ψInv, hΨp] using hΨ_smooth.to_localInverse hΨ_deriv (by simp)
  refine ⟨L, ψInv, hΨ_smooth, hψInv_smooth, hΨp,
    (hΨ_smooth.hasStrictFDerivAt hΨ_deriv (by simp)).eventually_left_inverse, ?_,
    fun v hLv hGv ↦ ?_⟩
  · simp only [L, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    nlinarith
  · have hdΨv : dΨ v = (0, 0) := by
      apply Prod.ext
      · simpa [dΨ, equivOfDetNeZero, L] using hLv
      · simpa [dΨ, equivOfDetNeZero, hG_split] using hGv
    rw [← Prod.zero_eq_mk] at hdΨv
    simpa only [map_zero, ContinuousLinearEquiv.symm_apply_apply] using congrArg dΨ.symm hdΨv

private theorem hasContactOfOrderGe_succ_of_levelCurve_vanishing {G : ℝ × ℝ → ℝ}
    {α β : ℝ → ℝ × ℝ} {t₀ s₀ c : ℝ} (hG : ContDiffAt ℝ ∞ G (α t₀))
    (hα : ContDiffAt ℝ ∞ α t₀) (hβ : ContDiffAt ℝ ∞ β s₀) (hp : α t₀ = β s₀)
    (hαd : deriv α t₀ ≠ 0) (hβd : deriv β s₀ ≠ 0) (hGd : fderiv ℝ G (α t₀) ≠ 0)
    (hlevel : (fun s ↦ G (β s)) =ᶠ[𝓝 s₀] fun _ ↦ c) (k : ℕ)
    (hvan : ∀ j ≤ k + 1, iteratedDeriv j (fun t ↦ G (α t) - c) t₀ = 0) :
    HasContactOfOrderGe α β t₀ s₀ (k + 1) := by
  let p := α t₀
  obtain ⟨L, ψInv, hΨ_smooth, hψInv_smooth, hΨp, hψInv_ev, hLw, hLdG_inj⟩ :=
    exists_straightening_localInverse hG hβ hp hβd hGd hlevel
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (L (z - p), G z - c)
  let hβL : ℝ → ℝ := fun s ↦ L (β s - p)
  have hβL_smooth : ContDiffAt ℝ ∞ hβL s₀ := L.contDiff.contDiffAt.comp s₀ (hβ.sub contDiffAt_const)
  let dLβ := equivOfMulNeZero (L (deriv β s₀)) hLw
  have hdLβ : HasFDerivAt hβL (dLβ : ℝ →L[ℝ] ℝ) s₀ := by
    have h1 : HasDerivAt hβL (L (deriv β s₀)) s₀ := by
      have hb := (hβ.differentiableAt (by simp)).hasDerivAt.sub_const p
      simpa only [hβL, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt s₀ hb
    convert h1.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [dLβ, equivOfMulNeZero, smul_eq_mul, mul_comm]
  have hβL0 : hβL s₀ = 0 := by simp [hβL, p, hp]
  let τ := hβL_smooth.localInverse hdLβ (by simp)
  have hτ0 : τ 0 = s₀ := by simpa [τ, hβL0] using hβL_smooth.localInverse_apply_image hdLβ (by simp)
  have hτ_smooth : ContDiffAt ℝ ∞ τ 0 := by
    simpa [τ, hβL0] using hβL_smooth.to_localInverse hdLβ (by simp)
  have hτ_ev : ∀ᶠ u in 𝓝 0, hβL (τ u) = u := by
    simpa only [τ, ContDiffAt.localInverse, hβL0] using
      (hβL_smooth.hasStrictFDerivAt hdLβ (by simp)).eventually_right_inverse
  have hτd : deriv τ 0 ≠ 0 := by
    have hsd :=
      ((hβL_smooth.hasStrictFDerivAt hdLβ (by simp)).to_localInverse).hasFDerivAt.hasDerivAt.deriv
    have hev : (dLβ.symm : ℝ →L[ℝ] ℝ) 1 = (L (deriv β s₀))⁻¹ := by
      simp [dLβ, equivOfMulNeZero, smul_eq_mul]
    rw [hβL0] at hsd
    change deriv (hβL_smooth.localInverse hdLβ (by simp)) 0 ≠ 0
    dsimp only [ContDiffAt.localInverse]
    rw [hsd, hev]
    exact inv_ne_zero hLw
  let hαL : ℝ → ℝ := fun t ↦ L (α t - p)
  have hαL_smooth : ContDiffAt ℝ ∞ hαL t₀ := L.contDiff.contDiffAt.comp t₀ (hα.sub contDiffAt_const)
  have hGαd : fderiv ℝ G p (deriv α t₀) = 0 := by
    have h1 : deriv (fun t ↦ G (α t) - c) t₀ = 0 := by
      simpa [iteratedDeriv_one] using hvan 1 (by omega)
    have hd := ((hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
      ((hα.differentiableAt (by simp)).hasDerivAt)).sub_const c
    simpa [p] using hd.deriv.symm.trans h1
  have hLαd : deriv hαL t₀ ≠ 0 := by
    have hd : HasDerivAt hαL (L (deriv α t₀)) t₀ := by
      have ha := (hα.differentiableAt (by simp)).hasDerivAt.sub_const p
      simpa only [hαL, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt t₀ ha
    rw [hd.deriv]
    intro hL0
    exact hαd (hLdG_inj (deriv α t₀) hL0 hGαd)
  let ρ : ℝ → ℝ := fun t ↦ τ (hαL t)
  have hαL0 : hαL t₀ = 0 := by simp [hαL, p]
  have hρ_smooth : ContDiffAt ℝ ∞ ρ t₀ := (hαL0 ▸ hτ_smooth).comp t₀ hαL_smooth
  have hρ0 : ρ t₀ = s₀ := by simp [ρ, hαL0, hτ0]
  have hρd : deriv ρ t₀ ≠ 0 := by
    have hd := ((hαL0 ▸ hτ_smooth).differentiableAt (by simp)).hasDerivAt.comp t₀
      ((hαL_smooth.differentiableAt (by simp)).hasDerivAt)
    change deriv (τ ∘ hαL) t₀ ≠ 0
    rw [hd.deriv, hαL0]
    exact mul_ne_zero hτd hLαd
  have hΨα : ContDiffAt ℝ (k + 1) (Ψ ∘ α) t₀ := (hΨ_smooth.comp t₀ hα).of_le (by simp)
  have hΨβ : ContDiffAt ℝ (k + 1) (Ψ ∘ (β ∘ ρ)) t₀ := by
    have hΨ_at_β : ContDiffAt ℝ ∞ Ψ ((β ∘ ρ) t₀) := by
      rw [Function.comp_apply, hρ0, ← hp]
      exact hΨ_smooth
    exact (hΨ_at_β.comp t₀ ((hρ0 ▸ hβ).comp t₀ hρ_smooth)).of_le (by simp)
  have hΨ_match : ∀ j ≤ k + 1, iteratedDeriv j (Ψ ∘ α) t₀ = iteratedDeriv j (Ψ ∘ (β ∘ ρ)) t₀ := by
    have hαL_ten : Tendsto hαL (𝓝 t₀) (𝓝 0) := hαL0 ▸ hαL_smooth.continuousAt
    have hρ_ten : Tendsto ρ (𝓝 t₀) (𝓝 s₀) := hρ0 ▸ hρ_smooth.continuousAt
    have hΨdiff : (fun t ↦ Ψ (α t) - Ψ (β (ρ t))) =ᶠ[𝓝 t₀] fun t ↦ (0, G (α t) - c) := by
      filter_upwards [hαL_ten.eventually hτ_ev, hρ_ten.eventually hlevel] with t ht1 ht2
      have hL : L (α t - p) = L (β (ρ t) - p) := by
        have ht1' : hβL (τ (hαL t)) = hαL t := ht1
        simpa [hβL, hαL, ρ] using ht1'.symm
      simp only [Ψ, Prod.mk_sub_mk, hL, sub_self, ht2]
      ext <;> simp
    have hG0_o : (fun t ↦ (0, G (α t) - c) : ℝ → ℝ × ℝ) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ (k + 1) := by
      have ho1 : (fun t ↦ ((fun z ↦ G z - c) ∘ α) t - (fun _ : ℝ ↦ (0 : ℝ)) t) =o[𝓝 t₀]
          fun t ↦ (t - t₀) ^ (k + 1) :=
        (iteratedDeriv_eq_iff_sub_isLittleO (((hG.sub contDiffAt_const).comp t₀ hα).of_le (by simp))
          contDiffAt_const).mp fun j hj ↦ by
            have hz := hvan j hj
            simp only [Function.comp_def] at hz ⊢
            rw [hz]
            cases j <;> simp
      have ho1' : (fun t ↦ G (α t) - c) =o[𝓝 t₀] fun t ↦ (t - t₀) ^ (k + 1) := by simpa using ho1
      have ho_inr := ((ContinuousLinearMap.inr ℝ ℝ ℝ).isBigO_comp
        (fun t ↦ G (α t) - c) (𝓝 t₀)).trans_isLittleO ho1'
      simpa only [Function.comp_apply, ContinuousLinearMap.inr_apply] using ho_inr
    exact (iteratedDeriv_eq_iff_sub_isLittleO hΨα hΨβ).mpr
      (hG0_o.congr' hΨdiff.symm EventuallyEq.rfl)
  have hψΨα : ψInv ∘ (Ψ ∘ α) =ᶠ[𝓝 t₀] α := hα.continuousAt.eventually hψInv_ev
  have hψΨβ : ψInv ∘ (Ψ ∘ (β ∘ ρ)) =ᶠ[𝓝 t₀] β ∘ ρ := by
    have hten : Tendsto (β ∘ ρ) (𝓝 t₀) (𝓝 p) := by
      have h1 : ContinuousAt (β ∘ ρ) t₀ := ((hρ0 ▸ hβ).comp t₀ hρ_smooth).continuousAt
      simpa [Function.comp_apply, hρ0, ← hp, p] using h1.tendsto
    exact hten.eventually hψInv_ev
  refine ⟨ρ, hρ_smooth.of_le (by simp), hρ0, hρd, fun j hj ↦ ?_⟩
  have hcomp := iteratedDeriv_comp_left_eq_of_iteratedDeriv_eq hΨα hΨβ
    ((hΨp ▸ hψInv_smooth).of_le (by simp)) hΨ_match j hj
  rw [hψΨα.iteratedDeriv_eq j, hψΨβ.iteratedDeriv_eq j] at hcomp
  exact hcomp

/-- **Regular level-curve characterization of contact order**: if `β` is locally a level curve
`{G = c}` of a `C^∞` function `G` with `∇G(p) ≠ 0` and both `α, β` are regular at
`p = α t₀ = β s₀`, then `HasContactOfOrderGe α β t₀ s₀ k` holds if and only if `G(α(t)) - c`
vanishes to order `> k` at `t₀` (`∀ j ≤ k, iteratedDeriv j (fun t ↦ G (α t) - c) t₀ = 0`). -/
theorem hasContactOfOrderGe_iff_levelCurve_vanishing {G : ℝ × ℝ → ℝ} {α β : ℝ → ℝ × ℝ}
    {t₀ s₀ c : ℝ} (hG : ContDiffAt ℝ ∞ G (α t₀)) (hα : ContDiffAt ℝ ∞ α t₀)
    (hβ : ContDiffAt ℝ ∞ β s₀) (hp : α t₀ = β s₀) (hαd : deriv α t₀ ≠ 0)
    (hβd : deriv β s₀ ≠ 0) (hGd : fderiv ℝ G (α t₀) ≠ 0)
    (hlevel : (fun s ↦ G (β s)) =ᶠ[𝓝 s₀] fun _ ↦ c) (k : ℕ) :
    HasContactOfOrderGe α β t₀ s₀ k ↔
      ∀ j ≤ k, iteratedDeriv j (fun t ↦ G (α t) - c) t₀ = 0 := by
  let p := α t₀
  constructor
  · rintro ⟨ρ, hρ, hρ0, _, heq⟩ j hj
    have hGsub : ContDiffAt ℝ ((max 1 k : ℕ) : WithTop ℕ∞) (fun z ↦ G z - c) p :=
      (hG.sub contDiffAt_const).of_le (by simp)
    have hαk : ContDiffAt ℝ k α t₀ := hα.of_le (by simp)
    have hβk : ContDiffAt ℝ k (β ∘ ρ) t₀ :=
      ((hρ0 ▸ hβ).of_le (by simp)).comp t₀ (hρ.of_le (by exact_mod_cast Nat.le_succ k))
    have hcomp := iteratedDeriv_comp_left_eq_of_iteratedDeriv_eq hαk hβk hGsub heq j hj
    have hconst : (fun t ↦ G (β (ρ t)) - c) =ᶠ[𝓝 t₀] 0 := by
      have hten : Tendsto ρ (𝓝 t₀) (𝓝 s₀) := hρ0 ▸ hρ.continuousAt
      filter_upwards [hten.eventually hlevel] with t ht
      simp [ht]
    change iteratedDeriv j ((fun z ↦ G z - c) ∘ α) t₀ = 0
    rw [hcomp]
    change iteratedDeriv j (fun t ↦ G (β (ρ t)) - c) t₀ = 0
    rw [hconst.iteratedDeriv_eq j]
    simp
  · intro hvan
    cases k with
    | zero => exact (hasContactOfOrderGe_zero_iff α β t₀ s₀).mpr hp
    | succ k =>
      exact hasContactOfOrderGe_succ_of_levelCurve_vanishing hG hα hβ hp hαd hβd hGd
        hlevel k hvan

/-- If `G(α(t)) - c` vanishes to order at least `m` (every `j ≤ m`, or all `j` when `m = ⊤`)
at `t₀` along a regular level curve `β` of `G` with `∇G(p) ≠ 0`, then
`m ≤ curveContactOrder α β t₀ s₀`. -/
theorem le_curveContactOrder_of_levelCurve_vanishing {G : ℝ × ℝ → ℝ} {α β : ℝ → ℝ × ℝ}
    {t₀ s₀ c : ℝ} {m : ℕ∞} (hG : ContDiffAt ℝ ∞ G (α t₀)) (hα : ContDiffAt ℝ ∞ α t₀)
    (hβ : ContDiffAt ℝ ∞ β s₀) (hp : α t₀ = β s₀) (hαd : deriv α t₀ ≠ 0)
    (hβd : deriv β s₀ ≠ 0) (hGd : fderiv ℝ G (α t₀) ≠ 0)
    (hlevel : (fun s ↦ G (β s)) =ᶠ[𝓝 s₀] fun _ ↦ c)
    (hvan : ∀ j : ℕ, (j : ℕ∞) ≤ m → iteratedDeriv j (fun t ↦ G (α t) - c) t₀ = 0) :
    m ≤ curveContactOrder α β t₀ s₀ := by
  induction m using ENat.recTopCoe with
  | top =>
    rw [top_le_iff, eq_top_iff]
    refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
    exfalso
    apply hk
    exact (hasContactOfOrderGe_iff_levelCurve_vanishing hG hα hβ hp hαd hβd hGd hlevel
      (k + 1)).mpr fun j _ ↦ hvan j le_top
  | coe m =>
    rw [le_curveContactOrder_iff hp,
      hasContactOfOrderGe_iff_levelCurve_vanishing hG hα hβ hp hαd hβd hGd hlevel m]
    intro j hj
    exact hvan j (Nat.cast_le.mpr hj)

/-- When two regular curves have finite contact order `k` at `p = α t₀ = β s₀` and `β` is locally
a regular level set `{G = c}`, the `(k + 1)`-st derivative of `G ∘ α` at `t₀` is nonzero. -/
theorem exists_iteratedDeriv_comp_ne_zero_of_curveContactOrder_eq {G : ℝ × ℝ → ℝ}
    {α β : ℝ → ℝ × ℝ} {t₀ s₀ c : ℝ} {k : ℕ}
    (hG : ContDiffAt ℝ ∞ G (α t₀)) (hα : ContDiffAt ℝ ∞ α t₀)
    (hβ : ContDiffAt ℝ ∞ β s₀) (hp : α t₀ = β s₀) (hαd : deriv α t₀ ≠ 0)
    (hβd : deriv β s₀ ≠ 0) (hGd : fderiv ℝ G (α t₀) ≠ 0)
    (hlevel : (fun s ↦ G (β s)) =ᶠ[𝓝 s₀] fun _ ↦ c)
    (hord : curveContactOrder α β t₀ s₀ = (k : ℕ∞)) :
    iteratedDeriv (k + 1) (fun t ↦ G (α t) - c) t₀ ≠ 0 := by
  intro hk1
  have hiff := hasContactOfOrderGe_iff_levelCurve_vanishing hG hα hβ hp hαd hβd hGd hlevel
  obtain ⟨hk_ge, hk1_not⟩ := (curveContactOrder_eq_coe_iff hp).mp hord
  have hk_van := (hiff k).mp hk_ge
  apply hk1_not
  refine (hiff (k + 1)).mpr fun j hj ↦ ?_
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact hk1
  · exact hk_van j (Nat.lt_succ_iff.mp hlt)

end ContactOrder

end Papers.arxiv_1304_5772.SingularTwoWeb
