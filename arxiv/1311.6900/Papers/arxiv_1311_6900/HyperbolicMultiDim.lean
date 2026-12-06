module

public import Papers.arxiv_1311_6900.HyperbolicDG

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General-Dimension (`d = m + 1`) Continuous Hyperbolic Adjoint and dG Equivalence

General-dimension (`d = m + 1`, covering `d = 1, 2, 3`) formalization of Sections 2.3–2.4
(Eqs. (4)–(5), (8)–(11a), (13)–(14), lines 511–764) of L. C. Wilcox, G. Stadler, T. Bui-Thanh,
and O. Ghattas, *Discretely exact derivatives for hyperbolic PDE-constrained optimization problems
discretized by the discontinuous Galerkin method* (`arXiv:1311.6900v1`,
`dggradient_clean.tex`; public domain dedication
`https://creativecommons.org/licenses/publicdomain/`) on arbitrary bounded hyperrectangular domains
`Ω = [a, b] ⊆ ℝ^(m + 1)` under standard Lean axioms (see `Papers.arxiv_1311_6900.HyperbolicDomain`
for the general bounded `C^{k,γ}` open-domain counterpart on `Ω ⊆ ℝ^d`, `d ≥ 2`).

## Main declarations

- `boxFace`, `box_flux_div_ibp`: `d`-dimensional spatial flux-divergence integration by parts via
  Mathlib's Bochner divergence theorem.
- `dgWeakFormBox`, `dgStrongFormBox`, `dgWeakFormBox_eq_dgStrongFormBox`: equivalence of weak
  (Eq. (13)) and strong (Eq. (14)) dG forms on `[a, b] ⊆ ℝ^(m + 1)`.
- `costFunctionalBox`, `costFunctionalBoxLinearization`, `continuousLagrangianBox`,
  `continuousLagrangianVariationBox`, `continuousLagrangianParamDerivBox`,
  `hasDerivAt_continuousLagrangianBox_param`: Eqs. (4)–(5), (8), and concrete parameter variation
  Eq. (11a) in dimension `m + 1`.
- `continuous_lagrangian_variation_box_eq`,
  `continuous_lagrangian_variation_box_eq_zero_of_adjoint`: continuous hyperbolic adjoint
  stationarity (Eqs. (9), (10a)–(10c)) on `[a, b] ⊆ ℝ^(m + 1)`.
- `witness_dgWeakFormBox_eq_dgStrongFormBox_2D`,
  `witness_hasDerivAt_continuousLagrangianBox_param_2D`: concrete 2D witnesses.
-/

public section

namespace Papers.arxiv_1311_6900.Hyperbolic

open MeasureTheory
open scoped Matrix

section MultiDimBox

/-- Coordinate face `Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)` of a hyperrectangle
`[a, b] ⊆ ℝ^(m + 1)`. -/
@[expose] def boxFace {m : ℕ} (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : Set (Fin m → ℝ) :=
  Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)

private lemma boxIntervalIntegral_eq_zero_of_eqOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  have h : ∫ x in a..b, f x = ∫ _ in a..b, (0 : ℝ) := intervalIntegral.integral_congr hf
  rw [h, intervalIntegral.integral_zero]

/-- General-dimension (`d = m + 1`) spatial flux-divergence integration by parts on a box
`Ω = [a, b] ⊆ ℝ^(m + 1)` via Mathlib's Bochner divergence theorem. -/
theorem box_flux_div_ibp {m n : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    {A : Fin (m + 1) → (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {q p : (Fin (m + 1) → ℝ) → Fin n → ℝ}
    {Aq' : Fin (m + 1) → (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ))}
    {Wp' : (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hCont : ∀ i : Fin (m + 1), ContinuousOn
      (fun x ↦ dotProduct ((A i x).mulVec (q x)) ((W x).mulVec (p x))) (Set.Icc a b))
    (hAq : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), ∀ i : Fin (m + 1),
      HasFDerivAt (fun y ↦ (A i y).mulVec (q y)) (Aq' i x) x)
    (hWp : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      HasFDerivAt (fun y ↦ (W y).mulVec (p y)) (Wp' x) x)
    (hInt1 : IntegrableOn (fun x ↦ dotProduct (∑ i : Fin (m + 1), Aq' i x (Pi.single i 1))
      ((W x).mulVec (p x))) (Set.Icc a b))
    (hInt2 : IntegrableOn (fun x ↦ ∑ i : Fin (m + 1),
      dotProduct ((A i x).mulVec (q x)) (Wp' x (Pi.single i 1))) (Set.Icc a b)) :
    (∫ x in Set.Icc a b,
      dotProduct (∑ i : Fin (m + 1), Aq' i x (Pi.single i 1)) ((W x).mulVec (p x))) =
      (∑ i : Fin (m + 1),
        ((∫ y in boxFace a b i,
            dotProduct ((A i (i.insertNth (b i) y)).mulVec (q (i.insertNth (b i) y)))
              ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) -
          ∫ y in boxFace a b i,
            dotProduct ((A i (i.insertNth (a i) y)).mulVec (q (i.insertNth (a i) y)))
              ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y))))) -
      ∫ x in Set.Icc a b,
        ∑ i : Fin (m + 1), dotProduct ((A i x).mulVec (q x)) (Wp' x (Pi.single i 1)) := by
  let proj : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  let f : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i x ↦
    dotProduct ((A i x).mulVec (q x)) ((W x).mulVec (p x))
  let f' : Fin (m + 1) → (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] ℝ) := fun i x ↦
    ∑ k : Fin n,
      (((A i x).mulVec (q x) k) • ((proj k).comp (Wp' x)) +
       ((W x).mulVec (p x) k) • ((proj k).comp (Aq' i x)))
  have hDiff : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ (∅ : Set _),
      ∀ i : Fin (m + 1), HasFDerivAt (f i) (f' i x) x := by
    intro x hx i
    have hAqk : ∀ k : Fin n, HasFDerivAt (fun y ↦ ((A i y).mulVec (q y)) k)
        ((proj k).comp (Aq' i x)) x := fun k ↦ by
      simpa only [Function.comp_def, proj, ContinuousLinearMap.proj_apply] using
        (proj k).hasFDerivAt.comp x (hAq x hx.1 i)
    have hWpk : ∀ k : Fin n, HasFDerivAt (fun y ↦ ((W y).mulVec (p y)) k)
        ((proj k).comp (Wp' x)) x := fun k ↦ by
      simpa only [Function.comp_def, proj, ContinuousLinearMap.proj_apply] using
        (proj k).hasFDerivAt.comp x (hWp x hx.1)
    exact HasFDerivAt.fun_sum fun k _ ↦ (hAqk k).mul (hWpk k)
  have hDivEq : (fun x ↦ ∑ i : Fin (m + 1), f' i x (Pi.single i 1)) =
      fun x ↦ dotProduct (∑ i : Fin (m + 1), Aq' i x (Pi.single i 1)) ((W x).mulVec (p x)) +
        ∑ i : Fin (m + 1), dotProduct ((A i x).mulVec (q x)) (Wp' x (Pi.single i 1)) := by
    ext x
    have h1 : ∀ i : Fin (m + 1), f' i x (Pi.single i 1) =
        dotProduct (Aq' i x (Pi.single i 1)) ((W x).mulVec (p x)) +
          dotProduct ((A i x).mulVec (q x)) (Wp' x (Pi.single i 1)) := fun i ↦ by
      simp only [f', proj, Finset.sum_apply, smul_eq_mul, FunLike.coe_sum, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      rw [Finset.sum_add_distrib, add_comm]
      simp only [dotProduct]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [h1, Finset.sum_add_distrib, sum_dotProduct]
  have hDiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle f f' ∅
    Set.countable_empty hCont hDiff (by rw [hDivEq]; exact hInt1.add hInt2)
  rw [hDivEq, MeasureTheory.integral_add hInt1 hInt2] at hDiv
  dsimp only [f] at hDiv
  unfold boxFace
  linarith

/-- General-dimension (`d = m + 1`) elementwise weak-form dG operator on a box element
`Ω^e = [a, b] ⊆ ℝ^(m + 1)` (Eq. (13)). -/
@[expose] noncomputable def dgWeakFormBox {m n : ℕ} (a b : Fin (m + 1) → ℝ)
    (A : Fin (m + 1) → (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (q qt p : (Fin (m + 1) → ℝ) → Fin n → ℝ)
    (Wp' : (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ)))
    (F_dag_back F_dag_front : Fin (m + 1) → (Fin m → ℝ) → Fin n → ℝ) : ℝ :=
  (∫ x in Set.Icc a b,
    dotProduct (qt x) ((W x).mulVec (p x)) -
      ∑ i : Fin (m + 1), dotProduct ((A i x).mulVec (q x)) (Wp' x (Pi.single i 1))) +
    ∑ i : Fin (m + 1),
      ((∫ y in boxFace a b i,
          dotProduct (F_dag_front i y)
            ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) -
        ∫ y in boxFace a b i,
          dotProduct (F_dag_back i y)
            ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y))))

/-- General-dimension (`d = m + 1`) elementwise strong-form dG operator on a box element
`Ω^e = [a, b] ⊆ ℝ^(m + 1)` (Eq. (14)). -/
@[expose] noncomputable def dgStrongFormBox {m n : ℕ} (a b : Fin (m + 1) → ℝ)
    (A : Fin (m + 1) → (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (q qt p : (Fin (m + 1) → ℝ) → Fin n → ℝ)
    (Aq' : Fin (m + 1) → (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ)))
    (F_dag_back F_dag_front : Fin (m + 1) → (Fin m → ℝ) → Fin n → ℝ) : ℝ :=
  (∫ x in Set.Icc a b,
    dotProduct (qt x) ((W x).mulVec (p x)) +
      dotProduct (∑ i : Fin (m + 1), Aq' i x (Pi.single i 1)) ((W x).mulVec (p x))) -
    ∑ i : Fin (m + 1),
      ((∫ y in boxFace a b i,
          dotProduct ((A i (i.insertNth (b i) y)).mulVec (q (i.insertNth (b i) y)) -
              F_dag_front i y)
            ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) -
        ∫ y in boxFace a b i,
          dotProduct ((A i (i.insertNth (a i) y)).mulVec (q (i.insertNth (a i) y)) -
              F_dag_back i y)
            ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y))))

/-- General-dimension (`d = m + 1`) equivalence between weak dG (Eq. (13)) and strong dG (Eq. (14))
under exact Bochner integration on any rectangular element `[a, b] ⊆ ℝ^(m + 1)`. -/
theorem dgWeakFormBox_eq_dgStrongFormBox {m n : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    {A : Fin (m + 1) → (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {q qt p : (Fin (m + 1) → ℝ) → Fin n → ℝ}
    {Aq' : Fin (m + 1) → (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ))}
    {Wp' : (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ))}
    {F_dag_back F_dag_front : Fin (m + 1) → (Fin m → ℝ) → Fin n → ℝ}
    (hCont : ∀ i : Fin (m + 1), ContinuousOn
      (fun x ↦ dotProduct ((A i x).mulVec (q x)) ((W x).mulVec (p x))) (Set.Icc a b))
    (hAq : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), ∀ i : Fin (m + 1),
      HasFDerivAt (fun y ↦ (A i y).mulVec (q y)) (Aq' i x) x)
    (hWp : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      HasFDerivAt (fun y ↦ (W y).mulVec (p y)) (Wp' x) x)
    (hQt : IntegrableOn (fun x ↦ dotProduct (qt x) ((W x).mulVec (p x))) (Set.Icc a b))
    (hInt1 : IntegrableOn (fun x ↦ dotProduct (∑ i : Fin (m + 1), Aq' i x (Pi.single i 1))
      ((W x).mulVec (p x))) (Set.Icc a b))
    (hInt2 : IntegrableOn (fun x ↦ ∑ i : Fin (m + 1),
      dotProduct ((A i x).mulVec (q x)) (Wp' x (Pi.single i 1))) (Set.Icc a b))
    (hFaceFront : ∀ i : Fin (m + 1), IntegrableOn (fun y ↦
      dotProduct ((A i (i.insertNth (b i) y)).mulVec (q (i.insertNth (b i) y)))
        ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) (boxFace a b i))
    (hFaceBack : ∀ i : Fin (m + 1), IntegrableOn (fun y ↦
      dotProduct ((A i (i.insertNth (a i) y)).mulVec (q (i.insertNth (a i) y)))
        ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y)))) (boxFace a b i))
    (hDagFront : ∀ i : Fin (m + 1), IntegrableOn (fun y ↦
      dotProduct (F_dag_front i y)
        ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) (boxFace a b i))
    (hDagBack : ∀ i : Fin (m + 1), IntegrableOn (fun y ↦
      dotProduct (F_dag_back i y)
        ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y)))) (boxFace a b i)) :
    dgWeakFormBox a b A W q qt p Wp' F_dag_back F_dag_front =
      dgStrongFormBox a b A W q qt p Aq' F_dag_back F_dag_front := by
  have hIBP := box_flux_div_ibp hle hCont hAq hWp hInt1 hInt2
  have hBdySplit :
      (∑ i : Fin (m + 1),
        ((∫ y in boxFace a b i,
            dotProduct ((A i (i.insertNth (b i) y)).mulVec (q (i.insertNth (b i) y)) -
                F_dag_front i y)
              ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) -
          ∫ y in boxFace a b i,
            dotProduct ((A i (i.insertNth (a i) y)).mulVec (q (i.insertNth (a i) y)) -
                F_dag_back i y)
              ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y))))) =
      (∑ i : Fin (m + 1),
        ((∫ y in boxFace a b i,
            dotProduct ((A i (i.insertNth (b i) y)).mulVec (q (i.insertNth (b i) y)))
              ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) -
          ∫ y in boxFace a b i,
            dotProduct ((A i (i.insertNth (a i) y)).mulVec (q (i.insertNth (a i) y)))
              ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y))))) -
      ∑ i : Fin (m + 1),
        ((∫ y in boxFace a b i,
            dotProduct (F_dag_front i y)
              ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) -
          ∫ y in boxFace a b i,
            dotProduct (F_dag_back i y)
              ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [sub_dotProduct]
    rw [MeasureTheory.integral_sub (hFaceFront i) (hDagFront i),
      MeasureTheory.integral_sub (hFaceBack i) (hDagBack i)]
    ring
  rw [dgWeakFormBox, dgStrongFormBox, MeasureTheory.integral_sub hQt hInt2,
    MeasureTheory.integral_add hQt hInt1, hIBP, hBdySplit]
  ring

/-- General-dimension (`d = m + 1`) cost functional (Eq. (4)) on a hyperrectangle `[a, b]`. -/
@[expose] noncomputable def costFunctionalBox {m n : ℕ} {mBack mFront : Fin (m + 1) → ℕ}
    (a b : Fin (m + 1) → ℝ) (T : ℝ)
    (jOmega : (Fin n → ℝ) → ℝ)
    (jGammaBack : ∀ i, (Fin (mBack i) → ℝ) → ℝ)
    (jGammaFront : ∀ i, (Fin (mFront i) → ℝ) → ℝ)
    (jT : (Fin n → ℝ) → ℝ)
    (CBack : ∀ i, (Fin m → ℝ) → Matrix (Fin (mBack i)) (Fin n) ℝ)
    (CFront : ∀ i, (Fin m → ℝ) → Matrix (Fin (mFront i)) (Fin n) ℝ)
    (q : (Fin (m + 1) → ℝ) → ℝ → Fin n → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b, jOmega (q x t)) +
    (∫ t in (0 : ℝ)..T, ∑ i : Fin (m + 1),
      ((∫ y in boxFace a b i,
          jGammaFront i ((CFront i y).mulVec (q (i.insertNth (b i) y) t))) +
        ∫ y in boxFace a b i,
          jGammaBack i ((CBack i y).mulVec (q (i.insertNth (a i) y) t)))) +
    ∫ x in Set.Icc a b, jT (q x T)

/-- Linearization of `costFunctionalBox` (Eq. (5)) in direction `qTilde`. -/
@[expose] noncomputable def costFunctionalBoxLinearization {m n : ℕ}
    {mBack mFront : Fin (m + 1) → ℕ}
    (a b : Fin (m + 1) → ℝ) (T : ℝ)
    (jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ)
    (jPrimeGammaBack : ∀ i, (Fin (mBack i) → ℝ) → Fin (mBack i) → ℝ)
    (jPrimeGammaFront : ∀ i, (Fin (mFront i) → ℝ) → Fin (mFront i) → ℝ)
    (jPrimeT : (Fin n → ℝ) → Fin n → ℝ)
    (CBack : ∀ i, (Fin m → ℝ) → Matrix (Fin (mBack i)) (Fin n) ℝ)
    (CFront : ∀ i, (Fin m → ℝ) → Matrix (Fin (mFront i)) (Fin n) ℝ)
    (q qTilde : (Fin (m + 1) → ℝ) → ℝ → Fin n → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b, dotProduct (jPrimeOmega (q x t)) (qTilde x t)) +
    (∫ t in (0 : ℝ)..T, ∑ i : Fin (m + 1),
      ((∫ y in boxFace a b i,
          dotProduct (jPrimeGammaFront i ((CFront i y).mulVec (q (i.insertNth (b i) y) t)))
            ((CFront i y).mulVec (qTilde (i.insertNth (b i) y) t))) +
        ∫ y in boxFace a b i,
          dotProduct (jPrimeGammaBack i ((CBack i y).mulVec (q (i.insertNth (a i) y) t)))
            ((CBack i y).mulVec (qTilde (i.insertNth (a i) y) t)))) +
    ∫ x in Set.Icc a b, dotProduct (jPrimeT (q x T)) (qTilde x T)

/-- General-dimension (`d = m + 1`) continuous hyperbolic Lagrangian (Eq. (8)) on `[a, b]`. -/
@[expose] noncomputable def continuousLagrangianBox {m n : ℕ} {mBack mFront : Fin (m + 1) → ℕ}
    (a b : Fin (m + 1) → ℝ) (T : ℝ)
    (jOmega : (Fin n → ℝ) → ℝ)
    (jGammaBack : ∀ i, (Fin (mBack i) → ℝ) → ℝ)
    (jGammaFront : ∀ i, (Fin (mFront i) → ℝ) → ℝ)
    (jT : (Fin n → ℝ) → ℝ)
    (CBack : ∀ i, (Fin m → ℝ) → Matrix (Fin (mBack i)) (Fin n) ℝ)
    (CFront : ∀ i, (Fin m → ℝ) → Matrix (Fin (mFront i)) (Fin n) ℝ)
    (W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (q qt divFq f p : (Fin (m + 1) → ℝ) → ℝ → Fin n → ℝ) : ℝ :=
  costFunctionalBox a b T jOmega jGammaBack jGammaFront jT CBack CFront q +
    ∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
      dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))

/-- General-dimension (`d = m + 1`) state variation `L_q(c, q, p)(qTilde)` of
`continuousLagrangianBox`. -/
@[expose] noncomputable def continuousLagrangianVariationBox {m n : ℕ}
    {mBack mFront : Fin (m + 1) → ℕ} (a b : Fin (m + 1) → ℝ) (T : ℝ)
    (jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ)
    (jPrimeGammaBack : ∀ i, (Fin (mBack i) → ℝ) → Fin (mBack i) → ℝ)
    (jPrimeGammaFront : ∀ i, (Fin (mFront i) → ℝ) → Fin (mFront i) → ℝ)
    (jPrimeT : (Fin n → ℝ) → Fin n → ℝ)
    (CBack : ∀ i, (Fin m → ℝ) → Matrix (Fin (mBack i)) (Fin n) ℝ)
    (CFront : ∀ i, (Fin m → ℝ) → Matrix (Fin (mFront i)) (Fin n) ℝ)
    (W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (q qTilde qTildeT divFqTilde p : (Fin (m + 1) → ℝ) → ℝ → Fin n → ℝ) : ℝ :=
  costFunctionalBoxLinearization a b T jPrimeOmega jPrimeGammaBack jPrimeGammaFront jPrimeT
      CBack CFront q qTilde +
    ∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
      dotProduct (qTildeT x t + divFqTilde x t) ((W x).mulVec (p x t))

/-- General-dimension (`d = m + 1`) parameter derivative `L_c(c, q, p)(cTilde)` (Eq. (11a)) on
`Ω = [a, b] ⊆ ℝ^(m + 1)`. -/
@[expose] noncomputable def continuousLagrangianParamDerivBox {m n : ℕ}
    (a b : Fin (m + 1) → ℝ) (T : ℝ)
    (W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (divFcq p : (Fin (m + 1) → ℝ) → ℝ → Fin n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b, dotProduct (divFcq x t) ((W x).mulVec (p x t))

/-- Concrete general-dimension (`d = m + 1`) parameter-variation theorem (Eq. (11a)):
differentiating `continuousLagrangianBox` with respect to parameter perturbation
`s ↦ divFq + s • divFcq` yields `continuousLagrangianParamDerivBox`. -/
theorem hasDerivAt_continuousLagrangianBox_param {m n : ℕ} {mBack mFront : Fin (m + 1) → ℕ}
    {a b : Fin (m + 1) → ℝ} {T : ℝ}
    {jOmega : (Fin n → ℝ) → ℝ}
    {jGammaBack : ∀ i, (Fin (mBack i) → ℝ) → ℝ}
    {jGammaFront : ∀ i, (Fin (mFront i) → ℝ) → ℝ}
    {jT : (Fin n → ℝ) → ℝ}
    {CBack : ∀ i, (Fin m → ℝ) → Matrix (Fin (mBack i)) (Fin n) ℝ}
    {CFront : ∀ i, (Fin m → ℝ) → Matrix (Fin (mFront i)) (Fin n) ℝ}
    {W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {q qt divFq divFcq f p : (Fin (m + 1) → ℝ) → ℝ → Fin n → ℝ}
    (hRes_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))) (Set.Icc a b))
    (hAc_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (divFcq x t) ((W x).mulVec (p x t))) (Set.Icc a b))
    (hRes_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))) MeasureTheory.volume 0 T)
    (hAc_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      dotProduct (divFcq x t) ((W x).mulVec (p x t))) MeasureTheory.volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ continuousLagrangianBox a b T jOmega jGammaBack jGammaFront jT CBack CFront W
        q qt (fun x t ↦ divFq x t + s • divFcq x t) f p)
      (continuousLagrangianParamDerivBox a b T W divFcq p) 0 := by
  have hAff : (fun s : ℝ ↦ continuousLagrangianBox a b T jOmega jGammaBack jGammaFront jT CBack
        CFront W q qt (fun x t ↦ divFq x t + s • divFcq x t) f p) =
      fun s : ℝ ↦ continuousLagrangianBox a b T jOmega jGammaBack jGammaFront jT CBack CFront W
        q qt divFq f p + s * continuousLagrangianParamDerivBox a b T W divFcq p := by
    ext s
    simp only [continuousLagrangianBox, continuousLagrangianParamDerivBox]
    have hInner : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        (∫ x in Set.Icc a b, dotProduct (qt x t + (divFq x t + s • divFcq x t) - f x t)
          ((W x).mulVec (p x t))) =
        (∫ x in Set.Icc a b, dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))) +
          s * (∫ x in Set.Icc a b, dotProduct (divFcq x t) ((W x).mulVec (p x t))) := fun t ht ↦ by
      have hPt : ∀ x, dotProduct (qt x t + (divFq x t + s • divFcq x t) - f x t)
          ((W x).mulVec (p x t)) =
          dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t)) +
            s * dotProduct (divFcq x t) ((W x).mulVec (p x t)) := fun x ↦ by
        have hVec : qt x t + (divFq x t + s • divFcq x t) - f x t =
            (qt x t + divFq x t - f x t) + s • divFcq x t := by abel
        rw [hVec, add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp_rw [hPt]
      rw [MeasureTheory.integral_add (hRes_intx t ht) ((hAc_intx t ht).const_mul s),
        MeasureTheory.integral_const_mul]
    rw [intervalIntegral.integral_congr hInner,
      intervalIntegral.integral_add hRes_outer (hAc_outer.const_mul s),
      intervalIntegral.integral_const_mul]; ring
  rw [hAff]
  simpa using (hasDerivAt_const (0 : ℝ)
      (continuousLagrangianBox a b T jOmega jGammaBack jGammaFront jT CBack CFront W
        q qt divFq f p)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (continuousLagrangianParamDerivBox a b T W divFcq p))

/-- General-dimension (`d = m + 1`) continuous hyperbolic Lagrangian variation identity
(Eqs. (8)–(10) on `Ω = [a, b] ⊆ ℝ^(m + 1)`): integrating by parts in time and in space via
`box_flux_div_ibp` decomposes `continuousLagrangianVariationBox` into the interior adjoint PDE
residual (`W p_t + F* ∇(W p) - j'_Ω(q)`), the final-time residual (`W p(·, T) + j'_T(q(·, T))`),
and the front/back boundary face residuals with outward normals `+e_i` (normal flux `A_i`) and
`-e_i` (normal flux `-A_i`). -/
theorem continuous_lagrangian_variation_box_eq {m n : ℕ} {mBack mFront : Fin (m + 1) → ℕ}
    {a b : Fin (m + 1) → ℝ} (hle : a ≤ b) {T : ℝ} (hT : 0 ≤ T)
    {jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ}
    {jPrimeGammaBack : ∀ i, (Fin (mBack i) → ℝ) → Fin (mBack i) → ℝ}
    {jPrimeGammaFront : ∀ i, (Fin (mFront i) → ℝ) → Fin (mFront i) → ℝ}
    {jPrimeT : (Fin n → ℝ) → Fin n → ℝ}
    {CBack : ∀ i, (Fin m → ℝ) → Matrix (Fin (mBack i)) (Fin n) ℝ}
    {CFront : ∀ i, (Fin m → ℝ) → Matrix (Fin (mFront i)) (Fin n) ℝ}
    {A : Fin (m + 1) → (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {q qTilde qTildeT p p_t : (Fin (m + 1) → ℝ) → ℝ → Fin n → ℝ}
    {AqTilde' : ℝ → Fin (m + 1) → (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ))}
    {Wp' : ℝ → (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hW : ∀ x ∈ Set.Icc a b, (W x).IsSymm)
    (hq0 : ∀ x ∈ Set.Icc a b, qTilde x 0 = 0)
    (hqTildeT : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ k : Fin n,
      HasDerivAt (fun s ↦ qTilde x s k) (qTildeT x t k) t)
    (hpt : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ k : Fin n,
      HasDerivAt (fun s ↦ p x s k) (p_t x t k) t)
    (hqTildeT_intt : ∀ x ∈ Set.Icc a b, ∀ k : Fin n,
      IntervalIntegrable (fun t ↦ qTildeT x t k) MeasureTheory.volume 0 T)
    (hpt_intt : ∀ x ∈ Set.Icc a b, ∀ k : Fin n,
      IntervalIntegrable (fun t ↦ p_t x t k) MeasureTheory.volume 0 T)
    (hCont : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), ContinuousOn
      (fun x ↦ dotProduct ((A i x).mulVec (qTilde x t)) ((W x).mulVec (p x t))) (Set.Icc a b))
    (hAq : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      ∀ i : Fin (m + 1), HasFDerivAt (fun y ↦ (A i y).mulVec (qTilde y t)) (AqTilde' t i x) x)
    (hWp : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      HasFDerivAt (fun y ↦ (W y).mulVec (p y t)) (Wp' t x) x)
    (hQt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTildeT x t) ((W x).mulVec (p x t))) (Set.Icc a b))
    (hDiv_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1))
        ((W x).mulVec (p x t))) (Set.Icc a b))
    (hAdj_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ ∑ i : Fin (m + 1),
        dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (Pi.single i 1))) (Set.Icc a b))
    (hJOmega_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (jPrimeOmega (q x t)) (qTilde x t)) (Set.Icc a b))
    (hPt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) (Set.Icc a b))
    (hQt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) (Set.Ioc (0 : ℝ) T ×ˢ Set.Icc a b))
    (hPt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) (Set.Ioc (0 : ℝ) T ×ˢ Set.Icc a b))
    (hDiv_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      dotProduct (∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1)) ((W x).mulVec (p x t)))
      MeasureTheory.volume 0 T)
    (hAdj_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      ∑ i : Fin (m + 1), dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (Pi.single i 1)))
      MeasureTheory.volume 0 T)
    (hJOmega_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      dotProduct (jPrimeOmega (q x t)) (qTilde x t)) MeasureTheory.volume 0 T)
    (hJT_intx : IntegrableOn (fun x ↦ dotProduct (jPrimeT (q x T)) (qTilde x T)) (Set.Icc a b))
    (hWT_intx : IntegrableOn (fun x ↦ dotProduct (qTilde x T) ((W x).mulVec (p x T))) (Set.Icc a b))
    (hGammaFront_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), IntegrableOn
      (fun y ↦ dotProduct (jPrimeGammaFront i ((CFront i y).mulVec (q (i.insertNth (b i) y) t)))
        ((CFront i y).mulVec (qTilde (i.insertNth (b i) y) t))) (boxFace a b i))
    (hGammaBack_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), IntegrableOn
      (fun y ↦ dotProduct (jPrimeGammaBack i ((CBack i y).mulVec (q (i.insertNth (a i) y) t)))
        ((CBack i y).mulVec (qTilde (i.insertNth (a i) y) t))) (boxFace a b i))
    (hFluxFront_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), IntegrableOn
      (fun y ↦ dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
        ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) (boxFace a b i))
    (hFluxBack_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), IntegrableOn
      (fun y ↦ dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
        ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t))) (boxFace a b i))
    (hGamma_outer : IntervalIntegrable (fun t ↦ ∑ i : Fin (m + 1),
      ((∫ y in boxFace a b i,
          dotProduct (jPrimeGammaFront i ((CFront i y).mulVec (q (i.insertNth (b i) y) t)))
            ((CFront i y).mulVec (qTilde (i.insertNth (b i) y) t))) +
        ∫ y in boxFace a b i,
          dotProduct (jPrimeGammaBack i ((CBack i y).mulVec (q (i.insertNth (a i) y) t)))
            ((CBack i y).mulVec (qTilde (i.insertNth (a i) y) t)))) MeasureTheory.volume 0 T)
    (hFlux_outer : IntervalIntegrable (fun t ↦ ∑ i : Fin (m + 1),
      ((∫ y in boxFace a b i,
          dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
            ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) +
        ∫ y in boxFace a b i,
          dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
            ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t))))
      MeasureTheory.volume 0 T) :
    continuousLagrangianVariationBox a b T jPrimeOmega jPrimeGammaBack jPrimeGammaFront jPrimeT
        CBack CFront W q qTilde qTildeT
        (fun x t ↦ ∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1)) p =
      (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
        dotProduct (jPrimeOmega (q x t) -
          ((W x).mulVec (p_t x t) +
            ∑ i : Fin (m + 1), (A i x)ᵀ.mulVec (Wp' t x (Pi.single i 1)))) (qTilde x t)) +
      (∫ x in Set.Icc a b, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T)) +
      (∫ t in (0 : ℝ)..T, ∑ i : Fin (m + 1),
        ((∫ y in boxFace a b i,
            dotProduct (jPrimeGammaFront i ((CFront i y).mulVec (q (i.insertNth (b i) y) t)))
              ((CFront i y).mulVec (qTilde (i.insertNth (b i) y) t)) +
            dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
              ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) +
          ∫ y in boxFace a b i,
            dotProduct (jPrimeGammaBack i ((CBack i y).mulVec (q (i.insertNth (a i) y) t)))
              ((CBack i y).mulVec (qTilde (i.insertNth (a i) y) t)) +
            dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
              ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t)))) := by
  have hQt_prod : Integrable (Function.uncurry fun t x ↦
      dotProduct (qTildeT x t) ((W x).mulVec (p x t)))
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict (Set.Icc a b))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hPt_prod : Integrable (Function.uncurry fun t x ↦
      dotProduct (p_t x t) ((W x).mulVec (qTilde x t)))
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict (Set.Icc a b))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hQt_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hQt_prod.integral_prod_left
  have hPt_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) volume 0 T := by
    have hEq : (fun t ↦ ∫ x in Set.Icc a b, dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) =
        (fun t ↦ ∫ x in Set.Icc a b, dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) := by
      ext t; exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc
        fun x hx ↦ (hW x hx).dotProduct_mulVec_comm
    rw [← hEq, intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hPt_prod.integral_prod_left
  have hSplit :
      (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
        dotProduct (qTildeT x t + ∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1))
          ((W x).mulVec (p x t))) =
      (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) +
        (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
          dotProduct (∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1))
            ((W x).mulVec (p x t))) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦
        (∫ x in Set.Icc a b, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) +
        (∫ x in Set.Icc a b, dotProduct (∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1))
          ((W x).mulVec (p x t)))) (fun t ht ↦ by
      simp_rw [add_dotProduct]
      exact MeasureTheory.integral_add (hQt_intx t ht) (hDiv_intx t ht)),
      intervalIntegral.integral_add hQt_outer hDiv_outer]
  have hTimeIBP :
      (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) =
      (∫ x in Set.Icc a b, dotProduct (qTilde x T) ((W x).mulVec (p x T))) -
        (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
          dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) := by
    have hSwap1 : (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
        dotProduct (qTildeT x t) ((W x).mulVec (p x t))) =
        ∫ x in Set.Icc a b, ∫ t in (0 : ℝ)..T, dotProduct (qTildeT x t) ((W x).mulVec (p x t)) := by
      simp_rw [intervalIntegral.integral_of_le hT]
      exact MeasureTheory.integral_integral_swap hQt_prod
    have hSwap2 : (∫ x in Set.Icc a b, ∫ t in (0 : ℝ)..T,
        dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) =
        ∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
          dotProduct (qTilde x t) ((W x).mulVec (p_t x t)) := by
      simp_rw [intervalIntegral.integral_of_le hT]
      rw [← MeasureTheory.integral_integral_swap hPt_prod]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc
        fun x hx ↦ (hW x hx).dotProduct_mulVec_comm
    have hPtRight : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T,
        dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) (Set.Icc a b) := by
      simp_rw [intervalIntegral.integral_of_le hT]
      exact hPt_prod.integral_prod_right
    rw [hSwap1]
    have hCongr : (∫ x in Set.Icc a b, ∫ t in (0 : ℝ)..T,
        dotProduct (qTildeT x t) ((W x).mulVec (p x t))) =
        ∫ x in Set.Icc a b, (dotProduct (qTilde x T) ((W x).mulVec (p x T)) -
          ∫ t in (0 : ℝ)..T, dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        have hibp := intervalIntegral_dotProduct_mulVec_ibp (hW x hx) (hqTildeT x hx) (hpt x hx)
          (hqTildeT_intt x hx) (hpt_intt x hx)
        rw [hq0 x hx, zero_dotProduct, sub_zero] at hibp; exact hibp
    rw [hCongr, MeasureTheory.integral_sub hWT_intx hPtRight, hSwap2]
  have hSpaceIBP :
      (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
        dotProduct (∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1)) ((W x).mulVec (p x t))) =
      (∫ t in (0 : ℝ)..T, ∑ i : Fin (m + 1),
        ((∫ y in boxFace a b i,
            dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
              ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) +
          ∫ y in boxFace a b i,
            dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
              ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t)))) -
      (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
        ∑ i : Fin (m + 1), dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (Pi.single i 1))) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦
        (∑ i : Fin (m + 1),
          ((∫ y in boxFace a b i,
              dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
                ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) +
            ∫ y in boxFace a b i,
              dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
                ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t)))) -
        ∫ x in Set.Icc a b,
          ∑ i : Fin (m + 1),
            dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (Pi.single i 1))) (fun t ht ↦ by
      rw [box_flux_div_ibp hle (hCont t ht) (hAq t ht) (hWp t ht) (hDiv_intx t ht) (hAdj_intx t ht)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_eq_add_neg, ← MeasureTheory.integral_neg]
      congr 1
      have hM : MeasurableSet (boxFace a b i) := measurableSet_Icc
      refine MeasureTheory.setIntegral_congr_fun hM fun y _ ↦ ?_
      simp only [Matrix.neg_mulVec, neg_dotProduct]),
      intervalIntegral.integral_sub hFlux_outer hAdj_outer]
  have hVolCombine :
      (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b, dotProduct (jPrimeOmega (q x t)) (qTilde x t)) -
        ((∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
            dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) +
          (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
            ∑ i : Fin (m + 1),
              dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (Pi.single i 1)))) =
      ∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
        dotProduct (jPrimeOmega (q x t) -
          ((W x).mulVec (p_t x t) +
            ∑ i : Fin (m + 1), (A i x)ᵀ.mulVec (Wp' t x (Pi.single i 1)))) (qTilde x t) := by
    rw [← intervalIntegral.integral_add hPt_outer hAdj_outer,
      ← intervalIntegral.integral_sub hJOmega_outer (hPt_outer.add hAdj_outer)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hSumInt : IntegrableOn (fun x ↦
        dotProduct (qTilde x t) ((W x).mulVec (p_t x t)) +
        ∑ i : Fin (m + 1), dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (Pi.single i 1)))
        (Set.Icc a b) := (hPt_intx t ht).add (hAdj_intx t ht)
    rw [← MeasureTheory.integral_add (hPt_intx t ht) (hAdj_intx t ht),
      ← MeasureTheory.integral_sub (hJOmega_intx t ht) hSumInt]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    have hAdjSum : (∑ i : Fin (m + 1),
        dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (Pi.single i 1))) =
        dotProduct (∑ i : Fin (m + 1), (A i x)ᵀ.mulVec (Wp' t x (Pi.single i 1))) (qTilde x t) := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_comm ((A i x).mulVec (qTilde x t)), Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [sub_dotProduct, add_dotProduct, dotProduct_comm ((W x).mulVec (p_t x t)), hAdjSum]
  have hEndCombine :
      (∫ x in Set.Icc a b, dotProduct (jPrimeT (q x T)) (qTilde x T)) +
        (∫ x in Set.Icc a b, dotProduct (qTilde x T) ((W x).mulVec (p x T))) =
      ∫ x in Set.Icc a b, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T) := by
    rw [← MeasureTheory.integral_add hJT_intx hWT_intx]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
      rw [add_dotProduct, dotProduct_comm ((W x).mulVec (p x T))]
  have hBdyCombine :
      (∫ t in (0 : ℝ)..T, ∑ i : Fin (m + 1),
        ((∫ y in boxFace a b i,
            dotProduct (jPrimeGammaFront i ((CFront i y).mulVec (q (i.insertNth (b i) y) t)))
              ((CFront i y).mulVec (qTilde (i.insertNth (b i) y) t))) +
          ∫ y in boxFace a b i,
            dotProduct (jPrimeGammaBack i ((CBack i y).mulVec (q (i.insertNth (a i) y) t)))
              ((CBack i y).mulVec (qTilde (i.insertNth (a i) y) t)))) +
      (∫ t in (0 : ℝ)..T, ∑ i : Fin (m + 1),
        ((∫ y in boxFace a b i,
            dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
              ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) +
          ∫ y in boxFace a b i,
            dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
              ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t)))) =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin (m + 1),
        ((∫ y in boxFace a b i,
            dotProduct (jPrimeGammaFront i ((CFront i y).mulVec (q (i.insertNth (b i) y) t)))
              ((CFront i y).mulVec (qTilde (i.insertNth (b i) y) t)) +
            dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
              ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) +
          ∫ y in boxFace a b i,
            dotProduct (jPrimeGammaBack i ((CBack i y).mulVec (q (i.insertNth (a i) y) t)))
              ((CBack i y).mulVec (qTilde (i.insertNth (a i) y) t)) +
            dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
              ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t))) := by
    rw [← intervalIntegral.integral_add hGamma_outer hFlux_outer]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_add (hGammaFront_intx t ht i) (hFluxFront_intx t ht i),
      MeasureTheory.integral_add (hGammaBack_intx t ht i) (hFluxBack_intx t ht i)]; ring
  rw [continuousLagrangianVariationBox, costFunctionalBoxLinearization, hSplit, hTimeIBP,
    hSpaceIBP]
  linarith [hVolCombine, hEndCombine, hBdyCombine]

/-- General-dimension (`d = m + 1`) stationarity theorem (Eqs. (10a)–(10c) on `[a, b]`):
when `p` satisfies the continuous adjoint PDE, final-time condition, and outflow-positive
characteristic boundary conditions on every face of `[a, b]`, the variation
`continuousLagrangianVariationBox` vanishes for all admissible `qTilde`. -/
theorem continuous_lagrangian_variation_box_eq_zero_of_adjoint {m n : ℕ}
    {mBack mFront : Fin (m + 1) → ℕ}
    {ιInBack ιZeroBack ιInFront ιZeroFront : Fin (m + 1) → Type*}
    [∀ i, Fintype (ιInBack i)] [∀ i, Fintype (ιZeroBack i)]
    [∀ i, DecidableEq (ιInBack i)] [∀ i, DecidableEq (ιZeroBack i)]
    [∀ i, Fintype (ιInFront i)] [∀ i, Fintype (ιZeroFront i)]
    [∀ i, DecidableEq (ιInFront i)] [∀ i, DecidableEq (ιZeroFront i)]
    {a b : Fin (m + 1) → ℝ} (hle : a ≤ b) {T : ℝ} (hT : 0 ≤ T)
    {jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ}
    {jPrimeGammaBack : ∀ i, (Fin (mBack i) → ℝ) → Fin (mBack i) → ℝ}
    {jPrimeGammaFront : ∀ i, (Fin (mFront i) → ℝ) → Fin (mFront i) → ℝ}
    {jPrimeT : (Fin n → ℝ) → Fin n → ℝ}
    {A : Fin (m + 1) → (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {W : (Fin (m + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {q qTilde qTildeT p p_t : (Fin (m + 1) → ℝ) → ℝ → Fin n → ℝ}
    {AqTilde' : ℝ → Fin (m + 1) → (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ))}
    {Wp' : ℝ → (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ))}
    {LBack : ∀ i, (Fin m → ℝ) → Matrix (ιInBack i ⊕ ιZeroBack i ⊕ Fin (mBack i)) (Fin n) ℝ}
    {LinvBack : ∀ i, (Fin m → ℝ) → Matrix (Fin n) (ιInBack i ⊕ ιZeroBack i ⊕ Fin (mBack i)) ℝ}
    {lamInBack : ∀ i, (Fin m → ℝ) → ιInBack i → ℝ}
    {lamOutBack : ∀ i, (Fin m → ℝ) → Fin (mBack i) → ℝ}
    {LFront : ∀ i, (Fin m → ℝ) → Matrix (ιInFront i ⊕ ιZeroFront i ⊕ Fin (mFront i)) (Fin n) ℝ}
    {LinvFront : ∀ i, (Fin m → ℝ) → Matrix (Fin n) (ιInFront i ⊕ ιZeroFront i ⊕ Fin (mFront i)) ℝ}
    {lamInFront : ∀ i, (Fin m → ℝ) → ιInFront i → ℝ}
    {lamOutFront : ∀ i, (Fin m → ℝ) → Fin (mFront i) → ℝ}
    (hW : ∀ x ∈ Set.Icc a b, (W x).IsSymm)
    (hq0 : ∀ x ∈ Set.Icc a b, qTilde x 0 = 0)
    (hqTildeT : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ k : Fin n,
      HasDerivAt (fun s ↦ qTilde x s k) (qTildeT x t k) t)
    (hpt : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ k : Fin n,
      HasDerivAt (fun s ↦ p x s k) (p_t x t k) t)
    (hqTildeT_intt : ∀ x ∈ Set.Icc a b, ∀ k : Fin n,
      IntervalIntegrable (fun t ↦ qTildeT x t k) MeasureTheory.volume 0 T)
    (hpt_intt : ∀ x ∈ Set.Icc a b, ∀ k : Fin n,
      IntervalIntegrable (fun t ↦ p_t x t k) MeasureTheory.volume 0 T)
    (hCont : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), ContinuousOn
      (fun x ↦ dotProduct ((A i x).mulVec (qTilde x t)) ((W x).mulVec (p x t))) (Set.Icc a b))
    (hAq : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      ∀ i : Fin (m + 1), HasFDerivAt (fun y ↦ (A i y).mulVec (qTilde y t)) (AqTilde' t i x) x)
    (hWp : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      HasFDerivAt (fun y ↦ (W y).mulVec (p y t)) (Wp' t x) x)
    (hQt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTildeT x t) ((W x).mulVec (p x t))) (Set.Icc a b))
    (hDiv_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1))
        ((W x).mulVec (p x t))) (Set.Icc a b))
    (hAdj_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ ∑ i : Fin (m + 1),
        dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (Pi.single i 1))) (Set.Icc a b))
    (hJOmega_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (jPrimeOmega (q x t)) (qTilde x t)) (Set.Icc a b))
    (hPt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) (Set.Icc a b))
    (hQt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) (Set.Ioc (0 : ℝ) T ×ˢ Set.Icc a b))
    (hPt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) (Set.Ioc (0 : ℝ) T ×ˢ Set.Icc a b))
    (hDiv_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      dotProduct (∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1)) ((W x).mulVec (p x t)))
      MeasureTheory.volume 0 T)
    (hAdj_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      ∑ i : Fin (m + 1), dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (Pi.single i 1)))
      MeasureTheory.volume 0 T)
    (hJOmega_outer : IntervalIntegrable (fun t ↦ ∫ x in Set.Icc a b,
      dotProduct (jPrimeOmega (q x t)) (qTilde x t)) MeasureTheory.volume 0 T)
    (hJT_intx : IntegrableOn (fun x ↦ dotProduct (jPrimeT (q x T)) (qTilde x T)) (Set.Icc a b))
    (hWT_intx : IntegrableOn (fun x ↦ dotProduct (qTilde x T) ((W x).mulVec (p x T))) (Set.Icc a b))
    (hGammaFront_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), IntegrableOn
      (fun y ↦ dotProduct (jPrimeGammaFront i
          ((outflowBlock (LFront i y)).mulVec (q (i.insertNth (b i) y) t)))
        ((outflowBlock (LFront i y)).mulVec (qTilde (i.insertNth (b i) y) t))) (boxFace a b i))
    (hGammaBack_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), IntegrableOn
      (fun y ↦ dotProduct (jPrimeGammaBack i
          ((outflowBlock (LBack i y)).mulVec (q (i.insertNth (a i) y) t)))
        ((outflowBlock (LBack i y)).mulVec (qTilde (i.insertNth (a i) y) t))) (boxFace a b i))
    (hFluxFront_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), IntegrableOn
      (fun y ↦ dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
        ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) (boxFace a b i))
    (hFluxBack_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin (m + 1), IntegrableOn
      (fun y ↦ dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
        ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t))) (boxFace a b i))
    (hGamma_outer : IntervalIntegrable (fun t ↦ ∑ i : Fin (m + 1),
      ((∫ y in boxFace a b i,
          dotProduct (jPrimeGammaFront i
              ((outflowBlock (LFront i y)).mulVec (q (i.insertNth (b i) y) t)))
            ((outflowBlock (LFront i y)).mulVec (qTilde (i.insertNth (b i) y) t))) +
        ∫ y in boxFace a b i,
          dotProduct (jPrimeGammaBack i
              ((outflowBlock (LBack i y)).mulVec (q (i.insertNth (a i) y) t)))
            ((outflowBlock (LBack i y)).mulVec (qTilde (i.insertNth (a i) y) t))))
      MeasureTheory.volume 0 T)
    (hFlux_outer : IntervalIntegrable (fun t ↦ ∑ i : Fin (m + 1),
      ((∫ y in boxFace a b i,
          dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
            ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) +
        ∫ y in boxFace a b i,
          dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
            ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t))))
      MeasureTheory.volume 0 T)
    (hDecompFront : ∀ i, ∀ y ∈ boxFace a b i,
      A i (i.insertNth (b i) y) =
        LinvFront i y * Matrix.diagonal (charEigenvalues (lamInFront i y) (lamOutFront i y)) *
          LFront i y)
    (hDecompBack : ∀ i, ∀ y ∈ boxFace a b i,
      -A i (i.insertNth (a i) y) =
        LinvBack i y * Matrix.diagonal (charEigenvalues (lamInBack i y) (lamOutBack i y)) *
          LBack i y)
    (hBFront_zero : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i, ∀ y ∈ boxFace a b i,
      (inflowBlock (LFront i y)).mulVec (qTilde (i.insertNth (b i) y) t) = 0)
    (hBBack_zero : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i, ∀ y ∈ boxFace a b i,
      (inflowBlock (LBack i y)).mulVec (qTilde (i.insertNth (a i) y) t) = 0)
    (hAdjPDE : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Set.Icc a b,
      (W x).mulVec (p_t x t) + ∑ i : Fin (m + 1), (A i x)ᵀ.mulVec (Wp' t x (Pi.single i 1)) =
        jPrimeOmega (q x t))
    (hAdjBdyFront : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i, ∀ y ∈ boxFace a b i,
      (outflowAdjointBlockOutflowPos (LinvFront i y) (lamOutFront i y)).mulVec
          ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t)) =
        -jPrimeGammaFront i ((outflowBlock (LFront i y)).mulVec (q (i.insertNth (b i) y) t)))
    (hAdjBdyBack : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i, ∀ y ∈ boxFace a b i,
      (outflowAdjointBlockOutflowPos (LinvBack i y) (lamOutBack i y)).mulVec
          ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t)) =
        -jPrimeGammaBack i ((outflowBlock (LBack i y)).mulVec (q (i.insertNth (a i) y) t)))
    (hAdjEnd : ∀ x ∈ Set.Icc a b, (W x).mulVec (p x T) = -jPrimeT (q x T)) :
    continuousLagrangianVariationBox a b T jPrimeOmega jPrimeGammaBack jPrimeGammaFront jPrimeT
        (fun i y ↦ outflowBlock (LBack i y)) (fun i y ↦ outflowBlock (LFront i y)) W q qTilde
        qTildeT (fun x t ↦ ∑ i : Fin (m + 1), AqTilde' t i x (Pi.single i 1)) p = 0 := by
  rw [continuous_lagrangian_variation_box_eq hle hT hW hq0 hqTildeT hpt hqTildeT_intt hpt_intt
    hCont hAq hWp hQt_intx hDiv_intx hAdj_intx hJOmega_intx hPt_intx hQt_fubini hPt_fubini
    hDiv_outer hAdj_outer hJOmega_outer hJT_intx hWT_intx hGammaFront_intx hGammaBack_intx
    hFluxFront_intx hFluxBack_intx hGamma_outer hFlux_outer]
  have h1 : (∫ t in (0 : ℝ)..T, ∫ x in Set.Icc a b,
      dotProduct (jPrimeOmega (q x t) -
        ((W x).mulVec (p_t x t) +
          ∑ i : Fin (m + 1), (A i x)ᵀ.mulVec (Wp' t x (Pi.single i 1)))) (qTilde x t)) = 0 :=
    boxIntervalIntegral_eq_zero_of_eqOn fun t ht ↦ by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ))
          fun x hx ↦ by rw [hAdjPDE t ht x hx, sub_self, zero_dotProduct],
        MeasureTheory.integral_zero]
  have h2 : (∫ x in Set.Icc a b,
      dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T)) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ))
      fun x hx ↦ by rw [hAdjEnd x hx, add_neg_cancel, zero_dotProduct], MeasureTheory.integral_zero]
  have h3 : (∫ t in (0 : ℝ)..T, ∑ i : Fin (m + 1),
      ((∫ y in boxFace a b i,
          dotProduct (jPrimeGammaFront i
              ((outflowBlock (LFront i y)).mulVec (q (i.insertNth (b i) y) t)))
            ((outflowBlock (LFront i y)).mulVec (qTilde (i.insertNth (b i) y) t)) +
          dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
            ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) +
        ∫ y in boxFace a b i,
          dotProduct (jPrimeGammaBack i
              ((outflowBlock (LBack i y)).mulVec (q (i.insertNth (a i) y) t)))
            ((outflowBlock (LBack i y)).mulVec (qTilde (i.insertNth (a i) y) t)) +
          dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
            ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t)))) = 0 :=
    boxIntervalIntegral_eq_zero_of_eqOn fun t ht ↦ Finset.sum_eq_zero fun i _ ↦ by
      have hF : (∫ y in boxFace a b i,
          dotProduct (jPrimeGammaFront i
              ((outflowBlock (LFront i y)).mulVec (q (i.insertNth (b i) y) t)))
            ((outflowBlock (LFront i y)).mulVec (qTilde (i.insertNth (b i) y) t)) +
          dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
            ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t))) = 0 := by
        have hEq : Set.EqOn
            (fun y ↦ dotProduct (jPrimeGammaFront i
                ((outflowBlock (LFront i y)).mulVec (q (i.insertNth (b i) y) t)))
              ((outflowBlock (LFront i y)).mulVec (qTilde (i.insertNth (b i) y) t)) +
            dotProduct ((A i (i.insertNth (b i) y)).mulVec (qTilde (i.insertNth (b i) y) t))
              ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y) t)))
            (fun _ ↦ (0 : ℝ)) (boxFace a b i) := fun y hy ↦ by
          dsimp only
          rw [boundary_inner_decomp_outflowPos (hDecompFront i y hy), hBFront_zero t ht i y hy,
            zero_dotProduct, sub_zero, hAdjBdyFront t ht i y hy, dotProduct_neg, dotProduct_comm,
            add_neg_cancel]
        have hM : MeasurableSet (boxFace a b i) := measurableSet_Icc
        rw [MeasureTheory.setIntegral_congr_fun hM hEq, MeasureTheory.integral_zero]
      have hB : (∫ y in boxFace a b i,
          dotProduct (jPrimeGammaBack i
              ((outflowBlock (LBack i y)).mulVec (q (i.insertNth (a i) y) t)))
            ((outflowBlock (LBack i y)).mulVec (qTilde (i.insertNth (a i) y) t)) +
          dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
            ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t))) = 0 := by
        have hEq : Set.EqOn
            (fun y ↦ dotProduct (jPrimeGammaBack i
                ((outflowBlock (LBack i y)).mulVec (q (i.insertNth (a i) y) t)))
              ((outflowBlock (LBack i y)).mulVec (qTilde (i.insertNth (a i) y) t)) +
            dotProduct ((-A i (i.insertNth (a i) y)).mulVec (qTilde (i.insertNth (a i) y) t))
              ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y) t)))
            (fun _ ↦ (0 : ℝ)) (boxFace a b i) := fun y hy ↦ by
          dsimp only
          rw [boundary_inner_decomp_outflowPos (hDecompBack i y hy), hBBack_zero t ht i y hy,
            zero_dotProduct, sub_zero, hAdjBdyBack t ht i y hy, dotProduct_neg, dotProduct_comm,
            add_neg_cancel]
        have hM : MeasurableSet (boxFace a b i) := measurableSet_Icc
        rw [MeasureTheory.setIntegral_congr_fun hM hEq, MeasureTheory.integral_zero]
      rw [hF, hB, add_zero]
  rw [h1, h2, h3]; ring

/-- Concrete 2D non-vacuity witness for `dgWeakFormBox_eq_dgStrongFormBox` on `[0, 1] × [0, 1]`
with `n = 1`, constant advection flux `A₀ = [[2]]`, `A₁ = [[3]]`, `W = [[1]]`, `q(x) = x₀ + x₁`,
and `p(x) = x₀ + 2 x₁`. -/
theorem witness_dgWeakFormBox_eq_dgStrongFormBox_2D :
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
    let A : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun i _ ↦
      if i = 0 then Matrix.of fun _ _ ↦ 2 else Matrix.of fun _ _ ↦ 3
    let W : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let q : (Fin 2 → ℝ) → Fin 1 → ℝ := fun x _ ↦ x 0 + x 1
    let qt : (Fin 2 → ℝ) → Fin 1 → ℝ := fun _ _ ↦ 1
    let p : (Fin 2 → ℝ) → Fin 1 → ℝ := fun x _ ↦ x 0 + 2 * x 1
    let Aq' : Fin 2 → (Fin 2 → ℝ) → ((Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ)) := fun i _ ↦
      ContinuousLinearMap.pi fun _ ↦ (if i = 0 then (2 : ℝ) else 3) • (p0 + p1)
    let Wp' : (Fin 2 → ℝ) → ((Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ)) := fun _ ↦
      ContinuousLinearMap.pi fun _ ↦ p0 + (2 : ℝ) • p1
    let Fb : Fin 2 → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let Ff : Fin 2 → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 2
    dgWeakFormBox a b A W q qt p Wp' Fb Ff = dgStrongFormBox a b A W q qt p Aq' Fb Ff := by
  intro a b p0 p1 A W q qt p Aq' Wp' Fb Ff
  have hle : a ≤ b := fun i ↦ by fin_cases i <;> simp [a, b]
  refine dgWeakFormBox_eq_dgStrongFormBox hle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hcont : Continuous (fun x : Fin 2 → ℝ ↦
        dotProduct ((A i x).mulVec (q x)) ((W x).mulVec (p x))) := by
      fin_cases i
      · change Continuous (fun x : Fin 2 → ℝ ↦
          dotProduct ((A 0 x).mulVec (q x)) ((W x).mulVec (p x)))
        have hEq : (fun x : Fin 2 → ℝ ↦
            dotProduct ((A 0 x).mulVec (q x)) ((W x).mulVec (p x))) =
            fun x ↦ (2 * (x 0 + x 1)) * (x 0 + 2 * x 1) := by
          ext x; simp [A, W, q, p, dotProduct, Matrix.mulVec]
        rw [hEq]; fun_prop
      · change Continuous (fun x : Fin 2 → ℝ ↦
          dotProduct ((A 1 x).mulVec (q x)) ((W x).mulVec (p x)))
        have hEq : (fun x : Fin 2 → ℝ ↦
            dotProduct ((A 1 x).mulVec (q x)) ((W x).mulVec (p x))) =
            fun x ↦ (3 * (x 0 + x 1)) * (x 0 + 2 * x 1) := by
          ext x; simp [A, W, q, p, dotProduct, Matrix.mulVec]
        rw [hEq]; fun_prop
    exact hcont.continuousOn
  · intro x _ i
    rw [hasFDerivAt_pi]; intro k; fin_cases k; fin_cases i
    · change HasFDerivAt (fun y : Fin 2 → ℝ ↦ ((A 0 y).mulVec (q y)) 0)
        ((2 : ℝ) • (p0 + p1)) x
      have hEq : (fun y : Fin 2 → ℝ ↦ ((A 0 y).mulVec (q y)) 0) = fun y ↦ 2 * (y 0 + y 1) := by
        ext y; simp [A, q, Matrix.mulVec, dotProduct]
      rw [hEq]
      simpa [p0, p1] using ((p0.hasFDerivAt.add p1.hasFDerivAt).const_mul (2 : ℝ))
    · change HasFDerivAt (fun y : Fin 2 → ℝ ↦ ((A 1 y).mulVec (q y)) 0)
        ((3 : ℝ) • (p0 + p1)) x
      have hEq : (fun y : Fin 2 → ℝ ↦ ((A 1 y).mulVec (q y)) 0) = fun y ↦ 3 * (y 0 + y 1) := by
        ext y; simp [A, q, Matrix.mulVec, dotProduct]
      rw [hEq]
      simpa [p0, p1] using ((p0.hasFDerivAt.add p1.hasFDerivAt).const_mul (3 : ℝ))
  · intro x _
    rw [hasFDerivAt_pi]; intro k; fin_cases k
    change HasFDerivAt (fun y : Fin 2 → ℝ ↦ ((W y).mulVec (p y)) 0)
      (p0 + (2 : ℝ) • p1) x
    have hEq : (fun y : Fin 2 → ℝ ↦ ((W y).mulVec (p y)) 0) = fun y ↦ y 0 + 2 * y 1 := by
      ext y; simp [W, p, Matrix.mulVec, dotProduct]
    rw [hEq]
    simpa [p0, p1] using (p0.hasFDerivAt.fun_add (p1.hasFDerivAt.const_mul (2 : ℝ)))
  · have hEq : (fun x : Fin 2 → ℝ ↦ dotProduct (qt x) ((W x).mulVec (p x))) =
        fun x ↦ x 0 + 2 * x 1 := by ext x; simp [W, qt, p, dotProduct]
    rw [hEq]
    exact (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ x 0 + 2 * x 1).continuousOn.integrableOn_Icc
  · have hEq : (fun x : Fin 2 → ℝ ↦
        dotProduct (∑ i : Fin 2, Aq' i x (Pi.single i 1)) ((W x).mulVec (p x))) =
        fun x ↦ 5 * (x 0 + 2 * x 1) := by
      ext x; simp [-mul_eq_mul_right_iff, W, Aq', p0, p1, p, dotProduct, Fin.sum_univ_two]; ring
    rw [hEq]
    have hc : Continuous fun x : Fin 2 → ℝ ↦ 5 * (x 0 + 2 * x 1) := by fun_prop
    exact hc.continuousOn.integrableOn_Icc
  · have hEq : (fun x : Fin 2 → ℝ ↦
        ∑ i : Fin 2, dotProduct ((A i x).mulVec (q x)) (Wp' x (Pi.single i 1))) =
        fun x ↦ 8 * (x 0 + x 1) := by
      ext x
      simp [-mul_eq_mul_right_iff, A, q, Wp', p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hEq]
    have hc : Continuous fun x : Fin 2 → ℝ ↦ 8 * (x 0 + x 1) := by fun_prop
    exact hc.continuousOn.integrableOn_Icc
  · intro i
    have hcont : Continuous (fun y : Fin 1 → ℝ ↦
        dotProduct ((A i (i.insertNth (b i) y)).mulVec (q (i.insertNth (b i) y)))
          ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) := by
      fin_cases i <;>
        (simp only [A, W, q, p, b, dotProduct, Matrix.mulVec, Fin.sum_univ_one]; fun_prop)
    exact hcont.continuousOn.integrableOn_Icc
  · intro i
    have hcont : Continuous (fun y : Fin 1 → ℝ ↦
        dotProduct ((A i (i.insertNth (a i) y)).mulVec (q (i.insertNth (a i) y)))
          ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y)))) := by
      fin_cases i <;>
        (simp only [A, W, q, p, a, dotProduct, Matrix.mulVec, Fin.sum_univ_one]; fun_prop)
    exact hcont.continuousOn.integrableOn_Icc
  · intro i
    have hcont : Continuous (fun y : Fin 1 → ℝ ↦
        dotProduct (Ff i y) ((W (i.insertNth (b i) y)).mulVec (p (i.insertNth (b i) y)))) := by
      fin_cases i <;>
        (simp only [Ff, W, p, b, dotProduct, Matrix.mulVec, Fin.sum_univ_one]; fun_prop)
    exact hcont.continuousOn.integrableOn_Icc
  · intro i
    have hcont : Continuous (fun y : Fin 1 → ℝ ↦
        dotProduct (Fb i y) ((W (i.insertNth (a i) y)).mulVec (p (i.insertNth (a i) y)))) := by
      fin_cases i <;>
        (simp only [Fb, W, p, a, dotProduct, Matrix.mulVec, Fin.sum_univ_one]; fun_prop)
    exact hcont.continuousOn.integrableOn_Icc

/-- Concrete 2D witness for `hasDerivAt_continuousLagrangianBox_param` (Eq. (11a)) on
`[0, 1] × [0, 1] × [0, 1]`. -/
theorem witness_hasDerivAt_continuousLagrangianBox_param_2D :
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let W : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let q : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let qt : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let divFq : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 2
    let divFcq : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 3
    let f : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let p : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 4
    HasDerivAt
      (fun s : ℝ ↦ continuousLagrangianBox (mBack := fun _ ↦ 0) (mFront := fun _ ↦ 0)
        a b 1 (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ Matrix.of fun i _ ↦ Fin.elim0 i) (fun _ _ ↦ Matrix.of fun i _ ↦ Fin.elim0 i)
        W q qt (fun x t ↦ divFq x t + s • divFcq x t) f p)
      (continuousLagrangianParamDerivBox a b 1 W divFcq p) 0 := by
  intro a b W q qt divFq divFcq f p
  refine hasDerivAt_continuousLagrangianBox_param ?_ ?_ ?_ ?_
  · intro t _
    have hEq : (fun x : Fin 2 → ℝ ↦ dotProduct (qt x t + divFq x t - f x t)
        ((W x).mulVec (p x t))) = fun _ ↦ (8 : ℝ) := by
      ext x; simp [qt, divFq, f, W, p, dotProduct, Matrix.mulVec]; norm_num
    rw [hEq]; exact continuousOn_const.integrableOn_Icc
  · intro t _
    have hEq : (fun x : Fin 2 → ℝ ↦ dotProduct (divFcq x t) ((W x).mulVec (p x t))) =
        fun _ ↦ (12 : ℝ) := by
      ext x; simp [divFcq, W, p, dotProduct, Matrix.mulVec]; norm_num
    rw [hEq]; exact continuousOn_const.integrableOn_Icc
  · have hEq : (fun t : ℝ ↦ ∫ x in Set.Icc a b,
        dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))) =
        fun _ ↦ ∫ _x in Set.Icc a b, (8 : ℝ) := by
      ext t; congr 1; ext x; simp [qt, divFq, f, W, p, dotProduct, Matrix.mulVec]; norm_num
    rw [hEq]; exact intervalIntegrable_const
  · have hEq : (fun t : ℝ ↦ ∫ x in Set.Icc a b,
        dotProduct (divFcq x t) ((W x).mulVec (p x t))) =
        fun _ ↦ ∫ _x in Set.Icc a b, (12 : ℝ) := by
      ext t; congr 1; ext x; simp [divFcq, W, p, dotProduct, Matrix.mulVec]; norm_num
    rw [hEq]; exact intervalIntegrable_const

end MultiDimBox

end Papers.arxiv_1311_6900.Hyperbolic
