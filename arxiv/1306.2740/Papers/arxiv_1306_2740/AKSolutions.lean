module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Naz, F. M. Mahomed, Azam Chaudhry, "A
   Partial Hamiltonian Approach for Current Value Hamiltonian Systems", arXiv:1306.2740,
   https://arxiv.org/abs/1306.2740, DOI: https://doi.org/10.1016/j.cnsns.2014.03.023. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1306_2740.AKSymmetries

/-!
# Closed-Form Optimal Growth Trajectories and Transversality for the AK Model

This module formalizes the closed-form general trajectories `(ck20)`–`(ck23)`, transversality
characterization `(ck24)`–`(ck26)`, balanced-growth ratio `(ck27)`, and infinite-horizon utility
optimality for Section 4.2 (`One-Sector Model of Endogenous growth: The AK model`) of R. Naz,
F. M. Mahomed, and Azam Chaudhry, *"A Partial Hamiltonian Approach for Current Value Hamiltonian
Systems"* (`arXiv:1306.2740v1`), under standard Lean axioms.

## Main declarations

- `akSolC`, `akSolK_fromC`, `akSolK`, `akSolK_fromC_akSolC`, `ak_foc_global_sol_iff`: closed-form
  general consumption and capital trajectories `(ck20)`–`(ck23)` and complete global classification
  of positive Pontryagin trajectories when `φ ≠ 0`.
- `ak_transversal_term_eq`, `ak_isAKTransversal_sol_iff`, `akPhi_pos_iff`, `akSolK_zero_eq`:
  transversality simplification `(ck25)`, sharp characterization `a₁ = 0 ∧ φ > 0`, parameter
  inequality `(ck26)`, and balanced-growth ratio `k(t) = (1 / φ) c(t)` (`(ck27)`).
- `akUtility_sub_le_rpow`, `ak_finiteHorizon_utility_diff_le`,
  `ak_optimal_utility_limsup_le_zero`, `ak_benchmark_nonvacuity`: finite-horizon and
  infinite-horizon discounted utility optimality of the balanced-growth path `(c*, k*)` and a
  concrete non-vacuity parameter instantiation.

## Source correspondence

- Equations `(ck20)`–`(ck27)`: `akSolC`, `akSolK_fromC`, `akSolK`, `akSolK_fromC_akSolC`,
  `ak_foc_global_sol_iff`, `ak_transversal_term_eq`, `ak_isAKTransversal_sol_iff`,
  `akPhi_pos_iff`, `akSolK_zero_eq`.
- Infinite-horizon optimality & non-vacuity: `akUtility_sub_le_rpow`,
  `ak_finiteHorizon_utility_diff_le`, `ak_optimal_utility_limsup_le_zero`,
  `ak_benchmark_nonvacuity`.
-/

@[expose] public section

open Filter Interval MeasureTheory Metric Set Topology

namespace Papers.arxiv_1306_2740

private lemma hasDerivAt_exp_mul (r t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
/-! ### 4. Closed-Form Trajectories `(ck20)`–`(ck27)`, Transversality & Optimal Growth -/

/-- Closed-form consumption trajectory `c(t) = c₀ e^{((A - δ - ρ) / θ) t}` (`(ck22)`). -/
noncomputable def akSolC (A δ ρ θ c₀ t : ℝ) : ℝ := c₀ * Real.exp (((A - δ - ρ) / θ) * t)

theorem akSolC_def (A δ ρ θ c₀ : ℝ) :
    akSolC A δ ρ θ c₀ = fun t ↦ c₀ * Real.exp (((A - δ - ρ) / θ) * t) := rfl

@[simp, grind =] theorem akSolC_apply (A δ ρ θ c₀ t : ℝ) :
    akSolC A δ ρ θ c₀ t = c₀ * Real.exp (((A - δ - ρ) / θ) * t) := rfl

theorem akSolC_pos {A δ ρ θ c₀ : ℝ} (hc₀ : 0 < c₀) (t : ℝ) :
    0 < akSolC A δ ρ θ c₀ t := mul_pos hc₀ (Real.exp_pos _)

/-- Capital-consumption feedback relation `(ck20)` from `I₁ = a₁`. -/
noncomputable def akSolK_fromC (A δ n ρ θ a₁ c t : ℝ) : ℝ :=
  ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * Real.exp ((ρ - n) * t) * c ^ θ +
    (1 / akPhi A δ n ρ θ) * c

theorem akSolK_fromC_def (A δ n ρ θ a₁ : ℝ) : akSolK_fromC A δ n ρ θ a₁ = fun c t ↦
    ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * Real.exp ((ρ - n) * t) * c ^ θ +
      (1 / akPhi A δ n ρ θ) * c := rfl

@[simp, grind =] theorem akSolK_fromC_apply (A δ n ρ θ a₁ c t : ℝ) :
    akSolK_fromC A δ n ρ θ a₁ c t =
      ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * Real.exp ((ρ - n) * t) * c ^ θ +
        (1 / akPhi A δ n ρ θ) * c := rfl

/-- Closed-form capital trajectory `k(t)` (`(ck23)`). -/
noncomputable def akSolK (A δ n ρ θ a₁ c₀ t : ℝ) : ℝ :=
  ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * c₀ ^ θ * Real.exp ((A - δ - n) * t) +
    (1 / akPhi A δ n ρ θ) * c₀ * Real.exp (((A - δ - ρ) / θ) * t)

theorem akSolK_def (A δ n ρ θ a₁ c₀ : ℝ) : akSolK A δ n ρ θ a₁ c₀ = fun t ↦
    ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * c₀ ^ θ * Real.exp ((A - δ - n) * t) +
      (1 / akPhi A δ n ρ θ) * c₀ * Real.exp (((A - δ - ρ) / θ) * t) := rfl

@[simp, grind =] theorem akSolK_apply (A δ n ρ θ a₁ c₀ t : ℝ) :
    akSolK A δ n ρ θ a₁ c₀ t =
      ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * c₀ ^ θ * Real.exp ((A - δ - n) * t) +
        (1 / akPhi A δ n ρ θ) * c₀ * Real.exp (((A - δ - ρ) / θ) * t) := rfl

/-- Substitution of `(ck22)` into `(ck20)` yields `(ck23)` when `c₀ > 0` and `θ ≠ 0`. -/
theorem akSolK_fromC_akSolC {A δ n ρ θ c₀ : ℝ} (hθ₀ : θ ≠ 0) (hc₀ : 0 < c₀) (a₁ t : ℝ) :
    akSolK_fromC A δ n ρ θ a₁ (akSolC A δ ρ θ c₀ t) t = akSolK A δ n ρ θ a₁ c₀ t := by
  dsimp only [akSolK_fromC, akSolC, akSolK]
  rw [Real.mul_rpow hc₀.le (Real.exp_pos _).le, ← Real.exp_mul,
    (show ((A - δ - ρ) / θ) * t * θ = (A - δ - ρ) * t by field_simp [hθ₀])]
  have hexp2 : Real.exp ((ρ - n) * t) * Real.exp ((A - δ - ρ) * t) =
      Real.exp ((A - δ - n) * t) := by rw [← Real.exp_add]; congr 1; ring
  calc ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * Real.exp ((ρ - n) * t) *
          (c₀ ^ θ * Real.exp ((A - δ - ρ) * t)) +
        (1 / akPhi A δ n ρ θ) * (c₀ * Real.exp (((A - δ - ρ) / θ) * t))
      = ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * c₀ ^ θ *
          (Real.exp ((ρ - n) * t) * Real.exp ((A - δ - ρ) * t)) +
        (1 / akPhi A δ n ρ θ) * c₀ * Real.exp (((A - δ - ρ) / θ) * t) := by ring
    _ = _ := by rw [hexp2]

/-- Complete classification of global positive solutions of `IsAKFOCSolOn A δ n ρ θ c k lam
Set.univ` (`θ > 0`, `θ ≠ 1`, `φ ≠ 0`) via `(ck22)`–`(ck23)`. -/
theorem ak_foc_global_sol_iff {A δ n ρ θ : ℝ} {c k lam : ℝ → ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hφ : akPhi A δ n ρ θ ≠ 0) :
    ((∀ t, 0 < c t) ∧ IsAKFOCSolOn A δ n ρ θ c k lam Set.univ) ↔
      ∃ a₁ c₀ : ℝ, 0 < c₀ ∧
        (∀ t, c t = akSolC A δ ρ θ c₀ t) ∧
        (∀ t, k t = akSolK A δ n ρ θ a₁ c₀ t) ∧
        (∀ t, lam t = (akSolC A δ ρ θ c₀ t) ^ (-θ)) := by
  have hθ₀ : θ ≠ 0 := hθ.ne'
  constructor
  · rintro ⟨hc_pos, hfoc⟩
    let a₁ : ℝ := akFirstIntegral1 A δ n ρ θ 0 (k 0) (c 0); let c₀ : ℝ := c 0
    have hc₀ : 0 < c₀ := hc_pos 0
    have hcons := (ak_basis_partialHamiltonian_and_firstIntegrals (A := A) (δ := δ) (n := n)
      (ρ := ρ) hθ hθ₁).2.2.2.2 isOpen_univ isPreconnected_univ (fun t _ ↦ hc_pos t) hfoc
    have hinv : ∀ (x : ℝ), 0 < x → (x ^ (-θ)) ^ (-1 / θ) = x := fun x hx ↦
      akOptimalControl_of_rpow_neg hθ hx 0 0
    have hc_eq : ∀ t, c t = akSolC A δ ρ θ c₀ t := fun t ↦ by
      have hI3 := (hcons t (mem_univ t) 0 (mem_univ 0)).2.2
      rw [akFirstIntegral3_apply, akFirstIntegral3_apply] at hI3
      simp only [mul_zero, Real.exp_zero, mul_one] at hI3
      have hpow : c t ^ (-θ) = c₀ ^ (-θ) * Real.exp ((ρ - A + δ) * t) := by
        calc c t ^ (-θ) = (c t ^ (-θ) * Real.exp (-(ρ - A + δ) * t)) *
              Real.exp ((ρ - A + δ) * t) := by
                rw [mul_assoc, ← Real.exp_add,
                  show -(ρ - A + δ) * t + (ρ - A + δ) * t = 0 by ring, Real.exp_zero, mul_one]
          _ = c₀ ^ (-θ) * Real.exp ((ρ - A + δ) * t) := by rw [hI3]
      have h1 := congrArg (· ^ (-1 / θ)) hpow
      rw [hinv (c t) (hc_pos t),
        Real.mul_rpow (Real.rpow_pos_of_pos hc₀ (-θ)).le (Real.exp_pos _).le,
        hinv c₀ hc₀, ← Real.exp_mul,
        show (ρ - A + δ) * t * (-1 / θ) = ((A - δ - ρ) / θ) * t by field_simp [hθ₀]; ring] at h1
      exact h1
    have hk_eq : ∀ t, k t = akSolK A δ n ρ θ a₁ c₀ t := fun t ↦ by
      have hI1 : akFirstIntegral1 A δ n ρ θ t (k t) (c t) = a₁ :=
        (hcons t (mem_univ t) 0 (mem_univ 0)).1
      have hfst : (((1 - θ) / (akPhi A δ n ρ θ * θ)) * Real.exp ((ρ - n) * t) *
            ((akFirstIntegral3 A δ ρ θ t (c t) * Real.exp ((ρ - A + δ) * t)) ^ (-1 / θ)) ^ θ *
            akFirstIntegral1 A δ n ρ θ t (k t) (c t) +
          (1 / akPhi A δ n ρ θ) *
            ((akFirstIntegral3 A δ ρ θ t (c t) * Real.exp ((ρ - A + δ) * t)) ^ (-1 / θ))) =
          k t :=
        congrArg Prod.fst
          ((akFirstIntegralEquiv A δ n ρ θ t hθ hθ₁ hφ).left_inv (k t, ⟨c t, hc_pos t⟩))
      have h3 : (akFirstIntegral3 A δ ρ θ t (c t) * Real.exp ((ρ - A + δ) * t)) ^ (-1 / θ) =
          c t := by
        rw [akFirstIntegral3_apply, mul_assoc, ← Real.exp_add,
          show -(ρ - A + δ) * t + (ρ - A + δ) * t = 0 by ring,
          Real.exp_zero, mul_one]; exact hinv (c t) (hc_pos t)
      rw [hI1, h3] at hfst
      rw [hfst.symm, hc_eq t, ← akSolK_fromC_akSolC hθ₀ hc₀ a₁ t, akSolK_fromC_apply]; ring
    exact ⟨a₁, c₀, hc₀, hc_eq, hk_eq, fun t ↦ by rw [(hfoc t (mem_univ t)).1, hc_eq t]⟩
  · rintro ⟨a₁, c₀, hc₀, hc_eq, hk_eq, hlam_eq⟩
    refine ⟨fun t ↦ hc_eq t ▸ akSolC_pos hc₀ t, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [hlam_eq t, hc_eq t]
    · rw [show k = akSolK A δ n ρ θ a₁ c₀ from funext hk_eq, hc_eq t]
      have hd := ((hasDerivAt_exp_mul (A - δ - n) t).const_mul
          (((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * c₀ ^ θ)).add
        ((hasDerivAt_exp_mul ((A - δ - ρ) / θ) t).const_mul ((1 / akPhi A δ n ρ θ) * c₀))
      have hval : ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * c₀ ^ θ *
            ((A - δ - n) * Real.exp ((A - δ - n) * t)) +
          (1 / akPhi A δ n ρ θ) * c₀ *
            (((A - δ - ρ) / θ) * Real.exp (((A - δ - ρ) / θ) * t)) =
          (A - δ - n) * akSolK A δ n ρ θ a₁ c₀ t - akSolC A δ ρ θ c₀ t := by
        dsimp only [akSolK, akSolC]
        let φ : ℝ := akPhi A δ n ρ θ
        have hφθ : φ * θ ≠ 0 := mul_ne_zero hφ hθ₀
        have hφ_mul : φ * θ = ρ - n * θ + (θ - 1) * (A - δ) := by
          dsimp only [φ]; rw [akPhi_apply]; field_simp [hθ₀]
        have h1 : (φ * θ) * ((1 - θ) / (φ * θ)) = 1 - θ := mul_div_cancel₀ _ hφθ
        have h2 : (φ * θ) * (1 / φ) = θ := by rw [mul_one_div, mul_div_cancel_left₀ _ hφ]
        have h3 : θ * ((A - δ - ρ) / θ) = A - δ - ρ := mul_div_cancel₀ _ hθ₀
        apply mul_left_cancel₀ hφθ
        have hlhs : (φ * θ) * (((1 - θ) / (φ * θ)) * a₁ * c₀ ^ θ *
              ((A - δ - n) * Real.exp ((A - δ - n) * t)) +
            (1 / φ) * c₀ * (((A - δ - ρ) / θ) * Real.exp (((A - δ - ρ) / θ) * t))) =
            (1 - θ) * a₁ * c₀ ^ θ * ((A - δ - n) * Real.exp ((A - δ - n) * t)) +
              c₀ * ((A - δ - ρ) * Real.exp (((A - δ - ρ) / θ) * t)) := by
          calc _ = ((φ * θ) * ((1 - θ) / (φ * θ))) * a₁ * c₀ ^ θ *
                  ((A - δ - n) * Real.exp ((A - δ - n) * t)) +
                ((φ * θ) * (1 / φ)) * c₀ *
                  (((A - δ - ρ) / θ) * Real.exp (((A - δ - ρ) / θ) * t)) := by ring
            _ = (1 - θ) * a₁ * c₀ ^ θ * ((A - δ - n) * Real.exp ((A - δ - n) * t)) +
                  c₀ * ((θ * ((A - δ - ρ) / θ)) * Real.exp (((A - δ - ρ) / θ) * t)) := by
                rw [h1, h2]; ring
            _ = _ := by rw [h3]
        have hrhs : (φ * θ) * ((A - δ - n) * (((1 - θ) / (φ * θ)) * a₁ * c₀ ^ θ *
              Real.exp ((A - δ - n) * t) +
            (1 / φ) * c₀ * Real.exp (((A - δ - ρ) / θ) * t)) -
            c₀ * Real.exp (((A - δ - ρ) / θ) * t)) =
            (A - δ - n) * ((1 - θ) * a₁ * c₀ ^ θ * Real.exp ((A - δ - n) * t) +
              θ * c₀ * Real.exp (((A - δ - ρ) / θ) * t)) -
              (φ * θ) * (c₀ * Real.exp (((A - δ - ρ) / θ) * t)) := by
          calc _ = (A - δ - n) * (((φ * θ) * ((1 - θ) / (φ * θ))) * a₁ * c₀ ^ θ *
                  Real.exp ((A - δ - n) * t) +
                ((φ * θ) * (1 / φ)) * c₀ * Real.exp (((A - δ - ρ) / θ) * t)) -
                (φ * θ) * (c₀ * Real.exp (((A - δ - ρ) / θ) * t)) := by ring
            _ = _ := by rw [h1, h2]
        rw [hlhs, hrhs, hφ_mul]; ring
      exact hval ▸ hd
    · have hlam_simp : lam = fun s ↦ c₀ ^ (-θ) * Real.exp (-(A - δ - ρ) * s) := by
        ext s; rw [hlam_eq s]; dsimp only [akSolC]
        rw [Real.mul_rpow hc₀.le (Real.exp_pos _).le, ← Real.exp_mul,
          (show ((A - δ - ρ) / θ) * s * (-θ) = -(A - δ - ρ) * s by field_simp [hθ₀])]
      rw [hlam_simp]
      exact ((hasDerivAt_exp_mul (-(A - δ - ρ)) t).const_mul (c₀ ^ (-θ))).congr_deriv (by ring)

/-- Exact algebraic simplification `(ck25)` of the transversality product
`e^{-(ρ - n) t} λ(t) k(t)` along the closed-form trajectory `(ck22)`–`(ck23)`. -/
theorem ak_transversal_term_eq {A δ n ρ θ a₁ c₀ : ℝ}
    (hθ₀ : θ ≠ 0) (hc₀ : 0 < c₀) (t : ℝ) :
    Real.exp (-(ρ - n) * t) * (akSolC A δ ρ θ c₀ t) ^ (-θ) * akSolK A δ n ρ θ a₁ c₀ t =
      ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ +
        (1 / akPhi A δ n ρ θ) * c₀ ^ (1 - θ) * Real.exp (-akPhi A δ n ρ θ * t) := by
  dsimp only [akSolC, akSolK]
  rw [Real.mul_rpow hc₀.le (Real.exp_pos _).le, ← Real.exp_mul,
    (show ((A - δ - ρ) / θ) * t * (-θ) = -(A - δ - ρ) * t by field_simp [hθ₀])]
  have he1 : Real.exp (-(ρ - n) * t) * Real.exp (-(A - δ - ρ) * t) *
      Real.exp ((A - δ - n) * t) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add,
      show -(ρ - n) * t + -(A - δ - ρ) * t + (A - δ - n) * t = 0 by ring, Real.exp_zero]
  have he2 : Real.exp (-(ρ - n) * t) * Real.exp (-(A - δ - ρ) * t) *
      Real.exp (((A - δ - ρ) / θ) * t) = Real.exp (-akPhi A δ n ρ θ * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [akPhi_apply]; field_simp [hθ₀]; ring
  have hc1 : c₀ ^ (-θ) * c₀ ^ θ = 1 := by rw [← Real.rpow_add hc₀]; simp
  have hc2 : c₀ ^ (-θ) * c₀ = c₀ ^ (1 - θ) := by
    rw [← Real.rpow_add_one hc₀.ne']; congr 1; ring
  calc _ = ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁ * (c₀ ^ (-θ) * c₀ ^ θ) *
          (Real.exp (-(ρ - n) * t) * Real.exp (-(A - δ - ρ) * t) * Real.exp ((A - δ - n) * t)) +
        (1 / akPhi A δ n ρ θ) * (c₀ ^ (-θ) * c₀) *
          (Real.exp (-(ρ - n) * t) * Real.exp (-(A - δ - ρ) * t) *
            Real.exp (((A - δ - ρ) / θ) * t)) := by ring
    _ = _ := by rw [he1, he2, hc1, hc2]; ring

/-- Transversality characterization `(ck24)`–`(ck26)` along the closed-form solution family:
`IsAKTransversal` holds if and only if `a₁ = 0` and `0 < φ`. -/
theorem ak_isAKTransversal_sol_iff {A δ n ρ θ a₁ c₀ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hφ : akPhi A δ n ρ θ ≠ 0) (hc₀ : 0 < c₀) :
    IsAKTransversal ρ n (fun t ↦ (akSolC A δ ρ θ c₀ t) ^ (-θ)) (akSolK A δ n ρ θ a₁ c₀) ↔
      a₁ = 0 ∧ 0 < akPhi A δ n ρ θ := by
  have hθ₀ : θ ≠ 0 := hθ.ne'; have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
  rw [isAKTransversal_iff]; simp_rw [ak_transversal_term_eq hθ₀ hc₀]
  let A₀ : ℝ := ((1 - θ) / (akPhi A δ n ρ θ * θ)) * a₁
  let B₀ : ℝ := (1 / akPhi A δ n ρ θ) * c₀ ^ (1 - θ)
  have hB₀_ne : B₀ ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hφ) (Real.rpow_pos_of_pos hc₀ (1 - θ)).ne'
  have hlim : 0 < akPhi A δ n ρ θ →
      Tendsto (fun t ↦ A₀ + B₀ * Real.exp (-akPhi A δ n ρ θ * t)) atTop (𝓝 A₀) := fun hφ_pos ↦ by
    simpa using tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hφ_pos))).const_mul B₀)
  constructor
  · intro htend
    have hφ_pos : 0 < akPhi A δ n ρ θ := by
      by_contra hle; push Not at hle
      have hexp_atTop := Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop (neg_pos.mpr (lt_of_le_of_ne hle hφ)))
      rcases lt_or_gt_of_ne hB₀_ne with hB_neg | hB_pos
      · exact not_tendsto_nhds_of_tendsto_atBot
          (tendsto_atBot_add_const_left atTop A₀ (hexp_atTop.const_mul_atTop_of_neg hB_neg))
          0 htend
      · exact not_tendsto_nhds_of_tendsto_atTop
          (tendsto_atTop_add_const_left atTop A₀ (hexp_atTop.const_mul_atTop hB_pos)) 0 htend
    exact ⟨(mul_eq_zero.mp (tendsto_nhds_unique htend (hlim hφ_pos)).symm).resolve_left
      (div_ne_zero h1θ (mul_ne_zero hφ hθ₀)), hφ_pos⟩
  · rintro ⟨ha₁, hφ_pos⟩
    have h := hlim hφ_pos; have hA₀ : A₀ = 0 := by simp [A₀, ha₁]
    change Tendsto (fun t ↦ A₀ + B₀ * Real.exp (-akPhi A δ n ρ θ * t)) atTop (𝓝 0)
    simp only [hA₀, zero_add] at h ⊢; exact h

/-- Parameter inequality `(ck26)` equivalent to `0 < akPhi A δ n ρ θ` when `θ > 0`. -/
theorem akPhi_pos_iff {A δ n ρ θ : ℝ} (hθ : 0 < θ) :
    0 < akPhi A δ n ρ θ ↔ ρ + δ > (1 - θ) * (A - δ) + n * θ + δ := by
  rw [akPhi_apply, mul_pos_iff_of_pos_left (one_div_pos.mpr hθ)]
  constructor <;> intro h <;> linarith

/-- Balanced-growth capital-consumption ratio `k(t) = (1 / φ) c(t)` (`(ck27)`) when `a₁ = 0`. -/
theorem akSolK_zero_eq (A δ n ρ θ c₀ t : ℝ) :
    akSolK A δ n ρ θ 0 c₀ t = (1 / akPhi A δ n ρ θ) * akSolC A δ ρ θ c₀ t := by
  simp only [akSolK, akSolC, mul_zero, zero_mul, zero_add, mul_assoc]

/-- Concavity upper bound `u(c) - u(c*) ≤ (c*) ^ (-θ) * (c - c*)` for isoelastic utility `akUtility
θ` on `c, c* > 0` for all `θ > 0`, `θ ≠ 1`. -/
theorem akUtility_sub_le_rpow {θ c cStar : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≠ 1)
    (hc : 0 < c) (hcStar : 0 < cStar) :
    akUtility θ c - akUtility θ cStar ≤ cStar ^ (-θ) * (c - cStar) := by
  rcases lt_trichotomy c cStar with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (akUtility θ) (fun x ↦ x ^ (-θ)) hlt
      (fun x hx ↦
        (hasDerivAt_akUtility hθ₁ (lt_of_lt_of_le hc hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_akUtility hθ₁ (lt_trans hc hx.1))
    have hmon := Real.rpow_le_rpow_of_nonpos (lt_trans hc hξ.1) hξ.2.le (neg_nonpos.mpr hθ.le)
    have hsub_pos : 0 < cStar - c := sub_pos.mpr hlt
    have heq := (div_eq_iff hsub_pos.ne').mp hslope.symm
    have hmul := mul_le_mul_of_nonneg_right hmon hsub_pos.le; linarith
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (akUtility θ) (fun x ↦ x ^ (-θ)) hgt
      (fun x hx ↦
        (hasDerivAt_akUtility hθ₁ (lt_of_lt_of_le hcStar hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_akUtility hθ₁ (lt_trans hcStar hx.1))
    have hmon := Real.rpow_le_rpow_of_nonpos hcStar hξ.1.le (neg_nonpos.mpr hθ.le)
    have hsub_pos : 0 < c - cStar := sub_pos.mpr hgt
    have heq := (div_eq_iff hsub_pos.ne').mp hslope.symm
    have hmul := mul_le_mul_of_nonneg_right hmon hsub_pos.le; linarith

/-- Finite-horizon discounted utility gap bound along any feasible positive capital-consumption
path `(k, c)` relative to the balanced-growth path `c*(t) = φ k₀ e^{((A - δ - ρ)/θ) t}`,
`k*(t) = k₀ e^{((A - δ - ρ)/θ) t}` (`k(0) = k₀ > 0`, `φ > 0`). -/
theorem ak_finiteHorizon_utility_diff_le {A δ n ρ θ k₀ T : ℝ} {k c : ℝ → ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hφ : 0 < akPhi A δ n ρ θ) (hk₀ : 0 < k₀) (hT : 0 ≤ T)
    (hk_init : k 0 = k₀)
    (hc_pos : ∀ t ∈ Icc 0 T, 0 < c t)
    (hc_cont : ContinuousOn c (Icc 0 T))
    (hk_deriv : ∀ t ∈ Icc 0 T, HasDerivAt k ((A - δ - n) * k t - c t) t) :
    let cStar : ℝ → ℝ := akSolC A δ ρ θ (akPhi A δ n ρ θ * k₀)
    let kStar : ℝ → ℝ := akSolC A δ ρ θ k₀
    ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) * (akUtility θ (c t) - akUtility θ (cStar t)) ≤
      Real.exp (-(ρ - n) * T) * (cStar T) ^ (-θ) * kStar T -
        Real.exp (-(ρ - n) * T) * (cStar T) ^ (-θ) * k T := by
  intro cStar kStar
  have hcStar_pos : ∀ t, 0 < cStar t := fun t ↦ akSolC_pos (mul_pos hφ hk₀) t
  have hkStar_eq : kStar = akSolK A δ n ρ θ 0 (akPhi A δ n ρ θ * k₀) := by
    ext t; rw [akSolK_zero_eq]; dsimp only [kStar, cStar, akSolC]; field_simp [hφ.ne']
  have hkStar_foc := ((ak_foc_global_sol_iff (A := A) (δ := δ) (n := n) (ρ := ρ)
    hθ hθ₁ hφ.ne').mpr ⟨0, akPhi A δ n ρ θ * k₀, mul_pos hφ hk₀, fun _ ↦ rfl,
    fun t ↦ congrFun hkStar_eq t, fun _ ↦ rfl⟩).2
  let μ : ℝ → ℝ := fun t ↦ Real.exp (-(ρ - n) * t) * (cStar t) ^ (-θ)
  have hμ_deriv : ∀ t, HasDerivAt μ (-(A - δ - n) * μ t) t := fun t ↦ by
    have hval : -(ρ - n) * Real.exp (-(ρ - n) * t) * (cStar t) ^ (-θ) +
        Real.exp (-(ρ - n) * t) * (-(A - δ - ρ) * (cStar t) ^ (-θ)) = -(A - δ - n) * μ t := by
      dsimp only [μ]; ring
    exact hval ▸ (hasDerivAt_exp_mul (-(ρ - n)) t).mul (hkStar_foc t (mem_univ t)).2.2
  let F : ℝ → ℝ := fun t ↦ -μ t * (k t - kStar t)
  have hF_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt F (μ t * (c t - cStar t)) t := fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    have hval : -(-(A - δ - n) * μ t) * (k t - kStar t) +
        (-μ t) * (((A - δ - n) * k t - c t) - ((A - δ - n) * kStar t - cStar t)) =
        μ t * (c t - cStar t) := by ring
    exact hval ▸ ((hμ_deriv t).neg).mul ((hk_deriv t ht).sub (hkStar_foc t (mem_univ t)).2.1)
  have hcStar_cont : Continuous cStar :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint_rhs : IntervalIntegrable (fun t ↦ μ t * (c t - cStar t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hcStar_cont.rpow_const fun t ↦ Or.inl (hcStar_pos t).ne')).continuousOn.mul
      (hc_cont.sub hcStar_cont.continuousOn)).integrableOn_Icc
  have hint_lhs : IntervalIntegrable
      (fun t ↦ Real.exp (-(ρ - n) * t) * (akUtility θ (c t) - akUtility θ (cStar t)))
      volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((hc_cont.rpow_const fun t ht ↦ Or.inl (hc_pos t ht).ne').sub
        continuousOn_const).div_const (1 - θ) |>.sub
        (((hcStar_cont.continuousOn.rpow_const fun t _ ↦ Or.inl (hcStar_pos t).ne').sub
          continuousOn_const).div_const (1 - θ)))).integrableOn_Icc
  have hint_le := intervalIntegral.integral_mono_on hT hint_lhs hint_rhs fun t ht ↦ by
    dsimp only [μ]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (akUtility_sub_le_rpow hθ hθ₁ (hc_pos t ht) (hcStar_pos t)) (Real.exp_pos _).le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_rhs] at hint_le
  have hF0 : F 0 = 0 := by simp [F, hk_init, kStar]
  have hFT : F T = Real.exp (-(ρ - n) * T) * (cStar T) ^ (-θ) * kStar T -
      Real.exp (-(ρ - n) * T) * (cStar T) ^ (-θ) * k T := by dsimp only [F, μ]; ring
  linarith

/-- Infinite-horizon utility optimality of the balanced-growth AK trajectory `(c*, k*)`: any
feasible positive path `(k, c)` on `[0, ∞)` with `k(0) = k₀ > 0` and
`liminf_{t → ∞} e^{-(ρ - n) t} c*(t)^{-θ} k(t) ≥ 0` satisfies
`limsup_{T → ∞} ∫_0^T e^{-(ρ - n) t} (u(c(t)) - u(c*(t))) dt ≤ 0`. -/
theorem ak_optimal_utility_limsup_le_zero {A δ n ρ θ k₀ : ℝ} {k c : ℝ → ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hφ : 0 < akPhi A δ n ρ θ) (hk₀ : 0 < k₀)
    (hk_init : k 0 = k₀)
    (hc_pos : ∀ t ≥ 0, 0 < c t)
    (hc_cont : ContinuousOn c (Ici 0))
    (hk_deriv : ∀ t ≥ 0, HasDerivAt k ((A - δ - n) * k t - c t) t)
    (hliminf : 0 ≤ liminf (fun t ↦ Real.exp (-(ρ - n) * t) *
        (akSolC A δ ρ θ (akPhi A δ n ρ θ * k₀) t) ^ (-θ) * k t) atTop)
    (hlb : IsBoundedUnder (· ≥ ·) atTop
      (fun t ↦ Real.exp (-(ρ - n) * t) *
        (akSolC A δ ρ θ (akPhi A δ n ρ θ * k₀) t) ^ (-θ) * k t)) :
    let cStar : ℝ → ℝ := akSolC A δ ρ θ (akPhi A δ n ρ θ * k₀)
    limsup (fun T ↦ ∫ t in (0 : ℝ)..T,
      Real.exp (-(ρ - n) * t) * (akUtility θ (c t) - akUtility θ (cStar t))) atTop ≤ 0 := by
  intro cStar; let kStar : ℝ → ℝ := akSolC A δ ρ θ k₀
  let I : ℝ → ℝ := fun T ↦ ∫ t in (0 : ℝ)..T,
    Real.exp (-(ρ - n) * t) * (akUtility θ (c t) - akUtility θ (cStar t))
  have hkStar_eq : kStar = akSolK A δ n ρ θ 0 (akPhi A δ n ρ θ * k₀) := by
    ext t; rw [akSolK_zero_eq]; dsimp only [kStar, cStar, akSolC]; field_simp [hφ.ne']
  have htrans_star : Tendsto
      (fun T ↦ Real.exp (-(ρ - n) * T) * (cStar T) ^ (-θ) * kStar T) atTop (𝓝 0) := by
    have ht := (ak_isAKTransversal_sol_iff (A := A) (δ := δ) (n := n) (ρ := ρ)
      (a₁ := 0) hθ hθ₁ hφ.ne' (mul_pos hφ hk₀)).mpr ⟨rfl, hφ⟩
    rwa [isAKTransversal_iff, ← hkStar_eq] at ht
  have hev_le : ∀ ε > 0, ∀ᶠ T in atTop, I T ≤ ε := fun ε hε ↦ by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      htrans_star.eventually (gt_mem_nhds (half_pos hε)),
      eventually_lt_of_lt_liminf (lt_of_lt_of_le (neg_lt_zero.mpr (half_pos hε)) hliminf) hlb]
      with T hT hs hk
    have hfin := ak_finiteHorizon_utility_diff_le (A := A) (δ := δ) (n := n) (ρ := ρ)
      hθ hθ₁ hφ hk₀ hT hk_init (fun t ht ↦ hc_pos t ht.1)
      (hc_cont.mono fun t ht ↦ ht.1) (fun t ht ↦ hk_deriv t ht.1)
    change I T ≤ Real.exp (-(ρ - n) * T) * (cStar T) ^ (-θ) * kStar T -
      Real.exp (-(ρ - n) * T) * (cStar T) ^ (-θ) * k T at hfin
    linarith
  rw [Filter.limsup_eq]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  by_cases hbb : BddBelow { a : ℝ | ∀ᶠ T in atTop, I T ≤ a }
  · exact csInf_le hbb (hev_le ε hε)
  · rw [Real.sInf_of_not_bddBelow hbb]; exact hε.le

/-- Non-vacuity benchmark instantiation: for `A = 3`, `δ = 1/2`, `n = 1/2`, `ρ = 1`, `θ = 3/2`,
`k₀ = 1`, all parameter conditions (`θ > 0`, `θ ≠ 1`, `θ ≠ 2`, `φ = 1 > 0`, `(ck26)`), partial
Hamiltonian conservation laws, closed-form trajectories, transversality, and infinite-horizon
optimality hold simultaneously. -/
theorem ak_benchmark_nonvacuity :
    let A : ℝ := 3; let δ : ℝ := 1 / 2; let n : ℝ := 1 / 2
    let ρ : ℝ := 1; let θ : ℝ := 3 / 2; let k₀ : ℝ := 1
    let cStar : ℝ → ℝ := akSolC A δ ρ θ (akPhi A δ n ρ θ * k₀)
    let kStar : ℝ → ℝ := akSolK A δ n ρ θ 0 (akPhi A δ n ρ θ * k₀)
    let lamStar : ℝ → ℝ := fun t ↦ (cStar t) ^ (-θ)
    0 < θ ∧ θ ≠ 1 ∧ θ ≠ 2 ∧ akPhi A δ n ρ θ = 1 ∧
      ρ + δ > (1 - θ) * (A - δ) + n * θ + δ ∧
      IsPartialHamiltonianOperatorOn (akGen1 ρ n θ) (akReducedH A δ n θ)
        (akDiscountForce ρ n) akPhaseDomain ∧
      IsPartialHamiltonianOperatorOn (akGen2 A δ n ρ θ) (akReducedH A δ n θ)
        (akDiscountForce ρ n) akPhaseDomain ∧
      IsPartialHamiltonianOperatorOn (akGen3 A δ ρ) (akReducedH A δ n θ)
        (akDiscountForce ρ n) akPhaseDomain ∧
      IsAKFOCSolOn A δ n ρ θ cStar kStar lamStar Set.univ ∧
      IsAKTransversal ρ n lamStar kStar ∧
      kStar 0 = k₀ ∧
      (∀ t, cStar t = Real.exp t ∧ kStar t = Real.exp t) := by
  intro A δ n ρ θ k₀ cStar kStar lamStar
  have ⟨hθ, hθ₁, hθ₂⟩ : 0 < θ ∧ θ ≠ 1 ∧ θ ≠ 2 := by norm_num [θ]
  have hφ : akPhi A δ n ρ θ = 1 := by rw [akPhi_apply]; norm_num [A, δ, n, ρ, θ]
  have ⟨hφ_ne, hφ_pos⟩ : akPhi A δ n ρ θ ≠ 0 ∧ 0 < akPhi A δ n ρ θ := by rw [hφ]; norm_num
  have hc₀ : 0 < akPhi A δ n ρ θ * k₀ := mul_pos hφ_pos (by norm_num [k₀])
  have hbas :=
    ak_basis_partialHamiltonian_and_firstIntegrals (A := A) (δ := δ) (n := n) (ρ := ρ) hθ hθ₁
  have hfoc := ((ak_foc_global_sol_iff (A := A) (δ := δ) (n := n) (ρ := ρ) hθ hθ₁ hφ_ne).mpr
    ⟨0, akPhi A δ n ρ θ * k₀, hc₀, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩).2
  have htrans :=
    (ak_isAKTransversal_sol_iff (A := A) (δ := δ) (n := n) (ρ := ρ) (a₁ := 0) hθ hθ₁ hφ_ne hc₀).mpr
      ⟨rfl, hφ_pos⟩
  have hvals : ∀ t, cStar t = Real.exp t ∧ kStar t = Real.exp t := fun t ↦ by
    have hc : akSolC A δ ρ θ (1 * k₀) t = Real.exp t := by
      dsimp only [akSolC]; norm_num [A, δ, ρ, θ, k₀]
    exact ⟨by dsimp only [cStar]; rw [hφ]; exact hc,
      by dsimp only [kStar]; rw [akSolK_zero_eq, hφ, one_div_one, one_mul]; exact hc⟩
  exact ⟨hθ, hθ₁, hθ₂, hφ, (akPhi_pos_iff hθ).mp hφ_pos, hbas.1, hbas.2.1, hbas.2.2.1,
    hfoc, htrans, by rw [(hvals 0).2, Real.exp_zero], hvals⟩

end Papers.arxiv_1306_2740
