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

public import Papers.arxiv_1306_2740.AKModel

/-!
# Partial Hamiltonian Symmetries and First Integrals for the AK Model

This module formalizes the determining-equation power separation, characteristic ODEs,
three-parameter partial Hamiltonian operator family, and conserved first integrals for Section 4.2
(`One-Sector Model of Endogenous growth: The AK model`) of R. Naz, F. M. Mahomed, and Azam Chaudhry,
*"A Partial Hamiltonian Approach for Current Value Hamiltonian Systems"* (`arXiv:1306.2740v1`), in
standard Lean axioms.

## Main declarations

- `akPointGenerator`, `akPointGauge`, `akDeterminingEqAt`,
  `ak_satisfiesPartialHamiltonianEqAt_iff`, `akSatisfiesODE_a1`, `akSatisfiesODE_a2`,
  `ak_ansatz_satisfies_determiningEq`, `ak_determiningEq_iff_ansatz`,
  `ak_theta_two_extra_generator_witness`: partial Hamiltonian determining equation `(ck7)`,
  power separation `(ck8)`–`(ck10)`, bidirectional classification for `θ ≠ 2`, and resonant
  sharpness at `θ = 2`.
- `akPhi`, `akSol_a1`, `akSol_a2`, `akSatisfiesODE_a1_iff`, `akSatisfiesODE_a2_iff`,
  `akFamilyGen`, `akFamilyGauge`, `akGen1`, `akGauge1`, `akGen2`, `akGauge2`, `akGen3`,
  `akGauge3`, `akFirstIntegral1`, `akFirstIntegral2`, `akFirstIntegral3`,
  `ak_basis_partialHamiltonian_and_firstIntegrals`, `akFirstIntegral2_eq_of_akFirstIntegral3`,
  `akFirstIntegralEquiv`: characteristic ODE solutions `(ck11)`–`(ck12)`, three-parameter partial
  Hamiltonian operator family `(ckb13)`, conserved first integrals `(ck13)`, functional
  dependence, and phase-space coordinate bijection.

## Source correspondence

- Equations `(ck7)`–`(ck10)`: `akPointGenerator`, `akPointGauge`, `akDeterminingEqAt`,
  `ak_satisfiesPartialHamiltonianEqAt_iff`, `akSatisfiesODE_a1`, `akSatisfiesODE_a2`,
  `ak_ansatz_satisfies_determiningEq`, `ak_determiningEq_iff_ansatz`,
  `ak_theta_two_extra_generator_witness`.
- Equations `(ck11)`–`(ck13)` and `(ckb13)`: `akPhi`, `akSol_a1`, `akSol_a2`,
  `akSatisfiesODE_a1_iff`, `akSatisfiesODE_a2_iff`, `akFamilyGen`, `akFamilyGauge`,
  `akGen1`, `akGauge1`, `akGen2`, `akGauge2`, `akGen3`, `akGauge3`, `akFirstIntegral1`,
  `akFirstIntegral2`, `akFirstIntegral3`, `ak_basis_partialHamiltonian_and_firstIntegrals`,
  `akFirstIntegral2_eq_of_akFirstIntegral3`, `akFirstIntegralEquiv`.

## Mathematical notes

Separating powers of `c` in Eq. `(ck7)` to deduce `(ck8)` requires `θ ≠ 2` so that
`{2 - θ, 1, 0, 1 - θ, -θ}` are pairwise distinct (at `θ = 2`, `c^{2 - θ} = 1` merges two exponents
and admits a non-ansatz generator, verified in `ak_theta_two_extra_generator_witness`), and spanning
the full two-dimensional solution space of Eq. `(ck9)` via `(ck11)` requires `φ ≠ 0`.
-/

@[expose] public section

open Filter Interval MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_1306_2740
/-! ### 1. Calculus & Linear ODE Helpers -/

private lemma hasDerivAt_exp_mul (r t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp

private lemma rpow_linearIndependent_on_Ioi :
    ∀ {m : ℕ} (c p : Fin m → ℝ),
      Function.Injective p →
      (∀ x > 0, ∑ i : Fin m, c i * x ^ p i = 0) →
      ∀ i : Fin m, c i = 0 := by
  intro m; induction m with
  | zero => intro _ _ _ _ i; exact Fin.elim0 i
  | succ m ih =>
    intro c p hinj hsum
    have hdiv : ∀ x > 0, c 0 + ∑ j : Fin m, c j.succ * x ^ (p j.succ - p 0) = 0 := fun x hx ↦ by
      have hx0_ne : x ^ p 0 ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      have h0 := congrArg (· / x ^ p 0) (hsum x hx)
      rw [zero_div, Fin.sum_univ_succ, add_div, Finset.sum_div,
        mul_div_cancel_right₀ _ hx0_ne] at h0
      have htail : (∑ j : Fin m, c j.succ * x ^ p j.succ / x ^ p 0) =
          ∑ j : Fin m, c j.succ * x ^ (p j.succ - p 0) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc, ← Real.rpow_sub hx]
      rwa [htail] at h0
    have hderiv_zero : ∀ x > 0,
        ∑ j : Fin m, (c j.succ * (p j.succ - p 0)) * x ^ (p j.succ - p 0) = 0 := fun x hx ↦ by
      let g : ℝ → ℝ := fun y ↦ c 0 + ∑ j : Fin m, c j.succ * y ^ (p j.succ - p 0)
      have hg_d0 : HasDerivAt g 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ hdiv y hy)
      have hg_d1 : HasDerivAt g
          (∑ j : Fin m, c j.succ * ((p j.succ - p 0) * x ^ (p j.succ - p 0 - 1))) x := by
        have hsum_d : HasDerivAt (fun y ↦ ∑ j : Fin m, c j.succ * y ^ (p j.succ - p 0))
            (∑ j : Fin m, c j.succ * ((p j.succ - p 0) * x ^ (p j.succ - p 0 - 1))) x := by
          simpa using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
            (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (c j.succ)
        simpa [g] using hsum_d.const_add (c 0)
      have hmulx := congrArg (· * x) (hg_d1.unique hg_d0)
      rw [zero_mul, Finset.sum_mul] at hmulx; rw [← hmulx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrp : x ^ (p j.succ - p 0 - 1) * x = x ^ (p j.succ - p 0) := by
        rw [Real.rpow_sub_one hx.ne' (p j.succ - p 0), div_mul_cancel₀ _ hx.ne']
      calc (c j.succ * (p j.succ - p 0)) * x ^ (p j.succ - p 0)
          = c j.succ * (p j.succ - p 0) * (x ^ (p j.succ - p 0 - 1) * x) := by rw [hrp]
        _ = c j.succ * ((p j.succ - p 0) * x ^ (p j.succ - p 0 - 1)) * x := by ring
    have hsucc_mul := ih (fun j ↦ c j.succ * (p j.succ - p 0)) (fun j ↦ p j.succ - p 0)
      (fun j₁ j₂ heq ↦ Fin.succ_injective _ (hinj (sub_left_inj.mp heq))) hderiv_zero
    have hsucc : ∀ j : Fin m, c j.succ = 0 := fun j ↦
      (mul_eq_zero.mp (hsucc_mul j)).resolve_right
        (sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero j (hinj h))
    have hc0 : c 0 = 0 := by
      have h1 := hdiv 1 zero_lt_one
      have hz : ∑ j : Fin m, c j.succ * (1 : ℝ) ^ (p j.succ - p 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hsucc j, zero_mul]
      rw [hz, add_zero] at h1; exact h1
    exact Fin.cases hc0 hsucc

private lemma eq_eval_zero_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ (hf s).deriv) (mem_univ t) (mem_univ 0)

private lemma partial_k_zero_implies_eval_zero {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hk : ∀ t k, deriv (fun x ↦ f t x) k = 0) (t k : ℝ) : f t k = f t 0 :=
  eq_eval_zero_of_hasDerivAt_zero (fun x ↦ hk t x ▸
    ((hf.differentiable one_ne_zero).differentiableAt.comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt) k

private lemma firstOrder_linear_ode_iff {r : ℝ} {f : ℝ → ℝ} :
    (Differentiable ℝ f ∧ ∀ t, deriv f t = r * f t) ↔
      ∃ C : ℝ, ∀ t, f t = C * Real.exp (r * t) := by
  constructor
  · rintro ⟨hf_diff, hf_eq⟩
    refine ⟨f 0, fun t ↦ ?_⟩
    have hg : ∀ s, HasDerivAt (fun u ↦ f u * Real.exp (-r * u)) 0 s := fun s ↦ by
      have hval : deriv f s * Real.exp (-r * s) + f s * (-r * Real.exp (-r * s)) = 0 := by
        rw [hf_eq s]; ring
      exact hval ▸ (hf_diff s).hasDerivAt.mul (hasDerivAt_exp_mul (-r) s)
    have h0 := eq_eval_zero_of_hasDerivAt_zero hg t
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    calc f t = (f t * Real.exp (-r * t)) * Real.exp (r * t) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ = f 0 * Real.exp (r * t) := by rw [h0]
  · rintro ⟨C, hC⟩
    rw [show f = fun t ↦ C * Real.exp (r * t) from funext hC]
    have hd : ∀ t, HasDerivAt (fun s ↦ C * Real.exp (r * s)) (r * (C * Real.exp (r * t))) t :=
      fun t ↦ ((hasDerivAt_exp_mul r t).const_mul C).congr_deriv (by ring)
    exact ⟨fun t ↦ (hd t).differentiableAt, fun t ↦ (hd t).deriv⟩

private lemma secondOrder_linear_ode_iff {r₁ r₂ : ℝ} (hne : r₂ - r₁ ≠ 0) {f : ℝ → ℝ} :
    (Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
        ∀ t, deriv (deriv f) t - (r₁ + r₂) * deriv f t + r₁ * r₂ * f t = 0) ↔
      ∃ c₁ c₂ : ℝ, ∀ t, f t = c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t) := by
  constructor
  · rintro ⟨hf, hdf, hode⟩
    let u : ℝ → ℝ := fun t ↦ deriv f t - r₁ * f t
    have hu_ode : ∀ t, deriv u t = r₂ * u t := fun t ↦ by
      have hd : HasDerivAt u (deriv (deriv f) t - r₁ * deriv f t) t :=
        (hdf t).hasDerivAt.sub ((hf t).hasDerivAt.const_mul r₁)
      rw [hd.deriv]; have h0 := hode t; dsimp only [u]; linarith
    obtain ⟨C, hC⟩ := firstOrder_linear_ode_iff.mp ⟨hdf.sub (hf.const_mul r₁), hu_ode⟩
    let c₂ : ℝ := C / (r₂ - r₁)
    let v : ℝ → ℝ := fun t ↦ f t - c₂ * Real.exp (r₂ * t)
    have hv_ode : ∀ t, deriv v t = r₁ * v t := fun t ↦ by
      have hd : HasDerivAt v (deriv f t - c₂ * (r₂ * Real.exp (r₂ * t))) t :=
        (hf t).hasDerivAt.sub ((hasDerivAt_exp_mul r₂ t).const_mul c₂)
      rw [hd.deriv]
      have hut : deriv f t - r₁ * f t = C * Real.exp (r₂ * t) := hC t
      have hc₂ : c₂ * (r₂ - r₁) = C := div_mul_cancel₀ C hne
      dsimp only [v]
      calc deriv f t - c₂ * (r₂ * Real.exp (r₂ * t))
          = r₁ * f t + c₂ * (r₂ - r₁) * Real.exp (r₂ * t) - c₂ * r₂ * Real.exp (r₂ * t) := by
            rw [hc₂]; linarith
        _ = r₁ * (f t - c₂ * Real.exp (r₂ * t)) := by ring
    obtain ⟨c₁, hc₁⟩ := firstOrder_linear_ode_iff.mp
      ⟨hf.sub fun t ↦ ((hasDerivAt_exp_mul r₂ t).const_mul c₂).differentiableAt, hv_ode⟩
    exact ⟨c₁, c₂, fun t ↦ by
      have hvt : f t - c₂ * Real.exp (r₂ * t) = c₁ * Real.exp (r₁ * t) := hc₁ t
      linarith⟩
  · rintro ⟨c₁, c₂, hsol⟩
    rw [show f = fun t ↦ c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t) from funext hsol]
    have hd1 : ∀ t, HasDerivAt (fun s ↦ c₁ * Real.exp (r₁ * s) + c₂ * Real.exp (r₂ * s))
        (c₁ * r₁ * Real.exp (r₁ * t) + c₂ * r₂ * Real.exp (r₂ * t)) t := fun t ↦
      (((hasDerivAt_exp_mul r₁ t).const_mul c₁).add
        ((hasDerivAt_exp_mul r₂ t).const_mul c₂)).congr_deriv (by ring)
    have hdf_eq : deriv (fun s ↦ c₁ * Real.exp (r₁ * s) + c₂ * Real.exp (r₂ * s)) =
        fun t ↦ c₁ * r₁ * Real.exp (r₁ * t) + c₂ * r₂ * Real.exp (r₂ * t) :=
      funext fun t ↦ (hd1 t).deriv
    have hd2 : ∀ t, HasDerivAt (fun s ↦ c₁ * r₁ * Real.exp (r₁ * s) + c₂ * r₂ * Real.exp (r₂ * s))
        (c₁ * r₁ ^ 2 * Real.exp (r₁ * t) + c₂ * r₂ ^ 2 * Real.exp (r₂ * t)) t := fun t ↦
      (((hasDerivAt_exp_mul r₁ t).const_mul (c₁ * r₁)).add
        ((hasDerivAt_exp_mul r₂ t).const_mul (c₂ * r₂))).congr_deriv (by ring)
    exact ⟨fun t ↦ (hd1 t).differentiableAt, hdf_eq ▸ fun t ↦ (hd2 t).differentiableAt,
      fun t ↦ by rw [hdf_eq, (hd2 t).deriv]; ring⟩

private lemma contDiffOn_akPhaseDomain_exp_k_pow (r c₀ : ℝ) (m : ℕ) :
    ContDiffOn ℝ 1
      (uncurryPhaseFun (scalarPhaseFun (fun t k _ ↦ c₀ * k ^ m * Real.exp (r * t))))
      akPhaseDomain := by
  have ht : ContDiff ℝ 1 (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1) :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))).contDiff
  have hq0 : ContDiff ℝ 1 (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff
  exact ((contDiff_const.mul (hq0.pow m)).mul ((contDiff_const.mul ht).exp)).contDiffOn

private lemma contDiffOn_akPhaseDomain_exp (r c₀ : ℝ) :
    ContDiffOn ℝ 1 (uncurryPhaseFun (scalarPhaseFun (fun t _ _ ↦ c₀ * Real.exp (r * t))))
      akPhaseDomain := by
  have heq : scalarPhaseFun (fun t _ _ ↦ c₀ * Real.exp (r * t)) =
      scalarPhaseFun (fun t k _ ↦ c₀ * k ^ 0 * Real.exp (r * t)) := by ext t q p; simp
  rw [heq]; exact contDiffOn_akPhaseDomain_exp_k_pow r c₀ 0

private lemma contDiffOn_akPhaseDomain_exp_one (r : ℝ) :
    ContDiffOn ℝ 1 (uncurryPhaseFun (scalarPhaseFun (fun t _ _ ↦ Real.exp (r * t))))
      akPhaseDomain := by
  simpa using contDiffOn_akPhaseDomain_exp r 1

private lemma contDiffOn_akPhaseDomain_exp_k (r c₀ : ℝ) :
    ContDiffOn ℝ 1 (uncurryPhaseFun (scalarPhaseFun (fun t k _ ↦ c₀ * k * Real.exp (r * t))))
      akPhaseDomain := by
  have heq : scalarPhaseFun (fun t k _ ↦ c₀ * k * Real.exp (r * t)) =
      scalarPhaseFun (fun t k _ ↦ c₀ * k ^ 1 * Real.exp (r * t)) := by ext t q p; simp
  rw [heq]; exact contDiffOn_akPhaseDomain_exp_k_pow r c₀ 1

/-! ### 2. Determining Equation `(ck7)`, Power Separation `(ck8)`–`(ck10)` & Sharpness -/

/-- Point-symmetry generator `X = ξ(t, k) ∂_t + η(t, k) ∂_k + 0 ∂_λ` lifted to `PhaseGenerator 1`.
-/
def akPointGenerator (ξ η : ℝ → ℝ → ℝ) : PhaseGenerator 1 :=
  scalarGenerator (fun t k _ ↦ ξ t k) (fun t k _ ↦ η t k) 0

theorem akPointGenerator_def (ξ η : ℝ → ℝ → ℝ) :
    akPointGenerator ξ η = scalarGenerator (fun t k _ ↦ ξ t k) (fun t k _ ↦ η t k) 0 := rfl

@[simp, grind =] theorem akPointGenerator_timeCoeff (ξ η : ℝ → ℝ → ℝ) (t : ℝ) (q p : Fin 1 → ℝ) :
    (akPointGenerator ξ η).timeCoeff t q p = ξ t (q 0) := rfl

@[simp, grind =] theorem akPointGenerator_stateCoeff (ξ η : ℝ → ℝ → ℝ) (i : Fin 1) (t : ℝ)
    (q p : Fin 1 → ℝ) : (akPointGenerator ξ η).stateCoeff i t q p = η t (q 0) := rfl

@[simp, grind =] theorem akPointGenerator_costateCoeff (ξ η : ℝ → ℝ → ℝ) (i : Fin 1) (t : ℝ)
    (q p : Fin 1 → ℝ) : (akPointGenerator ξ η).costateCoeff i t q p = 0 := rfl

/-- Point-symmetry gauge function `B(t, k)` lifted to `PhaseFun 1`. -/
def akPointGauge (B : ℝ → ℝ → ℝ) : PhaseFun 1 := scalarPhaseFun (fun t k _ ↦ B t k)

theorem akPointGauge_def (B : ℝ → ℝ → ℝ) :
    akPointGauge B = scalarPhaseFun (fun t k _ ↦ B t k) := rfl

@[simp, grind =] theorem akPointGauge_apply (B : ℝ → ℝ → ℝ) (t : ℝ) (q p : Fin 1 → ℝ) :
    akPointGauge B t q p = B t (q 0) := rfl

/-- Explicit partial Hamiltonian determining equation `(ck7)` for the AK model at `(t, k, c)`
with `λ = c ^ (-θ)`. -/
noncomputable def akDeterminingEqAt (A δ n ρ θ : ℝ) (ξ η B : ℝ → ℝ → ℝ) (t k c : ℝ) : Prop :=
  let kdot := (A - δ - n) * k - c
  let dη := deriv (fun s ↦ η s k) t + kdot * deriv (fun x ↦ η t x) k
  let dξ := deriv (fun s ↦ ξ s k) t + kdot * deriv (fun x ↦ ξ t x) k
  let dB := deriv (fun s ↦ B s k) t + kdot * deriv (fun x ↦ B t x) k
  let Hval := (c ^ (1 - θ) - 1) / (1 - θ) + c ^ (-θ) * kdot
  c ^ (-θ) * dη - η t k * c ^ (-θ) * (A - δ - n) - Hval * dξ =
    dB - c ^ (-θ) * (ρ - n) * (η t k - ξ t k * kdot)

theorem akDeterminingEqAt_def (A δ n ρ θ : ℝ) (ξ η B : ℝ → ℝ → ℝ) (t k c : ℝ) :
    akDeterminingEqAt A δ n ρ θ ξ η B t k c ↔
      let kdot := (A - δ - n) * k - c
      let dη := deriv (fun s ↦ η s k) t + kdot * deriv (fun x ↦ η t x) k
      let dξ := deriv (fun s ↦ ξ s k) t + kdot * deriv (fun x ↦ ξ t x) k
      let dB := deriv (fun s ↦ B s k) t + kdot * deriv (fun x ↦ B t x) k
      let Hval := (c ^ (1 - θ) - 1) / (1 - θ) + c ^ (-θ) * kdot
      c ^ (-θ) * dη - η t k * c ^ (-θ) * (A - δ - n) - Hval * dξ =
        dB - c ^ (-θ) * (ρ - n) * (η t k - ξ t k * kdot) := Iff.rfl

/-- Equivalence between `SatisfiesPartialHamiltonianEqAt` for `(akReducedH A δ n θ,
akDiscountForce ρ n)` at `λ = c ^ (-θ)` and Eq. `(ck7)`. -/
theorem ak_satisfiesPartialHamiltonianEqAt_iff {A δ n ρ θ t k c : ℝ}
    {ξ η B : ℝ → ℝ → ℝ} (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hc : 0 < c) :
    SatisfiesPartialHamiltonianEqAt (akPointGenerator ξ η) (akPointGauge B)
        (akReducedH A δ n θ) (akDiscountForce ρ n) t (fun _ ↦ k) (fun _ ↦ c ^ (-θ)) ↔
      akDeterminingEqAt A δ n ρ θ ξ η B t k c := by
  obtain ⟨hHt, hHq, hHp⟩ := deriv_akReducedScalarH A δ n (t := t) (k := k) hθ hθ₁
    (Real.rpow_pos_of_pos hc (-θ))
  have hHval : akReducedScalarH A δ n θ t k (c ^ (-θ)) =
      (c ^ (1 - θ) - 1) / (1 - θ) + c ^ (-θ) * ((A - δ - n) * k - c) := by
    rw [akReducedScalarH_at_rpow_neg A δ n hθ hc, akControlH_apply]
  have hp_inv : (c ^ (-θ)) ^ (-1 / θ) = c := akOptimalControl_of_rpow_neg hθ hc t k
  rw [akPointGenerator_def, akPointGauge_def, akReducedH_def, akDiscountForce_def,
    satisfiesPartialHamiltonianEqAt_scalar]
  simp only [hHt, hHq, hHp, hp_inv, hHval, deriv_const, mul_zero, add_zero,
    akDeterminingEqAt_def]
  constructor <;> intro h <;> linarith

private lemma satisfiesPartialHamiltonianEqOn_akPoint {A δ n ρ θ : ℝ}
    {ξ η B : ℝ → ℝ → ℝ} (hθ : 0 < θ) (hθ₁ : θ ≠ 1)
    (hdet : ∀ t k c, 0 < c → akDeterminingEqAt A δ n ρ θ ξ η B t k c) :
    SatisfiesPartialHamiltonianEqOn (akPointGenerator ξ η) (akPointGauge B)
      (akReducedH A δ n θ) (akDiscountForce ρ n) akPhaseDomain := by
  intro z hp; rcases z with ⟨t, q, p⟩
  let c : ℝ := (p 0) ^ (-1 / θ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hp _
  have hp_eq : p = fun _ ↦ c ^ (-θ) := funext fun i ↦
    (congrArg p (Fin.fin_one_eq_zero i)).trans (rpow_neg_akOptimalControl hθ hp t (q 0)).symm
  rw [show q = fun _ ↦ q 0 from funext fun i ↦ congrArg q (Fin.fin_one_eq_zero i), hp_eq]
  exact (ak_satisfiesPartialHamiltonianEqAt_iff hθ hθ₁ hc_pos).mpr (hdet t (q 0) c hc_pos)

/-- Second-order linear constant-coefficient ODE `(ck9)` for `a₁(t)`. -/
noncomputable def akSatisfiesODE_a1 (A δ n ρ θ : ℝ) (a₁ : ℝ → ℝ) : Prop :=
  Differentiable ℝ a₁ ∧ Differentiable ℝ (deriv a₁) ∧
    ∀ t, -(θ / (1 - θ)) * deriv (deriv a₁) t +
        (ρ - A + δ - ((ρ - n) * θ) / (1 - θ)) * deriv a₁ t +
        (ρ - n) * (ρ - A + δ) * a₁ t = 0

/-- First-order linear constant-coefficient ODE `(ck10)` for `a₂(t)`. -/
noncomputable def akSatisfiesODE_a2 (A δ ρ : ℝ) (a₂ : ℝ → ℝ) : Prop :=
  Differentiable ℝ a₂ ∧ ∀ t, deriv a₂ t + (ρ - A + δ) * a₂ t = 0

private lemma akDeterminingEqAt_power_expansion {A δ n ρ θ t k c : ℝ}
    {ξ η B : ℝ → ℝ → ℝ} (hθ₁ : θ ≠ 1) (hc : 0 < c) :
    let r := A - δ - n
    let γ := ρ - n
    let ξt := deriv (fun s ↦ ξ s k) t
    let ξk := deriv (fun x ↦ ξ t x) k
    let ηt := deriv (fun s ↦ η s k) t
    let ηk := deriv (fun x ↦ η t x) k
    let Bt := deriv (fun s ↦ B s k) t
    let Bk := deriv (fun x ↦ B t x) k
    let c0 := (θ / (1 - θ)) * ξk
    let c1 := Bk - (1 / (1 - θ)) * ξk
    let c2 := (1 / (1 - θ)) * (ξt + r * k * ξk) - (Bt + r * k * Bk)
    let c3 := -ηk + r * k * ξk - (θ / (1 - θ)) * (ξt + r * k * ξk) + γ * ξ t k
    let c4 := ηt + r * k * ηk - r * η t k - r * k * (ξt + r * k * ξk) +
      γ * (η t k - r * k * ξ t k)
    (akDeterminingEqAt A δ n ρ θ ξ η B t k c ↔
      c0 * c ^ (2 - θ) + c1 * c ^ (1 : ℝ) + c2 * c ^ (0 : ℝ) +
        c3 * c ^ (1 - θ) + c4 * c ^ (-θ) = 0) := by
  intro r γ ξt ξk ηt ηk Bt Bk c0 c1 c2 c3 c4
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
  have hp1 : c ^ (-θ) * c = c ^ (1 - θ) := by
    rw [← Real.rpow_add_one hc.ne']; congr 1; ring
  have hp2 : c ^ (1 - θ) * c = c ^ (2 - θ) := by
    rw [← Real.rpow_add_one hc.ne']; congr 1; ring
  have hθ_id : θ / (1 - θ) = 1 / (1 - θ) - 1 := by field_simp [h1θ]; ring
  have hdiff :
      (c ^ (-θ) * (ηt + (r * k - c) * ηk) - η t k * c ^ (-θ) * r -
        (((c ^ (1 - θ) - 1) / (1 - θ) + c ^ (-θ) * (r * k - c)) * (ξt + (r * k - c) * ξk))) -
      (Bt + (r * k - c) * Bk - c ^ (-θ) * γ * (η t k - ξ t k * (r * k - c))) =
      c0 * c ^ (2 - θ) + c1 * c ^ (1 : ℝ) + c2 * c ^ (0 : ℝ) +
        c3 * c ^ (1 - θ) + c4 * c ^ (-θ) := by
    have hsplit : (c ^ (1 - θ) - 1) / (1 - θ) =
        (1 / (1 - θ)) * c ^ (1 - θ) - 1 / (1 - θ) := by ring
    simp only [Real.rpow_one, Real.rpow_zero, c0, c1, c2, c3, c4, hsplit, hθ_id]
    have hp_sub : c ^ (1 - θ) = c ^ (-θ) * c := hp1.symm
    have hp_sub2 : c ^ (-θ) * c * c = c ^ (1 - θ) * c := by rw [hp1]
    calc (c ^ (-θ) * (ηt + (r * k - c) * ηk) - η t k * c ^ (-θ) * r -
            (((1 / (1 - θ)) * c ^ (1 - θ) - 1 / (1 - θ) + c ^ (-θ) * (r * k - c)) *
              (ξt + (r * k - c) * ξk))) -
          (Bt + (r * k - c) * Bk - c ^ (-θ) * γ * (η t k - ξ t k * (r * k - c)))
        = (1 / (1 - θ)) * ξk * (c ^ (1 - θ) * c) - ξk * (c ^ (-θ) * c * c) +
            (-1 / (1 - θ)) * (ξt + r * k * ξk) * c ^ (1 - θ) +
            (-ηk + 2 * r * k * ξk + ξt + γ * ξ t k) * (c ^ (-θ) * c) +
            (ηt + r * k * ηk - r * η t k - r * k * (ξt + r * k * ξk) +
              γ * (η t k - r * k * ξ t k)) * c ^ (-θ) +
            (Bk - (1 / (1 - θ)) * ξk) * c +
            ((1 / (1 - θ)) * (ξt + r * k * ξk) - (Bt + r * k * Bk)) * 1 := by ring
      _ = (1 / (1 - θ) - 1) * ξk * c ^ (2 - θ) +
            (Bk - (1 / (1 - θ)) * ξk) * c +
            ((1 / (1 - θ)) * (ξt + r * k * ξk) - (Bt + r * k * Bk)) * 1 +
            (-ηk + r * k * ξk - (1 / (1 - θ) - 1) * (ξt + r * k * ξk) + γ * ξ t k) *
              c ^ (1 - θ) +
            (ηt + r * k * ηk - r * η t k - r * k * (ξt + r * k * ξk) +
              γ * (η t k - r * k * ξ t k)) * c ^ (-θ) := by
          rw [hp_sub2, hp2, hp1]; ring
  dsimp only [r, γ, ξt, ξk, ηt, ηk, Bt, Bk] at hdiff
  rw [akDeterminingEqAt_def, ← sub_eq_zero, hdiff]

/-- Forward verification: any `(ξ, η, B)` of the separated form `(ck8)` solving `(ck9)`–`(ck10)`
satisfies the partial Hamiltonian determining equation `(ck7)` for all `(t, k, c)` (`c > 0`). -/
theorem ak_ansatz_satisfies_determiningEq {A δ n ρ θ : ℝ} {a₁ a₂ : ℝ → ℝ}
    {ξ η B : ℝ → ℝ → ℝ} (hθ₁ : θ ≠ 1)
    (ha₁ : akSatisfiesODE_a1 A δ n ρ θ a₁) (ha₂ : akSatisfiesODE_a2 A δ ρ a₂)
    (hξ : ∀ t k, ξ t k = a₁ t)
    (hη : ∀ t k, η t k = (-(θ / (1 - θ)) * deriv a₁ t + (ρ - n) * a₁ t) * k + a₂ t)
    (hB : ∀ t k, B t k = (1 / (1 - θ)) * a₁ t)
    {t k c : ℝ} (hc : 0 < c) :
    akDeterminingEqAt A δ n ρ θ ξ η B t k c := by
  refine (akDeterminingEqAt_power_expansion (A := A) (δ := δ) (n := n) (ρ := ρ)
    (θ := θ) (t := t) (k := k) (c := c) (ξ := ξ) (η := η) (B := B) hθ₁ hc).mpr ?_
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
  have hξ_fun : ξ = fun s _ ↦ a₁ s := funext fun s ↦ funext fun x ↦ hξ s x
  let α : ℝ → ℝ := fun s ↦ -(θ / (1 - θ)) * deriv a₁ s + (ρ - n) * a₁ s
  have hη_fun : η = fun s x ↦ α s * x + a₂ s := funext fun s ↦ funext fun x ↦ hη s x
  have hB_fun : B = fun s _ ↦ (1 / (1 - θ)) * a₁ s := funext fun s ↦ funext fun x ↦ hB s x
  have hξt : deriv (fun s ↦ ξ s k) t = deriv a₁ t := by rw [hξ_fun]
  have hξk : deriv (fun x ↦ ξ t x) k = 0 := by rw [hξ_fun]; exact deriv_const k _
  have hBt : deriv (fun s ↦ B s k) t = (1 / (1 - θ)) * deriv a₁ t := by
    rw [hB_fun]; exact deriv_const_mul (1 / (1 - θ)) (ha₁.1 t)
  have hBk : deriv (fun x ↦ B t x) k = 0 := by rw [hB_fun]; exact deriv_const k _
  have hηk : deriv (fun x ↦ η t x) k = α t := by
    rw [hη_fun]; simp
  have hα_deriv : HasDerivAt α (-(θ / (1 - θ)) * deriv (deriv a₁) t + (ρ - n) * deriv a₁ t) t :=
    ((ha₁.2.1 t).hasDerivAt.const_mul (-(θ / (1 - θ)))).add
      ((ha₁.1 t).hasDerivAt.const_mul (ρ - n))
  have hηt : deriv (fun s ↦ η s k) t =
      (-(θ / (1 - θ)) * deriv (deriv a₁) t + (ρ - n) * deriv a₁ t) * k + deriv a₂ t := by
    rw [hη_fun]; exact ((hα_deriv.mul_const k).add (ha₂.1 t).hasDerivAt).deriv
  rw [hξt, hξk, hBt, hBk, hηk, hηt, hξ, hη]
  have hc4 : (-(θ / (1 - θ)) * deriv (deriv a₁) t + (ρ - n) * deriv a₁ t) * k + deriv a₂ t +
      (A - δ - n) * k * α t - (A - δ - n) * (α t * k + a₂ t) -
      (A - δ - n) * k * (deriv a₁ t + (A - δ - n) * k * 0) +
      (ρ - n) * (α t * k + a₂ t - (A - δ - n) * k * a₁ t) = 0 := by
    have hsplit : (-(θ / (1 - θ)) * deriv (deriv a₁) t + (ρ - n) * deriv a₁ t) * k + deriv a₂ t +
        (A - δ - n) * k * α t - (A - δ - n) * (α t * k + a₂ t) -
        (A - δ - n) * k * (deriv a₁ t + (A - δ - n) * k * 0) +
        (ρ - n) * (α t * k + a₂ t - (A - δ - n) * k * a₁ t) =
        (-(θ / (1 - θ)) * deriv (deriv a₁) t +
          (ρ - A + δ - ((ρ - n) * θ) / (1 - θ)) * deriv a₁ t +
          (ρ - n) * (ρ - A + δ) * a₁ t) * k + (deriv a₂ t + (ρ - A + δ) * a₂ t) := by
      dsimp only [α]; field_simp [h1θ]; ring
    rw [hsplit, ha₁.2.2 t, ha₂.2 t]; ring
  have hc3 : -(α t) + (A - δ - n) * k * 0 - (θ / (1 - θ)) * (deriv a₁ t + (A - δ - n) * k * 0) +
      (ρ - n) * a₁ t = 0 := by simp only [α]; ring
  rw [hc3, hc4]; ring

/-- Complete bidirectional equivalence between the partial Hamiltonian determining equation `(ck7)`
for all `c > 0` and the separated ODE system `(ck8)`–`(ck10)` when `θ > 0`, `θ ≠ 1`, `θ ≠ 2`. -/
theorem ak_determiningEq_iff_ansatz {A δ n ρ θ : ℝ} {ξ η B : ℝ → ℝ → ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hθ₂ : θ ≠ 2)
    (hξ_cd : ContDiff ℝ 2 (Function.uncurry ξ))
    (hη_cd : ContDiff ℝ 1 (Function.uncurry η))
    (hB_cd : ContDiff ℝ 1 (Function.uncurry B)) :
    (∀ t k c, 0 < c → akDeterminingEqAt A δ n ρ θ ξ η B t k c) ↔
      ∃ a₁ a₂ : ℝ → ℝ, ∃ b₀ : ℝ,
        akSatisfiesODE_a1 A δ n ρ θ a₁ ∧ akSatisfiesODE_a2 A δ ρ a₂ ∧
        ∀ t k, ξ t k = a₁ t ∧
          η t k = (-(θ / (1 - θ)) * deriv a₁ t + (ρ - n) * a₁ t) * k + a₂ t ∧
          B t k = (1 / (1 - θ)) * a₁ t + b₀ := by
  have hθ₀ : θ ≠ 0 := hθ.ne'
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
  constructor
  · intro hdet
    let p : Fin 5 → ℝ := ![2 - θ, 1, 0, 1 - θ, -θ]
    have hp_inj : Function.Injective p := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [p] at hij <;>
        first | rfl | exact absurd (by linarith : θ = 1) hθ₁
              | exact absurd (by linarith : θ = 2) hθ₂
    have hcoeff : ∀ t k : ℝ,
        (θ / (1 - θ)) * deriv (fun x ↦ ξ t x) k = 0 ∧
        deriv (fun x ↦ B t x) k - (1 / (1 - θ)) * deriv (fun x ↦ ξ t x) k = 0 ∧
        (1 / (1 - θ)) * (deriv (fun s ↦ ξ s k) t + (A - δ - n) * k * deriv (fun x ↦ ξ t x) k) -
          (deriv (fun s ↦ B s k) t + (A - δ - n) * k * deriv (fun x ↦ B t x) k) = 0 ∧
        -deriv (fun x ↦ η t x) k + (A - δ - n) * k * deriv (fun x ↦ ξ t x) k -
          (θ / (1 - θ)) * (deriv (fun s ↦ ξ s k) t + (A - δ - n) * k * deriv (fun x ↦ ξ t x) k) +
          (ρ - n) * ξ t k = 0 ∧
        deriv (fun s ↦ η s k) t + (A - δ - n) * k * deriv (fun x ↦ η t x) k -
          (A - δ - n) * η t k -
          (A - δ - n) * k * (deriv (fun s ↦ ξ s k) t + (A - δ - n) * k * deriv (fun x ↦ ξ t x) k) +
          (ρ - n) * (η t k - (A - δ - n) * k * ξ t k) = 0 := by
      intro t k
      let r := A - δ - n
      let γ := ρ - n
      let coeffs : Fin 5 → ℝ :=
        ![(θ / (1 - θ)) * deriv (fun x ↦ ξ t x) k,
          deriv (fun x ↦ B t x) k - (1 / (1 - θ)) * deriv (fun x ↦ ξ t x) k,
          (1 / (1 - θ)) * (deriv (fun s ↦ ξ s k) t + r * k * deriv (fun x ↦ ξ t x) k) -
            (deriv (fun s ↦ B s k) t + r * k * deriv (fun x ↦ B t x) k),
          -deriv (fun x ↦ η t x) k + r * k * deriv (fun x ↦ ξ t x) k -
            (θ / (1 - θ)) * (deriv (fun s ↦ ξ s k) t + r * k * deriv (fun x ↦ ξ t x) k) +
            γ * ξ t k,
          deriv (fun s ↦ η s k) t + r * k * deriv (fun x ↦ η t x) k - r * η t k -
            r * k * (deriv (fun s ↦ ξ s k) t + r * k * deriv (fun x ↦ ξ t x) k) +
            γ * (η t k - r * k * ξ t k)]
      have hzero := rpow_linearIndependent_on_Ioi coeffs p hp_inj fun c hc ↦ by
        have h1 := (akDeterminingEqAt_power_expansion (A := A) (δ := δ) (n := n) (ρ := ρ)
          (θ := θ) (t := t) (k := k) (c := c) (ξ := ξ) (η := η) (B := B) hθ₁ hc).mp
          (hdet t k c hc)
        simp only [Fin.sum_univ_five, coeffs, p, Matrix.cons_val_zero, Matrix.cons_val_one,
          add_assoc] at h1 ⊢
        exact h1
      exact ⟨hzero 0, hzero 1, hzero 2, hzero 3, hzero 4⟩
    have hξ_k_zero : ∀ t k, deriv (fun x ↦ ξ t x) k = 0 := fun t k ↦
      (mul_eq_zero.mp (hcoeff t k).1).resolve_left (div_ne_zero hθ₀ h1θ)
    have hξ_indep : ∀ t k, ξ t k = ξ t 0 :=
      partial_k_zero_implies_eval_zero (hξ_cd.of_le one_le_two) hξ_k_zero
    let a₁ : ℝ → ℝ := fun t ↦ ξ t 0
    have ha₁_cd : ContDiff ℝ 2 a₁ := hξ_cd.comp (contDiff_id.prodMk contDiff_const)
    have ha₁_diff : Differentiable ℝ a₁ := ha₁_cd.differentiable (by norm_num)
    have ha₁_ddiff : Differentiable ℝ (deriv a₁) :=
      (contDiff_succ_iff_deriv.mp (ha₁_cd : ContDiff ℝ (1 + 1) a₁)).2.2.differentiable one_ne_zero
    have hB_k_zero : ∀ t k, deriv (fun x ↦ B t x) k = 0 := fun t k ↦ by
      have h1 := (hcoeff t k).2.1; rw [hξ_k_zero t k, mul_zero, sub_zero] at h1; exact h1
    have hB_indep : ∀ t k, B t k = B t 0 := partial_k_zero_implies_eval_zero hB_cd hB_k_zero
    have hB0_diff : Differentiable ℝ (fun s ↦ B s 0) :=
      (hB_cd.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const 0))
    let b₀ : ℝ := B 0 0 - (1 / (1 - θ)) * a₁ 0
    have hB0_eq : ∀ t, B t 0 = (1 / (1 - θ)) * a₁ t + b₀ := fun t ↦ by
      have hg : ∀ s, HasDerivAt (fun u ↦ B u 0 - (1 / (1 - θ)) * a₁ u) 0 s := fun s ↦ by
        have h2 := (hcoeff s 0).2.2.1
        rw [show (fun u ↦ ξ u 0) = a₁ from rfl, hξ_k_zero s 0, hB_k_zero s 0] at h2
        have hd := (hB0_diff s).hasDerivAt.sub ((ha₁_diff s).hasDerivAt.const_mul (1 / (1 - θ)))
        rw [Pi.sub_def] at hd
        exact hd.congr_deriv (by linarith)
      have h0 := eq_eval_zero_of_hasDerivAt_zero hg t; dsimp only [b₀]; linarith
    let α : ℝ → ℝ := fun t ↦ -(θ / (1 - θ)) * deriv a₁ t + (ρ - n) * a₁ t
    have hη_k_eq : ∀ t k, deriv (fun x ↦ η t x) k = α t := fun t k ↦ by
      have h3 := (hcoeff t k).2.2.2.1
      rw [show (fun s ↦ ξ s k) = a₁ from funext fun s ↦ hξ_indep s k,
        hξ_k_zero t k, hξ_indep t k] at h3
      dsimp only [α]; linarith
    have hη_eq : ∀ t k, η t k = α t * k + η t 0 := fun t k ↦ by
      have hdiff_k : ∀ x, DifferentiableAt ℝ (fun y ↦ η t y) x := fun x ↦
        (hη_cd.differentiable one_ne_zero).differentiableAt.comp x
          ((differentiableAt_const t).prodMk differentiableAt_id)
      have hg : ∀ x, HasDerivAt (fun y ↦ η t y - α t * y) 0 x := fun x ↦ by
        have hd := (hdiff_k x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (α t))
        rw [Pi.sub_def, hη_k_eq t x, mul_one, sub_self] at hd; exact hd
      have h0 := eq_eval_zero_of_hasDerivAt_zero hg k
      simp only [mul_zero, sub_zero] at h0; linarith
    let a₂ : ℝ → ℝ := fun t ↦ η t 0
    have ha₂_diff : Differentiable ℝ a₂ :=
      (hη_cd.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const 0))
    have hα_deriv : ∀ t, HasDerivAt α
        (-(θ / (1 - θ)) * deriv (deriv a₁) t + (ρ - n) * deriv a₁ t) t := fun t ↦
      ((ha₁_ddiff t).hasDerivAt.const_mul (-(θ / (1 - θ)))).add
        ((ha₁_diff t).hasDerivAt.const_mul (ρ - n))
    have h5_eval : ∀ t k,
        ((-(θ / (1 - θ)) * deriv (deriv a₁) t + (ρ - n) * deriv a₁ t) * k + deriv a₂ t) +
          (A - δ - n) * k * α t - (A - δ - n) * (α t * k + a₂ t) -
          (A - δ - n) * k * deriv a₁ t +
          (ρ - n) * (α t * k + a₂ t - (A - δ - n) * k * a₁ t) = 0 := fun t k ↦ by
      have h4 := (hcoeff t k).2.2.2.2
      have hηt : deriv (fun s ↦ η s k) t =
          (-(θ / (1 - θ)) * deriv (deriv a₁) t + (ρ - n) * deriv a₁ t) * k + deriv a₂ t := by
        rw [show (fun s ↦ η s k) = fun s ↦ α s * k + a₂ s from funext fun s ↦ hη_eq s k]
        exact (((hα_deriv t).mul_const k).add (ha₂_diff t).hasDerivAt).deriv
      rw [hηt, hη_k_eq t k, hη_eq t k, show (fun s ↦ ξ s k) = a₁ from funext fun s ↦ hξ_indep s k,
        hξ_k_zero t k, hξ_indep t k] at h4
      simpa only [mul_zero, add_zero] using h4
    have ha₂_ode : ∀ t, deriv a₂ t + (ρ - A + δ) * a₂ t = 0 := fun t ↦ by
      have h0 := h5_eval t 0; simp only [mul_zero, zero_add] at h0; linarith
    have ha₁_ode : ∀ t, -(θ / (1 - θ)) * deriv (deriv a₁) t +
        (ρ - A + δ - ((ρ - n) * θ) / (1 - θ)) * deriv a₁ t +
        (ρ - n) * (ρ - A + δ) * a₁ t = 0 := fun t ↦ by
      have h1 := h5_eval t 1; have h2 := ha₂_ode t
      have hid : (-(θ / (1 - θ)) * deriv (deriv a₁) t +
          (ρ - A + δ - ((ρ - n) * θ) / (1 - θ)) * deriv a₁ t +
          (ρ - n) * (ρ - A + δ) * a₁ t) + (deriv a₂ t + (ρ - A + δ) * a₂ t) =
          ((-(θ / (1 - θ)) * deriv (deriv a₁) t + (ρ - n) * deriv a₁ t) * 1 + deriv a₂ t) +
          (A - δ - n) * 1 * α t - (A - δ - n) * (α t * 1 + a₂ t) -
          (A - δ - n) * 1 * deriv a₁ t +
          (ρ - n) * (α t * 1 + a₂ t - (A - δ - n) * 1 * a₁ t) := by
        dsimp only [α]; field_simp [h1θ]; ring
      linarith
    exact ⟨a₁, a₂, b₀, ⟨ha₁_diff, ha₁_ddiff, ha₁_ode⟩, ⟨ha₂_diff, ha₂_ode⟩,
      fun t k ↦ ⟨hξ_indep t k, hη_eq t k, by rw [hB_indep t k, hB0_eq t]⟩⟩
  · rintro ⟨a₁, a₂, b₀, ha₁, ha₂, hform⟩ t k c hc
    have hdet₀ := ak_ansatz_satisfies_determiningEq hθ₁ ha₁ ha₂
      (fun s x ↦ (hform s x).1) (fun s x ↦ (hform s x).2.1) (fun _ _ ↦ rfl) (t := t) (k := k) hc
    have hB_fun : B = fun s x ↦ (1 / (1 - θ)) * a₁ s + b₀ :=
      funext fun s ↦ funext fun x ↦ (hform s x).2.2
    have hBt : deriv (fun s ↦ B s k) t = deriv (fun s ↦ (1 / (1 - θ)) * a₁ s) t := by
      rw [hB_fun]; exact deriv_add_const b₀
    have hBk : deriv (fun x ↦ B t x) k = 0 := by rw [hB_fun]; exact deriv_const k _
    rw [akDeterminingEqAt_def] at hdet₀ ⊢
    have hBk0 : deriv (fun x ↦ (1 / (1 - θ)) * a₁ t) k = 0 := deriv_const k _
    rw [hBt, hBk]; rwa [hBk0] at hdet₀

/-- Resonant-exponent sharpness at `θ = 2`: when `θ = 2`, the exponents `2 - θ = 0` and `0` merge
in Eq. `(ck7)`, admitting an explicit partial Hamiltonian generator with quadratic-in-`k` state
component `η(t, k) = (k^2 / 2) e^{-t}` and `k`-dependent time component `ξ(t, k) = k e^{-t}` that
does not lie in the `k`-independent `ξ = a₁(t)` family `(ck8)`. -/
theorem ak_theta_two_extra_generator_witness :
    let ξ : ℝ → ℝ → ℝ := fun t k ↦ k * Real.exp (-t)
    let η : ℝ → ℝ → ℝ := fun t k ↦ (k ^ 2 / 2) * Real.exp (-t)
    let B : ℝ → ℝ → ℝ := fun t k ↦ (2 - k) * Real.exp (-t)
    (∀ t k c, 0 < c → akDeterminingEqAt 2 0 1 1 2 ξ η B t k c) ∧
      IsPartialHamiltonianOperatorOn (akPointGenerator ξ η) (akReducedH 2 0 1 2)
        (akDiscountForce 1 1) akPhaseDomain ∧
      ¬ ∃ a₁ : ℝ → ℝ, ∀ t k, ξ t k = a₁ t := by
  intro ξ η B
  have hdet : ∀ t k c, 0 < c → akDeterminingEqAt 2 0 1 1 2 ξ η B t k c := by
    intro t k c hc
    rw [akDeterminingEqAt_def]; dsimp only
    have h_exp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg).exp
    have hηt : deriv (fun s ↦ η s k) t = -(k ^ 2 / 2) * Real.exp (-t) := by
      simpa [η, mul_comm, mul_left_comm] using (h_exp.const_mul (k ^ 2 / 2)).deriv
    have hηk : deriv (fun x ↦ η t x) k = k * Real.exp (-t) := by simp [η]; ring
    have hξt : deriv (fun s ↦ ξ s k) t = -k * Real.exp (-t) := by
      simpa [ξ, mul_comm, mul_left_comm] using (h_exp.const_mul k).deriv
    have hξk : deriv (fun x ↦ ξ t x) k = Real.exp (-t) := by simp [ξ]
    have hBt : deriv (fun s ↦ B s k) t = -(2 - k) * Real.exp (-t) := by
      have hd : HasDerivAt (fun s ↦ B s k) ((2 - k) * -Real.exp (-t)) t := h_exp.const_mul (2 - k)
      rw [hd.deriv]; ring
    have hBk : deriv (fun x ↦ B t x) k = -Real.exp (-t) := by simp [B]
    have hc2 : c ^ (-2 : ℝ) = (c⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc.le, Real.rpow_natCast,
        inv_pow]
    have hpow1 : c ^ ((1 : ℝ) - 2) = c⁻¹ := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have hcinv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
    have hcinv2 : c ^ 2 * (c⁻¹) ^ 2 = 1 := by rw [← mul_pow, hcinv, one_pow]
    have hnum1 : (2 : ℝ) - 0 - 1 = 1 := by norm_num
    have hnum2 : (1 : ℝ) - 1 = 0 := by norm_num
    have hdiv1 : (c⁻¹ - 1) / ((1 : ℝ) - 2) = 1 - c⁻¹ := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num]; ring
    rw [hηt, hηk, hξt, hξk, hBt, hBk, hpow1, hdiv1, show -(2 : ℝ) = -2 from rfl, hc2, hnum1, hnum2]
    dsimp only [ξ, η, B]
    calc (c⁻¹) ^ 2 * (-(k ^ 2 / 2) * Real.exp (-t) + (1 * k - c) * (k * Real.exp (-t))) -
          k ^ 2 / 2 * Real.exp (-t) * (c⁻¹) ^ 2 * 1 -
          (1 - c⁻¹ + (c⁻¹) ^ 2 * (1 * k - c)) *
            (-k * Real.exp (-t) + (1 * k - c) * Real.exp (-t))
        = (c - c * c⁻¹ - c ^ 2 * (c⁻¹) ^ 2) * Real.exp (-t) := by ring
      _ = (c - 2) * Real.exp (-t) := by rw [hcinv, hcinv2]; ring
      _ = -(2 - k) * Real.exp (-t) + (1 * k - c) * -Real.exp (-t) -
            (c⁻¹) ^ 2 * 0 *
              (k ^ 2 / 2 * Real.exp (-t) - k * Real.exp (-t) * (1 * k - c)) := by ring
  refine ⟨hdet, ⟨akPointGauge B, ?_,
    satisfiesPartialHamiltonianEqOn_akPoint zero_lt_two (by norm_num) hdet⟩, ?_⟩
  · have hB_eq : akPointGauge B =
        scalarPhaseFun (fun t _ _ ↦ 2 * Real.exp (-1 * t)) -
          scalarPhaseFun (fun t k _ ↦ 1 * k * Real.exp (-1 * t)) := by
      ext t q p
      simp only [akPointGauge_apply, scalarPhaseFun_apply, Pi.sub_apply, B]
      rw [show (-1 : ℝ) * t = -t by ring]; ring
    rw [hB_eq]
    exact (contDiffOn_akPhaseDomain_exp (-1) 2).sub (contDiffOn_akPhaseDomain_exp_k (-1) 1)
  · rintro ⟨a₁, ha₁⟩; have h0 := ha₁ 0 0; have h1 := ha₁ 0 1; simp [ξ] at h0 h1; linarith

/-! ### 3. Characteristic ODEs `(ck11)`–`(ck12)`, Operator Family `(ckb13)` & First Integrals -/

/-- Characteristic parameter `φ = (1 / θ) * (ρ - n * θ + (θ - 1) * (A - δ))` (`(ck21)`). -/
noncomputable def akPhi (A δ n ρ θ : ℝ) : ℝ :=
  (1 / θ) * (ρ - n * θ + (θ - 1) * (A - δ))

theorem akPhi_def (A δ n ρ θ : ℝ) :
    akPhi A δ n ρ θ = (1 / θ) * (ρ - n * θ + (θ - 1) * (A - δ)) := rfl

@[simp, grind =] theorem akPhi_apply (A δ n ρ θ : ℝ) :
    akPhi A δ n ρ θ = (1 / θ) * (ρ - n * θ + (θ - 1) * (A - δ)) := rfl

/-- General solution `a₁(t) = c₁ e^{-(ρ - n) t} + c₂ e^{((ρ - A + δ)(1 - θ) / θ) t}` (`(ck11)`). -/
noncomputable def akSol_a1 (A δ n ρ θ c₁ c₂ t : ℝ) : ℝ :=
  c₁ * Real.exp (-(ρ - n) * t) + c₂ * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t)

theorem akSol_a1_def (A δ n ρ θ c₁ c₂ : ℝ) : akSol_a1 A δ n ρ θ c₁ c₂ =
    fun t ↦ c₁ * Real.exp (-(ρ - n) * t) + c₂ * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t) := rfl

@[simp, grind =] theorem akSol_a1_apply (A δ n ρ θ c₁ c₂ t : ℝ) : akSol_a1 A δ n ρ θ c₁ c₂ t =
    c₁ * Real.exp (-(ρ - n) * t) + c₂ * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t) := rfl

/-- General solution `a₂(t) = c₃ e^{(A - δ - ρ) t}` (`(ck12)`). -/
noncomputable def akSol_a2 (A δ ρ c₃ t : ℝ) : ℝ := c₃ * Real.exp ((A - δ - ρ) * t)

theorem akSol_a2_def (A δ ρ c₃ : ℝ) :
    akSol_a2 A δ ρ c₃ = fun t ↦ c₃ * Real.exp ((A - δ - ρ) * t) := rfl

@[simp, grind =] theorem akSol_a2_apply (A δ ρ c₃ t : ℝ) :
    akSol_a2 A δ ρ c₃ t = c₃ * Real.exp ((A - δ - ρ) * t) := rfl

private lemma akSol_a1_satisfiesODE {A δ n ρ θ : ℝ} (hθ₀ : θ ≠ 0) (hθ₁ : θ ≠ 1) (c₁ c₂ : ℝ) :
    akSatisfiesODE_a1 A δ n ρ θ (akSol_a1 A δ n ρ θ c₁ c₂) := by
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
  let r₁ : ℝ := -(ρ - n)
  let r₂ : ℝ := ((ρ - A + δ) * (1 - θ)) / θ
  have hd1 : ∀ t, HasDerivAt (akSol_a1 A δ n ρ θ c₁ c₂)
      (c₁ * r₁ * Real.exp (r₁ * t) + c₂ * r₂ * Real.exp (r₂ * t)) t := fun t ↦
    (((hasDerivAt_exp_mul r₁ t).const_mul c₁).add
      ((hasDerivAt_exp_mul r₂ t).const_mul c₂)).congr_deriv (by ring)
  have hderiv1 : deriv (akSol_a1 A δ n ρ θ c₁ c₂) =
      fun t ↦ c₁ * r₁ * Real.exp (r₁ * t) + c₂ * r₂ * Real.exp (r₂ * t) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t, HasDerivAt (fun s ↦ c₁ * r₁ * Real.exp (r₁ * s) + c₂ * r₂ * Real.exp (r₂ * s))
      (c₁ * r₁ ^ 2 * Real.exp (r₁ * t) + c₂ * r₂ ^ 2 * Real.exp (r₂ * t)) t := fun t ↦
    (((hasDerivAt_exp_mul r₁ t).const_mul (c₁ * r₁)).add
      ((hasDerivAt_exp_mul r₂ t).const_mul (c₂ * r₂))).congr_deriv (by ring)
  refine ⟨fun t ↦ (hd1 t).differentiableAt, hderiv1 ▸ fun t ↦ (hd2 t).differentiableAt, fun t ↦ ?_⟩
  rw [hderiv1, (hd2 t).deriv]; dsimp only [akSol_a1, r₁, r₂]; field_simp [hθ₀, h1θ]; ring

/-- Complete characterization of solutions to Eq. `(ck9)` when `θ ≠ 0`, `θ ≠ 1`, `φ ≠ 0`. -/
theorem akSatisfiesODE_a1_iff {A δ n ρ θ : ℝ} (hθ₀ : θ ≠ 0) (hθ₁ : θ ≠ 1)
    (hφ : akPhi A δ n ρ θ ≠ 0) (a₁ : ℝ → ℝ) :
    akSatisfiesODE_a1 A δ n ρ θ a₁ ↔
      ∃ c₁ c₂ : ℝ, ∀ t, a₁ t = akSol_a1 A δ n ρ θ c₁ c₂ t := by
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
  let r₁ : ℝ := -(ρ - n)
  let r₂ : ℝ := ((ρ - A + δ) * (1 - θ)) / θ
  have hdiff_r : r₂ - r₁ = akPhi A δ n ρ θ := by
    dsimp only [r₁, r₂, akPhi]; field_simp [hθ₀]; ring
  have hscale : ∀ t,
      (-(θ / (1 - θ)) * deriv (deriv a₁) t +
        (ρ - A + δ - ((ρ - n) * θ) / (1 - θ)) * deriv a₁ t +
        (ρ - n) * (ρ - A + δ) * a₁ t = 0) ↔
      (deriv (deriv a₁) t - (r₁ + r₂) * deriv a₁ t + r₁ * r₂ * a₁ t = 0) := fun t ↦ by
    have hid : deriv (deriv a₁) t - (r₁ + r₂) * deriv a₁ t + r₁ * r₂ * a₁ t =
        -((1 - θ) / θ) * (-(θ / (1 - θ)) * deriv (deriv a₁) t +
          (ρ - A + δ - ((ρ - n) * θ) / (1 - θ)) * deriv a₁ t +
          (ρ - n) * (ρ - A + δ) * a₁ t) := by
      dsimp only [r₁, r₂]; field_simp [hθ₀, h1θ]; ring
    rw [hid]
    have hfac : -((1 - θ) / θ) ≠ 0 := neg_ne_zero.mpr (div_ne_zero h1θ hθ₀)
    exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hfac⟩
  rw [akSatisfiesODE_a1, forall_congr' hscale, secondOrder_linear_ode_iff (hdiff_r ▸ hφ)]; rfl

/-- Complete characterization of solutions to Eq. `(ck10)`. -/
theorem akSatisfiesODE_a2_iff (A δ ρ : ℝ) (a₂ : ℝ → ℝ) :
    akSatisfiesODE_a2 A δ ρ a₂ ↔ ∃ c₃ : ℝ, ∀ t, a₂ t = akSol_a2 A δ ρ c₃ t := by
  have hscale : ∀ t, (deriv a₂ t + (ρ - A + δ) * a₂ t = 0) ↔
      (deriv a₂ t = (A - δ - ρ) * a₂ t) := fun t ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [akSatisfiesODE_a2, forall_congr' hscale, firstOrder_linear_ode_iff]; rfl

/-- Three-parameter partial Hamiltonian generator family `(ckb13)` for the AK model. -/
noncomputable def akFamilyGen (A δ n ρ θ c₁ c₂ c₃ : ℝ) : PhaseGenerator 1 :=
  akPointGenerator
    (fun t _ ↦ akSol_a1 A δ n ρ θ c₁ c₂ t)
    (fun t k ↦
      ((ρ - n) / (1 - θ)) * c₁ * k * Real.exp (-(ρ - n) * t) -
        (n - A + δ) * c₂ * k * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t) +
        akSol_a2 A δ ρ c₃ t)

/-- Three-parameter gauge family `(ckb13)` for the AK model. -/
noncomputable def akFamilyGauge (A δ n ρ θ c₁ c₂ : ℝ) : PhaseFun 1 :=
  akPointGauge (fun t _ ↦ (1 / (1 - θ)) * akSol_a1 A δ n ρ θ c₁ c₂ t)

/-- First basis partial Hamiltonian generator `X₁` (`c₁ = 1, c₂ = c₃ = 0` in `(ckb13)`). -/
noncomputable def akGen1 (ρ n θ : ℝ) : PhaseGenerator 1 :=
  akPointGenerator
    (fun t _ ↦ Real.exp (-(ρ - n) * t))
    (fun t k ↦ ((ρ - n) / (1 - θ)) * k * Real.exp (-(ρ - n) * t))

/-- First basis gauge function `B₁ = (1 / (1 - θ)) e^{-(ρ - n) t}`. -/
noncomputable def akGauge1 (ρ n θ : ℝ) : PhaseFun 1 :=
  akPointGauge (fun t _ ↦ (1 / (1 - θ)) * Real.exp (-(ρ - n) * t))

/-- Second basis partial Hamiltonian generator `X₂` (`c₂ = 1, c₁ = c₃ = 0` in `(ckb13)`). -/
noncomputable def akGen2 (A δ n ρ θ : ℝ) : PhaseGenerator 1 :=
  akPointGenerator
    (fun t _ ↦ Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t))
    (fun t k ↦ -(n - A + δ) * k * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t))

/-- Second basis gauge function `B₂ = (1 / (1 - θ)) e^{((ρ - A + δ)(1 - θ) / θ) t}`. -/
noncomputable def akGauge2 (A δ ρ θ : ℝ) : PhaseFun 1 :=
  akPointGauge (fun t _ ↦ (1 / (1 - θ)) * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t))

/-- Third basis partial Hamiltonian generator `X₃ = e^{(A - δ - ρ) t} ∂_k` (`c₃ = 1`). -/
noncomputable def akGen3 (A δ ρ : ℝ) : PhaseGenerator 1 :=
  akPointGenerator (fun _ _ ↦ 0) (fun t _ ↦ Real.exp ((A - δ - ρ) * t))

/-- Third basis gauge function `B₃ = 0`. -/
def akGauge3 : PhaseFun 1 := 0

/-- Linear decomposition of `akFamilyGen` into the three basis generators `akGen1`, `akGen2`,
`akGen3`. -/
theorem akFamilyGen_eq_linear_combination (A δ n ρ θ c₁ c₂ c₃ : ℝ) :
    akFamilyGen A δ n ρ θ c₁ c₂ c₃ =
      c₁ • akGen1 ρ n θ + c₂ • akGen2 A δ n ρ θ + c₃ • akGen3 A δ ρ := by
  ext t q p <;>
    simp only [akFamilyGen, akGen1, akGen2, akGen3, akPointGenerator_def,
      PhaseGenerator.add_timeCoeff, PhaseGenerator.add_stateCoeff, PhaseGenerator.add_costateCoeff,
      PhaseGenerator.smul_timeCoeff, PhaseGenerator.smul_stateCoeff,
      PhaseGenerator.smul_costateCoeff, scalarGenerator_timeCoeff, scalarGenerator_stateCoeff,
      scalarGenerator_costateCoeff, scalarPhaseFun_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, akSol_a1_apply, akSol_a2_apply] <;>
    ring

/-- Linear decomposition of `akFamilyGauge` into the basis gauges `akGauge1`, `akGauge2`. -/
theorem akFamilyGauge_eq_linear_combination (A δ n ρ θ c₁ c₂ : ℝ) :
    akFamilyGauge A δ n ρ θ c₁ c₂ =
      c₁ • akGauge1 ρ n θ + c₂ • akGauge2 A δ ρ θ := by
  ext t q p
  simp only [akFamilyGauge, akGauge1, akGauge2, akPointGauge_def, scalarPhaseFun_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, akSol_a1_apply]
  ring

/-- First conserved quantity `I₁` in Eq. `(ck13)`. -/
noncomputable def akFirstIntegral1 (A δ n ρ θ t k c : ℝ) : ℝ :=
  Real.exp (-(ρ - n) * t) * c ^ (-θ) * k *
      ((ρ - n * θ + (θ - 1) * (A - δ)) / (1 - θ)) -
    (θ / (1 - θ)) * c ^ (1 - θ) * Real.exp (-(ρ - n) * t)

theorem akFirstIntegral1_def (A δ n ρ θ t k c : ℝ) :
    akFirstIntegral1 A δ n ρ θ t k c =
      Real.exp (-(ρ - n) * t) * c ^ (-θ) * k *
          ((ρ - n * θ + (θ - 1) * (A - δ)) / (1 - θ)) -
        (θ / (1 - θ)) * c ^ (1 - θ) * Real.exp (-(ρ - n) * t) := rfl

theorem akFirstIntegral1_apply (A δ n ρ θ t k c : ℝ) :
    akFirstIntegral1 A δ n ρ θ t k c =
      Real.exp (-(ρ - n) * t) * c ^ (-θ) * k *
          ((ρ - n * θ + (θ - 1) * (A - δ)) / (1 - θ)) -
        (θ / (1 - θ)) * c ^ (1 - θ) * Real.exp (-(ρ - n) * t) := rfl

/-- Second conserved quantity `I₂` in Eq. `(ck13)`. -/
noncomputable def akFirstIntegral2 (A δ ρ θ t c : ℝ) : ℝ :=
  (θ / (θ - 1)) * c ^ (1 - θ) * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t)

theorem akFirstIntegral2_def (A δ ρ θ t c : ℝ) :
    akFirstIntegral2 A δ ρ θ t c =
      (θ / (θ - 1)) * c ^ (1 - θ) * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t) := rfl

theorem akFirstIntegral2_apply (A δ ρ θ t c : ℝ) :
    akFirstIntegral2 A δ ρ θ t c =
      (θ / (θ - 1)) * c ^ (1 - θ) * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t) := rfl

/-- Third conserved quantity `I₃ = c^{-θ} e^{-(ρ - A + δ) t}` in Eq. `(ck13)`. -/
noncomputable def akFirstIntegral3 (A δ ρ θ t c : ℝ) : ℝ :=
  c ^ (-θ) * Real.exp (-(ρ - A + δ) * t)

theorem akFirstIntegral3_def (A δ ρ θ t c : ℝ) :
    akFirstIntegral3 A δ ρ θ t c = c ^ (-θ) * Real.exp (-(ρ - A + δ) * t) := rfl

theorem akFirstIntegral3_apply (A δ ρ θ t c : ℝ) :
    akFirstIntegral3 A δ ρ θ t c = c ^ (-θ) * Real.exp (-(ρ - A + δ) * t) := rfl

private lemma ak_point_firstIntegral_const {H : PhaseFun 1} {Γ : Fin 1 → PhaseFun 1}
    {ξ η B : ℝ → ℝ → ℝ} {I : ℝ → ℝ → ℝ → ℝ} {θ : ℝ}
    (hH_cd : ContDiffOn ℝ 2 (uncurryPhaseFun H) akPhaseDomain)
    (hξ_cd : ContDiffOn ℝ 1 (uncurryPhaseFun (akPointGenerator ξ η).timeCoeff) akPhaseDomain)
    (hη_cd : ContDiffOn ℝ 1 (uncurryPhaseFun ((akPointGenerator ξ η).stateCoeff 0)) akPhaseDomain)
    (hB_cd : ContDiffOn ℝ 1 (uncurryPhaseFun (akPointGauge B)) akPhaseDomain)
    (hsat : SatisfiesPartialHamiltonianEqOn (akPointGenerator ξ η) (akPointGauge B)
      H Γ akPhaseDomain)
    (hI_eq : ∀ t k c, 0 < c →
      noetherIntegral (akPointGenerator ξ η) (akPointGauge B) H
        t (fun _ ↦ k) (fun _ ↦ c ^ (-θ)) = I t k c)
    {c k lam : ℝ → ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J) (hc_pos : ∀ t ∈ J, 0 < c t)
    (hlam : ∀ t ∈ J, lam t = c t ^ (-θ))
    (hham : IsCurrentValueHamiltonSolOn H Γ (scalarCurve k) (scalarCurve lam) J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    I t₁ (k t₁) (c t₁) = I t₂ (k t₂) (c t₂) := by
  have hmem : ∀ t ∈ J, (t, scalarCurve k t, scalarCurve lam t) ∈ akPhaseDomain := fun t ht ↦ by
    rw [mem_akPhaseDomain]; dsimp only [scalarCurve_apply]; rw [hlam t ht]
    exact Real.rpow_pos_of_pos (hc_pos t ht) (-θ)
  have hd_H : ∀ t ∈ J, DifferentiableAt ℝ (uncurryPhaseFun H)
      (t, scalarCurve k t, scalarCurve lam t) := fun t ht ↦
    (hH_cd.differentiableOn (by norm_num) _ (hmem t ht)).differentiableAt
      (isOpen_akPhaseDomain.mem_nhds (hmem t ht))
  have hd_B : ∀ t ∈ J, DifferentiableAt ℝ (uncurryPhaseFun (akPointGauge B))
      (t, scalarCurve k t, scalarCurve lam t) := fun t ht ↦
    (hB_cd.differentiableOn one_ne_zero _ (hmem t ht)).differentiableAt
      (isOpen_akPhaseDomain.mem_nhds (hmem t ht))
  have hd_ξ : ∀ t ∈ J, DifferentiableAt ℝ (uncurryPhaseFun (akPointGenerator ξ η).timeCoeff)
      (t, scalarCurve k t, scalarCurve lam t) := fun t ht ↦
    (hξ_cd.differentiableOn one_ne_zero _ (hmem t ht)).differentiableAt
      (isOpen_akPhaseDomain.mem_nhds (hmem t ht))
  have hd_η : ∀ t ∈ J, ∀ i,
      DifferentiableAt ℝ (uncurryPhaseFun ((akPointGenerator ξ η).stateCoeff i))
        (t, scalarCurve k t, scalarCurve lam t) := fun t ht i ↦
    Fin.fin_one_eq_zero i ▸
      (hη_cd.differentiableOn one_ne_zero _ (hmem t ht)).differentiableAt
        (isOpen_akPhaseDomain.mem_nhds (hmem t ht))
  have hc := noetherIntegral_eq_of_currentValue hJ_open hJ_conn hd_H hd_B hd_ξ hd_η
    hham (fun t ht ↦ hsat _ (hmem t ht)) ht₁ ht₂
  have hcurve : ∀ t ∈ J, scalarCurve k t = (fun _ ↦ k t) ∧
      scalarCurve lam t = (fun _ ↦ c t ^ (-θ)) := fun t ht ↦
    ⟨rfl, funext fun i ↦ (congrArg (scalarCurve lam t) (Fin.fin_one_eq_zero i)).trans (hlam t ht)⟩
  rw [(hcurve t₁ ht₁).1, (hcurve t₁ ht₁).2, (hcurve t₂ ht₂).1, (hcurve t₂ ht₂).2] at hc
  exact (hI_eq t₁ (k t₁) (c t₁) (hc_pos t₁ ht₁)).symm.trans
    (hc.trans (hI_eq t₂ (k t₂) (c t₂) (hc_pos t₂ ht₂)))

/-- Each basis generator `(akGenᵢ, akGaugeᵢ)` (`i = 1, 2, 3`) is a partial Hamiltonian operator on
`akPhaseDomain`, its `noetherIntegral` evaluated at `λ = c ^ (-θ)` equals `akFirstIntegralᵢ`, and
`akFirstIntegralᵢ` is constant along every positive AK first-order trajectory. -/
theorem ak_basis_partialHamiltonian_and_firstIntegrals {A δ n ρ θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) :
    IsPartialHamiltonianOperatorOn (akGen1 ρ n θ) (akReducedH A δ n θ)
        (akDiscountForce ρ n) akPhaseDomain ∧
      IsPartialHamiltonianOperatorOn (akGen2 A δ n ρ θ) (akReducedH A δ n θ)
        (akDiscountForce ρ n) akPhaseDomain ∧
      IsPartialHamiltonianOperatorOn (akGen3 A δ ρ) (akReducedH A δ n θ)
        (akDiscountForce ρ n) akPhaseDomain ∧
      (∀ t k c, 0 < c →
        noetherIntegral (akGen1 ρ n θ) (akGauge1 ρ n θ) (akReducedH A δ n θ)
            t (fun _ ↦ k) (fun _ ↦ c ^ (-θ)) = akFirstIntegral1 A δ n ρ θ t k c ∧
        noetherIntegral (akGen2 A δ n ρ θ) (akGauge2 A δ ρ θ) (akReducedH A δ n θ)
            t (fun _ ↦ k) (fun _ ↦ c ^ (-θ)) = akFirstIntegral2 A δ ρ θ t c ∧
        noetherIntegral (akGen3 A δ ρ) akGauge3 (akReducedH A δ n θ)
            t (fun _ ↦ k) (fun _ ↦ c ^ (-θ)) = akFirstIntegral3 A δ ρ θ t c) ∧
      (∀ {c k lam : ℝ → ℝ} {J : Set ℝ},
        IsOpen J → IsPreconnected J → (∀ t ∈ J, 0 < c t) →
        IsAKFOCSolOn A δ n ρ θ c k lam J →
        ∀ t₁ ∈ J, ∀ t₂ ∈ J,
          akFirstIntegral1 A δ n ρ θ t₁ (k t₁) (c t₁) =
            akFirstIntegral1 A δ n ρ θ t₂ (k t₂) (c t₂) ∧
          akFirstIntegral2 A δ ρ θ t₁ (c t₁) = akFirstIntegral2 A δ ρ θ t₂ (c t₂) ∧
          akFirstIntegral3 A δ ρ θ t₁ (c t₁) = akFirstIntegral3 A δ ρ θ t₂ (c t₂)) := by
  have hθ₀ : θ ≠ 0 := hθ.ne'; have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
  have hθ1 : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ₁
  have ha₁_1 : akSatisfiesODE_a1 A δ n ρ θ (fun t ↦ Real.exp (-(ρ - n) * t)) := by
    have h := akSol_a1_satisfiesODE (A := A) (δ := δ) (n := n) (ρ := ρ) hθ₀ hθ₁ 1 0
    rwa [show akSol_a1 A δ n ρ θ 1 0 = fun t ↦ Real.exp (-(ρ - n) * t) by
      ext t; simp [akSol_a1] ] at h
  have ha₁_2 : akSatisfiesODE_a1 A δ n ρ θ
      (fun t ↦ Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t)) := by
    have h := akSol_a1_satisfiesODE (A := A) (δ := δ) (n := n) (ρ := ρ) hθ₀ hθ₁ 0 1
    rwa [show akSol_a1 A δ n ρ θ 0 1 =
      fun t ↦ Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t) by ext t; simp [akSol_a1] ] at h
  have ha₂_0 : akSatisfiesODE_a2 A δ ρ (fun _ ↦ 0) :=
    (akSatisfiesODE_a2_iff A δ ρ _).mpr ⟨0, fun _ ↦ by simp [akSol_a2]⟩
  have ha₂_3 : akSatisfiesODE_a2 A δ ρ (fun t ↦ Real.exp ((A - δ - ρ) * t)) :=
    (akSatisfiesODE_a2_iff A δ ρ _).mpr ⟨1, fun t ↦ by simp [akSol_a2]⟩
  have hsat1 : SatisfiesPartialHamiltonianEqOn (akGen1 ρ n θ) (akGauge1 ρ n θ)
      (akReducedH A δ n θ) (akDiscountForce ρ n) akPhaseDomain :=
    satisfiesPartialHamiltonianEqOn_akPoint hθ hθ₁ fun t k c hc ↦
      ak_ansatz_satisfies_determiningEq hθ₁ ha₁_1 ha₂_0 (fun _ _ ↦ rfl)
        (fun s x ↦ by rw [(hasDerivAt_exp_mul (-(ρ - n)) s).deriv]; field_simp [h1θ]; ring)
        (fun _ _ ↦ rfl) hc
  have hsat2 : SatisfiesPartialHamiltonianEqOn (akGen2 A δ n ρ θ) (akGauge2 A δ ρ θ)
      (akReducedH A δ n θ) (akDiscountForce ρ n) akPhaseDomain :=
    satisfiesPartialHamiltonianEqOn_akPoint hθ hθ₁ fun t k c hc ↦
      ak_ansatz_satisfies_determiningEq hθ₁ ha₁_2 ha₂_0 (fun _ _ ↦ rfl)
        (fun s x ↦ by rw [(hasDerivAt_exp_mul ((ρ - A + δ) * (1 - θ) / θ) s).deriv]
                      field_simp [hθ₀, h1θ]; ring)
        (fun _ _ ↦ rfl) hc
  have hsat3 : SatisfiesPartialHamiltonianEqOn (akGen3 A δ ρ) akGauge3
      (akReducedH A δ n θ) (akDiscountForce ρ n) akPhaseDomain := by
    change SatisfiesPartialHamiltonianEqOn (akGen3 A δ ρ) (akPointGauge (fun _ _ ↦ 0))
      (akReducedH A δ n θ) (akDiscountForce ρ n) akPhaseDomain
    refine satisfiesPartialHamiltonianEqOn_akPoint hθ hθ₁ fun t k c hc ↦ ?_
    have hder0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    have ha₁_0 : akSatisfiesODE_a1 A δ n ρ θ (fun _ ↦ 0) :=
      ⟨differentiable_const (0 : ℝ), by rw [hder0]; exact differentiable_const (0 : ℝ),
        fun _ ↦ by simp⟩
    exact ak_ansatz_satisfies_determiningEq hθ₁ ha₁_0 ha₂_3
      (fun _ _ ↦ rfl) (fun s x ↦ by simp) (fun _ _ ↦ by simp) hc
  have hB1_cd : ContDiffOn ℝ 1 (uncurryPhaseFun (akGauge1 ρ n θ)) akPhaseDomain :=
    contDiffOn_akPhaseDomain_exp (-(ρ - n)) (1 / (1 - θ))
  have hB2_cd : ContDiffOn ℝ 1 (uncurryPhaseFun (akGauge2 A δ ρ θ)) akPhaseDomain :=
    contDiffOn_akPhaseDomain_exp ((ρ - A + δ) * (1 - θ) / θ) (1 / (1 - θ))
  have hB3_cd : ContDiffOn ℝ 1 (uncurryPhaseFun akGauge3) akPhaseDomain := contDiffOn_const
  have hnoether : ∀ t k c, 0 < c →
      noetherIntegral (akGen1 ρ n θ) (akGauge1 ρ n θ) (akReducedH A δ n θ)
          t (fun _ ↦ k) (fun _ ↦ c ^ (-θ)) = akFirstIntegral1 A δ n ρ θ t k c ∧
      noetherIntegral (akGen2 A δ n ρ θ) (akGauge2 A δ ρ θ) (akReducedH A δ n θ)
          t (fun _ ↦ k) (fun _ ↦ c ^ (-θ)) = akFirstIntegral2 A δ ρ θ t c ∧
      noetherIntegral (akGen3 A δ ρ) akGauge3 (akReducedH A δ n θ)
          t (fun _ ↦ k) (fun _ ↦ c ^ (-θ)) = akFirstIntegral3 A δ ρ θ t c := by
    intro t k c hc
    have hHval : akReducedH A δ n θ t (fun _ ↦ k) (fun _ ↦ c ^ (-θ)) =
        (c ^ (1 - θ) - 1) / (1 - θ) + c ^ (-θ) * ((A - δ - n) * k - c) := by
      rw [akReducedH_apply, akReducedScalarH_at_rpow_neg A δ n hθ hc, akControlH_apply]
    have hp1 : c ^ (-θ) * c = c ^ (1 - θ) := by
      rw [← Real.rpow_add_one hc.ne']; congr 1; ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [noetherIntegral_apply, Fin.sum_univ_one, akGen1, akGauge1,
        akPointGenerator_timeCoeff, akPointGenerator_stateCoeff, akPointGauge_apply, hHval]
      calc c ^ (-θ) * (((ρ - n) / (1 - θ)) * k * Real.exp (-(ρ - n) * t)) -
            Real.exp (-(ρ - n) * t) *
              ((c ^ (1 - θ) - 1) / (1 - θ) + c ^ (-θ) * ((A - δ - n) * k - c)) -
            1 / (1 - θ) * Real.exp (-(ρ - n) * t)
          = Real.exp (-(ρ - n) * t) * c ^ (-θ) * k *
              ((ρ - n * θ + (θ - 1) * (A - δ)) / (1 - θ)) +
            (c ^ (-θ) * c - (c ^ (1 - θ) - 1) / (1 - θ) - 1 / (1 - θ)) *
              Real.exp (-(ρ - n) * t) := by field_simp [h1θ]; ring
        _ = akFirstIntegral1 A δ n ρ θ t k c := by
          rw [hp1]; dsimp only [akFirstIntegral1]; field_simp [h1θ]; ring
    · simp only [noetherIntegral_apply, Fin.sum_univ_one, akGen2, akGauge2,
        akPointGenerator_timeCoeff, akPointGenerator_stateCoeff, akPointGauge_apply, hHval]
      let E₂ : ℝ := Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t)
      calc c ^ (-θ) * (-(n - A + δ) * k * E₂) -
            E₂ * ((c ^ (1 - θ) - 1) / (1 - θ) + c ^ (-θ) * ((A - δ - n) * k - c)) -
            1 / (1 - θ) * E₂
          = (c ^ (-θ) * c - (c ^ (1 - θ) - 1) / (1 - θ) - 1 / (1 - θ)) * E₂ := by ring
        _ = akFirstIntegral2 A δ ρ θ t c := by
          rw [hp1]; dsimp only [akFirstIntegral2, E₂]
          rw [show (1 : ℝ) - θ = -(θ - 1) by ring]; field_simp [hθ1]; ring
    · simp only [noetherIntegral_apply, Fin.sum_univ_one, akGen3, akGauge3,
        akPointGenerator_timeCoeff, akPointGenerator_stateCoeff, Pi.zero_apply, zero_mul, sub_zero]
      rw [show (A - δ - ρ) * t = -(ρ - A + δ) * t by ring]; rfl
  refine ⟨⟨akGauge1 ρ n θ, hB1_cd, hsat1⟩, ⟨akGauge2 A δ ρ θ, hB2_cd, hsat2⟩,
    ⟨akGauge3, hB3_cd, hsat3⟩, hnoether, ?_⟩
  intro c k lam J hJ_open hJ_conn hc_pos hfoc t₁ ht₁ t₂ ht₂
  have hlam : ∀ t ∈ J, lam t = c t ^ (-θ) := fun t ht ↦ (hfoc t ht).1
  have hham := (ak_isCurrentValueHamiltonSolOn_iff_foc hθ hθ₁ hc_pos hlam).mpr hfoc
  have hH_cd := contDiffOn_akReducedH A δ n θ
  have hB3_eq : akGauge3 = akPointGauge (fun _ _ ↦ 0) := by ext; rfl
  dsimp only [akGen1, akGen2, akGen3, akGauge1, akGauge2] at hsat1 hsat2 hsat3 hnoether ⊢
  rw [hB3_eq] at hB3_cd hnoether
  exact ⟨ak_point_firstIntegral_const
      (ξ := fun t _ ↦ Real.exp (-(ρ - n) * t))
      (η := fun t k ↦ ((ρ - n) / (1 - θ)) * k * Real.exp (-(ρ - n) * t))
      (B := fun t _ ↦ (1 / (1 - θ)) * Real.exp (-(ρ - n) * t))
      hH_cd (contDiffOn_akPhaseDomain_exp_one (-(ρ - n)))
      (contDiffOn_akPhaseDomain_exp_k (-(ρ - n)) ((ρ - n) / (1 - θ)))
      hB1_cd hsat1 (fun t k c hc ↦ (hnoether t k c hc).1)
      hJ_open hJ_conn hc_pos hlam hham ht₁ ht₂,
    ak_point_firstIntegral_const
      (ξ := fun t _ ↦ Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t))
      (η := fun t k ↦ -(n - A + δ) * k * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t))
      (B := fun t _ ↦ (1 / (1 - θ)) * Real.exp (((ρ - A + δ) * (1 - θ) / θ) * t))
      hH_cd (contDiffOn_akPhaseDomain_exp_one ((ρ - A + δ) * (1 - θ) / θ))
      (contDiffOn_akPhaseDomain_exp_k ((ρ - A + δ) * (1 - θ) / θ) (-(n - A + δ)))
      hB2_cd hsat2 (fun t k c hc ↦ (hnoether t k c hc).2.1)
      hJ_open hJ_conn hc_pos hlam hham ht₁ ht₂,
    ak_point_firstIntegral_const
      (ξ := fun _ _ ↦ 0) (η := fun t _ ↦ Real.exp ((A - δ - ρ) * t)) (B := fun _ _ ↦ 0)
      hH_cd contDiffOn_const (contDiffOn_akPhaseDomain_exp_one (A - δ - ρ))
      hB3_cd hsat3 (fun t k c hc ↦ (hnoether t k c hc).2.2)
      hJ_open hJ_conn hc_pos hlam hham ht₁ ht₂⟩

/-- Functional dependence `I₂ = (θ / (θ - 1)) * I₃ ^ ((θ - 1) / θ)` among the three first
integrals `(ck13)` for `c > 0`, `θ > 0`, `θ ≠ 1`. -/
theorem akFirstIntegral2_eq_of_akFirstIntegral3 {A δ ρ θ t c : ℝ}
    (hθ : 0 < θ) (hc : 0 < c) :
    akFirstIntegral2 A δ ρ θ t c =
      (θ / (θ - 1)) * (akFirstIntegral3 A δ ρ θ t c) ^ ((θ - 1) / θ) := by
  have hθ₀ : θ ≠ 0 := hθ.ne'
  dsimp only [akFirstIntegral2, akFirstIntegral3]
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hc (-θ)).le (Real.exp_pos _).le,
    ← Real.rpow_mul hc.le, ← Real.exp_mul,
    show -θ * ((θ - 1) / θ) = 1 - θ by field_simp [hθ₀]; ring,
    show -(ρ - A + δ) * t * ((θ - 1) / θ) = ((ρ - A + δ) * (1 - θ) / θ) * t by
      field_simp [hθ₀]; ring, mul_assoc]

/-- Phase-space coordinate equivalence mapping `(k, c) ∈ ℝ × Ioi 0` to `(I₁, I₃) ∈ ℝ × Ioi 0` at
time `t` when `θ > 0`, `θ ≠ 1`, `φ ≠ 0`. -/
noncomputable def akFirstIntegralEquiv (A δ n ρ θ t : ℝ)
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hφ : akPhi A δ n ρ θ ≠ 0) :
    (ℝ × Set.Ioi (0 : ℝ)) ≃ (ℝ × Set.Ioi (0 : ℝ)) where
  toFun p :=
    (akFirstIntegral1 A δ n ρ θ t p.1 p.2.1,
      ⟨akFirstIntegral3 A δ ρ θ t p.2.1,
        mul_pos (Real.rpow_pos_of_pos p.2.2 (-θ)) (Real.exp_pos _)⟩)
  invFun q :=
    let c : ℝ := (q.2.1 * Real.exp ((ρ - A + δ) * t)) ^ (-1 / θ)
    (((1 - θ) / (akPhi A δ n ρ θ * θ)) * Real.exp ((ρ - n) * t) * c ^ θ * q.1 +
        (1 / akPhi A δ n ρ θ) * c,
      ⟨c, Real.rpow_pos_of_pos (mul_pos q.2.2 (Real.exp_pos _)) _⟩)
  left_inv p := by
    rcases p with ⟨k, ⟨c, hc⟩⟩
    have hθ₀ : θ ≠ 0 := hθ.ne'; have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
    let φ : ℝ := akPhi A δ n ρ θ
    have hc_eq : (akFirstIntegral3 A δ ρ θ t c * Real.exp ((ρ - A + δ) * t)) ^ (-1 / θ) = c := by
      dsimp only [akFirstIntegral3]
      rw [mul_assoc, ← Real.exp_add,
        show -(ρ - A + δ) * t + (ρ - A + δ) * t = 0 by ring, Real.exp_zero, mul_one]
      exact akOptimalControl_of_rpow_neg hθ hc t k
    have hk_eq :
        ((1 - θ) / (φ * θ)) * Real.exp ((ρ - n) * t) * c ^ θ *
            akFirstIntegral1 A δ n ρ θ t k c + (1 / φ) * c = k := by
      dsimp only [akFirstIntegral1]
      have he1 : Real.exp ((ρ - n) * t) * Real.exp (-(ρ - n) * t) = 1 := by
        rw [← Real.exp_add, show (ρ - n) * t + -(ρ - n) * t = 0 by ring, Real.exp_zero]
      have hc1 : c ^ θ * c ^ (-θ) = 1 := by rw [← Real.rpow_add hc]; simp
      have hc2 : c ^ θ * c ^ (1 - θ) = c := by
        rw [← Real.rpow_add hc, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
      have hφ_mul : φ * θ = ρ - n * θ + (θ - 1) * (A - δ) := by
        dsimp only [φ, akPhi]; field_simp [hθ₀]
      have hmul_φ3 : ((1 - θ) / (φ * θ)) * ((φ * θ) / (1 - θ)) = 1 :=
        (div_mul_div_cancel₀ (mul_ne_zero hφ hθ₀)).trans (div_self h1θ)
      have hmul_φ4 : ((1 - θ) / (φ * θ)) * (θ / (1 - θ)) = 1 / φ := by
        field_simp [hφ, hθ₀, h1θ]
      calc ((1 - θ) / (φ * θ)) * Real.exp ((ρ - n) * t) * c ^ θ *
            (Real.exp (-(ρ - n) * t) * c ^ (-θ) * k *
                ((ρ - n * θ + (θ - 1) * (A - δ)) / (1 - θ)) -
              (θ / (1 - θ)) * c ^ (1 - θ) * Real.exp (-(ρ - n) * t)) + (1 / φ) * c
          = ((1 - θ) / (φ * θ)) * ((φ * θ) / (1 - θ)) *
              (Real.exp ((ρ - n) * t) * Real.exp (-(ρ - n) * t)) * (c ^ θ * c ^ (-θ)) * k -
            ((1 - θ) / (φ * θ)) * (θ / (1 - θ)) * (c ^ θ * c ^ (1 - θ)) *
              (Real.exp ((ρ - n) * t) * Real.exp (-(ρ - n) * t)) + (1 / φ) * c := by
            rw [← hφ_mul]; ring
        _ = k := by rw [hmul_φ3, hmul_φ4, he1, hc1, hc2]; ring
    ext
    · dsimp only; rw [hc_eq]; exact hk_eq
    · exact hc_eq
  right_inv q := by
    rcases q with ⟨I₁, ⟨I₃, hI₃⟩⟩
    have hθ₀ : θ ≠ 0 := hθ.ne'; have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
    let φ : ℝ := akPhi A δ n ρ θ
    have hφ' : φ ≠ 0 := hφ
    let c : ℝ := (I₃ * Real.exp ((ρ - A + δ) * t)) ^ (-1 / θ)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos hI₃ (Real.exp_pos _)) _
    have hc_neg : c ^ (-θ) = I₃ * Real.exp ((ρ - A + δ) * t) :=
      rpow_neg_akOptimalControl hθ (mul_pos hI₃ (Real.exp_pos _)) t 0
    have hI₃_eq : akFirstIntegral3 A δ ρ θ t c = I₃ := by
      dsimp only [akFirstIntegral3]
      rw [hc_neg, mul_assoc, ← Real.exp_add,
        show (ρ - A + δ) * t + -(ρ - A + δ) * t = 0 by ring, Real.exp_zero, mul_one]
    have hI₁_eq :
        akFirstIntegral1 A δ n ρ θ t
            (((1 - θ) / (φ * θ)) * Real.exp ((ρ - n) * t) * c ^ θ * I₁ + (1 / φ) * c) c = I₁ := by
      dsimp only [akFirstIntegral1]
      have he1 : Real.exp (-(ρ - n) * t) * Real.exp ((ρ - n) * t) = 1 := by
        rw [← Real.exp_add, show -(ρ - n) * t + (ρ - n) * t = 0 by ring, Real.exp_zero]
      have hc1 : c ^ (-θ) * c ^ θ = 1 := by rw [← Real.rpow_add hc_pos]; simp
      have hc2 : c ^ (-θ) * c = c ^ (1 - θ) := by
        rw [← Real.rpow_add_one hc_pos.ne']; congr 1; ring
      have hφ_mul : φ * θ = ρ - n * θ + (θ - 1) * (A - δ) := by
        dsimp only [φ, akPhi]; field_simp [hθ₀]
      have hmul_φ : ((1 - θ) / (φ * θ)) * ((φ * θ) / (1 - θ)) = 1 :=
        (div_mul_div_cancel₀ (mul_ne_zero hφ' hθ₀)).trans (div_self h1θ)
      have hmul_φ2 : (1 / φ) * ((φ * θ) / (1 - θ)) = θ / (1 - θ) := by
        field_simp [hφ', h1θ]
      have ht1 : Real.exp (-(ρ - n) * t) * c ^ (-θ) *
          (((1 - θ) / (φ * θ)) * Real.exp ((ρ - n) * t) * c ^ θ * I₁) *
          ((ρ - n * θ + (θ - 1) * (A - δ)) / (1 - θ)) = I₁ := by
        calc Real.exp (-(ρ - n) * t) * c ^ (-θ) *
              (((1 - θ) / (φ * θ)) * Real.exp ((ρ - n) * t) * c ^ θ * I₁) *
              ((ρ - n * θ + (θ - 1) * (A - δ)) / (1 - θ))
            = (Real.exp (-(ρ - n) * t) * Real.exp ((ρ - n) * t)) * (c ^ (-θ) * c ^ θ) *
                (((1 - θ) / (φ * θ)) * ((φ * θ) / (1 - θ))) * I₁ := by rw [← hφ_mul]; ring
          _ = I₁ := by rw [he1, hc1, hmul_φ]; ring
      have ht2 : Real.exp (-(ρ - n) * t) * c ^ (-θ) * ((1 / φ) * c) *
          ((ρ - n * θ + (θ - 1) * (A - δ)) / (1 - θ)) -
          (θ / (1 - θ)) * c ^ (1 - θ) * Real.exp (-(ρ - n) * t) = 0 := by
        calc Real.exp (-(ρ - n) * t) * c ^ (-θ) * ((1 / φ) * c) *
              ((ρ - n * θ + (θ - 1) * (A - δ)) / (1 - θ)) -
              (θ / (1 - θ)) * c ^ (1 - θ) * Real.exp (-(ρ - n) * t)
            = (c ^ (-θ) * c) * Real.exp (-(ρ - n) * t) *
                ((1 / φ) * ((φ * θ) / (1 - θ)) - θ / (1 - θ)) := by rw [← hφ_mul, ← hc2]; ring
          _ = 0 := by rw [hmul_φ2, sub_self, mul_zero]
      linarith
    exact Prod.ext hI₁_eq (Subtype.ext hI₃_eq)

@[simp] theorem akFirstIntegralEquiv_apply (A δ n ρ θ t : ℝ)
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hφ : akPhi A δ n ρ θ ≠ 0) (p : ℝ × Set.Ioi (0 : ℝ)) :
    akFirstIntegralEquiv A δ n ρ θ t hθ hθ₁ hφ p =
      (akFirstIntegral1 A δ n ρ θ t p.1 p.2.1,
        ⟨akFirstIntegral3 A δ ρ θ t p.2.1,
          mul_pos (Real.rpow_pos_of_pos p.2.2 (-θ)) (Real.exp_pos _)⟩) := by
  simp [akFirstIntegralEquiv]

@[simp] theorem akFirstIntegralEquiv_symm_apply (A δ n ρ θ t : ℝ)
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hφ : akPhi A δ n ρ θ ≠ 0) (q : ℝ × Set.Ioi (0 : ℝ)) :
    (akFirstIntegralEquiv A δ n ρ θ t hθ hθ₁ hφ).symm q =
      let c : ℝ := (q.2.1 * Real.exp ((ρ - A + δ) * t)) ^ (-1 / θ)
      (((1 - θ) / (akPhi A δ n ρ θ * θ)) * Real.exp ((ρ - n) * t) * c ^ θ * q.1 +
          (1 / akPhi A δ n ρ θ) * c,
        ⟨c, Real.rpow_pos_of_pos (mul_pos q.2.2 (Real.exp_pos _)) _⟩) := by
  simp [akFirstIntegralEquiv]

end Papers.arxiv_1306_2740
