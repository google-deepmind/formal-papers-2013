module

public import Papers.arxiv_1302_4618.GaussianSCP

/-!
# Random Gaussian Stability Curves and Worst-Case Stability

Formalization of the random Gaussian stability curves and worst-case stability guarantees
(`arXiv:1302.4618`, Section 3.1):

- Finite-dimension stability curve `randomStabilityCurveA R M` (`a(R, M)`) and asymptotic
  stability curve `randomStabilityCurveB R` (`b(R)`), proving `a(R, M) ≤ b(R)` for `1 ≤ M`,
  `R > 2`, and `a(R, M) → b(R)` as `M → ∞`.
- Exact identification of `‖analysisContinuousMap (matrixCols G)‖` with the Euclidean operator
  norm of `Gᵀ` (`norm_analysisContinuousMap_matrixCols_eq`) and the Davidson–Szarek Gaussian
  upper-tail bound (`measureReal_norm_analysisContinuousMap_matrixCols_gt_le`).
- High-probability worst-case stability of `sqrtIntensityQuotientReal (matrixCols G)` under
  `TauCeti.Probability.stdGaussianMatrix M N`, both in operator-norm/SCP form and in terms of the
  explicit curves `a(N / M, M)` and `b(N / M)`.

## Main declarations

* `Papers.«arxiv-1302.4618».randomStabilityCurveA`,
  `Papers.«arxiv-1302.4618».randomStabilityCurveA_def`,
  `Papers.«arxiv-1302.4618».randomStabilityCurveB`,
  `Papers.«arxiv-1302.4618».randomStabilityCurveB_def`,
  `Papers.«arxiv-1302.4618».randomStabilityCurveA_div_eq`,
  `Papers.«arxiv-1302.4618».two_mul_sqrt_add_div_gaussianSCPConst_eq`,
  `Papers.«arxiv-1302.4618».randomStabilityCurveA_le_randomStabilityCurveB`,
  `Papers.«arxiv-1302.4618».tendsto_randomStabilityCurveA`.
* `Papers.«arxiv-1302.4618».norm_analysisContinuousMap_matrixCols_eq`,
  `Papers.«arxiv-1302.4618».measureReal_norm_analysisContinuousMap_matrixCols_gt_le`.
* Worst-case stability guarantees in `Papers.«arxiv-1302.4618»`:
  `measureReal_isWorstCaseStable_sqrtIntensityQuotientReal_stdGaussianMatrix_ge`,
  `measureReal_isWorstCaseStable_curveA_stdGaussianMatrix_ge`,
  `measureReal_isWorstCaseStable_curveB_stdGaussianMatrix_ge`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex` (Section 3.1, L1246–1281):
  - Davidson–Szarek operator-norm upper tail (L1246, citing Theorem II.13 of Davidson–Szarek):
    `norm_analysisContinuousMap_matrixCols_eq`,
    `measureReal_norm_analysisContinuousMap_matrixCols_gt_le`.
  - `\label{eq.bounds on random C}` and stability curves `a(R, M)`, `b(R)` (L1247–1281):
    `randomStabilityCurveA`, `randomStabilityCurveB`, `randomStabilityCurveA_div_eq`,
    `two_mul_sqrt_add_div_gaussianSCPConst_eq`, `randomStabilityCurveA_le_randomStabilityCurveB`,
    `tendsto_randomStabilityCurveA`,
    `measureReal_isWorstCaseStable_sqrtIntensityQuotientReal_stdGaussianMatrix_ge`,
    `measureReal_isWorstCaseStable_curveA_stdGaussianMatrix_ge`,
    `measureReal_isWorstCaseStable_curveB_stdGaussianMatrix_ge`.

Note: `stability_acha_2013_10_11_mixon.tex` L1246 contains a minor prose typo in the
Davidson–Szarek tail exponent (`-\varepsilon(\sqrt{N}^2+\sqrt{M})^2/2`, missing the square on
`\varepsilon` and writing `\sqrt{N}^2` for `\sqrt{N}`), whereas the formalized theorem
`measureReal_norm_analysisContinuousMap_matrixCols_gt_le` uses the exact Davidson–Szarek exponent
`-(δ(√N + √M))² / 2` (parameterized by `δ ≥ 0` to keep it distinct from the SCP parameter `ε > 0`).

## Formalization notes

None (beyond the L1246 prose typo noted above).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1302_4618

/-! ### Stability Curves and Worst-Case Stability for Gaussian Ensembles -/

section StabilityCurves

/-- Finite-dimension stability curve `a(R, M)` for an `M × (R * M)` Gaussian ensemble. -/
def randomStabilityCurveA (R : ℝ) (M : ℕ) : ℝ :=
  2 * (Real.sqrt (R * (M : ℝ)) + Real.sqrt (M : ℝ)) * Real.sqrt 2 * Real.exp 1 *
    ((2 : ℝ) ^ (R / (R - 2)) * Real.sqrt (R * (M : ℝ)) / (R * (M : ℝ) - 2 * (M : ℝ) + 2))

/-- Definitional unfolding of `randomStabilityCurveA`. -/
theorem randomStabilityCurveA_def (R : ℝ) (M : ℕ) :
    randomStabilityCurveA R M =
      2 * (Real.sqrt (R * (M : ℝ)) + Real.sqrt (M : ℝ)) * Real.sqrt 2 * Real.exp 1 *
        ((2 : ℝ) ^ (R / (R - 2)) * Real.sqrt (R * (M : ℝ)) /
          (R * (M : ℝ) - 2 * (M : ℝ) + 2)) := by
  rfl

/-- Asymptotic stability curve `b(R)` for redundancy `R > 2`. -/
def randomStabilityCurveB (R : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.exp 1 * ((R + Real.sqrt R) / (R - 2)) * (2 : ℝ) ^ (R / (R - 2))

/-- Definitional unfolding of `randomStabilityCurveB`. -/
theorem randomStabilityCurveB_def (R : ℝ) :
    randomStabilityCurveB R =
      2 * Real.sqrt 2 * Real.exp 1 * ((R + Real.sqrt R) / (R - 2)) * (2 : ℝ) ^ (R / (R - 2)) := by
  rfl

/-- Expression for `randomStabilityCurveA (N / M) M` directly in terms of `(M, N)`. -/
theorem randomStabilityCurveA_div_eq {M N : ℕ} (hM : 1 ≤ M) :
    randomStabilityCurveA ((N : ℝ) / (M : ℝ)) M =
      2 * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ)) * Real.sqrt 2 * Real.exp 1 *
        ((2 : ℝ) ^ (((N : ℝ) / (M : ℝ)) / ((N : ℝ) / (M : ℝ) - 2)) * Real.sqrt (N : ℝ) /
          ((N : ℝ) - 2 * (M : ℝ) + 2)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [randomStabilityCurveA_def, div_mul_cancel₀ _ hMpos.ne']

/-- Exact relation between `2 * (√N + √M) / gaussianSCPConst M N ε` and
`randomStabilityCurveA (N / M) M`. -/
theorem two_mul_sqrt_add_div_gaussianSCPConst_eq {M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N)
    (ε : ℝ) :
    2 * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ)) / gaussianSCPConst M N ε =
      Real.exp (ε / ((N : ℝ) / (M : ℝ) - 2)) * randomStabilityCurveA ((N : ℝ) / (M : ℝ)) M := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2MN : 2 * (M : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnum : (N : ℝ) - 2 * (M : ℝ) + 2 ≠ 0 := by linarith
  rw [gaussianSCPConst_def, randomStabilityCurveA_div_eq hM, Real.exp_add]
  field_simp [hnum, (Real.exp_pos 1).ne', (Real.exp_pos _).ne',
    (Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hNpos).ne']

private lemma randomStabilityCurveA_factor_eq {R : ℝ} (hR : 2 < R) (M : ℕ) :
    randomStabilityCurveA R M =
      2 * Real.sqrt 2 * Real.exp 1 * (2 : ℝ) ^ (R / (R - 2)) * (R + Real.sqrt R) *
        ((M : ℝ) / ((R - 2) * (M : ℝ) + 2)) := by
  have hR0 : 0 ≤ R := by linarith
  have hM0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [randomStabilityCurveA_def, Real.sqrt_mul hR0]
  have hnum : (Real.sqrt R * Real.sqrt (M : ℝ) + Real.sqrt (M : ℝ)) *
      (Real.sqrt R * Real.sqrt (M : ℝ)) = (R + Real.sqrt R) * (M : ℝ) := by
    calc (Real.sqrt R * Real.sqrt (M : ℝ) + Real.sqrt (M : ℝ)) *
          (Real.sqrt R * Real.sqrt (M : ℝ))
        = (Real.sqrt R * Real.sqrt R + Real.sqrt R) *
            (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by ring
      _ = (R + Real.sqrt R) * (M : ℝ) := by rw [Real.mul_self_sqrt hR0, Real.mul_self_sqrt hM0]
  calc 2 * (Real.sqrt R * Real.sqrt (M : ℝ) + Real.sqrt (M : ℝ)) * Real.sqrt 2 * Real.exp 1 *
          ((2 : ℝ) ^ (R / (R - 2)) * (Real.sqrt R * Real.sqrt (M : ℝ)) /
            (R * (M : ℝ) - 2 * (M : ℝ) + 2))
      = 2 * Real.sqrt 2 * Real.exp 1 * (2 : ℝ) ^ (R / (R - 2)) *
          ((Real.sqrt R * Real.sqrt (M : ℝ) + Real.sqrt (M : ℝ)) *
            (Real.sqrt R * Real.sqrt (M : ℝ))) / ((R - 2) * (M : ℝ) + 2) := by ring
    _ = _ := by rw [hnum]; ring

/-- For all `R > 2` and `1 ≤ M`, the finite-`M` stability curve is bounded above by `b(R)`:
`randomStabilityCurveA R M ≤ randomStabilityCurveB R`. -/
theorem randomStabilityCurveA_le_randomStabilityCurveB {R : ℝ} (hR : 2 < R)
    {M : ℕ} (hM : 1 ≤ M) :
    randomStabilityCurveA R M ≤ randomStabilityCurveB R := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hR2 : 0 < R - 2 := sub_pos.mpr hR
  rw [randomStabilityCurveA_factor_eq hR M, randomStabilityCurveB_def]
  have hfrac : (M : ℝ) / ((R - 2) * (M : ℝ) + 2) ≤ 1 / (R - 2) := by
    rw [div_le_div_iff₀ (by positivity) hR2]; linarith
  have hpref :
      0 ≤ 2 * Real.sqrt 2 * Real.exp 1 * (2 : ℝ) ^ (R / (R - 2)) * (R + Real.sqrt R) := by
    positivity
  calc _ ≤ 2 * Real.sqrt 2 * Real.exp 1 * (2 : ℝ) ^ (R / (R - 2)) * (R + Real.sqrt R) *
          (1 / (R - 2)) := mul_le_mul_of_nonneg_left hfrac hpref
    _ = _ := by ring

/-- As `M → ∞`, `randomStabilityCurveA R M` converges to `randomStabilityCurveB R` for `R > 2`. -/
theorem tendsto_randomStabilityCurveA {R : ℝ} (hR : 2 < R) :
    Filter.Tendsto (fun M : ℕ ↦ randomStabilityCurveA R M) Filter.atTop
      (𝓝 (randomStabilityCurveB R)) := by
  have hR2 : (R - 2 : ℝ) ≠ 0 := (sub_pos.mpr hR).ne'
  let c : ℝ := 2 * Real.sqrt 2 * Real.exp 1 * (2 : ℝ) ^ (R / (R - 2)) * (R + Real.sqrt R)
  have hlim_div : Filter.Tendsto (fun M : ℕ ↦ (2 : ℝ) / (M : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim_den : Filter.Tendsto (fun M : ℕ ↦ (R - 2) + (2 : ℝ) / (M : ℝ))
      Filter.atTop (𝓝 (R - 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlim_div
  have hlim_mul :
      Filter.Tendsto (fun M : ℕ ↦ c * (1 / ((R - 2) + (2 : ℝ) / (M : ℝ))))
        Filter.atTop (𝓝 (c * (1 / (R - 2)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.div hlim_den hR2)
  have hev : ∀ᶠ M : ℕ in Filter.atTop,
      c * (1 / ((R - 2) + (2 : ℝ) / (M : ℝ))) = randomStabilityCurveA R M := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [randomStabilityCurveA_factor_eq hR M]; congr 1; field_simp [hMpos.ne']
  have hB : c * (1 / (R - 2)) = randomStabilityCurveB R := by
    rw [randomStabilityCurveB_def]; dsimp only [c]; ring
  rw [← hB]
  exact hlim_mul.congr' hev

/-- The analysis operator `analysisContinuousMap (matrixCols G)` coincides in norm with the
Euclidean operator norm of `Gᵀ`. -/
theorem norm_analysisContinuousMap_matrixCols_eq {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℝ) :
    ‖analysisContinuousMap (matrixCols G)‖ = ‖Gᵀ.toEuclideanLin.toContinuousLinearMap‖ := by
  have hclm : analysisContinuousMap (matrixCols G) = Gᵀ.toEuclideanLin.toContinuousLinearMap := by
    ext x n
    rw [analysisContinuousMap_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      matrixCols_apply, mul_comm, LinearMap.coe_toContinuousLinearMap']
    rfl
  rw [hclm]

/-- Davidson–Szarek upper-tail bound for the spectral norm of
`analysisContinuousMap (matrixCols G)` under `stdGaussianMatrix M N`: for `1 ≤ M`, `1 ≤ N`, and
`0 ≤ δ`, `P(‖Φ^*‖₂ > (1 + δ)(√N + √M)) ≤ exp(-(δ(√N + √M))² / 2)`. -/
theorem measureReal_norm_analysisContinuousMap_matrixCols_gt_le {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    (TauCeti.Probability.stdGaussianMatrix M N).real
        {G | (1 + δ) * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ)) <
          ‖analysisContinuousMap (matrixCols G)‖} ≤
      Real.exp (-(δ * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ))) ^ 2 / 2) := by
  let I_N : Matrix (Fin N) (Fin N) ℝ := 1
  let I_M : Matrix (Fin M) (Fin M) ℝ := 1
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hI_N_norm : ‖I_N.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    rw [show I_N.toEuclideanLin.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) by ext v i; simp [I_N],
      ContinuousLinearMap.norm_id]
  have hI_M_norm : ‖I_M.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    rw [show I_M.toEuclideanLin.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M)) by ext v i; simp [I_M],
      ContinuousLinearMap.norm_id]
  have htr_N : (I_Nᵀ * I_N).trace = (N : ℝ) := by simp [I_N, Matrix.trace]
  have htr_M : (I_Mᵀ * I_M).trace = (M : ℝ) := by simp [I_M, Matrix.trace]
  let u : ℝ := δ * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ))
  have htail := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le I_N I_M
    (by positivity : 0 ≤ u)
  have hthr :
      ‖I_N.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (I_Mᵀ * I_M).trace +
          Real.sqrt (I_Nᵀ * I_N).trace * ‖I_M.toEuclideanLin.toContinuousLinearMap‖ +
          u * ‖I_N.toEuclideanLin.toContinuousLinearMap‖ *
            ‖I_M.toEuclideanLin.toContinuousLinearMap‖ =
        (1 + δ) * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ)) := by
    rw [hI_N_norm, hI_M_norm, htr_N, htr_M]; dsimp [u]; ring
  have hpre :
      {G : Matrix (Fin M) (Fin N) ℝ |
        (1 + δ) * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ)) <
          ‖analysisContinuousMap (matrixCols G)‖} =
      Matrix.transpose ⁻¹'
        {H : Matrix (Fin N) (Fin M) ℝ |
          ‖I_N.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (I_Mᵀ * I_M).trace +
              Real.sqrt (I_Nᵀ * I_N).trace * ‖I_M.toEuclideanLin.toContinuousLinearMap‖ +
              u * ‖I_N.toEuclideanLin.toContinuousLinearMap‖ *
                ‖I_M.toEuclideanLin.toContinuousLinearMap‖ <
            ‖(I_N * H * I_M).toEuclideanLin.toContinuousLinearMap‖} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hthr, norm_analysisContinuousMap_matrixCols_eq]
    simp [I_N, I_M]
  have htr_meas : Measurable (Matrix.transpose : Matrix (Fin M) (Fin N) ℝ →
      Matrix (Fin N) (Fin M) ℝ) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Matrix.measurable_apply (i := j) (j := i)
  have hcont_H : Continuous fun H : Matrix (Fin N) (Fin M) ℝ ↦
      ‖(I_N * H * I_M).toEuclideanLin.toContinuousLinearMap‖ := by
    let φ : Matrix (Fin N) (Fin M) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hms : MeasurableSet {H : Matrix (Fin N) (Fin M) ℝ |
      ‖I_N.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (I_Mᵀ * I_M).trace +
          Real.sqrt (I_Nᵀ * I_N).trace * ‖I_M.toEuclideanLin.toContinuousLinearMap‖ +
          u * ‖I_N.toEuclideanLin.toContinuousLinearMap‖ *
            ‖I_M.toEuclideanLin.toContinuousLinearMap‖ <
        ‖(I_N * H * I_M).toEuclideanLin.toContinuousLinearMap‖} :=
    measurableSet_lt measurable_const hcont_H.measurable
  rw [hpre, ← map_measureReal_apply htr_meas hms,
    TauCeti.Probability.map_transpose_stdGaussianMatrix]
  exact htail

private lemma isWorstCaseStable_mono {M N : ℕ} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    {f : RealPhaseQuotient M → EuclideanSpace ℝ (Fin N)} (hf : IsWorstCaseStable C₁ f) :
    IsWorstCaseStable C₂ f := by
  rw [isWorstCaseStable_def] at hf ⊢
  intro snr hsnr
  obtain ⟨g, hg⟩ := hf snr hsnr
  exact ⟨g, fun x hx z hz ↦
    (hg x hx z hz).trans (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg snr))⟩

/-- High-probability worst-case stability of `sqrtIntensityQuotientReal (matrixCols G)` for a
standard real Gaussian `M × N` matrix (`1 ≤ M`, `2 * M < N`, `0 < ε`): with probability at least
`1 - exp (-ε * M)`, the measurement map is `(2 * ‖Φ^*‖₂ / gaussianSCPConst M N ε)`-worst-case
stable. -/
theorem measureReal_isWorstCaseStable_sqrtIntensityQuotientReal_stdGaussianMatrix_ge
    {M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N) {ε : ℝ} (hε : 0 < ε) :
    1 - Real.exp (-ε * (M : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix M N).real
        {G | IsWorstCaseStable
          (2 * ‖analysisContinuousMap (matrixCols G)‖ / gaussianSCPConst M N ε)
          (sqrtIntensityQuotientReal (matrixCols G))} := by
  have hsub :
      {G : Matrix (Fin M) (Fin N) ℝ |
        IsStrongComplementProperty (gaussianSCPConst M N ε) (matrixCols G)} ⊆
      {G : Matrix (Fin M) (Fin N) ℝ |
        IsWorstCaseStable
          (2 * ‖analysisContinuousMap (matrixCols G)‖ / gaussianSCPConst M N ε)
          (sqrtIntensityQuotientReal (matrixCols G))} := fun _ hG ↦
    isWorstCaseStable_sqrtIntensityQuotientReal_of_isStrongComplementProperty
      hM (gaussianSCPConst_pos hM hN ε) _ hG
  exact (measureReal_isStrongComplementProperty_stdGaussianMatrix_ge hM hN hε).trans
    (measureReal_mono hsub)

/-- Quantitative worst-case stability guarantee combining the random Gaussian SCP bound with the
Davidson–Szarek operator-norm tail and `randomStabilityCurveA`: for `1 ≤ M`, `2 * M < N`,
`0 < ε`, and `0 ≤ δ`, `sqrtIntensityQuotientReal (matrixCols G)` is worst-case stable with
constant `(1 + δ) * exp(ε / (N / M - 2)) * randomStabilityCurveA (N / M) M` with probability at
least `1 - exp(-ε * M) - exp(-(δ * (√N + √M))² / 2)`. -/
theorem measureReal_isWorstCaseStable_curveA_stdGaussianMatrix_ge
    {M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    1 - Real.exp (-ε * (M : ℝ)) -
        Real.exp (-(δ * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ))) ^ 2 / 2) ≤
      (TauCeti.Probability.stdGaussianMatrix M N).real
        {G | IsWorstCaseStable
          ((1 + δ) * Real.exp (ε / ((N : ℝ) / (M : ℝ) - 2)) *
            randomStabilityCurveA ((N : ℝ) / (M : ℝ)) M)
          (sqrtIntensityQuotientReal (matrixCols G))} := by
  let μ := TauCeti.Probability.stdGaussianMatrix M N
  let C : ℝ := (1 + δ) * Real.exp (ε / ((N : ℝ) / (M : ℝ) - 2)) *
    randomStabilityCurveA ((N : ℝ) / (M : ℝ)) M
  let E₁ := {G : Matrix (Fin M) (Fin N) ℝ |
    ¬ IsStrongComplementProperty (gaussianSCPConst M N ε) (matrixCols G)}
  let E₂ := {G : Matrix (Fin M) (Fin N) ℝ |
    (1 + δ) * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ)) < ‖analysisContinuousMap (matrixCols G)‖}
  have hsub_compl : {G : Matrix (Fin M) (Fin N) ℝ |
      ¬ IsWorstCaseStable C (sqrtIntensityQuotientReal (matrixCols G))} ⊆ E₁ ∪ E₂ := by
    intro G hG
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt, E₁, E₂] at hnot
    apply hG
    have hstab := isWorstCaseStable_sqrtIntensityQuotientReal_of_isStrongComplementProperty
      hM (gaussianSCPConst_pos hM hN ε) (matrixCols G) hnot.1
    have hC_le : 2 * ‖analysisContinuousMap (matrixCols G)‖ / gaussianSCPConst M N ε ≤ C := by
      have hpos := gaussianSCPConst_pos hM hN ε
      calc 2 * ‖analysisContinuousMap (matrixCols G)‖ / gaussianSCPConst M N ε
          ≤ 2 * ((1 + δ) * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ))) /
              gaussianSCPConst M N ε := by gcongr; exact hnot.2
        _ = (1 + δ) * (2 * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ)) / gaussianSCPConst M N ε) := by
              ring
        _ = C := by rw [two_mul_sqrt_add_div_gaussianSCPConst_eq hM hN ε]; dsimp [C]; ring
    exact isWorstCaseStable_mono hC_le hstab
  have hbad_le : μ.real (E₁ ∪ E₂) ≤ Real.exp (-ε * (M : ℝ)) +
      Real.exp (-(δ * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ))) ^ 2 / 2) :=
    (measureReal_union_le E₁ E₂).trans (add_le_add
      (measureReal_not_isStrongComplementProperty_stdGaussianMatrix_le hM hN hε)
      (measureReal_norm_analysisContinuousMap_matrixCols_gt_le hM (by omega : 1 ≤ N) hδ))
  have hE12_meas : MeasurableSet (E₁ ∪ E₂) := by
    refine (measurableSet_not_isStrongComplementProperty_matrixCols M N _).union ?_
    have hcont_op : Continuous fun G : Matrix (Fin M) (Fin N) ℝ ↦
        ‖analysisContinuousMap (matrixCols G)‖ := by
      simp_rw [norm_analysisContinuousMap_matrixCols_eq]
      let φ : Matrix (Fin N) (Fin M) ℝ →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
        (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
      have htr : Continuous (Matrix.transpose : Matrix (Fin M) (Fin N) ℝ →
          Matrix (Fin N) (Fin M) ℝ) :=
        continuous_matrix fun i j ↦ continuous_apply_apply j i
      exact (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)).comp htr
    exact measurableSet_lt measurable_const hcont_op.measurable
  have hcomp_eq : μ.real (E₁ ∪ E₂) + μ.real (E₁ ∪ E₂)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hE12_meas]; simp [Measure.real]
  have hsub_good :
      (E₁ ∪ E₂)ᶜ ⊆ {G | IsWorstCaseStable C (sqrtIntensityQuotientReal (matrixCols G))} :=
    fun G hG ↦ by by_contra hbad; exact hG (hsub_compl hbad)
  exact (show 1 - Real.exp (-ε * (M : ℝ)) -
      Real.exp (-(δ * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ))) ^ 2 / 2) ≤ μ.real (E₁ ∪ E₂)ᶜ by
    linarith).trans (measureReal_mono hsub_good)

/-- Asymptotic `b(R)` worst-case stability corollary for a standard Gaussian `M × N` ensemble
(`1 ≤ M`, `2 * M < N`, `0 < ε`, `0 ≤ δ`). -/
theorem measureReal_isWorstCaseStable_curveB_stdGaussianMatrix_ge
    {M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    1 - Real.exp (-ε * (M : ℝ)) -
        Real.exp (-(δ * (Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ))) ^ 2 / 2) ≤
      (TauCeti.Probability.stdGaussianMatrix M N).real
        {G | IsWorstCaseStable
          ((1 + δ) * Real.exp (ε / ((N : ℝ) / (M : ℝ) - 2)) *
            randomStabilityCurveB ((N : ℝ) / (M : ℝ)))
          (sqrtIntensityQuotientReal (matrixCols G))} := by
  have hR2 : 2 < (N : ℝ) / (M : ℝ) :=
    (lt_div_iff₀ (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast hN)
  have hC :
      (1 + δ) * Real.exp (ε / ((N : ℝ) / (M : ℝ) - 2)) *
          randomStabilityCurveA ((N : ℝ) / (M : ℝ)) M ≤
        (1 + δ) * Real.exp (ε / ((N : ℝ) / (M : ℝ) - 2)) *
          randomStabilityCurveB ((N : ℝ) / (M : ℝ)) := by
    have hAB := randomStabilityCurveA_le_randomStabilityCurveB hR2 hM
    gcongr
  exact (measureReal_isWorstCaseStable_curveA_stdGaussianMatrix_ge hM hN hε hδ).trans
    (measureReal_mono fun _ hG ↦ isWorstCaseStable_mono hC hG)

end StabilityCurves

end Papers.arxiv_1302_4618

end
