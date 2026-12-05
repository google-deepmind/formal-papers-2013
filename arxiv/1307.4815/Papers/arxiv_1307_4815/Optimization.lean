module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John
   D. Matyjas, Zhi Ding, "Linear Precoder Design for MIMO Interference Channels with
   Finite-Alphabet Signaling", arXiv:1307.4815 (v1), https://arxiv.org/abs/1307.4815, DOI:
   https://doi.org/10.1109/TCOMM.2013.072213.130132. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_1307_4815.RateGradient

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# KKT Necessary Optimality Conditions (Proposition 4) and Global Maximizer Existence

This module formalizes the finite-alphabet weighted sum-rate (WSR) nonlinear program, Linear
Independence Constraint Qualification (LICQ),
Karush–Kuhn–Tucker (KKT) necessary optimality conditions (**Proposition 4**,
`\label{eqn:nec_cod_1}`–`\label{eqn:nec_cod_4}`, Appendix F), compactness of the power feasible
set, and existence of global WSR maximizers from Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John D.
Matyjas, and Zhi Ding, *Linear Precoder Design for MIMO Interference Channels with Finite-Alphabet
Signaling*, `arXiv:1307.4815v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1307_4815.wsrNonlinearProgram`,
  `Papers.arxiv_1307_4815.wsrNonlinearProgram_isFeasible_iff`,
  `Papers.arxiv_1307_4815.wsrNonlinearProgram_feasibleSet`: canonical `NonlinearProgram`
  formulation maximizing `finiteWSR` subject to per-user power constraints.
- `Papers.arxiv_1307_4815.hasLICQ_wsrNonlinearProgram`: LICQ holds at every feasible point
  whenever `∀ j, 0 < P j`.
- `Papers.arxiv_1307_4815.isLocalMaxOn_finiteWSR_kkt`,
  `Papers.arxiv_1307_4815.isLocalMaxOn_finiteWSR_kkt_wirtinger`: **Proposition 4**, deriving
  all four KKT optimality conditions via `Optimization.NonlinearProgram`.
- `Papers.arxiv_1307_4815.isCompact_powerFeasibleSet`,
  `Papers.arxiv_1307_4815.exists_globalMax_finiteWSR`,
  `Papers.arxiv_1307_4815.exists_globalMax_finiteWSR_kkt`: compactness of `powerFeasibleSet P`
  and existence of a global WSR maximizer satisfying KKT conditions.

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section III-B–C (`\label{eqn:WSR_1}`–`\label{eqn:WSR_2}`,
  `\label{eqn:nec_cod_1}`–`\label{eqn:nec_cod_4}`) and Appendix F (`\label{sec:proof_nec_cod}`,
  `\label{eqn:cost_function}`–`\label{eqn:KKT_4}`).

## Formalization Notes

See `README.md#formalization-notes`: `\label{eqn:nec_cod_1}` misprints $\mathbf{H}_{ii}^H$ in
place of $\mathbf{H}_{ij}^H$; here `isLocalMaxOn_finiteWSR_kkt` uses `finiteWSRGrad`, which matches
the true conjugate Wirtinger derivative (`conjWirtingerDeriv_finiteWSR_single`).
-/

public section

open Filter MeasureTheory Real Matrix TauCeti Optimization
open scoped BigOperators Matrix ComplexOrder Topology ContDiff

namespace Papers.arxiv_1307_4815

section Proposition4KKT

open scoped Matrix.Norms.Elementwise

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Canonical nonlinear program formulating the finite-alphabet weighted sum-rate maximization
problem as minimizing `-finiteWSR ch fc μ · σSq`
subject to `0 ≤ P j - frobeniusNormSq (G j)`. -/
noncomputable def wsrNonlinearProgram (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq : ℝ) :
    NonlinearProgram (PrecoderProfile K Nt) Empty (Fin K) where
  obj := fun G ↦ -finiteWSR ch fc μ G σSq
  eqCon := Empty.elim
  ineqCon := fun j G ↦ P j - frobeniusNormSq (G j)

theorem wsrNonlinearProgram_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq : ℝ) :
    wsrNonlinearProgram ch fc μ P σSq =
      { obj := fun G ↦ -finiteWSR ch fc μ G σSq
        eqCon := Empty.elim
        ineqCon := fun j G ↦ P j - frobeniusNormSq (G j) } := by rfl

theorem wsrNonlinearProgram_isFeasible_iff (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq : ℝ) (G : PrecoderProfile K Nt) :
    (wsrNonlinearProgram ch fc μ P σSq).IsFeasible G ↔ IsPowerFeasible P G := by
  rw [NonlinearProgram.isFeasible_iff, wsrNonlinearProgram_def, isPowerFeasible_iff]
  simp [sub_nonneg]

@[simp]
theorem wsrNonlinearProgram_feasibleSet (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq : ℝ) :
    (wsrNonlinearProgram ch fc μ P σSq).feasibleSet = powerFeasibleSet P := by
  ext G
  rw [NonlinearProgram.mem_feasibleSet_iff, wsrNonlinearProgram_isFeasible_iff,
    mem_powerFeasibleSet_iff]

private theorem fderiv_wsrNonlinearProgram_ineqCon_apply (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq : ℝ) (j : Fin K)
    (G ΔG : PrecoderProfile K Nt) :
    fderiv ℝ ((wsrNonlinearProgram ch fc μ P σSq).ineqCon j) G ΔG =
      -(frobeniusGradCLM (Pi.single j (G j)) ΔG) := by
  rw [wsrNonlinearProgram_def]; dsimp only
  have h : HasFDerivAt (fun X : PrecoderProfile K Nt ↦ P j - frobeniusNormSq (X j))
      (-frobeniusGradCLM (Pi.single j (G j))) G :=
    ((hasFDerivAt_const (P j) G).sub (hasFDerivAt_frobeniusNormSq j G)).congr_fderiv
      (zero_sub _)
  rw [h.fderiv]; rfl

/-- Linear independence constraint qualification (LICQ) holds at every precoder profile of
`wsrNonlinearProgram` whenever all per-user power budgets are strictly positive
(`∀ j, 0 < P j`). -/
theorem hasLICQ_wsrNonlinearProgram (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq : ℝ) (hP : ∀ j : Fin K, 0 < P j) (G : PrecoderProfile K Nt) :
    (wsrNonlinearProgram ch fc μ P σSq).HasLICQ G := by
  rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  intro ν κ hzero hsum
  refine ⟨funext fun e ↦ e.elim, funext fun j₀ ↦ ?_⟩
  rw [Pi.zero_apply]
  by_cases hj₀ : j₀ ∈ (wsrNonlinearProgram ch fc μ P σSq).activeSet G
  · rw [Fintype.sum_empty, zero_add] at hsum
    have hev := congr_arg
      (fun L : PrecoderProfile K Nt →L[ℝ] ℝ ↦ L (Pi.single j₀ (G j₀))) hsum
    change (∑ j : Fin K, κ j • (fderiv ℝ ((wsrNonlinearProgram ch fc μ P σSq).ineqCon j) G :
        PrecoderProfile K Nt →L[ℝ] ℝ)) (Pi.single j₀ (G j₀)) =
      (0 : PrecoderProfile K Nt →L[ℝ] ℝ) (Pi.single j₀ (G j₀)) at hev
    simp only [zero_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      fderiv_wsrNonlinearProgram_ineqCon_apply, frobeniusGradCLM_eval_single] at hev
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h), Pi.single_eq_same,
      ← frobeniusNormSq_eq_re_trace_conjTranspose_mul] at hev
    have hactive : frobeniusNormSq (G j₀) = P j₀ := by
      rw [NonlinearProgram.mem_activeSet_iff, wsrNonlinearProgram_def] at hj₀
      dsimp only at hj₀; linarith
    have hpos : 0 < 2 * frobeniusNormSq (G j₀) := by linarith [hP j₀]
    nlinarith
  · exact hzero j₀ hj₀

/-- **Proposition 4** (`\label{prob:nec_cod}`, `\label{eqn:nec_cod_1}`--`\label{eqn:KKT_4}`):
every constrained local (in particular global) maximizer `G` of `finiteWSR ch fc μ · σSq` on
`powerFeasibleSet P` (with `0 < σSq` and `∀ j, 0 < P j`) admits multipliers `κ : Fin K → ℝ`
satisfying stationarity `(κ j : ℂ) • G j = finiteWSRGrad ch fc μ G σSq j`, complementary
slackness `κ j * (frobeniusNormSq (G j) - P j) = 0`, primal feasibility, and `0 ≤ κ j`. -/
theorem isLocalMaxOn_finiteWSR_kkt {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (hP : ∀ j : Fin K, 0 < P j)
    {G : PrecoderProfile K Nt} (hfeas : IsPowerFeasible P G)
    (hmax : IsLocalMaxOn (fun X ↦ finiteWSR ch fc μ X σSq) (powerFeasibleSet P) G) :
    ∃ κ : Fin K → ℝ,
      (∀ j : Fin K, (κ j : ℂ) • G j = finiteWSRGrad ch fc μ G σSq j) ∧
      (∀ j : Fin K, κ j * (frobeniusNormSq (G j) - P j) = 0) ∧
      (∀ j : Fin K, frobeniusNormSq (G j) ≤ P j) ∧
      (∀ j : Fin K, 0 ≤ κ j) := by
  let prog := wsrNonlinearProgram ch fc μ P σSq
  have hmin : IsLocalMinOn prog.obj prog.feasibleSet G := by
    rw [wsrNonlinearProgram_feasibleSet]; exact hmax.neg
  obtain ⟨_, κ, _, hdual, hcomp, hstat⟩ :=
    prog.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      ((wsrNonlinearProgram_isFeasible_iff ..).mpr hfeas) hmin
      (hasFDerivAt_finiteWSR hσ ch fc μ G).neg.differentiableAt (fun i ↦ i.elim)
      (fun j ↦ (contDiff_const.sub (contDiff_frobeniusNormSq j)).contDiffAt.of_le le_top)
      (hasLICQ_wsrNonlinearProgram ch fc μ P σSq hP G)
  refine ⟨κ, fun j ↦ ?_, fun j ↦ ?_, (isPowerFeasible_iff P G).mp hfeas, hdual⟩
  · have heqCLM : frobeniusGradCLM (fun k ↦ (κ k : ℂ) • G k) =
        frobeniusGradCLM (finiteWSRGrad ch fc μ G σSq) := by
      ext ΔG
      have h := congr_arg (fun L : PrecoderProfile K Nt →L[ℝ] ℝ ↦ L ΔG) hstat
      have hprog_deriv :
          HasFDerivAt prog.obj (-frobeniusGradCLM (finiteWSRGrad ch fc μ G σSq)) G :=
        (hasFDerivAt_finiteWSR hσ ch fc μ G).neg
      have hobj := congr_arg (fun L : PrecoderProfile K Nt →L[ℝ] ℝ ↦ L ΔG) hprog_deriv.fderiv
      simp only [neg_apply] at hobj
      have hineq : ∀ k : Fin K, fderiv ℝ (prog.ineqCon k) G ΔG =
          -(frobeniusGradCLM (Pi.single k (G k)) ΔG) :=
        fun k ↦ fderiv_wsrNonlinearProgram_ineqCon_apply ch fc μ P σSq k G ΔG
      rw [Fintype.sum_empty, sub_zero] at h
      change ((fderiv ℝ prog.obj G : PrecoderProfile K Nt →L[ℝ] ℝ) -
        ∑ j : Fin K, κ j • (fderiv ℝ (prog.ineqCon j) G : PrecoderProfile K Nt →L[ℝ] ℝ)) ΔG =
        (0 : PrecoderProfile K Nt →L[ℝ] ℝ) ΔG at h
      simp only [zero_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        smul_eq_mul, hobj, hineq] at h
      have hsingle : ∀ k : Fin K, frobeniusGradCLM (Pi.single k (G k)) ΔG =
          2 * ((G k)ᴴ * ΔG k).trace.re := fun k ↦ by
        classical
        rw [frobeniusGradCLM_apply, Fintype.sum_eq_single k fun j hj ↦ by simp [hj],
          Pi.single_eq_same]
      simp_rw [hsingle] at h
      have hsum_eq : ∑ k : Fin K, κ k * -(2 * ((G k)ᴴ * ΔG k).trace.re) =
          -(2 * ∑ k : Fin K, (((κ k : ℂ) • G k)ᴴ * ΔG k).trace.re) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show ((κ k : ℂ) • G k)ᴴ = (κ k : ℂ) • (G k)ᴴ by
            rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal],
          Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
      rw [hsum_eq] at h
      simp only [frobeniusGradCLM_apply] at h ⊢
      linarith
    exact congr_fun (frobeniusGradCLM_injective heqCLM) j
  · have hc := hcomp j
    dsimp [prog] at hc; rw [wsrNonlinearProgram_def] at hc; dsimp only at hc; linarith

/-- Wirtinger-derivative formulation of Proposition 4. -/
theorem isLocalMaxOn_finiteWSR_kkt_wirtinger {σSq : ℝ} (hσ : 0 < σSq)
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ)
    (hP : ∀ j : Fin K, 0 < P j) {G : PrecoderProfile K Nt} (hfeas : IsPowerFeasible P G)
    (hmax : IsLocalMaxOn (fun X ↦ finiteWSR ch fc μ X σSq) (powerFeasibleSet P) G) :
    ∃ κ : Fin K → ℝ,
      (∀ (j : Fin K) (r c : Fin (Nt j)), (κ j : ℂ) * G j r c =
        TauCeti.conjWirtingerDeriv
          (fun X : PrecoderProfile K Nt ↦ (finiteWSR ch fc μ X σSq : ℂ)) G
          (Pi.single j (Matrix.single r c 1))) ∧
      (∀ j : Fin K, κ j * (frobeniusNormSq (G j) - P j) = 0) ∧
      (∀ j : Fin K, frobeniusNormSq (G j) ≤ P j) ∧ (∀ j : Fin K, 0 ≤ κ j) := by
  obtain ⟨κ, hstat, hcomp, hprimal, hdual⟩ :=
    isLocalMaxOn_finiteWSR_kkt hσ ch fc μ P hP hfeas hmax
  refine ⟨κ, fun j r c ↦ ?_, hcomp, hprimal, hdual⟩
  rw [conjWirtingerDeriv_finiteWSR_single hσ ch fc μ G j r c]
  exact congr_arg (fun M ↦ M r c) (hstat j)

/-- Compactness of the transmit power feasible set `powerFeasibleSet P`. -/
theorem isCompact_powerFeasibleSet (Nt : Fin K → ℕ) (P : Fin K → ℝ) :
    IsCompact (powerFeasibleSet (Nt := Nt) P) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [show powerFeasibleSet (Nt := Nt) P =
        ⋂ j : Fin K, {G : PrecoderProfile K Nt | frobeniusNormSq (G j) ≤ P j} by
      ext G; simp [mem_powerFeasibleSet_iff, isPowerFeasible_iff]]
    exact isClosed_iInter fun j ↦
      isClosed_le (contDiff_frobeniusNormSq j).continuous continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨∑ j : Fin K, Real.sqrt (max (P j) 0), fun G hG ↦ ?_⟩
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).mpr
      fun j ↦ (Matrix.norm_le_iff (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).mpr
      fun r c ↦ ?_
    have hsq : ‖G j r c‖ ^ 2 ≤ max (P j) 0 := by
      have h1 : ‖G j r c‖ ^ 2 ≤ frobeniusNormSq (G j) := by
        rw [frobeniusNormSq_def]
        exact (Finset.single_le_sum (fun c' _ ↦ sq_nonneg ‖G j r c'‖) (Finset.mem_univ c)).trans
          (Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun c' _ ↦ sq_nonneg ‖G j r' c'‖)
            (Finset.mem_univ r))
      exact h1.trans (((isPowerFeasible_iff P G).mp (mem_powerFeasibleSet_iff.mp hG) j).trans
        (le_max_left _ _))
    have hle : ‖G j r c‖ ≤ Real.sqrt (max (P j) 0) :=
      calc ‖G j r c‖ = Real.sqrt (‖G j r c‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (max (P j) 0) := Real.sqrt_le_sqrt hsq
    exact hle.trans
      (Finset.single_le_sum (fun j' _ ↦ Real.sqrt_nonneg (max (P j') 0)) (Finset.mem_univ j))

/-- Existence of a global maximizer of `finiteWSR ch fc μ · σSq` over the compact power feasible
set `powerFeasibleSet P` when `σSq > 0` and all power budgets satisfy `0 ≤ P j`. -/
theorem exists_globalMax_finiteWSR {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (hP : ∀ j : Fin K, 0 ≤ P j) :
    ∃ G ∈ powerFeasibleSet P,
      IsMaxOn (fun X : PrecoderProfile K Nt ↦ finiteWSR ch fc μ X σSq) (powerFeasibleSet P) G :=
  (isCompact_powerFeasibleSet Nt P).exists_isMaxOn
    ⟨0, mem_powerFeasibleSet_iff.mpr
      ((isPowerFeasible_iff P 0).mpr fun j ↦ by simpa [frobeniusNormSq_zero] using hP j)⟩
    (contDiff_one_finiteWSR hσ ch fc μ).continuous.continuousOn

/-- Global maximizer existence paired with the KKT necessary optimality conditions of Proposition 4
when `0 < σSq` and `∀ j, 0 < P j`. -/
theorem exists_globalMax_finiteWSR_kkt {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (hP : ∀ j : Fin K, 0 < P j) :
    ∃ G ∈ powerFeasibleSet P,
      IsMaxOn (fun X : PrecoderProfile K Nt ↦ finiteWSR ch fc μ X σSq) (powerFeasibleSet P) G ∧
      ∃ κ : Fin K → ℝ,
        (∀ j : Fin K, (κ j : ℂ) • G j = finiteWSRGrad ch fc μ G σSq j) ∧
        (∀ j : Fin K, κ j * (frobeniusNormSq (G j) - P j) = 0) ∧
        (∀ j : Fin K, frobeniusNormSq (G j) ≤ P j) ∧
        (∀ j : Fin K, 0 ≤ κ j) := by
  obtain ⟨G, hGmem, hGmax⟩ := exists_globalMax_finiteWSR hσ ch fc μ P fun j ↦ (hP j).le
  refine ⟨G, hGmem, hGmax, isLocalMaxOn_finiteWSR_kkt hσ ch fc μ P hP
    (mem_powerFeasibleSet_iff.mp hGmem) hGmax.isLocalMaxOn⟩

end Proposition4KKT

end Papers.arxiv_1307_4815
