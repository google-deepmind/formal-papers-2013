module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. C. Mota, "Communication-Efficient
   Algorithms For Distributed Optimization", arXiv:1312.0263 (v1), https://arxiv.org/abs/1312.0263.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.HanYuanAdmm
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_1312_0263.GraphSetup

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Multi-Block ADMM Convergence and Global-Class D-ADMM (`arXiv:1312.0263v1`)

Formalization of Chapter 2 Theorem 2.1 (multi-block ADMM convergence) and Chapter 3 (global-class
D-ADMM formulation, node decoupling, self-coordination DAG, and Theorem 3.6 convergence) of
João F. C. Mota's *Communication-Efficient Algorithms For Distributed Optimization*
(`arXiv:1312.0263v1`), proved under standard Lean axioms.

## Main declarations

- **Ch. 2 (`Teo:RelatedWorkConvergenceADMM`)**: `multiBlockAdmm_convergence_two`,
  `multiBlockAdmm_convergence_strongConvex`, `multiBlockAdmm_convergence`,
  `teo21_dualAttainment_counterexample`.
- **Ch. 3 global problem & color blocks (`Eq:GlobalProblem`–`Matrix`)**: `globalObj`,
  `IsGlobalMin`, `IsGlobalEdgeConsensus`, `isGlobalEdgeConsensus_iff_exists_const`,
  `isMinOn_globalEdgeReform_iff_isGlobalMin`, `GlobalColorBlock`, `GlobalEdgeSpace`,
  `globalColorPackEquiv`, `globalBlockObj`, `multiBlockObj_globalBlockObj`, `globalBlockLinMap`,
  `sum_globalBlockLinMap_apply`, `isMultiBlockFeasible_globalBlockLinMap_iff`,
  `globalBlockLinMap_adjoint_apply`, `inner_globalBlockLinMap`, `norm_sq_globalBlockLinMap`,
  `globalBlockLinMap_injective`, `norm_globalBlockLinMap_sq_le`, `norm_globalBlockLinMap_sq_eq`.
- **D-ADMM & DAG (`Alg:GlobalClass`, `Fig:SelfCoordination`)**: `dadmmNeighborAvg`, `dadmmXUpdate`,
  `dadmmGammaUpdate`, `dadmmAggregateDual`, `dadmmAggregateDual_eq_adjoint`,
  `dadmmAggregateDual_eq_sub_neighbors`, `dadmmAggregateDual_dualUpdate`, `IsDadmmSeqFrom`,
  `IsDadmmSeq`, `dadmmSweep`, `dadmmStep`, `dadmmIter`, `isDadmmSeq_dadmmIter`,
  `isMultiBlockSubMin_globalBlock_iff`, `isDadmmSeqFrom_iff_isMultiBlockAdmmSeq`,
  `isDadmmSeq_iff_isMultiBlockAdmmSeq`, `colorDirectedGraph`, `colorDirectedGraph_acyclic`,
  `colorDirectedGraph_no_cycle`, `neighborFinset_partition_colorDirectedGraph`,
  `dadmmNeighborAvg_const`.
- **KKT bridge, Thm. 3.6 (`Teo:GlobalConvergence`), counterexample, and witnesses**: `IsGlobalKKT`,
  `isGlobalMin_of_isGlobalKKT`, `exists_edgeDual_of_sum_eq_zero`,
  `exists_multiBlockKKT_of_isGlobalKKT`, `globalBlockObj_isStrongConvexEReal_inf`,
  `globalBlockObj_strongConvex_sum_counterexample`, `dadmm_global_convergence_strongConvex`,
  `dadmm_global_convergence`, `dadmm_bipartite_path3_witness`, `dadmm_threeColor_graph4_witness`.

## Source correspondence and formalization notes (`arXiv:1312.0263v1`)

- `02-MainMatter/relatedWork.tex` (Theorem 2.1, Eq. (2.27)): primal solvability alone does not
  yield dual attainment or a KKT point (`teo21_dualAttainment_counterexample`);
  `multiBlockAdmm_convergence` adds `∃ lam₀, Optimization.IsMultiBlockKKT f A b xStar lam₀`.
- `02-MainMatter/globalClass.tex` (Algorithm 3, Figure 3.2, Theorem 3.6, Eq. (3.55)): the
  separable color-block sum `∑_{p ∈ C_c} f_p(x_p)` has strong-convexity modulus `min_{p ∈ C_c} μ_p`
  rather than `∑_{p ∈ C_c} μ_p` (`globalBlockObj_strongConvex_sum_counterexample` on `P_3` and a
  4-node 3-colored graph); `dadmm_global_convergence` proves the sharp condition
  `3 * (C - 1) * ρ * max_{p ∈ C_c} D_p < 2 * min_{p ∈ C_c} μ_p` together with the inherited
  `IsGlobalKKT` qualification and `2 ≤ Fintype.card V` in both parts (a) and (b).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_1312_0263
open Filter SimpleGraph Topology
open scoped BigOperators InnerProductSpace Matrix NNReal RealInnerProductSpace

/-! ### Private Algebraic and Extended-Real Helpers -/
section PrivateHelpers
private lemma coe_finset_sum_ereal {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ i ∈ s, (g i : EReal)) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]
private lemma sum_ne_bot_of_forall {α : Type*} (s : Finset α) {g : α → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  exact Finset.induction_on s (by simp) (fun a s ha ih h ↦ by
    rw [Finset.sum_insert ha]; exact EReal.add_ne_bot_iff.mpr
      ⟨h a (Finset.mem_insert_self a s), ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩) hg
private lemma sum_ne_top_of_forall {α : Type*} (s : Finset α) {g : α → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊤) : ∑ i ∈ s, g i ≠ ⊤ := by
  classical
  exact Finset.induction_on s (by simp) (fun a s ha ih h ↦ by
    rw [Finset.sum_insert ha]; exact EReal.add_ne_top (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))) hg
private lemma sum_eq_top_of_mem {α : Type*} (s : Finset α) {g : α → EReal} {a : α}
    (ha : a ∈ s) (hbot : ∀ i ∈ s, g i ≠ ⊥) (htop : g a = ⊤) : ∑ i ∈ s, g i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s g ha, htop, EReal.top_add_of_ne_bot]
  exact sum_ne_bot_of_forall _ fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi)
private lemma toReal_sum_ereal {α : Type*} (s : Finset α) {g : α → EReal}
    (hbot : ∀ i ∈ s, g i ≠ ⊥) (htop : ∀ i ∈ s, g i ≠ ⊤) :
    (∑ i ∈ s, g i).toReal = ∑ i ∈ s, (g i).toReal := by
  rw [show ∑ i ∈ s, g i = ((∑ i ∈ s, (g i).toReal : ℝ) : EReal) by
    rw [← coe_finset_sum_ereal]
    exact Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (htop i hi) (hbot i hi)).symm,
    EReal.toReal_coe]
private lemma real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]
private lemma sum_univ_eq_single {α β : Type*} [Fintype α] [AddCommMonoid β] (a : α) (f : α → β)
    (h : ∀ b, b ≠ a → f b = 0) : ∑ b : α, f b = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (fun ha ↦ absurd (Finset.mem_univ a) ha)
private lemma convex_epigraph_of_strongConvex_nonneg {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {μ : ℝ} (hμ : 0 ≤ μ) {φ : H → EReal}
    (hstrong : TauCeti.IsStrongConvexEReal μ φ) : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hpt : φ p.1 ≠ ⊤ := fun ht ↦ by simp [ht] at hp
  have hqt : φ q.1 ≠ ⊤ := fun ht ↦ by simp [ht] at hq
  rw [← EReal.coe_toReal hpt (hstrong.1 p.1), EReal.coe_le_coe_iff] at hp
  rw [← EReal.coe_toReal hqt (hstrong.1 q.1), EReal.coe_le_coe_iff] at hq
  have hsc := hstrong.2.2 hpt hqt ha hb hab; simp only [smul_eq_mul] at hsc
  rw [← EReal.coe_toReal (hstrong.2.1 hpt hqt ha hb hab) (hstrong.1 _), EReal.coe_le_coe_iff]
  nlinarith [show 0 ≤ μ / 2 * a * b * ‖p.1 - q.1‖ ^ 2 by positivity]
private lemma sum_color_fiberwise {V β : Type*} [Fintype V] [AddCommMonoid β] {C : ℕ}
    {G : SimpleGraph V} (col : G.Coloring (Fin C)) (g : V → β) :
    (∑ c : Fin C, ∑ p : colorClass col c, g p.1) = ∑ p : V, g p := by
  classical
  simp_rw [show ∀ c : Fin C, (∑ p : colorClass col c, g p.1) =
    ∑ p ∈ Finset.univ.filter (fun p : V ↦ col p = c), g p from fun c ↦ by
      rw [← colorClass_def, ← Finset.sum_coe_sort (colorClass col c) g]]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
private lemma sum_incidence_edge {V β : Type*} [Fintype V] [LinearOrder V] [AddCommGroup β]
    [Module ℝ β] (G : SimpleGraph V) (e : OrientedEdge G) (g : V → β) :
    (∑ p : V, incidenceMatrix G p e • g p) = g e.1.1 - g e.1.2 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.1.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨e.ne.symm, Finset.mem_univ e.1.2⟩),
    Finset.sum_eq_zero fun p hp ↦ by
      rw [incidenceMatrix_apply_of_ne G
        (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Finset.mem_erase.mp hp).1, zero_smul],
    add_zero, incidenceMatrix_apply_fst, incidenceMatrix_apply_snd, one_smul, neg_one_smul,
    sub_eq_add_neg]
end PrivateHelpers
/-! ### 1. Chapter 2 Theorem 2.1: Multi-Block ADMM Convergence and Counterexample -/
section Chapter2MultiBlockAdmm
/-- **2-block ADMM convergence (Chapter 2, Case (a))**. -/
theorem multiBlockAdmm_convergence_two {E : Fin 2 → Type*} {F : Type*}
    [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)]
    [∀ c, FiniteDimensional ℝ (E c)] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ∀ c : Fin 2, E c → EReal} {A : ∀ c : Fin 2, E c →L[ℝ] F}
    {b : F} {ρ : ℝ} (hprop : ∀ c, TauCeti.IsProper (f c))
    (hconv : ∀ c, Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2})
    (hlsc : ∀ c, LowerSemicontinuous (f c)) (hinj : ∀ c, Function.Injective (A c)) (hρ : 0 < ρ)
    {xStar : ∀ c : Fin 2, E c} (hkkt : ∃ lam₀ : F, Optimization.IsMultiBlockKKT f A b xStar lam₀)
    {x : ℕ → ∀ c : Fin 2, E c} {lam : ℕ → F}
    (hseq : Optimization.IsMultiBlockAdmmSeq f A b ρ x lam) :
    ∃ xLim : ∀ c : Fin 2, E c, ∃ lamStar : F,
      Optimization.IsMultiBlockKKT f A b xLim lamStar ∧ Optimization.IsMultiBlockMin f A b xLim ∧
      Optimization.IsMultiBlockDualMin f A b lamStar ∧
      Tendsto x atTop (𝓝 xLim) ∧ Tendsto lam atTop (𝓝 lamStar) :=
  let ⟨lam₀, hkkt₀⟩ := hkkt
  Optimization.tendsto_of_isMultiBlockAdmmSeq_two hprop hconv hlsc hinj hρ ⟨xStar, lam₀, hkkt₀⟩ hseq
/-- **Strongly convex multi-block ADMM convergence (Chapter 2, Case (b))**. -/
theorem multiBlockAdmm_convergence_strongConvex {C : ℕ} {E : Fin C → Type*} {F : Type*}
    [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)] [∀ c, CompleteSpace (E c)]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ} {μ : Fin C → ℝ}
    (hC : 2 ≤ C) (hprop : ∀ c, TauCeti.IsProper (f c)) (hlsc : ∀ c, LowerSemicontinuous (f c))
    (hμ : ∀ c, 0 < μ c) (hstrong : ∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) (hρ : 0 < ρ)
    (hbound : ∀ c : Fin C, A c ≠ 0 → ρ < 2 * μ c / (3 * ((C : ℝ) - 1) * ‖A c‖ ^ 2))
    {xStar : ∀ c : Fin C, E c} (hkkt : ∃ lam₀ : F, Optimization.IsMultiBlockKKT f A b xStar lam₀)
    {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F}
    (hseq : Optimization.IsMultiBlockAdmmSeq f A b ρ x lam) :
    ∃ lamStar : F, Optimization.IsMultiBlockKKT f A b xStar lamStar ∧
      Optimization.IsMultiBlockMin f A b xStar ∧ Optimization.IsMultiBlockDualMin f A b lamStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar) :=
  Optimization.tendsto_of_isMultiBlockAdmmSeq_hanYuan_div hC hprop hlsc hμ hstrong hρ hbound
    hkkt hseq
/-- **Unified Multi-Block ADMM Global Convergence** (`Teo:RelatedWorkConvergenceADMM`). -/
theorem multiBlockAdmm_convergence {C : ℕ} {E : Fin C → Type*} {F : Type*}
    [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)]
    [∀ c, FiniteDimensional ℝ (E c)] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F}
    {b : F} {ρ : ℝ} (hC : 2 ≤ C) (hprop : ∀ c, TauCeti.IsProper (f c))
    (hconv : ∀ c, Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2})
    (hlsc : ∀ c, LowerSemicontinuous (f c)) (hρ : 0 < ρ)
    {xStar : ∀ c : Fin C, E c} (hkkt : ∃ lam₀ : F, Optimization.IsMultiBlockKKT f A b xStar lam₀)
    (hcase : (C = 2 ∧ ∀ c, Function.Injective (A c)) ∨
      ∃ μ : Fin C → ℝ, (∀ c, 0 < μ c) ∧ (∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) ∧
        ∀ c : Fin C, A c ≠ 0 → ρ < 2 * μ c / (3 * ((C : ℝ) - 1) * ‖A c‖ ^ 2))
    {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F}
    (hseq : Optimization.IsMultiBlockAdmmSeq f A b ρ x lam) :
    ∃ xLim : ∀ c : Fin C, E c, ∃ lamStar : F,
      Optimization.IsMultiBlockKKT f A b xLim lamStar ∧ Optimization.IsMultiBlockMin f A b xLim ∧
      Optimization.IsMultiBlockDualMin f A b lamStar ∧
      Tendsto x atTop (𝓝 xLim) ∧ Tendsto lam atTop (𝓝 lamStar) := by
  rcases hcase with ⟨rfl, hinj⟩ | ⟨μ, hμ, hstrong, hbound⟩
  · exact multiBlockAdmm_convergence_two hprop hconv hlsc hinj hρ hkkt hseq
  · exact let ⟨lamStar, h⟩ :=
      multiBlockAdmm_convergence_strongConvex hC hprop hlsc hμ hstrong hρ hbound hkkt hseq
      ⟨xStar, lamStar, h⟩
private lemma lsc_ite_closed_coe {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : IsClosed s)
    {g : ℝ → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun u : ℝ ↦ if u ∈ s then ((g u : ℝ) : EReal) else ⊤) := fun u r hr ↦ by
  by_cases hu : u ∈ s
  · simp only [hu, ↓reduceIte] at hr
    filter_upwards [(continuous_coe_real_ereal.comp hg).continuousAt.eventually (Ioi_mem_nhds hr)]
      with z hz
    by_cases hzs : z ∈ s <;> simp only [hzs, ↓reduceIte]
    · simpa only [Function.comp_apply] using hz
    · exact lt_of_lt_of_le hr le_top
  · simp only [hu, ↓reduceIte] at hr
    filter_upwards [hs.isOpen_compl.mem_nhds hu] with z hz
    simp only [show z ∉ s from hz, ↓reduceIte]; exact hr
private lemma sqrt_beats_linear_quad (lam : ℝ) :
    ∃ u : ℝ, 0 < u ∧ 0 < u * (-lam) - (-√u + u ^ 2 / 2) := by
  let s : ℝ := min 1 (1 / (2 * (|lam| + 1)))
  have hs_pos : 0 < s := lt_min zero_lt_one (by positivity)
  have hs_le1 : s ≤ 1 := min_le_left _ _
  refine ⟨s ^ 2, sq_pos_of_pos hs_pos, ?_⟩; rw [Real.sqrt_sq hs_pos.le]
  have h1 : (|lam| + 1 / 2) * s ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [abs_nonneg lam])
  have h2 : s ^ 2 * lam ≤ |lam| * s ^ 2 := by
    rw [mul_comm (s ^ 2)]; exact mul_le_mul_of_nonneg_right (le_abs_self lam) (sq_nonneg s)
  have hsq1 : s ^ 2 ≤ 1 := by nlinarith
  have h4 : (s ^ 2) ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  nlinarith [sq_nonneg s]
/-- **Counterexample for Chapter 2 Theorem 2.1**: on `Fin 2` with `E _ = F = ℝ`, `b = 0`,
injective `A 0 = id`, `A 1 = -id`, and proper closed `1`-strongly convex `f 0 u = -√u + u^2 / 2`
(`u ≥ 0`, else `⊤`) and `f 1 u = u^2 / 2` (`u ≤ 0`, else `⊤`), the problem satisfies every explicit
hypothesis of Cases (a) and (b) and attains its primal minimum at `0`, yet admits neither a KKT
multiplier nor a dual minimizer. -/
theorem teo21_dualAttainment_counterexample :
    ∃ (f : ∀ _ : Fin 2, ℝ → EReal) (A : ∀ _ : Fin 2, ℝ →L[ℝ] ℝ) (xStar : ∀ _ : Fin 2, ℝ),
      (∀ c, TauCeti.IsProper (f c)) ∧ (∀ c, Convex ℝ {p : ℝ × ℝ | f c p.1 ≤ p.2}) ∧
      (∀ c, LowerSemicontinuous (f c)) ∧ (∀ c, TauCeti.IsStrongConvexEReal (1 : ℝ) (f c)) ∧
      (∀ c, Function.Injective (A c)) ∧ Optimization.IsMultiBlockMin f A 0 xStar ∧
      (∀ lam : ℝ, ¬ Optimization.IsMultiBlockKKT f A 0 xStar lam) ∧
      (∀ lam : ℝ, ¬ Optimization.IsMultiBlockDualMin f A 0 lam) := by
  let g0 : ℝ → EReal := fun u ↦ if 0 ≤ u then ((-√u + u ^ 2 / 2 : ℝ) : EReal) else ⊤
  let g1 : ℝ → EReal := fun u ↦ if u ≤ 0 then ((u ^ 2 / 2 : ℝ) : EReal) else ⊤
  let f : ∀ _ : Fin 2, ℝ → EReal := fun c ↦ if c = 0 then g0 else g1
  let A : ∀ _ : Fin 2, ℝ →L[ℝ] ℝ :=
    fun c ↦ if c = 0 then ContinuousLinearMap.id ℝ ℝ else -ContinuousLinearMap.id ℝ ℝ
  have hqid : ∀ x y a b : ℝ, a + b = 1 → (a * x + b * y) ^ 2 / 2 =
      a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - 1 / 2 * a * b * (x - y) ^ 2 := fun x y a b hab ↦ by
    rw [show b = 1 - a by linarith]; ring
  have hg0_sc : TauCeti.IsStrongConvexEReal (1 : ℝ) g0 := by
    refine ⟨fun u ↦ by dsimp only [g0]; split_ifs <;> simp, ?_⟩
    rw [show {u : ℝ | g0 u ≠ ⊤} = Set.Ici (0 : ℝ) by ext u; by_cases hu : 0 ≤ u <;> simp [g0, hu]]
    refine ⟨convex_Ici 0, fun x (hx0 : 0 ≤ x) y (hy0 : 0 ≤ y) a b ha hb hab ↦ ?_⟩
    have hab0 : 0 ≤ a * x + b * y := by positivity
    simp only [g0, smul_eq_mul, hx0, hy0, hab0, ↓reduceIte, EReal.toReal_coe, Real.norm_eq_abs,
      sq_abs]
    have hsqrt : a * √x + b * √y ≤ √(a * x + b * y) := (Real.le_sqrt (by positivity) hab0).mpr <|
      by have hd : a * x + b * y - (a * √x + b * √y) ^ 2 = a * b * (√x - √y) ^ 2 := by
          rw [show a * x = a * (√x) ^ 2 by rw [Real.sq_sqrt hx0],
            show b * y = b * (√y) ^ 2 by rw [Real.sq_sqrt hy0], show b = 1 - a by linarith]; ring
         linarith [show 0 ≤ a * b * (√x - √y) ^ 2 by positivity]
    linarith [hqid x y a b hab]
  have hg1_sc : TauCeti.IsStrongConvexEReal (1 : ℝ) g1 := by
    refine ⟨fun u ↦ by dsimp only [g1]; split_ifs <;> simp, ?_⟩
    rw [show {u : ℝ | g1 u ≠ ⊤} = Set.Iic (0 : ℝ) by ext u; by_cases hu : u ≤ 0 <;> simp [g1, hu]]
    refine ⟨convex_Iic 0, fun x (hx0 : x ≤ 0) y (hy0 : y ≤ 0) a b ha hb hab ↦ ?_⟩
    have hab0 : a * x + b * y ≤ 0 := by nlinarith
    simp only [g1, smul_eq_mul, hx0, hy0, hab0, ↓reduceIte, EReal.toReal_coe, Real.norm_eq_abs,
      sq_abs]; linarith [hqid x y a b hab]
  have hstrong : ∀ c : Fin 2, TauCeti.IsStrongConvexEReal (1 : ℝ) (f c) := fun c ↦ by
    fin_cases c <;> simpa [f] using ‹_›
  have hprop : ∀ c : Fin 2, TauCeti.IsProper (f c) := fun c ↦
    TauCeti.isProper_iff.mpr ⟨(hstrong c).1, 0, by fin_cases c <;> simp [f, g0, g1]⟩
  have hadj : ∀ lam : ℝ, -(A 0).adjoint lam = -lam ∧ -(A 1).adjoint lam = lam := fun _ ↦ by
    simp [A, map_neg, ContinuousLinearMap.adjoint_id]
  have hconj1_nn : ∀ lam : ℝ, ((0 : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ ℝ) g1 lam := fun lam ↦ by
    simpa [g1, innerₗ_apply_apply] using TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g1 0 lam
  have hdual_eval : ∀ lam : ℝ, Optimization.multiBlockDualObj f A 0 lam =
      TauCeti.fenchelConjugate (innerₗ ℝ) g0 (-lam) +
        TauCeti.fenchelConjugate (innerₗ ℝ) g1 lam := fun lam ↦ by
    rw [Optimization.multiBlockDualObj_def, Fin.sum_univ_two, (hadj lam).1, (hadj lam).2]; simp [f]
  have hdual_ub : ∀ lam : ℝ, 0 < lam →
      Optimization.multiBlockDualObj f A 0 lam ≤ ((1 / (4 * lam) : ℝ) : EReal) := fun lam hlam ↦ by
    have h1 : TauCeti.fenchelConjugate (innerₗ ℝ) g1 lam = 0 :=
      le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ by
        by_cases hu : u ≤ 0
        · rw [innerₗ_apply_apply, real_inner_eq_mul]; dsimp only [g1]
          rw [ite_eq_left hu, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hu hlam.le, sq_nonneg u]
        · dsimp only [g1]; rw [ite_eq_right hu]; simp) (hconj1_nn lam)
    rw [hdual_eval, h1, add_zero]; refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_
    by_cases hu : 0 ≤ u
    · rw [innerₗ_apply_apply, real_inner_eq_mul]; dsimp only [g0]
      rw [ite_eq_left hu, ← EReal.coe_sub, EReal.coe_le_coe_iff]; set s : ℝ := √u
      have hsq : 4 * lam * (u * (-lam) + s) = 1 - (2 * lam * s - 1) ^ 2 := by
        rw [show u = s ^ 2 from (Real.sq_sqrt hu).symm]; ring
      exact (le_div_iff₀ (by positivity)).mpr
        (by nlinarith [sq_nonneg (2 * lam * s - 1), show 0 ≤ 4 * lam * (u ^ 2 / 2) by positivity])
    · dsimp only [g0]; rw [ite_eq_right hu]; simp
  refine ⟨f, A, fun _ ↦ 0, hprop,
    fun c ↦ convex_epigraph_of_strongConvex_nonneg zero_le_one (hstrong c), fun c ↦ by
      fin_cases c
      · exact lsc_ite_closed_coe isClosed_Ici (g := fun u : ℝ ↦ -√u + u ^ 2 / 2) (by fun_prop)
      · exact lsc_ite_closed_coe isClosed_Iic (g := fun u : ℝ ↦ u ^ 2 / 2) (by fun_prop),
    hstrong, fun c ↦ by fin_cases c; · exact Function.injective_id
                        · exact fun _ _ h ↦ neg_inj.mp h, ?_, ?_, ?_⟩
  · exact ⟨by rw [Optimization.isMultiBlockFeasible_iff, Fin.sum_univ_two]; simp [A], fun y hy ↦ by
      rw [Optimization.isMultiBlockFeasible_iff, Fin.sum_univ_two] at hy
      simp only [A, Fin.isValue, ↓reduceIte, one_ne_zero, ContinuousLinearMap.id_apply,
        neg_apply] at hy
      have hy_eq : y 0 = y 1 := by linarith
      rw [Optimization.multiBlockObj_def, Optimization.multiBlockObj_def, Fin.sum_univ_two,
        Fin.sum_univ_two, show f 0 0 + f 1 0 = 0 by simp [f, g0, g1]]
      rcases lt_trichotomy (y 0) 0 with hlt | h0 | hgt
      · rw [show f 0 (y 0) = ⊤ by simp [f, g0, not_le.mpr hlt],
          EReal.top_add_of_ne_bot ((hprop 1).ne_bot _)]; exact le_top
      · simp [f, g0, g1, h0, ← hy_eq]
      · rw [show f 1 (y 1) = ⊤ by simp [f, g1, not_le.mpr (hy_eq ▸ hgt)],
          EReal.add_top_of_ne_bot ((hprop 0).ne_bot _)]; exact le_top⟩
  · intro lam hkkt; obtain ⟨u, hu_pos, hu_lt⟩ := sqrt_beats_linear_quad lam
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) ((hadj lam).1 ▸ hkkt.2 0) u
    rw [innerₗ_apply_apply, real_inner_eq_mul] at hsub
    simp only [f, g0, ↓reduceIte, le_refl, Real.sqrt_zero, neg_zero, zero_pow two_ne_zero,
      zero_div, add_zero, EReal.coe_zero, zero_add, sub_zero, hu_pos.le,
      EReal.coe_le_coe_iff] at hsub; linarith
  · intro lam hdual
    have hpos : ((0 : ℝ) : EReal) < Optimization.multiBlockDualObj f A 0 lam := by
      rw [hdual_eval]; obtain ⟨u, hu_pos, hu_lt⟩ := sqrt_beats_linear_quad lam
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g0 u (-lam)
      rw [innerₗ_apply_apply, real_inner_eq_mul,
        show g0 u = ((-√u + u ^ 2 / 2 : ℝ) : EReal) by simp [g0, hu_pos.le], ← EReal.coe_sub] at hle
      exact lt_of_lt_of_le (by simpa using lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hu_lt) hle)
        (add_le_add le_rfl (hconj1_nn lam))
    rcases eq_or_ne (Optimization.multiBlockDualObj f A 0 lam) ⊤ with htop | hnt
    · exact EReal.coe_ne_top _ (top_le_iff.mp ((htop ▸ hdual 1).trans (hdual_ub 1 one_pos)))
    · have hnb := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hpos.le
      set v : ℝ := (Optimization.multiBlockDualObj f A 0 lam).toReal
      have hv_pos : 0 < v := by rwa [← EReal.coe_toReal hnt hnb, EReal.coe_lt_coe_iff] at hpos
      have hle := ((EReal.coe_toReal hnt hnb).trans_le (hdual (1 / (2 * v)))).trans
        (hdual_ub (1 / (2 * v)) (by positivity))
      rw [EReal.coe_le_coe_iff, show 1 / (4 * (1 / (2 * v))) = v / 2 by
        field_simp [hv_pos.ne']; ring] at hle; linarith
end Chapter2MultiBlockAdmm

/-! ### 2. Chapter 3.1 & 3.3: Global Problem, Edge Consensus, and Color-Block Operators -/
section GlobalProblemAndEdgeReform
variable {V H : Type*}
/-- Global optimization objective `∑ p : V, f p x` (`Eq:GlobalProblem`). -/
def globalObj [Fintype V] (f : V → H → EReal) (x : H) : EReal := ∑ p : V, f p x
lemma globalObj_def [Fintype V] (f : V → H → EReal) (x : H) : globalObj f x = ∑ p : V, f p x := rfl
/-- Global optimality predicate for `globalObj f` (`Eq:GlobalProblem`). -/
def IsGlobalMin [Fintype V] (f : V → H → EReal) (xStar : H) : Prop :=
  ∀ x : H, globalObj f xStar ≤ globalObj f x
@[simp, grind =] lemma isGlobalMin_iff [Fintype V] {f : V → H → EReal} {xStar : H} :
    IsGlobalMin f xStar ↔ ∀ x : H, globalObj f xStar ≤ globalObj f x := Iff.rfl
/-- Edge-consensus constraint `x i = x j` across every edge (`Eq:GlobalEdgeBasedReformulation`). -/
def IsGlobalEdgeConsensus (G : SimpleGraph V) (x : V → H) : Prop :=
  ∀ i j : V, G.Adj i j → x i = x j
@[simp, grind =] lemma isGlobalEdgeConsensus_iff {G : SimpleGraph V} {x : V → H} :
    IsGlobalEdgeConsensus G x ↔ ∀ i j : V, G.Adj i j → x i = x j := Iff.rfl
/-- On a connected nonempty graph `G`, `IsGlobalEdgeConsensus G x` holds iff `x` is constant. -/
theorem isGlobalEdgeConsensus_iff_exists_const {G : SimpleGraph V} (hG : G.Connected)
    [Nonempty V] {x : V → H} : IsGlobalEdgeConsensus G x ↔ ∃ z : H, ∀ p : V, x p = z := by
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ i j _ ↦ by rw [hz i, hz j]⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›; refine ⟨x v₀, fun p ↦ ?_⟩; obtain ⟨w⟩ := hG p v₀
  induction w with | nil => rfl | cons hadj _ ih => exact (hx _ _ hadj).trans ih
/-- Minimizing `∑ p, f p (x p)` under `IsGlobalEdgeConsensus G x` equals `IsGlobalMin f`. -/
theorem isMinOn_globalEdgeReform_iff_isGlobalMin [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    [Nonempty V] {f : V → H → EReal} {xStar : H} :
    IsMinOn (fun x : V → H ↦ ∑ p : V, f p (x p)) {x | IsGlobalEdgeConsensus G x}
        (fun _ ↦ xStar) ↔ IsGlobalMin f xStar := by
  refine ⟨fun h z ↦ h (show IsGlobalEdgeConsensus G (fun _ ↦ z) from fun _ _ _ ↦ rfl), ?_⟩
  intro h y hy; obtain ⟨z, hz⟩ := (isGlobalEdgeConsensus_iff_exists_const hG).mp hy
  change globalObj f xStar ≤ ∑ p : V, f p (y p)
  rw [show (∑ p : V, f p (y p)) = globalObj f z from Finset.sum_congr rfl fun p _ ↦ by rw [hz p]]
  exact h z
end GlobalProblemAndEdgeReform
section ColorPartitionOperators
variable {V H : Type*} {C : ℕ}
/-- Color-`c` Hilbert block space `PiLp 2 (fun _ : colorClass col c ↦ H)`. -/
abbrev GlobalColorBlock [Fintype V] {G : SimpleGraph V} (col : G.Coloring (Fin C))
    (H : Type*) (c : Fin C) : Type _ := PiLp 2 (fun _ : colorClass col c ↦ H)
/-- Edge Hilbert space `PiLp 2 (fun _ : OrientedEdge G ↦ H)`. -/
abbrev GlobalEdgeSpace [LinearOrder V] (G : SimpleGraph V) (H : Type*) : Type _ :=
  PiLp 2 (fun _ : OrientedEdge G ↦ H)
/-- Bijection packing `x : V → H` into its color-partitioned blocks. -/
def globalColorPackEquiv [Fintype V] {G : SimpleGraph V} (col : G.Coloring (Fin C)) :
    (V → H) ≃ ∀ c : Fin C, GlobalColorBlock col H c where
  toFun x c := WithLp.toLp 2 (fun p : colorClass col c ↦ x p.1)
  invFun y p := y (col p) ⟨p, mem_colorClass.mpr rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext c; apply PiLp.ext; rintro ⟨p, hp⟩; obtain rfl : col p = c := mem_colorClass.mp hp; rfl
lemma globalColorPackEquiv_apply [Fintype V] {G : SimpleGraph V} (col : G.Coloring (Fin C))
    (x : V → H) (c : Fin C) (p : colorClass col c) : globalColorPackEquiv col x c p = x p.1 := rfl
@[simp, grind =] lemma globalColorPackEquiv_symm_apply [Fintype V] {G : SimpleGraph V}
    (col : G.Coloring (Fin C)) (y : ∀ c : Fin C, GlobalColorBlock col H c) (p : V) :
    (globalColorPackEquiv col).symm y p = y (col p) ⟨p, mem_colorClass.mpr rfl⟩ := rfl
/-- Color-block objective `∑ p : colorClass col c, f p.1 (xc p)`. -/
def globalBlockObj [Fintype V] {G : SimpleGraph V} (col : G.Coloring (Fin C))
    (f : V → H → EReal) (c : Fin C) (xc : GlobalColorBlock col H c) : EReal :=
  ∑ p : colorClass col c, f p.1 (xc p)
lemma globalBlockObj_def [Fintype V] {G : SimpleGraph V} (col : G.Coloring (Fin C))
    (f : V → H → EReal) (c : Fin C) (xc : GlobalColorBlock col H c) :
    globalBlockObj col f c xc = ∑ p : colorClass col c, f p.1 (xc p) := rfl
/-- Summing `globalBlockObj` over all colors recovers `∑ p : V, f p (x p)`. -/
theorem multiBlockObj_globalBlockObj [Fintype V] {G : SimpleGraph V} (col : G.Coloring (Fin C))
    (f : V → H → EReal) (x : V → H) :
    Optimization.multiBlockObj (globalBlockObj col f) (globalColorPackEquiv col x) =
      ∑ p : V, f p (x p) := by
  rw [Optimization.multiBlockObj_def]; simp_rw [globalBlockObj_def, globalColorPackEquiv_apply]
  exact sum_color_fiberwise col fun p ↦ f p (x p)
section ColorBlockLinearBasic
variable [Fintype V] [LinearOrder V] (G : SimpleGraph V) (col : G.Coloring (Fin C))
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Continuous linear color-block incidence operator $(B_c^\top \otimes I_H)$. -/
def globalBlockLinMap (c : Fin C) : GlobalColorBlock col H c →L[ℝ] GlobalEdgeSpace G H :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : OrientedEdge G ↦ H)).symm.toContinuousLinearMap) ∘L
    ContinuousLinearMap.pi fun e : OrientedEdge G ↦
      ∑ p : colorClass col c,
        (colorIncidence G col c e p) • (PiLp.proj 2 (fun _ : colorClass col c ↦ H) p)
@[simp, grind =] lemma globalBlockLinMap_apply (c : Fin C) (xc : GlobalColorBlock col H c)
    (e : OrientedEdge G) : globalBlockLinMap G col c xc e =
      ∑ p : colorClass col c, colorIncidence G col c e p • xc p := by simp [globalBlockLinMap]
/-- Summing `globalBlockLinMap G col c` across all colors yields `x e.1.1 - x e.1.2`. -/
theorem sum_globalBlockLinMap_apply (x : V → H) (e : OrientedEdge G) :
    (∑ c : Fin C, globalBlockLinMap G col c (globalColorPackEquiv col x c)) e =
      x e.1.1 - x e.1.2 := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [globalBlockLinMap_apply, globalColorPackEquiv_apply, colorIncidence_apply]
  rw [sum_color_fiberwise col fun p ↦ incidenceMatrix G p e • x p, sum_incidence_edge]
end ColorBlockLinearBasic
section ColorBlockLinearMetric
variable [Fintype V] [LinearOrder V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Multi-block linear feasibility `∑ c, (B_cᵀ ⊗ I_H) x_c = 0` is equivalent to edge consensus. -/
theorem isMultiBlockFeasible_globalBlockLinMap_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : G.Coloring (Fin C)} {x : V → H} :
    Optimization.IsMultiBlockFeasible (globalBlockLinMap G col) 0 (globalColorPackEquiv col x) ↔
      IsGlobalEdgeConsensus G x := by
  rw [Optimization.isMultiBlockFeasible_iff, isGlobalEdgeConsensus_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ PiLp.ext fun e ↦ by
    rw [sum_globalBlockLinMap_apply, PiLp.zero_apply, h e.1.1 e.1.2 e.adj, sub_self]⟩
  rcases lt_or_gt_of_ne hij.ne with hlt | hlt
  · have he := congrArg (fun z : GlobalEdgeSpace G H ↦ z ⟨(i, j), hlt, hij⟩) h
    rw [sum_globalBlockLinMap_apply, PiLp.zero_apply] at he; exact sub_eq_zero.mp he
  · have he := congrArg (fun z : GlobalEdgeSpace G H ↦ z ⟨(j, i), hlt, hij.symm⟩) h
    rw [sum_globalBlockLinMap_apply, PiLp.zero_apply] at he; exact (sub_eq_zero.mp he).symm
/-- Adjoint formula: entry `p` of `(globalBlockLinMap G col c)† lam` is
`∑ e : OrientedEdge G, incidenceMatrix G p.1 e • lam e`. -/
theorem globalBlockLinMap_adjoint_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin C)) [CompleteSpace H] (c : Fin C) (lam : GlobalEdgeSpace G H)
    (p : colorClass col c) :
    (globalBlockLinMap G col c).adjoint lam p =
      ∑ e : OrientedEdge G, incidenceMatrix G p.1 e • lam e := by
  classical
  suffices h : (globalBlockLinMap G col c).adjoint lam =
      WithLp.toLp 2 fun q : colorClass col c ↦ ∑ e : OrientedEdge G, incidenceMatrix G q.1 e • lam e
      by rw [h]
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [globalBlockLinMap_apply, colorIncidence_apply, sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  change (∑ e : OrientedEdge G, incidenceMatrix G q.1 e * ⟪u q, lam e⟫_ℝ) =
    ⟪u q, ∑ e : OrientedEdge G, incidenceMatrix G q.1 e • lam e⟫_ℝ
  rw [inner_sum]; exact Finset.sum_congr rfl fun e _ ↦ (real_inner_smul_right (u q) (lam e) _).symm
/-- Exact inner-product identity for `globalBlockLinMap G col c` across any two colors. -/
theorem inner_globalBlockLinMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin C)) {c₁ c₂ : Fin C}
    (u : GlobalColorBlock col H c₁) (v : GlobalColorBlock col H c₂) :
    ⟪globalBlockLinMap G col c₁ u, globalBlockLinMap G col c₂ v⟫_ℝ =
      ∑ p : colorClass col c₁, ∑ q : colorClass col c₂,
        (((colorIncidence G col c₁)ᵀ * colorIncidence G col c₂) p q) * ⟪u p, v q⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp_rw [globalBlockLinMap_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.sum_mul, Matrix.mul_apply]; rfl
/-- Exact squared-norm identity: `‖globalBlockLinMap G col c u‖ ^ 2 = ∑ p, D_p * ‖u p‖ ^ 2`
(`Eq:GlobalDerivation2`). -/
theorem norm_sq_globalBlockLinMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin C)) (c : Fin C) (u : GlobalColorBlock col H c) :
    ‖globalBlockLinMap G col c u‖ ^ 2 = ∑ p : colorClass col c, (G.degree p.1 : ℝ) * ‖u p‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_globalBlockLinMap, colorIncidence_transpose_mul_self]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_univ_eq_single p _ fun q hqp ↦ by rw [Matrix.diagonal_apply_ne _ hqp.symm, zero_mul],
    Matrix.diagonal_apply_eq, real_inner_self_eq_norm_sq]
end ColorBlockLinearMetric
/-- Upper bound `‖globalBlockLinMap G col c‖ ^ 2 ≤ max_{p ∈ C_c} D_p`. -/
theorem norm_globalBlockLinMap_sq_le [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring (Fin C)) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : Fin C) : ‖globalBlockLinMap G col (H := H) c‖ ^ 2 ≤
      (((colorClass col c).sup (fun p ↦ G.degree p) : ℕ) : ℝ) := by
  set D : ℝ := (((colorClass col c).sup (fun p ↦ G.degree p) : ℕ) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hbound : ‖globalBlockLinMap G col (H := H) c‖ ≤ √D :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg D) fun u ↦ by
      have hsq : ‖globalBlockLinMap G col c u‖ ^ 2 ≤ (√D * ‖u‖) ^ 2 := by
        rw [norm_sq_globalBlockLinMap, mul_pow, Real.sq_sqrt hD, PiLp.norm_sq_eq_of_L2,
          Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.le_sup (f := fun q ↦ G.degree q) p.2)) (sq_nonneg _)
      nlinarith [norm_nonneg (globalBlockLinMap G col c u),
        mul_nonneg (Real.sqrt_nonneg D) (norm_nonneg u)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (Real.sq_sqrt hD)
/-- Exact squared operator norm on nontrivial `H`:
`‖globalBlockLinMap G col c‖ ^ 2 = max_{p ∈ C_c} D_p` (`Teo:GlobalConvergence` proof). -/
theorem norm_globalBlockLinMap_sq_eq [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring (Fin C)) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] (c : Fin C) :
    ‖globalBlockLinMap G col (H := H) c‖ ^ 2 =
      (((colorClass col c).sup (fun p ↦ G.degree p) : ℕ) : ℝ) := by
  classical
  refine le_antisymm (norm_globalBlockLinMap_sq_le G col H c) ?_
  by_cases hne : (colorClass col c).Nonempty
  · obtain ⟨p₀, hp₀, hsup⟩ := Finset.sup_mem_of_nonempty (f := fun p ↦ G.degree p) hne
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    let u : GlobalColorBlock col H c :=
      WithLp.toLp 2 fun p : colorClass col c ↦ if p = ⟨p₀, hp₀⟩ then v₀ else 0
    have h1 : ‖u‖ ^ 2 = ‖v₀‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, sum_univ_eq_single ⟨p₀, hp₀⟩ _ fun q hq ↦ by simp [u, hq]]
      simp [u]
    have h2 : ‖globalBlockLinMap G col c u‖ ^ 2 = (G.degree p₀ : ℝ) * ‖v₀‖ ^ 2 := by
      rw [norm_sq_globalBlockLinMap, sum_univ_eq_single ⟨p₀, hp₀⟩ _ fun q hq ↦ by simp [u, hq]]
      simp [u]
    have hle : (G.degree p₀ : ℝ) * ‖v₀‖ ^ 2 ≤
        ‖globalBlockLinMap G col (H := H) c‖ ^ 2 * ‖v₀‖ ^ 2 := by
      rw [← h2, ← h1, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((globalBlockLinMap G col c).le_opNorm u) 2
    rw [show (((colorClass col c).sup (fun p ↦ G.degree p) : ℕ) : ℝ) = (G.degree p₀ : ℝ) by
      exact_mod_cast hsup.symm]
    exact le_of_mul_le_mul_right hle (sq_pos_of_pos (norm_pos_iff.mpr hv₀))
  · rw [show (colorClass col c).sup (fun p ↦ G.degree p) = 0 by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; rfl, Nat.cast_zero]
    exact sq_nonneg _
/-- On a connected graph with `2 ≤ Fintype.card V`, every `globalBlockLinMap G col c` is
injective (full column rank). -/
theorem globalBlockLinMap_injective [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (col : G.Coloring (Fin C)) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (c : Fin C) :
    Function.Injective (globalBlockLinMap G col (H := H) c) := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le one_lt_two hcard)
  intro u v huv
  have hsq : ∑ p : colorClass col c, (G.degree p.1 : ℝ) * ‖(u - v) p‖ ^ 2 = 0 := by
    rw [← norm_sq_globalBlockLinMap, map_sub, huv, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ by positivity] at hsq
  apply PiLp.ext; intro p
  have hdp : (0 : ℝ) < (G.degree p.1 : ℝ) := by
    exact_mod_cast hG.preconnected.degree_pos_of_nontrivial p.1
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hsq p (Finset.mem_univ p))).resolve_left hdp.ne')))
end ColorPartitionOperators

/-! ### 3. Chapter 3.3: D-ADMM Node Decoupling, Multi-Block Equivalence, and Color DAG -/

section DadmmAlgorithm
variable {V H : Type*} {C : ℕ}
section DadmmDefs
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (col : G.Coloring (Fin C))
/-- Neighbor average `z_p^k` (`SubAlg:GlobalAverage`, `Alg:GlobalClass`). -/
def dadmmNeighborAvg [AddCommGroup H] [Module ℝ H] (xOld xNew : V → H) (p : V) : H :=
  (1 / (G.degree p : ℝ)) •
    (∑ j ∈ (G.neighborFinset p).filter (fun j ↦ col j < col p), xNew j +
     ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ col p < col j), xOld j)
/-- Primal node proximal update `x_p^{k+1}` (`SubAlg:GlobalProx`, `Eq:GlobalDerivation5`). -/
def dadmmXUpdate [NormedAddCommGroup H] [Module ℝ H] (f : V → H → EReal) (ρ : ℝ)
    (xOld xNew γ : V → H) (p : V) : H :=
  TauCeti.proximalMap (f p) (Real.toNNReal (1 / (ρ * (G.degree p : ℝ))))
    (dadmmNeighborAvg G col xOld xNew p - (1 / (ρ * (G.degree p : ℝ))) • γ p)
/-- Dual aggregate update `γ_p^{k+1} = γ_p^k + ρ ∑_{j ∈ N_p} (x_p^{k+1} - x_j^{k+1})`. -/
def dadmmGammaUpdate [AddCommGroup H] [Module ℝ H] (ρ : ℝ) (xNew γ : V → H) (p : V) : H :=
  γ p + ρ • ∑ j ∈ G.neighborFinset p, (xNew p - xNew j)
/-- Aggregate node dual variable `γ_p = ∑_e B_{p,e} λ_e` (`Eq:GlobalDerivation6`). -/
def dadmmAggregateDual [LinearOrder V] [AddCommGroup H] [Module ℝ H]
    (lam : GlobalEdgeSpace G H) (p : V) : H :=
  ∑ e : OrientedEdge G, incidenceMatrix G p e • lam e
lemma dadmmAggregateDual_def [LinearOrder V] [AddCommGroup H] [Module ℝ H]
    (lam : GlobalEdgeSpace G H) (p : V) :
    dadmmAggregateDual G lam p = ∑ e : OrientedEdge G, incidenceMatrix G p e • lam e := rfl
@[simp, grind =] lemma dadmmAggregateDual_zero [LinearOrder V] [AddCommGroup H] [Module ℝ H] :
    dadmmAggregateDual G (0 : GlobalEdgeSpace G H) = 0 := by
  funext p; rw [dadmmAggregateDual_def, Pi.zero_apply]
  exact Finset.sum_eq_zero fun e _ ↦ by
    change incidenceMatrix G p e • (0 : H) = 0; exact smul_zero _
/-- `dadmmAggregateDual G lam p` coincides with `(globalBlockLinMap G col (col p))† lam` at `p`. -/
lemma dadmmAggregateDual_eq_adjoint [LinearOrder V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (lam : GlobalEdgeSpace G H) (p : V) :
    dadmmAggregateDual G lam p =
      (globalBlockLinMap G col (col p)).adjoint lam ⟨p, mem_colorClass.mpr rfl⟩ :=
  (globalBlockLinMap_adjoint_apply G col (col p) lam ⟨p, mem_colorClass.mpr rfl⟩).symm
private lemma sum_orientedEdge_fst_eq [LinearOrder V] [AddCommMonoid H] (p : V) (g : V → H) :
    (∑ e ∈ Finset.univ.filter (fun e : OrientedEdge G ↦ p = e.1.1), g e.1.2) =
      ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ p < j), g j :=
  Finset.sum_bij (fun e _ ↦ e.1.2)
    (fun e he ↦ let hp := (Finset.mem_filter.mp he).2
      Finset.mem_filter.mpr ⟨(mem_neighborFinset G p _).mpr (hp ▸ e.adj), hp ▸ e.lt⟩)
    (fun _ he₁ _ he₂ hval ↦ Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2) hval))
    (fun j hj ↦ let ⟨hadj, hlt⟩ := Finset.mem_filter.mp hj
      ⟨⟨(p, j), hlt, (mem_neighborFinset G p j).mp hadj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩) (fun _ _ ↦ rfl)
private lemma sum_orientedEdge_snd_eq [LinearOrder V] [AddCommMonoid H] (p : V) (g : V → H) :
    (∑ e ∈ Finset.univ.filter (fun e : OrientedEdge G ↦ p = e.1.2), g e.1.1) =
      ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ j < p), g j :=
  Finset.sum_bij (fun e _ ↦ e.1.1)
    (fun e he ↦ let hp := (Finset.mem_filter.mp he).2
      Finset.mem_filter.mpr ⟨(mem_neighborFinset G p _).mpr (hp ▸ e.adj.symm), hp ▸ e.lt⟩)
    (fun _ he₁ _ he₂ hval ↦ Subtype.ext (Prod.ext hval
      ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)))
    (fun j hj ↦ let ⟨hadj, hlt⟩ := Finset.mem_filter.mp hj
      ⟨⟨(j, p), hlt, ((mem_neighborFinset G p j).mp hadj).symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩) (fun _ _ ↦ rfl)
/-- Explicit split of `dadmmAggregateDual` into outgoing (`p < j`) and incoming (`j < p`) edges
(`Eq:GlobalDerivation6`). -/
theorem dadmmAggregateDual_eq_sub_neighbors [LinearOrder V] [AddCommGroup H] [Module ℝ H]
    (lam : GlobalEdgeSpace G H) (p : V) :
    dadmmAggregateDual G lam p =
      (∑ j ∈ (G.neighborFinset p).filter (fun j ↦ p < j),
        if h : p < j ∧ G.Adj p j then lam ⟨(p, j), h⟩ else 0) -
      (∑ j ∈ (G.neighborFinset p).filter (fun j ↦ j < p),
        if h : j < p ∧ G.Adj j p then lam ⟨(j, p), h⟩ else 0) := by
  classical
  rw [dadmmAggregateDual_def]
  simp_rw [show ∀ e : OrientedEdge G, incidenceMatrix G p e • lam e =
      (if p = e.1.1 then lam e else 0) - (if p = e.1.2 then lam e else 0) from fun e ↦ by
    rw [incidenceMatrix_apply]; rcases eq_or_ne p e.1.1 with rfl | h1
    · simp [e.ne]
    · rcases eq_or_ne p e.1.2 with rfl | h2 <;> simp [*],
    Finset.sum_sub_distrib, ← Finset.sum_filter]; congr 1
  · rw [← sum_orientedEdge_fst_eq G p
      (fun j ↦ if h : p < j ∧ G.Adj p j then lam ⟨(p, j), h⟩ else 0)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases e with ⟨⟨u, v⟩, hlt, hadj⟩; obtain rfl : p = u := (Finset.mem_filter.mp he).2
    simp [hlt, hadj]
  · rw [← sum_orientedEdge_snd_eq G p
      (fun j ↦ if h : j < p ∧ G.Adj j p then lam ⟨(j, p), h⟩ else 0)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases e with ⟨⟨u, v⟩, hlt, hadj⟩; obtain rfl : p = v := (Finset.mem_filter.mp he).2
    simp [hlt, hadj]
/-- Updating `lam' = lam + ρ • ∑ c, globalBlockLinMap G col c x_c` updates `dadmmAggregateDual`
exactly by `dadmmGammaUpdate` (`SubAlg:GlobalDual`). -/
theorem dadmmAggregateDual_dualUpdate [LinearOrder V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ρ : ℝ) (x : V → H) (lam : GlobalEdgeSpace G H) :
    dadmmAggregateDual G
        (lam + ρ • Optimization.multiBlockResidual (globalBlockLinMap G col) 0
          (globalColorPackEquiv col x)) =
      dadmmGammaUpdate G ρ x (dadmmAggregateDual G lam) := by
  classical
  ext p; rw [dadmmAggregateDual_def, dadmmGammaUpdate, dadmmAggregateDual_def,
    Optimization.multiBlockResidual_def, sub_zero]
  simp_rw [PiLp.add_apply, PiLp.smul_apply, smul_add, Finset.sum_add_distrib,
    sum_globalBlockLinMap_apply, smul_comm _ ρ, ← Finset.smul_sum]; congr 2
  simp_rw [show ∀ e : OrientedEdge G, incidenceMatrix G p e • (x e.1.1 - x e.1.2) =
      (if p = e.1.1 then x p - x e.1.2 else 0) + (if p = e.1.2 then x p - x e.1.1 else 0) from
    fun e ↦ by
      rw [incidenceMatrix_apply]; rcases eq_or_ne p e.1.1 with rfl | h1
      · simp [e.ne]
      · rcases eq_or_ne p e.1.2 with rfl | h2 <;> simp [*, neg_sub],
    Finset.sum_add_distrib, ← Finset.sum_filter,
    sum_orientedEdge_fst_eq G p (fun j ↦ x p - x j),
    sum_orientedEdge_snd_eq G p (fun j ↦ x p - x j)]
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦
    lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hj ↦ (lt_or_gt_of_ne hj.ne).imp (fun hlt ↦ ⟨hj, hlt⟩) (fun hgt ↦ ⟨hj, hgt⟩)⟩
section DadmmIterDefs
variable [NormedAddCommGroup H] [Module ℝ H]
/-- D-ADMM sequence predicate from initial edge multiplier `lam₀` (`Alg:GlobalClass`). -/
def IsDadmmSeqFrom [LinearOrder V] (f : V → H → EReal) (ρ : ℝ) (lam₀ : GlobalEdgeSpace G H)
    (x γ : ℕ → V → H) : Prop :=
  γ 0 = dadmmAggregateDual G lam₀ ∧
    ∀ k : ℕ, (∀ p : V, x (k + 1) p = dadmmXUpdate G col f ρ (x k) (x (k + 1)) (γ k) p) ∧
      ∀ p : V, γ (k + 1) p = dadmmGammaUpdate G ρ (x (k + 1)) (γ k) p
/-- Canonical zero-initialized D-ADMM sequence predicate (`Alg:GlobalClass`). -/
def IsDadmmSeq (f : V → H → EReal) (ρ : ℝ) (x γ : ℕ → V → H) : Prop :=
  x 0 = 0 ∧ γ 0 = 0 ∧
    ∀ k : ℕ, (∀ p : V, x (k + 1) p = dadmmXUpdate G col f ρ (x k) (x (k + 1)) (γ k) p) ∧
      ∀ p : V, γ (k + 1) p = dadmmGammaUpdate G ρ (x (k + 1)) (γ k) p
/-- Color-sweep prefix of D-ADMM updating all nodes whose color has index `< m`. -/
def dadmmSweep (f : V → H → EReal) (ρ : ℝ) (xOld γ : V → H) : ℕ → V → H
  | 0 => xOld
  | m + 1 =>
    let xCur := dadmmSweep f ρ xOld γ m
    fun p ↦ if (col p).val = m then dadmmXUpdate G col f ρ xOld xCur γ p else xCur p
private lemma dadmmSweep_eq_of_lt (f : V → H → EReal) (ρ : ℝ) (xOld γ : V → H) {m n : ℕ}
    (hmn : m ≤ n) {p : V} (hp : (col p).val < m) :
    dadmmSweep G col f ρ xOld γ n p = dadmmSweep G col f ρ xOld γ m p := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · rw [← ih (Nat.lt_succ_iff.mp hlt)]; dsimp only [dadmmSweep]
      simp [show (col p).val ≠ k by omega]
/-- Single full D-ADMM iteration across all color classes followed by parallel dual updates. -/
def dadmmStep (f : V → H → EReal) (ρ : ℝ) (s : (V → H) × (V → H)) : (V → H) × (V → H) :=
  let xNew := dadmmSweep G col f ρ s.1 s.2 C; (xNew, dadmmGammaUpdate G ρ xNew s.2)
/-- Explicit D-ADMM iterator initialized at `(0, 0)` (`Alg:GlobalClass`). -/
def dadmmIter (f : V → H → EReal) (ρ : ℝ) (k : ℕ) : (V → H) × (V → H) :=
  (dadmmStep G col f ρ)^[k] (0, 0)
@[simp, grind =] lemma dadmmIter_zero (f : V → H → EReal) (ρ : ℝ) :
    dadmmIter G col f ρ 0 = (0, 0) := rfl
@[simp, grind =] lemma dadmmIter_succ (f : V → H → EReal) (ρ : ℝ) (k : ℕ) :
    dadmmIter G col f ρ (k + 1) = dadmmStep G col f ρ (dadmmIter G col f ρ k) :=
  Function.iterate_succ_apply' _ k (0, 0)
/-- `dadmmIter` always produces a valid D-ADMM sequence (`IsDadmmSeq`). -/
theorem isDadmmSeq_dadmmIter (f : V → H → EReal) (ρ : ℝ) :
    IsDadmmSeq G col f ρ (fun k ↦ (dadmmIter G col f ρ k).1)
      (fun k ↦ (dadmmIter G col f ρ k).2) := by
  refine ⟨rfl, rfl, fun k ↦ ?_⟩; simp only [dadmmIter_succ, dadmmStep]
  refine ⟨fun p ↦ ?_, fun _ ↦ trivial⟩
  let xOld := (dadmmIter G col f ρ k).1; let γOld := (dadmmIter G col f ρ k).2
  have hstep := dadmmSweep_eq_of_lt G col f ρ xOld γOld (col p).isLt (Nat.lt_succ_self (col p).val)
  have havg : dadmmNeighborAvg G col xOld (dadmmSweep G col f ρ xOld γOld C) p =
      dadmmNeighborAvg G col xOld (dadmmSweep G col f ρ xOld γOld (col p).val) p := by
    rw [dadmmNeighborAvg, dadmmNeighborAvg]; congr 2
    exact Finset.sum_congr rfl fun j hj ↦
      dadmmSweep_eq_of_lt G col f ρ xOld γOld (Nat.le_of_lt (col p).isLt)
        (Finset.mem_filter.mp hj).2
  change dadmmSweep G col f ρ xOld γOld C p = dadmmXUpdate G col f ρ xOld _ γOld p
  rw [hstep]; dsimp only [dadmmSweep]; simp only [↓reduceIte]
  rw [dadmmXUpdate, dadmmXUpdate, havg]
end DadmmIterDefs
end DadmmDefs
lemma IsDadmmSeq.isDadmmSeqFrom_zero [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {col : G.Coloring (Fin C)} [NormedAddCommGroup H] [Module ℝ H]
    {f : V → H → EReal} {ρ : ℝ} {x γ : ℕ → V → H} (h : IsDadmmSeq G col f ρ x γ) :
    IsDadmmSeqFrom G col f ρ 0 x γ :=
  ⟨h.2.1.trans (dadmmAggregateDual_zero G (H := H)).symm, h.2.2⟩

private lemma cross_inner_colorBlock [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring (Fin C)) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (xOld xNew : V → H) (c : Fin C) (u : GlobalColorBlock col H c) :
    ⟪globalBlockLinMap G col c u,
      Optimization.multiBlockPartialResidual (globalBlockLinMap G col) 0
        (globalColorPackEquiv col xOld) (globalColorPackEquiv col xNew) c⟫_ℝ =
      -∑ p : colorClass col c,
        ⟪u p, ∑ j ∈ (G.neighborFinset p.1).filter (fun j ↦ col j < c), xNew j +
          ∑ j ∈ (G.neighborFinset p.1).filter (fun j ↦ c < col j), xOld j⟫_ℝ := by
  classical
  rw [Optimization.multiBlockPartialResidual_def, sub_zero, inner_sum]
  have hsingle : ∀ (d : Fin C) (y : V → H), c ≠ d →
      ⟪globalBlockLinMap G col c u, globalBlockLinMap G col d (globalColorPackEquiv col y d)⟫_ℝ =
      ∑ p : colorClass col c,
        -∑ j ∈ (G.neighborFinset p.1).filter (fun j ↦ col j = d), ⟪u p, y j⟫_ℝ := fun d y hdc ↦ by
    rw [inner_globalBlockLinMap]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [colorIncidence_transpose_mul_of_ne G col hdc, globalColorPackEquiv_apply,
      show ∀ q : colorClass col d, (if G.Adj p.1 q.1 then (-1 : ℝ) else 0) * ⟪u p, y q.1⟫_ℝ =
        if G.Adj p.1 q.1 then -⟪u p, y q.1⟫_ℝ else 0 from fun q ↦ by split_ifs <;> ring,
      ← Finset.sum_filter, ← Finset.sum_neg_distrib]
    exact Finset.sum_bij (fun q _ ↦ q.1)
      (fun q hq ↦ Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G p.1 q.1).mpr (Finset.mem_filter.mp hq).2, mem_colorClass.mp q.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ let ⟨hadj, hcol⟩ := Finset.mem_filter.mp hj
        ⟨⟨j, mem_colorClass.mpr hcol⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighborFinset G p.1 j).mp hadj⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  simp_rw [show ∀ d : Fin C,
      ⟪globalBlockLinMap G col c u,
        if d < c then globalBlockLinMap G col d (globalColorPackEquiv col xNew d)
        else if c < d then globalBlockLinMap G col d (globalColorPackEquiv col xOld d)
        else 0⟫_ℝ =
      ∑ p : colorClass col c,
        -((if d < c then ∑ j ∈ (G.neighborFinset p.1).filter (fun j ↦ col j = d), ⟪u p, xNew j⟫_ℝ
          else 0) +
         (if c < d then ∑ j ∈ (G.neighborFinset p.1).filter (fun j ↦ col j = d), ⟪u p, xOld j⟫_ℝ
          else 0)) from fun d ↦ by
    rcases lt_trichotomy d c with hlt | rfl | hgt
    · simp only [hlt, not_lt_of_gt hlt, ↓reduceIte, add_zero]; exact hsingle d xNew hlt.ne'
    · simp
    · simp only [hgt, not_lt_of_gt hgt, ↓reduceIte, zero_add]; exact hsingle d xOld hgt.ne]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_neg_distrib, neg_inj, inner_add_right, inner_sum, inner_sum,
    Finset.sum_add_distrib]
  have hfib : ∀ (P : Fin C → Prop) [DecidablePred P] (y : V → H),
      (∑ d : Fin C, if P d then
        ∑ j ∈ (G.neighborFinset p.1).filter (fun j ↦ col j = d), ⟪u p, y j⟫_ℝ else 0) =
      ∑ j ∈ (G.neighborFinset p.1).filter (fun j ↦ P (col j)), ⟪u p, y j⟫_ℝ := fun P _ y ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
      (s := (G.neighborFinset p.1).filter (fun j ↦ P (col j))) (t := Finset.univ.filter P)
      (g := col) (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun j ↦ ⟪u p, y j⟫_ℝ)]
    refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hj, heq⟩ ↦ ⟨⟨hj, heq ▸ (Finset.mem_filter.mp hd).2⟩, heq⟩,
      fun ⟨⟨hj, _⟩, heq⟩ ↦ ⟨hj, heq⟩⟩
  rw [hfib (· < c) xNew, hfib (c < ·) xOld]
section BlockObjProperties
variable [Fintype V] {G : SimpleGraph V} (col : G.Coloring (Fin C))
private lemma globalBlockObj_isProper {f : V → H → EReal} (hprop : ∀ p, TauCeti.IsProper (f p))
    (c : Fin C) : TauCeti.IsProper (globalBlockObj col f c) := by
  choose x₀ hx₀ using fun p ↦ (hprop p).exists_ne_top
  exact TauCeti.isProper_iff.mpr
    ⟨fun u ↦ sum_ne_bot_of_forall _ fun p _ ↦ (hprop p.1).ne_bot (u p),
     ⟨WithLp.toLp 2 fun p : colorClass col c ↦ x₀ p.1, sum_ne_top_of_forall _ fun p _ ↦ hx₀ p.1⟩⟩
private lemma globalBlockObj_convex [NormedAddCommGroup H] [Module ℝ H] {f : V → H → EReal}
    (hprop : ∀ p, TauCeti.IsProper (f p)) (hconv : ∀ p, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2})
    (c : Fin C) :
    Convex ℝ {q : GlobalColorBlock col H c × ℝ | globalBlockObj col f c q.1 ≤ q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hq₁ hq₂ ⊢
  have htop : ∀ {q : GlobalColorBlock col H c × ℝ}, globalBlockObj col f c q.1 ≤ q.2 →
      (∀ p : colorClass col c, f p.1 (q.1 p) ≠ ⊤) ∧
        ∑ p : colorClass col c, (f p.1 (q.1 p)).toReal ≤ q.2 := fun {q} hq ↦ by
    have ht : ∀ p : colorClass col c, f p.1 (q.1 p) ≠ ⊤ := fun p hp ↦ by
      rw [globalBlockObj_def, sum_eq_top_of_mem Finset.univ (Finset.mem_univ p)
        (fun r _ ↦ (hprop r.1).ne_bot _) hp] at hq; simp at hq
    refine ⟨ht, ?_⟩; rw [globalBlockObj_def] at hq
    rw [← toReal_sum_ereal _ (fun p _ ↦ (hprop p.1).ne_bot _) (fun p _ ↦ ht p)]
    rwa [← EReal.coe_toReal (sum_ne_top_of_forall _ fun p _ ↦ ht p)
      (sum_ne_bot_of_forall _ fun p _ ↦ (hprop p.1).ne_bot _), EReal.coe_le_coe_iff] at hq
  obtain ⟨htop1, hle1⟩ := htop hq₁; obtain ⟨htop2, hle2⟩ := htop hq₂; rw [globalBlockObj_def]
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
    TauCeti.le_coe_of_convex_epigraph (hconv p.1) (htop1 p) (htop2 p) ha hb hab
  rw [coe_finset_sum_ereal, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact hsum.trans (EReal.coe_le_coe_iff.mpr (by nlinarith))
private lemma globalBlockObj_lsc [NormedAddCommGroup H]
    {f : V → H → EReal} (hprop : ∀ p, TauCeti.IsProper (f p))
    (hlsc : ∀ p, LowerSemicontinuous (f p)) (c : Fin C) :
    LowerSemicontinuous (globalBlockObj col f c) := by
  classical
  change LowerSemicontinuous (fun u : GlobalColorBlock col H c ↦ ∑ p ∈ Finset.univ, f p.1 (u p))
  refine Finset.induction_on (Finset.univ : Finset (colorClass col c))
    (by simpa using (lowerSemicontinuous_const : LowerSemicontinuous fun _ ↦ (0 : EReal)))
    fun a s ha ih ↦ ?_
  rw [show (fun u : GlobalColorBlock col H c ↦ ∑ p ∈ insert a s, f p.1 (u p)) =
    fun u ↦ f a.1 (u a) + ∑ p ∈ s, f p.1 (u p) by ext u; exact Finset.sum_insert ha]
  exact ((hlsc a.1).comp (PiLp.continuous_apply 2 (fun _ : colorClass col c ↦ H) a)).add' ih
    fun u ↦ EReal.continuousAt_add
      (.inr (sum_ne_bot_of_forall s fun p _ ↦ (hprop p.1).ne_bot (u p)))
      (.inl ((hprop a.1).ne_bot (u a)))
private lemma mem_subdifferential_globalBlockObj_iff [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : V → H → EReal} (hprop : ∀ p, TauCeti.IsProper (f p)) (c : Fin C)
    (u v : GlobalColorBlock col H c) :
    v ∈ TauCeti.subdifferential (innerₗ (GlobalColorBlock col H c)) (globalBlockObj col f c) u ↔
      ∀ p : colorClass col c, v p ∈ TauCeti.subdifferential (innerₗ H) (f p.1) (u p) := by
  classical
  rw [TauCeti.mem_subdifferential_iff]; constructor
  · rintro ⟨_, htop, hle⟩ p
    have hall : ∀ q : colorClass col c, f q.1 (u q) ≠ ⊤ := fun q hq ↦
      htop (sum_eq_top_of_mem Finset.univ (Finset.mem_univ q)
        (fun r _ ↦ (hprop r.1).ne_bot (u r)) hq)
    rw [TauCeti.mem_subdifferential_iff]; refine ⟨(hprop p.1).ne_bot _, hall p, fun z ↦ ?_⟩
    rcases eq_or_ne (f p.1 z) ⊤ with hzt | hzt
    · rw [hzt]; exact le_top
    · let w : GlobalColorBlock col H c := WithLp.toLp 2 (Function.update (WithLp.ofLp u) p z)
      have hw := hle w
      rw [innerₗ_apply_apply, PiLp.inner_apply, sum_univ_eq_single p _ fun q hqp ↦ by simp [w, hqp],
        globalBlockObj_def, globalBlockObj_def,
        ← Finset.add_sum_erase Finset.univ (fun q ↦ f q.1 (u q)) (Finset.mem_univ p),
        ← Finset.add_sum_erase Finset.univ (fun q ↦ f q.1 (w q)) (Finset.mem_univ p),
        show ∑ q ∈ Finset.univ.erase p, f q.1 (w q) = ∑ q ∈ Finset.univ.erase p, f q.1 (u q) from
          Finset.sum_congr rfl fun q hq ↦ by simp [w, Finset.ne_of_mem_erase hq]] at hw
      simp only [w, Function.update_self, PiLp.sub_apply] at hw
      set R : EReal := ∑ q ∈ Finset.univ.erase p, f q.1 (u q)
      have hRb : R ≠ ⊥ := sum_ne_bot_of_forall _ fun q _ ↦ (hprop q.1).ne_bot _
      have hRt : R ≠ ⊤ := sum_ne_top_of_forall _ fun q _ ↦ hall q
      rw [← EReal.coe_toReal (hall p) ((hprop p.1).ne_bot _), ← EReal.coe_toReal hRt hRb,
        ← EReal.coe_toReal hzt ((hprop p.1).ne_bot _), ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hw
      rw [innerₗ_apply_apply, ← EReal.coe_toReal (hall p) ((hprop p.1).ne_bot _),
        ← EReal.coe_toReal hzt ((hprop p.1).ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · intro h
    refine ⟨sum_ne_bot_of_forall _ fun p _ ↦ (hprop p.1).ne_bot _,
      sum_ne_top_of_forall _ fun p _ ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (h p),
      fun w ↦ ?_⟩
    rw [innerₗ_apply_apply, PiLp.inner_apply, globalBlockObj_def, globalBlockObj_def]
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ by
      simpa only [innerₗ_apply_apply] using
        TauCeti.add_le_of_mem_subdifferential (innerₗ H) (h p) (w p)
    rwa [Finset.sum_add_distrib, coe_finset_sum_ereal] at hsum
end BlockObjProperties
section DadmmEquivalence
variable [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- **Node decoupling of the color-block ADMM subproblem** (`Eq:GlobalDerivation1`–`5`). -/
theorem isMultiBlockSubMin_globalBlock_iff (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (col : G.Coloring (Fin C)) {f : V → H → EReal} (hprop : ∀ p, TauCeti.IsProper (f p))
    (hconv : ∀ p, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2}) (hlsc : ∀ p, LowerSemicontinuous (f p))
    {ρ : ℝ} (hρ : 0 < ρ) (xOld xNew : V → H) (lam : GlobalEdgeSpace G H) (c : Fin C) :
    Optimization.IsMultiBlockSubMin (globalBlockObj col f) (globalBlockLinMap G col) ρ
        (Optimization.multiBlockPartialResidual (globalBlockLinMap G col) 0
          (globalColorPackEquiv col xOld) (globalColorPackEquiv col xNew) c)
        lam c (globalColorPackEquiv col xNew c) ↔
      ∀ p : colorClass col c,
        xNew p.1 = dadmmXUpdate G col f ρ xOld xNew (dadmmAggregateDual G lam) p.1 := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le one_lt_two hcard)
  have hdeg : ∀ p : V, (0 : ℝ) < (G.degree p : ℝ) := fun p ↦ by
    exact_mod_cast hG.preconnected.degree_pos_of_nontrivial p
  set r := Optimization.multiBlockPartialResidual (globalBlockLinMap G col) 0
    (globalColorPackEquiv col xOld) (globalColorPackEquiv col xNew) c
  rw [Optimization.isMultiBlockSubMin_iff_mem_subdifferential (globalBlockObj_isProper col hprop c)
    (globalBlockObj_convex col hprop hconv c) hρ,
    mem_subdifferential_globalBlockObj_iff col hprop c]
  have hadj_coord : ∀ p : colorClass col c,
      (-((globalBlockLinMap G col c).adjoint
        (lam + ρ • (globalBlockLinMap G col c (globalColorPackEquiv col xNew c) + r)))) p =
      (ρ * (G.degree p.1 : ℝ)) • (dadmmNeighborAvg G col xOld xNew p.1 -
        (1 / (ρ * (G.degree p.1 : ℝ))) • dadmmAggregateDual G lam p.1 - xNew p.1) := fun p ↦ by
    let s_nbr : H := ∑ j ∈ (G.neighborFinset p.1).filter (fun j ↦ col j < c), xNew j +
      ∑ j ∈ (G.neighborFinset p.1).filter (fun j ↦ c < col j), xOld j
    have hvec : (globalBlockLinMap G col c).adjoint
        (lam + ρ • (globalBlockLinMap G col c (globalColorPackEquiv col xNew c) + r)) p =
        dadmmAggregateDual G lam p.1 + ρ • ((G.degree p.1 : ℝ) • xNew p.1 - s_nbr) := by
      refine ext_inner_left ℝ fun w ↦ ?_
      let ew : GlobalColorBlock col H c := WithLp.toLp 2 fun q ↦ if q = p then w else 0
      have hsingle : ∀ z : GlobalColorBlock col H c, ⟪ew, z⟫_ℝ = ⟪w, z p⟫_ℝ := fun z ↦ by
        rw [PiLp.inner_apply, sum_univ_eq_single p _ fun q hq ↦ by simp [ew, hq]]; simp [ew]
      rw [← hsingle, ContinuousLinearMap.adjoint_inner_right, inner_add_right,
        real_inner_smul_right, inner_add_right, inner_globalBlockLinMap,
        colorIncidence_transpose_mul_self, cross_inner_colorBlock,
        ← ContinuousLinearMap.adjoint_inner_right, hsingle, globalBlockLinMap_adjoint_apply,
        ← dadmmAggregateDual_def,
        sum_univ_eq_single p _ fun q hq ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ew, hq],
        sum_univ_eq_single p _ fun q' hq' ↦ by rw [Matrix.diagonal_apply_ne _ hq'.symm, zero_mul],
        sum_univ_eq_single p _ fun q hq ↦ by simp [ew, hq]]
      simp only [ew, ↓reduceIte, Matrix.diagonal_apply_eq, globalColorPackEquiv_apply,
        inner_add_right, inner_sub_right, real_inner_smul_right, s_nbr]; ring
    have hd : (G.degree p.1 : ℝ) ≠ 0 := (hdeg p.1).ne'
    rw [PiLp.neg_apply, hvec, dadmmNeighborAvg, mem_colorClass.mp p.2]
    simp only [smul_sub, smul_smul, mul_one_div_cancel (mul_ne_zero hρ.ne' hd), one_smul,
      show (ρ * (G.degree p.1 : ℝ)) * (1 / (G.degree p.1 : ℝ)) = ρ by field_simp [hd]]; abel
  refine forall_congr' fun p ↦ ?_
  let τ : ℝ≥0 := Real.toNNReal (1 / (ρ * (G.degree p.1 : ℝ)))
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (by have := hdeg p.1; positivity)
  have hτ_inv : ((τ : ℝ)⁻¹) = ρ * (G.degree p.1 : ℝ) := by
    rw [Real.coe_toNNReal _ (by have := hdeg p.1; positivity), one_div, inv_inv]
  rw [dadmmXUpdate, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (hprop p.1)
    (hconv p.1) (hlsc p.1) hτ, TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
    (hprop p.1) (hconv p.1) hτ, hτ_inv, hadj_coord p]; rfl
/-- **Equivalence between D-ADMM and Multi-Block ADMM** (`Sec:GC:Derivation`). -/
theorem isDadmmSeqFrom_iff_isMultiBlockAdmmSeq (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (col : G.Coloring (Fin C)) {f : V → H → EReal} (hprop : ∀ p, TauCeti.IsProper (f p))
    (hconv : ∀ p, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2}) (hlsc : ∀ p, LowerSemicontinuous (f p))
    {ρ : ℝ} (hρ : 0 < ρ) (lam₀ : GlobalEdgeSpace G H) (x γ : ℕ → V → H) :
    IsDadmmSeqFrom G col f ρ lam₀ x γ ↔
      ∃ lam : ℕ → GlobalEdgeSpace G H,
        lam 0 = lam₀ ∧ (∀ k, γ k = dadmmAggregateDual G (lam k)) ∧
        Optimization.IsMultiBlockAdmmSeq (globalBlockObj col f) (globalBlockLinMap G col) 0 ρ
          (fun k ↦ globalColorPackEquiv col (x k)) lam := by
  constructor
  · intro ⟨hγ0, hstep⟩
    let lam : ℕ → GlobalEdgeSpace G H := Nat.rec lam₀ fun k lamk ↦
      lamk + ρ • Optimization.multiBlockResidual (globalBlockLinMap G col) 0
        (globalColorPackEquiv col (x (k + 1)))
    have hγ_eq : ∀ k, γ k = dadmmAggregateDual G (lam k) := fun k ↦ by
      induction k with | zero => exact hγ0 | succ k ih =>
        ext p; rw [(hstep k).2 p, ih, ← dadmmAggregateDual_dualUpdate G col ρ (x (k + 1)) (lam k)]
    refine ⟨lam, rfl, hγ_eq, fun k ↦ ⟨fun c ↦ ?_, rfl⟩⟩
    rw [isMultiBlockSubMin_globalBlock_iff hG hcard col hprop hconv hlsc hρ]
    intro p; rw [← hγ_eq k]; exact (hstep k).1 p.1
  · rintro ⟨lam, hlam0, hγ_eq, hadmm⟩
    refine ⟨(hγ_eq 0).trans (congrArg _ hlam0), fun k ↦ ⟨fun p ↦ ?_, fun p ↦ ?_⟩⟩
    · have hsub := (isMultiBlockSubMin_globalBlock_iff hG hcard col hprop hconv hlsc hρ
        (x k) (x (k + 1)) (lam k) (col p)).mp ((hadmm k).1 (col p)) ⟨p, mem_colorClass.mpr rfl⟩
      rwa [← hγ_eq k] at hsub
    · rw [hγ_eq (k + 1), (hadmm k).2, dadmmAggregateDual_dualUpdate G col ρ (x (k + 1)) (lam k),
        ← hγ_eq k]
/-- Zero-initialized specialization of `isDadmmSeqFrom_iff_isMultiBlockAdmmSeq`. -/
theorem isDadmmSeq_iff_isMultiBlockAdmmSeq (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (col : G.Coloring (Fin C)) {f : V → H → EReal} (hprop : ∀ p, TauCeti.IsProper (f p))
    (hconv : ∀ p, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2}) (hlsc : ∀ p, LowerSemicontinuous (f p))
    {ρ : ℝ} (hρ : 0 < ρ) (x γ : ℕ → V → H) :
    IsDadmmSeq G col f ρ x γ ↔
      x 0 = 0 ∧ ∃ lam : ℕ → GlobalEdgeSpace G H,
        lam 0 = 0 ∧ (∀ k, γ k = dadmmAggregateDual G (lam k)) ∧
        Optimization.IsMultiBlockAdmmSeq (globalBlockObj col f) (globalBlockLinMap G col) 0 ρ
          (fun k ↦ globalColorPackEquiv col (x k)) lam := by
  refine ⟨fun h ↦ ⟨h.1, (isDadmmSeqFrom_iff_isMultiBlockAdmmSeq hG hcard col hprop hconv hlsc
      hρ 0 x γ).mp h.isDadmmSeqFrom_zero⟩, fun ⟨hx0, hrest⟩ ↦ ?_⟩
  have hfrom :=
    (isDadmmSeqFrom_iff_isMultiBlockAdmmSeq hG hcard col hprop hconv hlsc hρ 0 x γ).mpr hrest
  exact ⟨hx0, hfrom.1.trans (dadmmAggregateDual_zero G (H := H)), hfrom.2⟩
end DadmmEquivalence
section ColorDag
variable (G : SimpleGraph V) (col : G.Coloring (Fin C))
/-- Self-coordination DAG: `i → j` iff `G.Adj i j ∧ col i < col j` (`Fig:SelfCoordination`). -/
def colorDirectedGraph : Digraph V where Adj i j := G.Adj i j ∧ col i < col j
@[simp, grind =] lemma colorDirectedGraph_adj (i j : V) :
    (colorDirectedGraph G col).Adj i j ↔ G.Adj i j ∧ col i < col j := Iff.rfl
lemma colorDirectedGraph_irrefl (i : V) : ¬ (colorDirectedGraph G col).Adj i i :=
  fun h ↦ lt_irrefl _ h.2
lemma colorDirectedGraph_asymm {i j : V} (h : (colorDirectedGraph G col).Adj i j) :
    ¬ (colorDirectedGraph G col).Adj j i := fun h' ↦ lt_asymm h.2 h'.2
/-- Every non-empty directed path in `colorDirectedGraph G col` strictly increases color. -/
theorem colorDirectedGraph_acyclic :
    ∀ (u v : V), Relation.TransGen (colorDirectedGraph G col).Adj u v → col u < col v :=
  fun _ _ h ↦ h.rec (fun hab ↦ hab.2) (fun _ hbc ih ↦ lt_trans ih hbc.2)
/-- No vertex has a non-empty directed cycle in `colorDirectedGraph G col`. -/
theorem colorDirectedGraph_no_cycle (u : V) :
    ¬ Relation.TransGen (colorDirectedGraph G col).Adj u u :=
  fun h ↦ lt_irrefl _ (colorDirectedGraph_acyclic G col u u h)
/-- `G.neighborFinset p` splits disjointly into incoming predecessors and outgoing successors. -/
theorem neighborFinset_partition_colorDirectedGraph [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p : V) :
    Disjoint ((G.neighborFinset p).filter (fun j ↦ col j < col p))
      ((G.neighborFinset p).filter (fun j ↦ col p < col j)) ∧
    ((G.neighborFinset p).filter (fun j ↦ col j < col p)) ∪
      ((G.neighborFinset p).filter (fun j ↦ col p < col j)) = G.neighborFinset p := by
  refine ⟨Finset.disjoint_left.mpr fun j hj1 hj2 ↦
    lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2, ?_⟩
  ext j; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hj ↦ (lt_or_gt_of_ne (col.valid hj)).elim (fun h ↦ Or.inr ⟨hj, h⟩) (fun h ↦ Or.inl ⟨hj, h⟩)⟩
/-- On constant iterates `fun _ ↦ z`, `dadmmNeighborAvg` preserves `z` at positive-degree nodes. -/
theorem dadmmNeighborAvg_const [Fintype V] [DecidableRel G.Adj] [AddCommGroup H] [Module ℝ H]
    (z : H) {p : V} (hp : 0 < G.degree p) :
    dadmmNeighborAvg G col (fun _ ↦ z) (fun _ ↦ z) p = z := by
  classical
  obtain ⟨hdisj, hunion⟩ := neighborFinset_partition_colorDirectedGraph G col p
  rw [dadmmNeighborAvg, ← Finset.sum_union hdisj, hunion, Finset.sum_const,
    card_neighborFinset_eq_degree, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hp.ne'), one_smul]
end ColorDag
end DadmmAlgorithm
/-! ### 4. Global KKT Bridge, Theorem 3.6 Convergence, Counterexample, and Witnesses -/

section GlobalConvergenceAndErrata
variable {V H : Type*} {C : ℕ}
section GlobalKktAndBridge
variable [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Global KKT optimality condition for `(G)`: `∃ g, (∀ p, g p ∈ ∂f_p(xStar)) ∧ ∑ p, g p = 0`. -/
def IsGlobalKKT (f : V → H → EReal) (xStar : H) : Prop :=
  ∃ g : V → H, (∀ p : V, g p ∈ TauCeti.subdifferential (innerₗ H) (f p) xStar) ∧ ∑ p : V, g p = 0
@[simp, grind =] lemma isGlobalKKT_iff {f : V → H → EReal} {xStar : H} : IsGlobalKKT f xStar ↔
    ∃ g : V → H, (∀ p : V, g p ∈ TauCeti.subdifferential (innerₗ H) (f p) xStar) ∧
      ∑ p : V, g p = 0 := Iff.rfl
/-- Every global KKT point is a global minimizer of `globalObj f`. -/
theorem isGlobalMin_of_isGlobalKKT {f : V → H → EReal} {xStar : H} (hkkt : IsGlobalKKT f xStar) :
    IsGlobalMin f xStar := by
  obtain ⟨g, hg, hsum0⟩ := hkkt; intro y
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ by
    simpa only [innerₗ_apply_apply] using TauCeti.add_le_of_mem_subdifferential (innerₗ H) (hg p) y
  rw [show ∑ p : V, (f p xStar + ((⟪y - xStar, g p⟫_ℝ : ℝ) : EReal)) = globalObj f xStar by
    rw [Finset.sum_add_distrib, coe_finset_sum_ereal, show ∑ p : V, ⟪y - xStar, g p⟫_ℝ = 0 by
      rw [← inner_sum, hsum0, inner_zero_right], EReal.coe_zero, add_zero]; rfl] at hsum
  exact hsum
/-- On connected `G`, `lam ↦ (p ↦ -∑_e B_{p,e} lam_e)` surjects onto `{g | ∑ p, g p = 0}`. -/
theorem exists_edgeDual_of_sum_eq_zero [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) [FiniteDimensional ℝ H] {g : V → H} (hsum : ∑ p : V, g p = 0) :
    ∃ lam : GlobalEdgeSpace G H, ∀ p : V, -dadmmAggregateDual G lam p = g p := by
  let D : PiLp 2 (fun _ : V ↦ H) →L[ℝ] GlobalEdgeSpace G H :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : OrientedEdge G ↦ H)).symm.toContinuousLinearMap) ∘L
      ContinuousLinearMap.pi fun e : OrientedEdge G ↦
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ H) e.1.1) - (PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ H) e.1.2)
  have hD_adj : ∀ (lam : GlobalEdgeSpace G H) (p : V),
      D.adjoint lam p = dadmmAggregateDual G lam p := fun lam p ↦ by
    suffices h : D.adjoint lam = WithLp.toLp 2 (dadmmAggregateDual G lam) by rw [h]
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    change ∑ e : OrientedEdge G, ⟪u e.1.1 - u e.1.2, lam e⟫_ℝ =
      ∑ q : V, ⟪u q, ∑ e : OrientedEdge G, incidenceMatrix G q e • lam e⟫_ℝ
    simp_rw [inner_sum, real_inner_smul_right]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simpa only [smul_eq_mul, inner_sub_left] using
      (sum_incidence_edge G e fun q ↦ ⟪u q, lam e⟫_ℝ).symm
  let gLp : PiLp 2 (fun _ : V ↦ H) := WithLp.toLp 2 (fun p ↦ -g p)
  have hmem_orth : gLp ∈ D.kerᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hcons : IsGlobalEdgeConsensus G (fun p ↦ u p) := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij.ne with hlt | hlt
      · exact sub_eq_zero.mp (congrArg (fun z : GlobalEdgeSpace G H ↦ z ⟨(i, j), hlt, hij⟩) hu)
      · exact (sub_eq_zero.mp
          (congrArg (fun z : GlobalEdgeSpace G H ↦ z ⟨(j, i), hlt, hij.symm⟩) hu)).symm
    have : Nonempty V := hG.nonempty
    obtain ⟨z, hz⟩ := (isGlobalEdgeConsensus_iff_exists_const hG).mp hcons
    rw [PiLp.inner_apply, show (∑ p : V, ⟪u p, gLp p⟫_ℝ) = ⟪z, -∑ p : V, g p⟫_ℝ by
      change ∑ p : V, ⟪u p, -g p⟫_ℝ = ⟪z, -∑ p : V, g p⟫_ℝ
      simp_rw [hz, inner_neg_right, inner_sum, Finset.sum_neg_distrib], hsum, neg_zero,
      inner_zero_right]
  have hcl := Submodule.isClosed_of_finiteDimensional (LinearMap.range D.adjoint.toLinearMap)
  rw [D.orthogonal_ker, hcl.submodule_topologicalClosure_eq] at hmem_orth
  obtain ⟨lam, hlam⟩ := hmem_orth; refine ⟨lam, fun p ↦ ?_⟩
  have hp : D.adjoint lam p = -g p := congrArg (fun z : PiLp 2 (fun _ : V ↦ H) ↦ z p) hlam
  rw [hD_adj] at hp; rw [hp, neg_neg]
/-- **KKT lifting from global problem `(G)` to color-partitioned multi-block problem**. -/
theorem exists_multiBlockKKT_of_isGlobalKKT [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (col : G.Coloring (Fin C)) [FiniteDimensional ℝ H]
    {f : V → H → EReal} {xStar : H} (hkkt : IsGlobalKKT f xStar) :
    ∃ lam₀ : GlobalEdgeSpace G H,
      Optimization.IsMultiBlockKKT (globalBlockObj col f) (globalBlockLinMap G col) 0
        (globalColorPackEquiv col fun _ ↦ xStar) lam₀ := by
  obtain ⟨g, hg, hsum0⟩ := hkkt
  obtain ⟨lam₀, hlam₀⟩ := exists_edgeDual_of_sum_eq_zero hG hsum0
  refine ⟨lam₀, isMultiBlockFeasible_globalBlockLinMap_iff.mpr fun _ _ _ ↦ rfl, fun c ↦ ?_⟩
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨sum_ne_bot_of_forall _ fun p _ ↦
      TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) (hg p.1),
    sum_ne_top_of_forall _ fun p _ ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hg p.1),
    fun y ↦ ?_⟩
  rw [innerₗ_apply_apply, PiLp.inner_apply, globalBlockObj_def, globalBlockObj_def]
  have hsum : ∑ p : colorClass col c, (f p.1 ((globalColorPackEquiv col (fun _ ↦ xStar) c) p) +
      ((⟪(y - globalColorPackEquiv col (fun _ ↦ xStar) c) p,
        (-(globalBlockLinMap G col c).adjoint lam₀) p⟫_ℝ : ℝ) : EReal)) ≤
      ∑ p : colorClass col c, f p.1 (y p) := Finset.sum_le_sum fun p _ ↦ by
    rw [PiLp.sub_apply, globalColorPackEquiv_apply, PiLp.neg_apply, globalBlockLinMap_adjoint_apply,
      ← dadmmAggregateDual_def, hlam₀ p.1]
    simpa only [innerₗ_apply_apply] using
      TauCeti.add_le_of_mem_subdifferential (innerₗ H) (hg p.1) (y p)
  rwa [Finset.sum_add_distrib, coe_finset_sum_ereal] at hsum
/-- **Sharp strong-convexity modulus of `globalBlockObj col f c`**: `min_{p ∈ C_c} μ_p`. -/
theorem globalBlockObj_isStrongConvexEReal_inf {G : SimpleGraph V} (col : G.Coloring (Fin C))
    {f : V → H → EReal} {μ : V → ℝ} (hstrong : ∀ p, TauCeti.IsStrongConvexEReal (μ p) (f p))
    (c : Fin C) (hne : (colorClass col c).Nonempty) :
    TauCeti.IsStrongConvexEReal ((colorClass col c).inf' hne μ) (globalBlockObj col f c) := by
  set m : ℝ := (colorClass col c).inf' hne μ
  refine ⟨fun u ↦ sum_ne_bot_of_forall _ fun p _ ↦ (hstrong p.1).1 (u p), ?_⟩
  have hdom_iff : ∀ u : GlobalColorBlock col H c,
      globalBlockObj col f c u ≠ ⊤ ↔ ∀ p : colorClass col c, f p.1 (u p) ≠ ⊤ := fun u ↦
    ⟨fun htop p hp ↦ htop (sum_eq_top_of_mem Finset.univ (Finset.mem_univ p)
      (fun q _ ↦ (hstrong q.1).1 (u q)) hp), fun hall ↦ sum_ne_top_of_forall _ fun p _ ↦ hall p⟩
  refine ⟨fun u hu v hv a b ha hb hab ↦ ?_, fun u hu v hv a b ha hb hab ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, hdom_iff] at hu hv ⊢
    exact fun p ↦ (hstrong p.1).2.1 (hu p) (hv p) ha hb hab
  · rw [Set.mem_ofPred_eq, hdom_iff] at hu hv
    have hcomb : ∀ p : colorClass col c, f p.1 ((a • u + b • v) p) ≠ ⊤ :=
      fun p ↦ (hstrong p.1).2.1 (hu p) (hv p) ha hb hab
    simp only [smul_eq_mul]
    rw [globalBlockObj_def, globalBlockObj_def, globalBlockObj_def,
      toReal_sum_ereal Finset.univ (fun p _ ↦ (hstrong p.1).1 _) (fun p _ ↦ hcomb p),
      toReal_sum_ereal Finset.univ (fun p _ ↦ (hstrong p.1).1 _) (fun p _ ↦ hu p),
      toReal_sum_ereal Finset.univ (fun p _ ↦ (hstrong p.1).1 _) (fun p _ ↦ hv p),
      PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hsc := (hstrong p.1).2.2 (hu p) (hv p) ha hb hab; simp only [smul_eq_mul] at hsc
    have hdiff := mul_le_mul_of_nonneg_right
      (show m / 2 ≤ μ p.1 / 2 by linarith [Finset.inf'_le μ p.2])
      (by positivity : 0 ≤ a * b * ‖u p - v p‖ ^ 2)
    rw [PiLp.sub_apply]; change (f p.1 (a • u p + b • v p)).toReal ≤ _
    change _ ≤ _ at hsc; linarith
end GlobalKktAndBridge
private lemma not_strongConvex_two_globalBlock_half_sq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {C : ℕ} (col : G.Coloring (Fin C)) (c : Fin C) (p₀ : colorClass col c) :
    ¬ TauCeti.IsStrongConvexEReal (2 : ℝ)
        (globalBlockObj col (fun (_ : V) (x : ℝ) ↦ ((x ^ 2 / 2 : ℝ) : EReal)) c) := by
  classical
  intro hsc2; set f : V → ℝ → EReal := fun _ x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
  let u : GlobalColorBlock col ℝ c := WithLp.toLp 2 fun p ↦ if p = p₀ then (2 : ℝ) else 0
  have hdom : ∀ w : GlobalColorBlock col ℝ c, globalBlockObj col f c w ≠ ⊤ := fun _ ↦
    sum_ne_top_of_forall _ fun _ _ ↦ EReal.coe_ne_top _
  have h := hsc2.2.2 (hdom 0) (hdom u) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hval : ∀ w : GlobalColorBlock col ℝ c,
      (globalBlockObj col f c w).toReal = ∑ p : colorClass col c, (w p) ^ 2 / 2 := fun w ↦ by
    rw [globalBlockObj_def, toReal_sum_ereal _ (fun _ _ ↦ EReal.coe_ne_bot _)
      (fun _ _ ↦ EReal.coe_ne_top _)]; simp
  have h0 : (globalBlockObj col f c 0).toReal = 0 := by rw [hval]; simp
  have hu : (globalBlockObj col f c u).toReal = 2 := by
    rw [hval, sum_univ_eq_single p₀ _ fun q hq ↦ by simp [u, hq]]; simp [u]; norm_num
  have hm : (globalBlockObj col f c ((1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • u)).toReal = 1 / 2 := by
    rw [hval, sum_univ_eq_single p₀ _ fun q hq ↦ by simp [u, hq]]; simp [u]
  have hnu : ‖u‖ ^ 2 = 4 := by
    rw [PiLp.norm_sq_eq_of_L2, sum_univ_eq_single p₀ _ fun q hq ↦ by simp [u, hq]]
    simp [u]; norm_num
  simp only [smul_eq_mul, zero_sub, norm_neg, h0, hu, hm, hnu] at h; norm_num at h
private lemma strongConvex_shift_half_sq (a : ℝ) :
    TauCeti.IsStrongConvexEReal (1 : ℝ) (fun u : ℝ ↦ (((u - a) ^ 2 / 2 : ℝ) : EReal)) := by
  refine TauCeti.isStrongConvexEReal_coe (strongConvexOn_iff_convex.mpr ?_)
  rw [show (fun u : ℝ ↦ (u - a) ^ 2 / 2 - 1 / 2 * ‖u‖ ^ 2) = fun u : ℝ ↦ -a * u + a ^ 2 / 2 by
    ext u; rw [Real.norm_eq_abs, sq_abs]; ring]
  exact ⟨convex_univ, fun u _ v _ t s _ _ hts ↦ by
    simp only [smul_eq_mul]; rw [show s = 1 - t by linarith]; ring_nf; exact le_rfl⟩
private def triLeafGraph : SimpleGraph (Fin 4) := SimpleGraph.fromRel
  (fun i j : Fin 4 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3))
private lemma triLeafGraph_connected : triLeafGraph.Connected :=
  SimpleGraph.Connected.mk fun i j ↦
    let h1 : ∀ k : Fin 4, triLeafGraph.Reachable k 1 := fun k ↦ by
      fin_cases k <;>
        first | exact .refl 1 | exact SimpleGraph.Adj.reachable (by simp [triLeafGraph])
    (h1 i).trans (h1 j).symm
private lemma inf'_const_one {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    s.inf' hs (fun _ ↦ (1 : ℝ)) = 1 :=
  le_antisymm (Finset.inf'_le _ hs.choose_spec) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
/-- **Counterexample for Theorem 3.6 (`Eq:ThmConditionRho`, `globalClass.tex` line 870)**:
on both `P_3` and the 4-node 3-colored triangle-plus-leaf graph, with `f p x = x^2 / 2` (`μ_p = 1`),
`globalBlockObj col f 0` is `1`-strongly convex (`min_{p ∈ C_0} μ_p = 1`) and **not** `2`-strongly
convex (`∑_{p ∈ C_0} μ_p = 2`). -/
theorem globalBlockObj_strongConvex_sum_counterexample :
    let f3 : Fin 3 → ℝ → EReal := fun _ x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
    let col3 : (pathGraph 3).Coloring (Fin 2) := SimpleGraph.Coloring.mk ![0, 1, 0] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] at hij ⊢)
    let G4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel
      (fun i j : Fin 4 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3))
    let f4 : Fin 4 → ℝ → EReal := fun _ x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
    let col4 : G4.Coloring (Fin 3) := SimpleGraph.Coloring.mk ![0, 1, 2, 0] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [G4] at hij ⊢)
    (pathGraph 3).Connected ∧ G4.Connected ∧
      (∀ p : Fin 3, TauCeti.IsStrongConvexEReal (1 : ℝ) (f3 p)) ∧
      (∀ p : Fin 4, TauCeti.IsStrongConvexEReal (1 : ℝ) (f4 p)) ∧
      (colorClass col3 0).card = 2 ∧ (colorClass col4 0).card = 2 ∧
      TauCeti.IsStrongConvexEReal (1 : ℝ) (globalBlockObj col3 f3 0) ∧
      ¬ TauCeti.IsStrongConvexEReal (2 : ℝ) (globalBlockObj col3 f3 0) ∧
      TauCeti.IsStrongConvexEReal (1 : ℝ) (globalBlockObj col4 f4 0) ∧
      ¬ TauCeti.IsStrongConvexEReal (2 : ℝ) (globalBlockObj col4 f4 0) := by
  intro f3 col3 G4 f4 col4
  have hsc : TauCeti.IsStrongConvexEReal (1 : ℝ) (fun x : ℝ ↦ ((x ^ 2 / 2 : ℝ) : EReal)) := by
    simpa only [sub_zero] using strongConvex_shift_half_sq 0
  have hcard3 : (colorClass col3 0).card = 2 := by
    rw [show colorClass col3 0 = {0, 2} by ext i; fin_cases i <;> decide]; decide
  have hcard4 : (colorClass col4 0).card = 2 := by
    rw [show colorClass col4 0 = {0, 3} by ext i; fin_cases i <;> decide]; decide
  have hne3 : (colorClass col3 0).Nonempty := Finset.card_pos.mp (by omega)
  have hne4 : (colorClass col4 0).Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨SimpleGraph.connected_pathGraph_add_one 2, triLeafGraph_connected, fun _ ↦ hsc,
    fun _ ↦ hsc, hcard3, hcard4,
    by simpa only [inf'_const_one _ hne3] using
      globalBlockObj_isStrongConvexEReal_inf col3 (fun _ ↦ hsc) 0 hne3,
    not_strongConvex_two_globalBlock_half_sq col3 0 ⟨0, by decide⟩,
    by simpa only [inf'_const_one _ hne4] using
      globalBlockObj_isStrongConvexEReal_inf col4 (fun _ ↦ hsc) 0 hne4,
    not_strongConvex_two_globalBlock_half_sq col4 0 ⟨0, by decide⟩⟩

section DadmmConvergenceThms
variable [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
/-- **D-ADMM Global Convergence — Strongly Convex Case (b)** (`Teo:GlobalConvergence`). -/
theorem dadmm_global_convergence_strongConvex (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (col : G.Coloring (Fin C)) {f : V → H → EReal} (hprop : ∀ p, TauCeti.IsProper (f p))
    (hconv : ∀ p, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2}) (hlsc : ∀ p, LowerSemicontinuous (f p))
    {ρ : ℝ} (hρ : 0 < ρ) {xStar : H} (hkkt : IsGlobalKKT f xStar) {x γ : ℕ → V → H}
    (hseq : IsDadmmSeq G col f ρ x γ) (hC2 : 2 ≤ C) {μ : V → ℝ} (hμ : ∀ p, 0 < μ p)
    (hstrong : ∀ p, TauCeti.IsStrongConvexEReal (μ p) (f p))
    (hbound : ∀ (c : Fin C) (hne : (colorClass col c).Nonempty),
      3 * ((C : ℝ) - 1) * ρ * (((colorClass col c).sup (fun p ↦ G.degree p) : ℕ) : ℝ) <
        2 * ((colorClass col c).inf' hne μ)) :
    IsGlobalMin f xStar ∧ ∀ p : V, Tendsto (fun k ↦ x k p) atTop (𝓝 xStar) := by
  classical
  obtain ⟨_, lam, _, _, hadmm⟩ :=
    (isDadmmSeq_iff_isMultiBlockAdmmSeq hG hcard col hprop hconv hlsc hρ x γ).mp hseq
  let μB : Fin C → ℝ := fun c ↦
    if hne : (colorClass col c).Nonempty then (colorClass col c).inf' hne μ else 1
  have hstrongB : ∀ c : Fin C, TauCeti.IsStrongConvexEReal (μB c) (globalBlockObj col f c) := by
    intro c; dsimp only [μB]; split_ifs with hne
    · exact globalBlockObj_isStrongConvexEReal_inf col hstrong c hne
    · have : IsEmpty (colorClass col c) := ⟨fun p ↦ by
        rw [Finset.not_nonempty_iff_eq_empty.mp hne] at p; exact Finset.notMem_empty p.1 p.2⟩
      rw [show globalBlockObj col f c = fun _ ↦ ((0 : ℝ) : EReal) by
        ext u; rw [globalBlockObj_def, Finset.univ_eq_empty, Finset.sum_empty]; rfl]
      exact TauCeti.isStrongConvexEReal_coe ⟨convex_univ, fun u _ v _ _ _ _ _ _ ↦ by
        rw [Subsingleton.elim u v]; simp⟩
  have hboundB : ∀ c : Fin C,
      3 * ((C : ℝ) - 1) * ρ * ‖globalBlockLinMap G col (H := H) c‖ ^ 2 < 2 * μB c := fun c ↦ by
    dsimp only [μB]; split_ifs with hne
    · have hC1 : (0 : ℝ) < 3 * ((C : ℝ) - 1) * ρ := by
        have hC_real : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC2
        have : (0 : ℝ) < (C : ℝ) - 1 := by linarith
        positivity
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (norm_globalBlockLinMap_sq_le G col H c) hC1.le) (hbound c hne)
    · have hnorm0 : ‖globalBlockLinMap G col (H := H) c‖ ^ 2 ≤ 0 := by
        have h := norm_globalBlockLinMap_sq_le G col H c
        rwa [show (colorClass col c).sup (fun p ↦ G.degree p) = 0 by
          rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; rfl, Nat.cast_zero] at h
      rw [le_antisymm hnorm0 (sq_nonneg _), mul_zero]; norm_num
  obtain ⟨_, _, _, _, hxS, _⟩ := Optimization.tendsto_of_isMultiBlockAdmmSeq_hanYuan hC2
    (fun c ↦ globalBlockObj_isProper col hprop c) (fun c ↦ globalBlockObj_lsc col hprop hlsc c)
    (fun c ↦ by dsimp only [μB]; split_ifs with hne
                · exact (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hμ p
                · exact one_pos)
    hstrongB hρ hboundB (exists_multiBlockKKT_of_isGlobalKKT hG col hkkt) hadmm
  refine ⟨isGlobalMin_of_isGlobalKKT hkkt, fun p ↦ ?_⟩
  simpa only [Function.comp_def, globalColorPackEquiv_apply] using
    ((PiLp.continuous_apply 2 (fun _ : colorClass col (col p) ↦ H)
      ⟨p, mem_colorClass.mpr rfl⟩).tendsto _).comp ((tendsto_pi_nhds.mp hxS) (col p))
/-- **D-ADMM Global Convergence (Chapter 3, Theorem 3.6, `Teo:GlobalConvergence`)**:
under Case (a) (`C = 2`) or Case (b) (`2 ≤ C`, strongly convex `f p`, and sharp color-class bound),
every node iterate `x k p` converges to a common global minimizer `xLim`. -/
theorem dadmm_global_convergence (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (col : G.Coloring (Fin C)) {f : V → H → EReal} (hprop : ∀ p, TauCeti.IsProper (f p))
    (hconv : ∀ p, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2}) (hlsc : ∀ p, LowerSemicontinuous (f p))
    {ρ : ℝ} (hρ : 0 < ρ) {xStar : H} (hkkt : IsGlobalKKT f xStar) {x γ : ℕ → V → H}
    (hseq : IsDadmmSeq G col f ρ x γ)
    (hcase : C = 2 ∨
      (2 ≤ C ∧ ∃ μ : V → ℝ, (∀ p, 0 < μ p) ∧
        (∀ p, TauCeti.IsStrongConvexEReal (μ p) (f p)) ∧
        ∀ (c : Fin C) (hne : (colorClass col c).Nonempty),
          3 * ((C : ℝ) - 1) * ρ * (((colorClass col c).sup (fun p ↦ G.degree p) : ℕ) : ℝ) <
            2 * ((colorClass col c).inf' hne μ))) :
    ∃ xLim : H, IsGlobalMin f xLim ∧ ∀ p : V, Tendsto (fun k ↦ x k p) atTop (𝓝 xLim) := by
  rcases hcase with rfl | ⟨hC2, μ, hμ, hstrong, hbound⟩
  · have : Nonempty V := hG.nonempty
    obtain ⟨_, lam, _, _, hadmm⟩ :=
      (isDadmmSeq_iff_isMultiBlockAdmmSeq hG hcard col hprop hconv hlsc hρ x γ).mp hseq
    obtain ⟨xLimB, _, hkktL, hminL, _, hxL, _⟩ := multiBlockAdmm_convergence_two
      (fun c ↦ globalBlockObj_isProper col hprop c)
      (fun c ↦ globalBlockObj_convex col hprop hconv c)
      (fun c ↦ globalBlockObj_lsc col hprop hlsc c)
      (fun c ↦ globalBlockLinMap_injective hG hcard col H c) hρ
      (exists_multiBlockKKT_of_isGlobalKKT hG col hkkt) hadmm
    let xLimV : V → H := (globalColorPackEquiv col).symm xLimB
    have hpack : globalColorPackEquiv col xLimV = xLimB :=
      (globalColorPackEquiv col).apply_symm_apply xLimB
    obtain ⟨xLim, hxLim_eq⟩ := (isGlobalEdgeConsensus_iff_exists_const hG).mp
      (isMultiBlockFeasible_globalBlockLinMap_iff.mp (hpack.symm ▸ hkktL.1))
    refine ⟨xLim, fun z ↦ ?_, fun p ↦ ?_⟩
    · have hmin_z := hminL.2 (globalColorPackEquiv col fun _ ↦ z)
        (isMultiBlockFeasible_globalBlockLinMap_iff.mpr fun _ _ _ ↦ rfl)
      rw [← hpack, multiBlockObj_globalBlockObj, multiBlockObj_globalBlockObj] at hmin_z
      rwa [show (∑ p : V, f p (xLimV p)) = globalObj f xLim from
        Finset.sum_congr rfl fun p _ ↦ by rw [hxLim_eq p]] at hmin_z
    · have hlim_p : xLimB (col p) ⟨p, mem_colorClass.mpr rfl⟩ = xLim := hxLim_eq p
      simpa only [Function.comp_def, globalColorPackEquiv_apply, hlim_p] using
        ((PiLp.continuous_apply 2 (fun _ : colorClass col (col p) ↦ H)
          ⟨p, mem_colorClass.mpr rfl⟩).tendsto _).comp ((tendsto_pi_nhds.mp hxL) (col p))
  · exact ⟨xStar, dadmm_global_convergence_strongConvex hG hcard col hprop hconv hlsc hρ hkkt hseq
      hC2 hμ hstrong hbound⟩
end DadmmConvergenceThms
/-- **Non-vacuity witness (Theorem 3.6, Case (a))**: on `P_3` with 2-coloring `0, 2 ↦ 0; 1 ↦ 1`,
non-strongly-convex `f p x = |x - p|`, and `ρ = 1`, `dadmmIter` converges to a global minimizer. -/
theorem dadmm_bipartite_path3_witness :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let col : G.Coloring (Fin 2) := SimpleGraph.Coloring.mk ![0, 1, 0] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [G, pathGraph_adj] at hij ⊢)
    let f : Fin 3 → ℝ → EReal := fun p x ↦ ((|x - (p.val : ℝ)| : ℝ) : EReal)
    let x : ℕ → Fin 3 → ℝ := fun k ↦ (dadmmIter G col f 1 k).1
    let γ : ℕ → Fin 3 → ℝ := fun k ↦ (dadmmIter G col f 1 k).2
    G.Connected ∧ (∀ p, ¬ TauCeti.IsStrongConvexEReal (1 : ℝ) (f p)) ∧
      IsDadmmSeq G col f 1 x γ ∧
      ∃ xLim : ℝ, IsGlobalMin f xLim ∧ ∀ p : Fin 3, Tendsto (fun k ↦ x k p) atTop (𝓝 xLim) := by
  intro G col f x γ; have hG : G.Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hconv : ∀ p : Fin 3, Convex ℝ {q : ℝ × ℝ | f p q.1 ≤ q.2} :=
    fun p q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul, f, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
      rw [show a * q₁.1 + b * q₂.1 - (p.val : ℝ) =
        a * (q₁.1 - (p.val : ℝ)) + b * (q₂.1 - (p.val : ℝ)) by
          rw [show b = 1 - a by linarith]; ring]
      have htri := (abs_add_le (a * (q₁.1 - (p.val : ℝ))) (b * (q₂.1 - (p.val : ℝ)))).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]); nlinarith
  have hnot_sc : ∀ p : Fin 3, ¬ TauCeti.IsStrongConvexEReal (1 : ℝ) (f p) := fun p hsc ↦ by
    have h := hsc.2.2 (show f p (p.val : ℝ) ≠ ⊤ by simp [f])
      (show f p ((p.val : ℝ) + 2) ≠ ⊤ by simp [f])
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f, EReal.toReal_coe, smul_eq_mul, Real.norm_eq_abs] at h
    rw [show (1 / 2 : ℝ) * (p.val : ℝ) + 1 / 2 * ((p.val : ℝ) + 2) - (p.val : ℝ) = 1 by ring,
      show (p.val : ℝ) + 2 - (p.val : ℝ) = 2 by ring,
      show (p.val : ℝ) - ((p.val : ℝ) + 2) = -2 by ring, sub_self] at h; norm_num at h
  have hkkt : IsGlobalKKT f (1 : ℝ) := ⟨![1, 0, -1], fun p ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [innerₗ_apply_apply, real_inner_eq_mul]; fin_cases p <;> dsimp only [f] <;>
      norm_num <;> linarith [le_abs_self z, neg_le_abs (z - 2)],
    by rw [Fin.sum_univ_three]; norm_num⟩
  have hseq := isDadmmSeq_dadmmIter G col f 1
  exact ⟨hG, hnot_sc, hseq, dadmm_global_convergence hG (by decide) col
    (fun _ ↦ TauCeti.isProper_coe _) hconv
    (fun _ ↦ (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous)
    one_pos hkkt hseq (Or.inl rfl)⟩
/-- **Non-vacuity witness (Theorem 3.6, Case (b))**: on the 4-node 3-colored triangle-plus-leaf
graph (`C_0 = {0, 3}`), `f p x = (x - p)^2 / 2` (`μ_p = 1`), and `ρ = 1 / 10`, `dadmmIter`
converges at every node to the unique global minimizer `3 / 2`. -/
theorem dadmm_threeColor_graph4_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel
      (fun i j : Fin 4 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3))
    let col : G.Coloring (Fin 3) := SimpleGraph.Coloring.mk ![0, 1, 2, 0] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [G] at hij ⊢)
    let f : Fin 4 → ℝ → EReal := fun p x ↦ (((x - (p.val : ℝ)) ^ 2 / 2 : ℝ) : EReal)
    let x : ℕ → Fin 4 → ℝ := fun k ↦ (dadmmIter G col f (1 / 10) k).1
    let γ : ℕ → Fin 4 → ℝ := fun k ↦ (dadmmIter G col f (1 / 10) k).2
    G.Connected ∧ (colorClass col 0).card = 2 ∧ IsDadmmSeq G col f (1 / 10) x γ ∧
      IsGlobalMin f (3 / 2 : ℝ) ∧ ∀ p : Fin 4, Tendsto (fun k ↦ x k p) atTop (𝓝 (3 / 2 : ℝ)) := by
  intro G col f x γ; have hG : G.Connected := triLeafGraph_connected
  have hcard0 : (colorClass col 0).card = 2 := by
    rw [show colorClass col 0 = {0, 3} by ext i; fin_cases i <;> decide]; decide
  have hstrong : ∀ p : Fin 4, TauCeti.IsStrongConvexEReal (1 : ℝ) (f p) :=
    fun p ↦ strongConvex_shift_half_sq (p.val : ℝ)
  have hkkt : IsGlobalKKT f (3 / 2 : ℝ) := ⟨fun p ↦ (3 / 2 : ℝ) - (p.val : ℝ), fun p ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [innerₗ_apply_apply, real_inner_eq_mul]; nlinarith [sq_nonneg (z - (3 / 2 : ℝ))],
    by rw [Fin.sum_univ_four]; norm_num⟩
  have hbound : ∀ (c : Fin 3) (hne : (colorClass col c).Nonempty),
      3 * ((3 : ℝ) - 1) * (1 / 10 : ℝ) * (((colorClass col c).sup (fun p ↦ G.degree p) : ℕ) : ℝ) <
        2 * ((colorClass col c).inf' hne fun _ ↦ (1 : ℝ)) := fun c hne ↦ by
    have hsup : (((colorClass col c).sup (fun p ↦ G.degree p) : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.sup_le fun p _ ↦ by
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_le_card fun j hj ↦
          Finset.mem_erase.mpr ⟨((mem_neighborFinset G p j).mp hj).ne', Finset.mem_univ j⟩).trans
          (by simp) : (colorClass col c).sup (fun p ↦ G.degree p) ≤ 3)
    rw [inf'_const_one]; linarith
  have hseq := isDadmmSeq_dadmmIter G col f (1 / 10)
  obtain ⟨hmin, hconv⟩ := dadmm_global_convergence_strongConvex hG (by decide) col
    (fun _ ↦ TauCeti.isProper_coe _)
    (fun p ↦ convex_epigraph_of_strongConvex_nonneg zero_le_one (hstrong p))
    (fun _ ↦ (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous)
    (by norm_num) hkkt hseq (by decide) (fun _ ↦ one_pos) hstrong hbound
  exact ⟨hG, hcard0, hseq, hmin, hconv⟩
end GlobalConvergenceAndErrata
end Papers.arxiv_1312_0263
end

