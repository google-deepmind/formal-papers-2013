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
public import Papers.arxiv_1312_0263.GraphSetup

/-!
# Baseline Distributed ADMM Algorithms (`arXiv:1312.0263v1`)

Formalization of the problem reformulations, algebraic derivations, 2-block ADMM reductions, and
dual variable updates for the three baseline distributed ADMM algorithms reviewed and derived in
João F. C. Mota's thesis *Communication-Efficient Algorithms For Distributed Optimization*
(`arXiv:1312.0263v1`, Public Domain), proved under standard Lean axioms.

## Main declarations

- **Algorithm 1 — Schizas et al. (`Alg:Schizas`, `Eq:RelatedWorkSchizasReformulation`,
  Appendix A.2)**: `closedNeighborFinset`,
  `card_closedNeighborFinset`,
  `sum_closedNeighborFinset_comm`,
  `schizas_consensus_iff`, `schizasAugLag`,
  `schizasTau`, `schizasMu`,
  `schizasEta`, `schizasZUpdate`,
  `schizasXCenter`, `schizasDualUpdate`,
  `isMinOn_schizasAugLag_z_iff`,
  `existsUnique_isMinOn_schizasAugLag_z`,
  `schizas_x_decoupling_iff`,
  `isMinOn_schizasAugLag_x_iff`,
  `existsUnique_isMinOn_schizasAugLag_x`,
  `schizasMu_dualUpdate`, `schizasEta_dualUpdate`.
- **Algorithm 2 — Zhu et al. (`Alg:Zhu`, `Eq:RelatedWorkZhuReformulation`, Appendix A.3)**:
  `zhu_consensus_iff`, `zhuAugLag`,
  `zhuEdgeTerm`, `zhuZUpdate`,
  `zhuLambdaUpdate`, `zhuEtaUpdate`,
  `isMinOn_zhuAugLag_z_iff`,
  `existsUnique_isMinOn_zhuAugLag_z`,
  `zhuLambdaUpdate_zUpdate`,
  `zhuEtaUpdate_zUpdate`,
  `zhuDualUpdate_symm`, `zhuZUpdate_of_symm`,
  `zhuLambdaUpdate_of_symm`,
  `zhuEtaUpdate_of_symm`, `zhuDualExt`,
  `zhuZSym`, `zhuMu`,
  `zhuEdgeTerm_eq_sum_nodes`, `zhuTau`,
  `zhuXCenterFromZ`, `isMinOn_zhuAugLag_x_iff`,
  `zhuMu_dualUpdate`, `algZhuTau`,
  `algZhuXStep`, `algZhuMuStep`,
  `algZhu_eq_twoBlock_admm`,
  `zhu_augLag_factor_two_counterexample`.
- **Algorithm 4 — Kekatos–Giannakis (`Alg:Kekatos`, `Eq:PartialReformulationEdge`,
  `Eq:PartialReformulationKekatos`, Appendix C)**: `VarEdge`,
  `varEdgeMk`, `kekatosCoord`,
  `kekatosEdgeCoord`, `kekatos_consensus_iff`,
  `kekatosAugLag`, `kekatosZUpdate`,
  `kekatosLambdaUpdate`,
  `isMinOn_kekatosAugLag_z_iff`,
  `existsUnique_isMinOn_kekatosAugLag_z`,
  `kekatosDualUpdate_symm`,
  `kekatosZUpdate_of_symm`,
  `kekatosLambdaUpdate_of_symm`,
  `sum_neighborFinset_inter_eq_sum_varNeighbors`,
  `kekatosGamma`, `kekatosV`,
  `kekatosNodeObj`,
  `kekatosAugLag_eq_sum_kekatosNodeObj`,
  `kekatos_x_decoupling_iff`,
  `kekatosGamma_dualUpdate`.

## Source correspondence

- `02-MainMatter/relatedWork.tex`: `Alg:Schizas`, `Eq:RelatedWorkSchizasReformulation`,
  `Alg:Zhu`, `Eq:RelatedWorkZhuReformulation`.
- `03-BackMatter/derivationRelatedWork.tex`: Appendix A.2 (`Eq:AppSchizasAugmentedLagrangian`–
  `Eq:AppSchizasX`) and Appendix A.3 (`Eq:AppZhuAugmentedLagrangian`–`Eq:AppZhuMuUpdate`).
- `02-MainMatter/partialClass.tex`: `Alg:Kekatos`, `Eq:PartialReformulationEdge`,
  `Eq:PartialReformulationKekatos`.
- `03-BackMatter/derivationRelatedWorkKekatos.tex`: Appendix C (`Eq:AppPartialReformulationKekatos`–
  `Eq:AppDerivationKekatosGamma`).

## Formalization notes

In `03-BackMatter/derivationRelatedWork.tex` (Eqs. (A.24)–(A.26)), Appendix A.3 applies
Lemma A.1(a) (Eq. (A.2)) without the missing factor of `2`, turning the edge term of `zhuAugLag`
(Eq. (A.8), with penalty `ρ` and symmetric duals) into twice its true value. The repaired identity
`zhuEdgeTerm_eq_sum_nodes` includes the factor `1` on the node sum (equivalently `ρ / 2` on the
quadratic terms). Consequently, `zhuAugLag` with penalty `ρ` yields step size `1 / (ρ * D_p)` and
dual step `ρ / 2` (`isMinOn_zhuAugLag_x_iff`, `zhuMu_dualUpdate`), whereas Algorithm 2 with
parameter `ρ` (using `1 / (2 * ρ * D_p)`) equals 2-block ADMM on `zhuAugLag` with penalty `2 * ρ`
(`algZhu_eq_twoBlock_admm`). The concrete counterexample `zhu_augLag_factor_two_counterexample`
exhibits the exact `2`-to-`1` discrepancy on `⊤ : SimpleGraph (Fin 2)`.
-/

@[expose] public section

namespace Papers.arxiv_1312_0263

open Finset SimpleGraph
open scoped BigOperators NNReal InnerProductSpace

/-! ### Private Helpers -/

private lemma coe_finset_sum_ereal {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma sum_ne_bot_of_forall {α : Type*} (s : Finset α) (f : α → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma sum_ne_top_of_forall {α : Type*} (s : Finset α) (f : α → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_ereal_add_coe_sum {α : Type*} (s : Finset α) (g : α → EReal) (h : α → ℝ) :
    (∑ i ∈ s, g i) + ((∑ i ∈ s, h i : ℝ) : EReal) = ∑ i ∈ s, (g i + ((h i : ℝ) : EReal)) := by
  rw [← coe_finset_sum_ereal, Finset.sum_add_distrib]

private lemma le_zero_of_ereal_add_coe_le {a : EReal} (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤)
    {r : ℝ} (hle : a + ((r : ℝ) : EReal) ≤ a) : r ≤ 0 := by
  rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle; linarith

private lemma isMinOn_ereal_add_const_iff {α : Type*} (c : EReal) (hc_bot : c ≠ ⊥)
    (hc_top : c ≠ ⊤) (g : α → EReal) (x : α) :
    IsMinOn (fun y ↦ c + g y) Set.univ x ↔ IsMinOn g Set.univ x := by
  simp only [isMinOn_univ_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ add_le_add le_rfl (h y)⟩
  have hy := h y
  rcases eq_or_ne (g y) ⊤ with hyt | hyt
  · rw [hyt]; exact le_top
  · rcases eq_or_ne (g x) ⊤ with hxt | hxt
    · rw [hxt, EReal.add_top_of_ne_bot hc_bot, top_le_iff] at hy
      exact absurd hy (EReal.add_ne_top hc_top hyt)
    · rcases eq_or_ne (g x) ⊥ with hxb | hxb
      · rw [hxb]; exact bot_le
      · rcases eq_or_ne (g y) ⊥ with hyb | hyb
        · rw [hyb, EReal.add_bot, le_bot_iff, EReal.add_eq_bot_iff] at hy
          exact absurd (hy.resolve_left hc_bot) hxb
        · rw [← EReal.coe_toReal hc_top hc_bot, ← EReal.coe_toReal hxt hxb,
            ← EReal.coe_toReal hyt hyb, ← EReal.coe_add, ← EReal.coe_add,
            EReal.coe_le_coe_iff] at hy
          rw [← EReal.coe_toReal hxt hxb, ← EReal.coe_toReal hyt hyb, EReal.coe_le_coe_iff]
          linarith

private lemma isMinOn_ereal_quad_iff {α : Type*} (c : EReal) (hc_bot : c ≠ ⊥) (hc_top : c ≠ ⊤)
    (g d : α → ℝ) (xStar : α) (hd0 : d xStar = 0) (hd : ∀ y, 0 ≤ d y)
    (hgap : ∀ y, g y = g xStar + d y) (x : α) :
    IsMinOn (fun y ↦ c + ((g y : ℝ) : EReal)) Set.univ x ↔ d x = 0 := by
  rw [isMinOn_ereal_add_const_iff c hc_bot hc_top (fun y ↦ (g y : EReal)) x]
  simp only [isMinOn_univ_iff, EReal.coe_le_coe_iff]
  refine ⟨fun hx ↦ le_antisymm ?_ (hd x), fun hdx y ↦ ?_⟩
  · have hle := hx xStar; rw [hgap x, hgap xStar, hd0, add_zero] at hle; linarith
  · rw [hgap x, hgap y, hdx, add_zero]; exact le_add_of_nonneg_right (hd y)

private lemma isMinOn_sum_ereal_iff {V : Type*} [Fintype V] {E : V → Type*}
    (g : ∀ p : V, E p → EReal) (hbot : ∀ p y, g p y ≠ ⊥) (htop : ∀ p, ∃ y, g p y ≠ ⊤)
    (u : ∀ p : V, E p) :
    IsMinOn (fun u' : ∀ p : V, E p ↦ ∑ p : V, g p (u' p)) Set.univ u ↔
      ∀ p : V, IsMinOn (g p) Set.univ (u p) := by
  classical
  simp only [isMinOn_univ_iff]
  refine ⟨fun hu ↦ ?_, fun hu u' ↦ Finset.sum_le_sum fun p _ ↦ hu p (u' p)⟩
  choose u₀ hu₀ using htop
  have hsum_top : (∑ p : V, g p (u p)) ≠ ⊤ :=
    ne_top_of_le_ne_top (sum_ne_top_of_forall Finset.univ _ fun p _ ↦ hu₀ p) (hu u₀)
  have hu_top : ∀ p : V, g p (u p) ≠ ⊤ := fun p hp ↦ hsum_top <| by
    rw [← Finset.add_sum_erase Finset.univ (fun q ↦ g q (u q)) (Finset.mem_univ p), hp]
    exact EReal.top_add_of_ne_bot (sum_ne_bot_of_forall _ _ fun q _ ↦ hbot q (u q))
  intro p v
  have hle := hu (Function.update u p v)
  have hupd_sum : ∑ q ∈ Finset.univ.erase p, g q (Function.update u p v q) =
      ∑ q ∈ Finset.univ.erase p, g q (u q) :=
    Finset.sum_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [← Finset.add_sum_erase Finset.univ (fun q ↦ g q (u q)) (Finset.mem_univ p),
    ← Finset.add_sum_erase Finset.univ (fun q ↦ g q (Function.update u p v q))
      (Finset.mem_univ p), Function.update_self, hupd_sum] at hle
  set R : EReal := ∑ q ∈ Finset.univ.erase p, g q (u q)
  have hR_bot : R ≠ ⊥ := sum_ne_bot_of_forall _ _ fun q _ ↦ hbot q (u q)
  have hR_top : R ≠ ⊤ := sum_ne_top_of_forall _ _ fun q _ ↦ hu_top q
  rcases eq_or_ne (g p v) ⊤ with hvt | hvt
  · rw [hvt]; exact le_top
  · rw [← EReal.coe_toReal (hu_top p) (hbot p (u p)), ← EReal.coe_toReal hvt (hbot p v),
      ← EReal.coe_toReal hR_top hR_bot, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    rw [← EReal.coe_toReal (hu_top p) (hbot p (u p)), ← EReal.coe_toReal hvt (hbot p v),
      EReal.coe_le_coe_iff]; linarith

private lemma sum_norm_sub_sq_add_inner {V H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : Finset V) {ρ d : ℝ} (hρ : ρ ≠ 0) (hd : d ≠ 0)
    (hcard : (s.card : ℝ) = d) (η : H) (z : V → H) (u : H) :
    let τ : ℝ := 1 / (ρ * d)
    let c : H := (1 / d) • ∑ j ∈ s, z j - τ • η
    ⟪η, u⟫_ℝ + (ρ / 2) * ∑ j ∈ s, ‖u - z j‖ ^ 2 =
      ‖c - u‖ ^ 2 / (2 * τ) + ((ρ / 2) * ∑ j ∈ s, ‖z j‖ ^ 2 - ‖c‖ ^ 2 / (2 * τ)) := by
  intro τ c
  have hinv : ∀ r : ℝ, r / (2 * τ) = (ρ * d / 2) * r := fun r ↦ by
    simp only [τ]; field_simp [hρ, hd]
  have hcoeff : (ρ * d) • c = ρ • ∑ j ∈ s, z j - η := by
    simp only [c, τ, smul_sub, smul_smul, mul_one_div_cancel (mul_ne_zero hρ hd), one_smul]
    rw [show (ρ * d) * (1 / d) = ρ by field_simp [hd]]
  have hsum : ∑ j ∈ s, ‖u - z j‖ ^ 2 =
      d * ‖u‖ ^ 2 - 2 * ⟪∑ j ∈ s, z j, u⟫_ℝ + ∑ j ∈ s, ‖z j‖ ^ 2 := by
    have ht : ∀ j : V, ‖u - z j‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪z j, u⟫_ℝ + ‖z j‖ ^ 2 := fun j ↦ by
      rw [norm_sub_sq_real, real_inner_comm (z j) u]
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard, ← Finset.mul_sum, ← sum_inner]
  have hid : (ρ * d / 2) * ‖u‖ ^ 2 - (ρ * d) * ⟪c, u⟫_ℝ =
      (ρ * d / 2) * ‖c - u‖ ^ 2 - (ρ * d / 2) * ‖c‖ ^ 2 := by rw [norm_sub_sq_real]; ring
  have hprod : (ρ / 2) * (d * ‖u‖ ^ 2 - 2 * ⟪∑ j ∈ s, z j, u⟫_ℝ + ∑ j ∈ s, ‖z j‖ ^ 2) =
      (ρ * d / 2) * ‖u‖ ^ 2 - ρ * ⟪∑ j ∈ s, z j, u⟫_ℝ + (ρ / 2) * ∑ j ∈ s, ‖z j‖ ^ 2 := by ring
  rw [← real_inner_smul_left, hcoeff, inner_sub_left, real_inner_smul_left] at hid
  rw [hsum, hinv (‖c - u‖ ^ 2), hinv (‖c‖ ^ 2)]; linarith

private lemma isMinOn_proximal_add_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → EReal} (hprop : TauCeti.IsProper φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (y u : H) :
    IsMinOn (fun z ↦ φ z + ((‖y - z‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) Set.univ u ↔
      u = TauCeti.proximalMap φ τ y := by
  set xStar := TauCeti.proximalMap φ τ y
  have hτ_real : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  refine ⟨fun hmin ↦ ?_, fun h z _ ↦ ?_⟩
  · have hstrong := TauCeti.apply_proximalMap_add_add_le_apply_add hprop hconv hlsc hτ y u
    have hnonpos := le_zero_of_ereal_add_coe_le
      (EReal.add_ne_bot_iff.mpr ⟨hprop.ne_bot xStar, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top (TauCeti.apply_proximalMap_ne_top hprop hconv hlsc hτ y)
        (EReal.coe_ne_top _)) (hstrong.trans (hmin (Set.mem_univ xStar)))
    have hsq0 : ‖u - xStar‖ ^ 2 / (2 * (τ : ℝ)) = 0 := le_antisymm hnonpos (by positivity)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp hsq0).resolve_right (by positivity))))
  · subst h
    exact (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity))).trans
      (TauCeti.apply_proximalMap_add_add_le_apply_add hprop hconv hlsc hτ y z)

/-! ### 1. Algorithm 1 — Schizas et al. (Appendix A.2) -/

section Schizas

section ClosedNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extended closed neighborhood $\mathcal{N}_p^+ = \mathcal{N}_p \cup \{p\}$ of vertex `p`. -/
def closedNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) : Finset V :=
  insert p (G.neighborFinset p)

lemma closedNeighborFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) :
    closedNeighborFinset G p = insert p (G.neighborFinset p) := rfl

@[simp, grind =]
lemma mem_closedNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] {p j : V} :
    j ∈ closedNeighborFinset G p ↔ j = p ∨ G.Adj p j := by simp [closedNeighborFinset]

lemma self_mem_closedNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) :
    p ∈ closedNeighborFinset G p := (mem_closedNeighborFinset G).mpr (Or.inl rfl)

/-- The cardinality of `closedNeighborFinset G p` equals `G.degree p + 1` (by `G.loopless`). -/
@[simp]
theorem card_closedNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) :
    (closedNeighborFinset G p).card = G.degree p + 1 := by
  rw [closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self p),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Summing edge quantities over closed neighborhoods commutes the node indices. -/
theorem sum_closedNeighborFinset_comm {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → M) :
    ∑ p : V, ∑ j ∈ closedNeighborFinset G p, a p j =
      ∑ p : V, ∑ j ∈ closedNeighborFinset G p, a j p := by
  have hsplit : ∀ f : V → V → M, ∑ p : V, ∑ j ∈ closedNeighborFinset G p, f p j =
      (∑ p : V, f p p) + ∑ p : V, ∑ j ∈ G.neighborFinset p, f p j := fun f ↦ by
    simp_rw [closedNeighborFinset_def]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_insert (G.notMem_neighborFinset_self p)
  rw [hsplit a, hsplit (fun p j ↦ a j p), sum_neighborFinset_comm G a]

/-- Closed-neighborhood consensus equivalence: on a connected graph `G`, `x p = z j` for every
`p` and `j ∈ closedNeighborFinset G p` holds if and only if `x` and `z` are both constant with a
common value `x₀`. -/
theorem schizas_consensus_iff {α : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (x z : V → α) :
    (∀ p : V, ∀ j ∈ closedNeighborFinset G p, x p = z j) ↔
      ∃ x₀ : α, (∀ p : V, x p = x₀) ∧ (∀ p : V, z p = x₀) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx, hz⟩ p j _ ↦ (hx p).trans (hz j).symm⟩
  obtain ⟨v₀⟩ := hG.nonempty
  have hxz : ∀ p : V, x p = z p := fun p ↦ h p p (self_mem_closedNeighborFinset G p)
  have hadj : ∀ u v : V, G.Adj u v → x u = x v := fun u v huv ↦
    (h u v ((mem_closedNeighborFinset G).mpr (Or.inr huv))).trans (hxz v).symm
  have hxconst : ∀ p : V, x p = x v₀ := fun p ↦ by
    obtain ⟨w⟩ := hG p v₀
    induction w with
    | nil => rfl
    | cons ha _ ih => exact (hadj _ _ ha).trans ih
  exact ⟨x v₀, hxconst, fun p ↦ (hxz p).symm.trans (hxconst p)⟩

end ClosedNeighborhood

/-- Dual multiplier update `λ'_{pj} = λ_{pj} + ρ • (x'_p - z'_j)` for 2-block ADMM on
`schizasAugLag`. -/
def schizasDualUpdate {V H : Type*} [Add H] [Sub H] [SMul ℝ H]
    (ρ : ℝ) (x' z' : V → H) (lam : V → V → H) (p j : V) : H :=
  lam p j + ρ • (x' p - z' j)

/-- Node-wise proximal step size `τ_p = 1 / (ρ * (D_p + 1))` on closed neighborhoods. -/
noncomputable def schizasTau {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (p : V) : ℝ :=
  1 / (ρ * ((G.degree p : ℝ) + 1))

section SchizasLinearDefs

variable {V H : Type*} [Fintype V] [DecidableEq V]

/-- Aggregated incoming dual sum `μ_p = ∑ j ∈ closedNeighborFinset G p, lam j p`. -/
def schizasMu [AddCommMonoid H] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : V → V → H) (p : V) : H :=
  ∑ j ∈ closedNeighborFinset G p, lam j p

/-- Aggregated outgoing dual sum `η_p = ∑ j ∈ closedNeighborFinset G p, lam p j`. -/
def schizasEta [AddCommMonoid H] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : V → V → H) (p : V) : H :=
  ∑ j ∈ closedNeighborFinset G p, lam p j

/-- Closed-form `z`-update minimizing `schizasAugLag` with respect to `z`. -/
noncomputable def schizasZUpdate [AddCommMonoid H] [Module ℝ H] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ρ : ℝ) (x : V → H) (lam : V → V → H) (p : V) : H :=
  schizasTau G ρ p • schizasMu G lam p +
    (1 / ((G.degree p : ℝ) + 1)) • ∑ j ∈ closedNeighborFinset G p, x j

/-- Proximal center for the decoupled `x`-update of `schizasAugLag`. -/
noncomputable def schizasXCenter [AddCommGroup H] [Module ℝ H] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ρ : ℝ) (z : V → H) (lam : V → V → H) (p : V) : H :=
  (1 / ((G.degree p : ℝ) + 1)) • ∑ j ∈ closedNeighborFinset G p, z j -
    schizasTau G ρ p • schizasEta G lam p

end SchizasLinearDefs

section SchizasADMM

variable {V H : Type*} [Fintype V] [DecidableEq V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-neighborhood augmented Lagrangian `L_ρ(z, x; lam)` with penalty parameter `ρ`. -/
noncomputable def schizasAugLag (f : V → H → EReal) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (x z : V → H) (lam : V → V → H) : EReal :=
  (∑ p : V, f p (x p)) +
    ((∑ p : V, ∑ j ∈ closedNeighborFinset G p,
      (⟪lam p j, x p - z j⟫_ℝ + (ρ / 2) * ‖x p - z j‖ ^ 2) : ℝ) : EReal)

lemma schizasAugLag_def (f : V → H → EReal) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (x z : V → H) (lam : V → V → H) :
    schizasAugLag f G ρ x z lam = (∑ p : V, f p (x p)) +
      ((∑ p : V, ∑ j ∈ closedNeighborFinset G p,
        (⟪lam p j, x p - z j⟫_ℝ + (ρ / 2) * ‖x p - z j‖ ^ 2) : ℝ) : EReal) := rfl

private lemma schizas_z_quad_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : ρ ≠ 0) (x z : V → H) (lam : V → V → H) :
    (∑ p : V, ∑ j ∈ closedNeighborFinset G p,
        (⟪lam p j, x p - z j⟫_ℝ + (ρ / 2) * ‖x p - z j‖ ^ 2)) =
      (∑ p : V, ∑ j ∈ closedNeighborFinset G p,
        (⟪lam p j, x p - schizasZUpdate G ρ x lam j⟫_ℝ +
          (ρ / 2) * ‖x p - schizasZUpdate G ρ x lam j‖ ^ 2)) +
      ∑ p : V, (ρ * ((G.degree p : ℝ) + 1) / 2) * ‖z p - schizasZUpdate G ρ x lam p‖ ^ 2 := by
  set zStar := schizasZUpdate G ρ x lam
  rw [sum_closedNeighborFinset_comm G (fun p j ↦ ⟪lam p j, x p - z j⟫_ℝ +
      (ρ / 2) * ‖x p - z j‖ ^ 2),
    sum_closedNeighborFinset_comm G (fun p j ↦ ⟪lam p j, x p - zStar j⟫_ℝ +
      (ρ / 2) * ‖x p - zStar j‖ ^ 2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hd_pos : (0 : ℝ) < (G.degree p : ℝ) + 1 := by positivity
  have hcard : ((closedNeighborFinset G p).card : ℝ) = (G.degree p : ℝ) + 1 := by
    rw [card_closedNeighborFinset]; push_cast; rfl
  have hz_eq : zStar p = (1 / ((G.degree p : ℝ) + 1)) • ∑ j ∈ closedNeighborFinset G p, x j -
      (1 / (ρ * ((G.degree p : ℝ) + 1))) • (-schizasMu G lam p) := by
    simp only [zStar, schizasZUpdate, schizasTau, smul_neg, sub_neg_eq_add, add_comm]
  have hnode : ∀ u : H, (∑ j ∈ closedNeighborFinset G p,
      (⟪lam j p, x j - u⟫_ℝ + (ρ / 2) * ‖x j - u‖ ^ 2)) =
      ‖zStar p - u‖ ^ 2 / (2 * (1 / (ρ * ((G.degree p : ℝ) + 1)))) +
        ((∑ j ∈ closedNeighborFinset G p, ⟪lam j p, x j⟫_ℝ) +
          (ρ / 2) * ∑ j ∈ closedNeighborFinset G p, ‖x j‖ ^ 2 -
          ‖zStar p‖ ^ 2 / (2 * (1 / (ρ * ((G.degree p : ℝ) + 1))))) := fun u ↦ by
    have h := sum_norm_sub_sq_add_inner (closedNeighborFinset G p) hρ hd_pos.ne' hcard
      (-schizasMu G lam p) x u
    dsimp only at h; rw [← hz_eq] at h
    have he : ∑ j ∈ closedNeighborFinset G p, (⟪lam j p, x j - u⟫_ℝ + (ρ / 2) * ‖x j - u‖ ^ 2) =
        (⟪-schizasMu G lam p, u⟫_ℝ + (ρ / 2) * ∑ j ∈ closedNeighborFinset G p, ‖u - x j‖ ^ 2) +
          ∑ j ∈ closedNeighborFinset G p, ⟪lam j p, x j⟫_ℝ := by
      simp_rw [inner_sub_right, norm_sub_rev (x _) u, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← sum_inner, ← Finset.mul_sum, inner_neg_left, schizasMu]; ring
    linarith
  have h0 := hnode (z p); have h1 := hnode (zStar p)
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, zero_add] at h1
  have hdiv : ‖zStar p - z p‖ ^ 2 / (2 * (1 / (ρ * ((G.degree p : ℝ) + 1)))) =
      (ρ * ((G.degree p : ℝ) + 1) / 2) * ‖z p - zStar p‖ ^ 2 := by
    rw [norm_sub_rev]; field_simp [hρ, hd_pos.ne']
  rw [hdiv] at h0; linarith

/-- Characterization of global minimizers of `z ↦ schizasAugLag f G ρ x z lam` for `0 < ρ` and
finite `f p (x p)`. -/
theorem isMinOn_schizasAugLag_z_iff (f : V → H → EReal) (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (x z : V → H) (lam : V → V → H)
    (hbot : ∀ p : V, f p (x p) ≠ ⊥) (htop : ∀ p : V, f p (x p) ≠ ⊤) :
    IsMinOn (fun z' ↦ schizasAugLag f G ρ x z' lam) Set.univ z ↔
      z = schizasZUpdate G ρ x lam := by
  set zStar := schizasZUpdate G ρ x lam
  simp_rw [schizasAugLag_def]
  let d : (V → H) → ℝ := fun z' ↦
    ∑ p : V, (ρ * ((G.degree p : ℝ) + 1) / 2) * ‖z' p - zStar p‖ ^ 2
  rw [isMinOn_ereal_quad_iff _ (sum_ne_bot_of_forall _ _ fun p _ ↦ hbot p)
    (sum_ne_top_of_forall _ _ fun p _ ↦ htop p) _ d zStar (by simp [d])
    (fun z' ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    (fun z' ↦ schizas_z_quad_identity G hρ.ne' x z' lam) z]
  refine ⟨fun hdz ↦ funext fun p ↦ ?_, fun h ↦ by subst h; simp [d]⟩
  have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    mul_nonneg (by positivity) (sq_nonneg _)).mp hdz p (Finset.mem_univ p)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hp).resolve_left (by positivity))))

/-- Existence and uniqueness of the global minimizer of `z ↦ schizasAugLag f G ρ x z lam` for
`0 < ρ` and finite `f p (x p)`. -/
theorem existsUnique_isMinOn_schizasAugLag_z (f : V → H → EReal) (G : SimpleGraph V)
    [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ) (x : V → H) (lam : V → V → H)
    (hbot : ∀ p : V, f p (x p) ≠ ⊥) (htop : ∀ p : V, f p (x p) ≠ ⊤) :
    ∃! z : V → H, IsMinOn (fun z' ↦ schizasAugLag f G ρ x z' lam) Set.univ z :=
  ⟨schizasZUpdate G ρ x lam, (isMinOn_schizasAugLag_z_iff f G hρ x _ lam hbot htop).mpr rfl,
    fun z hz ↦ (isMinOn_schizasAugLag_z_iff f G hρ x z lam hbot htop).mp hz⟩

private lemma schizas_x_node_quad_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : ρ ≠ 0) (z : V → H) (lam : V → V → H) (p : V) (u : H) :
    (∑ j ∈ closedNeighborFinset G p,
        (⟪lam p j, u - z j⟫_ℝ + (ρ / 2) * ‖u - z j‖ ^ 2)) =
      ‖schizasXCenter G ρ z lam p - u‖ ^ 2 / (2 * schizasTau G ρ p) +
        ((ρ / 2) * ∑ j ∈ closedNeighborFinset G p, ‖z j‖ ^ 2 -
          ∑ j ∈ closedNeighborFinset G p, ⟪lam p j, z j⟫_ℝ -
          ‖schizasXCenter G ρ z lam p‖ ^ 2 / (2 * schizasTau G ρ p)) := by
  have hd_pos : (0 : ℝ) < (G.degree p : ℝ) + 1 := by positivity
  have hcard : ((closedNeighborFinset G p).card : ℝ) = (G.degree p : ℝ) + 1 := by
    rw [card_closedNeighborFinset]; push_cast; rfl
  have h := sum_norm_sub_sq_add_inner (closedNeighborFinset G p) hρ hd_pos.ne' hcard
    (schizasEta G lam p) z u
  have he : ∑ j ∈ closedNeighborFinset G p, (⟪lam p j, u - z j⟫_ℝ + (ρ / 2) * ‖u - z j‖ ^ 2) =
      (⟪schizasEta G lam p, u⟫_ℝ + (ρ / 2) * ∑ j ∈ closedNeighborFinset G p, ‖u - z j‖ ^ 2) -
        ∑ j ∈ closedNeighborFinset G p, ⟪lam p j, z j⟫_ℝ := by
    simp_rw [inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← sum_inner,
      ← Finset.mul_sum, schizasEta]; ring
  change _ = _ at h; rw [← schizasTau, ← schizasXCenter] at h; linarith

/-- Node-wise decoupling equivalence for minimizing `schizasAugLag` with respect to `x` when
`0 < ρ` and each `f p` is proper. -/
theorem schizas_x_decoupling_iff (f : V → H → EReal) (G : SimpleGraph V)
    [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ) (z : V → H) (lam : V → V → H)
    (hprop : ∀ p : V, TauCeti.IsProper (f p)) (x : V → H) :
    IsMinOn (fun x' ↦ schizasAugLag f G ρ x' z lam) Set.univ x ↔
      ∀ p : V, IsMinOn (fun u ↦ f p u +
        ((‖schizasXCenter G ρ z lam p - u‖ ^ 2 /
          (2 * (Real.toNNReal (schizasTau G ρ p) : ℝ)) : ℝ) : EReal)) Set.univ (x p) := by
  let c : V → ℝ := fun p ↦ (ρ / 2) * ∑ j ∈ closedNeighborFinset G p, ‖z j‖ ^ 2 -
    ∑ j ∈ closedNeighborFinset G p, ⟪lam p j, z j⟫_ℝ -
    ‖schizasXCenter G ρ z lam p‖ ^ 2 / (2 * schizasTau G ρ p)
  have htau_nn : ∀ p : V, (Real.toNNReal (schizasTau G ρ p) : ℝ) = schizasTau G ρ p := fun p ↦
    Real.coe_toNNReal _ (by unfold schizasTau; positivity)
  have hrew : ∀ x' : V → H, schizasAugLag f G ρ x' z lam =
      ((∑ p : V, c p : ℝ) : EReal) + ∑ p : V, (f p (x' p) +
        ((‖schizasXCenter G ρ z lam p - x' p‖ ^ 2 /
          (2 * (Real.toNNReal (schizasTau G ρ p) : ℝ)) : ℝ) : EReal)) := fun x' ↦ by
    rw [schizasAugLag_def]
    have hsum_q : (∑ p : V, ∑ j ∈ closedNeighborFinset G p,
        (⟪lam p j, x' p - z j⟫_ℝ + (ρ / 2) * ‖x' p - z j‖ ^ 2)) =
        (∑ p : V, ‖schizasXCenter G ρ z lam p - x' p‖ ^ 2 /
          (2 * (Real.toNNReal (schizasTau G ρ p) : ℝ))) + ∑ p : V, c p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [htau_nn p]; exact schizas_x_node_quad_identity G hρ.ne' z lam p (x' p)
    rw [hsum_q, EReal.coe_add, ← add_assoc, ← sum_ereal_add_coe_sum Finset.univ (fun p ↦ f p (x' p))
      (fun p ↦ ‖schizasXCenter G ρ z lam p - x' p‖ ^ 2 /
        (2 * (Real.toNNReal (schizasTau G ρ p) : ℝ))), add_comm ((∑ p : V, c p : ℝ) : EReal)]
  simp_rw [hrew]
  rw [isMinOn_ereal_add_const_iff _ (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  exact isMinOn_sum_ereal_iff
    (fun p u ↦ f p u + ((‖schizasXCenter G ρ z lam p - u‖ ^ 2 /
      (2 * (Real.toNNReal (schizasTau G ρ p) : ℝ)) : ℝ) : EReal))
    (fun p u ↦ EReal.add_ne_bot_iff.mpr ⟨(hprop p).ne_bot u, EReal.coe_ne_bot _⟩)
    (fun p ↦ let ⟨u₀, hu₀⟩ := (hprop p).exists_ne_top
      ⟨u₀, EReal.add_ne_top hu₀ (EReal.coe_ne_top _)⟩) x

/-- Characterization of global minimizers of `x ↦ schizasAugLag f G ρ x z lam` via node-wise
`TauCeti.proximalMap`. -/
theorem isMinOn_schizasAugLag_x_iff [CompleteSpace H] (f : V → H → EReal) (G : SimpleGraph V)
    [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ) (z : V → H) (lam : V → V → H)
    (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p)) (x : V → H) :
    IsMinOn (fun x' ↦ schizasAugLag f G ρ x' z lam) Set.univ x ↔
      x = fun p ↦ TauCeti.proximalMap (f p) (Real.toNNReal (schizasTau G ρ p))
        (schizasXCenter G ρ z lam p) := by
  rw [schizas_x_decoupling_iff f G hρ z lam hprop x]
  have hnode : ∀ p : V, IsMinOn (fun u ↦ f p u +
      ((‖schizasXCenter G ρ z lam p - u‖ ^ 2 /
        (2 * (Real.toNNReal (schizasTau G ρ p) : ℝ)) : ℝ) : EReal)) Set.univ (x p) ↔
      x p = TauCeti.proximalMap (f p) (Real.toNNReal (schizasTau G ρ p))
        (schizasXCenter G ρ z lam p) := fun p ↦
    isMinOn_proximal_add_iff (hprop p) (hconv p) (hlsc p)
      (Real.toNNReal_pos.mpr (by unfold schizasTau; positivity)) (schizasXCenter G ρ z lam p) (x p)
  simp_rw [hnode, funext_iff]

/-- Existence and uniqueness of the global minimizer of `x ↦ schizasAugLag f G ρ x z lam` for
proper convex lower-semicontinuous `f p` and `0 < ρ`. -/
theorem existsUnique_isMinOn_schizasAugLag_x [CompleteSpace H] (f : V → H → EReal)
    (G : SimpleGraph V) [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ) (z : V → H)
    (lam : V → V → H) (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p)) :
    ∃! x : V → H, IsMinOn (fun x' ↦ schizasAugLag f G ρ x' z lam) Set.univ x :=
  ⟨fun p ↦ TauCeti.proximalMap (f p) (Real.toNNReal (schizasTau G ρ p))
      (schizasXCenter G ρ z lam p),
    (isMinOn_schizasAugLag_x_iff f G hρ z lam hprop hconv hlsc _).mpr rfl,
    fun x hx ↦ (isMinOn_schizasAugLag_x_iff f G hρ z lam hprop hconv hlsc x).mp hx⟩

end SchizasADMM

section SchizasDualUpdate

variable {V H : Type*} [Fintype V] [DecidableEq V] [AddCommGroup H] [Module ℝ H]

private lemma schizas_dual_sum_helper (G : SimpleGraph V) [DecidableRel G.Adj] {ρ : ℝ}
    (hρ : 0 < ρ) (u : V → H) (v : H) (p : V) :
    ρ • ∑ j ∈ closedNeighborFinset G p, (u j - v) =
      (1 / schizasTau G ρ p) •
        ((1 / ((G.degree p : ℝ) + 1)) • ∑ j ∈ closedNeighborFinset G p, u j - v) := by
  have hd_pos : (0 : ℝ) < (G.degree p : ℝ) + 1 := by positivity
  have htau_mul : (ρ * ((G.degree p : ℝ) + 1)) * schizasTau G ρ p = 1 :=
    mul_one_div_cancel (mul_ne_zero hρ.ne' hd_pos.ne')
  have htau_ne : schizasTau G ρ p ≠ 0 := right_ne_zero_of_mul_eq_one htau_mul
  have htau_inv : 1 / schizasTau G ρ p = ρ * ((G.degree p : ℝ) + 1) :=
    (div_eq_iff htau_ne).mpr htau_mul.symm
  have hcard : ((closedNeighborFinset G p).card : ℝ) = (G.degree p : ℝ) + 1 := by
    rw [card_closedNeighborFinset]; push_cast; rfl
  rw [htau_inv, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard]
  conv_lhs => rw [smul_sub, smul_smul]
  conv_rhs =>
    rw [smul_sub, smul_smul, show (ρ * ((G.degree p : ℝ) + 1)) * (1 / ((G.degree p : ℝ) + 1)) =
      ρ by field_simp [hd_pos.ne']]

/-- Aggregated incoming dual update formula for `schizasMu` under `schizasDualUpdate` when
`0 < ρ`. -/
theorem schizasMu_dualUpdate (G : SimpleGraph V) [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ)
    (x' z' : V → H) (lam : V → V → H) (p : V) :
    schizasMu G (schizasDualUpdate ρ x' z' lam) p =
      schizasMu G lam p + (1 / schizasTau G ρ p) •
        ((1 / ((G.degree p : ℝ) + 1)) • ∑ j ∈ closedNeighborFinset G p, x' j - z' p) := by
  simp only [schizasMu, schizasDualUpdate, Finset.sum_add_distrib, ← smul_sum]
  rw [schizas_dual_sum_helper G hρ x' (z' p) p]

/-- Aggregated outgoing dual update formula for `schizasEta` under `schizasDualUpdate` when
`0 < ρ`. -/
theorem schizasEta_dualUpdate (G : SimpleGraph V) [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ)
    (x' z' : V → H) (lam : V → V → H) (p : V) :
    schizasEta G (schizasDualUpdate ρ x' z' lam) p =
      schizasEta G lam p + (1 / schizasTau G ρ p) •
        (x' p - (1 / ((G.degree p : ℝ) + 1)) • ∑ j ∈ closedNeighborFinset G p, z' j) := by
  have h := schizas_dual_sum_helper G hρ z' (x' p) p
  have hneg : ∑ j ∈ closedNeighborFinset G p, (x' p - z' j) =
      -∑ j ∈ closedNeighborFinset G p, (z' j - x' p) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (neg_sub _ _).symm
  simp only [schizasEta, schizasDualUpdate, Finset.sum_add_distrib, ← smul_sum]
  rw [hneg, smul_neg, h, ← smul_neg, neg_sub]

end SchizasDualUpdate

end Schizas

/-! ### 2. Algorithm 2 — Zhu et al. (Appendix A.3) -/

section Zhu

section ZhuEdgeOps

variable {V H : Type*} [LinearOrder V]

/-- Oriented-edge consensus equivalence: on a connected graph `G`, `x e.1.1 = z e` and
`x e.1.2 = z e` along every oriented edge `e` holds if and only if `x` and `z` are both constant
with a common value `x₀`. -/
theorem zhu_consensus_iff {α : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (x : V → α) (z : OrientedEdge G → α) :
    (∀ e : OrientedEdge G, x e.1.1 = z e ∧ x e.1.2 = z e) ↔
      ∃ x₀ : α, (∀ p : V, x p = x₀) ∧ (∀ e : OrientedEdge G, z e = x₀) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx, hz⟩ e ↦
    ⟨(hx e.1.1).trans (hz e).symm, (hx e.1.2).trans (hz e).symm⟩⟩
  obtain ⟨v₀⟩ := hG.nonempty
  have hadj : ∀ u v : V, G.Adj u v → x u = x v := fun u v huv ↦ by
    rcases lt_or_gt_of_ne huv.ne with hlt | hlt
    · have he := h ⟨(u, v), hlt, huv⟩; exact he.1.trans he.2.symm
    · have he := h ⟨(v, u), hlt, huv.symm⟩; exact he.2.trans he.1.symm
  have hxconst : ∀ p : V, x p = x v₀ := fun p ↦ by
    obtain ⟨w⟩ := hG p v₀
    induction w with
    | nil => rfl
    | cons ha _ ih => exact (hadj _ _ ha).trans ih
  exact ⟨x v₀, hxconst, fun e ↦ (h e).1.symm.trans (hxconst e.1.1)⟩

/-- Directed vertex-pair extension of oriented-edge multipliers `(lam, eta)`, returning
`lam ⟨(i, j), _⟩` for `i < j`, `eta ⟨(j, i), _⟩` for `j < i`, and `0` off edges of `G`. -/
def zhuDualExt [Zero H] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam eta : OrientedEdge G → H) (i j : V) : H :=
  if h : i < j ∧ G.Adj i j then lam ⟨(i, j), h⟩
  else if h' : j < i ∧ G.Adj j i then eta ⟨(j, i), h'⟩ else 0

/-- Symmetric extension of edge variable `z : OrientedEdge G → H` to all vertex pairs. -/
def zhuZSym [Zero H] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : OrientedEdge G → H) (i j : V) : H :=
  if h : i < j ∧ G.Adj i j then z ⟨(i, j), h⟩
  else if h' : j < i ∧ G.Adj j i then z ⟨(j, i), h'⟩ else 0

private lemma zhuDualExt_fst_snd [Zero H] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam eta : OrientedEdge G → H) (e : OrientedEdge G) :
    zhuDualExt G lam eta e.1.1 e.1.2 = lam e := by simp [zhuDualExt, e.lt, e.adj]

private lemma zhuDualExt_snd_fst [Zero H] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam eta : OrientedEdge G → H) (e : OrientedEdge G) :
    zhuDualExt G lam eta e.1.2 e.1.1 = eta e := by
  have hnot : ¬ (e.1.2 < e.1.1 ∧ G.Adj e.1.2 e.1.1) := fun h ↦ lt_asymm e.lt h.1
  simp [zhuDualExt, hnot, e.lt, e.adj]

private lemma zhuZSym_fst_snd [Zero H] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : OrientedEdge G → H) (e : OrientedEdge G) :
    zhuZSym G z e.1.1 e.1.2 = z e := by simp [zhuZSym, e.lt, e.adj]

private lemma zhuZSym_symm [Zero H] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : OrientedEdge G → H) (i j : V) : zhuZSym G z i j = zhuZSym G z j i := by
  by_cases h₁ : i < j ∧ G.Adj i j
  · simp [zhuZSym, h₁, lt_asymm h₁.1, h₁.2.symm]
  · by_cases h₂ : j < i ∧ G.Adj j i
    · simp [zhuZSym, h₂, lt_asymm h₂.1, h₂.2.symm]
    · simp [zhuZSym, h₁, h₂]

/-- Closed-form oriented-edge `z`-update
`(1 / (2 * ρ)) • (lam e + eta e) + (1 / 2) • (x e.1.1 + x e.1.2)`. -/
noncomputable def zhuZUpdate [AddCommMonoid H] [Module ℝ H] {G : SimpleGraph V}
    (ρ : ℝ) (x : V → H) (lam eta : OrientedEdge G → H) (e : OrientedEdge G) : H :=
  (1 / (2 * ρ)) • (lam e + eta e) + (1 / 2 : ℝ) • (x e.1.1 + x e.1.2)

/-- Under multiplier antisymmetry `lam e + eta e = 0`, `zhuZUpdate` simplifies to the endpoint
average `(1 / 2) • (x e.1.1 + x e.1.2)`. -/
theorem zhuZUpdate_of_symm [AddCommMonoid H] [Module ℝ H] {G : SimpleGraph V} (ρ : ℝ) (x : V → H)
    {lam eta : OrientedEdge G → H} (hsym : ∀ e : OrientedEdge G, lam e + eta e = 0)
    (e : OrientedEdge G) :
    zhuZUpdate ρ x lam eta e = (1 / 2 : ℝ) • (x e.1.1 + x e.1.2) := by simp [zhuZUpdate, hsym e]

variable [AddCommGroup H] [Module ℝ H]

/-- Oriented-edge tail multiplier update `lam e + ρ • (x' e.1.1 - z' e)`. -/
def zhuLambdaUpdate {G : SimpleGraph V} (ρ : ℝ) (x' : V → H)
    (z' lam : OrientedEdge G → H) (e : OrientedEdge G) : H :=
  lam e + ρ • (x' e.1.1 - z' e)

/-- Oriented-edge head multiplier update `eta e + ρ • (x' e.1.2 - z' e)`. -/
def zhuEtaUpdate {G : SimpleGraph V} (ρ : ℝ) (x' : V → H)
    (z' eta : OrientedEdge G → H) (e : OrientedEdge G) : H :=
  eta e + ρ • (x' e.1.2 - z' e)

/-- Simplified expression for `zhuLambdaUpdate` after substituting `zhuZUpdate` when `ρ ≠ 0`. -/
theorem zhuLambdaUpdate_zUpdate {G : SimpleGraph V} {ρ : ℝ} (hρ : ρ ≠ 0)
    (x' : V → H) (lam eta : OrientedEdge G → H) (e : OrientedEdge G) :
    zhuLambdaUpdate ρ x' (zhuZUpdate ρ x' lam eta) lam e =
      (1 / 2 : ℝ) • (lam e - eta e) + (ρ / 2) • (x' e.1.1 - x' e.1.2) := by
  simp only [zhuLambdaUpdate, zhuZUpdate, smul_sub, smul_add, smul_smul]
  rw [show ρ * (1 / (2 * ρ)) = 1 / 2 by field_simp [hρ]]; module

/-- Simplified expression for `zhuEtaUpdate` after substituting `zhuZUpdate` when `ρ ≠ 0`. -/
theorem zhuEtaUpdate_zUpdate {G : SimpleGraph V} {ρ : ℝ} (hρ : ρ ≠ 0)
    (x' : V → H) (lam eta : OrientedEdge G → H) (e : OrientedEdge G) :
    zhuEtaUpdate ρ x' (zhuZUpdate ρ x' lam eta) eta e =
      (1 / 2 : ℝ) • (eta e - lam e) + (ρ / 2) • (x' e.1.2 - x' e.1.1) := by
  simp only [zhuEtaUpdate, zhuZUpdate, smul_sub, smul_add, smul_smul]
  rw [show ρ * (1 / (2 * ρ)) = 1 / 2 by field_simp [hρ]]; module

/-- Antisymmetry invariant `lam' e + eta' e = 0` established after one `zhuZUpdate` and dual
multiplier step when `ρ ≠ 0`. -/
theorem zhuDualUpdate_symm {G : SimpleGraph V} {ρ : ℝ} (hρ : ρ ≠ 0)
    (x' : V → H) (lam eta : OrientedEdge G → H) (e : OrientedEdge G) :
    zhuLambdaUpdate ρ x' (zhuZUpdate ρ x' lam eta) lam e +
      zhuEtaUpdate ρ x' (zhuZUpdate ρ x' lam eta) eta e = 0 := by
  rw [zhuLambdaUpdate_zUpdate hρ, zhuEtaUpdate_zUpdate hρ]; module

/-- Under multiplier antisymmetry `lam e + eta e = 0` and `ρ ≠ 0`, `zhuLambdaUpdate` simplifies to
`lam e + (ρ / 2) • (x' e.1.1 - x' e.1.2)`. -/
theorem zhuLambdaUpdate_of_symm {G : SimpleGraph V} {ρ : ℝ} (hρ : ρ ≠ 0) (x' : V → H)
    {lam eta : OrientedEdge G → H} (hsym : ∀ e : OrientedEdge G, lam e + eta e = 0)
    (e : OrientedEdge G) :
    zhuLambdaUpdate ρ x' (zhuZUpdate ρ x' lam eta) lam e =
      lam e + (ρ / 2) • (x' e.1.1 - x' e.1.2) := by
  rw [zhuLambdaUpdate_zUpdate hρ, eq_neg_of_add_eq_zero_right (hsym e), sub_neg_eq_add,
    ← two_smul ℝ (lam e), smul_smul]; norm_num

/-- Under multiplier antisymmetry `lam e + eta e = 0` and `ρ ≠ 0`, `zhuEtaUpdate` simplifies to
`eta e + (ρ / 2) • (x' e.1.2 - x' e.1.1)`. -/
theorem zhuEtaUpdate_of_symm {G : SimpleGraph V} {ρ : ℝ} (hρ : ρ ≠ 0) (x' : V → H)
    {lam eta : OrientedEdge G → H} (hsym : ∀ e : OrientedEdge G, lam e + eta e = 0)
    (e : OrientedEdge G) :
    zhuEtaUpdate ρ x' (zhuZUpdate ρ x' lam eta) eta e =
      eta e + (ρ / 2) • (x' e.1.2 - x' e.1.1) := by
  rw [zhuEtaUpdate_zUpdate hρ, eq_neg_of_add_eq_zero_left (hsym e), sub_neg_eq_add,
    ← two_smul ℝ (eta e), smul_smul]; norm_num

end ZhuEdgeOps

section ZhuADMM

variable {V H : Type*} [Fintype V] [LinearOrder V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Oriented-edge dual and quadratic penalty sum with parameter `ρ`. -/
noncomputable def zhuEdgeTerm (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : ℝ)
    (x : V → H) (z lam eta : OrientedEdge G → H) : ℝ :=
  ∑ e : OrientedEdge G,
    (⟪lam e, x e.1.1 - z e⟫_ℝ + ⟪eta e, x e.1.2 - z e⟫_ℝ +
      (ρ / 2) * ‖x e.1.1 - z e‖ ^ 2 + (ρ / 2) * ‖x e.1.2 - z e‖ ^ 2)

/-- Oriented-edge consensus augmented Lagrangian `L_ρ(x, z; lam, eta)` with penalty parameter
`ρ`. -/
noncomputable def zhuAugLag (f : V → H → EReal) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (x : V → H) (z lam eta : OrientedEdge G → H) : EReal :=
  (∑ p : V, f p (x p)) + ((zhuEdgeTerm G ρ x z lam eta : ℝ) : EReal)

lemma zhuAugLag_def (f : V → H → EReal) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (x : V → H) (z lam eta : OrientedEdge G → H) :
    zhuAugLag f G ρ x z lam eta =
      (∑ p : V, f p (x p)) + ((zhuEdgeTerm G ρ x z lam eta : ℝ) : EReal) := rfl

private lemma zhu_z_quad_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : V → H) (z lam eta : OrientedEdge G → H) :
    zhuEdgeTerm G ρ x z lam eta =
      zhuEdgeTerm G ρ x (zhuZUpdate ρ x lam eta) lam eta +
        ∑ e : OrientedEdge G, ρ * ‖z e - zhuZUpdate ρ x lam eta e‖ ^ 2 := by
  set zStar := zhuZUpdate ρ x lam eta
  simp only [zhuEdgeTerm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hlin : (2 * ρ) • zStar e - (lam e + eta e + ρ • (x e.1.1 + x e.1.2)) = 0 := by
    simp only [zStar, zhuZUpdate, smul_add, smul_smul,
      mul_one_div_cancel (mul_ne_zero two_ne_zero hρ), one_smul]
    rw [show (2 * ρ) * (1 / 2 : ℝ) = ρ by ring]; abel
  have hkill : ⟪z e - zStar e, (2 * ρ) • zStar e - (lam e + eta e + ρ • (x e.1.1 + x e.1.2))⟫_ℝ =
      0 := by rw [hlin, inner_zero_right]
  rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_add_right, real_inner_comm (lam e) (z e - zStar e),
    real_inner_comm (eta e) (z e - zStar e)] at hkill
  have hsq : ∀ v : H, ‖v - z e‖ ^ 2 - ‖v - zStar e‖ ^ 2 =
      ‖z e - zStar e‖ ^ 2 + 2 * ⟪z e - zStar e, zStar e⟫_ℝ - 2 * ⟪z e - zStar e, v⟫_ℝ := fun v ↦ by
    rw [show v - z e = (v - zStar e) - (z e - zStar e) by abel, norm_sub_sq_real,
      real_inner_comm (z e - zStar e) (v - zStar e), inner_sub_right]; ring
  have hin : ∀ μ v : H, ⟪μ, v - z e⟫_ℝ - ⟪μ, v - zStar e⟫_ℝ = -⟪μ, z e - zStar e⟫_ℝ :=
    fun μ v ↦ by
      rw [← inner_sub_right, show v - z e - (v - zStar e) = -(z e - zStar e) by abel,
        inner_neg_right]
  have hm1 := congrArg (ρ / 2 * ·) (hsq (x e.1.1))
  have hm2 := congrArg (ρ / 2 * ·) (hsq (x e.1.2))
  have hcomb : (ρ / 2) * (‖z e - zStar e‖ ^ 2 + 2 * ⟪z e - zStar e, zStar e⟫_ℝ -
        2 * ⟪z e - zStar e, x e.1.1⟫_ℝ) +
      (ρ / 2) * (‖z e - zStar e‖ ^ 2 + 2 * ⟪z e - zStar e, zStar e⟫_ℝ -
        2 * ⟪z e - zStar e, x e.1.2⟫_ℝ) =
      ρ * ‖z e - zStar e‖ ^ 2 + 2 * ρ * ⟪z e - zStar e, zStar e⟫_ℝ -
        ρ * (⟪z e - zStar e, x e.1.1⟫_ℝ + ⟪z e - zStar e, x e.1.2⟫_ℝ) := by ring
  linarith [hm1, hm2, hin (lam e) (x e.1.1), hin (eta e) (x e.1.2)]

/-- Characterization of global minimizers of `z ↦ zhuAugLag f G ρ x z lam eta` for `0 < ρ` and
finite `f p (x p)`. -/
theorem isMinOn_zhuAugLag_z_iff (f : V → H → EReal) (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (x : V → H) (z lam eta : OrientedEdge G → H)
    (hbot : ∀ p : V, f p (x p) ≠ ⊥) (htop : ∀ p : V, f p (x p) ≠ ⊤) :
    IsMinOn (fun z' ↦ zhuAugLag f G ρ x z' lam eta) Set.univ z ↔
      z = zhuZUpdate ρ x lam eta := by
  set zStar := zhuZUpdate ρ x lam eta
  simp_rw [zhuAugLag_def]
  let d : (OrientedEdge G → H) → ℝ := fun z' ↦ ∑ e : OrientedEdge G, ρ * ‖z' e - zStar e‖ ^ 2
  rw [isMinOn_ereal_quad_iff _ (sum_ne_bot_of_forall _ _ fun p _ ↦ hbot p)
    (sum_ne_top_of_forall _ _ fun p _ ↦ htop p) _ d zStar (by simp [d])
    (fun z' ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg hρ.le (sq_nonneg _))
    (fun z' ↦ zhu_z_quad_identity G hρ.ne' x z' lam eta) z]
  refine ⟨fun hdz ↦ funext fun e ↦ ?_, fun h ↦ by subst h; simp [d]⟩
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
    mul_nonneg hρ.le (sq_nonneg _)).mp hdz e (Finset.mem_univ e)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp he).resolve_left hρ.ne')))

/-- Existence and uniqueness of the global minimizer of `z ↦ zhuAugLag f G ρ x z lam eta` for
`0 < ρ` and finite `f p (x p)`. -/
theorem existsUnique_isMinOn_zhuAugLag_z (f : V → H → EReal) (G : SimpleGraph V)
    [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ) (x : V → H) (lam eta : OrientedEdge G → H)
    (hbot : ∀ p : V, f p (x p) ≠ ⊥) (htop : ∀ p : V, f p (x p) ≠ ⊤) :
    ∃! z : OrientedEdge G → H, IsMinOn (fun z' ↦ zhuAugLag f G ρ x z' lam eta) Set.univ z :=
  ⟨zhuZUpdate ρ x lam eta, (isMinOn_zhuAugLag_z_iff f G hρ x _ lam eta hbot htop).mpr rfl,
    fun z hz ↦ (isMinOn_zhuAugLag_z_iff f G hρ x z lam eta hbot htop).mp hz⟩

end ZhuADMM

/-- Aggregated node dual sum `μ_p = ∑ j ∈ G.neighborFinset p, zhuDualExt G lam eta p j`. -/
def zhuMu {V H : Type*} [Fintype V] [LinearOrder V] [AddCommMonoid H]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam eta : OrientedEdge G → H) (p : V) : H :=
  ∑ j ∈ G.neighborFinset p, zhuDualExt G lam eta p j

/-- Step size `τ_p = 1 / (ρ * D_p)` for the decoupled `x`-update of `zhuAugLag` with penalty `ρ`.
-/
noncomputable def zhuTau {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (p : V) : ℝ :=
  1 / (ρ * (G.degree p : ℝ))

/-- Proximal argument for the decoupled `x`-update of `zhuAugLag` with penalty `ρ`. -/
noncomputable def zhuXCenterFromZ {V H : Type*} [Fintype V] [LinearOrder V]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (z lam eta : OrientedEdge G → H) (p : V) : H :=
  (1 / (G.degree p : ℝ)) • ∑ j ∈ G.neighborFinset p, zhuZSym G z p j -
    zhuTau G ρ p • zhuMu G lam eta p

/-- Exact dual update of `zhuMu` for `zhuAugLag` with penalty `ρ` when `lam e + eta e = 0`. -/
theorem zhuMu_dualUpdate {V H : Type*} [Fintype V] [LinearOrder V]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph V) [DecidableRel G.Adj] {ρ : ℝ} (hρ : ρ ≠ 0)
    (x' : V → H) {lam eta : OrientedEdge G → H} (hsym : ∀ e : OrientedEdge G, lam e + eta e = 0)
    (p : V) :
    let z' := zhuZUpdate ρ x' lam eta
    zhuMu G (zhuLambdaUpdate ρ x' z' lam) (zhuEtaUpdate ρ x' z' eta) p =
      zhuMu G lam eta p + (ρ / 2) • ∑ j ∈ G.neighborFinset p, (x' p - x' j) := by
  intro z'
  simp only [zhuMu, ← Finset.sum_add_distrib, smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hadj : G.Adj p j := (SimpleGraph.mem_neighborFinset G p j).mp hj
  rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
  · let e : OrientedEdge G := ⟨(p, j), hlt, hadj⟩
    rw [zhuDualExt_fst_snd G _ _ e, zhuDualExt_fst_snd G _ _ e]
    exact zhuLambdaUpdate_of_symm hρ x' hsym e
  · let e : OrientedEdge G := ⟨(j, p), hlt, hadj.symm⟩
    rw [zhuDualExt_snd_fst G _ _ e, zhuDualExt_snd_fst G _ _ e]
    exact zhuEtaUpdate_of_symm hρ x' hsym e

/-- Node-wise proximal step size `1 / (2 * ρ * D_p)` with doubled penalty scaling. -/
noncomputable def algZhuTau {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (p : V) : ℝ :=
  1 / (2 * ρ * (G.degree p : ℝ))

/-- Node-wise proximal `x`-update step using neighbor averages and step size `algZhuTau G ρ p`. -/
noncomputable def algZhuXStep {V H : Type*} [Fintype V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : V → H → EReal) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (x μ : V → H) (p : V) : H :=
  TauCeti.proximalMap (f p) (Real.toNNReal (algZhuTau G ρ p))
    ((1 / (2 * (G.degree p : ℝ))) • ∑ j ∈ G.neighborFinset p, (x p + x j) -
      algZhuTau G ρ p • μ p)

/-- Node-wise aggregated dual `μ`-update step with step size `algZhuTau G ρ p`. -/
noncomputable def algZhuMuStep {V H : Type*} [Fintype V] [AddCommGroup H] [Module ℝ H]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : ℝ) (x' μ : V → H) (p : V) : H :=
  μ p + (1 / (2 * algZhuTau G ρ p)) •
    (x' p - (1 / (G.degree p : ℝ)) • ∑ j ∈ G.neighborFinset p, x' j)

section ZhuNodeADMM

variable {V H : Type*} [Fintype V] [LinearOrder V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under multiplier antisymmetry `lam e + eta e = 0`, `zhuEdgeTerm` rewrites as the node-wise sum
of `⟪zhuMu G lam eta p, x p⟫_ℝ` plus `(ρ / 2)` times the squared neighbor differences. -/
theorem zhuEdgeTerm_eq_sum_nodes (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : ℝ)
    (x : V → H) (z lam eta : OrientedEdge G → H)
    (hsym : ∀ e : OrientedEdge G, lam e + eta e = 0) :
    zhuEdgeTerm G ρ x z lam eta =
      ∑ p : V, (⟪zhuMu G lam eta p, x p⟫_ℝ +
        (ρ / 2) * ∑ j ∈ G.neighborFinset p, ‖x p - zhuZSym G z p j‖ ^ 2) := by
  let a : V → V → ℝ := fun i j ↦
    ⟪zhuDualExt G lam eta i j, x i⟫_ℝ + ⟪zhuDualExt G lam eta j i, x j⟫_ℝ +
      (ρ / 2) * (‖x i - zhuZSym G z i j‖ ^ 2 + ‖x j - zhuZSym G z i j‖ ^ 2)
  have hedge : zhuEdgeTerm G ρ x z lam eta = ∑ e : OrientedEdge G, a e.1.1 e.1.2 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hkill : ⟪lam e + eta e, z e⟫_ℝ = 0 := by rw [hsym e, inner_zero_left]
    simp only [a, zhuDualExt_fst_snd, zhuDualExt_snd_fst, zhuZSym_fst_snd]
    rw [inner_sub_right, inner_sub_right, inner_add_left] at *; linarith
  have h2 := two_mul_sum_orientedEdge_eq_of_symm G a fun i j _ ↦ by
    simp only [a, zhuZSym_symm G z i j]; ring
  have hswap1 : ∑ p : V, ∑ j ∈ G.neighborFinset p, ⟪zhuDualExt G lam eta j p, x j⟫_ℝ =
      ∑ p : V, ∑ j ∈ G.neighborFinset p, ⟪zhuDualExt G lam eta p j, x p⟫_ℝ :=
    sum_neighborFinset_comm G (fun p j ↦ ⟪zhuDualExt G lam eta j p, x j⟫_ℝ)
  have hswap2 : ∑ p : V, ∑ j ∈ G.neighborFinset p, ‖x j - zhuZSym G z p j‖ ^ 2 =
      ∑ p : V, ∑ j ∈ G.neighborFinset p, ‖x p - zhuZSym G z p j‖ ^ 2 := by
    rw [sum_neighborFinset_comm G (fun p j ↦ ‖x j - zhuZSym G z p j‖ ^ 2)]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [zhuZSym_symm]
  have hrhs : ∑ p : V, ∑ j ∈ G.neighborFinset p, a p j =
      2 * ∑ p : V, (⟪zhuMu G lam eta p, x p⟫_ℝ +
        (ρ / 2) * ∑ j ∈ G.neighborFinset p, ‖x p - zhuZSym G z p j‖ ^ 2) := by
    simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, hswap1, hswap2, zhuMu, sum_inner]; ring
  linarith

/-- Exact decoupled `x`-update for `zhuAugLag` with penalty `ρ` (and positive node degrees). -/
theorem isMinOn_zhuAugLag_x_iff [CompleteSpace H] (f : V → H → EReal) (G : SimpleGraph V)
    [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ) (hdeg : ∀ p : V, 0 < G.degree p)
    (z lam eta : OrientedEdge G → H) (hsym : ∀ e : OrientedEdge G, lam e + eta e = 0)
    (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p)) (x : V → H) :
    IsMinOn (fun x' ↦ zhuAugLag f G ρ x' z lam eta) Set.univ x ↔
      x = fun p ↦ TauCeti.proximalMap (f p) (Real.toNNReal (zhuTau G ρ p))
        (zhuXCenterFromZ G ρ z lam eta p) := by
  let c : V → ℝ := fun p ↦ (ρ / 2) * ∑ j ∈ G.neighborFinset p, ‖zhuZSym G z p j‖ ^ 2 -
    ‖zhuXCenterFromZ G ρ z lam eta p‖ ^ 2 / (2 * zhuTau G ρ p)
  have htau_nn : ∀ p : V, (Real.toNNReal (zhuTau G ρ p) : ℝ) = zhuTau G ρ p := fun p ↦
    Real.coe_toNNReal _ (by unfold zhuTau; positivity)
  have hrew : ∀ x' : V → H, zhuAugLag f G ρ x' z lam eta =
      ((∑ p : V, c p : ℝ) : EReal) + ∑ p : V, (f p (x' p) +
        ((‖zhuXCenterFromZ G ρ z lam eta p - x' p‖ ^ 2 /
           (2 * (Real.toNNReal (zhuTau G ρ p) : ℝ)) : ℝ) : EReal)) := fun x' ↦ by
    rw [zhuAugLag_def, zhuEdgeTerm_eq_sum_nodes G ρ x' z lam eta hsym]
    have hsum_q : (∑ p : V, (⟪zhuMu G lam eta p, x' p⟫_ℝ +
        (ρ / 2) * ∑ j ∈ G.neighborFinset p, ‖x' p - zhuZSym G z p j‖ ^ 2)) =
        (∑ p : V, ‖zhuXCenterFromZ G ρ z lam eta p - x' p‖ ^ 2 /
          (2 * (Real.toNNReal (zhuTau G ρ p) : ℝ))) + ∑ p : V, c p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hd_pos : (0 : ℝ) < G.degree p := Nat.cast_pos.mpr (hdeg p)
      have hcard : ((G.neighborFinset p).card : ℝ) = G.degree p := by
        exact_mod_cast G.card_neighborFinset_eq_degree p
      rw [htau_nn p]
      exact sum_norm_sub_sq_add_inner (G.neighborFinset p) hρ.ne' hd_pos.ne' hcard
        (zhuMu G lam eta p) (zhuZSym G z p) (x' p)
    rw [hsum_q, EReal.coe_add, ← add_assoc, ← sum_ereal_add_coe_sum Finset.univ
      (fun p ↦ f p (x' p)) (fun p ↦ ‖zhuXCenterFromZ G ρ z lam eta p - x' p‖ ^ 2 /
        (2 * (Real.toNNReal (zhuTau G ρ p) : ℝ))), add_comm ((∑ p : V, c p : ℝ) : EReal)]
  simp_rw [hrew]
  rw [isMinOn_ereal_add_const_iff _ (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    isMinOn_sum_ereal_iff
      (fun p u ↦ f p u + ((‖zhuXCenterFromZ G ρ z lam eta p - u‖ ^ 2 /
        (2 * (Real.toNNReal (zhuTau G ρ p) : ℝ)) : ℝ) : EReal))
      (fun p u ↦ EReal.add_ne_bot_iff.mpr ⟨(hprop p).ne_bot u, EReal.coe_ne_bot _⟩)
      (fun p ↦ let ⟨u₀, hu₀⟩ := (hprop p).exists_ne_top
        ⟨u₀, EReal.add_ne_top hu₀ (EReal.coe_ne_top _)⟩) x]
  have hnode : ∀ p : V, IsMinOn (fun u ↦ f p u +
      ((‖zhuXCenterFromZ G ρ z lam eta p - u‖ ^ 2 /
        (2 * (Real.toNNReal (zhuTau G ρ p) : ℝ)) : ℝ) : EReal)) Set.univ (x p) ↔
      x p = TauCeti.proximalMap (f p) (Real.toNNReal (zhuTau G ρ p))
        (zhuXCenterFromZ G ρ z lam eta p) := fun p ↦
    isMinOn_proximal_add_iff (hprop p) (hconv p) (hlsc p)
      (Real.toNNReal_pos.mpr (by unfold zhuTau; have := hdeg p; positivity))
      (zhuXCenterFromZ G ρ z lam eta p) (x p)
  simp_rw [hnode, funext_iff]

/-- Equivalence between the single-loop `(algZhuXStep, algZhuMuStep)` iteration at parameter `ρ`
and 2-block ADMM on `zhuAugLag` with penalty parameter `2 * ρ`. -/
theorem algZhu_eq_twoBlock_admm [CompleteSpace H] (f : V → H → EReal) (G : SimpleGraph V)
    [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ) (hdeg : ∀ p : V, 0 < G.degree p)
    (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : H × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p))
    (xPrev : V → H) (lamPrev etaPrev lam eta : OrientedEdge G → H)
    (hsymPrev : ∀ e : OrientedEdge G, lamPrev e + etaPrev e = 0)
    (hsym : ∀ e : OrientedEdge G, lam e + eta e = 0) (x' : V → H) :
    let z := zhuZUpdate (2 * ρ) xPrev lamPrev etaPrev
    let z' := zhuZUpdate (2 * ρ) x' lam eta
    let lam' := zhuLambdaUpdate (2 * ρ) x' z' lam
    let eta' := zhuEtaUpdate (2 * ρ) x' z' eta
    (∀ p : V, algZhuTau G ρ p = zhuTau G (2 * ρ) p) ∧
      (IsMinOn (fun x ↦ zhuAugLag f G (2 * ρ) x z lam eta) Set.univ x' ↔
        x' = algZhuXStep f G ρ xPrev (zhuMu G lam eta)) ∧
      zhuMu G lam' eta' = algZhuMuStep G ρ x' (zhuMu G lam eta) ∧
      (∀ e : OrientedEdge G, lam' e + eta' e = 0) := by
  intro z z' lam' eta'
  have h2ρ : 0 < 2 * ρ := by linarith
  have htau : ∀ p : V, algZhuTau G ρ p = zhuTau G (2 * ρ) p := fun _ ↦ rfl
  have hz_eq : ∀ p j : V, G.Adj p j → zhuZSym G z p j = (1 / 2 : ℝ) • (xPrev p + xPrev j) := by
    intro p j hadj
    rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
    · let e : OrientedEdge G := ⟨(p, j), hlt, hadj⟩
      rw [zhuZSym_fst_snd G z e]; exact zhuZUpdate_of_symm (2 * ρ) xPrev hsymPrev e
    · let e : OrientedEdge G := ⟨(j, p), hlt, hadj.symm⟩
      rw [zhuZSym_symm G z p j, zhuZSym_fst_snd G z e, add_comm (xPrev p)]
      exact zhuZUpdate_of_symm (2 * ρ) xPrev hsymPrev e
  have hcenter : ∀ p : V, zhuXCenterFromZ G (2 * ρ) z lam eta p =
      (1 / (2 * (G.degree p : ℝ))) • ∑ j ∈ G.neighborFinset p, (xPrev p + xPrev j) -
        algZhuTau G ρ p • zhuMu G lam eta p := fun p ↦ by
    rw [zhuXCenterFromZ, ← htau p]; congr 1
    have hsum : ∑ j ∈ G.neighborFinset p, zhuZSym G z p j =
        (1 / 2 : ℝ) • ∑ j ∈ G.neighborFinset p, (xPrev p + xPrev j) := by
      rw [smul_sum]
      exact Finset.sum_congr rfl fun j hj ↦
        hz_eq p j ((SimpleGraph.mem_neighborFinset G p j).mp hj)
    rw [hsum, smul_smul, show (1 / (G.degree p : ℝ)) * (1 / 2 : ℝ) =
      1 / (2 * (G.degree p : ℝ)) by ring]
  refine ⟨htau, ?_, ?_, fun e ↦ zhuDualUpdate_symm h2ρ.ne' x' lam eta e⟩
  · rw [isMinOn_zhuAugLag_x_iff f G h2ρ hdeg z lam eta hsym hprop hconv hlsc x']
    simp only [funext_iff, algZhuXStep, htau, hcenter]
  · ext p
    rw [zhuMu_dualUpdate G h2ρ.ne' x' hsym p, algZhuMuStep, algZhuTau]
    have hd_pos : (0 : ℝ) < G.degree p := Nat.cast_pos.mpr (hdeg p)
    have hcard : ((G.neighborFinset p).card : ℝ) = G.degree p := by
      exact_mod_cast G.card_neighborFinset_eq_degree p
    rw [show 1 / (2 * (1 / (2 * ρ * (G.degree p : ℝ)))) = ρ * (G.degree p : ℝ) by
        field_simp [hρ.ne', hd_pos.ne'],
      show (2 * ρ) / 2 = ρ by ring, Finset.sum_sub_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, hcard]
    conv_lhs => rw [smul_sub, smul_smul]
    conv_rhs =>
      rw [smul_sub, smul_smul, show (ρ * (G.degree p : ℝ)) * (1 / (G.degree p : ℝ)) = ρ by
        field_simp [hd_pos.ne']]

/-- On the connected two-vertex complete graph `⊤ : SimpleGraph (Fin 2)` with antisymmetric
multipliers, the unscaled directed-neighbor expansion evaluates to `4` whereas `zhuEdgeTerm`
equals `2`, witnessing the factor-of-`2` discrepancy. -/
theorem zhu_augLag_factor_two_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let ρ : ℝ := 2
    let x : Fin 2 → ℝ := ![1, 0]
    let z : OrientedEdge G → ℝ := fun _ ↦ 0
    let lam : OrientedEdge G → ℝ := fun _ ↦ 1
    let eta : OrientedEdge G → ℝ := fun _ ↦ -1
    let srcTerm : ℝ :=
      2 * (∑ p : Fin 2, ∑ j ∈ G.neighborFinset p, ⟪zhuDualExt G lam eta p j, x p⟫_ℝ) +
        ρ * ∑ p : Fin 2, ∑ j ∈ G.neighborFinset p, ‖x p - zhuZSym G z p j‖ ^ 2
    G.Connected ∧
      (∀ e : OrientedEdge G, lam e + eta e = 0) ∧
      zhuEdgeTerm G ρ x z lam eta = 2 ∧
      srcTerm = 4 ∧
      srcTerm = 2 * zhuEdgeTerm G ρ x z lam eta ∧
      zhuEdgeTerm G ρ x z lam eta ≠ srcTerm := by
  intro G ρ x z lam eta srcTerm
  have hsym : ∀ e : OrientedEdge G, lam e + eta e = 0 := fun _ ↦ by norm_num [lam, eta]
  have hN0 : G.neighborFinset 0 = {1} := by decide
  have hN1 : G.neighborFinset 1 = {0} := by decide
  have he01 : zhuDualExt G lam eta 0 1 = 1 :=
    zhuDualExt_fst_snd G lam eta ⟨(0, 1), by decide, by decide⟩
  have he10 : zhuDualExt G lam eta 1 0 = -1 :=
    zhuDualExt_snd_fst G lam eta ⟨(0, 1), by decide, by decide⟩
  have hz0 : zhuZSym G z 0 1 = 0 := zhuZSym_fst_snd G z ⟨(0, 1), by decide, by decide⟩
  have hz1 : zhuZSym G z 1 0 = 0 := by rw [zhuZSym_symm]; exact hz0
  have htrue : zhuEdgeTerm G ρ x z lam eta = 2 := by
    rw [zhuEdgeTerm_eq_sum_nodes G ρ x z lam eta hsym, Fin.sum_univ_two, zhuMu, zhuMu, hN0, hN1,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
      he01, he10, hz0, hz1]
    simp [x, ρ]; norm_num
  have hsrc : srcTerm = 4 := by
    simp only [srcTerm, Fin.sum_univ_two, hN0, hN1, Finset.sum_singleton, he01, he10, hz0, hz1]
    simp [x, ρ]; norm_num
  exact ⟨SimpleGraph.connected_top, hsym, htrue, hsrc, by linarith, by linarith⟩

end ZhuNodeADMM

end Zhu

/-! ### 3. Algorithm 4 — Kekatos–Giannakis (Appendix C) -/

section Kekatos

section KekatosDefs

variable {V ι : Type*}

/-- Undirected edge of the component subgraph $\mathcal{G}_l$, represented as an edge of `G`
whose endpoints both depend on `l`. -/
abbrev VarEdge (G : SimpleGraph V) (S : V → Finset ι) (l : ι) : Type _ :=
  { s : Sym2 V // s ∈ G.edgeSet ∧ ∀ v ∈ s, l ∈ S v }

/-- Constructor for `VarEdge G S l` from adjacent nodes `p, j` both depending on `l`. -/
def varEdgeMk (G : SimpleGraph V) (S : V → Finset ι) {p j : V} {l : ι}
    (hadj : G.Adj p j) (hlp : l ∈ S p) (hlj : l ∈ S j) : VarEdge G S l :=
  ⟨s(p, j), hadj, fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩

lemma varEdgeMk_swap (G : SimpleGraph V) (S : V → Finset ι) {p j : V} {l : ι}
    (hadj : G.Adj p j) (hlp : l ∈ S p) (hlj : l ∈ S j) :
    varEdgeMk G S hadj hlp hlj = varEdgeMk G S hadj.symm hlj hlp := Subtype.ext Sym2.eq_swap

variable [DecidableEq ι]

/-- Coordinate evaluation of a node-local vector `u : s → ℝ` at `l : ι` (zero outside `s`). -/
def kekatosCoord {s : Finset ι} (u : s → ℝ) (l : ι) : ℝ :=
  if h : l ∈ s then u ⟨l, h⟩ else 0

@[simp]
lemma kekatosCoord_of_mem {s : Finset ι} (u : s → ℝ) {l : ι} (hl : l ∈ s) :
    kekatosCoord u l = u ⟨l, hl⟩ := by simp [kekatosCoord, hl]

/-- Coordinate evaluation of edge variables `z` at `(p, j, l)` (zero off edges of
$\mathcal{G}_l$). -/
def kekatosEdgeCoord (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    (z : ∀ l : ι, VarEdge G S l → ℝ) (p j : V) (l : ι) : ℝ :=
  if h : G.Adj p j ∧ l ∈ S p ∧ l ∈ S j then z l (varEdgeMk G S h.1 h.2.1 h.2.2) else 0

@[simp]
lemma kekatosEdgeCoord_of_mem (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    (z : ∀ l : ι, VarEdge G S l → ℝ) {p j : V} {l : ι}
    (hadj : G.Adj p j) (hlp : l ∈ S p) (hlj : l ∈ S j) :
    kekatosEdgeCoord G S z p j l = z l (varEdgeMk G S hadj hlp hlj) := by
  simp [kekatosEdgeCoord, hadj, hlp, hlj]

lemma kekatosEdgeCoord_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    (z : ∀ l : ι, VarEdge G S l → ℝ) (p j : V) (l : ι) :
    kekatosEdgeCoord G S z p j l = kekatosEdgeCoord G S z j p l := by
  by_cases h : G.Adj p j ∧ l ∈ S p ∧ l ∈ S j
  · have h' : G.Adj j p ∧ l ∈ S j ∧ l ∈ S p := ⟨h.1.symm, h.2.2, h.2.1⟩
    rw [kekatosEdgeCoord_of_mem G S z h.1 h.2.1 h.2.2,
      kekatosEdgeCoord_of_mem G S z h'.1 h'.2.1 h'.2.2, varEdgeMk_swap]
  · have h' : ¬ (G.Adj j p ∧ l ∈ S j ∧ l ∈ S p) := fun h'' ↦ h ⟨h''.1.symm, h''.2.2, h''.2.1⟩
    simp [kekatosEdgeCoord, h, h']

/-- Closed-form undirected component-edge `z`-update
`(lam p j l + lam j p l) / (2 * ρ) + (kekatosCoord (x p) l + kekatosCoord (x j) l) / 2`. -/
noncomputable def kekatosZUpdate (G : SimpleGraph V) (S : V → Finset ι)
    (ρ : ℝ) (x : ∀ p : V, S p → ℝ) (lam : V → V → ι → ℝ) (l : ι) (e : VarEdge G S l) : ℝ :=
  Sym2.lift ⟨fun p j ↦ (lam p j l + lam j p l) / (2 * ρ) +
      (kekatosCoord (x p) l + kekatosCoord (x j) l) / 2, fun p j ↦ by ring⟩ e.1

@[simp]
lemma kekatosZUpdate_varEdgeMk (G : SimpleGraph V) (S : V → Finset ι)
    (ρ : ℝ) (x : ∀ p : V, S p → ℝ) (lam : V → V → ι → ℝ) {p j : V} {l : ι}
    (hadj : G.Adj p j) (hlp : l ∈ S p) (hlj : l ∈ S j) :
    kekatosZUpdate G S ρ x lam l (varEdgeMk G S hadj hlp hlj) =
      (lam p j l + lam j p l) / (2 * ρ) + (x p ⟨l, hlp⟩ + x j ⟨l, hlj⟩) / 2 := by
  simp [kekatosZUpdate, varEdgeMk, hlp, hlj]

/-- Component-wise directed edge multiplier update for `kekatosAugLag`. -/
def kekatosLambdaUpdate (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    (ρ : ℝ) (x' : ∀ p : V, S p → ℝ) (z' : ∀ l : ι, VarEdge G S l → ℝ)
    (lam : V → V → ι → ℝ) (p j : V) (l : ι) : ℝ :=
  if G.Adj p j ∧ l ∈ S p ∩ S j then
    lam p j l + ρ * (kekatosCoord (x' p) l - kekatosEdgeCoord G S z' p j l)
  else lam p j l

/-- Expanded formula for `kekatosLambdaUpdate` after substituting `kekatosZUpdate` when `ρ ≠ 0`,
together with the antisymmetry invariant `lam' p j l + lam' j p l = 0`. -/
theorem kekatosDualUpdate_symm (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    {ρ : ℝ} (hρ : ρ ≠ 0) (x' : ∀ p : V, S p → ℝ) (lam : V → V → ι → ℝ)
    {p j : V} {l : ι} (hadj : G.Adj p j) (hlp : l ∈ S p) (hlj : l ∈ S j) :
    let z' := kekatosZUpdate G S ρ x' lam
    let lam' := kekatosLambdaUpdate G S ρ x' z' lam
    lam' p j l = (lam p j l - lam j p l) / 2 + (ρ / 2) * (x' p ⟨l, hlp⟩ - x' j ⟨l, hlj⟩) ∧
      lam' p j l + lam' j p l = 0 := by
  intro z' lam'
  have hdir : ∀ {u v : V} (huv : G.Adj u v) (hu : l ∈ S u) (hv : l ∈ S v),
      lam' u v l = (lam u v l - lam v u l) / 2 + (ρ / 2) * (x' u ⟨l, hu⟩ - x' v ⟨l, hv⟩) := by
    intro u v huv hu hv
    simp only [lam', z', kekatosLambdaUpdate, huv, Finset.mem_inter, hu, hv, and_self,
      ↓reduceIte, kekatosCoord_of_mem _ hu, kekatosEdgeCoord_of_mem G S _ huv hu hv,
      kekatosZUpdate_varEdgeMk G S ρ x' lam huv hu hv]
    field_simp [hρ]; ring
  exact ⟨hdir hadj hlp hlj, by linarith [hdir hadj hlp hlj, hdir hadj.symm hlj hlp]⟩

/-- Under multiplier antisymmetry `lam p j l + lam j p l = 0`, `kekatosZUpdate` simplifies to the
endpoint average `(x p ⟨l, hlp⟩ + x j ⟨l, hlj⟩) / 2`. -/
theorem kekatosZUpdate_of_symm (G : SimpleGraph V) (S : V → Finset ι)
    (ρ : ℝ) (x : ∀ p : V, S p → ℝ) (lam : V → V → ι → ℝ) {p j : V} {l : ι}
    (hadj : G.Adj p j) (hlp : l ∈ S p) (hlj : l ∈ S j) (hsym : lam p j l + lam j p l = 0) :
    kekatosZUpdate G S ρ x lam l (varEdgeMk G S hadj hlp hlj) =
      (x p ⟨l, hlp⟩ + x j ⟨l, hlj⟩) / 2 := by
  rw [kekatosZUpdate_varEdgeMk, hsym, zero_div, zero_add]

/-- Under multiplier antisymmetry `lam p j l + lam j p l = 0` and `ρ ≠ 0`, `kekatosLambdaUpdate`
simplifies to `lam p j l + (ρ / 2) * (x' p ⟨l, hlp⟩ - x' j ⟨l, hlj⟩)`. -/
theorem kekatosLambdaUpdate_of_symm (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    {ρ : ℝ} (hρ : ρ ≠ 0) (x' : ∀ p : V, S p → ℝ) (lam : V → V → ι → ℝ)
    {p j : V} {l : ι} (hadj : G.Adj p j) (hlp : l ∈ S p) (hlj : l ∈ S j)
    (hsym : lam p j l + lam j p l = 0) :
    kekatosLambdaUpdate G S ρ x' (kekatosZUpdate G S ρ x' lam) lam p j l =
      lam p j l + (ρ / 2) * (x' p ⟨l, hlp⟩ - x' j ⟨l, hlj⟩) := by
  rw [(kekatosDualUpdate_symm G S hρ x' lam hadj hlp hlj).1]; linarith

end KekatosDefs

/-- Aggregated node-component dual sum `∑ j ∈ varNeighbors G S p l, lam p j l`. -/
noncomputable def kekatosGamma {V ι : Type*} [Fintype V] (G : SimpleGraph V) (S : V → Finset ι)
    (lam : V → V → ι → ℝ) (p : V) (l : ι) : ℝ :=
  ∑ j ∈ varNeighbors G S p l, lam p j l

section KekatosADMM

variable {V ι : Type*} [Fintype V] [DecidableEq ι]

/-- Component-subgraph edgewise consensus equivalence: when `IsConnectedVariable G S`, local
copies `x` and edge copies `z` agree along all shared edges if and only if both are restrictions
of a single global vector `xStar : ι → ℝ`. -/
theorem kekatos_consensus_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : V → Finset ι}
    (hS : IsConnectedVariable G S) (x : ∀ p : V, S p → ℝ) (z : ∀ l : ι, VarEdge G S l → ℝ) :
    (∀ (p j : V) (hj : j ∈ G.neighborFinset p) (l : ι) (hl : l ∈ S p ∩ S j),
        x p ⟨l, (Finset.mem_inter.mp hl).1⟩ =
          z l (varEdgeMk G S ((SimpleGraph.mem_neighborFinset G p j).mp hj)
            (Finset.mem_inter.mp hl).1 (Finset.mem_inter.mp hl).2)) ↔
      ∃ xStar : ι → ℝ,
        (∀ p : V, ∀ l : S p, x p l = xStar l.1) ∧
          (∀ l : ι, ∀ e : VarEdge G S l, z l e = xStar l) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx, hz⟩ p j _ l hl ↦
    (hx p ⟨l, (Finset.mem_inter.mp hl).1⟩).trans (hz l _).symm⟩
  classical
  have hne : ∀ l : ι, ∃ p : V, l ∈ S p := fun l ↦ by
    obtain ⟨p, hp⟩ := (hS l).nonempty_varNodes; exact ⟨p, mem_varNodes.mp hp⟩
  choose p₀ hp₀ using hne
  let xStar : ι → ℝ := fun l ↦ x (p₀ l) ⟨l, hp₀ l⟩
  have hx_walk : ∀ (l : ι) (u v : varNodes S l), (varSubgraph G S l).Walk u v →
      x u.1 ⟨l, mem_varNodes.mp u.2⟩ = x v.1 ⟨l, mem_varNodes.mp v.2⟩ := by
    intro l u v w; induction w with
    | nil => rfl
    | @cons u' v' w' ha _ ih =>
      have hu : l ∈ S u'.1 := mem_varNodes.mp u'.2; have hv : l ∈ S v'.1 := mem_varNodes.mp v'.2
      have hadj : G.Adj u'.1 v'.1 := (varSubgraph_adj G S l u' v').mp ha
      have h1 := h u'.1 v'.1 ((SimpleGraph.mem_neighborFinset G u'.1 v'.1).mpr hadj) l
        (Finset.mem_inter.mpr ⟨hu, hv⟩)
      have h2 := h v'.1 u'.1 ((SimpleGraph.mem_neighborFinset G v'.1 u'.1).mpr hadj.symm) l
        (Finset.mem_inter.mpr ⟨hv, hu⟩)
      rw [varEdgeMk_swap G S hadj hu hv] at h1; exact (h1.trans h2.symm).trans ih
  have hx_eq : ∀ (p : V) (l : ι) (hl : l ∈ S p), x p ⟨l, hl⟩ = xStar l := fun p l hl ↦ by
    obtain ⟨w⟩ := (isConnectedComponent_iff G S l).mp (hS l)
      ⟨p, mem_varNodes.mpr hl⟩ ⟨p₀ l, mem_varNodes.mpr (hp₀ l)⟩
    exact hx_walk l ⟨p, mem_varNodes.mpr hl⟩ ⟨p₀ l, mem_varNodes.mpr (hp₀ l)⟩ w
  refine ⟨xStar, fun p l ↦ hx_eq p l.1 l.2, fun l ⟨s, hs, hmem⟩ ↦ ?_⟩
  revert hs hmem; refine Sym2.ind (fun p j hs hmem ↦ ?_) s
  have hlp : l ∈ S p := hmem p (Sym2.mem_mk_left p j)
  have hlj : l ∈ S j := hmem j (Sym2.mem_mk_right p j)
  exact (h p j ((SimpleGraph.mem_neighborFinset G p j).mpr hs) l
    (Finset.mem_inter.mpr ⟨hlp, hlj⟩)).symm.trans (hx_eq p l hlp)

/-- Component-subgraph edgewise augmented Lagrangian `L_ρ(x, z; lam)` with penalty parameter `ρ`. -/
noncomputable def kekatosAugLag (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    (f : ∀ p : V, (S p → ℝ) → EReal) (ρ : ℝ) (x : ∀ p : V, S p → ℝ)
    (z : ∀ l : ι, VarEdge G S l → ℝ) (lam : V → V → ι → ℝ) : EReal :=
  (∑ p : V, f p (x p)) +
    ((∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
      (lam p j l * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) +
        (ρ / 2) * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) ^ 2) : ℝ) : EReal)

lemma kekatosAugLag_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    (f : ∀ p : V, (S p → ℝ) → EReal) (ρ : ℝ) (x : ∀ p : V, S p → ℝ)
    (z : ∀ l : ι, VarEdge G S l → ℝ) (lam : V → V → ι → ℝ) :
    kekatosAugLag G S f ρ x z lam = (∑ p : V, f p (x p)) +
      ((∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        (lam p j l * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) +
          (ρ / 2) * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) ^ 2) : ℝ) : EReal) := rfl

private lemma kekatos_z_quad_identity (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : ∀ p : V, S p → ℝ) (z : ∀ l : ι, VarEdge G S l → ℝ)
    (lam : V → V → ι → ℝ) :
    (∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        (lam p j l * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) +
          (ρ / 2) * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) ^ 2)) =
      (∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        (lam p j l * (kekatosCoord (x p) l -
            kekatosEdgeCoord G S (kekatosZUpdate G S ρ x lam) p j l) +
          (ρ / 2) * (kekatosCoord (x p) l -
            kekatosEdgeCoord G S (kekatosZUpdate G S ρ x lam) p j l) ^ 2)) +
      (ρ / 2) * ∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        (kekatosEdgeCoord G S z p j l -
          kekatosEdgeCoord G S (kekatosZUpdate G S ρ x lam) p j l) ^ 2 := by
  set zStar := kekatosZUpdate G S ρ x lam
  let term : (∀ l : ι, VarEdge G S l → ℝ) → V → V → ℝ := fun z' p j ↦
    ∑ l ∈ S p ∩ S j, (lam p j l * (kekatosCoord (x p) l - kekatosEdgeCoord G S z' p j l) +
      (ρ / 2) * (kekatosCoord (x p) l - kekatosEdgeCoord G S z' p j l) ^ 2)
  have havg : ∀ z', 2 * (∑ p : V, ∑ j ∈ G.neighborFinset p, term z' p j) =
      ∑ p : V, ∑ j ∈ G.neighborFinset p, (term z' p j + term z' j p) := fun z' ↦ by
    have hcomm := sum_neighborFinset_comm G (term z')
    simp_rw [Finset.sum_add_distrib]; rw [← hcomm, two_mul]
  have hpair : ∑ p : V, ∑ j ∈ G.neighborFinset p, (term z p j + term z j p) =
      (∑ p : V, ∑ j ∈ G.neighborFinset p, (term zStar p j + term zStar j p)) +
      ρ * ∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        (kekatosEdgeCoord G S z p j l - kekatosEdgeCoord G S zStar p j l) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : G.Adj p j := (SimpleGraph.mem_neighborFinset G p j).mp hj
    simp only [term, Finset.inter_comm (S j) (S p), ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlp : l ∈ S p := (Finset.mem_inter.mp hl).1
    have hlj : l ∈ S j := (Finset.mem_inter.mp hl).2
    have hzs_val : kekatosEdgeCoord G S zStar p j l =
        (lam p j l + lam j p l) / (2 * ρ) + (x p ⟨l, hlp⟩ + x j ⟨l, hlj⟩) / 2 := by
      rw [kekatosEdgeCoord_of_mem G S zStar hadj hlp hlj]
      exact kekatosZUpdate_varEdgeMk G S ρ x lam hadj hlp hlj
    rw [kekatosCoord_of_mem _ hlp, kekatosCoord_of_mem _ hlj, ← kekatosEdgeCoord_comm G S z p j l,
      ← kekatosEdgeCoord_comm G S zStar p j l]
    set a := x p ⟨l, hlp⟩; set b := x j ⟨l, hlj⟩
    set w := kekatosEdgeCoord G S z p j l; set wStar := kekatosEdgeCoord G S zStar p j l
    have hlin : 2 * ρ * wStar = lam p j l + lam j p l + ρ * (a + b) := by
      rw [hzs_val]; field_simp [hρ]
    calc
      (lam p j l * (a - w) + (ρ / 2) * (a - w) ^ 2) +
          (lam j p l * (b - w) + (ρ / 2) * (b - w) ^ 2)
        = (lam p j l * (a - wStar) + (ρ / 2) * (a - wStar) ^ 2) +
            (lam j p l * (b - wStar) + (ρ / 2) * (b - wStar) ^ 2) + ρ * (w - wStar) ^ 2 +
            (w - wStar) * (2 * ρ * wStar - (lam p j l + lam j p l + ρ * (a + b))) := by ring
      _ = _ := by rw [hlin, sub_self, mul_zero, add_zero]
  linarith [havg z, havg zStar]

/-- Characterization of global minimizers of `z ↦ kekatosAugLag G S f ρ x z lam` for `0 < ρ` and
finite `f p (x p)`. -/
theorem isMinOn_kekatosAugLag_z_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    (f : ∀ p : V, (S p → ℝ) → EReal) {ρ : ℝ} (hρ : 0 < ρ)
    (x : ∀ p : V, S p → ℝ) (z : ∀ l : ι, VarEdge G S l → ℝ) (lam : V → V → ι → ℝ)
    (hbot : ∀ p : V, f p (x p) ≠ ⊥) (htop : ∀ p : V, f p (x p) ≠ ⊤) :
    IsMinOn (fun z' ↦ kekatosAugLag G S f ρ x z' lam) Set.univ z ↔
      z = kekatosZUpdate G S ρ x lam := by
  set zStar := kekatosZUpdate G S ρ x lam
  simp_rw [kekatosAugLag_def]
  let d : (∀ l : ι, VarEdge G S l → ℝ) → ℝ := fun z' ↦
    (ρ / 2) * ∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
      (kekatosEdgeCoord G S z' p j l - kekatosEdgeCoord G S zStar p j l) ^ 2
  rw [isMinOn_ereal_quad_iff _ (sum_ne_bot_of_forall _ _ fun p _ ↦ hbot p)
    (sum_ne_top_of_forall _ _ fun p _ ↦ htop p) _ d zStar (by simp [d])
    (fun z' ↦ mul_nonneg (half_pos hρ).le (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun z' ↦ kekatos_z_quad_identity G S hρ.ne' x z' lam) z]
  refine ⟨fun hdz ↦ funext fun l ↦ funext fun ⟨s, hs, hmem⟩ ↦ ?_, fun h ↦ by subst h; simp [d]⟩
  revert hs hmem; refine Sym2.ind (fun p j hs hmem ↦ ?_) s
  have hlp : l ∈ S p := hmem p (Sym2.mem_mk_left p j)
  have hlj : l ∈ S j := hmem j (Sym2.mem_mk_right p j)
  have hsum0 := (mul_eq_zero.mp hdz).resolve_left (half_pos hρ).ne'
  have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 p (Finset.mem_univ p)
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
    hp0 j ((SimpleGraph.mem_neighborFinset G p j).mpr hs)
  have hl0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    hj0 l (Finset.mem_inter.mpr ⟨hlp, hlj⟩)
  have hdiff := sub_eq_zero.mp (sq_eq_zero_iff.mp hl0)
  rw [kekatosEdgeCoord_of_mem G S _ hs hlp hlj, kekatosEdgeCoord_of_mem G S _ hs hlp hlj] at hdiff
  exact hdiff

/-- Existence and uniqueness of the global minimizer of `z ↦ kekatosAugLag G S f ρ x z lam` for
`0 < ρ` and finite `f p (x p)`. -/
theorem existsUnique_isMinOn_kekatosAugLag_z (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Finset ι) (f : ∀ p : V, (S p → ℝ) → EReal) {ρ : ℝ} (hρ : 0 < ρ)
    (x : ∀ p : V, S p → ℝ) (lam : V → V → ι → ℝ)
    (hbot : ∀ p : V, f p (x p) ≠ ⊥) (htop : ∀ p : V, f p (x p) ≠ ⊤) :
    ∃! z : ∀ l : ι, VarEdge G S l → ℝ,
      IsMinOn (fun z' ↦ kekatosAugLag G S f ρ x z' lam) Set.univ z :=
  ⟨kekatosZUpdate G S ρ x lam, (isMinOn_kekatosAugLag_z_iff G S f hρ x _ lam hbot htop).mpr rfl,
    fun z hz ↦ (isMinOn_kekatosAugLag_z_iff G S f hρ x z lam hbot htop).mp hz⟩

/-- Index-swap identity between summing over neighbors `j ∈ G.neighborFinset p` then shared
components `l ∈ S p ∩ S j` and summing over `l ∈ S p` then `j ∈ varNeighbors G S p l`. -/
theorem sum_neighborFinset_inter_eq_sum_varNeighbors {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι) (p : V) (F : V → ι → M) :
    (∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j, F j l) =
      ∑ l ∈ S p, ∑ j ∈ varNeighbors G S p l, F j l := by
  have h1 : ∀ j : V, ∑ l ∈ S p ∩ S j, F j l = ∑ l ∈ S p, if l ∈ S j then F j l else 0 :=
    fun j ↦ by rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext l; simp) fun _ _ ↦ rfl
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [varNeighbors_def G S p l, Finset.sum_filter]

/-- Node-component linear coefficient combining `kekatosGamma` and neighbor primal iterates. -/
noncomputable def kekatosV (G : SimpleGraph V) (S : V → Finset ι)
    (ρ : ℝ) (x : ∀ p : V, S p → ℝ) (lam : V → V → ι → ℝ) (p : V) (l : ι) : ℝ :=
  kekatosGamma G S lam p l - (ρ / 2) *
    ((varDegree G S p l : ℝ) * kekatosCoord (x p) l +
      ∑ j ∈ varNeighbors G S p l, kekatosCoord (x j) l)

/-- Decoupled node-`p` primal subproblem objective for `kekatosAugLag`. -/
noncomputable def kekatosNodeObj (G : SimpleGraph V) (S : V → Finset ι)
    (f : ∀ p : V, (S p → ℝ) → EReal) (ρ : ℝ) (xPrev : ∀ p : V, S p → ℝ)
    (lam : V → V → ι → ℝ) (p : V) (u : S p → ℝ) : EReal :=
  f p u + ((∑ l : S p, (kekatosV G S ρ xPrev lam p l.1 * u l +
    (ρ / 2) * (varDegree G S p l.1 : ℝ) * u l ^ 2) : ℝ) : EReal)

/-- Under multiplier antisymmetry on shared edges, substituting `z = kekatosZUpdate G S ρ xPrev lam`
decomposes `kekatosAugLag` into the sum of `kekatosNodeObj` plus an `x`-independent edge
constant. -/
theorem kekatosAugLag_eq_sum_kekatosNodeObj (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Finset ι) (f : ∀ p : V, (S p → ℝ) → EReal)
    (ρ : ℝ) (x xPrev : ∀ p : V, S p → ℝ) (lam : V → V → ι → ℝ)
    (hsym : ∀ p j : V, G.Adj p j → ∀ l ∈ S p ∩ S j, lam p j l + lam j p l = 0) :
    let z := kekatosZUpdate G S ρ xPrev lam
    kekatosAugLag G S f ρ x z lam =
      (∑ p : V, kekatosNodeObj G S f ρ xPrev lam p (x p)) +
        ((∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
          ((ρ / 2) * kekatosEdgeCoord G S z p j l ^ 2 -
            lam p j l * kekatosEdgeCoord G S z p j l) : ℝ) : EReal) := by
  intro z
  rw [kekatosAugLag_def]
  have hsum_node : ∀ p : V,
      (∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        (lam p j l * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) +
          (ρ / 2) * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) ^ 2)) =
      (∑ l : S p, (kekatosV G S ρ xPrev lam p l.1 * x p l +
        (ρ / 2) * (varDegree G S p l.1 : ℝ) * x p l ^ 2)) +
      ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        ((ρ / 2) * kekatosEdgeCoord G S z p j l ^ 2 -
          lam p j l * kekatosEdgeCoord G S z p j l) := fun p ↦ by
    have hexp : ∀ j : V, ∀ l : ι,
        lam p j l * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) +
          (ρ / 2) * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) ^ 2 =
        ((lam p j l - ρ * kekatosEdgeCoord G S z p j l) * kekatosCoord (x p) l +
          (ρ / 2) * kekatosCoord (x p) l ^ 2) +
          ((ρ / 2) * kekatosEdgeCoord G S z p j l ^ 2 -
            lam p j l * kekatosEdgeCoord G S z p j l) := fun j l ↦ by ring
    have hsplit : (∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        (lam p j l * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) +
          (ρ / 2) * (kekatosCoord (x p) l - kekatosEdgeCoord G S z p j l) ^ 2)) =
      (∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        ((lam p j l - ρ * kekatosEdgeCoord G S z p j l) * kekatosCoord (x p) l +
          (ρ / 2) * kekatosCoord (x p) l ^ 2)) +
      ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        ((ρ / 2) * kekatosEdgeCoord G S z p j l ^ 2 -
          lam p j l * kekatosEdgeCoord G S z p j l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦ hexp j l
    rw [hsplit]; congr 1
    rw [sum_neighborFinset_inter_eq_sum_varNeighbors G S p
      (fun j l ↦ (lam p j l - ρ * kekatosEdgeCoord G S z p j l) * kekatosCoord (x p) l +
        (ρ / 2) * kekatosCoord (x p) l ^ 2), ← Finset.sum_coe_sort (S p)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcoeff : ∑ j ∈ varNeighbors G S p l.1,
        (lam p j l.1 - ρ * kekatosEdgeCoord G S z p j l.1) =
        kekatosV G S ρ xPrev lam p l.1 := by
      have hterm : ∀ j ∈ varNeighbors G S p l.1,
          lam p j l.1 - ρ * kekatosEdgeCoord G S z p j l.1 =
            lam p j l.1 - (ρ / 2) * (kekatosCoord (xPrev p) l.1 +
              kekatosCoord (xPrev j) l.1) := fun j hj ↦ by
        rw [mem_varNeighbors] at hj; rw [kekatosEdgeCoord_of_mem G S z hj.1 l.2 hj.2]
        have hzval := kekatosZUpdate_of_symm G S ρ xPrev lam hj.1 l.2 hj.2
          (hsym p j hj.1 l.1 (Finset.mem_inter.mpr ⟨l.2, hj.2⟩))
        change z l.1 (varEdgeMk G S hj.1 l.2 hj.2) = _ at hzval
        rw [hzval, kekatosCoord_of_mem _ l.2, kekatosCoord_of_mem _ hj.2]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← varDegree_def G S p l.1]
      rfl
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcoeff, Finset.sum_const, nsmul_eq_mul,
      ← varDegree_def G S p l.1, kekatosCoord_of_mem _ l.2]
    ring
  rw [Finset.sum_congr rfl fun p _ ↦ hsum_node p, Finset.sum_add_distrib, EReal.coe_add,
    ← add_assoc, sum_ereal_add_coe_sum Finset.univ (fun p ↦ f p (x p))]
  rfl

/-- Node-wise decoupling equivalence for minimizing `kekatosAugLag` with respect to `x` under
multiplier antisymmetry and proper node costs. -/
theorem kekatos_x_decoupling_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    (f : ∀ p : V, (S p → ℝ) → EReal) (ρ : ℝ) (xPrev : ∀ p : V, S p → ℝ)
    (lam : V → V → ι → ℝ)
    (hsym : ∀ p j : V, G.Adj p j → ∀ l ∈ S p ∩ S j, lam p j l + lam j p l = 0)
    (hprop : ∀ p : V, TauCeti.IsProper (f p)) (x : ∀ p : V, S p → ℝ) :
    IsMinOn (fun x' ↦ kekatosAugLag G S f ρ x' (kekatosZUpdate G S ρ xPrev lam) lam)
        Set.univ x ↔
      ∀ p : V, IsMinOn (kekatosNodeObj G S f ρ xPrev lam p) Set.univ (x p) := by
  let z := kekatosZUpdate G S ρ xPrev lam
  let c : ℝ := ∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
    ((ρ / 2) * kekatosEdgeCoord G S z p j l ^ 2 - lam p j l * kekatosEdgeCoord G S z p j l)
  have hrew : (fun x' : ∀ p : V, S p → ℝ ↦ kekatosAugLag G S f ρ x' z lam) =
      fun x' ↦ ((c : ℝ) : EReal) + ∑ p : V, kekatosNodeObj G S f ρ xPrev lam p (x' p) :=
    funext fun x' ↦ by rw [kekatosAugLag_eq_sum_kekatosNodeObj G S f ρ x' xPrev lam hsym, add_comm]
  rw [hrew, isMinOn_ereal_add_const_iff _ (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  exact isMinOn_sum_ereal_iff
    (fun p u ↦ kekatosNodeObj G S f ρ xPrev lam p u)
    (fun p u ↦ EReal.add_ne_bot_iff.mpr ⟨(hprop p).ne_bot u, EReal.coe_ne_bot _⟩)
    (fun p ↦ let ⟨u₀, hu₀⟩ := (hprop p).exists_ne_top
      ⟨u₀, EReal.add_ne_top hu₀ (EReal.coe_ne_top _)⟩) x

/-- Aggregated dual update formula for `kekatosGamma` under multiplier antisymmetry when `ρ ≠ 0`. -/
theorem kekatosGamma_dualUpdate (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
    {ρ : ℝ} (hρ : ρ ≠ 0) (x' : ∀ p : V, S p → ℝ) (lam : V → V → ι → ℝ)
    (hsym : ∀ p j : V, G.Adj p j → ∀ l ∈ S p ∩ S j, lam p j l + lam j p l = 0)
    {p : V} {l : ι} (hlp : l ∈ S p) :
    let z' := kekatosZUpdate G S ρ x' lam
    let lam' := kekatosLambdaUpdate G S ρ x' z' lam
    kekatosGamma G S lam' p l = kekatosGamma G S lam p l +
      (ρ / 2) * ∑ j ∈ varNeighbors G S p l, (x' p ⟨l, hlp⟩ - kekatosCoord (x' j) l) := by
  intro z' lam'
  have hterm : ∀ j ∈ varNeighbors G S p l,
      lam' p j l = lam p j l + (ρ / 2) * (x' p ⟨l, hlp⟩ - kekatosCoord (x' j) l) := fun j hj ↦ by
    rw [mem_varNeighbors] at hj; rw [kekatosCoord_of_mem _ hj.2]
    exact kekatosLambdaUpdate_of_symm G S hρ x' lam hj.1 hlp hj.2
      (hsym p j hj.1 l (Finset.mem_inter.mpr ⟨hlp, hj.2⟩))
  simp only [kekatosGamma, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.mul_sum]

end KekatosADMM

end Kekatos

end Papers.arxiv_1312_0263
