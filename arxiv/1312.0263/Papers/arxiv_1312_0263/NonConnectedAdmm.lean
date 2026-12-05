module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. C. Mota, "Communication-Efficient
   Algorithms For Distributed Optimization", arXiv:1312.0263 (v1), https://arxiv.org/abs/1312.0263.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1312_0263.BaselineAdmm
public import Papers.arxiv_1312_0263.ConnectedClassAdmm
public import Papers.arxiv_1312_0263.SteinerTreeIlp

import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Non-Connected-Class Distributed ADMM (`arXiv:1312.0263v1`)

Formalization of Subsection 4.3.2 (`SubSec:DerivationNonConnected`), Algorithm 6 (`Alg:NonConn`),
closed-form Steiner coordinate updates, and the Kekatos–Giannakis Steiner-enlarged adaptation from
João F. C. Mota's thesis *Communication-Efficient Algorithms For Distributed Optimization*
(`arXiv:1312.0263v1`, Public Domain), proved under standard Lean axioms.

## Main declarations
- **Failure of unenlarged edge consensus**: `two_le_card_varNodes_of_not_isConnectedComponent`,
  `exists_isPartialConsensus_not_global_of_isNonConnectedVariable`,
  `isConnectedVariable_iff_forall_isPartialConsensus_exists_global`.
- **Steiner preprocessing (`Ass:Nonconnected`, `Eq:SteinerProb`, `Alg:NonConn`)**:
  `steinerNodes`, `steinerCompSet`, `enlargedDepSet`, `disjoint_steinerCompSet`,
  `subset_enlargedDepSet`, `steinerCompSet_eq_empty_of_isConnectedVariable`,
  `enlargedDepSet_eq_of_isConnectedVariable`, `mem_enlargedDepSet_iff_mem_enlargedVarSubgraph`,
  `coe_varNodes_enlargedDepSet`, `isConnectedVariable_enlargedDepSet`,
  `card_varNodes_le_enlargedDepSet`, `exists_steinerPreprocessing_of_connected`,
  `exists_steinerPreprocessing_of_isSteinerIlpOpt`,
  `exists_steinerPreprocessing_of_hasSteinerApproxRatio`.
- **Extended node objectives, `Alg:NonConn`, closed-form Steiner update & Kekatos adaptation**:
  `enlargedRestrict`, `enlargedZeroExtend`, `enlargedRestrict_enlargedZeroExtend`,
  `adjoint_enlargedRestrict`, `enlargedNodeObjs`,
  `isMinOn_primalObjective_iff_isMinOn_enlargedPartialCopyObj`,
  `isMinOn_enlargedObjective_iff_isMinOn_enlargedPartialCopyObj`, `IsNonConnAdmmSeq`,
  `nonConnAdmmStep`, `nonConnAdmmIter`, `isNonConnAdmmSeq_iff_isCadmmSeq`,
  `isNonConnAdmmSeq_nonConnAdmmIter`, `enlargedOrigSubObj`, `steinerClosedFormUpdate`,
  `cadmmNodeSubObj_enlarged_eq_orig_add_steiner`, `isCadmmNodeMin_enlarged_iff`,
  `kekatos_enlarged_consensus_iff`, `kekatosNodeObj_enlarged_eq_orig_add_steiner`.
- **Regularity & KKT lifting, convergence, flatness & $P_3$ witness**:
  `enlargedNodeObjs_isProper`, `enlargedNodeObjs_lowerSemicontinuous`,
  `enlargedNodeObjs_convex_epigraph`, `isConnectedClassKKT_enlarged_of_isConnectedClassKKT`,
  `exists_isNonConnAdmmSeq`, `nonConnAdmm_convergence_twoColor`,
  `nonConnAdmm_convergence_twoColor_of_connected`,
  `not_isStrongConvexEReal_enlargedNodeObjs_of_steiner`, `path3_nonConnected_admm_witness`.

## Source correspondence
- `02-MainMatter/partialClass.tex`: Subsection `SubSec:DerivationNonConnected` (lines 1233–1425),
  `Ass:Nonconnected`, `Eq:SteinerProb`, `Eq:NonConnectedManip`, Algorithm `Alg:NonConn`
  (`SubAlg:NonConn_Vec`–`SubAlg:NonConn_DualVar`), closed-form Steiner update (line 1424), and
  adaptation of Algorithm `Alg:Kekatos` to non-connected variables (lines 1341, 1424, 1430).

## Formalization notes
The enlarged degree $D'_{p,l}$ in the closed-form Steiner relay update (Section 4.3.2) is made
explicit in the formalization; see `Papers/arxiv-1312.0263/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1312_0263

open Filter Finset SimpleGraph Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace

section PrivateHelpers

private lemma ereal_add_le_add_const_iff' {c : EReal} (hcb : c ≠ ⊥) (hct : c ≠ ⊤) {a b : EReal} :
    a + c ≤ b + c ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
  rcases eq_or_ne b ⊤ with rfl | hbt; · exact le_top
  rcases eq_or_ne a ⊤ with rfl | hat
  · rw [EReal.top_add_of_ne_bot hcb, top_le_iff] at h; exact absurd h (EReal.add_ne_top hbt hct)
  rcases eq_or_ne a ⊥ with rfl | hab; · exact bot_le
  rcases eq_or_ne b ⊥ with rfl | hbb
  · rw [EReal.bot_add, le_bot_iff, EReal.add_eq_bot_iff] at h
    exact (hab (h.resolve_right hcb)).elim
  lift a to ℝ using ⟨hat, hab⟩; lift b to ℝ using ⟨hbt, hbb⟩; lift c to ℝ using ⟨hct, hcb⟩
  exact_mod_cast le_of_add_le_add_right (a := c) (by exact_mod_cast h)

private lemma real_inner_euclidean_eq_sum' {α : Type*} [Fintype α] (x y : EuclideanSpace ℝ α) :
    ⟪x, y⟫_ℝ = ∑ i : α, x i * y i := by
  rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_euclidean_eq_sum' {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) :
    ‖x‖ ^ 2 = ∑ i : α, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_euclidean_eq_sum']; simp [sq]

private lemma quad_complete_sq {d v u : ℝ} (hd : d ≠ 0) :
    v * u + d / 2 * u ^ 2 =
      (v * (-v / d) + d / 2 * (-v / d) ^ 2) + d / 2 * (u - (-v / d)) ^ 2 := by
  field_simp [hd]; ring

private lemma sum_union_disjoint_subtype {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hdisj : Disjoint s t) (g : ↥(s ∪ t) → ℝ) :
    (∑ l : ↥(s ∪ t), g l) = (∑ l : ↥s, g ⟨l.1, subset_union_left l.2⟩) +
      (∑ l : ↥t, g ⟨l.1, subset_union_right l.2⟩) := by
  let g' : ι → ℝ := fun i ↦ if hi : i ∈ s ∪ t then g ⟨i, hi⟩ else 0
  have hrew : ∀ (u : Finset ι) (hu : u ⊆ s ∪ t),
      (∑ l : ↥u, g ⟨l.1, hu l.2⟩) = ∑ i ∈ u, g' i := fun u hu ↦ by
    rw [← sum_coe_sort u]; exact sum_congr rfl fun l _ ↦ by simp only [g', dite_eq_left (hu l.2)]
  rw [hrew (s ∪ t) subset_rfl, hrew s subset_union_left, hrew t subset_union_right,
    sum_union hdisj]

private lemma shifted_half_norm_sq_props' {α : Type*} [Fintype α] (a : EuclideanSpace ℝ α) :
    let φ : EuclideanSpace ℝ α → EReal := fun u ↦ ((‖u - a‖ ^ 2 / 2 : ℝ) : EReal)
    TauCeti.IsProper φ ∧ LowerSemicontinuous φ ∧
      Convex ℝ {q : EuclideanSpace ℝ α × ℝ | φ q.1 ≤ q.2} ∧
      ∀ u, u - a ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ α)) φ u := by
  intro φ
  have hsc : TauCeti.IsStrongConvexEReal (1 : ℝ) φ := by
    refine TauCeti.isStrongConvexEReal_coe (strongConvexOn_iff_convex.mpr ?_)
    rw [show (fun u : EuclideanSpace ℝ α ↦ ‖u - a‖ ^ 2 / 2 - 1 / 2 * ‖u‖ ^ 2) =
        fun u ↦ -⟪u, a⟫_ℝ + ‖a‖ ^ 2 / 2 by ext u; rw [norm_sub_sq_real]; ring]
    exact ⟨convex_univ, fun u _ v _ s t _ _ hst ↦ by
      simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]; nlinarith⟩
  refine ⟨TauCeti.isProper_coe _,
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous,
    fun p hp q hq s t hs ht hst ↦ ?_, fun u ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    have hpt : φ p.1 ≠ ⊤ := fun h ↦ by simp [h] at hp
    have hqt : φ q.1 ≠ ⊤ := fun h ↦ by simp [h] at hq
    rw [← EReal.coe_toReal hpt (hsc.1 p.1), EReal.coe_le_coe_iff] at hp
    rw [← EReal.coe_toReal hqt (hsc.1 q.1), EReal.coe_le_coe_iff] at hq
    have h := hsc.2.2 hpt hqt hs ht hst; simp only [smul_eq_mul] at h
    rw [← EReal.coe_toReal (hsc.2.1 hpt hqt hs ht hst) (hsc.1 _), EReal.coe_le_coe_iff]
    nlinarith [show 0 ≤ (1 : ℝ) / 2 * s * t * ‖p.1 - q.1‖ ^ 2 by positivity]
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro z; rw [innerₗ_apply_apply]
    rw [show z - a = (u - a) + (z - u) by abel, norm_add_sq_real, real_inner_comm (u - a) (z - u)]
    linarith [sq_nonneg ‖z - u‖]

end PrivateHelpers

/-! ### 1. Failure of Unenlarged Edge Consensus & Component Cardinality -/

section ConsensusFailure

variable {V ι : Type*} [Fintype V]

/-- Under well-formulatedness, any non-connected component `l` has `2 ≤ (varNodes S l).card`. -/
theorem two_le_card_varNodes_of_not_isConnectedComponent {G : SimpleGraph V} {S : V → Finset ι}
    (hS : IsWellFormulated S) {l : ι} (hl : ¬ IsConnectedComponent G S l) :
    2 ≤ (varNodes S l).card := by
  classical
  obtain ⟨p, hp⟩ := hS l; have hp_mem : p ∈ varNodes S l := mem_varNodes.mpr hp
  by_contra hlt; have hle : (varNodes S l).card ≤ 1 := by omega
  exact hl (SimpleGraph.Connected.of_isUniversal (v := ⟨p, hp_mem⟩) fun ⟨q, hq⟩ hne ↦
    absurd (Subtype.ext (Finset.card_le_one.mp hle p hp_mem q hq)) hne)

/-- Under well-formulatedness, when the variable is non-connected, edgewise partial consensus on
`varSubgraph` admits a non-global copy vector `x`. -/
theorem exists_isPartialConsensus_not_global_of_isNonConnectedVariable {G : SimpleGraph V}
    {S : V → Finset ι} (hS : IsWellFormulated S) (hnc : IsNonConnectedVariable G S) :
    ∃ x : PartialNodeCopies S,
      IsPartialConsensus G S x ∧ ¬ ∃ z : ι → ℝ, x = partialCopy S z := by
  classical
  obtain ⟨l₀, hl₀⟩ := (isNonConnectedVariable_iff G S).mp hnc; obtain ⟨p₀, hp₀⟩ := hS l₀
  have hex : ∃ u v : varNodes S l₀, ¬ (varSubgraph G S l₀).Reachable u v := by
    by_contra! hall
    exact hl₀ ((isConnectedComponent_iff G S l₀).mpr
      (@SimpleGraph.Connected.mk _ _ hall ⟨⟨p₀, mem_varNodes.mpr hp₀⟩⟩))
  obtain ⟨u, v, huv⟩ := hex
  let x : PartialNodeCopies S := fun p ↦ WithLp.toLp 2 fun l : S p ↦
    if h : l.1 = l₀ then
      if (varSubgraph G S l₀).Reachable u ⟨p, h ▸ mem_varNodes.mpr l.2⟩ then 1 else 0 else 0
  refine ⟨x, fun l i j hi hj hadj ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · change (if h : l = l₀ then _ else 0) = (if h : l = l₀ then _ else 0)
    by_cases hl : l = l₀
    · subst hl; simp only [↓reduceDIte]
      have hadj' : (varSubgraph G S l).Adj ⟨i, mem_varNodes.mpr hi⟩ ⟨j, mem_varNodes.mpr hj⟩ := hadj
      have hiff : (varSubgraph G S l).Reachable u ⟨i, mem_varNodes.mpr hi⟩ ↔
          (varSubgraph G S l).Reachable u ⟨j, mem_varNodes.mpr hj⟩ :=
        ⟨fun hr ↦ hr.trans hadj'.reachable, fun hr ↦ hr.trans hadj'.symm.reachable⟩
      by_cases hr : (varSubgraph G S l).Reachable u ⟨i, mem_varNodes.mpr hi⟩
      · simp [hr, hiff.mp hr]
      · simp [hr, mt hiff.mpr hr]
    · simp [hl]
  · have hu1 : x u.1 ⟨l₀, mem_varNodes.mp u.2⟩ = 1 := by
      change (if h : l₀ = l₀ then _ else 0) = 1; simp [Reachable.rfl]
    have hv0 : x v.1 ⟨l₀, mem_varNodes.mp v.2⟩ = 0 := by
      change (if h : l₀ = l₀ then _ else 0) = 0; simp [huv]
    rw [hz, partialCopy_apply] at hu1 hv0; linarith

/-- Under well-formulatedness, `IsConnectedVariable G S` holds iff every `IsPartialConsensus G S x`
comes from a global vector `z : ι → ℝ`. -/
theorem isConnectedVariable_iff_forall_isPartialConsensus_exists_global {G : SimpleGraph V}
    {S : V → Finset ι} (hS : IsWellFormulated S) :
    IsConnectedVariable G S ↔
      ∀ x : PartialNodeCopies S, IsPartialConsensus G S x → ∃ z : ι → ℝ, x = partialCopy S z :=
  ⟨fun hconn x hx ↦ let ⟨z, hz⟩ := (isPartialConsensus_iff_exists_global hconn x).mp hx
    ⟨z, funext fun p ↦ by ext l; exact hz p l⟩,
   fun hall ↦ by
    by_contra hnot
    obtain ⟨x, hx, hng⟩ := exists_isPartialConsensus_not_global_of_isNonConnectedVariable hS hnot
    exact hng (hall x hx)⟩

end ConsensusFailure

/-! ### 2. Steiner Preprocessing & Enlarged Dependency Sets -/

section SteinerPreprocessing

variable {V ι : Type*} [Fintype V]

/-- Steiner relay nodes $\mathcal{S}_l = \mathcal{T}_l \setminus \mathcal{V}_l$ for component `l`
(`Alg:NonConn`, line 5): empty when `l` is connected. -/
noncomputable def steinerNodes (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (l : ι) : Finset V := by
  classical
  exact if IsConnectedComponent G S l then ∅
    else (univ.filter fun v ↦ v ∈ (T l).verts) \ varNodes S l

lemma steinerNodes_def [DecidableEq V] (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (l : ι) [Decidable (IsConnectedComponent G S l)]
    [DecidablePred (· ∈ (T l).verts)] :
    steinerNodes G S T l = if IsConnectedComponent G S l then ∅
      else (univ.filter fun v ↦ v ∈ (T l).verts) \ varNodes S l := by
  unfold steinerNodes; split_ifs with hl
  · rfl
  · ext v; simp [Finset.mem_sdiff, mem_varNodes]

@[simp, grind =] lemma mem_steinerNodes {G : SimpleGraph V} {S : V → Finset ι}
    {T : ι → G.Subgraph} {l : ι} {p : V} :
    p ∈ steinerNodes G S T l ↔ ¬ IsConnectedComponent G S l ∧ p ∈ (T l).verts ∧ l ∉ S p := by
  classical unfold steinerNodes; split_ifs with hl <;> rw [isConnectedComponent_iff] at hl
  · simp [hl]
  · simp [hl, Finset.mem_sdiff, mem_varNodes]

/-- Set $S_p'$ of components for which node `p` is a Steiner node (`Alg:NonConn`, line 6). -/
noncomputable def steinerCompSet [Fintype ι] (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) : Finset ι := by
  classical exact univ.filter fun l ↦ p ∈ steinerNodes G S T l

lemma steinerCompSet_def [Fintype ι] (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) [DecidablePred (fun l ↦ p ∈ steinerNodes G S T l)] :
    steinerCompSet G S T p = univ.filter fun l ↦ p ∈ steinerNodes G S T l := by
  unfold steinerCompSet; ext l; simp

@[simp, grind =] lemma mem_steinerCompSet [Fintype ι] {G : SimpleGraph V} {S : V → Finset ι}
    {T : ι → G.Subgraph} {p : V} {l : ι} :
    l ∈ steinerCompSet G S T p ↔ p ∈ steinerNodes G S T l := by
  classical simp [steinerCompSet]

/-- Enlarged dependency set $S_p \cup S_p'$ at node `p` (`Alg:NonConn`, lines 6–8). -/
noncomputable def enlargedDepSet [Fintype ι] (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) : Finset ι := by
  classical exact S p ∪ steinerCompSet G S T p

lemma enlargedDepSet_def [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) : enlargedDepSet G S T p = S p ∪ steinerCompSet G S T p := by
  unfold enlargedDepSet; ext l; simp

@[simp, grind =] lemma mem_enlargedDepSet [Fintype ι] {G : SimpleGraph V} {S : V → Finset ι}
    {T : ι → G.Subgraph} {p : V} {l : ι} :
    l ∈ enlargedDepSet G S T p ↔ l ∈ S p ∨ p ∈ steinerNodes G S T l := by
  classical simp [enlargedDepSet]

/-- Original dependencies `S p` and Steiner components `steinerCompSet G S T p` are disjoint. -/
theorem disjoint_steinerCompSet [Fintype ι] (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) : Disjoint (S p) (steinerCompSet G S T p) :=
  Finset.disjoint_left.mpr fun _ hl hst ↦ (mem_steinerNodes.mp (mem_steinerCompSet.mp hst)).2.2 hl

/-- `S p` is a subset of `enlargedDepSet G S T p`. -/
theorem subset_enlargedDepSet [Fintype ι] (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) : S p ⊆ enlargedDepSet G S T p :=
  fun _ hl ↦ mem_enlargedDepSet.mpr (Or.inl hl)

/-- `steinerCompSet G S T p` is a subset of `enlargedDepSet G S T p`. -/
theorem steinerCompSet_subset_enlargedDepSet [Fintype ι] (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) : steinerCompSet G S T p ⊆ enlargedDepSet G S T p :=
  fun _ hl ↦ mem_enlargedDepSet.mpr (Or.inr (mem_steinerCompSet.mp hl))

/-- When `S` is connected, `steinerCompSet G S T p` is empty. -/
theorem steinerCompSet_eq_empty_of_isConnectedVariable [Fintype ι] {G : SimpleGraph V}
    {S : V → Finset ι} (hS : IsConnectedVariable G S) (T : ι → G.Subgraph) (p : V) :
    steinerCompSet G S T p = ∅ := by
  ext l; simp [(isConnectedComponent_iff G S l).mp (hS l)]

/-- When `S` is connected, `enlargedDepSet G S T` equals `S`. -/
theorem enlargedDepSet_eq_of_isConnectedVariable [Fintype ι] {G : SimpleGraph V}
    {S : V → Finset ι} (hS : IsConnectedVariable G S) (T : ι → G.Subgraph) :
    enlargedDepSet G S T = S := by
  funext p; ext l; simp [(isConnectedComponent_iff G S l).mp (hS l)]

/-- Under Steiner preprocessing `hT`, `l ∈ enlargedDepSet G S T p` iff `p` belongs to
`(enlargedVarSubgraph G S T l).verts`. -/
theorem mem_enlargedDepSet_iff_mem_enlargedVarSubgraph [Fintype ι] {G : SimpleGraph V}
    {S : V → Finset ι} {T : ι → G.Subgraph}
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (p : V) (l : ι) :
    l ∈ enlargedDepSet G S T p ↔ p ∈ (enlargedVarSubgraph G S T l).verts := by
  classical
  rw [mem_enlargedDepSet, mem_steinerNodes]
  by_cases hl : IsConnectedComponent G S l
  · rw [enlargedVarSubgraph_of_isConnectedComponent G S T hl]
    have hlc := (isConnectedComponent_iff G S l).mp hl
    simp [hlc, Subgraph.induce_verts]
  · rw [enlargedVarSubgraph_of_not_isConnectedComponent G S T hl]
    have hv := (hT l hl).1
    have hlc : ¬ (varSubgraph G S l).Connected := mt (isConnectedComponent_iff G S l).mpr hl
    simp only [isConnectedComponent_iff, hlc, not_false_eq_true, true_and, Subgraph.verts_sup,
      Subgraph.induce_verts, Finset.mem_coe, Set.mem_union, mem_varNodes]
    exact ⟨fun h ↦ h.elim (fun hp ↦ Or.inr (hv p (mem_varNodes.mpr hp))) (fun h' ↦ Or.inr h'.1),
      fun h ↦ h.elim Or.inl fun hpT ↦ if hpS : l ∈ S p then Or.inl hpS else Or.inr ⟨hpT, hpS⟩⟩

/-- Under Steiner preprocessing `hT`, `varNodes (enlargedDepSet G S T) l` has vertex set
`(enlargedVarSubgraph G S T l).verts`. -/
theorem coe_varNodes_enlargedDepSet [Fintype ι] {G : SimpleGraph V} {S : V → Finset ι}
    {T : ι → G.Subgraph}
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (l : ι) :
    (varNodes (enlargedDepSet G S T) l : Set V) = (enlargedVarSubgraph G S T l).verts := by
  ext p; simp only [Finset.mem_coe, mem_varNodes]
  exact mem_enlargedDepSet_iff_mem_enlargedVarSubgraph hT p l

/-- Under Steiner preprocessing `hT`, `enlargedDepSet G S T` is a connected variable on `G`. -/
theorem isConnectedVariable_enlargedDepSet [Fintype ι] {G : SimpleGraph V} {S : V → Finset ι}
    {T : ι → G.Subgraph}
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l)) :
    IsConnectedVariable G (enlargedDepSet G S T) := fun l ↦ by
  rw [isConnectedComponent_iff]
  have hconn := Subgraph.connected_iff'.mp (enlargedVarSubgraph_connected G S T hT l)
  have hmem : ∀ x : V, x ∈ varNodes (enlargedDepSet G S T) l ↔
      x ∈ (enlargedVarSubgraph G S T l).verts :=
    fun x ↦ mem_varNodes.trans (mem_enlargedDepSet_iff_mem_enlargedVarSubgraph hT x l)
  obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
  refine @SimpleGraph.Connected.mk _ _ (fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_) ⟨⟨v₀, (hmem v₀).mpr hv₀⟩⟩
  obtain ⟨w⟩ := hconn.preconnected ⟨u, (hmem u).mp hu⟩ ⟨v, (hmem v).mp hv⟩
  have hwalk : ∀ {a b : (enlargedVarSubgraph G S T l).verts},
      (enlargedVarSubgraph G S T l).coe.Walk a b →
      (varSubgraph G (enlargedDepSet G S T) l).Reachable
        ⟨a.1, (hmem a.1).mpr a.2⟩ ⟨b.1, (hmem b.1).mpr b.2⟩ := fun {a b} w' ↦ by
    induction w' with
    | nil => exact .rfl
    | cons hadj _ ih =>
      have hadjG : G.Adj _ _ :=
        (enlargedVarSubgraph G S T l).adj_sub ((Subgraph.coe_adj _ _ _).mp hadj)
      exact (Adj.reachable ((varSubgraph_adj G (enlargedDepSet G S T) l _ _).mpr hadjG)).trans ih
  exact hwalk w

/-- Enlarging dependency sets preserves or increases `(varNodes S l).card`. -/
theorem card_varNodes_le_enlargedDepSet [Fintype ι] (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (l : ι) :
    (varNodes S l).card ≤ (varNodes (enlargedDepSet G S T) l).card :=
  Finset.card_le_card fun _ hp ↦
    mem_varNodes.mpr (subset_enlargedDepSet G S T _ (mem_varNodes.mp hp))

/-- On any connected network `G`, Steiner preprocessing trees exist from `(G, S)` alone. -/
theorem exists_steinerPreprocessing_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (S : V → Finset ι) :
    ∃ T : ι → G.Subgraph,
      ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l) := by
  choose T hT using fun l : ι ↦ exists_isSteinerTree_of_connected hG (varNodes S l)
  exact ⟨T, fun l _ ↦ hT l⟩

/-- Cut-ILP Steiner preprocessing (`Eq:SteinerProb`): optimal 0–1 Steiner ILP solutions `zStar l`
for strictly positive edge costs yield minimum-cost Steiner trees making `enlargedDepSet G S T`
connected. -/
theorem exists_steinerPreprocessing_of_isSteinerIlpOpt [LinearOrder V] [Fintype ι]
    {G : SimpleGraph V} {S : V → Finset ι} (hS : IsWellFormulated S)
    {c : ι → OrientedEdge G → ℝ} (hc : ∀ l e, 0 < c l e) {zStar : ι → OrientedEdge G → ℝ}
    (hOpt : ∀ l : ι, ¬ IsConnectedComponent G S l →
      IsSteinerIlpOpt G (varNodes S l) (c l) (zStar l)) :
    let T : ι → G.Subgraph := fun l ↦ steinerSupportSubgraph G (varNodes S l) (zStar l)
    (∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l)) ∧
      (∀ l : ι, ¬ IsConnectedComponent G S l →
        IsMinOn (steinerTreeCost G (c l)) {T' | IsSteinerTree G (varNodes S l) T'} (T l)) ∧
      IsConnectedVariable G (enlargedDepSet G S T) := by
  intro T
  have hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l) :=
    fun l hl ↦ isSteinerTree_supportSubgraph_of_isSteinerIlpOpt
      (let ⟨p, hp⟩ := hS l; ⟨p, mem_varNodes.mpr hp⟩) (hc l) (hOpt l hl)
  exact ⟨hT, fun l hl ↦ isMinOn_steinerTreeCost_supportSubgraph_of_isSteinerIlpOpt (hOpt l hl),
    isConnectedVariable_enlargedDepSet hT⟩

/-- Approximate cut-ILP Steiner preprocessing (`Eq:SteinerProb`): `α`-approximate 0–1 Steiner ILP
solutions prune to `α`-approximate Steiner trees making `enlargedDepSet G S T` connected. -/
theorem exists_steinerPreprocessing_of_hasSteinerApproxRatio [LinearOrder V] [Fintype ι]
    {G : SimpleGraph V} {S : V → Finset ι} (hS : IsWellFormulated S)
    {c : ι → OrientedEdge G → ℝ} (hc : ∀ l e, 0 ≤ c l e) {α : ℝ}
    {zBar : ι → OrientedEdge G → ℝ}
    (hApprox : ∀ l : ι, ¬ IsConnectedComponent G S l →
      HasSteinerApproxRatio G (varNodes S l) (c l) α (zBar l)) :
    ∃ T : ι → G.Subgraph,
      (∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l)) ∧
      (∀ l : ι, ¬ IsConnectedComponent G S l →
        ∀ TStar : G.Subgraph, IsSteinerTree G (varNodes S l) TStar →
          steinerTreeCost G (c l) (T l) ≤ α * steinerTreeCost G (c l) TStar) ∧
      IsConnectedVariable G (enlargedDepSet G S T) := by
  classical
  have hex : ∀ l : ι, ∃ Tl : G.Subgraph, ¬ IsConnectedComponent G S l →
      IsSteinerTree G (varNodes S l) Tl ∧
      ∀ TStar : G.Subgraph, IsSteinerTree G (varNodes S l) TStar →
        steinerTreeCost G (c l) Tl ≤ α * steinerTreeCost G (c l) TStar := fun l ↦ by
    by_cases hl : IsConnectedComponent G S l
    · exact ⟨⊥, fun h ↦ absurd hl h⟩
    · obtain ⟨Tl, hTl, _, hcost⟩ := (hApprox l hl).exists_isSteinerTree_approx
        (let ⟨p, hp⟩ := hS l; ⟨p, mem_varNodes.mpr hp⟩) (hc l)
      exact ⟨Tl, fun _ ↦ ⟨hTl, hcost⟩⟩
  choose T hT using hex
  exact ⟨T, fun l hl ↦ (hT l hl).1, fun l hl ↦ (hT l hl).2,
    isConnectedVariable_enlargedDepSet fun l hl ↦ (hT l hl).1⟩

end SteinerPreprocessing

/-! ### 3. Extended Node Objectives, Algorithm 6, Closed-Form Steiner Update & Kekatos -/

section Algorithm43

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- Continuous linear coordinate restriction $x_{S_p \cup S_p'}^{(p)} \mapsto x_{S_p}^{(p)}$. -/
noncomputable def enlargedRestrict (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (p : V) : EuclideanSpace ℝ (enlargedDepSet G S T p) →L[ℝ] EuclideanSpace ℝ (S p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun xp ↦ WithLp.toLp 2 fun l : S p ↦ xp ⟨l.1, subset_enlargedDepSet G S T p l.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma enlargedRestrict_apply (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) (xp : EuclideanSpace ℝ (enlargedDepSet G S T p)) (l : S p) :
    enlargedRestrict G S T p xp l = xp ⟨l.1, subset_enlargedDepSet G S T p l.2⟩ := rfl

/-- Continuous linear zero-extension $u \in \mathbb{R}^{S_p} \mapsto (u, 0)$ on `steinerCompSet`. -/
noncomputable def enlargedZeroExtend (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (p : V) : EuclideanSpace ℝ (S p) →L[ℝ] EuclideanSpace ℝ (enlargedDepSet G S T p) := by
  classical
  exact LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun l : enlargedDepSet G S T p ↦
        if hl : l.1 ∈ S p then u ⟨l.1, hl⟩ else 0
      map_add' := fun u v ↦ by
        ext l; change (if hl : l.1 ∈ S p then (u + v) ⟨l.1, hl⟩ else 0) = _
        by_cases hl : l.1 ∈ S p <;> simp [hl]
      map_smul' := fun r u ↦ by
        ext l; change (if hl : l.1 ∈ S p then (r • u) ⟨l.1, hl⟩ else 0) = _
        by_cases hl : l.1 ∈ S p <;> simp [hl] }

lemma enlargedZeroExtend_apply_of_mem (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (p : V) (u : EuclideanSpace ℝ (S p)) {l : enlargedDepSet G S T p} (hl : l.1 ∈ S p) :
    enlargedZeroExtend G S T p u l = u ⟨l.1, hl⟩ := by
  classical change (if h : l.1 ∈ S p then u ⟨l.1, h⟩ else 0) = u ⟨l.1, hl⟩; simp [hl]

lemma enlargedZeroExtend_apply_of_notMem (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) (u : EuclideanSpace ℝ (S p)) {l : enlargedDepSet G S T p}
    (hl : l.1 ∉ S p) : enlargedZeroExtend G S T p u l = 0 := by
  classical change (if h : l.1 ∈ S p then u ⟨l.1, h⟩ else 0) = 0; simp [hl]

/-- Restricting a zero-extended vector recovers the original vector on `S p`. -/
@[simp] theorem enlargedRestrict_enlargedZeroExtend (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (p : V) (u : EuclideanSpace ℝ (S p)) :
    enlargedRestrict G S T p (enlargedZeroExtend G S T p u) = u := by
  ext l; rw [enlargedRestrict_apply, enlargedZeroExtend_apply_of_mem G S T p u l.2]

/-- Restricting `partialCopy (enlargedDepSet G S T) z p` recovers `partialCopy S z p`. -/
@[simp] theorem enlargedRestrict_partialCopy (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (z : ι → ℝ) (p : V) :
    enlargedRestrict G S T p (partialCopy (enlargedDepSet G S T) z p) = partialCopy S z p := by
  ext l; rfl

/-- The Hilbert-space adjoint of `enlargedRestrict` is `enlargedZeroExtend`. -/
theorem adjoint_enlargedRestrict (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (p : V) : (enlargedRestrict G S T p).adjoint = enlargedZeroExtend G S T p := by
  classical
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun xp ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_euclidean_eq_sum',
    real_inner_euclidean_eq_sum']
  let term : ∀ l : ↥(S p ∪ steinerCompSet G S T p), ℝ := fun l ↦
    xp ⟨l.1, (enlargedDepSet_def G S T p).symm ▸ l.2⟩ *
      enlargedZeroExtend G S T p u ⟨l.1, (enlargedDepSet_def G S T p).symm ▸ l.2⟩
  have hsum : (∑ i : enlargedDepSet G S T p, xp i * enlargedZeroExtend G S T p u i) =
      ∑ i : ↥(S p ∪ steinerCompSet G S T p), term i :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by rw [enlargedDepSet_def]) _ _ fun _ ↦ rfl
  rw [hsum, sum_union_disjoint_subtype (disjoint_steinerCompSet G S T p) term]
  have hzero : (∑ l : steinerCompSet G S T p, term ⟨l.1, subset_union_right l.2⟩) = 0 :=
    sum_eq_zero fun l _ ↦ by
      dsimp only [term]
      rw [enlargedZeroExtend_apply_of_notMem G S T p u
        (Finset.disjoint_right.mp (disjoint_steinerCompSet G S T p) l.2), mul_zero]
  rw [hzero, add_zero]
  exact sum_congr rfl fun l _ ↦ by
    dsimp only [term]; rw [enlargedRestrict_apply, enlargedZeroExtend_apply_of_mem G S T p u l.2]

/-- Extended node objectives (`Eq:NonConnectedManip`):
`p ↦ (xp ↦ f p (enlargedRestrict ... xp))`. -/
noncomputable def enlargedNodeObjs (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (f : PartialNodeObjs S) : PartialNodeObjs (enlargedDepSet G S T) :=
  fun p xp ↦ f p (enlargedRestrict G S T p xp)

lemma enlargedNodeObjs_def (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (f : PartialNodeObjs S) :
    enlargedNodeObjs G S T f = fun p xp ↦ f p (enlargedRestrict G S T p xp) := rfl

@[simp, grind =] lemma enlargedNodeObjs_apply (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (f : PartialNodeObjs S) (p : V)
    (xp : EuclideanSpace ℝ (enlargedDepSet G S T p)) :
    enlargedNodeObjs G S T f p xp = f p (enlargedRestrict G S T p xp) := rfl

/-- Evaluating `partialCopyObj` on `enlargedNodeObjs` at `partialCopy` recovers
`primalObjective S`. -/
theorem partialCopyObj_enlargedNodeObjs_partialCopy (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (f : PartialNodeObjs S) (z : ι → ℝ) :
    partialCopyObj (enlargedDepSet G S T) (enlargedNodeObjs G S T f)
        (partialCopy (enlargedDepSet G S T) z) =
      primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u)) z := by
  rw [partialCopyObj_def, primalObjective_def]; exact sum_congr rfl fun _ _ ↦ rfl

/-- Equivalence of global minimizers between `primalObjective S` and `partialCopyObj` for the
Steiner-enlarged problem (`Eq:NonConnectedManip`). -/
theorem isMinOn_primalObjective_iff_isMinOn_enlargedPartialCopyObj {G : SimpleGraph V}
    {S : V → Finset ι} {T : ι → G.Subgraph}
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (f : PartialNodeObjs S) (z : ι → ℝ) :
    IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ z ↔
      IsMinOn (partialCopyObj (enlargedDepSet G S T) (enlargedNodeObjs G S T f))
        { x | IsPartialConsensus G (enlargedDepSet G S T) x }
        (partialCopy (enlargedDepSet G S T) z) := by
  have hmin := isMinOn_primalObjective_iff_isMinOn_partialCopyObj
    (isConnectedVariable_enlargedDepSet hT) (enlargedNodeObjs G S T f) z
  have hobj : primalObjective (enlargedDepSet G S T)
      (fun p u ↦ enlargedNodeObjs G S T f p (WithLp.toLp 2 u)) =
      primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u)) := by
    funext w; rw [primalObjective_def, primalObjective_def]; exact sum_congr rfl fun _ _ ↦ rfl
  rwa [hobj] at hmin

/-- Equivalence of global minimizers between `enlargedObjective` (`Eq:NonConnectedManip`) and
`partialCopyObj` on `enlargedDepSet G S T`. -/
theorem isMinOn_enlargedObjective_iff_isMinOn_enlargedPartialCopyObj {G : SimpleGraph V}
    {S : V → Finset ι} {T : ι → G.Subgraph}
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (f : PartialNodeObjs S) (z : ι → ℝ) :
    IsMinOn (enlargedObjective G S T (fun p u ↦ f p (WithLp.toLp 2 u)))
        { y | IsEnlargedConsensus G S T y } (enlargedCopy G S T z) ↔
      IsMinOn (partialCopyObj (enlargedDepSet G S T) (enlargedNodeObjs G S T f))
        { x | IsPartialConsensus G (enlargedDepSet G S T) x }
        (partialCopy (enlargedDepSet G S T) z) :=
  (isMinOn_primalObjective_iff_isMinOn_enlargedObjective G S T hT
    (fun p u ↦ f p (WithLp.toLp 2 u)) z).symm.trans
    (isMinOn_primalObjective_iff_isMinOn_enlargedPartialCopyObj hT f z)

/-- Sequence predicate for Algorithm 6 (`Alg:NonConn`, `SubAlg:NonConn_Vec`–
`SubAlg:NonConn_DualVar`): color-sweep ADMM on `enlargedDepSet G S T` and `enlargedNodeObjs`. -/
def IsNonConnAdmmSeq {C : ℕ} (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (x γ : ℕ → PartialNodeCopies (enlargedDepSet G S T)) : Prop :=
  x 0 = 0 ∧ γ 0 = 0 ∧ ∀ k : ℕ,
    (∀ p : V, IsCadmmNodeMin G (enlargedDepSet G S T) ρ (enlargedNodeObjs G S T f) p
      (cadmmVec G (enlargedDepSet G S T) col ρ (x k) (x (k + 1)) (γ k) p) (x (k + 1) p)) ∧
    (∀ p : V, γ (k + 1) p = cadmmGammaUpdate G (enlargedDepSet G S T) ρ (x (k + 1)) (γ k) p)

lemma isNonConnAdmmSeq_def {C : ℕ} (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (x γ : ℕ → PartialNodeCopies (enlargedDepSet G S T)) :
    IsNonConnAdmmSeq G S T col f ρ x γ ↔
      x 0 = 0 ∧ γ 0 = 0 ∧ ∀ k : ℕ,
        (∀ p : V, IsCadmmNodeMin G (enlargedDepSet G S T) ρ (enlargedNodeObjs G S T f) p
          (cadmmVec G (enlargedDepSet G S T) col ρ (x k) (x (k + 1)) (γ k) p) (x (k + 1) p)) ∧
        (∀ p : V, γ (k + 1) p = cadmmGammaUpdate G (enlargedDepSet G S T) ρ (x (k + 1)) (γ k) p) :=
  Iff.rfl

/-- Algorithm 6 (`IsNonConnAdmmSeq`) coincides with `IsCadmmSeq` on `enlargedDepSet G S T`. -/
@[simp, grind =] theorem isNonConnAdmmSeq_iff_isCadmmSeq {C : ℕ} (G : SimpleGraph V)
    (S : V → Finset ι) (T : ι → G.Subgraph) (col : G.Coloring (Fin C)) (f : PartialNodeObjs S)
    (ρ : ℝ) (x γ : ℕ → PartialNodeCopies (enlargedDepSet G S T)) :
    IsNonConnAdmmSeq G S T col f ρ x γ ↔
      IsCadmmSeq G (enlargedDepSet G S T) col (enlargedNodeObjs G S T f) ρ x γ := Iff.rfl

/-- Single step of Algorithm 6 (`Alg:NonConn`) on `(x, γ)`. -/
noncomputable def nonConnAdmmStep {C : ℕ} (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (s : PartialNodeCopies (enlargedDepSet G S T) × PartialNodeCopies (enlargedDepSet G S T)) :
    PartialNodeCopies (enlargedDepSet G S T) × PartialNodeCopies (enlargedDepSet G S T) :=
  cadmmStep G (enlargedDepSet G S T) col (enlargedNodeObjs G S T f) ρ s

lemma nonConnAdmmStep_def {C : ℕ} (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (s : PartialNodeCopies (enlargedDepSet G S T) × PartialNodeCopies (enlargedDepSet G S T)) :
    nonConnAdmmStep G S T col f ρ s =
      cadmmStep G (enlargedDepSet G S T) col (enlargedNodeObjs G S T f) ρ s := rfl

/-- Explicit iterator of Algorithm 6 (`Alg:NonConn`) starting from `(0, 0)`. -/
noncomputable def nonConnAdmmIter {C : ℕ} (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ) (k : ℕ) :
    PartialNodeCopies (enlargedDepSet G S T) × PartialNodeCopies (enlargedDepSet G S T) :=
  cadmmIter G (enlargedDepSet G S T) col (enlargedNodeObjs G S T f) ρ k

@[simp, grind =] lemma nonConnAdmmIter_zero {C : ℕ} (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ) :
    nonConnAdmmIter G S T col f ρ 0 = (0, 0) := rfl

@[simp, grind =] lemma nonConnAdmmIter_succ {C : ℕ} (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ) (k : ℕ) :
    nonConnAdmmIter G S T col f ρ (k + 1) =
      nonConnAdmmStep G S T col f ρ (nonConnAdmmIter G S T col f ρ k) :=
  cadmmIter_succ G (enlargedDepSet G S T) col (enlargedNodeObjs G S T f) ρ k

/-- When every enlarged node subproblem admits a minimizer, `nonConnAdmmIter` satisfies
`IsNonConnAdmmSeq`. -/
theorem isNonConnAdmmSeq_nonConnAdmmIter {C : ℕ} (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (hex : ∀ (p : V) (v : EuclideanSpace ℝ (enlargedDepSet G S T p)),
      ∃ u, IsCadmmNodeMin G (enlargedDepSet G S T) ρ (enlargedNodeObjs G S T f) p v u) :
    IsNonConnAdmmSeq G S T col f ρ (fun k ↦ (nonConnAdmmIter G S T col f ρ k).1)
      (fun k ↦ (nonConnAdmmIter G S T col f ρ k).2) :=
  isCadmmSeq_cadmmIter col (enlargedNodeObjs G S T f) ρ hex

/-- Original-component subproblem objective on `S p` inside step `SubAlg:NonConn_Prob`. -/
noncomputable def enlargedOrigSubObj (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (ρ : ℝ) (f : PartialNodeObjs S) (p : V)
    (v : EuclideanSpace ℝ (enlargedDepSet G S T p)) (u : EuclideanSpace ℝ (S p)) : EReal :=
  f p u + ((∑ l : S p, (v ⟨l.1, subset_enlargedDepSet G S T p l.2⟩ * u l +
    (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) * (u l) ^ 2) : ℝ) : EReal)

lemma enlargedOrigSubObj_def (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (ρ : ℝ) (f : PartialNodeObjs S) (p : V)
    (v : EuclideanSpace ℝ (enlargedDepSet G S T p)) (u : EuclideanSpace ℝ (S p)) :
    enlargedOrigSubObj G S T ρ f p v u =
      f p u + ((∑ l : S p, (v ⟨l.1, subset_enlargedDepSet G S T p l.2⟩ * u l +
        (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) * (u l) ^ 2) : ℝ) : EReal) := rfl

/-- Closed-form update $-v_l^{(p),k} / (\rho D_{p,l}')$ for Steiner coordinate $l \in S_p'$. -/
noncomputable def steinerClosedFormUpdate (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (ρ : ℝ) (p : V)
    (v : EuclideanSpace ℝ (enlargedDepSet G S T p)) (l : steinerCompSet G S T p) : ℝ :=
  -v ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ /
    (ρ * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ))

lemma steinerClosedFormUpdate_def (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (ρ : ℝ) (p : V) (v : EuclideanSpace ℝ (enlargedDepSet G S T p))
    (l : steinerCompSet G S T p) : steinerClosedFormUpdate G S T ρ p v l =
      -v ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ /
        (ρ * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ)) := rfl

/-- Decomposition of `SubAlg:NonConn_Prob` into `enlargedOrigSubObj` plus the separable Steiner
quadratic sum over `steinerCompSet G S T p`. -/
theorem cadmmNodeSubObj_enlarged_eq_orig_add_steiner (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (ρ : ℝ) (f : PartialNodeObjs S) (p : V)
    (v xp : EuclideanSpace ℝ (enlargedDepSet G S T p)) :
    cadmmNodeSubObj G (enlargedDepSet G S T) ρ (enlargedNodeObjs G S T f) p v xp =
      enlargedOrigSubObj G S T ρ f p v (enlargedRestrict G S T p xp) +
        ((∑ l : steinerCompSet G S T p,
          (v ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ *
              xp ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ +
            (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) *
              (xp ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩) ^ 2) : ℝ) : EReal) := by
  classical
  rw [cadmmNodeSubObj_def, enlargedOrigSubObj_def, enlargedNodeObjs_apply]
  let term : ∀ l : ↥(S p ∪ steinerCompSet G S T p), ℝ := fun l ↦
    v ⟨l.1, (enlargedDepSet_def G S T p).symm ▸ l.2⟩ *
        xp ⟨l.1, (enlargedDepSet_def G S T p).symm ▸ l.2⟩ +
      (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) *
        (xp ⟨l.1, (enlargedDepSet_def G S T p).symm ▸ l.2⟩) ^ 2
  have hsum : (∑ l : enlargedDepSet G S T p,
      (v l * xp l + (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) * (xp l) ^ 2)) =
      ∑ l : ↥(S p ∪ steinerCompSet G S T p), term l :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by rw [enlargedDepSet_def]) _ _ fun _ ↦ rfl
  rw [hsum, sum_union_disjoint_subtype (disjoint_steinerCompSet G S T p) term, EReal.coe_add,
    ← add_assoc]; rfl

/-- Closed-form decoupling of `SubAlg:NonConn_Prob`: `xp` minimizes the enlarged node subproblem
iff its restriction to `S p` minimizes `enlargedOrigSubObj` and every Steiner coordinate equals
`steinerClosedFormUpdate`. -/
theorem isCadmmNodeMin_enlarged_iff {G : SimpleGraph V} {S : V → Finset ι} {T : ι → G.Subgraph}
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (hcard : ∀ l : ι, 2 ≤ (varNodes S l).card) {ρ : ℝ} (hρ : 0 < ρ)
    {f : PartialNodeObjs S} {p : V} (hprop : TauCeti.IsProper (f p))
    (v xp : EuclideanSpace ℝ (enlargedDepSet G S T p)) :
    IsCadmmNodeMin G (enlargedDepSet G S T) ρ (enlargedNodeObjs G S T f) p v xp ↔
      (∀ u : EuclideanSpace ℝ (S p),
        enlargedOrigSubObj G S T ρ f p v (enlargedRestrict G S T p xp) ≤
          enlargedOrigSubObj G S T ρ f p v u) ∧
      (∀ l : steinerCompSet G S T p,
        xp ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ =
          steinerClosedFormUpdate G S T ρ p v l) := by
  classical
  have hdeg_pos : ∀ l : steinerCompSet G S T p,
      0 < ρ * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) := fun l ↦
    mul_pos hρ (Nat.cast_pos.mpr (varDegree_pos_of_isConnectedVariable
      (isConnectedVariable_enlargedDepSet hT)
      (fun l' ↦ (hcard l').trans (card_varNodes_le_enlargedDepSet G S T l'))
      (steinerCompSet_subset_enlargedDepSet G S T p l.2)))
  let cStar : ℝ := ∑ l : steinerCompSet G S T p,
    (v ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ *
        steinerClosedFormUpdate G S T ρ p v l +
      (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) *
        (steinerClosedFormUpdate G S T ρ p v l) ^ 2)
  let sqDiff : EuclideanSpace ℝ (enlargedDepSet G S T p) → ℝ := fun w ↦
    ∑ l : steinerCompSet G S T p, (ρ * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ)) / 2 *
      (w ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ -
        steinerClosedFormUpdate G S T ρ p v l) ^ 2
  have hquad : ∀ w : EuclideanSpace ℝ (enlargedDepSet G S T p),
      (∑ l : steinerCompSet G S T p,
        (v ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ *
            w ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ +
          (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) *
            (w ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩) ^ 2)) =
      cStar + sqDiff w := fun w ↦ by
    dsimp only [cStar, sqDiff]; rw [← sum_add_distrib]; refine sum_congr rfl fun l _ ↦ ?_
    rw [show (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) =
      (ρ * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ)) / 2 by ring]
    exact quad_complete_sq (hdeg_pos l).ne'
  have hsq_nn : ∀ w, 0 ≤ sqDiff w := fun _ ↦
    sum_nonneg fun l _ ↦ mul_nonneg (half_pos (hdeg_pos l)).le (sq_nonneg _)
  have hcomb : ∀ u : EuclideanSpace ℝ (S p), ∃ w : EuclideanSpace ℝ (enlargedDepSet G S T p),
      enlargedRestrict G S T p w = u ∧ sqDiff w = 0 := fun u ↦ by
    let w : EuclideanSpace ℝ (enlargedDepSet G S T p) := WithLp.toLp 2 fun l ↦
      if hl : l.1 ∈ S p then u ⟨l.1, hl⟩
      else steinerClosedFormUpdate G S T ρ p v ⟨l.1, (mem_enlargedDepSet.mp l.2).elim
        (fun h1 ↦ absurd h1 hl) (fun h2 ↦ mem_steinerCompSet.mpr h2)⟩
    refine ⟨w, by ext l; change (if hl : l.1 ∈ S p then u ⟨l.1, hl⟩ else _) = u l; simp [l.2],
      sum_eq_zero fun l _ ↦ ?_⟩
    have hnot : l.1 ∉ S p := Finset.disjoint_right.mp (disjoint_steinerCompSet G S T p) l.2
    have hw : w ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ =
        steinerClosedFormUpdate G S T ρ p v l := by
      change (if hl : l.1 ∈ S p then u ⟨l.1, hl⟩ else _) = _; simp [hnot]
    rw [hw, sub_self, sq, mul_zero, mul_zero]
  rw [isCadmmNodeMin_iff]; simp_rw [cadmmNodeSubObj_enlarged_eq_orig_add_steiner, hquad]
  constructor
  · intro hmin
    have horig_bot : ∀ u, enlargedOrigSubObj G S T ρ f p v u ≠ ⊥ := fun u ↦
      EReal.add_ne_bot_iff.mpr ⟨hprop.ne_bot u, EReal.coe_ne_bot _⟩
    obtain ⟨u₀, hu₀⟩ := hprop.exists_ne_top; obtain ⟨w₀, hw₀_r, hw₀_s⟩ := hcomb u₀
    have hxp_top : enlargedOrigSubObj G S T ρ f p v (enlargedRestrict G S T p xp) ≠ ⊤ := fun ht ↦ by
      have hle := hmin w₀
      rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), hw₀_r, hw₀_s, add_zero,
        top_le_iff] at hle
      exact EReal.add_ne_top (EReal.add_ne_top hu₀ (EReal.coe_ne_top _)) (EReal.coe_ne_top _) hle
    obtain ⟨w₁, hw₁_r, hw₁_s⟩ := hcomb (enlargedRestrict G S T p xp)
    have hle₁ := hmin w₁; rw [hw₁_r, hw₁_s, add_zero] at hle₁
    have hxp_bot := horig_bot (enlargedRestrict G S T p xp)
    generalize ha : enlargedOrigSubObj G S T ρ f p v (enlargedRestrict G S T p xp) = a
      at hle₁ hxp_top hxp_bot
    lift a to ℝ using ⟨hxp_top, hxp_bot⟩
    have hsq_xp : sqDiff xp = 0 := le_antisymm (by
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle₁; linarith) (hsq_nn xp)
    refine ⟨fun u ↦ ?_, fun l ↦ ?_⟩
    · obtain ⟨wu, hwu_r, hwu_s⟩ := hcomb u; have hleu := hmin wu
      rw [ha, hsq_xp, add_zero, hwu_r, hwu_s, add_zero] at hleu
      exact (ereal_add_le_add_const_iff' (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp hleu
    · have hl0 := (sum_eq_zero_iff_of_nonneg fun l' _ ↦
        mul_nonneg (half_pos (hdeg_pos l')).le (sq_nonneg _)).mp hsq_xp l (mem_univ l)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hl0).resolve_left (half_pos (hdeg_pos l)).ne'))
  · rintro ⟨horig, hsteiner⟩ w
    have hsq_xp : sqDiff xp = 0 :=
      sum_eq_zero fun l _ ↦ by rw [hsteiner l, sub_self, sq, mul_zero, mul_zero]
    rw [hsq_xp, add_zero]
    exact add_le_add (horig (enlargedRestrict G S T p w))
      (EReal.coe_le_coe_iff.mpr (by linarith [hsq_nn w]))

/-- Edgewise consensus equivalence for `Alg:Kekatos` adapted via `enlargedDepSet G S T`. -/
theorem kekatos_enlarged_consensus_iff [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : V → Finset ι} {T : ι → G.Subgraph}
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (x : ∀ p : V, enlargedDepSet G S T p → ℝ)
    (z : ∀ l : ι, VarEdge G (enlargedDepSet G S T) l → ℝ) :
    (∀ (p j : V) (hj : j ∈ G.neighborFinset p) (l : ι)
        (hl : l ∈ enlargedDepSet G S T p ∩ enlargedDepSet G S T j),
        x p ⟨l, (Finset.mem_inter.mp hl).1⟩ =
          z l (varEdgeMk G (enlargedDepSet G S T) ((SimpleGraph.mem_neighborFinset G p j).mp hj)
            (Finset.mem_inter.mp hl).1 (Finset.mem_inter.mp hl).2)) ↔
      ∃ xStar : ι → ℝ,
        (∀ p : V, ∀ l : enlargedDepSet G S T p, x p l = xStar l.1) ∧
          (∀ l : ι, ∀ e : VarEdge G (enlargedDepSet G S T) l, z l e = xStar l) :=
  kekatos_consensus_iff (isConnectedVariable_enlargedDepSet hT) x z

/-- Exact Steiner coordinate decoupling of `kekatosNodeObj` on `enlargedDepSet G S T`. -/
theorem kekatosNodeObj_enlarged_eq_orig_add_steiner [DecidableEq ι] (G : SimpleGraph V)
    (S : V → Finset ι) (T : ι → G.Subgraph) (f : ∀ p : V, (S p → ℝ) → EReal) (ρ : ℝ)
    (xPrev : ∀ p : V, enlargedDepSet G S T p → ℝ) (lam : V → V → ι → ℝ) (p : V)
    (u : enlargedDepSet G S T p → ℝ) :
    kekatosNodeObj G (enlargedDepSet G S T)
        (fun q uq ↦ f q (fun l : S q ↦ uq ⟨l.1, subset_enlargedDepSet G S T q l.2⟩))
        ρ xPrev lam p u =
      (f p (fun l : S p ↦ u ⟨l.1, subset_enlargedDepSet G S T p l.2⟩) +
        ((∑ l : S p,
          (kekatosV G (enlargedDepSet G S T) ρ xPrev lam p l.1 *
              u ⟨l.1, subset_enlargedDepSet G S T p l.2⟩ +
            (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) *
              (u ⟨l.1, subset_enlargedDepSet G S T p l.2⟩) ^ 2) : ℝ) : EReal)) +
        ((∑ l : steinerCompSet G S T p,
          (kekatosV G (enlargedDepSet G S T) ρ xPrev lam p l.1 *
              u ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩ +
            (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) *
              (u ⟨l.1, steinerCompSet_subset_enlargedDepSet G S T p l.2⟩) ^ 2) : ℝ) : EReal) := by
  change f p _ + (((∑ l : enlargedDepSet G S T p, _) : ℝ) : EReal) = _
  let term : ∀ l : ↥(S p ∪ steinerCompSet G S T p), ℝ := fun l ↦
    kekatosV G (enlargedDepSet G S T) ρ xPrev lam p l.1 *
        u ⟨l.1, (enlargedDepSet_def G S T p).symm ▸ l.2⟩ +
      (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) *
        (u ⟨l.1, (enlargedDepSet_def G S T p).symm ▸ l.2⟩) ^ 2
  have hsum : (∑ l : enlargedDepSet G S T p,
      (kekatosV G (enlargedDepSet G S T) ρ xPrev lam p l.1 * u l +
        (ρ / 2) * (varDegree G (enlargedDepSet G S T) p l.1 : ℝ) * (u l) ^ 2)) =
      ∑ l : ↥(S p ∪ steinerCompSet G S T p), term l :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by rw [enlargedDepSet_def]) _ _ fun _ ↦ rfl
  rw [hsum, sum_union_disjoint_subtype (disjoint_steinerCompSet G S T p) term, EReal.coe_add,
    ← add_assoc]

end Algorithm43

/-! ### 4. Regularity & KKT Lifting, Iterate Existence, Bipartite Convergence, and Flatness -/

section ConvergenceAndFlatness

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- Properness of `f p` lifts to `enlargedNodeObjs G S T f p` via `enlargedZeroExtend`. -/
theorem enlargedNodeObjs_isProper (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    {f : PartialNodeObjs S} {p : V} (hp : TauCeti.IsProper (f p)) :
    TauCeti.IsProper (enlargedNodeObjs G S T f p) :=
  let ⟨u₀, hu₀⟩ := hp.exists_ne_top
  TauCeti.isProper_iff.mpr ⟨fun _ ↦ hp.ne_bot _,
    ⟨enlargedZeroExtend G S T p u₀, by simpa [enlargedNodeObjs_apply] using hu₀⟩⟩

/-- Lower semicontinuity of `f p` lifts to `enlargedNodeObjs G S T f p`. -/
theorem enlargedNodeObjs_lowerSemicontinuous (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) {f : PartialNodeObjs S} {p : V} (hlsc : LowerSemicontinuous (f p)) :
    LowerSemicontinuous (enlargedNodeObjs G S T f p) :=
  hlsc.comp (enlargedRestrict G S T p).continuous

/-- Epigraph convexity of `f p` lifts to `enlargedNodeObjs G S T f p`. -/
theorem enlargedNodeObjs_convex_epigraph (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) {f : PartialNodeObjs S} {p : V}
    (hconv : Convex ℝ {q : EuclideanSpace ℝ (S p) × ℝ | f p q.1 ≤ q.2}) :
    Convex ℝ {q : EuclideanSpace ℝ (enlargedDepSet G S T p) × ℝ |
      enlargedNodeObjs G S T f p q.1 ≤ q.2} := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_ofPred_eq, enlargedNodeObjs_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, map_add, map_smul] at hu hv ⊢
  exact @hconv (enlargedRestrict G S T p u.1, u.2) hu (enlargedRestrict G S T p v.1, v.2) hv
    a b ha hb hab

/-- Primal KKT conditions lift from `(S, f)` to `(enlargedDepSet G S T, enlargedNodeObjs G S T f)`
via `enlargedZeroExtend`. -/
theorem isConnectedClassKKT_enlarged_of_isConnectedClassKKT [DecidableEq ι] (G : SimpleGraph V)
    (S : V → Finset ι) (T : ι → G.Subgraph) {f : PartialNodeObjs S} {xStar : ι → ℝ}
    (hkkt : IsConnectedClassKKT S f xStar) :
    IsConnectedClassKKT (enlargedDepSet G S T) (enlargedNodeObjs G S T f) xStar := by
  obtain ⟨g, hg_sub, hg_sum⟩ := hkkt
  refine ⟨fun p ↦ enlargedZeroExtend G S T p (g p), fun p ↦ ?_, fun l ↦ ?_⟩
  · have hmem := (TauCeti.mem_subdifferential_iff ..).mp (hg_sub p)
    refine (TauCeti.mem_subdifferential_iff ..).mpr
      ⟨by simpa using hmem.1, by simpa using hmem.2.1, fun y ↦ ?_⟩
    have hineq := hmem.2.2 (enlargedRestrict G S T p y)
    rw [innerₗ_apply_apply] at hineq ⊢
    have hadj : ⟪y - partialCopy (enlargedDepSet G S T) xStar p,
        enlargedZeroExtend G S T p (g p)⟫_ℝ =
        ⟪enlargedRestrict G S T p y - partialCopy S xStar p, g p⟫_ℝ := by
      rw [← adjoint_enlargedRestrict, ContinuousLinearMap.adjoint_inner_right, map_sub,
        enlargedRestrict_partialCopy]
    simpa [enlargedNodeObjs_apply, hadj] using hineq
  · have h1 : (∑ p ∈ varNodes (enlargedDepSet G S T) l,
        if hl : l ∈ enlargedDepSet G S T p then
          enlargedZeroExtend G S T p (g p) ⟨l, hl⟩ else 0) =
        ∑ p : V, if hl : l ∈ S p then g p ⟨l, hl⟩ else 0 := by
      rw [varNodes_def, sum_filter]; refine sum_congr rfl fun p _ ↦ ?_
      by_cases hlS : l ∈ S p
      · have hlE : l ∈ enlargedDepSet G S T p := subset_enlargedDepSet G S T p hlS
        simp [hlS, hlE, enlargedZeroExtend_apply_of_mem G S T p (g p) (l := ⟨l, hlE⟩) hlS]
      · by_cases hlE : l ∈ enlargedDepSet G S T p
        · simp [hlS, hlE, enlargedZeroExtend_apply_of_notMem G S T p (g p) (l := ⟨l, hlE⟩) hlS]
        · simp [hlS, hlE]
    have h2 : (∑ p ∈ varNodes S l, if hl : l ∈ S p then g p ⟨l, hl⟩ else 0) =
        ∑ p : V, if hl : l ∈ S p then g p ⟨l, hl⟩ else 0 := by
      rw [varNodes_def, sum_filter]
      exact sum_congr rfl fun p _ ↦ by by_cases hlS : l ∈ S p <;> simp [hlS]
    rw [h1, ← h2, hg_sum l]

/-- Existence of an Algorithm 6 (`Alg:NonConn`) sequence for any `C`-coloring when `0 < ρ`, `T`
is a Steiner preprocessing family, and `∀ l, 2 ≤ (varNodes S l).card`. -/
theorem exists_isNonConnAdmmSeq [LinearOrder V] {G : SimpleGraph V} {S : V → Finset ι}
    {T : ι → G.Subgraph}
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (hcard : ∀ l : ι, 2 ≤ (varNodes S l).card) {C : ℕ} (col : G.Coloring (Fin C))
    {f : PartialNodeObjs S} (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : EuclideanSpace ℝ (S p) × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ x γ : ℕ → PartialNodeCopies (enlargedDepSet G S T),
      IsNonConnAdmmSeq G S T col f ρ x γ :=
  exists_isCadmmSeq_of_injective (isConnectedVariable_enlargedDepSet hT)
    (fun l ↦ (hcard l).trans (card_varNodes_le_enlargedDepSet G S T l)) col
    (fun p ↦ enlargedNodeObjs_isProper G S T (hprop p))
    (fun p ↦ enlargedNodeObjs_convex_epigraph G S T (hconv p))
    (fun p ↦ enlargedNodeObjs_lowerSemicontinuous G S T (hlsc p)) hρ

/-- **2-color (bipartite) convergence of Algorithm 6 (`Alg:NonConn`)**: every `IsNonConnAdmmSeq`
trajectory converges at all original and Steiner coordinates to a global minimizer `zStar` of
`primalObjective S`. -/
theorem nonConnAdmm_convergence_twoColor [LinearOrder V] [DecidableEq ι] {G : SimpleGraph V}
    {S : V → Finset ι} {T : ι → G.Subgraph}
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (hcard : ∀ l : ι, 2 ≤ (varNodes S l).card) (col : G.Coloring (Fin 2))
    {f : PartialNodeObjs S} (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : EuclideanSpace ℝ (S p) × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p)) {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : ι → ℝ} (hkkt : IsConnectedClassKKT S f xStar)
    {x γ : ℕ → PartialNodeCopies (enlargedDepSet G S T)}
    (hseq : IsNonConnAdmmSeq G S T col f ρ x γ) :
    ∃ zStar : ι → ℝ,
      IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ zStar ∧
      (∀ p : V, Tendsto (fun k ↦ x k p) atTop
        (𝓝 (partialCopy (enlargedDepSet G S T) zStar p))) ∧
      (∀ p : V, Tendsto (fun k ↦ enlargedRestrict G S T p (x k p)) atTop
        (𝓝 (partialCopy S zStar p))) := by
  obtain ⟨zStar, hmin, hconv_enlarged⟩ :=
    cadmm_connected_convergence_twoColor (isConnectedVariable_enlargedDepSet hT)
      (fun l ↦ (hcard l).trans (card_varNodes_le_enlargedDepSet G S T l)) col
      (fun p ↦ enlargedNodeObjs_isProper G S T (hprop p))
      (fun p ↦ enlargedNodeObjs_convex_epigraph G S T (hconv p))
      (fun p ↦ enlargedNodeObjs_lowerSemicontinuous G S T (hlsc p)) hρ
      (isConnectedClassKKT_enlarged_of_isConnectedClassKKT G S T hkkt) hseq
  have hobj : primalObjective (enlargedDepSet G S T)
      (fun p u ↦ enlargedNodeObjs G S T f p (WithLp.toLp 2 u)) =
      primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u)) := by
    funext w; rw [primalObjective_def, primalObjective_def]; exact sum_congr rfl fun _ _ ↦ rfl
  rw [hobj] at hmin
  refine ⟨zStar, hmin, hconv_enlarged, fun p ↦ ?_⟩
  rw [← enlargedRestrict_partialCopy G S T zStar p]
  exact ((enlargedRestrict G S T p).continuous.tendsto _).comp (hconv_enlarged p)

/-- End-to-end Steiner preprocessing and 2-color convergence of Algorithm 6 (`Alg:NonConn`) on
any connected communication network `G`. -/
theorem nonConnAdmm_convergence_twoColor_of_connected [LinearOrder V] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.Connected) {S : V → Finset ι}
    (hcard : ∀ l : ι, 2 ≤ (varNodes S l).card) (col : G.Coloring (Fin 2))
    {f : PartialNodeObjs S} (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : EuclideanSpace ℝ (S p) × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p)) {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : ι → ℝ} (hkkt : IsConnectedClassKKT S f xStar) :
    ∃ (T : ι → G.Subgraph) (x γ : ℕ → PartialNodeCopies (enlargedDepSet G S T))
      (zStar : ι → ℝ),
      (∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l)) ∧
      IsNonConnAdmmSeq G S T col f ρ x γ ∧
      IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ zStar ∧
      ∀ p : V, Tendsto (fun k ↦ x k p) atTop
        (𝓝 (partialCopy (enlargedDepSet G S T) zStar p)) := by
  obtain ⟨T, hT⟩ := exists_steinerPreprocessing_of_connected hG S
  obtain ⟨x, γ, hseq⟩ := exists_isNonConnAdmmSeq hT hcard col hprop hconv hlsc hρ
  obtain ⟨zStar, hmin, hconv_seq, _⟩ :=
    nonConnAdmm_convergence_twoColor hT hcard col hprop hconv hlsc hρ hkkt hseq
  exact ⟨T, x, γ, zStar, hT, hseq, hmin, hconv_seq⟩

/-- Flatness along Steiner coordinates: if `(steinerCompSet G S T p).Nonempty`, `f p` is proper,
and `0 < μ`, then `enlargedNodeObjs G S T f p` is not `μ`-strongly convex. -/
theorem not_isStrongConvexEReal_enlargedNodeObjs_of_steiner (G : SimpleGraph V)
    (S : V → Finset ι) (T : ι → G.Subgraph) {f : PartialNodeObjs S} {p : V}
    (hprop : TauCeti.IsProper (f p)) (hne : (steinerCompSet G S T p).Nonempty)
    {μ : ℝ} (hμ : 0 < μ) :
    ¬ TauCeti.IsStrongConvexEReal μ (enlargedNodeObjs G S T f p) := by
  classical
  intro hsc; obtain ⟨l₀, hl₀⟩ := hne; obtain ⟨u₀, hu₀⟩ := hprop.exists_ne_top
  let x₀ := enlargedZeroExtend G S T p u₀
  let e₀ : EuclideanSpace ℝ (enlargedDepSet G S T p) := WithLp.toLp 2 fun l ↦
    if l.1 = l₀ then 2 else 0
  have hr₀ : enlargedRestrict G S T p x₀ = u₀ := enlargedRestrict_enlargedZeroExtend G S T p u₀
  have hr_e₀ : enlargedRestrict G S T p e₀ = 0 := by
    ext l; rw [enlargedRestrict_apply]
    have hne_l : l.1 ≠ l₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_steinerCompSet G S T p) l.2 (h ▸ hl₀)
    change (if l.1 = l₀ then (2 : ℝ) else 0) = 0; simp [hne_l]
  have hr₁ : enlargedRestrict G S T p (x₀ + e₀) = u₀ := by rw [map_add, hr₀, hr_e₀, add_zero]
  have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (x₀ + e₀) = x₀ + (1 / 2 : ℝ) • e₀ := by
    ext l; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hr_mid : enlargedRestrict G S T p ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (x₀ + e₀)) = u₀ := by
    rw [hmid, map_add, map_smul, hr₀, hr_e₀, smul_zero, add_zero]
  have hx₀ : enlargedNodeObjs G S T f p x₀ ≠ ⊤ := by simpa [enlargedNodeObjs_apply, hr₀] using hu₀
  have hx₁ : enlargedNodeObjs G S T f p (x₀ + e₀) ≠ ⊤ := by
    simpa [enlargedNodeObjs_apply, hr₁] using hu₀
  have hineq := hsc.2.2 hx₀ hx₁
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [enlargedNodeObjs_apply, hr₀, hr₁, hr_mid, smul_eq_mul] at hineq
  have hnorm_pos : 0 < ‖e₀‖ ^ 2 := by
    rw [norm_sq_euclidean_eq_sum']
    refine sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨⟨l₀, steinerCompSet_subset_enlargedDepSet G S T p hl₀⟩, mem_univ _, ?_⟩
    change 0 < (if l₀ = l₀ then (2 : ℝ) else 0) ^ 2; norm_num
  rw [show x₀ - (x₀ + e₀) = -e₀ by abel, norm_neg] at hineq; nlinarith

end ConvergenceAndFlatness

/-! ### 5. Concrete Intended-Domain Non-Connected Witness (`P_3`) -/

section Witness

/-- Concrete intended-domain witness on `P_3` (`0 - 1 - 2`, 2-colored by `![0, 1, 0]`): with
`S = ![{0, 1}, {1}, {0, 1}]`, variable `S` is well-formulated, non-connected, and mixed, node `1`
is a Steiner relay for component `0`, unenlarged edge consensus fails, and Algorithm 6 converges
across all node and Steiner copies to the global minimizer of `primalObjective S`. -/
theorem path3_nonConnected_admm_witness :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let S : Fin 3 → Finset (Fin 2) := ![({0, 1} : Finset (Fin 2)), {1}, {0, 1}]
    let T : Fin 2 → G.Subgraph := fun _ ↦ G.toSubgraph G le_rfl
    let col : G.Coloring (Fin 2) := SimpleGraph.Coloring.mk ![0, 1, 0] fun {u v} hadj ↦ by
      fin_cases u <;> fin_cases v <;> simp [G, pathGraph_adj] at hadj <;> decide
    let a : PartialNodeCopies S := fun p ↦ WithLp.toLp 2 fun _ ↦ if p = 0 then (0 : ℝ) else 2
    let f : PartialNodeObjs S := fun p u ↦ ((‖u - a p‖ ^ 2 / 2 : ℝ) : EReal)
    G.Connected ∧ IsWellFormulated S ∧ IsNonConnectedVariable G S ∧ IsMixedVariable S ∧
      (0 : Fin 2) ∈ steinerCompSet G S T 1 ∧
      (∃ x : PartialNodeCopies S,
        IsPartialConsensus G S x ∧ ¬ ∃ z : Fin 2 → ℝ, x = partialCopy S z) ∧
      ∃ (x γ : ℕ → PartialNodeCopies (enlargedDepSet G S T)) (zStar : Fin 2 → ℝ),
        IsNonConnAdmmSeq G S T col f 1 x γ ∧
        IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ zStar ∧
        (∀ p : Fin 3, Tendsto (fun k ↦ x k p) atTop
          (𝓝 (partialCopy (enlargedDepSet G S T) zStar p))) ∧
        (∀ p : Fin 3, Tendsto (fun k ↦ enlargedRestrict G S T p (x k p)) atTop
          (𝓝 (partialCopy S zStar p))) := by
  intro G S T col a f
  obtain ⟨hwf, hmixed, hnc, hT_all, _⟩ := path3_nonConnected_mixed_witness
  have hT : ∀ l : Fin 2, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l) :=
    fun l _ ↦ hT_all l
  have h0_not_conn : ¬ IsConnectedComponent G S 0 := fun hconn ↦ by
    obtain ⟨w⟩ := ((isConnectedComponent_iff G S 0).mp hconn).preconnected
      ⟨0, mem_varNodes.mpr (by decide)⟩ ⟨2, mem_varNodes.mpr (by decide)⟩
    cases w with
    | cons hadj _ =>
      rename_i u _; rcases u with ⟨u, hu⟩
      fin_cases u <;>
        [exact G.loopless.irrefl 0 hadj; simp [S] at hu; simp [G, pathGraph_adj] at hadj]
  have hV0 : varNodes S 0 = {0, 2} := by ext p; fin_cases p <;> simp [mem_varNodes, S]
  have hV1 : varNodes S 1 = {0, 1, 2} := by ext p; fin_cases p <;> simp [mem_varNodes, S]
  have hcard : ∀ l : Fin 2, 2 ≤ (varNodes S l).card := fun l ↦ by
    fin_cases l <;> [change 2 ≤ (varNodes S 0).card; change 2 ≤ (varNodes S 1).card] <;>
      [rw [hV0]; rw [hV1]] <;> decide
  let xStar : Fin 2 → ℝ := ![1, 4 / 3]
  have hkkt : IsConnectedClassKKT S f xStar := by
    refine ⟨fun p ↦ partialCopy S xStar p - a p,
      fun p ↦ (shifted_half_norm_sq_props' (a p)).2.2.2 _, fun l ↦ ?_⟩
    fin_cases l <;> [change ∑ p ∈ varNodes S 0, (if hl : 0 ∈ S p then _ else 0) = 0;
      change ∑ p ∈ varNodes S 1, (if hl : 1 ∈ S p then _ else 0) = 0]
    · rw [hV0, sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      simp only [dite_eq_left (by decide : (0 : Fin 2) ∈ S 0),
        dite_eq_left (by decide : (0 : Fin 2) ∈ S 2), PiLp.sub_apply, partialCopy_apply]
      norm_num [xStar, a]
    · rw [hV1, sum_insert (by decide), sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp only [dite_eq_left (by decide : (1 : Fin 2) ∈ S 0),
        dite_eq_left (by decide : (1 : Fin 2) ∈ S 1),
        dite_eq_left (by decide : (1 : Fin 2) ∈ S 2), PiLp.sub_apply, partialCopy_apply]
      norm_num [xStar, a]
  have hp := fun p ↦ shifted_half_norm_sq_props' (a p)
  obtain ⟨x, γ, hseq⟩ := exists_isNonConnAdmmSeq hT hcard col
    (fun p ↦ (hp p).1) (fun p ↦ (hp p).2.2.1) (fun p ↦ (hp p).2.1) one_pos
  obtain ⟨zStar, hmin, hconv_e, hconv_r⟩ := nonConnAdmm_convergence_twoColor hT hcard col
    (fun p ↦ (hp p).1) (fun p ↦ (hp p).2.2.1) (fun p ↦ (hp p).2.1) one_pos hkkt hseq
  exact ⟨SimpleGraph.connected_pathGraph.mpr (by decide), hwf, hnc, hmixed,
    mem_steinerCompSet.mpr (mem_steinerNodes.mpr ⟨h0_not_conn, Set.mem_univ _, by decide⟩),
    exists_isPartialConsensus_not_global_of_isNonConnectedVariable hwf hnc,
    x, γ, zStar, hseq, hmin, hconv_e, hconv_r⟩

end Witness

end Papers.arxiv_1312_0263
